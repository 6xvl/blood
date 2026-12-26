#!/usr/bin/env python3
"""Compares the tables of ops.blood with compiled code, at the edges of every number type and of short lists and texts.

    BPROVE=/path/to/bprove ANTT_HOME=.. python3 apps/bprove/edges.py [--jobs N] [--only WORD] [--keep FOLDER]

Every line of the generated functions does one operation on fixed values. The same text is compiled and run, and given to
bprove. A line that traps when it runs must be reported, one that doesn't must not be, unless it cuts a text, and a line that
claims a result that is off by one must be reported as well.
Exit status: 0 when all lines agree and every row of `OPS` has lines, 1 when one doesn't, 2 when the comparison couldn't be made.
"""
import argparse, collections, os, re, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BLOOD = shutil.which("blood")
TYPES = {s + str(b): (b, s == "i") for s in "ui" for b in (8, 16, 32, 64)}
ARMS = 90       # lines per function
FUNCTIONS = 24  # per file


def lims(ty):
    b, signed = TYPES[ty]
    return (-(1 << b - 1), (1 << b - 1) - 1) if signed else (0, (1 << b) - 1)


def edges(ty):
    lo, hi = lims(ty)
    if TYPES[ty][1]: return [lo, lo + 1, lo // 2, -2, -1, 0, 1, 2, hi // 2 + 1, hi - 1, hi]
    return [0, 1, 2, 3, hi // 2, hi // 2 + 1, hi - 1, hi]


def turned(v, ty):
    lo, hi = lims(ty)
    return (v - lo) % (hi - lo + 1) + lo


def exact(op, a, b):
    """The result without limits, None for a division by zero."""
    if op in "/%":
        if b == 0: return None
        q = abs(a) // abs(b) * (-1 if (a < 0) != (b < 0) else 1)
        return q if op == "/" else a - q * b
    return {"+": a + b, "-": a - b, "*": a * b, "&": a & b, "|": a | b, "^": a ^ b}[op]


def off(v, ty):
    """A wrong result next to `v`."""
    return v - 1 if v == lims(ty)[1] else v + 1


class Line:
    """`code` does the operation. `claim`: the rest of the line says its true result; `wrong`: a false one."""
    def __init__(self, code, wrong=False): self.code, self.wrong = code, wrong


def binary(op, ty, wrap):
    known = op in ("+", "-", "*", "/", "%")
    for a in edges(ty):
        for b in edges(ty):
            do = f"let a: {ty} = {a}; let b: {ty} = {b}; let r = a {op} b"
            v = exact(op, a, b)
            # What the bits of a result are is only known for + - * / %, so for the others nothing true is claimed but a bound.
            if v is None or (op == "/" and v > lims(ty)[1]) or (op in "+-*" and turned(v, ty) != v and not wrap) or (op == "%" and b == -1 and a == lims(ty)[0]):
                yield Line(do + "; let _ = r"); continue
            v = turned(v, ty)
            bound = "" if TYPES[ty][1] else {"&": "; assert r <= a && r <= b", "|": "; assert a <= r && b <= r"}.get(op, "")
            yield Line(do + (f"; assert r == {v}" if known else bound or "; let _ = r"))
            yield Line(f"{do}; assert r == {off(v, ty)}", True)


def shifts(op, ty):
    bits, (lo, hi) = TYPES[ty][0], lims(ty)
    for n in sorted({c for c in (lo, lo + 1, -bits, -1, 0, 1, 7, bits - 1, bits, bits + 1, 2 * bits, hi) if lo <= c <= hi}):
        for a in edges(ty):
            yield Line(f"let a: {ty} = {a}; let n: {ty} = {n}; let r = a {op} n; " + ("assert r <= a" if op == ">>" and not TYPES[ty][1] else "let _ = r"))
            v = turned(a << n % bits, ty) if op == "<<" else a >> n % bits
            yield Line(f"let a: {ty} = {a}; let n: {ty} = {n}; let r = a {op} n; assert r == {off(v, ty)}", True)


def compares(op, ty):
    for a in edges(ty):
        for b in edges(ty):
            v = {"==": a == b, "!=": a != b, "<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[op]
            for wrong in (False, True): yield Line(f"let a: {ty} = {a}; let b: {ty} = {b}; assert {'' if v != wrong else '!'}(a {op} b)", wrong)


def unary(op, ty, wrap):
    for a in edges(ty):
        v = turned(-a if op == "-" else ~a, ty)
        do = f"let a: {ty} = {a}; let r = {op}a"
        if op == "-" and v != -a and not wrap: yield Line(do + "; let _ = r"); continue
        yield Line(f"{do}; assert r == {v}")
        yield Line(f"{do}; assert r == {off(v, ty)}", True)


def casts(ty):
    for to in TYPES:
        if to == ty: continue
        for a in edges(ty):
            for wrong in (False, True):
                v = turned(a, to)
                yield Line(f"let a: {ty} = {a}; let r = a.to_{to}(); assert r == {off(v, to) if wrong else v}", wrong)
    for to in ("f32", "f64"):
        for a in edges(ty): yield Line(f"let a: {ty} = {a}; let _ = a.to_{to}()")


def floats():
    for f in ("f32", "f64"):
        for a in ("0.0", "-0.0", "1.5", "-1.5", "300.0", "-1.0e30", "1.0e30", "z / z", "1.0 / z", "-1.0 / z"):
            for to in TYPES: yield Line(f"let z: {f} = 0.0; let a: {f} = {a}; let _ = a.to_{to}()")
            for op in "+-*/": yield Line(f"let z: {f} = 0.0; let a: {f} = {a}; let _ = a {op} z")
            yield Line(f"let z: {f} = 0.0; let a: {f} = {a}; let _ = -a; let _ = a.sqrt(); let _ = a.abs(); let _ = a.to_{'f64' if f == 'f32' else 'f32'}()")


def wrapping(ty):
    for name, op in (("add", "+"), ("sub", "-"), ("mul", "*")):
        for a in edges(ty):
            for b in edges(ty)[::2] + edges(ty)[-1:]:
                v = turned(exact(op, a, b), ty)
                for wrong in (False, True): yield Line(f"let a: {ty} = {a}; let b: {ty} = {b}; let r = a.wrapping_{name}(b); assert r == {off(v, ty) if wrong else v}", wrong)


def bits(ty):
    for a in edges(ty):
        for n in (0, 1, TYPES[ty][0] - 1, TYPES[ty][0], TYPES[ty][0] + 1, lims(ty)[1], lims(ty)[0]):
            yield Line(f"let a: {ty} = {a}; let n: {ty} = {n}; let _ = a.rotate_left(n); let _ = a.rotate_right(n)")
        if not TYPES[ty][1]: yield Line(f"let a: {ty} = {a}; let _ = a.popcount(); let _ = a.leading_zeros(); let _ = a.trailing_zeros(); let _ = a.swap_bytes(); let _ = a.mul_hi(a)")
        yield Line(f"let a: {ty} = {a}; assert std.{ty}.black_box(a) == {a}")


MAX = lims("u64")[1]


def lists():
    """Lists of 0 to 3 items: each operation at each index near the ends, and the length it leaves."""
    for n in range(4):
        have = f"let v: Vec<u8> = [{', '.join('123'[:n])}]"
        raw = "let b = std.buf.new<u8>(); " + "".join(f"std.buf.push(mut b, {i}); " for i in range(n))
        at = sorted({0, 1, max(n - 1, 0), n, n + 1, MAX - 1, MAX})
        def left(k, name="v.len()"):
            yield f"; assert {name} == {k}", False
            yield f"; assert {name} == {k + 1 if k < MAX else k - 1}", True
        for say, wrong in left(n): yield Line(have + say, wrong)
        for say, wrong in left(n, "std.buf.len(b)"): yield Line(raw + say[2:], wrong)
        for say, wrong in left(n + 1): yield Line(f"{have}; v.push(9){say}", wrong)
        for say, wrong in left(max(n - 1, 0), "std.buf.len(b)"): yield Line(f"{raw}let _ = std.buf.pop(mut b){say}", wrong)
        for say, wrong in left(n): yield Line(f"{have}; let k: u64 = 0; for x in v {{ assert x == x; k = 1 }}{say}", wrong)
        for i in at:
            for do in (f"let _ = v[i]", "v[i] = 7", "let w = v[i..v.len()]; let _ = w.len()", "let w = v[0..i]; let _ = w.len()"): yield Line(f"{have}; let i: u64 = {i}; {do}")
            for do in ("let _ = std.buf.get(b, i)", "std.buf.set(mut b, i, 7)"):
                for say, wrong in left(n, "std.buf.len(b)"): yield Line(f"{raw}let i: u64 = {i}; {do}{say}", wrong)
            for say, wrong in left(min(i, n)): yield Line(f"{have}; let i: u64 = {i}; v.truncate(i){say}", wrong)
            for say, wrong in left(min(i, n), "std.buf.len(b)"): yield Line(f"{raw}let i: u64 = {i}; std.buf.truncate(mut b, i){say}", wrong)
            for j in at:
                yield Line(f"{raw}let i: u64 = {i}; let j: u64 = {j}; std.buf.swap(mut b, i, j)")
                yield Line(f"{have}; let i: u64 = {i}; let j: u64 = {j}; flip(mut v[0..v.len()], i, j)")
                for part in ("std.buf.slice(b, i, j)", "std.buf.slice_mut(mut b, i, j)"):
                    for say, wrong in left(j - i if j >= i else 0, "w.len()"): yield Line(f"{raw}let i: u64 = {i}; let j: u64 = {j}; let w = {part}{say}", wrong)
                yield Line(f"{have}; let i: u64 = {i}; let j: u64 = {j}; let w = v[0..v.len()]; let x = w[i..j]; let _ = x.len()")
    for n in (0, 1, 5):
        for wrong in (False, True): yield Line(f"let b = std.buf.filled<u8>({n}, 7); assert std.buf.len(b) == {n + wrong}", wrong)


def texts():
    """Slices of texts with characters of 1 to 4 bytes, and what joins texts."""
    for t in ("", "a", "ab", "\u00e9", "a\u20ac", "\U0001f600b"):
        n = len(t.encode())
        have = f'let s = "{t}"'
        for wrong in (False, True):
            yield Line(f"{have}; assert s.len() == {n + wrong}", wrong)
            yield Line(f'{have}; let r = std.text.concat(s, "xy"); assert r.len() == {n + 2 + wrong}', wrong)
            yield Line(f"{have}; assert count(s) == {n + wrong}", wrong)
            yield Line(f'{have}; let r = s.clone(); r.push("xyz"); assert r.len() == {n + 3 + wrong}', wrong)
        for i in sorted({*range(n + 2), MAX}):
            yield Line(f"{have}; let i: u64 = {i}; let _ = s.byte(i)")
            for j in sorted({*range(n + 2), MAX}):
                yield Line(f"{have}; let i: u64 = {i}; let j: u64 = {j}; let w = s[i..j]; let _ = w.len()")
                yield Line(f"{have}; let i: u64 = {i}; let j: u64 = {j}; let w = s[i..j].clone(); let _ = w.len()")
    for o, some in ((".Some(3)", True), (".None", False)):
        for wrong in (False, True): yield Line(f"let o: Option<u8> = {o}; assert {'' if some != wrong else '!'}o.is_some()", wrong)
    for c in (0, 65, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, (1 << 32) - 1): yield Line(f"let c: u32 = {c}; let _ = std.text.from_scalar(c)")


# Which group of lines uses each row of `OPS`.
USES = {"lists": "BufLen SliceLen BufGet BufSet BufSwap SliceSwap BufPush BufPop BufTruncate BufSlice SliceSub BufSliceMut BufNew BufFilled",
        "texts": "Lend StrLen StrByte StrSlice StrConcat StrPush StrFromChar", "casts": "Cast", "floats": "F64Sqrt F64Abs F32Sqrt F32Abs",
        "wrapping": "WrappingAdd WrappingSub WrappingMul", "bits": "BlackBox Popcount LeadingZeros TrailingZeros SwapBytes RotateLeft RotateRight MulHi"}


def groups():
    """(name, whether it wraps, lines)."""
    for ty in TYPES:
        for wrap in (False, True):
            for op, name in zip("+-*/%&|^", "add sub mul div rem and or xor".split()): yield f"{name}_{ty}", wrap, binary(op, ty, wrap)
            for op, name in (("<<", "shl"), (">>", "shr")): yield f"{name}_{ty}", wrap, shifts(op, ty)
            if TYPES[ty][1]: yield f"neg_{ty}", wrap, unary("-", ty, wrap)
        yield f"not_{ty}", False, unary("~", ty, False)
        for op, name in (("==", "eq"), ("!=", "ne"), ("<", "lt"), ("<=", "le"), (">", "gt"), (">=", "ge")): yield f"{name}_{ty}", False, compares(op, ty)
        for name, make in (("casts", casts), ("wrapping", wrapping), ("bits", bits)): yield f"{name}_{ty}", False, make(ty)
    for name, make in (("floats", floats), ("lists", lists), ("texts", texts)): yield name, False, make()


def functions(only):
    out = []
    for name, wrap, lines in groups():
        if only and only not in name: continue
        lines = list(lines)
        for i in range(0, len(lines), ARMS): out.append((f"{name}{'_wrap' if wrap else ''}_{i // ARMS}", wrap, lines[i:i + ARMS]))
    return out


def text_of(space, fns):
    """The file, and per function the number of its first operation's line."""
    text, first = [f"namespace {space}", "fn count(xs: [u8]) -> u64 { xs.len() }", "fn flip(mut xs: [u8], i: u64, j: u64) { std.slice.swap(mut xs, i, j) }"], {}
    for name, wrap, lines in fns:
        if wrap: text.append("@overflow(wrap)")
        # The `requires` makes bprove look at it; it says nothing.
        text += [f"fn {name}(k: u64) requires k < {len(lines)} {{ match k {{"]
        first[name] = len(text) + 1
        text += [f" {i} => {{ {l.code} }}" for i, l in enumerate(lines)] + [" _ => ()", "} }"]
    return "\n".join(text) + "\n", first


CACHE = {}   # Blood keeps a store for every package it sees: these go with the files


def run(args, cwd, env=None, secs=1200):
    p = subprocess.run(args, cwd=cwd, env=dict(env or os.environ, **CACHE), capture_output=True, timeout=secs)
    return p.returncode, p.stdout.decode("utf8", "replace"), p.stderr.decode("utf8", "replace")


def give_up(why):
    print(f"no comparison: {why}")
    sys.exit(2)


def natively(folder, exe, fns):
    """The lines of each function that trap. A trap ends the process, so the next one goes on after it."""
    bad = {}
    for f, (name, _, lines) in enumerate(fns):
        k, bad[name] = 0, {}
        true = [i for i, l in enumerate(lines) if not l.wrong]
        while k < len(true):
            code, _, err = run([exe, str(f), str(k)], folder, secs=60)
            at = [int(x) for x in re.findall(r"^at (\d+)$", err, re.M)]
            if code == 0: break
            why = re.search(r"trap: (\w+)", err)
            if not at or not why: give_up(f"{name} line {k} ended with {code}: {err[-300:]}")
            bad[name][true[at[-1]]] = why[1]
            k = at[-1] + 1
    return bad


def main_text(space, fns):
    """Runs the lines that claim nothing false, from the one named on."""
    text = [f"namespace {space}.main", "pub fn main() -> u8 needs { std.sys.Env, std.sys.Stdio } fails { std.sys.IoError, std.Malformed, std.Overflow } {",
            " let a = std.os.args()", " let f = std.num.parse_u64(a[0])?", " let from = std.num.parse_u64(a[1])?"]
    for i, (name, _, lines) in enumerate(fns):
        true = [str(k) for k, l in enumerate(lines) if not l.wrong]
        text.append(f' if f == {i} {{ let ks: Vec<u64> = [{", ".join(true)}]; for i in from..ks.len() {{ std.sys.Stdio.eprintln("at $i"); {space}.{name}(ks[i]) }} }}')
    return "\n".join(text + [" 0", "}"]) + "\n"


def file(n, fns, base, tool):
    """What disagrees in one file, and how many lines were compared."""
    space = f"e{n}"
    folder = f"{base}/{space}"
    os.makedirs(f"{folder}/src")
    text, first = text_of(space, fns)
    for name, body in (("package.blood", f'Package {{\n    name: "{space}"\n    src: "src"\n}}\n'), (f"src/{space}.blood", text), ("src/main.blood", main_text(space, fns))):
        with open(f"{folder}/{name}", "w", encoding="utf8", newline="\n") as f: f.write(body)
    exe = f"{folder}/edge{'.exe' if os.name == 'nt' else ''}"
    code, out, err = run([BLOOD, "build", f"{space}.main.main", "-o", exe], folder)
    if code: give_up(f"{folder}: {(out + err)[:1500]}")
    traps = natively(folder, exe, fns)
    code, out, err = run([tool, f"src/{space}.blood"], folder, dict(os.environ, BPROVE_WORK=f"{folder}/work", BPROVE_CHECKED="1"))
    if code not in (0, 1): give_up(f"{folder}: {(out + err)[-600:]}")
    said, name = collections.defaultdict(dict), None
    for line in out.split("\n"):
        m = re.match(r"  ([A-Z][A-Z ]*[A-Z]) +(\w+) \(line \d+\)", line)
        if m: name = m[2]; said[name]["verdict"] = m[1]; continue
        m = re.match(r" +line (\d+): (.*)", line)
        if m and name: said[name][int(m[1])] = m[2]
    wrong, count = [], 0
    for name, _, lines in fns:
        verdict = said[name].get("verdict")
        if verdict not in ("PROVED", "BROKEN", "NOT PROVED", "NO CHECKS"): wrong.append(f"{folder} {name}: {verdict} {said[name]}"); continue
        for i, l in enumerate(lines):
            count += 1
            told, trap = said[name].get(first[name] + i), "a false claim" if l.wrong else traps[name].get(i)
            if trap and not told: wrong.append(f"UNSOUND {name}: `{l.code}`: {trap}, and bprove says nothing")
            # The one thing bprove says it can't know, on purpose.
            if told and not trap and "cut a character in two" not in told: wrong.append(f"TOO WEAK {name}: `{l.code}`: runs, and bprove says {told}")
    for d in ("work", os.path.basename(exe)): shutil.rmtree(f"{folder}/{d}", ignore_errors=True) if d == "work" else os.remove(exe)
    return wrong, count


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--jobs", type=int, default=3)
    a.add_argument("--only", default="", help="groups whose name holds this")
    a.add_argument("--keep", help="write the files here and leave them")
    args = a.parse_args()
    tool = os.environ.get("BPROVE") or shutil.which("bprove")
    if not tool or not BLOOD or not os.environ.get("ANTT_HOME"): give_up("set BPROVE and ANTT_HOME, with blood on PATH")
    with open(f"{HERE}/ops.blood", encoding="utf8") as f: rows = re.findall(r"OpRow \{ id: \.(\w+)", f.read())
    used = " ".join(USES.values()).split()
    if sorted(rows) != sorted(used): give_up(f"rows of OPS and groups of lines differ: {sorted(set(rows) ^ set(used))}")
    fns, start = functions(args.only), time.time()
    base = args.keep or tempfile.mkdtemp(prefix="edges")
    CACHE["BLOOD_CACHE_DIR"] = os.path.abspath(f"{base}/cache")
    files = [fns[i:i + FUNCTIONS] for i in range(0, len(fns), FUNCTIONS)]
    with ThreadPoolExecutor(args.jobs) as pool: got = list(pool.map(lambda x: file(x[0], x[1], base, os.path.abspath(tool)), enumerate(files)))
    shutil.rmtree(CACHE["BLOOD_CACHE_DIR"] if args.keep else base, ignore_errors=True)
    wrong = [w for g in got for w in g[0]]
    for w in wrong[:60]: print(w)
    print(f"{sum(g[1] for g in got)} lines in {len(fns)} functions, {len(wrong)} disagree, {time.time() - start:.0f} s")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__": main()
