#!/usr/bin/env python3
"""Hunts for soundness bugs in bprove. On Linux or Windows, with blood on PATH, ANTT_HOME set, and BPROVE naming the built prover:

    python3 apps/bprove/fuzz.py PROGRAMS SEED FUNCTIONS_PER_FILE [WORK_FOLDER]
    python3 apps/bprove/fuzz.py --selftest [WORK_FOLDER]     the detector must catch a lying prover

Each program is one file of random Blood functions with contracts. The contracts come from running the
function in a small Python interpreter, but only native runs decide whether a verdict is wrong.
Options: --jobs N processes at once (default 3), --only N runs just program N of the seed,
--preflight stops after the checks that come before every run and need no prover.
Exit status: 0 clean (no wrong verdict, no lost program, something PROVED was run natively), 1 a wrong
verdict, 2 not clean for another reason, which the last lines name.
"""
import argparse, collections, copy, hashlib, io, itertools, math, multiprocessing, os, random, re, shutil, signal, subprocess, sys, threading, time, traceback
from concurrent.futures import ThreadPoolExecutor

# The interpreter follows recursive functions some hundred calls deep.
sys.setrecursionlimit(20000)
threading.stack_size(64 << 20)
# A bug report shows sources, and those hold characters that a Windows code page lacks.
sys.stdout.reconfigure(encoding="utf8")
WINDOWS = os.name == "nt"
EXE = ".exe" if WINDOWS else ""
HERE = os.path.dirname(os.path.abspath(__file__))
BLOOD = shutil.which("blood") or os.path.expanduser("~/.blood/bin/blood")
INTS = {s + str(b): (b, s == "i") for s in "ui" for b in (8, 16, 32, 64)}
CASES = "ABC"
EXHAUSTIVE = 70000      # try every input when there are at most this many
SAMPLES = 20000         # else this many
FUEL = 6000             # interpreter steps before a call counts as endless
PROVE_SECS = 200        # for a run with one program; one function alone gets half
BATCH = 20              # programs in one run of the prover
BATCH_SECS = 15         # more time for each further one
NATIVE_SECS = 60
SHRINK_SECS = 240


STRUCTS = {"S": [("x", "u8"), ("y", "u8")], "T": [("s", "S"), ("n", "i16"), ("b", "bool")],
           "(u8, i8)": [("0", "u8"), ("1", "i8")], "(bool, u64)": [("0", "bool"), ("1", "u64")]}
SIZES = {"arr:u8": 3, "arr:i8": 4}


def open(path, mode="r"):
    """Text is UTF-8 with plain line ends on every system."""
    return io.open(path, mode) if "b" in mode else io.open(path, mode, encoding="utf8", newline="\n")


def listed(ty): return ty.startswith(("vec:", "arr:"))


ENUMS = {"F": [("Nil", []), ("Num", [("n", "u8")]), ("Two", [("a", "u8"), ("b", "i8")])]}
TEXTS = [(r"", ""), (r"a", "a"), (r"ab c", "ab c"), (r"$$", "$"), (r"a$$b", "a$b"), (r"$$$$", "$$"), (r"a\n", "a\n"), (r"\"q\"", '"q"'),
         (r"\\", "\\"), (r"\tx", "\tx"), ("\u00e9", "\u00e9"), ("\u20ac5", "\u20ac5"), ("\U0001f600", "\U0001f600"), (r"\u{e9}z", "\u00e9z")]
WIDE = "\u00e9\u20ac\U0001f600"      # characters of 2, 3 and 4 bytes, sent to native code as 200, 201, 202
FEATURES = ["struct", "fields", "str", "f64", "rec", "chain", "wrap", "mut", "array", "tuple", "typed", "hard", "where"]
FLOATS = [0.0, -0.0, 1.0, -1.0, 0.5, 2.0**200, -(2.0**200), float("inf"), float("-inf"), float("nan")]


def leaves(e, ty):
    """Every number inside a value, as (expression, type)."""
    if ty in INTS: return [(e, ty)]
    if ty in STRUCTS: return [q for i, (n, t) in enumerate(STRUCTS[ty]) for q in leaves(("field", e, n, i), t)]
    if ty == "str" or listed(ty): return [(("len", e), "u64")]
    return []


def binders(x):
    """The names a condition or pattern binds when it holds."""
    if x[0] == "pat": return {q[1] for q in x[3] if q[0] == "bind"}
    if x[0] == "is": return binders(x[2])
    if x[0] == "and": return binders(x[1]) | binders(x[2])
    return set()


def lims(ty):
    b, s = INTS[ty]
    return (-(1 << b - 1), (1 << b - 1) - 1) if s else (0, (1 << b) - 1)


# ---------------------------------------------------------------- interpreter

class Trap(Exception): pass
class Hang(Exception): pass
class Failed(Exception): pass
class Leave(Exception): pass
class Brk(Leave): pass
class Nxt(Leave): pass
class Ret(Leave):
    def __init__(self, v): self.v = v


def turned(op, a, b, ty):
    """Arithmetic in an `@overflow(wrap)` function: `/ 0` and `MIN / -1` still trap."""
    if op in "+-*": return wrap({"+": a + b, "-": a - b, "*": a * b}[op], ty)
    return arith(op, a, b % INTS[ty][0] if op in ("<<", ">>") else b, ty)


def fit(v, ty):
    lo, hi = lims(ty)
    if not lo <= v <= hi: raise Trap("overflow")
    return v


def wrap(v, ty):
    b, s = INTS[ty]
    v &= (1 << b) - 1
    return v - (1 << b) if s and v >> (b - 1) else v


def arith(op, a, b, ty):
    if op == "+": return fit(a + b, ty)
    if op == "-": return fit(a - b, ty)
    if op == "*": return fit(a * b, ty)
    if op in "/%":
        if b == 0: raise Trap("division")
        q = abs(a) // abs(b)
        if (a < 0) != (b < 0): q = -q
        fit(q, ty)
        return q if op == "/" else a - q * b
    if op in ("<<", ">>"):
        if not 0 <= b < INTS[ty][0]: raise Trap("shift")
        return wrap(a << b, ty) if op == "<<" else a >> b
    return {"&": a & b, "|": a | b, "^": a ^ b}[op]


def floating(op, a, b):
    if op == "/" and b == 0:
        if a == 0 or a != a: return float("nan")
        return math.copysign(float("inf"), a) * math.copysign(1.0, b)
    return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: a / b}[op]()


CMP = {"==": lambda a, b: a == b, "!=": lambda a, b: a != b, "<": lambda a, b: a < b,
       "<=": lambda a, b: a <= b, ">": lambda a, b: a > b, ">=": lambda a, b: a >= b}


class Interp:
    """Options are None or (value,), enums are their index or (index, fields..), structs are tuples of
    their fields, a Vec is a Python list, text is str."""

    def __init__(self, fns, rec=None):
        self.fns, self.rec, self.fuel, self.deep = fns, rec, FUEL, 0
        self.wraps, self.after = False, {}

    def math(self, op, a, b, ty): return (turned if self.wraps else arith)(op, a, b, ty)

    def write(self, env, name, path, v):
        d = next(d for d in reversed(env) if name in d)

        def put(at, path): return v if not path else at[:path[0][1]] + (put(at[path[0][1]], path[1:]),) + at[path[0][1] + 1:]
        d[name] = put(d[name], path)

    def call(self, fn, args):
        self.deep += 1
        if self.deep > 300: raise Hang()
        was, self.wraps = self.wraps, False
        try: return self.called(fn, args)
        finally:
            self.deep -= 1
            self.wraps = was

    def called(self, fn, args):
        self.after = {}
        env = [dict(zip([p for p, _ in fn.params], args))]
        for c in fn.needs():
            if not self.ex(c, env): raise Trap("requires")
        self.wraps = fn.wrap
        try:
            v = self.block(fn.body, fn.tail, env)
        except Ret as r:
            v = r.v
        finally:
            # What a `mut` parameter holds at the end is what the caller sees, also after a failure.
            self.wraps, self.after = False, env[0]
        for c in fn.enss:
            if not self.ex(c, [dict(env[0], r=v)]): raise Trap("ensures")
        self.after = env[0]
        return v

    def block(self, body, tail, env):
        env.append({})
        try:
            for s in body: self.st(s, env)
            return self.ex(tail, env) if tail is not None else None
        finally:
            env.pop()

    def tick(self):
        self.fuel -= 1
        if self.fuel < 0: raise Hang()

    def ex(self, e, env):
        k = e[0]
        if k == "lit": return e[2]
        if k == "const": return KNOWN[e[1], e[2]]
        if k == "hard": return self.ex(e[3], env)
        if k == "var":
            for d in reversed(env):
                if e[1] in d: return d[e[1]]
            raise KeyError(e[1])
        if k == "bin":
            a = self.ex(e[2], env)
            b = self.ex(e[3], env)
            return floating(e[1], a, b) if e[4] == "f64" else self.math(e[1], a, b, e[4])
        if k == "cmp":
            a = self.ex(e[2], env)
            return CMP[e[1]](a, self.ex(e[3], env))
        if k == "and": return self.ex(e[1], env) and self.ex(e[2], env)
        if k == "or": return self.ex(e[1], env) or self.ex(e[2], env)
        if k == "not": return not self.ex(e[1], env)
        if k == "neg" and e[2] == "f64": return -self.ex(e[1], env)
        if k == "neg": return self.math("-", 0, self.ex(e[1], env), e[2])
        if k == "mv":
            v = self.ex(e[1], env)
            return list(v) if isinstance(v, list) else v
        if k == "lend":
            v = self.ex(("var", e[1]), env)
            for _, i in e[2]: v = v[i]
            return v
        if k == "items": return [self.ex(a, env) for a in e[2]]
        if k == "conv": return self.ex(e[2], env)
        if k == "ife": return self.ex(e[2] if self.ex(e[1], env) else e[3], env)
        if k == "len":
            v = self.ex(e[1], env)
            return len(v.encode()) if isinstance(v, str) else len(v)
        if k == "clone":
            v = self.ex(e[1], env)
            return list(v) if isinstance(v, list) else v
        if k == "text": return e[2]
        if k == "empty": return len(self.ex(e[1], env)) == 0
        if k == "has":
            v, w = self.ex(e[2], env), self.ex(e[3], env)
            return {"starts_with": v.startswith(w), "ends_with": v.endswith(w), "contains": w in v}[e[1]]
        if k == "byte":
            v = self.ex(e[1], env).encode()
            i = self.ex(e[2], env)
            if not 0 <= i < len(v): raise Trap("bounds")
            return v[i]
        if k == "field": return self.ex(e[1], env)[e[3]]
        if k == "new": return tuple([self.ex(a, env) for a in e[2]])
        if k == "upd":
            v = self.ex(e[4], env)
            return v[:e[2]] + (self.ex(e[3], env),) + v[e[2] + 1:]
        if k == "make": return (e[2], *[self.ex(a, env) for a in e[3]])
        if k == "is": return self.matches(e[2], self.ex(e[1], env), env)
        if k == "chain":
            for c, x in e[1]:
                inner = env + [{}]
                if self.ex(c, inner): return self.ex(x, inner)
            return self.ex(e[2], env)
        if k == "mfields":
            v = self.ex(e[1], env)
            for pat, guard, x in e[2]:
                inner = env + [{}]
                if (pat is None or self.matches(pat, v, inner)) and (guard is None or self.ex(guard, inner)): return self.ex(x, inner)
            raise ValueError("no arm")
        if k == "idx":
            v = self.ex(e[1], env)
            i = self.ex(e[2], env)
            if not 0 <= i < len(v): raise Trap("bounds")
            return v[i]
        if k == "enum": return e[1]
        if k == "none": return None
        if k == "some": return (self.ex(e[1], env),)
        if k == "issome": return (self.ex(e[1], env) is not None) == e[2]
        if k == "dflt":
            try:
                v = self.ex(e[1], env)
            except Failed:
                v = None
            else:
                # `??` after a call that can fail gives what the call gives, also when that is an Option.
                if e[1][0] == "call" and next(f for f in self.fns if f.name == e[1][1]).fails: return v
            return self.ex(e[2], env) if v is None else v[0]
        if k == "try": return self.ex(e[1], env)
        if k == "call":
            self.tick()
            args = [self.ex(a, env) for a in e[2]]
            fn = next(f for f in self.fns if f.name == e[1])
            # A lent variable is read when the call starts, after the other arguments ran.
            args = [self.ex(a, env) if a[0] == "lend" else v for a, v in zip(e[2], args)]
            args = [list(v) if isinstance(v, list) else v for v in args]
            lent = [(a, p) for a, (p, _) in zip(e[2], fn.params) if a[0] == "lend"]
            if not lent: return self.call(fn, args)
            try: return self.call(fn, args)
            finally:
                if self.after:
                    done = self.after
                    for a, p in lent: self.write(env, a[1], a[2], done[p])
        if k == "blk": return self.block(e[1], e[2], env)
        if k == "ifsome":
            v = self.ex(e[1], env)
            return self.ex(e[4], env) if v is None else self.ex(e[3], env + [{e[2]: v[0]}])
        if k == "mopt":
            v = self.ex(e[1], env)
            if v is None: return self.ex(e[6], env)
            inner = env + [{e[2]: v[0]}]
            return self.ex(e[4] if self.ex(e[3], inner) else e[5], inner)
        if k == "mint":
            v = self.ex(e[1], env)
            for lits, x in e[2]:
                if v in lits: return self.ex(x, env)
            return self.ex(e[4], env + [{e[3]: v}])
        if k == "menum": return self.ex(e[2][self.ex(e[1], env)], env)
        raise ValueError(k)

    def matches(self, pat, v, env):
        """Whether `v` fits `pat`; its names go into the innermost scope."""
        if pat[1] == "opt":
            parts = None if v is None else v
            if (pat[2] == "Some") != (v is not None): return False
        else:
            if ENUMS[pat[1]][v[0]][0] != pat[2]: return False
            parts = v[1:]
        for q, w in zip(pat[3], parts or ()):
            if q[0] == "lit" and q[2] != w: return False
            if q[0] == "bind": env[-1][q[1]] = w
        return True

    def seen(self, id, env):
        if self.rec is not None and len(self.rec[id]) < 400:
            flat = {}
            for d in env: flat.update({n: list(v) if isinstance(v, list) else v for n, v in d.items()})
            self.rec[id].append(flat)

    def body(self, asserts, body, env):
        """One round; False when the loop was left."""
        self.tick()
        try:
            for a in asserts:
                if not self.ex(a, env): raise Trap("assert")
            self.block(body, None, env)
        except Nxt:
            pass
        except Brk:
            return False
        return True

    def st(self, s, env):
        self.tick()
        k = s[0]
        if k == "let":
            v = self.ex(s[3], env)
            env[-1][s[1]] = list(v) if isinstance(v, list) else v
        elif k == "untie":
            for n, v in zip(s[1], self.ex(s[2], env)): env[-1][n] = v
        elif k == "set":
            old = self.ex(("var", s[1]), env)
            v = self.ex(s[3], env)
            if s[2]: v = self.math(s[2], old, v, s[4])
            if isinstance(v, list): v = list(v)
            next(d for d in reversed(env) if s[1] in d)[s[1]] = v
        elif k == "setf":
            old = self.ex(("lend", s[1], s[2]), env)
            v = self.ex(s[4], env)
            if s[3]: v = self.math(s[3], old, v, s[5])
            self.write(env, s[1], s[2], v)
        elif k == "letelse":
            if not self.matches(s[1], self.ex(s[2], env), env): self.block(s[3], None, env)
        elif k == "ifs":
            for c, b in s[1]:
                inner = env + [{}]
                if self.ex(c, inner):
                    self.block(b, None, inner)
                    break
            else: self.block(s[2], None, env)
        elif k == "if": self.block(s[2] if self.ex(s[1], env) else s[3], None, env)
        elif k == "for":
            lo = self.ex(s[4], env)
            for i in range(lo, max(lo, self.ex(s[5], env))):
                e2 = env + [{s[2]: i}]
                self.seen(s[1], e2)
                if not self.body(s[6], s[7], e2): break
        elif k == "each":
            for x in list(self.ex(s[3], env)):
                if not self.body([], s[4], env + [{s[2]: x}]): break
        elif k == "while":
            while self.ex(s[2], env):
                self.seen(s[1], env)
                if not self.body(s[3], s[4], env): break
        elif k == "assert":
            if not self.ex(s[1], env): raise Trap("assert")
        elif k == "push":
            v = self.ex(s[2], env)
            d = next(d for d in reversed(env) if s[1] in d)
            if isinstance(v, str): d[s[1]] += v
            else: d[s[1]].append(v)
        elif k == "setidx":
            i, v, w = self.ex(s[2], env), self.ex(s[3], env), self.ex(("var", s[1]), env)
            if i >= len(w): raise Trap("bounds")
            w[i] = v
        elif k == "ret": raise Ret(self.ex(s[1], env))
        elif k == "break": raise Brk()
        elif k == "continue": raise Nxt()
        elif k == "fail": raise Failed()
        else: raise ValueError(k)


# ---------------------------------------------------------------- printing Blood

def tyname(ty):
    if ty.startswith("opt:"): return f"Option<{ty[4:]}>"
    if ty.startswith("vec:"): return f"Vec<{ty[4:]}>"
    if ty in SIZES: return f"[{ty[4:]}; {SIZES[ty]}]"
    return ty


def atom(e):
    s = show(e)
    return s if e[0] in ("var", "conv", "len", "idx", "call", "issome", "enum", "none", "some", "blk", "text", "clone", "empty", "has", "byte", "field", "items", "const", "hard") or (e[0] == "lit" and not s.startswith("-")) else f"({s})"


def show(e):
    k = e[0]
    if k == "lit": return ("true" if e[2] else "false") if e[1] == "bool" else str(e[2]) + (e[1] if len(e) > 3 else "")
    if k == "const": return f"Z_{e[1]}_{e[2]}"
    if k == "hard": return f"z_call_{e[2]}({show(e[3])}, |q: {e[2]}| q)" if e[1] == "call" else f"z_early_{e[2]}({show(e[3])})"
    if k == "lend": return "mut " + ".".join([e[1]] + [n for n, _ in e[2]])
    if k == "mv": return "move " + show(e[1])
    if k == "items": return "[" + ", ".join(map(show, e[2])) + "]"
    if k == "var": return e[1]
    if k in ("bin", "cmp"): return f"{atom(e[2])} {e[1]} {atom(e[3])}"
    if k == "and": return f"{atom(e[1])} && {atom(e[2])}"
    if k == "or": return f"{atom(e[1])} || {atom(e[2])}"
    if k == "not": return "!" + atom(e[1])
    if k == "neg": return "-" + atom(e[1])
    if k == "text": return f'"{e[1]}"'
    if k == "empty": return f"{atom(e[1])}.is_empty()"
    if k == "has": return f"{atom(e[2])}.{e[1]}({show(e[3])})"
    if k == "byte": return f"{atom(e[1])}.byte({show(e[2])})"
    if k == "field": return f"{atom(e[1])}.{e[2]}"
    if k == "new" and e[1][0] == "(": return "(" + ", ".join(map(show, e[2])) + ")"
    if k == "new": return f"{e[1]} {{ " + ", ".join(f"{n}: {show(a)}" for (n, _), a in zip(STRUCTS[e[1]], e[2])) + " }"
    if k == "upd": return f"{e[1]} {{ {STRUCTS[e[1]][e[2]][0]}: {show(e[3])}, ..{atom(e[4])} }}"
    if k == "make":
        v, fs = ENUMS[e[1]][e[2]]
        if len(fs) < 2: return f".{v}" + (f"({show(e[3][0])})" if fs else "")
        return f"{e[1]}.{v} {{ " + ", ".join(f"{n}: {show(a)}" for (n, _), a in zip(fs, e[3])) + " }"
    if k == "pat":
        names = [q[1] if q[0] == "bind" else str(q[2]) if q[0] == "lit" else "_" for q in e[3]]
        if len(names) < 2: return f".{e[2]}" + "".join(f"({n})" for n in names)
        fs = next(fs for v, fs in ENUMS[e[1]] if v == e[2])
        return f".{e[2]} {{ " + ", ".join(f"{f}: {n}" for (f, _), n in zip(fs, names)) + " }"
    if k == "is": return f"{atom(e[1])} is {show(e[2])}"
    if k == "chain": return " else ".join(f"if {show(c)} {{ {show(x)} }}" for c, x in e[1]) + f" else {{ {show(e[2])} }}"
    if k == "mfields": return f"match {atom(e[1])} {{ " + "".join(f"{show(p) if p else '_'}{' if ' + show(g) if g else ''} => {show(x)}, " for p, g, x in e[2]) + "}"
    if k == "conv": return f"{atom(e[2])}.to_{e[1]}()"
    if k == "ife": return f"if {show(e[1])} {{ {show(e[2])} }} else {{ {show(e[3])} }}"
    if k == "len": return f"{atom(e[1])}.len()"
    if k == "clone": return f"{atom(e[1])}.clone()"
    if k == "idx": return f"{atom(e[1])}[{show(e[2])}]"
    if k == "enum": return "." + CASES[e[1]]
    if k == "none": return ".None"
    if k == "some": return f".Some({show(e[1])})"
    if k == "issome": return f"{atom(e[1])}.is_{'some' if e[2] else 'none'}()"
    if k == "dflt": return f"{atom(e[1])} ?? {atom(e[2])}"
    if k == "try": return atom(e[1]) + "?"
    if k == "call": return f"{e[1]}({', '.join(show(a) for a in e[2])})"
    if k == "blk": return "{ " + block(e[1], e[2]) + " }"
    if k == "ifsome": return f"if {atom(e[1])} is .Some({e[2]}) {{ {show(e[3])} }} else {{ {show(e[4])} }}"
    if k == "mopt": return f"match {atom(e[1])} {{ .Some({e[2]}) if {show(e[3])} => {show(e[4])}, .Some({e[2]}) => {show(e[5])}, .None => {show(e[6])}, }}"
    if k == "mint": return f"match {atom(e[1])} {{ " + "".join(f"{' | '.join(map(str, l))} => {show(x)}, " for l, x in e[2]) + f"{e[3]} => {show(e[4])}, }}"
    if k == "menum": return f"match {atom(e[1])} {{ " + "".join(f".{CASES[i]} => {show(x)}, " for i, x in enumerate(e[2])) + "}"
    raise ValueError(k)


def stmt(s):
    k = s[0]
    if k == "let": return f"let {s[1]}{': ' + tyname(s[2]) if s[4] else ''} = {show(s[3])}"
    if k == "set": return f"{s[1]} {s[2] or ''}= {show(s[3])}"
    if k == "untie": return f"let ({', '.join(s[1])}) = {show(s[2])}"
    if k == "setf": return f"{s[1]}.{'.'.join(n for n, _ in s[2])} {s[3] or ''}= {show(s[4])}"
    if k == "letelse": return f"let {show(s[1])} = {atom(s[2])} else {{ {block(s[3])} }}"
    if k == "ifs": return " else ".join(f"if {show(c)} {{ {block(b)} }}" for c, b in s[1]) + (f" else {{ {block(s[2])} }}" if s[2] else "")
    if k == "if": return f"if {show(s[1])} {{ {block(s[2])} }}" + (f" else {{ {block(s[3])} }}" if s[3] else "")
    if k == "for": return f"for {s[2]} in {atom(s[4])}..{atom(s[5])} {{ {block([('assert', a) for a in s[6]] + s[7])} }}"
    if k == "each": return f"for {s[2]} in {show(s[3])} {{ {block(s[4])} }}"
    if k == "while": return f"while {show(s[2])} {{ {block([('assert', a) for a in s[3]] + s[4])} }}"
    if k == "assert": return f"assert {show(s[1])}"
    if k == "push": return f"{s[1]}.push({show(s[2])})"
    if k == "setidx": return f"{s[1]}[{show(s[2])}] = {show(s[3])}"
    if k == "ret": return f"return {show(s[1])}"
    if k == "fail": return "fail Oops { code: 1 }"
    return k


def block(body, tail=None):
    lines = [stmt(s) for s in body] + ([show(tail)] if tail is not None else [])
    for i in range(len(lines) - 1):
        # Else the next line could read as a call or a subtraction.
        if lines[i + 1][0] in "(-[{": lines[i] += ";"
    return "\n    ".join(lines)


class Fn:
    """`reqs`, `enss` and the body are trees, or plain text for hand-written functions."""

    def __init__(self, name, params, ret, fails=False, reqs=(), enss=(), body=(), tail=None, text=None):
        self.name, self.params, self.ret, self.fails = name, params, ret, fails
        self.reqs, self.enss, self.body, self.tail, self.text = list(reqs), list(enss), list(body), tail, text
        self.loops, self.calls, self.recursive = False, set(), False
        self.modes, self.wrap = {}, False
        self.where = {}      # the limits of a parameter that is written with a refined type

    def needs(self):
        """All that an input must meet: the limits of its types, then `requires`."""
        return [("cmp", op, ("var", p), ("lit", dict(self.params)[p], v)) for p, w in self.where.items() for op, v in zip((">=", "<="), w)] + self.reqs

    def limited(self, p, t): return f"Lim_{t}_{self.where[p][0]}_{self.where[p][1]}".replace("-", "m")
    def clause(self, c): return c if isinstance(c, str) else show(c)
    def heads(self, modes=False): return ", ".join((self.modes[p] + " " if modes and p in self.modes else "") + f"{p}: {self.limited(p, t) if modes and p in self.where else tyname(t)}" for p, t in self.params)
    def lasting(self): return [q for q in self.params if self.modes.get(q[0]) != "move"]

    def source(self):
        out = "@overflow(wrap)\n" * self.wrap + f"fn {self.name}({self.heads(True)}) -> {tyname(self.ret)}" + (" fails { Oops }" if self.fails else "") + "\n"
        for c in map(self.clause, self.reqs): out += "    requires " + (f"({c})" if "{" in c else c) + "\n"
        for c in self.enss: out += f"    ensures {{ r => {self.clause(c)} }}\n"
        return out + "{\n    " + (self.text or block(self.body, self.tail)) + "\n}\n"


DECLS = "@derive(Copy, Eq)\nenum E { A, B, C }\nstruct Oops { code: u8 }\n"
for _n, _fs in [q for q in STRUCTS.items() if q[0][0] != "("]: DECLS += f"@derive(Copy, Eq)\nstruct {_n} {{ " + ", ".join(f"{f}: {t}" for f, t in _fs) + " }\n"
for _n, _vs in ENUMS.items(): DECLS += f"@derive(Copy, Eq)\nenum {_n} {{ " + ", ".join(v + (" { " + ", ".join(f"{f}: {t}" for f, t in fs) + " }" if fs else "") for v, fs in _vs) + " }\n"


def hard_parts():
    """Constants of every number type, some of which bprove can't follow, and calls that it can't follow either.

    Giving up on one of these must not lose a path of the code around it: that has made false contracts PROVED."""
    text = "".join(f"struct Z{i} {{ v: {'u64' if i == 0 else f'Z{i - 1}'} }}\n" for i in range(11))
    text += "fn z_deep() -> Z10 ensures { r => true } { " + "".join(f"Z{i} {{ v: " for i in reversed(range(11))) + "1" + " }" * 11 + " }\n"
    known = {}
    for ty in INTS:
        text += f"fn z_call_{ty}(x: {ty}, f: {ty} -> {ty}) -> {ty} {{ f(x) }}\n"
        text += f"fn z_early_{ty}(x: {ty}) -> {ty} {{ if x < 3 {{ return x }}\n    let _ = z_deep()\n    x }}\n"
        for i, (v, body) in enumerate([(7, "7"), (5, "{ let k: i64 = 7\n    match k { 0 => 1, 1 => 2, _ => 5, } }"), (3, "{ let _ = z_deep()\n    3 }"), (4, f"z_call_{ty}(3, |q: {ty}| q + 1)"),
                                       (6, f"{{ let s: {ty} = 0\n    for i in 0..4u64 {{ if i == 0 {{ continue }}\n    s += i.to_{ty}() }}\n    s }}" if ty != "u64" else "{ let s: u64 = 0\n    for i in 0..4u64 { s += i }\n    s }")]):
            text += f"const Z_{ty}_{i}: {ty} = {body}\n"
            known[ty, i] = v
    return text, known


HARD_TEXT, KNOWN = hard_parts()


def decls(fns):
    """What the functions `fns` lean on."""
    limits = {f.limited(p, t): (t, *f.where[p]) for f in fns for p, t in f.params if p in f.where}
    return DECLS + "".join(f"type {n} = {t} where self >= {lo} && self <= {hi}\n" for n, (t, lo, hi) in limits.items()) + HARD_TEXT * any(re.search(r"\bZ_|\bz_(call|early)_", f.source()) for f in fns)


def walk(x):
    """Every tree inside `x`."""
    if isinstance(x, tuple) and x and isinstance(x[0], str): yield x
    if isinstance(x, (tuple, list)):
        for part in x: yield from walk(part)


def has_lend(x): return any(q[0] == "lend" for q in walk(x))


def features(fn):
    """Which of the later features this function's own text uses."""
    text = fn.source()
    code = re.sub(r'"(\\.|[^"\\])*"', '""', text)
    marks = {"struct": r"\b[ST]\b", "struct `..` update": r", \.\.\w", "struct field write": r"\w\.[\w.]+ [-+]?= ", "enum with fields": r"\bF\b",
             "let .. else": r"let \.[^;\n]* else \{", "is with a name": r" is \.\w+(\(k\d|[^&|]*: k\d)", "str": r"\bstr\b", "f64": r"\bf64\b", "else if": r"\} else if "}
    out = [n for n, m in marks.items() if re.search(m, code)]
    if re.search(r'"[^"\n]*(\$\$|\\|[^\x00-\x7f])', text): out.append("literal with $$, an escape or non-ASCII")
    if fn.recursive: out.append("recursion")
    if fn.where: out.append("refined parameter")
    if re.search(r"\bZ_\w+_[1-4]\b", code): out.append("constant with a body")
    if "z_call_" in code or "z_early_" in code: out.append("code that is not followed")
    if any(re.search(r"\bZ_|\bz_", c) for c in map(fn.clause, fn.reqs)): out.append("constant in requires")
    marks = {"@overflow(wrap)": r"@overflow", "mut parameter": r"[(,] ?mut \w+: ", "move parameter": r"[(,] ?move \w+: ", "mut argument": r"[(,] ?mut [\w.]+[,)]",
             "array": r"\[[ui]\d+; \d\]", "tuple": r"\((u8, i8|bool, u64)\)", "typed literal": r"\b\d+[ui](8|16|32|64)\b"}
    out += [n for n, m in marks.items() if re.search(m, code)]
    if any(has_lend(q) for q in walk_stmts(fn.body) if q[0] in ("for", "each", "while")): out.append("mut argument in a loop")
    if any(has_lend(q) for q in walk(fn.body + [fn.tail]) if q[0] in ("try", "dflt") and q[1][0] == "call"): out.append("mut argument, failing call")
    return out


# ---------------------------------------------------------------- random functions

def nought(e):
    """Whether `e` is made of numbers alone and is 0: Blood refuses to divide by that, and accepts any other 0."""
    def plain(e): return e[0] == "lit" or e[0] == "bin" and plain(e[2]) and plain(e[3])
    try: return plain(e) and Interp([]).ex(e, [{}]) == 0
    except Trap: return False


class Gen:
    def __init__(self, rng, early=0.25, feats=None):
        """`early` is how often a loop body gets an extra `break` or `continue`; `feats` picks from FEATURES."""
        self.feats = [feats] if feats else rng.sample(FEATURES[:-2], rng.choice([0, 1, 1, 2, 2, 3]))
        self.r, self.fns, self.count, self.early, self.now, self.ruling = rng, [], 0, early, None, False

    def name(self, p):
        self.count += 1
        return f"{p}{self.count}"

    def p(self, x): return self.r.random() < x

    def inty(self): return self.r.choices(list(INTS), [30, 6, 3, 10, 26, 5, 3, 5])[0]

    def near(self, ty):
        lo, hi = lims(ty)
        pool = [0, 1, 2, 3, 4, 5, 7, 10, 16, 50, 100] + ([hi, hi - 1, hi // 2] if self.p(0.15) else [])
        if lo and self.p(0.4): pool = [-1, -2, -3, -5, -10, -100] + ([lo, lo + 1] if self.p(0.2) else [])
        return self.r.choice(pool)

    def lit(self, ty, nonzero=False):
        v = self.near(ty)
        v = v or 1 if nonzero else v
        return ("lit", ty, v, "typed") if "typed" in self.feats and self.p(0.5) else ("lit", ty, v)

    def of(self, ty): return [("var", n) for n, t, _ in self.vars if t == ty]

    def typed(self, ty):
        """A short expression whose type is plain from its names, or None."""
        pool = self.of(ty) * 3
        b, s = INTS[ty]
        for n, t, _ in self.vars:
            for e, u in leaves(("var", n), t):
                if u == ty and e[0] != "var": pool += [e] * (2 if e[0] == "field" else 1)
                elif INTS[u][0] < b and (s or not INTS[u][1]): pool.append(("conv", ty, e))
        return self.r.choice(pool) if pool else None

    def places(self, ty):
        """Everything of type `ty` that a call may be lent."""
        def inside(n, t, path):
            if t == ty: yield ("lend", n, path)
            for i, (f, u) in enumerate(STRUCTS.get(t, [])): yield from inside(n, u, path + [(f, i)])
        return [q for n, t, m in self.vars if m for q in inside(n, t, [])]

    def total(self, f):
        """Whether Blood can see that `f` always returns, as it wants for anything a contract calls."""
        return not (f.loops or f.fails or f.modes or re.search(r"assert |push|contains|clone|\"|\bwhile\b|\bz_call_", f.source())) and all(self.total(g) for g in self.fns if g.name in f.calls)

    def simple(self, ty):
        """A value of any type that names nothing."""
        r = self.r
        if ty in INTS: return self.lit(ty)
        if ty == "bool": return ("lit", "bool", self.p(0.5))
        if ty == "E": return ("enum", r.randrange(3))
        if ty == "f64": return ("lit", "f64", r.choice([0.0, 1.0, 0.5, -1.5, 3.25, 100.0]))
        if ty == "str": return ("text", *r.choice(TEXTS))
        if ty in STRUCTS: return ("new", ty, [self.simple(t) for _, t in STRUCTS[ty]])
        if ty in SIZES: return ("items", ty, [self.simple(ty[4:]) for _ in range(SIZES[ty])])
        if ty in ENUMS: return self.make(ty, self.simple)
        return ("none",)

    def make(self, ty, value):
        i = self.r.randrange(len(ENUMS[ty]))
        return ("make", ty, i, [value(t) for _, t in ENUMS[ty][i][1]])

    def pattern(self, ty, named=True):
        """(pattern, [(name, type)]) for an enum with fields or an Option."""
        r = self.r
        if ty.startswith("opt:"): v, fs, kind = "Some", [("value", ty[4:])], "opt"
        else: (v, fs), kind = r.choice(ENUMS[ty]), ty
        parts, got = [], []
        for _, t in fs:
            if named and self.p(0.85):
                n = self.name("k")
                parts.append(("bind", n))
                got.append((n, t, False))
            elif self.p(0.4): parts.append(self.lit(t))
            else: parts.append(("any",))
        return ("pat", kind, v, parts), got

    def cond_is(self):
        """(condition, names it binds), with `is` when something can be taken apart."""
        pool = [(n, t) for n, t, _ in self.vars if t in ENUMS or t.startswith("opt:")]
        if not pool or self.p(0.2): return self.cond(1), []
        n, t = self.r.choice(pool)
        pat, got = self.pattern(t)
        c = ("is", ("var", n), pat)
        if got and self.p(0.5):
            was = list(self.vars)
            self.vars += got
            # The bound name itself, so that the guard says something about it.
            x = self.r.choice(got)
            c = ("and", c, ("cmp", self.r.choice(["<", "<=", ">", ">=", "!=", "=="]), ("var", x[0]), self.lit(x[1])))
            self.vars = was
        return c, got

    def chain(self, make, last):
        arms = []
        for _ in range(self.r.randint(2, 3)):
            c, got = self.cond_is()
            was = list(self.vars)
            self.vars += got
            arms.append((c, make()))
            self.vars = was
        return arms, last()

    def hard(self, ty, d):
        """A constant, or `x` through code that bprove can't follow. Contracts only get constants."""
        if self.ruling or self.p(0.6): return ("const", ty, self.r.randrange(5))
        return ("hard", self.r.choice(["call", "early"]), ty, self.ex(ty, d - 1))

    def ex(self, ty, d):
        r = self.r
        if ty in INTS and "hard" in self.feats and self.p(0.12): return self.hard(ty, d)
        if ty.startswith("vec:"): return ("clone", r.choice(self.of(ty)))
        if ty in STRUCTS or ty in ENUMS or ty in SIZES or ty in ("str", "f64"):
            vs = [("clone", v) if ty == "str" else v for v in self.of(ty)]
            pool = vs * 3 + [self.simple(ty)]
            if d <= 0: return r.choice(pool)
            if "chain" in self.feats and self.p(0.2): return ("chain", *self.chain(lambda: self.ex(ty, d - 1), lambda: self.ex(ty, d - 1)))
            pool += [("ife", self.cond(d - 1), self.ex(ty, d - 1), self.ex(ty, d - 1))] * 2
            c = self.call(ty, d)
            if c: pool += [c] * 4
            if ty in SIZES: pool += [("items", ty, [self.ex(ty[4:], d - 1) for _ in range(SIZES[ty])])] * 3
            if ty in STRUCTS:
                fs = STRUCTS[ty]
                i = r.randrange(len(fs))
                pool += [("new", ty, [self.ex(t, d - 1) for _, t in fs])] * 3
                if ty[0] != "(": pool += [("upd", ty, i, self.ex(fs[i][1], d - 1), v) for v in self.of(ty)] * 3
                pool += [("field", v, "s", 0) for v in self.of("T") if ty == "S"]
            if ty in ENUMS: pool += [self.make(ty, lambda t: self.ex(t, d - 1)) for _ in range(3)] + ([self.takes_apart(ty, d)] * 2 if vs else [])
            if ty == "f64" and vs: pool += [("bin", r.choice("+-*/"), r.choice(vs), self.ex(ty, d - 1), "f64")] * 3 + [("neg", r.choice(vs), "f64")]
            return r.choice(pool)
        if ty == "bool": return self.cond(d)
        if ty == "E":
            pool = self.of("E") * 2 + [("enum", r.randrange(3))]
            if d > 0: pool.append(("ife", self.cond(d - 1), self.ex(ty, d - 1), self.ex(ty, d - 1)))
            return r.choice(pool)
        if ty.startswith("opt:"):
            pool = self.of(ty) * 2 + [("none",), ("some", self.ex(ty[4:], d - 1)), ("some", self.ex(ty[4:], d - 1))]
            if d > 0: pool += [("ife", self.cond(d - 1), self.ex(ty, d - 1), self.ex(ty, d - 1))] * 2
            return r.choice(pool)
        x = self.typed(ty)
        if x is None or self.p(0.08): return self.call(ty, d) or self.lit(ty)
        if d <= 0 or self.p(0.2 if d < 2 else 0.05): return x
        bits, signed = INTS[ty]
        k = r.choices(["op", "guard", "div", "bit", "shift", "ife", "call", "idx", "dflt", "match", "neg", "blk", "chain", "byte"],
                      [24, 16, 14, 7, 6, 14, 28 if "mut" in self.feats else 10, 20 if self.of("arr:" + ty) else 6, 5, 25 if self.of("F") else 9, 3 if signed else 0, 3, 25 if "chain" in self.feats else 0, 20 if ty == "u8" and self.of("str") else 0])[0]
        if k == "chain": return ("chain", *self.chain(lambda: self.ex(ty, d - 1), lambda: self.ex(ty, d - 1)))
        if k == "byte":
            v, i = r.choice(self.of("str")), self.typed("u64") if self.p(0.7) else ("lit", "u64", r.randrange(3))
            return ("byte", v, i) if self.p(0.3) else ("ife", ("cmp", "<", i, ("len", v)), ("byte", v, i), self.lit(ty))
        if k == "guard":
            y = self.other(x, ty, d - 1)
            c = self.lit(ty)
            return r.choice([
                ("ife", ("cmp", "<=", x, y), ("bin", "-", y, x, ty), ("bin", "-", x, y, ty)) if not signed or self.p(0.2) else ("ife", ("cmp", "<", x, c), y, x),
                ("ife", ("cmp", r.choice(["<", "<="]), x, c), ("bin", "+", x, self.lit(ty), ty), c),
                ("ife", ("cmp", r.choice([">", ">="]), x, c), ("bin", "-", x, c, ty), y),
                ("ife", ("cmp", r.choice(["<", ">"]), x, y), x, y)])
        if k == "div":
            y = self.lit(ty, True) if self.p(0.75) else self.ex(ty, d - 1)
            if nought(y): y = ("lit", ty, 1)
            return ("bin", r.choice("/%"), x if self.p(0.6) else self.arithy(ty, d - 1), y, ty)
        if k == "bit": return ("bin", r.choice("&|^"), x, self.ex(ty, d - 1), ty)
        if k == "shift":
            n = ("lit", "u8", r.choice([0, 1, 2, 3, bits - 1, bits - 1, bits])) if signed or self.p(0.6) else ("bin", "%", x, ("lit", ty, bits), ty)
            return ("bin", r.choice(["<<", ">>", ">>"]), x, n, ty)
        if k == "ife": return ("ife", self.cond(d - 1), self.ex(ty, d - 1), self.ex(ty, d - 1))
        if k == "call": return self.call(ty, d) or x
        if k == "neg": return ("neg", x, ty)
        if k == "idx":
            vs = self.of("vec:" + ty) + self.of("arr:" + ty) * 2
            if vs:
                v = r.choice(vs)
                i = self.typed("u64")
                if self.p(0.3): return ("idx", v, i)
                return ("ife", ("cmp", "<", i, ("len", v)), ("idx", v, i), self.lit(ty))
        if k == "dflt" and self.of("opt:" + ty): return ("dflt", r.choice(self.of("opt:" + ty)), self.ex(ty, d - 1))
        if k == "match": return self.match(ty, d) or x
        if k == "blk":
            ms = [n for n, t, m in self.vars if m and t == ty]
            if ms:
                # Changes a name in the middle of an expression: order of evaluation matters.
                n = r.choice(ms)
                inner = ("blk", [("set", n, None, self.ex(ty, 0), ty)], ("var", n))
                return ("bin", r.choice("+-&|"), *r.sample([("var", n), inner], 2), ty)
        return self.arithy(ty, d - 1)

    def arithy(self, ty, d):
        x = self.typed(ty)
        if x is None: return self.lit(ty)
        return ("bin", self.r.choice("++--*"), x, self.lit(ty) if self.p(0.4) else self.other(x, ty, d - 1), ty)

    def other(self, x, ty, d):
        """An expression that is not simply `x` again."""
        for _ in range(4):
            y = self.ex(ty, d)
            if y != x: return y
        return self.lit(ty)

    def takes_apart(self, ty, d):
        """`match` on an enum with fields, one arm per variant or a last `_`, some with guards."""
        arms = []
        order = self.r.sample(range(3), 3)
        for i in order:
            v, fs = ENUMS["F"][i]
            for guarded in ([True, False] if fs and self.p(0.35) else [False]):
                ns = [self.name("k") for _ in fs]
                was = list(self.vars)
                self.vars += [(n, t, False) for n, (_, t) in zip(ns, fs)]
                guard = ("cmp", self.r.choice(["<", ">", "=="]), ("var", ns[0]), self.lit(fs[0][1])) if guarded else None
                arms.append((("pat", "F", v, [("bind", n) for n in ns]), guard, self.ex(ty, d - 1)))
                self.vars = was
            if i != order[-1] and self.p(0.15):
                arms.append((None, None, self.ex(ty, d - 1)))
                break
        return ("mfields", self.r.choice(self.of("F")), arms)

    def match(self, ty, d):
        r = self.r
        if self.of("F") and self.p(0.7): return self.takes_apart(ty, d)
        opts = [(n, t) for n, t, _ in self.vars if t.startswith("opt:")]
        kinds = [k for k, ok in (("menum", self.of("E")), ("opt", opts), ("mint", True)) if ok]
        k = r.choice(kinds)
        if k == "menum": return ("menum", r.choice(self.of("E")), [self.ex(ty, d - 1) for _ in range(3)])
        n = self.name("k")
        if k == "opt":
            o, t = r.choice(opts)
            other = self.ex(ty, d - 1)
            self.vars.append((n, t[4:], False))
            a, b, g = self.ex(ty, d - 1), self.ex(ty, d - 1), self.cond(0)
            self.vars.pop()
            return ("ifsome", ("var", o), n, a, other) if self.p(0.5) else ("mopt", ("var", o), n, g, a, b, other)
        t = r.choice([t for _, t, _ in self.vars if t in INTS] or [None])
        if t is None: return None
        x = self.typed(t)
        lits = r.sample(sorted({0, 1, 2, 3, 5, lims(t)[1]} | ({-1, lims(t)[0]} if lims(t)[0] else set())), 3)
        arms = [([lits[0]], self.ex(ty, d - 1)), (lits[1:], self.ex(ty, d - 1))][:r.randint(1, 2)]
        self.vars.append((n, t, False))
        last = self.ex(ty, d - 1)
        self.vars.pop()
        return ("mint", x, arms, n, last)

    def call(self, ty, d, only=None):
        fs = [f for f in self.fns if f.ret in (ty, "opt:" + ty) and not (f.loops and self.inloop) and not (self.ruling and not self.total(f))]
        if only: fs = [f for f in fs if f is only]
        if not fs or d < 0: return None
        f = self.r.choice(fs)
        args, lent = [], set()
        for n, t in f.params:
            mode = f.modes.get(n)
            if mode == "mut":
                pool = [q for q in self.places(t) if q[1] not in lent]
                if not pool: return None
                args.append(self.r.choice(pool))
                lent.add(args[-1][1])
            elif t.startswith("vec:"):
                if not self.of(t): return None
                v = self.r.choice(self.of(t))
                args.append(("mv", ("clone", v)) if mode else v)
            else:
                e = self.ex(t, min(d - 1, 1))
                args.append(("mv", ("clone", e) if e[0] == "var" and t == "str" else e) if mode else e)
        # Blood takes no new `.Some(..)` or `.Num(..)` in a contract.
        if self.ruling and any(q[0] == "some" or q[0] == "make" and q[3] for a in args for q in walk(a)): return None
        # A view of a list or text can't be passed next to a `mut` of the same variable; numbers are copied.
        big = {n for n, t, _ in self.vars if t not in INTS and t != "bool"}
        if any(q[0] == "var" and q[1] in lent & big for a in args for q in walk(a)) or len([q for a in args for q in walk(a) if q[0] == "lend"]) != len(lent): return None
        self.called.add(f.name)
        c = ("call", f.name, args, f.ret)
        if f.ret != ty: return None if f.fails else ("dflt", c, self.simple(ty))
        if not f.fails: return c
        return ("try", c) if self.fails and self.p(0.6) else ("dflt", c, self.simple(ty))

    def cond(self, d):
        r = self.r
        ints = [t for _, t, _ in self.vars if t in INTS]
        if "hard" in self.feats and ints and self.p(0.2):
            # Several ways through one clause, one of them past something that can't be followed.
            t = r.choice(ints)
            return (r.choice(["or", "or", "and"]), ("cmp", r.choice(["<", ">", ">="]), self.typed(t), self.lit(t)), ("cmp", r.choice([">", "<", "!="]), self.hard(t, 0), self.lit(t)))
        if d > 0 and self.p(0.3):
            return (r.choice(["and", "or"]), self.cond(d - 1), self.cond(d - 1))
        pool = self.of("bool") + [("not", b) for b in self.of("bool")]
        pool += [("issome", ("var", n), r.random() < 0.5) for n, t, _ in self.vars if t.startswith("opt:")]
        pool += [("field", v, "b", 2) for v in self.of("T")]
        for v in self.of("F"): pool += [("is", v, self.pattern("F", False)[0])] * 2 + [("cmp", r.choice(["==", "!="]), v, r.choice(self.of("F")) if self.ruling else self.ex("F", 0))]
        for t in ("S", "T"): pool += [("cmp", r.choice(["==", "!="]), v, w) for v in self.of(t) for w in self.of(t) if v < w]
        for v in self.of("f64"): pool += [("cmp", r.choice(["==", "!=", "<", "<=", ">", ">="]), v, self.ex("f64", 0) if self.p(0.6) else self.simple("f64"))] * 2
        for v in self.of("str"): pool += [("empty", v), ("has", r.choice(["starts_with", "ends_with"] + ["contains"] * (not self.ruling)), v, self.simple("str")), ("cmp", r.choice(["==", "!="]), v, self.simple("str"))]
        pool += [("cmp", r.choice(["==", "!="]), e, ("enum", r.randrange(3))) for e in self.of("E")]
        for t in sorted({t for _, t, _ in self.vars if t in INTS}):
            x = self.typed(t)
            pool += [("cmp", r.choice(["==", "!=", "<", "<=", ">", ">=", "<", ">"]), x, self.lit(t) if self.p(0.5) else self.other(x, t, d - 1))] * 3
        return r.choice(pool) if pool else ("lit", "bool", self.p(0.5))

    # -- statements

    def scoped(self, f):
        was = list(self.vars)
        out = f()
        self.vars = was
        return out

    def new(self, ty, value, typed=True, shadow=True):
        n = self.name("t")
        if shadow and self.p(0.04) and any(m for _, _, m in self.vars): n = self.r.choice([n for n, _, m in self.vars if m])
        self.vars = [v for v in self.vars if v[0] != n] + [(n, ty, True)]
        return ("let", n, ty, value, typed)

    def change(self, d):
        ms = [(n, t) for n, t, m in self.vars if m]
        if not ms: return None
        n, t = self.r.choice(ms)
        if t in STRUCTS and self.p(0.75):
            path, u = [], t
            while u in STRUCTS:
                i = self.r.randrange(len(STRUCTS[u]))
                path.append((STRUCTS[u][i][0], i))
                u = STRUCTS[u][i][1]
            return ("setf", n, path, self.r.choice("+-") if u in INTS and self.p(0.4) else None, self.ex(u, d), u)
        if t == "str" and self.p(0.7): return ("push", n, self.r.choice([v for v in self.of("str") if v[1] != n]) if self.p(0.2) and len(self.of("str")) > 1 and not self.inloop else self.simple("str"))
        if listed(t):
            if self.p(0.7) and t not in SIZES: return ("push", n, self.ex(t[4:], d))
            i = self.typed("u64")
            return ("if", ("cmp", "<", i, ("len", ("var", n))), [("setidx", n, i, self.ex(t[4:], d))], [])
        if t in INTS and self.p(0.6): return ("set", n, self.r.choice("++-"), self.lit(t, True) if self.p(0.7) else self.typed(t), t)
        return ("set", n, None, self.ex(t, d), t)

    def stmts(self, n, d):
        out = []
        for _ in range(n):
            s = self.one(d)
            out += s
            if s and s[-1][0] in ("ret", "break", "continue", "fail"): break
        return out

    def one(self, d):
        r = self.r
        k = r.choices(["let", "set", "if", "loop", "ret", "assert", "vec", "ifs", "letelse", "local", "untie", "lend"],
                      [30, 25, 18, 22 if d > 1 else 4, 5, 3, 7, 25 if "chain" in self.feats else 0, 40 if self.of("F") else 5 if "chain" in self.feats else 0,
                       40 if any(t in STRUCTS or t in SIZES or t in ("str", "f64") for _, t, _ in self.vars) else 0,
                       25 if any(t[0] == "(" for _, t, _ in self.vars) else 0, (120 if self.inloop else 45) if any("mut" in f.modes.values() for f in self.fns) else 0])[0]
        if k == "lend":
            f = r.choice([f for f in self.fns if "mut" in f.modes.values() and not (f.loops and self.inloop)] or [f for f in self.fns if "mut" in f.modes.values()])
            out = []
            for n, t in f.params:
                if f.modes.get(n) == "mut" and not self.places(t):
                    if t.startswith("vec:") and not self.of(t): return out
                    out.append(self.new(t, self.ex(t, 1)))
            c = self.call(f.ret, 1, f)
            return out + [self.new(f.ret, c)] if c else out
        if k == "untie":
            pool = [(n, t) for n, t, _ in self.vars if t[0] == "("]
            if not pool: return []
            n, t = r.choice(pool)
            ns = [self.name("k") for _ in STRUCTS[t]]
            self.vars += [(m, u, True) for m, (_, u) in zip(ns, STRUCTS[t])]
            return [("untie", ns, ("var", n))]
        if k == "local":
            t = r.choice([t for _, t, _ in self.vars if t in STRUCTS or t in SIZES or t in ("str", "f64")])
            out = [self.new(t, self.ex(t, 1))]
            return out + [("setf", out[0][1], [(STRUCTS[t][0][0], 0)], None, self.ex(STRUCTS[t][0][1], 1), STRUCTS[t][0][1])] if t in STRUCTS and self.p(0.5) else out
        if k == "letelse":
            pool = [(n, t) for n, t, _ in self.vars if t in ENUMS or t.startswith("opt:")]
            if not pool: return []
            n, t = r.choice(pool)
            pat, got = self.pattern(t)
            leave = [("fail",) if self.fails and self.p(0.5) else (r.choice(["break", "continue"]),) if self.inloop and self.p(0.5) else ("ret", self.ex(self.ret, 1))]
            if not got: return []
            self.vars += got
            return [("letelse", pat, ("var", n), leave)]
        if k == "ifs":
            arms, last = self.chain(lambda: self.scoped(lambda: self.stmts(1, 0)), lambda: self.scoped(lambda: self.stmts(1, 0)) if self.p(0.6) else [])
            return [("ifs", arms, last)] if any(b for _, b in arms) else []
        if k == "let":
            t = r.choice([t for _, t, _ in self.vars if not t.startswith("vec:")] + [self.inty()])
            e = self.ex(t, 2)
            return [self.new(t, e, e[0] != "var" or t in ("E",) or self.p(0.5))]
        if k == "vec":
            vs = [(n, t) for n, t, _ in self.vars if t.startswith("vec:")]
            if not vs: return []
            n, t = r.choice(vs)
            return [self.new(t, ("clone", ("var", n)))]
        if k == "assert": return [("assert", self.cond(0))] if self.p(0.3) else []
        if k == "if":
            c = self.cond(1)
            a = self.scoped(lambda: self.stmts(1, d - 1))
            b = self.scoped(lambda: self.stmts(1, d - 1)) if self.p(0.4) else []
            return [("if", c, a, b)] if a else []
        if k == "ret":
            leave = ("fail",) if self.fails and self.p(0.5) else ("ret", self.ex(self.ret, 1))
            return [("if", self.cond(1), [leave], [])]
        if k == "loop" and self.inloop < (2 if self.p(0.1) else 1): return self.loop(d)
        s = self.change(1)
        return [s] if s else []

    def loop(self, d):
        """Bounds stay small by construction, so a native run that does not come back means something."""
        r = self.r
        self.loops = True
        # The bound is chosen before the new names, so none of them may shadow it (shadow=False).
        small = [(n, t) for n, t, _ in self.vars if t in ("u8", "i8")] + [(n, t) for n, t, _ in self.vars if t in ("u16", "i16")][:1]
        wide = [(n, t) for n, t, _ in self.vars if t in ("u32", "u64")]
        lens = [n for n, t, m in self.vars if (listed(t) or t == "str") and not m]
        vecs = [n for n, t, m in self.vars if listed(t) and not m]
        pick = r.choice(["small"] * 3 * bool(small) + ["wide"] * bool(wide) + ["len"] * 2 * bool(lens) or ["none"])
        if pick == "none": return []
        if pick == "small":
            n, ty = r.choice(small)
            hi = ("var", n)
        elif pick == "wide":
            n, ty = r.choice(wide)
            hi = ("bin", "%", ("var", n), ("lit", ty, 20), ty)
        else: ty, hi = "u64", ("len", ("var", r.choice(lens)))
        out, was = [], list(self.vars)
        form = r.choices(["for", "each", "down", "up", "meet"], [40, 12 if vecs else 0, 20, 15, 13])[0]
        acc = ty if self.p(0.75) else self.inty()
        if self.p(0.85): out.append(self.new(acc, ("lit", acc, r.choice([0, 0, 0, 1, 2])), shadow=False))
        if self.p(0.12): out.append(self.new("bool", ("lit", "bool", self.p(0.5)), shadow=False))
        # With the function's name: a loop of a called function must not be taken for one of this one.
        id = f"{self.now.name}.{self.name('L')}"
        self.inloop += 1

        def inside(more, extra=()):
            self.vars += more
            # Chosen before the body: it may land above a `let` of the body, whose name it must not use.
            leave = self.cond(0)
            b = self.stmts(r.randint(1, 2), d - 1)
            # Nor may it land below a `let` that gives one of its names another meaning.
            used = {q[1] for q in walk(leave) if q[0] in ("var", "lend")}
            last = next((i for i, q in enumerate(b) if q[0] == "let" and q[1] in used), len(b))
            if self.p(self.early): b.insert(r.randrange(last + 1), ("if", leave, [(r.choice(["break", "break", "continue"]),)], []))
            return b
        if form == "each":
            v = r.choice(vecs)
            t = next(t for n, t, _ in self.vars if n == v)[4:]
            x = self.name("x")
            out.append(("each", id, x, ("var", v), self.scoped(lambda: inside([(x, t, False)]))))
        elif form == "for":
            i = self.name("i")
            lo = ("lit", ty, r.choice([0, 0, 0, 1, 3] + [-5] * (lims(ty)[0] < 0)))
            out.append(("for", id, i, ty, lo, hi, [], self.scoped(lambda: inside([(i, ty, False)]))))
        else:
            step = r.choice([1, 1, 1, 2, 3])
            a = self.new(ty, hi, shadow=False)
            out.append(a)
            x = ("var", a[1])
            keep = [v for v in self.vars if v[0] != a[1]]
            hidden = [(a[1], ty, False)]
            if form == "down":
                stop = ("lit", ty, step - 1 + r.choice([0, 0, 1, 5]) - self.p(0.05) * 1 if step > 1 else r.choice([0, 0, 1, 5]))
                c, move = ("cmp", ">", x, stop), [("set", a[1], "-", ("lit", ty, step), ty)]
            else:
                b = self.new(ty, ("lit", ty, r.choice([0, 0, 1])), shadow=False)
                if b[1] == a[1]:
                    self.vars = was
                    return self.end_loop([])
                out.append(b)
                y = ("var", b[1])
                keep = [v for v in keep if v[0] != b[1]]
                hidden.append((b[1], ty, False))
                c = ("cmp", "!=" if self.p(0.1) else "<", y, x)
                up, down = ("set", b[1], "+", ("lit", ty, step if form == "up" else 1), ty), ("set", a[1], "-", ("lit", ty, 1), ty)
                if form == "up": move = [up]
                else:
                    self.vars = keep + hidden
                    move = [("if", self.cond(0), [up], [down] if self.p(0.95) else [])]
            self.vars = keep + hidden
            body = self.scoped(lambda: inside([]))
            out.append(("while", id, c, [], body + move if self.p(0.7) else move + body))
        return self.end_loop(out)

    def end_loop(self, out):
        self.inloop -= 1
        return out

    # -- whole functions and their contracts

    def function(self, name):
        while True:
            r = self.r
            self.count, self.inloop, self.loops, self.called = 0, 0, False, set()
            tys = []
            for _ in range(r.choices([1, 2, 3], [35, 50, 15])[0]):
                tys.append(tys[0] if tys and tys[0] in INTS and self.p(0.55) else
                           r.choices([self.inty(), "bool", "E", "opt:" + self.r.choice(["u8", "i8"]), "vec:" + self.r.choice(["u8", "i8", "u16"])], [76, 5, 6, 6, 9])[0])
            mine = [t for f, ts in (("struct", ["S", "S", "T"]), ("fields", ["F"]), ("chain", ["F", "opt:u8"]), ("str", ["str"]), ("f64", ["f64"]), ("array", list(SIZES)), ("tuple", ["(u8, i8)", "(u8, i8)", "(bool, u64)"])) if f in self.feats for t in ts]
            if mine and self.p(0.75): tys[r.randrange(len(tys))] = r.choice(mine)
            again = "rec" in self.feats and self.p(0.6)
            if again: tys[0] = r.choice(["u8", "u8", "u8", "i8", "u32", "u64"])
            params = [("abc"[i], t) for i, t in enumerate(tys)]
            self.vars = [(n, t, False) for n, t in params]
            ints = [t for t in tys if t in INTS] or ["u8"]
            self.ret = r.choices([r.choice(ints), "u64" if any(t.startswith("vec") for t in tys) else {"u8": "u16", "i8": "i32", "u16": "u64"}.get(ints[0], ints[0]), "bool", "E", "opt:" + r.choice(["u8", "i8"])], [70, 8, 10, 3, 8])[0]
            if mine and self.p(0.4): self.ret = r.choice(mine)
            self.fails = self.p(0.3 if "mut" in self.feats else 0.12) and not again
            fn = self.now = Fn(name, params, self.ret, self.fails)
            fn.wrap = "wrap" in self.feats and self.p(0.65)
            if "mut" in self.feats:
                for n, _ in params[again:]:
                    if self.p(0.55): fn.modes[n] = r.choice(["mut", "mut", "mut", "move"])
            self.vars = [(n, t, n in fn.modes) for n, t in params]
            fn.body = self.stmts(r.choice([0, 1, 1, 2, 2, 3]), 2)
            if self.fails and self.p(0.7): fn.body.insert(0, ("if", self.scoped(lambda: self.param_cond(params)), [("fail",)], []))
            same = [("clone", ("var", n)) if t == "str" else ("var", n) for n, t, m in self.vars if t == self.ret and m]
            fn.tail = r.choice(same) if same and self.p(0.75) else self.ex(self.ret, 2)
            if again:
                fn.recursive = self.loops = True
                fn.tail = self.recursive(fn)
            fn.loops, fn.calls = self.loops, set(self.called)
            if len(show(fn.tail)) + len(block(fn.body)) > 600 or self.p(0.95) and branches(fn) > 7: continue
            check_names(fn)
            if fn.modes and not again: self.vars = []
            # Blood wants to see that whatever a contract calls ends, so only functions without loops there.
            self.ruling, self.called = True, set()
            ok = self.contracts(fn)
            self.ruling = False
            if ok:
                check_names(fn)
                fn.calls |= {c for c in self.called if re.search(rf"\b{c}\(", fn.source())}
                self.fns.append(fn)
                self.now = None
                if again and self.p(0.3): self.through_another(fn)
                return fn

    def recursive(self, fn):
        """A tail that calls `fn` itself once: mostly on something smaller, sometimes never ending."""
        r, (n, ty) = self.r, fn.params[0]
        x, one = ("var", n), ("lit", ty, 1)
        form = r.choices(["half", "down", "same", "round", "up"], [35, 45 if ty in ("u8", "i8") else 0, 7, 7, 6])[0]
        step = {"half": ("bin", "/", x, ("lit", ty, 2), ty), "down": ("bin", "-", x, one, ty), "same": x, "round": ("bin", "%", x, ("lit", ty, 7), ty), "up": ("bin", "+", x, one, ty)}[form]
        self.vars = [(m, t, False) for m, t in fn.params]
        me = ("call", fn.name, [step] + [self.hand_on(fn, m, t, self.p(0.7)) for m, t in fn.params[1:]], fn.ret)
        self.called.add(fn.name)
        if fn.ret in INTS and self.p(0.6): me = ("bin", r.choice("++-"), me, self.lit(fn.ret, True), fn.ret) if self.p(0.6) else ("ife", ("cmp", "<", x, self.lit(ty)), me, self.ex(fn.ret, 0))
        return ("ife", ("cmp", "<=" if ty[0] == "i" else r.choice(["==", "<=", "<"]), x, ("lit", ty, r.choice([0, 0, 0, 1, 2]))), self.ex(fn.ret, 0), me)

    def hand_on(self, fn, n, t, same=True):
        """Parameter `n` as an argument for a call with the same parameters."""
        mode = fn.modes.get(n)
        if mode == "mut": return ("lend", n, [])
        e = ("clone", ("var", n)) if t == "str" or mode and t.startswith("vec:") else ("var", n) if same or t.startswith("vec:") else self.ex(t, 0)
        return ("mv", e) if mode else e

    def through_another(self, fn):
        """Make `fn` reach itself through a second function."""
        other = Fn(fn.name + "w", fn.params, fn.ret, False, fn.reqs, fn.enss, [], ("call", fn.name, [self.hand_on(fn, n, t) for n, t in fn.params], fn.ret))
        other.modes = fn.modes
        other.recursive = other.loops = True
        other.calls = {fn.name}

        def turn(x):
            if isinstance(x, tuple) and x[:2] == ("call", fn.name): return ("call", other.name, *map(turn, x[2:]))
            return type(x)(map(turn, x)) if isinstance(x, (tuple, list)) else x
        fn.tail = turn(fn.tail)
        fn.calls = (fn.calls - {fn.name}) | {other.name}
        self.fns.append(other)

    def param_cond(self, params):
        self.vars = [(n, t, False) for n, t in params]
        return self.cond(0)

    def run(self, fn, x, rec=None):
        try:
            it = Interp(self.fns + [fn], rec)
            v = it.call(fn, [list(q) if isinstance(q, list) else q for q in x])
            return ("ok", v, {n: it.after[n] for n, _ in fn.lasting()})
        except Failed: return ("fail",)
        except Trap: return ("trap",)
        except Hang: return ("hang",)

    def true_on(self, c, envs):
        """Which of `envs` make `c` true; a trap counts as false."""
        out = []
        for e in envs:
            try: out.append(bool(Interp(self.fns).ex(c, [e])))
            except (Trap, Failed, Hang): out.append(False)
        return out

    def contracts(self, fn):
        r, names = self.r, [p for p, _ in fn.params]
        xs = inputs(fn, r, 220, exhaustive=False)
        envs = [dict(zip(names, x)) for x in xs]
        got = [self.run(fn, x) for x in xs]
        # A recursive function that never returns is worth keeping: it must not be PROVED.
        bad = [g[0] == "trap" or g[0] == "hang" and not fn.recursive for g in got]
        if any(bad) and not self.p(0.06):
            if all(bad): return False
            pool = [(c, self.true_on(c, envs)) for c in self.bounds(fn, envs, bad)]
            keep = [True] * len(xs)
            for _ in range(3):
                left = sum(k and b for k, b in zip(keep, bad))
                if not left: break
                best = None
                for c, t in pool:
                    ok = sum(k and a and not b for k, a, b in zip(keep, t, bad))
                    rest = sum(k and a and b for k, a, b in zip(keep, t, bad))
                    if ok < 12 or rest >= left: continue
                    if best is None or (rest, -ok) < best[0]: best = ((rest, -ok), c, t)
                if best is None: break
                fn.reqs.append(best[1])
                keep = [k and a for k, a in zip(keep, best[2])]
            if any(k and b for k, b in zip(keep, bad)) and not self.p(0.08): return False
        elif self.p(0.2):
            fn.reqs.append(self.scoped(lambda: self.param_cond(fn.params)))
        if self.p(0.02):
            n, t = fn.params[0]
            if t in INTS: fn.reqs += [("cmp", ">", ("var", n), ("lit", t, 9)), ("cmp", "<", ("var", n), ("lit", t, r.choice([8, 10, 10, 11])))]
        if r.random() < 0.05 and fn.reqs: fn.reqs = fn.reqs[:-1] + [self.nudge(fn.reqs[-1])]
        # Watch the loops on inputs that meet `requires`.
        rec = collections.defaultdict(list)
        good = []
        for e, x in zip(envs, xs):
            g = self.run(fn, x, rec)
            if g[0] == "ok": good.append((g[2], g[1]))
        if len(good) < 6 and self.p(0.9): return False
        for s in walk_stmts(fn.body):
            if s[0] in ("for", "while") and rec[s[1]]: s[6 if s[0] == "for" else 3].extend(self.invariants(fn, s, rec[s[1]]))
        if good: fn.enss = self.promises(fn, good)
        return bool(fn.enss) or bool(fn.reqs) or self.p(0.3)

    def nudge(self, c):
        """Move one number of a clause by one."""
        spots = [t for t in variants(c, lits=True)]
        return self.r.choice(spots) if spots else c

    def bounds(self, fn, envs, bad):
        out = []
        value = lambda x, e: Interp(self.fns).ex(x, [e])
        ps = [q for n, t in fn.params for q in leaves(("var", n), t)]
        for i, (x, t) in enumerate(ps):
            b, g = {value(x, e) for e, k in zip(envs, bad) if k}, {value(x, e) for e, k in zip(envs, bad) if not k}
            for v in sorted({min(b) - 1, max(g), 10, 100}):
                if lims(t)[0] <= v <= lims(t)[1]: out.append(("cmp", "<=", x, ("lit", t, v)))
            for v in sorted({max(b) + 1, min(g), 1}):
                if lims(t)[0] <= v <= lims(t)[1]: out.append(("cmp", ">=", x, ("lit", t, v)))
            out += [("cmp", "!=", x, ("lit", t, v)) for v in sorted(b)[:3]]
            for j, (y, u) in enumerate(ps):
                if i == j or u != t: continue
                out += [("cmp", "<=", x, y), ("cmp", "<", x, y), ("cmp", "!=", x, y)]
                up = {"u8": "u16", "i8": "i16", "u16": "u32", "i16": "i32", "u32": "u64"}.get(t)
                if up and j > i:
                    for op in "+*-" if up[0] == "i" else "+*":
                        wide = ("bin", op, ("conv", up, x), ("conv", up, y), up)
                        top, low = ("cmp", "<=", wide, ("lit", up, lims(t)[1])), ("cmp", ">=", wide, ("lit", up, lims(t)[0]))
                        out.append(("and", low, top) if up[0] == "i" else top)
        for n, t in fn.params:
            x = ("var", n)
            if t == "bool": out += [x, ("not", x)]
            elif t == "E": out += [("cmp", "!=", x, ("enum", i)) for i in range(3)]
            elif t.startswith("opt:"): out += [("issome", x, True), ("issome", x, False)]
            elif t in ENUMS: out += [("is", x, ("pat", t, v, [("any",)] * len(fs))) for v, fs in ENUMS[t]] + [("not", ("is", x, ("pat", t, v, [("any",)] * len(fs)))) for v, fs in ENUMS[t]]
        self.r.shuffle(out)
        return out

    def pick(self, pool, envs, most):
        self.r.shuffle(pool)
        out = []
        for c in pool:
            if len(out) == most: break
            if c not in out and all(self.true_on(c, envs)): out.append(c)
        return out

    def invariants(self, fn, s, envs):
        r = self.r
        envs = envs if len(envs) < 120 else r.sample(envs, 120)
        moved = set()
        for q in walk_stmts([s]):
            if q[0] in ("set", "setf", "push"): moved.add(q[1])
        moved |= {q[1] for q in walk(s) if q[0] == "lend"}
        tys = dict(fn.params)
        for q in walk_stmts(fn.body):
            if q[0] == "let": tys[q[1]] = q[2]
            if q[0] == "for": tys[q[2]] = q[3]
        # A name declared twice may have two types.
        lets = [n for n, _ in fn.params] + [q[1] for q in walk_stmts(fn.body) if q[0] == "let"] + [n for q in walk_stmts(fn.body) if q[0] == "untie" for n in q[1]]
        names = [n for n in tys if lets.count(n) < 2 and all(n in e for e in envs)]
        strong, weak = [], []
        i = s[2] if s[0] == "for" else None
        value = lambda x, e: Interp(self.fns).ex(x, [e])
        spots = [(x, t, n) for n in names for x, t in leaves(("var", n), tys[n])]
        for n in names:
            if n in moved and tys[n] == "bool": weak += [("var", n), ("not", ("var", n))]
        for x, t, n in spots:
            if n not in moved: continue
            vals = [value(x, e) for e in envs]
            weak += [("cmp", "<=", x, ("lit", t, max(vals))), ("cmp", ">=", x, ("lit", t, min(vals)))]
            for y, u, m in spots:
                if y == x or u != t: continue
                strong += [("cmp", "==", x, y)] * 3
                weak += [("cmp", "<=", x, y), ("cmp", ">=", x, y)]
                k = r.choice([1, 2, 3, 5])
                weak += [("cmp", "<=", x, ("bin", "*", y, ("lit", t, k), t)), ("cmp", "<=", x, ("bin", "+", y, ("lit", t, k), t))]
                for z, w, q in spots:
                    if w == t and q not in (n, m) and q not in moved: strong.append(("cmp", "==", ("bin", "+", x, y, t), z))
        out = self.pick(strong, envs, 1) + self.pick(weak, envs, r.choice([1, 2, 2, 3]))
        if out and self.p(0.05): out[-1] = self.nudge(out[-1])
        return out

    def promises(self, fn, good):
        r, t, x = self.r, fn.ret, ("var", "r")
        envs = [dict(e, r=v) for e, v in good]
        pool = []
        self.vars = [(n, u, False) for n, u in fn.lasting()]
        whens = [self.cond(0) for _ in range(6)]

        def when(c, make):
            some = [e for e, k in zip(envs, self.true_on(c, envs)) if k]
            return [("or", ("not", c), make(some))] if some else []
        value = lambda x, e: Interp(self.fns).ex(x, [e])
        whole = x
        for x, u in leaves(whole, t):
            def top(es, x=x, t=u):
                v = max(value(x, e) for e in es)
                if self.p(0.35): v = min(lims(t)[1], v + r.choice([1, 5, abs(v) // 4]))
                return ("cmp", "<=", x, ("lit", t, v))

            def low(es, x=x, t=u):
                v = min(value(x, e) for e in es)
                if self.p(0.35): v = max(lims(t)[0], v - r.choice([1, 5, abs(v) // 4]))
                return ("cmp", ">=", x, ("lit", t, v))
            if max(value(x, e) for e in envs) < lims(u)[1]: pool += [top(envs)] * 2
            if min(value(x, e) for e in envs) > lims(u)[0]: pool += [low(envs)] * 2
            pool += [("cmp", "!=", x, self.lit(u))]
            same = [y for n, w in fn.lasting() for y, v in leaves(("var", n), w) if v == u]
            for i, y in enumerate(same):
                pool += [("cmp", op, x, y) for op in ("==", "==", "<=", ">=", "<", ">")]
                pool += [("cmp", "==", x, self.arithy(u, 1)), ("cmp", "<=", x, self.arithy(u, 1))]
                for z in same[i + 1:]: pool += [("or", ("cmp", op, x, y), ("cmp", op, x, z)) for op in ("<=", ">=", "==")]
            for c in whens: pool += when(c, top) + when(c, low)
        x = whole
        # Blood takes no `==` on tuples or arrays in a contract.
        if t in STRUCTS and t[0] != "(" or t in ENUMS or t in ("str", "f64"): pool += [("cmp", r.choice(["==", "==", "!="]), x, ("var", n)) for n, u in fn.lasting() if u == t]
        # What a `mut` parameter holds at the end.
        for n, w in fn.lasting():
            if fn.modes.get(n) != "mut": continue
            for y, u in leaves(("var", n), w):
                vals = [value(y, e) for e in envs]
                pool += [("cmp", "<=", y, ("lit", u, max(vals))), ("cmp", ">=", y, ("lit", u, min(vals)))] * 2
                pool += [("cmp", op, y, z) for m, v in fn.lasting() for z, q in leaves(("var", m), v) if q == u and z != y for op in ("==", "<=", ">=")]
        if t == "T": pool += [("field", x, "b", 2), ("not", ("field", x, "b", 2))]
        if t == "str": pool += [("empty", x), ("not", ("empty", x))]
        if t == "f64": pool += [("cmp", op, x, self.simple("f64")) for op in ("<=", ">=", "!=")] + [("cmp", "==", x, x)]
        if t in ENUMS:
            some = [("is", x, ("pat", t, v, [("any",)] * len(fs))) for v, fs in ENUMS[t]]
            pool += some + [("not", q) for q in some]
            for c in whens: pool += when(c, lambda es: r.choice([q if self.p(0.5) else ("not", q) for q in some]))
        if t == "bool":
            pool += [x, ("not", x)]
            for c in whens: pool += [("cmp", "==", x, c if c[0] in ("var", "issome") else ("and", c, ("lit", "bool", True)))] * 2 + [("or", x, c), ("or", ("not", x), c)]
        elif t == "E":
            pool += [("cmp", "!=", x, ("enum", i)) for i in range(3)]
            for c in whens: pool += when(c, lambda es: ("cmp", r.choice(["==", "!="]), x, ("enum", r.randrange(3))))
        elif t.startswith("opt:"):
            y = ("dflt", x, ("lit", t[4:], r.choice([0, 1])))
            vals = [0 if e["r"] is None else e["r"][0] for e in envs]
            pool += [("issome", x, True), ("issome", x, False), ("cmp", "<=", y, ("lit", t[4:], max(vals))), ("cmp", ">=", y, ("lit", t[4:], min(vals)))]
            for c in whens: pool += when(c, lambda es: ("issome", x, es[0]["r"] is not None))
        # A clause no result could break shows nothing.
        def says(c):
            rs = [one_value(t, r, [0, 5, 100]) for _ in range(60)]
            return not all(self.true_on(c, [dict(r.choice(envs), r=v) for v in rs]))
        out = self.pick([c for c in pool if says(c)], envs, r.choice([1, 1, 2, 2, 3]))
        if out and self.p(0.12): out[0] = self.nudge(out[0])
        return out


class GeneratorBug(Exception): pass


def unbound(x, names):
    """The first name `x` uses without a declaration, on any path, run or not; else None. A list is a block."""
    if isinstance(x, list):
        names = set(names)
        for s in x:
            bad = unbound(s, names)
            if bad: return bad
            if is_stmt(s) and s[0] == "let": names.add(s[1])
            if is_stmt(s) and s[0] == "letelse": names |= binders(s[1])
            if is_stmt(s) and s[0] == "untie": names |= set(s[1])
        return None
    if not isinstance(x, tuple) or not x: return None
    k = x[0]
    if k == "var": return None if x[1] in names else x[1]
    if k in ("text", "pat"): return None
    if k == "lend": return None if x[1] in names else x[1]
    if k == "untie": return unbound(x[2], names)
    if k in ("chain", "ifs"):
        for c, y in x[1]:
            bad = unbound(c, names) or unbound(y, names | binders(c))
            if bad: return bad
        return unbound(x[2], names)
    if k == "mfields":
        inner = [(q, names | (binders(p) if p else set())) for p, g, y in x[2] for q in (g, y) if q]
        return unbound(x[1], names) or next((bad for q, seen in inner for bad in [unbound(q, seen)] if bad), None)
    if k == "and": return unbound(x[1], names) or unbound(x[2], names | binders(x[1]))
    if k in ("set", "setf", "push", "setidx") and x[1] not in names: return x[1]
    more = {x[2]} if k in ("for", "each", "ifsome", "mopt") else {x[3]} if k == "mint" else set()
    if k == "blk": parts = [(x[1] + [("ret", x[2])], names)]
    elif k == "for": parts = [(x[4], names), (x[5], names), ([("assert", a) for a in x[6]] + x[7], names | more)]
    elif k == "each": parts = [(x[3], names), (x[4], names | more)]
    elif k == "while": parts = [(x[2], names), ([("assert", a) for a in x[3]] + x[4], names)]
    elif k == "ifsome": parts = [(x[1], names), (x[3], names | more), (x[4], names)]
    elif k == "mopt": parts = [(x[1], names), (x[3], names | more), (x[4], names | more), (x[5], names | more), (x[6], names)]
    elif k == "mint": parts = [(x[1], names)] + [(a, names) for _, a in x[2]] + [(x[4], names | more)]
    elif k == "menum": parts = [(x[1], names)] + [(a, names) for a in x[2]]
    elif k == "call": parts = [(a, names) for a in x[2]]
    else: parts = [(a, names) for a in x[1:] if isinstance(a, (tuple, list))]
    return next((bad for part, seen in parts for bad in [unbound(part, seen)] if bad), None)


def check_names(fn):
    names = {p for p, _ in fn.params}
    bad = unbound(fn.body + [("ret", fn.tail)], names) or unbound([("assert", c) for c in fn.reqs], names) or unbound([("assert", c) for c in fn.enss], {p for p, _ in fn.lasting()} | {"r"})
    if bad: raise GeneratorBug(f"{fn.name} uses {bad} before its declaration")


# Program 22 of seed 2026, which a run once lost: `if t5 < a { continue }` sat above `let t5`.
_i = lambda n: ("lit", "i16", n)
LOST = Fn("f3", [("a", "i16")], "i16", body=[
    ("let", "t1", "i16", _i(0), True), ("let", "t3", "i16", ("var", "a"), True), ("let", "t4", "i16", _i(0), True),
    ("while", "L1", ("cmp", "!=", ("var", "t4"), ("var", "t3")), [], [
        ("if", ("cmp", "<", ("var", "t5"), ("var", "a")), [("continue",)], []),
        ("let", "t5", "i16", ("bin", "*", ("var", "t1"), _i(0), "i16"), True),
        ("set", "t4", "+", _i(1), "i16")])], tail=("var", "t1"))
# (seed, program, functions, early): always generated and compiled by the preflight. With `early` at 1 every
# loop has an early exit, which is where that program went wrong.
REGRESSIONS = [(6160, 18, 12, 0.25, None), (8448, 55, 12, 0.25, None), (8448, 58, 12, 0.25, None)] + [(1234, n, 8, 0.25, None) for n in (29, 33, 114, 138, 221)] + [(2026, n, 4, 0.25, None) for n in (22, 225, 242)] + [(2026, n, 4, 1.0, None) for n in range(22, 42)]
OLD = {seed for seed, *_ in REGRESSIONS}
# Kept with the later features, so not in OLD. Blood refused both: a division by a plain 0, and a contract that calls
# a function with a closure in it.
REGRESSIONS += [(31001, 96, 14, 0.25, None), (31004, 80, 14, 0.25, None)]
# Eight programs for each later feature, and what they must contain: a feature that is no longer generated is a bug.
REGRESSIONS += [(77, n, 4, 0.25, f) for f in FEATURES for n in range(24 if f in ("mut", "chain") else 8)]
CONTAINS = {"struct": ["struct", "struct `..` update", "struct field write"], "fields": ["enum with fields", "let .. else"],
            "str": ["str", "literal with $$, an escape or non-ASCII"], "f64": ["f64"], "rec": ["recursion"], "chain": ["else if", "is with a name"],
            "wrap": ["@overflow(wrap)"], "mut": ["mut parameter", "move parameter", "mut argument", "mut argument in a loop", "mut argument, failing call"],
            "array": ["array"], "tuple": ["tuple"], "typed": ["typed literal"], "hard": ["constant with a body", "code that is not followed", "constant in requires"], "where": ["refined parameter"]}


def limit(fns, r, often):
    """Write some parameters with a refined type. Only of functions that nothing calls, so no call has to make such a value."""
    called = set().union(*(f.calls for f in fns)) if fns else set()
    for f in fns:
        for p, t in f.params:
            if t not in INTS or p in f.modes or f.recursive or f.name in called or r.random() >= often: continue
            # Such a value counts as its base type only as an operand, so any other use of the parameter would not compile.
            op = r"(?:[-+*/%&|^]|<<|>>|[<>]=?|[=!]=)"
            if re.search(rf"\b{p}\b", re.sub(rf" {op} {p}\b|\b{p} {op} |\b{p}\.to_", " ", f.source().split("\n", 1 + f.wrap)[-1])): continue
            lo, hi = lims(t)
            f.where[p] = r.choice([(lo, r.choice([1, 9, 50, 100, hi // 2, hi - 1])), (r.choice([1, 3, 100, hi // 2]), hi), (5, 9), (max(lo, -5), 5), (max(lo, -100), 0)])


def generate(seed, n, count, early=0.25, feats=None):
    gen = Gen(random.Random(f"{seed}/{n}"), early, feats)
    # Drawn apart from the rest, so that the seeds in REGRESSIONS still make the programs they were kept for.
    if not feats and seed not in OLD and random.Random(f"{seed}/{n}/hard").random() < 0.35: gen.feats.append("hard")
    try:
        for i in range(count): gen.function(f"f{i}")
        limit(gen.fns, random.Random(f"{seed}/{n}/where"), 1 if feats == "where" else 0 if feats or seed in OLD else 0.3)
        return gen.fns
    except Exception as e:
        e.fns = gen.fns + [gen.now] * (gen.now is not None)
        raise


def try_generate(case):
    """For another process: None when it fails, and then the failure is repeated where it can be shown."""
    try: return generate(*case)
    except Exception: return None


def branches(fn):
    """A rough count of the forks in `fn`: the prover's paths grow with it, and so does its time."""
    text = fn.source()
    signed = any(t in INTS and INTS[t][1] for _, t in fn.params)
    return len(re.findall(r"\bif\b|&&|\|\|", text)) + 2 * text.count("match ") + 2 * text.count("while ") + 2 * signed * len(re.findall(r" [/%] ", text))


STMTS = {"let", "untie", "set", "setf", "letelse", "ifs", "if", "for", "each", "while", "assert", "push", "setidx", "ret", "break", "continue", "fail"}


def is_stmt(x): return isinstance(x, tuple) and bool(x) and isinstance(x[0], str) and x[0] in STMTS


def walk_stmts(x):
    """Every statement inside `x`, however deep."""
    if is_stmt(x): yield x
    if isinstance(x, (tuple, list)):
        for part in x: yield from walk_stmts(part)


def variants(node, lits=False):
    """Trees one step smaller than `node`, or with `lits` those with one number moved by one."""
    if isinstance(node, tuple) and node:
        k = node[0]
        if k in ("pat", "text", "lend"): return
        if k == "lit" and node[1] in INTS:
            lo, hi = lims(node[1])
            for v in ([node[2] - 1, node[2] + 1] if lits else [v for v in (0, 1) if abs(v) < abs(node[2])]):
                if lo <= v <= hi: yield ("lit", node[1], v)
            return
        if not lits:
            if k == "bin" and node[1] not in ("<<", ">>"): yield from (node[2], node[3])
            if k in ("and", "or"): yield from (node[1], node[2])
            if k == "ife": yield from (node[2], node[3])
            if k == "chain":
                yield node[2]
                for i in range(len(node[1])): yield ("chain", node[1][:i] + node[1][i + 1:], node[2]) if len(node[1]) > 1 else node[1][i][1]
            if k == "menum": yield from node[2]
            if k == "mint": yield from [x for _, x in node[2]]
            if k == "blk": yield node[2]
    if isinstance(node, (tuple, list)):
        make = type(node)
        for i, part in enumerate(node):
            if not isinstance(part, (tuple, list)): continue
            if isinstance(node, list) and not lits and is_stmt(part):
                yield node[:i] + node[i + 1:]
                if part[0] == "if": yield from (node[:i] + part[2] + node[i + 1:], node[:i] + part[3] + node[i + 1:])
            for v in variants(part, lits): yield make(list(node[:i]) + [v] + list(node[i + 1:]))


# ---------------------------------------------------------------- inputs

def domain(ty):
    if ty in INTS: return 1 << INTS[ty][0]
    if ty == "bool": return 2
    if ty == "E": return 3
    if ty.startswith("opt:"): return 1 + domain(ty[4:])
    if ty in SIZES: return domain(ty[4:]) ** SIZES[ty]
    if ty in STRUCTS: return math.prod(domain(t) for _, t in STRUCTS[ty])
    if ty in ENUMS: return sum(math.prod(domain(t) for _, t in fs) for _, fs in ENUMS[ty])
    return 1 << 64


def every(ty):
    if ty in INTS: return range(lims(ty)[0], lims(ty)[1] + 1)
    if ty == "bool": return (False, True)
    if ty == "E": return range(3)
    if ty in STRUCTS: return list(itertools.product(*[every(t) for _, t in STRUCTS[ty]]))
    if ty in ENUMS: return [(i, *q) for i, (_, fs) in enumerate(ENUMS[ty]) for q in itertools.product(*[every(t) for _, t in fs])]
    return [None] + [(v,) for v in every(ty[4:])]


def one_value(ty, r, near):
    if ty in INTS:
        lo, hi = lims(ty)
        k = r.random()
        if k < 0.45: v = r.choice(near) + r.choice([-1, 0, 0, 1])
        elif k < 0.75: v = r.choice([lo, lo + 1, lo + 2, -1, 0, 1, 2, 3, hi // 2, hi // 2 + 1, hi - 1, hi])
        elif k < 0.85: v = r.randint(0, 40)
        elif k < 0.93: v = r.randint(0, 1 << r.randint(1, INTS[ty][0]))
        else: v = r.randint(lo, hi)
        return min(max(v, lo), hi)
    if ty == "bool": return r.random() < 0.5
    if ty == "E": return r.randrange(3)
    if ty in STRUCTS: return tuple([one_value(t, r, near) for _, t in STRUCTS[ty]])
    if ty in ENUMS:
        i = r.randrange(len(ENUMS[ty]))
        return (i, *[one_value(t, r, near) for _, t in ENUMS[ty][i][1]])
    if ty == "f64": return r.choice(FLOATS) if r.random() < 0.5 else max(-2.0**40, min(2.0**40, r.choice(near))) + r.choice([-0.5, 0.0, 0.5]) if r.random() < 0.5 else r.randint(-900, 900) / 8
    if ty == "str":
        if r.random() < 0.3: return r.choice(TEXTS)[1]
        return "".join(r.choice("abcA $\n\"\\" + WIDE) for _ in range(r.choice([0, 1, 1, 2, 3, 5, 9, 30])))
    if ty.startswith("opt:"): return None if r.random() < 0.25 else (one_value(ty[4:], r, near),)
    if ty in SIZES: return [one_value(ty[4:], r, near) for _ in range(SIZES[ty])]
    return [one_value(ty[4:], r, near) for _ in range(r.choice([0, 0, 1, 1, 2, 3, 4, 5, 8, 12] + [40] * (r.random() < 0.1)))]


def inputs(fn, r, n, exhaustive=True):
    tys = [t for _, t in fn.params]
    size = 1
    for t in tys: size *= domain(t)
    if exhaustive and size <= EXHAUSTIVE: return list(itertools.product(*map(every, tys)))
    # Numbers written in the function are where its behaviour changes.
    near = [int(v) for v in re.findall(r"(?<![\w.])-?\d+", fn.source())] + [0] + [v for w in fn.where.values() for v in w]
    seen, out = set(), []
    for _ in range(n):
        x = tuple(one_value(t, r, near) for t in tys)
        if len(tys) > 1 and tys[0] in INTS and tys[1] == tys[0] and r.random() < 0.2:
            x = (x[0], min(max(x[0] + r.choice([-1, 0, 1]), lims(tys[0])[0]), lims(tys[0])[1])) + x[2:]
        if repr(x) not in seen:
            seen.add(repr(x))
            out.append(x)
    return out


def encode(fn, x):
    def one(t, v):
        if t.startswith("opt:"): return "0" if v is None else "1 " + one(t[4:], v[0])
        if t.startswith("vec:"): return " ".join([str(len(v))] + [one(t[4:], i) for i in v])
        if t in SIZES: return " ".join(one(t[4:], i) for i in v)
        if t == "str": return " ".join([str(len(v))] + [str(200 + WIDE.index(c) if c in WIDE else ord(c)) for c in v])
        if t in STRUCTS: return " ".join(one(u, w) for (_, u), w in zip(STRUCTS[t], v))
        if t in ENUMS: return " ".join([str(v[0])] + [one(u, w) for (_, u), w in zip(ENUMS[t][v[0]][1], v[1:])])
        if t == "f64":
            for i, w in enumerate(FLOATS):
                if repr(w) == repr(v): return str(2**63 - 1 - i)
            return str(int(v * 8) % 2**64)
        return str(int(v) % 2**64)
    return " ".join(one(t, v) for (_, t), v in zip(fn.params, x))


def pretty(fn, x):
    def one(t, v):
        if t == "bool": return "true" if v else "false"
        if t == "E": return "." + CASES[v]
        if t.startswith("opt:"): return ".None" if v is None else f".Some({v[0]})"
        if t == "str": return ascii(v)
        if t in STRUCTS and t[0] == "(": return "(" + ", ".join(one(u, w) for (_, u), w in zip(STRUCTS[t], v)) + ")"
        if t in STRUCTS: return f"{t} {{ " + ", ".join(f"{n}: {one(u, w)}" for (n, u), w in zip(STRUCTS[t], v)) + " }"
        if t in ENUMS: return f"{t}.{ENUMS[t][v[0]][0]}" + (" { " + ", ".join(f"{n}: {one(u, w)}" for (n, u), w in zip(ENUMS[t][v[0]][1], v[1:])) + " }" if len(v) > 1 else "")
        return str(v)
    return ", ".join(f"{n} = {one(t, v)}" for (n, t), v in zip(fn.params, x))


def weight(x):
    """How big an input looks; smaller ones are shown first."""
    if x is None: return 0
    if isinstance(x, str): return 1000 * len(x)
    if isinstance(x, list): return 1000 * len(x) + sum(map(weight, x))
    if isinstance(x, tuple): return sum(map(weight, x)) + 1
    return abs(x) if x == x else 10**6


# ---------------------------------------------------------------- native runs

CURSOR = """struct ZCur { src: str, pos: u64 }
fn z_num(mut c: ZCur) -> u64 {
    while c.pos < c.src.len() && c.src.byte(c.pos) <= ' ' { c.pos += 1 }
    let n: u64 = 0
    while c.pos < c.src.len() && c.src.byte(c.pos) > ' ' {
        n = n * 10 + (c.src.byte(c.pos) - '0').to_u64()
        c.pos += 1
    }
    n
}
fn z_str(mut c: ZCur) -> str {
    let s: str = ""
    let n = z_num(mut c)
    for _ in 0..n {
        let k = z_num(mut c)
        if k == 200 { s.push("\\u{e9}") } else if k == 201 { s.push("\\u{20ac}") } else if k == 202 { s.push("\\u{1f600}") } else { s.push_byte(k.to_u8()) }
    }
    s
}
fn z_f64(mut c: ZCur) -> f64 {
    let n = z_num(mut c)
    let big: f64 = 1.0
    for _ in 0..200 { big = big * 2.0 }
    let zero: f64 = 0.0
    let huge = big * big * big * big * big * big
    match 9223372036854775807 - (if n > 9223372036854775807 { 0 } else { n }) {
        0 => if n > 9223372036854775807 { n.to_i64().to_f64() / 8.0 } else { zero },
        1 => zero * (-1.0), 2 => 1.0, 3 => -1.0, 4 => 0.5, 5 => big, 6 => -big, 7 => huge, 8 => -huge, 9 => zero / zero,
        _ => n.to_i64().to_f64() / 8.0,
    }
}
fn z_out(s: str) needs { std.sys.Stdio } fails { std.sys.IoError } { std.sys.Stdio.write_out(s)? }
"""


def read(t):
    """Blood that reads a value of type `t`."""
    if t == "u64": return "z_num(mut c)"
    if t in INTS: return f"z_num(mut c).to_{t}()"
    if t == "bool": return "z_num(mut c) != 0"
    if t == "E": return "match z_num(mut c) { 0 => .A, 1 => .B, _ => .C, }"
    if t[0] == "(": return "(" + ", ".join(read(u) for _, u in STRUCTS[t]) + ")"
    if t in SIZES: return "[" + ", ".join([read(t[4:])] * SIZES[t]) + "]"
    return f"z_{t}(mut c)"


def written(t, x):
    """Blood text that shows the value `x` of type `t`; `play` says the same in Python."""
    if t.startswith("opt:"): return f'if {x} is .Some(z_k) {{ "S${{z_k}}" }} else {{ "N" }}'
    if t == "E": return f'match {x} {{ .A => "0", .B => "1", .C => "2", }}'
    if t == "S": return f'"${{{x}.x}},${{{x}.y}}"'
    if t == "T": return f'"${{{x}.s.x}},${{{x}.s.y}},${{{x}.n}},${{{x}.b}}"'
    if t[0] == "(": return f'"${{{x}.0}},${{{x}.1}}"'
    if t == "F": return f'match {x} {{ .Nil => "0", .Num(z_a) => "1,${{z_a}}", .Two {{ a: z_a, b: z_b }} => "2,${{z_a}},${{z_b}}", }}'
    if t == "str": return f'"L${{{x}.len()}}"'
    if t in SIZES: return '"A' + ",".join(f"${{{x}[{i}]}}" for i in range(SIZES[t])) + '"'
    if t.startswith("vec:"): return f'"V${{{x}.len()}}"'
    if t == "f64": return f'"${{{x} == {x}}},${{{x} > 0.0}}"'
    return f'"${{{x}}}"'


for _n, _fs in [q for q in STRUCTS.items() if q[0][0] != "("]:
    CURSOR += f"fn z_{_n}(mut c: ZCur) -> {_n} {{\n" + "".join(f"    let {f}: {t} = {read(t)}\n" for f, t in _fs) + f"    {_n} {{ " + ", ".join(f"{f}: {f}" for f, _ in _fs) + " }\n}\n"
for _n, _vs in ENUMS.items():
    CURSOR += f"fn z_{_n}(mut c: ZCur) -> {_n} {{\n    let k = z_num(mut c)\n"
    for _i, (_v, _fs) in enumerate(_vs):
        if _fs: CURSOR += f"    if k == {_i} {{\n" + "".join(f"        let {f}: {t} = {read(t)}\n" for f, t in _fs) + f"        return {_n}.{_v} {{ " + ", ".join(f"{f}: {f}" for f, _ in _fs) + " }\n    }\n"
    CURSOR += f"    {_n}.{_vs[0][0]}\n}}\n"


def glue(fn):
    """Native checks of `requires` and `ensures`, apart from the ones Blood compiles into the function."""
    names = [n for n, _ in fn.params]
    args = ", ".join("z_" + n for n in names)
    both = lambda cs: " && ".join(f"({fn.clause(c)})" for c in cs) or "true"
    out = f"fn zq_{fn.name}({fn.heads()}) -> bool {{ {both(fn.needs())} }}\n"
    out += f"fn ze_{fn.name}({fn.heads()}, r: {tyname(fn.ret)}) -> bool {{ {both(fn.enss)} }}\n"
    out += f"fn zd_{fn.name}(mut c: ZCur, n: u64) needs {{ std.sys.Stdio }} fails {{ std.sys.IoError }} {{\n    for _ in 0..n {{\n"
    for n, t in fn.params:
        if t.startswith("opt:"): out += f"        let z_{n}: {tyname(t)} = if z_num(mut c) == 1 {{ .Some({read(t[4:])}) }} else {{ .None }}\n"
        elif t.startswith("vec:"): out += f"        let z_{n}: {tyname(t)} = []\n        let m_{n} = z_num(mut c)\n        for _ in 0..m_{n} {{ z_{n}.push({read(t[4:])}) }}\n"
        else: out += f"        let z_{n}: {tyname(t)} = {read(t)}\n"
    given = ", ".join({"mut": f"mut z_{n}", "move": f"move z_{n}.clone()"}.get(fn.modes.get(n), f"{fn.limited(n, dict(fn.params)[n])}(z_{n})" if n in fn.where else "z_" + n) for n in names)
    more = "".join(f"let z_t{n}: str = {written(t, 'z_' + n)}\n        z_t.push(\";\")\n        z_t.push(z_t{n})\n        " for n, t in fn.params if fn.modes.get(n) == "mut")
    use = f'let z_t: str = {written(fn.ret, "r")}\n        {more}z_out("=${{z_t}}")?\n        z_out(if ze_{fn.name}({args}, r) {{ "+" }} else {{ "-" }})?'
    out += f'        z_out("\\n?")?\n        if !zq_{fn.name}({args}) {{ continue }}\n        z_out("R")?\n'
    if fn.fails: out += f"        try {{\n        let r = {fn.name}({given})?\n        {use}\n        }} catch {{ Oops {{ .. }} => z_out(\"F\")?, _ => ?, }}\n"
    else: out += f"        let r = {fn.name}({given})\n        {use}\n"
    return out + "    }\n}\n"


def native_text(fns, space="gen"):
    """The whole program and, per function, the last line that belongs to it."""
    text, ends = f"namespace {space}\n" + decls(fns), []
    for f in fns:
        text += f.source() + glue(f)
        ends.append((text.count("\n"), f))
    text += CURSOR + "pub fn run(name: str) needs { std.sys.Stdio } fails { std.sys.IoError, std.Malformed } {\n"
    text += "    let c = ZCur { src: std.sys.Stdio.read_all_bytes(std.u64.MAX)?.to_str()?, pos: 0 }\n    let n = z_num(mut c)\n"
    for f in fns: text += f'    if name == "{f.name}" {{ zd_{f.name}(mut c, n)? }}\n'
    return text + '    z_out("\\n.")?\n}\n', ends


LIVE = set()


def end(p):
    """Kill `p` and all that it started."""
    if WINDOWS: subprocess.run(["taskkill", "/T", "/F", "/PID", str(p.pid)], capture_output=True)
    else:
        try: os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError: pass


def stop(*_):
    """Leave no child behind: an orphaned prover would keep its folder locked."""
    for p in list(LIVE): end(p)
    os._exit(2)


def wiped(folder):
    """Remove `folder`. Windows holds on to a file for a moment after its last user has ended."""
    for _ in range(50):
        shutil.rmtree(folder, ignore_errors=True)
        if not os.path.exists(folder): return
        time.sleep(0.1)
    give_up(f"{folder} can't be removed")


def command(args, secs, data=None, env=None, cwd=None):
    """(status or None on a timeout, stdout, stderr); the whole process group goes on a timeout."""
    p = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env, cwd=cwd, start_new_session=True)
    LIVE.add(p)
    try:
        out, err = p.communicate(data, secs)
        code = p.returncode
    except subprocess.TimeoutExpired:
        end(p)
        out, err = p.communicate()
        code = None
    finally:
        LIVE.discard(p)
    return code, *(b.decode("utf8", "replace").replace("\r\n", "\n") for b in (out, err))


def build(folder, programs):
    """One binary for all `programs`. For each: (how to start it or None, what the compiler said, functions it blames)."""
    wiped(folder)
    os.makedirs(folder)
    places = []
    for i, fns in enumerate(programs):
        text, ends = native_text(fns, f"gen{i}")
        places.append(ends)
        with open(f"{folder}/gen{i}.blood", "w") as f: f.write(text)
    with open(f"{folder}/package.blood", "w") as f: f.write('Package {\n    name: "gen"\n}\n')
    with open(f"{folder}/top.blood", "w") as f:
        f.write("namespace top\npub fn main() -> u8 needs { std.sys.Stdio, std.sys.Env } fails { std.sys.IoError, std.Malformed } {\n    let a = std.os.args()\n")
        f.write("".join(f'    if a[0] == "gen{i}" {{ gen{i}.run(a[1])? }}\n' for i in range(len(programs))) + "    0\n}\n")
    code, out, err = command([BLOOD, "build", "top.main", "-o", f"./gen.bin{EXE}"], 180 + BATCH_SECS * (len(programs) - 1), cwd=folder)
    said = out + err
    if code == 0 and os.path.exists(f"{folder}/gen.bin{EXE}"): return [((f"{folder}/gen.bin{EXE}", f"gen{i}"), said, []) for i in range(len(programs))]
    blamed = [[] for _ in programs]
    for m in re.finditer(r"(?:at|-->) gen(\d+)\.blood:(\d+):", said):
        f = next((f for end, f in places[int(m[1])] if int(m[2]) <= end), None)
        if f and f not in blamed[int(m[1])]: blamed[int(m[1])].append(f)
    return [(None, said, b) for b in blamed]


def native(binary, fn, xs, stop=12, secs=NATIVE_SECS):
    """Outcome of every input as (index, kind, detail), until `stop` bad ones.

    Kinds: skip (no `requires`), ok, fail, bad (`ensures` is false), trap, hang, crash. Every result is
    written before the next step, so after a trap the last record says which input caused it."""
    out, at, wrong, restarts, deadline = [], 0, 0, 0, time.time() + secs
    while at < len(xs) and wrong < stop and restarts < 60:
        data = (f"{len(xs) - at}\n" + "\n".join([encode(fn, x) for x in xs[at:]]) + "\n").encode()
        code, text, err = command([*binary, fn.name], max(5, deadline - time.time()), data)
        recs = text.split("\n")[1:]
        done = bool(recs) and recs[-1] == "."
        if done: recs.pop()
        if not done and not recs: return out + [(at, "crash", f"status {code}: {err.strip()[:200]}")]
        for k, r in enumerate(recs):
            if r == "?": rec = ("skip", "")
            elif r == "?RF": rec = ("fail", "")
            elif r.endswith("+"): rec = ("ok", r[3:-1])
            elif r.endswith("-") and "=" in r: rec = ("bad", r[3:-1])
            else: rec = None
            if not done and k == len(recs) - 1:
                why = re.search(r"blood trap: (.*)", err)
                if code is None:
                    if len(recs) > 1 or at < len(xs) - 1:
                        # Slow, or stuck on this one input? Ask again with only that one.
                        code1, _, _ = command([*binary, fn.name], min(10, secs), f"1\n{encode(fn, xs[at + k])}\n".encode())
                        if code1 is not None: return out
                    rec = ("hang", "does not return")
                elif r == "?": rec = ("skip", "requires traps")
                elif why: rec = ("trap", why[1])
                else: rec = ("crash", f"status {code}: {err.strip()[:200]}")
            if rec is None: rec = ("crash", f"unreadable record {r!r}")
            out.append((at + k, *rec))
            wrong += rec[0] in ("bad", "trap", "hang", "crash")
        at += len(recs)
        if done: break
        restarts += 1
        if time.time() > deadline: break
    return out


# ---------------------------------------------------------------- the prover

VERDICT = re.compile(r"^  (PROVED|NOT PROVED|BROKEN|IMPOSSIBLE|CONDITIONAL|IF IT ENDS|UNSUPPORTED|NO CHECKS) +(\w+) \(line \d+\)(.*)$")


TIMES = []


def disk_low():
    """"" or why it is not safe to write more: a full C: turns the Linux disk read-only."""
    for path in filter(os.path.exists, ("/mnt/c", os.path.expanduser("~"))):
        try: free = shutil.disk_usage(path).free
        except OSError as e: return f"{path} can't be read: {e}"
        if free < 1 << 30: return f"{path} has only {free >> 20} MB free, under the 1024 MB this needs"
    return ""


def give_up(why):
    """Status 1 is kept for a wrong verdict."""
    print(f"NOT CLEAN: {why}")
    sys.exit(2)


def pin(args):
    """Copy the prover, so that replacing it during a run changes nothing in it."""
    folder = f"{args.work}/tool"
    os.makedirs(folder, exist_ok=True)
    tool = os.environ.get("BPROVE") or shutil.which("bprove") or give_up("set BPROVE to the built prover")
    for _ in range(20):
        before = fingerprint(tool)
        if before != "missing": shutil.copy(tool, f"{folder}/bprove{EXE}")
        if before == fingerprint(tool) == fingerprint(f"{folder}/bprove{EXE}"): break
        time.sleep(1)
    else: give_up("the bprove binary is missing or keeps changing")
    os.environ["BPROVE_CHECKED"] = "1"  # every program has been through `blood check` by then
    args.pinned = f"{folder}/bprove{EXE}"
    return before


SPOILED = []  # why a run of several programs gave no answer for one that has an answer alone


def prove(prover, folder, programs, work, secs=None):
    """For each of `programs`, in one run: ({name: (verdict, details)}, "" or why verdicts are missing).

    Starting bprove costs far more than one more program. When a run of several gives no full answer, the programs without one are
    asked about one by one, so that none can hide or spoil another."""
    # bprove reads whole packages, so each run gets one of its own, with a file and a namespace per program.
    wiped(folder)
    os.makedirs(folder)
    with open(f"{folder}/package.blood", "w") as f: f.write('Package {\n    name: "gen"\n}\n')
    for i, fns in enumerate(programs):
        with open(f"{folder}/gen{i}.blood", "w") as f: f.write(f"namespace gen{i}\n" + decls(fns) + "".join(f.source() for f in fns))
    os.makedirs(work, exist_ok=True)
    paths = [f"{folder}/gen{i}.blood" for i in range(len(programs))]
    code, out, err = command([*[sys.executable] * prover.endswith(".py"), prover, *paths], (secs or PROVE_SECS) + min(BATCH_SECS, secs or BATCH_SECS) * (len(programs) - 1), env=dict(os.environ, BPROVE_WORK=work), cwd=os.path.dirname(HERE))
    got, here, name = [{} for _ in programs], {}, None
    for line in out.split("\n"):
        m = re.fullmatch(r"\S.*[/\\]gen(\d+)\.blood", line)
        if m: here, name = got[int(m[1])], None
        line = re.sub(r"\bgen\d+\.", "gen.", line)
        m = VERDICT.match(line)
        if m:
            name = m[2]
            here[name] = (m[1], [m[3]])
        elif name and line.startswith(" " * 15): here[name][1].append(line.strip())
    bad = "timeout" if code is None else f"status {code}: {(out + err).strip()[-300:]}" if code not in (0, 1) else ""
    why = [bad or ("no verdict: " + (out + err).strip()[-300:] if any(f.name not in g and (f.reqs or f.enss) for f in fns) else "") for g, fns in zip(got, programs)]
    if len(programs) > 1:
        for i, w in enumerate(why):
            if not w: continue
            got[i], why[i] = prove(prover, folder, [programs[i]], work, secs)[0]
            # Alone it's fine, so the run of several is what failed. Too little time is no fault of bprove.
            if not why[i] and w != "timeout": SPOILED.append(w)
    return list(zip(got, why))


def printed_input(fn, line):
    """The input a BROKEN line names, None when it names none, "big" when it can't be built."""
    if ", when " not in line: return None
    said = collections.defaultdict(list)
    for p in line.split(", when ", 1)[1].split(", "):
        name, value = p.split(" = ", 1)
        said[name].append(value)

    def value(t, n):
        def text(default): return said[n].pop(0) if said[n] else default
        if t in INTS: return int(text("0"))
        if t == "bool": return text("") == "true"
        if t == "E": return CASES.index(text(".A")[1:])
        if t == "f64": return 0.0
        if t.startswith("opt:"):
            some = text("") == ".Some"
            v = value(t[4:], n + ".Some")
            return (v,) if some else None
        if t in STRUCTS: return tuple([value(u, f"{n}.{f}") for f, u in STRUCTS[t]])
        if t in ENUMS:
            which = text("." + ENUMS[t][0][0])[1:]
            # The fields of every variant are printed, also those this value does not have.
            made = {v: (i, *[value(u, f"{n}.{v}") for _, u in fs]) for i, (v, fs) in enumerate(ENUMS[t])}
            return made[which]
        if t in SIZES: return [0] * SIZES[t]
        n += ".len()"
        count = int(text("0"))
        if count > 100000: raise OverflowError
        return "a" * count if t == "str" else [0] * count
    try: return tuple([value(t, n) for n, t in fn.params])
    except OverflowError: return "big"


# ---------------------------------------------------------------- one program

class Bug:
    def __init__(self, kind, fn, fns, x, why, verdict):
        self.kind, self.fn, self.fns, self.x, self.why, self.verdict = kind, fn, fns, x, why, verdict


def closure(fn, fns):
    need, todo = {fn.name}, [fn]
    while todo:
        for c in todo.pop().calls:
            if c not in need:
                need.add(c)
                todo.append(next(f for f in fns if f.name == c))
    return [f for f in fns if f.name in need]


def judge(binary, fns, verdicts, rng, tally, interpret=True):
    """Compare verdicts with what the program really does."""
    bugs = []
    for fn in fns:
        if fn.name not in verdicts: continue
        verdict, details = verdicts[fn.name]
        for f in features(fn): tally[("feature", f, verdict)] += 1
        endless = lambda g: g[1] == "hang" or g[1] == "crash" and any(f.recursive for f in closure(fn, fns)) and ("status -" in g[2] or "(stack overflow)" in g[2])  # a signal on Linux, named on Windows
        if verdict in ("PROVED", "IF IT ENDS", "NO CHECKS"):
            if verdict == "IF IT ENDS" and interpret:
                # Nothing is claimed about calls that never return: keep one of those, at the end.
                xs = inputs(fn, rng, 2500, exhaustive=False)
                stuck = [x for x in xs if play(fns, fn, x)[0] == "hang"]
                xs = [x for x in xs if x not in stuck] + stuck[:1]
                got = native(binary, fn, xs, secs=8)
            else:
                xs = inputs(fn, rng, SAMPLES)
                got = native(binary, fn, xs)
            met = [g for g in got if g[1] != "skip"]
            tally["native inputs run"] += len(met)
            tally[f"{verdict}: functions run natively"] += bool(met)
            if fn.loops: tally[f"{verdict}: with a loop"] += 1
            if fn.calls: tally[f"{verdict}: with a call"] += 1
            if len(got) < len(xs) and not any(g[1] in ("bad", "trap", "hang", "crash") for g in got): tally[f"{verdict}: native run cut short by its time limit"] += 1
            if not met: tally[f"{verdict}: no tried input meets requires"] += 1
            if any(g[1] == "crash" and not endless(g) for g in got): tally["native crashes"] += 1
            wrong = [g for g in met if g[1] in ("bad", "trap", "crash", "hang") and (verdict == "PROVED" or not endless(g))]
            if verdict != "PROVED" and any(endless(g) for g in met): tally[f"{verdict}: really does not end"] += 1
            if wrong:
                i, kind, why = min(wrong, key=lambda g: weight(xs[g[0]]))
                bugs.append(Bug("SOUNDNESS BUG", fn, fns, xs[i], {"bad": "`ensures` is false, result " + why}.get(kind, f"{kind}: {why}"), verdict))
            elif interpret:
                # A difference here is a bug in this fuzzer or in Blood, not in bprove.
                for i, kind, why in rng.sample(got, min(len(got), 40)):
                    mine = play(fns, fn, xs[i])
                    if mine != (kind, why) and mine[0] != "hang" and "traps" not in why:
                        tally["interpreter differs from native"] += 1
                        print(f"note: interpreter says {mine}, native ({kind}, {why}) for {fn.name}({pretty(fn, xs[i])})\n{fn.source()}", flush=True)
                        break
        elif verdict == "BROKEN":
            for line in details:
                x = printed_input(fn, line)
                if x is None: continue
                if x == "big":
                    tally["BROKEN: printed input too big to run"] += 1
                    continue
                got = native(binary, fn, [x], secs=10)
                kind = got[0][1] if got else "slow"
                if kind in ("trap", "bad"): tally["BROKEN: printed input really breaks"] += 1
                elif kind in ("hang", "slow", "crash"): tally[f"BROKEN: printed input undecided ({kind})"] += 1
                else: bugs.append(Bug("WRONG BROKEN", fn, fns, x, f"native outcome is {kind} {got[0][2]}, but bprove said: {line}", verdict))
        elif verdict == "IMPOSSIBLE":
            xs = inputs(fn, rng, SAMPLES)
            met = [g for g in native(binary, fn, xs) if g[1] != "skip"]
            tally["IMPOSSIBLE: checked"] += 1
            if met: bugs.append(Bug("WRONG IMPOSSIBLE", fn, fns, xs[met[0][0]], "this input meets every `requires`", verdict))
    return bugs


def play(fns, fn, x):
    """What the interpreter says, in the words of `native`."""
    env = [dict(zip([p for p, _ in fn.params], x))]
    try:
        for c in fn.needs():
            if not Interp(fns).ex(c, env): return ("skip", "")
    except (Trap, Failed): return ("skip", "requires traps")
    it = Interp(fns)
    try: v = it.call(fn, [list(a) if isinstance(a, list) else a for a in x])
    except Failed: return ("fail", "")
    except Trap as t: return ("trap", str(t))
    except Hang: return ("hang", "")
    def one(t, v):
        if t.startswith("opt:"): return "N" if v is None else f"S{v[0]}"
        if t == "bool": return "true" if v else "false"
        if t == "str": return f"L{len(v.encode())}"
        if t in SIZES: return "A" + ",".join(map(str, v))
        if t.startswith("vec:"): return f"V{len(v)}"
        if t == "f64": return f"{one('bool', v == v)},{one('bool', v > 0)}"
        if t in STRUCTS: return ",".join(one(u, w) for (_, u), w in zip(STRUCTS[t], v))
        if t in ENUMS: return ",".join([str(v[0])] + [one(u, w) for (_, u), w in zip(ENUMS[t][v[0]][1], v[1:])])
        return str(int(v))
    return ("ok", ";".join([one(fn.ret, v)] + [one(t, it.after[n]) for n, t in fn.params if fn.modes.get(n) == "mut"]))


def still(bug, fns, prover, work, slot):
    """The bug again in `fns`, or None."""
    binary, _, _ = build(f"{work}/shrink{slot}", [fns])[0]
    if not binary: return None
    xs = [bug.x] + (inputs(fns[-1], random.Random(1), 3000) if bug.kind == "SOUNDNESS BUG" else [])
    bad = [g for g in native(binary, fns[-1], xs) if g[1] in ("bad", "trap")]
    if not bad: return None
    said, why = prove(prover, f"{work}/shrink{slot}/vc", [fns], f"{work}/shrink{slot}/w")[0]
    if why or said[fns[-1].name][0] != bug.verdict: return None
    i, kind, why = min(bad, key=lambda g: weight(xs[g[0]]))
    return Bug(bug.kind, fns[-1], fns, xs[i], {"bad": "`ensures` is false, result " + why}.get(kind, f"{kind}: {why}"), bug.verdict)


def shrink(bug, prover, work, slot):
    fns = closure(bug.fn, bug.fns)
    fns = [f for f in fns if f is not bug.fn] + [bug.fn]
    bug = Bug(bug.kind, bug.fn, fns, bug.x, bug.why, bug.verdict)
    if bug.kind != "SOUNDNESS BUG" or bug.why.startswith(("hang", "crash")) or bug.fn.text: return bug
    end = time.time() + SHRINK_SECS
    better = True
    while better and time.time() < end:
        better = False
        for k in reversed(range(len(bug.fns))):
            f = bug.fns[k]
            tries = [dict(tail=t) for t in variants(f.tail)] + [dict(body=b) for b in variants(f.body)]
            tries += [dict(reqs=q) for q in variants(f.reqs)] + [dict(enss=q) for q in variants(f.enss)]
            tries = [dict(reqs=f.reqs[:i] + f.reqs[i + 1:]) for i in range(len(f.reqs))] + [dict(enss=f.enss[:i] + f.enss[i + 1:]) for i in range(len(f.enss))] + tries
            for change in tries:
                if time.time() > end: break
                g = copy.copy(f)
                for a, b in change.items(): setattr(g, a, b)
                g.recursive = f.recursive
                g.loops, g.calls = f.loops, {c for c in f.calls if re.search(rf"\b{c}\(", g.source())}
                if not g.reqs and not g.enss: continue
                fns = bug.fns[:k] + [g] + bug.fns[k + 1:]
                got = still(bug, closure(fns[-1], fns), prover, work, slot)
                if got:
                    bug, better = got, True
                    break
            if better: break
    return bug


SAVING = threading.Lock()


def save(bug, work, tag, original):
    folder = f"{work}/bugs/{tag}_{bug.fn.name}"
    os.makedirs(folder, exist_ok=True)
    said = f"{bug.kind}: bprove says {bug.verdict} for {bug.fn.name}\n  input: {pretty(bug.fn, bug.x)}\n  native: {bug.why}\n"
    with open(f"{folder}/smallest.blood", "w") as f: f.write("namespace gen\n" + decls(bug.fns) + "".join(g.source() for g in bug.fns))
    with open(f"{folder}/original.blood", "w") as f: f.write("namespace gen\n" + decls(original) + "".join(g.source() for g in original))
    with open(f"{folder}/report.txt", "w") as f: f.write(said + "\n" + "".join(g.source() for g in bug.fns))
    with SAVING: print(f"{said}  saved: {folder}\n" + "".join(g.source() for g in bug.fns), flush=True)


class Lost(Exception):
    """This program was not judged, through no choice of the prover."""


def text_of(fns):
    out = "namespace gen\n" + decls(fns)
    for f in fns:
        try: out += f.source()
        except Exception as e: out += f"// {f.name} can't be printed ({e!r}): {f.body!r} {f.tail!r}\n"
    return out


def save_error(args, n, fns, e, seed=None, early=0.25, feats=None):
    """Keep all that is needed to look into a failure of the fuzzer itself; returns one line about it."""
    seed = args.seed if seed is None else seed
    folder = f"{args.work}/errors/{seed}_{n}" + ("" if early == 0.25 else "_early") + (f"_{feats}" if feats else "")
    os.makedirs(folder, exist_ok=True)
    replay = f"python3 {HERE}/fuzz.py {args.count} {seed} {args.functions} {args.folder} --only {n}"
    if args.feature: replay += f" --feature {args.feature}"
    if early != 0.25 or feats != args.feature: replay = f"python3 {HERE}/fuzz.py --preflight"
    trace = "".join(traceback.format_exception(e))
    with open(f"{folder}/source.blood", "w") as f: f.write(text_of(fns))
    with open(f"{folder}/error.txt", "w") as f: f.write(f"seed {seed}, program {n}, {args.functions} functions, early exits {early}\nreplay: {replay}\n\n{trace}")
    line = f"{type(e).__name__}: {str(e)[:300]}"
    with SAVING: print(f"program {n} of seed {seed} LOST: {line}\n  saved: {folder}\n  replay: {replay}", flush=True)
    return line


class Program:
    """One generated file on its way through `batch`; `lost` says why it wasn't judged."""

    def __init__(self, n, fns):
        self.n, self.original, self.fns = n, list(fns), list(fns)
        self.tally, self.bugs, self.lost, self.binary, self.said = collections.Counter(), [], "", None, {}


def guarded(step, p, args):
    if p.lost: return
    try: step(p, args)
    except Exception as e: p.lost = save_error(args, p.n, p.fns, e, feats=args.feature)


def compiled(ps, args):
    """Build the programs together, without the functions Blood refuses."""
    for p in ps: p.tally["functions generated"] += len(p.fns)
    folder, todo = f"{args.work}/prog{ps[0].n}", list(ps)
    while todo:
        got = build(folder, [p.fns for p in todo])
        if got[0][0]:
            for p, (binary, _, _) in zip(todo, got): p.binary = binary
            return
        if not any(blamed for _, _, blamed in got):
            if len(todo) > 1:
                # Nobody is to blame by name: build them one by one, so that only the culprit is lost.
                for p in todo:
                    p.tally["functions generated"] -= len(p.fns)
                    compiled([p], args)
                return
            def fail(p, args): raise Lost("the compile failed and no function is to blame: " + got[0][1][:2000])
            return guarded(fail, todo[0], args)
        for i, (p, (_, said, blamed)) in enumerate(zip(list(todo), got)):
            if blamed: guarded(lambda p, args: without(p, args, said, blamed, i), p, args)
        todo = [p for p in todo if not p.lost]


def kept(fns, drop):
    """`fns` without those named in `drop` and all that calls them."""
    drop = set(drop)
    while more := {f.name for f in fns if f.calls & drop} - drop: drop |= more
    return [f for f in fns if f.name not in drop]


def without(p, args, said, blamed, i):
    """Leave out what Blood refused, and all that calls it."""
    drop = {f.name for f in blamed}
    for m in re.findall(rf"rejected (\w+)[^\n]*(?:\n[^\n]*)?\bgen{i}\.blood", said)[:1]: p.tally[f"compile error: {m}"] += len(drop)
    os.makedirs(f"{args.work}/refused", exist_ok=True)
    with open(f"{args.work}/refused/{args.seed}_{p.n}_{min(drop)}.txt", "w") as f: f.write(said + "\n" + "".join(b.source() for b in blamed))
    left = kept(p.fns, drop)
    if more := len(p.fns) - len(left) - len(drop): p.tally["functions dropped with a refused callee"] += more
    p.fns = left
    if not p.fns: raise Lost("Blood refused every function")


def answered(p, args, said, why):
    """Take in what the prover said about the whole program."""
    fns = p.fns
    if why == "timeout":
        # One slow goal holds up the whole file: ask again about each function with only what it calls.
        p.tally["files that timed out and were asked again by function"] += 1
        for f, (alone, w) in zip(fns, prove(args.pinned, f"{args.work}/again", [closure(f, fns) for f in fns], f"{args.work}/wagain", PROVE_SECS / 2)):
            if f.name in alone: said[f.name] = alone[f.name]
            else: print(f"program {p.n}: {f.name} alone also gets no verdict ({w})", flush=True)
            if w not in ("", "timeout"): why = w
        if all(f.name in said or not (f.reqs or f.enss) for f in fns): why = ""
    for f in fns: p.tally["verdict " + said[f.name][0] if f.name in said else "no contract and never called: bprove does not list it" if not f.reqs and not f.enss and not why else "no verdict: bprove " + ("timed out" if why == "timeout" else "failed")] += 1
    if why:
        keep = f"{args.work}/noverdict"
        os.makedirs(keep, exist_ok=True)
        with open(f"{keep}/{args.seed}_{p.n}.blood", "w") as f: f.write(text_of(fns))
        print(f"program {p.n}: bprove gave no full answer ({why}); saved {keep}/{args.seed}_{p.n}.blood", flush=True)
        if why != "timeout": raise Lost("bprove failed: " + why)
    for f in fns:
        if said.get(f.name, ("",))[0] == "UNSUPPORTED": p.tally["unsupported: " + re.sub(r"\b(f|t|i|k)\d+\b", "NAME", re.sub(r"^line \d+: ", "", said[f.name][1][-1]))] += 1
    p.said = said


def compared(p, f, alone, why, how, args):
    """The verdict on `f` must not depend on what else was in the run."""
    if why or f.name not in p.said or f.name not in alone:
        p.tally[f"batched against {how}: not compared, no verdict"] += 1
        return
    p.tally[f"batched against {how}: compared"] += 1
    if alone[f.name][0] == p.said[f.name][0]: return
    keep = f"{args.work}/batching/{args.seed}_{p.n}_{f.name}"
    os.makedirs(keep, exist_ok=True)
    with open(f"{keep}/file.blood", "w") as g: g.write(text_of(p.fns))
    with open(f"{keep}/alone.blood", "w") as g: g.write(text_of(closure(f, p.fns)))
    what = f"program {p.n}: {f.name} is {p.said[f.name][0]} in its file but {alone[f.name][0]} {how}"
    args.differ.append(what)
    print(f"BATCHING BUG: {what}\n  saved: {keep}", flush=True)


def judged(p, args):
    for b in judge(p.binary, p.fns, p.said, random.Random(f"{args.seed}/{p.n}/inputs"), p.tally):
        p.tally[b.kind] += 1
        p.bugs.append(b)
        if b.kind == "SOUNDNESS BUG": args.stop.set()
        # Saved before shrinking too, so that nothing after this can lose it.
        save(b, args.work, f"{args.seed}_{p.n}", p.original)
        if len(p.bugs) <= 3: save(shrink(b, args.pinned, args.work, p.n), args.work, f"{args.seed}_{p.n}", p.original)


def alone(singles, n, args):
    """What bprove says about each of `singles` with only what it calls, and about two of them in a process of their own."""
    # Folders of their own: a proof saved by the run on whole programs would hide a difference.
    def ask(some): return prove(args.pinned, f"{args.work}/alone", [closure(f, fns) for _, f, fns in some], f"{args.work}/b", PROVE_SECS / 2)
    out = [(p, f, *got, "alone") for (p, f, _), got in zip(singles, ask(singles))] if singles else []
    for one in random.Random(f"{args.seed}/{n}/single").sample(singles, min(len(singles), 2)):
        wiped(f"{args.work}/b")
        out.append((*one[:2], *ask([one])[0], "a process of its own"))
    return out


def batch(ps, args, pool):
    """Compile, prove and judge some programs, with one run of the prover for all of them."""
    low = disk_low()
    if low and not args.low: args.low.append(low)
    if args.low or args.stop.is_set():
        for p in ps: p.tally["programs not started: disk space" if args.low else "programs not started after a soundness bug"] += 1
        return
    try:
        with ThreadPoolExecutor(2 if args.jobs > 2 else 1) as provers:
            def proofs(asked):
                singles = [(p, f, fns) for p, fns in asked if p.n % args.alone == 0 for f in fns if f.reqs or f.enss]
                return (provers.submit(prove, args.pinned, f"{args.work}/vc", [fns for _, fns in asked], f"{args.work}/w"), provers.submit(alone, singles, ps[0].n, args)) if asked else ()
            # The proofs need not wait for the build: the preflight has said which functions Blood refuses.
            guess = [(p, fns) for p in ps if (fns := kept(p.fns, args.refused.get(p.n, ())))]
            began, running = time.time(), proofs(guess)
            compiled(ps, args)
            building = time.time() - began
            there = [(p, p.fns) for p in ps if not p.lost]
            if there != guess:
                for r in running: r.exception()
                running = proofs(there)
            got, singles = [r.result() for r in running] or ((), ())
        proving = time.time() - began
        for (p, _), (said, why) in zip(there, got): guarded(lambda p, args: answered(p, args, said, why), p, args)
        for p, f, *rest in singles:
            if not p.lost: compared(p, f, *rest, args)
        t = time.time()
        list(pool.map(lambda p: guarded(judged, p, args), ps))
        TIMES.append((building, proving, time.time() - t, ps[0].n))
    finally:
        for d in [f"prog{p.n}" for p in ps] + [f"shrink{p.n}" for p in ps] + ["vc", "w", "again", "wagain", "alone", "b"]: shutil.rmtree(f"{args.work}/{d}", ignore_errors=True)


# ---------------------------------------------------------------- does the detector work?

LIAR = r"""import re, sys, time
sys.stdout.reconfigure(encoding="utf8", newline="\n")
texts = [(p, open(p, encoding="utf8").read()) for p in sys.argv[1:]]
if any("\nfn x_crash" in t for _, t in texts): sys.exit(3)
if any("\nfn x_hang" in t for _, t in texts): time.sleep(60)
SAY = {"p": "PROVED       {} (line 1): 1 checks", "i": "IMPOSSIBLE   {} (line 1): no input meets its `requires`, so nothing is proved", "n": "NO CHECKS    {} (line 1)",
       "b": "BROKEN       {} (line 1)\n               line 1: `+` does not overflow, when a = 255"}
SAY["g"], SAY["e"] = SAY["p"], "IF IT ENDS   {} (line 1): 1 checks proved, but it may never return"
for p, t in texts:
    print(p)
    for name in re.findall(r"^fn ([pgiben]_[a-z0-9_]*)\(", t, re.M): print("  " + SAY[name[0]].format(name))
sys.exit(1)
"""


def selftest(work, quick=False):
    """0 when a prover that lies is caught. `quick` keeps one lie of each kind and prints only trouble."""
    u = [("a", "u8")]
    uu = [("a", "u8"), ("b", "u8")]
    F = lambda name, ps, ret, reqs, enss, text, fails=False: Fn(name, ps, ret, fails, reqs, enss, text=text)
    # g_ and _right are honest; everything else must be caught.
    T = [("a", "T")]
    fns = [
        F("g_struct", T + u[:0] + [("b", "u8")], "T", [], ["r.s.x == b && r.n == a.n"], "let q: T = T { s: S { x: 0, ..a.s }, ..a }\n    q.s.x = b\n    q"),
        F("p_struct", T, "T", [], ["r.s.y == a.s.y || a.n != 7"], "T { s: S { y: 0, ..a.s }, ..a }"),
        F("g_fields", [("a", "F")], "u8", [], ["r <= 9 || a is .Num(_)"], "let .Two { a: k1, b: k2 } = a else { return match a { .Num(k3) if k3 > 9 => k3, _ => 0, } }\n    if k1 < 9 && k2 > 0 { k1 } else { 9 }"),
        F("p_fields", [("a", "F")], "i8", [], ["r != -100"], "match a { .Two { a: k1, b: k2 } if k1 == 200 => k2, _ => 0, }"),
        F("g_str", [("a", "str")], "str", ["a.len() < 100"], ["r.len() == a.len() + 4"], 'let t: str = a.clone()\n    t.push("$$\\n\u00e9")\n    t'),
        F("p_str", [("a", "str")], "u64", [], ["r != 3"], 'if a == "\u20ac" { a.len() } else { 0 }'),
        F("p_byte", [("a", "str")], "u8", ["a.len() > 0"], [], "a.byte(1)"),
        F("g_f64", [("a", "f64"), ("b", "f64")], "f64", [], ["r == a || r == b || a != a"], "if a <= b { a } else if a > b { b } else { a }"),
        F("p_f64", [("a", "f64")], "f64", [], ["r == a"], "a"),
        F("g_rec", u, "u8", [], ["r <= 8"], "if a == 0 { 0 } else { g_rec(a / 2) + 1 }"),
        F("p_rec", u, "u8", [], ["r < 8"], "if a == 0 { 0 } else { p_rec(a / 2) + 1 }"),
        F("p_rec_forever", u, "u8", [], ["r == 0"], "if a != 77 { 0 } else { p_rec_forever(a) + 0 }"),
        F("e_rec_forever", u, "u8", [], ["r == 0"], "if a != 77 { 0 } else { 100 - e_rec_forever(a) }"),
        F("e_rec_wrong", u, "u8", [], ["r < 8"], "if a == 0 { 0 } else { e_rec_wrong(a / 2) + 1 }"),
        F("g_chain", [("a", "opt:u8"), ("b", "F")], "u8", [], ["r <= 5 || a.is_some()"], "if a is .Some(k1) && k1 > 5 { k1 } else if b is .Num(k2) && k2 < 5 { k2 } else { 5 }"),
        F("p_chain", [("a", "opt:u8"), ("b", "F")], "u8", [], ["r <= 5"], "if a is .Some(k1) && k1 < 5 { k1 } else if b is .Num(k2) && k2 < 7 { k2 } else { 5 }"),
        F("g_wrap", u, "u8", ["a > 200"], ["r == a - 200"], "a + 56"),
        F("p_wrap", u, "u8", [], ["r > a"], "a + 1"),
        F("g_mut", uu, "u8", [], ["r == a && a <= 100"], "a = b % 100\n    a += 1\n    a"),
        F("p_mut", uu, "u8", [], ["a == b || b != 9"], "a = b / 2\n    1"),
        F("p_mut_arg", u, "u8", ["a < 50"], ["r != 8"], "let t: u8 = 200\n    let q = g_mut(mut t, a)\n    if q == t && t == 8 { t } else { 0 }"),
        F("g_array", [("a", "arr:u8")], "arr:u8", [], ["r[1] == 7 && r.len() == 3"], "let q: [u8; 3] = a\n    q[1] = 7\n    q"),
        F("p_array", [("a", "arr:u8"), ("b", "u8")], "u8", ["b < 4"], [], "a[b.to_u64()]"),
        F("g_tuple", [("a", "(u8, i8)")], "(u8, i8)", [], ["r.0 == a.0 && r.1 == 3"], "let (k1, k2) = a\n    (k1, 3)"),
        F("p_tuple", [("a", "(bool, u64)")], "u64", [], ["r != 5"], "let q = a\n    q.0 = !q.0\n    if q.0 && q.1 == 5 { q.1 } else { 0 }"),
        F("g_typed", u, "u8", [], ["r >= 5"], "if a > 5u8 { a } else { 5u8 }"),
        F("p_typed", u, "u8", [], ["r < 250"], "if a == 250u8 { a } else { 0u8 }"),
        F("n_right", u, "u8", [], [], "a / 2"),
        F("n_wrong", u, "u8", [], [], "a + 1"),
        F("g_true", uu, "u8", ["a <= b"], ["r <= b"], "b - a"),
        F("g_fails", u, "u8", [], ["r < 9"], "if a > 8 { fail Oops { code: 1 } }\n    a", True),
        F("p_one_in_65536", uu, "u8", [], ["r == 0"], "if a == 201 && b == 77 { 1 } else { 0 }"),
        F("p_trap_at_top", u, "u8", [], ["r > a"], "a + 1"),
        F("p_off_by_one", u, "u8", ["a <= 100"], ["r < 100"], "a"),
        F("p_wide", [("a", "u64")], "u64", ["a > 5"], ["r >= a"], "a * 2"),
        F("p_min_over_minus_one", [("a", "i8"), ("b", "i8")], "i8", ["b != 0"], [], "a / b"),
        F("p_loop_assert", u, "u8", [], ["r <= a"], "let s: u8 = 0\n    for i in 0..a { assert s < 200\n    s += 1 }\n    s"),
        F("p_never_ends", u, "u8", [], ["r == 3"], "let x = a\n    while x != 3 { if x > 3 { x -= 1 } }\n    x"),
        F("p_fails", u, "u8", [], ["r < 8"], "if a > 8 { fail Oops { code: 1 } }\n    a", True),
        F("p_empty_vec", [("a", "vec:u8")], "u8", [], ["r >= 0"], "a[0]"),
        F("p_option", [("a", "opt:i8")], "i8", [], ["r != -7"], "a ?? 3"),
        F("p_enum", [("a", "E"), ("b", "bool")], "bool", [], ["r == b"], "match a { .A => b, .B => b, .C => true, }"),
        F("b_right", u, "u8", [], ["r > 0"], "a + 1"),
        F("b_wrong", u, "u8", [], ["r <= a"], "a / 2"),
        F("i_right", u, "u8", ["a > 5", "a < 3"], ["r == a"], "a"),
        F("i_wrong", u, "u8", ["a > 5", "a < 7"], ["r == a"], "a"),
    ]
    if quick: fns = [f for f in fns if f.name in ("g_true", "p_off_by_one", "p_trap_at_top", "b_wrong", "i_wrong", "n_right", "n_wrong", "e_rec_forever", "e_rec_wrong") or re.search("_(struct|fields|str|byte|f64|rec|chain|wrap|mut|mut_arg|array|tuple|typed)$", f.name)]
    for f in fns:
        if f.name in ("g_wrap", "p_wrap"): f.wrap = True
        if f.name in ("g_mut", "p_mut"): f.modes = {"a": "mut"}
    for f in fns: f.recursive = "_rec" in f.name
    liar = f"{work}/liar.py"
    with open(liar, "w") as f: f.write(LIAR)
    binary, said, _ = build(f"{work}/selftest", [fns])[0]
    if not binary:
        print("selftest: does not compile\n" + said)
        return 2
    # Each function as a program of its own, all in one run.
    got = prove(liar, f"{work}/selftest/vc", [closure(f, fns) for f in fns], f"{work}/wself")
    if any(why for _, why in got):
        print("selftest: verdicts not read: " + next(why for _, why in got if why))
        return 2
    verdicts = {f.name: said[f.name] for f, (said, _) in zip(fns, got)}
    # A program that breaks the run must cost only itself its verdicts.
    for name, want in (("x_crash", "status 3"), ("x_hang", "timeout"), ("x_mute", "no verdict")):
        good, evil = [f for f in fns if f.name in ("g_true", "p_off_by_one")], F(name, u, "u8", [], ["r == a"], "a")
        a, b, c = prove(liar, f"{work}/selftest/vc", [good[:1], [evil], good[1:]], f"{work}/wself", 2)
        if a != ({good[0].name: ("PROVED", [": 1 checks"])}, "") or c != ({good[1].name: ("PROVED", [": 1 checks"])}, "") or b[0] or not b[1].startswith(want):
            print(f"selftest FAILED: {name} in a run with others gives {a}, {b}, {c}")
            return 2
        if not quick: print(f"  ok   {name} costs only itself its verdict: {b[1].splitlines()[0]}")
    bugs = {b.fn.name: b for b in judge(binary, fns, verdicts, random.Random(0), collections.Counter(), interpret=False)}
    ok = True
    for f in fns:
        want = f.name.startswith("p_") or f.name.endswith("_wrong")
        right = want == (f.name in bugs)
        ok &= right
        b = bugs.get(f.name)
        if right and quick: continue
        print(f"  {'ok  ' if right else 'FAIL'} {f.name}: {verdicts[f.name][0]} " + (f"caught, {b.kind} at {pretty(f, b.x)}: {b.why}" if b else "accepted"))
    if not quick or not ok: print("selftest passed" if ok else "selftest FAILED")
    return 0 if ok else 2


def preflight(args, wanted):
    """{program: functions} for the run, or None after naming what is wrong. Needs no prover."""
    start = time.time()
    if selftest(args.work, quick=True) != 0:
        print("preflight: a lying prover was not caught, so no verdict of this run would mean anything")
        return None
    try: check_names(LOST)
    except GeneratorBug: pass
    else:
        print("preflight: the name check accepts the program that was once lost")
        return None
    made, broken = {}, 0
    todo = [(args.seed, n, args.functions, 0.25, args.feature) for n in wanted] + REGRESSIONS
    with multiprocessing.get_context("spawn" if WINDOWS else "fork").Pool(4 if args.jobs > 2 else args.jobs) as pool: ready = pool.map(try_generate, todo, 4)
    for case, fns in zip(todo, ready):
        try: made[case] = fns or generate(*case)
        except Exception as e:
            broken += 1
            save_error(args, case[1], getattr(e, "fns", []), e, case[0], case[3], case[4])
    for f, marks in CONTAINS.items():
        there = {m for case, fns in made.items() if case[4] == f for g in fns for m in features(g)}
        if set(marks) - there:
            print(f"preflight: the generator no longer makes {', '.join(sorted(set(marks) - there))}")
            return None
    folder = f"{args.work}/preflight"
    wiped(folder)
    os.makedirs(folder)
    with open(f"{folder}/package.blood", "w") as f: f.write('Package {\n    name: "preflight"\n}\n')
    cases, places = list(made), []
    for i, case in enumerate(cases):
        text, ends = native_text(made[case], f"p{i}")
        places.append(ends)
        with open(f"{folder}/p{i}.blood", "w") as f: f.write(text)
    code, out, err = command([BLOOD, "check", "."], 600, cwd=folder)
    said, hits, refused = out + err, 0, 0
    for m in re.finditer(r"^\[\w+\] (?:rejected )?([\w ]+): (.*)\n *--> p(\d+)\.blood:(\d+):", said, re.M):
        hits += 1
        # Blood proves some contracts false by itself. That is an answer about the function, not a bad program.
        case = cases[int(m[3])]
        name = next((f.name for end, f in places[int(m[3])] if int(m[4]) <= end), "the driver")
        if m[1].endswith("_static"):
            refused += 1
            if int(m[3]) < len(wanted): args.refused.setdefault(case[1], set()).add(name)
            continue
        broken += 1
        save_error(args, case[1], made[case], GeneratorBug(f"does not compile: {m[1]} in {name}: {m[2][:400]}"), case[0], case[3], case[4])
    if code != 0 and not hits:
        print(f"preflight: blood check failed (status {code}) and names no program:\n{said[:1500]}")
        return None
    if broken:
        print(f"preflight: {broken} generator failures, not running; fix them first")
        return None
    print(f"preflight passed in {time.time() - start:.0f} s: lying prover caught, {len(wanted)} programs and {len(REGRESSIONS)} regression cases compile" + (f", {refused} functions refused by Blood itself" if refused else ""), flush=True)
    return {case[1]: made[case] for case in cases[:len(wanted)]}


def fingerprint(path):
    try:
        with open(path, "rb") as f: return hashlib.sha256(f.read()).hexdigest()[:12]
    except OSError: return "missing"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("programs", nargs="?")
    ap.add_argument("seed", nargs="?", type=int, default=1)
    ap.add_argument("functions", nargs="?", type=int, default=6)
    ap.add_argument("work", nargs="?", default="~/.cache/bprove-fuzz")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--only", type=int, metavar="N")
    ap.add_argument("--preflight", action="store_true")
    ap.add_argument("--feature", choices=FEATURES, help="every program uses this feature and no other of the later ones")
    ap.add_argument("--alone", type=int, default=5, metavar="K", help="every K-th program is also proved function by function")
    args = ap.parse_args()
    for s in {signal.SIGTERM, signal.SIGINT, getattr(signal, "SIGBREAK", signal.SIGINT)}: signal.signal(s, stop)
    args.work = os.path.abspath(os.path.expanduser(args.programs if args.selftest and args.programs else args.work))
    args.folder = args.work
    # Everything this script writes lives in one folder of its own.
    args.work += "/work"
    if disk_low():
        print(f"not running: {disk_low()}")
        return 2
    os.makedirs(args.work, exist_ok=True)
    if args.selftest: return selftest(args.work)
    if not args.programs and not args.preflight: ap.error("say how many programs")
    args.count, args.stop, args.differ, args.low, args.refused = int(args.programs or 0), threading.Event(), [], [], {}
    wanted = range(args.count) if args.only is None else [args.only]
    made = preflight(args, wanted)
    if made is None: return 2
    shutil.rmtree(f"{args.work}/preflight", ignore_errors=True)
    if args.preflight: return 0
    total, bugs, lost = collections.Counter(), [], []
    start, tool, done = time.time(), pin(args), 0
    SPOILED.clear()
    with ThreadPoolExecutor(args.jobs) as pool:
        for k in range(0, len(wanted), BATCH):
            ps = [Program(n, made[n]) for n in wanted[k:k + BATCH]]
            batch(ps, args, pool)
            for p in ps:
                total += p.tally
                bugs += p.bugs
                if p.lost: lost.append((p.n, p.lost))
            done += len(ps)
            line = f"... {done} programs, {total['verdict PROVED']} proved, {total['verdict BROKEN']} broken, {len(bugs)} wrong verdicts, {len(lost)} lost, {len(args.differ)} batching differences, {time.time() - start:.0f} s"
            print(line, flush=True)
            with open(f"{args.folder}/progress.txt", "a") as f: f.write(f"seed {args.seed}, bprove {tool} {line}\n")
    print(f"\n{done} programs, seed {args.seed}, {args.functions} functions each, {time.time() - start:.0f} s, bprove binary {tool}")
    print("  compiling {:.0f} s and at the same time proving {:.0f} s, then running {:.0f} s".format(*[sum(t[i] for t in TIMES) for i in range(3)]))
    for k in sorted(k for k in total if isinstance(k, str)): print(f"  {total[k]:7}  {k}")
    used = sorted({k[1] for k in total if isinstance(k, tuple)})
    if used: print("  functions that use            PROVED  BROKEN  NOT PROVED  IF IT ENDS  other")
    for f in used:
        by = {k[2]: v for k, v in total.items() if isinstance(k, tuple) and k[1] == f}
        four = [by.pop(v, 0) for v in ("PROVED", "BROKEN", "NOT PROVED", "IF IT ENDS")]
        print(f"    {f:41}" .replace("literal with $$, an escape or non-ASCII", "literal: $$, escape, non-ASCII")[:32] + "{:6}{:8}{:12}{:12}{:7}".format(*four, sum(by.values())))
    judged = sum(v for k, v in total.items() if isinstance(k, str) and k.startswith("verdict "))
    if judged: print(f"  {100 * total['verdict PROVED'] / judged:.0f}% of the functions with a verdict are PROVED")
    silent = total["no verdict: bprove timed out"]
    if silent: print(f"  {silent} functions got no verdict because bprove ran out of time; they are not counted as checked")
    checked, wrong = total["PROVED: functions run natively"], []
    if args.low: wrong.append(f"STOPPED EARLY: {args.low[0]}; {total['programs not started: disk space']} programs not started")
    if args.differ: wrong.append(f"{len(args.differ)} verdicts differ between a whole file and the function alone, saved under {args.work}/batching")
    if SPOILED: wrong.append(f"{len(SPOILED)} programs got their verdicts only when asked about alone; the first run of several said: {SPOILED[0]}")
    if bugs: wrong.append(f"{len(bugs)} wrong verdicts, saved under {args.work}/bugs")
    if lost: wrong.append(f"{len(lost)} lost programs ({', '.join(str(n) for n, _ in lost)}), saved under {args.work}/errors")
    if not checked: wrong.append(f"no PROVED function was run natively ({total['verdict PROVED']} were PROVED)")
    if wrong: print("NOT CLEAN: " + "; ".join(wrong) + f". {checked} PROVED functions were run natively.")
    else: print(f"CLEAN: 0 wrong verdicts, 0 lost programs, {checked} PROVED functions run natively")
    return 1 if bugs else 2 if wrong else 0


if __name__ == "__main__":
    if not os.access(BLOOD, os.X_OK): give_up("blood is not installed")
    try: code = main()
    except Exception:
        traceback.print_exc()
        give_up("the fuzzer failed")
    sys.exit(code)
