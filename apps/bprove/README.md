# bprove

Proves `requires`, `ensures` and `assert` in Blood code before it runs, for every input, or shows an input that breaks them.
Part of an unofficial fork of [Blood](https://github.com/anomalyco/blood); not made or endorsed by the Blood team.

```blood
fn average(a: u64, b: u64) -> u64
    ensures { r => (r >= a || r >= b) && (r <= a || r <= b) }
{
    if a <= b { a + (b - a) / 2 } else { b + (a - b) / 2 }
}

fn bad_average(a: u64, b: u64) -> u64
    ensures { r => r <= a || r <= b }
{
    (a + b) / 2
}
```

```
PROVED       average (line 1): 14 checks
BROKEN       bad_average (line 7)
             line 10: `+` does not overflow, when a = 18446744073709551615, b = 1
```

It has Blood's own checker resolve the package, walks every path of a function's checked graph and turns each thing that could go wrong into a small theorem: a broken contract, overflow,
division by zero, an index outside a list, a `match` that misses a case. [AnTT](https://github.com/anthropics/rattle), the proof
checker of Rattle, must prove each theorem. A function counts as proved only when AnTT accepted all of them.

## Use

You need the released Blood 0.0.23 for Linux or Windows (bprove refuses any other build), and AnTT built from Rattle commit `3237c14` (`cd antt && cargo build --release --bin antt`). `ANTT_HOME`
names that `antt` folder. That commit does not build on Windows. There, build the same folder of the
[Rattle Foundation's port](https://github.com/rattle-foundation/rattle) at commit `5e4eded` (v0.1.0-preview.3) instead, in a
"x64 Native Tools" prompt. Clone it with `git clone -c core.symlinks=true` and Developer Mode on, since part of its library is
links. It is a
community project without an outside audit, and more than a port: it also accepts some recursive definitions that the original
refuses, and changes the kernel a little. Compared with the original on 254 theorem sets and AnTT's library and test files, its
verdicts differed on five files only, and the original's kernels accepted the finished proofs of those five.

```sh
blood build --dev --opt 2 bprove.main -o bprove          # bprove.exe on Windows
export ANTT_HOME=/path/to/rattle/antt      # PowerShell: $env:ANTT_HOME = "C:\path\to\rattle\antt"
./bprove file.blood                        # a file inside a Blood package
```

Both flags are needed: Blood takes a release build that holds part of its compiler for a damaged compiler and refuses it, and without
`--opt 2` bprove is twice as slow.

It keeps saved proofs in `bprove` in your cache folder (`~/.cache`, or `%LOCALAPPDATA%` on Windows); `BPROVE_WORK` names another
one. Runs that share it wait for each other. Every file must pass `blood check` first, which bprove runs itself, unless
`BPROVE_CHECKED` says that this was done.

| Verdict | Meaning |
|---|---|
| `PROVED` | the contract holds and nothing traps, for every input that meets `requires` |
| `BROKEN` | it doesn't, with an input that shows it where one was found |
| `NOT PROVED` | no proof and no input found: it may still be true |
| `IF IT ENDS` | proved, but a loop or recursion may never end |
| `CONDITIONAL` | proved, but it calls something that isn't |
| `IMPOSSIBLE` | no input meets `requires` |
| `NO CHECKS` | there was nothing to prove |
| `UNSUPPORTED` | it uses something bprove doesn't model |

`PROVED` is about calls that meet `requires`. If working out `requires` itself traps for some input, the caller gets that trap; the
verdict on the function doesn't mention it, the verdict on a caller does. Running out of memory or stack is not covered.

Exit status: 0 when everything is proved, 1 when something isn't, 2 when there are no verdicts, for whatever reason.

A verdict is given on functions that state `requires` or `ensures`, and on those of the same file that they call; "everything" means
these. Generic functions and methods of a trait `impl` that they call get no line of their own: their `assert`s are checked as part of
the caller. A function that none of these calls is not looked at, not even at its `assert`s.

A loop needs its invariant as `assert`s at the start of its body.

## What it covers

Integers of every width, signed and wrapping; `bool`; lengths of `str`, `Vec`, slices and arrays; structs, tuples, enums, `Option`,
`match`; `for` and `while`; calls, `mut` parameters and `fails`; constants, generic functions, traits, functions from other
files and from `std`.

A function that states `ensures` counts for that contract where it is called, and must be proved itself. Any other one is followed.

It tracks how long a list or text is, not what is in it. `f64` values, shifts and bit operations are mostly unknown to it.
Closures that are kept, `needs`, regions, unions, threads and a generic function on its own, without the types it is used with, are
`UNSUPPORTED`.

On the 95 files of `std` that hold contracts it lists 653 functions: 36 `PROVED`, 93 `CONDITIONAL`, 8 `IF IT ENDS`, 56 `NO CHECKS`,
58 `NOT PROVED`, 21 `BROKEN` and 381 `UNSUPPORTED`, mostly for having too many paths, SIMD, or loads and stores of raw bytes.
`BROKEN` there is not by itself a bug in `std`: a function is held to its `requires` alone, so an input may have private fields that
no caller can give them, such as a hash buffer said to be fuller than it is long. With `BPROVE_CHECKED=1` that run took 8 minutes. At
their peaks bprove used 2.3 GB, `blood` 1.1 GB and AnTT 0.8 GB, since the whole package is loaded. Without it `blood check` runs first,
which peaked at 4.0 GB; how long such a run takes was not measured.

## A new Blood release

bprove reads the checked graph of one exact compiler build, so each release has to be added and tested:

1. Merge the release into this fork, since bprove is built with that release's own `compiler/`.
2. Put the `compiler` hash that `blood --json --version` prints, for Linux and for Windows, in `BUILDS` (`program.blood`).
3. Run `blood test "bprove.*"`, `edges.py`, `prove-refuses.sh` and `check-contracts.sh` on both systems, then `fuzz.py`. An operation
   that is new in the release is `UNSUPPORTED` until it has a row in `ops.blood`.

## How far to trust it

- bprove trusts Blood's checker: names, types, which impl a call reaches, and the lowering to a graph are taken from it as they are.
  The `where` of a refined type is taken as true for every value of it, wherever that value comes from: Blood checks or proves it at each
  place one is made, never lends one as its base type and takes none from C. Only code with `needs { std.Unsafe }` could break that. A
  rule other than limits (`self % 2 == 0`) is not used, and a contract that would need it is `NOT PROVED`.
- The translation from that graph to theorems is hand-written and is not itself proved. A mistake there could accept a false contract.
  Two holes of that kind were found in this version before it was released: giving up on a constant or a call lost paths of the code
  around it. Now every path is counted, and a function whose count doesn't add up is `UNSUPPORTED`.
- What each operator and built-in operation does and when it traps is in the tables of `ops.blood`. `edges.py` compares them with
  compiled code at the edges of every number type, checked and wrapping, and at the ends of short lists and texts: 44,000 operations.
- `contracts/` holds true and deliberately false contracts, including holes that earlier versions had. `check-contracts.sh`
  compares every verdict with `expected.txt` on each commit, on Linux and Windows.
- `fuzz.py` writes random functions, runs the proved ones natively and looks for one that breaks. In five runs
  on this version (seeds 5150, 7331, 8448, 606 and 707) it proved 2,070 functions and none broke. It never generates lists of
  structs, nested enums, slices, `f32` or `match` on tuples. To run it: `BPROVE=$PWD/bprove
  ANTT_HOME=/path/to/rattle/antt python3 apps/bprove/fuzz.py 300 1 4`.
- It assumes that the file passes `blood check`. It runs that first, and `prove-refuses.sh` tests that nothing gets past it.

## Credit

Blood is MIT licensed, by its authors. AnTT is Apache-2.0, by Anthropic, and is not included here. Rudi Cilibrasi's SMT prototype for
Blood contracts showed which cases an earlier version was missing.
