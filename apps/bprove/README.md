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

It walks every path of a function and turns each thing that could go wrong into a small theorem: a broken contract, overflow,
division by zero, an index outside a list, a `match` that misses a case. [AnTT](https://github.com/anthropics/rattle), the proof
checker of Rattle, must prove each theorem. A function counts as proved only when AnTT accepted all of them.

## Use

You need Blood 0.0.23, and AnTT built from Rattle commit `3237c14` (`cd antt && cargo build --release --bin antt`). `ANTT_HOME`
names that `antt` folder. That commit does not build on Windows. There, build the same folder of the
[Rattle Foundation's port](https://github.com/rattle-foundation/rattle) at commit `5e4eded` (v0.1.0-preview.3) instead, in a
"x64 Native Tools" prompt. Clone it with `git clone -c core.symlinks=true` and Developer Mode on, since part of its library is
links. It is a
community project without an outside audit, and more than a port: it also accepts some recursive definitions that the original
refuses, and changes the kernel a little. Compared with the original on 254 theorem sets and AnTT's library and test files, its
verdicts differed on five files only, and the original's kernels accepted the finished proofs of those five.

```sh
blood build bprove.main -o bprove          # bprove.exe on Windows
export ANTT_HOME=/path/to/rattle/antt      # PowerShell: $env:ANTT_HOME = "C:\path\to\rattle\antt"
./bprove file.blood                        # a file inside a Blood package
```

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

Exit status: 0 when everything is proved, 1 when something isn't, 2 when there are no verdicts, for whatever reason.

A loop needs its invariant as `assert`s at the start of its body.

## What it covers

Integers of every width, signed and wrapping; `bool`; lengths of `str`, `Vec`, slices and arrays; structs, tuples, enums, `Option`,
`match`; `for` and `while`; calls, `mut` parameters and `fails`.

It tracks how long a list or text is, not what is in it. `f64` values, shifts and bit operations are mostly unknown to it.
Generics, closures, `needs`, constants, `std` calls and functions from other files are `UNSUPPORTED`. So most real code is still
out of reach: of the 588 functions it looks at in Blood's standard library, 11 are proved, 25 are conditional and 525 unsupported.

## How far to trust it

- The translation from Blood to theorems is hand-written and is not itself proved. A mistake there could accept a false contract.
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
