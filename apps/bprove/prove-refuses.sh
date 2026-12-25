#!/usr/bin/env bash
# usage: apps/bprove/prove-refuses.sh   prove.sh must give no verdicts, status 2, on code that Blood hasn't accepted or without its tools
set -uo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
t=$(mktemp -d) || exit 2; trap 'rm -rf -- "$t"' EXIT
export BPROVE_WORK=$t/work; unset BPROVE_CHECKED
p=$t/p; mkdir -p "$p/src/bad" "$p/other" "$t/decoy/src"
printf 'Package {\n    name: "p"\n    src: "src"\n}\n' | tee "$t/decoy/package.blood" > "$p/package.blood"
good='fn g(a: u64) -> u64 ensures { r => r == a } { a }'
printf 'namespace p\n%s\n' "$good" | tee "$t/decoy/src/x.blood" > "$p/src/ok.blood"
for f in src/.h.blood src/x.bld other/x.blood; do printf 'namespace p\n%s\nfn broken() -> u64 { "no" }\n' "$good" > "$p/$f"; done
bad=0
want() { # want STATUS NAME COMMAND..
  local w=$1 n=$2; shift 2
  "$@" > "$t/out" 2>&1; local s=$?
  if [ $s -ne "$w" ] || { [ "$w" = 2 ] && grep -q '^  PROVED' "$t/out"; }; then echo "FAILED $n: status $s, wanted $w"; cat "$t/out"; bad=1; else echo "ok $n"; fi
}
cd "$p" || exit 2
want 0 "a good file" "$here/prove.sh" src/ok.blood
want 2 "a hidden file" "$here/prove.sh" src/.h.blood
want 2 "another extension" "$here/prove.sh" src/x.bld
want 2 "a file outside src" "$here/prove.sh" other/x.blood
want 2 "a missing file" "$here/prove.sh" src/none.blood
want 2 "no ANTT_HOME" env -u ANTT_HOME "$here/prove.sh" src/ok.blood
want 2 "a wrong ANTT_HOME" env ANTT_HOME="$t" "$here/prove.sh" src/ok.blood
want 2 "no bprove" env BPROVE="$t/none" "$here/prove.sh" src/ok.blood
want 2 "a bprove that crashes" env BPROVE="$(command -v false)" "$here/prove.sh" src/ok.blood
want 2 "a bprove that says nothing" env BPROVE="$(command -v true)" "$here/prove.sh" src/ok.blood
want 2 "a work folder that can't exist" env BPROVE_WORK="$p/package.blood/w" "$here/prove.sh" src/ok.blood
cp other/x.blood src/x.blood
want 2 "a file that Blood refuses" "$here/prove.sh" src/x.blood
want 2 "CDPATH pointing at another package" env CDPATH="$t/decoy" "$here/prove.sh" src/x.blood
exit $bad
