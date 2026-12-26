#!/usr/bin/env bash
# usage: ANTT_HOME=/path/to/rattle/antt apps/bprove/prove-refuses.sh   on Linux, or in Git Bash on Windows
# bprove must give no verdicts, status 2, on code that Blood hasn't accepted or without its tools. BPROVE names the built tool.
set -uo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
t=$(mktemp -d) || exit 2; trap 'rm -rf -- "$t"' EXIT
exe=; [ "${OS:-}" = Windows_NT ] && { exe=.exe; t=$(cygpath -m "$t"); }  # Git Bash doesn't translate every /tmp/.. path
export BPROVE_WORK=$t/work; unset BPROVE_CHECKED
tool=${BPROVE:-bprove}
p=$t/p; mkdir -p "$p/src/bad" "$p/other" "$t/decoy/src"
printf 'Package {\n    name: "p"\n    src: "src"\n}\n' | tee "$t/decoy/package.blood" > "$p/package.blood"
good='fn g(a: u64) -> u64 ensures { r => r == a } { a }'
printf 'namespace p\n%s\n' "$good" | tee "$t/decoy/src/x.blood" > "$p/src/ok.blood"
for f in src/.h.blood src/x.bld other/x.blood; do printf 'namespace p\n%s\nfn broken() -> u64 { "no" }\n' "$good" > "$p/$f"; done
for s in true false; do mkdir -p "$t/$s/target/release"; cp "$(type -P $s)" "$t/$s/target/release/antt$exe"; done
bad=0
want() { # want STATUS NAME COMMAND..
  local w=$1 n=$2; shift 2
  "$@" > "$t/out" 2>&1; local s=$?
  if [ $s -ne "$w" ] || { [ "$w" = 2 ] && grep -q '^  PROVED' "$t/out"; }; then echo "FAILED $n: status $s, wanted $w"; cat "$t/out"; bad=1; else echo "ok $n"; fi
}
cd "$p" || exit 2
want 0 "a good file" "$tool" src/ok.blood
want 2 "a hidden file" "$tool" src/.h.blood
want 2 "another extension" "$tool" src/x.bld
want 2 "a file outside src" "$tool" other/x.blood
want 2 "a missing file" "$tool" src/none.blood
want 2 "no file" "$tool"
want 2 "no ANTT_HOME" env -u ANTT_HOME "$tool" src/ok.blood
want 2 "a wrong ANTT_HOME" env ANTT_HOME="$t" "$tool" src/ok.blood
want 2 "an AnTT that crashes" env ANTT_HOME="$t/false" "$tool" src/ok.blood
want 2 "an AnTT that says nothing" env ANTT_HOME="$t/true" "$tool" src/ok.blood
want 2 "no bprove" env BPROVE="$t/none" "$here/check-contracts.sh"
want 2 "a bprove that crashes" env BPROVE="$(type -P false)" "$here/check-contracts.sh"
want 2 "a bprove that says nothing" env BPROVE="$(type -P true)" "$here/check-contracts.sh"
want 2 "a work folder that can't exist" env BPROVE_WORK="$p/package.blood/w" "$tool" src/ok.blood
cp other/x.blood src/x.blood
echo "fn (" > src/no.blood
want 2 "a file that Blood refuses" "$tool" src/x.blood
want 2 "a good file beside one that Blood refuses" "$tool" src/ok.blood src/x.blood
want 2 "a file that does not parse, called checked" env BPROVE_CHECKED=1 "$tool" src/no.blood
want 2 "CDPATH pointing at another package" env CDPATH="$t/decoy" "$tool" src/x.blood
exit $bad
