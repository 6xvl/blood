#!/usr/bin/env bash
# usage: ANTT_HOME=/path/to/rattle/antt apps/bprove/prove.sh FILE.blood..   proves the contracts in those files
# BPROVE names the built tool (default: bprove on PATH), BPROVE_WORK a folder for saved proofs. Set BPROVE_CHECKED when the
# files have already passed `blood check`. Exit status: 0 all proved, 1 something isn't, 2 no verdicts.
set -uo pipefail
no() { echo "$1: no verdicts" >&2; exit 2; }
[ $# -gt 0 ] || no "usage: prove.sh FILE.blood.."
[ -x "${ANTT_HOME:-}/target/release/antt" ] || no "ANTT_HOME must name the antt folder of a built github.com/anthropics/rattle checkout"
tool=$(command -v -- "${BPROVE:-bprove}") || no "bprove isn't built, or BPROVE doesn't name it"
command -v flock > /dev/null || no "flock is missing"
W=${BPROVE_WORK:-$HOME/.cache/bprove}; mkdir -p -- "$W/src" || no "$W can't be written"
files=()
for f in "$@"; do
  p=$(realpath -e -- "$f") || no "$f"
  files+=("$p")
  # bprove doesn't check types or ownership, so a verdict on code that Blood refuses would mean nothing. The file is named, not
  # just its folder: Blood then also refuses one that no package loads.
  [ -n "${BPROVE_CHECKED:-}" ] || said=$(cd -- "$(dirname -- "$p")" && blood check "$p" 2>&1) || { tail -20 <<<"$said"; no "$f must pass blood check first"; }
done
printf '{"name": "vc", "mounts": {"std": "%s/lib", "native": "%s/lib/native"}, "native-extensions": ["nat"]}' "$ANTT_HOME" "$ANTT_HOME" > "$W/antt-project.json" || no "$W can't be written"
# One run at a time per folder: two would check each other's theorems.
out=$(ANTT="$ANTT_HOME/target/release/antt" flock "$W/lock" "$tool" "$W" "${files[@]}"); code=$?
printf '%s\n' "$out"
# A crash also ends with status 1, so only the closing count shows that every file got its verdicts.
[ $code -le 1 ] && grep -qE '^[0-9]+ of [0-9]+ proved, ' <<<"$(tail -1 <<<"$out")" || no "bprove stopped early (status $code)"
exit $code
