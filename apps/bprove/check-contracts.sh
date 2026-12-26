#!/usr/bin/env bash
# usage: ANTT_HOME=/path/to/rattle/antt apps/bprove/check-contracts.sh [--update]   on Linux, or in Git Bash on Windows
# Every contract file must get the verdicts in contracts/expected.txt. BPROVE names the built tool.
# A trap that becomes PROVED is a soundness bug. --update rewrites the file: read its diff before committing.
set -euo pipefail
CDPATH= cd -- "$(dirname -- "$0")"
got=$(mktemp); trap 'rm -f "$got"' EXIT
for f in contracts/*.blood; do
  [ "$f" = contracts/package.blood ] && continue
  echo "$f"
  # Status 1 only says that some contract isn't proved; anything else means that there are no verdicts. So does a missing count.
  out=$("${BPROVE:-bprove}" "$f") || [ $? -eq 1 ] || { echo "$out"; exit 2; }
  grep -qE '^[0-9]+ of [0-9]+ proved, ' <<<"$out" || { echo "$out"; echo "bprove stopped early: no verdicts"; exit 2; } >&2
  sed -nE 's/^  ([A-Z][A-Z ]*[A-Z])  +([A-Za-z_0-9.]+).*/  \1 \2/p' <<<"$out"
done > "$got"
if [ "${1:-}" = --update ]; then cp "$got" contracts/expected.txt; else diff -u contracts/expected.txt "$got" && echo "ok: $(grep -c '^  ' "$got") verdicts as expected"; fi
