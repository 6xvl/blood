#!/usr/bin/env bash
# usage: apps/bprove/check-contracts.sh [--update]   every contract file must get the verdicts in contracts/expected.txt
# A trap that becomes PROVED is a soundness bug. --update rewrites the file: read its diff before committing.
set -euo pipefail
CDPATH= cd -- "$(dirname -- "$0")"
got=$(mktemp); trap 'rm -f "$got"' EXIT
for f in contracts/*.blood; do
  [ "$f" = contracts/package.blood ] && continue
  echo "$f"
  # Status 1 only says that some contract isn't proved; anything else means that there are no verdicts.
  out=$(./prove.sh "$f") || [ $? -eq 1 ] || { echo "$out"; exit 2; }
  sed -nE 's/^  ([A-Z][A-Z ]*[A-Z])  +([A-Za-z_0-9.]+).*/  \1 \2/p' <<<"$out"
done > "$got"
if [ "${1:-}" = --update ]; then cp "$got" contracts/expected.txt; else diff -u contracts/expected.txt "$got" && echo "ok: $(grep -c '^  ' "$got") verdicts as expected"; fi
