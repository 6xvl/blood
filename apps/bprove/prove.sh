#!/usr/bin/env bash
# usage: ANTT_HOME=/path/to/rattle/antt apps/bprove/prove.sh FILE.blood..   proves the contracts in those files
# BPROVE names the built tool (default: bprove on PATH), BPROVE_WORK a folder for saved proofs.
set -euo pipefail
: "${ANTT_HOME:?set it to the antt folder of a built github.com/anthropics/rattle checkout}"
W=${BPROVE_WORK:-$HOME/.cache/bprove}; mkdir -p "$W/src"
# bprove doesn't check types or ownership, so a verdict on code that Blood refuses would mean nothing.
for f in "$@"; do
  said=$(cd "$(dirname "$f")" && blood check 2>&1) || { echo "$said" | tail -20; echo "$f: blood check must pass first: no verdicts"; exit 2; }
done
printf '{"name": "vc", "mounts": {"std": "%s/lib", "native": "%s/lib/native"}, "native-extensions": ["nat"]}' "$ANTT_HOME" "$ANTT_HOME" > "$W/antt-project.json"
# One run at a time per folder: two would check each other's theorems.
ANTT="$ANTT_HOME/target/release/antt" exec flock "$W/lock" "${BPROVE:-bprove}" "$W" "$@"
