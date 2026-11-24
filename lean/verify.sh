#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
if grep -nE '\b(sorry|admit|sorryAx)\b|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' ./*.lean; then
  exit 1
fi

log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build 2>&1 | tee "$log"
if grep -nE 'sorryAx|^warning:' "$log"; then
  exit 1
fi
if ! grep -q 'depends on axioms:' "$log"; then
  echo "The Lean axiom report was missing." >&2
  exit 1
fi
if grep 'depends on axioms:' "$log" | grep -vF '[propext, Classical.choice, Quot.sound]'; then
  echo "An axiom report differed from the expected Lean foundations." >&2
  exit 1
fi

modules=()
for file in ./*.lean; do
  name=$(basename "$file" .lean)
  modules+=("$name")
done
LEAN_NUM_THREADS=1 lake env leanchecker --verbose "${modules[@]}"
