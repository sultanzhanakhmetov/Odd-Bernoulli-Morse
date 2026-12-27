#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bash check.sh | tee "$tmp/audit"
lake env lean -DwarningAsError=true Statement.lean | tee "$tmp/statement"
for theorem in OddBernoulli.mainGoal_proved OddBernoulli.odd_bernoulli_morse bernoulli_morse_explicit; do
  grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit" "$tmp/statement" || {
    echo "Missing or unexpected axiom report for $theorem" >&2
    exit 1
  }
done
echo "All three axiom checks passed."
