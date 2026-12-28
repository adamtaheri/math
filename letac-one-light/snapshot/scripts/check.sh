#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
if grep -rnE --include='*.lean' '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|run_tac)\b' Letac.lean Letac scripts; then
  echo "Unexpected proof escape or unreviewed construct" >&2
  exit 1
fi
lake build
for audit in scripts/Audit.lean scripts/Signatures.lean; do
  out="$(lake env lean "$audit")"
  printf '%s\n' "$out"
  expected="$(grep -c '^#print axioms ' "$audit")"
  actual="$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' <<< "$out")"
  if [[ "$actual" != "$expected" || "$actual" == 0 ]] || grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]' <<< "$out"; then
    echo "Inspect axiom dependencies in $audit" >&2
    exit 1
  fi
  echo "Checked $actual declarations in $audit."
done
lake env lean scripts/All.lean
