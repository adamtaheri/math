#!/usr/bin/env bash
# Usage: bash replay-lean.sh /absolute/path/to/built/mathlib4
# Put the pinned lean executable on PATH first.
set -euo pipefail
mathlib=$(cd "${1:?Supply the built mathlib4 directory}" && pwd)
cd "$(dirname "$0")"
test -d "$mathlib/.lake/build/lib/lean" || { echo 'Mathlib must be built first' >&2; exit 1; }
export LEAN_PATH="$PWD:$mathlib/.lake/build/lib/lean"
for p in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
    if test -d "$p"; then export LEAN_PATH="$LEAN_PATH:$p"; fi
done
lean --version
for module in SpeedCore Charge Base Lower Reduction Blocking Pair Model Seeds Row Cover Extension Witness Verifier Prover Speed Sound SpeedProof00 SpeedProof01 SpeedProof02 SpeedProof03 SpeedProof04 SpeedProof05 SpeedProof06 SpeedProof07 SpeedProof08 SpeedProof09 SpeedProof10 SpeedProof11 SpeedProof12 SpeedProof13 SpeedProof14 SpeedProof15 SpeedProof16 SpeedChecked Main Extremal Interval; do
    echo "Checking $module"
    LEAN_NUM_THREADS=1 leanchecker -v "$module"
done
