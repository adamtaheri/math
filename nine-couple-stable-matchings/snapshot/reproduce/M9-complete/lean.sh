#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"
compiler=${LEAN:-lean}
"$compiler" --version
export LEAN_PATH="$PWD/../build/lean"
mkdir -p "$LEAN_PATH"
for name in ChainIdeals Lattice UpperCut PairCost Size79 FiniteChain CoverCycle Frontier Case79 FilterCount Root Realize Lower420 LowerUnified Maximum Projection Port; do
 echo "--- $name"
 "$compiler" -j1 -o "$LEAN_PATH/$name.olean" "$name.lean"
done
