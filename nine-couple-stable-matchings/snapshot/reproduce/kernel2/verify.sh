#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
mode=${1:-proof}
case "$mode" in proof|trace|all) ;; *) exit 2;; esac
root=$PWD
export PRIMARY=$(cd "${PRIMARY:-../M9-complete}" && pwd)
export FORMAL=$(cd "${FORMAL:-../formal}" && pwd)
sha256sum --quiet -c SHA256SUMS
pinned() {
  (cd "$1"; echo "$2  SHA256SUMS" | sha256sum --quiet -c -;sha256sum --quiet -c SHA256SUMS)
}
pinned "$PRIMARY" 9dbac383e00666c94309e7d28449baf9d82eddd8e37624999542b6a71fb8f2f4
pinned "$FORMAL" 757426d2f6a7e0d282a8451c01d6c186e273fa1bbf9757cc3e431e1a043b4116
python3 literal.py logs/lift62.txt | cmp - src/Raw62.lean
python3 workload.py "$PRIMARY/results/fast72.tsv" | cmp - logs/workload.txt
mkdir -p build
if [[ $mode != trace ]]; then
  compiler=${LEAN:-lean}
  "$compiler" --version | grep '4.33.1'
  fresh=$(mktemp -d "$root/build/kernel.XXXXXXXX")
  export LEAN_PATH="$fresh"
  compile(){
    local src=$1 n=$2
    echo "Checking $n"
    "$compiler" -j1 -R "$src" -s131072 -o "$fresh/$n.olean" "$src/$n.lean" >"$fresh/$n.log" || { cat "$fresh/$n.log"; exit 1; }
    if grep -E 'sorryAx|Lean.ofReduceBool|native_decide|declaration uses .sorry' "$fresh/$n.log"; then exit 1; fi
  }
  for name in ChainIdeals Lattice UpperCut PairCost Size79 FiniteChain CoverCycle Frontier Case79 FilterCount Root Realize Lower420 LowerUnified Maximum Projection Port; do
    compile "$PRIMARY/lean" "$name"
  done
  compile "$FORMAL/referee" ExactCut
  for name in Layer Trace Orbit Restrict Exhaust Alloc Bridge; do compile "$FORMAL/src" "$name";done
  for name in Engine Caps Link RouteAll Semantic Pilot Expand Raw62; do
    compile src "$name"
    cat "$fresh/$name.log" >> "$fresh/proof.log"
  done
  diff logs/proof.log "$fresh/proof.log"
  echo "Lean proof replay passed"
fi
if [[ $mode != proof ]]; then
  if [[ -z ${GRAPH:-} ]]; then
    export GRAPH=$root/build/graph
    mkdir -p "$GRAPH"
    (cd "$GRAPH"
     for x in cache reverse;do
       g++ -std=c++20 -march=native -O3 "$PRIMARY/inputs/$x.cpp" -o "$x"
       "./$x" >"$x.log" 2>"$x.err"
     done)
  fi
  bash probe.sh
  echo "Cost-62 native comparison passed"
fi
