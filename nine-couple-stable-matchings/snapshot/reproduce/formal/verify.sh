#!/usr/bin/env bash
# Run locally from the extracted supplemental package.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
root=$PWD
primary=$(cd "${PRIMARY:-../M9-complete}" && pwd)
replay=$(cd "${REPLAY:-../independent}" && pwd)
mode=${1:-record}
cores=${WORKERS:-4}
mkdir -p build/run build/lean
work=$root/build
logs=$work/run
costs=(62 64 65 66 67 68 69 70 71 72)
sha256sum --quiet -c SHA256SUMS
(cd "$primary"; sha256sum --quiet -c SHA256SUMS)
(cd "$replay"; sha256sum --quiet -c SHA256SUMS)
case "$mode" in record|proof|regenerate) ;; *) exit 2;; esac
if [[ $mode == record ]];then
   bash "$primary/verify.sh" record
   PRIMARY="$primary" bash "$replay/replay.sh" record
   cat logs/comparison.log
   exit
fi
export LEAN_PATH="$work/lean:$primary/build/lean"
compiler=${LEAN:-lean}
compile(){
  local n=$1
  "$compiler" -R src -s131072 -j1 -o "$work/lean/$n.olean" -c "$work/$n.c" "src/$n.lean" >"$logs/$n.log" || { cat "$logs/$n.log";exit 1; }
  if grep -E 'sorryAx|Lean.ofReduceBool|native_decide|declaration uses .sorry' "$logs/$n.log";then exit 1;fi
}
if [[ $mode == proof || $mode == regenerate ]];then
   bash "$primary/lean.sh" >"$logs/base.log"
   diff "$primary/results/lean.log" "$logs/base.log"
   mkdir -p "$work/referee"
   for n in ExactCut Grouped Physical Height Orbit; do
      echo "Checking referee/$n"
      LEAN_PATH="$work/referee:$LEAN_PATH" "$compiler" -R referee -j1 -o "$work/referee/$n.olean" "referee/$n.lean" >"$logs/ref$n.log"
      diff "logs/ref$n.log" "$logs/ref$n.log"
   done
   cp "$work/referee/ExactCut.olean" "$work/lean/ExactCut.olean"
   for n in Layer Trace Orbit Restrict Exhaust Shape Stream StreamProof Alloc CheckAlloc Ambiguous Rosters Dead Case62 Bridge; do
     echo "Checking $n"
     compile "$n"
     diff "logs/kernel/$n.log" "$logs/$n.log"
   done
   python3 check/ambiguous.py data/sets.txt | cmp - src/Ambiguous.lean
   leanc -O3 -o build/alloc build/Alloc.c build/CheckAlloc.c
   build/alloc data/sets.txt | tee "$logs/alloc.log"
   diff logs/alloc.log "$logs/alloc.log"
   if [[ $mode == proof ]];then exit;fi
fi
cxx(){
  local n=$1
  g++ -std=c++20 -march=native -O3 -fopenmp -I"$primary/src" -I"$replay/src" "check/$n.cpp" -lzstd -o "build/$n"
}
cxx decode
if [[ $mode == regenerate ]];then
   if [[ ! -f "$primary/build/cache.bin" || ! -f "$primary/build/cost.bin" ]];then
      (cd "$work"
       g++ -std=c++20 -march=native -O3 "$primary/inputs/cache.cpp" -o cache
       ./cache > cache.log 2>cache.err
       g++ -std=c++20 -march=native -O3 "$primary/inputs/reverse.cpp" -o reverse
       ./reverse 2>reverse.err)
      graph=$work
   else graph=$primary/build;fi
   (cd "$graph";sha256sum -c "$primary/inputs/temporary.sha256")
   for n in dump emit inspect;do cxx "$n";done
   (cd "$graph"; "$work/dump") | cmp - data/sets.txt
fi
mkdir -p forest
if [[ $mode == regenerate ]];then
   for k in "${costs[@]}";do
     (cd "$graph"; "$work/emit" "$k" "$cores" "$root/forest/k$k.bin") >"$work/e$k.tsv" 2>"$logs/e$k.log"
   done
fi
sha256sum -c raw.sha256
python3 check/roster.py "${costs[@]}" | cmp - src/Rosters.lean
if [[ $mode == regenerate ]];then
   leanc -O3 -o build/stream build/Stream.c
   for k in "${costs[@]}";do
     build/decode "forest/k$k.bin" | build/stream |tee "$logs/s$k.log"
     diff "logs/s$k.log" "$logs/s$k.log"
   done
fi
python3 check/trace62.py >build/probe.cpp
g++ -std=c++20 -O3 -march=native -fopenmp -I"$primary/src" build/probe.cpp -lzstd -o build/probe
(cd "$graph"; "$work/probe" 62 1 "$work/debug.bin") > "$work/probe.tsv" 2>"$logs/k62-branch.log"
cmp forest/k62.bin "$work/debug.bin"
diff <(grep '^dead ' logs/k62-branch.log) <(grep '^dead ' "$logs/k62-branch.log")
for k in "${costs[@]}";do
   echo "Checking cost $k"
   (cd "$graph"; "$work/inspect" "$k" "$cores" "$root/forest/k$k.bin") >"$work/i$k.tsv" 2>"$logs/i$k.log"
done
python3 check/ledger.py "$primary" "$work" "$logs" |tee "$logs/comparison.log"
diff logs/comparison.log "$logs/comparison.log"
