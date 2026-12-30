#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
primary=$(cd "${PRIMARY:-../M9-complete}" && pwd)
mode=${1:-record}
sha256sum --quiet -c SHA256SUMS
for x in results/*.tsv;do python3 src/ledger.py "$x" "${x%.tsv}.err";done
python3 comparison.py . "$primary"
python3 src/recount.py "$primary" | diff results/recount.log -
(cd "$primary" && python3 witness.py) | diff results/recount.log -
if [[ "$mode" == record ]];then exit 0;fi
case "$mode" in all|last|gains|tails) ;; *) exit 2 ;; esac
export LC_ALL=C
base=$PWD
mkdir -p build
cd build
if [[ ! -f cache.bin || ! -f cost.bin ]];then
 if [[ -f "$primary/build/cache.bin" && -f "$primary/build/cost.bin" ]];then
  cp "$primary/build/cache.bin" "$primary/build/cost.bin" .
 else
  g++ -O3 -march=native -std=c++20 "$primary/inputs/cache.cpp" -o cache
  ./cache >cache.log 2>cache.err
  g++ -O3 -march=native -std=c++20 "$primary/inputs/reverse.cpp" -o reverse
  ./reverse 2>reverse.err
 fi
fi
sha256sum -c "$primary/inputs/temporary.sha256"
g++ -O3 -march=native -std=c++20 -fopenmp ../src/route_test.cpp -o route_test
./route_test
if [[ "$mode" == gains || "$mode" == all ]];then
 bash "$base/src/run.sh" | tee transfer.log
 diff "$base/results/transfer.log" transfer.log
 g++ -O3 -march=native -std=c++20 ../src/cutproof.cpp -o cutproof
 for k in 62 64 65 66 67 68 69 70 71 72; do
  ./cutproof "$k" >c$k.out
  diff "$base/results/c$k.out" c$k.out
 done
fi
if [[ "$mode" == gains ]];then exit 0;fi
g++ -O3 -march=native -fopenmp -std=c++20 ../src/dispatch.cpp -o check
run(){
 local k=$1 score=$2 split=$3 prefix=$4
 ./check "$score" "$k" "$split" "${WORKERS:-4}" >"$prefix$k.tsv" 2>"$prefix$k.err"
 python3 ../src/ledger.py "$prefix$k.tsv" "$prefix$k.err"
 diff <(sort -n "$prefix$k.tsv") <(sort -n "../results/$prefix$k.tsv")
}
run 67 420 13 p
if [[ "$mode" == all ]];then for k in 62 64 65 66 67 68 69 70;do run "$k" 421 15 h;done;fi
if [[ "$mode" != last ]];then run 71 421 15 p;fi
run 72 421 15 p
