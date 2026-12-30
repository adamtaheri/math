#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-record}
sha256sum --quiet -c SHA256SUMS
for x in results/*.tsv; do python3 src/ledger.py "$x" "${x%.tsv}.err"; done
python3 src/budget.py results/cache.log
python3 witness.py
if [[ "$mode" == record ]];then exit 0;fi
here=$PWD
mkdir -p build
cd build
export LC_ALL=C
compile(){ g++ -std=c++20 -O3 -march=native -fopenmp "$2" -o "$1"; }
case "$mode" in
  all|controls|exact|last|kernels) ;;
  *) echo 'Choose record, kernels, controls, exact, last or all'; exit 2 ;;
esac
if test -f "$here/src/normcheck.cpp";then
 g++ -O2 -std=c++17 "$here/src/normcheck.cpp" -o checkMatrices
 ./checkMatrices
fi
if [[ "$mode" == kernels ]];then exit 0;fi
if [[ "$mode" == all ]];then
 (cd "$here/inputs/prereq"; TMPDIR="$here/build" sh check.sh)
fi
if [[ ! -f cache.bin || ! -f cost.bin ]]; then
 compile cache "$here/inputs/cache.cpp"
 ./cache >cache.log 2>cache.err
 diff <(awk '{print $1,$2,$3}' cache.log) <(awk '{print $1,$2,$3}' "$here/results/cache.log")
 compile reverse "$here/inputs/reverse.cpp"
 ./reverse 2>reverse.err
fi
sha256sum -c "$here/inputs/temporary.sha256"
python3 "$here/src/auditmap.py"
for x in farm orbit fast;do compile "$x" "$here/src/$x.cpp";done
run(){
 local bin=$1 goal=$2 t=$3 split=$4 label=$5
 "./$bin" "$goal" "$t" "$split" "${WORKERS:-3}" 0 >"$label.tsv" 2>"$label.err"
 python3 "$here/src/ledger.py" "$label.tsv" "$label.err"
 diff <(sort -n "$label.tsv") <(sort -n "$here/results/$label.tsv")
}
if [[ "$mode" == controls || "$mode" == all ]];then
 run farm 420 67 13 unreduced67
 run orbit 420 67 13 orb67
 run fast 420 67 13 f67
 run orbit 421 70 15 orb70
fi
if [[ "$mode" == all ]];then
 for k in 62 64 65 66 67 68 69;do run fast 421 "$k" 15 "budget$k";done
fi
if [[ "$mode" == exact || "$mode" == all ]];then
 run orbit 421 71 15 orb71
fi
if [[ "$mode" == last || "$mode" == all ]];then
 run fast 421 72 15 fast72
fi
