#!/usr/bin/env bash
# Run from a disposable, fresh extraction. No downloads.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
export LC_ALL=C
unset PYTHONOPTIMIZE PRIMARY FORMAL REPLAY GRAPH PARTS LEAN_PATH
[[ $# == 1 ]] || { echo "Usage: bash run.sh {records|lean|example|full}" >&2; exit 2; }
sha256sum -c --quiet SHA256SUMS
python3 -c 'import sys; sys.exit(0 if __debug__ else 1)'
case "$1" in
 records)
    bash formal/verify.sh record
    python3 verify-table.py
    ;;
 lean)
    bash formal/verify.sh proof
    bash kernel2/verify.sh proof
    ;;
 example)
    # Make the full graph once. Regenerate, inspect and compare the first case.
    bash kernel2/verify.sh trace
    graph="$root/kernel2/build/graph"
    test -s "$graph/cache.bin"
    g++ -std=c++20 -march=native -O3 -fopenmp -IM9-complete/src -Iindependent/src \
        formal/check/inspect.cpp -lzstd -o kernel2/build/inspect
    (cd "$graph"; "$root/kernel2/build/inspect" 62 1 "$root/kernel2/build/extra.bin") \
        > kernel2/build/jobs.txt 2> kernel2/build/inspection.log
    tail -1 kernel2/build/inspection.log |grep -E '^PASS 62 1 4 3 '
    diff <(awk '{print $1,$2,$3,$4,$5}' M9-complete/results/budget62.tsv) \
         <(awk '{print $1,$2,$3,$4,$5}' kernel2/build/jobs.txt)
    ;;
 full)
    # Recompute both physical traversals and regenerate every certificate from source.
    bash M9-complete/verify.sh all
    bash independent/replay.sh all
    bash formal/verify.sh regenerate
    GRAPH="$root/M9-complete/build" bash kernel2/verify.sh all
    ;;
 *) echo "Unknown mode" >&2; exit 2 ;;
esac
echo "PASS $1"
