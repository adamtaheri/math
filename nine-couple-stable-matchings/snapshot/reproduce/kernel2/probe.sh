#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
base=$(cd "${PRIMARY:-../M9-complete}" && pwd)
supp=$(cd "${FORMAL:-../formal}" && pwd)
work=$(cd "${GRAPH:-$base/build}" && pwd)
mkdir -p build
(cd "$work";sha256sum -c "$base/inputs/temporary.sha256")
sed '/const int t=cell\[Gs\[id\].c\].t;/a\
 cerr<<"point "<<ahead<<" "<<id<<" "<<m<<" "<<t<<" "<<Gs[id].g<<" "<<msteps;for(int i=0;i<msteps;i++){cerr<<" ";for(int j=0;j<steps[i].k;j++)cerr<<steps[i].port[j];}cerr<<endl;
' "$supp/check/emit.cpp" > build/probe.cpp
g++ -std=c++20 -march=native -O3 -fopenmp -I"$base/src" build/probe.cpp -lzstd -o build/probe
(cd "$work"; "$root/build/probe" 62 1 "$root/build/extra.bin" 2>"$root/build/probe.err")
g++ -std=c++20 -O3 "$supp/check/transport.cpp" -lzstd -o build/transport
zstd -dq --stdout "$supp/data/k62.tags.zst" | build/transport 0 > build/saved.bin
cmp build/saved.bin build/extra.bin
g++ -std=c++20 -march=native -O3 -I"$base/src" raw.cpp -o build/raw
(cd "$work"; "$root/build/raw") >build/lift62.txt 2>build/raw.err
cmp logs/lift62.txt build/lift62.txt
python3 literal.py build/lift62.txt | cmp - src/Raw62.lean
sha256sum build/{extra.bin,lift62.txt}
grep '^point ' build/probe.err > build/trace62.txt
cat build/trace62.txt
if [[ -f logs/trace62.txt ]];then cmp logs/trace62.txt build/trace62.txt; fi
