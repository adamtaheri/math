#!/usr/bin/env bash
# Run from directory containing rebuilt cache.bin and cost.bin.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mkdir -p edgecheck
cp "$src"/{audit.cpp,proper.py,proper.cpp} edgecheck/
(
 cd edgecheck
 python3 proper.py
 sed '/^\/\/ Additional checks/,$d' audit.cpp > full.cpp
 echo 'int main(){threshold=421;read_cache(".");verify_cache();}' >> full.cpp
 g++ -std=c++20 -O3 -march=native full.cpp -o full
 g++ -std=c++20 -O3 -march=native proper.cpp -o proper
)
./edgecheck/full
./edgecheck/proper
