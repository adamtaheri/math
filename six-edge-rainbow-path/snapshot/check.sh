#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for name in check replay referee/replay; do
    echo "Checking $name"
    c++ -O3 -std=c++17 "$name.cpp" -o "$name"
    "./$name" > "$name.actual"
    diff -u "$name.out" "$name.actual"
    cat "$name.actual"
done
