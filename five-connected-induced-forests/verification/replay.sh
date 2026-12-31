#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B sphere267.py
for run in upper267 cuts267; do
  "${CXX:-g++}" -std=c++17 -O3 "$run.cpp" -o "$tmp/$run"
  "$tmp/$run"
done
