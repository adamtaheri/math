#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean=${LEAN:-lean}
"$lean" --version
export LEAN_PATH="$tmp"
for name in Graph Edges Routing Cuts LiteralCuts Rotation Check Links Cells Sphere Disk Support Local Blocks Sum Upper Lower Cycle Exact Straight Answer Incident
do
    echo "Checking $name"
    "$lean" --trust=0 -j1 -M6200 -s65536 -o "$tmp/$name.olean" "$name.lean"
done
