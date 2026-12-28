#!/usr/bin/env bash
# Run with lake env bash check.sh from the repository root.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1
root=$(pwd -P)
[ -e "$root/lean/Minimum.lean" ] || { echo 'Run from the project root.' >&2; exit 1; }
lean --version | grep -F 'version 4.24.0'
mkdir -p .build
work=$(mktemp -d "$root/.build/run.XXXXXXXX")
echo "Logs and objects in $work"
mkdir "$work/objects"
(
    cd lean
    export LEAN_PATH="$work/objects:${LEAN_PATH:-}"
    for name in Minimum Gaussian; do
        lean -j2 -DwarningAsError=true -o "$work/objects/$name.olean" "$name.lean"
    done
)
python3 tools/verify.py "$work/replay" "$work/objects" lean -- Gaussian -- Attain.minimum Attain.gaussian
