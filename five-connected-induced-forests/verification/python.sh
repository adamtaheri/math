#!/bin/sh
set -eu
cd "$(dirname "$0")"
for name in construct sphere267 geometry local witness independent bound details
do
    python3 -B "$name.py"
done
