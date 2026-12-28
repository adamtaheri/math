#!/usr/bin/env bash
# Download the transitive mathlib cache for exactly the modules we import.
set -euo pipefail
cd "$(dirname "$0")"/..
mapfile -t modules < <(find Letac -type f -name '*.lean' -exec awk '
  /^(public )?import Mathlib\./ { print $NF }' {} + | sort -u)
lake exe cache get "${modules[@]}"
