#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mapfile -t extra < <(tail -n +8 Endpoints.txt)
lake env python3 -X utf8 audit/verify.py "${extra[@]}"
