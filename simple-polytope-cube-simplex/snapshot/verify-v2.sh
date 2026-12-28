#!/usr/bin/env bash
# Clean build from the supplied source, using a prebuilt mathlib checkout.
set -eu
root=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${MATHLIB_DIR:?Set MATHLIB_DIR to the mathlib checkout}" && pwd)
lean=${LEAN_BIN:-lean}
echo "Lean kernel and elaborator"
"$lean" --version
if test -d "$mathlib/.git" ; then git -C "$mathlib" rev-parse HEAD ; fi
fresh=$(mktemp -d)
echo "Compiling the 16 local source modules in an empty build directory"

cd "$fresh"
export LEAN_PATH=".:$mathlib/.lake/build/lib/lean"
for dep in "$mathlib"/.lake/packages/*/.lake/build/lib/lean ; do
  export LEAN_PATH="$LEAN_PATH:$dep"
done
for f in Base Cell Geometry Deletion Average Baseline Matching Gap Flags Simplex Box Moment Pair Linear Counts Density ; do
  cp "$root/Lean/$f.lean" .
  printf 'Checking %s.lean\n' "$f"
  "$lean" -j2 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
echo "All modules compiled."
