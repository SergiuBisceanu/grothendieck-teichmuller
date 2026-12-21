#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$#" = 0 ]; then
  lake build GT
  lake env lean -DwarningAsError=true Audit.lean
elif [ "$#" = 1 ] && [ "$1" = --cached ]; then
  : "${LEAN_PATH:?Supply the compiled Mathlib and dependency paths}"
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
  mkdir -p "$out/GT"
  export LEAN_PATH="$out:$LEAN_PATH"
  lean --version
  for f in GT/Multiplier GT/Units GT/Signs GT/Incidence GT/Braids GT/Assembly GT/Evaluation GT/RealPlaces GT/FiniteOrder GT/Place GT/LocalDegree GT/MatrixCount GT/Binary GT; do
    echo "Checking $f"
    lean -DwarningAsError=true -o "$out/$f.olean" "$f.lean"
  done
  lean -DwarningAsError=true Audit.lean
else
  echo 'Usage: ./check.sh [--cached]' >&2
  exit 2
fi
