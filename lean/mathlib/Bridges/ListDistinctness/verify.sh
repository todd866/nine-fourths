#!/usr/bin/env bash
# Run inside the pinned upstream Lean environment described in REGISTRAR_CYCLES.md.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
if [[ $(lean --short-version) != 4.34.1 ]]; then
  echo "The list-distinctness companion uses Lean 4.34.1." >&2
  exit 1
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/Unification" "$build/Bridges/ListDistinctness"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"

for module in Unification/RegistrarCycle Bridges/ListDistinctness/RegistrarLowerBound; do
  lean -R "$root" -o "$build/$module.olean" "$root/$module.lean"
done
leanchecker --fresh Bridges.ListDistinctness.RegistrarLowerBound
