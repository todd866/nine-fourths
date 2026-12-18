#!/usr/bin/env bash
# Build external/openai-navier-stokes (Lean 4.34.0-rc2) and audit its axioms.
#
# Default: fetch OpenAI's NavierStokesAndEuler at the pinned commit and Mathlib through Lake,
# download the Mathlib cache, and build. OpenAI's library itself compiles from source the first
# time (about 600 modules).
#
#   tools/check-openai-bridge.sh
#
# Fast path: reuse an already built copy of OpenAI's project (its .lake must hold the built
# packages). The bridge is then built in a scratch directory with a path require, so the
# committed lakefile is untouched and nothing is written into the prebuilt copy's sources.
#
#   OPENAI_NS_PREBUILT=$HOME/path/to/NavierStokesAndEuler tools/check-openai-bridge.sh
#
# Exit status is nonzero if the build fails or a public theorem depends on anything beyond
# propext, Classical.choice and Quot.sound.
set -euo pipefail

root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
project="$root/external/openai-navier-stokes"
log="$(mktemp)"
trap 'rm -f "$log"' EXIT

run_lake() { if command -v heavy-slot >/dev/null 2>&1; then heavy-slot -- lake "$@"; else lake "$@"; fi; }

if [[ -n "${OPENAI_NS_PREBUILT:-}" ]]; then
  prebuilt="$(cd "$OPENAI_NS_PREBUILT" && pwd)"
  scratch="${OPENAI_BRIDGE_SCRATCH:-${XDG_STATE_HOME:-$HOME/.local/state}/openai-bridge-check}"
  mkdir -p "$scratch"
  cp "$project/lean-toolchain" "$scratch/lean-toolchain"
  cat > "$scratch/lakefile.toml" <<EOF
name = "openaiBridgeCheck"
packagesDir = "$prebuilt/.lake/packages"
srcDir = "$project"

[[require]]
name = "NavierStokesAndEuler"
path = "$prebuilt"

[[lean_lib]]
name = "OpenAIBridge"
EOF
  cd "$scratch"
else
  cd "$project"
  lake exe cache get
fi

set +e
run_lake build OpenAIBridge > "$log" 2>&1
status=$?
set -e
grep -v -e '^✔' -e '^⣿' "$log" || true
if [[ $status -ne 0 ]] || ! grep -q '^Build completed successfully' "$log"; then
  echo "check-openai-bridge: build failed" >&2
  exit 1
fi

# Every `#print axioms` line must list exactly the three standard axioms. Lake replays the
# messages of already built modules, so the lines appear on every run.
axioms="$(tr '\n' ' ' < "$log" | grep -o "depends on axioms: \[[^]]*\]" || true)"
count="$(printf '%s\n' "$axioms" | grep -c 'depends on axioms' || true)"
bad="$(printf '%s\n' "$axioms" | grep -v '^depends on axioms: \[propext, *Classical.choice, *Quot.sound\]$' || true)"
if [[ "$count" -lt 1 ]]; then
  echo "check-openai-bridge: no axiom audit lines found" >&2
  exit 1
fi
if [[ -n "$bad" ]]; then
  echo "check-openai-bridge: nonstandard axioms:" >&2
  printf '%s\n' "$bad" >&2
  exit 1
fi
echo "check-openai-bridge: OK ($count theorems audited: propext, Classical.choice, Quot.sound)"
