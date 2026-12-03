#!/usr/bin/env bash
# Verify the core modules with Lean's standard library (no Lake or Mathlib).
set -euo pipefail
cd "$(dirname "$0")"
exec python3 audit/verify.py "${LEAN:-$HOME/.elan/bin/lean}"
