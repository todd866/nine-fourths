#!/usr/bin/env bash
set -euo pipefail

export PATH="${HOME}/.cargo/bin:${HOME}/.elan/bin:${PATH}"
CRATE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_ROOT="$(cd "$CRATE_DIR/../.." && pwd)"
MANIFEST="$REPO_ROOT/rust/Cargo.toml"

if [[ -z "${PYTHON_BIN:-}" ]]; then
  PYTHON_BIN="python3"
fi

cd "$REPO_ROOT"

echo "==> Checking rustfmt..."
cargo fmt --manifest-path "$MANIFEST" -p games --check

echo "==> Checking clippy (--all-targets -D warnings)..."
cargo clippy --offline --manifest-path "$MANIFEST" -p games --all-targets -- -D warnings

echo "==> Checking zero unwrap/expect in src/..."
if grep -rnE '\.(unwrap|expect)\(' "$CRATE_DIR/src/"; then
  echo "error: unwrap() or expect() found in src/" >&2
  exit 1
fi

echo "==> Checking live Lean #eval golden export byte-for-byte..."
if [[ "${SKIP_LEAN_EXPORT:-0}" != "1" ]]; then
  TMP_GOLDEN="$(mktemp -t games_lean_golden.XXXXXX)"
  trap 'rm -f "$TMP_GOLDEN"' EXIT
  (cd "$REPO_ROOT/lean/mathlib" && lake env lean "$CRATE_DIR/scripts/export_lean_goldens.lean") > "$TMP_GOLDEN"
  cmp "$TMP_GOLDEN" "$CRATE_DIR/tests/golden/lean_games_ref.json"
  echo "==> Live Lean golden vectors match tests/golden/lean_games_ref.json bit-for-bit."
fi

echo "==> Running Rust test suite..."
cargo test --offline --manifest-path "$MANIFEST" -p games

echo "==> Running independent Python/NumPy cross-check..."
"$PYTHON_BIN" "$CRATE_DIR/scripts/cross_check_python.py" "${CARGO_TARGET_DIR:-$REPO_ROOT/rust/target}/debug/games"
