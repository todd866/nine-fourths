#!/usr/bin/env bash
# Regression: a private theorem without a #print line must still be audited.
set -euo pipefail
checker="$(cd "$(dirname "$0")" && pwd)/Check.lean"
LEAN="${LEAN:-$HOME/.elan/bin/lean}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
export LEAN_PATH="$build"

cat > Foreign.lean <<'LEAN'
axiom externalAssumption : False
LEAN
cat > Example.lean <<'LEAN'
import Foreign
theorem reported : True := True.intro
#print axioms reported
private theorem unreported : False := externalAssumption
LEAN
"$LEAN" -o Foreign.olean Foreign.lean
"$LEAN" -o Example.olean Example.lean > printed.log
grep -F "'reported' does not depend on any axioms" printed.log
if "$LEAN" --run "$checker" Example > result.log 2>&1; then
  echo "FAIL: accepted unreported theorem using an external axiom" >&2
  exit 1
fi
grep -F "unreported uses forbidden axioms: #[externalAssumption]" result.log

if "$LEAN" --run "$checker" Foreign > result.log 2>&1; then
  echo "FAIL: accepted a module declaring an axiom" >&2
  exit 1
fi
grep -F "Foreign declares axiom externalAssumption" result.log
echo "OK: core audit negative controls"
