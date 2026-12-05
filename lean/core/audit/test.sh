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

# A nested import graph in which alphabetical order would compile the consumer
# first. The additional nested proof is absent from the established entry points.
mkdir -p project/Proof/Nested
cd project
ln -s "$(dirname "$checker")" audit
cp "$(dirname "$checker")/../verify.sh" .
for module in NineFourths WholeAndCuts ClockTheorem Chain ThreeD BracketSides NoFaithfulGrain WholeWitness; do
  echo "theorem ${module}_result : True := True.intro" > "$module.lean"
done
cat > Proof/Nested/ZProvider.lean <<'LEAN'
namespace Proof
theorem provider : True := True.intro
end Proof
LEAN
cat > Proof/AConsumer.lean <<'LEAN'
import Proof.Nested.ZProvider
theorem consumer : True := Proof.provider
LEAN
bash verify.sh > result.log
grep -F 'Proof.AConsumer: 1 compiled theorem constants checked' result.log
grep -F 'Proof.Nested.ZProvider: 1 compiled theorem constants checked' result.log

cat >> Proof/Nested/ZProvider.lean <<'LEAN'
/-! A /- nested native_decide mention -/ in documentation. -/
#check "native_decide"
example : 2 + 2 = 4 := by native_decide
LEAN
if bash verify.sh > result.log 2>&1; then
  echo "FAIL: accepted native_decide inside a nested module" >&2
  exit 1
fi
grep -F 'Proof/Nested/ZProvider.lean:6: native_decide is forbidden' result.log
echo "OK: nested core module and local import controls"
