#!/usr/bin/env bash
# Build the predictive pulse extension and check every local axiom audit.
set -euo pipefail
prediction_repo_root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$prediction_repo_root/lean/pulse"
prediction_audit_log=$(mktemp)
trap 'rm -f "$prediction_audit_log"' EXIT

# Use the project's pinned Lean toolchain; fetch dependency caches on a fresh checkout.
lake build Unification.PredictivePulse 2>&1 | tee "$prediction_audit_log"

python3 - "$prediction_audit_log" <<'PY'
import pathlib
import re
import sys

modules = (
    "FinitePrediction", "PathRecurrence", "PathObservationHorizon",
    "PathPrecision", "PredictionBoundary", "PredictivePulse",
)
expected = set()
for module in modules:
    path = pathlib.Path("Unification") / (module + ".lean")
    source = path.read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(?:private\s+)?axiom\s", source, re.M):
        raise SystemExit(f"Unfinished proof or prohibited shortcut in {path}")
    for name in re.findall(r"^#print axioms\s+(\S+)\s*$", source, re.M):
        expected.add(name if name.startswith("Unification.") else f"Unification.{module}.{name}")

log = pathlib.Path(sys.argv[1]).read_text()
audited = {}
for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
    audited[name] = {a.strip() for a in raw.split(",") if a.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
    audited[name] = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
missing = sorted(expected - audited.keys())
bad = {name: sorted(audited[name] - allowed)
       for name in expected & audited.keys() if audited[name] - allowed}
if not expected or missing or bad:
    raise SystemExit(f"Missing audits: {missing}; nonstandard axioms: {bad}")
print(f"Predictive pulse: {len(expected)} audited declarations; only standard Lean axioms.")
PY
