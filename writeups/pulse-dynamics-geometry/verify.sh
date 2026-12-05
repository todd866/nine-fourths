#!/usr/bin/env bash
# Verify the pulse extension's aggregate import root and local axiom audits.
set -euo pipefail
extension_repo_root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$extension_repo_root/lean/pulse"
extension_audit_log=$(mktemp)
trap 'rm -f "$extension_audit_log"' EXIT

# On a fresh checkout, run `lake exe cache get` first, as in lean/pulse/README.md.
lake build Unification.PulseExtensions 2>&1 | tee "$extension_audit_log"

python3 - "$extension_audit_log" <<'PY'
import pathlib
import re
import sys

modules = {
    "PulseDynamics": None,
    "PathProductGeometry": "Unification.PathProductGeometry.",
    "PathProductDynamics": "Unification.PathProductDynamics.",
    "PulseExtensions": None,
}
expected = set()
for module, prefix in modules.items():
    path = pathlib.Path("Unification") / (module + ".lean")
    source = path.read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(?:private\s+)?axiom\s", source, re.M):
        raise SystemExit(f"Unfinished proof or prohibited shortcut in {path}")
    for name in re.findall(r"^#print axioms\s+(\S+)\s*$", source, re.M):
        expected.add(name if name.startswith("Unification.") else prefix + name)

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
if missing or bad:
    raise SystemExit(f"Missing audits: {missing}; nonstandard axioms: {bad}")
print(f"Pulse extension: {len(expected)} audited declarations; only standard Lean axioms.")
PY
