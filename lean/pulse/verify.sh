#!/usr/bin/env bash
# Build the pulse project and audit it: no sorry/admit/axiom/native_decide in the sources, and every
# `#print axioms` line in Audit.lean reports only propext, Classical.choice and Quot.sound.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build 2>&1 | tee "$log"
if grep -rnE '\b(sorry|admit|native_decide)\b|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' --include='*.lean' Whole Unification Pulse.lean Audit.lean; then
  echo "Forbidden Lean declaration or proof shortcut" >&2
  exit 1
fi
python3 - "$log" <<'PYTHON'
import re, sys
text = open(sys.argv[1]).read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
bad = [(n, a) for n, a in lines if not {x.strip() for x in a.split(",")} <= allowed]
print(f"{len(lines)} audited declarations")
if not lines or bad:
    print("Non-standard axioms:", bad, file=sys.stderr)
    sys.exit(1)
PYTHON
