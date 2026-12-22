#!/usr/bin/env bash
# Source audit, all three Lean libraries, the axioms of every headline theorem, and the Rust tests.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
python3 scripts/audit.py
[[ -d .lake/packages/mathlib/.lake/build ]] || lake exe cache get
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build DimensionalUnification Chapters Domains 2>&1 | tee "$log"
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
cargo test --quiet --manifest-path domains/rust/Cargo.toml
