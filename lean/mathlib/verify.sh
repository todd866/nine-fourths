#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"

lake build
files=(Whole.lean Whole/*.lean Audit.lean Unification.lean Unification/*.lean Unification/*/*.lean)
if grep -nEw 'sorry|admit|axiom|native_decide' "${files[@]}"; then
  echo "Forbidden Lean declaration or proof shortcut" >&2
  exit 1
else
  [[ $? == 1 ]] || exit 1
fi

log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean | tee "$log"
python3 - "$log" <<'PY'
from collections import Counter
from pathlib import Path
import re
import sys

# Local named results use unique short names in namespace Whole.
sources = [Path("Whole.lean"), *Path("Whole").glob("*.lean")]
declaration = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:private|protected|public|noncomputable)[ \t]+)*"
    r"(?:theorem|lemma)\s+([\w.']+)", re.M,
)
declarations = Counter(
    name
    for path in sources
    for name in declaration.findall(path.read_text())
)
audit = Path(sys.argv[1]).read_text()
entries = re.findall(
    r"^'Whole\.([\w']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    audit, re.M,
)
checked = Counter(name for name, _ in entries)
if not declarations or checked != declarations:
    sys.exit(f"Audit coverage mismatch: missing {declarations - checked}, extra {checked - declarations}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, deps in entries:
    bad = {dep.strip() for dep in deps.split(",") if dep.strip()} - allowed
    if bad:
        sys.exit(f"{name} uses forbidden axioms: {sorted(bad)}")
print(f"axiom audit: {len(entries)}/{sum(declarations.values())} theorems use only "
      "propext, Classical.choice, Quot.sound")
PY

# Unification: every file ends with `#print axioms` for its theorems; each must use only the
# three standard axioms. (The forbidden-word scan above already covers these files.)
ulog="$log.unification"
for f in Unification/*.lean Unification/*/*.lean; do lake env lean "$f"; done > "$ulog"
python3 - "$ulog" <<'PY'
import re
import sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
entries = re.findall(
    r"'(Unification\.[\w.']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    text,
)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, deps in entries:
    bad = {d.strip() for d in deps.split(",") if d.strip()} - allowed
    if bad:
        sys.exit(f"{name} uses forbidden axioms: {sorted(bad)}")
if not entries:
    sys.exit("no Unification audit entries found")
print(f"unification audit: {len(entries)} theorems use only propext, Classical.choice, Quot.sound")
PY
