#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"

# Regenerate the proof graph: lake build Whole Unification Speculative Audit && lake env lean --run scripts/ExportGraph.lean graph/proof-graph.json
lake build
# Scan nested modules, including the QuantumClassical spectral rank port.
files=(Whole.lean Audit.lean Unification.lean Speculative.lean NeuroImaging.lean Games.lean Meteorology.lean)
while IFS= read -r -d '' file; do
  files+=("$file")
done < <(find Whole Unification Speculative NeuroImaging Games Meteorology Vendor/Harfe -name '*.lean' -print0)
if grep -nEw 'sorry|admit|axiom|native_decide' "${files[@]}"; then
  echo "Forbidden Lean declaration or proof shortcut" >&2
  exit 1
else
  [[ $? == 1 ]] || exit 1
fi

python3 - <<'PYTHON'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import sys

NAME = r"[\w.']+"
DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|local)[ \t]+)*"
    rf"(?:theorem|lemma)\s+({NAME})"
)
SCOPE = re.compile(
    rf"^(namespace|(?:(?:public|noncomputable|meta) )*section|end)"
    rf"(?:[ \t]+({NAME}))?[ \t]*$"
)
AUDIT_LINE = re.compile(rf"^[ \t]*#print[ \t]+axioms[ \t]+{NAME}[ \t]*$", re.M)
AUDIT_RESULT = re.compile(
    rf"^'({NAME})'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.M,
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def without_comments(source):
    tokens = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
    delimiters = re.compile(r"/-|-/")
    parts = []
    end = 0
    while match := tokens.search(source, end):
        parts.append(source[end:match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                marker = delimiters.search(source, end)
                end = marker.end()
                depth += 1 if marker[0] == "/-" else -1
            parts.append(re.sub(r"[^\n]", " ", source[match.start():end]))
        else:
            parts.append(re.sub(r"[^\n]", " ", match[0]))
    return "".join(parts) + source[end:]


def source_theorems(source):
    scopes = []
    names = []
    pending_attributes = ""
    for line in source.splitlines():
        if line.lstrip().startswith("@[") and line.rstrip().endswith("]"):
            pending_attributes += line + " "
            continue
        line = pending_attributes + line
        pending_attributes = ""
        if scope := SCOPE.fullmatch(line.strip()):
            kind, name = scope.groups()
            if kind == "end":
                scopes.pop()
            else:
                scopes.append(name if kind == "namespace" else None)
        elif match := DECLARATION.match(line):
            name = match[1]
            if name.startswith("_root_."):
                names.append(name.removeprefix("_root_."))
            else:
                names.append(".".join([scope for scope in scopes if scope] + [name]))
    return names


def check_audit(label, declarations, output):
    checked = set()
    for printed_name, deps in AUDIT_RESULT.findall(output):
        # Lean prints private declarations with a module-specific prefix.
        name = re.sub(r"^_private\..*?\.\d+\.", "", printed_name)
        bad = {dep.strip() for dep in deps.split(",") if dep.strip()} - ALLOWED
        if bad:
            sys.exit(f"{name} uses forbidden axioms: {sorted(bad)}")
        checked.add(name)
    if checked != declarations:
        sys.exit(f"{label}: audit coverage mismatch. Missing {sorted(declarations - checked)}, "
                 f"extra {sorted(checked - declarations)}")
    return checked


def lean_audit(*args, source=None):
    result = subprocess.run(
        ["lake", "env", "lean", *args], input=source, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        sys.exit(result.stdout)
    return result.stdout


whole_sources = [Path("Whole.lean"), *sorted(Path("Whole").rglob("*.lean"))]
whole_declarations = {
    name for path in whole_sources for name in source_theorems(without_comments(path.read_text()))
}
whole = check_audit("Whole", whole_declarations, lean_audit("Audit.lean"))

# Replay each module with one audit command per declared theorem or lemma. Doing this
# in the declaring module also permits auditing private lemmas. Existing source
# audits are checked by Lake above. Replacing them here avoids duplicate commands,
# fills gaps in source audit blocks and excludes audits of definitions from the count.
# Each replay is a separate lean process, so threads are enough to run several at once.
# AUDIT_JOBS sets how many; the default is one per processor. A failed file ends the run.
AUDIT_JOBS = max(1, int(os.environ.get("AUDIT_JOBS") or os.cpu_count() or 1))


def audit_tier(tier, *, root_module=True):
    audited = set()

    def audit_file(path):
        source = path.read_text()
        uncommented = without_comments(source)
        declarations = set(source_theorems(uncommented))
        for match in reversed(list(AUDIT_LINE.finditer(uncommented))):
            source = source[:match.start()] + source[match.end():]
        commands = "\n".join(f"#print axioms {name}" for name in sorted(declarations))
        checked = check_audit(path, declarations,
                              lean_audit("--stdin", source=f"{source}\n{commands}\n"))
        return checked

    paths = [Path(f"{tier}.lean")] if root_module else []
    paths.extend(sorted(Path(tier).rglob("*.lean")))
    with ThreadPoolExecutor(max_workers=AUDIT_JOBS) as pool:
        for checked in pool.map(audit_file, paths):
            audited.update(checked)
    if not audited:
        sys.exit(f"Expected nonempty theorem coverage for {tier}")
    return audited


unification = audit_tier("Unification")
speculative = audit_tier("Speculative")
neuroimaging = audit_tier("NeuroImaging")
games = audit_tier("Games")
meteorology = audit_tier("Meteorology")
cubical = audit_tier("Vendor/Harfe", root_module=False)

if not whole:
    sys.exit("Expected nonempty theorem coverage for Whole")
allowed_label = ", ".join(["propext", "Classical.choice", "Quot.sound"])
print(f"axiom audit: {len(whole)}/{len(whole_declarations)} unique Whole theorems use only {allowed_label}")
print(f"unification audit: {len(unification)} unique theorems use only {allowed_label}")
print(f"speculative audit: {len(speculative)} unique theorems use only {allowed_label}")
print(f"neuroimaging audit: {len(neuroimaging)} unique theorems use only {allowed_label}")
print(f"cubical audit: {len(cubical)} unique theorems use only {allowed_label}")
print(f"games audit: {len(games)} unique theorems use only {allowed_label}")
print(f"meteorology audit: {len(meteorology)} unique theorems use only {allowed_label}")
PYTHON
