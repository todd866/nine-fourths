#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"

# Regenerate the proof graph: lake build Whole Unification Speculative Audit && lake env lean --run scripts/ExportGraph.lean graph/proof-graph.json
# CI runs the two halves on separate machines. With no variables set this script does everything.
# VERIFY_PART=build compiles and scans the sources. VERIFY_PART=audit replays the axiom audit against
# an existing build, and AUDIT_SHARD=i/N (i from 0) takes one of N disjoint parts of the files.
VERIFY_PART="${VERIFY_PART:-all}"
case "$VERIFY_PART" in
  all|build|audit) ;;
  *) echo "VERIFY_PART must be all, build or audit" >&2; exit 2 ;;
esac
if [[ "$VERIFY_PART" != audit ]]; then
  # Fails before the build if the physics side has grown past tools/scoreboard.json.
  python3 ../../tools/scoreboard.py
  lake build
fi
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
if [[ "$VERIFY_PART" == build ]]; then
  exit 0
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
if not whole_declarations:
    sys.exit("Expected nonempty theorem coverage for Whole")

shard = re.fullmatch(r"(\d+)/(\d+)", os.environ.get("AUDIT_SHARD") or "0/1")
if not shard or int(shard[1]) >= int(shard[2]):
    sys.exit("AUDIT_SHARD must be i/N with 0 <= i < N")
SHARD, SHARDS = int(shard[1]), int(shard[2])

# Audit.lean is one file, so the first shard takes it.
whole = check_audit("Whole", whole_declarations, lean_audit("Audit.lean")) if SHARD == 0 else set()

# Replay each module with one audit command per declared theorem or lemma. Doing this
# in the declaring module also permits auditing private lemmas. Existing source
# audits are checked by Lake above. Replacing them here avoids duplicate commands,
# fills gaps in source audit blocks and excludes audits of definitions from the count.
# Each replay is a separate lean process, so threads are enough to run several at once.
# AUDIT_JOBS sets how many; the default is one per processor. A failed file ends the run.
AUDIT_JOBS = max(1, int(os.environ.get("AUDIT_JOBS") or os.cpu_count() or 1))


def audit_file(path):
    source = path.read_text()
    uncommented = without_comments(source)
    declarations = set(source_theorems(uncommented))
    for match in reversed(list(AUDIT_LINE.finditer(uncommented))):
        source = source[:match.start()] + source[match.end():]
    commands = "\n".join(f"#print axioms {name}" for name in sorted(declarations))
    return check_audit(path, declarations,
                       lean_audit("--stdin", source=f"{source}\n{commands}\n"))


# The cubical port has no root module of its own.
TIERS = {"Unification": True, "Speculative": True, "NeuroImaging": True, "Games": True,
         "Meteorology": True, "Vendor/Harfe": False}
work = []
for tier, root_module in TIERS.items():
    paths = [Path(f"{tier}.lean")] if root_module else []
    paths.extend(sorted(Path(tier).rglob("*.lean")))
    if not any(source_theorems(without_comments(path.read_text())) for path in paths):
        sys.exit(f"Expected nonempty theorem coverage for {tier}")
    work.extend((tier, path) for path in paths)
# Deal the files out largest first so the shards take similar time.
work.sort(key=lambda item: (-item[1].stat().st_size, str(item[1])))
mine = work[SHARD::SHARDS]
audited = {tier: set() for tier in TIERS}
with ThreadPoolExecutor(max_workers=AUDIT_JOBS) as pool:
    for (tier, _), checked in zip(mine, pool.map(audit_file, [path for _, path in mine])):
        audited[tier].update(checked)

allowed_label = ", ".join(["propext", "Classical.choice", "Quot.sound"])
if SHARDS > 1:
    print(f"shard {SHARD} of {SHARDS}: {len(mine)} of {len(work)} files. Counts below are for this shard.")
if SHARD == 0:
    print(f"axiom audit: {len(whole)}/{len(whole_declarations)} unique Whole theorems use only {allowed_label}")
for tier, names in audited.items():
    label = "cubical" if tier == "Vendor/Harfe" else tier.lower()
    print(f"{label} audit: {len(names)} unique theorems use only {allowed_label}")
PYTHON
