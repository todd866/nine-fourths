#!/usr/bin/env bash
# Check the self-contained core Lean modules with the pinned standard library.
set -euo pipefail
cd "$(dirname "$0")"

LEAN="${LEAN:-$HOME/.elan/bin/lean}"
fail() { echo "FAIL: $*" >&2; exit 1; }

[ -x "$LEAN" ] || fail "Lean not found at $LEAN"
echo "toolchain: $("$LEAN" --version)"
for f in NineFourths WholeAndCuts ClockTheorem Chain ThreeD BracketSides; do
  [ -f "$f.lean" ] || fail "missing core entry point $f.lean"
done

build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
modules=()
for f in *.lean; do
  if grep -nE '(^|[^A-Za-z_])(sorry|admit)([^A-Za-z_]|$)' "$f"; then
    fail "$f contains an unproved placeholder"
  fi
  module=${f%.lean}
  modules+=("$module")
  echo "compile: $f"
  "$LEAN" -E hasSorry -o "$build/$module.olean" "$f" | tee "$build/$module.log"
done

# The checked-in #print commands publish selected results. Preserve their
# dependency check and catch duplicated entries in a module's published list.
python3 - "$build" <<'PY'
from collections import Counter
from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
entry = re.compile(r"^'(.+?)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", re.M)
# Native evaluation can occur in an anonymous example whose proof is never
# exported. Skip Lean comments (including nested doc comments) and literals.
tokens = re.compile(r'''/-|--[^\n]*|r(\#*)".*?"\1|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\\n])'|«[^»]*»|\bnative_decide\b''', re.S)
block = re.compile(r"/-|-/")
def check_native(path):
    source = path.read_text()
    pos = 0
    while match := tokens.search(source, pos):
        pos = match.end()
        if match[0] == "native_decide":
            line = source.count("\n", 0, match.start()) + 1
            sys.exit(f"{path}:{line}: native_decide is forbidden")
        if match[0] == "/-":
            depth = 1
            while depth:
                delimiter = block.search(source, pos)
                if delimiter is None:
                    sys.exit(f"{path}: unterminated block comment")
                pos = delimiter.end()
                depth += 1 if delimiter[0] == "/-" else -1

count = 0
for log in sorted(Path(sys.argv[1]).glob("*.log")):
    check_native(Path(log.stem + ".lean"))
    names = Counter()
    for name, deps in entry.findall(log.read_text()):
        names[name] += 1
        bad = {dep.strip() for dep in deps.split(",") if dep.strip()} - allowed
        if bad:
            sys.exit(f"{name} uses forbidden axioms: {sorted(bad)}")
    duplicates = sorted(name for name, n in names.items() if n > 1)
    if duplicates:
        sys.exit(f"{log.stem}: duplicate named audits: {duplicates}")
    count += sum(names.values())
print(f"{count} named #print axioms results")
PY

# Coverage comes from the kernel declaration table for each module. A new
# theorem or a private helper gets checked even when its #print line is absent.
"$LEAN" --run audit/Check.lean "${modules[@]}"
echo "OK: core Lean verified"
