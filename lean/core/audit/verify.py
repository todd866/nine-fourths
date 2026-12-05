"""Compile core modules in import order, then audit their compiled declarations."""

from collections import Counter
from graphlib import CycleError, TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ENTRY_POINTS = ("NineFourths", "WholeAndCuts", "ClockTheorem", "Chain", "ThreeD", "BracketSides", "NoFaithfulGrain", "WholeWitness")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PRINTED = re.compile(
    r"^'(.+?)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", re.M
)
# Recognize literals and comments before looking for a use of native_decide.
TOKENS = re.compile(r'''/-|--[^\n]*|r(\#*)".*?"\1|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\\n])'|«[^»]*»|\bnative_decide\b''', re.S)
BLOCK = re.compile(r"/-|-/")


def check_source(path):
    source = path.read_text()
    if re.search(r"(?<![A-Za-z_])(sorry|admit)(?![A-Za-z_])", source):
        sys.exit(f"{path} contains an unproved placeholder")
    pos = 0
    while match := TOKENS.search(source, pos):
        pos = match.end()
        if match[0] == "native_decide":
            line = source.count("\n", 0, match.start()) + 1
            sys.exit(f"{path}:{line}: native_decide is forbidden")
        if match[0] == "/-":
            depth = 1
            while depth:
                delimiter = BLOCK.search(source, pos)
                if delimiter is None:
                    sys.exit(f"{path}: unterminated block comment")
                pos = delimiter.end()
                depth += 1 if delimiter[0] == "/-" else -1


def proof_sources():
    for name in ENTRY_POINTS:
        if not Path(f"{name}.lean").is_file():
            sys.exit(f"missing core entry point {name}.lean")
    sources = []
    for directory, subdirs, files in os.walk("."):
        subdirs[:] = [d for d in subdirs if d not in {".git", ".lake", ".worktrees", "__pycache__"}
                      and Path(directory, d) != Path("audit")]
        sources.extend(Path(directory, f) for f in files if f.endswith(".lean"))
    return sorted(sources)


def compilation_order(lean, sources, env):
    # --src-deps asks the pinned Lean parser to resolve its own import headers.
    root = Path.cwd()
    local = set(sources)
    graph = TopologicalSorter()
    for path in sources:
        output = subprocess.check_output([lean, "--src-deps", path], env=env, text=True)
        deps = []
        for line in output.splitlines():
            dependency = Path(line).resolve()
            if dependency.is_relative_to(root):
                rel = dependency.relative_to(root)
                if rel not in local:
                    sys.exit(f"{path} imports excluded local source {rel}")
                deps.append(rel)
        graph.add(path, *deps)
    try:
        return list(graph.static_order())
    except CycleError as exc:
        sys.exit(f"cyclic core imports: {exc.args[1]}")


def checked_prints(path, log):
    names = Counter()
    for name, deps in PRINTED.findall(log):
        names[name] += 1
        bad = {dep.strip() for dep in deps.split(",") if dep.strip()} - ALLOWED
        if bad:
            sys.exit(f"{name} uses forbidden axioms: {sorted(bad)}")
    duplicates = sorted(name for name, n in names.items() if n > 1)
    if duplicates:
        sys.exit(f"{path}: duplicate named audits: {duplicates}")
    return sum(names.values())


def verify(lean, build):
    env = {**os.environ, "LEAN_SRC_PATH": str(Path.cwd()), "LEAN_PATH": str(build)}
    subprocess.run([lean, "--version"], env=env, check=True)
    sources = proof_sources()
    for path in sources:
        check_source(path)
    count = 0
    modules = []
    for path in compilation_order(lean, sources, env):
        print(f"compile: {path}", flush=True)
        obj = build / path.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([lean, "-E", "hasSorry", "-o", obj, path], env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        if result.returncode:
            sys.exit(result.returncode)
        count += checked_prints(path, result.stdout)
        modules.append(".".join(path.with_suffix("").parts))
    # Printed results are selected for the reader. Every compiled theorem,
    # including private helpers, is checked independently of those selections.
    print(f"{count} named #print axioms results", flush=True)
    subprocess.run([lean, "--run", "audit/Check.lean", *modules], env=env, check=True)


if __name__ == "__main__":
    try:
        with TemporaryDirectory() as directory:
            verify(sys.argv[1], Path(directory))
    except (OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
    print("OK: core Lean verified")
