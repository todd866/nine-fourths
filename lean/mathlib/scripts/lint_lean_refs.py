#!/usr/bin/env python3
"""Verify that every qualified Lean identifier cited in docs/TeX exists in proof-graph.json
and uses only standard Lean axioms ({propext, Classical.choice, Quot.sound})."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import re
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Match qualified Lean references like Whole.separatingTest, Unification.Chain.unification,
# Unification.BlackHole.bhEntropy, etc., while skipping file paths (*.lean).
REF_RE = re.compile(
    r"(?<![A-Za-z0-9_/\\])((?:Whole|Unification)\.[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)"
)


def extract_refs(text: str) -> set[str]:
    refs: set[str] = set()
    for match in REF_RE.finditer(text):
        ident = match.group(1)
        # Lean quotes identifiers in audit output. Remove that closing quote
        # while preserving any prime that belongs to the identifier.
        start, end = match.span(1)
        if (ident.endswith("'") and start > 0 and text[start - 1] == "'"
                and text.startswith((" depends on axioms:", " does not depend on any axioms"), end)):
            ident = ident[:-1]
        if ident.endswith(".lean") or ".lean." in ident:
            continue
        refs.add(ident)
    return refs


def lint_paths(graph: dict, paths: list[Path]) -> tuple[list[tuple[Path, str]], list[tuple[Path, str, list[str]]], int]:
    decls = {d["id"]: d for d in graph["decls"]}
    modules = {m["id"] for m in graph["modules"]}
    # Also allow Unification.<Submodule>.* shorthand when docs omit a prefix or qualify by submodule?
    # Wait: Whole.foo is already exact; Unification.Foo.bar is already exact.
    # Some docs write e.g. Unification.Chain.unification or Whole.cuts_do_not_fix_whole.
    # Also allow exact module names like Unification.Chain or Whole.CutsVsWhole.
    missing: list[tuple[Path, str]] = []
    bad_axioms: list[tuple[Path, str, list[str]]] = []
    total_refs = 0

    for path in paths:
        if not path.exists():
            continue
        text = path.read_text(errors="replace")
        if path.suffix == ".tex":
            text = text.replace(r"\_", "_")
        refs = sorted(extract_refs(text))
        total_refs += len(refs)
        for ref in refs:
            if ref in decls:
                bad = sorted(set(decls[ref].get("ax", [])) - ALLOWED_AXIOMS)
                if bad:
                    bad_axioms.append((path, ref, bad))
            elif ref in modules:
                continue
            else:
                missing.append((path, ref))

    return missing, bad_axioms, total_refs


def default_paths(repo_root: Path) -> list[Path]:
    paths: list[Path] = []
    tn = repo_root / "turbulence-ninefourths"
    for p in sorted((tn / "docs").rglob("*.md")):
        paths.append(p)
    if (tn / "OBJECTIONS.md").exists():
        paths.append(tn / "OBJECTIONS.md")
    for p in sorted(tn.rglob("*.tex")):
        paths.append(p)
    return paths


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mathlib_root = Path(__file__).resolve().parents[1]
    repo_root = mathlib_root.parents[1]
    parser.add_argument("--graph", type=Path, default=mathlib_root / "graph" / "proof-graph.json")
    parser.add_argument("--report-only", action="store_true", help="Report issues without non-zero exit.")
    parser.add_argument("paths", nargs="*", type=Path, help="Files to lint (defaults to turbulence-ninefourths docs & tex).")
    args = parser.parse_args()

    graph = json.loads(args.graph.read_text())
    companions = args.graph.with_name("rh-companions.json")
    if companions.exists():
        index = json.loads(companions.read_text())
        for relative, expected in index["inputs"].items():
            if sha256((mathlib_root / relative).read_bytes()).hexdigest() != expected:
                parser.error(f"Stale RH companion index for {relative}. Run Bridges/RH/audit.py.")
        core_names = {d["id"] for d in graph["decls"]}
        if any(d["id"] in core_names for d in index["decls"]):
            parser.error("RH companion index overlaps the core proof graph")
        graph["decls"].extend(index["decls"])
    paths = args.paths if args.paths else default_paths(repo_root)
    missing, bad_axioms, total_refs = lint_paths(graph, paths)

    print(f"Scanned {len(paths)} files, {total_refs} qualified Lean references.")
    print(f"Missing declarations: {len(missing)} | Forbidden axiom uses: {len(bad_axioms)}")
    for path, ref in missing:
        rel = path.relative_to(repo_root) if path.is_relative_to(repo_root) else path
        print(f"  MISSING  {rel}: {ref}")
    for path, ref, bad in bad_axioms:
        rel = path.relative_to(repo_root) if path.is_relative_to(repo_root) else path
        print(f"  AXIOM    {rel}: {ref} -> {bad}")

    if (missing or bad_axioms) and not args.report_only:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
