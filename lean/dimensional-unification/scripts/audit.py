#!/usr/bin/env python3
"""Source audit, leak check and cross-reference linter.

Pure Python 3 stdlib (zero external dependencies).

Checks:
  1. Forbidden Lean tokens (`sorry`, `admit`, `native_decide`, line-leading `axiom`)
     anywhere in `DimensionalUnification/**/*.lean`, `Chapters/*.lean` or `domains/lean/**/*.lean`.
  2. Private leak patterns (`/Users/`, `cloud-cpu`, private key headers) and merge
     markers across public source and documentation files.
  3. The import rule: `Core/` imports only Mathlib and `Core/`, and the spine never imports a chapter.
  4. Cross-reference lint: verifies backticked/explicit Lean references of the form
     `S<N>.<name>`, `Domains.<Mod>.<name>`, or `DimensionalUnification.S<N>.<name>`
     in `README.md`, `PAPER.md`, `ROADMAP.md`, `docs/*.md` and `domains/*.md`
     actually exist in `.lean` sources.

Usage: python3 scripts/audit.py
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPINE_DIR = ROOT / "DimensionalUnification"
CHAPTERS_DIR = ROOT / "Chapters"
DOMAINS_LEAN_DIR = ROOT / "domains" / "lean"
FORBIDDEN_LEAN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom-decl", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
]

MERGE_MARKER_RE = re.compile(r"^(?:<{7}|={7}|>{7})(?: |$)", re.MULTILINE)
IMPORT_RE = re.compile(r"^import\s+(\S+)", re.MULTILINE)
PRIVATE_LEAKS = [
    ("abs-macos-path", re.compile(r"/Users/")),
    ("private-host", re.compile(r"\bcloud-cpu\b")),
    ("private-key", re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
]

NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)", re.MULTILINE)
DECL_RE = re.compile(
    r"^\s*(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
XREF_RE = re.compile(
    r"\b((?:DimensionalUnification\.)?S\d+(?:\.[A-Za-z_][A-Za-z0-9_']*)+|"
    r"Domains\.[A-Za-z_][A-Za-z0-9_']*\.[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*|"
    r"DimensionalUnification\.[A-Za-z_][A-Za-z0-9_']*)\b"
)

SCAN_EXTS = {".lean", ".rs", ".md", ".html", ".tex", ".yml", ".yaml", ".toml", ".py", ".bib", ".cff", ".json"}
IGNORE_DIRS = {".git", ".lake", ".worktrees", "target", "__pycache__", "node_modules"}
# Known filename/doc tokens that look like `S<n>.<ext>`
IGNORE_XREF_SUFFIXES = {".lean", ".md", ".tex", ".rs", ".pdf", ".png"}


def iter_project_files(exts: set[str] | None = None) -> list[Path]:
    out: list[Path] = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        if any(part in IGNORE_DIRS for part in p.relative_to(ROOT).parts):
            continue
        if exts is not None and p.suffix not in exts:
            continue
        out.append(p)
    return out


def collect_declarations(lean_files: list[Path]) -> tuple[set[str], set[str]]:
    """Return (qualified_decls, bare_decls) across all Lean files."""
    qualified: set[str] = set()
    bare: set[str] = set()
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        ns_stack: list[str] = []
        for line in lines:
            s = line.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?$", s)
            if m_end and ns_stack:
                if m_end.group(1) is None or ns_stack[-1].endswith(m_end.group(1)):
                    ns_stack.pop()
                continue
            m_d = re.match(
                r"^(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*"
                r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+"
                r"([A-Za-z_][A-Za-z0-9_']*)",
                s,
            )
            if m_d:
                name = m_d.group(1)
                bare.add(name)
                full_ns = ".".join(ns_stack)
                if full_ns:
                    qualified.add(f"{full_ns}.{name}")
                    # Add suffix forms (e.g. `S3.foo` for `DimensionalUnification.S3.foo`)
                    parts = full_ns.split(".")
                    for i in range(len(parts)):
                        qualified.add(".".join(parts[i:]) + "." + name)
                else:
                    qualified.add(name)
    return qualified, bare


def check_xrefs(qualified: set[str]) -> list[str]:
    doc_candidates: list[Path] = []
    for rel in ("README.md", "PAPER.md", "ROADMAP.md", "CONTRIBUTING.md", "DISCOVERIES.md"):
        p = ROOT / rel
        if p.exists():
            doc_candidates.append(p)
    for folder in ("docs", "domains"):
        d = ROOT / folder
        if d.exists():
            for p in sorted(d.rglob("*")):
                if p.is_file() and p.suffix in {".md", ".tex"}:
                    doc_candidates.append(p)

    # Also collect all top-level dotted pairs for structure fields like `LocalAnchorNetwork.localHeatFloor`
    errors: list[str] = []
    for doc in doc_candidates:
        text = doc.read_text(encoding="utf-8")
        for m in XREF_RE.finditer(text):
            ref = m.group(1)
            if any(ref.endswith(suf) for suf in IGNORE_XREF_SUFFIXES):
                continue
            # Check exact match or prefix match (e.g. `S5.LocalAnchorNetwork.localHeatFloor` -> last two or three)
            if ref in qualified:
                continue
            parts = ref.split(".")
            # Allow `S5.LocalAnchorNetwork.foo` when `LocalAnchorNetwork.foo` is declared inside namespace `S5`
            if any(".".join(parts[i:]) in qualified for i in range(len(parts))):
                continue
            # Allow module-only references like `Domains.Neurophysiology` (2 segments)
            if len(parts) == 2 and parts[0] == "Domains":
                continue
            # Ignore `S0.HomogeneousSubstrate` etc. if it's a theorem prefix check -> actually report it
            rel = doc.relative_to(ROOT).as_posix()
            line_no = text.count("\n", 0, m.start()) + 1
            errors.append(f"{rel}:{line_no}: unresolved Lean ref `{ref}`")
    return errors


def main() -> int:
    spine_files = sorted(SPINE_DIR.rglob("*.lean"))
    chapter_files = sorted(CHAPTERS_DIR.rglob("*.lean"))
    domain_files = sorted(DOMAINS_LEAN_DIR.rglob("*.lean"))
    all_lean = spine_files + chapter_files + domain_files

    errors: list[str] = []

    # 1. Forbidden Lean tokens
    for path in all_lean:
        text = path.read_text(encoding="utf-8")
        for label, pat in FORBIDDEN_LEAN:
            for m in pat.finditer(text):
                line_no = text.count("\n", 0, m.start()) + 1
                rel = path.relative_to(ROOT).as_posix()
                errors.append(f"{rel}:{line_no}: forbidden Lean token ({label}): `{m.group(0).strip()}`")

    # 2. Private leaks and merge markers across public repo files
    for path in iter_project_files(SCAN_EXTS):
        if path.name == "audit.py":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        for label, pat in PRIVATE_LEAKS:
            for m in pat.finditer(text):
                line_no = text.count("\n", 0, m.start()) + 1
                rel = path.relative_to(ROOT).as_posix()
                errors.append(f"{rel}:{line_no}: private leak ({label})")
        for m in MERGE_MARKER_RE.finditer(text):
            line_no = text.count("\n", 0, m.start()) + 1
            errors.append(f"{path.relative_to(ROOT).as_posix()}:{line_no}: merge marker")

    # 3. Import rule
    for path in [ROOT / "DimensionalUnification.lean", *spine_files]:
        allowed = "DimensionalUnification.Core." if path.parent.name == "Core" else "DimensionalUnification."
        for name in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
            if name.split(".")[0] != "Mathlib" and not name.startswith(allowed):
                errors.append(f"{path.relative_to(ROOT).as_posix()}: must not import {name}")

    # 4. Cross-reference lint
    qualified, _ = collect_declarations(all_lean)
    errors.extend(check_xrefs(qualified))

    if errors:
        print(f"AUDIT FAILED ({len(errors)} issue(s)):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print(f"AUDIT OK: {len(all_lean)} Lean files, no forbidden tokens, leaks or broken references")
    return 0


if __name__ == "__main__":
    sys.exit(main())
