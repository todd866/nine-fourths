#!/usr/bin/env python3
"""Generate docs/CATALOGUE.md from Lean module docstrings and check staleness."""
from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import re
import sys

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from stats import count_theorems, lean_files  # noqa: E402

REPO_ROOT = TOOLS_DIR.parent

SECTION_ORDER = [
    ("lean/core", "Core Lean (`lean/core`)", "Lean 4 standard library only, no Mathlib."),
    ("lean/mathlib/Whole", "Wholes and cuts (`lean/mathlib/Whole`)", "Matrix multiplication, cuts, separating tests, and Zeitlin fluid models."),
    ("lean/mathlib/Unification", "Bridges and physics (`lean/mathlib/Unification`)", "Thermodynamics, clocks, turbulence, quantum measurement, computation, geometry, and chemistry."),
    ("lean/mathlib/Speculative", "Speculative models (`lean/mathlib/Speculative`)", "Exploratory models kept out of the core and audited separately."),
    ("lean/mathlib/Bridges", "External proof bridges (`lean/mathlib/Bridges`)", "Interface modules linking to external developments."),
    ("lean/mathlib/Vendor", "Vendored libraries (`lean/mathlib/Vendor`)", "Vendored upstream formalizations used by the main library."),
    ("lean/mathlib", "Mathlib root and scripts (`lean/mathlib`)", "Root import files, central audit, and metadata scripts."),
    ("lean/pulse", "BioSystems companion (`lean/pulse`)", "Self-contained Lean 4.36.0 / Mathlib project accompanying the BioSystems manuscript."),
    ("lean/dimensional-unification", "Dimensional unification (`lean/dimensional-unification`)", "What hangs off the one theorem of todd866/dimensional-unification: derivations of its inputs, consequences, and domain modules."),
    ("lean/rh-bridge", "Riemann hypothesis bridge (`lean/rh-bridge`)", "Links the grain squeeze to the independent Riemann hypothesis formalization."),
    ("lean/omega-bridge", "Matrix-multiplication exponent bridge (`lean/omega-bridge`)", "Links the grain squeeze to the independent ω = 9/4 formalization."),
    ("lean/spacetime-bridge", "Spacetime bridge (`lean/spacetime-bridge`)", "Record systems and Minkowski volume bounds built against Physlib."),
]

ROOT_IMPORT_NAMES = {
    "Whole.lean",
    "Unification.lean",
    "Speculative.lean",
    "Pulse.lean",
    "DimensionalUnification.lean",
    "Chapters.lean",
    "Domains.lean",
    "OmegaBridge.lean",
    "PulseBridge.lean",
    "SpineBridge.lean",
}


def section_key(path: Path, lean_dir: Path) -> str:
    """Map a Lean file path to its catalogue section key."""
    rel = path.relative_to(lean_dir)
    if rel.parts[0] == "mathlib":
        if len(rel.parts) >= 3 and rel.parts[1] in {
            "Whole",
            "Unification",
            "Speculative",
            "Bridges",
            "Vendor",
        }:
            return f"lean/mathlib/{rel.parts[1]}"
        return "lean/mathlib"
    return f"lean/{rel.parts[0]}"


def sanitize_inline(text: str) -> str:
    """Normalize extracted docstring text so it renders cleanly in GitHub Markdown."""
    text = text.replace(r"$\infty$", "∞")
    text = text.replace(r"\,", " ")
    # Replace remaining simple inline math spans with plain text to avoid stray $ in list items.
    text = re.sub(r"\$([^$]+)\$", r"\1", text)
    text = text.replace("$", "")
    # Escape raw pipe characters outside code spans so Markdown rendering never confuses them.
    text = re.sub(r"\s+", " ", text).strip()
    return text


def trim_summary(text: str, limit: int = 210) -> str:
    """Trim a summary cleanly without splitting inside inline code or Markdown markup."""
    if len(text) <= limit:
        return text
    cut = text[:limit]
    # Prefer ending at a sentence boundary outside backticks.
    for match in reversed(list(re.finditer(r"\.(?:\s|$)", cut))):
        candidate = cut[: match.start() + 1]
        if len(candidate) >= 75 and candidate.count("`") % 2 == 0:
            return candidate
    # Otherwise cut at a word boundary, stepping back before any unmatched backtick.
    candidate = cut.rsplit(" ", 1)[0]
    if candidate.count("`") % 2 != 0:
        last_tick = candidate.rfind("`")
        if last_tick > 0:
            candidate = candidate[:last_tick].rstrip()
    # Balance trailing unclosed parentheses.
    while candidate.count("(") > candidate.count(")"):
        idx = candidate.rfind("(")
        if idx <= 0:
            break
        candidate = candidate[:idx].rstrip()
    candidate = candidate.rstrip(" ,;:-—–")
    return candidate + "..."


def extract_docstring_summary(path: Path, text: str) -> str:
    """Extract a concise one-line summary from a Lean file's module docstring."""
    summary = ""
    doc_match = re.search(r"/-!(.*?)-/", text, re.S)
    if doc_match:
        lines = [line.strip() for line in doc_match.group(1).strip().splitlines()]
        heading = ""
        para: list[str] = []
        for line in lines:
            if not line:
                if para:
                    break
                continue
            if line.startswith("#"):
                if not heading and not para:
                    heading = line.lstrip("#").strip()
                elif para:
                    break
                continue
            if re.match(r"^[-*=]{3,}$", line):
                continue
            para.append(line)
        para_text = " ".join(para)
        if heading and para_text:
            if para_text.lower().startswith(heading.lower()):
                summary = para_text
            else:
                summary = f"{heading} — {para_text}"
        elif heading:
            summary = heading
        else:
            summary = para_text
    else:
        block_match = re.match(r"\s*/-(?!-)(.*?)-/", text, re.S)
        if block_match and "Copyright" not in block_match.group(1):
            lines = [line.strip() for line in block_match.group(1).splitlines() if line.strip()]
            summary = " ".join(lines[:3])
        if not summary:
            comments: list[str] = []
            for line in text.splitlines()[:15]:
                stripped = line.strip()
                if stripped.startswith("--"):
                    content = stripped.lstrip("-").strip()
                    if content and "Copyright" not in content:
                        comments.append(content)
                elif comments:
                    break
            summary = " ".join(comments[:2])
        if not summary:
            if path.name in ROOT_IMPORT_NAMES:
                summary = "Root import module."
            elif "Audit" in path.name or path.name == "Check.lean":
                summary = "Axiom audit module."
            else:
                summary = "Support module."

    summary = sanitize_inline(summary)
    return trim_summary(summary)


def render_catalogue(lean_dir: Path) -> str:
    """Generate the full Markdown contents of docs/CATALOGUE.md."""
    by_section: dict[str, list[tuple[Path, int, int, str]]] = defaultdict(list)
    total_files = 0
    total_theorems = 0
    total_lines = 0

    for path in lean_files(lean_dir):
        text = path.read_text(encoding="utf-8", errors="replace")
        thms = count_theorems(text)
        line_count = len(text.splitlines())
        summary = extract_docstring_summary(path, text)
        key = section_key(path, lean_dir)
        by_section[key].append((path, thms, line_count, summary))
        total_files += 1
        total_theorems += thms
        total_lines += line_count

    known_keys = {k for k, _, _ in SECTION_ORDER}
    ordered_sections = list(SECTION_ORDER)
    for extra in sorted(set(by_section) - known_keys):
        ordered_sections.append((extra, f"`{extra}`", ""))

    out: list[str] = [
        "<!-- Generated by tools/catalogue.py. Do not edit by hand; run: python3 tools/catalogue.py --update -->",
        "",
        "# Catalogue of Lean modules",
        "",
        (
            f"Generated from module docstrings across `lean/`: "
            f"**{total_files:,} files**, **{total_theorems:,} theorems and lemmas**, "
            f"**{total_lines:,} lines**. See the [README](../README.md) for the plain-language "
            f"overview, [MAP.md](MAP.md) for dependencies, and [BRIDGES.md](BRIDGES.md) for physical inputs."
        ),
        "",
        "## Folders",
        "",
    ]

    for key, title, _desc in ordered_sections:
        entries = by_section.get(key)
        if not entries:
            continue
        sec_thms = sum(e[1] for e in entries)
        anchor = re.sub(r"[^a-z0-9 -]", "", title.lower()).strip().replace(" ", "-")
        out.append(f"- [{title}](#{anchor}) — {len(entries):,} files, {sec_thms:,} theorems/lemmas")

    for key, title, desc in ordered_sections:
        entries = by_section.get(key)
        if not entries:
            continue
        sec_thms = sum(e[1] for e in entries)
        sec_lines = sum(e[2] for e in entries)
        out.append("")
        out.append(f"## {title}")
        out.append("")
        if desc:
            out.append(f"{desc} ({len(entries):,} files, {sec_thms:,} theorems/lemmas, {sec_lines:,} lines.)")
        else:
            out.append(f"{len(entries):,} files, {sec_thms:,} theorems/lemmas, {sec_lines:,} lines.")
        out.append("")

        base_prefix = Path(key)
        for path, thms, _line_count, summary in entries:
            rel_from_lean = path.relative_to(lean_dir)
            rel_from_root = Path("lean") / rel_from_lean
            try:
                display = rel_from_root.relative_to(base_prefix).as_posix()
            except ValueError:
                display = rel_from_root.as_posix()
            link = f"../{rel_from_root.as_posix()}"
            if thms == 1:
                badge = " (1 theorem)"
            elif thms > 1:
                badge = f" ({thms} theorems)"
            else:
                badge = ""
            out.append(f"- [`{display}`]({link}){badge} — {summary}")

    out.append("")
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-dir",
        type=Path,
        default=REPO_ROOT / "lean",
        help="Path to lean/ directory (default: repo lean/)",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=REPO_ROOT / "docs" / "CATALOGUE.md",
        help="Output Markdown file (default: docs/CATALOGUE.md)",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--update",
        action="store_true",
        help="Regenerate docs/CATALOGUE.md",
    )
    mode.add_argument(
        "--check",
        action="store_true",
        help="Exit non-zero if docs/CATALOGUE.md is stale",
    )
    args = parser.parse_args(argv)

    rendered = render_catalogue(args.lean_dir)

    if args.check:
        if not args.output.exists():
            print(f"{args.output} is missing. Run: python3 tools/catalogue.py --update", file=sys.stderr)
            return 1
        current = args.output.read_text(encoding="utf-8")
        if current != rendered:
            print(
                f"{args.output} is stale. Run: python3 tools/catalogue.py --update",
                file=sys.stderr,
            )
            return 1
        print(f"OK: {args.output} is up to date.")
        return 0

    if args.update:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
        print(f"Updated {args.output} ({len(rendered.splitlines())} lines).")
        return 0

    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
