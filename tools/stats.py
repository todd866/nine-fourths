#!/usr/bin/env python3
"""Count Lean modules, theorems/lemmas, and lines under lean/, and sync README.md."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
START_MARKER = "<!-- stats -->"
END_MARKER = "<!-- /stats -->"

NAME = r"[\w.']+"
DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|local)[ \t]+)*"
    rf"(?:theorem|lemma)\s+({NAME})"
)
TOKENS = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
DELIMITERS = re.compile(r"/-|-/")


@dataclass(frozen=True)
class GroupStats:
    modules: int = 0
    theorems: int = 0
    lines: int = 0


def without_comments(source: str) -> str:
    """Replace Lean comments and string literals with spaces, preserving newlines."""
    parts: list[str] = []
    end = 0
    while match := TOKENS.search(source, end):
        parts.append(source[end:match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                marker = DELIMITERS.search(source, end)
                if marker is None:
                    end = len(source)
                    break
                end = marker.end()
                depth += 1 if marker[0] == "/-" else -1
            parts.append(re.sub(r"[^\n]", " ", source[match.start():end]))
        else:
            parts.append(re.sub(r"[^\n]", " ", match[0]))
    return "".join(parts) + source[end:]


def count_theorems(source: str) -> int:
    """Count theorem and lemma declarations in a Lean source file."""
    stripped = without_comments(source)
    count = 0
    pending_attributes = ""
    for line in stripped.splitlines():
        if line.lstrip().startswith("@[") and line.rstrip().endswith("]"):
            pending_attributes += line + " "
            continue
        line = pending_attributes + line
        pending_attributes = ""
        if DECLARATION.match(line):
            count += 1
    return count


def lean_files(lean_dir: Path) -> list[Path]:
    """Return sorted .lean files under lean_dir, skipping .lake and hidden dirs."""
    files = []
    for path in sorted(lean_dir.rglob("*.lean")):
        rel_parts = path.relative_to(lean_dir).parts
        if any(part.startswith(".") for part in rel_parts):
            continue
        files.append(path)
    return files


def group_for(path: Path, lean_dir: Path) -> str:
    """Assign a top-level display group for a Lean file."""
    rel = path.relative_to(lean_dir)
    if rel.parts[0] == "mathlib" and len(rel.parts) >= 3:
        return f"lean/mathlib/{rel.parts[1]}"
    return f"lean/{rel.parts[0]}"


def collect_stats(lean_dir: Path) -> tuple[dict[str, GroupStats], GroupStats]:
    """Compute per-group and total module, theorem/lemma, and line counts."""
    groups: dict[str, GroupStats] = {}
    total_modules = 0
    total_theorems = 0
    total_lines = 0

    for path in lean_files(lean_dir):
        text = path.read_text(encoding="utf-8", errors="replace")
        line_count = len(text.splitlines())
        theorem_count = count_theorems(text)
        group = group_for(path, lean_dir)
        prev = groups.get(group, GroupStats())
        groups[group] = GroupStats(
            modules=prev.modules + 1,
            theorems=prev.theorems + theorem_count,
            lines=prev.lines + line_count,
        )
        total_modules += 1
        total_theorems += theorem_count
        total_lines += line_count

    return groups, GroupStats(total_modules, total_theorems, total_lines)


def format_readme_block(groups: dict[str, GroupStats], total: GroupStats) -> str:
    """Format the compact stats line placed between <!-- stats --> markers."""
    named_keys = [
        ("lean/core", "`lean/core`"),
        ("lean/mathlib/Whole", "`Whole/`"),
        ("lean/mathlib/Unification", "`Unification/`"),
        ("lean/mathlib/Speculative", "`Speculative/`"),
        ("lean/mathlib/Vendor", "`Vendor/`"),
        ("lean/pulse", "`lean/pulse`"),
        ("lean/dimensional-unification", "`lean/dimensional-unification`"),
    ]
    parts: list[str] = []
    accounted_modules = 0
    accounted_theorems = 0
    for key, label in named_keys:
        if key in groups:
            g = groups[key]
            parts.append(f"{label}: {g.modules:,} files / {g.theorems:,}")
            accounted_modules += g.modules
            accounted_theorems += g.theorems

    other_modules = total.modules - accounted_modules
    other_theorems = total.theorems - accounted_theorems
    if other_modules > 0:
        parts.append(f"bridges and helpers: {other_modules:,} files / {other_theorems:,}")

    breakdown = "; ".join(parts)
    if breakdown:
        return (
            f"{total.modules:,} Lean files, {total.theorems:,} theorems and lemmas, "
            f"{total.lines:,} lines across `lean/` ({breakdown})."
        )
    return (
        f"{total.modules:,} Lean files, {total.theorems:,} theorems and lemmas, "
        f"{total.lines:,} lines across `lean/`."
    )


def format_table(groups: dict[str, GroupStats], total: GroupStats) -> str:
    """Format a plain-text summary table for CLI output."""
    width = max([len("Group"), *(len(g) for g in groups)], default=20)
    lines = [
        f"{'Group':<{width}}  {'Modules':>8}  {'Theorems':>9}  {'Lines':>9}",
        f"{'-' * width}  {'-' * 8}  {'-' * 9}  {'-' * 9}",
    ]
    for name in sorted(groups):
        g = groups[name]
        lines.append(f"{name:<{width}}  {g.modules:>8,}  {g.theorems:>9,}  {g.lines:>9,}")
    lines.append(f"{'-' * width}  {'-' * 8}  {'-' * 9}  {'-' * 9}")
    lines.append(f"{'Total':<{width}}  {total.modules:>8,}  {total.theorems:>9,}  {total.lines:>9,}")
    return "\n".join(lines)


def replace_stats_block(readme_text: str, stats_line: str) -> str:
    """Replace the content between <!-- stats --> and <!-- /stats --> markers."""
    pattern = re.compile(
        rf"({re.escape(START_MARKER)})(.*?)({re.escape(END_MARKER)})",
        re.S,
    )
    match = pattern.search(readme_text)
    if match is None:
        raise ValueError(f"Missing {START_MARKER} ... {END_MARKER} markers in README")
    replacement = f"{START_MARKER}\n{stats_line}\n{END_MARKER}"
    return readme_text[:match.start()] + replacement + readme_text[match.end():]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-dir",
        type=Path,
        default=REPO_ROOT / "lean",
        help="Path to the lean/ directory (default: repo lean/)",
    )
    parser.add_argument(
        "--readme",
        type=Path,
        default=REPO_ROOT / "README.md",
        help="Path to README.md (default: repo README.md)",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--update",
        action="store_true",
        help="Rewrite the <!-- stats --> block in README.md",
    )
    mode.add_argument(
        "--check",
        action="store_true",
        help="Exit non-zero if the <!-- stats --> block in README.md is stale",
    )
    args = parser.parse_args(argv)

    groups, total = collect_stats(args.lean_dir)
    stats_line = format_readme_block(groups, total)

    if args.update or args.check:
        current = args.readme.read_text(encoding="utf-8")
        try:
            updated = replace_stats_block(current, stats_line)
        except ValueError as exc:
            print(str(exc), file=sys.stderr)
            return 1
        if args.check:
            if current != updated:
                print(
                    f"{args.readme} stats block is stale. Run: python3 tools/stats.py --update",
                    file=sys.stderr,
                )
                return 1
            print(f"OK: {stats_line}")
            return 0
        args.readme.write_text(updated, encoding="utf-8")
        print(f"Updated {args.readme}: {stats_line}")
        return 0

    print(format_table(groups, total))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
