#!/usr/bin/env python3
"""Verify audit/statistics/registry.json against the Lean sources in lean/mathlib."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_REGISTRY = Path(__file__).resolve().parent / "registry.json"
DEFAULT_LEAN_DIR = REPO_ROOT / "lean" / "mathlib" / "Unification" / "StatAudit"

TEXT_FIELDS = (
    "statistic",
    "cannot_decide",
    "lean_theorem",
    "witness",
    "what_would_settle_it",
    "question",
)
LIST_FIELDS = (
    "trigger_phrases",
    "claim_patterns",
    "applies_when",
    "does_not_apply_when",
)

NAME = r"[\w.']+"
DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|local)[ \t]+)*"
    rf"(?:theorem|lemma|def|structure|inductive)\s+({NAME})"
)
SCOPE = re.compile(
    rf"^(namespace|(?:(?:public|noncomputable|meta) )*section|end)"
    rf"(?:[ \t]+({NAME}))?[ \t]*$"
)
TOKENS = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
DELIMITERS = re.compile(r"/-|-/")


def strip_comments_and_strings(source: str) -> str:
    """Replace Lean comments and string literals with spaces, preserving newlines."""
    parts: list[str] = []
    end = 0
    while match := TOKENS.search(source, end):
        parts.append(source[end : match.start()])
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
            parts.append(re.sub(r"[^\n]", " ", source[match.start() : end]))
        else:
            parts.append(re.sub(r"[^\n]", " ", match[0]))
    return "".join(parts) + source[end:]


def collect_declarations(lean_dir: Path) -> dict[str, Path]:
    """Collect fully qualified Lean declaration names under lean_dir."""
    declarations: dict[str, Path] = {}
    for path in sorted(lean_dir.rglob("*.lean")):
        stripped = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        scopes: list[str | None] = []
        pending_attrs = ""
        for line in stripped.splitlines():
            if line.lstrip().startswith("@[") and line.rstrip().endswith("]"):
                pending_attrs += line + " "
                continue
            full_line = pending_attrs + line
            pending_attrs = ""
            if scope := SCOPE.fullmatch(full_line.strip()):
                kind, name = scope.groups()
                if kind == "end":
                    if scopes:
                        scopes.pop()
                else:
                    scopes.append(name if kind == "namespace" else None)
            elif decl := DECLARATION.match(full_line):
                raw_name = decl.group(1)
                if raw_name.startswith("_root_."):
                    fqn = raw_name.removeprefix("_root_.")
                else:
                    fqn = ".".join([s for s in scopes if s] + [raw_name])
                declarations[fqn] = path
    return declarations


def collect_index_theorems(index_file: Path) -> set[str]:
    """Extract theoremName string literals from Index.lean."""
    if not index_file.exists():
        return set()
    text = index_file.read_text(encoding="utf-8")
    return set(re.findall(r'theoremName\s*:=\s*"([^"]+)"', text))


def read_entries(registry_path: Path) -> list:
    payload = json.loads(registry_path.read_text(encoding="utf-8"))
    if isinstance(payload, dict) and isinstance(payload.get("entries"), list):
        entries = payload["entries"]
    elif isinstance(payload, list):
        entries = payload
    else:
        raise ValueError(f"{registry_path}: expected object with 'entries' list or a top-level list")
    if not entries:
        raise ValueError(f"{registry_path}: entries list is empty")
    return entries


def entry_errors(entries: list) -> list[str]:
    errors: list[str] = []
    seen_ids: set[str] = set()
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"Entry {idx}: expected JSON object")
            continue
        for field in ("id", *TEXT_FIELDS, *LIST_FIELDS):
            if field not in entry:
                errors.append(f"Entry {idx}: missing required field '{field}'")
        entry_id = entry.get("id", f"#{idx}")
        if not isinstance(entry_id, str) or not entry_id.strip():
            errors.append(f"Entry {idx}: 'id' must be a non-empty string")
        elif entry_id in seen_ids:
            errors.append(f"Duplicate entry id '{entry_id}'")
        else:
            seen_ids.add(entry_id)

        for str_field in TEXT_FIELDS:
            val = entry.get(str_field)
            if not isinstance(val, str) or not val.strip():
                errors.append(f"Entry '{entry_id}': '{str_field}' must be a non-empty string")

        for list_field in LIST_FIELDS:
            val = entry.get(list_field)
            if not isinstance(val, list) or not val or not all(
                isinstance(item, str) and item.strip() for item in val
            ):
                errors.append(
                    f"Entry '{entry_id}': '{list_field}' must be a non-empty list of strings"
                )

    return errors


def load_registry(registry_path: Path) -> list[dict]:
    """Read the registry and validate its fields."""
    entries = read_entries(registry_path)
    if errors := entry_errors(entries):
        raise ValueError("\n".join(errors))
    return entries


def validate_registry(registry_path: Path, lean_dir: Path) -> list[str]:
    """Validate registry schema and check all lean_theorem references exist."""
    try:
        entries = load_registry(registry_path)
    except (OSError, ValueError) as exc:
        return [str(exc)]

    errors: list[str] = []
    declarations = collect_declarations(lean_dir)
    if not declarations:
        errors.append(f"No Lean declarations found under {lean_dir}")

    index_theorems = collect_index_theorems(lean_dir / "Index.lean")
    registry_theorems = {entry["lean_theorem"] for entry in entries}
    for entry in entries:
        theorem_name = entry["lean_theorem"]
        if theorem_name not in declarations:
            errors.append(
                f"Entry '{entry['id']}': lean_theorem '{theorem_name}' not found under {lean_dir}"
            )

    if index_theorems and index_theorems != registry_theorems:
        missing_in_index = sorted(registry_theorems - index_theorems)
        missing_in_registry = sorted(index_theorems - registry_theorems)
        if missing_in_index:
            errors.append(f"Theorems in registry.json missing from Index.lean: {missing_in_index}")
        if missing_in_registry:
            errors.append(f"Theorems in Index.lean missing from registry.json: {missing_in_registry}")

    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry", type=Path, default=DEFAULT_REGISTRY)
    parser.add_argument("--lean-dir", type=Path, default=DEFAULT_LEAN_DIR)
    args = parser.parse_args(argv)

    errors = validate_registry(args.registry, args.lean_dir)
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    entries = read_entries(args.registry)
    print(f"OK: verified {len(entries)} statistical blind-spot entries against {args.lean_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
