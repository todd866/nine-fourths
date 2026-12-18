#!/usr/bin/env python3
"""Write a paper audit worksheet to standard output and save a report template."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

from check_registry import DEFAULT_REGISTRY, load_registry
from validate_report import SEVERITIES


def make_report_template(paper: str, entries: list[dict]) -> dict:
    return {
        "paper": paper,
        "findings": [
            {
                "registry_id": entry["id"],
                "question": entry["question"],
                "applies_when": entry["applies_when"],
                "does_not_apply_when": entry["does_not_apply_when"],
                "what_would_settle_it": entry["what_would_settle_it"],
                "claim_quote": "",
                "claim_location": "",
                "statistic_used": "",
                "claim_needs_property": None,
                "acknowledgment_quote": "",
                "severity": "",
            }
            for entry in entries
        ],
    }


def make_worksheet(paper: str, entries: list[dict]) -> str:
    choices = ", ".join(f"`{severity}`" for severity in SEVERITIES)
    lines = [
        "# Statistics audit worksheet",
        "",
        f"**Paper** {paper}",
        "",
        "Check the paper for evidence that addresses the question before assigning a severity.",
        "Use `not_applicable` when the entry does not apply or the paper supplies enough evidence.",
    ]
    for entry in entries:
        lines.extend([
            "",
            f"## {entry['id']}",
            "",
            f"**Theorem** `{entry['lean_theorem']}`",
            "",
            f"**Statistic** {entry['statistic']}",
            "",
            f"**Property** {entry['cannot_decide']}",
            "",
            f"**Question** {entry['question']}",
            "",
            "**Applies when**",
            "",
            *(f"- {condition}" for condition in entry["applies_when"]),
            "",
            "**Does not apply when**",
            "",
            *(f"- {condition}" for condition in entry["does_not_apply_when"]),
            "",
            f"**What would settle it** {entry['what_would_settle_it']}",
            "",
            "- Paper's claim (exact quote)",
            "- Claim location (page, section, figure, or table)",
            "- Statistic used in the paper",
            "- Does the claim need the property above?",
            "- Do the authors acknowledge this limitation? Quote their words if they do.",
            f"- Severity ({choices})",
        ])
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", help="paper title or citation")
    parser.add_argument("--json-template", type=Path, required=True)
    parser.add_argument("--registry", type=Path, default=DEFAULT_REGISTRY)
    args = parser.parse_args(argv)

    try:
        entries = load_registry(args.registry)
        template = make_report_template(args.paper, entries)
        with args.json_template.open("x", encoding="utf-8") as output:
            json.dump(template, output, ensure_ascii=False, indent=2)
            output.write("\n")
    except (OSError, ValueError) as exc:
        print(f"Error reading registry or writing template: {exc}", file=sys.stderr)
        return 1

    sys.stdout.write(make_worksheet(args.paper, entries))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
