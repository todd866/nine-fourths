#!/usr/bin/env python3
"""Check a filled audit report and print counts by severity."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

from check_registry import DEFAULT_REGISTRY, load_registry

FINDING_SEVERITIES = ("decisive", "material")
SEVERITIES = (*FINDING_SEVERITIES, "acknowledged", "not_applicable")


def has_text(value: object) -> bool:
    return isinstance(value, str) and bool(value.strip())


def validate_report(report: object, registry_ids: set[str]) -> tuple[dict[str, int], list[str]]:
    counts = dict.fromkeys(SEVERITIES, 0)
    if not isinstance(report, dict) or not isinstance(report.get("findings"), list):
        return counts, ["Expected an object with a 'findings' list"]

    errors = []
    for row, finding in enumerate(report["findings"], start=1):
        if not isinstance(finding, dict):
            errors.append(f"Report row {row}: expected an object")
            continue

        registry_id = finding.get("registry_id")
        label = f"Report row {row}"
        if not isinstance(registry_id, str) or registry_id not in registry_ids:
            errors.append(f"{label}: unknown registry_id {registry_id!r}")
        else:
            label += f" ({registry_id})"

        severity = finding.get("severity")
        if severity not in SEVERITIES:
            errors.append(f"{label}: invalid severity {severity!r}")
            continue
        counts[severity] += 1

        if severity != "not_applicable":
            for field in ("claim_quote", "claim_location"):
                if not has_text(finding.get(field)):
                    errors.append(f"{label}: '{field}' must be a non-empty string")

        acknowledgment = has_text(finding.get("acknowledgment_quote"))
        if severity == "acknowledged" and not acknowledgment:
            errors.append(f"{label}: 'acknowledgment_quote' must quote the authors")
        if severity in FINDING_SEVERITIES and acknowledgment:
            errors.append(f"{label}: use 'acknowledged' when the authors state the limitation")

    return counts, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--registry", type=Path, default=DEFAULT_REGISTRY)
    args = parser.parse_args(argv)

    try:
        registry_ids = {entry["id"] for entry in load_registry(args.registry)}
        report = json.loads(args.report.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        print(f"Error reading registry or report: {exc}", file=sys.stderr)
        return 1

    counts, errors = validate_report(report, registry_ids)
    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1

    for severity, count in counts.items():
        print(f"{severity}: {count}")
    print(f"findings: {sum(counts[severity] for severity in FINDING_SEVERITIES)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
