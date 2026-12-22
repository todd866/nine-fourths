#!/usr/bin/env python3
"""Keep the physics side from growing back.

On 21 December 2026 this repository had eight versions of one ball, five names for one assumption and 166 theorems
named after Einstein's equation. They were cut to one of each kind that is needed. This check counts what is left and
fails if a count rises above its limit in scoreboard.json. Lower a limit whenever a count falls (`--lower`). Raising one
is a decision for the author, made by editing the file by hand and saying why in the commit.
"""

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIMITS = Path(__file__).with_name("scoreboard.json")
LEAN = ROOT / "lean" / "mathlib" / "Unification"
DECLARATION = r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"


def sources(folder):
    return [p.read_text(encoding="utf8") for p in sorted(folder.rglob("*.lean"))]


def count(folder, pattern):
    return sum(len(re.findall(DECLARATION + pattern, text, re.M)) for text in sources(folder))


def measure():
    heat = LEAN / "RegistrationHeat"
    return {
        "theorems named after Einstein's equation": count(LEAN, r"(?:theorem|lemma)\s+[\w.']*[eE]instein"),
        "structures for a ball or a whole": count(heat, r"structure\s+\w*(?:Ball|Whole|Cuts)\b"),
        "structures in RegistrationHeat": count(heat, r"structure\s"),
        "lines of Lean in RegistrationHeat": sum(text.count("\n") for text in sources(heat)),
        "lines in docs/REGISTRATION_HEAT.md": (ROOT / "docs" / "REGISTRATION_HEAT.md").read_text(encoding="utf8").count("\n"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lower", action="store_true", help="lower each limit to today's count; never raises one")
    args = parser.parse_args()
    now = measure()
    limits = json.loads(LIMITS.read_text()) if LIMITS.exists() else {}
    if args.lower:
        limits = {name: min(value, limits.get(name, value)) for name, value in now.items()}
        LIMITS.write_text(json.dumps(limits, indent=2) + "\n")
    over = [name for name, value in now.items() if value > limits.get(name, value)]
    for name, value in now.items():
        print(f"{value:6d}  (limit {limits.get(name, 'none')})  {name}" + ("   OVER" if name in over else ""))
    if over:
        sys.exit("Over the limit. Merge or remove something instead of adding beside it.")


if __name__ == "__main__":
    main()
