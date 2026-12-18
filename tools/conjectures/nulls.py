#!/usr/bin/env python3
"""What the catalogue's null models hold fixed, and what they destroy.

A conjecture's evidence is often an excess over a permutation control. Which
permutation matters: shuffling a sequence tests first-order composition, while
permuting one unit among its partners destroys a named joint relation and keeps
every marginal. The second kind is the empirical counterpart of this library's
separating test, which vanishes on a triple that shares one basis
(`lean/mathlib/Whole/SeparatingTest.lean`) and of `cuts_do_not_fix_whole`.

    python3 tools/conjectures/nulls.py            # counts per null kind
    python3 tools/conjectures/nulls.py --sentences  # the control sentences

The sharpest kind is the synonymous shuffle: it permutes codon choice inside the
genetic code's collision classes, so it holds the translated protein exactly
fixed and destroys only what the translation readout discards.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

STATE = Path(os.environ.get("CONJECTURES_STATE", Path.home() / ".local/state/conjectures"))

# What the control holds fixed, and so what its excess is evidence for.
KINDS = {
    "synonymous (holds the protein fixed)":
        r"synonymous shuffle|shuffl\w*[^.]{0,40}synonymous|synonymous[^.]{0,40}shuffl|"
        r"possible synonymous substitutions were ranked",
    "pairing (permutes one unit among its partners)":
        r"permut\w*[^.]{0,30}among|shuffl\w*[^.]{0,30}among|among the pairs|"
        r"shuffled within arrays|shuffled among lineages|preserved relatedness",
    "phase (shifts a periodic prediction out of register)":
        r"out of phase|shifted[^.]{0,30}phase|phase[- ]shift",
    "composition (preserves base or dinucleotide counts)":
        r"dinucleotide shuffl|shuffled sequence|shuffled control|mononucleotide|"
        r"Markov model|background model",
    "labels (permutes an annotation, keeps the data)":
        r"label shuffl|shuffled gene labels|shuffles of the classes|shuffled and renamed",
}


def load() -> list[dict]:
    path = STATE / "entries.jsonl"
    if not path.exists():
        print(f"no {path}; run ingest.py first", file=sys.stderr)
        sys.exit(1)
    with path.open() as f:
        return [json.loads(l) for l in f]


def blob(e: dict) -> str:
    return " ".join([e.get("summary", "")] +
                    [b.get("text", "") + " " + b.get("method", "") + " " + b.get("claim", "")
                     for b in e.get("evidence", [])])


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sentences", action="store_true")
    args = ap.parse_args()
    entries = load()
    n = len(entries)

    if args.sentences:
        pat = re.compile(r"[^.]*\b(?:shuffl\w*|permut\w*|out of phase)\b[^.]*\.")
        for e in sorted(entries, key=lambda x: x["id"]):
            for s in pat.findall(blob(e)):
                print(f"[{e['id']:3d}] {re.sub(r'\\s+', ' ', s).strip()[:200]}")
        return 0

    ANY = r"\bshuffl\w*|\bpermut\w*|\brandomiz\w*|\bscrambl\w*|reordered|out of phase"
    hits: dict[str, list[int]] = {k: [] for k in KINDS}
    anynull, classified = set(), set()
    for e in entries:
        b = blob(e)
        if re.search(ANY, b, re.I):
            anynull.add(e["id"])
        for k, p in KINDS.items():
            if re.search(p, b, re.I):
                hits[k].append(e["id"])
                classified.add(e["id"])
    print(f"entries: {n}\n")
    print(f"{len(anynull):4d}  {100*len(anynull)//n:3d}%  mention a permutation or randomisation control")
    print("\nof those, by what the control holds fixed (an entry may use several):")
    for k in KINDS:
        v = hits[k]
        print(f"  {len(v):4d}  {100*len(v)//n:3d}%  {k}")
        if k.startswith(("synonymous", "phase")):
            print(f"        ids: {', '.join(str(i) for i in sorted(v))}")
    rest = anynull - classified
    print(f"  {len(rest):4d}  {100*len(rest)//n:3d}%  unclassified by the patterns above")
    print("\nThe composition row is the routine first-order control of genomics and carries no"
          "\nparticular weight. Only the pairing, phase and synonymous rows destroy a named joint"
          "\nrelation while keeping its marginals. These counts describe the catalogue's method,"
          "\nnot a property of the organisms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
