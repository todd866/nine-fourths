#!/usr/bin/env python3
"""Check the fold's heat floor against the measured conformational entropy.

`Unification.CellBio.Folding.FoldHeat` says a fold's collapse price *is* an
entropy, and so is charged by the second law: a fold of total price `P` exports
at least `k_B T P`. That makes the right-hand side measurable, because the
entropy a chain loses on folding has been measured.

The price the walk accumulates depends on one scale, the resolution `delta` a
registration needs, and only through `- log delta` per paid registration:

    price / residue = A - (registrations / residue) * log delta

So one measured number fixes `delta`, and the test is whether the value it fixes
is physically sensible and whether it is the *same* for every chain. Nothing here
is fitted to a folding rate.

Measured value used, quoted exactly:

    Baxa, Haruta, Freed and Sosnick, "Loss of conformational entropy in protein
    folding calculated using realistic ensembles and its implications for
    NMR-based calculations", PNAS 111(43):15396-15401 (2014).
    PMID 25313044, PMCID PMC4217416.
    "For ubiquitin, the total change in entropy is T(dS_Total) = 1.4
    kcal*mol(-1) per residue at 300 K with only 20% from the loss of side-chain
    entropy."

Their 80% that is not side chain is the part this model can speak for: the walk
is over backbone torsions only. Both comparisons are reported.

Usage, from the repository root:

    python3 tools/folding/foldheat.py --ranks docs/data/folding_depth.csv
"""

from __future__ import annotations

import argparse
import csv
import math
import statistics
from pathlib import Path

# Baxa et al. 2014, as quoted in the docstring.
BAXA_KCAL_PER_RESIDUE = 1.4
BAXA_SIDE_CHAIN_SHARE = 0.20
GAS_CONSTANT_KCAL = 1.987e-3          # kcal / (mol K)
TEMPERATURE = 300.0                   # K, the temperature Baxa et al. report at
WALK_DELTA = 0.5                      # angstroms, the resolution rulerank.py used


def summarise(values: list[float]) -> str:
    """Median, mean, spread and range of a column, for the report."""
    return (f"median {statistics.median(values):.2f}  mean {statistics.fmean(values):.2f}  "
            f"sd {statistics.pstdev(values):.2f}  "
            f"range {min(values):.2f}-{max(values):.2f}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--ranks", required=True, type=Path,
                        help="the table rulerank.py wrote")
    parser.add_argument("--delta", type=float, default=WALK_DELTA,
                        help="the resolution that table was measured at, angstroms")
    args = parser.parse_args()

    rt = GAS_CONSTANT_KCAL * TEMPERATURE
    total = BAXA_KCAL_PER_RESIDUE / rt
    backbone = (1.0 - BAXA_SIDE_CHAIN_SHARE) * total

    print(f"RT at {TEMPERATURE:.0f} K = {rt:.4f} kcal/mol, so Baxa et al. 2014's")
    print(f"  T dS_total   {BAXA_KCAL_PER_RESIDUE} kcal/mol per residue = {total:.2f} nats per residue")
    print(f"  backbone part, their 80%                      = {backbone:.2f} nats per residue")

    per_residue: list[float] = []
    per_registration: list[float] = []
    implied: dict[str, list[float]] = {"backbone": [], "total": []}
    with args.ranks.open(newline="") as handle:
        for row in csv.DictReader(handle):
            try:
                residues = float(row["residues"])
                price = float(row["walk_price"])
                paid = float(row["walk_paid"])
            except (KeyError, ValueError):
                continue
            if residues <= 0 or paid <= 0 or not math.isfinite(price):
                continue
            per_residue.append(price / residues)
            per_registration.append(paid / residues)
            for name, target in (("backbone", backbone), ("total", total)):
                # price/residue is affine in -log delta with slope paid/residue.
                implied[name].append(
                    args.delta * math.exp((price / residues - target) / (paid / residues)))

    if not per_residue:
        print("no usable rows")
        return 1

    print(f"\nMeasured here, over {len(per_residue)} chains, at delta = {args.delta} A:")
    print(f"  price per residue (nats)             {summarise(per_residue)}")
    print(f"  paid registrations per residue       {summarise(per_registration)}")
    print("\nThe resolution each chain's price implies, if its registrations are to")
    print("account for exactly the measured conformational entropy:")
    print(f"  against the backbone part (A)        {summarise(implied['backbone'])}")
    print(f"  against the total (A)                {summarise(implied['total'])}")
    print("\nThe test is the spread, not the centre: one resolution for every chain")
    print("is a claim, a different one per chain would be a fit.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
