#!/usr/bin/env python3
"""Where does the collapse price's rate signal actually live?

`FOLD_DEPTH.md` reports that the walk's price per registration improves the
held-out prediction of folding rate. This script asks two questions about that
claim, both of which cut it down.

1. **Is the price doing the work, or a simpler quantity it coincides with?** If
   `delta` is small enough that every registration is charged, then

       price / registration = (1/2) * mean log compliance - log delta

   exactly, so the price carries no information about the resolution or the
   thresholding. The script fits that relation and compares the two as features.

2. **Does the gain survive a split by structural class?** Random splits mix the
   classes, so a fit can learn class membership. Fitting on every class but one
   and testing on the held-out class is the harder and fairer test.

The join, the splits and the score are `compare.py`'s, so the numbers here and there
are the same numbers.

Needs the compliance sequences `rulerank.py --compliances` writes, since it
recomputes the price at several resolutions without rerunning the walk.

Usage, from the repository root:

    uv run --no-project --with numpy --with scipy python3 -I \
        tools/folding/pricedecomp.py \
        --ranks docs/data/folding_depth.csv --table <published csv> \
        --compliances <the file rulerank.py --compliances wrote>
"""

from __future__ import annotations

import argparse
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import compare  # noqa: E402

FINE = 0.4          # angstroms: fine enough that every registration is charged
CALIBRATED = 1.02   # angstroms: what the heat calibration selects
RESOLUTIONS = (0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.02, 1.2)


def read_compliances(path: Path) -> dict[str, list[float]]:
    """Each chain's compliance sequence, by PDB id and chain as `compare.py` names it."""
    sequences: dict[str, list[float]] = {}
    with path.open(encoding="utf-8") as handle:
        for line in handle:
            fields = line.rstrip("\n").split(",")
            if len(fields) < 4:
                continue
            sequences[fields[0] + fields[1]] = [float(v) for v in fields[3].split()]
    return sequences


def price_at(compliances: list[float], delta: float) -> tuple[float, int]:
    """The walk's price at `delta`, and how many registrations it charged."""
    floor = delta * delta
    charged = [value for value in compliances if value > floor]
    return sum(0.5 * math.log(value / floor) for value in charged), len(charged)


def per_registration(compliances: list[float], delta: float) -> float:
    """That price per registration charged."""
    price, count = price_at(compliances, delta)
    return price / max(count, 1)


def load(ranks: Path, table: Path, compliances: Path) -> list[dict]:
    """The two-state rows of `compare.load` that have a compliance sequence."""
    sequences = read_compliances(compliances)
    rows: list[dict] = []
    for row in compare.load(ranks, table):
        series = sequences.get(row["pdb"])
        if not series or not row["folding_type"].lower().startswith("two"):
            continue
        fine_count = price_at(series, FINE)[1]
        coarse_count = price_at(series, CALIBRATED)[1]
        rows.append({
            **row, "series": series,
            "price_fine": per_registration(series, FINE),
            "price_calibrated": per_registration(series, CALIBRATED),
            "dropped_frac": (fine_count - coarse_count) / row["residues"],
            "regs_per_residue": fine_count / row["residues"],
            "mean_log_compliance": float(np.mean(np.log(series))),
            "charged_frac_fine": fine_count / len(series),
        })
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--ranks", required=True, type=Path)
    parser.add_argument("--table", required=True, type=Path)
    parser.add_argument("--compliances", required=True, type=Path)
    parser.add_argument("--splits", type=int, default=400)
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()

    rows = load(args.ranks, args.table, args.compliances)
    if len(rows) < 20:
        print(f"only {len(rows)} usable chains; need the two-state rates")
        return 1
    print(f"{len(rows)} two-state chains with both a rate and a compliance sequence")

    charged = np.array([row["charged_frac_fine"] for row in rows])
    fine = np.array([row["price_fine"] for row in rows])
    mean_log = np.array([row["mean_log_compliance"] for row in rows])
    slope, intercept = np.polyfit(mean_log, fine, 1)
    print(f"\nAt delta = {FINE} A the charged fraction is median "
          f"{np.median(charged):.4f}, min {charged.min():.4f}, so the price per "
          f"registration should be exactly (1/2) * mean log compliance - log delta:")
    print(f"  fitted slope     {slope:.4f}   predicted 0.5")
    print(f"  fitted intercept {intercept:.4f}   predicted {-math.log(FINE):.4f}")
    print(f"  correlation      {np.corrcoef(fine, mean_log)[0, 1]:.6f}")

    base = ["lro", "align_mean"]
    trials = [("baseline: LRO + clocks", []),
              (f"+ price per registration at {FINE} A", ["price_fine"]),
              (f"+ price per registration at {CALIBRATED} A", ["price_calibrated"]),
              ("+ mean log compliance", ["mean_log_compliance"]),
              ("+ registrations per residue", ["regs_per_residue"]),
              ("+ fraction of registrations that drop between them", ["dropped_frac"])]

    def random_split(features: list[str]) -> tuple[float, float, float]:
        return compare.holdout(rows, features, args.splits, 1 / 3, args.seed)

    print(f"\nRandom split, {args.splits} x (2/3 fit, 1/3 test), seed {args.seed}"
          " -- mean R2, sd, worst:")
    for name, extra in trials:
        mean, sd, worst = random_split(base + extra)
        print(f"  {name:56s} {mean:6.3f} {sd:6.3f} {worst:7.3f}")

    rivals = ["co_table", "lro", "aco_own", "length"]
    print("\nThe same splits, by the resolution the price is taken at -- mean R2:")
    print(f"  no price: LRO {random_split(['lro'])[0]:.3f}, "
          f"LRO + clocks {random_split(base)[0]:.3f}, "
          f"rivals {random_split(rivals)[0]:.3f}, "
          f"rivals + log depth {random_split(rivals + ['log_depth'])[0]:.3f}")
    print("  delta (A)   LRO + clocks + price   rivals + price")
    for delta in RESOLUTIONS:
        for row in rows:
            row["price"] = per_registration(row["series"], delta)
        print(f"  {delta:<9}   {random_split(base + ['price'])[0]:20.3f}"
              f"   {random_split(rivals + ['price'])[0]:14.3f}")

    held = compare.classes(rows)
    print(f"\nLeave-one-class-out (fit on the other two of {', '.join(held)};"
          " unlabelled rows and smaller classes on neither side):")
    for name, extra in trials[:3]:
        results = compare.class_holdout(rows, base + extra, held)
        line = "  ".join(f"{group}(n={len(result[0])}) {compare.r_squared(*result):+.3f}"
                         for group, result in zip(held, results))
        print(f"  {name:40s} {line}  pooled "
              f"{compare.r_squared(*compare.pooled(results)):+.3f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
