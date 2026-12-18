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

Needs the compliance sequences `rulerank.py --compliances` writes, since it
recomputes the price at several resolutions without rerunning the walk.

Usage, from the repository root:

    uv run --no-project --with numpy python3 -I tools/folding/pricedecomp.py \
        --ranks docs/data/folding_depth.csv --table <published csv> \
        --compliances <the file rulerank.py --compliances wrote>
"""

from __future__ import annotations

import argparse
import csv
import math
from collections import Counter
from pathlib import Path

import numpy as np

FINE = 0.4          # angstroms: fine enough that every registration is charged
CALIBRATED = 1.02   # angstroms: what the heat calibration selects


def read_compliances(path: Path) -> dict[tuple[str, str], list[float]]:
    sequences: dict[tuple[str, str], list[float]] = {}
    with path.open(encoding="utf-8") as handle:
        for line in handle:
            fields = line.rstrip("\n").split(",")
            if len(fields) < 4:
                continue
            sequences[(fields[0], fields[1])] = [float(v) for v in fields[3].split()]
    return sequences


def price_at(compliances: list[float], delta: float) -> tuple[float, int]:
    """The walk's price at `delta`, and how many registrations it charged."""
    floor = delta * delta
    charged = [value for value in compliances if value > floor]
    return sum(0.5 * math.log(value / floor) for value in charged), len(charged)


def score(design: np.ndarray, y: np.ndarray, train, test) -> float:
    """Out-of-sample R², predicting the held-out rates from a fit on the rest."""
    beta, *_ = np.linalg.lstsq(design[train], y[train], rcond=None)
    residual = ((y[test] - design[test] @ beta) ** 2).sum()
    total = ((y[test] - y[train].mean()) ** 2).sum()
    return 1.0 - residual / total


def design_of(rows: list[dict], features: list[str]) -> np.ndarray:
    return np.column_stack([np.ones(len(rows))]
                           + [[row[name] for row in rows] for name in features])


def random_splits(rows, features, splits: int, seed: int):
    rng = np.random.default_rng(seed)
    y = np.array([row["lnkf"] for row in rows])
    design = design_of(rows, features)
    kept = len(rows) - len(rows) // 3
    out = [score(design, y, idx[:kept], idx[kept:])
           for idx in (rng.permutation(len(rows)) for _ in range(splits))]
    out = np.array(out)
    return out.mean(), out.std(), out.min()


def class_holdout(rows, features):
    y = np.array([row["lnkf"] for row in rows])
    design = design_of(rows, features)
    groups = [row["sclass"] for row in rows]
    answers = []
    for group in sorted(set(groups)):
        test = np.array([i for i, g in enumerate(groups) if g == group])
        train = np.array([i for i, g in enumerate(groups) if g != group])
        if len(test) < 4 or len(train) < 8:
            continue
        answers.append((group, len(test), score(design, y, train, test)))
    return answers


def load(ranks: Path, table: Path, compliances: Path) -> list[dict]:
    sequences = read_compliances(compliances)
    published: dict[tuple[str, str], tuple[float, str, str]] = {}
    with table.open(newline="", encoding="utf-8", errors="replace") as handle:
        for row in csv.DictReader(handle):
            key = ((row.get("PDB Id") or "").strip(),
                   ((row.get("Chain") or "A").strip() or "A"))
            try:
                published[key] = (float(row["ln kf"]),
                                  (row.get("Folding Type") or "").strip(),
                                  (row.get("Structural Class") or "").strip())
            except (KeyError, ValueError):
                continue

    rows: list[dict] = []
    with ranks.open(newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle):
            key = (row["pdb"], row["chain"])
            series, info = sequences.get(key), published.get(key)
            if not series or not info:
                continue
            rate, folding_type, structural_class = info
            if not folding_type.upper().startswith("T"):   # two-state only
                continue
            residues = int(row["residues"])
            fine_price, fine_count = price_at(series, FINE)
            coarse_price, coarse_count = price_at(series, CALIBRATED)
            rows.append({
                "lnkf": rate, "sclass": structural_class,
                "lro": float(row["lro"]), "clocks": float(row["align_mean"]),
                "price_fine": fine_price / max(fine_count, 1),
                "price_calibrated": coarse_price / max(coarse_count, 1),
                "dropped_frac": (fine_count - coarse_count) / residues,
                "regs_per_residue": fine_count / residues,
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

    base = ["lro", "clocks"]
    trials = [("baseline: LRO + clocks", []),
              (f"+ price per registration at {FINE} A", ["price_fine"]),
              (f"+ price per registration at {CALIBRATED} A", ["price_calibrated"]),
              ("+ mean log compliance", ["mean_log_compliance"]),
              ("+ registrations per residue", ["regs_per_residue"]),
              ("+ fraction of registrations that drop between them", ["dropped_frac"])]
    print(f"\nRandom split, {args.splits} x (2/3 fit, 1/3 test), seed {args.seed}"
          " -- mean R2, sd, worst:")
    for name, extra in trials:
        mean, sd, worst = random_splits(rows, base + extra, args.splits, args.seed)
        print(f"  {name:56s} {mean:6.3f} {sd:6.3f} {worst:7.3f}")

    print("\nStructural classes present:",
          dict(Counter(row["sclass"] for row in rows)))
    print("\nLeave-one-class-out (fit on the other classes, test on this one):")
    for name, extra in trials[:3]:
        answers = class_holdout(rows, base + extra)
        line = "  ".join(f"{group or 'unlabelled'}(n={size}) {value:+.3f}"
                         for group, size, value in answers)
        print(f"  {name:40s} {line}")
    print("\nA gain that appears on random splits and not here was partly a"
          " within-class gain: random splits mix the classes.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
