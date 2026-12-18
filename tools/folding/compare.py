#!/usr/bin/env python3
"""Put the rule-rank numbers against measured folding rates.

Reads the table `rulerank.py` writes and reports, for the two-state proteins and
for all of them, how well each structural quantity predicts the measured folding
rate `ln kf`. Spearman is used as well as Pearson because nothing here claims the
relation is linear.

    uv run --no-project --with numpy --with scipy python3 -I \\
        tools/folding/compare.py --ranks <our csv> --table <published csv>

The point of comparison is relative contact order, which is the quantity the
literature already uses. A new quantity earns its place only by beating it, or by
explaining what it leaves.
"""
from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import numpy as np
from scipy import stats

QUANTITIES = [
    ("co", "relative contact order (recomputed here)"),
    ("co_table", "relative contact order (as published)"),
    ("length", "chain length"),
    ("contacts", "native contacts"),
    ("rank", "registrations: rank of the contact rules"),
    ("free", "contacts the others already force"),
    ("free_frac", "free fraction: free / contacts"),
    ("local_frac", "rank reachable within 8 residues, over total rank"),
    ("reach50", "reach for half the rank, over chain length"),
    ("reach90", "reach for nine tenths of the rank, over chain length"),
    ("depth", "depth: registrations that must be made in sequence"),
    ("depth_frac", "depth / rank"),
    ("log_depth", "log depth"),
    ("slow_half", "registrations to kill half the slow-mode compliance"),
    ("log_slow_half", "log of that"),
    ("slow_half_frac", "that, over the total registrations"),
    ("slow_basis_frac", "compliance the independent contacts capture"),
    ("depth_all", "depth without the independence test"),
    ("log_depth_all", "log depth without the independence test"),
    ("lro", "long-range order: contacts past 12 residues, over length"),
    ("long_range", "long-range contacts, count"),
    ("aco_own", "absolute contact order, recomputed here"),
    ("price", "collapse price of the spectrum: -(1/2) sum log k"),
    ("price_mean", "the same per mode: -(1/2) mean log k"),
    ("price_spread", "spread of log stiffness over the modes"),
    ("walk_price", "collapse price paid along the fold's own path"),
    ("walk_price_mean", "the same per paid registration"),
    ("walk_paid", "registrations that still cost something, at tolerance"),
    ("walk_paid_frac", "that, over the contacts"),
    ("log_walk_price", "log of the path price"),
    ("wait_total", "log of the fold's own waiting time, summed over steps"),
    ("wait_max", "the longest single wait: the rate-limiting registration"),
    ("wait_mean", "mean log wait per registration"),
    ("wait_gap", "wait_total - wait_max, bounded by log of the step count"),
    ("neg_wait_total", "minus that, for reading the slope against ln kf"),
    ("align_at_peak", "clocks to align at the rate-limiting registration"),
    ("align_max", "the most clocks any one registration must align"),
    ("align_mean", "clocks to align, averaged over registrations"),
    ("alignwait_total", "the alignment law's wait, summed over the path"),
    ("alignwait_max", "its largest single term"),
    ("alignwait_mean", "its mean per registration"),
    ("aco", "absolute contact order: published CO x length"),
    ("log_aco", "log absolute contact order"),
]


def load(path: Path, table: Path):
    """Join our structural measurements to the published rates, by PDB id and chain."""
    rates = {}
    with table.open(newline="", encoding="utf-8", errors="replace") as handle:
        for row in csv.DictReader(handle):
            key = ((row.get("PDB Id") or "").strip().upper(),
                   (row.get("Chain") or "A").strip() or "A")
            rates[key] = {"ln_kf": row.get("ln kf", ""),
                          "co_table": row.get("Contact Order", ""),
                          "length": row.get("Protein Length", ""),
                          "folding_type": row.get("Folding Type", "")}

    rows = []
    with path.open(newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle):
            published = rates.get((row["pdb"].strip().upper(), row["chain"].strip()))
            if published is None:
                continue
            row = {**row, **published}
            try:
                entry = {k: float(v) for k, v in row.items()
                         if k not in ("pdb", "chain", "folding_type") and v not in ("", "NA")}
            except ValueError:
                continue
            if "ln_kf" not in entry:
                continue
            if entry.get("co_table") and entry.get("length"):
                entry["aco"] = entry["co_table"] * entry["length"] / 100.0
                entry["log_aco"] = math.log(entry["aco"])
            if entry.get("depth", 0) > 0:
                entry["log_depth"] = math.log(entry["depth"])
            if entry.get("slow_half", 0) > 0:
                entry["log_slow_half"] = math.log(entry["slow_half"])
                if entry.get("rank"):
                    entry["slow_half_frac"] = entry["slow_half"] / entry["rank"]
            if entry.get("depth_all", 0) > 0:
                entry["log_depth_all"] = math.log(entry["depth_all"])
            if entry.get("walk_price", 0) > 0:
                entry["log_walk_price"] = math.log(entry["walk_price"])
            if math.isfinite(entry.get("wait_total", float("nan"))):
                entry["neg_wait_total"] = -entry["wait_total"]
            if entry.get("contacts"):
                entry["free_frac"] = entry["free"] / entry["contacts"]
            entry["pdb"] = row["pdb"] + row["chain"]
            entry["folding_type"] = (row.get("folding_type") or "").strip()
            rows.append(entry)
    return rows


def report(rows, title: str) -> None:
    print(f"\n{title}: {len(rows)} chains")
    if len(rows) < 5:
        return
    y = np.array([r["ln_kf"] for r in rows])
    print(f"  {'quantity':<52} {'pearson':>8} {'spearman':>9}")
    for key, label in QUANTITIES:
        usable = [r for r in rows if key in r and math.isfinite(r[key])]
        if len(usable) < 5:
            continue
        x = np.array([r[key] for r in usable])
        yy = np.array([r["ln_kf"] for r in usable])
        pearson = stats.pearsonr(x, yy).statistic
        spearman = stats.spearmanr(x, yy).statistic
        print(f"  {label:<52} {pearson:>8.3f} {spearman:>9.3f}  (n={len(usable)})")
    del y


MODELS = [
    ("contact order alone", ["co_table"]),
    ("long-range order alone", ["lro"]),
    ("every structural rival", ["co_table", "lro", "aco_own", "length"]),
    ("rivals + log depth", ["co_table", "lro", "aco_own", "length", "log_depth"]),
    ("rivals + price per mode",
     ["co_table", "lro", "aco_own", "length", "price_mean"]),
    ("rivals + path price per registration",
     ["co_table", "lro", "aco_own", "length", "walk_price_mean"]),
    ("rivals + log depth + path price",
     ["co_table", "lro", "aco_own", "length", "log_depth", "walk_price_mean"]),
    ("rivals + log depth + both prices",
     ["co_table", "lro", "aco_own", "length", "log_depth", "log_walk_price",
      "walk_price_mean"]),
    ("log depth alone", ["log_depth"]),
    ("wait_total alone", ["wait_total"]),
    ("wait_max alone", ["wait_max"]),
    ("align_at_peak alone", ["align_at_peak"]),
    ("align_mean alone", ["align_mean"]),
    ("long-range order + align_mean", ["lro", "align_mean"]),
    ("long-range order + align_mean + path price",
     ["lro", "align_mean", "walk_price_mean"]),
    ("alignwait_total alone", ["alignwait_total"]),
    ("long-range order + alignwait_total", ["lro", "alignwait_total"]),
    ("long-range order + align_at_peak", ["lro", "align_at_peak"]),
    ("long-range order + align_max", ["lro", "align_max"]),
    ("long-range order + align_at_peak + path price",
     ["lro", "align_at_peak", "walk_price_mean"]),
    ("long-range order + wait_total", ["lro", "wait_total"]),
    ("long-range order + wait_max", ["lro", "wait_max"]),
    ("long-range order + log depth", ["lro", "log_depth"]),
    ("long-range order + path price per registration",
     ["lro", "walk_price_mean"]),
    ("long-range order + log depth + path price",
     ["lro", "log_depth", "walk_price_mean"]),
    ("long-range order + price per mode", ["lro", "price_mean"]),
]


def holdout(rows: list[dict], keys: list[str], repeats: int, fraction: float,
            seed: int) -> tuple[float, float, float]:
    """Mean, spread and worst test R^2 over repeated random splits.

    R^2 on the held-out chains is measured against the held-out chains' own
    mean, so a model that only reproduces the training average scores zero, and
    a model that is worse than that average scores below zero.
    """
    y = np.array([r["ln_kf"] for r in rows])
    design = np.column_stack([np.ones(len(rows))]
                             + [np.array([r[k] for r in rows]) for k in keys])
    rng = np.random.default_rng(seed)
    scores = []
    cut = int(round(len(rows) * fraction))
    for _ in range(repeats):
        shuffled = rng.permutation(len(rows))
        test, train = shuffled[:cut], shuffled[cut:]
        beta = np.linalg.lstsq(design[train], y[train], rcond=None)[0]
        predicted = design[test] @ beta
        truth = y[test]
        scores.append(1.0 - np.sum((truth - predicted) ** 2)
                      / np.sum((truth - truth.mean()) ** 2))
    scores = np.array(scores)
    return float(scores.mean()), float(scores.std()), float(scores.min())


def report_holdout(rows: list[dict], repeats: int, fraction: float, seed: int) -> None:
    needed = sorted({k for _, keys in MODELS for k in keys} | {"ln_kf"})
    usable = [r for r in rows
              if all(math.isfinite(r.get(k, float("nan"))) for k in needed)]
    if len(usable) < 20:
        print("not enough chains with every quantity for a held-out test")
        return
    cut = int(round(len(usable) * fraction))
    print(f"\nHeld-out test, two-state only: {repeats} random splits of "
          f"{len(usable)} chains, {len(usable) - cut} fitted / {cut} tested")
    print(f"  {'model':<42} {'mean R2':>8} {'sd':>7} {'worst':>8}")
    for name, keys in MODELS:
        mean, spread, worst = holdout(usable, keys, repeats, fraction, seed)
        print(f"  {name:<42} {mean:>8.3f} {spread:>7.3f} {worst:>8.3f}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ranks", required=True, type=Path,
                        help="the table rulerank.py wrote")
    parser.add_argument("--table", required=True, type=Path,
                        help="the published table the rates come from")
    parser.add_argument("--holdout", type=int, default=0,
                        help="run this many random train/test splits as well")
    parser.add_argument("--test-fraction", type=float, default=1 / 3,
                        help="share of chains held out of each fit")
    parser.add_argument("--seed", type=int, default=20261218)
    args = parser.parse_args()
    rows = load(args.ranks, args.table)

    two_state = [r for r in rows if r["folding_type"].lower().startswith("two")]
    report(two_state, "Two-state folders")
    if args.holdout:
        report_holdout(two_state, args.holdout, args.test_fraction, args.seed)
    report(rows, "Every chain with a measured rate")

    # Does any of it survive once the published baselines have had their say?
    needed = ("co_table", "ln_kf", "log_depth", "aco", "log_aco", "length",
              "lro", "aco_own", "log_depth_all", "log_slow_half", "slow_half_frac",
              "price", "price_mean", "price_spread", "walk_price",
              "walk_price_mean", "walk_paid_frac", "log_walk_price",
              "wait_total", "wait_max", "wait_mean", "wait_gap",
              "align_at_peak", "align_max", "align_mean", "alignwait_total",
              "alignwait_max", "alignwait_mean")
    usable = [r for r in two_state
              if all(math.isfinite(r.get(k, float("nan"))) for k in needed)]
    if len(usable) >= 10:
        y = np.array([r["ln_kf"] for r in usable])

        def partial(target: str, controls: list[str]) -> tuple[float, float]:
            """Correlation of `target` with ln kf once `controls` are removed from both."""
            design = np.column_stack([np.ones(len(usable))]
                                     + [np.array([r[c] for r in usable]) for c in controls])
            x = np.array([r[target] for r in usable])
            rx = x - design @ np.linalg.lstsq(design, x, rcond=None)[0]
            ry = y - design @ np.linalg.lstsq(design, y, rcond=None)[0]
            return stats.pearsonr(rx, ry).statistic, stats.spearmanr(rx, ry).statistic

        print(f"\nPartial correlations with ln kf, two-state only (n={len(usable)}):")
        for target, controls in [
                ("log_depth", ["co_table"]),
                ("log_depth", ["log_aco"]),
                ("log_depth", ["co_table", "length"]),
                ("log_depth", ["co_table", "log_aco", "length"]),
                ("log_depth", ["lro"]),
                ("log_depth", ["co_table", "lro", "aco_own", "length"]),
                ("lro", ["log_depth"]),
                ("log_depth", ["log_depth_all"]),
                ("log_depth_all", ["log_depth"]),
                ("log_depth", ["log_depth_all", "lro"]),
                ("log_slow_half", ["lro"]),
                ("log_slow_half", ["log_depth"]),
                ("log_slow_half", ["co_table", "lro", "log_depth", "length"]),
                ("lro", ["log_slow_half"]),
                ("slow_half_frac", ["lro", "log_depth"]),
                ("co_table", ["log_depth"]),
                ("log_aco", ["log_depth"]),
                ("length", ["log_depth"]),
                ("price_mean", ["length"]),
                ("price_mean", ["co_table"]),
                ("price_mean", ["lro"]),
                ("price_mean", ["log_depth"]),
                ("price_mean", ["co_table", "lro", "aco_own", "length"]),
                ("price_mean", ["co_table", "lro", "aco_own", "length", "log_depth"]),
                ("price", ["length"]),
                ("price_spread", ["length", "price_mean"]),
                ("log_depth", ["price_mean"]),
                ("lro", ["price_mean"]),
                ("log_walk_price", ["length"]),
                ("walk_price_mean", ["length"]),
                ("walk_price_mean", ["co_table"]),
                ("walk_price_mean", ["lro"]),
                ("walk_price_mean", ["log_depth"]),
                ("walk_price_mean", ["co_table", "lro", "aco_own", "length"]),
                ("walk_price_mean", ["co_table", "lro", "aco_own", "length", "log_depth"]),
                ("walk_paid_frac", ["length", "lro"]),
                ("log_depth", ["walk_price_mean"]),
                ("lro", ["walk_price_mean"]),
                ("log_walk_price", ["co_table", "lro", "aco_own", "length"]),
                ("log_walk_price", ["log_depth"]),
                ("log_walk_price", ["co_table", "lro", "aco_own", "length", "log_depth"]),
                ("log_depth", ["log_walk_price"]),
                ("lro", ["log_walk_price"]),
                ("wait_total", ["length"]),
                ("wait_total", ["co_table", "lro", "aco_own", "length"]),
                ("wait_max", ["co_table", "lro", "aco_own", "length"]),
                ("wait_total", ["log_depth"]),
                ("log_depth", ["wait_total"]),
                ("lro", ["wait_total"]),
                ("align_at_peak", ["length"]),
                ("align_at_peak", ["lro"]),
                ("align_at_peak", ["co_table", "lro", "aco_own", "length"]),
                ("align_at_peak", ["co_table", "lro", "aco_own", "length", "log_depth"]),
                ("align_max", ["co_table", "lro", "aco_own", "length"]),
                ("align_mean", ["co_table", "lro", "aco_own", "length"]),
                ("lro", ["align_at_peak"]),
                ("log_depth", ["align_at_peak"]),
                ("alignwait_total", ["length"]),
                ("alignwait_total", ["co_table", "lro", "aco_own", "length"]),
                ("alignwait_mean", ["co_table", "lro", "aco_own", "length"]),
                ("lro", ["alignwait_total"])]:
            pearson, spearman = partial(target, controls)
            print(f"  {target:<12} controlling for {', '.join(controls):<34}"
                  f" {pearson:>7.3f} {spearman:>8.3f}")

        if all(math.isfinite(r.get("wait_total", float("nan"))) for r in usable):
            w = np.array([r["wait_total"] for r in usable])
            design = np.column_stack([np.ones(len(usable)), -w])
            beta = np.linalg.lstsq(design, y, rcond=None)[0]
            residual = y - design @ beta
            spread = float(np.sqrt(np.sum(residual ** 2) / (len(usable) - 2)))
            error = spread / float(np.sqrt(np.sum((w - w.mean()) ** 2)))
            print(f"\nThe parameter-free test: ln kf on minus the waiting time.")
            print(f"  derivation says the slope is 1 (delta, the mass and the "
                  f"time unit move the intercept only)")
            print(f"  measured slope {beta[1]:.3f} +/- {error:.3f}, "
                  f"intercept {beta[0]:.3f}")
            print(f"  ln kf spans {y.max() - y.min():.1f} nats; "
                  f"the waiting time spans {w.max() - w.min():.1f}")

        if all(math.isfinite(r.get("align_at_peak", float("nan"))) for r in usable):
            for name, key, floor in [("alignment at the rate-limiting step",
                                      "align_at_peak", math.log(2)),
                                     ("the most clocks any step aligns",
                                      "align_max", math.log(2)),
                                     ("the alignment law's own wait",
                                      "alignwait_total", 1.0)]:
                k = np.array([r[key] for r in usable])
                design = np.column_stack([np.ones(len(usable)), -k])
                beta = np.linalg.lstsq(design, y, rcond=None)[0]
                residual = y - design @ beta
                spread = float(np.sqrt(np.sum(residual ** 2) / (len(usable) - 2)))
                error = spread / float(np.sqrt(np.sum((k - k.mean()) ** 2)))
                print(f"\nJointPeriod's floor on {name}: slope at least "
                      f"log 2 = {floor:.3f} per clock")
                print(f"  measured slope {beta[1]:.3f} +/- {error:.3f}, "
                      f"intercept {beta[0]:.3f}")
                print(f"  {key} spans {k.min():.1f} to {k.max():.1f}; at log 2 a "
                      f"clock each that is {(k.max() - k.min()) * floor:.1f} nats "
                      f"against the rates' {y.max() - y.min():.1f}")

        print("\nFits, two-state only (R^2):")
        for name, keys in [("contact order", ["co_table"]),
                           ("log absolute contact order", ["log_aco"]),
                           ("log depth", ["log_depth"]),
                           ("long-range order", ["lro"]),
                           ("contact order + long-range order", ["co_table", "lro"]),
                           ("contact order + log depth", ["co_table", "log_depth"]),
                           ("every rival together", ["co_table", "lro", "aco_own", "length"]),
                           ("log depth, no independence test", ["log_depth_all"]),
                           ("log slow-half", ["log_slow_half"]),
                           ("log depth + log slow-half", ["log_depth", "log_slow_half"]),
                           ("every rival + log slow-half",
                            ["co_table", "lro", "aco_own", "length", "log_slow_half"]),
                           ("every rival + log depth + log slow-half",
                            ["co_table", "lro", "aco_own", "length", "log_depth",
                             "log_slow_half"]),
                           ("every rival + log depth",
                            ["co_table", "lro", "aco_own", "length", "log_depth"]),
                           ("log aco + log depth", ["log_aco", "log_depth"]),
                           ("collapse price per mode", ["price_mean"]),
                           ("collapse price, total", ["price"]),
                           ("length + price per mode", ["length", "price_mean"]),
                           ("length + price per mode + spread",
                            ["length", "price_mean", "price_spread"]),
                           ("price per mode + log depth", ["price_mean", "log_depth"]),
                           ("every rival + price per mode",
                            ["co_table", "lro", "aco_own", "length", "price_mean"]),
                           ("path price per registration", ["walk_price_mean"]),
                           ("log path price", ["log_walk_price"]),
                           ("length + path price per registration",
                            ["length", "walk_price_mean"]),
                           ("path price per registration + log depth",
                            ["walk_price_mean", "log_depth"]),
                           ("every rival + path price per registration",
                            ["co_table", "lro", "aco_own", "length", "walk_price_mean"]),
                           ("clocks at the rate-limiting registration",
                            ["align_at_peak"]),
                           ("the most clocks any registration aligns", ["align_max"]),
                           ("clocks to align, averaged", ["align_mean"]),
                           ("the alignment law's wait", ["alignwait_total"]),
                           ("the alignment law's wait, per step", ["alignwait_mean"]),
                           ("the fold's own waiting time", ["wait_total"]),
                           ("the longest single wait", ["wait_max"]),
                           ("mean log wait", ["wait_mean"]),
                           ("waiting time + long-range order", ["wait_total", "lro"]),
                           ("log path price + log depth", ["log_walk_price", "log_depth"]),
                           ("every rival + log path price",
                            ["co_table", "lro", "aco_own", "length", "log_walk_price"]),
                           ("every rival + log depth + log path price",
                            ["co_table", "lro", "aco_own", "length", "log_depth",
                             "log_walk_price"]),
                           ("every rival + log depth + log path price + path price per registration",
                            ["co_table", "lro", "aco_own", "length", "log_depth",
                             "log_walk_price", "walk_price_mean"]),
                           ("every rival + log depth + path price per registration",
                            ["co_table", "lro", "aco_own", "length", "log_depth",
                             "walk_price_mean"]),
                           ("every rival + log depth + price per mode",
                            ["co_table", "lro", "aco_own", "length", "log_depth",
                             "price_mean"])]:
            design = np.column_stack([np.ones(len(usable))]
                                     + [np.array([r[k] for r in usable]) for k in keys])
            fit = design @ np.linalg.lstsq(design, y, rcond=None)[0]
            r2 = 1.0 - np.sum((y - fit) ** 2) / np.sum((y - y.mean()) ** 2)
            print(f"  {name:<34} {r2:>6.3f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
