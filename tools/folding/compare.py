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

The published table is not one measurement per chain. It lists one chain twice, with
two rates, and four times it gives one measurement to two chains. All of those rows
are left out and the reason is printed: nothing in the table says which to believe.

Two ways to score a model on chains it was not fitted to, both keeping every chain
the table gives one protein name on one side:

    --holdout 400         random splits, a third of the chains held out each time
    --holdout-class       a whole structural class held out, for each class in turn
"""
from __future__ import annotations

import argparse
import csv
import math
import sys
from collections import Counter
from pathlib import Path

try:
    import numpy as np
    from scipy import stats
except ModuleNotFoundError:      # the fits need both; the join and the splits neither
    np = stats = None

# What is read from the published table, by the names used here.
NUMBERS = {"ln_kf": "ln kf", "co_table": "Contact Order", "length": "Protein Length",
           "temperature": "Temperature", "ph": "pH"}
WORDS = {"folding_type": "Folding Type", "sclass": "Structural Class",
         "protein": "Name"}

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
    ("log_detuning_mean", "log of the mean spread of rates a contact must bridge"),
    ("aco", "absolute contact order: published CO x length"),
    ("log_aco", "log absolute contact order"),
]


def numbers(row: dict) -> dict[str, float]:
    """The fields of a row that hold a number. A blank or an NA holds none."""
    return {key: float(value) for key, value in row.items() if value not in ("", "NA")}


def published_rates(table: Path) -> tuple[dict[tuple[str, str], dict], list[str]]:
    """The published row of each chain, and why each row left out was left out.

    A chain is used when the table is clear about it: it has one rate, and no other
    chain is given the same measurement, which is the same rate at the same
    temperature and pH. Where the table is not clear every row concerned goes.
    Keeping one of them would be choosing the data.
    """
    listed: dict[tuple[str, str], list[dict]] = {}
    with table.open(newline="", encoding="utf-8", errors="replace") as handle:
        for row in csv.DictReader(handle):
            chain = ((row.get("PDB Id") or "").strip().upper(),
                     (row.get("Chain") or "A").strip() or "A")
            field = {ours: (row.get(theirs) or "").strip()
                     for ours, theirs in {**NUMBERS, **WORDS}.items()}
            listed.setdefault(chain, []).append(
                {**{key: field[key] for key in WORDS},
                 **numbers({key: field[key] for key in NUMBERS})})

    rates: dict[tuple[str, str], dict] = {}
    reasons: list[str] = []
    measured: dict[tuple, list[tuple[str, str]]] = {}
    for chain, rows in listed.items():
        if any(row != rows[0] for row in rows):
            reasons.append(f"{' '.join(chain)}: listed {len(rows)} times, "
                           + " and ".join(f"{row['folding_type']} at ln kf "
                                          f"{row.get('ln_kf')}" for row in rows))
        elif "ln_kf" not in rows[0]:
            reasons.append(f"{' '.join(chain)}: no rate")
        else:
            rates[chain] = rows[0]
        for one in {(row["ln_kf"], row.get("temperature"), row.get("ph"))
                    for row in rows if "ln_kf" in row}:
            measured.setdefault(one, []).append(chain)
    for (rate, temperature, ph), chains in measured.items():
        if len(chains) > 1:
            reasons.append(f"{' and '.join(map(' '.join, chains))}: one measurement, "
                           f"ln kf {rate} at {temperature} C and pH {ph}")
            for chain in chains:
                rates.pop(chain, None)
    return rates, reasons


def load(path: Path, table: Path):
    """Join our structural measurements to the published rates, by PDB id and chain.

    One entry per chain. What is left out is printed, with the reason.
    """
    rates, reasons = published_rates(table)
    measured: dict[tuple[str, str], list[dict]] = {}
    with path.open(newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle):
            chain = (row["pdb"].strip().upper(), row["chain"].strip())
            measured.setdefault(chain, []).append(row)

    rows = []
    for chain, copies in measured.items():
        if any(copy != copies[0] for copy in copies):
            reasons.append(f"{' '.join(chain)}: measured here {len(copies)} times, "
                           "with different results")
            continue
        if chain not in rates:
            continue
        ours, published = copies[0], rates[chain]
        entry = {**numbers({key: value for key, value in ours.items()
                            if key not in ("pdb", "chain")}), **published}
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
        if entry.get("detuning_mean", 0) > 0:
            entry["log_detuning_mean"] = math.log(entry["detuning_mean"])
        if math.isfinite(entry.get("wait_total", float("nan"))):
            entry["neg_wait_total"] = -entry["wait_total"]
        if entry.get("contacts"):
            entry["free_frac"] = entry["free"] / entry["contacts"]
        entry["pdb"] = ours["pdb"] + ours["chain"]
        entry["protein"] = published["protein"].upper() or entry["pdb"]
        rows.append(entry)
    for reason in reasons:
        print(f"left out: {reason}")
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
    ("long-range order + log mean detuning", ["lro", "log_detuning_mean"]),
]


def split(proteins: list[str], order, cut: int) -> tuple[list[int], list[int]]:
    """Row numbers of the tested side and the fitted side of one random split.

    `proteins` names the protein in each row and `order` is a permutation of the
    distinct names. Whole proteins are tested, in that order, until `cut` rows are,
    so no protein is ever on both sides.
    """
    rows_of: dict[str, list[int]] = {}
    for row, name in enumerate(proteins):
        rows_of.setdefault(name, []).append(row)
    names = list(rows_of)
    test: list[int] = []
    for index in order:
        if len(test) >= cut:
            break
        test += rows_of[names[index]]
    tested = set(test)
    return test, [row for row in range(len(proteins)) if row not in tested]


def predict(rows: list[dict], keys: list[str], train: list[int], test: list[int]):
    """The tested rows' ln kf, and what a least-squares fit to the others makes of it."""
    y = np.array([r["ln_kf"] for r in rows])
    design = np.column_stack([np.ones(len(rows))]
                             + [np.array([r[k] for r in rows]) for k in keys])
    beta = np.linalg.lstsq(design[train], y[train], rcond=None)[0]
    return y[test], design[test] @ beta


def r_squared(truth, predicted) -> float:
    """R^2 of the tested chains against their own mean, which a model has to beat to
    score above zero."""
    return float(1.0 - np.sum((truth - predicted) ** 2)
                 / np.sum((truth - truth.mean()) ** 2))


def holdout(rows: list[dict], keys: list[str], repeats: int, fraction: float,
            seed: int) -> tuple[float, float, float]:
    """Mean, spread and worst test R^2 over repeated random splits."""
    proteins = [r["protein"] for r in rows]
    rng = np.random.default_rng(seed)
    cut = int(round(len(rows) * fraction))
    scores = []
    for _ in range(repeats):
        test, train = split(proteins, rng.permutation(len(set(proteins))), cut)
        scores.append(r_squared(*predict(rows, keys, train, test)))
    scores = np.array(scores)
    return float(scores.mean()), float(scores.std()), float(scores.min())


def classes(rows: list[dict], least: int = 10) -> list[str]:
    """The structural classes with at least `least` chains.

    Rows with no class label belong to none: one of them could be of the very class
    being held out, so a fit that used it would not be blind to that class.
    """
    sizes = Counter(r["sclass"] for r in rows if r["sclass"])
    return sorted(name for name, size in sizes.items() if size >= least)


def class_holdout(rows: list[dict], keys: list[str], held: list[str]) -> list[tuple]:
    """For each class in `held`, its ln kf and what a fit to the other `classes` makes
    of it."""
    pool, results = classes(rows), []
    for name in held:
        test = [i for i, r in enumerate(rows) if r["sclass"] == name]
        inside = {rows[i]["protein"] for i in test}
        train = [i for i, r in enumerate(rows)
                 if r["sclass"] in pool and r["protein"] not in inside]
        results.append(predict(rows, keys, train, test))
    return results


def pooled(results: list[tuple]) -> tuple:
    """The classes' results as one: every tested ln kf, and every prediction."""
    return tuple(np.concatenate(side) for side in zip(*results))


def gain_interval(truth, before, after, draws: int = 10000) -> tuple[float, float]:
    """95% interval for the gain in R^2 of one set of predictions over another, from
    resampling the tested chains. The fits stay as they are, so the truth is wider."""
    picks = np.random.default_rng(0).integers(0, len(truth), (draws, len(truth)))
    saved = ((truth - before) ** 2 - (truth - after) ** 2)[picks].sum(axis=1)
    spread = truth[picks].var(axis=1) * len(truth)
    low, high = np.percentile(saved / spread, [2.5, 97.5])
    return float(low), float(high)


def complete(rows: list[dict]) -> list[dict]:
    """The chains with every quantity the models use, so all are scored on one set."""
    needed = sorted({k for _, keys in MODELS for k in keys} | {"ln_kf"})
    return [r for r in rows
            if all(math.isfinite(r.get(k, float("nan"))) for k in needed)]


def report_holdout(rows: list[dict], repeats: int, fraction: float, seed: int) -> None:
    usable = complete(rows)
    if len(usable) < 20:
        print("not enough chains with every quantity for a held-out test")
        return
    cut = int(round(len(usable) * fraction))
    print(f"\nHeld-out test, two-state only: {repeats} random splits of "
          f"{len(usable)} chains, each testing {cut} or just over")
    print(f"  {'model':<46} {'mean R2':>8} {'sd':>7} {'worst':>8}")
    for name, keys in MODELS:
        mean, spread, worst = holdout(usable, keys, repeats, fraction, seed)
        print(f"  {name:<46} {mean:>8.3f} {spread:>7.3f} {worst:>8.3f}")


def report_class_holdout(rows: list[dict], held: list[str]) -> None:
    usable = complete(rows)
    pool = classes(usable)
    held = held or pool
    if len(pool) < 2 or not set(held) <= set(pool):
        print(f"\ncannot hold out {', '.join(held) or 'a class'}: the classes with "
              f"enough chains are {', '.join(pool) or 'none'}")
        return
    sizes = Counter(r["sclass"] or "unlabelled" for r in usable)
    print(f"\nHeld-out class, two-state only: fitted on the rest of {', '.join(pool)}")
    print("  on neither side: " + (", ".join(
        f"{size} {name}" for name, size in sizes.items() if name not in pool) or "none"))
    print(f"  {'model':<46} " + " ".join(f"{f'{c} ({sizes[c]})':>9}" for c in held)
          + "    pooled   gain on long-range order, 95%")
    truth, baseline = pooled(class_holdout(usable, ["lro"], held))
    for name, keys in MODELS:
        results = class_holdout(usable, keys, held)
        together = pooled(results)
        low, high = gain_interval(truth, baseline, together[1])
        print(f"  {name:<46} "
              + " ".join(f"{r_squared(*result):>9.3f}" for result in results)
              + f" {r_squared(*together):>9.3f}"
              + (f"   {low:+.2f} to {high:+.2f}" if keys != ["lro"] else ""))


def report_two_terms(rows: list[dict]) -> None:
    """The coefficients of long-range order with the path price per registration."""
    price = np.array([r["walk_price_mean"] for r in rows])
    design = np.column_stack([np.ones(len(rows)), [r["lro"] for r in rows], price])
    fit = np.linalg.lstsq(design, np.array([r["ln_kf"] for r in rows]), rcond=None)[0]
    print(f"\nTwo terms, fitted to all {len(rows)}: ln kf = {fit[0]:.1f} {fit[1]:+.2f} "
          f"* long-range order {fit[2]:+.1f} * path price per registration")
    print(f"  the price per registration spans {price.min():.2f} to {price.max():.2f}, "
          f"sd {price.std():.3f}")


def report_locking(rows: list[dict], title: str) -> None:
    """Which relations lock (`PhaseLock.locks_iff`), from the walk's detunings."""
    print(f"\nLocking, {title} ({len(rows)} chains):")
    for coupling in (0.25, 0.5, 1.0, 2.0):
        locked = sum(r["detuning_max"] <= 2.0 * coupling for r in rows)
        print(f"  every relation locks in {locked} at coupling {coupling:g}")
    slips = [r["pdb"] for r in rows if r["slip_count"] > 0]
    print(f"  some relation slips at the walk's own coupling, 1, in {len(slips)}")
    implied = int(sum(r["unpaid"] for r in rows))
    loose = {r["pdb"]: int(r["unpaid"] - r["locked_unpaid"]) for r in rows
             if r["unpaid"] > r["locked_unpaid"]}
    print(f"  of {implied} contacts implied to tolerance {sum(loose.values())} do not "
          f"lock: {', '.join(f'{n} in {name}' for name, n in loose.items()) or 'none'}")


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--ranks", required=True, type=Path,
                        help="the table rulerank.py wrote")
    parser.add_argument("--table", required=True, type=Path,
                        help="the published table the rates come from")
    parser.add_argument("--holdout", type=int, default=0,
                        help="run this many random train/test splits as well")
    parser.add_argument("--test-fraction", type=float, default=1 / 3,
                        help="share of chains held out of each fit")
    parser.add_argument("--seed", type=int, default=20261218)
    parser.add_argument("--holdout-class", nargs="*", metavar="CLASS", default=None,
                        help="hold out a whole structural class and fit on the others: "
                             "name the classes to test, or none for each in turn")
    args = parser.parse_args()
    if np is None:
        print("this tool needs numpy and scipy; run it as\n"
              "  uv run --no-project --with numpy --with scipy python3 -I "
              "tools/folding/compare.py ...", file=sys.stderr)
        return 2
    rows = load(args.ranks, args.table)

    two_state = [r for r in rows if r["folding_type"].lower().startswith("two")]
    report(two_state, "Two-state folders")
    if args.holdout:
        report_holdout(two_state, args.holdout, args.test_fraction, args.seed)
    if args.holdout_class is not None:
        report_class_holdout(two_state, args.holdout_class)
    report_locking(two_state, "two-state only")
    report_locking(rows, "every chain with a measured rate")
    report(rows, "Every chain with a measured rate")

    # Does any of it survive once the published baselines have had their say?
    needed = ("co_table", "ln_kf", "log_depth", "aco", "log_aco", "length",
              "lro", "aco_own", "log_depth_all", "log_slow_half", "slow_half_frac",
              "price", "price_mean", "price_spread", "walk_price",
              "walk_price_mean", "walk_paid_frac", "log_walk_price",
              "wait_total", "wait_max", "wait_mean", "wait_gap",
              "align_at_peak", "align_max", "align_mean", "alignwait_total",
              "alignwait_max", "alignwait_mean", "log_detuning_mean")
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
                ("lro", ["alignwait_total"]),
                ("log_detuning_mean", ["lro"]),
                ("log_detuning_mean", ["lro", "walk_price_mean"])]:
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

        report_two_terms(usable)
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
