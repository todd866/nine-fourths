"""Reproduce the bounded phase, dimension, and initial-condition sweeps."""

import argparse
import itertools
import json
import math
from pathlib import Path
import random
import subprocess


DIMENSIONS = (2, 4, 8, 16, 24, 32, 50, 75, 100, 150, 200)
REGIMES = ("fixed_point", "limit_cycle", "chaos", "unresolved")
LADDER_SWEEPS = ("settled", "long-memory", "cycle")


def design(sweep):
    """Return the seed count, burn-in, window, and parameter cells."""
    if sweep == "bridge":
        return 12, 12000, 8192, itertools.product(
            (50,), (-1, -0.85, -0.7, -0.5, -0.3, 0, 0.5, 1),
            (0.0005, 0.002, 0.0045, 0.006, 0.01, 0.015, 0.03), (0.07,), ("unit",),
        )
    if sweep == "grid":
        return 3, 2500, 1500, itertools.product(
            (2, 10, 50, 100, 200), (-1, -0.7, -0.3, 0, 0.5, 1),
            (0.0005, 0.005, 0.02), (0.035, 0.07, 0.14), ("unit",),
        )
    if sweep == "dimension":
        return 24, 12000, 8192, itertools.product(
            DIMENSIONS, (-0.7,), (0.002,), (0.07,), ("unit", "matched"),
        )
    if sweep == "long":
        fig2 = ((-0.5, 0.0048), (-0.5, 0.0045), (-0.4, 0.0035), (-0.7, 0.0005))
        checks = (*fig2, (-1, 0.0005), (1, 0.0005))
        return 8, 60000, 32768, (
            (50, gamma, alpha, 0.07, "unit") for gamma, alpha in checks
        )
    if sweep == "starts":
        return 6, 12000, 8192, itertools.product(
            (50,), (-0.7, 0.5, 1), (0.006, 0.03), (0.07,), ("unit",),
        )
    if sweep in LADDER_SWEEPS:
        dimensions = (2, 8, 16, 50, 100, 200)
        if sweep == "cycle":
            return 12, 2000, 8192, ((n, -1, 1, 12, "unit") for n in dimensions)
        alpha = 0.03 if sweep == "settled" else 0.002
        return 16, 12000, 8192, (
            (n, -0.7, alpha, 0.07, "unit" if n <= 50 else "matched") for n in dimensions
        )
    raise ValueError(f"unknown sweep {sweep}")


def requests(args):
    seeds, burn, samples, cells = design(args.sweep)
    seeds = range(args.seed_start, args.seed_start + (seeds if args.seeds is None else args.seeds))
    samples = samples if args.samples is None else args.samples
    if args.all_n:
        parameters = dict.fromkeys(cell[1:] for cell in cells)
        cells = ((n, *point) for n, point in itertools.product(range(2, 201), parameters))
    for n, gamma, alpha, beta, scaling in cells:
        if args.dimensions is not None and n not in args.dimensions:
            continue
        if args.scaling is not None and scaling != args.scaling:
            continue
        for seed in seeds:
            starts = range(1000, 1006) if args.sweep == "starts" else (seed,)
            for initial_seed in starts:
                yield scaling, {
                    "n": n,
                    "gamma": gamma,
                    "alpha": alpha,
                    "beta": beta,
                    "payoff_sd": math.sqrt(n / 50) if scaling == "matched" else 1.0,
                    "seed": seed,
                    "initial_seed": initial_seed,
                    "burn": burn if args.burn is None else args.burn,
                    "samples": samples,
                    "max_period": min(8192 if args.sweep == "long" else 2048, samples // 3),
                    "history": args.history,
                    "ladder": args.ladder or args.sweep in LADDER_SWEEPS,
                }


def sweep(args):
    with subprocess.Popen(
        [args.binary.resolve(), "run"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
    ) as process:
        for scaling, request in requests(args):
            process.stdin.write(json.dumps(request) + "\n")
            process.stdin.flush()
            line = process.stdout.readline()
            if not line:
                raise RuntimeError(f"simulator stopped on {request}")
            row = json.loads(line)
            row["scaling"] = scaling
            row["sweep"] = args.sweep
            print(json.dumps(row, separators=(",", ":")), flush=True)
        process.stdin.close()
        if process.wait() != 0:
            raise RuntimeError("simulator rejected the sweep")


def group(records, key):
    groups = {}
    for row in records:
        groups.setdefault(key(row), []).append(row)
    return sorted(groups.items())


def cell(row):
    return row["n"], row["gamma"], row["alpha"], row["beta"], row["scaling"]


def wilson(hits, total):
    """Pointwise two-sided 95% score interval for a binomial probability."""
    z = 1.959963984540054
    rate = hits / total
    denominator = 1 + z**2 / total
    center = (rate + z**2 / (2 * total)) / denominator
    radius = z * math.sqrt(rate * (1 - rate) / total + z**2 / (4 * total**2)) / denominator
    return max(0, center - radius), min(1, center + radius)


def regimes(records):
    counts = dict.fromkeys(REGIMES, 0)
    for row in records:
        counts[row["observation"]["regime"]] += 1
    return counts


def prediction_stats(rows):
    def mean(field):
        return sum(
            (scores[0][field] + scores[1][field]) / 2
            for scores in (row["observation"]["prediction"] for row in rows)
        ) / len(rows)

    return [f"{mean(field):.6f}" for field in (
        "accuracy", "base_rate", "gain", "context_coverage", "policy_oracle",
    )]


def print_table(header, rows):
    print("\t".join(header))
    for row in rows:
        print("\t".join(map(str, row)))


def ladder_rows(records):
    for key, runs in group(records, lambda row: (row["sweep"], *cell(row), row["observation"]["regime"])):
        rng = random.Random(20261207)
        size = len(runs)
        draws = [rng.choices(range(size), k=size) for _ in range(4000)] if size > 1 else []
        ladders = [run["ladder"] for run in runs]

        def levels(player):
            yield "r0", player["base"], None
            for name, rung in (("own", "r1"), ("joint", "r2")):
                for k, (score, coverage) in enumerate(zip(player[name], player[name + "_coverage"]), 1):
                    yield f"{rung}_k{k}", score, coverage
            for projection in player["projected"]:
                for kind in ("top", "random"):
                    yield f"r3_{kind}_m{projection['m']}", projection[kind], None
            yield "r4", player["oracle"], None

        def paired(values):
            return [(a + b) / 2 for a, b in zip(values[::2], values[1::2])]

        def interval(gains):
            if not draws:
                return None, None
            sampling = sorted(sum(gains[i] for i in draw) / size for draw in draws)
            tail = len(draws) // 40
            return sampling[tail], sampling[-tail - 1]

        tv = sum(player["marginal_tv"] for pair in ladders for player in pair) / (2 * size)
        fields = ("expected_accuracy", "expected_gain", "accuracy", "gain")
        for scores in zip(*(levels(player) for pair in ladders for player in pair), strict=True):
            label = scores[0][0]
            by_field = [paired([score[field] for _, score, _ in scores]) for field in fields]
            coverage = [value for _, _, value in scores if value is not None]
            mean_coverage = sum(coverage) / len(coverage) if coverage else None
            estimates = [sum(values) / size for values in by_field]
            values = (*estimates, *interval(by_field[1]), *interval(by_field[3]), mean_coverage, tv)
            yield (*key, size, label, *("NA" if x is None else f"{x:.6f}" for x in values))


def summarize(args):
    with args.results.open() as handle:
        records = [json.loads(line) for line in handle if line.strip()]
    if args.table == "cells":
        def row(key, runs):
            counts = regimes(runs)
            size = len(runs)
            interval = wilson(counts["fixed_point"], size)
            return (*key, size, *counts.values(), *(f"{x:.6f}" for x in interval))

        print_table(
            ("n", "gamma", "alpha", "beta", "scaling", "runs", *REGIMES, "fixed_lo", "fixed_hi"),
            (row(key, runs) for key, runs in group(records, cell)),
        )
    elif args.table == "prediction":
        def prediction_group(row):
            observed = row["observation"]
            regime = observed["regime"]
            if args.split_oscillations and observed["oscillation_period"] is not None:
                regime = "regular_oscillation"
            return row["n"], row["scaling"], regime

        print_table(
            ("n", "scaling", "regime", "runs", "accuracy", "base_rate", "gain", "coverage", "oracle"),
            ((*key, len(runs), *prediction_stats(runs))
             for key, runs in group(records, prediction_group)),
        )
    elif args.table == "ladder":
        print_table(
            ("sweep", "n", "gamma", "alpha", "beta", "scaling", "regime", "runs", "rung",
             "expected_accuracy", "expected_gain", "accuracy", "gain", "expected_gain_lo",
             "expected_gain_hi", "gain_lo", "gain_hi",
             "coverage", "marginal_tv"),
            ladder_rows(records),
        )
    else:
        def count_distinct(runs):
            representatives = []
            for row in runs:
                observation = row["observation"]
                if observation["regime"] == "fixed_point":
                    p = observation["final_probabilities"]
                    if all(max(abs(a - b) for a, b in zip(p, q)) > 1e-5 for q in representatives):
                        representatives.append(p)
            return len(representatives)

        print_table(
            ("n", "gamma", "alpha", "beta", "scaling", "seed", "starts", *REGIMES, "fixed_endpoints"),
            ((*key, len(runs), *regimes(runs).values(), count_distinct(runs))
             for key, runs in group(records, lambda row: (*cell(row), row["seed"]))),
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run", help="emit one JSON record per trajectory")
    run.add_argument("binary", type=Path)
    run.add_argument("sweep", choices=("bridge", "grid", "dimension", "long", "starts", *LADDER_SWEEPS))
    run.add_argument("--seeds", type=int)
    run.add_argument("--seed-start", type=int, default=0)
    run.add_argument("--burn", type=int)
    run.add_argument("--samples", type=int)
    dimensions = run.add_mutually_exclusive_group()
    dimensions.add_argument("--dimensions", type=int, nargs="+", help="filter the preset sizes")
    dimensions.add_argument("--all-n", action="store_true", help="use every integer N from 2 to 200")
    run.add_argument("--scaling", choices=("unit", "matched"))
    run.add_argument("--history", type=int, default=2)
    run.add_argument("--ladder", action="store_true", help="score the resolution ladder in legacy sweeps")
    summary = sub.add_parser("summarize", help="tabulate an existing JSON Lines sweep")
    summary.add_argument("results", type=Path)
    summary.add_argument("table", choices=("cells", "prediction", "starts", "ladder"))
    summary.add_argument("--split-oscillations", action="store_true",
                         help="show regular oscillations separately in the prediction table")
    args = parser.parse_args()
    if args.command == "run":
        if args.seeds is not None and args.seeds < 1:
            parser.error("--seeds must be positive")
        if args.seed_start < 0:
            parser.error("--seed-start must be nonnegative")
        sweep(args)
    else:
        summarize(args)


if __name__ == "__main__":
    main()
