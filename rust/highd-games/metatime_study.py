"""Run and summarize the reversible high-dimensional metatime self-knowledge sweeps."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import itertools
import json
import os
from pathlib import Path
import random
import subprocess


ACTIONS = (3, 8, 32)
RATIOS = (1, 2, 4, 8, 16, 32, 64, 128)
MAIN_SCHEDULES = (
    ("lock_short", {"kind": "lockstep", "dt": 0.15}),
    ("lock_long", {"kind": "lockstep", "dt": 1.50}),
    ("wide_med", {"kind": "log_normal", "median": 0.15, "sigma": 1.0, "max_dt": 50.0}),
    ("wide_heavy", {"kind": "log_normal", "median": 1.50, "sigma": 1.5, "max_dt": 50.0}),
    ("threshold", {"kind": "threshold", "threshold": 1.0, "min_dt": 0.1, "max_dt": 40.0}),
)


def base_request(n, ratio, schedule, seed, integrator_dt=0.1, readout_lr=0.002, nonlinearity=0.0):
    return {
        "n": n,
        "d": n * ratio,
        "gamma": -0.7,
        "payoff_sd": 1.0,
        "alpha": 0.02,
        "beta": 0.07,
        "internal_gain": 2.0,
        "readout_lr": readout_lr,
        "nonlinearity": nonlinearity,
        "integrator_dt": integrator_dt,
        "schedule": schedule,
        "seed": seed,
        "burn": 256,
        "samples": 2048,
    }


def build_jobs(sweep, seeds):
    jobs = []
    if sweep == "main":
        for n, ratio, (label, sched), seed in itertools.product(
            ACTIONS, RATIOS, MAIN_SCHEDULES, seeds
        ):
            jobs.append((
                {"sweep": sweep, "label": label, "ratio": ratio},
                base_request(n, ratio, sched, seed),
            ))
    elif sweep == "spread":
        for ratio in (1, 16, 128):
            for median, tag in ((0.15, "m015"), (1.50, "m150")):
                for sigma in (0.0, 0.5, 1.0, 1.5, 2.0, 2.5):
                    label = f"{tag}_s{sigma:.1f}"
                    sched = {"kind": "log_normal", "median": median, "sigma": sigma, "max_dt": 50.0}
                    for seed in seeds:
                        jobs.append((
                            {"sweep": sweep, "label": label, "ratio": ratio,
                             "median": median, "sigma": sigma},
                            base_request(8, ratio, sched, seed),
                        ))
    elif sweep == "dtcheck":
        check_scheds = (
            ("lock_short", {"kind": "lockstep", "dt": 0.15}),
            ("wide_heavy", {"kind": "log_normal", "median": 1.50, "sigma": 1.5, "max_dt": 50.0}),
            ("threshold", {"kind": "threshold", "threshold": 1.0, "min_dt": 0.1, "max_dt": 40.0}),
        )
        for ratio in (1, 16, 128):
            for label, sched in check_scheds:
                for dt in (0.10, 0.05, 0.025):
                    for seed in seeds:
                        jobs.append((
                            {"sweep": sweep, "label": label, "ratio": ratio, "dt": dt},
                            base_request(8, ratio, sched, seed, integrator_dt=dt),
                        ))
    elif sweep == "sensitivity":
        variants = (
            ("linear_adapt", 0.0, 0.002),
            ("linear_fixed_w", 0.0, 0.0),
            ("nonlinear_k05", 0.5, 0.002),
        )
        check_scheds = (
            ("lock_short", {"kind": "lockstep", "dt": 0.15}),
            ("wide_heavy", {"kind": "log_normal", "median": 1.50, "sigma": 1.5, "max_dt": 50.0}),
            ("threshold", {"kind": "threshold", "threshold": 1.0, "min_dt": 0.1, "max_dt": 40.0}),
        )
        for ratio in (1, 128):
            for variant, kappa, lr in variants:
                for label, sched in check_scheds:
                    for seed in seeds:
                        jobs.append((
                            {"sweep": sweep, "label": f"{variant}:{label}", "ratio": ratio,
                             "variant": variant, "schedule_name": label},
                            base_request(8, ratio, sched, seed, readout_lr=lr, nonlinearity=kappa),
                        ))
    else:
        raise ValueError(f"unknown sweep {sweep}")
    return jobs


def run_one(item):
    binary, meta, request = item
    out = subprocess.run(
        [str(binary), "metatime"],
        input=json.dumps(request) + "\n",
        text=True, capture_output=True, check=True,
    )
    obs = json.loads(out.stdout)
    return {**meta, "request": request, "players": obs["players"]}


def run_sweep(args):
    default_seeds = 12 if args.sweep in ("main", "spread") else 8
    count = default_seeds if args.seeds is None else args.seeds
    seeds = range(args.seed_start, args.seed_start + count)
    jobs = build_jobs(args.sweep, seeds)
    binary = args.binary.resolve()
    workers = args.workers or max(1, (os.cpu_count() or 4) - 1)
    # Sort heaviest D first for process load balance, then restore deterministic order at output.
    indexed = list(enumerate(jobs))
    ordered = sorted(indexed, key=lambda pair: -pair[1][1]["d"])
    results = [None] * len(jobs)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futures = [
            (idx, pool.submit(run_one, (binary, meta, req)))
            for idx, (meta, req) in ordered
        ]
        for idx, fut in futures:
            results[idx] = fut.result()
    for row in results:
        print(json.dumps(row, separators=(",", ":")), flush=True)


def pair_mean(row, fn):
    p0, p1 = row["players"]
    return 0.5 * (fn(p0) + fn(p1))


def pair_max(row, fn):
    p0, p1 = row["players"]
    return max(fn(p0), fn(p1))


def extract_metrics(row):
    n = row["request"]["n"]
    d = row["request"]["d"]
    r0 = pair_mean(row, lambda p: p["ladder"]["base"]["expected_accuracy"])
    r1 = pair_mean(row, lambda p: max(s["expected_gain"] for s in p["ladder"]["own"]))
    r2 = pair_mean(row, lambda p: max(s["expected_gain"] for s in p["ladder"]["joint"]))
    r4 = pair_mean(row, lambda p: p["ladder"]["oracle"]["expected_gain"])
    r3_mn = pair_mean(
        row,
        lambda p: next(x["score"]["expected_gain"] for x in p["internal_projected"] if x["m"] == n),
    )
    m_half = max(1, d // 2)
    # Largest internal width strictly below D (or D when D==N).
    r3_half = pair_mean(
        row,
        lambda p: min(p["internal_projected"], key=lambda x: abs(x["m"] - m_half))["score"]["expected_gain"],
    )
    return {
        "delta_s_mean": pair_mean(row, lambda p: p["delta_s_mean"]),
        "delta_s_med": pair_mean(row, lambda p: p["delta_s_quantiles"][1]),
        "delta_s_q95": pair_mean(row, lambda p: p["delta_s_quantiles"][2]),
        "cap_frac": pair_mean(row, lambda p: p["threshold_cap_fraction"]),
        "deff_whole": pair_mean(row, lambda p: p["whole"]["whole_effective_dim"]),
        "deff_cut": pair_mean(row, lambda p: p["whole"]["cut_effective_dim"]),
        "deff_ratio": pair_mean(row, lambda p: p["whole"]["effective_dim_ratio"]),
        "deff_readout": pair_mean(row, lambda p: p["whole"]["readout_effective_dim"]),
        "h_marg": 1.0 - pair_mean(row, lambda p: p["whole"]["marginal_tv"]),
        "h_whole_marg": 1.0 - pair_mean(row, lambda p: p["whole"]["whole_marginal_tv"]),
        "h_pc_act": 1.0 - pair_mean(row, lambda p: p["whole"]["pc_action_tv"]),
        "h_pc_whole": 1.0 - pair_mean(row, lambda p: p["whole"]["pc_whole_tv"]),
        "h_pc_test": 1.0 - pair_mean(row, lambda p: p["whole"]["pc_test_tv"]),
        "spec_flat_whole": pair_mean(row, lambda p: p["whole"]["whole_spectral_flatness"]),
        "spec_flat_reg": pair_mean(row, lambda p: p["whole"]["reg_spectral_flatness"]),
        "spec_corr_reg": pair_mean(row, lambda p: p["whole"]["reg_spectral_corr"]),
        "lag1": pair_mean(row, lambda p: p["whole"]["lag1_readout_autocorr"]),
        "r0": r0,
        "r1_gain": r1,
        "r2_gain": r2,
        "r3_mN_gain": r3_mn,
        "r3_half_gain": r3_half,
        "r4_gain": r4,
        "l_capture": r1 / r4 if r4 > 1e-9 else 0.0,
        "r3_mN_capture": r3_mn / r4 if r4 > 1e-9 else 0.0,
        "max_norm_drift": pair_max(row, lambda p: p["max_norm_drift"]),
        "max_energy_drift": pair_max(row, lambda p: p["max_energy_drift"]),
    }


def bootstrap_ci(values, draws):
    size = len(values)
    mean = sum(values) / size
    if not draws:
        return mean, None, None
    samples = sorted(sum(values[i] for i in draw) / size for draw in draws)
    tail = len(draws) // 40
    return mean, samples[tail], samples[-tail - 1]


def summarize(args):
    with args.results.open() as handle:
        records = [json.loads(line) for line in handle if line.strip()]

    def key_fn(row):
        req = row["request"]
        if args.table == "dtcheck":
            return (req["n"], row["ratio"], req["d"], row["label"], req["integrator_dt"])
        return (req["n"], row["ratio"], req["d"], row["label"])

    groups = {}
    for row in records:
        groups.setdefault(key_fn(row), []).append(row)

    key_cols = ("n", "ratio", "d", "label", "dt") if args.table == "dtcheck" else ("n", "ratio", "d", "label")
    ci_fields = (
        "h_marg", "h_whole_marg", "h_pc_act", "h_pc_whole", "deff_whole", "deff_cut",
        "r0", "r1_gain", "r2_gain", "r3_mN_gain", "r4_gain", "l_capture", "r3_mN_capture",
        "lag1", "spec_flat_reg", "spec_corr_reg",
    )
    plain_fields = ("delta_s_mean", "delta_s_med", "delta_s_q95", "cap_frac", "deff_readout", "spec_flat_whole")
    max_fields = ("max_norm_drift", "max_energy_drift")

    header = [*key_cols, "runs"]
    for f in plain_fields:
        header.append(f)
    for f in ci_fields:
        header.extend((f, f"{f}_lo", f"{f}_hi"))
    for f in max_fields:
        header.append(f)
    print("\t".join(header))

    for key in sorted(groups):
        runs = groups[key]
        metrics = [extract_metrics(row) for row in runs]
        size = len(runs)
        rng = random.Random(20261207)
        draws = [rng.choices(range(size), k=size) for _ in range(4000)] if size > 1 else []
        out = [*key, size]
        for f in plain_fields:
            out.append(f"{sum(m[f] for m in metrics) / size:.6f}")
        for f in ci_fields:
            mean, lo, hi = bootstrap_ci([m[f] for m in metrics], draws)
            out.append(f"{mean:.6f}")
            out.append("NA" if lo is None else f"{lo:.6f}")
            out.append("NA" if hi is None else f"{hi:.6f}")
        for f in max_fields:
            out.append(f"{max(m[f] for m in metrics):.3e}")
        print("\t".join(map(str, out)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run", help="run a metatime sweep and emit JSON Lines")
    run.add_argument("binary", type=Path)
    run.add_argument("sweep", choices=("main", "spread", "dtcheck", "sensitivity"))
    run.add_argument("--seeds", type=int)
    run.add_argument("--seed-start", type=int, default=0)
    run.add_argument("--workers", type=int)
    summary = sub.add_parser("summarize", help="summarize a JSON Lines sweep with 95%% bootstrap CIs")
    summary.add_argument("results", type=Path)
    summary.add_argument("table", choices=("main", "spread", "dtcheck", "sensitivity"))
    args = parser.parse_args()
    if args.command == "run":
        run_sweep(args)
    else:
        summarize(args)


if __name__ == "__main__":
    main()
