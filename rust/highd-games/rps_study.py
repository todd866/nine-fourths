"""Measure how much one rock-frequency coordinate reveals about zero-sum RPS."""

import argparse
import csv
import json
from pathlib import Path
import subprocess

import numpy as np


def payoff(tie):
    return np.array([[tie, -1, 1], [1, tie, -1], [-1, 1, tie]])


def study_requests(dt, samples):
    steps = round(1 / dt)
    if not np.isclose(dt * steps, 1, rtol=0, atol=1e-12):
        raise ValueError("dt must divide the unit sample interval")
    for k in range(1, 26):
        yield dict(tie=0.5, initial=[[0.5, 0.01 * k, 0.5 - 0.01 * k], [0.5, 0.25, 0.25]],
                   dt=dt, steps_per_sample=steps, samples=samples)


def traces(binary, requests):
    result = subprocess.run(
        [binary.resolve(), "rps"],
        input="\n".join(json.dumps(request) for request in requests),
        capture_output=True, text=True, check=True,
    )
    return [json.loads(line) for line in result.stdout.splitlines()]


def exploitability(policies, against):
    return (policies @ against.T).max(axis=-1)


def signal_summary(labels, policies, against, bins):
    """Cross-fit responses by whole initial condition, using frozen conditional means."""
    payoffs = policies @ against.T
    count = policies.shape[0]
    static = np.empty(labels.shape)
    conditional = np.empty(labels.shape)
    conditional_tv = np.empty(labels.shape)
    for parity in (0, 1):
        train = np.arange(count) % 2 == parity
        test = ~train
        training_payoffs = payoffs[train]
        observed_payoffs = payoffs[test]
        fallback = np.argmax(training_payoffs.mean(axis=(0, 1)))
        responses = np.full(bins, fallback)
        for band in range(bins):
            bucket = training_payoffs[labels[train] == band]
            if bucket.size:
                responses[band] = np.argmax(bucket.mean(axis=0))
        test_labels = labels[test]
        static[test] = observed_payoffs[..., fallback]
        conditional[test] = np.take_along_axis(
            observed_payoffs, responses[test_labels, None], axis=-1,
        )[..., 0]
        tv = np.zeros(test_labels.shape)
        for band in np.unique(test_labels):
            where = test_labels == band
            law = policies[test][where].mean(axis=0)
            tv[where] = 0.5 * np.abs(law - 1 / 3).sum()
        conditional_tv[test] = tv
    return {
        "gain": conditional.mean(),
        "gain_on_published_chaotic_k1_to_4": conditional[:4].mean(),
        "gain_over_static": (conditional - static).mean(),
        "held_out_conditional_tv_from_nash": conditional_tv.mean(),
    }


def rock_records(orbit):
    # At t=1,...,T the running average uses samples t=0,...,t-1.
    # Accumulate deviations so a constant Nash policy stays exactly at the threshold.
    deviation = orbit[:, :-1, 0] - 1 / 3
    return dict(
        rock=orbit[:, 1:, 0],
        cumulative_rock=1 / 3 + deviation.cumsum(axis=1) / np.arange(1, orbit.shape[1]),
    )


def write_record(path, records):
    with path.open("w", newline="") as handle:
        writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
        writer.writerow(("start", "time", "rock", "above_nash", "past_mean_rock", "past_mean_above_nash"))
        for k, (rock, cumulative) in enumerate(zip(records["rock"], records["cumulative_rock"]), 1):
            for t, (current, mean) in enumerate(zip(rock, cumulative), 1):
                writer.writerow((k, t, current, int(current > 1 / 3), mean, int(mean > 1 / 3)))


def summarize(orbit, against, records):
    policies = orbit[:, 1:]
    averages = policies.mean(axis=1)
    pooled = averages.mean(axis=0)
    slice_gains = exploitability(policies, against)
    result = {
        "terminal_time_average_mixture": pooled.tolist(),
        "mean_orbit_time_average_tv_from_nash": (0.5 * np.abs(averages - 1 / 3).sum(axis=-1)).mean(),
        "time_average_gain_pooled": float(exploitability(pooled, against)),
        "time_average_gain_by_orbit": {
            str(end): exploitability(policies[:, :end].mean(axis=1), against).mean()
            for end in sorted({max(1, policies.shape[1] // div) for div in (10, 2, 1)})
        },
        "single_slice_gain": slice_gains.mean(),
        "single_slice_gain_q05_q50_q95": np.quantile(slice_gains, [0.05, 0.5, 0.95]).tolist(),
        "single_slice_gain_on_published_chaotic_k1_to_4": slice_gains[:4].mean(),
        "single_slice_gain_orbit_hidden": exploitability(policies.mean(axis=0), against).mean(),
        "static_cross_fitted_gain": None,
    }
    static = signal_summary(np.zeros(policies.shape[:2], dtype=int), policies, against, 1)
    result["static_cross_fitted_gain"] = static["gain"]
    for name, record in records.items():
        above = record > 1 / 3
        width = 20
        bands = np.minimum((record * width).astype(int), width - 1)
        result[name] = {
            "mean": record.mean(),
            "q05_q50_q95": np.quantile(record, [0.05, 0.5, 0.95]).tolist(),
            "fraction_above_nash": above.mean(),
            "action_mixture_by_threshold": {
                str(bit): policies[above == bit].mean(axis=0).tolist() if np.any(above == bit) else None
                for bit in (False, True)
            },
            "histogram_equal_width_20": (np.bincount(bands.ravel(), minlength=width) / bands.size).tolist(),
            "fixed_bins": signal_summary(bands, policies, against, width),
            "threshold": signal_summary(above.astype(int), policies, against, 2),
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dt", type=float, default=0.05)
    parser.add_argument("--samples", type=int, default=4000)
    parser.add_argument("--record", type=Path, help="write the rock coordinate and its thresholds as TSV")
    args = parser.parse_args()
    if not 0 < args.dt <= 1 or args.samples < 1:
        parser.error("require 0 < dt <= 1 and at least one sample")
    requests = list(study_requests(args.dt, args.samples))
    results = traces(args.binary, requests)
    orbit = np.array([row["policies"] for row in results])[:, :, 0]
    records = rock_records(orbit)
    if args.record:
        write_record(args.record, records)
    tie = requests[0]["tie"]
    bob_above_nash = -payoff(tie).T + tie / 3
    print(json.dumps({
        "dt": args.dt,
        "samples": args.samples,
        "starts": len(requests),
        "max_invariant_drift": max(row["max_invariant_drift"] for row in results),
        **summarize(orbit, bob_above_nash, records),
    }, indent=2))


if __name__ == "__main__":
    main()
