#!/usr/bin/env python3
"""Check the fold's heat floor against the measured conformational entropy.

`Unification.CellBio.Folding.FoldHeat` says a fold's collapse price *is* an
entropy, and so is charged by the second law: a fold of total price `P` exports
at least `k_B T P`. That makes the right-hand side measurable, because the
entropy a chain loses on folding has been measured.

The price the walk accumulates depends on one scale, the resolution `delta` a
registration needs. A registration is charged only when its compliance exceeds
`delta^2`, so exactly

    price(delta) = sum over {c_i > delta^2} of (1/2) log(c_i / delta^2)

over the compliance sequence `c_i` the walk meets. That sequence does not depend
on `delta` -- every contact updates the Hessian whether or not it is charged for
-- so recording it once fixes the price at every resolution. Holding the charged
set fixed gives the affine law

    price / residue = A - (registrations / residue) * log delta

which is exact only while no compliance crosses `delta^2`, and so may not be used
to carry one resolution's price to a distant resolution. With `--compliances` this
script solves `price(delta) = target * residues` for each chain directly; without
it, it reports the affine estimate and says that is what it is.

The test is whether the resolution so fixed is the *same* for every chain. Nothing
here is fitted to a folding rate. What the comparison assumes beyond that: that
the floor is attained, since it sets the price equal to the measured entropy
rather than below it -- `FoldHeat` proves only the inequality -- and that the
merged blocks are equally likely, without which the price is an upper bound on the
entropy and the slack is absorbed into `delta`.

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

    python3 tools/folding/foldheat.py --ranks docs/data/folding_depth.csv \
        --compliances <the file rulerank.py --compliances wrote>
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


def price_at(compliances: list[float], delta: float) -> float:
    """The walk's exact price at resolution `delta`: only registrations whose
    compliance still exceeds `delta ** 2` are charged, and each pays half the log
    of the ratio."""
    floor = delta * delta
    return sum(0.5 * math.log(value / floor) for value in compliances
               if value > floor)


def solve_delta(compliances: list[float], target: float) -> float | None:
    """The resolution at which this chain's registrations account for exactly
    `target` nats. `price_at` falls monotonically in `delta`, so bisect. Returns
    None when even an arbitrarily fine resolution cannot reach the target."""
    low, high = 1e-4, 1e3
    if price_at(compliances, low) < target:
        return None
    if price_at(compliances, high) > target:
        return None
    for _ in range(200):
        middle = math.sqrt(low * high)
        if price_at(compliances, middle) > target:
            low = middle
        else:
            high = middle
    return math.sqrt(low * high)


def read_compliances(path: Path) -> dict[tuple[str, str], list[float]]:
    """The per-chain compliance sequences `rulerank.py --compliances` wrote."""
    sequences: dict[tuple[str, str], list[float]] = {}
    with path.open(encoding="utf-8") as handle:
        for line in handle:
            fields = line.rstrip("\n").split(",")
            if len(fields) < 4:
                continue
            pdb_id, chain = fields[0], fields[1]
            sequences[(pdb_id, chain)] = [float(value)
                                          for value in fields[3].split()]
    return sequences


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
    parser.add_argument("--compliances", type=Path, default=None,
                        help="the compliance sequences rulerank.py --compliances "
                             "wrote: with them the resolution is solved for "
                             "exactly instead of extrapolated")
    args = parser.parse_args()

    rt = GAS_CONSTANT_KCAL * TEMPERATURE
    total = BAXA_KCAL_PER_RESIDUE / rt
    backbone = (1.0 - BAXA_SIDE_CHAIN_SHARE) * total

    print(f"RT at {TEMPERATURE:.0f} K = {rt:.4f} kcal/mol, so Baxa et al. 2014's")
    print(f"  T dS_total   {BAXA_KCAL_PER_RESIDUE} kcal/mol per residue = {total:.2f} nats per residue")
    print(f"  backbone part, their 80%                      = {backbone:.2f} nats per residue")

    sequences = read_compliances(args.compliances) if args.compliances else {}
    per_residue: list[float] = []
    per_registration: list[float] = []
    implied: dict[str, list[float]] = {"backbone": [], "total": []}
    solved: dict[str, list[float]] = {"backbone": [], "total": []}
    unsolved = 0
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
            compliances = sequences.get(((row.get("pdb") or "").strip(),
                                         (row.get("chain") or "").strip()))
            for name, target in (("backbone", backbone), ("total", total)):
                # Holding the charged set fixed, price/residue is affine in
                # -log delta with slope paid/residue. Reported as an estimate.
                implied[name].append(
                    args.delta * math.exp((price / residues - target) / (paid / residues)))
                if compliances:
                    answer = solve_delta(compliances, target * residues)
                    if answer is None:
                        unsolved += 1
                    else:
                        solved[name].append(answer)

    if not per_residue:
        print("no usable rows")
        return 1

    print(f"\nMeasured here, over {len(per_residue)} chains, at delta = {args.delta} A:")
    print(f"  price per residue (nats)             {summarise(per_residue)}")
    print(f"  paid registrations per residue       {summarise(per_registration)}")
    print("\nThe resolution each chain's price implies, if its registrations are to")
    print("account for exactly the measured conformational entropy.")
    print("Affine estimate, which holds the charged set fixed and so is a LOWER")
    print("bound on the answer whenever it lands above the measured resolution:")
    print(f"  against the backbone part (A)        {summarise(implied['backbone'])}")
    print(f"  against the total (A)                {summarise(implied['total'])}")
    if solved["backbone"]:
        print("Solved exactly from the compliance sequences:")
        print(f"  against the backbone part (A)        {summarise(solved['backbone'])}")
        print(f"  against the total (A)                {summarise(solved['total'])}")
        if unsolved:
            print(f"  ({unsolved} chain-targets had no solution at any resolution)")
    else:
        print("No compliance sequences given, so the affine estimate is all there is;")
        print("pass --compliances for the exact solution.")
    print("\nThe test is the spread, not the centre: one resolution for every chain")
    print("is a claim, a different one per chain would be a fit. The centre is not")
    print("free either way -- the walk's compliances are computed at unit stiffness")
    print("and unit thermal energy in the angstrom units the contact gradients")
    print("carry, which is what puts the answer near an angstrom at all.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
