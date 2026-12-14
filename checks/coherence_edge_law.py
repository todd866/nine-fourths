"""Discrete coherence profiles versus the continuum Mellin limit (Python 3 + mpmath).

Modes j = 1 .. N carry weight phi(j/N). The normalized coherence is
Z_N(t) = (sum_j phi(j/N) (j/N)^(-i t)) / (sum_j phi(j/N)).
The hard-edge indicator on (0,1] has |Z(t)| = 1/sqrt(1 + t^2) in the continuum limit.

Run: python3 checks/coherence_edge_law.py
"""

from mpmath import mp, exp, zeta, fabs, sqrt, pi, log


def coherence(phi, n, t):
    weights = [phi(j / n) for j in range(1, n + 1)]
    total = sum(weights)
    if total == 0:
        raise ValueError("profile has zero mass on 1..N")
    phase_sum = sum(
        w * mp.exp(-1j * t * mp.log(j / n)) for j, w in zip(range(1, n + 1), weights)
    )
    return phase_sum / total


def hard_edge(_x):
    return 1.0


def exp_profile(x):
    return exp(-x) if x > 0 else 0.0


def compact_bump(x):
    return mp.exp(-1 / (x * (1 - x))) if 0 < x < 1 else 0.0


def linear_ramp(x):
    return x if 0 <= x <= 1 else 0.0


def main():
    mp.dps = 40
    n = 400
    ts = [1, 2, 4, 8, 16, 32]
    profiles = [
        ("hard edge", hard_edge),
        ("exp(-x)", exp_profile),
        ("compact bump", compact_bump),
        ("linear ramp", linear_ramp),
    ]
    header = f"{'profile':<14}" + "".join(f"{t:>10}" for t in ts)
    print(header)
    print("-" * len(header))
    for name, prof in profiles:
        row = f"{name:<14}"
        for t in ts:
            z = coherence(prof, n, t)
            row += f"{float(fabs(z)):10.4f}"
        print(row)
    print()
    print("continuum hard-edge reference 1/sqrt(1+t^2):")
    print(" ".join(f"{float(1/sqrt(1 + t*t)):10.4f}" for t in ts))
    print()
    print("zeta floor |zeta(i t)| / N (large-t guide for smooth profiles):")
    print(" ".join(f"{float(fabs(zeta(1j * t)) / n):10.4f}" for t in ts))


if __name__ == "__main__":
    main()