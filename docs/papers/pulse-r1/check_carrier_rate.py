"""Exact schedule and obstruction checks for Section 24. Python 3.11+, standard library."""
from fractions import Fraction as Q
from itertools import product
from math import ceil


def schedule(d, rate):
    rows = d**3
    horizon = max(Q(1), rows / rate)
    k = ceil(d**2 / horizon)
    scale = d**2 / (k * horizon)
    locations = (scale / d**2, scale / d, scale)
    gap = horizon / rows
    assert k >= 1 and max(locations) <= 1 and gap * rate >= 1
    # Integer Fourier columns give exact orthogonality by the roots of unity sum.
    steps = [k * gap * x * rows for x in locations]
    assert steps == [1, d, d**2]
    budget = max(Q(d**4), d**7 / rate, d**9 / rate**3)
    assert k**2 * (horizon + horizon**3 / 3) <= 16 * budget / 3
    last = (rows - 1) * gap
    used = k**2 * (last + last**3 / 3)
    assert d**4 <= 36 * used
    assert d**7 <= 216 * used * rate
    assert d**9 <= 24 * used * rate**3
    return k, gap, locations


def frequencies(d, k, gap, positions):
    step = [k * gap * x * d**3 for x in positions]
    return [sum(r * x for r, x in zip(digits, step)) % d**3
            for digits in product(range(d), repeat=3)]


def split_checks():
    """For linear targets N=B, check all integer widths through the viscous cap."""
    splits = trials = 0
    for power in range(12, 39):
        N = 2**power + 17  # Force padding for many splits.
        for rate in map(Q, (1, 7, 2**(power//2), 2**power)):
            d = 2
            permitted = []
            while d**4 <= 36*N:
                if d**7 <= 216*N*rate and d**9 <= 24*N*rate**3:
                    b = ceil(Q(N, d))
                    assert (b-1)*d < N <= b*d
                    addresses = b**3
                    assert N**9 <= 36**3 * addresses**4
                    assert N**8 <= 24 * rate**3 * addresses**3
                    permitted.append(addresses)
                    trials += 1
                d += 1
            # Compute floor(D/2) using integer comparisons, avoiding roots.
            d = 0
            while True:
                u = 2*(d+1)
                if max(u**4, u**7/rate, u**9/rate**3) > N:
                    break
                d += 1
            if d < 2:
                continue
            k, gap, _ = schedule(d, rate)
            U = gap * d**3
            assert k**2 * (U + U**3/3) <= N
            assert ceil(Q(N, d))**3 in permitted
            splits += 1
    print(f"{trials} splits passing necessary bounds, {splits} padded constructions")


def main():
    split_checks()
    count = full = 0
    for d in range(2, 65):
        # Both sides of both transitions, fractional caps and very slow readers.
        for rate in (Q(1, 3), Q(1), d-Q(1, 7), Q(d), d+Q(1, 7), Q(d**2),
                     d**3-Q(1, 7), Q(d**3), d**3+Q(1, 7), Q(2*d**3)):
            k, gap, x = schedule(d, rate)
            count += 1
            if d <= 12:
                assert sorted(frequencies(d, k, gap, x)) == list(range(d**3))
                full += 1
        assert k == d**2 and gap == Q(1, d**3)
        shifted = x[0] + Q(1, d**2 * (d-1)), x[1], x[2]
        assert (d-1) * shifted[0] == shifted[1]
        if d <= 12:
            assert len(set(frequencies(d, k, gap, shifted))) < d**3
    print(f"{count} schedules, {full} full tables, 63 probe collisions, 11 rank-loss controls")


if __name__ == "__main__":
    main()
