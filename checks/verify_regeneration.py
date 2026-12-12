#!/usr/bin/env python3
"""Verify the examples in docs/REGENERATION.md and bound a partial origin table.

No arguments runs the checks. With --table F S U V, F and S count known
failures and resets in the route of interest. U and V count failures and
resets of unknown origin. Known other routes are excluded. If exactly M
of the unknown origins belong to the route, add --extra M.
"""

import argparse
from fractions import Fraction as F
from itertools import product
from math import comb

GRID = 100_000


def counts(n, percent):
    """Nearest whole percent. Include both possibilities at a tie."""
    return [k for k in range(n + 1) if abs(100 * k - n * percent) * 2 <= n]


def lower(n, k, parts=3):
    """Outward grid rounding of a one-sided 0.05/parts binomial lower limit."""
    if not 0 <= k <= n or n == 0:
        raise ValueError("expected a nonempty binomial sample")
    if k == 0:
        return F(0)

    def tail_small(a):
        total = sum(
            comb(n, j) * a**j * (GRID - a)**(n - j) for j in range(k, n + 1)
        )
        return 20 * parts * total <= GRID**n

    lo, hi = 0, GRID
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if tail_small(mid):
            lo = mid
        else:
            hi = mid
    assert tail_small(lo) and not tail_small(lo + 1)
    return F(lo, GRID)


def extremes(f, s, u, v, extra=None):
    """Count pairs attaining min and max risk, restricted to nonempty routes."""
    if min(f, s, u, v) < 0:
        raise ValueError("counts must be nonnegative")
    if extra is not None:
        if not 0 <= extra <= u + v:
            raise ValueError("extra is outside the unlinked count")
        if f + s + extra == 0:
            return None
        low, high = max(0, extra - v), min(extra, u)
        return (f + low, s + extra - low), (f + high, s + extra - high)
    if f + s + u + v == 0:
        return None
    # Without a known route member, one endpoint may be empty. In that
    # case all nonempty completions have the same failure fraction.
    low = (f, s + v) if f + s + v else (1, 0)
    high = (f + u, s) if f + s + u else (0, 1)
    return low, high


def rate(pair):
    return F(pair[0], sum(pair))


def check_tables():
    for f, s, u, v in product(range(5), repeat=4):
        for extra in [None, *range(u + v + 1)]:
            rates = [
                rate((f + i, s + j))
                for i in range(u + 1)
                for j in range(v + 1)
                if (extra is None or i + j == extra) and f + s + i + j
            ]
            ends = extremes(f, s, u, v, extra)
            if not rates:
                assert ends is None
                continue
            assert list(map(rate, ends)) == [min(rates), max(rates)]
            if extra is None:
                fits = 22 * f <= s + v and f + s + v > 0
            else:
                fits = 23 * (f + max(0, extra - v)) <= f + s + extra
            assert fits == any(r <= F(1, 23) for r in rates)


def check_margins():
    p, b, d = F(23, 100), F(1, 100), F(66, 100)
    assert d - b / p == F(709, 1150)
    assert p * d - b == F(709, 5000)
    assert (1 - d) / (1 - b / p) == F(391, 1100)
    assert (p * d - b) / (d - b) == F(709, 3250)
    assert counts(155, 23) == [35, 36]
    assert counts(102, 34) == [35]
    assert counts(100, 1) == [1]
    # The first three limits refer to p, b and the separate D reference.
    pl, bu, dl = lower(155, 35), 1 - lower(100, 99), lower(102, 67)
    assert (pl, bu, dl) == (F(15788, GRID), F(5897, GRID), F(54795, GRID))
    assert dl - bu / pl >= F(1744, 10000)
    print(f"Reference gap at printed rates {float(d - b / p):.2%}")
    print(f"Reference gap under the binomial assumptions >= {float(dl - bu / pl):.4%}")

    # Separate three-limit calculation for p, b and q. These are hypothetical
    # route counts. We do not substitute the pooled reference as q.
    lows = [lower(f + 35, f) for f in range(68)]
    assert all(x <= y for x, y in zip(lows, lows[1:]))
    assert lows[35] == F(36849, GRID) and lows[36] == F(37613, GRID)
    assert min(f for f in range(68) if pl * lows[f] > bu) == 36
    assert min(f for f in range(68) if p * F(f, f + 35) > b) == 2
    print("Illustrative thresholds with 35 possible resets: 2 nominal, 36 binomial.")
    # When only the number of route members is known, give them all
    # available resets. No outcomes have to be linked to individuals.
    minimums = {n: extremes(0, 0, 67, 35, n)[0] for n in range(1, 103)}
    assert all((p * rate(pair) <= b) == (n <= 36) for n, pair in minimums.items())
    assert p * rate(minimums[37]) - b == F(9, 3700)
    assert all((pl * lower(n, pair[0]) > bu) == (n >= 71) for n, pair in minimums.items())
    print("With origins counted but outcomes unlinked: 37 nominal, 71 binomial.")


def step(i, j):
    if j == 0 and i < 1518:
        return i % 100, i // 100
    if i < 100 and i + 100 * j < 1518:
        return i + 100 * j, 0
    return i, j


def check_model():
    for i, j in product(range(10000), range(16)):
        u, v = step(i, j)
        assert 0 <= u < 10000 and 0 <= v < 16
        assert step(u, v) == (i, j)
    hits = [step(i, 0) for i in range(2300) if step(i, 0)[0] < 100]
    assert len(hits) == 1518
    assert F(len(hits), 2300) == F(66, 100)
    assert len({j for _, j in hits}) == 16
    def phases(i, sign):
        return sign, sign if i < 100 else -sign

    def echo(i, j, bit, sign):
        a, b = step(i, j)
        x, y = phases(a, sign)
        return (*step(a, b), bit ^ (x * y == 1))

    for i, j, bit, sign in product(range(10000), range(16), (False, True), (-1, 1)):
        a, b, out = echo(i, j, bit, sign)
        assert (a, b) == (i, j)
        assert echo(a, b, out, sign) == (i, j, bit)
        if j == 0 and i < 2300 and not bit:
            assert out == (i < 1518)

    moved = []
    for i in range(10000):
        after = step(i, 0)[0]
        for k in (i, after):
            pairs = [phases(k, r) for r in (-1, 1)]
            assert all(sorted(edge) == [-1, 1] for edge in zip(*pairs))
            assert all((x * y == 1) == (k < 100) for x, y in pairs)
        if phases(i, 1) != phases(after, 1):
            moved.append(i)
    assert moved == list(range(100, 1518))
    assert F(len(moved), 10000) == F(709, 5000)
    # A bit plus a shared random integer evades the two fixed modes premise.
    for a, b in [(0, 0), (23, 1), (100, 66)]:
        bits = [u < a for u in range(100)]
        assert sum(bits) == a
        assert sum(bit and (u < 1 or 23 <= u < 88) for u, bit in enumerate(bits)) == b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=int, nargs=4, metavar=("F", "S", "U", "V"))
    parser.add_argument("--extra", type=int)
    args = parser.parse_args()
    if args.table is None:
        if args.extra is not None:
            parser.error("--extra requires --table")
        check_tables()
        check_margins()
        check_model()
        print("Passed all small tables and 160,000 transport inputs and 640,000 loop cases.")
        return
    try:
        ends = extremes(*args.table, args.extra)
    except ValueError as e:
        parser.error(str(e))
    if ends is None:
        print("No possible route members. The conditional rate is undefined.")
        return
    low, high = ends
    print(f"Nonempty route failure rate: {float(rate(low)):.4%} to {float(rate(high)):.4%}")
    print(f"Endpoint counts (failures, resets): {low} and {high}")
    print("Some completion fits 1/23 at the printed rates:", rate(low) <= F(1, 23))
    print("This is a sample fraction bound, not a statistical decision.")


if __name__ == "__main__":
    main()
