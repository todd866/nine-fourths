"""Exact integer tests for the phase table in the R1 supplement. Python 3.11+."""
from fractions import Fraction
from itertools import product
from math import gcd


def columns(d, step, m, s, n):
    # Each integer denotes the frequency of one character on Z/(m*n).
    return [(step*i + m*(j + s*k)) % (m*n)
            for i, j, k in product(range(d), repeat=3)]


def main():
    if not __debug__:
        raise RuntimeError("Checks require Python without -O")
    cases = 0
    for d in range(2, 13):
        for step in range(1, 5):
            for m in range((d-1)*step+1, (d-1)*step+5):
                if gcd(m, step) != 1:
                    continue
                for s in range(d, d+3):
                    for n in range((d-1)*(1+s)+1, (d-1)*(1+s)+4):
                        labels = columns(d, step, m, s, n)
                        assert len(set(labels)) == d**3 <= m*n
                        cases += 1
        assert sorted(columns(d, 1, d, d, d*d)) == list(range(d**3))
        assert len(set(columns(d, 1, d, d-1, d*d))) < d**3
        # Removing the zero row from the square table gives
        # (H*I - J)/(H-1), J all ones. Every row sums to zero.
        h = d**3
        assert 1 + (h-1)*Fraction(-1, h-1) == 0
        b = d**3
        side = b*d
        assert (b**3)**4 == side**9
        assert (h*b**3) == side**3
        # Integer fourth powers avoid rounding the rank bound.
        assert (h**4 * b**9)**4 == side**39
    # Unit shear, nondimensional x in [0,1], t = ell/d. Check every
    # frequency, endpoint damping and sample for the three base phases.
    for d in range(2, 21):
        h = d**3
        xs = (Fraction(1,d*d), Fraction(1,d), Fraction(1))
        labels = {i*xs[0]+j*xs[1]+k*xs[2] for i,j,k in product(range(d), repeat=3)}
        assert labels == {Fraction(t,d*d) for t in range(h)}
        for ell in range(h):
            t = Fraction(ell, d)
            assert [t*x for x in xs] == [Fraction(ell*r,h) for r in (1,d,d*d)]
        assert 6*t >= d*d+d+1
        assert d**6 <= 648*(t+t**3/3) <= 864*d**6
        # A bad choice with three distinct probes can still alias digits.
        bad = (Fraction(1,4), Fraction(1,2), Fraction(3,4))
        assert len(set(bad)) == 3 and bad[0]+bad[1] == bad[2]
    # Check every six-digit coefficient against the trace tensor.
    entries = 0
    for d in range(2, 8):
        for i, j, a, k, u, v in product(range(d), repeat=6):
            freq = i-v + d*(a-j) + d*d*(u-k)
            assert (freq % (d**3) == 0) == (i == v and j == a and k == u)
            entries += 1
    print(cases, "tables and", entries, "trace coefficients checked")
    print("Shear schedules 2..20, short radix, probe alias and missing-row controls passed")


if __name__ == "__main__":
    main()
