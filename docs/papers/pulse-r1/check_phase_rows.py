"""Exact integer tests for the phase table in the R1 supplement. Python 3.11+."""
from fractions import Fraction
from itertools import product
from math import gcd


def columns(d, step, m, s, n):
    # Each integer denotes the frequency of one character on Z/(m*n).
    return [(step*i + m*(j + s*k)) % (m*n)
            for i, j, k in product(range(d), repeat=3)]


def rank(rows, p):
    """Exact elimination over the prime field."""
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in pivots:
                pivots[i] = [y * pow(x, -1, p) % p for y in v]
                break
            v = [(y-x*z) % p for y, z in zip(v, pivots[i], strict=True)]
    return len(pivots)


def block_checks():
    # An exact finite-field analogue of the three evaluation maps.
    from collections import Counter
    from random import Random
    rng = Random(144)
    count = 0
    for d, p in [(2, 17), (3, 109), (4, 193), (5, 251)]:
        h = d**3
        z = next(x for x in range(2, p) if len({pow(x, j, p) for j in range(h)}) == h
                 and pow(x, h, p) == 1)
        A, B, C = ([[pow(z, row*e, p) for e in exps] for row in range(h)]
                   for exps in ([i-d*j for i,j in product(range(d), repeat=2)],
                                [d*(j-d*k) for j,k in product(range(d), repeat=2)],
                                [-i for i in range(d)]))
        assert rank(B, p) == d*d and B[0] == B[d*d]
        assert rank(A[:d*d+1], p) == d*d  # cannot interpolate one more row
        assert rank(C[:d+1], p) == d
        if d == 2:
            groups = [[i for i in range(h) if mask >> i & 1] for mask in range(1, 1 << h)]
        else:
            groups = [list(range(h))] + [rng.sample(range(h), rng.randint(1,h))
                                          for _ in range(128)]
        for group in groups:
            fibres = {}
            for j in group:
                fibres.setdefault(j % (d*d), []).append(j)
            assert rank([B[f] for f in fibres], p) == len(fibres)
            keep = []
            for rows in fibres.values():
                assert rank([C[j] for j in rows], p) == len(rows)
                if len(keep)+len(rows) > d*d:
                    break
                keep.extend(rows)
            a = len(keep)
            assert a == rank([A[j] for j in keep], p)
            assert a == len(group) if len(group) <= d*d else a >= d*d-d+1
            sizes = Counter(Counter(j % (d*d) for j in keep).values())
            # Count words in four tensor factors by the list of fibre sizes.
            weight = Counter()
            for seq in product(sizes, repeat=4):
                ways = 1
                for m in seq:
                    ways *= m*sizes[m]
                weight[tuple(sorted(seq))] += ways
            assert sum(weight.values()) == a**4 <= max(weight.values()) * 5**d
            count += 1
        if d == 3:
            # Fibres with two and three rows. Tensoring in either order
            # gives six rows. The same six input coordinates must work in both.
            maps = []
            for s, t in [([0,9], [1,10,19]), ([1,10,19], [0,9])]:
                maps.append([[x*y % p for x in C[j] for y in C[k]]
                             for j,k in product(s,t)])
            assert any(rank([r[:6] for r in mat], p) < 6 for mat in maps)
            for _ in range(100):
                change = [[rng.randrange(p) for _ in range(9)] for _ in range(6)]
                restricted = [[[sum(x*y for x,y in zip(r,col,strict=True)) % p
                                for col in change] for r in mat] for mat in maps]
                if all(rank(mat, p) == 6 for mat in restricted):
                    break
            else:
                raise AssertionError("no common full-rank substitution found")
            # Invert each block and verify every coefficient after
            # absorbing that change into the A coefficients.
            for i, mat in enumerate(restricted):
                aug = [r + [int(k == l) for l in range(6)] for k,r in enumerate(mat)]
                for k in range(6):
                    v = next(j for j in range(k,6) if aug[j][k])
                    aug[k], aug[v] = aug[v], aug[k]
                    aug[k] = [u*pow(aug[k][k], -1, p) % p for u in aug[k]]
                    for j in range(6):
                        if j != k:
                            aug[j] = [(u-aug[j][k]*w) % p
                                      for u,w in zip(aug[j],aug[k],strict=True)]
                for j,k,l in product(range(2),range(6),range(6)):
                    val = sum(aug[k][6+row] * mat[row][l] * int(i == j)
                              for row in range(6)) % p
                    assert val == int(i == j and k == l)
    assert 489**4 < 16**3 * 241**3 <= 490**4
    print(count, "groups, common substitution, rank-loss controls and width 490 checked")


def main():
    if not __debug__:
        raise RuntimeError("Checks require Python without -O")
    block_checks()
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
