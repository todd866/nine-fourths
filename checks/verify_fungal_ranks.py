"""Descriptive rank reversals in Bastiaans et al. 2016, Table 1.

DOI 10.1038/ncomms11435. Entries are percentages and sample sizes at
transfers 31 and 41. The percentages are rounded, not exact counts.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

# line: (first percent, first n, second percent, second n)
TABLE = {
    4: (4, 312, 10, 523), 5: (12, 342, 28, 627), 7: (48, 287, 53, 475),
    9: (87, 164, 36, 435), 10: (28, 163, 16, 409), 11: (32, 130, 21, 184),
    12: (52, 136, 9, 500), 13: (63, 166, 100, 491), 14: (19, 144, 10, 484),
    15: (16, 153, 5, 461), 16: (15, 126, 38, 295),
}


def fractions(p, n):
    # Allow either resolution of a rounding tie.
    return [F(j, n) for j in range(n + 1) if abs(200*j - 2*p*n) <= n]


def fit(x, y):
    gap, i, j = max((y[i] - y[j], i, j) for i, j in product(x, repeat=2) if x[i] <= x[j])
    e = gap / 2
    z = {j: max(F(0), max(y[i] - e for i in x if x[i] <= x[j])) for j in x}
    assert all(0 <= z[i] <= 1 and abs(z[i] - y[i]) <= e for i in x)
    assert all(z[i] <= z[j] for i, j in product(x, repeat=2) if x[i] <= x[j])
    return e, i, j


def report(lines):
    x = {i: F(TABLE[i][0], 100) for i in lines}
    y = {i: F(TABLE[i][2], 100) for i in lines}
    xs = {i: fractions(*TABLE[i][:2]) for i in lines}
    ys = {i: fractions(*TABLE[i][2:]) for i in lines}
    assert all(xs.values()) and all(ys.values())
    e, i, j = fit(x, y)
    # A forced pair gives a lower bound for every compatible count table.
    lower = max([F(0)] + [(min(ys[a])-max(ys[b]))/2 for a, b in product(lines, repeat=2)
                           if max(xs[a]) <= min(xs[b])])
    print(lines, 'error', e, 'pair', (i, j), 'rounding lower bound', lower, float(lower))
    # Stress both coordinates. A larger radius than this may still fail.
    # Below it at least one initial ordering and its final reversal survive.
    radius, a, b = max((min(x[b]-x[a], y[a]-y[b])/2, a, b)
                       for a, b in product(lines, repeat=2))
    print('two-coordinate lower bound', radius, 'pair', (a, b))
    return e, lower, radius


def binomial_check():
    """One-sided exact tails at separators, allowing all rounded counts."""
    # For a common separator, observations below it need an upper confidence
    # bound, those above it a lower bound. Use both tails for all 16 lines
    # at two times, allowing a retrospective choice of pair and direction.
    cutoff = F(1, 20 * 2 * 16 * 2)
    for offset, sep, low, high in [(0, F(3, 10), 16, 12), (2, F(23, 100), 12, 16)]:
        for line in (low, high):
            p, n = TABLE[line][offset:offset+2]
            counts = [j for j in range(n+1) if abs(200*j - 2*p*n) <= n]
            tail = range(max(counts)+1) if line == low else range(min(counts), n+1)
            prob = sum(comb(n, j)*sep**j*(1-sep)**(n-j) for j in tail)
            print(line, offset, 'worst tail', float(prob))
            assert prob < cutoff


if __name__ == '__main__':
    binomial_check()
    assert report([4, 5, 7]) == (0, 0, 0)
    assert report(list(range(9, 17))) == (F(8, 25), F(135137, 427170), F(29, 200))
    assert report([9, 10, 12, 14, 15, 16]) == (F(33, 200), F(21898, 135995), F(29, 200))
    # The same six without line 16, the only ham-8 mutant. The rest are so mutants.
    assert report([9, 10, 12, 14, 15]) == (F(7, 200), F(12777, 409000), F(7, 200))
