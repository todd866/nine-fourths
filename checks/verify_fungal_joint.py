"""Compare shared frequency dependence plus drift with neutral drift.

The illustrative output coefficients and resampling sizes are not fitted.
"""
from fractions import Fraction as F
from itertools import combinations

import numpy as np
from scipy.stats import binom

from verify_fungal_ranks import TABLE


def selected(x, bonus):
    # PairOutput with a=d=1, b=c=1+bonus. Works at both endpoints.
    b_mass = x * (1 + bonus*(1-x))
    a_mass = (1-x) * (1 + bonus*x)
    return b_mass / (a_mass + b_mass)


def draws(k, probabilities):
    mat = binom.pmf(np.arange(k+1)[None, :], k, probabilities[:, None])
    np.testing.assert_allclose(mat.sum(axis=1), 1, atol=1e-12, rtol=0)
    return mat


def probability(x, y, gap):
    # Integer comparison avoids moving observations across the threshold.
    a, b = len(x)-1, len(y)-1
    i, j = np.arange(a+1), np.arange(b+1)
    eligible = (i[:, None]*b - j[None, :]*a)*gap.denominator >= a*b*gap.numerator
    return np.outer(x, y)[eligible].sum()


def compare(n, bonus):
    grid = np.arange(n+1)/n
    lines = (16, 15, 14, 10, 12, 9)  # increasing reported starting fraction
    start = np.array([TABLE[i][0]/100 for i in lines])
    assert np.all(np.diff(start) > 0)
    mapped = selected(grid, bonus)
    assert np.all(np.diff(mapped) > 0)
    transition = draws(n, mapped)
    mass = draws(n, selected(start, bonus))
    for _ in range(9):
        mass = mass @ transition
    np.testing.assert_allclose(mass.sum(axis=1), 1, atol=1e-12, rtol=0)
    assert np.all(np.diff(mass @ grid) >= -1e-12)
    gap = F(29, 100)
    latent = probability(mass[0], mass[4], gap)
    scored = [row @ draws(TABLE[i][3], grid) for i, row in zip(lines, mass, strict=True)]
    probs = {(i, j): probability(scored[i], scored[j], gap)
             for i, j in combinations(range(len(lines)), 2)}
    target = probs[0, 4]
    # Restrict to pairs starting at least 37 points apart, including 16 and 12.
    wide = [v for (i, j), v in probs.items() if TABLE[lines[j]][0]-TABLE[lines[i]][0] >= 37]
    assert 0 <= target <= max(wide) <= min(1, sum(wide))
    print(n, bonus, *(f'{v:.7g}' for v in (latent, target, max(wide), min(1, sum(wide)))),
          'eligible pairs', len(wide))
    return latent, target


if __name__ == '__main__':
    for size in (20, 50, 100, 200):
        neutral = compare(size, 0)
        weak = compare(size, 0.1)
        strong = compare(size, 1)
        if size == 100:
            assert abs(neutral[0]-0.00056587596) < 1e-10
