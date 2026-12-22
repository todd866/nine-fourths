"""Finite neutral resampling comparison for Table 1 of doi:10.1038/ncomms11435.

Uses full transition matrices, no Monte Carlo. The grid size is hypothetical.
"""
from fractions import Fraction as F
from math import comb

import numpy as np
from scipy.stats import binom

from verify_fungal_ranks import TABLE


def exact_small(n, steps, p):
    def draw(prob):
        return [comb(n, i) * prob**i * (1-prob)**(n-i) for i in range(n+1)]
    mass = draw(p)
    trans = [draw(F(i, n)) for i in range(n+1)]
    for _ in range(steps-1):
        mass = [sum(a*b for a, b in zip(mass, col)) for col in zip(*trans)]
    return mass


def compare(n, steps=10):
    p, q = (F(TABLE[i][0], 100) for i in (16, 12))
    d = F(TABLE[16][2] - TABLE[12][2], 100)
    index = np.arange(n+1)
    grid = index/n
    matrix = binom.pmf(index[None, :], n, grid[:, None])
    np.testing.assert_allclose(matrix.sum(axis=1), 1, rtol=0, atol=1e-12)
    start = np.array([float(p), float(q)])
    mass = binom.pmf(index[None, :], n, start[:, None])
    for _ in range(steps-1):
        mass = mass @ matrix
    np.testing.assert_allclose(mass.sum(axis=1), 1, rtol=0, atol=1e-12)
    np.testing.assert_allclose(mass @ grid, start, rtol=0, atol=1e-12)
    variation = mass @ (grid*(1-grid))
    np.testing.assert_allclose(variation, start*(1-start)*(1-1/n)**steps, rtol=0, atol=1e-12)
    joint = np.outer(*mass)
    diff = index[:, None] - index[None, :]
    reversal = joint[diff > 0].sum()
    large = joint[diff*d.denominator >= n*d.numerator].sum()
    corner = (mass[0, index*100 >= n*TABLE[16][2]].sum() *
              mass[1, index*100 <= n*TABLE[12][2]].sum())
    assert 0 <= corner <= large + 1e-15 and large <= reversal <= 1
    assert float(min(d, 1-d))*abs(large-float(p*(1-q))) <= variation.sum()+1e-12
    if n <= 10:
        a, b = exact_small(n, steps, p), exact_small(n, steps, q)
        witness = sum(x*y for i, x in enumerate(a) for j, y in enumerate(b) if F(i-j, n) >= d)
        assert abs(float(witness)-large) < 1e-12
    print(n, f'{reversal:.8g}', f'{large:.8g}', f'{corner:.8g}')


if __name__ == '__main__':
    # Spread of X-Y at the transfer size, about 2e6 spores, after ten neutral steps.
    hetero = sum(x*(1-x) for x in (TABLE[i][0]/100 for i in (16, 12)))
    assert round((hetero*(1-(1-1/2e6)**10))**0.5, 4) == 0.0014
    print('N, P(X>Y), P(X-Y>=0.29), P(X>=0.38 and Y<=0.09)')
    for size in (1, 5, 10, 20, 50, 100, 200, 500):
        compare(size)
