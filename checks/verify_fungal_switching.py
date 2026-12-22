"""Shared deterministic schedules and the two possible rank orientations."""
from fractions import Fraction as F
from itertools import combinations, product
from verify_fungal_ranks import TABLE, fit


def next_odds(r, step):
    # Pool absolute offspring masses before switching, independently of the
    # factorisation used for the Lean proof.
    a, b, c, d, u, v = step
    A, B = a + b*r, r*(c + d*r)
    return (u*A + (1-v)*B) / ((1-u)*A + v*B)


def sign(x):
    return (x > 0) - (x < 0)


def schedules():
    rounds = [outputs + (u, v) for outputs in [(1, 0, 1, 0), (2, 4, 3, 1), (3, 1, 2, 5)]
              for u, v in [(F(0), F(0)), (F(1, 4), F(1, 2)), (F(1, 2), F(1, 2)),
                           (F(3, 4), F(1, 2)), (F(1, 2), F(1))]]
    totals = {-1: 0, 0: 0, 1: 0}
    for schedule in product(rounds, repeat=3):
        xs = [F(0), F(1, 9), F(1), F(3)]
        orientation = 1
        for step in schedule:
            xs = [next_odds(x, step) for x in xs]
            orientation *= sign(1-step[4]-step[5])
        assert all(sign(y-x) == orientation for x, y in combinations(xs, 2))
        totals[orientation] += 1
    print('schedule signs', totals)
    assert all(totals.values())


def compare(lines):
    x = {i: F(TABLE[i][0], 100) for i in lines}
    y = {i: F(TABLE[i][2], 100) for i in lines}
    bounds = []
    for direction in [1, -1]:
        z = {i: direction*x[i] for i in lines}
        e, i, j = fit(z, y)
        radius, a, b = max((min(z[b]-z[a], y[a]-y[b])/2, a, b)
                           for a, b in product(lines, repeat=2))
        print(direction, 'fixed starts', e, (i, j), 'both times', radius, (a, b))
        bounds.append((e, radius))
    return tuple(map(min, zip(*bounds)))


if __name__ == '__main__':
    schedules()
    assert compare(range(9, 17)) == (F(8, 25), F(29, 200))
    assert compare([9, 10, 12, 14, 15, 16]) == (F(31, 200), F(29, 200))
