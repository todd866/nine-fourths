"""Enumerate source groups and ordered pairs independently of the Lean proof."""
from fractions import Fraction as F
from itertools import product


def compare(w, x, B=4, c=1, k=2):
    def output(z):
        return z*(B-c*z)+k*z*(1-z)
    m = sum(a*b for a, b in zip(w, x))
    mass = [F(0)]*3
    for weight, z in zip(w, x):
        prob = [1-z, z]
        for i, j in product(range(2), repeat=2):
            mass[i+j] += weight*prob[i]*prob[j]
    assert min(mass) >= 0 and sum(mass) == 1
    var = sum(a*(b-m)**2 for a, b in zip(w, x))
    assert 2*m*(1-m)-mass[1] == 2*var
    source = sum(a*output(b) for a, b in zip(w, x))
    pairs = sum(a*output(F(i, 2)) for i, a in enumerate(mass))
    assert source-pairs == (c+k)*mass[1]/4
    total = sum(a*(B-c*b) for a, b in zip(w, x))
    assert total == sum(a*(B-c*F(i, 2)) for i, a in enumerate(mass))
    return source/total, pairs/total


if __name__ == "__main__":
    w = [F(1, 4), F(1, 2), F(1, 4)]
    assert compare(w, [0, F(1, 2), 1]) == (F(15, 28), F(27, 56))
    grid = [F(i, 8) for i in range(9)]
    for x in product(grid, repeat=3):
        compare(w, x)
    print("729 compositions and the opposite-change example passed")
