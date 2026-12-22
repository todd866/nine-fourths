"""Exact renewal checks with constructed roots, including replacement and decline."""
from fractions import Fraction as F
from itertools import product


def discounted(schedule, factor):
    return sum(w / factor**t for t, w in enumerate(schedule, 1))


def main():
    tally = [0, 0, 0]  # equality, higher, lower
    for factor, weights in product([F(1, 2), F(1), F(3, 2), F(2)], product(range(4), repeat=3)):
        if sum(weights) == 0:
            continue
        # Allocate a unit discounted total across recruitment ages.
        base = [w * factor**t / sum(weights) for t, w in enumerate(weights, 1)]
        assert discounted(base, factor) == 1
        for a, b in product(range(1, 9), repeat=2):
            cost, survival = F(a, 8), F(b, 8)
            shifted = [0] + [w * survival / cost for w in base]
            change = discounted(shifted, factor) - 1
            sign = (change > 0) - (change < 0)
            assert sign == (survival > cost * factor) - (survival < cost * factor)
            tally[sign] += 1
    assert all(tally)
    print("equal, higher, lower", *tally)


if __name__ == "__main__":
    main()
