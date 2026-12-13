#!/usr/bin/env python3
"""Verify the controlled phase clock by counting small tape ensembles."""

from collections import Counter
from cmath import exp
from itertools import combinations, product
from math import log, pi


def run(limit=8):
    low, high = log(2), log(3)
    tick = pi / (high - low)
    output = []
    for n in range(1, limit+1):
        histories = [Counter(), Counter()]
        patterns = [Counter(), Counter()]
        signals = set()
        for word in product((0, 1), repeat=n):
            reference = probe = 1+0j
            flag = 0
            trajectory = []
            for mark in word:
                trajectory.append(flag)
                flag ^= mark
                reference *= exp(-1j * low * tick)
                probe *= exp(-1j * (high if mark else low) * tick)
                if abs(probe - (-1)**flag * reference) > 2e-12:
                    raise AssertionError((word, flag, reference, probe))
            if flag != sum(word) % 2:
                raise AssertionError(word)
            histories[flag][tuple(trajectory)] += 1
            signals.add((*trajectory, flag))
            for size in range(n):
                for sites in combinations(range(n), size):
                    patterns[flag][sites, tuple(word[j] for j in sites)] += 1
            for mark in reversed(word):
                flag ^= mark
            if flag:
                raise AssertionError("inverse failed")
        if histories[0] != histories[1] or patterns[0] != patterns[1]:
            raise AssertionError("different proper-subset or visible prefix counts")
        if len(signals) != 2**n:
            raise AssertionError("a history starting aligned was lost")
        output.append((n, len(patterns[0]), len(histories[0]), len(signals)))
    return output


def partitions(limit=10):
    """Compare all binary encodings at fixed optimal output counts."""
    results = []
    for size in range(3, limit + 1):
        # At uniform input, binary entropy is maximal at the most even split.
        # Fix the label counts too, including when the number of histories is odd.
        seen = {pair: set() for pair in combinations(range(size), 2)}
        count = 0
        for ones in combinations(range(size), size // 2):
            marks = [i in ones for i in range(size)]
            count += 1
            for (i, j), kinds in seen.items():
                kinds.add(marks[i] == marks[j])
        if any(kinds != {False, True} for kinds in seen.values()):
            raise AssertionError(("a forced relation", size))
        results.append((size, count, len(seen)))
    return results


def preview_check(modes=32768):
    """Independent finite grid approximation to the two continuum readings."""
    def overlap(x):
        return sum(exp(-1j*x*log(k/modes)) for k in range(1, modes+1)) / modes

    results = []
    h = 0.25
    for x in (0.5, -0.5):
        z = overlap(x)
        strength, quadrature = abs(z)**2, z.imag
        estimate = quadrature / strength
        branches = [abs(overlap(x+d))**2 for d in (-h, h)]
        for d, actual in zip((-h, h), branches):
            forecast = 1/(1 + (estimate+d)**2)
            if abs(forecast - actual) > 0.0002:
                raise AssertionError((x, d, forecast, actual))
        if (branches[0] > branches[1]) != (quadrature > 0):
            raise AssertionError("wrong preferred direction")
        results.append((strength, quadrature, *branches))
    return results


if __name__ == "__main__":
    print("switches, matched (subset, pattern) bins, shared visible prefixes, complete histories")
    for row in run():
        print(*row)
    print("histories, encodings with fixed counts, pairs admitting both relations")
    for row in partitions():
        print(*row)
    print("current intensity, quadrature, subtract 1/4, add 1/4")
    for row in preview_check():
        print(*(round(x, 7) for x in row))
