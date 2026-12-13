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


if __name__ == "__main__":
    print("switches, matched (subset, pattern) bins, shared visible prefixes, complete histories")
    for row in run():
        print(*row)
