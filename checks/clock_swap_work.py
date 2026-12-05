"""Exact population-swap control on two levels of the 27-label clock gas."""

from collections import Counter
from fractions import Fraction
from math import log


def check(condition, message):
    if not condition:
        raise ValueError(message)


def multiplicity(n):
    # The two auxiliary systems have one ground state each, with 2 and 8
    # excited labels respectively. Excitation multiplies the scale by 16.
    scales = Counter(a * b for a in [1, 16, 16] for b in [1] + [16] * 8)
    return sum(count for scale, count in scales.items() if n % scale == 0)


def balanced_work_in_gaps(low_probabilities, high_probability):
    """Mean energy decrease, in units of one energy gap, over physical swaps."""
    before = [*low_probabilities, high_probability]
    check(sum(before) == 1, "the two-sector population must be normalized")
    work = []
    for label in range(len(low_probabilities)):
        after = before.copy()
        after[label], after[-1] = after[-1], after[label]
        # All low states cost zero relative energy. The high state costs one.
        work.append(before[-1] - after[-1])
    return sum(work) / len(work)


def main():
    low, high = 16, 24
    d = multiplicity(low)
    check((d, multiplicity(high)) == (11, 1), "wrong microscopic degeneracies")
    low_weight, high_weight = Fraction(1, low**2), Fraction(1, high**2)
    bare_z = low_weight + high_weight
    dressed_z = d * low_weight + high_weight
    bare_high, dressed_high = high_weight / bare_z, high_weight / dressed_z
    check(bare_high == Fraction(4, 13), "bare population")
    check(dressed_high == Fraction(4, 103), "Gibbs population")

    # Test three preparations with the same level masses, including a case
    # in which one of the individual swaps consumes work.
    bare_low = 1 - bare_high
    for profile in ([1] * d, [1] + [0] * (d - 1), list(range(1, d + 1))):
        probabilities = [bare_low * w / sum(profile) for w in profile]
        work = balanced_work_in_gaps(probabilities, bare_high)
        check(work == Fraction(35, 143), "bare work depends on microscopic allocation")
    dressed_work = balanced_work_in_gaps([low_weight / dressed_z] * d, dressed_high)
    check(dressed_work == Fraction(-5, 103), "Gibbs work sign or magnitude")

    # A sharp criterion for the balanced protocol for any normalized input.
    threshold = Fraction(1, d + 1)
    check(dressed_high < threshold < bare_high, "sign threshold")
    energy_gap = log(high / low)
    print(f"conditioned high-level mass: bare={bare_high}, Gibbs={dressed_high}, "
          f"zero-work threshold={threshold}")
    for label, output in [("bare", work), ("Gibbs", dressed_work)]:
        print(f"{label}: W/gap={output}, W/E0={float(output) * energy_gap:+.8f}")


if __name__ == "__main__":
    main()
