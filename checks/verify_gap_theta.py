"""Test Jacobi reciprocity on point and finite-disk oscillator gap records.

The positive ground-referenced gaps of the origin-visible oscillator states
are 2j. Apply the explicit spectral filter exp(-pi*t*(gap/2)^2), add the
unit ground term and double the positive-gap return. For a unit-mass disk
profile the excited coefficients relative to the ground term are B_j/B_0,
where B_j is the squared radial-mode amplitude in verify_disk_limit.
The point limit has B_j/B_0=1. No zeta evaluations or zero data are used.
"""

from fractions import Fraction

from mpmath import iv
from verify_disk_limit import disk_weights


def rational(q):
    q = Fraction(q)
    return iv.mpf(q.numerator) / q.denominator


def nonnegative_tail(bound):
    return iv.mpf([0, bound.b])


def heat(t, count, disk_r2=None):
    """Full reflected gap heat sum, with a bound on all terms j >= count."""
    if disk_r2 is None:
        weights = [iv.mpf(1)] * count
        # (j+1)^2 - j^2 >= 2*count+1 for the entire omitted positive tail.
        tail = iv.exp(-iv.pi * t * count**2) / (
            -iv.expm1(-iv.pi * t * (2 * count + 1)))
    else:
        boxes = [iv.mpf([rational(lo).a, rational(hi).b])
                 for lo, hi in disk_weights(disk_r2, count)]
        assert boxes[0] > 0
        weights = [box / boxes[0] for box in boxes]
        # Parseval for the disk gives sum_{j>=0} B_j = 1/R^2.
        tail = iv.exp(-iv.pi * t * count**2) / (rational(disk_r2) * boxes[0])
    partial = sum((weights[j] * iv.exp(-iv.pi * t * j**2)
                   for j in range(1, count)), iv.mpf(0))
    return 1 + 2 * (partial + nonnegative_tail(tail))


def defect(t, count, disk_r2=None):
    return heat(t, count, disk_r2) - heat(1/t, count, disk_r2) / iv.sqrt(t)


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    iv.dps = 45
    count = 16
    for time in (Fraction(1, 3), Fraction(2), Fraction(4)):
        point = defect(rational(time), count)
        assert point.a <= 0 <= point.b and point.delta < iv.mpf("1e-40")
        print(f"Point t={time}: reciprocal defect {point}")
    previous = None
    for radius in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)):
        observed = defect(rational(2), count, radius**2)
        assert observed > 0
        if previous is not None:
            assert observed < previous
        print(f"Disk R={radius}, t=2: reciprocal defect {observed}")
        previous = observed


if __name__ == "__main__":
    main()
