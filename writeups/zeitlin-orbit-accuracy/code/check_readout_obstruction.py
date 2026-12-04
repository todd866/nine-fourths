"""Exact quartic obstruction for a regular second-order linear Weyl readout.

For the D4-averaged Fourier multiplier L, extract three monomial coefficients
of d(3 <v^2 Lv> - J(v)/2)[Q(v)]. The ordered Euler convolution is
Q_k = sum_{p+q=k} det(p,q) v_p v_q / |p|^2. Only Python 3 is required.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations


ORBIT_LABELS = {(0, 1): "A", (1, 1): "B", (1, 2): "C", (0, 2): "D"}
COLUMNS = ("A", "B", "C", "D", "constant")
QUARTETS = (
    ((-2, 0), (0, -1), (1, 0), (1, 1)),
    ((-1, -1), (-1, 0), (1, 0), (1, 1)),
    ((-2, -1), (0, 1), (1, 0), (1, 0)),
)


def determinant(p, q):
    return p[0] * q[1] - p[1] * q[0]


def coefficient(quartet):
    """Evaluate the ordered sum, with independent unknowns on all D4 orbits."""
    if tuple(map(sum, zip(*quartet))) != (0, 0):
        raise ValueError("Quartet must sum to zero")
    values = defaultdict(Fraction)
    # Each assignment to the four slots contributes once. Using distinct
    # permutations counts the final quartet's repeated index correctly.
    for p, q, r, s in set(permutations(quartet)):
        k = (p[0] + q[0], p[1] + q[1])
        # The three slots of the symmetric cubic kernel have equal derivatives.
        weight = Fraction(3 * determinant(p, q), p[0] ** 2 + p[1] ** 2)
        if not weight:
            continue
        # The cubic kernel on k+r+s=0 is L_k+L_r+L_s - det(r,s)^2/2.
        for mode in (k, r, s):
            orbit = tuple(sorted(map(abs, mode)))
            values[orbit] += weight
        values["constant"] -= weight * Fraction(determinant(r, s) ** 2, 2)

    # Keep every orbit until complete cancellation; an unexpected nonzero
    # coefficient would invalidate the four-unknown certificate.
    row = {}
    for orbit, value in values.items():
        if value:
            label = "constant" if orbit == "constant" else ORBIT_LABELS[orbit]
            row[label] = value
    return tuple(row.get(label, Fraction(0)) for label in COLUMNS)


def main():
    rows = tuple(coefficient(quartet) for quartet in QUARTETS)
    expected = (
        (6, -6, -6, 6, -3),
        (-6, 0, 6, 0, 0),
        (0, Fraction(-24, 5), 0, Fraction(24, 5), Fraction(12, 5)),
    )
    if rows != expected:
        raise AssertionError(f"Unexpected ordered coefficients: {rows}")
    weights = (Fraction(1, 6), Fraction(1, 6), Fraction(-5, 24))
    certificate = tuple(
        sum(weight * entry for weight, entry in zip(weights, column))
        for column in zip(*rows)
    )
    if certificate != (0, 0, 0, 0, -1):
        raise AssertionError(f"Invalid contradiction certificate: {certificate}")
    print("Columns:", *COLUMNS)
    for row in rows:
        print(" ", *(str(entry) for entry in row))
    print("Row 1/6 + row 2/6 - 5 row 3/24:", *(str(x) for x in certificate))


if __name__ == "__main__":
    main()
