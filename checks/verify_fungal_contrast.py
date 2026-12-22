"""Exact minimax certificates for the Figure 1b means, in units of reported bars.

Use the same optional workbook path as verify_fungal_yields.py. All arithmetic
before display is rational. Support indices refer to rows sorted by frequency.
"""
from fractions import Fraction as F
from math import comb, prod

from verify_fungal_yields import gaps, read_workbook, sheet


def basis(n, x):
    return [comb(n, i) * x**i * (1-x)**(n-i) for i in range(n+1)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def solve(matrix, target):
    rows = [list(row) + [v] for row, v in zip(matrix, target, strict=True)]
    for j in range(len(rows)):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(len(rows)):
            if i != j:
                rows[i] = [a-rows[i][j]*b for a, b in zip(rows[i], rows[j], strict=True)]
    return [row[-1] for row in rows]


def certify(rows, support):
    n = len(support)-2
    points = [sorted(rows)[i] for i in support]
    weights = [F(1)/prod(x-y for y in points if x != y) for x in points]
    means, bars = zip(*(rows[x] for x in points), strict=True)
    matrix = [basis(n, x) for x in points]
    # Lower bound. The contrast annihilates every basis function.
    assert all(dot(weights, col) == 0 for col in zip(*matrix, strict=True))
    signed = dot(weights, means) / dot(list(map(abs, weights)), bars)
    target = [y-signed*h*(1 if w > 0 else -1)
              for y, h, w in zip(means, bars, weights, strict=True)]
    coefficients = solve(matrix[:-1], target[:-1])
    # Matching upper bound at every reported frequency, including both endpoints.
    assert min(coefficients) >= 0
    assert all(h > 0 for y, h in rows.values())
    errors = {x: (dot(basis(n, x), coefficients)-y)/h for x, (y, h) in rows.items()}
    assert max(map(abs, errors.values())) == abs(signed)
    assert all(abs(errors[x]) == abs(signed) for x in points)
    print(f"Degree {n}, minimum multiplier {float(abs(signed)):.9f}")
    print("Conditional means", [round(float(a), 8) for a in coefficients])
    print("Support", [round(float(x), 6) for x in points])
    return abs(signed), coefficients


def main():
    workbook = read_workbook()
    rows = sheet(workbook)
    quadratic, pair = certify(rows, [0, 6, 8, 10])
    cubic, (a, b, c, d) = certify(rows, [0, 2, 7, 8, 10])
    assert F(999, 1000) < cubic < 1 < quadratic
    # The alternative mixed-pair output is positive over the full interval.
    assert min(3*b-a, 3*c-d) > 0
    for x in rows:
        mixed = ((1-x)*(3*b-a) + x*(3*c-d))/2
        assert (1-x)**2*a + 2*x*(1-x)*mixed + x**2*d == dot(basis(3, x), (a,b,c,d))
    print("Both representations coincide at all main-panel frequencies.")
    inset = sheet(workbook, inset=True)
    assert all(g < 0 and lo < 0 < hi for _, g, lo, hi in gaps(inset))
    for coefs, expected in [(pair, 8), ((a, b, c, d), 7)]:
        n = len(coefs)-1
        errors = {x: abs(dot(basis(n, x), coefs)-y)/h for x, (y, h) in inset.items()}
        hits = sum(v <= 1 for v in errors.values())
        assert hits == expected
        print(f"Inset without refitting, degree {n}: {hits}/{len(inset)} inside, "
              f"maximum {float(max(errors.values())):.5f} half-widths")


if __name__ == "__main__":
    main()
