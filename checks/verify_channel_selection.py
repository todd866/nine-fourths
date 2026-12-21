"""Exact, independent finite checks for ChannelSelection.lean.

Run from the repository root with python3 -B checks/verify_channel_selection.py.
All arithmetic uses integers or fractions. The grid test takes squares of
rational numbers as intensities so the target square root is exact too.
"""

from fractions import Fraction as F
from itertools import combinations, product


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def four_point(matrix):
    indices = range(len(matrix))
    return all(matrix[i][j]*matrix[k][l] <=
               (matrix[i][k]+matrix[i][l])*(matrix[j][k]+matrix[j][l])
               for i, j, k, l in product(indices, repeat=4))


def check_channels():
    passed = active = 0
    size = 5
    indices = range(size)
    gains = (F(2), F(2), F(1, 2), F(1, 2), F(1, 2))
    x = [F(1, i+1) for i in indices]
    for edges in product(range(4), repeat=6):
        if not any(edges):
            continue
        active += 1
        matrix = [[0]*size for _ in indices]
        for (i, j), value in zip(product(range(2), range(2, 5)), edges):
            matrix[i][j] = matrix[j][i] = value
        # The two by three cross block is arbitrary, with the same gain
        # symmetry for every example. Compare minors against all 625 tests.
        rank_one = all(matrix[0][j]*matrix[1][k] == matrix[1][j]*matrix[0][k]
                       for j, k in combinations(range(2, 5), 2))
        ok = four_point(matrix)
        require(ok == rank_one, (edges, "rank"))
        if not ok:
            continue
        passed += 1
        power = sum(matrix[i][j]*x[i]*x[j] for i in indices for j in range(i+1, size))
        # Use every possible oriented reference to check that the
        # extracted channel sums can change while their product does not.
        for a, b in product(range(2), range(2, 5)):
            if matrix[a][b] == 0:
                continue
            left = [row[b] for row in matrix]
            right = [F(row[a], matrix[a][b]) for row in matrix]
            require(all(left[i]*right[j]+right[i]*left[j] == matrix[i][j]
                        for i, j in product(indices, repeat=2)), "pair reconstruction")
            u = sum(w*t for w, t in zip(left, x))
            v = sum(w*t for w, t in zip(right, x))
            require(u*v == power, "sum reconstruction")
            ug = sum(w*g*t for w, g, t in zip(left, gains, x))
            vg = sum(w*g*t for w, g, t in zip(right, gains, x))
            q = (gains[a]-gains[b])/(gains[a]+gains[b])
            r = (gains[a]+gains[b])/2
            require(ug+vg == r*((u+v)+q*(u-v)), "intensity")
            require(ug-vg == r*((u-v)+q*(u+v)), "imbalance")
            require((ug+vg)**2-(ug-vg)**2 == 4*power, "determinant")
    print(f"Cross blocks checked {active}, compressible {passed}, rejected {active-passed}")


def check_grid(n, even):
    m = n*(n+1) if even else n*n
    ratios = {F(k*k, m) for k in range(1, n+1)}
    ratios.update({1/r for r in ratios})
    cap, worst = F(m, 2), F(1, 2*m)
    require(len(ratios) == (2*n if even else 2*n-1) and max(ratios)/2 == cap, "budget")
    samples = {F(i, 256) for i in range(257)}
    samples.update(F(k*(k-1), m) for k in range(1, n+1))
    max_error = F(0)
    for s in sorted(samples):
        x, y = F(1), s*s
        for a, b in ((x, y), (y, x)):
            observed = min((a*r+b/r)/2 for r in ratios)
            error = observed-s
            require(0 <= error <= worst, (n, s, error))
            max_error = max(max_error, error)
    require(max_error == worst, (n, max_error))
    print(f"N={n:2} settings={len(ratios):2} cap={cap} maximum error={max_error}")


if __name__ == "__main__":
    check_channels()
    for size in (1, 2, 4, 8, 16, 32):
        check_grid(size, False)
        check_grid(size, True)
