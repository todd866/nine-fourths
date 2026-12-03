"""Exact checks of the tripod pass's formulas (T5, T6, T9) on rational points."""
from fractions import Fraction as Fr
from itertools import product
import random


def dstar(a, b, c):
    if a > 0 and b > 0 and c > 0:
        return a + b + c - 1 / (1 / a + 1 / b + 1 / c)
    return a + b + c  # convention on a zero arm


def quantities(x, y, z):
    K = x * y * z
    S = x * y + y * z + z * x
    U = x * y + y * z - z * x
    V = y * z + z * x - x * y
    W = z * x + x * y - y * z
    return K, S, U, V, W


def ratio(x, y, z, a, b, c):
    return (x * (a + b) + y * (b + c) + z * (c + a)) / dstar(a, b, c)


def main():
    rnd = random.Random(7)
    grid = [Fr(p, q) for p in range(1, 7) for q in range(1, 5)]
    # T5 and T6 as inequalities, with the equality case, on random positive rationals
    n_active = n_flat = 0
    for _ in range(4000):
        x, y, z = sorted((rnd.choice(grid) for _ in range(3)), reverse=True)
        a, b, c = (rnd.choice(grid) for _ in range(3))
        K, S, U, V, W = quantities(x, y, z)
        F = S * S / (4 * K)
        R = ratio(x, y, z, a, b, c)
        if V > 0:
            n_active += 1
            assert R <= F
            assert (R == F) == (a * U == b * V == c * W)
        else:
            n_flat += 1
            assert R < x + y
    # T9: normalised optimal arms and wire rates in the active regime
    n9 = 0
    for x, y, z in product(grid, repeat=3):
        K, S, U, V, W = quantities(x, y, z)
        if min(U, V, W) <= 0:
            continue
        M = 8 * K * K
        a, b, c = S * V * W / M, S * W * U / M, S * U * V / M
        assert dstar(a, b, c) == 1
        assert (a + b, b + c, c + a) == (S * W / (4 * K * x), S * U / (4 * K * y), S * V / (4 * K * z))
        assert ratio(x, y, z, a, b, c) == S * S / (4 * K)
        assert a * U == b * V == c * W
        n9 += 1
    # the cube, and the family (1,1,z): wires (1+2z)/(4z) twice and (1+2z)(2z-1)/(4z^2)
    for z in (Fr(1), Fr(3, 4), Fr(2, 3), Fr(3, 5), Fr(11, 20)):
        K, S, U, V, W = quantities(Fr(1), Fr(1), z)
        wires = (S * W / (4 * K), S * U / (4 * K), S * V / (4 * K * z))
        assert wires == ((1 + 2 * z) / (4 * z), (1 + 2 * z) / (4 * z), (1 + 2 * z) * (2 * z - 1) / (4 * z * z))
        print(f"box (1,1,{z}): wire rates {wires[0]}, {wires[1]}, {wires[2]}; exponent {S * S / (4 * K)}")
    # sharpness of the flat branch: arms (1,t,1) approach x+y from below
    x, y, z = Fr(1), Fr(1), Fr(1, 3)
    prev = None
    for t in (1, 10, 100, 1000, 10000):
        R = ratio(x, y, z, Fr(1), Fr(t), Fr(1))
        assert R < x + y and (prev is None or R > prev)
        assert R == (2 * t + 1) * ((x + y) * (t + 1) + 2 * z) / (2 * (t + 1) ** 2)
        prev = R
    # zero arms: at most x+y, with equality only at (0,1,0) up to scale
    for a, b, c in product((Fr(0), Fr(1), Fr(2)), repeat=3):
        if (a, b, c) == (0, 0, 0) or min(a, b, c) > 0:
            continue
        for x, y, z in ((Fr(1), Fr(1), Fr(1, 3)), (Fr(2), Fr(1), Fr(1, 2)), (Fr(1), Fr(1), Fr(1))):
            R = ratio(x, y, z, a, b, c)
            assert R <= x + y
            if z < y:
                assert (R == x + y) == (a == 0 and c == 0)
    print(f"T5/T6: {n_active} active and {n_flat} flat random cases; T9: {n9} grid points; ALL PASSED")


if __name__ == "__main__":
    main()
