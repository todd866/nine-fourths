#!/usr/bin/env python3
"""Exact check of a rewriting of the rectangular matrix-multiplication exponent.

The OpenAI Lean release (lean/docs/379.md, theorem `rectangular_exponent`; unrefereed) states,
for positive weights sorted as x >= y >= z > 0,

    omega(x, y, z) = x + y + max(0, (x+y) z - x y)^2 / (4 x y z).

Claim checked here (exact rational arithmetic):

  ACTIVE regime, (x+y) z >= x y:
      omega(x,y,z) = (3/4)(x+y+z) + [ x^2 (y-z)^2 + y^2 (z-x)^2 + z^2 (x-y)^2 ] / (8 x y z).
  FLAT regime, (x+y) z <= x y:
      omega(x,y,z) = x + y   and   omega - (3/4)(x+y+z) = (x + y - 3 z)/4 > 0.

So omega = "volume law" (3/4)(x+y+z) plus a penalty that vanishes exactly when x = y = z.
On the slice (1, 1, z): penalty = (1-z)^2 / (4 z) for z >= 1/2.

The identity is polynomial, so it is also checked symbolically by expanding both sides as
polynomials in x, y, z with exact integer coefficients (no sampling needed for the proof);
the random samples are a second, independent check of the regime split and the strict signs.
"""
from fractions import Fraction as Fr
from itertools import product
import random
import sys


def omega(x, y, z):
    x, y, z = sorted((x, y, z), reverse=True)
    corr = (x + y) * z - x * y
    if corr < 0:
        corr = Fr(0)
    return x + y + corr * corr / (4 * x * y * z)


# ---- tiny exact polynomial arithmetic in x, y, z (dict: exponent triple -> coefficient)
def padd(a, b, cb=1):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + cb * v
        if out[k] == 0:
            del out[k]
    return out


def pmul(a, b):
    out = {}
    for (k1, v1), (k2, v2) in product(a.items(), b.items()):
        k = tuple(i + j for i, j in zip(k1, k2))
        out[k] = out.get(k, 0) + v1 * v2
        if out[k] == 0:
            del out[k]
    return out


def const(c):
    return {(0, 0, 0): c} if c else {}


X, Y, Z = {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}


def symbolic_check():
    """8xyz * [x + y + ((x+y)z - xy)^2/(4xyz) - (3/4)(x+y+z)]  ==  sum of squares numerator."""
    xyz = pmul(pmul(X, Y), Z)
    s = padd(X, Y)
    corr = padd(pmul(s, Z), pmul(X, Y), -1)  # (x+y)z - xy
    lhs = pmul(const(8), pmul(xyz, s))  # 8xyz (x+y)
    lhs = padd(lhs, pmul(const(2), pmul(corr, corr)))  # + 2 corr^2
    lhs = padd(lhs, pmul(const(6), pmul(xyz, padd(s, Z))), -1)  # - 6xyz (x+y+z)
    ymz, zmx, xmy = padd(Y, Z, -1), padd(Z, X, -1), padd(X, Y, -1)
    rhs = pmul(pmul(X, X), pmul(ymz, ymz))
    rhs = padd(rhs, pmul(pmul(Y, Y), pmul(zmx, zmx)))
    rhs = padd(rhs, pmul(pmul(Z, Z), pmul(xmy, xmy)))
    assert lhs == rhs, (lhs, rhs)
    return len(rhs)


def main():
    terms = symbolic_check()
    print(f"symbolic: 8xyz*(omega_active - (3/4)(x+y+z)) == x^2(y-z)^2 + y^2(z-x)^2 + z^2(x-y)^2"
          f"  ({terms} monomials, exact)")
    rnd = random.Random(20261202)
    active = flat = 0
    for _ in range(20000):
        w = [Fr(rnd.randint(1, 60), rnd.randint(1, 60)) for _ in range(3)]
        x, y, z = sorted(w, reverse=True)
        om = omega(x, y, z)
        vol = Fr(3, 4) * (x + y + z)
        if (x + y) * z >= x * y:
            pen = (x * x * (y - z) ** 2 + y * y * (z - x) ** 2 + z * z * (x - y) ** 2) / (8 * x * y * z)
            assert om == vol + pen, (x, y, z)
            assert (pen == 0) == (x == y == z), (x, y, z)
            active += 1
        else:
            assert om == x + y, (x, y, z)
            assert om - vol == (x + y - 3 * z) / 4 > 0, (x, y, z)
            flat += 1
    print(f"random rationals: {active} active-regime and {flat} flat-regime triples agree exactly")
    for z in (Fr(1, 2), Fr(2, 3), Fr(3, 4), Fr(9, 10), Fr(1), Fr(3, 2), Fr(2)):
        om = omega(Fr(1), Fr(1), z)
        pen = (1 - z) ** 2 / (4 * z) if z <= 1 else None
        if z <= 1:
            assert om == Fr(3, 4) * (2 + z) + pen
        print(f"  (1,1,{z}): omega = {om} = {float(om):.6f}; volume law {float(Fr(3,4)*(2+z)):.6f}")
    assert omega(Fr(1), Fr(1), Fr(1)) == Fr(9, 4)
    assert omega(Fr(1), Fr(1), Fr(1, 2)) == 2
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
