#!/usr/bin/env python3
"""Exact checks for the note's proposition on side floor((N-1)/2), part (a): the two local Laplacians.

Sphere (Hoppe-Yau) and torus (double commutator).  Claim: with m = floor((N-1)/2),
    I = {0, 2, ..., 2m-2},   J = {1, 3, ..., 2m-1},
there is a linear map X -> A(X) with
    (i) rows I of A(X) zero,  (ii) columns J of A(X) zero,  (iii) (Lap A(X))[I,J] = X,
and therefore one evaluation of the quadratic term returns an m x m matrix product.

The proof's construction is run literally: A is supported on the positions (i+1, j+1), (i,j) in
I x J, and is found by recursion along each diagonal from
    c+_{ij} A[i+1][j+1] = X[i][j] - c-_{ij} A[i-1][j-1].
The coefficients c+, c- are read off the operator itself (by applying it to matrix units), so the
check does not rest on a formula for them.  All arithmetic is exact (fractions).

Checked for each N:
  (1) c+ != 0 at every position used; properties (i)-(iii) on every matrix unit of I x J.
  (2) With C = Y on J x J:  the (I,J) block of  B'(A(X), C) = [A, Lap C] - [Lap A, C]  is  -XY.
  (3) One evaluation: S = C + A(X - (Lap C)[I,J]);  the (I,J) block of -[S, Lap S] is XY.
  (4) Small N, through the true inverse Laplacian:  -Q(Lap S)[I,J] = XY  with  Q(W) = [Lap^{-1}W, W].
The torus operator is taken with arbitrary rational multipliers on the diagonal term (the claim does
not depend on them) and coefficient -1 on the two shifts, as in the note; for N = 3, 4, 6 the note's
own multipliers 4 - 2cos(2 pi d/N) are rational and are used in (4).

Also:
  (5) Torus, N = 2 mod 4: the interleaved sets I = evens, J = odds, m = N/2, admit such a map
      (the systems are cyclic; solved exactly), and (2), (3) hold.
  (6) The construction cannot give N/2 in the remaining cases, for small N: exhaustive over ALL
      pairs of complementary sets I, J with |I| = |J| = N/2, exact rank over the rationals; no pair
      has a map with (i)-(iii).  Sphere N = 4, 6, 8, 10; torus N = 4, 8.  (This says nothing about
      other ways of finding the product inside the quadratic term.)

usage: verify_local_half.py [TOP]     (default 16)
"""
import itertools
import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_embedding as E


def torus_lap(n, sigma):
    def lap(w):
        out = E.zeros(n)
        for i in range(n):
            for j in range(n):
                out[i][j] = sigma[(j - i) % n] * w[i][j] - w[(i + 1) % n][(j + 1) % n] - w[(i - 1) % n][(j - 1) % n]
        return out
    return lap


def unit_images(lap, n):
    """Lap applied to every matrix unit, as sparse dicts {(i,j): value}."""
    img = {}
    for r in range(n):
        for c in range(n):
            le = lap(E.unit(n, r, c))
            img[(r, c)] = {(i, j): le[i][j] for i in range(n) for j in range(n) if le[i][j] != 0}
    return img


def build_lift(img, n, m, cyclic):
    """The proof's construction.  Returns I, J and a function X (dict on I x J) -> A (matrix)."""
    I = list(range(0, 2 * m, 2))
    J = list(range(1, 2 * m, 2))
    assert 2 * m <= n - 1
    cplus, cminus = {}, {}
    for i in I:
        for j in J:
            cplus[(i, j)] = img[(i + 1, j + 1)].get((i, j), Fr(0))      # coefficient of A[i+1][j+1]
            assert cplus[(i, j)] != 0, (n, i, j)
            r, c = i - 1, j - 1
            if cyclic:
                r, c = r % n, c % n
            cminus[(i, j)] = img[(r, c)].get((i, j), Fr(0)) if (r >= 0 and c >= 0) else Fr(0)

    def apply(X):
        A = E.zeros(n)
        for i in I:                                  # increasing i: A[i-1][j-1] is already final
            for j in J:
                prev = A[i - 1][j - 1] if (i >= 2 and j >= 3) else Fr(0)
                A[i + 1][j + 1] = (X.get((i, j), Fr(0)) - cminus[(i, j)] * prev) / cplus[(i, j)]
        return A
    return I, J, apply


def check_properties(lap, n, I, J, apply):
    for i in I:
        for j in J:
            A = apply({(i, j): Fr(1)})
            assert all(A[r][c] == 0 for r in I for c in range(n)), "rows I"
            assert all(A[r][c] == 0 for r in range(n) for c in J), "columns J"
            LA = lap(A)
            assert all(LA[r][c] == int((r, c) == (i, j)) for r in I for c in J), ("block", n, i, j)


def check_products(lap, n, I, J, apply, rnd, inverse=False):
    X = {(i, j): Fr(rnd.randint(-9, 9)) for i in I for j in J}
    C = E.zeros(n)
    for j in J:
        for j2 in J:
            C[j][j2] = Fr(rnd.randint(-9, 9))
    want = {(i, j2): sum(X[(i, j)] * C[j][j2] for j in J) for i in I for j2 in J}
    A = apply(X)
    LA, LC = lap(A), lap(C)
    bp = E.lin(E.comm(A, LC), E.comm(LA, C), 1, -1)
    assert all(bp[i][j2] == -want[(i, j2)] for i in I for j2 in J), ("polar form", n)
    S = E.lin(C, apply({k: X[k] - LC[k[0]][k[1]] for k in X}))
    LS = lap(S)
    one = E.comm(S, LS)
    assert all(-one[i][j2] == want[(i, j2)] for i in I for j2 in J), ("one evaluation", n)
    if inverse:
        P = E.solve_tracefree(lap, n, LS)
        q = E.comm(P, LS)
        assert all(-q[i][j2] == want[(i, j2)] for i in I for j2 in J), ("through the inverse", n)


def system(img, n, I, J):
    Iset, Jset = set(I), set(J)
    eq = {(i, j): k for k, (i, j) in enumerate((i, j) for i in I for j in J)}
    unk = [(r, c) for r in range(n) if r not in Iset for c in range(n) if c not in Jset]
    M = [[Fr(0)] * len(unk) for _ in eq]
    for u, rc in enumerate(unk):
        for pos, v in img[rc].items():
            if pos in eq:
                M[eq[pos]][u] = v
    return M, unk, eq


def reduce_rows(rows, ncol):
    """Reduced row echelon form on the first ncol columns; returns (rows, pivot columns)."""
    rows = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(ncol):
        pr = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
        if r == len(rows):
            break
    return rows, piv


def lift_rank(img, n, I, J):
    M, unk, eq = system(img, n, I, J)
    return len(reduce_rows(M, len(unk))[1]), len(eq)


def solve_general(img, n, I, J):
    """Some map with (i)-(iii) when the rank is full (exact solve); None otherwise."""
    M, unk, eq = system(img, n, I, J)
    order = sorted(eq.items(), key=lambda t: t[1])
    if len(reduce_rows(M, len(unk))[1]) < len(eq):
        return None

    def apply(X):
        rows, piv = reduce_rows([M[k][:] + [X.get(pos, Fr(0))] for pos, k in order], len(unk))
        A = E.zeros(n)
        for k, c in enumerate(piv):
            A[unk[c][0]][unk[c][1]] = rows[k][-1]
        return A
    return apply


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    rnd = random.Random(20261202)

    done = []
    for n in range(3, top + 1):
        m = (n - 1) // 2
        lap = E.sphere_lap(n)[4]
        img = unit_images(lap, n)
        I, J, apply = build_lift(img, n, m, cyclic=False)
        check_properties(lap, n, I, J, apply)
        check_products(lap, n, I, J, apply, rnd, inverse=(n <= 7))
        done.append(n)
    print(f"sphere: N = {done[0]}..{done[-1]}, m = floor((N-1)/2): the recursion gives A(X) with (i)-(iii) on every"
          f" matrix unit; polar form returns -XY; one evaluation returns XY; through the true inverse for N <= 7")

    done = []
    for n in range(3, top + 1):
        m = (n - 1) // 2
        sigma = [Fr(rnd.randint(-20, 20), rnd.randint(1, 7)) for _ in range(n)]
        lap = torus_lap(n, sigma)
        img = unit_images(lap, n)
        I, J, apply = build_lift(img, n, m, cyclic=True)
        check_properties(lap, n, I, J, apply)
        check_products(lap, n, I, J, apply, rnd)
        done.append(n)
    print(f"torus (double commutator; arbitrary rational multipliers): N = {done[0]}..{done[-1]},"
          f" m = floor((N-1)/2): the same")
    half = Fr(1, 2)
    cos_table = {3: [1, -half, -half], 4: [1, 0, -1, 0], 6: [1, half, -half, -1, -half, half]}
    for n in (3, 4, 6):
        sigma = [4 - 2 * Fr(c) for c in cos_table[n]]      # 4 - 2 cos(2 pi d / n), rational for these n
        lap = torus_lap(n, sigma)
        img = unit_images(lap, n)
        I, J, apply = build_lift(img, n, (n - 1) // 2, cyclic=True)
        check_properties(lap, n, I, J, apply)
        check_products(lap, n, I, J, apply, rnd, inverse=True)
    print("torus with the note's own multipliers 4 - 2cos(2 pi d/N), N = 3, 4, 6: also through the true inverse")

    done = []
    for n in range(6, top + 1, 4):
        sigma = [Fr(rnd.randint(-20, 20), rnd.randint(1, 7)) for _ in range(n)]
        lap = torus_lap(n, sigma)
        img = unit_images(lap, n)
        I, J = list(range(0, n, 2)), list(range(1, n, 2))
        apply = solve_general(img, n, I, J)
        assert apply is not None, ("interleaved sets should work for N = 2 mod 4", n)
        check_properties(lap, n, I, J, apply)
        check_products(lap, n, I, J, apply, rnd)
        done.append(n)
    print(f"torus, N = 2 mod 4 ({', '.join(map(str, done))}): the interleaved sets with m = N/2 admit a map;"
          f" products as above")

    for kind, ns in (("sphere", (4, 6, 8, 10)), ("torus", (4, 8))):
        for n in ns:
            if kind == "sphere":
                lap = E.sphere_lap(n)[4]
            else:
                lap = torus_lap(n, [Fr(rnd.randint(-20, 20), rnd.randint(1, 7)) for _ in range(n)])
            img = unit_images(lap, n)
            m = n // 2
            pairs = full = 0
            for I in itertools.combinations(range(n), m):
                J = [x for x in range(n) if x not in I]
                rk, need = lift_rank(img, n, list(I), J)
                pairs += 1
                full += rk == need
            assert full == 0, (kind, n, full)
            print(f"{kind} N = {n}: none of the {pairs} pairs of complementary sets with m = N/2 admits a map"
                  f" with (i)-(iii) (exact rank)")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
