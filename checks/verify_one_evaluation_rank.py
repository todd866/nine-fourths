#!/usr/bin/env python3
"""Exact check of the rank bound on one evaluation (note.tex, Proposition "One evaluation and
the polar form", parts (a) and (b), and the identity Q_3(W) = [W, W^T] / 6 after it).

Claim. Let Q(W) = [Lap^{-1} W, W] on trace-free N x N matrices and let d be the largest
dimension of an eigenspace of Lap.  For every linear functional k the quadratic form
W -> k(Q(W)) vanishes on each eigenspace, so its rank is at most 2 (N^2 - 1 - d).  If one
evaluation returned the m x m product, gamma(Q(alpha(X, Y))) = XY with alpha, gamma linear,
then tr(XY), of rank 2 m^2, would be a pull-back of such a form:  m^2 <= N^2 - 1 - d.

Sphere: d = 2N - 1, so m^2 <= N (N - 2); at N = 3 this gives m = 1.

What is checked here, in rational arithmetic (no floating point):
  (1) sphere, N = 3..6: the Casimir on gl_N has eigenvalue l(l+1) with multiplicity 2l + 1;
  (2) sphere, N = 3..6: for sample integer K the form P -> tr(K [P, Lap P]) has rank at most
      min(N^2 - 1, 2 N (N - 2)); the largest rank found is printed;
  (3) N = 3 in the Cartesian basis of spin 1: Lap is 2 on antisymmetric and 6 on symmetric
      trace-free matrices, and the polar form of Q is ([W, W'^T] + [W', W^T]) / 12 on every
      pair of matrix units, so Q(W) = [W, W^T] / 6.

A factor of 2: "polar form" in (3) is the symmetric bilinear form with B(W, W) = Q(W). The
note's B_Q(W, W') = Q(W + W') - Q(W) - Q(W') is twice that, ([W, W'^T] + [W', W^T]) / 6.

The bound improves on the note's 2 m^2 <= N^2 - 1 only for N = 3: the printed lines for
N = 4, 5, 6 show that the two bounds then allow the same largest side.
"""
import sys
from fractions import Fraction as F
from itertools import product

sys.dont_write_bytecode = True


def zeros(n):
    return [[F(0)] * n for _ in range(n)]


def mul(a, b):
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def add(a, b, s=1):
    n = len(a)
    return [[a[i][j] + s * b[i][j] for j in range(n)] for i in range(n)]


def scal(c, a):
    return [[c * x for x in row] for row in a]


def comm(a, b):
    return add(mul(a, b), mul(b, a), -1)


def unit(n, p, q):
    m = zeros(n)
    m[p][q] = F(1)
    return m


def transpose(a):
    return [list(r) for r in zip(*a)]


def rank(rows):
    m = [list(r) for r in rows]
    r = 0
    ncol = len(m[0]) if m else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = 1 / m[r][c]
        m[r] = [x * inv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
    return r


def spin(n):
    """A rational form of the spin (n-1)/2 representation: [Sp, Sm] = 2 Sz."""
    j = F(n - 1, 2)
    sz, sp, sm = zeros(n), zeros(n), zeros(n)
    for i in range(n):
        sz[i][i] = j - i
        if i + 1 < n:
            sm[i + 1][i] = F(1)
            sp[i][i + 1] = F((i + 1) * (n - i - 1))
    assert comm(sp, sm) == scal(2, sz)
    return sz, sp, sm


def casimir(n):
    sz, sp, sm = spin(n)

    def lap(m):
        a = comm(sz, comm(sz, m))
        b = comm(sp, comm(sm, m))
        c = comm(sm, comm(sp, m))
        return add(a, scal(F(1, 2), add(b, c)))

    return lap


def flat(m):
    return [x for row in m for x in row]


def sphere(n, samples):
    lap = casimir(n)
    units = [unit(n, p, q) for p in range(n) for q in range(n)]
    images = [lap(e) for e in units]
    cols = [flat(m) for m in images]                      # column b = Lap(E_b)
    mat = [[cols[b][a] for b in range(n * n)] for a in range(n * n)]
    for l in range(n):
        shifted = [[mat[a][b] - (l * (l + 1) if a == b else 0) for b in range(n * n)]
                   for a in range(n * n)]
        assert rank(shifted) == n * n - (2 * l + 1), (n, l)
    bound = min(n * n - 1, 2 * n * (n - 2))
    best = 0
    for s in range(samples):
        k = [[F(((7 * p + 3 * q + 5 * s) * (p + 2 * q + s + 1)) % 11 - 5) for q in range(n)]
             for p in range(n)]
        g = []
        for p in range(n):
            for q in range(n):
                g.append([comm(images[b], k)[q][p] for b in range(n * n)])
        form = [[(g[a][b] + g[b][a]) / 2 for b in range(n * n)] for a in range(n * n)]
        r = rank(form)
        assert r <= bound, (n, r, bound)
        best = max(best, r)
    m_max = max(m for m in range(1, n + 1) if m * m <= n * (n - 2) and 2 * m * m <= n * n - 1)
    print(f"sphere N={n}: multiplicities 2l+1 ok; largest rank found {best} "
          f"(bound {bound}; injectivity alone allows 2m^2 <= {n * n - 1}); "
          f"one evaluation: side at most {m_max}")
    return best


def cartesian_n3():
    n = 3
    eps = []
    for i in range(3):
        e = zeros(3)
        j, k = (i + 1) % 3, (i + 2) % 3
        e[j][k], e[k][j] = F(1), F(-1)
        eps.append(e)

    def lap(m):
        out = zeros(3)
        for e in eps:
            out = add(out, comm(e, comm(e, m)), -1)
        return out

    def lap_inv(m):
        tr = sum(m[i][i] for i in range(3))
        sym = scal(F(1, 2), add(m, transpose(m)))
        anti = scal(F(1, 2), add(m, transpose(m), -1))
        for i in range(3):
            sym[i][i] -= tr / 3
        return add(scal(F(1, 2), anti), scal(F(1, 6), sym))

    units = [unit(n, p, q) for p in range(n) for q in range(n)]
    ident = [[F(int(i == j)) for j in range(3)] for i in range(3)]
    assert lap(ident) == zeros(3)
    for e in units:
        t = transpose(e)
        anti, sym = add(e, t, -1), add(e, t)
        tr = sum(sym[i][i] for i in range(3))
        sym0 = add(sym, scal(tr / 3, ident), -1)
        assert lap(anti) == scal(2, anti)
        assert lap(sym0) == scal(6, sym0)
        assert lap(lap_inv(e)) == add(e, scal(sum(e[i][i] for i in range(3)) / 3, ident), -1)
    for a, b in product(units, repeat=2):
        polar = scal(F(1, 2), add(comm(lap_inv(a), b), comm(lap_inv(b), a)))
        want = scal(F(1, 12), add(comm(a, transpose(b)), comm(b, transpose(a))))
        assert polar == want
    print("N=3, Cartesian basis: Lap = 2 on antisymmetric, 6 on symmetric trace-free; "
          "Q(W) = [W, W^T]/6 on all 81 pairs of matrix units")


def main():
    top = int(sys.argv[1]) if len(sys.argv) == 2 else 6
    cartesian_n3()
    ranks = {n: sphere(n, 4) for n in range(3, top + 1)}
    assert ranks[3] == 6
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
