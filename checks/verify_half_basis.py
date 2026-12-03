#!/usr/bin/env python3
"""Side exactly N/2 for even N, for the sphere and for the double-commutator torus Laplacian.

In the standard basis no pair of complementary index sets admits a map with properties
(i)-(iii) of the note's Lemma 2 for the sphere with N = 4, 6, 8, 10, nor for the torus Laplacian
(3) with N = 4, 8 (verify_local_half.py). This script checks that another basis does, which is
part (d), for 4 | N, and part (e) of the proposition "Side floor(N/2)". (Part (d) for
N = 2 mod 4 uses the standard basis and is checked in verify_local_half.py.)

Write matrices in a basis g_0, ..., g_{N-1} of C^N, with I = {0, ..., m-1}, J = {m, ..., 2m-1},
N = 2m. A matrix with zero rows on I and zero columns on J has only its (J, I) block D free, and
the map to control is  L : D -> the (I, J) block of the Laplacian.

Sphere (exact rationals).  v(t) = exp(t S-) e_top, v'(t) = S- v(t). Basis: v'(t_i) for I,
v(t_i) + eps v'(t_{i+1}) for J (indices cyclic), distinct t_i.
  (1) eps = 0:  L multiplies the entry (i, j) by (t_i - t_j)^2: its kernel is the diagonal.
  (2) eps != 0: L is invertible (rank m^2), for several eps.
  (3) one evaluation of Q_N, through the true inverse Laplacian, returns the product XY.

Torus (prime field with a primitive 2N-th root of unity).  f_0 an eigenvector of U V^{-1},
f_k = V^k f_0. In this basis
  (4) (Lap A)_{ij} = 4 A_{ij} - (1 + q^{i-j}) A_{i-1,j-1} - (1 + q^{j-i}) A_{i+1,j+1};
  (5) with I the even and J the odd indices, L is invertible when 4 | N (and singular when
      N = 2 mod 4, where the standard basis works instead);
  (6) one evaluation of Q_N returns the product XY.

Full rank modulo a prime proves full rank over C. The identities (1), (4) and the products (3), (6)
are finite instances; the general statements are the proofs in the note.

usage: verify_half_basis.py [TOP_SPHERE [TOP_TORUS]]     (defaults 12 and 24; under half a minute)
"""
import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_embedding as E  # noqa: E402
import verify_torus_k2 as K2  # noqa: E402


# ---------------------------------------------------------------- exact linear algebra
def same(x):
    return x


def inverse(g, zero, one, inv, red=same):
    """Gauss-Jordan. `red` brings an element to its canonical form (the residue, in a prime field):
    every entry is reduced after every step, so the test against `zero` is a test in the field."""
    n = len(g)
    a = [[red(x) for x in row] + [one if r == c else zero for c in range(n)] for r, row in enumerate(g)]
    for c in range(n):
        pr = next((r for r in range(c, n) if a[r][c] != zero), None)
        assert pr is not None, "basis matrix is singular"
        a[c], a[pr] = a[pr], a[c]
        f = inv(a[c][c])
        a[c] = [red(x * f) for x in a[c]]
        assert a[c][c] == one
        for r in range(n):
            if r != c and a[r][c] != zero:
                f = a[r][c]
                a[r] = [red(x - f * y) for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def solve_square(rows, rhs, zero, inv, red=same, one=None):
    """Solve rows * x = rhs; returns (rank, x or None). Entries are reduced with `red` after every
    step (see `inverse`); without that, a residue 0 held as a non-zero integer is taken for a pivot
    and the rank comes out too large."""
    n = len(rows)
    a = [[red(x) for x in r] + [red(b)] for r, b in zip(rows, rhs)]
    r = 0
    for c in range(n):
        pr = next((k for k in range(r, n) if a[k][c] != zero), None)
        if pr is None:
            continue
        a[r], a[pr] = a[pr], a[r]
        f = inv(a[r][c])
        a[r] = [red(x * f) for x in a[r]]
        assert one is None or a[r][c] == one
        for k in range(n):
            if k != r and a[k][c] != zero:
                f = a[k][c]
                a[k] = [red(x - f * y) for x, y in zip(a[k], a[r])]
        r += 1
    if r < n:
        return r, None
    return r, [a[k][n] for k in range(n)]


# ---------------------------------------------------------------- sphere, exact rationals
def q_mul(a, b):
    return E.mul(a, b)


def hermite_basis(n, ts, eps):
    _, _, _, sm = E.su2(n)

    def apply(mat, vec):
        return [sum(mat[r][c] * vec[c] for c in range(n) if mat[r][c] != 0) for r in range(n)]

    def v(t):
        term = [Fr(0)] * n
        term[n - 1] = Fr(1)          # S+ e_{n-1} = 0: the top vector
        out = term[:]
        for k in range(1, n):
            term = [x * t / k for x in apply(sm, term)]
            out = [a + b for a, b in zip(out, term)]
        return out

    def dv(t):
        return apply(sm, v(t))

    m = n // 2
    cols = [dv(t) for t in ts]
    cols += [[a + eps * b for a, b in zip(v(ts[j]), dv(ts[(j + 1) % m]))] for j in range(m)]
    return [[cols[c][r] for c in range(n)] for r in range(n)]


def conjugated(lap, g, ginv, mul):
    return lambda a: mul(ginv, mul(lap(mul(g, mul(a, ginv))), g))


def lift_matrix(lap_hat, n, I, J, unit):
    """Columns: images of the units of the (J, I) block; rows: entries of the (I, J) block."""
    cols = []
    for jr in J:
        for ic in I:
            img = lap_hat(unit(jr, ic))
            cols.append([img[i][j] for i in I for j in J])
    return [[cols[c][r] for c in range(len(cols))] for r in range(len(cols))]


def sphere(n, rnd, true_inverse):
    m = n // 2
    I, J = list(range(m)), list(range(m, n))
    _, _, _, _, lap = E.sphere_lap(n)
    ts = [Fr(i + 1) for i in range(m)]
    unit = lambda r, c: E.unit(n, r, c)
    finv = lambda x: 1 / x

    # (1) eps = 0: the kernel is the diagonal, and L is entrywise multiplication by (t_i - t_j)^2
    g = hermite_basis(n, ts, Fr(0))
    lap_hat = conjugated(lap, g, inverse(g, Fr(0), Fr(1), finv), q_mul)
    for a in range(m):
        for b in range(m):
            img = lap_hat(unit(J[a], I[b]))
            for i in range(m):
                for j in range(m):
                    want = (ts[a] - ts[b]) ** 2 if (i, j) == (a, b) else 0
                    assert img[I[i]][J[j]] == want, ("eps = 0", n, a, b, i, j)

    # (2) eps != 0: full rank
    ranks = []
    for eps in (Fr(1, 101), Fr(1, 3), Fr(1), Fr(-2)):
        g = hermite_basis(n, ts, eps)
        ginv = inverse(g, Fr(0), Fr(1), finv)
        lap_hat = conjugated(lap, g, ginv, q_mul)
        rows = lift_matrix(lap_hat, n, I, J, unit)
        rk, _ = solve_square(rows, [Fr(0)] * (m * m), Fr(0), finv)
        ranks.append(rk)
        assert rk == m * m, ("sphere lift not invertible", n, eps, rk)

    # (3) one evaluation, eps = 1/101
    eps = Fr(1, 101)
    g = hermite_basis(n, ts, eps)
    ginv = inverse(g, Fr(0), Fr(1), finv)
    lap_hat = conjugated(lap, g, ginv, q_mul)
    rows = lift_matrix(lap_hat, n, I, J, unit)
    X = [[Fr(rnd.randint(-4, 4)) for _ in range(m)] for _ in range(m)]
    Y = [[Fr(rnd.randint(-4, 4)) for _ in range(m)] for _ in range(m)]
    C = E.zeros(n)
    for a in range(m):
        for b in range(m):
            C[J[a]][J[b]] = Y[a][b]
    lc = lap_hat(C)
    rhs = [X[i][j] - lc[I[i]][J[j]] for i in range(m) for j in range(m)]
    rk, sol = solve_square(rows, rhs, Fr(0), finv)
    assert rk == m * m
    S = [row[:] for row in C]
    k = 0
    for jr in J:
        for ic in I:
            S[jr][ic] = sol[k]
            k += 1
    assert all(S[i][c] == 0 for i in I for c in range(n)), "rows on I must vanish"
    assert all(S[r][j] == C[r][j] for r in range(n) for j in J), "columns on J must be those of C"
    ls = lap_hat(S)
    assert all(ls[I[i]][J[j]] == X[i][j] for i in range(m) for j in range(m)), "(iii)"
    S0 = q_mul(g, q_mul(S, ginv))                 # the same matrix in the standard basis
    W = lap(S0)
    if true_inverse:
        P = E.solve_tracefree(lap, n, W)
    else:
        tr = sum(S0[i][i] for i in range(n)) / n
        P = [[S0[r][c] - (tr if r == c else 0) for c in range(n)] for r in range(n)]
        assert E.is_zero(E.lin(lap(P), W, 1, -1)) and sum(P[i][i] for i in range(n)) == 0
    Qn = q_mul(ginv, q_mul(E.comm(P, W), g))
    XY = [[sum(X[i][k] * Y[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
    assert all(-Qn[I[i]][J[j]] == XY[i][j] for i in range(m) for j in range(m)), "product"
    return ranks


# ---------------------------------------------------------------- torus, prime field
def field_2n(N):
    p = 2 * N + 1
    while not K2.is_prime(p):
        p += 2 * N
    while p < 10 ** 6:
        p += 2 * N
        while not K2.is_prime(p):
            p += 2 * N
    for cand in range(2, p):
        z = pow(cand, (p - 1) // (2 * N), p)
        if pow(z, N, p) == p - 1 and all(pow(z, (2 * N) // f, p) != 1 for f in K2.prime_factors(2 * N)):
            return p, z
    raise AssertionError("no primitive 2N-th root")


def torus(N, rnd):
    m = N // 2
    p, zeta = field_2n(N)
    q = zeta * zeta % p

    def mul(a, b):
        bt = list(zip(*b))
        return [[sum(x * y for x, y in zip(row, col)) % p for col in bt] for row in a]

    def sub(a, b):
        return [[(x - y) % p for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]

    def comm(a, b):
        return sub(mul(a, b), mul(b, a))

    def unit(r, c):
        u = [[0] * N for _ in range(N)]
        u[r % N][c % N] = 1
        return u

    finv = lambda x: pow(x, p - 2, p)
    red = lambda x: x % p
    U = [[pow(q, i, p) if i == j else 0 for j in range(N)] for i in range(N)]
    Ui = [[pow(q, -i % N, p) if i == j else 0 for j in range(N)] for i in range(N)]
    V = [[1 if i == (j + 1) % N else 0 for j in range(N)] for i in range(N)]
    Vi = [[1 if j == (i + 1) % N else 0 for j in range(N)] for i in range(N)]

    def lap(w):                                   # the definition: two double commutators
        a = comm(U, comm(Ui, w))
        b = comm(V, comm(Vi, w))
        return [[(x + y) % p for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]

    # the note's entrywise form (3)
    w = [[rnd.randrange(p) for _ in range(N)] for _ in range(N)]
    lw = lap(w)
    for i in range(N):
        for j in range(N):
            sig = (4 - pow(q, (j - i) % N, p) - pow(q, (i - j) % N, p)) % p
            want = (sig * w[i][j] - w[(i + 1) % N][(j + 1) % N] - w[(i - 1) % N][(j - 1) % N]) % p
            assert lw[i][j] == want, "entrywise form of the torus Laplacian"

    # eigenvector of U V^{-1} with eigenvalue zeta, and its V-translates
    f0 = [pow(zeta, (2 * i - i * i) % (2 * N), p) for i in range(N)]
    uvi = mul(U, Vi)
    img = [sum(uvi[r][c] * f0[c] for c in range(N)) % p for r in range(N)]
    assert img == [zeta * x % p for x in f0], "f_0 is not an eigenvector of U V^-1"
    g = [[f0[(r - k) % N] for k in range(N)] for r in range(N)]      # column k is V^k f_0
    ginv = inverse(g, 0, 1, finv, red)
    assert mul(g, ginv) == [[1 if r == c else 0 for c in range(N)] for r in range(N)]
    lap_hat = conjugated(lap, g, ginv, mul)

    # (4) the Laplacian in the new basis
    a = [[rnd.randrange(p) for _ in range(N)] for _ in range(N)]
    la = lap_hat(a)
    for i in range(N):
        for j in range(N):
            want = (4 * a[i][j] - (1 + pow(q, (i - j) % N, p)) * a[(i - 1) % N][(j - 1) % N]
                    - (1 + pow(q, (j - i) % N, p)) * a[(i + 1) % N][(j + 1) % N]) % p
            assert la[i][j] == want, ("torus Laplacian in the new basis", N, i, j)

    # (5) interleaved sets
    I, J = list(range(0, N, 2)), list(range(1, N, 2))
    rows = lift_matrix(lap_hat, N, I, J, unit)
    rows = [[x % p for x in r] for r in rows]
    rk, _ = solve_square(rows, [0] * (m * m), 0, finv, red, 1)
    if N % 4 != 0:
        # m odd: the diagonal d = m has both coefficients zero, and on each of the other m - 1 odd
        # diagonals the cyclic system has exactly one zero eigenvalue. So the rank is (m - 1)^2.
        assert rk == (m - 1) ** 2, ("expected rank (m-1)^2 for N = 2 mod 4", N, rk)
        return rk, False
    assert rk == m * m, ("torus lift not invertible", N, rk)

    # (6) one evaluation
    X = [[rnd.randrange(p) for _ in range(m)] for _ in range(m)]
    Y = [[rnd.randrange(p) for _ in range(m)] for _ in range(m)]
    C = [[0] * N for _ in range(N)]
    for x in range(m):
        for y in range(m):
            C[J[x]][J[y]] = Y[x][y]
    lc = lap_hat(C)
    rhs = [(X[i][j] - lc[I[i]][J[j]]) % p for i in range(m) for j in range(m)]
    rk2, sol = solve_square(rows, rhs, 0, finv, red, 1)
    assert rk2 == m * m
    S = [row[:] for row in C]
    k = 0
    for jr in J:
        for ic in I:
            S[jr][ic] = sol[k] % p
            k += 1
    assert all(S[i][c] == 0 for i in I for c in range(N))
    assert all(S[r][j] == C[r][j] for r in range(N) for j in J)
    ls = lap_hat(S)
    assert all(ls[I[i]][J[j]] == X[i][j] for i in range(m) for j in range(m)), "(iii)"
    S0 = mul(g, mul(S, ginv))
    W = lap(S0)
    tr = sum(S0[i][i] for i in range(N)) * finv(N) % p
    P = [[(S0[r][c] - (tr if r == c else 0)) % p for c in range(N)] for r in range(N)]
    assert lap(P) == W and sum(P[i][i] for i in range(N)) % p == 0
    Qn = mul(ginv, mul(comm(P, W), g))
    XY = [[sum(X[i][k] * Y[k][j] for k in range(m)) % p for j in range(m)] for i in range(m)]
    assert all((-Qn[I[i]][J[j]]) % p == XY[i][j] for i in range(m) for j in range(m)), "product"
    return rk, True


def main():
    top_s = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    top_t = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    rnd = random.Random(20261202)
    for n in range(4, top_s + 1, 2):
        ranks = sphere(n, rnd, true_inverse=(n <= 6))
        m = n // 2
        print("sphere N = %d, m = %d: eps = 0 gives entrywise (t_i - t_j)^2 (kernel = diagonal); "
              "rank %d = m^2 for eps = 1/101, 1/3, 1, -2; one evaluation returns XY%s"
              % (n, m, ranks[0], " (true inverse)" if n <= 6 else ""))
    for N in range(4, top_t + 1, 2):
        rk, ok = torus(N, rnd)
        m = N // 2
        if ok:
            print("torus N = %d, m = %d: Laplacian in the eigenbasis of U V^-1 as stated; interleaved "
                  "lift has rank %d = m^2; one evaluation returns XY" % (N, m, rk))
        else:
            print("torus N = %d, m = %d: Laplacian in the eigenbasis as stated; there the interleaved "
                  "lift has rank %d = (m-1)^2 < %d (N = 2 mod 4: the standard basis is used instead)"
                  % (N, m, rk, m * m))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
