#!/usr/bin/env python3
"""Exact check: the Euler-Zeitlin vector field contains matrix multiplication.

Zeitlin's model of the 2D Euler equations: the vorticity is an N x N matrix W,
the stream matrix P solves  Lap(P) = W,  and the law of motion is  dW/dt = [P, W].
The quadratic map is  Q(W) = [Lap^{-1} W, W];  its polar (bilinear) form is
    B(X, Y) = Q(X+Y) - Q(X) - Q(Y) = [Lap^{-1}X, Y] + [Lap^{-1}Y, X].
Substituting X = Lap(A), Y = Lap(C):
    B'(A, C) = [A, Lap C] - [Lap A, C].

Claims checked here in exact rational arithmetic (no floating point):

SPHERE (Hoppe-Yau Laplacian, Lap W = sum_a [S_a,[S_a,W]], spin (N-1)/2).
  Let I, J, K be the residue classes 0, 1, 2 mod 3 of {0..N-1}.  For A supported
  on rows I / columns J and C on rows J / columns K, the (I,K) block of B'(A,C) is
        2 (m_i - m_k) * (A D C)_{ik},     D = diag(m_j),  m_i = i - (N-1)/2.
  So one evaluation of B' returns the matrix product (A D) C up to fixed nonzero
  scalings: the tensor <|I|,|J|,|K|> is a restriction of the polar tensor of Q.

TORUS (nearest-neighbour "fuzzy torus" Laplacian: a multiplier depending on the
  diagonal offset plus the two unit shifts along diagonals).  With I, J, K the
  classes 2, 0, 1 mod 3, A on (I, J) and C on (J+1, K+1), the (I,K) block of
  B'(A,C) is exactly  c * sum_j A_{ij} C_{j+1,k+1}  -- a plain matrix product up to
  the coefficient c of the two shifts.  The note's Laplacian has c = -1, so the
  block is minus the product there; c = +1 is checked as well.  The identity does
  not depend on the multiplier, so it is checked with random rational multipliers.

Each claim is verified on every pair of basis matrices, which (both sides being
bilinear) proves it for that N.  Also checked: the su(2) relations, the spectrum
of the sphere Laplacian on small N, and the full pipeline through Lap^{-1}.
"""
from fractions import Fraction as Fr
import random
import sys


def zeros(n):
    return [[Fr(0)] * n for _ in range(n)]


def mul(a, b):
    n = len(a)
    c = zeros(n)
    for i in range(n):
        ai, ci = a[i], c[i]
        for l in range(n):
            x = ai[l]
            if x:
                bl = b[l]
                for j in range(n):
                    y = bl[j]
                    if y:
                        ci[j] += x * y
    return c


def lin(a, b, ca=1, cb=1):
    n = len(a)
    return [[ca * a[i][j] + cb * b[i][j] for j in range(n)] for i in range(n)]


def comm(a, b):
    return lin(mul(a, b), mul(b, a), 1, -1)


def unit(n, i, j):
    e = zeros(n)
    e[i][j] = Fr(1)
    return e


def is_zero(a):
    return all(x == 0 for row in a for x in row)


# ---------------------------------------------------------------- sphere
def su2(n):
    """Spin (n-1)/2 in a rational basis: S+ e_i = e_{i+1}, S- e_i = i(n-i) e_{i-1}."""
    s = Fr(n - 1, 2)
    m = [i - s for i in range(n)]
    s3, sp, sm = zeros(n), zeros(n), zeros(n)
    for i in range(n):
        s3[i][i] = m[i]
        if i + 1 < n:
            sp[i + 1][i] = Fr(1)
        if i >= 1:
            sm[i - 1][i] = Fr(i * (n - i))
    return m, s3, sp, sm


def sphere_lap(n):
    m, s3, sp, sm = su2(n)

    def lap(w):
        t3 = comm(s3, comm(s3, w))
        tpm = comm(sp, comm(sm, w))
        tmp = comm(sm, comm(sp, w))
        return lin(t3, lin(tpm, tmp), 1, Fr(1, 2))

    return m, s3, sp, sm, lap


def check_sphere(n):
    m, s3, sp, sm, lap = sphere_lap(n)
    # su(2) relations
    assert comm(s3, sp) == sp
    assert comm(s3, sm) == lin(sm, sm, -1, 0)
    assert comm(sp, sm) == lin(s3, s3, 2, 0)
    # Laplacian: kills the identity, eigenvalue l(l+1) on (S+)^l
    ident = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    assert is_zero(lap(ident))
    p = sp
    for l in range(1, min(n, 5)):
        assert lap(p) == lin(p, p, l * (l + 1), 0), (n, l)
        p = mul(p, sp)
    I = [i for i in range(n) if i % 3 == 0]
    J = [i for i in range(n) if i % 3 == 1]
    K = [i for i in range(n) if i % 3 == 2]
    pairs = 0
    for i in I:
        for j in J:
            la = None
            a = unit(n, i, j)
            la = lap(a)
            for j2 in J:
                for k in K:
                    c = unit(n, j2, k)
                    bp = lin(comm(a, lap(c)), comm(la, c), 1, -1)
                    for i2 in I:
                        for k2 in K:
                            want = Fr(0)
                            if j == j2 and i2 == i and k2 == k:
                                want = 2 * (m[i] - m[k]) * m[j]
                            assert bp[i2][k2] == want, (n, i, j, j2, k, i2, k2)
                    pairs += 1
    return len(I), len(J), len(K), pairs


def solve_tracefree(lap, n, w):
    """Solve Lap(P) = W with trace(P) = 0 by exact Gaussian elimination."""
    nn = n * n
    cols = []
    for idx in range(nn):
        e = unit(n, idx // n, idx % n)
        le = lap(e)
        cols.append([le[r // n][r % n] for r in range(nn)])
    rows = [[cols[c][r] for c in range(nn)] + [w[r // n][r % n]] for r in range(nn)]
    rows.append([Fr(int(c // n == c % n)) for c in range(nn)] + [Fr(0)])
    piv_cols = []
    r = 0
    for c in range(nn):
        pr = next((q for q in range(r, len(rows)) if rows[q][c] != 0), None)
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for q in range(len(rows)):
            if q != r and rows[q][c] != 0:
                f = rows[q][c]
                rows[q] = [x - f * y for x, y in zip(rows[q], rows[r])]
        piv_cols.append(c)
        r += 1
    assert len(piv_cols) == nn, "Laplacian + trace constraint must have full rank"
    for q in range(r, len(rows)):
        assert rows[q][nn] == 0, "inconsistent system (W not in the range)"
    sol = [Fr(0)] * nn
    for q, c in enumerate(piv_cols):
        sol[c] = rows[q][nn]
    return [[sol[i * n + j] for j in range(n)] for i in range(n)]


def check_sphere_pipeline(n, seed):
    """Q(X+Y)-Q(X)-Q(Y) through the true inverse Laplacian returns the product."""
    rnd = random.Random(seed)
    m, s3, sp, sm, lap = sphere_lap(n)
    I = [i for i in range(n) if i % 3 == 0]
    J = [i for i in range(n) if i % 3 == 1 and m[i] != 0]
    K = [i for i in range(n) if i % 3 == 2]
    x = {(i, j): Fr(rnd.randint(-9, 9)) for i in I for j in J}
    y = {(j, k): Fr(rnd.randint(-9, 9)) for j in J for k in K}
    a, c = zeros(n), zeros(n)
    for (i, j), v in x.items():
        a[i][j] = v / m[j]  # A = X D^{-1}
    for (j, k), v in y.items():
        c[j][k] = v

    def q(w):
        return comm(solve_tracefree(lap, n, w), w)

    big_x, big_y = lap(a), lap(c)
    polar = lin(q(lin(big_x, big_y)), lin(q(big_x), q(big_y)), 1, -1)
    for i in I:
        for k in K:
            prod = sum(x[(i, j)] * y[(j, k)] for j in J)
            assert polar[i][k] == 2 * (m[i] - m[k]) * prod, (n, i, k)
    return len(I), len(J), len(K)


# ----------------------------------------------------------------- torus
def check_torus(n, seed, shift=-1):
    """shift is the coefficient of the two unit shifts; the note's Laplacian has -1."""
    assert n % 3 == 0 and shift in (1, -1)
    rnd = random.Random(seed)
    sigma = [Fr(rnd.randint(-20, 20), rnd.randint(1, 7)) for _ in range(n)]

    def lap(w):
        out = zeros(n)
        for i in range(n):
            for j in range(n):
                out[i][j] = (
                    sigma[(j - i) % n] * w[i][j]
                    + shift * w[(i + 1) % n][(j + 1) % n]
                    + shift * w[(i - 1) % n][(j - 1) % n]
                )
        return out

    I = [i for i in range(n) if i % 3 == 2]
    J = [i for i in range(n) if i % 3 == 0]
    K = [i for i in range(n) if i % 3 == 1]
    pairs = 0
    for i in I:
        for j in J:
            a = unit(n, i, j)
            la = lap(a)
            for j2 in J:
                for k in K:
                    c = unit(n, (j2 + 1) % n, (k + 1) % n)
                    bp = lin(comm(a, lap(c)), comm(la, c), 1, -1)
                    for i2 in I:
                        for k2 in K:
                            want = Fr(shift * int(j == j2 and i2 == i and k2 == k))
                            assert bp[i2][k2] == want, (n, i, j, j2, k, i2, k2)
                    pairs += 1
    return len(I), len(J), len(K), pairs


# ------------------------------------------------ axisymmetric 3D model
def check_axisymmetric(n, seed):
    """Modin-Preston model (Nonlinearity 38 (2025) 025008, eq. (25)), with W = Lap P:
        dW/dt = -[P, W + B],   dB/dt = -[P, B],   P = Lap^{-1} W   (the factor 1/hbar dropped).
    F(W, B) is quadratic.  Claim: the second component of its polar form, evaluated at
    (Lap P, 0) and (0, B), is -[P, B]; with P = A in the top-right block and B = C in the
    bottom-left block, its top-left block is -(A C).  So the floor(n/2)-square matrix product
    is a restriction of the polar form of F, for any Laplacian invertible on trace-free
    matrices.  Checked here through the true inverse of the sphere Laplacian.
    Also checked: the first component at B = 0 is the 2D field, and enstrophy -tr(W^2) is
    not conserved once B != 0 (its derivative 2 tr(W [P, W + B]) is non-zero)."""
    rnd = random.Random(seed)
    m_, s3, sp, sm, lap = sphere_lap(n)
    h = n // 2
    a = [[Fr(rnd.randint(-9, 9)) for _ in range(h)] for _ in range(h)]
    c = [[Fr(rnd.randint(-9, 9)) for _ in range(h)] for _ in range(h)]
    p, b = zeros(n), zeros(n)
    for i in range(h):
        for j in range(h):
            p[i][h + j] = a[i][j]  # top-right block, trace-free
            b[h + i][j] = c[i][j]  # bottom-left block

    def field(w, bb):
        pp = solve_tracefree(lap, n, w)
        wb = lin(w, bb)
        return lin(comm(pp, wb), zeros(n), -1, 0), lin(comm(pp, bb), zeros(n), -1, 0)

    w1 = lap(p)
    z = zeros(n)
    f_sum = field(w1, b)
    f_1 = field(w1, z)
    f_2 = field(z, b)
    polar2 = lin(lin(f_sum[1], f_1[1], 1, -1), f_2[1], 1, -1)
    assert polar2 == lin(comm(p, b), zeros(n), -1, 0)
    for i in range(h):
        for k in range(h):
            assert polar2[i][k] == -sum(a[i][j] * c[j][k] for j in range(h)), (n, i, k)
    # B = 0 reduces to the two-dimensional field -[P, W]
    assert f_1[0] == lin(comm(p, w1), zeros(n), -1, 0) and is_zero(f_1[1])
    # enstrophy is not conserved with swirl: d/dt tr(W^2) = 2 tr(W dW/dt)
    wdot = f_sum[0]
    ww = mul(w1, wdot)
    d_enstrophy = 2 * sum(ww[i][i] for i in range(n))
    ww0 = mul(w1, f_1[0])
    assert sum(ww0[i][i] for i in range(n)) == 0  # conserved without swirl
    return h, d_enstrophy


def check_axisymmetric_real(m, seed):
    """The same product at a physical state, with no polar form (three blocks, n = 3m).
    P12 = A, P21 = -A^T, B23 = C, B32 = -C^T, zero elsewhere: P and B are real skew, so
    (Lap P, B) is an admissible state, and block (1,3) of [P, B] is A C.  With two blocks,
    skew states give A C - (A C)^T instead, which is why three are needed."""
    rnd = random.Random(seed)
    n = 3 * m
    a = [[Fr(rnd.randint(-9, 9)) for _ in range(m)] for _ in range(m)]
    c = [[Fr(rnd.randint(-9, 9)) for _ in range(m)] for _ in range(m)]
    p, b = zeros(n), zeros(n)
    p2, b2 = zeros(2 * m), zeros(2 * m)
    for i in range(m):
        for j in range(m):
            p[i][m + j], p[m + j][i] = a[i][j], -a[i][j]
            b[m + i][2 * m + j], b[2 * m + j][m + i] = c[i][j], -c[i][j]
            p2[i][m + j], p2[m + j][i] = a[i][j], -a[i][j]
            b2[m + i][j], b2[j][m + i] = c[i][j], -c[i][j]
    assert all(p[i][j] == -p[j][i] and b[i][j] == -b[j][i] for i in range(n) for j in range(n))
    ac = [[sum(a[i][l] * c[l][j] for l in range(m)) for j in range(m)] for i in range(m)]
    pb = comm(p, b)
    assert all(pb[i][2 * m + j] == ac[i][j] for i in range(m) for j in range(m))
    pb2 = comm(p2, b2)
    assert all(pb2[i][j] == ac[i][j] - ac[j][i] for i in range(m) for j in range(m))
    assert any(pb2[i][j] != ac[i][j] for i in range(m) for j in range(m))
    return n


def check_axisymmetric_phase(m, seed):
    """Two blocks at a physical (skew-Hermitian) state, n = 2m, z = 1 + i.
    P12 = A, P21 = -A^T (real skew);  B12 = -conj(z) C^T, B21 = z C (skew-Hermitian).
    Block (1,1) of [P, B] is Z = z AC - conj(z) (AC)^T, so AC = (Re Z + Im Z) / 2.
    Real and imaginary parts are carried as two rational matrices."""
    rnd = random.Random(seed)
    n = 2 * m
    a = [[Fr(rnd.randint(-9, 9)) for _ in range(m)] for _ in range(m)]
    c = [[Fr(rnd.randint(-9, 9)) for _ in range(m)] for _ in range(m)]
    p, b_re, b_im = zeros(n), zeros(n), zeros(n)
    for i in range(m):
        for j in range(m):
            p[i][m + j], p[m + j][i] = a[i][j], -a[i][j]
            # z C = C + iC in block (2,1);  -conj(z) C^T = -C^T + i C^T in block (1,2)
            b_re[m + i][j], b_im[m + i][j] = c[i][j], c[i][j]
            b_re[j][m + i], b_im[j][m + i] = -c[i][j], c[i][j]
    # P real skew; B skew-Hermitian: real part skew, imaginary part symmetric
    assert all(p[i][j] == -p[j][i] for i in range(n) for j in range(n))
    assert all(b_re[i][j] == -b_re[j][i] and b_im[i][j] == b_im[j][i]
               for i in range(n) for j in range(n))
    ac = [[sum(a[i][l] * c[l][j] for l in range(m)) for j in range(m)] for i in range(m)]
    z_re, z_im = comm(p, b_re), comm(p, b_im)
    for i in range(m):
        for j in range(m):
            assert z_re[i][j] == ac[i][j] - ac[j][i]
            assert z_im[i][j] == ac[i][j] + ac[j][i]
            assert (z_re[i][j] + z_im[i][j]) / 2 == ac[i][j]
    return n


def check_liouville(n, seed):
    """The bracket merges no two histories: Q(W) = [Lap^{-1} W, W] has zero divergence on
    trace-free matrices, and so has the axisymmetric field.  Friction -nu Lap W has divergence
    -nu trace(Lap) = -nu sum_{l=1}^{n-1} (2l+1) l (l+1).  The divergence is the trace of the
    Jacobian, taken over the basis E_ij (i != j), H_i = E_ii - E_nn."""
    rnd = random.Random(seed)
    m_, s3, sp, sm, lap = sphere_lap(n)
    w = [[Fr(rnd.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
    w[n - 1][n - 1] -= sum(w[i][i] for i in range(n))
    b = [[Fr(rnd.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
    p = solve_tracefree(lap, n, w)
    basis = [(unit(n, i, j), (i, j)) for i in range(n) for j in range(n) if i != j]
    for i in range(n - 1):
        hmat = unit(n, i, i)
        hmat[n - 1][n - 1] = Fr(-1)
        basis.append((hmat, (i, i)))
    div_q = div_axi = tr_lap = Fr(0)
    for v, (i, j) in basis:
        pv = solve_tracefree(lap, n, v)
        div_q += lin(comm(pv, w), comm(p, v))[i][j]
        div_axi += lin(comm(pv, lin(w, b)), comm(p, v), -1, -1)[i][j]
        tr_lap += lap(v)[i][j]
    for i in range(n):
        for j in range(n):
            div_axi -= comm(p, unit(n, i, j))[i][j]
    assert div_q == 0 and div_axi == 0, (n, div_q, div_axi)
    assert tr_lap == sum((2 * l + 1) * l * (l + 1) for l in range(1, n))
    return tr_lap


def main():
    for m in range(2, 6):
        n = check_axisymmetric_real(m, 60 + m)
        print(f"axisym  N={n:2d}: real skew state returns the <{m},{m},{m}> product in block (1,3)"
              f" of [P,B]; two blocks give AC - (AC)^T")
    for m in range(2, 7):
        n = check_axisymmetric_phase(m, 80 + m)
        print(f"axisym  N={n:2d}: skew-Hermitian state with phase 1+i returns the <{m},{m},{m}> product"
              f" from block (1,1) of [P,B] (two blocks)")
    for n in range(3, 6):
        t = check_liouville(n, 70 + n)
        print(f"volume  N={n:2d}: div [Lap^-1 W, W] = 0, div of the axisymmetric field = 0,"
              f" div of friction = -nu * {t}")
    for n in range(4, 9):
        h, de = check_axisymmetric(n, 40 + n)
        print(f"axisym  N={n:2d}: <{h},{h},{h}> product in the swirl term of the polar form;"
              f" d/dt tr(W^2) = {de} with swirl (0 without)")
    for n in range(3, 13):
        a, b, c, pairs = check_sphere(n)
        print(f"sphere  N={n:2d}: <{a},{b},{c}> embedded exactly; {pairs} basis pairs checked")
    for n, seed in ((6, 1), (7, 2), (8, 3)):
        a, b, c = check_sphere_pipeline(n, seed)
        print(f"sphere  N={n:2d}: full pipeline through Lap^-1 returns the <{a},{b},{c}> product")
    for n, seed in ((6, 11), (9, 12), (12, 13)):
        for shift in (-1, 1):
            a, b, c, pairs = check_torus(n, seed, shift)
            print(
                f"torus   N={n:2d}: <{a},{b},{c}> embedded exactly with shift coefficient "
                f"{shift:+d} (block = {shift:+d} * product); {pairs} basis pairs checked"
            )
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
