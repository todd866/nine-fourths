#!/usr/bin/env python3
"""Exact symbolic check for the Modin-Viviani isospectral midpoint fixed-point scheme.

Verifies in exact algebraic arithmetic in scalars (t, h) for N in {3, 4, 5} with both:
  (a) the torus double-commutator Laplacian (eq. laptorus), and
  (b) the Hoppe-Yau sphere Laplacian (eq. lapsphere),
and random small-integer trace-free matrices W that replacing W by t*W and running
k in {0, 1, 2} fixed-point iterations of

    Wtilde^{j+1} = W_n + (h/2) * [Ptilde^j, Wtilde^j] + (h^2/4) * Ptilde^j Wtilde^j Ptilde^j,
    W_{n+1}      = (I + (h/2) * Ptilde^k) Wtilde^k (I - (h/2) * Ptilde^k),

where Ptilde = Delta^{-1} Wtilde on the trace-free subspace, satisfies:
  - coeff(t^1 h^0) == W,
  - coeff(t^1 h^1) == 0,
  - coeff(t^2 h^1) == (1/2) * Q_N(W) for k = 0, and
  - coeff(t^2 h^1) == Q_N(W) for k = 1, 2, where Q_N(W) = [Delta^{-1} W, W].
"""

import random
import sympy as sp


def is_zero_expr(e, label=""):
    if e == 0:
        return True, "exact"
    s = sp.simplify(sp.expand_complex(sp.radsimp(e)))
    if s == 0:
        return True, "exact"
    val = abs(sp.N(e, 60))
    if val < sp.Float("1e-45"):
        return True, "60-digit(<1e-45)"
    raise AssertionError(f"{label} nonzero: exact={s}, |N(.,60)|={val}")


def is_zero_matrix(M, label=""):
    methods = set()
    for i in range(M.rows):
        for j in range(M.cols):
            _, m = is_zero_expr(M[i, j], label=f"{label}[{i},{j}]")
            methods.add(m)
    return "exact" if methods == {"exact"} else "+".join(sorted(methods))


def torus_laplacian(N, M):
    if N == 3:
        sig = [sp.Integer(2), sp.Integer(5), sp.Integer(5)]
    elif N == 4:
        sig = [sp.Integer(2), sp.Integer(4), sp.Integer(6), sp.Integer(4)]
    elif N == 5:
        c1 = (sp.sqrt(5) - 1) / 4
        c2 = (-sp.sqrt(5) - 1) / 4
        sig = [sp.Integer(2), 4 - 2 * c1, 4 - 2 * c2, 4 - 2 * c2, 4 - 2 * c1]
    else:
        sig = [sp.expand(4 - 2 * sp.cos(2 * sp.pi * d / N)) for d in range(N)]
    out = sp.zeros(N, N)
    for i in range(N):
        for j in range(N):
            d = (j - i) % N
            out[i, j] = sig[d] * M[i, j] - M[(i + 1) % N, (j + 1) % N] - M[(i - 1) % N, (j - 1) % N]
    return out


def sphere_laplacian(N, M):
    s = sp.Rational(N - 1, 2)
    S3 = sp.diag(*[sp.Rational(i) - s for i in range(N)])
    Sp = sp.zeros(N, N)
    for i in range(N - 1):
        Sp[i + 1, i] = sp.sqrt(sp.Integer((i + 1) * (N - 1 - i)))
    Sm = Sp.T
    assert Sp * Sm - Sm * Sp == 2 * S3
    assert S3 * Sp - Sp * S3 == Sp
    assert S3 * Sm - Sm * S3 == -Sm
    S1 = (Sp + Sm) / 2
    S2 = (Sp - Sm) / (2 * sp.I)

    def ad(S, X):
        return S * X - X * S

    return (ad(S1, ad(S1, M)) + ad(S2, ad(S2, M)) + ad(S3, ad(S3, M))).applyfunc(sp.expand)


def make_torus_inverse(N):
    if N == 3:
        sig = [sp.Integer(2), sp.Integer(5), sp.Integer(5)]
    elif N == 4:
        sig = [sp.Integer(2), sp.Integer(4), sp.Integer(6), sp.Integer(4)]
    elif N == 5:
        c1 = (sp.sqrt(5) - 1) / 4
        c2 = (-sp.sqrt(5) - 1) / 4
        sig = [sp.Integer(2), 4 - 2 * c1, 4 - 2 * c2, 4 - 2 * c2, 4 - 2 * c1]
    else:
        sig = [sp.expand(4 - 2 * sp.cos(2 * sp.pi * d / N)) for d in range(N)]

    blocks = {}
    basis0 = []
    for a in range(N - 1):
        E = sp.zeros(N, N)
        E[a, a] = 1
        E[N - 1, N - 1] = -1
        basis0.append(E)
    cols0 = []
    for bmat in basis0:
        L = sp.zeros(N, N)
        for i in range(N):
            L[i, i] = sig[0] * bmat[i, i] - bmat[(i + 1) % N, (i + 1) % N] - bmat[(i - 1) % N, (i - 1) % N]
        cols0.append(sp.Matrix([L[a, a] for a in range(N - 1)]))
    blocks[0] = ([(a, a) for a in range(N - 1)], basis0, sp.Matrix.hstack(*cols0).inv().applyfunc(sp.radsimp))

    for d in range(1, N):
        idx = [(i, (i + d) % N) for i in range(N)]
        Bmat = sp.zeros(N, N)
        for i in range(N):
            Bmat[i, i] = sig[d]
            Bmat[i, (i + 1) % N] = -1
            Bmat[i, (i - 1) % N] = -1
        basis_d = []
        for (a, b) in idx:
            E = sp.zeros(N, N)
            E[a, b] = 1
            basis_d.append(E)
        blocks[d] = (idx, basis_d, sp.Matrix(Bmat.inv()).applyfunc(lambda x: sp.simplify(sp.radsimp(x))))

    def inv_lap(M):
        Mtf = M - (sp.trace(M) / N) * sp.eye(N)
        out = sp.zeros(N, N)
        for _, (idx, basis, invB) in blocks.items():
            vec = sp.Matrix([Mtf[a, b] for (a, b) in idx])
            coords = invB * vec
            for ci, bi in zip(coords, basis):
                if ci != 0:
                    out += sp.expand(ci) * bi
        return out

    return inv_lap


def make_sphere_inverse(N):
    block_invs = {}
    for k in range(-(N - 1), N):
        indices = [(a, a + k) for a in range(N) if 0 <= a + k < N]
        if k != 0:
            basis = []
            for a, b in indices:
                E = sp.zeros(N, N)
                E[a, b] = 1
                basis.append(E)
            cols = []
            for bmat in basis:
                L = sphere_laplacian(N, bmat)
                cols.append(sp.Matrix([L[a, b] for (a, b) in indices]))
            B = sp.Matrix.hstack(*cols)
            block_invs[k] = (indices, basis, sp.Matrix(B.inv()).applyfunc(lambda x: sp.simplify(sp.radsimp(x))))
        else:
            basis = []
            for a in range(N - 1):
                E = sp.zeros(N, N)
                E[a, a] = 1
                E[N - 1, N - 1] = -1
                basis.append(E)
            cols = []
            for bmat in basis:
                L = sphere_laplacian(N, bmat)
                cols.append(sp.Matrix([L[a, a] for a in range(N - 1)]))
            B = sp.Matrix.hstack(*cols)
            block_invs[0] = ([(a, a) for a in range(N - 1)], basis, sp.Matrix(B.inv()).applyfunc(lambda x: sp.simplify(sp.radsimp(x))))

    def inv_lap(M):
        Mtf = M - (sp.trace(M) / N) * sp.eye(N)
        out = sp.zeros(N, N)
        for _, (idx, basis, invB) in block_invs.items():
            vec = sp.Matrix([Mtf[a, b] for (a, b) in idx])
            coords = invB * vec
            for ci, bi in zip(coords, basis):
                if ci != 0:
                    out += sp.expand(ci) * bi
        return out

    return inv_lap


def verify_model(label, N, lap_fn, inv_lap, rng):
    """Represent matrices as bivariate series M(t, h) = sum_{(a,b) in S} M_{a,b} t^a h^b
    for (a, b) in {(1,0), (1,1), (2,0), (2,1)} so each step needs only ordinary N x N matrix multiplies!"""
    W_num = sp.Matrix(N, N, lambda i, j: sp.Integer(rng.randint(-2, 2)))
    W_num[N - 1, N - 1] -= sp.trace(W_num)
    assert sp.trace(W_num) == 0

    P0 = inv_lap(W_num).applyfunc(sp.radsimp)
    inv_mode = is_zero_matrix(lap_fn(N, P0) - W_num, f"{label} N={N} inverse")
    tr_mode = is_zero_expr(sp.trace(P0), f"{label} N={N} trace(P0)")[1]

    Q_expected = (P0 * W_num - W_num * P0).applyfunc(sp.radsimp)
    assert any(Q_expected[i, j] != 0 for i in range(N) for j in range(N))

    Z = sp.zeros(N, N)
    keys = [(1, 0), (1, 1), (2, 0), (2, 1)]

    def s_add(A, B):
        return {k: (A[k] + B[k]) for k in keys}

    def s_sub(A, B):
        return {k: (A[k] - B[k]) for k in keys}

    def s_scale(c, A):
        return {k: c * A[k] for k in keys}

    def s_mul(A, B):
        # Product truncated to t <= 2, h <= 1 (every factor has t >= 1, so only t^1 * t^1 = t^2 contributes!)
        out = {k: Z for k in keys}
        out[(2, 0)] = A[(1, 0)] * B[(1, 0)]
        out[(2, 1)] = A[(1, 0)] * B[(1, 1)] + A[(1, 1)] * B[(1, 0)]
        return {k: out[k].applyfunc(sp.expand) for k in keys}

    def s_mul_h(A):
        out = {k: Z for k in keys}
        out[(1, 1)] = A[(1, 0)]
        out[(2, 1)] = A[(2, 0)]
        return out

    def s_inv_lap(A):
        return {k: (inv_lap(A[k]).applyfunc(sp.expand) if A[k] != Z else Z) for k in keys}

    W_in = {(1, 0): W_num, (1, 1): Z, (2, 0): Z, (2, 1): Z}
    checks_used = {inv_mode, tr_mode}

    for k in (0, 1, 2):
        Wtilde = W_in
        for _ in range(k):
            Ptilde = s_inv_lap(Wtilde)
            comm = s_sub(s_mul(Ptilde, Wtilde), s_mul(Wtilde, Ptilde))
            # Note h^2 * (Ptilde * Wtilde * Ptilde) has t >= 3 and h >= 2, both above truncation (t<=2, h<=1),
            # yet include exact series check by noting t-degree of Ptilde*Wtilde*Ptilde is >= 3 so 0 in (t<=2, h<=1)!
            Wtilde = s_add(W_in, s_mul_h(s_scale(sp.Rational(1, 2), comm)))

        Ptilde = s_inv_lap(Wtilde)
        # (I + h/2 Ptilde) Wtilde (I - h/2 Ptilde) = Wtilde + (h/2)[Ptilde, Wtilde] - (h^2/4) Ptilde Wtilde Ptilde
        comm_final = s_sub(s_mul(Ptilde, Wtilde), s_mul(Wtilde, Ptilde))
        W_next = s_add(Wtilde, s_mul_h(s_scale(sp.Rational(1, 2), comm_final)))

        checks_used.add(is_zero_matrix(W_next[(1, 0)] - W_num, f"{label} N={N} k={k} t1h0"))
        checks_used.add(is_zero_matrix(W_next[(1, 1)], f"{label} N={N} k={k} t1h1"))
        expected_q = sp.Rational(1, 2) * Q_expected if k == 0 else Q_expected
        checks_used.add(is_zero_matrix(W_next[(2, 1)] - expected_q, f"{label} N={N} k={k} t2h1"))

    mode_str = ", ".join(sorted(checks_used))
    print(f"PASS: {label} N={N}: t^1 h^0=W, t^1 h^1=0, t^2 h^1=(1/2)Q_N (k=0) and Q_N (k=1,2) [verified: {mode_str}]")


def main():
    rng = random.Random(20261203)
    for N in (3, 4, 5):
        verify_model("torus_double_commutator", N, torus_laplacian, make_torus_inverse(N), rng)
        verify_model("sphere_hoppe_yau", N, sphere_laplacian, make_sphere_inverse(N), rng)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
