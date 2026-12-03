#!/usr/bin/env python3
"""Exact check: the matrix product inside Zeitlin's ORIGINAL torus fluid (symbol a^2 + b^2).

Setting.  N x N matrices, q a primitive N-th root of unity, U = diag(1, q, .., q^(N-1)),
V e_i = e_(i+1).  The basis matrix U^a V^b sits on the diagonal "row - column = b" with
entries q^(a i).  Zeitlin's torus Laplacian multiplies U^a V^b by a^2 + b^2, with a and b
taken as centred integers (-N/2 <= a < N/2).  Along diagonal b it is therefore a circulant
operator with kernel
        K_b(d) = (1/N) sum_a (a^2 + b^2) q^(a d),
which is NOT local (it has non-zero entries beyond the nearest neighbours), unlike the
nearest-neighbour Laplacian of verify_embedding.py.  The quadratic map is Q(W) = [Lap^-1 W, W].

Claim (Theorem A for this Laplacian).  Let m = floor(N/3) and let I, J be disjoint sets of
m indices.  Then there is a linear map X -> A(X) on m x m matrices with
        rows I of A are zero,   columns J of A are zero,   (Lap A)[I, J] = X.          (1)
Given (1), with C carrying an m x m matrix Y on J x J and S = C + A(X - (Lap C)[I, J]):
        -( Q(Lap S) )[I, J] = X Y,
one evaluation of the quadratic map at a linearly encoded state.  (Reason: rows I of S are
zero and its columns J are those of C, so [S, Lap S][I, J] = -(Lap S)[I, J] C[J, J].)

What is checked, for every N in the range, in exact arithmetic over a prime field F_p
with p = 1 (mod N) and p > N^2 (so q exists and no symbol a^2 + b^2 vanishes mod p):

  rank    (1) is solvable for every X: for each diagonal b, the matrix of
          (unknown entries of A on diagonal b, outside rows I and columns J)
              -> (entries of Lap A on diagonal b inside I x J)
          has full row rank.  All entries lie in Z[q, 1/N]; a minor that is non-zero mod p
          is non-zero over C.  So full rank here PROVES the claim for that N over C.
  guard   the kernel has a non-zero entry at distance 2 or more along a diagonal (for
          N >= 4), so this is the non-local a^2 + b^2 operator and not the nearest-neighbour
          one.
  kernel  the kernel form of Lap agrees with the Fourier form on random matrices.
  polar   for N <= 12 and every pair of matrix units X, Y:  -B_Q(Lap A(X), Lap C(Y))[I, J]
          = X Y, with B_Q(X', Y') = [Lap^-1 X', Y'] + [Lap^-1 Y', X'] through the true inverse.
  single  for every N and random X, Y:  -(Q(Lap S))[I, J] = X Y through the true inverse.

Three choices of (I, J) are run: two consecutive blocks, the residue classes 0 and 1
mod 3, and a seeded random disjoint pair.  The script also reports, for consecutive
blocks, the largest m <= N/2 at which the rank test still passes (an observation only:
the proof in the note covers m <= N/3).
"""
import random
import sys


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def prime_factors(n):
    out, i = [], 2
    while i * i <= n:
        if n % i == 0:
            out.append(i)
            while n % i == 0:
                n //= i
        i += 1
    if n > 1:
        out.append(n)
    return out


def field_for(N):
    """Smallest prime p = 1 (mod N) with p > N^2, and an element of order exactly N."""
    p = N * N + 1
    while not is_prime(p):
        p += N
    fac = prime_factors(N)
    for x in range(2, p):
        g = pow(x, (p - 1) // N, p)
        if all(pow(g, N // r, p) != 1 for r in fac):
            return p, g
    raise AssertionError("no root of unity found")


class Torus:
    def __init__(self, N):
        self.N = N
        self.p, self.g = field_for(N)
        p, g = self.p, self.g
        self.invN = pow(N, p - 2, p)
        self.pw = [pow(g, e, p) for e in range(N)]
        cen = lambda a: ((a + N // 2) % N) - N // 2
        self.sym = [[(cen(a) ** 2 + cen(b) ** 2) % p for b in range(N)] for a in range(N)]
        # kernel along diagonal b:  K[b][d] = (1/N) sum_a sym(a, b) g^(a d)
        self.K = [[self.invN * sum(self.sym[a][b] * self.pw[(a * d) % N] for a in range(N)) % p
                   for d in range(N)] for b in range(N)]

    # ---- the Laplacian, two independent forms -------------------------------------
    def lap_kernel(self, A):
        N, p, K = self.N, self.p, self.K
        out = [[0] * N for _ in range(N)]
        for b in range(N):
            Kb = K[b]
            col = [A[i][(i - b) % N] for i in range(N)]
            for i in range(N):
                out[i][(i - b) % N] = sum(Kb[(i - i2) % N] * col[i2] for i2 in range(N)) % p
        return out

    def _fourier(self, A, mult):
        """Multiply the U^a V^b component of A by mult(a, b)."""
        N, p, pw, invN = self.N, self.p, self.pw, self.invN
        out = [[0] * N for _ in range(N)]
        for b in range(N):
            col = [A[i][(i - b) % N] for i in range(N)]
            coef = [invN * sum(col[i] * pw[(-a * i) % N] for i in range(N)) % p for a in range(N)]
            coef = [mult(a, b, coef[a]) for a in range(N)]
            for i in range(N):
                out[i][(i - b) % N] = sum(coef[a] * pw[(a * i) % N] for a in range(N)) % p
        return out

    def lap(self, A):
        return self._fourier(A, lambda a, b, c: self.sym[a][b] * c % self.p)

    def lap_inv(self, W):
        p = self.p

        def mult(a, b, c):
            if a == 0 and b == 0:
                assert c == 0, "Lap^-1 needs a trace-free argument"
                return 0
            return pow(self.sym[a][b], p - 2, p) * c % p

        return self._fourier(W, mult)

    # ---- matrix helpers --------------------------------------------------------------
    def mul(self, A, B):
        N, p = self.N, self.p
        Bt = list(zip(*B))
        return [[sum(x * y for x, y in zip(row, col)) % p for col in Bt] for row in A]

    def sub(self, A, B):
        p = self.p
        return [[(x - y) % p for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]

    def add(self, A, B):
        p = self.p
        return [[(x + y) % p for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]

    def comm(self, A, B):
        return self.sub(self.mul(A, B), self.mul(B, A))

    def Q(self, W):
        return self.comm(self.lap_inv(W), W)


def row_reduce(rows, p):
    """Reduced row echelon form mod p of an augmented system; returns (rows, pivot columns)."""
    rows = [r[:] for r in rows]
    piv, r = [], 0
    ncols = len(rows[0]) if rows else 0
    for c in range(ncols):
        pr = next((k for k in range(r, len(rows)) if rows[k][c] % p), None)
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for k in range(len(rows)):
            if k != r and rows[k][c] % p:
                f = rows[k][c]
                rows[k] = [(x - f * y) % p for x, y in zip(rows[k], rows[r])]
        piv.append(c)
        r += 1
        if r == len(rows):
            break
    return rows, piv


class Lift:
    """The linear map X -> A(X) of (1), built diagonal by diagonal."""

    def __init__(self, T, I, J):
        self.T, self.I, self.J = T, I, J
        N, p = T.N, T.p
        Iset, Jset = set(I), set(J)
        assert not (Iset & Jset) and len(I) == len(J)
        self.systems = []
        self.full_rank = True
        for b in range(N):
            S_b = [i for i in I if (i - b) % N in Jset]          # equations: (Lap A)[i, i-b]
            F_b = [i for i in range(N) if i not in Iset and (i - b) % N not in Jset]  # unknowns
            if not S_b:
                continue
            M = [[T.K[b][(i - i2) % N] for i2 in F_b] for i in S_b]
            red, piv = row_reduce([row + [int(r == k) for k in range(len(S_b))]
                                   for r, row in enumerate(M)], p)
            piv = [c for c in piv if c < len(F_b)]
            if len(piv) < len(S_b):
                self.full_rank = False
                continue
            # solution operator: unknown F_b[piv[r]] = sum_k red[r][len(F_b) + k] * rhs[k]
            self.systems.append((b, S_b, F_b, piv, [row[len(F_b):] for row in red[:len(S_b)]]))

    def apply(self, X):
        """X is a dict {(i, j): value} on I x J.  Returns the N x N matrix A(X)."""
        T = self.T
        N, p = T.N, T.p
        A = [[0] * N for _ in range(N)]
        for b, S_b, F_b, piv, sol in self.systems:
            rhs = [X.get((i, (i - b) % N), 0) for i in S_b]
            for r, c in enumerate(piv):
                i2 = F_b[c]
                A[i2][(i2 - b) % N] = sum(s * v for s, v in zip(sol[r], rhs)) % p
        return A


def block(M, I, J):
    return {(i, j): M[i][j] for i in I for j in J}


def check_N(N, rnd, polar):
    T = Torus(N)
    p, m = T.p, N // 3
    # guards: this is the non-local a^2 + b^2 operator
    if N >= 4:
        assert any(T.K[0][d] for d in range(2, N - 1)), "kernel is local: wrong operator"
    R = [[rnd.randrange(p) for _ in range(N)] for _ in range(N)]
    assert T.lap_kernel(R) == T.lap(R), "kernel and Fourier forms of Lap disagree"
    trace_free = T.lap(R)                      # Lap kills the (0, 0) mode
    assert T.lap(T.lap_inv(trace_free)) == trace_free

    choices = [
        ("blocks", list(range(m)), list(range(m, 2 * m))),
        ("mod 3", [i for i in range(N) if i % 3 == 0][:m], [i for i in range(N) if i % 3 == 1][:m]),
    ]
    perm = list(range(N))
    rnd.shuffle(perm)
    choices.append(("random", sorted(perm[:m]), sorted(perm[m:2 * m])))
    pairs = 0
    for name, I, J in choices:
        L = Lift(T, I, J)
        assert L.full_rank, (N, name, "rank test failed")
        # the three properties (1) on every matrix unit
        for i in I:
            for j in J:
                A = L.apply({(i, j): 1})
                assert all(A[r][c] == 0 for r in I for c in range(N)), "rows I not zero"
                assert all(A[r][c] == 0 for r in range(N) for c in J), "columns J not zero"
                got = block(T.lap(A), I, J)
                assert all(v == int(k == (i, j)) for k, v in got.items()), "(Lap A)[I,J] != X"
        # polar form on every pair of matrix units, through the true inverse
        if polar:
            for i in I:
                for j in J:
                    LA = T.lap(L.apply({(i, j): 1}))
                    for j2 in J:
                        for j3 in J:
                            C = [[0] * N for _ in range(N)]
                            C[j2][j3] = 1
                            LC = T.lap(C)
                            bq = T.add(T.comm(T.lap_inv(LA), LC), T.comm(T.lap_inv(LC), LA))
                            for r in I:
                                for c in J:
                                    want = int(r == i and j == j2 and c == j3)
                                    assert (-bq[r][c]) % p == want, (N, name, i, j, j2, j3)
                            pairs += 1
        # one evaluation of the quadratic map, random inputs
        X = {(i, j): rnd.randrange(p) for i in I for j in J}
        C = [[0] * N for _ in range(N)]
        for j2 in J:
            for j3 in J:
                C[j2][j3] = rnd.randrange(p)
        corr = block(T.lap(C), I, J)
        S = T.add(C, L.apply({k: (X[k] - corr[k]) % p for k in X}))
        qs = T.Q(T.lap(S))
        for i in I:
            for j3 in J:
                want = sum(X[(i, j2)] * C[j2][j3] for j2 in J) % p
                assert (-qs[i][j3]) % p == want, (N, name, "single evaluation")
    # observation: how far past N/3 does the rank test pass for consecutive blocks?
    best = 0
    for mm in range(1, N // 2 + 1):
        if Lift(T, list(range(mm)), list(range(mm, 2 * mm))).full_rank:
            best = mm
        else:
            break
    return p, m, pairs, best


def main():
    rnd = random.Random(20261202)
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    for N in range(3, top + 1):
        p, m, pairs, best = check_N(N, rnd, polar=N <= 12)
        print(f"torus a^2+b^2  N={N:2d}  p={p:4d}: <{m},{m},{m}> inside the quadratic map; rank test"
              f" full for 3 index choices; {pairs} basis pairs through Lap^-1;"
              f" consecutive blocks pass up to m={best} (N/2 = {N // 2})")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
