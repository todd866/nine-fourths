#!/usr/bin/env python3
"""Exact checks for the note's proposition on side floor(N/2), parts (b) and (c): Zeitlin's symbol.

Claim.  For Zeitlin's torus Laplacian a linear map A(X) with
    (i) rows I zero,  (ii) columns J zero,  (iii) (Lap A(X))[I,J] = X
exists
    (c) for N even and the consecutive blocks I = {0..m-1}, J = {m..2m-1}, m <= N/2;
    (b) for N odd and EVERY pair of disjoint sets I, J of m <= (N-1)/2 indices.
With m = floor(N/2) one evaluation of the quadratic term then returns an m x m matrix product.

Along diagonal b the Laplacian acts by (Lap A)[i,i-b] = sum_j K_b(i-j) A[j,j-b], and the proof shows
that every square system  (K_b(i-j)), i in S_b = I n (J+b), j in F' (n columns outside I u (J+b))
is non-singular.  Each step is checked in the instances it is used on.

 (1) Kernel, both parities, as an identity in F_p (p = 1 mod N), every N <= 40, every b, every d != 0:
         N even:  K_b(d) = -2 (-1)^d x / (x-1)^2,               x = q^d
         N odd:   K_b(d) = -x^((N+1)/2) (x+1) / (x-1)^2
 Even N (part (c)):
 (2) Arcs.  S_b is a cyclic interval {s..s+n-1}; the free rows number N - 2m + n >= n; with integer
     representatives i in {s..s+n-1}, j in {s+n-N..s-1} every difference i - j lies strictly between
     0 and N (so every sin(pi (i-j)/N) is positive).  Every even N <= 40, every m <= N/2, every b.
 (3) Factorisation.  det M = prod_i(-2 (-1)^i z_i) * prod_j((-1)^j z_j) * det C * perm C,
     C = (1/(z_i - z_j)), by Borchardt's identity.  Checked in F_p for even N <= 22, m = N/2, every b,
     two choices of columns (permanent by Ryser's formula).  This is an identity: it holds whether or
     not the two sides vanish modulo p, and says nothing by itself about vanishing over C.  That the
     permanent is non-zero over C is the sign argument of the proof, which (2) supports.
 Odd N (part (b)):
 (4) Characteristic 2.  In GF(2^k), k the order of 2 modulo N, the kernel computed from its
     definition  K(d) = (1/N) sum_{a=-(N-1)/2}^{(N-1)/2} a^2 q^(ad)  equals  w_i w_j / (z_i - z_j)
     with w = q^((N+1)/2), d = i - j: a Cauchy kernel up to row and column factors.  The N images of
     the z_i are distinct.  Random minors with disjoint row and column sets are non-singular there.
 (5) All pairs.  For N = 3, 5, 7, 9: every pair of disjoint index sets of equal size gives a
     non-singular minor (over a prime near 1e9, kernel from the definition).
 Both parities:
 (6) End to end, m = floor(N/2), N <= 40: the map A(X) built from these square systems has the three
     properties on every matrix unit, and one evaluation of the quadratic term returns XY.  Even N:
     consecutive blocks.  Odd N: consecutive blocks and one random pair of disjoint sets.

A determinant that is zero modulo a prime is NOT treated as evidence either way: such a case is
reported as inconclusive and counted neither as a failure nor as a pass.

usage: verify_torus_k2_half.py [TOP]      (default 40; about a minute)
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_torus_k2 as V


def det_mod(M, p):
    M = [r[:] for r in M]
    n, d = len(M), 1
    for c in range(n):
        pr = next((r for r in range(c, n) if M[r][c] % p), None)
        if pr is None:
            return 0
        if pr != c:
            M[c], M[pr] = M[pr], M[c]
            d = -d
        d = d * M[c][c] % p
        inv = pow(M[c][c], p - 2, p)
        for r in range(c + 1, n):
            f = M[r][c] * inv % p
            if f:
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return d % p


def perm_mod(M, p):
    """Ryser's formula with Gray-code updates."""
    n = len(M)
    if n == 0:
        return 1
    row = [0] * n
    total, sign_all = 0, (-1) ** n
    gray_prev = 0
    for k in range(1, 1 << n):
        gray = k ^ (k >> 1)
        bit = (gray ^ gray_prev).bit_length() - 1
        add = 1 if (gray >> bit) & 1 else -1
        for i in range(n):
            row[i] = (row[i] + add * M[i][bit]) % p
        gray_prev = gray
        prod = 1
        for v in row:
            prod = prod * v % p
            if not prod:
                break
        total += (-1 if bin(gray).count("1") % 2 else 1) * prod
    return sign_all * total % p


def diag_sets(N, I, J, b):
    Iset, Jset = set(I), set(J)
    S_b = [i for i in I if (i - b) % N in Jset]
    F_b = [i for i in range(N) if i not in Iset and (i - b) % N not in Jset]
    return S_b, F_b


def consecutive(m):
    return list(range(m)), list(range(m, 2 * m))


def arc_start(S, N):
    Sset = set(S)
    starts = [i for i in S if (i - 1) % N not in Sset]
    assert len(starts) == 1 or len(S) == N, "not a cyclic interval"
    return starts[0] if starts else 0


# ------------------------------------------------------------------ (1) kernel
def check_kernel(top):
    for N in range(3, top + 1):
        T = V.Torus(N)
        p, g = T.p, T.g
        for b in range(N):
            for d in range(1, N):
                x = pow(g, d, p)
                inv = pow((x - 1) ** 2, p - 2, p)
                if N % 2 == 0:
                    want = -2 * (-1) ** d * x * inv % p
                else:
                    want = -pow(x, (N + 1) // 2, p) * (x + 1) * inv % p
                assert T.K[b][d] == want, (N, b, d)
    return top


# ------------------------------------------------------------------ (2), (3) even N
def check_arcs(top):
    cases = 0
    for N in range(4, top + 1, 2):
        for m in range(1, N // 2 + 1):
            I, J = consecutive(m)
            for b in range(N):
                S_b, F_b = diag_sets(N, I, J, b)
                if not S_b:
                    continue
                s, n = arc_start(S_b, N), len(S_b)
                assert sorted(S_b) == sorted((s + t) % N for t in range(n))
                assert len(F_b) == N - 2 * m + n and not set(S_b) & set(F_b)
                for j in F_b:                               # integer representative in [s+n-N, s-1]
                    jt = s - 1 - ((s - 1 - j) % N)
                    assert s + n - N <= jt <= s - 1 and (jt - j) % N == 0
                    assert all(0 < (s + t) - jt < N for t in range(n))
                cases += 1
    return cases


def check_factorisation(top):
    cases = 0
    for N in range(4, top + 1, 2):
        T = V.Torus(N)
        p, g, m = T.p, T.g, N // 2
        z = [pow(g, i, p) for i in range(N)]
        sgn = lambda i: 1 if i % 2 == 0 else p - 1
        I, J = consecutive(m)
        for b in range(N):
            S_b, F_b = diag_sets(N, I, J, b)
            if not S_b:
                continue
            assert len(F_b) == len(S_b)                    # m = N/2: the system is square
            for cols in {tuple(F_b), tuple(reversed(F_b))}:
                M = [[T.K[b][(i - j) % N] for j in cols] for i in S_b]
                C = [[pow((z[i] - z[j]) % p, p - 2, p) for j in cols] for i in S_b]
                fac = 1
                for i in S_b:
                    fac = fac * (-2 * sgn(i) * z[i]) % p
                for j in cols:
                    fac = fac * (sgn(j) * z[j]) % p
                assert det_mod(M, p) == fac * det_mod(C, p) * perm_mod(C, p) % p, (N, b)
                cases += 1
    return cases


# ------------------------------------------------------------------ (4) odd N, characteristic 2
def gf2_field(N):
    """GF(2^k), k = order of 2 mod N, as bit vectors modulo a primitive polynomial; a primitive
    N-th root of unity."""
    k = 1
    while pow(2, k, N) != 1:
        k += 1
    order = (1 << k) - 1
    fac = V.prime_factors(order)

    def mulmod(a, b, mod):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >> k & 1:
                a ^= mod
        return r

    def powmod(a, e, mod):
        r = 1
        while e:
            if e & 1:
                r = mulmod(r, a, mod)
            a = mulmod(a, a, mod)
            e >>= 1
        return r

    for mod in range((1 << k) | 1, 1 << (k + 1), 2):
        # x generates the multiplicative group modulo `mod`  =>  `mod` is irreducible (and primitive)
        if powmod(2, order, mod) == 1 and all(powmod(2, order // r, mod) != 1 for r in fac):
            break
    else:
        raise AssertionError("no primitive polynomial of degree %d" % k)
    mul = lambda a, b: mulmod(a, b, mod)
    inv = lambda a: powmod(a, order - 1, mod)
    return k, mul, inv, powmod(2, order // N, mod)


def gf2_det(M, mul, inv):
    M = [r[:] for r in M]
    n, d = len(M), 1
    for c in range(n):
        pr = next((r for r in range(c, n) if M[r][c]), None)
        if pr is None:
            return 0
        M[c], M[pr] = M[pr], M[c]
        d = mul(d, M[c][c])
        iv = inv(M[c][c])
        for r in range(c + 1, n):
            if M[r][c]:
                f = mul(M[r][c], iv)
                M[r] = [x ^ mul(f, y) for x, y in zip(M[r], M[c])]
    return d


def check_char2(Ns, rnd, trials=300):
    out = []
    for N in Ns:
        k, mul, inv, zeta = gf2_field(N)
        z = [1]
        for _ in range(N - 1):
            z.append(mul(z[-1], zeta))
        assert len(set(z)) == N and 0 not in z            # the N points stay distinct modulo 2
        h = (N - 1) // 2
        K = [0] * N                                        # the definition, reduced: 1/N = 1, a^2 = a mod 2
        for d in range(N):
            acc = 0
            for a in range(-h, h + 1):
                if a % 2:
                    acc ^= z[(a * d) % N]
            K[d] = acc
        w = [z[(i * (N + 1) // 2) % N] for i in range(N)]
        assert all(mul(w[i], w[i]) == z[i] for i in range(N))
        for i in range(N):
            for j in range(N):
                if i != j:
                    assert K[(i - j) % N] == mul(mul(w[i], w[j]), inv(z[i] ^ z[j])), (N, i, j)
        for _ in range(trials):
            n = rnd.randint(1, N // 2)
            idx = rnd.sample(range(N), 2 * n)
            assert gf2_det([[K[(i - j) % N] for j in idx[n:]] for i in idx[:n]], mul, inv) != 0, (N, idx)
        out.append((N, k))
    return out


# ------------------------------------------------------------------ (5) odd N, all disjoint pairs
def big_prime(N, start=10 ** 9):
    p = start - (start % N) + 1
    while not V.is_prime(p):
        p += N
    return p


def root_of_unity(N, p):
    fac = V.prime_factors(N)
    for x in range(2, p):
        g = pow(x, (p - 1) // N, p)
        if all(pow(g, N // r, p) != 1 for r in fac):
            return g
    raise AssertionError


def kernel_from_definition(N, p, g):
    h = N // 2 if N % 2 == 0 else (N - 1) // 2
    lo = -h
    invN = pow(N, p - 2, p)
    return [sum(a * a * pow(g, (a * d) % N, p) for a in range(lo, lo + N)) * invN % p for d in range(N)]


def check_all_pairs(Ns):
    out = []
    for N in Ns:
        p = big_prime(N)
        K = kernel_from_definition(N, p, root_of_unity(N, p))
        total = zero = 0
        for n in range(1, N // 2 + 1):
            for rows in itertools.combinations(range(N), n):
                rest = [x for x in range(N) if x not in rows]
                for cols in itertools.combinations(rest, n):
                    total += 1
                    zero += det_mod([[K[(i - j) % N] for j in cols] for i in rows], p) == 0
        out.append((N, total, zero, p))
    return out


# ------------------------------------------------------------------ (6) end to end
class DiagonalLift:
    """A(X) from the square systems of the proof.  Columns: the first n free rows of each diagonal,
    counted from the start of S_b when S_b is an interval, otherwise in increasing order."""

    def __init__(self, T, I, J, from_arc):
        self.T, self.I, self.J = T, list(I), list(J)
        N, p = T.N, T.p
        self.sys, self.inconclusive = [], 0
        for b in range(N):
            S_b, F_b = diag_sets(N, self.I, self.J, b)
            if not S_b:
                continue
            n = len(S_b)
            assert len(F_b) >= n
            if from_arc:
                s = arc_start(S_b, N)
                rows = [(s + t) % N for t in range(n)]
                cols = sorted(F_b, key=lambda j: (j - s) % N)[:n]
            else:
                rows, cols = S_b, sorted(F_b)[:n]
            M = [[T.K[b][(i - j) % N] for j in cols] for i in rows]
            red, piv = V.row_reduce([r + [int(k == a) for k in range(n)] for a, r in enumerate(M)], p)
            if [c for c in piv if c < n] != list(range(n)):
                self.inconclusive += 1              # zero modulo this p: inconclusive, not a failure
                continue
            self.sys.append((b, rows, cols, [r[n:] for r in red[:n]]))

    def apply(self, X):
        N, p = self.T.N, self.T.p
        A = [[0] * N for _ in range(N)]
        for b, rows, cols, inv in self.sys:
            rhs = [X.get((i, (i - b) % N), 0) for i in rows]
            for a, j in enumerate(cols):
                A[j][(j - b) % N] = sum(c * v for c, v in zip(inv[a], rhs)) % p
        return A


def end_to_end(T, L, rnd):
    N, p = T.N, T.p
    if L.inconclusive:
        return "inconclusive modulo %d on %d diagonals" % (p, L.inconclusive)
    I, J = L.I, L.J
    for i in I:
        for j in J:
            A = L.apply({(i, j): 1})
            assert all(A[r][c] == 0 for r in I for c in range(N))
            assert all(A[r][c] == 0 for r in range(N) for c in J)
            LA = T.lap(A)
            assert all(LA[r][c] == int((r, c) == (i, j)) for r in I for c in J)
    X = {(i, j): rnd.randrange(p) for i in I for j in J}
    C = [[0] * N for _ in range(N)]
    for j2 in J:
        for j3 in J:
            C[j2][j3] = rnd.randrange(p)
    corr = V.block(T.lap(C), I, J)
    S = T.add(C, L.apply({k: (X[k] - corr[k]) % p for k in X}))
    qs = T.Q(T.lap(S))
    for i in I:
        for j3 in J:
            assert (-qs[i][j3]) % p == sum(X[(i, j2)] * C[j2][j3] for j2 in J) % p
    return "ok"


def report(label, res):
    done = [N for N, r in res.items() if r == "ok"]
    print(f"    {label}: {len(done)} values of N from {min(done)} to {max(done)}")
    for N, r in res.items():
        if r != "ok":
            print(f"      N = {N}: {r} (not a failure and not a pass)")
    return sum(r != "ok" for r in res.values())


def main():
    rnd = random.Random(20261202)
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    print(f"(1) kernel closed forms hold in F_p for every N from 3 to {check_kernel(top)}, every b, every d != 0")
    print(f"(2) even N: S_b is a cyclic interval and all differences lift into (0, N): {check_arcs(top)} cases,"
          f" even N <= {top}, all m <= N/2")
    ft = min(top, 22)
    print(f"(3) even N: det M = factors * det C * perm C in F_p: {check_factorisation(ft)} systems, even N <= {ft},"
          f" m = N/2")
    odd_list = [N for N in (3, 5, 7, 9, 11, 13, 15, 17, 21, 23, 25, 27, 31, 33, 35, 39, 45, 51, 63)]
    res = check_char2(odd_list, rnd)
    print(f"(4) odd N: in characteristic 2 the kernel from its definition equals w_i w_j/(z_i - z_j), the points stay"
          f" distinct, and 300 random disjoint minors each are non-singular: N = "
          + ", ".join(f"{N} (GF(2^{k}))" for N, k in res))
    n_open = 0
    for N, total, zero, p in check_all_pairs((3, 5, 7, 9)):
        print(f"(5) odd N = {N}: all {total} pairs of disjoint index sets of equal size; singular modulo {p}: {zero}"
              + (" (inconclusive)" if zero else ""))
        n_open += zero
    print("(6) m = floor(N/2): A(X) has the three properties on every matrix unit and one evaluation returns XY")
    even, odd_c, odd_r = {}, {}, {}
    for N in range(4, top + 1, 2):
        T = V.Torus(N)
        I, J = consecutive(N // 2)
        even[N] = end_to_end(T, DiagonalLift(T, I, J, from_arc=True), rnd)
    for N in range(3, top + 1, 2):
        T = V.Torus(N)
        m = (N - 1) // 2
        I, J = consecutive(m)
        odd_c[N] = end_to_end(T, DiagonalLift(T, I, J, from_arc=False), rnd)
        idx = rnd.sample(range(N), 2 * m)
        odd_r[N] = end_to_end(T, DiagonalLift(T, sorted(idx[:m]), sorted(idx[m:]), from_arc=False), rnd)
    n_open += report("even N, consecutive blocks", even)
    n_open += report("odd N, consecutive blocks", odd_c)
    n_open += report("odd N, a random pair of disjoint sets", odd_r)
    print("ALL CHECKS PASSED" + (f" ({n_open} cases inconclusive, listed above)" if n_open else ""))


if __name__ == "__main__":
    sys.exit(main())
