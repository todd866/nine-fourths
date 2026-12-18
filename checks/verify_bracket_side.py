"""Exact check: the commutator of N x N matrices, with independent arguments,
contains the product of m x m matrices for N = 2m - 1 (side (N+1)/2 for odd N).

Maps, with k = m - 1 and e the first basis vector of C^m:
  alpha(X) = [[X, 0], [0, 0]]
  beta(Y)  = [[B(y), Y1], [T(y), 0]]     Y = [Y1 | y], y the last column;
                                         T(y) has first row y^T and zeros below
  gamma(M) = [ M12 | (M11 + M11^T) e - (e^T M11 e) e - (first row of M21)^T ]
  B(y)     = y e^T + e y^T - (e^T y) e e^T

Checked in exact integer arithmetic (both sides of each identity are bilinear,
so basis elements give the whole identity for that m):
  (1) B(y) B(z) - B(z) B(y) = y z^T - z y^T   on every pair of standard basis vectors
  (2) gamma([alpha(X), beta(Y)]) = X Y        on every pair of matrix units
Nothing more is needed: (2) already forces alpha and beta to be injective and gamma to
be onto (if alpha(X) = 0 then X Y = 0 for every Y). An earlier version also counted
distinct non-zero images of beta and called that injectivity; distinct images of basis
elements do not show linear independence, so that test is gone.

usage: verify_bracket_side.py [TOP_M]      default 7
"""
import sys


def zeros(r, c):
    return [[0] * c for _ in range(r)]


def mul(a, b):
    n, k, c = len(a), len(b), len(b[0])
    out = zeros(n, c)
    for i in range(n):
        ai = a[i]
        for t in range(k):
            x = ai[t]
            if x:
                bt = b[t]
                oi = out[i]
                for j in range(c):
                    oi[j] += x * bt[j]
    return out


def sub(a, b):
    return [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]


def comm(a, b):
    return sub(mul(a, b), mul(b, a))


def unit(m, a, b):
    u = zeros(m, m)
    u[a][b] = 1
    return u


def bmap(y):
    m = len(y)
    out = zeros(m, m)
    for i in range(m):
        out[i][0] += y[i]
        out[0][i] += y[i]
    out[0][0] -= y[0]
    return out


def alpha(x):
    m = len(x)
    n = 2 * m - 1
    out = zeros(n, n)
    for i in range(m):
        for j in range(m):
            out[i][j] = x[i][j]
    return out


def beta(y):
    m = len(y)
    n = 2 * m - 1
    out = zeros(n, n)
    last = [y[i][m - 1] for i in range(m)]
    b = bmap(last)
    for i in range(m):
        for j in range(m):
            out[i][j] = b[i][j]
        for j in range(m - 1):
            out[i][m + j] = y[i][j]
        out[m][i] = last[i]
    return out


def gamma(mat, m):
    out = zeros(m, m)
    for i in range(m):
        for j in range(m - 1):
            out[i][j] = mat[i][m + j]
        out[i][m - 1] = mat[i][0] + mat[0][i] - mat[m][i]
    out[0][m - 1] -= mat[0][0]
    return out


def check(m):
    n = 2 * m - 1
    # (1) the commutator of the B's is the wedge
    for a in range(m):
        for b in range(m):
            y = [1 if i == a else 0 for i in range(m)]
            z = [1 if i == b else 0 for i in range(m)]
            want = zeros(m, m)
            want[a][b] += 1
            want[b][a] -= 1
            assert comm(bmap(y), bmap(z)) == want, ("wedge", m, a, b)
    # (2) the product, on every pair of matrix units
    pairs = 0
    for a in range(m):
        for b in range(m):
            pa = alpha(unit(m, a, b))
            for c in range(m):
                for d in range(m):
                    y = unit(m, c, d)
                    got = gamma(comm(pa, beta(y)), m)
                    assert got == mul(unit(m, a, b), y), ("product", m, a, b, c, d)
                    pairs += 1
    return n, pairs


def main():
    top = int(sys.argv[1]) if len(sys.argv) == 2 else 7
    for m in range(2, top + 1):
        n, pairs = check(m)
        print("m = %d  N = %d  wedge identity and product on all %d pairs of matrix units: ok" % (m, n, pairs))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
