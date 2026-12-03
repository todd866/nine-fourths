#!/usr/bin/env python3
"""Exact checks for the remark comparing the matrix model with the Galerkin truncation.

Galerkin truncation of 2D Euler on the torus: Fourier modes k in Z^2, k != 0, max(|k1|,|k2|) <= kappa.
With w = sum_k w_k e_k and psi_k = w_k / |k|^2 the truncated field is, up to one overall constant,

    Q(w)_k = sum_{p+q=k} (p x q) / |p|^2  w_p w_q        (p, q, k retained),

and its polar form is  B(w, w')_k = sum_{p+q=k} (p x q) (1/|p|^2 - 1/|q|^2) w_p w'_q.

(1) Lower bound on the rank.  Freeze the first argument at the mode p = (1,0).  The linear map
    w' -> B(e_p, w') sends e_q to a non-zero multiple of e_{p+q} for 4 kappa^2 - 2 modes q, with
    distinct images.  A bilinear map of rank r has every such slice of rank at most r, so the
    truncated field has rank at least 4 kappa^2 - 2.  With the upper bound 2 (3 kappa + 1)^2 its
    rank is of the order of the number of modes.

(2) The truncated bracket is not a Lie algebra.  On stream functions [e_p, e_q] = (p x q) e_{p+q}
    when p+q is retained, and 0 otherwise.  For p = (kappa,0), q = (1,1), r = (-1,0) the Jacobi sum
    is -kappa e_{(kappa,1)}, not zero.  Without the truncation the same sum vanishes.

Integer and rational arithmetic only.
"""
from fractions import Fraction as Fr


def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def retained(k, kappa):
    return k != (0, 0) and max(abs(k[0]), abs(k[1])) <= kappa


def modes(kappa):
    return [
        (a, b)
        for a in range(-kappa, kappa + 1)
        for b in range(-kappa, kappa + 1)
        if (a, b) != (0, 0)
    ]


def slice_rank(kappa):
    """Rank of w' -> B(e_p, w') at p = (1,0): one non-zero entry per row and column at most."""
    p = (1, 0)
    images = {}
    for q in modes(kappa):
        k = (p[0] + q[0], p[1] + q[1])
        if not retained(k, kappa):
            continue
        coeff = cross(p, q) * (Fr(1, p[0] ** 2 + p[1] ** 2) - Fr(1, q[0] ** 2 + q[1] ** 2))
        if coeff != 0:
            assert k not in images  # q -> p+q is injective
            images[k] = coeff
    return len(images)


def bracket(x, kappa):
    """x: dict mode -> coefficient.  Returns ad-style helper: bracket(x, y)."""

    def br(u, v):
        out = {}
        for p, a in u.items():
            for q, b in v.items():
                k = (p[0] + q[0], p[1] + q[1])
                if kappa is not None and not retained(k, kappa):
                    continue
                c = a * b * cross(p, q)
                if c:
                    out[k] = out.get(k, 0) + c
        return {k: c for k, c in out.items() if c}

    return br


def jacobi(p, q, r, kappa):
    br = bracket(None, kappa)
    e = lambda k: {k: 1}
    total = {}
    for u, v, w in ((p, q, r), (q, r, p), (r, p, q)):
        for k, c in br(br(e(u), e(v)), e(w)).items():
            total[k] = total.get(k, 0) + c
    return {k: c for k, c in total.items() if c}


def main():
    for kappa in range(1, 9):
        n_modes = (2 * kappa + 1) ** 2 - 1
        r = slice_rank(kappa)
        assert r == 4 * kappa * kappa - 2, (kappa, r)
        assert r <= 2 * (3 * kappa + 1) ** 2
        print(
            f"galerkin kappa={kappa}: {n_modes} modes; slice at p=(1,0) has rank {r} = 4 kappa^2 - 2; "
            f"upper bound 2(3 kappa+1)^2 = {2 * (3 * kappa + 1) ** 2}"
        )
    for kappa in range(1, 9):
        p, q, r = (kappa, 0), (1, 1), (-1, 0)
        j = jacobi(p, q, r, kappa)
        assert j == {(kappa, 1): -kappa}, (kappa, j)
        assert jacobi(p, q, r, None) == {}  # the untruncated bracket satisfies Jacobi here
    print("galerkin kappa=1..8: Jacobi sum at p=(kappa,0), q=(1,1), r=(-1,0) is -kappa e_(kappa,1); 0 untruncated")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
