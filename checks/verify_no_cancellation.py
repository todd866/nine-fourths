#!/usr/bin/env python3
"""Exact checks: without cancellation matrix multiplication costs n^3; one Fourier address
per entry needs n^3 addresses.

(1) Support.  The n x n matrix multiplication tensor is 1 on the legal triples
    ((i,j),(j,k),(k,i)) and 0 elsewhere.  A term u (x) v (x) w with non-negative entries
    must vanish wherever the tensor does, so its support, a box A x B x C, lies inside the
    legal triples.  Claim: such a box is a single triple.  Hence at least n^3 terms.
      n = 2: all 15^3 = 3375 non-empty boxes are enumerated; 8 lie inside, each a single triple.
      n = 2..6: for every pair of distinct legal triples, the box they span holds a triple
      that is not legal.
(2) Routing.  Give each entry one address in an abelian group: p_ij, q_jk, r_ki with
    p_ij + q_j'k + r_k'i' = 0 exactly on the legal triples.  Then the assignment has the form
    p = alpha_i - beta_j, q = beta_j - gamma_k, r = gamma_k - alpha_i, and
    (i,j,k) -> alpha_i + beta_j + gamma_k is injective, so the group has at least n^3 elements.
      Sharp example (Z/n)^3 checked by brute force for n = 2, 3, 4.
      In groups of order below n^3, every assignment of that form has a spurious triad; the
      script finds it from two triples with the same key and confirms it by brute force.
"""
import itertools
import random
import sys


def legal(a, b, c):
    return a[1] == b[0] and b[1] == c[0] and c[1] == a[0]


def check_boxes_n2():
    n = 2
    coords = [(i, j) for i in range(n) for j in range(n)]
    subsets = [s for r in range(1, len(coords) + 1) for s in itertools.combinations(coords, r)]
    assert len(subsets) == 15
    inside = 0
    for A in subsets:
        for B in subsets:
            for C in subsets:
                if all(legal(a, b, c) for a in A for b in B for c in C):
                    assert len(A) == len(B) == len(C) == 1
                    inside += 1
    assert inside == n ** 3
    return len(subsets) ** 3, inside


def check_pairs(n):
    triples = [((i, j), (j, k), (k, i)) for i in range(n) for j in range(n) for k in range(n)]
    pairs = 0
    for t, u in itertools.combinations(triples, 2):
        box = itertools.product(*[{t[s], u[s]} for s in range(3)])
        assert any(not legal(*x) for x in box), (t, u)
        pairs += 1
    return pairs


def add(x, y, mods):
    return tuple((a + b) % m for a, b, m in zip(x, y, mods))


def neg(x, mods):
    return tuple((-a) % m for a, m in zip(x, mods))


def spurious(alpha, beta, gamma, mods):
    """Return a spurious triad if two triples share the key alpha_i + beta_j + gamma_k."""
    n = len(alpha)
    seen = {}
    for i in range(n):
        for j in range(n):
            for k in range(n):
                key = add(add(alpha[i], beta[j], mods), gamma[k], mods)
                if key in seen:
                    i2, j2, k2 = seen[key]
                    # p_{i j2} + q_{j k2} + r_{k i2} = key(i,j,k) - key(i2,j2,k2) = 0
                    return (i, j2), (j, k2), (k, i2)
                seen[key] = (i, j, k)
    return None


def check_routing(rnd):
    out = []
    for n in (2, 3, 4):
        mods = (n, n, n)
        e = lambda axis, v: tuple(v if s == axis else 0 for s in range(3))
        alpha = [e(0, v) for v in range(n)]
        beta = [e(1, v) for v in range(n)]
        gamma = [e(2, v) for v in range(n)]
        p = lambda i, j: add(alpha[i], neg(beta[j], mods), mods)
        q = lambda j, k: add(beta[j], neg(gamma[k], mods), mods)
        r = lambda k, i: add(gamma[k], neg(alpha[i], mods), mods)
        for i, j, j2, k, k2, i2 in itertools.product(range(n), repeat=6):
            zero = add(add(p(i, j), q(j2, k), mods), r(k2, i2), mods) == (0, 0, 0)
            assert zero == (i == i2 and j == j2 and k == k2)
        assert spurious(alpha, beta, gamma, mods) is None
        # smaller groups: always a spurious triad
        found = 0
        for _ in range(200):
            mods2 = rnd.choice([(n, n, n - 1), (n * n * n - 1,), (n, n * n - 1)])
            order = 1
            for m in mods2:
                order *= m
            assert order < n ** 3
            draw = lambda: tuple(rnd.randrange(m) for m in mods2)
            al, be, ga = [draw() for _ in range(n)], [draw() for _ in range(n)], [draw() for _ in range(n)]
            cert = spurious(al, be, ga, mods2)
            assert cert is not None
            (i, j2), (j, k2), (k, i2) = cert
            s = add(add(add(al[i], neg(be[j2], mods2), mods2), add(be[j], neg(ga[k2], mods2), mods2), mods2),
                    add(ga[k], neg(al[i2], mods2), mods2), mods2)
            assert all(v == 0 for v in s) and not (i == i2 and j == j2 and k == k2)
            found += 1
        out.append((n, found))
    return out


def main():
    total, inside = check_boxes_n2()
    print(f"support n=2: {total} non-empty boxes, {inside} inside the legal triples, each a single triple")
    for n in range(2, 7):
        print(f"support n={n}: {check_pairs(n)} pairs of legal triples, every spanned box holds an illegal triple"
              f" -> at least {n ** 3} non-negative terms")
    for n, found in check_routing(random.Random(20261202)):
        print(f"routing n={n}: (Z/{n})^3 exact on all sextuples; {found} random assignments in groups of order"
              f" < {n ** 3} each have a spurious triad")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
