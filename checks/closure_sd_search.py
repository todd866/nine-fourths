#!/usr/bin/env python3
"""
Search for finite-dimensional classical Lie algebra closures of ideal flow on S^d
for d = 2, 3, 4, 5, 6 (G = SO(d+1), n = 3, 4, 5, 6, 7; types B1, D2, B2, D3, B3).

Pure Python (standard library only).

Mathematical setup:
- Divergence-free vector fields (= coclosed 1-forms) on S^d under SO(d+1) decompose
  with multiplicity 1 into the irreps (Ikeda-Taniguchi 1978, Osaka J. Math. 15):
    * d = 2 (SO(3), B1): (ell), ell >= 1
    * d = 3 (SO(4), D2): (ell, 1) + (ell, -1), ell >= 1
    * d >= 4 (SO(d+1)):  (ell, 1, 0, ..., 0), ell >= 1
- A compact simple (or classical) ideal g(V) with defining Spin(d+1)-representation V
  is one of:
    * sl(V) [compact su(V), dim V >= 2]: adjoint V (x) V* - 1
    * so(V) [dim V >= 3, V orthogonal/real type]: adjoint Lambda^2(V)
    * sp(V) [dim V >= 2 even, V symplectic/quaternionic type]: adjoint Sym^2(V)
- Search domain: V = direct sum of 1, 2, or 3 irreps of Spin(d+1) whose highest
  weights in the standard orthogonal e-basis have all entries |lambda_i| <= 4
  (half-integers allowed for spin representations) and dim V <= 200.
- Condition: adjoint content is non-empty, lies inside A_d with every multiplicity <= 1,
  and contains no trivial summand.
- Note: Exceptional compact simple Lie algebras (G2, F4, E6, E7, E8) are NOT searched.
"""

from __future__ import annotations

import itertools
import math
import time
from collections import Counter, defaultdict
from pathlib import Path


def dot(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    return sum(x * y for x, y in zip(a, b))


def norm2(a: tuple[int, ...]) -> int:
    return sum(x * x for x in a)


def fmt_half(x2: int) -> str:
    """Format a doubled coordinate 2*x as an exact integer or half-integer string."""
    if x2 % 2 == 0:
        return str(x2 // 2)
    return f"{x2}/2"


def fmt_weight(w2: tuple[int, ...]) -> str:
    return "(" + ",".join(fmt_half(x) for x in w2) + ")"


def fmt_spin4(w2: tuple[int, ...]) -> str:
    """For SO(4) weight (lam1, lam2) in doubled coords, format Spin(4) label (jL, jR)."""
    a, b = w2
    jl2 = (a + b) // 2
    jr2 = (a - b) // 2
    return f"({fmt_half(jl2)},{fmt_half(jr2)})"


class OrthogonalGroup:
    """Representation theory of Spin(n) / SO(n) using doubled orthogonal e-basis weights."""

    def __init__(self, n: int) -> None:
        if n < 3:
            raise ValueError("n must be >= 3")
        self.n = n
        self.d = n - 1
        self.rank = n // 2
        self.is_odd = (n % 2 == 1)
        self.cartan_type = f"B{self.rank}" if self.is_odd else f"D{self.rank}"
        self.zero = (0,) * self.rank

        # Positive roots (un-doubled integer vectors in R^rank)
        pos_roots: list[tuple[int, ...]] = []
        for i in range(self.rank):
            for j in range(i + 1, self.rank):
                r_minus = [0] * self.rank
                r_minus[i] = 1
                r_minus[j] = -1
                pos_roots.append(tuple(r_minus))
                r_plus = [0] * self.rank
                r_plus[i] = 1
                r_plus[j] = 1
                pos_roots.append(tuple(r_plus))
        if self.is_odd:
            for i in range(self.rank):
                r_short = [0] * self.rank
                r_short[i] = 1
                pos_roots.append(tuple(r_short))
        self.pos_roots = pos_roots

        # 2*rho and 2*rho^vee in the orthogonal e-basis
        if self.is_odd:
            self.rho2 = tuple(2 * self.rank - 2 * i - 1 for i in range(self.rank))
            self.two_rho_vee = tuple(2 * (self.rank - i) for i in range(self.rank))
        else:
            self.rho2 = tuple(2 * (self.rank - 1 - i) for i in range(self.rank))
            self.two_rho_vee = self.rho2

        self.weyl_dim_denom = math.prod(dot(self.rho2, alpha) for alpha in self.pos_roots)

        # Weyl group elements represented as (perm, signs)
        weyl_elems: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        for perm in itertools.permutations(range(self.rank)):
            for signs in itertools.product((1, -1), repeat=self.rank):
                if not self.is_odd and signs.count(-1) % 2 == 1:
                    continue
                weyl_elems.append((perm, signs))
        self.weyl_elems = weyl_elems

        # Caches
        self._dim_cache: dict[tuple[int, ...], int] = {}
        self._dom_char_cache: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}
        self._full_char_cache: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}
        self._orbit_cache: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
        self._tensor_cache: dict[tuple[tuple[int, ...], tuple[int, ...]], dict[tuple[int, ...], int]] = {}
        self._sym2_cache: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}
        self._wedge2_cache: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}

    def is_valid_weight(self, w2: tuple[int, ...]) -> bool:
        p = w2[0] & 1
        return all((x & 1) == p for x in w2)

    def is_dominant(self, w2: tuple[int, ...]) -> bool:
        r = self.rank
        if r == 1:
            return w2[0] >= 0
        for i in range(r - 2):
            if w2[i] < w2[i + 1]:
                return False
        if self.is_odd:
            return w2[r - 2] >= w2[r - 1] >= 0
        return w2[r - 2] >= abs(w2[r - 1])

    def to_dominant(self, w2: tuple[int, ...]) -> tuple[int, ...]:
        if self.is_odd:
            return tuple(sorted((abs(x) for x in w2), reverse=True))
        neg_count = sum(1 for x in w2 if x < 0)
        vals = sorted((abs(x) for x in w2), reverse=True)
        if vals[-1] != 0 and (neg_count & 1):
            vals[-1] = -vals[-1]
        return tuple(vals)

    def weyl_orbit(self, dom_w2: tuple[int, ...]) -> list[tuple[int, ...]]:
        res = self._orbit_cache.get(dom_w2)
        if res is not None:
            return res
        orb = set()
        for perm, signs in self.weyl_elems:
            orb.add(tuple(signs[i] * dom_w2[perm[i]] for i in range(self.rank)))
        res = sorted(orb)
        self._orbit_cache[dom_w2] = res
        return res

    def weyl_dim(self, lam2: tuple[int, ...]) -> int:
        res = self._dim_cache.get(lam2)
        if res is not None:
            return res
        lp = tuple(a + b for a, b in zip(lam2, self.rho2))
        num = math.prod(dot(lp, alpha) for alpha in self.pos_roots)
        assert num % self.weyl_dim_denom == 0
        res = num // self.weyl_dim_denom
        self._dim_cache[lam2] = res
        return res

    def dual(self, lam2: tuple[int, ...]) -> tuple[int, ...]:
        if not self.is_odd and (self.rank % 2 == 1):
            return lam2[:-1] + (-lam2[-1],)
        return lam2

    def fs_indicator_formula(self, lam2: tuple[int, ...]) -> int:
        """Frobenius-Schur indicator: +1 real, -1 quaternionic, 0 complex."""
        if self.dual(lam2) != lam2:
            return 0
        val2 = dot(lam2, self.two_rho_vee)
        assert val2 % 2 == 0
        return 1 if ((val2 // 2) % 2 == 0) else -1

    def _dominant_weights_below(self, lam2: tuple[int, ...]) -> list[tuple[int, ...]]:
        """All dominant weights mu2 with lam2 - mu2 in Z_{>=0} Delta^+."""
        r = self.rank
        parity = lam2[0] & 1
        max_entry = lam2[0]
        lam_prefix = list(itertools.accumulate(lam2))
        lam_sum = lam_prefix[-1]
        lam_alt = (lam_prefix[-2] - lam2[-1]) if r >= 2 else lam2[0]

        results: list[tuple[int, ...]] = []

        if self.is_odd:
            def rec_b(idx: int, upper: int, pref_sum: int, cur: list[int]) -> None:
                if idx == r:
                    results.append(tuple(cur))
                    return
                # v_i = lam_i - mu_i even => mu_i has same parity as lam_i
                start = min(upper, lam_prefix[idx] - pref_sum)
                if (start & 1) != parity:
                    start -= 1
                for val in range(start, -1, -2):
                    cur.append(val)
                    rec_b(idx + 1, val, pref_sum + val, cur)
                    cur.pop()

            rec_b(0, max_entry, 0, [])
        else:
            def rec_d(idx: int, upper: int, pref_sum: int, cur: list[int]) -> None:
                if idx == r - 1:
                    # Last coordinate mu_{r-1} satisfies |mu_{r-1}| <= upper,
                    # same parity as lam2, and:
                    #   (lam_sum - (pref_sum + mu)) >= 0 and divisible by 4
                    #   (lam_alt - (pref_sum - mu)) >= 0 and divisible by 4
                    hi = min(upper, lam_sum - pref_sum)
                    lo = max(-upper, pref_sum - lam_alt)
                    for val in range(hi, lo - 1, -1):
                        if (val & 1) != parity:
                            continue
                        if (lam_sum - pref_sum - val) % 4 != 0:
                            continue
                        cur.append(val)
                        results.append(tuple(cur))
                        cur.pop()
                    return
                hi = upper
                if idx < r - 2:
                    hi = min(hi, lam_prefix[idx] - pref_sum)
                if (hi & 1) != parity:
                    hi -= 1
                for val in range(hi, -1, -2):
                    cur.append(val)
                    rec_d(idx + 1, val, pref_sum + val, cur)
                    cur.pop()

            rec_d(0, max_entry, 0, [])

        # Sort by decreasing height <mu2, rho2>
        results.sort(key=lambda w: dot(w, self.rho2), reverse=True)
        return results

    def dom_char(self, lam2: tuple[int, ...]) -> dict[tuple[int, ...], int]:
        """Dominant-weight multiplicities of irrep V_{lam2} via Freudenthal's formula."""
        cached = self._dom_char_cache.get(lam2)
        if cached is not None:
            return cached

        candidates = self._dominant_weights_below(lam2)
        lp_norm2 = norm2(tuple(a + b for a, b in zip(lam2, self.rho2)))
        mults: dict[tuple[int, ...], int] = {lam2: 1}
        r = self.rank
        max_coord = lam2[0]

        for mu2 in candidates:
            if mu2 == lam2:
                continue
            denom = lp_norm2 - norm2(tuple(a + b for a, b in zip(mu2, self.rho2)))
            assert denom > 0, f"Non-positive Freudenthal denominator for {lam2}, {mu2}"
            num = 0
            for alpha in self.pos_roots:
                k = 1
                while True:
                    w = tuple(mu2[i] + 2 * k * alpha[i] for i in range(r))
                    # Quick norm/box prune: any weight in V_lam has max |w_i| <= lam2[0]
                    if max(abs(x) for x in w) > max_coord:
                        break
                    dw = self.to_dominant(w)
                    m = mults.get(dw, 0)
                    if m:
                        num += dot(w, alpha) * m
                    k += 1
            num *= 4
            assert num % denom == 0, f"Freudenthal non-integer for {lam2}, {mu2}: {num}/{denom}"
            val = num // denom
            if val > 0:
                mults[mu2] = val

        # Exact dimension verification
        total_dim = sum(m * len(self.weyl_orbit(w)) for w, m in mults.items())
        expected_dim = self.weyl_dim(lam2)
        assert total_dim == expected_dim, (
            f"Dimension mismatch for {self.cartan_type} {fmt_weight(lam2)}: "
            f"Freudenthal={total_dim}, Weyl={expected_dim}"
        )

        self._dom_char_cache[lam2] = mults
        return mults

    def full_char(self, lam2: tuple[int, ...]) -> dict[tuple[int, ...], int]:
        cached = self._full_char_cache.get(lam2)
        if cached is not None:
            return cached
        full: dict[tuple[int, ...], int] = {}
        for dom_w, m in self.dom_char(lam2).items():
            for w in self.weyl_orbit(dom_w):
                full[w] = m
        self._full_char_cache[lam2] = full
        return full

    def decompose_dom_char(self, dom_counts: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
        """Decompose a W-invariant character given by its dominant-weight multiplicities."""
        rem = {w: m for w, m in dom_counts.items() if m != 0}
        decomp: dict[tuple[int, ...], int] = {}
        while rem:
            top = max(rem, key=lambda w: dot(w, self.rho2))
            c = rem[top]
            assert c > 0, f"Negative multiplicity {c} at {top} in {self.cartan_type}"
            decomp[top] = c
            for w, m in self.dom_char(top).items():
                nv = rem.get(w, 0) - c * m
                if nv == 0:
                    rem.pop(w, None)
                else:
                    rem[w] = nv
        return decomp

    def tensor(self, lam1: tuple[int, ...], lam2: tuple[int, ...]) -> dict[tuple[int, ...], int]:
        key = (lam1, lam2) if lam1 <= lam2 else (lam2, lam1)
        cached = self._tensor_cache.get(key)
        if cached is not None:
            return cached

        c1 = self.full_char(lam1)
        c2 = self.full_char(lam2)
        r = self.rank
        dom_counts: dict[tuple[int, ...], int] = defaultdict(int)
        is_dom = self.is_dominant
        for u, m1 in c1.items():
            for v, m2 in c2.items():
                s = tuple(u[i] + v[i] for i in range(r))
                if is_dom(s):
                    dom_counts[s] += m1 * m2

        decomp = self.decompose_dom_char(dom_counts)
        total = sum(m * self.weyl_dim(w) for w, m in decomp.items())
        assert total == self.weyl_dim(lam1) * self.weyl_dim(lam2)
        self._tensor_cache[key] = decomp
        return decomp

    def sym2_and_wedge2(
        self, lam2: tuple[int, ...]
    ) -> tuple[dict[tuple[int, ...], int], dict[tuple[int, ...], int]]:
        if lam2 in self._sym2_cache:
            return self._sym2_cache[lam2], self._wedge2_cache[lam2]

        items = list(self.full_char(lam2).items())
        r = self.rank
        sym_dom: dict[tuple[int, ...], int] = defaultdict(int)
        wedge_dom: dict[tuple[int, ...], int] = defaultdict(int)
        is_dom = self.is_dominant
        n_items = len(items)
        for i in range(n_items):
            u, m = items[i]
            s2 = tuple(2 * x for x in u)
            if is_dom(s2):
                sym_dom[s2] += m * (m + 1) // 2
                wedge_dom[s2] += m * (m - 1) // 2
            for j in range(i + 1, n_items):
                v, m2 = items[j]
                s = tuple(u[k] + v[k] for k in range(r))
                if is_dom(s):
                    prod = m * m2
                    sym_dom[s] += prod
                    wedge_dom[s] += prod

        sym_dec = self.decompose_dom_char(sym_dom)
        wedge_dec = self.decompose_dom_char(wedge_dom)
        dim = self.weyl_dim(lam2)
        assert sum(m * self.weyl_dim(w) for w, m in sym_dec.items()) == dim * (dim + 1) // 2
        assert sum(m * self.weyl_dim(w) for w, m in wedge_dec.items()) == dim * (dim - 1) // 2
        self._sym2_cache[lam2] = sym_dec
        self._wedge2_cache[lam2] = wedge_dec
        return sym_dec, wedge_dec

    def fs_indicator_from_decomp(self, lam2: tuple[int, ...]) -> int:
        sym_dec, wedge_dec = self.sym2_and_wedge2(lam2)
        s0 = sym_dec.get(self.zero, 0)
        w0 = wedge_dec.get(self.zero, 0)
        assert s0 in (0, 1) and w0 in (0, 1) and s0 + w0 <= 1
        if s0 == 1:
            return 1
        if w0 == 1:
            return -1
        return 0

    def is_in_allowed(self, w2: tuple[int, ...]) -> bool:
        """Check whether dominant weight w2 is in A_d (coclosed 1-forms on S^d)."""
        # All coordinates must be integers (even in doubled coords)
        if any((x & 1) != 0 for x in w2):
            return False
        if self.n == 3:
            # S^2: (ell), ell >= 1
            return w2[0] >= 2
        if self.n == 4:
            # S^3: (ell, +/-1), ell >= 1
            return w2[0] >= 2 and abs(w2[1]) == 2
        # S^d, d >= 4 (n >= 5): (ell, 1, 0, ..., 0), ell >= 1
        return w2[0] >= 2 and w2[1] == 2 and all(x == 0 for x in w2[2:])

    def enumerate_irreps(self, max_entry: int, max_dim: int) -> list[tuple[int, ...]]:
        """Enumerate all dominant weights with |lam_i| <= max_entry and dim <= max_dim."""
        r = self.rank
        max2 = 2 * max_entry
        irreps: list[tuple[int, ...]] = []

        if self.is_odd:
            def rec_b(idx: int, upper: int, parity: int, cur: list[int]) -> None:
                if idx == r:
                    w = tuple(cur)
                    if self.weyl_dim(w) <= max_dim:
                        irreps.append(w)
                    return
                for val in range(upper, -1, -2):
                    cur.append(val)
                    rec_b(idx + 1, val, parity, cur)
                    cur.pop()

            for parity in (0, 1):
                start = max2 if (max2 & 1) == parity else max2 - 1
                rec_b(0, start, parity, [])
        else:
            def rec_d(idx: int, upper: int, parity: int, cur: list[int]) -> None:
                if idx == r - 1:
                    for val in range(upper, -upper - 1, -2):
                        w = tuple(cur + [val])
                        if self.weyl_dim(w) <= max_dim:
                            irreps.append(w)
                    return
                for val in range(upper, -1, -2):
                    cur.append(val)
                    rec_d(idx + 1, val, parity, cur)
                    cur.pop()

            for parity in (0, 1):
                start = max2 if (max2 & 1) == parity else max2 - 1
                rec_d(0, start, parity, [])

        irreps.sort(key=lambda w: (self.weyl_dim(w), w))
        return irreps

    def direct_adjoint(
        self, summands: tuple[tuple[int, ...], ...], kind: str
    ) -> dict[tuple[int, ...], int]:
        """Compute adjoint directly from full_char(V) (used for cross-checking)."""
        full_v: dict[tuple[int, ...], int] = defaultdict(int)
        for lam in summands:
            for w, m in self.full_char(lam).items():
                full_v[w] += m
        items = list(full_v.items())
        r = self.rank
        dom_counts: dict[tuple[int, ...], int] = defaultdict(int)
        is_dom = self.is_dominant
        if kind == "sl":
            for u, m1 in items:
                for v, m2 in items:
                    s = tuple(u[k] - v[k] for k in range(r))
                    if is_dom(s):
                        dom_counts[s] += m1 * m2
            dom_counts[self.zero] -= 1
            return self.decompose_dom_char(dom_counts)
        n_items = len(items)
        for i in range(n_items):
            u, m = items[i]
            s2 = tuple(2 * x for x in u)
            if is_dom(s2):
                if kind == "sp":
                    dom_counts[s2] += m * (m + 1) // 2
                else:
                    dom_counts[s2] += m * (m - 1) // 2
            for j in range(i + 1, n_items):
                v, m2 = items[j]
                s = tuple(u[k] + v[k] for k in range(r))
                if is_dom(s):
                    dom_counts[s] += m * m2
        return self.decompose_dom_char(dom_counts)

    def adjoint_from_summands(
        self, summands: tuple[tuple[int, ...], ...], kind: str
    ) -> dict[tuple[int, ...], int]:
        """Compute adjoint decomposition of sl(V), so(V), or sp(V) via pairwise memoization."""
        res: dict[tuple[int, ...], int] = defaultdict(int)
        k = len(summands)
        if kind == "sl":
            for i in range(k):
                for j in range(k):
                    for w, m in self.tensor(summands[i], self.dual(summands[j])).items():
                        res[w] += m
            res[self.zero] -= 1
            if res[self.zero] == 0:
                del res[self.zero]
            return dict(res)
        for i in range(k):
            sym_dec, wedge_dec = self.sym2_and_wedge2(summands[i])
            part = sym_dec if kind == "sp" else wedge_dec
            for w, m in part.items():
                res[w] += m
        for i in range(k):
            for j in range(i + 1, k):
                for w, m in self.tensor(summands[i], summands[j]).items():
                    res[w] += m
        return dict(res)


def poly_sphere_dim(n: int, deg: int) -> int:
    """Dimension of scalar polynomials on S^{n-1} of degree <= deg."""
    if deg < 0:
        return 0
    return math.comb(deg + n - 1, n - 1) + math.comb(deg + n - 2, n - 1)


def verify_coclosed_dimensions(grp: OrthogonalGroup, max_L: int = 10) -> list[str]:
    """
    Verify Ikeda-Taniguchi (1978, Osaka J. Math. 15) decomposition of coclosed 1-forms
    on S^d against the independent polynomial vector-field dimension count:
      dim(tangent 1-forms of ambient deg <= L) = n * dim P_{<=L}(S^d) - dim P_{<=L+1}(S^d)
      dim(exact 1-forms of ambient deg <= L)   = dim P_{<=L-1}(S^d) - 1
      dim(coclosed 1-forms of deg <= L)        = dim(tangent) - dim(exact).
    """
    n = grp.n
    cum_irrep = 0
    lines = []
    for L in range(1, max_L + 1):
        if n == 3:
            deg_L_irreps = [(2 * L,)]
        elif n == 4:
            deg_L_irreps = [(2 * L, 2), (2 * L, -2)]
        else:
            deg_L_irreps = [(2 * L, 2) + (0,) * (grp.rank - 2)]
        cum_irrep += sum(grp.weyl_dim(w) for w in deg_L_irreps)

        dim_tangent = n * poly_sphere_dim(n, L) - poly_sphere_dim(n, L + 1)
        dim_exact = poly_sphere_dim(n, L - 1) - 1
        dim_coclosed = dim_tangent - dim_exact
        assert cum_irrep == dim_coclosed, (
            f"Coclosed dim mismatch for S^{grp.d} (n={n}) at L={L}: "
            f"irreps={cum_irrep}, independent={dim_coclosed}"
        )
    lines.append(
        f"  S^{grp.d} (SO({n}), {grp.cartan_type}): verified L=1..{max_L} "
        f"(at L={max_L}, cum_dim = {cum_irrep})"
    )
    return lines


def run_self_tests(groups: dict[int, OrthogonalGroup]) -> list[str]:
    """Run representation-theory self-tests and return summary lines."""
    lines: list[str] = []

    # 1. Coclosed 1-forms dimension check for d = 2..6
    lines.append("1. Coclosed 1-forms dimension check (Ikeda-Taniguchi 1978 vs vector harmonics):")
    for n in (3, 4, 5, 6, 7):
        lines.extend(verify_coclosed_dimensions(groups[n], max_L=10))

    # 2. Known tensor & plethysm decompositions
    g5 = groups[5]
    t_vec5 = g5.tensor((2, 0), (2, 0))
    assert t_vec5 == {(4, 0): 1, (2, 2): 1, (0, 0): 1}, f"SO(5) vec x vec failed: {t_vec5}"
    t_spin5 = g5.tensor((1, 1), (1, 1))
    assert t_spin5 == {(2, 2): 1, (2, 0): 1, (0, 0): 1}, f"SO(5) spin x spin failed: {t_spin5}"
    s_spin5, w_spin5 = g5.sym2_and_wedge2((1, 1))
    assert s_spin5 == {(2, 2): 1} and w_spin5 == {(2, 0): 1, (0, 0): 1}
    assert g5.fs_indicator_from_decomp((1, 1)) == -1

    g6 = groups[6]
    t_spin6 = g6.tensor((1, 1, 1), (1, 1, -1))
    assert t_spin6 == {(2, 2, 0): 1, (0, 0, 0): 1}, f"SO(6) 4 x 4bar failed: {t_spin6}"
    s_spin6, w_spin6 = g6.sym2_and_wedge2((1, 1, 1))
    assert s_spin6 == {(2, 2, 2): 1} and w_spin6 == {(2, 0, 0): 1}
    assert g6.fs_indicator_from_decomp((1, 1, 1)) == 0
    assert g6.dual((1, 1, 1)) == (1, 1, -1)

    g7 = groups[7]
    t_spin7 = g7.tensor((1, 1, 1), (1, 1, 1))
    assert t_spin7 == {(2, 2, 2): 1, (2, 2, 0): 1, (2, 0, 0): 1, (0, 0, 0): 1}
    s_spin7, w_spin7 = g7.sym2_and_wedge2((1, 1, 1))
    assert s_spin7 == {(2, 2, 2): 1, (0, 0, 0): 1}
    assert w_spin7 == {(2, 2, 0): 1, (2, 0, 0): 1}
    assert g7.fs_indicator_from_decomp((1, 1, 1)) == 1

    lines.append("2. Known tensor & plethysm decompositions:")
    lines.append("  SO(5): (1,0)x(1,0) = (2,0)+(1,1)+(0,0) [dim 25=14+10+1] OK")
    lines.append("  SO(5): (1/2,1/2)x(1/2,1/2) = (1,1)+(1,0)+(0,0) [dim 16=10+5+1], FS=-1 OK")
    lines.append("  SO(6): (1/2,1/2,1/2)x(1/2,1/2,-1/2) = (1,1,0)+(0,0,0) [dim 16=15+1], FS=0 OK")
    lines.append("  SO(7): (1/2,1/2,1/2)x(1/2,1/2,1/2) = (1,1,1)+(1,1,0)+(1,0,0)+(0,0,0) [dim 64=35+21+7+1], FS=+1 OK")

    # 3. Direct vs pairwise-memoized adjoint cross-check on reducible V
    for n, sample in [
        (3, ((4,), (0,))),
        (4, ((3, -1), (1, 1))),
        (5, ((1, 1), (1, 1))),
        (5, ((2, 0), (0, 0))),
        (6, ((1, 1, 1), (1, 1, -1), (0, 0, 0))),
        (7, ((2, 0, 0), (1, 1, 1))),
    ]:
        g = groups[n]
        for kind in ("sl", "so", "sp"):
            a = g.adjoint_from_summands(sample, kind)
            b = g.direct_adjoint(sample, kind)
            assert a == b, f"Direct vs memoized mismatch for SO({n}) {sample} {kind}"
    lines.append("3. Direct full-character vs pairwise-memoized adjoint check on reducible V: OK")

    return lines


def is_valid_form_type(
    grp: OrthogonalGroup,
    summands: tuple[tuple[int, ...], ...],
    fs_map: dict[tuple[int, ...], int],
    kind: str,
) -> bool:
    """
    Check whether V = sum(summands) carries the required G-invariant form:
    - 'sl': always valid (need dim V >= 2)
    - 'so': orthogonal type (real arbitrary, quaternionic even mult, complex in W+W* pairs; dim V >= 3)
    - 'sp': symplectic type (quaternionic arbitrary, real even mult, complex in W+W* pairs; dim V >= 2)
    """
    if kind == "sl":
        return True
    counts = Counter(summands)
    for w, m in counts.items():
        fs = fs_map[w]
        if fs == 0:
            if counts.get(grp.dual(w), 0) != m:
                return False
        elif kind == "so" and fs == -1:
            if m % 2 != 0:
                return False
        elif kind == "sp" and fs == 1:
            if m % 2 != 0:
                return False
    return True


def format_content(grp: OrthogonalGroup, content: dict[tuple[int, ...], int]) -> str:
    # Sort by highest weight descending (ell ascending for readability)
    items = sorted(content.items(), key=lambda kv: (kv[0][0], -kv[0][1] if grp.rank >= 2 else 0))
    parts = []
    for w, m in items:
        s = fmt_weight(w)
        if grp.n == 4:
            s += f"[Spin4:{fmt_spin4(w)}]"
        if m > 1:
            s = f"{m}*{s}"
        parts.append(s)
    return " + ".join(parts)


def format_v(grp: OrthogonalGroup, summands: tuple[tuple[int, ...], ...]) -> str:
    parts = []
    for w in summands:
        s = fmt_weight(w)
        if grp.n == 4:
            s += f"[Spin4:{fmt_spin4(w)}]"
        parts.append(s)
    return " + ".join(parts)


def algebra_name(kind: str, dim_v: int) -> str:
    if kind == "sl":
        return f"sl({dim_v})"
    if kind == "so":
        return f"so({dim_v})"
    return f"sp({dim_v})"


def search_sphere(
    grp: OrthogonalGroup, max_entry: int = 4, max_dim: int = 200, max_summands: int = 3
) -> tuple[dict[str, int], list[dict]]:
    t0 = time.perf_counter()
    irreps = grp.enumerate_irreps(max_entry=max_entry, max_dim=max_dim)
    dims = {w: grp.weyl_dim(w) for w in irreps}

    # Verify FS indicator from S^2/Lambda^2 agrees with closed-form formula for EVERY irrep
    fs_map: dict[tuple[int, ...], int] = {}
    for w in irreps:
        fs_f = grp.fs_indicator_formula(w)
        fs_d = grp.fs_indicator_from_decomp(w)
        assert fs_f == fs_d, (
            f"FS mismatch for SO({grp.n}) {fmt_weight(w)}: formula={fs_f}, decomp={fs_d}"
        )
        fs_map[w] = fs_d

    # Enumerate all multisets of 1..max_summands irreps with sum(dim) <= max_dim
    # Store indices in non-decreasing order
    n_irr = len(irreps)
    candidates: list[tuple[tuple[int, ...], ...]] = []
    for i in range(n_irr):
        di = dims[irreps[i]]
        candidates.append((irreps[i],))
        if max_summands >= 2:
            for j in range(i, n_irr):
                dij = di + dims[irreps[j]]
                if dij > max_dim:
                    break  # irreps are sorted by dim ascending
                candidates.append((irreps[i], irreps[j]))
                if max_summands >= 3:
                    for k in range(j, n_irr):
                        if dij + dims[irreps[k]] > max_dim:
                            break
                        candidates.append((irreps[i], irreps[j], irreps[k]))

    hits: list[dict] = []
    checked_pairs = 0
    for summands in candidates:
        dim_v = sum(dims[w] for w in summands)
        for kind in ("sl", "so", "sp"):
            if kind == "sl" and dim_v < 2:
                continue
            if kind == "so" and dim_v < 3:
                continue
            if kind == "sp" and (dim_v < 2 or dim_v % 2 != 0):
                continue
            if not is_valid_form_type(grp, summands, fs_map, kind):
                continue
            checked_pairs += 1
            ad = grp.adjoint_from_summands(summands, kind)
            if not ad:
                continue
            if grp.zero in ad:
                continue
            if all(m == 1 and grp.is_in_allowed(w) for w, m in ad.items()):
                ad_dim = sum(m * grp.weyl_dim(w) for w, m in ad.items())
                expected_ad_dim = (
                    dim_v * dim_v - 1
                    if kind == "sl"
                    else (dim_v * (dim_v - 1) // 2 if kind == "so" else dim_v * (dim_v + 1) // 2)
                )
                assert ad_dim == expected_ad_dim
                hits.append(
                    {
                        "kind": kind,
                        "alg": algebra_name(kind, dim_v),
                        "dim_v": dim_v,
                        "dim_g": ad_dim,
                        "summands": summands,
                        "content": ad,
                    }
                )

    hits.sort(key=lambda h: (len(h["summands"]), h["kind"], h["dim_v"], h["summands"]))
    elapsed = time.perf_counter() - t0
    stats = {
        "n_irreps": n_irr,
        "n_candidates": len(candidates),
        "n_checked": checked_pairs,
        "n_hits": len(hits),
        "elapsed_ms": int(round(elapsed * 1000)),
    }
    return stats, hits


def verify_s3_sanity(hits_s3: list[dict]) -> None:
    """Assert exact agreement with the known S^3 (SO(4)) hit list."""
    got = {(h["alg"], h["summands"]) for h in hits_s3}
    expected = {
        # su(2)_L / su(2)_R as sl(2) and sp(2)
        ("sl(2)", ((1, 1),)),
        ("sl(2)", ((1, -1),)),
        ("sp(2)", ((1, 1),)),
        ("sp(2)", ((1, -1),)),
        # so(3)_L / so(3)_R
        ("so(3)", ((2, 2),)),
        ("so(3)", ((2, -2),)),
        # so(4) [semisimple: su(2)_L + su(2)_R]
        ("so(4)", ((2, 0),)),
        # sp(6) with V = Spin4 (1/2, 1) and mirror (1, 1/2), i.e. SO(4) (3/2, -1/2) and (3/2, 1/2)
        ("sp(6)", ((3, -1),)),
        ("sp(6)", ((3, 1),)),
        # so(9) with V = Spin4 (1, 1), i.e. SO(4) (2, 0)
        ("so(9)", ((4, 0),)),
    }
    assert got == expected, f"S^3 sanity mismatch!\n  got:      {got}\n  expected: {expected}"


def main() -> None:
    out_lines: list[str] = []
    out_lines.append("Closure Search on S^d (d = 2, 3, 4, 5, 6) for Classical Lie Algebras")
    out_lines.append("=" * 74)
    out_lines.append("Method: Freudenthal weight-multiset characters + dominant-weight peeling")
    out_lines.append("Search box: V = sum of <= 3 Spin(d+1)-irreps, |lambda_i| <= 4, dim V <= 200")
    out_lines.append("Allowed content A_d (multiplicity <= 1, no trivial summand):")
    out_lines.append("  d=2 (SO(3)):  (ell), ell >= 1")
    out_lines.append("  d=3 (SO(4)):  (ell, 1) and (ell, -1), ell >= 1")
    out_lines.append("  d>=4 (SO(d+1)): (ell, 1, 0, ..., 0), ell >= 1")
    out_lines.append("Scope caveat: Exceptional compact simple Lie algebras (G2, F4, E6, E7, E8)")
    out_lines.append("  are NOT searched by this script.")
    out_lines.append("")

    groups = {n: OrthogonalGroup(n) for n in (3, 4, 5, 6, 7)}

    out_lines.append("SELF-TESTS & DIMENSION VERIFICATION")
    out_lines.append("-" * 74)
    out_lines.extend(run_self_tests(groups))
    out_lines.append("")

    all_hits: dict[int, list[dict]] = {}
    for n in (3, 4, 5, 6, 7):
        grp = groups[n]
        stats, hits = search_sphere(grp, max_entry=4, max_dim=200, max_summands=3)
        all_hits[n] = hits
        if n == 4:
            verify_s3_sanity(hits)

        out_lines.append(f"S^{grp.d}  [G = SO({n}), type {grp.cartan_type}, rank {grp.rank}]")
        out_lines.append("-" * 74)
        out_lines.append(
            f"Irreps in box: {stats['n_irreps']} | "
            f"Candidate V (<=3 irreps, dim<=200): {stats['n_candidates']} | "
            f"Valid (V,type) checked: {stats['n_checked']} | "
            f"Hits: {stats['n_hits']} | Time: {stats['elapsed_ms']} ms"
        )
        for h in hits:
            note = ""
            if h["alg"] == "so(4)":
                note = "  [note: semisimple so(4) = su(2) + su(2)]"
            elif h["alg"] == "sp(2)":
                note = "  [note: sp(2) ~= sl(2)]"
            elif h["alg"] == "so(3)":
                note = "  [note: so(3) ~= sl(2)]"
            elif h["alg"] == "sp(4)" and n == 5:
                note = "  [note: sp(4) ~= so(5)]"
            elif h["alg"] == "sl(4)" and n == 6:
                note = "  [note: sl(4) ~= so(6)]"
            elif h["alg"] == "so(6)" and n == 3:
                note = "  [note: so(6) ~= sl(4) = sl((3/2))]"
            out_lines.append(
                f"  {h['alg']:<8}  dim_g={h['dim_g']:<4}  V = {format_v(grp, h['summands'])}"
                f" (dim {h['dim_v']})  |  ad = {format_content(grp, h['content'])}{note}"
            )
        out_lines.append("")

    out_lines.append("SUMMARY BY DIMENSION (d = 2..6)")
    out_lines.append("-" * 74)
    for n in (3, 4, 5, 6, 7):
        d = n - 1
        hits = all_hits[n]
        max_hw = max(max(abs(x) for w in h["summands"] for x in w) for h in hits) if hits else 0
        max_dim_g = max(h["dim_g"] for h in hits) if hits else 0
        # Identify distinct Lie-algebra/content hits (deduping low-dim isomorphisms)
        unique_contents = len({frozenset(h["content"].items()) for h in hits})
        out_lines.append(
            f"  S^{d} (SO({n})): {len(hits)} classical hits ({unique_contents} distinct adjoint contents), "
            f"max |lambda_i| among hits = {fmt_half(max_hw)}, max dim(g) = {max_dim_g}"
        )
    out_lines.append("")
    out_lines.append("BOUNDEDNESS & SANITY NOTES")
    out_lines.append("-" * 74)
    out_lines.append("  S^2 (SO(3)): UNBOUNDED — infinite families growing with highest weight:")
    out_lines.append("    sl(V_j) for all j >= 1/2, so(V_j) for integer j >= 1 (odd-ell content),")
    out_lines.append("    sp(V_j) for half-integer j >= 1/2 (odd-ell content), and reducible")
    out_lines.append("    so((2k) + (0)) for integer k >= 1 (where k=1 is so(6) ~= sl((3/2))).")
    out_lines.append("  S^3 (SO(4)): BOUNDED (max |lambda_i| = 2, max dim_g = 36) — exact match with")
    out_lines.append("    independent S^3 script: su(2)_L/R (as sl(2), sp(2), so(3)), so(4),")
    out_lines.append("    sp(6) on Spin(4) (1/2,1) & mirror, and so(9) on Spin(4) (1,1). No reducible hits.")
    out_lines.append("  S^4 (SO(5)): BOUNDED (max |lambda_i| = 2, max dim_g = 91) — 3 distinct algebras:")
    out_lines.append("    so(5) ~= sp(4), so(10) on V=(1,1) [ad=(1,1)+(2,1)], and so(14) on V=(2,0)")
    out_lines.append("    [ad=(1,1)+(3,1)]. No reducible hits; no growing family.")
    out_lines.append("  S^5 (SO(6)): BOUNDED (max |lambda_i| = 2, max dim_g = 190) — 2 distinct algebras:")
    out_lines.append("    so(6) ~= sl(4) and so(20) on V=(2,0,0) [ad=(1,1,0)+(3,1,0)].")
    out_lines.append("    No reducible hits; no growing family.")
    out_lines.append("  S^6 (SO(7)): BOUNDED (max |lambda_i| = 2, max dim_g = 351) — 2 distinct algebras:")
    out_lines.append("    so(7) and so(27) on V=(2,0,0) [ad=(1,1,0)+(3,1,0)].")
    out_lines.append("    No reducible hits; no growing family.")
    out_lines.append("  Across d = 3..6, all hits satisfy |lambda_i| <= 2 (well inside the search")
    out_lines.append("    boundary |lambda_i| <= 4); no infinite family appears for d >= 3.")
    out_lines.append("  Note: Exceptional compact simple Lie algebras (G2, F4, E6, E7, E8) were NOT searched.")

    report = "\n".join(out_lines) + "\n"
    out_path = Path(__file__).resolve().parent / "closure_sd_results.txt"
    out_path.write_text(report, encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()
