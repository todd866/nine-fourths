"""Exact verification of three small matrix-commutator statements.

Part 1 (4 x 4 Laurent-polynomial family whose t -> 0 limit is 3 x 3 product):
  - Claim 1a: For all 729 triples of 3 x 3 matrix units,
      F = tr(alpha(X) * [beta(Y), eta(Z)])
    has no negative powers of t and constant term tr(XYZ).
  - Claim 1b: Exactly 7 of the 729 triples have a non-zero positive-power term.
  - Claim 1c: Removing the three extra units E(1,3), E(2,1), E(3,2) keeps F free
    of negative powers of t, and changes the constant term on exactly one triple:
    X = Y = Z = E(0,0), where it becomes 0 instead of 1.

Part 2 (4 x 4 block identity in 2 + 2 blocks):
  - Claim 2: For Xu = [[0, A], [0, R]], Yu = [[S, B], [0, 0]], Zt = [[0, D], [0, 0]]:
      tr(x * Yu * Zt) = tr(x21 * S * D),
      tr(Xu * y * Zt) = tr(R * y21 * D),
      [[0, A], [0, 0]] * [[S, B], [0, 0]] = 0.

Part 3 (3 x 3 Weyl basis over Q(w), w^2 + w + 1 = 0):
  - Claim 3a: Bracket rule [T(s), T(t)] = eps(s1*t2 - s2*t1 mod 3) * T(s+t) on
    all 64 ordered pairs.
  - Claim 3b: Nine commuting pairs [a(b,h), d(b,h)] = 0 and count of vanishing
    brackets among all 81 ordered pairs ((b,h), (b',h')).
  - Claim 3c: Pairwise non-proportionality and exact rank over Q(w) of all 84
    triples of coordinate vectors A(i,j) and D(i,j) compared against the line rules.
  - Claim 3d: Every 5-element subset of AG(2, 3) (all 126) contains an affine line
    (3 collinear points among the 12 lines).

usage: verify_small_cases.py [--selftest]
"""
import sys

sys.dont_write_bytecode = True

from fractions import Fraction
from itertools import combinations


# ---------------------------------------------------------------------------
# Exact Laurent polynomials in t over Z
# ---------------------------------------------------------------------------


class LaurentPoly:
    """Exact Laurent polynomial in t with integer coefficients."""

    __slots__ = ("coeffs",)

    def __init__(self, coeffs=None):
        d = {}
        if coeffs is not None:
            for exp, val in coeffs.items():
                if not isinstance(exp, int) or isinstance(exp, bool):
                    raise TypeError("exponent must be int")
                if not isinstance(val, int) or isinstance(val, bool):
                    raise TypeError("coefficient must be int")
                if val:
                    d[exp] = val
        self.coeffs = d

    @staticmethod
    def zero():
        return LP_ZERO

    @staticmethod
    def monomial(coeff, exp=0):
        return LaurentPoly({exp: coeff}) if coeff else LP_ZERO

    def __add__(self, other):
        if not isinstance(other, LaurentPoly):
            return NotImplemented
        out = dict(self.coeffs)
        for e, c in other.coeffs.items():
            nv = out.get(e, 0) + c
            if nv:
                out[e] = nv
            elif e in out:
                del out[e]
        return LaurentPoly(out)

    def __sub__(self, other):
        if not isinstance(other, LaurentPoly):
            return NotImplemented
        out = dict(self.coeffs)
        for e, c in other.coeffs.items():
            nv = out.get(e, 0) - c
            if nv:
                out[e] = nv
            elif e in out:
                del out[e]
        return LaurentPoly(out)

    def __neg__(self):
        return LaurentPoly({e: -c for e, c in self.coeffs.items()})

    def __mul__(self, other):
        if isinstance(other, int) and not isinstance(other, bool):
            if other == 0 or not self.coeffs:
                return LP_ZERO
            return LaurentPoly({e: c * other for e, c in self.coeffs.items()})
        if not isinstance(other, LaurentPoly):
            return NotImplemented
        if not self.coeffs or not other.coeffs:
            return LP_ZERO
        out = {}
        for e1, c1 in self.coeffs.items():
            for e2, c2 in other.coeffs.items():
                e = e1 + e2
                out[e] = out.get(e, 0) + c1 * c2
        return LaurentPoly(out)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __eq__(self, other):
        if not isinstance(other, LaurentPoly):
            return False
        return self.coeffs == other.coeffs

    def __bool__(self):
        return bool(self.coeffs)

    def const_term(self):
        return self.coeffs.get(0, 0)

    def has_negative_power(self):
        return any(e < 0 for e in self.coeffs)

    def has_positive_power(self):
        return any(e > 0 for e in self.coeffs)

    def __str__(self):
        if not self.coeffs:
            return "0"
        parts = []
        for e in sorted(self.coeffs.keys()):
            c = self.coeffs[e]
            sign = "-" if c < 0 else "+"
            ac = -c if c < 0 else c
            if e == 0:
                term = str(ac)
            elif e == 1:
                term = "t" if ac == 1 else "%d*t" % ac
            else:
                term = "t^%d" % e if ac == 1 else "%d*t^%d" % (ac, e)
            if not parts:
                parts.append(term if c > 0 else ("-" + term))
            else:
                parts.append(" %s %s" % (sign, term))
        return "".join(parts)

    __repr__ = __str__


LP_ZERO = LaurentPoly()
LP_ONE = LaurentPoly({0: 1})


# ---------------------------------------------------------------------------
# Exact field Q(w) with w^2 + w + 1 = 0 and matrix helpers
# Reused from checks/verify_n3_polar.py (lines 29-211).
# ---------------------------------------------------------------------------


class Qw:
    """Exact element a + b*w of Q(w) with w^2 + w + 1 = 0."""

    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    @staticmethod
    def _coerce(x):
        if isinstance(x, Qw):
            return x
        if isinstance(x, (int, Fraction)) and not isinstance(x, bool):
            return Qw(x, 0)
        return NotImplemented

    def __add__(self, other):
        o = Qw._coerce(other)
        if o is NotImplemented:
            return NotImplemented
        return Qw(self.a + o.a, self.b + o.b)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = Qw._coerce(other)
        if o is NotImplemented:
            return NotImplemented
        return Qw(self.a - o.a, self.b - o.b)

    def __rsub__(self, other):
        o = Qw._coerce(other)
        if o is NotImplemented:
            return NotImplemented
        return o.__sub__(self)

    def __neg__(self):
        return Qw(-self.a, -self.b)

    def __mul__(self, other):
        o = Qw._coerce(other)
        if o is NotImplemented:
            return NotImplemented
        # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w
        ac = self.a * o.a
        bd = self.b * o.b
        return Qw(ac - bd, self.a * o.b + self.b * o.a - bd)

    def __rmul__(self, other):
        return self.__mul__(other)

    def inv(self):
        norm = self.a * self.a - self.a * self.b + self.b * self.b
        if norm == 0:
            raise ZeroDivisionError("division by zero in Q(w)")
        return Qw((self.a - self.b) / norm, -self.b / norm)

    def __truediv__(self, other):
        o = Qw._coerce(other)
        if o is NotImplemented:
            return NotImplemented
        return self * o.inv()

    def __rtruediv__(self, other):
        o = Qw._coerce(other)
        if o is NotImplemented:
            return NotImplemented
        return o * self.inv()

    def __eq__(self, other):
        o = Qw._coerce(other)
        if o is NotImplemented:
            return False
        return self.a == o.a and self.b == o.b

    def __bool__(self):
        return bool(self.a or self.b)

    def __repr__(self):
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return "(%s)*w" % self.b
        return "(%s + (%s)*w)" % (self.a, self.b)


def mat_zeros(r, c, zero):
    return [[zero for _ in range(c)] for _ in range(r)]


def mat_eye(n, one, zero):
    m = mat_zeros(n, n, zero)
    for i in range(n):
        m[i][i] = one
    return m


def mat_add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def mat_sub(a, b):
    return [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]


def mat_scale(s, a):
    return [[s * x for x in r] for r in a]


def mat_mul(a, b, zero):
    n, k, c = len(a), len(b), len(b[0])
    out = mat_zeros(n, c, zero)
    for i in range(n):
        ai = a[i]
        oi = out[i]
        for t in range(k):
            x = ai[t]
            if x:
                bt = b[t]
                for j in range(c):
                    if bt[j]:
                        oi[j] = oi[j] + x * bt[j]
    return out


def mat_comm(a, b, zero):
    return mat_sub(mat_mul(a, b, zero), mat_mul(b, a, zero))


def mat_trace(a, zero):
    s = zero
    for i in range(len(a)):
        s = s + a[i][i]
    return s


def mat_pow(a, e, one, zero):
    n = len(a)
    out = mat_eye(n, one, zero)
    for _ in range(e):
        out = mat_mul(out, a, zero)
    return out


def unit_mat(n, r, c, one, zero):
    m = mat_zeros(n, n, zero)
    m[r][c] = one
    return m


def rref_rank(cols):
    """Exact rank of a list of column vectors over any exact field."""
    if not cols:
        return 0
    nrows = len(cols[0])
    ncols = len(cols)
    aug = [[cols[j][i] for j in range(ncols)] for i in range(nrows)]
    row = 0
    for col in range(ncols):
        piv = None
        for r in range(row, nrows):
            if aug[r][col]:
                piv = r
                break
        if piv is None:
            continue
        aug[row], aug[piv] = aug[piv], aug[row]
        pv = aug[row][col]
        aug[row] = [x / pv for x in aug[row]]
        for r in range(nrows):
            if r != row and aug[r][col]:
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[row][j] for j in range(ncols)]
        row += 1
        if row == nrows:
            break
    return row


# ---------------------------------------------------------------------------
# Part 1: 4 x 4 Laurent-polynomial family whose limit is the 3 x 3 product
# ---------------------------------------------------------------------------


def check_part_1(
    alpha_e13_sign=-1,
    u2_val=1,
    beta_extra=(2, 1),
    quiet=False,
):
    I_set = (0, 2, 3)
    J_set = (0, 1, 3)
    K_set = (0, 1, 2)
    u = {0: 0, 2: u2_val, 3: 0}
    v = {0: 0, 1: 0, 3: 1}
    w = {0: 0, 1: 1, 2: 0}

    ij_pairs = [(i, j) for i in I_set for j in J_set]
    jk_pairs = [(j, k) for j in J_set for k in K_set]
    ki_pairs = [(k, i) for k in K_set for i in I_set]

    def build_family(include_extra):
        alphas = {}
        for i, j in ij_pairs:
            m = mat_zeros(4, 4, LP_ZERO)
            m[i][j] = LaurentPoly.monomial(1, u[i] - v[j])
            if include_extra and (i, j) == (0, 0):
                m[1][3] = m[1][3] + LaurentPoly.monomial(alpha_e13_sign, 0)
            alphas[(i, j)] = m

        betas = {}
        for j, k in jk_pairs:
            m = mat_zeros(4, 4, LP_ZERO)
            m[j][k] = LaurentPoly.monomial(1, v[j] - w[k])
            if include_extra and (j, k) == (0, 0):
                br, bc = beta_extra
                m[br][bc] = m[br][bc] + LaurentPoly.monomial(1, 0)
            betas[(j, k)] = m

        etas = {}
        for k, i in ki_pairs:
            m = mat_zeros(4, 4, LP_ZERO)
            m[k][i] = LaurentPoly.monomial(1, w[k] - u[i])
            if include_extra and (k, i) == (0, 0):
                m[3][2] = m[3][2] + LaurentPoly.monomial(1, 0)
            etas[(k, i)] = m

        return alphas, betas, etas

    # Claims 1a and 1b (with extra units)
    alphas, betas, etas = build_family(include_extra=True)
    comms = {
        (jk, ki): mat_comm(betas[jk], etas[ki], LP_ZERO)
        for jk in jk_pairs
        for ki in ki_pairs
    }

    triples_checked = 0
    pos_triples = []
    for i, j in ij_pairs:
        ax = alphas[(i, j)]
        for jp, k in jk_pairs:
            for kp, ip in ki_pairs:
                F = mat_trace(mat_mul(ax, comms[((jp, k), (kp, ip))], LP_ZERO), LP_ZERO)
                if F.has_negative_power():
                    raise AssertionError(
                        "Claim 1a failed (negative power of t) for X=%s, Y=%s, Z=%s: F=%s"
                        % ((i, j), (jp, k), (kp, ip), F)
                    )
                want_const = 1 if (j == jp and k == kp and ip == i) else 0
                got_const = F.const_term()
                if got_const != want_const:
                    raise AssertionError(
                        "Claim 1a failed (constant term %d != %d) for X=%s, Y=%s, Z=%s: F=%s"
                        % (got_const, want_const, (i, j), (jp, k), (kp, ip), F)
                    )
                if F.has_positive_power():
                    pos_triples.append((((i, j), (jp, k), (kp, ip)), F))
                triples_checked += 1

    assert triples_checked == 729, "expected 729 triples, checked %d" % triples_checked
    if not quiet:
        print(
            "Part 1 (Claim 1a): no negative powers of t and constant term = tr(XYZ) on all %d triples: ok"
            % triples_checked
        )

    if len(pos_triples) != 7:
        raise AssertionError(
            "Claim 1b failed: expected 7 triples with positive powers of t, got %d"
            % len(pos_triples)
        )
    if not quiet:
        print(
            "Part 1 (Claim 1b): %d of %d triples have a non-zero positive power of t: ok"
            % (len(pos_triples), triples_checked)
        )
        for (x_idx, y_idx, z_idx), poly in pos_triples:
            print("  X=%s Y=%s Z=%s : F = %s" % (x_idx, y_idx, z_idx, poly))

    # Claim 1c (without extra units)
    alphas0, betas0, etas0 = build_family(include_extra=False)
    comms0 = {
        (jk, ki): mat_comm(betas0[jk], etas0[ki], LP_ZERO)
        for jk in jk_pairs
        for ki in ki_pairs
    }

    mismatches = []
    triples_no_extra = 0
    for i, j in ij_pairs:
        ax = alphas0[(i, j)]
        for jp, k in jk_pairs:
            for kp, ip in ki_pairs:
                F0 = mat_trace(mat_mul(ax, comms0[((jp, k), (kp, ip))], LP_ZERO), LP_ZERO)
                if F0.has_negative_power():
                    raise AssertionError(
                        "Claim 1c failed (negative power of t without extra units) for X=%s, Y=%s, Z=%s: F=%s"
                        % ((i, j), (jp, k), (kp, ip), F0)
                    )
                want_const = 1 if (j == jp and k == kp and ip == i) else 0
                if F0.const_term() != want_const:
                    mismatches.append((((i, j), (jp, k), (kp, ip)), F0, want_const))
                triples_no_extra += 1

    assert triples_no_extra == 729, "expected 729 triples, checked %d" % triples_no_extra
    if (
        len(mismatches) != 1
        or mismatches[0][0] != ((0, 0), (0, 0), (0, 0))
        or mismatches[0][1].const_term() != 0
        or mismatches[0][2] != 1
    ):
        raise AssertionError(
            "Claim 1c failed: unexpected mismatches without extra units: %s"
            % (mismatches,)
        )

    if not quiet:
        (x_idx, y_idx, z_idx), poly, want_c = mismatches[0]
        print(
            "Part 1 (Claim 1c): without extra units, no negative powers and %d of %d triples differs from tr(XYZ): ok"
            % (len(mismatches), triples_no_extra)
        )
        print(
            "  X=%s Y=%s Z=%s : F = %s (const=%d, tr(XYZ)=%d)"
            % (x_idx, y_idx, z_idx, poly, poly.const_term(), want_c)
        )


# ---------------------------------------------------------------------------
# Part 2: 4 x 4 block identity (2 + 2 blocks)
# ---------------------------------------------------------------------------


def block_4x4(m11, m12, m21, m22):
    return [
        [m11[0][0], m11[0][1], m12[0][0], m12[0][1]],
        [m11[1][0], m11[1][1], m12[1][0], m12[1][1]],
        [m21[0][0], m21[0][1], m22[0][0], m22[0][1]],
        [m21[1][0], m21[1][1], m22[1][0], m22[1][1]],
    ]


def get_block(m, br, bc):
    r0, c0 = 2 * br, 2 * bc
    return [
        [m[r0][c0], m[r0][c0 + 1]],
        [m[r0 + 1][c0], m[r0 + 1][c0 + 1]],
    ]


def check_part_2(use_x12_in_first=False, quiet=False):
    Z2 = mat_zeros(2, 2, 0)
    Z4 = mat_zeros(4, 4, 0)
    units2 = [
        ((r, c), unit_mat(2, r, c, 1, 0))
        for r in range(2)
        for c in range(2)
    ]
    units4 = [
        ((r, c), unit_mat(4, r, c, 1, 0))
        for r in range(4)
        for c in range(4)
    ]

    # First identity: tr(x * Yu * Zt) = tr(x21 * S * D)
    # Check all 16 * 4 * 4 * 4 = 1024 unit tuples (x, S, B, D), plus
    # single-block basis tuples (S, 0) and (0, B) spanning all of Yu.
    id1_unit_count = 0
    for x_lbl, x in units4:
        x_blk = get_block(x, 0, 1) if use_x12_in_first else get_block(x, 1, 0)
        for s_lbl, S in units2:
            for b_lbl, B in units2:
                Yu = block_4x4(S, B, Z2, Z2)
                for d_lbl, D in units2:
                    Zt = block_4x4(Z2, D, Z2, Z2)
                    lhs = mat_trace(mat_mul(mat_mul(x, Yu, 0), Zt, 0), 0)
                    rhs = mat_trace(mat_mul(mat_mul(x_blk, S, 0), D, 0), 0)
                    if lhs != rhs:
                        raise AssertionError(
                            "Claim 2 (first identity) failed for x=E%s, S=E%s, B=E%s, D=E%s: %d != %d"
                            % (x_lbl, s_lbl, b_lbl, d_lbl, lhs, rhs)
                        )
                    id1_unit_count += 1

    # Single-block basis for Yu (spans full 8-dim space of (S, B))
    yu_basis = [(("S", lbl), M, Z2) for lbl, M in units2] + [
        (("B", lbl), Z2, M) for lbl, M in units2
    ]
    id1_basis_count = 0
    for x_lbl, x in units4:
        x_blk = get_block(x, 0, 1) if use_x12_in_first else get_block(x, 1, 0)
        for yu_lbl, S, B in yu_basis:
            Yu = block_4x4(S, B, Z2, Z2)
            for d_lbl, D in units2:
                Zt = block_4x4(Z2, D, Z2, Z2)
                lhs = mat_trace(mat_mul(mat_mul(x, Yu, 0), Zt, 0), 0)
                rhs = mat_trace(mat_mul(mat_mul(x_blk, S, 0), D, 0), 0)
                if lhs != rhs:
                    raise AssertionError(
                        "Claim 2 (first identity, basis) failed for x=E%s, Yu=%s, D=E%s: %d != %d"
                        % (x_lbl, yu_lbl, d_lbl, lhs, rhs)
                    )
                id1_basis_count += 1

    # Second identity: tr(Xu * y * Zt) = tr(R * y21 * D)
    # Check all 16 * 4 * 4 * 4 = 1024 unit tuples (y, A, R, D), plus
    # single-block basis tuples (A, 0) and (0, R) spanning all of Xu.
    id2_unit_count = 0
    for y_lbl, y in units4:
        y21 = get_block(y, 1, 0)
        for a_lbl, A in units2:
            for r_lbl, R in units2:
                Xu = block_4x4(Z2, A, Z2, R)
                for d_lbl, D in units2:
                    Zt = block_4x4(Z2, D, Z2, Z2)
                    lhs = mat_trace(mat_mul(mat_mul(Xu, y, 0), Zt, 0), 0)
                    rhs = mat_trace(mat_mul(mat_mul(R, y21, 0), D, 0), 0)
                    if lhs != rhs:
                        raise AssertionError(
                            "Claim 2 (second identity) failed for y=E%s, A=E%s, R=E%s, D=E%s: %d != %d"
                            % (y_lbl, a_lbl, r_lbl, d_lbl, lhs, rhs)
                        )
                    id2_unit_count += 1

    xu_basis = [(("A", lbl), M, Z2) for lbl, M in units2] + [
        (("R", lbl), Z2, M) for lbl, M in units2
    ]
    id2_basis_count = 0
    for y_lbl, y in units4:
        y21 = get_block(y, 1, 0)
        for xu_lbl, A, R in xu_basis:
            Xu = block_4x4(Z2, A, Z2, R)
            for d_lbl, D in units2:
                Zt = block_4x4(Z2, D, Z2, Z2)
                lhs = mat_trace(mat_mul(mat_mul(Xu, y, 0), Zt, 0), 0)
                rhs = mat_trace(mat_mul(mat_mul(R, y21, 0), D, 0), 0)
                if lhs != rhs:
                    raise AssertionError(
                        "Claim 2 (second identity, basis) failed for y=E%s, Xu=%s, D=E%s: %d != %d"
                        % (y_lbl, xu_lbl, d_lbl, lhs, rhs)
                    )
                id2_basis_count += 1

    # Zero product: [[0, A], [0, 0]] * [[S, B], [0, 0]] = 0
    zero_prod_count = 0
    for a_lbl, A in units2:
        M_left = block_4x4(Z2, A, Z2, Z2)
        for s_lbl, S in units2:
            for b_lbl, B in units2:
                M_right = block_4x4(S, B, Z2, Z2)
                prod = mat_mul(M_left, M_right, 0)
                if prod != Z4:
                    raise AssertionError(
                        "Claim 2 (zero product) failed for A=E%s, S=E%s, B=E%s"
                        % (a_lbl, s_lbl, b_lbl)
                    )
                zero_prod_count += 1

    # Fixed dense integer matrices (all entries non-zero)
    dense_cases = [
        (
            [[2, -3, 5, 7], [11, 13, -17, 19], [23, -29, 31, -37], [-41, 43, 47, -53]],
            [[-1, 4, -6, 8], [9, -10, 12, -14], [15, 16, -18, 20], [-21, 22, -24, 25]],
            [[3, -2], [5, 7]],
            [[-4, 9], [6, -11]],
            [[8, -5], [-3, 13]],
            [[12, 17], [-19, 2]],
            [[-7, 14], [11, -3]],
        ),
        (
            [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16]],
            [[17, 18, 19, 20], [21, 22, 23, 24], [25, 26, 27, 28], [29, 30, 31, 32]],
            [[2, 3], [5, 7]],
            [[11, 13], [17, 19]],
            [[23, 29], [31, 37]],
            [[41, 43], [47, 53]],
            [[59, 61], [67, 71]],
        ),
        (
            [[-9, 3, -1, 6], [4, -8, 2, -5], [7, -2, -6, 1], [-3, 5, 8, -4]],
            [[6, -7, 3, -2], [-5, 1, -9, 4], [8, -3, 2, -6], [-1, 9, -4, 7]],
            [[-6, 1], [4, -9]],
            [[2, -7], [-5, 3]],
            [[-8, 5], [9, -2]],
            [[3, -4], [-7, 6]],
            [[5, -1], [-3, 8]],
        ),
    ]
    for idx, (x, y, A, R, S, B, D) in enumerate(dense_cases):
        Xu = block_4x4(Z2, A, Z2, R)
        Yu = block_4x4(S, B, Z2, Z2)
        Zt = block_4x4(Z2, D, Z2, Z2)
        x_blk = get_block(x, 0, 1) if use_x12_in_first else get_block(x, 1, 0)
        y21 = get_block(y, 1, 0)

        lhs1 = mat_trace(mat_mul(mat_mul(x, Yu, 0), Zt, 0), 0)
        rhs1 = mat_trace(mat_mul(mat_mul(x_blk, S, 0), D, 0), 0)
        if lhs1 != rhs1:
            raise AssertionError(
                "Claim 2 (first identity) failed on dense case %d: %d != %d"
                % (idx + 1, lhs1, rhs1)
            )
        lhs2 = mat_trace(mat_mul(mat_mul(Xu, y, 0), Zt, 0), 0)
        rhs2 = mat_trace(mat_mul(mat_mul(R, y21, 0), D, 0), 0)
        if lhs2 != rhs2:
            raise AssertionError(
                "Claim 2 (second identity) failed on dense case %d: %d != %d"
                % (idx + 1, lhs2, rhs2)
            )
        prod = mat_mul(block_4x4(Z2, A, Z2, Z2), Yu, 0)
        if prod != Z4:
            raise AssertionError("Claim 2 (zero product) failed on dense case %d" % (idx + 1))

    if not quiet:
        print(
            "Part 2 (Claim 2): block trace identities (%d+%d unit/basis tuples each), zero product (%d unit triples), and %d dense integer cases: ok"
            % (id1_unit_count, id1_basis_count, zero_prod_count, len(dense_cases))
        )


# ---------------------------------------------------------------------------
# Part 3: 3 x 3 Weyl basis over Q(w)
# ---------------------------------------------------------------------------


def check_part_3(
    a_t02_exp=2,
    a_rule_mode="j_or_ipj",
    quiet=False,
):
    # Construction of U, V, and T(a,b) reused verbatim from
    # checks/verify_n3_polar.py (lines 388-429).
    ZERO = Qw(0, 0)
    ONE = Qw(1, 0)
    W = Qw(0, 1)
    W2 = Qw(-1, -1)
    Z3 = mat_zeros(3, 3, ZERO)
    I3 = mat_eye(3, ONE, ZERO)

    assert W * W + W + ONE == ZERO, "w^2 + w + 1 != 0"
    assert W * W == W2, "w^2 != -1 - w"
    assert W * W2 == ONE, "w^3 != 1"
    w_pows = [ONE, W, W2]

    U = [
        [ONE, ZERO, ZERO],
        [ZERO, W, ZERO],
        [ZERO, ZERO, W2],
    ]
    V = mat_zeros(3, 3, ZERO)
    for i in range(3):
        V[(i + 1) % 3][i] = ONE

    assert mat_mul(U, V, ZERO) == mat_scale(W, mat_mul(V, U, ZERO)), "UV != w VU"
    assert mat_mul(U, mat_pow(U, 2, ONE, ZERO), ZERO) == I3, "U^3 != I"
    assert mat_mul(V, mat_pow(V, 2, ONE, ZERO), ZERO) == I3, "V^3 != I"

    denom = W2 - W
    U_pows = [mat_pow(U, a, ONE, ZERO) for a in range(3)]
    V_pows = [mat_pow(V, b, ONE, ZERO) for b in range(3)]

    modes = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    T = {}
    for a, b in modes:
        scalar = w_pows[(a * b) % 3] / denom
        T[(a, b)] = mat_scale(scalar, mat_mul(U_pows[a], V_pows[b], ZERO))

    # Claim 3a: bracket rule on all 64 ordered pairs
    eps_map = {0: ZERO, 1: ONE, 2: -ONE}
    pairs_3a = 0
    for s in modes:
        for t in modes:
            d = (s[0] * t[1] - s[1] * t[0]) % 3
            got = mat_comm(T[s], T[t], ZERO)
            if d == 0:
                want = Z3
            else:
                s_plus_t = ((s[0] + t[0]) % 3, (s[1] + t[1]) % 3)
                want = mat_scale(eps_map[d], T[s_plus_t])
            if got != want:
                raise AssertionError(
                    "Claim 3a failed for s=%s, t=%s (d=%d): got %s != want %s"
                    % (s, t, d, got, want)
                )
            pairs_3a += 1
    assert pairs_3a == 64, "expected 64 pairs, got %d" % pairs_3a
    if not quiet:
        print("Part 3 (Claim 3a): Weyl bracket rule on all %d ordered pairs: ok" % pairs_3a)

    # Claim 3b: nine commuting pairs a(b,h), d(b,h) and count over all 81 pairs
    labels = [(i, j) for i in range(3) for j in range(3)]
    a_mats = {}
    d_mats = {}
    for i, j in labels:
        b = w_pows[i]
        h = w_pows[j]
        h_t02 = w_pows[(a_t02_exp * j) % 3]
        a_m = mat_add(
            mat_add(T[(1, 0)], mat_scale(b, T[(2, 0)])),
            mat_add(mat_scale(b * h, T[(0, 1)]), mat_scale(h_t02, T[(0, 2)])),
        )
        d_m = mat_add(
            mat_add(T[(1, 1)], mat_scale(h, T[(2, 2)])),
            mat_add(mat_scale(b * b * h, T[(1, 2)]), mat_scale(b, T[(2, 1)])),
        )
        a_mats[(i, j)] = a_m
        d_mats[(i, j)] = d_m

    for lbl in labels:
        comm = mat_comm(a_mats[lbl], d_mats[lbl], ZERO)
        if comm != Z3:
            raise AssertionError(
                "Claim 3b failed: [a%s, d%s] != 0 (got %s)" % (lbl, lbl, comm)
            )

    vanishing_81 = 0
    total_81 = 0
    for lbl1 in labels:
        for lbl2 in labels:
            total_81 += 1
            if mat_comm(a_mats[lbl1], d_mats[lbl2], ZERO) == Z3:
                vanishing_81 += 1
    assert total_81 == 81
    if not quiet:
        print(
            "Part 3 (Claim 3b): [a(b,h), d(b,h)] = 0 on all %d pairs (%d of %d ordered pairs ((b,h),(b',h')) vanish): ok"
            % (len(labels), vanishing_81, total_81)
        )

    # Claim 3c: pairwise non-proportionality and linear dependence of all 84 triples
    A_vecs = {}
    D_vecs = {}
    for i, j in labels:
        b = w_pows[i]
        h = w_pows[j]
        A_vecs[(i, j)] = [ONE, b, b * h, w_pows[(2 * j) % 3]]
        D_vecs[(i, j)] = [ONE, h, b * b * h, b]

    pair_count = 0
    for p, q in combinations(labels, 2):
        if rref_rank([A_vecs[p], A_vecs[q]]) != 2:
            raise AssertionError("Claim 3c failed: A%s and A%s are proportional" % (p, q))
        if rref_rank([D_vecs[p], D_vecs[q]]) != 2:
            raise AssertionError("Claim 3c failed: D%s and D%s are proportional" % (p, q))
        pair_count += 1
    assert pair_count == 36

    triple_count = 0
    dep_A_count = 0
    dep_D_count = 0
    dep_both_count = 0
    for p, q, r in combinations(labels, 3):
        triple_count += 1
        rank_A = rref_rank([A_vecs[p], A_vecs[q], A_vecs[r]])
        rank_D = rref_rank([D_vecs[p], D_vecs[q], D_vecs[r]])
        dep_A = rank_A < 3
        dep_D = rank_D < 3

        same_i = p[0] == q[0] == r[0]
        same_j = p[1] == q[1] == r[1]
        same_ipj = (p[0] + p[1]) % 3 == (q[0] + q[1]) % 3 == (r[0] + r[1]) % 3
        same_2ipj = (2 * p[0] + p[1]) % 3 == (2 * q[0] + q[1]) % 3 == (2 * r[0] + r[1]) % 3

        if a_rule_mode == "j_or_ipj":
            rule_A = same_j or same_ipj
        elif a_rule_mode == "i_or_ipj":
            rule_A = same_i or same_ipj
        else:
            raise ValueError("unknown a_rule_mode: %s" % a_rule_mode)
        rule_D = same_i or same_2ipj

        if dep_A != rule_A:
            raise AssertionError(
                "Claim 3c failed for A on triple (%s, %s, %s): rank=%d (dep=%s) != rule=%s"
                % (p, q, r, rank_A, dep_A, rule_A)
            )
        if dep_D != rule_D:
            raise AssertionError(
                "Claim 3c failed for D on triple (%s, %s, %s): rank=%d (dep=%s) != rule=%s"
                % (p, q, r, rank_D, dep_D, rule_D)
            )
        if dep_A:
            dep_A_count += 1
        if dep_D:
            dep_D_count += 1
        if dep_A and dep_D:
            dep_both_count += 1

    assert triple_count == 84
    if dep_A_count != 6 or dep_D_count != 6 or dep_both_count != 0:
        raise AssertionError(
            "Claim 3c failed: expected 6 A-dep, 6 D-dep, 0 both; got %d, %d, %d"
            % (dep_A_count, dep_D_count, dep_both_count)
        )
    if not quiet:
        print(
            "Part 3 (Claim 3c): %d pairs non-proportional each; all %d triples match exact rank (%d A-dependent, %d D-dependent, %d both): ok"
            % (pair_count, triple_count, dep_A_count, dep_D_count, dep_both_count)
        )

    # Claim 3d: every 5-element subset of AG(2, 3) contains an affine line
    lines = set()
    for c1 in range(3):
        for c2 in range(3):
            if (c1, c2) == (0, 0):
                continue
            for c0 in range(3):
                line = frozenset(
                    (i, j)
                    for i, j in labels
                    if (c1 * i + c2 * j) % 3 == c0
                )
                lines.add(line)

    if len(lines) != 12 or not all(len(L) == 3 for L in lines):
        raise AssertionError("Claim 3d failed: expected 12 affine lines of size 3, got %d" % len(lines))

    subset_count = 0
    for subset in combinations(labels, 5):
        s_set = frozenset(subset)
        if not any(L.issubset(s_set) for L in lines):
            raise AssertionError(
                "Claim 3d failed: 5-element subset %s contains no affine line" % (subset,)
            )
        subset_count += 1
    assert subset_count == 126
    if not quiet:
        print(
            "Part 3 (Claim 3d): all %d five-element subsets of Z_3 x Z_3 contain one of the %d affine lines: ok"
            % (subset_count, len(lines))
        )


# ---------------------------------------------------------------------------
# Runner and --selftest
# ---------------------------------------------------------------------------


def run_all(quiet=False, **kwargs):
    p1_keys = {"alpha_e13_sign", "u2_val", "beta_extra"}
    p2_keys = {"use_x12_in_first"}
    p3_keys = {"a_t02_exp", "a_rule_mode"}
    check_part_1(quiet=quiet, **{k: v for k, v in kwargs.items() if k in p1_keys})
    check_part_2(quiet=quiet, **{k: v for k, v in kwargs.items() if k in p2_keys})
    check_part_3(quiet=quiet, **{k: v for k, v in kwargs.items() if k in p3_keys})


def run_selftest():
    cases = [
        ("(1) Part 1: sign of E(1,3) in alpha flipped", {"alpha_e13_sign": 1}),
        ("(2) Part 1: u(2) changed from 1 to 0", {"u2_val": 0}),
        ("(3) Part 1: extra unit in beta changed from E(2,1) to E(1,2)", {"beta_extra": (1, 2)}),
        ("(4) Part 2: x21 replaced by x12 in first identity", {"use_x12_in_first": True}),
        ("(5) Part 3b: coefficient of T(0,2) in a(b,h) changed from h^2 to h", {"a_t02_exp": 1}),
        ("(6) Part 3c: rule for A's changed to same i or same i + j", {"a_rule_mode": "i_or_ipj"}),
    ]
    missed = []
    for desc, kw in cases:
        try:
            run_all(quiet=True, **kw)
        except AssertionError as exc:
            msg = exc.args[0] if exc.args else str(exc)
            print("CAUGHT %s -> %s" % (desc, msg))
        else:
            print("MISSED %s" % desc)
            missed.append(desc)
    if missed:
        sys.exit(1)
    print("ALL SELFTEST ERRORS CAUGHT (%d/%d)" % (len(cases), len(cases)))


def main():
    if len(sys.argv) == 2 and sys.argv[1] == "--selftest":
        run_selftest()
    elif len(sys.argv) == 1:
        try:
            run_all(quiet=False)
        except AssertionError as exc:
            msg = exc.args[0] if exc.args else str(exc)
            sys.stderr.write("CHECK FAILED: %s\n" % msg)
            sys.exit(1)
        print("ALL CHECKS PASSED")
    else:
        sys.stderr.write("usage: verify_small_cases.py [--selftest]\n")
        sys.exit(2)


if __name__ == "__main__":
    main()
