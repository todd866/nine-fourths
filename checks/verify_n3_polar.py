"""Exact check of the N = 3 polar-form constructions on the sphere and torus.

Part A (sphere, over Q):
  Spin-1 rational representation (Sz, Sp, Sm), Laplacian Lap, spin-2 basis
  p_0..p_4, polar form B(W, W') = ([Lap^{-1} W, W'] + [Lap^{-1} W', W]) / 2,
  and Claim A: 6 Dec(B(W, W')) = X Y for all 2 x 2 matrices X, Y.

Part B (torus, over Q(w) with w^2 + w + 1 = 0):
  Clock/shift matrices U, V, mode basis T(a, b) for (a, b) in (Z/3)^2 \\ {0},
  Laplacian 1 (double commutator, eigenvalues 3 and 6) and Laplacian 2
  (Zeitlin, eigenvalues 1 and 2), and Claim B: Dec(B(W, W')) = c X Y with
  c = 1/12 (Laplacian 1) and c = 1/4 (Laplacian 2) for all X, Y.

A factor of 2: the note's polar form is B_Q(W, W') = Q(W + W') - Q(W) - Q(W'), with no 1/2.
The B used here is half of that. So the note's constants are 3 where this script has 6
(sphere), and 1/6 and 1/2 where it has 1/12 and 1/4 (the two tori). The statements agree.

Reviewed against note.tex, Proposition "One evaluation and the polar form", part (c).

usage: verify_n3_polar.py [--selftest]
"""
import sys

sys.dont_write_bytecode = True

from fractions import Fraction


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
        if isinstance(x, (int, Fraction)):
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


def flatten(m):
    return [x for row in m for x in row]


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


def solve_in_basis(mat, basis, zero):
    """Express mat = sum_j c_j basis[j] by exact Gauss-Jordan elimination and
    assert the reconstruction equals mat."""
    k = len(basis)
    bvecs = [flatten(b) for b in basis]
    mvec = flatten(mat)
    nrows = len(mvec)
    aug = [[bvecs[j][i] for j in range(k)] + [mvec[i]] for i in range(nrows)]
    piv_cols = []
    row = 0
    for col in range(k):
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
                aug[r] = [aug[r][j] - f * aug[row][j] for j in range(k + 1)]
        piv_cols.append(col)
        row += 1
        if row == nrows:
            break
    assert len(piv_cols) == k, "basis is not linearly independent"
    coeffs = [aug[i][k] for i in range(k)]
    recon = mat_zeros(len(mat), len(mat[0]), zero)
    for c, b in zip(coeffs, basis):
        if c:
            recon = mat_add(recon, mat_scale(c, b))
    assert recon == mat, ("matrix not in span of basis", mat, recon)
    return coeffs


def check_part_a(
    s_plus_sign=-1,
    dec_c1_coeff=Fraction(1, 8),
    both_s_plus=False,
    quiet=False,
):
    F = Fraction
    ZERO = F(0)
    ONE = F(1)
    Z3 = mat_zeros(3, 3, ZERO)

    Sz = [
        [F(1), F(0), F(0)],
        [F(0), F(0), F(0)],
        [F(0), F(0), F(-1)],
    ]
    Sm = mat_zeros(3, 3, ZERO)
    for i in range(2):
        Sm[i + 1][i] = F(1)
    Sp = mat_zeros(3, 3, ZERO)
    for i in range(2):
        Sp[i][i + 1] = F((i + 1) * (2 - i))

    assert mat_comm(Sp, Sm, ZERO) == mat_scale(F(2), Sz), (
        "[Sp, Sm] != 2 Sz",
        mat_comm(Sp, Sm, ZERO),
        mat_scale(F(2), Sz),
    )

    def lap(m):
        t1 = mat_comm(Sz, mat_comm(Sz, m, ZERO), ZERO)
        t2 = mat_comm(Sp, mat_comm(Sm, m, ZERO), ZERO)
        t3 = mat_comm(Sm, mat_comm(Sp, m, ZERO), ZERO)
        return mat_add(t1, mat_scale(F(1, 2), mat_add(t2, t3)))

    p = [mat_mul(Sp, Sp, ZERO)]
    for j in range(4):
        p.append(mat_scale(F(1, 4 - j), mat_comm(Sm, p[j], ZERO)))

    for j in range(5):
        want = Z3 if j == 0 else mat_scale(F(j), p[j - 1])
        got = mat_comm(Sp, p[j], ZERO)
        assert got == want, ("[Sp, p_%d] != %d p_%d" % (j, j, j - 1), got, want)

    assert mat_comm(Sm, p[4], ZERO) == Z3, (
        "[Sm, p_4] != 0",
        mat_comm(Sm, p[4], ZERO),
        Z3,
    )

    for j in range(5):
        got = lap(p[j])
        want = mat_scale(F(6), p[j])
        assert got == want, ("Lap p_%d != 6 p_%d" % (j, j), got, want)

    assert lap(Sp) == mat_scale(F(2), Sp), ("Lap Sp != 2 Sp", lap(Sp), mat_scale(F(2), Sp))
    assert lap(Sm) == mat_scale(F(2), Sm), ("Lap Sm != 2 Sm", lap(Sm), mat_scale(F(2), Sm))

    rank = rref_rank([flatten(pj) for pj in p])
    assert rank == 5, ("p_0..p_4 not linearly independent", rank, 5)
    if not quiet:
        print("Part A (sphere): spin-1 brackets, Lap eigenvalues, and independence of p_0..p_4: ok")

    E11 = unit_mat(2, 0, 0, ONE, ZERO)
    E12 = unit_mat(2, 0, 1, ONE, ZERO)
    E21 = unit_mat(2, 1, 0, ONE, ZERO)
    E22 = unit_mat(2, 1, 1, ONE, ZERO)

    def g(a):
        return mat_add(mat_scale(a[0], Sp), mat_scale(a[1], Sm))

    def s_plus(a):
        t0 = mat_add(p[1], p[0])
        t1 = mat_add(p[3], mat_scale(F(2 * s_plus_sign), p[2]))
        return mat_add(mat_scale(a[0], t0), mat_scale(a[1], t1))

    def s_minus(a):
        t0 = mat_sub(p[1], p[0])
        t1 = mat_add(p[3], mat_scale(F(2), p[2]))
        return mat_add(mat_scale(a[0], t0), mat_scale(a[1], t1))

    def dec(m):
        c0, c1, c2, _c3, c4 = solve_in_basis(m, p, ZERO)
        out = mat_add(mat_scale(c0, E11), mat_scale(c4, E22))
        out = mat_add(out, mat_scale(c1 * dec_c1_coeff, mat_sub(E21, E12)))
        out = mat_add(out, mat_scale(c2 * F(1, 6), mat_add(E21, E12)))
        return out

    units2 = [
        (r, c, unit_mat(2, r, c, ONE, ZERO))
        for r in range(2)
        for c in range(2)
    ]

    pairs = 0
    for xr, xc, X in units2:
        x = (X[0][0], X[1][0])
        u = (X[0][1], X[1][1])
        w_g = g(x)
        w_s = s_plus(u) if both_s_plus else s_minus(u)
        W = mat_add(w_g, w_s)
        invW = mat_add(mat_scale(F(1, 2), w_g), mat_scale(F(1, 6), w_s))
        assert mat_trace(W, ZERO) == ZERO, ("W not trace-free", (xr, xc), W)
        assert lap(invW) == W, ("Lap(Lap^{-1} W) != W", (xr, xc))
        for yr, yc, Y in units2:
            y = (Y[0][0], Y[0][1])
            v = (Y[1][0], Y[1][1])
            wp_g = g(v)
            wp_s = s_plus(y)
            Wp = mat_add(wp_g, wp_s)
            invWp = mat_add(mat_scale(F(1, 2), wp_g), mat_scale(F(1, 6), wp_s))
            assert mat_trace(Wp, ZERO) == ZERO, ("W' not trace-free", (yr, yc), Wp)
            assert lap(invWp) == Wp, ("Lap(Lap^{-1} W') != W'", (yr, yc))

            B = mat_scale(
                F(1, 2),
                mat_add(mat_comm(invW, Wp, ZERO), mat_comm(invWp, W, ZERO)),
            )
            got = mat_scale(F(6), dec(B))
            want = mat_mul(X, Y, ZERO)
            assert got == want, (
                "Claim A failed for X=E_%d%d, Y=E_%d%d" % (xr + 1, xc + 1, yr + 1, yc + 1),
                got,
                want,
            )
            pairs += 1
    if not quiet:
        print("Part A (sphere): Claim A (6 Dec(B(W, W')) = XY) on all %d pairs of matrix units: ok" % pairs)


def check_part_b(
    r2_sign=-1,
    dec_t01_sign=-1,
    quiet=False,
):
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

    assert mat_mul(U, V, ZERO) == mat_scale(W, mat_mul(V, U, ZERO)), (
        "UV != w VU",
        mat_mul(U, V, ZERO),
        mat_scale(W, mat_mul(V, U, ZERO)),
    )

    U_inv = mat_pow(U, 2, ONE, ZERO)
    V_inv = mat_pow(V, 2, ONE, ZERO)
    assert mat_mul(U, U_inv, ZERO) == I3, "U * U^{-1} != I"
    assert mat_mul(V, V_inv, ZERO) == I3, "V * V^{-1} != I"

    denom = W2 - W
    U_pows = [mat_pow(U, a, ONE, ZERO) for a in range(3)]
    V_pows = [mat_pow(V, b, ONE, ZERO) for b in range(3)]

    modes = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    T = {}
    for a, b in modes:
        scalar = w_pows[(a * b) % 3] / denom
        T[(a, b)] = mat_scale(scalar, mat_mul(U_pows[a], V_pows[b], ZERO))

    sign_map = {1: ONE, 2: -ONE, 0: ZERO}
    for s in modes:
        for t in modes:
            d = (s[0] * t[1] - s[1] * t[0]) % 3
            s_plus_t = ((s[0] + t[0]) % 3, (s[1] + t[1]) % 3)
            got = mat_comm(T[s], T[t], ZERO)
            if s_plus_t == (0, 0):
                assert got == Z3, ("[T%s, T%s] != 0" % (s, t), got, Z3)
            else:
                want = mat_scale(sign_map[d], T[s_plus_t])
                assert got == want, ("[T%s, T%s] != %s T%s" % (s, t, sign_map[d], s_plus_t), got, want)

    mode_list = [T[m] for m in modes]
    assert rref_rank([flatten(m) for m in mode_list]) == 8, "modes T(a,b) not linearly independent"

    axial = {(1, 0), (2, 0), (0, 1), (0, 2)}
    diag = {(1, 1), (1, 2), (2, 1), (2, 2)}
    assert axial | diag == set(modes) and not (axial & diag)

    def lap1(m):
        t1 = mat_comm(U, mat_comm(U_inv, m, ZERO), ZERO)
        t2 = mat_comm(V, mat_comm(V_inv, m, ZERO), ZERO)
        return mat_add(t1, t2)

    eigs1 = {}
    for m in modes:
        ev = Qw(3) if m in axial else Qw(6)
        eigs1[m] = ev
        got = lap1(T[m])
        want = mat_scale(ev, T[m])
        assert got == want, ("Lap1 T%s != %s T%s" % (m, ev, m), got, want)

    eigs2 = {}
    for a, b in modes:
        ra = -1 if a == 2 else a
        rb = -1 if b == 2 else b
        ev = Qw(ra * ra + rb * rb)
        want_ev = Qw(1) if (a, b) in axial else Qw(2)
        assert ev == want_ev, ("Zeitlin eigenvalue mismatch", (a, b), ev, want_ev)
        eigs2[(a, b)] = ev

    if not quiet:
        print("Part B (torus): UV = w VU, T(a,b) brackets, and Laplacian 1 & 2 eigenvalues: ok")

    def expand_modes(m):
        # Compute exact coordinates in the mode basis and assert exact reproduction.
        coeffs = {}
        recon = Z3
        for a, b in modes:
            neg_m = ((-a) % 3, (-b) % 3)
            c = -mat_trace(mat_mul(T[neg_m], m, ZERO), ZERO)
            coeffs[(a, b)] = c
            if c:
                recon = mat_add(recon, mat_scale(c, T[(a, b)]))
        assert recon == m, ("mode expansion failed to reproduce matrix", m, recon)
        return coeffs

    def apply_lap_inv(m, eigs, verify_lap=None):
        coeffs = expand_modes(m)
        out = Z3
        for k in modes:
            c = coeffs[k]
            if c:
                out = mat_add(out, mat_scale(c / eigs[k], T[k]))
        if verify_lap is not None:
            assert verify_lap(out) == m, ("Lap(Lap^{-1} M) != M", m, verify_lap(out))
        return out

    E11 = unit_mat(2, 0, 0, ONE, ZERO)
    E12 = unit_mat(2, 0, 1, ONE, ZERO)
    E21 = unit_mat(2, 1, 0, ONE, ZERO)
    E22 = unit_mat(2, 1, 1, ONE, ZERO)
    Z2 = mat_zeros(2, 2, ZERO)

    dec_map = {
        (2, 1): E11,
        (2, 2): mat_scale(-ONE, E12),
        (1, 0): E12,
        (0, 1): mat_scale(Qw(dec_t01_sign), E21),
        (0, 2): E22,
        (2, 0): E22,
        (1, 1): Z2,
        (1, 2): Z2,
    }

    def dec(m):
        coeffs = expand_modes(m)
        out = Z2
        for k in modes:
            c = coeffs[k]
            if c:
                out = mat_add(out, mat_scale(c, dec_map[k]))
        return out

    G = (T[(1, 0)], T[(2, 0)])
    H = (T[(1, 0)], T[(0, 2)])
    S = (T[(1, 1)], T[(1, 2)])
    R = (T[(1, 1)], mat_scale(Qw(r2_sign), T[(2, 1)]))

    units2 = [
        (r, c, unit_mat(2, r, c, ONE, ZERO))
        for r in range(2)
        for c in range(2)
    ]

    for label, eigs, c_scale, verify_lap in [
        ("Laplacian 1 (double commutator)", eigs1, Qw(Fraction(1, 12)), lap1),
        ("Laplacian 2 (Zeitlin)", eigs2, Qw(Fraction(1, 4)), None),
    ]:
        pairs = 0
        for xr, xc, X in units2:
            x = (X[0][0], X[1][0])
            u = (X[0][1], X[1][1])
            W_mat = mat_add(
                mat_add(mat_scale(x[0], G[0]), mat_scale(x[1], G[1])),
                mat_add(mat_scale(u[0], R[0]), mat_scale(u[1], R[1])),
            )
            invW = apply_lap_inv(W_mat, eigs, verify_lap=verify_lap)
            for yr, yc, Y in units2:
                y = (Y[0][0], Y[0][1])
                v = (Y[1][0], Y[1][1])
                Wp_mat = mat_add(
                    mat_add(mat_scale(v[0], H[0]), mat_scale(v[1], H[1])),
                    mat_add(mat_scale(y[0], S[0]), mat_scale(y[1], S[1])),
                )
                invWp = apply_lap_inv(Wp_mat, eigs, verify_lap=verify_lap)
                B = mat_scale(
                    Qw(Fraction(1, 2)),
                    mat_add(mat_comm(invW, Wp_mat, ZERO), mat_comm(invWp, W_mat, ZERO)),
                )
                got = dec(B)
                want = mat_scale(c_scale, mat_mul(X, Y, ZERO))
                assert got == want, (
                    "Claim B (%s) failed for X=E_%d%d, Y=E_%d%d"
                    % (label, xr + 1, xc + 1, yr + 1, yc + 1),
                    got,
                    want,
                )
                pairs += 1
        if not quiet:
            print("Part B (torus): Claim B for %s (c = %s) on all %d pairs of matrix units: ok" % (label, c_scale, pairs))


def run_all(quiet=False, **kwargs):
    part_a_keys = {"s_plus_sign", "dec_c1_coeff", "both_s_plus"}
    part_b_keys = {"r2_sign", "dec_t01_sign"}
    a_kw = {k: v for k, v in kwargs.items() if k in part_a_keys}
    b_kw = {k: v for k, v in kwargs.items() if k in part_b_keys}
    check_part_a(quiet=quiet, **a_kw)
    check_part_b(quiet=quiet, **b_kw)


def run_selftest():
    cases = [
        ("(1) S_plus built with p_3 + 2 p_2", {"s_plus_sign": 1}),
        ("(2) decoder coefficient 1/8 replaced by 1/6", {"dec_c1_coeff": Fraction(1, 6)}),
        ("(3) R_2 taken as +T(-1,1)", {"r2_sign": 1}),
        ("(4) decoder sends T(0,1) to +E_21", {"dec_t01_sign": 1}),
        ("(5) W and W' both built with S_plus", {"both_s_plus": True}),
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
        run_all(quiet=False)
        print("ALL CHECKS PASSED")
    else:
        sys.stderr.write("usage: verify_n3_polar.py [--selftest]\n")
        sys.exit(2)


if __name__ == "__main__":
    main()
