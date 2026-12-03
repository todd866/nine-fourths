"""Exact integer check of the commutator-contains-product family for
p >= 1, k >= p^3, m = p + k, N = m + k.

Checks on every pair of m x m matrix units for (p, k) in
(1,1), (1,2), (1,3), (1,5), (2,8), (2,9):
  - L(Y) R(Z) = D0(Z) B0(Y)
  - Claim C: leading m x m block of [beta(Y), eta(Z)] equals Y Z
and on every triple of matrix units for (1,1), (1,2), (1,3):
  - Claim D: tr(alpha(X) [beta(Y), eta(Z)]) = tr(X Y Z).

usage: verify_bracket_family.py [--selftest]
"""
import sys

sys.dont_write_bytecode = True


def sp_unit(r, c):
    return {r: {c: 1}}


def sp_slice(mat, r0, r1, c0, c1):
    out = {}
    for r, row in mat.items():
        if r0 <= r < r1:
            sub = {}
            for c, v in row.items():
                if c0 <= c < c1 and v:
                    sub[c - c0] = v
            if sub:
                out[r - r0] = sub
    return out


def sp_place(dst, src, r_off, c_off, sign=1):
    for r, row in src.items():
        dr = dst.setdefault(r + r_off, {})
        for c, v in row.items():
            if v:
                dc = c + c_off
                assert dc not in dr, ("overlapping block placement", r + r_off, dc)
                dr[dc] = sign * v


def sp_mul(a, b):
    out = {}
    for r, row_a in a.items():
        out_r = {}
        for k, v in row_a.items():
            row_b = b.get(k)
            if row_b:
                for c, w in row_b.items():
                    out_r[c] = out_r.get(c, 0) + v * w
        out_r = {c: val for c, val in out_r.items() if val}
        if out_r:
            out[r] = out_r
    return out


def sp_sub(a, b):
    out = {}
    for r in a.keys() | b.keys():
        ra = a.get(r)
        rb = b.get(r)
        if rb is None:
            out[r] = dict(ra)
        elif ra is None:
            out[r] = {c: -v for c, v in rb.items()}
        else:
            row = {}
            for c in ra.keys() | rb.keys():
                v = ra.get(c, 0) - rb.get(c, 0)
                if v:
                    row[c] = v
            if row:
                out[r] = row
    return out


def sp_comm(a, b):
    return sp_sub(sp_mul(a, b), sp_mul(b, a))


def sp_leading(a, m):
    out = {}
    for r, row in a.items():
        if r < m:
            sub = {c: v for c, v in row.items() if c < m and v}
            if sub:
                out[r] = sub
    return out


def sp_trace(a):
    total = 0
    for r, row in a.items():
        v = row.get(r, 0)
        if v:
            total += v
    return total


def build_y_data(Y, p, k, bad_b1=False):
    m = p + k
    A = sp_slice(Y, 0, p, 0, p)
    B = sp_slice(Y, p, m, 0, p)
    Y1 = sp_slice(Y, 0, m, p, m)
    B0 = sp_slice(B, 0, p, 0, p)
    B1 = sp_slice(B, 0, k - p, 0, p) if bad_b1 else sp_slice(B, p, k, 0, p)

    L = {}
    p2 = p * p
    for t, row in B0.items():
        for j, val in row.items():
            if val:
                jp_t = j * p + t
                for i in range(p):
                    c = i * p2 + jp_t
                    L.setdefault(i, {})[c] = val

    beta = {}
    # beta11 = [[A, L], [B, 0]]
    sp_place(beta, A, 0, 0)
    sp_place(beta, L, 0, p)
    sp_place(beta, B, p, 0)
    # beta12 = Y1
    sp_place(beta, Y1, 0, m)
    # beta21 = [[A, L], [B1, 0]]
    sp_place(beta, A, m, 0)
    sp_place(beta, L, m, p)
    sp_place(beta, B1, m + p, 0)

    return B0, L, beta


def build_z_data(Z, p, k, eta12_sign=-1, swap_r=False):
    m = p + k
    C = sp_slice(Z, 0, p, 0, p)
    D = sp_slice(Z, 0, p, p, m)
    Z1 = sp_slice(Z, p, m, 0, m)
    D0 = sp_slice(D, 0, p, 0, p)
    D1 = sp_slice(D, 0, p, p, k)

    R = {}
    p2 = p * p
    for r_idx, row in D0.items():
        for c_idx, val in row.items():
            if val:
                if swap_r:
                    t, i = r_idx, c_idx
                else:
                    i, t = r_idx, c_idx
                ip2_t = i * p2 + t
                for j in range(p):
                    c = ip2_t + j * p
                    R.setdefault(c, {})[j] = val

    eta = {}
    # eta11 = [[C, D], [R, 0]]
    sp_place(eta, C, 0, 0)
    sp_place(eta, D, 0, p)
    sp_place(eta, R, p, 0)
    # eta12 = eta12_sign * [[C, D1], [R, 0]]
    sp_place(eta, C, 0, m, sign=eta12_sign)
    sp_place(eta, D1, 0, m + p, sign=eta12_sign)
    sp_place(eta, R, p, m, sign=eta12_sign)
    # eta21 = Z1
    sp_place(eta, Z1, m, 0)

    return D0, R, eta


def alpha(X):
    # alpha(X) = diag(X, 0_k) has identical nonzero entries in sparse form.
    out = {}
    for r, row in X.items():
        out[r] = dict(row)
    return out


def check_case(p, k, check_claim_d=False, eta12_sign=-1, bad_b1=False, swap_r=False, quiet=False):
    assert p >= 1 and k >= p * p * p, ("invalid (p, k)", p, k)
    m = p + k
    N = m + k
    ceil_half = (N + 1) // 2

    units = [(r, c, sp_unit(r, c)) for r in range(m) for c in range(m)]
    y_cache = [(r, c, U, *build_y_data(U, p, k, bad_b1=bad_b1)) for r, c, U in units]
    z_cache = [(r, c, U, *build_z_data(U, p, k, eta12_sign=eta12_sign, swap_r=swap_r)) for r, c, U in units]
    x_cache = [(r, c, U, alpha(U)) for r, c, U in units] if check_claim_d else None

    pairs = 0
    triples = 0
    for yr, yc, Y, B0, L, beta_y in y_cache:
        for zr, zc, Z, D0, R, eta_z in z_cache:
            got_lr = sp_mul(L, R)
            want_lr = sp_mul(D0, B0)
            assert got_lr == want_lr, (
                "L R != D0 B0 for (p=%d, k=%d), Y=E_%d,%d, Z=E_%d,%d" % (p, k, yr, yc, zr, zc),
                got_lr,
                want_lr,
            )

            comm_yz = sp_comm(beta_y, eta_z)
            got_c = sp_leading(comm_yz, m)
            want_yz = sp_mul(Y, Z)
            assert got_c == want_yz, (
                "Claim C failed for (p=%d, k=%d), Y=E_%d,%d, Z=E_%d,%d" % (p, k, yr, yc, zr, zc),
                got_c,
                want_yz,
            )
            pairs += 1

            if check_claim_d:
                for xr, xc, X, alpha_x in x_cache:
                    got_d = sp_trace(sp_mul(alpha_x, comm_yz))
                    want_d = sp_trace(sp_mul(X, want_yz))
                    assert got_d == want_d, (
                        "Claim D failed for (p=%d, k=%d), X=E_%d,%d, Y=E_%d,%d, Z=E_%d,%d"
                        % (p, k, xr, xc, yr, yc, zr, zc),
                        got_d,
                        want_d,
                    )
                    triples += 1

    if not quiet:
        print("m = %d, N = %d, ceil(N/2) = %d" % (m, N, ceil_half))
        if check_claim_d:
            print(
                "(p=%d, k=%d): L R = D0 B0, Claim C on all %d pairs, Claim D on all %d triples: ok"
                % (p, k, pairs, triples)
            )
        else:
            print(
                "(p=%d, k=%d): L R = D0 B0 and Claim C on all %d pairs: ok"
                % (p, k, pairs)
            )


def run_all(quiet=False, eta12_sign=-1, bad_b1=False, swap_r=False):
    claim_c_cases = [(1, 1), (1, 2), (1, 3), (1, 5), (2, 8), (2, 9)]
    claim_d_cases = {(1, 1), (1, 2), (1, 3)}
    for p, k in claim_c_cases:
        check_case(
            p,
            k,
            check_claim_d=(p, k) in claim_d_cases,
            eta12_sign=eta12_sign,
            bad_b1=bad_b1,
            swap_r=swap_r,
            quiet=quiet,
        )


def run_selftest():
    cases = [
        ("(1) eta12 without the minus sign", {"eta12_sign": 1}),
        ("(2) beta21 built with B truncated to its first k - p rows instead of B1", {"bad_b1": True}),
        ("(3) R[c][j] = D0[t][i]", {"swap_r": True}),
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
        sys.stderr.write("usage: verify_bracket_family.py [--selftest]\n")
        sys.exit(2)


if __name__ == "__main__":
    main()
