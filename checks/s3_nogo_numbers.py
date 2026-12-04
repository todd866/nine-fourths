#!/usr/bin/env python3
"""Exact recomputation of the S³ no-go numbers.

Definitions are taken from docs/S3_NONCOMPACT_PROOF.md (§3–§7) and
docs/S3_NOGO_PROOF.md (§1, §4, §5.3). Spins are stored doubled (n = 2j) so
every weight is an integer. All type arithmetic is exact. The spin-matrix
identity uses sympy's Clebsch–Gordan coefficients and explicit su(2)
generators; no floating-point value is an input to a PASS.

Run from turbulence-ninefourths/:

  uv run --no-project --with sympy python check/s3_nogo_numbers.py

The same text is written to check/s3_nogo_numbers.txt.
"""

from __future__ import annotations

import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path

sys.dont_write_bytecode = True

import sympy as sp
from sympy.physics.wigner import clebsch_gordan


OUT_PATH = Path(__file__).with_name("s3_nogo_numbers.txt")

# Search box cited by S3_NOGO_PROOF.md §5.3 (check/closure_sd_results.txt):
# at most 3 irreps, |λ_i| ≤ 4, dim V ≤ 200. In (a, b) labels, λ = (a+b, a−b),
# so a+b ≤ 4. Doubled spins m, n ≥ 0 with m+n ≤ 8.
BOX_SUM = 8
MAX_SUMMANDS = 3
MAX_DIM_V = 200

# Single-summand witness scan, past the search box. Doubled spin ≤ 80 is spin ≤ 40.
SCAN_MAX = 80

# Pseudo-random sample for Lemmas 4.1 and 4.3. Not a random runtime draw.
SAMPLE_SEED = 20261204
SAMPLE_SIZE = 50
SAMPLE_SPIN_MAX = 16  # doubled; spin ≤ 8

LINES: list[str] = []
FAILS = 0


def emit(status: str, name: str, detail: str) -> None:
    global FAILS
    if status == "FAIL":
        FAILS += 1
    LINES.append(f"{status}  {name}")
    if detail:
        for row in detail.rstrip("\n").split("\n"):
            LINES.append(f"      {row}")


def check(ok: bool, name: str, detail: str) -> bool:
    emit("PASS" if ok else "FAIL", name, detail)
    return ok


def fmt_half(n: int) -> str:
    """Doubled spin n = 2j as a spin label."""
    if n % 2 == 0:
        return str(n // 2)
    return f"{n}/2"


def fmt_type(t: tuple[int, int]) -> str:
    return f"({fmt_half(t[0])},{fmt_half(t[1])})"


def fmt_module(taus: tuple[tuple[int, int], ...]) -> str:
    if not taus:
        return "0"
    return " + ".join(fmt_type(t) for t in taus)


def fmt_content(types: Counter) -> str:
    items = [(t, c) for t, c in types.items() if c]
    if not items:
        return "0"
    items.sort()
    parts = []
    for t, c in items:
        parts.append(fmt_type(t) if c == 1 else f"{c}·{fmt_type(t)}")
    return " + ".join(parts)


def fmt_frac(q: Fraction) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def nz(c: Counter) -> Counter:
    return Counter({k: v for k, v in c.items() if v})


# ---------------------------------------------------------------------------
# Weight-multiset characters of SU(2) and SU(2)×SU(2)
# ---------------------------------------------------------------------------

def weights_1(n: int) -> list[int]:
    """Doubled magnetic weights of the spin-n/2 irrep: n, n−2, …, −n."""
    return list(range(n, -n - 1, -2))


def weights_4(n1: int, n2: int) -> list[tuple[int, int]]:
    return [(a, b) for a in weights_1(n1) for b in weights_1(n2)]


def tensor_alt_sym(ws: list[tuple[int, int]]) -> tuple[Counter, Counter, Counter]:
    """Characters of V⊗V, Λ²V and S²V from a list of weight occurrences.

    Λ² sums the unordered pairs of distinct occurrences. S² is that sum plus
    one doubled weight per occurrence. V⊗V sums ordered pairs. These are the
    weight-multiset operations of the character identities
    χ² = χ_{S²} + χ_{Λ²} and χ_{S²} − χ_{Λ²} = ψ²χ.
    """
    n = len(ws)
    ten: Counter = Counter()
    alt: Counter = Counter()
    for i in range(n):
        ax, ay = ws[i]
        ten[(ax + ax, ay + ay)] += 1
        for j in range(i + 1, n):
            bx, by = ws[j]
            s = (ax + bx, ay + by)
            alt[s] += 1
            ten[s] += 2
    sym = Counter(alt)
    for x, y in ws:
        sym[(x + x, y + y)] += 1
    return ten, alt, sym


def psi2(mu: Counter) -> Counter:
    out: Counter = Counter()
    for (x, y), m in mu.items():
        out[(x + x, y + y)] += m
    return out


def peel4(mu: Counter) -> Counter:
    """Type multiplicities from a Spin(4) character, by highest-weight inversion.

    The multiplicity of the irrep with highest weight (x, y) is
    μ(x,y) − μ(x+2,y) − μ(x,y+2) + μ(x+2,y+2). Every irrep's highest weight
    occurs in μ, so it is enough to evaluate the formula on the support.
    """
    out: Counter = Counter()
    for (x, y) in mu:
        if x < 0 or y < 0:
            continue
        c = mu[(x, y)] - mu[(x + 2, y)] - mu[(x, y + 2)] + mu[(x + 2, y + 2)]
        if c:
            out[(x, y)] = c
    return out


def peel1(mu: Counter) -> Counter:
    out: Counter = Counter()
    for x, m in mu.items():
        if x < 0 or m == 0:
            continue
        c = m - mu[x + 2]
        if c:
            out[x] = c
    return out


def character_of_types(types: Counter) -> Counter:
    mu: Counter = Counter()
    for (n1, n2), mult in types.items():
        if mult == 0:
            continue
        if n1 < 0 or n2 < 0:
            raise ValueError(f"negative type label {(n1, n2)}")
        for a, b in weights_4(n1, n2):
            mu[(a, b)] += mult
    return mu


def dim_types(types: Counter) -> int:
    total = 0
    for (n1, n2), mult in types.items():
        total += mult * (n1 + 1) * (n2 + 1)
    return total


def dim_tau(tau: tuple[int, int]) -> int:
    return (tau[0] + 1) * (tau[1] + 1)


def in_A(tau: tuple[int, int]) -> bool:
    """Record type: |a − b| = 1, stored doubled, so |2a − 2b| = 2."""
    return abs(tau[0] - tau[1]) == 2


def admissible(types: Counter) -> bool:
    for tau, c in types.items():
        if c <= 0:
            continue
        if c != 1 or not in_A(tau):
            return False
    return True


def su_content(tensor_types: Counter) -> Counter | None:
    """sl(V) = V⊗V with one trivial type removed. None if no trivial is there."""
    c0 = tensor_types.get((0, 0), 0)
    if c0 < 1:
        return None
    out = Counter(tensor_types)
    out[(0, 0)] = c0 - 1
    if out[(0, 0)] == 0:
        del out[(0, 0)]
    return out


def counts_of(taus: tuple[tuple[int, int], ...]) -> Counter:
    return Counter(taus)


def half_diff(a: Counter, b: Counter) -> Counter | None:
    """(a − b) / 2 when every value is an even integer. None otherwise."""
    keys = set(a) | set(b)
    out: Counter = Counter()
    for k in keys:
        v = a[k] - b[k]
        if v % 2 != 0:
            return None
        if v:
            out[k] = v // 2
    return out


# Closed forms, checked against the characters before they are used.
# Input (n1, n2) = (2a, 2b). Output labels are (2 J1, 2 J2) with J1, J2 integers.

def cg_labels(n: int, m: int) -> list[int]:
    """Doubled spins in V_{n/2} ⊗ V_{m/2}: n+m, n+m−2, …, |n−m|."""
    return list(range(n + m, abs(n - m) - 1, -2))


def closed_tensor_square(n1: int, n2: int) -> Counter:
    out: Counter = Counter()
    for d1 in cg_labels(n1, n1):
        for d2 in cg_labels(n2, n2):
            out[(d1, d2)] += 1
    return out


def closed_sym(n1: int, n2: int) -> Counter:
    out: Counter = Counter()
    par = (n1 + n2) % 2
    for j1 in range(n1 + 1):
        for j2 in range(n2 + 1):
            if (j1 + j2) % 2 == par:
                out[(2 * j1, 2 * j2)] += 1
    return out


def closed_alt(n1: int, n2: int) -> Counter:
    out: Counter = Counter()
    par = (n1 + n2) % 2
    for j1 in range(n1 + 1):
        for j2 in range(n2 + 1):
            if (j1 + j2) % 2 != par:
                out[(2 * j1, 2 * j2)] += 1
    return out


def closed_su2_tensor(n: int) -> Counter:
    return Counter({d: 1 for d in cg_labels(n, n)})


def closed_su2_sym(n: int) -> Counter:
    # S²: J ≤ n = 2a with (2a − J) even, stored as doubled label 2J.
    return Counter({2 * j: 1 for j in range(n + 1) if (n - j) % 2 == 0})


def closed_su2_alt(n: int) -> Counter:
    return Counter({2 * j: 1 for j in range(n + 1) if (n - j) % 2 == 1})


def decompose_ws(ws: list[tuple[int, int]]) -> tuple[Counter, Counter, Counter, Counter]:
    """Return (tensor types, Λ² types, S² types, raw tensor character)."""
    ten, alt, sym = tensor_alt_sym(ws)
    return peel4(ten), peel4(alt), peel4(sym), ten


def chi_1(n: int) -> Counter:
    return Counter(weights_1(n))


def tensor1(mu: Counter, nu: Counter) -> Counter:
    out: Counter = Counter()
    for a, ma in mu.items():
        for b, mb in nu.items():
            out[a + b] += ma * mb
    return out


def alt_sym_1(ws: list[int]) -> tuple[Counter, Counter, Counter]:
    n = len(ws)
    ten: Counter = Counter()
    alt: Counter = Counter()
    for i in range(n):
        ten[ws[i] + ws[i]] += 1
        for j in range(i + 1, n):
            s = ws[i] + ws[j]
            alt[s] += 1
            ten[s] += 2
    sym = Counter(alt)
    for x in ws:
        sym[x + x] += 1
    return ten, alt, sym


# ---------------------------------------------------------------------------
# Explicit spin matrices and the projection identity
# ---------------------------------------------------------------------------

def hermitian_spin(j: int):
    """Jx, Jy, Jz in the |j, m⟩ basis, m = j, j−1, …, −j. Hermitian, exact."""
    jj = sp.Integer(j)
    dim = 2 * j + 1
    ms = [jj - k for k in range(dim)]
    index = {m: i for i, m in enumerate(ms)}
    jz = sp.zeros(dim)
    jp = sp.zeros(dim)
    for m in ms:
        jz[index[m], index[m]] = m
        coef = sp.sqrt(jj * (jj + 1) - m * (m + 1))
        up = m + 1
        if up in index:
            jp[index[up], index[m]] = coef
    jm = sp.transpose(jp)
    jx = (jp + jm) / 2
    jy = (jp - jm) / (2 * sp.I)
    return jx, jy, jz, ms


def mat_zero(M) -> bool:
    for entry in M:
        if sp.simplify(entry) != 0:
            return False
    return True


def dot_state(left: dict, right: dict):
    acc = 0
    for key, amp in left.items():
        other = right.get(key)
        if other is not None:
            acc += sp.conjugate(amp) * other
    return acc


def apply_factor(amp: dict, matrix, ms_factor: list, side: str, ms_other_unused=None):
    index = {m: i for i, m in enumerate(ms_factor)}
    out: dict = {}
    for (ml, ms), a in amp.items():
        if side == "l":
            col = index[ml]
            for row, ml2 in enumerate(ms_factor):
                coef = matrix[row, col]
                if coef != 0:
                    key = (ml2, ms)
                    out[key] = out.get(key, 0) + a * coef
        else:
            col = index[ms]
            for row, ms2 in enumerate(ms_factor):
                coef = matrix[row, col]
                if coef != 0:
                    key = (ml, ms2)
                    out[key] = out.get(key, 0) + a * coef
    return out


def coupled_states(ell: int, s: int, b: int, ms_l, ms_s, ms_b):
    states = {}
    for m in ms_b:
        amp: dict = {}
        for m2 in ms_s:
            m1 = m - m2
            if m1 not in set(ms_l):
                continue
            cg = clebsch_gordan(ell, s, b, m1, m2, m)
            cg = sp.simplify(cg)
            if cg != 0:
                amp[(m1, m2)] = cg
        states[m] = amp
    return states


def reduced_matrix(apply_one, states: dict, ms_b: list):
    dim = len(ms_b)
    images = [apply_one(states[m]) for m in ms_b]
    bras = [states[m] for m in ms_b]
    R = sp.zeros(dim)
    for i in range(dim):
        for j in range(dim):
            R[i, j] = dot_state(bras[i], images[j])
    return R


def operator_identity(ell: int, s: int, b: int) -> tuple[bool, str]:
    """P Σ_i P = κ P J_i P on the total-spin-b subspace of spin-ℓ ⊗ spin-s.

    Σ_i = I ⊗ S_i acts on the frame factor. J_i = L_i ⊗ I + I ⊗ S_i.
    Generators are the Hermitian spin matrices (Condon–Shortley). The scalar
    κ is the same for the note's real-skew generators K = −i J, because both
    sides of the identity are multiplied by −i.
    """
    kappa = Fraction(
        b * (b + 1) + s * (s + 1) - ell * (ell + 1),
        2 * b * (b + 1),
    )
    Lx, Ly, Lz, ms_l = hermitian_spin(ell)
    Sx, Sy, Sz, ms_s = hermitian_spin(s)
    Bx, By, Bz, ms_b = hermitian_spin(b)
    states = coupled_states(ell, s, b, ms_l, ms_s, ms_b)

    orth_bad = []
    for i, m in enumerate(ms_b):
        for p in ms_b[i:]:
            val = sp.simplify(dot_state(states[m], states[p]))
            expect = 1 if m == p else 0
            if val != expect:
                orth_bad.append(f"⟨{m}|{p}⟩ = {val}, expected {expect}")
    if orth_bad:
        return False, "coupled basis is not orthonormal:\n" + "\n".join(orth_bad[:6])

    def make_apply(Ls, Ss):
        # J = L + S, a sum of actions on the two factors, not a composition.
        def apply_one(amp):
            out = apply_factor(amp, Ls, ms_l, "l")
            for key, val in apply_factor(amp, Ss, ms_s, "s").items():
                out[key] = out.get(key, 0) + val
            return out

        return apply_one

    def make_sigma(Ss):
        def apply_one(amp):
            return apply_factor(amp, Ss, ms_s, "s")

        return apply_one

    kappa_s = sp.Rational(kappa.numerator, kappa.denominator)
    parts = []
    ok = True
    for label, Ls, Ss, B in (
        ("x", Lx, Sx, Bx),
        ("y", Ly, Sy, By),
        ("z", Lz, Sz, Bz),
    ):
        red_J = reduced_matrix(make_apply(Ls, Ss), states, ms_b)
        red_S = reduced_matrix(make_sigma(Ss), states, ms_b)
        if not mat_zero(red_J - B):
            ok = False
            parts.append(f"J_{label} on the coupled basis is not the spin-{b} matrix")
        diff = red_S - kappa_s * red_J
        if not mat_zero(diff):
            ok = False
            shown = sp.simplify(diff[0, 0])
            parts.append(f"Σ_{label} − κ J_{label} is not zero (entry 00 = {shown})")
        else:
            hw = sp.simplify(red_S[0, 0])
            parts.append(
                f"Σ_{label} − κ J_{label} = 0 on the {2 * b + 1}×{2 * b + 1} block"
                + (f"; ⟨b|Σ_z|b⟩ = {hw}" if label == "z" else "")
            )
    # Real-skew ε-triple for the frame spin, the note's convention [K_i, K_j] = ε_ijk K_k.
    Kx, Ky, Kz = -sp.I * Sx, -sp.I * Sy, -sp.I * Sz
    skew_ok = mat_zero(Kx * Ky - Ky * Kx - Kz) and mat_zero(
        - (Kx * Kx + Ky * Ky + Kz * Kz) - s * (s + 1) * sp.eye(2 * s + 1)
    )
    if not skew_ok:
        ok = False
        parts.append("frame generators K = −i S do not obey [K_i, K_j] = ε K_k and C = s(s+1)")
    else:
        parts.append(
            f"frame K_i = −i S_i obey [K_x, K_y] = K_z and −Σ K_i² = {s * (s + 1)} I"
        )
    detail = (
        f"κ({ell},{s},{b}) = {fmt_frac(kappa)}; "
        f"block dimension {2 * b + 1}\n" + "\n".join(parts)
    )
    return ok, detail


def kappa_frac(ell: int, s: int, b: int) -> Fraction:
    return Fraction(
        b * (b + 1) + s * (s + 1) - ell * (ell + 1),
        2 * b * (b + 1),
    )


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_kappa_value() -> None:
    num = 7 * 8 + 1 * 2 - 8 * 9
    den = 2 * 7 * 8
    val = Fraction(num, den)
    detail = (
        f"κ(8,1,7) = [7·8 + 1·2 − 8·9] / [2·7·8] = ({56} + {2} − {72}) / {112} "
        f"= {num}/{den} = {fmt_frac(val)}"
    )
    check(val == Fraction(-1, 8) and num == 56 + 2 - 72 and den == 112, "1. κ(8,1,7) = −1/8", detail)


def check_matrices() -> None:
    # Small triangle first, so a harness error is not reported as the (8,7) result.
    ok_small, detail_small = operator_identity(1, 1, 1)
    expect = kappa_frac(1, 1, 1)
    check(
        ok_small and expect == Fraction(1, 2),
        "1. self-test spin-1 ⊗ spin-1 → spin-1, κ = 1/2",
        detail_small,
    )
    for b, expected in ((7, Fraction(-1, 8)), (8, Fraction(1, 72)), (9, Fraction(1, 9))):
        ok, detail = operator_identity(8, 1, b)
        label = "the (8,7) type required by §5" if b == 7 else "doc cross-check ℓ=8, s=1"
        check(
            ok and kappa_frac(8, 1, b) == expected,
            f"1. P Σ_i P = κ P J_i P on spin-8 ⊗ spin-1 → spin-{b} ({label})",
            detail,
        )


def check_general_kappa() -> None:
    bad = []
    shown = []
    for a in range(2, 31):
        b_lo = a - 1
        b_hi = a + 1
        k_lo = kappa_frac(a, 1, b_lo)
        k_hi = kappa_frac(a, 1, b_hi)
        num_lo = b_lo * (b_lo + 1) + 2 - a * (a + 1)
        num_hi = b_hi * (b_hi + 1) + 2 - a * (a + 1)
        den_lo = 2 * b_lo * (b_lo + 1)
        den_hi = 2 * b_hi * (b_hi + 1)
        ok = (
            num_lo == 2 * (1 - a)
            and num_hi == 2 * a + 4
            and k_lo == Fraction(num_lo, den_lo) == Fraction(-1, a)
            and k_hi == Fraction(num_hi, den_hi) == Fraction(1, a + 1)
            and k_lo != 0
            and k_hi != 0
        )
        if not ok:
            bad.append(
                f"a={a}: κ(b=a−1)={fmt_frac(k_lo)}, κ(b=a+1)={fmt_frac(k_hi)}, "
                f"nums {num_lo}, {num_hi}"
            )
        if a in (2, 8, 30) or not ok:
            shown.append(
                f"a={a}: b={b_lo} κ={fmt_frac(k_lo)} (num {num_lo} = 2(1−a)); "
                f"b={b_hi} κ={fmt_frac(k_hi)} (num {num_hi} = 2a+4)"
            )
    detail = (
        "Closed form from the quotient, a = 2..30, s = 1.\n"
        "Hand check: b = a−1 gives κ = −1/a; b = a+1 gives κ = 1/(a+1).\n"
        + "\n".join(shown)
    )
    if bad:
        detail += "\nDISAGREEMENTS:\n" + "\n".join(bad)
    check(not bad, "2. general κ for b = a∓1, a = 2..30, is nonzero and equals −1/a, 1/(a+1)", detail)
    if not bad:
        emit(
            "PASS",
            "2. hand check CONFIRMED",
            "b = a−1: numerator 2(1−a) over 2b(b+1) simplifies to −1/a.\n"
            "b = a+1: numerator 2a+4 over 2b(b+1) simplifies to 1/(a+1).\n"
            "Neither is 0 for any integer a ≥ 2.",
        )


def check_dimensions() -> None:
    dim_87 = (2 * 8 + 1) * (2 * 7 + 1)
    check(
        dim_87 == 255 and dim_87 > 248,
        "3. dim V_{8,7} = (2·8+1)(2·7+1) = 255 > 248",
        f"(17)(15) = {dim_87}",
    )
    # Positive integers: N² − 1 ≤ 248 ⇔ N² ≤ 249 ⇔ N ≤ 15,
    # because 15² = 225 ≤ 249 and 16² = 256 > 249, and N ↦ N² is increasing.
    lo_ok = all(N * N - 1 <= 248 for N in range(1, 16))
    hi_bad = all(N * N - 1 > 248 for N in range(16, 41))
    bound_15 = 15 * 15 - 1
    bound_16 = 16 * 16 - 1
    check(
        lo_ok and hi_bad and bound_15 == 224 and bound_16 == 255 and 15 * 15 == 225 and 16 * 16 == 256,
        "3. N² − 1 ≤ 248 ⇔ N ≤ 15 for positive integers N",
        f"N = 15: 225 − 1 = {bound_15} ≤ 248\n"
        f"N = 16: 256 − 1 = {bound_16} > 248\n"
        "For 1 ≤ N ≤ 15 the value is at most 224. For N ≥ 16 it is at least 255.\n"
        "Checked directly for N = 1..40; the comparison of squares covers every larger N.",
    )


def box_irreps() -> list[tuple[int, int]]:
    return [(m, n) for m in range(0, BOX_SUM + 1) for n in range(0, BOX_SUM - m + 1)]


def check_casework() -> None:
    irreps = box_irreps()
    bases = {tau: weights_4(*tau) for tau in irreps}
    n_irrep = len(irreps)
    candidates = []
    for r in range(1, MAX_SUMMANDS + 1):
        candidates.extend(combinations_with_replacement(irreps, r))
    n_cand = len(candidates)
    n_dim_ok = 0
    hits = []  # (kind, module tuple, dim_g, content tuple)
    dim_mismatch = []
    engine_bad = []

    for taus in candidates:
        dim_v = sum(dim_tau(t) for t in taus)
        if dim_v > MAX_DIM_V:
            continue
        n_dim_ok += 1
        ws: list[tuple[int, int]] = []
        for tau in taus:
            ws.extend(bases[tau])
        if len(ws) != dim_v:
            engine_bad.append(f"weight count {len(ws)} != dim {dim_v} for {taus}")
            continue
        ten_t, alt_t, sym_t, ten_mu = decompose_ws(ws)
        # Dimension identities: dim Λ² = C(dim,2), dim S² = dim(dim+1)/2, dim(V⊗V) = dim².
        d_alt = dim_types(alt_t)
        d_sym = dim_types(sym_t)
        d_ten = dim_types(ten_t)
        if d_alt != dim_v * (dim_v - 1) // 2 or d_sym != dim_v * (dim_v + 1) // 2 or d_ten != dim_v * dim_v:
            dim_mismatch.append(
                f"{fmt_module(taus)}: dims alt {d_alt}, sym {d_sym}, ten {d_ten}, dimV {dim_v}"
            )
            continue
        # Character round-trip on the three decompositions.
        if nz(character_of_types(ten_t)) != nz(ten_mu):
            engine_bad.append(f"peel round-trip failed for {fmt_module(taus)}")
            continue
        for kind, content in (
            ("sl", su_content(ten_t)),
            ("so", alt_t),
            ("sp", sym_t),
        ):
            if content is None:
                engine_bad.append(f"sl(V) had no trivial type: {fmt_module(taus)}")
                continue
            if any(c < 0 for c in content.values()):
                engine_bad.append(f"negative multiplicity {kind} {fmt_module(taus)}")
                continue
            if admissible(content):
                hits.append(
                    (
                        kind,
                        taus,
                        dim_types(content),
                        tuple(sorted(t for t, c in content.items() if c)),
                    )
                )

    expected = {
        ("sl", ((0, 0),), 0, ()),
        ("so", ((0, 0),), 0, ()),
        ("sl", ((1, 0),), 3, ((2, 0),)),
        ("sl", ((0, 1),), 3, ((0, 2),)),
        ("so", ((2, 0),), 3, ((2, 0),)),
        ("so", ((0, 2),), 3, ((0, 2),)),
        ("so", ((1, 1),), 6, ((0, 2), (2, 0))),
        ("so", ((2, 2),), 36, ((0, 2), (2, 0), (2, 4), (4, 2))),
        ("sp", ((1, 0),), 3, ((2, 0),)),
        ("sp", ((0, 1),), 3, ((0, 2),)),
        ("sp", ((1, 2),), 21, ((0, 2), (2, 0), (2, 4))),
        ("sp", ((2, 1),), 21, ((0, 2), (2, 0), (4, 2))),
    }
    got = set(hits)
    missing = sorted(expected - got)
    extra = sorted(got - expected)
    positive_dims = sorted({dim for kind, mod, dim, _ in got if dim > 0})
    zero_hits = sorted((kind, mod) for kind, mod, dim, _ in got if dim == 0)

    lines = [
        f"cutoff: ≤ {MAX_SUMMANDS} summands, a+b ≤ 4 (doubled m+n ≤ {BOX_SUM}), dim V ≤ {MAX_DIM_V}",
        "source of the cutoff: the search box cited in §5.3 (closure_sd_results.txt),",
        "where |λ_i| ≤ 4 for λ = (a+b, a−b). The text's own casework has no spin cutoff;",
        "the single-summand scan below is the extension past this box.",
        f"irreps in the box: {n_irrep} (cited search: 45)",
        f"candidates with 1..{MAX_SUMMANDS} summands: {n_cand} (cited search: 17295)",
        f"candidates with dim V ≤ {MAX_DIM_V}: {n_dim_ok}",
        f"admissible (V, kind) pairs: {len(got)}",
    ]
    for kind, mod, dim, content in sorted(got, key=lambda h: (h[2], h[0], h[1])):
        lines.append(
            f"hit {kind:2}  dim_g={dim:<3}  V = {fmt_module(mod):22}  ad = {fmt_content(Counter(content))}"
        )
    if missing:
        lines.append("MISSING versus the §5.3 list:")
        for item in missing:
            lines.append(f"  {item[0]} V={fmt_module(item[1])} dim {item[2]} ad {item[3]}")
    if extra:
        lines.append("EXTRA versus the §5.3 list:")
        for item in extra:
            lines.append(f"  {item[0]} V={fmt_module(item[1])} dim {item[2]} ad {item[3]}")
    if dim_mismatch:
        lines.append(f"dimension-identity failures: {len(dim_mismatch)}")
        lines.extend(dim_mismatch[:8])
    if engine_bad:
        lines.append(f"engine failures: {len(engine_bad)}")
        lines.extend(engine_bad[:8])

    ok = (
        n_irrep == 45
        and n_cand == 17295
        and n_dim_ok == 17295
        and not missing
        and not extra
        and not dim_mismatch
        and not engine_bad
        and positive_dims == [3, 6, 21, 36]
        and zero_hits == [("sl", ((0, 0),)), ("so", ((0, 0),))]
    )
    check(
        ok,
        "4. §5.3 search-box enumeration: positive dims {3, 6, 21, 36}, no extra module",
        "\n".join(lines),
    )

    # Exceptional dimensions are the Killing–Cartan input, not a search output.
    exceptional = {14, 52, 78, 133, 248}
    g2 = Counter({(2, 0): 1, (0, 2): 1, (1, 3): 1})  # (1,0) ⊕ (0,1) ⊕ (1/2, 3/2)
    g2_dim = dim_types(g2)
    check(
        exceptional == {14, 52, 78, 133, 248}
        and all(d <= 248 for d in exceptional)
        and max(positive_dims or [0]) <= 248
        and g2_dim == 14
        and admissible(g2)
        and 14 in exceptional,
        "4. exceptional set {14, 52, 78, 133, 248}; stated g₂ content has dim 14 and lies in A",
        "Killing–Cartan input of §5.3, not produced by the classical search.\n"
        f"g₂ = (1,0) ⊕ (0,1) ⊕ (1/2, 3/2), dimension {g2_dim}, "
        f"admissible = {admissible(g2)}.\n"
        f"classical positive dimensions found: {positive_dims}; maximum ≤ 248.",
    )

    witness_scan()


def alt_type_mult(weights: set[tuple[int, int]], d1: int, d2: int) -> int:
    """Multiplicity of type (d1, d2) in Λ², from weight-pair counts."""

    def mu(x: int, y: int) -> int:
        count = 0
        for a, b in weights:
            other = (x - a, y - b)
            if other in weights and (a, b) < other:
                count += 1
        return count

    return mu(d1, d2) - mu(d1 + 2, d2) - mu(d1, d2 + 2) + mu(d1 + 2, d2 + 2)


def sym_type_mult(weights: set[tuple[int, int]], d1: int, d2: int) -> int:
    def mu(x: int, y: int) -> int:
        count = 0
        for a, b in weights:
            other = (x - a, y - b)
            if other in weights and (a, b) < other:
                count += 1
        if x % 2 == 0 and y % 2 == 0 and (x // 2, y // 2) in weights:
            count += 1
        return count

    return mu(d1, d2) - mu(d1 + 2, d2) - mu(d1, d2 + 2) + mu(d1 + 2, d2 + 2)


def ten_type_mult(weights: set[tuple[int, int]], d1: int, d2: int) -> int:
    def mu(x: int, y: int) -> int:
        count = 0
        for a, b in weights:
            if (x - a, y - b) in weights:
                count += 1
        return count

    return mu(d1, d2) - mu(d1 + 2, d2) - mu(d1, d2 + 2) + mu(d1 + 2, d2 + 2)


def witness_scan() -> None:
    """Single-irrep exclusion for every spin ≤ SCAN_MAX/2, by weight-pair counts.

    The witnesses are the types §5.3 names. A witness is used only after its
    multiplicity in the character is computed and seen to be positive. Irreps
    the witnesses do not exclude are decomposed in full and must be admissible.
    """
    so_list = {(0, 0), (2, 0), (0, 2), (1, 1), (2, 2)}
    sp_list = {(1, 0), (0, 1), (1, 2), (2, 1)}
    su_list = {(0, 0), (1, 0), (0, 1)}

    # The pair-count multiplicity has to agree with a full character peel on the
    # search box before it is used to exclude spins past the box.
    witness_engine = []
    for n1, n2 in box_irreps():
        W = set(weights_4(n1, n2))
        _, alt_t, sym_t, _ = decompose_ws(weights_4(n1, n2))
        ten_t = decompose_ws(weights_4(n1, n2))[0]
        probes = {(0, 0), (2 * n1, 2 * n2), (2 * n1, 0), (0, 2 * n2)}
        if n1 >= 1:
            probes.add((2 * (n1 - 1), 2 * n2))
        if n2 >= 1:
            probes.add((2 * n1, 2 * (n2 - 1)))
        for lab in probes:
            if alt_type_mult(W, *lab) != alt_t[lab]:
                witness_engine.append(f"alt {fmt_type((n1, n2))} {fmt_type(lab)}")
            if sym_type_mult(W, *lab) != sym_t[lab]:
                witness_engine.append(f"sym {fmt_type((n1, n2))} {fmt_type(lab)}")
            if ten_type_mult(W, *lab) != ten_t[lab]:
                witness_engine.append(f"ten {fmt_type((n1, n2))} {fmt_type(lab)}")
    if witness_engine:
        check(False, "4. witness multiplicities agree with character peel on the search box", "\n".join(witness_engine[:12]))
        return

    so_survive = []
    sp_survive = []
    su_survive = []
    witness_missing = []
    full_fail = []

    def note_missing(kind: str, n1: int, n2: int, label: tuple[int, int], mult: int) -> None:
        witness_missing.append(
            f"{kind} V_{fmt_type((n1, n2))}: type {fmt_type(label)} has multiplicity {mult}, expected ≥ 1"
        )

    for n1 in range(0, SCAN_MAX + 1):
        for n2 in range(0, SCAN_MAX + 1):
            W = set(weights_4(n1, n2))
            # Orthogonal witnesses from the text: (2(m−1), 2n) if m≥1, and the swaps, and (2(m−3), 2n) if m≥3.
            so_excluded = False
            if n1 >= 1:
                lab = (2 * (n1 - 1), 2 * n2)
                mult = alt_type_mult(W, *lab)
                if mult < 1:
                    note_missing("so", n1, n2, lab, mult)
                elif not in_A(lab):
                    so_excluded = True
            if n2 >= 1 and not so_excluded:
                lab = (2 * n1, 2 * (n2 - 1))
                mult = alt_type_mult(W, *lab)
                if mult < 1:
                    note_missing("so", n1, n2, lab, mult)
                elif not in_A(lab):
                    so_excluded = True
            if n1 >= 3 and not so_excluded:
                lab = (2 * (n1 - 3), 2 * n2)
                mult = alt_type_mult(W, *lab)
                if mult < 1:
                    note_missing("so", n1, n2, lab, mult)
                elif not in_A(lab):
                    so_excluded = True
            if not so_excluded:
                so_survive.append((n1, n2))

            # Symplectic witnesses: (2m, 2n) always; (2(m−2), 2n) if m≥2; (2m, 2(n−2)) if n≥2.
            sp_excluded = False
            lab = (2 * n1, 2 * n2)
            mult = sym_type_mult(W, *lab)
            if mult < 1:
                note_missing("sp", n1, n2, lab, mult)
            elif not in_A(lab):
                sp_excluded = True
            if n1 >= 2 and not sp_excluded:
                lab = (2 * (n1 - 2), 2 * n2)
                mult = sym_type_mult(W, *lab)
                if mult < 1:
                    note_missing("sp", n1, n2, lab, mult)
                elif not in_A(lab):
                    sp_excluded = True
            if n2 >= 2 and not sp_excluded:
                lab = (2 * n1, 2 * (n2 - 2))
                mult = sym_type_mult(W, *lab)
                if mult < 1:
                    note_missing("sp", n1, n2, lab, mult)
                elif not in_A(lab):
                    sp_excluded = True
            if not sp_excluded:
                sp_survive.append((n1, n2))

            # Unitary witnesses inside V⊗V, before removing one trivial.
            # (2m, 0) if m≥1, (0, 2n) if n≥1, (2m, 2n) if m,n≥1. The trivial itself is removed.
            su_excluded = False
            if n1 >= 1:
                lab = (2 * n1, 0)
                mult = ten_type_mult(W, *lab)
                if mult < 1:
                    note_missing("sl", n1, n2, lab, mult)
                elif not in_A(lab):
                    su_excluded = True
            if n2 >= 1 and not su_excluded:
                lab = (0, 2 * n2)
                mult = ten_type_mult(W, *lab)
                if mult < 1:
                    note_missing("sl", n1, n2, lab, mult)
                elif not in_A(lab):
                    su_excluded = True
            if n1 >= 1 and n2 >= 1 and not su_excluded:
                lab = (2 * n1, 2 * n2)
                mult = ten_type_mult(W, *lab)
                if mult < 1:
                    note_missing("sl", n1, n2, lab, mult)
                elif lab != (0, 0) and not in_A(lab):
                    su_excluded = True
            if not su_excluded:
                su_survive.append((n1, n2))

    # Survivors are small. Decompose them in full and require admissibility,
    # and require that nothing outside the doc's lists survived the witnesses.
    def full_ok(kind: str, n1: int, n2: int) -> bool:
        ten_t, alt_t, sym_t, _ = decompose_ws(weights_4(n1, n2))
        if kind == "so":
            content = alt_t
        elif kind == "sp":
            content = sym_t
        else:
            content = su_content(ten_t)
            if content is None:
                return False
        if not admissible(content):
            full_fail.append(f"{kind} {fmt_type((n1, n2))} content {fmt_content(content)} is not admissible")
            return False
        return True

    so_set = set(so_survive)
    sp_set = set(sp_survive)
    su_set = set(su_survive)
    for tau in so_set:
        full_ok("so", *tau)
    for tau in sp_set:
        full_ok("sp", *tau)
    for tau in su_set:
        full_ok("sl", *tau)

    ok = (
        so_set == so_list
        and sp_set == sp_list
        and su_set == su_list
        and not witness_missing
        and not full_fail
    )
    detail = [
        f"every single irrep with doubled spins ≤ {SCAN_MAX} (spin ≤ {SCAN_MAX // 2}),",
        "witness multiplicities by enumeration of weight pairs (character arithmetic).",
        f"orthogonal survivors: {sorted(fmt_type(t) for t in so_set)}",
        f"symplectic survivors: {sorted(fmt_type(t) for t in sp_set)}",
        f"unitary survivors: {sorted(fmt_type(t) for t in su_set)}",
        "doc lists: so (0,0),(1,0),(0,1),(1/2,1/2),(1,1);",
        "sp (1/2,0),(0,1/2),(1/2,1),(1,1/2); sl (0,0),(1/2,0),(0,1/2).",
    ]
    if witness_missing:
        detail.append(f"witnesses with multiplicity < 1: {len(witness_missing)}")
        detail.extend(witness_missing[:12])
    if full_fail:
        detail.extend(full_fail[:12])
    check(
        ok,
        f"4. single-summand witnesses through spin {SCAN_MAX // 2}: only the §5.3 lists",
        "\n".join(detail),
    )

    # Pairs from those lists: Λ² / S² / sl of a sum of two (including doubles) is not admissible.
    # Additivity Λ²(A⊕B) = Λ²A ⊕ Λ²B ⊕ A⊗B then excludes every larger sum of the same lists,
    # because a bad type or a repeated type in the pair remains in the larger module.
    pair_bad = []
    pair_checked = 0
    for kind, pool in (("so", so_list), ("sp", sp_list), ("sl", su_list)):
        for a, b in combinations_with_replacement(sorted(pool), 2):
            pair_checked += 1
            ws = weights_4(*a) + weights_4(*b)
            ten_t, alt_t, sym_t, _ = decompose_ws(ws)
            if kind == "so":
                content = alt_t
            elif kind == "sp":
                content = sym_t
            else:
                content = su_content(ten_t)
            if content is not None and admissible(content):
                pair_bad.append(f"{kind} {fmt_type(a)}+{fmt_type(b)} dim {dim_types(content)} ad {fmt_content(content)}")
    # Additivity spot-check: every pair of box irreps, Λ² character equals the sum of the three pieces.
    # This is also the splitting of pairs of weights, checked on the whole box.
    add_fail = 0
    box = box_irreps()
    alt_of = {}
    chi_of = {}
    for tau in box:
        ws = weights_4(*tau)
        _ten, alt, _sym = tensor_alt_sym(ws)
        alt_of[tau] = alt
        chi_of[tau] = Counter(ws)
    for a, b in combinations_with_replacement(box, 2):
        left, _, _ = tensor_alt_sym(weights_4(*a) + weights_4(*b))
        # rebuild alt only
        left_alt = tensor_alt_sym(weights_4(*a) + weights_4(*b))[1]
        right = Counter(alt_of[a])
        right.update(alt_of[b])
        # A⊗B character
        prod: Counter = Counter()
        for (x, y), mx in chi_of[a].items():
            for (u, v), my in chi_of[b].items():
                prod[(x + u, y + v)] += mx * my
        right.update(prod)
        if nz(left_alt) != nz(right):
            add_fail += 1
        del left
    check(
        not pair_bad and add_fail == 0 and pair_checked == 15 + 10 + 6,
        "4. no reducible module on the allowed lists; Λ²(A⊕B) = Λ²A ⊕ Λ²B ⊕ A⊗B on the whole box",
        f"pairs checked (so 15, sp 10, sl 6, unordered with replacement): {pair_checked}, admissible pairs: {len(pair_bad)}\n"
        f"additivity mismatches on box pairs: {add_fail}\n"
        + ("\n".join(pair_bad) if pair_bad else "every pair fails admissibility, so every larger sum of the same summands does too."),
    )


def check_curl() -> None:
    bad = []
    samples = []
    for k in range(1, 41):
        found = []
        for m in range(0, 2 * k + 1):
            n = 2 * k - m
            if n >= 0 and abs(m - n) == 2:
                found.append((m, n, (m + 1) * (n + 1)))
        total = sum(dim for _, _, dim in found)
        expect = 2 * k * (k + 2)
        if len(found) != 2 or total != expect:
            bad.append(f"k={k}: types {found}, sum {total}, expected {expect}")
        if k in (1, 2, 10, 40) or len(found) != 2 or total != expect:
            labels = ", ".join(f"{fmt_type((m, n))} dim {dim}" for m, n, dim in found)
            samples.append(f"k={k}: {labels}; sum {total} = 2·{k}·{k + 2} = {expect}")
    # Half-integer degree has no solution: |a−b|=1 forces a+b integer.
    half_hits = 0
    for k_doubled in range(1, 80, 2):  # a+b = k_doubled/2 half-integer, so m+n odd
        for m in range(0, k_doubled + 1):
            n = k_doubled - m
            if abs(m - n) == 2:
                half_hits += 1
    detail = "\n".join(samples)
    detail += f"\nhalf-integer k in (0, 40) with |a−b|=1: {half_hits} solutions"
    check(
        not bad and half_hits == 0,
        "5. Σ_{a+b=k, |a−b|=1} dim V_{a,b} = 2k(k+2) for k = 1..40",
        detail,
    )


def check_lemmas() -> None:
    # Λ² V_{0,1} = V_{0,1}. Doubled input (0, 2).
    ten_t, alt_t, sym_t, _ = decompose_ws(weights_4(0, 2))
    check(
        nz(alt_t) == Counter({(0, 2): 1}) and dim_types(alt_t) == 3,
        "6. Λ² V_{0,1} = V_{0,1}",
        f"Λ² content {fmt_content(alt_t)}; S² content {fmt_content(sym_t)}; V⊗V content {fmt_content(ten_t)}",
    )

    # Match closed forms to characters for every a,b ≤ 8, and record the sample.
    form_bad = []
    for n1 in range(0, SAMPLE_SPIN_MAX + 1):
        for n2 in range(0, SAMPLE_SPIN_MAX + 1):
            ten_t, alt_t, sym_t, ten_mu = decompose_ws(weights_4(n1, n2))
            if nz(ten_t) != nz(closed_tensor_square(n1, n2)):
                form_bad.append(f"tensor {(n1, n2)}")
            if nz(alt_t) != nz(closed_alt(n1, n2)):
                form_bad.append(f"alt {(n1, n2)}")
            if nz(sym_t) != nz(closed_sym(n1, n2)):
                form_bad.append(f"sym {(n1, n2)}")
            if nz(character_of_types(ten_t)) != nz(ten_mu):
                form_bad.append(f"round-trip {(n1, n2)}")
            # χ_S² = (χ² + ψ²χ)/2 and χ_Λ² = (χ² − ψ²χ)/2.
            ten_c, alt_c, sym_c = tensor_alt_sym(weights_4(n1, n2))
            psi = psi2(Counter(weights_4(n1, n2)))
            sym_from = half_diff(ten_c + psi, Counter())
            alt_from = half_diff(ten_c, psi)
            if sym_from is None or alt_from is None or nz(sym_from) != nz(sym_c) or nz(alt_from) != nz(alt_c):
                form_bad.append(f"character identity {(n1, n2)}")

    check(
        not form_bad,
        "6. parity rule matches characters for every a, b ≤ 8",
        f"pairs checked: {(SAMPLE_SPIN_MAX + 1) ** 2}; mismatches: {len(form_bad)}"
        + (("\n" + "\n".join(form_bad[:8])) if form_bad else ""),
    )

    # SU(2) lemma on every doubled spin ≤ 16, plus the identity χ_S² ± χ_Λ².
    su2_bad = []
    for n in range(0, SAMPLE_SPIN_MAX + 1):
        ws = [(x, 0) for x in weights_1(n)]  # embed on the left, trivial on the right? 
        # Do SU(2) directly.
        ten, alt, sym = alt_sym_1(weights_1(n))
        if nz(peel1(ten)) != nz(closed_su2_tensor(n)):
            su2_bad.append(f"tensor n={n}")
        if nz(peel1(sym)) != nz(closed_su2_sym(n)):
            su2_bad.append(f"sym n={n}")
        if nz(peel1(alt)) != nz(closed_su2_alt(n)):
            su2_bad.append(f"alt n={n}")
        psi = Counter({2 * x: m for x, m in Counter(weights_1(n)).items()})
        if half_diff(ten + psi, Counter()) != nz(sym) and nz(half_diff(ten + psi, Counter()) or Counter()) != nz(sym):
            su2_bad.append(f"sym identity n={n}")
        alt_from = half_diff(ten, psi)
        if alt_from is None or nz(alt_from) != nz(alt):
            su2_bad.append(f"alt identity n={n}")
    check(
        not su2_bad,
        "6. Lemma 4.1 character identities for every spin ≤ 8",
        f"mismatches: {len(su2_bad)}" + (("\n" + "\n".join(su2_bad[:8])) if su2_bad else ""),
    )

    rng = random.Random(SAMPLE_SEED)
    pool = [(i, j) for i in range(0, SAMPLE_SPIN_MAX + 1) for j in range(0, SAMPLE_SPIN_MAX + 1)]
    # Draw with randrange so the sample does not depend on random.sample's algorithm.
    seen = set()
    sample = []
    while len(sample) < SAMPLE_SIZE:
        pair = (rng.randrange(0, SAMPLE_SPIN_MAX + 1), rng.randrange(0, SAMPLE_SPIN_MAX + 1))
        if pair not in seen:
            seen.add(pair)
            sample.append(pair)
    # pool is the domain the draws come from; keep it referenced so the range is obvious.
    del pool

    sample_bad = []
    sample_lines = [
        f"pseudo-random sample of {SAMPLE_SIZE} pairs (a, b), seed {SAMPLE_SEED},",
        f"doubled spins drawn uniformly from 0..{SAMPLE_SPIN_MAX} without replacement.",
    ]
    for n1, n2 in sample:
        reasons = []
        ten_t, alt_t, sym_t, ten_mu = decompose_ws(weights_4(n1, n2))
        if nz(ten_t) != nz(closed_tensor_square(n1, n2)):
            reasons.append("4.3 tensor square")
        if nz(sym_t) != nz(closed_sym(n1, n2)):
            reasons.append("4.3 S² parity")
        if nz(alt_t) != nz(closed_alt(n1, n2)):
            reasons.append("4.3 Λ² complement")
        # multiplicity free and the two pieces partition the square
        overlap = [t for t in set(sym_t) | set(alt_t) if sym_t[t] and alt_t[t]]
        if overlap or any(c != 1 for c in list(sym_t.values()) + list(alt_t.values())):
            reasons.append("4.3 multiplicity")
        if nz(sym_t + alt_t) != nz(ten_t):
            reasons.append("4.3 S² ⊕ Λ² = tensor square")
        ten_c, alt_c, sym_c = tensor_alt_sym(weights_4(n1, n2))
        psi = psi2(Counter(weights_4(n1, n2)))
        sym_from = half_diff(ten_c + psi, Counter())
        alt_from = half_diff(ten_c, psi)
        if sym_from is None or alt_from is None or nz(sym_from) != nz(sym_c) or nz(alt_from) != nz(alt_c):
            reasons.append("4.3 χ_S², χ_Λ² identities")
        if nz(character_of_types(ten_t)) != nz(ten_mu):
            reasons.append("4.3 round-trip")
        for n in (n1, n2):
            ten, alt, sym = alt_sym_1(weights_1(n))
            if nz(peel1(ten)) != nz(closed_su2_tensor(n)):
                reasons.append(f"4.1 tensor spin {fmt_half(n)}")
            if nz(peel1(sym)) != nz(closed_su2_sym(n)):
                reasons.append(f"4.1 S² spin {fmt_half(n)}")
            if nz(peel1(alt)) != nz(closed_su2_alt(n)):
                reasons.append(f"4.1 Λ² spin {fmt_half(n)}")
            psi1 = Counter({2 * x: c for x, c in Counter(weights_1(n)).items()})
            if nz(half_diff(ten + psi1, Counter()) or Counter()) != nz(sym) or nz(half_diff(ten, psi1) or Counter()) != nz(alt):
                reasons.append(f"4.1 identities spin {fmt_half(n)}")
        status = "PASS" if not reasons else "FAIL"
        if reasons:
            sample_bad.append((n1, n2, reasons))
        sample_lines.append(
            f"{status}  (a,b)=({fmt_half(n1)},{fmt_half(n2)})"
            + ("" if not reasons else "  " + "; ".join(reasons))
        )
    check(
        not sample_bad,
        f"6. Lemma 4.1 and 4.3 on a pseudo-random sample of {SAMPLE_SIZE} pairs",
        "\n".join(sample_lines),
    )


def main() -> int:
    LINES.clear()
    global FAILS
    FAILS = 0
    LINES.append("S³ no-go numbers, exact recomputation")
    LINES.append("sources: S3_NONCOMPACT_PROOF.md §3–§7; S3_NOGO_PROOF.md §1, §4, §5.3")
    LINES.append(f"sympy {sp.__version__}; arithmetic: integers, Fraction, and exact algebraic spin matrices")
    LINES.append("")

    check_kappa_value()
    check_matrices()
    check_general_kappa()
    check_dimensions()
    check_casework()
    check_curl()
    check_lemmas()

    LINES.append("")
    if FAILS == 0:
        LINES.append("RESULT: ALL PASS")
    else:
        LINES.append(f"RESULT: {FAILS} FAIL")
    text = "\n".join(LINES) + "\n"
    OUT_PATH.write_text(text)
    sys.stdout.write(text)
    return 1 if FAILS else 0


if __name__ == "__main__":
    raise SystemExit(main())
