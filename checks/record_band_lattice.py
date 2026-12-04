#!/usr/bin/env python3
"""
Fixed-dimension lattice trace computation for d = 1..6 on periodic Z_L^d.

Computes stamp write rate W, Kaplan-Meier mean survival time P (with censored
fraction), and retention rate R(T_read) for T_read in {10, 100, 1000} under
two trace processes:
  (A) walk-mark: unbiased nearest-neighbour walker stamping each visited site.
  (B) sandpile-stamp: dissipative abelian sandpile stamping each toppled site.

Pure Python standard library implementation (no external dependencies).
All outputs are purely numerical; no physical interpretation is included.
"""

from collections import deque
import math
import sys
import time


MASK64 = (1 << 64) - 1
TWO64 = 1 << 64

# Lattice configurations: (d, L) with actual node count N = L^d
LATTICES_1E4 = [
    (1, 10000),  # N = 10000
    (2, 100),    # N = 10000
    (3, 22),     # N = 10648
    (4, 10),     # N = 10000
    (5, 6),      # N = 7776
    (6, 5),      # N = 15625
]

LATTICES_3E3 = [
    (1, 3000),   # N = 3000
    (2, 55),     # N = 3025
    (3, 14),     # N = 2744
    (4, 7),      # N = 2401
    (5, 5),      # N = 3125
    (6, 4),      # N = 4096
]

LATTICES_3E4 = [
    (1, 30000),  # N = 30000
    (2, 173),    # N = 29929
    (3, 31),     # N = 29791
    (4, 13),     # N = 28561
    (5, 8),      # N = 32768
    (6, 6),      # N = 46656
]

T_READS = (10, 100, 1000)
N_SEEDS = 10

# Window and burn-in parameters (ticks)
WALK_BURN = 20000
WALK_WINDOW = 100000

# Sandpile parameters by p_diss: (pre_burn_at_0p01, T_burn, T_window)
# T_window is scaled by p_diss so each run stays under ~5 minutes on one core
# while keeping total stamp count >= 2.5e5 per seed and T_window >= 1.5 * max(T_read).
SANDPILE_SCHEDULE = {
    0.01: (0, 6000, 10000),      # baseline: ~1.0e6 stamps/seed, ~100x mean survival
    0.1: (0, 6000, 25000),       # sensitivity: ~2.5e5 stamps/seed, ~25x mean survival
    0.001: (4000, 1000, 1500),   # sensitivity (reduced T): ~1.5e6 stamps/seed, ~150x mean survival
}


def splitmix64_next(state):
    """Advance SplitMix64 state and return (new_state, u64_output)."""
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return state, z ^ (z >> 31)


def make_seed(tag, d, seed_idx):
    """Deterministic 64-bit seed from (tag, d, seed_idx) via SplitMix64 mixing."""
    raw = (
        (tag * 0xD1B54A32D192ED03)
        ^ (d * 0x94D049BB133111EB)
        ^ ((seed_idx + 1) * 0xBF58476D1CE4E5B9)
    ) & MASK64
    st, _ = splitmix64_next(raw)
    st, _ = splitmix64_next(st)
    return st


def build_periodic_neighbors(d, L):
    """
    Build periodic nearest-neighbour tables on Z_L^d (L >= 3).

    Neighbour order for site x:
      index 0: x + e_1 (mod L)
      index 1: x - e_1 (mod L)
      index 2: x + e_2 (mod L)
      index 3: x - e_2 (mod L)
      ...
      index 2d-2: x + e_d (mod L)
      index 2d-1: x - e_d (mod L)

    Returns (nbr_all, nbr_drop_e1) where nbr_drop_e1 omits index 0 (+e_1).
    """
    if L < 3:
        raise ValueError(f"Periodic hypercubic lattice requires L >= 3, got L={L}")
    N = L ** d
    strides = [L ** mu for mu in range(d)]
    nbr_all = [None] * N
    nbr_drop = [None] * N
    for idx in range(N):
        ns = []
        for mu in range(d):
            s = strides[mu]
            coord = (idx // s) % L
            ns.append(idx + s if coord + 1 < L else idx - (L - 1) * s)
            ns.append(idx - s if coord > 0 else idx + (L - 1) * s)
        t_all = tuple(ns)
        nbr_all[idx] = t_all
        nbr_drop[idx] = t_all[1:]
    return nbr_all, nbr_drop


def kaplan_meier_from_hists(d_hist, c_hist, total_stamps, T_window, t_reads=T_READS):
    """
    Exact discrete-time Kaplan-Meier survival curve on lags k = 0..T_window-1.

    d_hist[k]: stamps overwritten at exact survival lag tau = k (0 <= k <= T_window - 1).
    c_hist[k]: stamps right-censored at window end with age T_window - t_write = k
               (meaning true survival satisfies tau >= k + 1).
    Risk set at lag k: n_k = sum_{j >= k} (d_hist[j] + c_hist[j]).
    Survival S_KM(k) = P_hat(tau >= k) = prod_{j=0}^{k-1} (1 - d_hist[j] / n_j),
    with S_KM(0) = 1.
    Restricted mean survival time up to horizon T_window:
      P_KM = sum_{k=1}^{T_window} S_KM(k).
    """
    if total_stamps == 0:
        return 0.0, 0.0, {tr: 0.0 for tr in t_reads}, 0.0

    n_risk = total_stamps
    S = 1.0
    rmst = 0.0
    rmst_1000 = 0.0
    surv_at = {}
    t_read_set = set(t_reads)
    cens_total = sum(c_hist)

    for k in range(T_window):
        if k in t_read_set:
            surv_at[k] = S
        if n_risk > 0:
            dk = d_hist[k]
            if dk:
                S *= 1.0 - dk / n_risk
            n_risk -= dk + c_hist[k]
        # After lag k update, S equals S_KM(k + 1) = P_hat(tau >= k + 1)
        rmst += S
        if k < 1000:
            rmst_1000 += S

    for tr in t_reads:
        if tr not in surv_at:
            surv_at[tr] = S

    f_cens = cens_total / total_stamps
    return rmst, f_cens, surv_at, rmst_1000


def run_walk_mark_seed(d, L, nbr_all, T_burn, T_window, seed):
    """
    Run one seed of Process (A) walk-mark on Z_L^d.

    Each tick: walker moves to one of its 2d nearest neighbours chosen uniformly
    by SplitMix64, stamps the visited site with the current tick, overwriting
    any previous stamp at that site.
    """
    N = L ** d
    two_d = 2 * d
    st = seed
    mask64 = MASK64

    # Sample initial site uniformly in 0..N-1
    st = (st + 0x9E3779B97F4A7C15) & mask64
    z = st
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask64
    pos = ((z ^ (z >> 31)) * N) >> 64

    # Burn-in
    for _ in range(T_burn):
        st = (st + 0x9E3779B97F4A7C15) & mask64
        z = st
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask64
        pos = nbr_all[pos][((z ^ (z >> 31)) * two_d) >> 64]

    # Observation window: ticks 1..T_window
    last = [0] * N
    d_hist = [0] * T_window
    for tick in range(1, T_window + 1):
        st = (st + 0x9E3779B97F4A7C15) & mask64
        z = st
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask64
        pos = nbr_all[pos][((z ^ (z >> 31)) * two_d) >> 64]
        prev = last[pos]
        if prev:
            d_hist[tick - prev] += 1
        last[pos] = tick

    c_hist = [0] * T_window
    for lt in last:
        if lt:
            c_hist[T_window - lt] += 1

    total_stamps = T_window
    W = total_stamps / T_window
    rmst, f_cens, surv_at, rmst_1000 = kaplan_meier_from_hists(
        d_hist, c_hist, total_stamps, T_window
    )
    R_vals = {tr: W * surv_at[tr] for tr in T_READS}
    return {
        "W": W,
        "P": rmst,
        "P_1000": rmst_1000,
        "f_cens": f_cens,
        "R": R_vals,
    }


def run_sandpile_seed(d, L, nbr_all, nbr_drop, p_diss, T_burn, T_window, seed,
                      pre_burn_0p01=0, check_conservation=False):
    """
    Run one seed of Process (B) sandpile-stamp on Z_L^d.

    Exact dynamical rule:
    - Initialization before burn-in: for d = 1, all sites start at height 1;
      for d >= 2, each site height is independently sampled uniformly from
      {1, 2, ..., 2d - 1} using SplitMix64.
    - Optional pre-equilibration (used for p_diss = 0.001): pre_burn_0p01 ticks
      at p_diss = 0.01 to reach the stationary mean height before running
      T_burn ticks at the target p_diss.
    - Each tick t:
      1. One site s is sampled uniformly from Z_L^d using SplitMix64, and
         z[s] is incremented by 1.
      2. If z[s] >= 2d, site s is enqueued into a FIFO queue and relaxed until
         the queue is empty: pop site u; while z[u] >= 2d, each toppling
         decreases z[u] by 2d and dissipates 1 grain independently with
         probability p_diss:
         - On a dissipating toppling: omit the fixed neighbour u + e_1 (index 0)
           and increment the other 2d - 1 neighbours by 1.
         - On a non-dissipating toppling: increment all 2d neighbours by 1.
         Independent Bernoulli(p_diss) dissipation events are realized via exact
         Geometric(p_diss) inter-dissipation toppling gaps
           G = floor(ln(u) / ln(1 - p_diss)),  u = ((r >> 11) + 0.5) / 2^53,
         drawn from SplitMix64 (identically distributed to per-toppling trials).
         Any neighbour v reaching z[v] >= 2d that is not already queued is
         appended to the FIFO queue.
      3. During the observation window (ticks 1..T_window), every toppling of
         site u stamps site u with tick t, overwriting any prior window stamp
         at u (same-tick re-toppling gives survival lag tau = 0).
    """
    N = L ** d
    two_d = 2 * d
    st = seed
    mask64 = MASK64
    inv_2_53 = 1.0 / (1 << 53)
    log_fn = math.log

    if d == 1:
        z = [1] * N
    else:
        z = [0] * N
        span = two_d - 1
        for i in range(N):
            st = (st + 0x9E3779B97F4A7C15) & mask64
            w = st
            w = ((w ^ (w >> 30)) * 0xBF58476D1CE4E5B9) & mask64
            w = ((w ^ (w >> 27)) * 0x94D049BB133111EB) & mask64
            z[i] = 1 + (((w ^ (w >> 31)) * span) >> 64)

    in_q = bytearray(N)
    q = deque()
    q_append = q.append
    q_pop = q.popleft

    init_grains = sum(z) if check_conservation else 0
    diss_count = 0

    def burn_phase(n_ticks, phase_p):
        nonlocal st, diss_count
        inv_log_p = 1.0 / math.log(1.0 - phase_p)
        st = (st + 0x9E3779B97F4A7C15) & mask64
        w = st
        w = ((w ^ (w >> 30)) * 0xBF58476D1CE4E5B9) & mask64
        w = ((w ^ (w >> 27)) * 0x94D049BB133111EB) & mask64
        next_d = int(log_fn((((w ^ (w >> 31)) >> 11) + 0.5) * inv_2_53) * inv_log_p)
        for _ in range(n_ticks):
            st = (st + 0x9E3779B97F4A7C15) & mask64
            w = st
            w = ((w ^ (w >> 30)) * 0xBF58476D1CE4E5B9) & mask64
            w = ((w ^ (w >> 27)) * 0x94D049BB133111EB) & mask64
            s = ((w ^ (w >> 31)) * N) >> 64
            zs = z[s] + 1
            z[s] = zs
            if zs >= two_d and not in_q[s]:
                in_q[s] = 1
                q_append(s)
                while q:
                    u = q_pop()
                    zu = z[u]
                    na = nbr_all[u]
                    while zu >= two_d:
                        if next_d > 0:
                            k = zu // two_d
                            if k > next_d:
                                k = next_d
                            zu -= k * two_d
                            next_d -= k
                            for v in na:
                                zv = z[v] + k
                                z[v] = zv
                                if zv >= two_d and not in_q[v]:
                                    in_q[v] = 1
                                    q_append(v)
                        else:
                            zu -= two_d
                            if check_conservation:
                                diss_count += 1
                            st = (st + 0x9E3779B97F4A7C15) & mask64
                            w = st
                            w = ((w ^ (w >> 30)) * 0xBF58476D1CE4E5B9) & mask64
                            w = ((w ^ (w >> 27)) * 0x94D049BB133111EB) & mask64
                            next_d = int(
                                log_fn((((w ^ (w >> 31)) >> 11) + 0.5) * inv_2_53) * inv_log_p
                            )
                            for v in nbr_drop[u]:
                                zv = z[v] + 1
                                z[v] = zv
                                if zv >= two_d and not in_q[v]:
                                    in_q[v] = 1
                                    q_append(v)
                    z[u] = zu
                    in_q[u] = 0
        return next_d

    if pre_burn_0p01 > 0:
        burn_phase(pre_burn_0p01, 0.01)
    next_diss = burn_phase(T_burn, p_diss)

    # Observation window: ticks 1..T_window
    inv_log = 1.0 / math.log(1.0 - p_diss)
    last = [0] * N
    d_hist = [0] * T_window
    total_stamps = 0

    for tick in range(1, T_window + 1):
        st = (st + 0x9E3779B97F4A7C15) & mask64
        w = st
        w = ((w ^ (w >> 30)) * 0xBF58476D1CE4E5B9) & mask64
        w = ((w ^ (w >> 27)) * 0x94D049BB133111EB) & mask64
        s = ((w ^ (w >> 31)) * N) >> 64
        zs = z[s] + 1
        z[s] = zs
        if zs >= two_d and not in_q[s]:
            in_q[s] = 1
            q_append(s)
            while q:
                u = q_pop()
                zu = z[u]
                na = nbr_all[u]
                while zu >= two_d:
                    if next_diss > 0:
                        k = zu // two_d
                        if k > next_diss:
                            k = next_diss
                        zu -= k * two_d
                        next_diss -= k
                        total_stamps += k
                        prev = last[u]
                        if prev:
                            d_hist[tick - prev] += 1
                        if k > 1:
                            d_hist[0] += k - 1
                        last[u] = tick
                        for v in na:
                            zv = z[v] + k
                            z[v] = zv
                            if zv >= two_d and not in_q[v]:
                                in_q[v] = 1
                                q_append(v)
                    else:
                        zu -= two_d
                        total_stamps += 1
                        prev = last[u]
                        if prev:
                            d_hist[tick - prev] += 1
                        last[u] = tick
                        if check_conservation:
                            diss_count += 1
                        st = (st + 0x9E3779B97F4A7C15) & mask64
                        w = st
                        w = ((w ^ (w >> 30)) * 0xBF58476D1CE4E5B9) & mask64
                        w = ((w ^ (w >> 27)) * 0x94D049BB133111EB) & mask64
                        next_diss = int(
                            log_fn((((w ^ (w >> 31)) >> 11) + 0.5) * inv_2_53) * inv_log
                        )
                        for v in nbr_drop[u]:
                            zv = z[v] + 1
                            z[v] = zv
                            if zv >= two_d and not in_q[v]:
                                in_q[v] = 1
                                q_append(v)
                z[u] = zu
                in_q[u] = 0

    if check_conservation:
        final_grains = sum(z)
        expected_grains = init_grains + pre_burn_0p01 + T_burn + T_window - diss_count
        assert final_grains == expected_grains, (
            f"Grain conservation mismatch: {final_grains} != {expected_grains}"
        )
        assert max(z) < two_d, f"Unstable site remaining: max(z)={max(z)}"

    c_hist = [0] * T_window
    for lt in last:
        if lt:
            c_hist[T_window - lt] += 1

    W = total_stamps / T_window
    rmst, f_cens, surv_at, rmst_1000 = kaplan_meier_from_hists(
        d_hist, c_hist, total_stamps, T_window
    )
    R_vals = {tr: W * surv_at[tr] for tr in T_READS}
    return {
        "W": W,
        "P": rmst,
        "P_1000": rmst_1000,
        "f_cens": f_cens,
        "R": R_vals,
        "frac_tau0": d_hist[0] / total_stamps if total_stamps else 0.0,
    }


# ---------------------------------------------------------------------------
# Semi-analytic lattice return probabilities (infinite Z^d and finite Z_L^d)
# ---------------------------------------------------------------------------

def scaled_bessel_i0(x):
    """Compute exp(-x) * I_0(x) accurately for all x >= 0."""
    if x <= 25.0:
        half_x2 = 0.25 * x * x
        term = 1.0
        total = 1.0
        k = 1
        while term > 1e-16 * total and k < 200:
            term *= half_x2 / (k * k)
            total += term
            k += 1
        return math.exp(-x) * total
    # Asymptotic series for exp(-x) * I_0(x)
    inv_8x = 1.0 / (8.0 * x)
    term = 1.0
    total = 1.0
    for k in range(1, 30):
        f = 2 * k - 1
        nxt = term * (f * f) * inv_8x / k
        if nxt > term:
            break
        term = nxt
        total += term
        if term < 1e-16 * total:
            break
    return total / math.sqrt(2.0 * math.pi * x)


def infinite_green_zero(d, n_quad=2000):
    """
    Compute Green's function at the origin G_d(0) = sum_{n>=0} p_n^{(d)}
    for d >= 3 via the exact Laplace-Bessel representation:
      G_d(0) = integral_0^inf [exp(-t/d) I_0(t/d)]^d dt.
    Uses composite Simpson's rule with smooth substitution t = c * tan(theta)^2
    on theta in [0, pi/2].
    """
    if d <= 2:
        return math.inf
    c = 8.0 * d
    inv_d = 1.0 / d
    h = (0.5 * math.pi) / n_quad
    end_val = (
        2.0 * (c ** -0.5) * ((3.0 / (2.0 * math.pi)) ** 1.5)
        if d == 3
        else 0.0
    )
    total = end_val  # f(0) = 0, f(pi/2) = end_val
    for i in range(1, n_quad):
        theta = i * h
        s = math.sin(theta)
        co = math.cos(theta)
        tan_t = s / co
        t = c * tan_t * tan_t
        dt_dtheta = 2.0 * c * tan_t / (co * co)
        g = scaled_bessel_i0(t * inv_d)
        weight = 4.0 if (i & 1) else 2.0
        total += weight * (g ** d) * dt_dtheta
    return total * h / 3.0


def infinite_return_probs(d, max_steps):
    """
    Exact n-step return probabilities p_n^{(d)} on infinite Z^d for n = 0..max_steps.
    Uses p_{2m}^{(1)} = C(2m,m) 2^{-2m}, p_{2m}^{(2)} = (p_{2m}^{(1)})^2, and
    exact binomial step-splitting convolution across orthogonal subspaces.
    """
    M = max_steps // 2
    p1 = [0.0] * (M + 1)
    p1[0] = 1.0
    for m in range(1, M + 1):
        p1[m] = p1[m - 1] * (2 * m - 1) / (2 * m)

    if d == 1:
        p = [0.0] * (max_steps + 1)
        for m in range(M + 1):
            p[2 * m] = p1[m]
        return p

    p2 = [x * x for x in p1]
    if d == 2:
        p = [0.0] * (max_steps + 1)
        for m in range(M + 1):
            p[2 * m] = p2[m]
        return p

    lgf = [math.lgamma(k + 1) for k in range(max_steps + 1)]

    def combine(pa, da, pb, db):
        dt = da + db
        la = math.log(da / dt)
        lb = math.log(db / dt)
        out = [0.0] * (M + 1)
        out[0] = 1.0
        for m in range(1, M + 1):
            two_m = 2 * m
            lg_num = lgf[two_m]
            acc = 0.0
            for j in range(m + 1):
                two_j = 2 * j
                two_r = two_m - two_j
                w = math.exp(
                    lg_num - lgf[two_j] - lgf[two_r] + two_j * la + two_r * lb
                )
                acc += w * pa[j] * pb[m - j]
            out[m] = acc
        return out

    if d == 3:
        pm = combine(p1, 1, p2, 2)
    elif d == 4:
        pm = combine(p2, 2, p2, 2)
    elif d == 5:
        p4 = combine(p2, 2, p2, 2)
        pm = combine(p1, 1, p4, 4)
    elif d == 6:
        p3 = combine(p1, 1, p2, 2)
        pm = combine(p3, 3, p3, 3)
    else:
        raise ValueError(f"Unsupported dimension d={d}")

    p = [0.0] * (max_steps + 1)
    for m in range(M + 1):
        p[2 * m] = pm[m]
    return p


def torus_return_probs_1d(L, max_n):
    """Exact n-step return probability on periodic Z_L via discrete Fourier modes."""
    half = L // 2
    pairs = [(1.0, 1.0)]
    for k in range(1, half):
        pairs.append((math.cos(2.0 * math.pi * k / L), 2.0))
    if L % 2 == 0:
        pairs.append((-1.0, 1.0))
    elif half >= 1:
        pairs.append((math.cos(2.0 * math.pi * half / L), 2.0))

    pows = [w for _, w in pairs]
    cs = [c for c, _ in pairs]
    inv_L = 1.0 / L
    p = [0.0] * (max_n + 1)
    p[0] = 1.0
    m = len(pairs)
    for n in range(1, max_n + 1):
        acc = 0.0
        for i in range(m):
            pw = pows[i] * cs[i]
            pows[i] = pw
            acc += pw
        p[n] = acc * inv_L
    return p


def torus_return_probs(d, L, max_n):
    """
    Exact n-step return probabilities p_n^{(d, L)} on finite periodic torus Z_L^d
    for n = 0..max_n, via exact 1D Fourier modes and binomial step-splitting.
    """
    p1 = torus_return_probs_1d(L, max_n)
    if d == 1:
        return p1

    lgf = [math.lgamma(k + 1) for k in range(max_n + 1)]

    def combine(pa, da, pb, db):
        dt = da + db
        la = math.log(da / dt)
        lb = math.log(db / dt)
        out = [0.0] * (max_n + 1)
        out[0] = 1.0
        for n in range(1, max_n + 1):
            lg_n = lgf[n]
            acc = 0.0
            for j in range(n + 1):
                a = pa[j]
                b = pb[n - j]
                if a == 0.0 or b == 0.0:
                    continue
                w = math.exp(lg_n - lgf[j] - lgf[n - j] + j * la + (n - j) * lb)
                acc += w * a * b
            out[n] = acc
        return out

    p2 = combine(p1, 1, p1, 1)
    if d == 2:
        return p2
    if d == 3:
        return combine(p1, 1, p2, 2)
    if d == 4:
        return combine(p2, 2, p2, 2)
    if d == 5:
        p4 = combine(p2, 2, p2, 2)
        return combine(p1, 1, p4, 4)
    if d == 6:
        p3 = combine(p1, 1, p2, 2)
        return combine(p3, 3, p3, 3)
    raise ValueError(f"Unsupported dimension d={d}")


def first_return_and_survival(p):
    """
    Solve the renewal identity p_n = sum_{k=1}^n f_k p_{n-k} for first-return
    probabilities f_n = P(T_ret = n), and return survival S(k) = P(T_ret >= k).
    """
    max_n = len(p) - 1
    f = [0.0] * (max_n + 1)
    for n in range(1, max_n + 1):
        val = p[n]
        for k in range(1, n):
            fk = f[k]
            if fk:
                val -= fk * p[n - k]
        f[n] = val if val > 0.0 else 0.0
    S = [1.0] * (max_n + 2)
    cum = 0.0
    for k in range(1, max_n + 2):
        rem = 1.0 - cum
        S[k] = rem if rem > 0.0 else 0.0
        if k <= max_n:
            cum += f[k]
    return f, S


def infinite_d1_rmst(H):
    """
    Exact restricted mean survival time E[min(T_ret, H)] on infinite Z^1.
    Uses the identity S^{(1)}(2m-1) = S^{(1)}(2m) = p_{2m-2}^{(1)} = C(2m-2, m-1) 2^{-(2m-2)}.
    """
    total = 0.0
    p_even = 1.0  # p_0^{(1)}
    k = 1
    m = 0
    while k <= H:
        total += p_even
        k += 1
        if k <= H:
            total += p_even
            k += 1
        m += 1
        p_even *= (2 * m - 1) / (2 * m)
    return total


# ---------------------------------------------------------------------------
# Aggregation and summary helpers
# ---------------------------------------------------------------------------

def mean_and_se(vals):
    """Return (mean, standard_error) over a non-empty list of floats."""
    n = len(vals)
    m = sum(vals) / n
    if n < 2:
        return m, 0.0
    var = sum((x - m) ** 2 for x in vals) / (n - 1)
    return m, math.sqrt(var / n)


def aggregate_seeds(seed_results):
    """Aggregate per-seed metrics into (mean, se) pairs."""
    out = {}
    for key in ("W", "P", "P_1000", "f_cens"):
        out[key] = mean_and_se([r[key] for r in seed_results])
    out["R"] = {tr: mean_and_se([r["R"][tr] for r in seed_results]) for tr in T_READS}
    if "frac_tau0" in seed_results[0]:
        out["frac_tau0"] = mean_and_se([r["frac_tau0"] for r in seed_results])
    return out


def argmax_info(rows, t_read):
    """
    Identify where R(d, t_read) is maximal across d = 1..6.
    Returns dict with d_max, val, se, location ('interior' for 2<=d<=5, else 'end'),
    and list of dimensions within 1 combined SE of the maximum.
    """
    best = max(rows, key=lambda r: r["stats"]["R"][t_read][0])
    d_max = best["d"]
    v_max, se_max = best["stats"]["R"][t_read]
    loc = "interior (2<=d<=5)" if 2 <= d_max <= 5 else "end"
    tied = []
    for r in rows:
        if r["d"] == d_max:
            continue
        v, se = r["stats"]["R"][t_read]
        comb_se = math.hypot(se_max, se)
        if v_max - v <= comb_se and comb_se > 0.0:
            tied.append(r["d"])
    return {
        "d_max": d_max,
        "val": v_max,
        "se": se_max,
        "loc": loc,
        "near_ties": tied,
    }


# ---------------------------------------------------------------------------
# Self-tests
# ---------------------------------------------------------------------------

def run_self_tests():
    """Run deterministic self-tests before main computations; return summary lines."""
    lines = []

    # 1. Neighbor tables on Z_L^d
    for d, L in LATTICES_1E4:
        na, nd = build_periodic_neighbors(d, L)
        N = L ** d
        assert len(na) == N and len(nd) == N
        # Spot-check 50 sites (all sites if N <= 50)
        step = max(1, N // 50)
        for u in range(0, N, step):
            assert len(na[u]) == 2 * d
            assert len(nd[u]) == 2 * d - 1
            assert len(set(na[u])) == 2 * d
            assert u not in na[u]
            for v in na[u]:
                assert u in na[v]
    lines.append("  1. Periodic Z_L^d neighbour tables (degree 2d, symmetric, no self-loops): OK")

    # 2. Kaplan-Meier exact checks
    # Case 2a: deterministic tau = 1 over T = 5
    rmst, fc, sv, _ = kaplan_meier_from_hists(
        [0, 4, 0, 0, 0], [1, 0, 0, 0, 0], 5, 5, t_reads=(1, 2)
    )
    assert abs(rmst - 1.0) < 1e-12 and abs(sv[1] - 1.0) < 1e-12 and abs(sv[2]) < 1e-12
    assert abs(fc - 0.2) < 1e-12
    # Case 2b: deterministic tau = 2 over T = 5
    rmst, fc, sv, _ = kaplan_meier_from_hists(
        [0, 0, 3, 0, 0], [1, 1, 0, 0, 0], 5, 5, t_reads=(1, 2, 3)
    )
    assert abs(rmst - 2.0) < 1e-12 and abs(sv[2] - 1.0) < 1e-12 and abs(sv[3]) < 1e-12
    # Case 2c: all censored over T = 5
    rmst, fc, sv, _ = kaplan_meier_from_hists(
        [0, 0, 0, 0, 0], [1, 1, 1, 1, 1], 5, 5, t_reads=(1, 4)
    )
    assert abs(rmst - 5.0) < 1e-12 and abs(fc - 1.0) < 1e-12 and abs(sv[4] - 1.0) < 1e-12
    lines.append("  2. Discrete Kaplan-Meier exact identities (tau=1, tau=2, all-censored): OK")

    # 3. Semi-analytic return probabilities & Watson constant G_3(0)
    watson_exact = (
        math.sqrt(6.0)
        / (32.0 * math.pi ** 3)
        * math.gamma(1.0 / 24.0)
        * math.gamma(5.0 / 24.0)
        * math.gamma(7.0 / 24.0)
        * math.gamma(11.0 / 24.0)
    )
    g3 = infinite_green_zero(3)
    assert abs(g3 - watson_exact) < 1e-10, f"G_3(0) error: {abs(g3 - watson_exact)}"
    p1 = infinite_return_probs(1, 20)
    _, S1 = first_return_and_survival(p1)
    assert abs(S1[10] - 35.0 / 128.0) < 1e-15
    assert abs(infinite_d1_rmst(20) - sum(S1[1:21])) < 1e-13
    # Torus vs infinite Z^d exact match for n < L
    for d, L in [(1, 20), (2, 12), (3, 8)]:
        pinf = infinite_return_probs(d, L - 1)
        ptor = torus_return_probs(d, L, L - 1)
        max_diff = max(abs(pinf[n] - ptor[n]) for n in range(L))
        assert max_diff < 1e-14, f"d={d} torus vs Z^d diff={max_diff}"
    lines.append(
        f"  3. Return probabilities & Watson integral G_3(0)={g3:.12f} "
        f"(err={abs(g3 - watson_exact):.2e}): OK"
    )

    # 4. Sandpile exact grain conservation and post-tick stability
    for d, L in [(1, 50), (2, 8), (3, 4), (4, 3)]:
        na, nd = build_periodic_neighbors(d, L)
        run_sandpile_seed(
            d, L, na, nd, p_diss=0.05, T_burn=300, T_window=300,
            seed=make_seed(999, d, 0), check_conservation=True
        )
    lines.append("  4. Sandpile grain conservation & post-tick stability (d=1..4): OK")

    # 5. KM vs direct uncensored sub-window check on walk-mark (d=2, L=20, T=10000)
    na2, _ = build_periodic_neighbors(2, 20)
    T_chk = 10000
    st = make_seed(777, 2, 0)
    N2 = 400
    pos = 0
    last = [0] * N2
    d_hist = [0] * T_chk
    # Record write tick and survival for direct uncensored sub-window
    write_surv_ge = {10: 0, 100: 0, 1000: 0}
    for tick in range(1, T_chk + 1):
        st, r = splitmix64_next(st)
        pos = na2[pos][(r * 4) >> 64]
        prev = last[pos]
        if prev:
            lag = tick - prev
            d_hist[lag] += 1
            for tr in T_READS:
                if prev <= T_chk - tr and lag >= tr:
                    write_surv_ge[tr] += 1
        last[pos] = tick
    c_hist = [0] * T_chk
    for lt in last:
        if lt:
            c_hist[T_chk - lt] += 1
            for tr in T_READS:
                if lt <= T_chk - tr:
                    write_surv_ge[tr] += 1
    _, _, sv_km, _ = kaplan_meier_from_hists(d_hist, c_hist, T_chk, T_chk)
    max_km_dir = 0.0
    for tr in T_READS:
        r_dir = write_surv_ge[tr] / (T_chk - tr)
        max_km_dir = max(max_km_dir, abs(sv_km[tr] - r_dir))
    assert max_km_dir < 0.01, f"KM vs direct diff={max_km_dir}"
    lines.append(
        f"  5. Kaplan-Meier vs direct uncensored sub-window check (max |diff|={max_km_dir:.4f}): OK"
    )
    return lines


# ---------------------------------------------------------------------------
# Main computation drivers
# ---------------------------------------------------------------------------

def run_walk_suite(label, lattices, tag, T_burn=WALK_BURN, T_window=WALK_WINDOW):
    """Run Process (A) walk-mark across d=1..6, N_SEEDS seeds each."""
    t_suite0 = time.perf_counter()
    c_suite0 = time.process_time()
    rows = []
    for d, L in lattices:
        t0 = time.perf_counter()
        nbr_all, _ = build_periodic_neighbors(d, L)
        seed_res = []
        for s_idx in range(N_SEEDS):
            seed = make_seed(tag, d, s_idx)
            seed_res.append(run_walk_mark_seed(d, L, nbr_all, T_burn, T_window, seed))
        elapsed = time.perf_counter() - t0
        rows.append({
            "d": d,
            "L": L,
            "N": L ** d,
            "stats": aggregate_seeds(seed_res),
            "elapsed": elapsed,
        })
    return {
        "label": label,
        "T_burn": T_burn,
        "T_window": T_window,
        "rows": rows,
        "elapsed": time.perf_counter() - t_suite0,
        "cpu_time": time.process_time() - c_suite0,
    }


def run_sandpile_suite(p_diss, lattices, tag):
    """Run Process (B) sandpile-stamp across d=1..6, N_SEEDS seeds each."""
    pre_burn, T_burn, T_window = SANDPILE_SCHEDULE[p_diss]
    t_suite0 = time.perf_counter()
    c_suite0 = time.process_time()
    rows = []
    for d, L in lattices:
        t0 = time.perf_counter()
        nbr_all, nbr_drop = build_periodic_neighbors(d, L)
        seed_res = []
        for s_idx in range(N_SEEDS):
            seed = make_seed(tag, d, s_idx)
            seed_res.append(
                run_sandpile_seed(
                    d, L, nbr_all, nbr_drop, p_diss, T_burn, T_window, seed,
                    pre_burn_0p01=pre_burn,
                )
            )
        elapsed = time.perf_counter() - t0
        rows.append({
            "d": d,
            "L": L,
            "N": L ** d,
            "stats": aggregate_seeds(seed_res),
            "elapsed": elapsed,
        })
    return {
        "p_diss": p_diss,
        "pre_burn": pre_burn,
        "T_burn": T_burn,
        "T_window": T_window,
        "rows": rows,
        "elapsed": time.perf_counter() - t_suite0,
        "cpu_time": time.process_time() - c_suite0,
    }


def compute_walk_semi_analytic(lattices_1e4):
    """
    Compute exact semi-analytic walk-mark quantities for d = 1..6 on both:
      - Infinite lattice Z^d (exact up to n = 1000, plus G_d(0) and p_esc(d))
      - Finite periodic torus Z_L^d at matched N ~ 10^4 (exact up to n = 1000,
        plus exact uncensored Kac mean P_Kac = L^d).
    """
    t0 = time.perf_counter()
    max_n = 1000
    rows = []
    for d, L in lattices_1e4:
        p_inf = infinite_return_probs(d, max_n)
        _, S_inf = first_return_and_survival(p_inf)
        G0 = infinite_green_zero(d)
        p_esc = 0.0 if d <= 2 else 1.0 / G0
        rmst_inf_1000 = sum(S_inf[1:1001])

        p_tor = torus_return_probs(d, L, max_n)
        _, S_tor = first_return_and_survival(p_tor)
        rmst_tor_1000 = sum(S_tor[1:1001])

        rows.append({
            "d": d,
            "L": L,
            "N": L ** d,
            "G0": G0,
            "p_esc": p_esc,
            "S_inf": {tr: S_inf[tr] for tr in T_READS},
            "S_tor": {tr: S_tor[tr] for tr in T_READS},
            "rmst_inf_1000": rmst_inf_1000,
            "rmst_tor_1000": rmst_tor_1000,
            "rmst_inf_T": infinite_d1_rmst(WALK_WINDOW) if d == 1 else None,
        })
    return rows, time.perf_counter() - t0


# ---------------------------------------------------------------------------
# Formatting helpers
# ---------------------------------------------------------------------------

def fmt_pm(mean_se, decimals=4):
    m, se = mean_se
    return f"{m:.{decimals}f}+/-{se:.{decimals}f}"


def format_walk_table(suite):
    lines = []
    lines.append(
        f"Process (A) walk-mark [{suite['label']}]  "
        f"(burn-in={suite['T_burn']}, window T={suite['T_window']}, "
        f"seeds={N_SEEDS}, wall={suite['elapsed']:.2f}s, cpu={suite['cpu_time']:.2f}s)"
    )
    hdr = (
        f"{'d':>2} {'L':>6} {'N=L^d':>6}  {'W':>12}  {'P_KM (ticks)':>18}  "
        f"{'f_cens':>11}  {'R(10)':>14}  {'R(100)':>14}  {'R(1000)':>14}  {'t(s)':>5}"
    )
    lines.append(hdr)
    lines.append("-" * len(hdr))
    for r in suite["rows"]:
        st = r["stats"]
        lines.append(
            f"{r['d']:2d} {r['L']:6d} {r['N']:6d}  "
            f"{fmt_pm(st['W'], 4):>12}  "
            f"{fmt_pm(st['P'], 2):>18}  "
            f"{fmt_pm(st['f_cens'], 4):>11}  "
            f"{fmt_pm(st['R'][10], 4):>14}  "
            f"{fmt_pm(st['R'][100], 4):>14}  "
            f"{fmt_pm(st['R'][1000], 4):>14}  "
            f"{r['elapsed']:5.2f}"
        )
    return lines


def format_sandpile_table(suite):
    lines = []
    pre_str = f"pre-burn={suite['pre_burn']}@0.01 + " if suite["pre_burn"] else ""
    lines.append(
        f"Process (B) sandpile-stamp [p_diss={suite['p_diss']}]  "
        f"({pre_str}burn-in={suite['T_burn']}, window T={suite['T_window']}, "
        f"seeds={N_SEEDS}, wall={suite['elapsed']:.2f}s, cpu={suite['cpu_time']:.2f}s)"
    )
    hdr = (
        f"{'d':>2} {'L':>6} {'N=L^d':>6}  {'W (stamps/t)':>15}  {'P_KM (ticks)':>16}  "
        f"{'f_cens':>11}  {'f(tau=0)':>11}  "
        f"{'R(10)':>14}  {'R(100)':>14}  {'R(1000)':>14}  {'t(s)':>5}"
    )
    lines.append(hdr)
    lines.append("-" * len(hdr))
    for r in suite["rows"]:
        st = r["stats"]
        lines.append(
            f"{r['d']:2d} {r['L']:6d} {r['N']:6d}  "
            f"{fmt_pm(st['W'], 2):>15}  "
            f"{fmt_pm(st['P'], 2):>16}  "
            f"{fmt_pm(st['f_cens'], 4):>11}  "
            f"{fmt_pm(st['frac_tau0'], 4):>11}  "
            f"{fmt_pm(st['R'][10], 3):>14}  "
            f"{fmt_pm(st['R'][100], 3):>14}  "
            f"{fmt_pm(st['R'][1000], 4):>14}  "
            f"{r['elapsed']:5.2f}"
        )
    return lines


def main():
    t_total0 = time.perf_counter()
    c_total0 = time.process_time()
    out = []

    out.append("FIXED-DIMENSION LATTICE TRACE COMPUTATION (d = 1..6, PERIODIC Z_L^d)")
    out.append("=" * 108)
    out.append("All quantities below are computed numerically or semi-analytically; no physical interpretation.")
    out.append(f"Python version: {sys.version.split()[0]} (pure standard library)")
    out.append("Seeded generator: SplitMix64 (64-bit state, deterministic per (process, sensitivity, d, seed)).")
    out.append("")
    out.append("LATTICE SIZES (periodic hypercubic Z_L^d, actual node count N = L^d)")
    out.append("-" * 108)
    for label, lats in [
        ("Primary (~1e4)", LATTICES_1E4),
        ("Sensitivity A (~3e3)", LATTICES_3E3),
        ("Sensitivity A (~3e4)", LATTICES_3E4),
    ]:
        desc = ", ".join(f"d={d}: L={L} (N={L**d})" for d, L in lats)
        out.append(f"  {label:22s}: {desc}")
    out.append("")
    out.append("EXACT DYNAMICAL RULES & ESTIMATORS")
    out.append("-" * 108)
    out.append("  Process (A) walk-mark:")
    out.append("    - One unbiased nearest-neighbour walker on periodic Z_L^d.")
    out.append("    - At each tick t, the walker steps to one of the 2d nearest neighbours chosen uniformly")
    out.append("      by SplitMix64 (upper 64 bits of (r * 2d) >> 64), and stamps the visited site with tick t.")
    out.append("    - Revisiting a site overwrites its stamp; survival lag is tau = t_revisit - t_write.")
    out.append("  Process (B) sandpile-stamp:")
    out.append("    - Abelian sandpile on periodic Z_L^d; toppling threshold is 2d.")
    out.append("    - Initial pre-burn-in heights: z = 1 everywhere for d = 1; for d >= 2, independent uniform")
    out.append("      samples from {1, ..., 2d - 1} via SplitMix64.")
    out.append("    - Each tick t: add 1 grain to one uniformly sampled site in Z_L^d; relax all unstable sites")
    out.append("      (z >= 2d) via a FIFO queue until max(z) < 2d.")
    out.append("    - Dissipation rule (exact): on each toppling of site u, z[u] decreases by 2d and 1 grain")
    out.append("      is lost independently with probability p_diss instead of being sent to the fixed neighbour")
    out.append("      u + e_1 (only the other 2d - 1 neighbours each receive +1 grain); otherwise all 2d neighbours")
    out.append("      each receive +1 grain. Independent Bernoulli(p_diss) dissipation events are sampled via")
    out.append("      exact Geometric(p_diss) inter-dissipation toppling gaps G = floor(ln(u) / ln(1 - p_diss))")
    out.append("      with u = ((r >> 11) + 0.5) / 2^53 from SplitMix64.")
    out.append("    - Each toppling during the observation window stamps site u with tick t, overwriting any")
    out.append("      prior window stamp at u (multiple topplings of u in the same tick yield tau = 0).")
    out.append("  Window estimators (cohort of stamps written during ticks 1..T after burn-in):")
    out.append("    - W = (total stamps written in ticks 1..T) / T.")
    out.append("    - Right-censoring at tick T is handled by exact discrete Kaplan-Meier:")
    out.append("      S_KM(k) = P_hat(tau >= k) = prod_{j=0}^{k-1} (1 - d_j / n_j), with risk set n_j including")
    out.append("      both events at lag >= j and censored stamps with age T - t_write >= j.")
    out.append("    - P = P_KM = sum_{k=1}^{T} S_KM(k) (Kaplan-Meier restricted mean survival time up to T);")
    out.append("      the censored fraction f_cens = (stamps still active at tick T) / (total window stamps)")
    out.append("      is reported alongside P.")
    out.append("    - R(T_read) = W * S_KM(T_read) for T_read in {10, 100, 1000}.")
    out.append("    - Reported values are mean +/- standard error across 10 independent seeds.")
    out.append("    - Runtime scaling note: for Process (B) at p_diss = 0.001 (~1000 topplings/tick), T is")
    out.append("      reduced to 1500 ticks (after 4000-tick pre-equilibration at p_diss = 0.01 plus 1000-tick")
    out.append("      burn-in at p_diss = 0.001) to keep every run under ~5 minutes on one core;")
    out.append("      at p_diss = 0.01, T = 10000 (burn-in 6000); at p_diss = 0.1, T = 25000 (burn-in 6000).")
    out.append("      For Process (A) walk-mark, T = 100000 (burn-in 20000) across all three node counts.")
    out.append("")

    # Self-tests
    t_st0 = time.perf_counter()
    st_lines = run_self_tests()
    t_st = time.perf_counter() - t_st0
    out.append(f"SELF-TESTS (time={t_st:.2f}s)")
    out.append("-" * 108)
    out.extend(st_lines)
    out.append("")

    # Semi-analytic walk-mark check
    semi_rows, t_semi = compute_walk_semi_analytic(LATTICES_1E4)

    # Process (A) primary and sensitivity runs
    walk_1e4 = run_walk_suite("N~1e4 primary", LATTICES_1E4, tag=101)
    walk_3e3 = run_walk_suite("N~3e3 sensitivity", LATTICES_3E3, tag=102)
    walk_3e4 = run_walk_suite("N~3e4 sensitivity", LATTICES_3E4, tag=103)

    # Process (B) primary and sensitivity runs
    sand_001 = run_sandpile_suite(0.01, LATTICES_1E4, tag=201)
    sand_010 = run_sandpile_suite(0.1, LATTICES_1E4, tag=202)
    sand_0001 = run_sandpile_suite(0.001, LATTICES_1E4, tag=203)

    # Section: Semi-analytic check for walk-mark
    out.append(f"SEMI-ANALYTIC CHECK FOR PROCESS (A) WALK-MARK (d = 1..6, time={t_semi:.2f}s)")
    out.append("-" * 108)
    out.append("  Formulas:")
    out.append("    - Write rate: W = 1 identically on both infinite Z^d and finite periodic Z_L^d.")
    out.append("    - n-step return probability on infinite Z^d (zero for odd n):")
    out.append("        p_{2m}^{(1)} = C(2m, m) 2^{-2m},  p_{2m}^{(2)} = (p_{2m}^{(1)})^2,")
    out.append("        p_{2m}^{(d1+d2)} = sum_{j=0}^{m} C(2m,2j) (d1/d)^{2j} (d2/d)^{2(m-j)} p_{2j}^{(d1)} p_{2(m-j)}^{(d2)}.")
    out.append("    - n-step return probability on finite periodic Z_L^d:")
    out.append("        p_n^{(d,L)} = L^{-d} sum_{k in {0..L-1}^d} [ (1/d) sum_{mu=1}^d cos(2 pi k_mu / L) ]^n,")
    out.append("      evaluated by exact 1D Fourier modes combined with binomial step-splitting.")
    out.append("    - First-return distribution f_n = P(T_ret = n) by renewal inversion:")
    out.append("        f_n = p_n - sum_{k=1}^{n-1} f_k p_{n-k},  S(k) = P(T_ret >= k) = 1 - sum_{m=1}^{k-1} f_m,")
    out.append("      giving R(T_read) = W * S(T_read) = S(T_read).")
    out.append("    - Escape probability on infinite Z^d: p_esc(d) = 0 for d = 1, 2 (recurrent);")
    out.append("      for d >= 3 (transient), p_esc(d) = 1 / G_d(0), where")
    out.append("        G_d(0) = sum_{n>=0} p_n^{(d)} = integral_0^inf [exp(-t/d) I_0(t/d)]^d dt.")
    out.append("    - Uncensored mean survival time P = E[T_ret]:")
    out.append("        * On infinite Z^d: P_inf(d) = +inf for ALL d >= 1 (recurrent non-summable tail")
    out.append("          S^{(1)}(k) ~ sqrt(2/(pi k)) and S^{(2)}(k) ~ pi/ln(k) for d = 1, 2; positive escape")
    out.append("          probability p_esc(d) > 0 for d >= 3). Restricted mean up to H is sum_{k=1}^H S(k).")
    out.append("        * On finite periodic Z_L^d: by Kac's lemma for the uniform stationary distribution")
    out.append("          pi(x) = 1/N, the exact uncensored mean return time is P_Kac(d) = N = L^d.")
    out.append("  Finite-size caveat:")
    out.append("    - S_torus(k) matches S_inf(k) identically for k < L and closely for k << L^2.")
    out.append("    - At fixed N ~ 10^4, L = N^{1/d} decreases from 10000 (d=1) to 5 (d=6), so torus wrapping")
    out.append("      enters at lag ~ L^2 (10^8, 10^4, 484, 100, 36, 25); for d = 3..6 at T_read = 1000,")
    out.append("      S_torus(1000) is visibly below S_inf(1000) due to finite-volume revisits (and for odd")
    out.append("      L = 5 at d = 6, odd-step wrap returns occur for n >= 5).")
    out.append("    - Conversely, for d = 1 (L^2 = 10^8 >> T = 100000), the window-truncated P_KM(T) matches")
    out.append("      the infinite-Z^1 restricted mean E_inf[min(T_ret, T)] = "
               f"{semi_rows[0]['rmst_inf_T']:.2f}, far below P_Kac = 10000;")
    out.append("      for d = 3..6 (T = 100000 >> N), torus mixing completes within the window and P_KM(T)")
    out.append("      approaches P_Kac = N = L^d.")
    out.append("")
    shdr = (
        f"{'d':>2} {'L':>5} {'N':>6} {'G_d(0)':>9} {'p_esc':>8}  "
        f"{'S_inf(10)':>9} {'S_tor(10)':>9} {'sim(10)':>9}  "
        f"{'S_inf(100)':>10} {'S_tor(100)':>10} {'sim(100)':>9}  "
        f"{'S_inf(1e3)':>10} {'S_tor(1e3)':>10} {'sim(1e3)':>9}"
    )
    out.append(shdr)
    out.append("-" * len(shdr))
    for sr, wr in zip(semi_rows, walk_1e4["rows"]):
        g_str = "inf" if math.isinf(sr["G0"]) else f"{sr['G0']:.6f}"
        st = wr["stats"]
        out.append(
            f"{sr['d']:2d} {sr['L']:5d} {sr['N']:6d} {g_str:>9} {sr['p_esc']:8.5f}  "
            f"{sr['S_inf'][10]:9.5f} {sr['S_tor'][10]:9.5f} {st['R'][10][0]:9.5f}  "
            f"{sr['S_inf'][100]:10.5f} {sr['S_tor'][100]:10.5f} {st['R'][100][0]:9.5f}  "
            f"{sr['S_inf'][1000]:10.5f} {sr['S_tor'][1000]:10.5f} {st['R'][1000][0]:9.5f}"
        )
    out.append("")
    out.append("  Restricted mean up to H = 1000 and full-window P_KM(T=100000) vs Kac mean N = L^d:")
    phdr = (
        f"{'d':>2} {'N=P_Kac':>8}  {'RMST_inf(1000)':>14}  {'RMST_tor(1000)':>14}  "
        f"{'RMST_sim(1000)':>18}  {'P_KM_sim(1e5)':>18}"
    )
    out.append(phdr)
    out.append("-" * len(phdr))
    for sr, wr in zip(semi_rows, walk_1e4["rows"]):
        st = wr["stats"]
        out.append(
            f"{sr['d']:2d} {sr['N']:8d}  "
            f"{sr['rmst_inf_1000']:14.3f}  "
            f"{sr['rmst_tor_1000']:14.3f}  "
            f"{fmt_pm(st['P_1000'], 3):>18}  "
            f"{fmt_pm(st['P'], 2):>18}"
        )
    out.append("")

    # Process (A) tables
    out.append("PROCESS (A) WALK-MARK TABLES (PRIMARY AND NODE-COUNT SENSITIVITY)")
    out.append("=" * 108)
    for suite in (walk_1e4, walk_3e3, walk_3e4):
        out.extend(format_walk_table(suite))
        out.append("")

    # Process (B) tables
    out.append("PROCESS (B) SANDPILE-STAMP TABLES (BASELINE p_diss=0.01 AND SENSITIVITY p_diss=0.001, 0.1)")
    out.append("=" * 108)
    for suite in (sand_001, sand_0001, sand_010):
        out.extend(format_sandpile_table(suite))
        out.append("")

    # Maxima summary: one line per (process, T_read)
    out.append("MAXIMA SUMMARY (ONE LINE PER (PROCESS, T_read))")
    out.append("=" * 108)
    for tr in T_READS:
        m_base = argmax_info(walk_1e4["rows"], tr)
        m_3e3 = argmax_info(walk_3e3["rows"], tr)
        m_3e4 = argmax_info(walk_3e4["rows"], tr)
        moved = (m_3e3["d_max"] != m_base["d_max"]) or (m_3e4["d_max"] != m_base["d_max"])
        tie_note = f" [within 1 SE: d={m_base['near_ties']}]" if m_base["near_ties"] else ""
        out.append(
            f"(walk-mark,      T_read={tr:4d}): max at d={m_base['d_max']} "
            f"(R={m_base['val']:.4f}+/-{m_base['se']:.4f}) [{m_base['loc']}]{tie_note}; "
            f"sensitivity N~3e3 -> d={m_3e3['d_max']}, N~3e4 -> d={m_3e4['d_max']} "
            f"({'MOVES' if moved else 'unchanged'})."
        )

    for tr in T_READS:
        m_001 = argmax_info(sand_001["rows"], tr)
        m_0001 = argmax_info(sand_0001["rows"], tr)
        m_010 = argmax_info(sand_010["rows"], tr)
        moved = (m_0001["d_max"] != m_001["d_max"]) or (m_010["d_max"] != m_001["d_max"])
        tie_note = f" [within 1 SE: d={m_001['near_ties']}]" if m_001["near_ties"] else ""
        tie_010 = f" (within 1 SE: d={m_010['near_ties']})" if m_010["near_ties"] else ""
        tie_0001 = f" (within 1 SE: d={m_0001['near_ties']})" if m_0001["near_ties"] else ""
        out.append(
            f"(sandpile-stamp, T_read={tr:4d}): max at d={m_001['d_max']} "
            f"(R={m_001['val']:.4f}+/-{m_001['se']:.4f}) [{m_001['loc']}]{tie_note}; "
            f"sensitivity p=0.001 -> d={m_0001['d_max']}{tie_0001}, "
            f"p=0.1 -> d={m_010['d_max']}{tie_010} "
            f"({'MOVES' if moved else 'unchanged'})."
        )
    out.append("")

    # Runtime breakdown
    t_total = time.perf_counter() - t_total0
    c_total = time.process_time() - c_total0
    out.append("RUN TIMES (ONE CORE)")
    out.append("-" * 108)
    out.append(f"  Self-tests:                          wall={t_st:7.2f} s")
    out.append(f"  Semi-analytic walk-mark (d=1..6):    wall={t_semi:7.2f} s")
    out.append(f"  walk-mark N~1e4 (primary):           wall={walk_1e4['elapsed']:7.2f} s  cpu={walk_1e4['cpu_time']:7.2f} s")
    out.append(f"  walk-mark N~3e3 (sensitivity):       wall={walk_3e3['elapsed']:7.2f} s  cpu={walk_3e3['cpu_time']:7.2f} s")
    out.append(f"  walk-mark N~3e4 (sensitivity):       wall={walk_3e4['elapsed']:7.2f} s  cpu={walk_3e4['cpu_time']:7.2f} s")
    out.append(f"  sandpile-stamp p=0.01 (primary):     wall={sand_001['elapsed']:7.2f} s  cpu={sand_001['cpu_time']:7.2f} s")
    out.append(f"  sandpile-stamp p=0.001 (sens.):      wall={sand_0001['elapsed']:7.2f} s  cpu={sand_0001['cpu_time']:7.2f} s")
    out.append(f"  sandpile-stamp p=0.1 (sens.):        wall={sand_010['elapsed']:7.2f} s  cpu={sand_010['cpu_time']:7.2f} s")
    out.append(f"  Total:                               wall={t_total:7.2f} s  cpu={c_total:7.2f} s")

    text = "\n".join(out) + "\n"
    print(text, end="")


if __name__ == "__main__":
    main()
