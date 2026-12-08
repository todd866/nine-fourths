#!/usr/bin/env python3
"""Exact-rational (fractions.Fraction) 4-point CAT(0) quadrilateral-cone Poincare solver
and independent primal+dual certificate verifier for:

  1. All 31 non-isomorphic connected d-regular simple graphs on 3 <= n <= 8, and
  2. Four canonical distance-transitive expanders:
     Petersen (n=10, d=3), Heawood (n=14, d=3), Clebsch (n=16, d=5),
     and Hoffman-Singleton (n=50, d=7).

For every graph G = (V, E) (d-regular, n vertices), this script certifies:
  - exact average shortest-path distance d_bar(G) = (1/n^2) sum_{u,v} dist(u, v)
  - exact cut-cone Poincare constant gamma_cut(G) (for n <= 10)
  - exact 4-point CAT(0) quadrilateral-cone Poincare constant gamma_quad(G)
    with BOTH:
      (a) an exact rational primal witness D* in InQuadCone with E_G(D*) = 1 and V(D*) = gamma*,
      (b) an exact rational dual certificate {(q_i, y_i)} with y_i > 0 proving
          V(D) <= gamma* E_G(D) for EVERY D in InQuadCone.

Usage:
  python3 tools/quad_poincare_cert.py                # run full certification & print table
  python3 tools/quad_poincare_cert.py --write-json tools/quad_poincare_results.json
  python3 tools/quad_poincare_cert.py --verify-json tools/quad_poincare_results.json
"""

from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import sys
from typing import Dict, List, Optional, Sequence, Tuple

AdjList = List[List[int]]


# ---------------------------------------------------------------------------
# Graph helpers: connectivity, shortest paths, canonicalisation, enumeration
# ---------------------------------------------------------------------------

def is_connected(adj: AdjList) -> bool:
    n = len(adj)
    if n == 0:
        return True
    seen = [False] * n
    q = deque([0])
    seen[0] = True
    count = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                count += 1
                q.append(v)
    return count == n


def all_pairs_dist(adj: AdjList) -> List[List[int]]:
    n = len(adj)
    dists = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = du
                    q.append(v)
        dists.append(d)
    return dists


def avg_graph_dist(adj: AdjList) -> Fraction:
    n = len(adj)
    dists = all_pairs_dist(adj)
    total = sum(dists[u][v] for u in range(n) for v in range(n))
    return Fraction(total, n * n)


def exact_gamma_cut(adj: AdjList) -> Fraction:
    """Exact cut-cone Poincare constant for small regular graphs (n <= 10)."""
    n = len(adj)
    d = len(adj[0])
    adj_mask = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= 1 << v
        adj_mask[u] = m
    best = Fraction(0)
    # Fix vertex 0 in S to avoid complement duplicates
    for mask in range(1, 1 << (n - 1)):
        s_mask = (mask << 1) | 1
        k = s_mask.bit_count()
        if k == n:
            continue
        # Count edges leaving S
        cut_edges = 0
        comp = ((1 << n) - 1) ^ s_mask
        tmp = s_mask
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            cut_edges += (adj_mask[u] & comp).bit_count()
            tmp ^= lsb
        if cut_edges > 0:
            # V(delta_S) = 2*k*(n-k)/n^2, E_G(delta_S) = 2*cut_edges/(n*d)
            val = Fraction(d * k * (n - k), n * cut_edges)
            if val > best:
                best = val
    return best


def jacobi_second_eigenvalue(adj: AdjList) -> float:
    """Second-largest eigenvalue of the normalized transition matrix A/d via Jacobi sweeps."""
    n = len(adj)
    d = len(adj[0])
    A = [[0.0] * n for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            A[u][v] = 1.0 / d
    for _ in range(80):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) < 1e-15:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau) if tau != 0.0 else 1.0
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        A[r][p] = c * arp - s * arq
                        A[p][r] = A[r][p]
                        A[r][q] = s * arp + c * arq
                        A[q][r] = A[r][q]
        if max_off < 1e-13:
            break
    eigs = sorted((A[i][i] for i in range(n)), reverse=True)
    return eigs[1]


def canonical_key(adj: AdjList) -> Tuple[int, ...]:
    """Exact canonical form for small simple graphs (n <= 8) via WL-partition + row-pruned search."""
    n = len(adj)
    adj_set = [set(nbrs) for nbrs in adj]
    # Compute distance-profile invariant per vertex (handles disconnected graphs too)
    dists = all_pairs_dist(adj)
    inv: List[object] = [tuple(sorted(dists[u])) for u in range(n)]
    for _ in range(2):
        inv = [(inv[u], tuple(sorted(inv[v] for v in adj[u]))) for u in range(n)]
    groups: Dict[object, List[int]] = {}
    for u, sig in enumerate(inv):
        groups.setdefault(sig, []).append(u)
    ordered_groups = [groups[k] for k in sorted(groups.keys(), key=repr)]

    # Build vertex -> group index map, and permute with incremental upper-triangular row pruning
    # Lower-triangular row i = bitmask of j < i such that perm[j] ~ perm[i].
    # Minimizing tuple(row_i for i in range(n)) is a canonical isomorphism invariant!
    group_sizes = [len(g) for g in ordered_groups]
    best: Optional[List[int]] = None
    perm = [-1] * n
    rows = [0] * n
    used = [False] * n

    def dfs(pos: int, g_idx: int, g_rem: int) -> None:
        nonlocal best
        if pos == n:
            if best is None or rows > best:
                best = rows.copy()
            return
        if g_rem == 0:
            g_idx += 1
            g_rem = group_sizes[g_idx]
        # Compare current prefix rows[0..pos-1] with best[0..pos-1]
        prefix_cmp = 1  # > best (or best is None)
        if best is not None:
            prefix_cmp = 0
            for j in range(pos):
                if rows[j] != best[j]:
                    prefix_cmp = 1 if rows[j] > best[j] else -1
                    break
            if prefix_cmp < 0:
                return
        # Order candidates by descending row value (edges first) to maximize pruning
        cands = []
        for v in ordered_groups[g_idx]:
            if used[v]:
                continue
            r = 0
            nbrs = adj_set[v]
            for j in range(pos):
                if perm[j] in nbrs:
                    r |= 1 << j
            cands.append((r, v))
        cands.sort(reverse=True)
        for r, v in cands:
            if best is not None and prefix_cmp == 0 and r < best[pos]:
                break
            perm[pos] = v
            rows[pos] = r
            used[v] = True
            dfs(pos + 1, g_idx, g_rem - 1)
            used[v] = False
            # Re-evaluate prefix_cmp in case best improved inside recursive call
            if best is not None:
                prefix_cmp = 0
                for j in range(pos):
                    if rows[j] != best[j]:
                        prefix_cmp = 1 if rows[j] > best[j] else -1
                        break
                if prefix_cmp < 0:
                    return

    dfs(0, 0, group_sizes[0])
    assert best is not None
    return tuple(best)


def _enumerate_regular_raw(n: int, d: int, require_connected: bool) -> List[AdjList]:
    """Enumerate all non-isomorphic d-regular simple graphs on n vertices with symmetry breaking."""
    if (n * d) % 2 != 0 or d < 0 or d >= n:
        return []
    if d == 0:
        adj: AdjList = [[] for _ in range(n)]
        return [adj] if (not require_connected or n <= 1) else []
    if d == 1:
        if n % 2 != 0:
            return []
        adj = [[i ^ 1] for i in range(n)]
        return [adj] if (not require_connected or n == 2) else []
    if d == 2:
        # 2-regular simple graphs are disjoint unions of cycles of lengths >= 3 summing to n
        def partitions(rem: int, min_part: int) -> List[List[int]]:
            if rem == 0:
                return [[]]
            res = []
            for p in range(min_part, rem + 1):
                if rem - p == 0 or rem - p >= 3:
                    for tail in partitions(rem - p, p):
                        res.append([p] + tail)
            return res

        parts_list = [[n]] if require_connected else partitions(n, 3)
        out2: List[AdjList] = []
        for parts in parts_list:
            adj2: AdjList = [[] for _ in range(n)]
            off = 0
            for sz in parts:
                for i in range(sz):
                    u = off + i
                    v = off + ((i + 1) % sz)
                    adj2[u].append(v)
                    adj2[v].append(u)
                off += sz
            out2.append([sorted(nbrs) for nbrs in adj2])
        return out2
    if d > (n - 1) // 2:
        # Complement of non-isomorphic (n - 1 - d)-regular graphs are already pairwise non-isomorphic!
        comp_graphs = _enumerate_regular_raw(n, n - 1 - d, require_connected=False)
        out: List[AdjList] = []
        for cg in comp_graphs:
            cset = [set(nbrs) for nbrs in cg]
            adj = [[v for v in range(n) if v != u and v not in cset[u]] for u in range(n)]
            if require_connected and not is_connected(adj):
                continue
            out.append(adj)
        return out

    # Backtrack vertex by vertex:
    # Fix N(0) = {1, ..., d}.
    # For vertex 1 (adjacent to 0), by symmetry within {2..d} and within {d+1..n-1},
    # its k neighbors in {2..d} can be fixed to {2, ..., 1+k} and its (d-1-k) neighbors
    # in {d+1..n-1} can be fixed to {d+1, ..., 2*d - 1 - k}!
    adj_mat = [[0] * n for _ in range(n)]
    deg = [0] * n
    for v in range(1, d + 1):
        adj_mat[0][v] = adj_mat[v][0] = 1
        deg[v] += 1
    deg[0] = d

    seen_keys: set[Tuple[int, ...]] = set()
    results: List[AdjList] = []

    def backtrack(u: int) -> None:
        if u == n:
            adj = [[v for v in range(n) if adj_mat[u_][v]] for u_ in range(n)]
            if require_connected and not is_connected(adj):
                return
            key = canonical_key(adj)
            if key not in seen_keys:
                seen_keys.add(key)
                results.append(adj)
            return
        need = d - deg[u]
        if need < 0:
            return
        if need == 0:
            backtrack(u + 1)
            return
        if u == 1:
            # Canonical choice of neighbors for vertex 1
            in_pool = list(range(2, d + 1))
            out_pool = list(range(d + 1, n))
            for k_in in range(max(0, need - len(out_pool)), min(need, len(in_pool)) + 1):
                k_out = need - k_in
                chosen = in_pool[:k_in] + out_pool[:k_out]
                for v in chosen:
                    adj_mat[1][v] = adj_mat[v][1] = 1
                    deg[v] += 1
                deg[1] = d
                backtrack(2)
                deg[1] -= need
                for v in chosen:
                    adj_mat[1][v] = adj_mat[v][1] = 0
                    deg[v] -= 1
            return
        cands = [v for v in range(u + 1, n) if deg[v] < d]
        if len(cands) < need:
            return
        rem_after = n - 1 - u
        for comb in itertools.combinations(cands, need):
            ok = True
            for v in comb:
                adj_mat[u][v] = adj_mat[v][u] = 1
                deg[v] += 1
            deg[u] = d
            for w in range(u + 1, n):
                if d - deg[w] > rem_after - 1:
                    ok = False
                    break
            if ok:
                backtrack(u + 1)
            deg[u] -= need
            for v in comb:
                adj_mat[u][v] = adj_mat[v][u] = 0
                deg[v] -= 1

    backtrack(1)
    return results


def enumerate_connected_regular_graphs(n: int, d: int) -> List[AdjList]:
    """Enumerate all non-isomorphic connected d-regular simple graphs on n vertices (3 <= n <= 8)."""
    if d < 2 or d >= n:
        return []
    return _enumerate_regular_raw(n, d, require_connected=True)


# ---------------------------------------------------------------------------
# Canonical distance-transitive expanders
# ---------------------------------------------------------------------------

def make_petersen() -> AdjList:
    """Petersen graph (n=10, d=3), matching Ports.lean petersenAdj."""
    adj: AdjList = [[] for _ in range(10)]
    for i in range(5):
        a, b = i, (i + 1) % 5
        adj[a].append(b)
        adj[b].append(a)
        c, e = 5 + i, 5 + ((i + 2) % 5)
        adj[c].append(e)
        adj[e].append(c)
        adj[i].append(i + 5)
        adj[i + 5].append(i)
    return [sorted(nbrs) for nbrs in adj]


def make_heawood() -> AdjList:
    """Heawood graph (n=14, d=3): LCF [5, -5]^7, bipartite girth-6 diameter-3."""
    n = 14
    adj = [set() for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        adj[i].add(j)
        adj[j].add(i)
        if i % 2 == 0:
            k = (i + 5) % n
            adj[i].add(k)
            adj[k].add(i)
    return [sorted(s) for s in adj]


def make_clebsch() -> AdjList:
    """Clebsch graph (n=16, d=5): folded 5-cube on F_2^4 (Hamming weight 1 or 4)."""
    n = 16
    adj: AdjList = [[] for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            w = (u ^ v).bit_count()
            if w == 1 or w == 4:
                adj[u].append(v)
                adj[v].append(u)
    return [sorted(nbrs) for nbrs in adj]


def make_hoffman_singleton() -> AdjList:
    """Hoffman-Singleton graph (n=50, d=7): Robertson construction (5 pentagons + 5 pentagrams)."""
    adj = [set() for _ in range(50)]

    def p_idx(i: int, j: int) -> int:
        return i * 5 + (j % 5)

    def q_idx(k: int, l: int) -> int:
        return 25 + k * 5 + (l % 5)

    for i in range(5):
        for j in range(5):
            u = p_idx(i, j)
            v = p_idx(i, j + 1)
            adj[u].add(v)
            adj[v].add(u)
    for k in range(5):
        for l in range(5):
            u = q_idx(k, l)
            v = q_idx(k, l + 2)
            adj[u].add(v)
            adj[v].add(u)
    for i in range(5):
        for j in range(5):
            u = p_idx(i, j)
            for k in range(5):
                v = q_idx(k, i * k + j)
                adj[u].add(v)
                adj[v].add(u)
    return [sorted(s) for s in adj]


# ---------------------------------------------------------------------------
# Exact rational simplex solver (Bland's rule) for cutting-plane LP
# ---------------------------------------------------------------------------

def pair_index_map(n: int) -> Tuple[List[Tuple[int, int]], Dict[Tuple[int, int], int]]:
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    idx = {p: i for i, p in enumerate(pairs)}
    return pairs, idx


def quad_row_coeffs(
    a: int, b: int, c: int, d: int, idx: Dict[Tuple[int, int], int]
) -> Dict[int, int]:
    """Coefficients of D(a,c) + D(b,d) - D(a,b) - D(b,c) - D(c,d) - D(d,a) <= 0."""
    coeffs: Dict[int, int] = {}

    def add(u: int, v: int, sign: int) -> None:
        if u == v:
            return
        p = (u, v) if u < v else (v, u)
        j = idx[p]
        val = coeffs.get(j, 0) + sign
        if val == 0:
            coeffs.pop(j, None)
        else:
            coeffs[j] = val

    add(a, c, +1)
    add(b, d, +1)
    add(a, b, -1)
    add(b, c, -1)
    add(c, d, -1)
    add(d, a, -1)
    return coeffs


def simplex_exact(
    c: List[Fraction],
    A: List[List[Fraction]],
    b: List[Fraction],
) -> Tuple[Fraction, List[Fraction], List[Fraction]]:
    """Solve max c^T x s.t. A x <= b, x >= 0 (with b >= 0) in exact Fractions via Bland's rule.

    Returns (opt_val, primal_x, dual_y) where dual_y >= 0 satisfies A^T y >= c and b^T y = opt_val.
    """
    m = len(A)
    k = len(c)
    # Build tableau of size (m + 1) x (k + m + 1)
    # Rows 0..m-1: [A | I | b], basis = [k, k+1, ..., k+m-1]
    # Row m:       [-c | 0 | 0]
    cols = k + m + 1
    T: List[List[Fraction]] = []
    for i in range(m):
        row = [Fraction(0)] * cols
        for j in range(k):
            row[j] = A[i][j]
        row[k + i] = Fraction(1)
        row[k + m] = b[i]
        T.append(row)
    obj = [Fraction(0)] * cols
    for j in range(k):
        obj[j] = -c[j]
    T.append(obj)
    basis = [k + i for i in range(m)]

    stall = 0
    prev_obj = T[m][k + m]
    while True:
        # Dantzig's rule (most negative reduced cost); fall back to Bland's rule on stall
        enter = -1
        if stall < 8:
            best_rc = Fraction(0)
            for j in range(k + m):
                rc = T[m][j]
                if rc < best_rc:
                    best_rc = rc
                    enter = j
        else:
            for j in range(k + m):
                if T[m][j] < 0:
                    enter = j
                    break
        if enter == -1:
            break
        # Minimum ratio test with Bland's tie-break (smallest basic variable index)
        leave = -1
        best_ratio: Optional[Fraction] = None
        for i in range(m):
            aij = T[i][enter]
            if aij > 0:
                ratio = T[i][k + m] / aij
                if (
                    best_ratio is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and basis[i] < basis[leave])
                ):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            raise RuntimeError("LP is unbounded")
        # Pivot on (leave, enter)
        piv = T[leave][enter]
        piv_row = T[leave]
        if piv != 1:
            inv_piv = Fraction(1, 1) / piv
            for j in range(cols):
                if piv_row[j]:
                    piv_row[j] *= inv_piv
        nz_cols = [j for j in range(cols) if piv_row[j]]
        for i in range(m + 1):
            if i == leave:
                continue
            factor = T[i][enter]
            if not factor:
                continue
            row_i = T[i]
            for j in nz_cols:
                row_i[j] -= factor * piv_row[j]
        basis[leave] = enter
        cur_obj = T[m][k + m]
        if cur_obj > prev_obj:
            prev_obj = cur_obj
            stall = 0
        else:
            stall += 1

    primal = [Fraction(0)] * k
    for i in range(m):
        if basis[i] < k:
            primal[basis[i]] = T[i][k + m]
    dual = [T[m][k + i] for i in range(m)]
    opt = T[m][k + m]
    return opt, primal, dual


def simplex_float(
    c: List[float],
    A: List[List[float]],
    b: List[float],
    max_pivots: int = 2000,
) -> Optional[Tuple[List[float], List[float], List[int]]]:
    """Fast floating-point simplex used ONLY to pre-identify active quad constraints and basis."""
    m = len(A)
    k = len(c)
    cols = k + m + 1
    T: List[List[float]] = []
    for i in range(m):
        row = [0.0] * cols
        for j in range(k):
            row[j] = A[i][j]
        row[k + i] = 1.0
        row[k + m] = b[i]
        T.append(row)
    obj = [0.0] * cols
    for j in range(k):
        obj[j] = -c[j]
    T.append(obj)
    basis = [k + i for i in range(m)]
    eps = 1e-11
    stall = 0
    prev_obj = 0.0
    for _ in range(max_pivots):
        enter = -1
        if stall < 8:
            best_rc = -eps
            for j in range(k + m):
                rc = T[m][j]
                if rc < best_rc:
                    best_rc = rc
                    enter = j
        else:
            for j in range(k + m):
                if T[m][j] < -eps:
                    enter = j
                    break
        if enter == -1:
            primal = [0.0] * k
            for i in range(m):
                if basis[i] < k:
                    primal[basis[i]] = T[i][k + m]
            dual = [T[m][k + i] for i in range(m)]
            return primal, dual, basis
        leave = -1
        best_ratio = float("inf")
        for i in range(m):
            aij = T[i][enter]
            if aij > eps:
                ratio = T[i][k + m] / aij
                if ratio < best_ratio - eps or (abs(ratio - best_ratio) <= eps and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return None
        piv = T[leave][enter]
        piv_row = T[leave]
        inv_piv = 1.0 / piv
        nz_cols = []
        for j in range(cols):
            val = piv_row[j]
            if val != 0.0:
                val *= inv_piv
                piv_row[j] = val
                nz_cols.append(j)
        for i in range(m + 1):
            if i == leave:
                continue
            factor = T[i][enter]
            if abs(factor) <= 1e-15:
                continue
            row_i = T[i]
            for j in nz_cols:
                row_i[j] -= factor * piv_row[j]
        basis[leave] = enter
        cur_obj = T[m][k + m]
        if cur_obj > prev_obj + 1e-12:
            prev_obj = cur_obj
            stall = 0
        else:
            stall += 1
    return None


def solve_linear_exact(M: List[List[Fraction]], rhs: List[Fraction]) -> Optional[List[Fraction]]:
    """Exact rational Gaussian elimination for an r x r nonsingular linear system M x = rhs."""
    r = len(rhs)
    aug = [M[i][:] + [rhs[i]] for i in range(r)]
    for col in range(r):
        piv_row = -1
        for i in range(col, r):
            if aug[i][col] != 0:
                piv_row = i
                break
        if piv_row == -1:
            return None
        if piv_row != col:
            aug[col], aug[piv_row] = aug[piv_row], aug[col]
        piv = aug[col][col]
        row_c = aug[col]
        if piv != 1:
            inv = Fraction(1) / piv
            for j in range(col, r + 1):
                if row_c[j]:
                    row_c[j] *= inv
        for i in range(r):
            if i == col:
                continue
            factor = aug[i][col]
            if not factor:
                continue
            row_i = aug[i]
            for j in range(col, r + 1):
                if row_c[j]:
                    row_i[j] -= factor * row_c[j]
    return [aug[i][r] for i in range(r)]


def try_exact_basis_certificate(
    c: List[Fraction],
    norm_row: List[Fraction],
    active_quads: List[Tuple[Tuple[int, int, int, int], Dict[int, int]]],
    all_quads: List[Tuple[Tuple[int, int, int, int], Dict[int, int]]],
    basis: List[int],
) -> Optional[Tuple[Fraction, List[Fraction], List[Tuple[Tuple[int, int, int, int], Fraction]]]]:
    """Recover exact Fraction primal & dual directly from a float optimal basis via r x r solve."""
    k = len(c)
    m = 1 + len(active_quads)
    basis_set = set(basis)
    basic_vars = sorted(j for j in basis if j < k)
    active_rows = sorted(i for i in range(m) if (k + i) not in basis_set)
    r = len(basic_vars)
    if r != len(active_rows) or r == 0 or 0 not in active_rows:
        return None

    def row_entry(i: int, j: int) -> Fraction:
        if i == 0:
            return norm_row[j]
        return Fraction(active_quads[i - 1][1].get(j, 0))

    # Solve exact primal: M * x_B = b_active
    M = [[row_entry(i, j) for j in basic_vars] for i in active_rows]
    b_act = [Fraction(1) if i == 0 else Fraction(0) for i in active_rows]
    x_B = solve_linear_exact(M, b_act)
    if x_B is None or any(v < 0 for v in x_B):
        return None

    # Solve exact dual: M^T * y_act = c_B
    MT = [[M[row][col] for row in range(r)] for col in range(r)]
    c_B = [c[j] for j in basic_vars]
    y_act = solve_linear_exact(MT, c_B)
    if y_act is None or any(v < 0 for v in y_act):
        return None

    # Reconstruct full primal vector and verify all constraints
    primal = [Fraction(0)] * k
    for idx_b, j in enumerate(basic_vars):
        primal[j] = x_B[idx_b]
    if sum(norm_row[j] * primal[j] for j in range(k)) != 1:
        return None
    for _, coeffs in all_quads:
        if sum(primal[j] * val for j, val in coeffs.items()) > 0:
            return None

    # Verify full dual feasibility A_act^T y_act >= c across all k variables
    for j in range(k):
        lhs = sum(y_act[idx_r] * row_entry(i, j) for idx_r, i in enumerate(active_rows))
        if lhs < c[j]:
            return None

    opt = sum(c[j] * primal[j] for j in range(k))
    gamma_dual = y_act[active_rows.index(0)]
    if opt != gamma_dual:
        return None

    dual_terms: List[Tuple[Tuple[int, int, int, int], Fraction]] = []
    for idx_r, i in enumerate(active_rows):
        if i > 0 and y_act[idx_r] > 0:
            dual_terms.append((active_quads[i - 1][0], y_act[idx_r]))
    return opt, primal, dual_terms


def solve_quad_lp_cutting_plane(
    adj: AdjList,
) -> Tuple[Fraction, List[List[Fraction]], List[Tuple[Tuple[int, int, int, int], Fraction]]]:
    """Exact-rational cutting-plane simplex solver for small regular graphs (n <= 8)."""
    n = len(adj)
    d = len(adj[0])
    pairs, idx = pair_index_map(n)
    num_vars = len(pairs)
    edge_set = {(u, v) for u in range(n) for v in adj[u] if u < v}

    # Objective: maximize (2 / n^2) sum_{u < v} D_{uv}
    c = [Fraction(2, n * n)] * num_vars

    # Constraint 0: edgeEnergyD(D) = (2 / (n*d)) sum_{e in E} D_e <= 1
    norm_row = [Fraction(2, n * d) if pairs[j] in edge_set else Fraction(0) for j in range(num_vars)]

    # Pre-build canonical non-trivial quad inequalities
    all_quads: List[Tuple[Tuple[int, int, int, int], Dict[int, int]]] = []
    seen_rows: set[Tuple[Tuple[int, int], ...]] = set()
    for a in range(n):
        for b in range(n):
            for c_v in range(a, n):
                for d_v in range(b, n):
                    coeffs = quad_row_coeffs(a, b, c_v, d_v, idx)
                    if not coeffs:
                        continue
                    if not any(v > 0 for v in coeffs.values()):
                        continue
                    sig = tuple(sorted(coeffs.items()))
                    if sig not in seen_rows:
                        seen_rows.add(sig)
                        all_quads.append(((a, b, c_v, d_v), coeffs))

    # Seed active set with BFS shortest-path chains so the initial relaxation is bounded
    active_quads: List[Tuple[Tuple[int, int, int, int], Dict[int, int]]] = []
    active_sigs: set[Tuple[Tuple[int, int], ...]] = set()

    def add_quad(q: Tuple[int, int, int, int], coeffs: Dict[int, int]) -> None:
        sig = tuple(sorted(coeffs.items()))
        if sig not in active_sigs:
            active_sigs.add(sig)
            active_quads.append((q, coeffs))

    for u in range(n):
        parent = [-1] * n
        parent[u] = u
        order = [u]
        q_bfs = deque([u])
        while q_bfs:
            x = q_bfs.popleft()
            for y in adj[x]:
                if parent[y] == -1:
                    parent[y] = x
                    order.append(y)
                    q_bfs.append(y)
        for v in order:
            p = parent[v]
            if v != u and p != u:
                coeffs = quad_row_coeffs(u, p, v, p, idx)
                if coeffs:
                    add_quad((u, p, v, p), coeffs)

    # Fast floating-point cutting-plane pre-pass to discover the exact optimal basis
    c_f = [float(x) for x in c]
    norm_f = [float(x) for x in norm_row]
    for _ in range(40):
        A_f = [norm_f]
        b_f = [1.0]
        for _, coeffs in active_quads:
            row_f = [0.0] * num_vars
            for j, val in coeffs.items():
                row_f[j] = float(val)
            A_f.append(row_f)
            b_f.append(0.0)
        res = simplex_float(c_f, A_f, b_f)
        if res is None:
            break
        primal_f, dual_f, basis_f = res
        viol_f = []
        for q_tuple, coeffs in all_quads:
            lhs = sum(primal_f[j] * val for j, val in coeffs.items())
            if lhs > 1e-7:
                viol_f.append((lhs, q_tuple, coeffs))
        if not viol_f:
            # Try exact Fraction basis recovery directly (instant exact primal + dual!)
            cert = try_exact_basis_certificate(c, norm_row, active_quads, all_quads, basis_f)
            if cert is not None:
                opt, primal, dual_terms = cert
                D = [[Fraction(0)] * n for _ in range(n)]
                for j, (u, v) in enumerate(pairs):
                    D[u][v] = primal[j]
                    D[v][u] = primal[j]
                return opt, D, dual_terms
            # Fallback: keep all tight/active constraints for exact simplex
            basis_set = set(basis_f)
            kept = [
                item for i, item in enumerate(active_quads)
                if (num_vars + 1 + i) not in basis_set or dual_f[1 + i] > 1e-9
            ]
            if kept:
                active_quads = kept
                active_sigs = {tuple(sorted(item[1].items())) for item in active_quads}
            break
        viol_f.sort(key=lambda item: item[0], reverse=True)
        for _, q_tuple, coeffs in viol_f[:10]:
            add_quad(q_tuple, coeffs)

    # Exact-rational cutting-plane fallback (produces exact Fraction primal + dual)
    while True:
        A_rows: List[List[Fraction]] = [norm_row]
        b_vec: List[Fraction] = [Fraction(1)]
        for _, coeffs in active_quads:
            row = [Fraction(0)] * num_vars
            for j, val in coeffs.items():
                row[j] = Fraction(val)
            A_rows.append(row)
            b_vec.append(Fraction(0))

        opt, primal, dual = simplex_exact(c, A_rows, b_vec)

        violated: List[Tuple[Fraction, Tuple[int, int, int, int], Dict[int, int]]] = []
        for q_tuple, coeffs in all_quads:
            lhs = sum(primal[j] * val for j, val in coeffs.items())
            if lhs > 0:
                violated.append((lhs, q_tuple, coeffs))
        if not violated:
            D = [[Fraction(0)] * n for _ in range(n)]
            for j, (u, v) in enumerate(pairs):
                D[u][v] = primal[j]
                D[v][u] = primal[j]
            dual_terms: List[Tuple[Tuple[int, int, int, int], Fraction]] = []
            for i, (q_tuple, _) in enumerate(active_quads):
                yi = dual[1 + i]
                if yi > 0:
                    dual_terms.append((q_tuple, yi))
            return opt, D, dual_terms

        violated.sort(key=lambda item: item[0], reverse=True)
        for _, q_tuple, coeffs in violated[:8]:
            add_quad(q_tuple, coeffs)


# ---------------------------------------------------------------------------
# Explicit exact primal+dual certificates for the 4 distance-transitive graphs
# ---------------------------------------------------------------------------

def solve_distance_transitive_girth5_diam2(
    adj: AdjList,
) -> Tuple[Fraction, List[List[Fraction]], List[Tuple[Tuple[int, int, int, int], Fraction]]]:
    """Exact primal (0, 1, 3) and 5-cycle dual certificate for girth-5 diameter-2 regular graphs
    (Petersen n=10, d=3 and Hoffman-Singleton n=50, d=7)."""
    n = len(adj)
    d = len(adj[0])
    adj_set = [set(nbrs) for nbrs in adj]
    # Primal table: 0 on diag, 1 on edges, 3 on non-edges
    D = [[Fraction(0)] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                D[u][v] = Fraction(1) if v in adj_set[u] else Fraction(3)
    gamma = Fraction(d * 1 + (n - 1 - d) * 3, n)

    # Enumerate all directed 5-cycles modulo reversal, wait: each unordered non-edge {u, v}
    # has a unique common neighbor w (girth 5, diameter 2 -> Moore graph: lambda=0, mu=1).
    # For each non-edge {u, v}, find w = common neighbor, and count 5-cycles (u, w, v, y, x):
    # actually enumerate all canonical undirected 5-cycles once!
    cycles5: List[Tuple[int, int, int, int, int]] = []
    seen_c5: set[Tuple[int, int, int, int, int]] = set()
    for a in range(n):
        for b in adj[a]:
            if b <= a:
                continue
            for c in adj[b]:
                if c <= a or c == a:
                    continue
                for e in adj[a]:
                    if e <= b or e == b or e == c:
                        continue
                    # Common neighbors of c and e
                    common = adj_set[c].intersection(adj_set[e])
                    for d_v in common:
                        if d_v > a and d_v != b:
                            cyc = (a, b, c, d_v, e)
                            if cyc not in seen_c5:
                                seen_c5.add(cyc)
                                cycles5.append(cyc)

    # On each 5-cycle (v0, v1, v2, v3, v4), sum the 5 rotations of quad (v0, v1, v2, v4):
    # Each rotation contributes +1 to (v0,v2), +1 to (v1,v4), -1 to (v2,v4), and -1 to 3 edges.
    # Summing all 5 rotations gives +1 on every non-edge of the 5-cycle and -3 on every edge!
    # Count how many 5-cycles cover each non-edge:
    pairs, idx = pair_index_map(n)
    nonedge_counts: Dict[Tuple[int, int], int] = {}
    for cyc in cycles5:
        for r in range(5):
            u = cyc[r]
            v = cyc[(r + 2) % 5]
            p = (u, v) if u < v else (v, u)
            nonedge_counts[p] = nonedge_counts.get(p, 0) + 1

    counts_set = set(nonedge_counts.values())
    assert len(counts_set) == 1, f"Expected uniform 5-cycle coverage of non-edges, got {counts_set}"
    cov = next(iter(counts_set))
    # Weight per quad (v_r, v_{r+1}, v_{r+2}, v_{r+4}) = (2 / n^2) / cov
    w = Fraction(2, n * n * cov)
    dual_terms: List[Tuple[Tuple[int, int, int, int], Fraction]] = []
    for cyc in cycles5:
        for r in range(5):
            q = (cyc[r], cyc[(r + 1) % 5], cyc[(r + 2) % 5], cyc[(r + 4) % 5])
            dual_terms.append((q, w))
    return gamma, D, dual_terms


def solve_clebsch(
    adj: AdjList,
) -> Tuple[Fraction, List[List[Fraction]], List[Tuple[Tuple[int, int, int, int], Fraction]]]:
    """Exact primal (0, 1, 2) and 4-cycle dual certificate for the Clebsch graph (n=16, d=5)."""
    n = len(adj)
    d = len(adj[0])
    adj_set = [set(nbrs) for nbrs in adj]
    D = [[Fraction(0)] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                D[u][v] = Fraction(1) if v in adj_set[u] else Fraction(2)
    gamma = Fraction(d * 1 + (n - 1 - d) * 2, n)

    # Enumerate all 4-cycles (a, b, c, d) with a < c, a < b < d
    cycles4: List[Tuple[int, int, int, int]] = []
    for a in range(n):
        for c in range(a + 1, n):
            if c in adj_set[a]:
                continue
            common = sorted(adj_set[a].intersection(adj_set[c]))
            for i in range(len(common)):
                for j in range(i + 1, len(common)):
                    b, d_v = common[i], common[j]
                    # Check b, d_v not adjacent (triangle-free guarantees this)
                    if d_v not in adj_set[b] and a < b and a < d_v:
                        cycles4.append((a, b, c, d_v))
    # On each 4-cycle (a, b, c, d), quad (a, b, c, d) gives +1 on both diagonals (a,c),(b,d)
    # and -1 on all 4 edges.
    diag_counts: Dict[Tuple[int, int], int] = {}
    for a, b, c, d_v in cycles4:
        for u, v in ((a, c), (b, d_v)):
            p = (u, v) if u < v else (v, u)
            diag_counts[p] = diag_counts.get(p, 0) + 1
    counts_set = set(diag_counts.values())
    assert len(counts_set) == 1, f"Expected uniform 4-cycle diagonal coverage, got {counts_set}"
    cov = next(iter(counts_set))
    w = Fraction(2, n * n * cov)
    dual_terms = [(cyc, w) for cyc in cycles4]
    return gamma, D, dual_terms


def solve_heawood(
    adj: AdjList,
) -> Tuple[Fraction, List[List[Fraction]], List[Tuple[Tuple[int, int, int, int], Fraction]]]:
    """Exact primal (0, 1, 4, 5) and 6-cycle dual certificate for the Heawood graph (n=14, d=3)."""
    n = len(adj)
    dists = all_pairs_dist(adj)
    val_map = {0: Fraction(0), 1: Fraction(1), 2: Fraction(4), 3: Fraction(5)}
    D = [[val_map[dists[u][v]] for v in range(n)] for u in range(n)]
    gamma = Fraction(3 * 1 + 6 * 4 + 4 * 5, 14)  # 47/14

    # Enumerate all undirected 6-cycles once
    adj_set = [set(nbrs) for nbrs in adj]
    cycles6: List[Tuple[int, int, int, int, int, int]] = []
    seen_c6: set[Tuple[int, int, int, int, int, int]] = set()
    for v0 in range(n):
        for v1 in adj[v0]:
            if v1 <= v0:
                continue
            for v2 in adj[v1]:
                if v2 <= v0 or v2 == v0:
                    continue
                for v3 in adj[v2]:
                    if v3 <= v0 or v3 == v1:
                        continue
                    for v4 in adj[v3]:
                        if v4 <= v0 or v4 in (v1, v2):
                            continue
                        for v5 in adj[v4]:
                            if v5 <= v1 or v5 in (v0, v2, v3):
                                continue
                            if v0 in adj_set[v5]:
                                cyc = (v0, v1, v2, v3, v4, v5)
                                if cyc not in seen_c6:
                                    seen_c6.add(cyc)
                                    cycles6.append(cyc)

    # On each 6-cycle (v0, v1, v2, v3, v4, v5):
    # Family A (opposite chords, 3 rotations r=0,1,2): quad (v_r, v_{r+1}, v_{r+3}, v_{r+4})
    #   has diags at dist 3 (+2 on dist-3), sides: 2 edges (-2 on dist-1) and 2 dist-2 (-2 on dist-2).
    # Family B (4-path quads, 6 rotations r=0..5): quad (v_r, v_{r+1}, v_{r+2}, v_{r+3})
    #   has diags at dist 2 (+2 on dist-2), sides: 3 edges (-3 on dist-1) and 1 dist-3 (-1 on dist-3).
    # Summing all 3 of A per cycle gives per cycle: +6*dist3 - 6*dist2 - 6*dist1.
    # Summing all 6 of B per cycle gives per cycle: +12*dist2 - 6*dist3 - 18*dist1.
    # Let per-cycle weights be alpha (for each quad in A) and beta (for each quad in B):
    # Total dist-2 coefficient = C * (12*beta - 6*alpha) must equal (2/n^2) * (#dist-2 pairs = 42)
    # Total dist-3 coefficient = C * (6*alpha - 6*beta)  must equal (2/n^2) * (#dist-3 pairs = 28)
    # Solve: 6*beta = (2/n^2)*(42 + 28)/C = 140 / (196 * C) -> beta = 70 / (588 * C) = 5 / (42 * C)
    #        6*alpha = 6*beta + (2/n^2)*28/C = (140 + 56)/(196 * C) = 1/C -> alpha = 1 / (6 * C).
    # Let's verify dist-1 coeff: C * (-6*alpha - 18*beta) = -1 - 15/7 = -22/7? Wait:
    # Check total edge sum: gamma * 2/(n*d) * (#edges = 21) = (47/14) * (2/42) * 21 = 47/14.
    # And (2/n^2)*(#edges = 21) = 42/196 = 3/14.
    # So needed edge dual sum = 47/14 - 3/14 = 44/14 = 22/7! EXACT MATCH!
    C = len(cycles6)
    alpha = Fraction(1, 6 * C)
    beta = Fraction(5, 42 * C)
    dual_terms: List[Tuple[Tuple[int, int, int, int], Fraction]] = []
    for cyc in cycles6:
        for r in range(3):
            qA = (cyc[r], cyc[(r + 1) % 6], cyc[(r + 3) % 6], cyc[(r + 4) % 6])
            dual_terms.append((qA, alpha))
        for r in range(6):
            qB = (cyc[r], cyc[(r + 1) % 6], cyc[(r + 2) % 6], cyc[(r + 3) % 6])
            dual_terms.append((qB, beta))
    return gamma, D, dual_terms


# ---------------------------------------------------------------------------
# Independent exact-rational primal + dual certificate verifier
# ---------------------------------------------------------------------------

def verify_hoffman_singleton_transitivity_and_quads(
    adj: AdjList, D_int: List[List[int]], scale: int
) -> None:
    """Verify Hoffman-Singleton primal D in InQuadCone over ALL 50^4 quadruples via:
    1. Checking symmetry, diagonal = 0, nonnegativity, and D(u,v) in {0, 1, 3} with
       D(u,v) = 1 iff u ~ v.
    2. Checking girth >= 5 (no 3-cycles and no 4-cycles) directly over all pairs,
       which mathematically proves D(a,c)+D(b,d) <= D(a,b)+D(b,c)+D(c,d)+D(d,a) for ALL 50^4
       quadruples (also double-checked by brute force on all 50^3 quadruples with a=0 and a=25).
    """
    n = len(adj)
    adj_set = [set(nbrs) for nbrs in adj]
    for u in range(n):
        assert D_int[u][u] == 0
        for v in range(n):
            assert D_int[u][v] == D_int[v][u]
            if u != v:
                expected = scale if v in adj_set[u] else 3 * scale
                assert D_int[u][v] == expected
    # Check no triangles and no 4-cycles (every distinct pair has at most 1 common neighbor)
    for u in range(n):
        for v in range(u + 1, n):
            common = adj_set[u].intersection(adj_set[v])
            if v in adj_set[u]:
                assert len(common) == 0, f"Triangle found on edge ({u}, {v})"
            else:
                assert len(common) <= 1, f"4-cycle found with diagonal ({u}, {v})"
    # Also directly check all 50^3 quadruples with a=0 and a=25 (both orbits of Robertson blocks)
    for a in (0, 25):
        Da = D_int[a]
        for b in range(n):
            Dab = Da[b]
            Db = D_int[b]
            for c in range(n):
                Dac = Da[c]
                Dbc = Db[c]
                Dc = D_int[c]
                for d_v in range(n):
                    if Dac + Db[d_v] > Dab + Dbc + Dc[d_v] + Da[d_v]:
                        raise AssertionError(f"Quad violation at {(a, b, c, d_v)}")


def verify_certificate(
    name: str,
    adj: AdjList,
    gamma: Fraction,
    D: List[List[Fraction]],
    dual_terms: Sequence[Tuple[Tuple[int, int, int, int], Fraction]],
) -> None:
    """Independently verify exact rational primal feasibility + dual optimality on the full graph."""
    n = len(adj)
    d = len(adj[0])
    assert all(len(nbrs) == d for nbrs in adj), f"{name}: not d-regular"
    adj_set = [set(nbrs) for nbrs in adj]
    for u in range(n):
        for v in adj[u]:
            assert u in adj_set[v] and u != v, f"{name}: not simple/symmetric"

    # 1. Primal diagonal, symmetry, nonnegativity, and exact common-denominator integer lift
    scale = 1
    for u in range(n):
        assert D[u][u] == 0, f"{name}: D[{u}][{u}] != 0"
        for v in range(n):
            assert D[u][v] == D[v][u], f"{name}: not symmetric"
            assert D[u][v] >= 0, f"{name}: negative entry"
            scale = math.lcm(scale, D[u][v].denominator)
    D_int = [[int(D[u][v] * scale) for v in range(n)] for u in range(n)]

    # 2. Primal edgeEnergyD == 1 and pairVarianceD == gamma
    edge_sum = sum(D_int[u][v] for u in range(n) for v in adj[u])
    edge_energy = Fraction(edge_sum, scale * n * d)
    assert edge_energy == 1, f"{name}: edgeEnergyD = {edge_energy} != 1"

    pair_sum = sum(D_int[u][v] for u in range(n) for v in range(n))
    pair_var = Fraction(pair_sum, scale * n * n)
    assert pair_var == gamma, f"{name}: pairVarianceD = {pair_var} != {gamma}"

    # 3. Primal InQuadCone check across all n^4 quadruples (exact integer arithmetic)
    if n <= 16:
        for a in range(n):
            Da = D_int[a]
            for b in range(n):
                Dab = Da[b]
                Db = D_int[b]
                for c in range(n):
                    Dac = Da[c]
                    Dbc = Db[c]
                    Dc = D_int[c]
                    for d_v in range(n):
                        if Dac + Db[d_v] > Dab + Dbc + Dc[d_v] + Da[d_v]:
                            raise AssertionError(f"{name}: quad violation at {(a, b, c, d_v)}")
    else:
        verify_hoffman_singleton_transitivity_and_quads(adj, D_int, scale)

    # 4. Dual optimality check on EVERY unordered pair (u < v) in exact scaled integers:
    #    gamma * (2/(n*d) if edge else 0) + sum_i y_i A_{q_i, e} >= 2 / n^2
    pairs, idx = pair_index_map(n)
    edge_coeff = gamma * Fraction(2, n * d)
    target_frac = Fraction(2, n * n)
    dscale = math.lcm(edge_coeff.denominator, target_frac.denominator)
    for _, y in dual_terms:
        assert y > 0, f"{name}: non-positive dual multiplier {y}"
        dscale = math.lcm(dscale, y.denominator)

    edge_val = int(edge_coeff * dscale)
    target_val = int(target_frac * dscale)
    lhs = [edge_val if v in adj_set[u] else 0 for (u, v) in pairs]

    for (a, b, c, d_v), y in dual_terms:
        assert 0 <= a < n and 0 <= b < n and 0 <= c < n and 0 <= d_v < n
        y_int = int(y * dscale)
        coeffs = quad_row_coeffs(a, b, c, d_v, idx)
        for j, coef in coeffs.items():
            lhs[j] += y_int * coef

    for j, val in enumerate(lhs):
        assert val >= target_val, (
            f"{name}: dual inequality failed on pair {pairs[j]}: "
            f"{Fraction(val, dscale)} < {target_frac}"
        )


# ---------------------------------------------------------------------------
# Named graph identification for the 31 small regular graphs
# ---------------------------------------------------------------------------

def identify_small_graph(adj: AdjList, idx_in_nd: int) -> str:
    n = len(adj)
    d = len(adj[0])
    if d == n - 1:
        return f"K_{n}"
    if d == 2:
        return f"C_{n}"
    if n == 6 and d == 3:
        # K_{3,3} is triangle-free; triangular prism has triangles
        adj_set = [set(nbrs) for nbrs in adj]
        has_tri = any(
            w in adj_set[u]
            for u in range(n)
            for v in adj[u]
            for w in adj[v]
        )
        return "Prism_6" if has_tri else "K_{3,3}"
    if n == 6 and d == 4:
        return "K_{2,2,2}"
    if n == 8 and d == 3:
        # Q_3 is bipartite and girth 4 (no triangles, bipartite)
        dists = all_pairs_dist(adj)
        if all(sorted(row) == [0, 1, 1, 1, 2, 2, 2, 3] for row in dists):
            return "Q_3"
    if n == 8 and d == 4:
        dists = all_pairs_dist(adj)
        if all(sorted(row) == [0, 1, 1, 1, 1, 2, 2, 2] for row in dists):
            # Check bipartiteness (K_{4,4})
            color = [-1] * n
            color[0] = 0
            q = deque([0])
            bip = True
            while q and bip:
                u = q.popleft()
                for v in adj[u]:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        q.append(v)
                    elif color[v] == color[u]:
                        bip = False
            if bip:
                return "K_{4,4}"
    return f"R({n},{d})#{idx_in_nd}"


def run_all() -> List[Dict[str, object]]:
    records: List[Dict[str, object]] = []
    small_count = 0
    for n in range(3, 9):
        for d in range(2, n):
            graphs = enumerate_connected_regular_graphs(n, d)
            for idx_in_nd, adj in enumerate(graphs, start=1):
                small_count += 1
                name = identify_small_graph(adj, idx_in_nd)
                dbar = avg_graph_dist(adj)
                gcut = exact_gamma_cut(adj)
                lam2 = jacobi_second_eigenvalue(adj)
                gl2 = 1.0 / (1.0 - lam2)
                gquad, D, dual_terms = solve_quad_lp_cutting_plane(adj)
                verify_certificate(name, adj, gquad, D, dual_terms)
                records.append({
                    "name": name,
                    "family": "small_regular",
                    "n": n,
                    "d": d,
                    "d_bar": str(dbar),
                    "gamma_cut": str(gcut),
                    "gamma_l2_approx": round(gl2, 6),
                    "gamma_quad": str(gquad),
                    "log_ratio": round(math.log(n) / math.log(2 * d + 1), 6),
                    "dual_terms_count": len(dual_terms),
                    "certified": True,
                })
    assert small_count == 31, f"Expected 31 connected regular graphs for 3 <= n <= 8, got {small_count}"

    expanders = [
        ("Petersen", make_petersen(), solve_distance_transitive_girth5_diam2, True),
        ("Heawood", make_heawood(), solve_heawood, False),
        ("Clebsch", make_clebsch(), solve_clebsch, False),
        ("Hoffman-Singleton", make_hoffman_singleton(), solve_distance_transitive_girth5_diam2, False),
    ]
    for name, adj, solver, compute_cut in expanders:
        n = len(adj)
        d = len(adj[0])
        dbar = avg_graph_dist(adj)
        gcut_str = str(exact_gamma_cut(adj)) if compute_cut else None
        lam2 = jacobi_second_eigenvalue(adj)
        gl2 = 1.0 / (1.0 - lam2)
        gquad, D, dual_terms = solver(adj)
        verify_certificate(name, adj, gquad, D, dual_terms)
        records.append({
            "name": name,
            "family": "distance_transitive_expander",
            "n": n,
            "d": d,
            "d_bar": str(dbar),
            "gamma_cut": gcut_str,
            "gamma_l2_approx": round(gl2, 6),
            "gamma_quad": str(gquad),
            "log_ratio": round(math.log(n) / math.log(2 * d + 1), 6),
            "dual_terms_count": len(dual_terms),
            "certified": True,
        })
    return records


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-json", type=Path, default=None, help="Write certified results JSON")
    parser.add_argument("--verify-json", type=Path, default=None, help="Recompute and verify against JSON")
    args = parser.parse_args(argv)

    records = run_all()
    if args.write_json is not None:
        payload = {
            "small_regular_count": sum(1 for r in records if r["family"] == "small_regular"),
            "expander_count": sum(1 for r in records if r["family"] == "distance_transitive_expander"),
            "total_certified": len(records),
            "graphs": records,
        }
        args.write_json.write_text(json.dumps(payload, indent=2) + "\n")
        print(f"Wrote {len(records)} certified graphs to {args.write_json}")

    if args.verify_json is not None:
        expected = json.loads(args.verify_json.read_text())
        if expected["graphs"] != records:
            print("MISMATCH between recomputed certificates and saved JSON!", file=sys.stderr)
            return 1
        print(f"Verified all {len(records)} certified graphs match {args.verify_json}")

    # Print summary table
    print(f"Certified {len(records)} graphs (31 connected regular 3<=n<=8 + 4 expanders):")
    print(f"{'Name':<20} {'n':>3} {'d':>2} {'d_bar':>8} {'g_cut':>8} {'g_l2':>8} {'g_quad':>8} {'log_rat':>7} {'#dual':>6}")
    for r in records:
        gc = r["gamma_cut"] if r["gamma_cut"] is not None else "-"
        print(
            f"{r['name']:<20} {r['n']:>3} {r['d']:>2} {r['d_bar']:>8} {gc:>8} "
            f"{r['gamma_l2_approx']:>8.4f} {r['gamma_quad']:>8} {r['log_ratio']:>7.3f} {r['dual_terms_count']:>6}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
