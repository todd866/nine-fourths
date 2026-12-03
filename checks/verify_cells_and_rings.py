"""Two side checks, exact.

(A) A volume-preserving map still puts histories from different cells into one cell.
    Shear (a,b) -> (a+b, b) on the lattice (Z/M)^2 (a bijection), cells = a 2x2 grid.
    Count pairs in different cells that land in the same cell, and check that the
    cell-to-cell transition counts are doubly stochastic (each cell receives what it sends).

(B) Rank of ring ("cycle") tensors with k parties and k wires of size n: party v holds wires
    (v-1, v).  Flattening across a set S of parties has rank n^(edges cut).  For even k the cut
    {odd parties} | {even parties} cuts all k wires, so rank >= n^k; the n^k index assignments
    give rank <= n^k.  For k = 3 the best flattening gives only n^2.
"""
from fractions import Fraction as Fr
from itertools import product


def shear_check(M=12):
    cell = lambda a, b: (2 * a // M, 2 * b // M)
    pts = [(a, b) for a in range(M) for b in range(M)]
    phi = lambda a, b: ((a + b) % M, b)
    assert len({phi(*p) for p in pts}) == len(pts)  # bijection: preserves counting measure
    before = {p: cell(*p) for p in pts}
    after = {p: cell(*phi(*p)) for p in pts}
    merged = sum(
        1
        for i, x in enumerate(pts)
        for y in pts[i + 1 :]
        if before[x] != before[y] and after[x] == after[y]
    )
    split = sum(
        1
        for i, x in enumerate(pts)
        for y in pts[i + 1 :]
        if before[x] == before[y] and after[x] != after[y]
    )
    cells = sorted(set(before.values()))
    T = {(c, d): 0 for c in cells for d in cells}
    for p in pts:
        T[(before[p], after[p])] += 1
    rows = {c: sum(T[(c, d)] for d in cells) for c in cells}
    cols = {d: sum(T[(c, d)] for c in cells) for d in cells}
    assert len(set(rows.values())) == 1 and rows == cols
    return merged, split, T


def rank(mat):
    m = [[Fr(x) for x in row] for row in mat]
    r = 0
    cols = len(m[0]) if m else 0
    for c in range(cols):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = 1 / m[r][c]
        m[r] = [x * inv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
    return r


def cycle_flattening_rank(k, n, S):
    """Rank of the flattening of the k-ring tensor across parties S | complement."""
    S = sorted(S)
    Sc = [v for v in range(k) if v not in S]
    rows, cols, entries = {}, {}, set()
    for w in product(range(n), repeat=k):  # w[v] = index on wire v, joining parties v and v+1
        local = [(w[(v - 1) % k], w[v]) for v in range(k)]
        ri = rows.setdefault(tuple(local[v] for v in S), len(rows))
        ci = cols.setdefault(tuple(local[v] for v in Sc), len(cols))
        entries.add((ri, ci))
    mat = [[0] * len(cols) for _ in range(len(rows))]
    for ri, ci in entries:
        mat[ri][ci] = 1
    return rank(mat)


def main():
    merged, split, T = shear_check()
    print(f"shear on a 12x12 lattice, 2x2 cells: {merged} pairs from different cells land in one cell;")
    print(f"  {split} pairs from one cell land in different cells; transition counts doubly stochastic")
    assert merged > 0
    for k, n in ((2, 2), (2, 3), (4, 2), (4, 3)):
        S = [v for v in range(k) if v % 2 == 0]
        r = cycle_flattening_rank(k, n, S)
        assert r == n**k, (k, n, r)
        print(f"ring of {k} parties, wires of size {n}: alternate-party flattening has rank {r} = n^{k} (so rank = n^{k})")
    for n in (2, 3):
        best = max(cycle_flattening_rank(3, n, S) for S in ([0], [1], [2]))
        assert best == n * n
        print(f"ring of 3 parties (matrix product), n={n}: best flattening rank {best} = n^2 < n^3 assignments")
    print("SIDE CHECKS PASSED")


if __name__ == "__main__":
    main()
