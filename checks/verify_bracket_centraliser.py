"""Check centraliser witnesses and known product bounds over Q, N = 1..8."""
import sys

sys.dont_write_bytecode = True
from verify_bracket_side import check
from verify_one_evaluation_rank import comm, flat, rank, spin, unit


def witness(n, m):
    """Return bases for U,V. For m >= 2 the first two generators suffice."""
    if m == 1:
        return [unit(n, 0, 1)], [unit(n, 1, 0)]
    diagonal, shift, _ = spin(n)
    extra = [unit(n, i, j) for i in range(n) for j in range(n)
             if i != j and (i, j) != (0, 1)]
    basis = [diagonal, shift] + extra[:m*m-2]
    return basis, basis


def test_pair(u, v, dim):
    # Full row rank certifies independence and a zero restricted kernel.
    rows = [sum((flat(comm(x, y)) for y in v[:2]), []) for x in u]
    assert len(rows) == rank(rows) == dim


def check_size(n):
    for m in range(1, n):
        u, v = witness(n, m)
        test_pair(u, v, m*m)
        test_pair(v, u, m*m)
    # At side n both images fill Mat_n and contain the identity.
    lower = (n+1)//2 if n >= 2 else 0
    if lower == 1:
        u, v = witness(n, 1)
        assert comm(u[0], v[0])[0][0] == 1
    elif lower > 1:
        size, pairs = check(lower)
        assert size <= n and pairs == lower**4
    upper = max(m for m in range(n+1) if m*m <= n*n-n
                and 2*m*m - m*(m//2) <= n*n-1)
    assert lower <= upper <= n-1
    return lower, upper


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so assertions are checked.")
    print("N  centraliser_max  constructed_through  open  excluded_from")
    for n in range(1, 9):
        lo, hi = check_size(n)
        unresolved = ",".join(str(m) for m in range(lo+1, hi+1)) or "-"
        print(f"{n}  {n-1:15}  {lo:19}  {unresolved:4}  {hi+1}")
