"""Enumerate traffic records that collapse to the same two pooled counts."""
from itertools import product


def main():
    records = 0
    by_totals = {}
    for a, b, c, d in product(range(11), repeat=4):
        u, v = a+c, b+d
        within = min(a, b) + min(c, d)
        between = min(max(a-b, 0) + max(c-d, 0), max(b-a, 0) + max(d-c, 0))
        assert min(u, v) == within + between
        by_totals.setdefault((u, v), set()).add(within)
        records += 1
    assert by_totals[10, 10] == set(range(11))
    for u, v in by_totals:
        for low, high in [(0, 1), (1, 1), (1, 2), (2, 5)]:
            loads = range(low, high+1)
            net = [a*u - b*v for a, b in product(loads, repeat=2)]
            assert (min(net), max(net)) == (low*u-high*v, high*u-low*v)
            assert all(x > 0 for x in net) == (high*v < low*u)
    print(records, 'two-bin records;', len(by_totals), 'pairs of pooled counts')


if __name__ == '__main__':
    main()
