"""Cross-check paired-founder formulas against direct pooling of ordered pairs."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement


def pooled(a, b, c, d, x):
    aa, ab, bb = (1 - x) ** 2, 2 * x * (1 - x), x**2
    output_a = 2 * a * aa + b * ab
    output_b = c * ab + 2 * d * bb
    return output_b / (output_a + output_b), (output_a + output_b) / 2


def patch_checks():
    for i, j in combinations_with_replacement(range(17), 2):
        x, y = F(i, 16), F(j, 16)
        m = (x + y) / 2
        variance = ((x - m)**2 + (y - m)**2) / 2
        total = 8 - 2 * (x + y)
        share = sum(t * (4 - 2*t) + t * (1 - t) for t in (x, y)) / total
        assert (share - m) * total == 2 * (m * (1 - m) - 3 * variance)
        if (i, j) == (4, 12):
            assert share == F(25, 48)
        if (i, j) == (2, 14):
            assert share == F(85, 192)


def group_checks():
    """Enumerate ordered draws by origin and lineage independently of the moments."""
    count = 0
    for weights, shares in [
        ([F(1, 2)] * 2, [F(1, 6), F(5, 6)]),
        ([F(1, 3), F(2, 3)], [F(1, 3)] * 2),
        ([F(1, 6), F(1, 3), F(1, 2)], [F(0), F(2, 3), F(1)]),
        ([F(1)], [F(0)]),
        ([F(1)], [F(1)]),
    ]:
        m = sum(w*x for w, x in zip(weights, shares))
        g = sum(w*(x-m)**2 for w, x in zip(weights, shares))
        for j in range(13):
            p = F(j, 12)
            masses = [F(0)] * 3
            for i, u in enumerate(shares):
                for h, v in enumerate(shares):
                    pair = weights[i] * ((1-p)*weights[h] + p*(i == h))
                    for first, second in product((0, 1), repeat=2):
                        masses[first+second] += pair * (u if first else 1-u) * (v if second else 1-v)
            assert min(masses) >= 0 and sum(masses) == 1
            assert masses[2] == m*m + p*g
            total = sum(w*(2-F(i, 2)) for i, w in enumerate(masses))
            focal = F(5, 4)*masses[1] + masses[2]
            assert total == 2-m
            assert 2*(focal-m*total) == m*(1-m)-3*p*g
            if g == F(1, 9) and m == F(1, 2):
                assert focal / total == m + (3-4*p)/36
            count += 1
    print(f"{count} group and preference combinations checked by ordered draws")


def main():
    group_checks()
    patch_checks()
    cases = 0
    for a, b, c, d in product(range(1, 7), repeat=4):
        if c <= a or b <= d:
            continue
        z = F(c - a, b - d)
        last = None
        for i in range(17):
            x = F(i, 16)
            y, total = pooled(a, b, c, d, x)
            if last is not None and 2 * d < b + c <= 2 * a:
                assert total < last
            last = total
            if i in (0, 16):
                assert x == y
                continue
            r, s = x / (1 - x), y / (1 - y)
            assert s - z == (r - z) * (a + d * r) / (a + b * r)
            assert (r < s < z) or (z < s < r) or r == s == z
            cases += 1
    assert pooled(4, 2, 5, 1, F(1, 4)) == (F(8, 29), F(29, 8))
    print(f"{cases} mixed starts checked with exact fractions")


if __name__ == "__main__":
    main()
