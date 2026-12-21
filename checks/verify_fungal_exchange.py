"""Exact exchange checks with nonnegative transition matrices."""
from fractions import Fraction
from itertools import product


def trace(a, b, q, x, y):
    readings = []
    for n in range(6):
        readings.append(x+y)
        if a == b:
            assert x+y == a**n * readings[0]
            if n == 0:
                initial = x-y
            assert x-y == (a-2*q)**n * initial
        x, y = (a-q)*x + q*y, q*x + (b-q)*y
        assert min(x, y) >= 0
    return readings


def main():
    grid = [Fraction(i, 4) for i in range(5)]
    count = 0
    for a, b, x, y in product(grid, repeat=4):
        baseline = trace(a, b, 0, x, y)
        for q in grid:
            if q > min(a, b):
                continue
            s = trace(a, b, q, x, y)
            assert s[:2] == baseline[:2]
            assert s[2]-baseline[2] == (b-a)*q*(x-y)
            if a != b:
                assert (s[1]-b*s[0])/(a-b) == x
            for i in range(4):
                assert s[i+2] == (a+b-2*q)*s[i+1] - (a*b-q*(a+b))*s[i]
            count += 1
    print(f"Verified {count} nuclear exchange traces of six readings each.")


if __name__ == "__main__":
    main()
