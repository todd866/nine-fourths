#!/usr/bin/env python3
"""Check centered torus shell counts, shear arithmetic, and real-form field transfer.

Run with Python 3.10+. Shells and divisor recursions use exact arithmetic. The
N=11 experiment projects a dense skew-Hermitian matrix commutator onto the Weyl
basis D^a S^b, where D_ii = exp(2πi i/N) and S e_j = e_(j+1) cyclically.
"""

from cmath import exp
from collections import Counter
from fractions import Fraction
from math import isqrt, tau


def divisors(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d * d != n:
                yield n // d


def check_shells(k):
    multiplicity = Counter(a*a + b*b for a in range(-k, k+1) for b in range(-k, k+1))
    chi4 = (0, 1, 0, -1)
    for n in range(1, k*k + 1):
        jacobi = 4 * sum(chi4[d % 4] for d in divisors(n))
        assert multiplicity[n] == jacobi, (k, n, multiplicity[n], jacobi)


def reference_exp_mangoldt(n):
    """The reference is p for a positive power of p, and 1 otherwise."""
    if n == 1:
        return 1
    p = next((d for d in range(2, isqrt(n)+1) if n % d == 0), n)
    while n % p == 0:
        n //= p
    return p if n == 1 else 1


def check_shear(k):
    squared_frequencies = [a*a for a in range(-k, k+1) if a]
    counts = Counter(isqrt(lam) for lam in squared_frequencies)
    assert all(count % 2 == 0 for count in counts.values())
    a = {n: count // 2 for n, count in counts.items()}
    assert a[1] == 1
    exp_b = {}
    for n in range(1, k+2):
        # Exponentiate (a * b)(n) = a(n) log n in exact rationals.
        value = Fraction(n) ** a.get(n, 0)
        for d in divisors(n):
            if d < n:
                value /= exp_b[d] ** a.get(n//d, 0)
        exp_b[n] = value
        if n <= k:
            expected = reference_exp_mangoldt(n)
            assert value == expected, (k, n, value, expected)
    if k == 5:
        assert exp_b[6] == Fraction(1, 6)  # Finite-window control: b(6) = -log(6).


def matmul(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def rk4_evolve(field, w, time, steps):
    """Evaluate the matrix-valued Euler ODE from the given initial state."""
    indices = range(len(w))
    h = time / steps

    def stage(dw, dt):
        return [[w[i][j] + dt*dw[i][j] for j in indices] for i in indices]

    for _ in range(steps):
        g1 = field(w)
        g2 = field(stage(g1, h/2))
        g3 = field(stage(g2, h/2))
        g4 = field(stage(g3, h))
        w = [[w[i][j] + h/6*(g1[i][j] + 2*g2[i][j] + 2*g3[i][j] + g4[i][j])
              for j in indices] for i in indices]
    return w


def check_transfer():
    n = 11
    k = n // 2
    tolerance = 1e-11
    indices = range(n)
    frequencies = range(-k, k+1)
    zeta = exp(tau * 1j / n)

    def weyl(a, b, i, j):
        return zeta ** ((a*i) % n) if (i-j) % n == b % n else 0j

    def project(w, a, b):
        # Tr((D^a S^b)* W)/N; one nonzero entry per Weyl-matrix row.
        return sum(weyl(a, b, i, (i-b) % n).conjugate() * w[i][(i-b) % n]
                   for i in indices) / n

    def stream_function(w):
        stream = [[0j for _ in indices] for _ in indices]
        for a in frequencies:
            for b in frequencies:
                eigenvalue = a*a + b*b
                if eigenvalue:
                    amplitude = project(w, a, b) / eigenvalue
                    for i in indices:
                        j = (i-b) % n
                        stream[i][j] += amplitude * weyl(a, b, i, j)
        return stream

    def check_real_form(w):
        assert abs(sum(w[i][i] for i in indices)) < tolerance
        assert max(abs(w[i][j] + w[j][i].conjugate())
                   for i in indices for j in indices) < tolerance

    def field(w):
        stream = stream_function(w)
        left, right = matmul(stream, w), matmul(w, stream)
        q = [[left[i][j] - right[i][j] for j in indices] for i in indices]
        for matrix in (w, stream, q):
            check_real_form(matrix)
        return q

    def two_mode_field(first, second):
        x = [[weyl(*first, i, j) + weyl(*second, i, j) for j in indices] for i in indices]
        w = [[x[i][j] - x[j][i].conjugate() for j in indices] for i in indices]
        return w, field(w)

    for d in (1, 2, 3):
        _, q = two_mode_field((1, 0), (0, d))
        measured = project(q, 1, d)
        expected = (1 - 1/d**2) * (1 - zeta**(-d))
        assert abs(measured - expected) < tolerance, (d, measured, expected)
        assert (abs(measured) > tolerance) == (d > 1)
        for a in frequencies:
            for b in frequencies:
                if abs(a) != 1 or abs(b) != d:
                    assert abs(project(q, a, b)) < tolerance, (d, a, b)
        print(f"N={n}, mode (1,{d}), shell {1+d*d}: |coefficient| = {abs(measured):.12g}")

    w, q = two_mode_field((1, 0), (2, 1))
    expected = (1 - 1/5) * abs(1 - zeta**(-1))
    for target in ((3, 1), (-1, -1)):
        assert abs(project(w, *target)) < tolerance, target
        measured = abs(project(q, *target))
        assert abs(measured - expected) < tolerance, (target, measured, expected)
        shell = sum(component**2 for component in target)
        print(f"Matched state, mode {target}, shell {shell}: |coefficient| = {measured:.12g}")

    def max_distance(left, right):
        return max(abs(left[i][j] - right[i][j]) for i in indices for j in indices)

    previous_error = float("inf")
    for time in (0.2, 0.1, 0.05, 0.025):
        coarse, middle, fine = (rk4_evolve(field, w, time, steps) for steps in (2, 4, 8))
        coarse_change = max_distance(coarse, middle)
        fine_change = max_distance(middle, fine)
        assert fine_change < coarse_change/8 + 1e-13, (
            "RK4 step refinement did not reduce the matrix error", time, coarse_change, fine_change)

        z2 = abs(project(fine, -1, -1))**2 / 2
        z10 = abs(project(fine, 3, 1))**2 / 2
        e2, e10 = z2/2, z10/10
        # Initially empty targets have Z/t² → |Q(0)|²/2 and E/t² → |Q(0)|²/(2λ).
        scale = time**2 * expected**2 / 2
        error = max(abs(z2/scale-1), abs(z10/scale-1), abs(z2/z10-1))
        assert error < previous_error, ("short-time transfer failed to converge", time, error)
        previous_error = error
        print(f"t={time:g}: E2/E10={e2/e10:.10f}, Z2/Z10={z2/z10:.10f}, "
              f"Z2/t²={z2/time**2:.10f}, Z10/t²={z10/time**2:.10f}, "
              f"RK4 refinement={fine_change:.2e}")
    assert previous_error < 0.01, ("short-time transfer misses its predicted limit", previous_error)


if __name__ == "__main__":
    for cutoff in (1, 2, 5, 11, 20):
        check_shells(cutoff)
        check_shear(cutoff)
    print("Exact checks passed for K=1,2,5,11,20: square shells and shear coefficients.")
    check_transfer()
