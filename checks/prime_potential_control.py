#!/usr/bin/env python3
"""Check the prime-occupation readout and distinguish it from a finite derivative."""
from cmath import exp
from math import log, sqrt


def log_energies(n):
    """Use a smallest-factor sieve, including multiplicities, with energy(1) = 0."""
    factors = list(range(n + 1))
    for p in range(2, int(sqrt(n)) + 1):
        if factors[p] == p:
            for k in range(p*p, n+1, p):
                if factors[k] == k:
                    factors[k] = p
    energy = [0.]*(n + 1)
    for k in range(2, n+1):
        energy[k] = log(factors[k]) + energy[k // factors[k]]
        if abs(energy[k] - log(k)) > 1e-12:
            raise AssertionError("occupation energy")
    return energy[1:]


def run():
    rows = []
    for n in (100, 1000, 10000):
        errors = [0., 0., 0.]
        lag = [level - log(n) for level in log_energies(n)]
        for t in (-2., -1., 0., 0.4, 1., 1.7, 3.0):
            # Units a = GM = 1. Include negative displacements to check signs.
            u = [exp(-1j*t*w) for w in lag]
            z = sum(u)/n
            dz = sum(-1j*w*v for w, v in zip(lag, u))/n
            target = -1/sqrt(1+t*t)
            force = -t/(1+t*t)**1.5
            read = -abs(z)*z.imag
            finite_force = (z.conjugate()*dz).real/abs(z)
            delta = (abs(-abs(z)-target), abs(read-force), abs(read-finite_force))
            errors = [max(a, b) for a, b in zip(errors, delta)]
        rows.append((n, *errors))
    if not all(0 < rows[-1][j] < rows[1][j] < rows[0][j] for j in (1, 2, 3)):
        raise AssertionError(rows)
    if max(rows[-1][1:3]) > 1e-4 or rows[0][3] < 0.01:
        raise AssertionError(rows)
    return rows


if __name__ == "__main__":
    print("N, max potential error, max readout error, max gap from finite force")
    for row in run():
        print(*row)
