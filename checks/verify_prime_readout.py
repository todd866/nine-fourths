#!/usr/bin/env python3
"""Numerical reproduction of the finite bright-history construction.

The reference prime is 2, its carrier coefficient is 1, and the detector
weights are 1/p.  For m+2 non-reference primes, explicit Lagrange rows invert
the sample Vandermonde.  The non-reference side is then rescaled to squared
norm one, as in Observation.pulse.
"""

from cmath import exp
from math import isclose, log, pi, sqrt

from prime_potential_control import log_energies


def primes(count):
    out, candidate = [], 2
    while len(out) < count:
        if all(candidate % p for p in out if p * p <= candidate):
            out.append(candidate)
        candidate += 1
    return out


def polynomial(roots):
    coefficients = [1.0 + 0.0j]
    for root in roots:
        expanded = [0.0j] * (len(coefficients) + 1)
        for i, coefficient in enumerate(coefficients):
            expanded[i] -= root * coefficient
            expanded[i + 1] += coefficient
        coefficients = expanded
    return coefficients


def pulse(m, target):
    """Return nodes, normalized coefficients, pulse amplitude, residual."""
    all_primes = primes(m + 3)  # reference 2 plus n=m+2 modes
    reference, modes = all_primes[0], all_primes[1:]
    interval = 2.0 * pi / log(reference)
    nodes = [exp(-1j * interval * log(p)) for p in modes]
    weights = [1.0 / p for p in modes]
    raw = []
    for j, node in enumerate(nodes):
        numerator = polynomial([nodes[k] for k in range(len(nodes)) if k != j])
        denominator = 1.0 + 0.0j
        for k, other in enumerate(nodes):
            if k != j:
                denominator *= node - other
        # coefficient of x^target in the j-th Lagrange basis polynomial
        raw.append(numerator[target] / denominator / weights[j])
    side_norm = sqrt(sum(abs(c) ** 2 for c in raw))
    coefficients = [c / side_norm for c in raw]
    amplitude = 1.0 / side_norm
    residual = []
    for k in range(m + 2):
        sampled = sum(w * c * z**k for w, c, z in zip(weights, coefficients, nodes))
        residual.append(abs(sampled - (amplitude if k == target else 0.0)))
    return reference, modes, weights, nodes, coefficients, amplitude, max(residual)


def read(reference_weight, weights, nodes, coefficients, k):
    return reference_weight + sum(w * c * z**k for w, c, z in zip(weights, coefficients, nodes))


def histories():
    rows = []
    for m in (1, 4, 8):
        ref, _, weights, nodes, x_coeff, x_amp, x_res = pulse(m, m)
        _, _, _, _, y_coeff, y_amp, y_res = pulse(m, m + 1)
        carrier = 1.0 / ref
        x_history = [read(carrier, weights, nodes, x_coeff, k) for k in range(m)]
        y_history = [read(carrier, weights, nodes, y_coeff, k) for k in range(m)]
        x_now = abs(read(carrier, weights, nodes, x_coeff, m)) ** 2
        x_next = abs(read(carrier, weights, nodes, x_coeff, m + 1)) ** 2
        y_now = abs(read(carrier, weights, nodes, y_coeff, m)) ** 2
        y_next = abs(read(carrier, weights, nodes, y_coeff, m + 1)) ** 2
        for coeff in (x_coeff, y_coeff):
            if not isclose(sum(abs(c) ** 2 for c in coeff), 1.0, rel_tol=1e-12):
                raise AssertionError("Incorrect norm for side modes")
        if max(x_res, y_res, *(abs(z - carrier) for z in x_history + y_history)) >= 1e-12:
            raise AssertionError("Pulse interpolation or shared history failed")
        if not (x_now > x_next and y_next > y_now):
            raise AssertionError("Expected opposite preferences")
        rows.append((m, x_amp, y_amp, x_res, y_res, x_now, x_next, y_now, y_next))
    return rows


def score(d, s, p):
    return p - s + d*d*p*s


def signal(t):
    return 1.0 / (1.0 + t*t)


def calibrated():
    d, h, eps = 0.25, 0.125, 0.001
    certified = uncertain = 0
    for i in range(-160, 161):
        t = i / 40
        s, p = signal(t), signal(t-d)
        if not isclose(score(d, s, p) / (2*d*s*p), t, abs_tol=1e-12):
            raise AssertionError("Position reconstruction failed")
        gap = signal(t-h) - signal(t+h)
        for u in (-eps, eps):
            for v in (-eps, eps):
                measured = score(d, min(1, s+u), min(1, p+v))
                if abs(measured) <= (2 + 2*d*d)*eps:
                    uncertain += 1
                    continue
                certified += 1
                if gap * measured <= 0:
                    raise AssertionError("An accepted sign test was incorrect")
    if min(certified, uncertain) == 0:
        raise AssertionError("Both outcomes should occur")
    return certified, uncertain


def cutoffs():
    """A small truncation can misrank its own two prospective readings."""
    rows = []
    t, d, h = -0.5, 0.25, 0.25
    for n in (2, 4, 40, 400, 4000):
        levels = [energy - log(n) for energy in log_energies(n)]

        def finite(u):
            return abs(sum(exp(-1j*u*w) for w in levels) / n)**2

        value = score(d, finite(t), finite(t-d))
        gap = finite(t-h) - finite(t+h)
        rows.append((n, value, gap))
    if not (rows[0][1] > 0 > rows[0][2] and all(max(a, b) < 0 for _, a, b in rows[1:])):
        raise AssertionError(rows)
    return rows


def run():
    print("Certified and uncertain noisy readings", *calibrated())
    print("Cutoff, delayed score, actual intensity gap")
    for row in cutoffs():
        print(*row)
    print("m, pulse_m, pulse_m+1, residual_m, residual_m+1, X[m], X[m+1], Y[m], Y[m+1]")
    for row in histories():
        print(*row)


if __name__ == "__main__":
    run()
