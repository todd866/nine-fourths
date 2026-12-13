#!/usr/bin/env python3
"""Finite-prime force checks for the modulus readout.

The derivative test includes the product-rule term for a nonconstant phase.
"""

from cmath import exp, phase as argument
from math import cos, isclose, log, sin, sqrt

from prime_potential_control import log_energies


def amplitude_and_rate(n, t):
    """Return A_N(t) and dA_N/dt for centered prime-occupation energies."""
    if n < 1:
        raise ValueError('positive number of levels required')
    offset = log(n)
    lag = [level - offset for level in log_energies(n)]
    terms = [exp(-1j * t * w) for w in lag]
    return sum(terms) / n, sum(-1j * w * z for w, z in zip(lag, terms)) / n


def potential(mu, a, r, n):
    if a <= 0:
        raise ValueError('positive width required')
    return -mu * abs(amplitude_and_rate(n, r / a)[0]) / a


def true_force(mu, a, r, n):
    """-d/dr of -mu*|A_N(r/a)|/a, using the exact finite sum derivative."""
    if a <= 0:
        raise ValueError('positive width required')
    z, dz_dt = amplitude_and_rate(n, r / a)
    if abs(z) == 0.0:
        raise ValueError("the norm derivative formula needs a nonzero amplitude")
    return mu / a**2 * (z.conjugate() * dz_dt).real / abs(z)


def finite_difference(mu, a, r, n):
    h = 1.0e-5 * max(a, 1.0)
    return -(potential(mu, a, r + h, n) - potential(mu, a, r - h, n)) / (2.0 * h)


def check_shared_angle(mu, a, r, n):
    """Evaluate all cosine energies directly and displace their common angle."""
    z, _ = amplitude_and_rate(n, r/a)
    phases = [-r/a * (level - log(n)) for level in log_energies(n)]
    minimum = potential(mu, a, r, n)
    k = mu/a
    for q in (0.0, 0.45, -1.7, 2.6):
        theta = q - argument(z)
        measured = sum(k*(1 - cos(theta + p)) for p in phases)/n - k
        expected = minimum + k*abs(z)*(1 - cos(q))
        if measured < minimum - 1e-11 or not isclose(measured, expected, abs_tol=1e-11):
            raise AssertionError((n, r, theta, measured, expected))


def bound(mu, a, r, n):
    """A sufficient resolution test and force error bound at fixed width."""
    if a <= 0 or n < 1:
        raise ValueError('positive width and number of levels required')
    t = abs(r / a)
    d = (1 + log(n)) / n
    if t * d * sqrt(1 + t**2) >= 1:
        return None
    return abs(mu) * (3 + t * log(n)) * d / a**2


def run():
    rows = []
    for n in (40, 120, 400):
        worst = 0.0
        for a in (0.35, 0.8, 1.7):
            for t in (-2.0, -0.7, 0.4, 1.3, 2.8):
                r = a * t
                check_shared_angle(1.0, a, r, n)
                exact = true_force(1.0, a, r, n)
                numeric = finite_difference(1.0, a, r, n)
                error = abs(exact - numeric)
                worst = max(worst, error)
                if not isclose(exact, numeric, rel_tol=3e-7, abs_tol=3e-8):
                    raise AssertionError((n, a, t, exact, numeric))

                # An arbitrary common (possibly time-dependent) phase leaves
                # Re(conj(A) A')/|A| unchanged at this snapshot.
                z, dz = amplitude_and_rate(n, t)
                theta = 0.31 * sin(1.7 * t) + 0.2 * t * t
                phase = exp(1j * theta)
                invariant = (z.conjugate() * dz).real / abs(z)
                dtheta = 0.31 * 1.7 * cos(1.7 * t) + 0.4 * t
                rotated_rate = phase * (dz + 1j * dtheta * z)
                rotated = ((phase * z).conjugate() * rotated_rate).real / abs(phase * z)
                if not isclose(invariant, rotated, rel_tol=1e-12, abs_tol=1e-12):
                    raise AssertionError((n, a, t, invariant, rotated))
        rows.append((n, worst))

    # Fixed positive radius. A large dimensionless lag reverses the sign
    # in this example. No exact alignment of the finite phases is required.
    n, r, t = 50, 1.0, 17.169
    a = r / t
    outward = true_force(1.0, a, r, n)
    if outward <= 5 or not isclose(outward, finite_difference(1.0, a, r, n),
                                   rel_tol=2e-6, abs_tol=2e-6):
        raise AssertionError(outward)
    inward = -r / (a*a + r*r)**1.5
    # Restore the limiting prediction by resolving this same fixed width.
    errors = [abs(true_force(1.0, a, r, cutoff) - inward)
              for cutoff in (500, 5000, 50000, 500000)]
    if not errors[-1] < 0.021 < errors[0]:
        raise AssertionError(errors)
    if bound(1.0, a, r, n) is not None:
        raise AssertionError("outward example should fail the sufficient test")
    for size, error in zip((500, 5000, 50000, 500000), errors):
        upper = bound(1.0, a, r, size)
        if upper is not None and error > upper + 1e-10:
            raise AssertionError((size, error, upper))

    # A simultaneous schedule, sampled at successive fourth powers.
    schedule = []
    for k in (3, 5, 8, 12, 18):
        cutoff, width = k**4, 1.0 / k
        upper = bound(1.0, width, r, cutoff)
        exact = true_force(1.0, width, r, cutoff)
        target = -r / (width**2 + r*r)**1.5
        if upper is None or abs(exact - target) > upper + 1e-10:
            raise AssertionError((cutoff, width, exact, target, upper))
        schedule.append((cutoff, width, exact, target, upper))
    return rows, (n, a, r, t, outward, inward), errors, schedule


if __name__ == "__main__":
    rows, example, errors, schedule = run()
    print("N, worst finite-difference force error")
    for row in rows:
        print(*row)
    print("positive example (N, a, r, t, finite force, limiting force)", *example)
    print("absolute errors at 500, 5000, 50000, 500000 levels", *errors)
    print("N, width, finite force, softened limit, analytical upper bound on their gap")
    for row in schedule:
        print(*row)
