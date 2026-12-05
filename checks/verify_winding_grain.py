#!/usr/bin/env python3
"""Phase readouts from cubic mixing, checked with the Python standard library.

The exact check mixes two unit-amplitude carriers with angular frequencies 5
and 13. Their independently prepared initial phases range over a torus. For
the real input X = z + conj(z) + w + conj(w), a single mixer emits X + X³.
Ideal filters select pairs of harmonics from this same waveform. A second
mixer also takes the calibrated first-stage outputs at 5 and 39 and generates
one joint record whose exact alias group contains orders 3 and 5. The reported
energy is the sum of squared output phase gradients in unit input coordinates,
after each channel is calibrated to unit amplitude. These are phase-torus
windings across preparations. A single trajectory with commensurate carriers
only traces one loop on that torus.

The second check integrates u' + (1 - iΩ)u = w + w³, w = exp(it), from rest.
Varying Ω moves the winding of a single mixed output from 1 to 3. This check
uses floating-point integration, independently compared to the periodic
solution. A third check feeds the raw real drive (2 cos t)³ into the same
resonator with damping 1/4 and retains both positive and negative harmonics.
The winding-1 and winding-3 two-tone outputs are also tested against the
uniform third-turn phase-error threshold on a grid and by exact certificates.
Run with python3 verify_winding_grain.py.
"""

import cmath
import math
from collections import Counter
from fractions import Fraction
from itertools import product


FIRST_FILTERS = (5, 39)
CONTROL_FILTERS = (23, 21)
CASCADE_FILTERS = (49, 73)
# Filter pair -> (winding rows, phase-gradient energy, kernel generator numerator).
READOUTS = {
    FIRST_FILTERS: (((1, 0), (0, 3)), 10, (0, 1)),
    CONTROL_FILTERS: (((2, 1), (-1, 2)), 10, (1, -2)),
    CASCADE_FILTERS: (((2, 3), (-1, 6)), 50, (6, 1)),
}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def multiply(left, right, modulus):
    """Exact convolution of (time harmonic, phase in turns/modulus) terms."""
    result = Counter()
    for (k, a), weight in left.items():
        for (ell, b), other in right.items():
            result[k + ell, (a + b) % modulus] += weight * other
    return result


def cubic_mixer(carriers, harmonics, modulus):
    """Mix unit carriers and their conjugates; filter to (gain, phase) outputs."""
    source = Counter((sign * k, sign * phase % modulus)
                     for k, phase in carriers for sign in (-1, 1))
    mixed = source + multiply(multiply(source, source, modulus), source, modulus)
    result = {}
    for target in harmonics:
        terms = [(weight, phase) for (k, phase), weight in mixed.items() if k == target]
        # All pathways reaching this harmonic add at the same phase, for
        # every preparation tested. Positive gain makes its phase well-defined.
        require(len(terms) == 1 and terms[0][0] > 0, (target, terms))
        result[target] = terms[0]
    return result


def read_mixer(a, b, modulus):
    first = cubic_mixer(((5, a), (13, b)), FIRST_FILTERS + CONTROL_FILTERS, modulus)
    # Calibrate the amplitudes of the filtered channels before the next mixer.
    # Only these two phases drive stage two. There is no additional input clock.
    carriers = [(k, first[k][1]) for k in FIRST_FILTERS]
    return {**first, **cubic_mixer(carriers, CASCADE_FILTERS, modulus)}


def loop_winding(start, direction, samples):
    """Lift consecutive observed phases along a closed loop, in exact units."""
    a, b = start
    da, db = direction
    records = [read_mixer(a + j * da, b + j * db, samples) for j in range(samples + 1)]
    winding = {}
    for k in records[0]:
        phases = [record[k][1] for record in records]
        gain = records[0][k][0]
        require(all(record[k][0] == gain for record in records), ("gain", k))
        lifted = 0
        for old, new in zip(phases, phases[1:]):
            step = (new - old) % samples
            require(2 * step != samples, ("ambiguous half turn", k, samples))
            lifted += step if 2 * step < samples else step - samples
        require(phases[0] == phases[-1] and lifted % samples == 0, ("closure", k))
        winding[k] = lifted // samples
    return winding


def measure_windings():
    # Even the two-stage monomials have total degree at most 9. Along these
    # loops 32 samples disambiguate all phase increments (9/32 < 1/2).
    directions = ((1, 0), (0, 1), (1, 1), (1, -1))
    paths = [loop_winding((0, 0), d, 32) for d in directions]
    require(paths == [loop_winding((7, 11), d, 32) for d in directions], "basepoint")
    x, y, diagonal, antidiagonal = paths
    numbers = {}
    for channels, (expected, expected_energy, _) in READOUTS.items():
        rows = tuple((x[k], y[k]) for k in channels)
        require(rows == expected, ("winding", rows))
        (a, b), (c, d) = rows
        det = a * d - b * c
        energy = sum(v * v for row in rows for v in row)
        # Independent measurement with two different loops (parallelogram law).
        diag_energy = sum(diagonal[k] ** 2 + antidiagonal[k] ** 2 for k in channels)
        require(diag_energy == 2 * energy and energy == expected_energy, ("energy", channels))
        gains = tuple(read_mixer(0, 0, 32)[k][0] for k in channels)
        numbers[channels] = abs(det)
        print(f"harmonics {channels}, raw gains {gains}, windings {rows}, "
              f"phase-gradient energy {energy}, determinant {det}")
    return numbers


def verify_phase_aliases(degrees):
    """Enumerate complete output fibres and the translations preserving every output."""
    for modulus in (*range(1, 17), 30):
        inputs = list(product(range(modulus), repeat=2))
        records = {u: read_mixer(*u, modulus) for u in inputs}
        for channels, (_, _, generator) in READOUTS.items():
            outputs = {u: tuple(record[k][1] for k in channels)
                       for u, record in records.items()}
            # Any global translation symmetry must match the output at the origin.
            candidates = [u for u in inputs if outputs[u] == outputs[0, 0]]
            aliases = {(a, b) for a, b in candidates if all(
                outputs[(x + a) % modulus, (y + b) % modulus] == outputs[x, y]
                for x, y in inputs)}
            fibres = Counter(outputs.values())
            degree = degrees[channels]
            count = math.gcd(modulus, degree)
            ga, gb = generator
            expected = {((j * ga * modulus // count) % modulus,
                         (j * gb * modulus // count) % modulus) for j in range(count)}
            require(aliases == expected, ("translations", channels, modulus, aliases))
            require(set(fibres.values()) == {count}, ("fibres", channels, modulus))
            require(len(fibres) * count == modulus ** 2, ("records", channels, modulus))
            if modulus == 30:
                print(f"30-torsion, harmonics {channels}: {len(fibres)} records from "
                      f"{len(inputs)} preparations, translation aliases {sorted(aliases)}")
                if channels == CASCADE_FILTERS:
                    for shift, order in (((0, 10), 3), ((6, 6), 5)):
                        require(shift in aliases and modulus // math.gcd(modulus, *shift) == order,
                                ("prime-order translation", shift, order))


def analytic_drive(t):
    w = cmath.exp(1j * t)
    return w + w * w * w


def real_drive(t):
    return (2 * math.cos(t)) ** 3


def integrate_response(omega, drive, gamma, steps, warmup):
    def derivative(t, u):
        return -(gamma - 1j * omega) * u + drive(t)

    dt = math.tau / steps
    u = 0j
    path = []
    for j in range((warmup + 1) * steps):
        if j >= warmup * steps:
            path.append(u)
        t = j * dt
        k1 = derivative(t, u)
        k2 = derivative(t + dt / 2, u + dt * k1 / 2)
        k3 = derivative(t + dt / 2, u + dt * k2 / 2)
        k4 = derivative(t + dt, u + dt * k3)
        u += dt * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    path.append(u)
    return path


def check_selector():
    steps = 512
    for omega in (1, 2, 3):
        path = integrate_response(omega, analytic_drive, gamma=1, steps=steps, warmup=6)
        a = 1 / (1 + 1j * (1 - omega))
        b = 1 / (1 + 1j * (3 - omega))
        phases = [cmath.exp(1j * math.tau * j / steps) for j in range(steps + 1)]
        exact = [a * w + b * w ** 3 for w in phases]
        error = max(abs(x - y) for x, y in zip(path, exact))
        require(error < 1e-7, ("RK4 maximum error", omega, error))
        if omega == 2:
            # Exactly w² = -i at t = 3π/4. Then a + b w² = 0.
            require(a == 1j * b and abs(path[3 * steps // 8]) < 1e-7, "transition")
            print(f"selector Ω=2: periodic output vanishes at 3π/4, RK4 error {error:.2g}")
            continue
        lower = abs(abs(a) - abs(b))
        require(min(abs(u) for u in path) >= lower - 1e-7, "nonzero periodic response")
        increments = [cmath.phase(new * old.conjugate()) for old, new in zip(path, path[1:])]
        # The periodic phase derivative has magnitude at most (|a| + 3|b|)/lower.
        require((abs(a) + 3 * abs(b)) * math.tau / steps / lower < math.pi,
                "sampling does not resolve winding")
        turns = sum(increments) / math.tau
        predicted = 1 if abs(a) > abs(b) else 3
        require(abs(turns - predicted) < 1e-7, ("unwrapped winding", omega, turns))
        print(f"selector Ω={omega}: winding {predicted}, amplitude floor ≥{lower:.5f}, "
              f"RK4 error {error:.2g}")
        # The minimum numerator of d arg(u)/dt over a full period is
        # (|b|-|a|)(3|b|-|a|), and the denominator is |a + b w²|².
        # A positive minimum gives a covering; a negative minimum gives a fold
        # since the phase derivative is positive when both harmonics align.
        minimum = (abs(b) - abs(a)) * (3 * abs(b) - abs(a))
        if omega == 1:
            require(minimum < 0 and min(increments) < 0 < max(increments), "phase fold")
            print("mixed winding-1 output reverses phase direction on part of a cycle")
        if omega == 3:
            require(minimum > 0 and min(increments) > 0, "three-sheet covering")
            # Im(conj(u(0)) u(2π/3)) = (√3 - 3)/5. This strict sign also
            # distinguishes their normalized phases (not just their amplitudes).
            w = cmath.exp(1j * math.tau / 3)
            cross = ((a + b).conjugate() * (a * w + b * w ** 3)).imag
            require(cross < 0 and abs(cross - (math.sqrt(3) - 3) / 5) < 1e-14,
                    ("one-third shift", cross))
            print("mixed winding-3 output distinguishes t=0 from t=2π/3")


def check_real_cubic():
    # Cube a real carrier before filtering. Each signed triple is one
    # convolution pathway. RK4 receives the real-valued time signal directly.
    coeffs = Counter(sum(triple) for triple in product((-1, 1), repeat=3))
    require(coeffs == {-3: 1, -1: 3, 1: 3, 3: 1}, "cubic harmonics")
    gamma = Fraction(1, 4)
    steps = 1024
    warmup = 18
    for omega, expected_floor in ((1, Fraction(39, 4)), (3, Fraction(19, 12))):
        # |c_k / (γ+i(k−Ω))| ≤ c_k / |k−Ω| off resonance. Positive
        # separation gives a homotopy to the resonant harmonic through
        # nonzero outputs by continuously removing all the other harmonics.
        resonant = coeffs[omega] / gamma
        leak = sum(Fraction(c, abs(k - omega)) for k, c in coeffs.items() if k != omega)
        floor = resonant - leak
        require(floor == expected_floor and floor > 0, ("amplitude certificate", omega))
        # This derivative bound for the full response certifies that principal
        # angular differences resolve its winding on the observation grid.
        speed = abs(omega) * resonant + sum(Fraction(abs(k) * c, abs(k - omega))
                                            for k, c in coeffs.items() if k != omega)
        require(float(speed / floor) * math.tau / steps < math.pi, "real-cubic sampling")
        path = integrate_response(omega, real_drive, float(gamma), steps, warmup)
        coefficients = {k: c / (float(gamma) + 1j * (k - omega)) for k, c in coeffs.items()}
        exact = [sum(v * cmath.exp(1j * k * math.tau * j / steps)
                     for k, v in coefficients.items()) for j in range(steps + 1)]
        error = max(abs(x - y) for x, y in zip(path, exact))
        require(error < 1e-7, ("real-cubic RK4", omega, error))
        turns = sum(cmath.phase(new * old.conjugate())
                    for old, new in zip(path, path[1:])) / math.tau
        require(abs(turns - omega) < 1e-7, ("real-cubic winding", omega, turns))
        print(f"raw real cubic Ω={omega}, γ=1/4: winding {omega}, "
              f"certified amplitude floor {floor}, RK4 error {error:.2g}")


def check_third_turn_resolution(samples=768):
    require(samples > 0 and samples % 3 == 0, "grid must resolve a third turn")
    for omega in (1, 3):
        a = 1 / (1 + 1j * (1 - omega))
        b = 1 / (1 + 1j * (3 - omega))
        roots = [cmath.exp(1j * math.tau * j / samples) for j in range(samples)]
        output = [a * w + b * w ** 3 for w in roots]
        shift = samples // 3
        products = [u.conjugate() * output[(j + shift) % samples] for j, u in enumerate(output)]
        errors = [abs(cmath.phase(p)) / math.tau for p in products]
        # Each normalized phase has Lipschitz constant L in turns per turn.
        # The two-phase distance has constant 2L; the nearest grid node is
        # within half a mesh, giving a correction L/N to the grid maximum.
        L = (abs(a) + 3 * abs(b)) / abs(abs(a) - abs(b))
        largest = max(errors)
        extended = largest + L / samples
        print(f"third-turn test Ω={omega}, grid {samples}: maximum {largest:.9f} turns, "
              f"L/N {L / samples:.9f}, grid upper estimate {extended:.9f} (float)")
        if omega == 1:
            # At t=1/3 turn: u(t)=ζ+b, u(t+1/3)=ζ²+b, b=(1-2i)/5,
            # ζ=exp(2πi/3), so conj(u(t))*u(t+1/3) = -1/2 + (3√3/10)i.
            # Its angle strictly exceeds 2π/3 by the signs and squared slope.
            dot = Fraction(-1, 2)
            cross_squared = 3 * Fraction(3, 10) ** 2
            require(dot < 0 and 3 * dot ** 2 > cross_squared, "exact witness")
            p = products[shift]
            require(abs(p.real - dot) < 1e-14 and p.imag > 0 and
                    abs(p.imag ** 2 - cross_squared) < 1e-14 and errors[shift] > 1/3,
                    "sampled witness")
        else:
            # Factor u = w³(1+a w⁻²). The carrier cancels under the shift.
            # The distance from 1 to a ray at angle π/6 is 1/2. Since
            # |a|²=1/5<1/4, the disk about 1 lies inside that sector.
            # Thus each phase correction is <1/12 turn and their difference
            # is <1/6 turn. This certificate is independent of grid roundoff.
            a_squared = Fraction(1, 5)
            require(a_squared < Fraction(1, 2) ** 2, "sector certificate")
            # |a|<1/2 gives L=(|a|+3)/(1-|a|)<7. Even starting with the
            # coarser 1/6 bound on sampled nodes, the extended bound is <1/3.
            require(Fraction(1, 6) + Fraction(7, samples) < Fraction(1, 3),
                    "certified resolution")
            require(largest < 1/6 and extended < 1/3, "computed resolution")


if __name__ == "__main__":
    verify_phase_aliases(measure_windings())
    check_selector()
    check_real_cubic()
    check_third_turn_resolution()
