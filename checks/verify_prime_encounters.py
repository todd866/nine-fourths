#!/usr/bin/env python3
"""Small deterministic controls for clock encounters, rotor work, and copying.

This is a specified toy dynamics.  A clock peak is a finite-resolution event
candidate, a pair beat is a two-clock return, a rotor drive is external work,
and reversible copying changes mutual information without erasure.
"""

from cmath import exp
from math import cos, log, pi, sin


def order_parameter(t, frequencies):
    return abs(sum(exp(1j * w * t) for w in frequencies) / len(frequencies))


def clock_control():
    primes = (2, 3, 5)
    frequencies = tuple(log(p) for p in primes)
    dt, horizon = 0.01, 100.0
    samples = [i * dt for i in range(int(horizon / dt) + 1)]
    R = [order_parameter(t, frequencies) for t in samples]
    peaks = [samples[i] for i in range(1, len(samples) - 1)
             if R[i] >= R[i - 1] and R[i] >= R[i + 1] and R[i] > 0.985]
    beats = {}
    for i in range(3):
        for j in range(i + 1, 3):
            tau = 2 * pi / abs(frequencies[i] - frequencies[j])
            beats[(primes[i], primes[j])] = (tau, abs((frequencies[i] - frequencies[j]) * tau) - 2 * pi)
    assert all(abs(err) < 1e-12 for _, err in beats.values())
    assert len(peaks) == 1 and abs(peaks[0] - 61.71) < dt
    return frequencies, peaks, beats


def rotor(gamma=0.0, drive=0.0, omega_drive=1.3):
    """Verlet integration of a pendulum/rotor with optional damping and drive."""
    J, dt, steps = 1.0, 0.002, 10000
    theta, velocity = 0.8, -0.35
    initial = 0.5 * velocity * velocity + J * (1 - cos(theta))
    work = heat = 0.0
    crossed = False
    for n in range(steps):
        t = n * dt
        force = -J * sin(theta) - gamma * velocity + drive * sin(omega_drive * t)
        old_v, old_theta = velocity, theta
        velocity += 0.5 * dt * force
        theta += dt * velocity
        t1 = (n + 1) * dt
        force1 = -J * sin(theta) - gamma * velocity + drive * sin(omega_drive * t1)
        velocity += 0.5 * dt * force1
        if old_theta * theta <= 0:
            crossed = True
        power0 = drive * sin(omega_drive * t) * old_v
        power1 = drive * sin(omega_drive * t1) * velocity
        work += 0.5 * dt * (power0 + power1)
        heat += 0.5 * dt * gamma * (old_v * old_v + velocity * velocity)
    final = 0.5 * velocity * velocity + J * (1 - cos(theta))
    residual = (final - initial) - work + heat
    return {"initial": initial, "final": final, "work": work, "heat": heat,
            "closure_error": residual, "alignment_crossed": crossed}


def prime_encounter(inertia=10.0, coupling=0.5, gate=0.985, dt=0.005, horizon=120.0):
    """Three conservative rotors with a specified reversible exchange channel.

    An inward crossing selects a candidate. A forward hop 2 -> 3 draws
    log(3/2) from relative kinetic energy. Reversing the hop restores it.
    The gate and scattering rule are explicit assumptions.
    """
    primes = (2, 3, 5)
    v = [log(p) for p in primes]
    x = [0.0] * len(primes)
    n = len(v)
    mean = sum(v)/n
    gap = log(3/2)
    def coherence():
        return abs(sum(exp(1j*a) for a in x)/n)
    def acceleration():
        return [coupling/(n*inertia)*sum(sin(b-a) for b in x) for a in x]
    def relative(w):
        return inertia*sum((z-sum(w)/n)**2 for z in w)/2
    def potential():
        return -coupling*n*coherence()**2/2
    def scatter(w, energy):
        mid = sum(w)/n
        scale = (1 - energy/relative(w))**0.5
        return [mid + scale*(z-mid) for z in w]

    start = relative(v) + potential()
    prev = coherence()
    bottom, peak_potential = prev, potential()
    for i in range(1, round(horizon/dt)+1):
        v = [z+dt*a/2 for z,a in zip(v, acceleration())]
        x = [a+dt*z for a,z in zip(x, v)]
        v = [z+dt*a/2 for z,a in zip(v, acceleration())]
        now = coherence()
        if now < bottom:
            bottom, peak_potential = now, potential()
        if prev < gate <= now:
            released = peak_potential - potential()
            pre = relative(v)
            if pre < gap:
                return {"time": i*dt, "available": pre, "transfer": False, "gap": gap}
            out = scatter(v, gap)
            restored = scatter([-z for z in out], -gap)
            residual = relative(out) + potential() + gap - start
            assert abs(residual) < 2e-6 and abs(sum(out)/n-mean) < 1e-12
            assert max(abs(z+w) for z,w in zip(restored,v)) < 1e-12
            return {"time": i*dt, "coherence": now, "trough": bottom,
                    "potential_drop": released, "available": pre, "transfer": True,
                    "gap": gap, "kinetic_drop": pre-relative(out), "residual": residual}
        prev = now
    return {"time": None, "transfer": False}


def smooth_exchange(g=0.25, damp=0.0, handedness=1, steps=2000):
    """Autonomous three-rotor and two-mode model, no threshold in its dynamics.

    Rotors start in phase with velocities log(2), log(3), log(5).
    The two complex amplitudes are classical and their intensities are
    continuous. The coherence gradient acts back on the rotors.
    """
    rates = tuple(log(p) for p in (2, 3, 5))
    a, b, _ = rates
    K, inertia = 0.9, 5
    state = (0., 0., 0., *rates, 1+0j, 1j*handedness if handedness else 1+0j, 0.)
    dt = 10/steps

    def values(s):
        x, v = s[:3], s[3:6]
        A, B, heat = s[6:]
        c = abs(sum(exp(1j*t) for t in x)/3)**2
        overlap = (A.conjugate()*B).real
        kin = inertia*sum(y*y for y in v)/2
        intensity = abs(A)**2 + abs(B)**2
        E = kin + K*(1-c) + a*abs(A)**2 + b*abs(B)**2 + 2*g*c*overlap
        current = 2*g*c*(B.conjugate()*A).imag
        return E, intensity, c, current, overlap, heat

    def derivative(s):
        x, v, A, B = s[:3], s[3:6], s[6], s[7]
        _, _, c, _, overlap, _ = values(s)
        gradient = [2*sum(sin(y-t) for y in x)/9 for t in x]
        acc = [((K-2*g*overlap)*d - damp*y)/inertia for d, y in zip(gradient, v)]
        return (*v, *acc, -1j*(a*A+g*c*B), -1j*(b*B+g*c*A), damp*sum(y*y for y in v))

    def offset(s, k, h):
        return tuple(x+h*y for x, y in zip(s, k))

    E0, I0, _, j0, _, _ = values(state)
    worst = drift = transferred = 0.
    for _ in range(steps):
        d1 = derivative(state)
        d2 = derivative(offset(state, d1, dt/2))
        d3 = derivative(offset(state, d2, dt/2))
        d4 = derivative(offset(state, d3, dt))
        state = tuple(x + dt*(a1+2*a2+2*a3+a4)/6 for x, a1, a2, a3, a4
                      in zip(state, d1, d2, d3, d4))
        E, I, _, _, _, heat = values(state)
        worst = max(worst, abs(E+heat-E0))
        drift = max(drift, abs(I-I0))
        transferred = max(transferred, abs(abs(state[7])**2-1))
    assert worst < 1e-8 and drift < 1e-8
    return dict(initial_current=j0, initial_energy=E0, max_mode_change=transferred,
                heat=heat, energy_error=worst, intensity_error=drift)


def entropy(probabilities):
    return -sum(p * log(p) for p in probabilities if p > 0)


def information_control(p=0.37):
    before = {(0, 0): 1 - p, (1, 0): p}
    after = {(x, y ^ x): mass for (x, y), mass in before.items()}
    h_before, h_after = entropy(before.values()), entropy(after.values())
    px = {x: sum(m for (xx, _), m in after.items() if xx == x) for x in (0, 1)}
    py = {y: sum(m for (_, yy), m in after.items() if yy == y) for y in (0, 1)}
    mi = sum(m * log(m / (px[x] * py[y])) for (x, y), m in after.items() if m > 0)
    assert abs(h_after - h_before) < 1e-14
    assert abs(mi - h_before) < 1e-14
    return {"joint_entropy_before_nats": h_before, "joint_entropy_after_nats": h_after,
            "mutual_information_after_nats": mi, "erasure": False, "heat": 0.0}


def bath_control():
    """Differentiate the two limits, and compare the signal to a binary record."""
    # Fixed geometric weights sum to 1. At any relative return of 2 and 3,
    # the unobserved tail's mass bounds the largest possible loss of overlap.
    # With weights .70 and .29 the amplitude modulus is at least .98.
    from math import isqrt
    primes = [k for k in range(2, 200)
              if all(k % j for j in range(2, isqrt(k) + 1))]
    weights = [0.70, 0.29] + [0.01 * 2**-j for j in range(1, len(primes)-1)]
    beat = 2*pi/log(3/2)
    revivals = [abs(sum(w*exp(-1j*t*log(p)) for p, w in zip(primes, weights)))**2
                for t in (beat, 100*beat, 1000*beat)]
    assert min(revivals) >= 0.98**2 - 1.e-10

    # The equal-occupation state changes with N. The analytic amplitude
    # after reference subtraction is 1/(1-it) in the cutoff limit.
    rows = []
    for count in (100, 1000, 10000):
        error = 0.
        for t in (-4., -1., 0., 1., 4.):
            value = sum(exp(-1j*t*log(j/count)) for j in range(1, count+1))/count
            error = max(error, abs(value - 1/(1 - 1j*t)))
        rows.append((count, error))
    assert rows[2][1] < rows[1][1] < rows[0][1] and rows[2][1] < 0.0002

    def signal(t):
        return 1/(1+t*t)
    samples = [signal(t) for t in (0.999999, 1., 1.000001)]
    bits = [int(y >= 0.5) for y in samples]
    assert bits == [1, 1, 0] and abs(samples[0]-samples[-1]) < 0.000002
    assert all(signal(t) == signal(-t) for t in (0.5, 1., 4.))
    return dict(fixed_bath_revivals=revivals, grid_max_amplitude_errors=rows,
                smooth_signal=samples, binary_readout=bits)


def geometry_control():
    """Independent finite differences for the relative-angle Eisenhart lift."""
    K = 1.3
    h = 1.e-5

    def gamma(q, x, y):
        slope = K*sin(q)
        return (slope*x[1]*y[1], 0., -slope*(x[0]*y[1] + x[1]*y[0]))

    def metric(q, x, y):
        return x[0]*y[0]+x[1]*y[2]+x[2]*y[1]-2*K*(1-cos(q))*x[1]*y[1]

    def dmetric(q, x, y, z):
        return (metric(q+h*x[0], y, z)-metric(q-h*x[0], y, z))/(2*h)

    x, y, z = (.7, .6, -.4), (-.2, 1.1, .5), (.9, .1, 1.7)
    e = (0., 1., 0.)
    worst = 0.
    for q in (0., .3, 1., pi/2, pi, 4.):
        residual = (2*metric(q, gamma(q, x, y), z) - dmetric(q, x, y, z)
                    - dmetric(q, y, x, z) + dmetric(q, z, x, y))
        tide = (gamma(q+h, e, e)[0] - gamma(q-h, e, e)[0])/(2*h)
        worst = max(worst, abs(tide-K*cos(q)), abs(residual))
        for p in (-.4, .8):
            a = -K*sin(q)
            tangent = (p, 1., K*(1-cos(q))-p*p/2)
            acceleration = (a, 0., K*sin(q)*p - p*a)
            worst = max(worst, abs(metric(q, tangent, tangent)),
                        *(abs(u+v) for u, v in zip(acceleration, gamma(q, tangent, tangent))))
    assert worst < 1.e-8
    return dict(max_residual=worst, tidal_at_alignment=K, tidal_at_opposition=-K)


def main():
    bath = bath_control()
    frequencies, peaks, beats = clock_control()
    conservative = rotor()
    damped = rotor(gamma=0.15)
    driven = rotor(gamma=0.15, drive=0.08)
    assert conservative["alignment_crossed"] and abs(conservative["work"]) < 1e-12
    assert conservative["heat"] == 0.0 and abs(conservative["closure_error"]) < 1e-7
    assert abs(damped["closure_error"]) < 5e-6
    assert abs(driven["closure_error"]) < 5e-6 and driven["work"] != 0.0
    slow = prime_encounter(inertia=1)
    fast = prime_encounter()
    free = prime_encounter(coupling=0)
    refined = prime_encounter(dt=0.0025)
    assert slow["time"] is not None and slow["available"] < slow["gap"] and not slow["transfer"]
    assert fast["transfer"] and fast["potential_drop"] > fast["gap"]
    assert free["transfer"] and abs(free["potential_drop"]) < 1e-12
    assert abs(fast["time"] - refined["time"]) < 0.01
    assert abs(refined["residual"]) < 1e-7
    bit = information_control((int(fast["transfer"]) + int(slow["transfer"]))/2)
    assert abs(bit["mutual_information_after_nats"] - log(2)) < 1e-14
    smooth = smooth_exchange()
    reverse = smooth_exchange(handedness=-1)
    aligned = smooth_exchange(handedness=0)
    assert aligned["initial_current"] == 0.
    dissipative = smooth_exchange(damp=0.1)
    decoupled = smooth_exchange(g=0)
    assert smooth["initial_energy"] == reverse["initial_energy"]
    assert smooth["initial_current"] == -reverse["initial_current"] == -0.5
    assert smooth["max_mode_change"] > 0.1 and decoupled["max_mode_change"] < 1e-8
    assert dissipative["heat"] > 0 and smooth["heat"] == 0
    print({"geometry": geometry_control(), "bath": bath, "aligned": aligned, "smooth": smooth, "reverse": reverse, "dissipative": dissipative,
           "decoupled": decoupled, "rotor_triad": fast, "insufficient_energy": slow, "uncoupled_control": free,
           "log_prime_frequencies": frequencies, "collective_peak_candidates": peaks,
           "pair_beats": beats, "conservative": conservative, "damped": damped,
           "driven": driven, "reversible_copy": bit})


if __name__ == "__main__":
    main()
