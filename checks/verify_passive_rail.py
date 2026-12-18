"""Passive and prescribed probes in the exact Euler shear of ShearTransport.

The sample is local fluid velocity U, equivalently the x component of unit
linear drag on a slider fixed in x. Slider displacement alone is blind to a.
The flow is prescribed. Drag, the constraint, and a noiseless velocity
readout are ideal probe assumptions with no feedback into the Euler equation.
Run with python3 verify_passive_rail.py. All checks also run under -O.
"""

from fractions import Fraction
from math import atan, cos, exp, log, pi, sin, tan


Y0, Z0 = -pi / 2, pi / 4


def check(actual, expected, label, tol=2e-12):
    if not abs(actual - expected) <= tol * (1 + abs(expected)):
        raise AssertionError((label, actual, expected))


def drift(b, z):
    return -2 * b * sin(2 * z)


def sample(L, b, a, t, y, z):
    w = y - t * drift(b, z)
    return 2 * cos(w + 2 * z) + 2 * a * (cos(w + 4 * z) - cos(w + (4 + 2 * L) * z))


def gap(L, b, t, q):
    """Signed difference U(+1) - U(-1) at equal rail displacement q."""
    args = (t, Y0 + q, Z0 + q)
    return sample(L, b, 1, *args) - sample(L, b, -1, *args)


def matched(b, t):
    """The passive path, replayable if b is supplied beforehand."""
    return atan(exp(-2 * b * t)) - Z0


def fixed_margin():
    """Bound a*(2-U) on the constant-speed path q=-t for |b| <= 2.

    ShearScript.script_threshold proves a margin of 189/1000 for every
    positive L divisible by four. This recomputes the rational estimates
    used there. At time t = 1/(20 L), put v = drift(b, Z0-t). Then
      U = 2 cos(d) - 4 a cos(e) sin(1/20)
      d = -3t - tv,  e = -5t - tv - 1/20.
    Use |v| <= 4, t <= 1/80, and the sine and cosine Taylor bounds.
    """
    t_max = Fraction(1, 80)
    x_max = Fraction(1, 20)
    sin_min = x_max - x_max**3 / 6
    cos_min = 1 - (9 * t_max + x_max)**2 / 2
    return 4 * cos_min * sin_min - (7 * t_max)**2


def integrate(b, t, tau=0.0, steps=128):
    """RK4 from the projected drag law. For tau > 0 start the mass at rest."""
    def rhs(q, speed):
        projected = drift(b, Z0 + q) / 2
        return (speed, (projected - speed) / tau) if tau else (projected, 0.0)

    h = t / steps
    q = speed = 0.0
    for _ in range(steps):
        u, v = rhs(q, speed)
        w, x = rhs(q + h * u / 2, speed + h * v / 2)
        y, z = rhs(q + h * w / 2, speed + h * x / 2)
        r, s = rhs(q + h * y, speed + h * z)
        q += h * (u + 2 * w + 2 * y + r) / 6
        speed += h * (v + 2 * x + 2 * z + s) / 6
    return q


def audit(L, b):
    for t in (0.0, 0.05 / L, 0.125, 0.375):
        q = integrate(b, t)
        check(q, matched(b, t), ("closed path", L, b, t), 1e-10)
        z = Z0 + q
        v = drift(b, z)
        speed = v / 2
        for a in (-1, 1):
            for j in range(2 * L):
                grid = j * pi / L
                w = Y0 - t * drift(b, grid)
                check(sample(L, b, a, t, Y0, grid), 2 * cos(w + 2 * grid), "grid")
            check(sample(L, b, a, t, Y0, Z0), 2 * cos(2 * b * t), "waiting")
            tracer_y = Y0 + t * drift(b, Z0)
            check(sample(L, b, a, t, tracer_y, Z0), 2, "free tracer")

            # The rail projects (U, V, 0) onto (0, 1, 1). Unit drag is
            # perpendicular to motion. This is a kinematic power identity.
            u = sample(L, b, a, t, Y0 + q, z)
            drag = (u, v - speed, -speed)
            check(speed * (drag[1] + drag[2]), 0, "tangential drag power")
            check(sum(f * f for f in drag) + 2 * speed**2, u**2 + v**2, "projection")
            ref = matched(b, t)
            check(u, sample(L, b, a, t, Y0 + ref, Z0 + ref), "matched replay", 2e-9)

    h = 1e-5 / L
    for label, path, slope in (("passive", lambda t: integrate(b, t), -8 * L * b),
                               ("fixed script", lambda t: -t, -8 * L)):
        diff = gap(L, b, h, path(h)) - gap(L, b, -h, path(-h))
        check(diff / (2 * h), slope, label, 2e-7)

    # Compare at a fixed scaled time across *all* b, including still water
    # in the transverse direction. The fixed-speed script needs no calibration
    # to the particular trial. It can require an external drive.
    t = 0.05 / L
    passive = gap(L, b, t, integrate(b, t))
    q = -t
    fixed = gap(L, b, t, q)
    for a in (-1, 1):
        u = sample(L, b, a, t, Y0 + q, Z0 + q)
        if not a * (2 - u) >= float(fixed_margin()):
            raise AssertionError(("fixed threshold failed", L, b, a, u))
        for noise in (-0.1889, 0, 0.1889):
            decoded = 1 if u + noise < 2 else -1
            if decoded != a:
                raise AssertionError(("noisy sample", L, b, a, u, noise))
    if b == 0:
        check(passive, 0, "zero transverse drift")
    elif not passive * (1 if b > 0 else -1) < -0.18:
        raise AssertionError(("passive separation failed", L, b, passive))

    # Finite relaxation time changes the onset. q'(0)=0 and q''(0)=-b/tau
    # give gap(t) = -4 L b t^2/tau + O(t^3). Check the coefficient by
    # extrapolating from two positive times, without negative-time damping.
    tau = 0.1

    def coefficient(s):
        return gap(L, b, s, integrate(b, s, tau)) / s**2

    s = 0.0005
    check(2 * coefficient(s / 2) - coefficient(s), -4 * L * b / tau, "inertia", 5e-6)
    return abs(passive), abs(fixed)


def run():
    if fixed_margin() <= Fraction(189, 1000):
        raise AssertionError("Insufficient fixed-path margin")
    cases = [(L, b) for L in (4, 8, 12, 32, 64) for b in (-2, -1, -0.5, 0, 0.5, 1, 2)]
    results = {(L, b): audit(L, b) for L, b in cases}
    # For L=8 the b=1 rail re-enters the blind grid at z=pi/8.
    t = -log(tan(pi / 8)) / 2
    q = integrate(1, t, steps=512)
    check(Z0 + q, pi / 8, "grid re-entry")
    check(gap(8, 1, t, q), 0, "transient separation", 2e-11)
    print(f"{len(results)} cases passed. Waiting and tracer gaps vanish.")
    print(f"Minimum |gap| at t=0.05/L for nonzero b on the passive rail "
          f"{min(results[L, b][0] for L, b in cases if b):.6f}")
    print(f"Minimum |gap| on the fixed-speed script across all b "
          f"{min(pair[1] for pair in results.values()):.6f}")
    print(f"Fixed script threshold U=2, analytic margin at least {float(fixed_margin()):.6f}.")
    print(f"Matched replay agrees. L=8, b=1 loses separation again at t={t:.9f}.")
    print("Initial passive slope -8 L b. Finite mass from rest gives quadratic onset.")


if __name__ == "__main__":
    run()
