"""Check the shear sector by direct Fourier convolution in three dimensions.

Triads.navierQuad uses +i. The inviscid velocity derivative is its negative,
so OnsagerFlux.energyFlux3 is positive for energy leaving the low modes.
The tests concern instantaneous rates, with no time-stepping approximation.
"""

from cmath import exp
from math import fsum, log, pi, sin, sqrt


def check(actual, expected, label):
    if not abs(actual - expected) <= 2e-12 * (1 + abs(expected)):
        raise AssertionError((label, actual, expected))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def weight(k, cutoff):
    return max(0, min(1, 2 - sqrt(dot(k, k)) / cutoff))


def modes(step, a, signals):
    u = {(0, 0, step): (0j, a, 0j)}
    u.update({(0, 1, n): (z, 0j, 0j) for n, z in signals.items()})
    u.update({tuple(-j for j in k): tuple(z.conjugate() for z in v)
              for k, v in u.items()})
    return u


def navier_quad(u):
    """Keep even discarded outputs so the truncation boundary can be tested."""
    raw = {}
    for p, v in u.items():
        for q, w in u.items():
            k = tuple(p[j] + q[j] for j in range(3))
            out = raw.setdefault(k, [0j, 0j, 0j])
            for j in range(3):
                out[j] += 1j * dot(q, v) * w[j]
    projected = {}
    for k, v in raw.items():
        pressure = dot(k, v) / dot(k, k) if any(k) else 0j
        projected[k] = tuple(v[j] - k[j] * pressure for j in range(3))
    return projected


def audit(a, x):
    """Compare the full vector calculation with a zero-exterior chain."""
    u = modes(1, a, dict(enumerate(x)))
    quad = navier_quad(u)
    rates = {}
    for k, v in u.items():
        check(dot(k, v), 0, ("divergence", k))
        rhs = tuple(-z for z in quad.get(k, (0j, 0j, 0j)))
        amplitude = 0j
        if k[1]:
            n = k[1] * k[2]
            left = x[n - 1] if n else 0j
            right = x[n + 1] if n + 1 < len(x) else 0j
            amplitude = -1j * (a * left + a.conjugate() * right)
            if k[1] < 0:
                amplitude = amplitude.conjugate()
        for j, target in enumerate((amplitude, 0j, 0j)):
            check(rhs[j], target, ("velocity derivative", k, j))
        # Each signed wave contributes half its squared norm to kinetic energy.
        rates[k] = dot([z.conjugate() for z in v], rhs).real
    check(fsum(rates.values()), 0, "total kinetic energy derivative")

    fluxes = []
    for n in range(len(x) - 1):
        flux = -fsum(r for k, r in rates.items() if dot(k, k) <= 1 + n*n)
        check(flux, 2 * (x[n + 1].conjugate() * a * x[n]).imag, ("flux", n))
        fluxes.append(flux)
    # OnsagerFlux uses a tapered shell. Each edge current is counted
    # according to the drop of the filter weight across that edge.
    for cutoff in (1, sqrt(5), 4):
        weights = [weight((0, 1, n), cutoff) for n in range(len(x))]
        direct = -fsum(weight(k, cutoff) * r for k, r in rates.items())
        check(direct, fsum((weights[n] - weights[n+1]) * flux
                           for n, flux in enumerate(fluxes)), ("ramp", cutoff))
    # (0,1,-1) is not the conjugate of (0,1,1). Without Galerkin
    # projection the input at n=0 can excite this extra mode immediately.
    leak = -quad[(0, 1, -1)][0]
    check(leak, -1j * a.conjugate() * x[0], "omitted lower neighbor")
    check(-quad[(0, 1, len(x))][0], -1j * a * x[-1], "omitted upper neighbor")
    return fluxes, leak


def resonant_six():
    """log 2 + log 2 = log 4. Compare two equal spectra at positive viscosity."""
    beta, nu = 1.0, 0.05
    slopes = []
    for sign in (-1, 1):
        a = 1j * beta
        u = modes(2, a, {2: 1, 4: sign})
        quad = navier_quad(u)
        # The signed logarithmic rotations commute with the retained
        # quadratic term. The upper exterior output has rate log 6,
        # whereas its parents contribute log 2 + log 4.
        t = 0.8125
        phases = {k: exp(-1j * t * (1 if k[2] > 0 else -1) * log(abs(k[2]))) for k in u}
        rotated = navier_quad({k: tuple(phases[k] * z for z in v) for k, v in u.items()})
        if abs(rotated[0, 1, 6][0] - exp(-1j * t * log(6)) * quad[0, 1, 6][0]) < 0.1:
            raise AssertionError("Expected an off-resonant exterior interaction")
        rates = {}
        for k, v in u.items():
            for j in range(3):
                check(rotated[k][j], phases[k] * quad[k][j], ("phase covariance", k, j))
            norm_sq = sum(abs(z)**2 for z in v)
            check(norm_sq, beta**2 if not k[1] else 1, ("spectrum", k))
            rhs = [-b - nu * dot(k, k) * z for b, z in zip(quad[k], v, strict=True)]
            rates[k] = dot([z.conjugate() for z in v], rhs).real
        check(fsum(rates.values()), -2 * nu * (4 * beta**2 + 5 + 17), "viscous loss")
        low = rates[0, 1, 2]
        check(low, -beta * sign - 5 * nu, "single low mode")
        # FilteredBalance uses one copy of the weight, including the shear.
        slope = fsum(weight(k, 2) * r for k, r in rates.items())
        check(slope, -8 * nu * beta**2 + 2 * (2 - sqrt(5)/2) * low, "resolved slope")
        if not sign * low < 0 or not sign * slope < 0:
            raise AssertionError(("expected opposite signs", sign, low, slope))
        slopes.append(slope)
        # The same snapshot in the larger truncation starts generating
        # both new neighbors, even though their initial energy slopes vanish.
        enlarged = navier_quad(modes(2, a, {0: 0, 2: 1, 4: sign, 6: 0}))
        check(-enlarged[0, 1, 0][0], -beta, "new lower mode")
        check(-enlarged[0, 1, 6][0], beta * sign, "new upper mode")
    return slopes


def sample_velocity(u):
    """Inverse Fourier sum at y = 0, π/2 and z = jπ/4, in that order per j."""
    # Use exact quarter turns for the even z frequencies in these tests.
    h = sqrt(0.5)
    roots = (1, h+1j*h, 1j, -h+1j*h, -1, -h-1j*h, -1j, h-1j*h)
    samples = []
    for j in range(4):
        for l in range(2):
            v = [0j, 0j, 0j]
            for k, amplitude in u.items():
                phase = roots[(2*l*k[1] + j*k[2]) % 8]
                for axis in range(3):
                    v[axis] += phase * amplitude[axis]
            for z in v:
                check(z.imag, 0, "real velocity")
            samples.append(tuple(z.real for z in v))
    return tuple(samples)


def sample_slope(samples, nu=0):
    """Predict the derivative of |x₂|²/2 from eight real velocity samples."""
    energy = [samples[j][0]**2 + samples[j+1][0]**2 for j in (0, 2, 4, 6)]
    v1, vi = samples[0][1], samples[2][1]
    transfer = (vi*(energy[0] - energy[2]) - v1*(energy[1] - energy[3])) / 32
    # Subtract the two opposite z positions to cancel the n=4 term.
    low_sq = sum((samples[l][0] - samples[4+l][0])**2 for l in (0, 1)) / 16
    return transfer - 5 * nu * low_sq


def low_slope(u, nu=0):
    """Independent reference from the projected equation on one signed mode."""
    k = (0, 1, 2)
    nonlinear = navier_quad(u)[k]
    return fsum((z.conjugate() * (-b - nu*dot(k, k)*z)).real
                for z, b in zip(u[k], nonlinear, strict=True))


def check_samples():
    """The six-mode recovery formula need not survive unresolved frequencies."""
    shifts = [(0, 0, 0), (1.3, -0.8125, 0.37), (-pi, pi/2, -pi/4), (0, sqrt(2), -sqrt(3))]
    for sign in (-1, 1):
        for a, x, y in ((1j, 1, sign), (0.6 - 0.4j, 1 + 0.2j, sign*(0.7 + 0.8j))):
            u = modes(2, a, {2: x, 4: y})
            for shift in shifts:
                moved = {k: tuple(exp(1j*dot(k, shift)) * z for z in v) for k, v in u.items()}
                sensed = sample_velocity(moved)
                for nu in (0, 0.05):
                    check(sample_slope(sensed, nu), low_slope(moved, nu), ("sensor", shift, nu))

    # At the eight sites, 12 and 4 have the same phase. The shear only
    # moves indices by ±2, so the new n=12 term cannot drive n=2 directly.
    base = modes(2, 1j, {2: 1, 4: 1})
    alias = modes(2, 1j, {2: 1, 4: -1, 12: 2})
    samples = sample_velocity(base)
    if samples != sample_velocity(alias):
        raise AssertionError("Expected exact equality at all eight sample sites")
    check(sample_slope(samples), -1, "common sensor prediction")
    slopes = low_slope(base), low_slope(alias)
    check(slopes[0], -1, "six-mode slope")
    check(slopes[1], 1, "aliased slope")
    return slopes


def at_site(u, y, z):
    """Periodic velocity sum with no spectral inference by the sensor."""
    out = []
    for axis in range(3):
        terms = [exp(1j*(k[1]*y + k[2]*z)) * v[axis] for k, v in u.items()]
        check(fsum(t.imag for t in terms), 0, "real space reality")
        out.append(fsum(t.real for t in terms))
    return out


def test_displacement():
    """Repeat the symmetric pair in sensing_and_motion at several resolutions."""
    results = []
    for size in (1, 2, 3, 4, 5, 8, 13, 32, 64):
        high = 4 + 2*size
        nu, beta = 0.05, 1
        fields = [modes(2, 1j*beta, {2: 1, 4: sign, high: -sign})
                  for sign in (-1, 1)]
        for j in range(size):
            z = j*pi/size
            for y in (0, 0.271, pi/2):
                for x, w in zip(*(at_site(u, y, z) for u in fields), strict=True):
                    check(x, w, ("on grid", size, j))
        z = pi/(2*size)
        sample = [at_site(u, -4*z, z)[0] for u in fields]
        check(sample[1] - sample[0], 8, ("offset", size))
        for u, expected in zip(fields, (0.75, -1.25), strict=True):
            check(low_slope(u, nu), expected, ("slope", size))
        # Differentiate the spatial velocity at the origin using all
        # output modes of the ordered convolution, including exterior ones.
        def origin_rate(u):
            transport = -fsum(v[0].real for v in navier_quad(u).values())
            viscous = -nu*fsum(dot(k, k)*v[0].real for k, v in u.items())
            return transport + viscous
        gap = origin_rate(fields[1]) - origin_rate(fields[0])
        check(gap, 4*nu*(high**2 - 16), ("origin", size))
        # The exact inviscid field transports the initial profile in Y.
        for t in (-1.1, 0, 0.375, 2.1):
            for j in range(size):
                zz = j*pi/size
                yy = 0.33 + t*2*beta*sin(2*zz)
                check(at_site(fields[0], yy, zz)[0], at_site(fields[1], yy, zz)[0],
                      ("Euler history", size, t))
            yy = -4*z + t*(-2*beta*sin(2*z))
            vals = [at_site(u, yy + 2*t*beta*sin(2*z), z)[0] for u in fields]
            check(vals[1] - vals[0], 8, ("transported offset", size, t))
        results.append((size, high, gap))
    return results


def compare_probe_policies():
    """Enumerate a binary action task. Sites are queries of one frozen field.

    Starting at (Y,Z)=(-π,π/4), two equally distant sites obey Y=-4Z.
    A real instrument reads velocity, never the hidden Fourier coefficients.
    The coupling between the shear sign and the useful side is designed.
    Shuffling that coupling is a negative control.
    """
    from collections import Counter, defaultdict
    from fractions import Fraction
    from math import cos

    def classify(first, second, z):
        # On the informative side the residual is ±4. It is zero on
        # the blind side, where the two labels have equal probability.
        residual = second[0] - 2*cos(2*z)
        return abs(residual) > 2 and first[1]*residual > 0

    def census(size, nu, coupled):
        records = defaultdict(lambda: defaultdict(Counter))
        correct = Counter()
        for b in (-1, 1):
            for d in ((b,) if coupled else (-1, 1)):
                for sign in (-1, 1):
                    u = modes(2, 1j*b, {2: 1, 4: sign, 4+2*size: -sign*(1+1j*d),
                                        4+4*size: 1j*d*sign})
                    rate = low_slope(u, nu)
                    check(rate, -b*sign - 5*nu, "target from full convolution")
                    target = rate > 0
                    first = at_site(u, -pi, pi/4)
                    check(first[0], 0, "common starting signal")
                    check(first[1], -2*b, "observed shear")
                    adaptive = 1 if first[1] < 0 else -1
                    for policy, action in (("stay", 0), ("left", -1), ("right", 1),
                                           ("conditional", adaptive), ("opposite", -adaptive)):
                        z = pi/4 + action*pi/(4*size)
                        second = at_site(u, -4*z, z)
                        residual = second[0] - 2*cos(2*z)
                        check(residual, 4*sign if action == d else 0, "probe signal")
                        # Rounding groups analytically identical observations,
                        # rather than allowing a classifier to use roundoff.
                        key = (action, *(round(w, 9) for w in first+second))
                        records[policy][key][target] += 1
                        correct[policy] += int(classify(first, second, z) == target)
        count = 4 if coupled else 8
        best = {p: Fraction(sum(max(c.values()) for c in obs.values()), count)
                for p, obs in records.items()}
        expected = dict(stay=Fraction(1, 2), left=Fraction(3, 4), right=Fraction(3, 4),
                        conditional=Fraction(1) if coupled else Fraction(3, 4),
                        opposite=Fraction(1, 2) if coupled else Fraction(3, 4))
        if best != expected or any(Fraction(correct[p], count) != best[p] for p in best):
            raise AssertionError((size, nu, coupled, best, correct))
        return best

    for size in (4, 8, 12, 16, 32):
        for nu in (0, 0.05, 0.19):
            linked = census(size, nu, True)
            shuffled = census(size, nu, False)
    return linked, shuffled


def run():
    for size in (1, 2, 5, 16):
        x = [exp(0.37j * (n + 1)**2) / (1 + n) for n in range(size)]
        for a in (0j, 1j, 0.5 - 0.75j):
            audit(a, x)
    _, leak = audit(1, [1, 0])
    check(leak, -1j, "nonzero exterior response")

    # PrimeOrbitStates at sigma=2, truncated to n <= 3. The time parameter
    # prepares input phases only. It does not solve the shear evolution.
    peak = 2 * (sqrt(log(2)) / 2) * (sqrt(log(3)) / 3)
    currents = []
    for sign in (-1, 0, 1):
        t = sign * pi / (2 * log(3 / 2))
        x = [0j, 0j] + [sqrt(log(p)) / p * exp(-1j * t * log(p)) for p in (2, 3)]
        fluxes, _ = audit(1, x)
        check(fluxes[2], sign * peak, "prime phase response")
        currents.append(fluxes[2])
    return currents, leak, resonant_six(), check_samples(), test_displacement(), compare_probe_policies()


if __name__ == "__main__":
    currents, leak, slopes, alias_slopes, offsets, policies = run()
    print("Outward flux across |k|² = 5 at relative phases -π/2, 0, π/2")
    print(*(f"{flux:+.12f}" for flux in currents))
    print("Omitted (0,1,-1) velocity derivative at a = x₀ = 1", leak)
    print("Six-mode resolved slopes at K = 2 for x₄ = -1, +1")
    print(*(f"{slope:+.12f}" for slope in slopes))
    print("True inviscid low-mode slopes for identical eight-site samples", alias_slopes)
    print("Grid size, extra harmonic, initial viscous rate gap at origin")
    print(*offsets)
    for condition, results in zip(("linked", "shuffled"), policies, strict=True):
        print(condition, " ".join(f"{k}={v}" for k, v in results.items()))
