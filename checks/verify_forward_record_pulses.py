"""Compute pulse-weighted zero sums by contour integration of the forward count.

No zero ordinates, gamma function, zeta-function evaluator or prime coefficients
enter this predictor. The periodically repeating count jumps give a finite sum
of rescaled uniform counting measures. Euler–Maclaurin continues their Mellin
transform F and its derivative to a rectangle (DLMF §25.2(iii)). Equivalently,
the doubled causal detector has Mellin transform (1/2-2^(-s))*F(s)/s.
Working with the jumps removes that known detector and its boundary zeros.
The argument principle applied to H((s-1/2)/i) F'(s)/F(s) gives the enclosed
zero sum after restoring any enclosed pole. The full rectangle includes the
pole at s=1 and the two added zero rows. The inner rectangle includes neither.
Both vertical sides and both horizontal edges enter each integral.
The central-line test additionally measures the horizontal log-amplitude
derivative of the original causal detector on both sides of the line.

The exterior tail estimate is analytic. Simpson quadrature, Euler–Maclaurin
truncation and floating-point arithmetic are checked by separate refinements.
Nonvanishing on every point of the numerical contour and the finite integral
error are not interval certified.
The transfer uses analytic continuation of exact model counts. It is a signed
readout, and amplifies input errors where F is small.
"""

from math import cosh, factorial, log, pi

import numpy as np
from scipy.integrate import simpson


WIDTH = 1/5
DELAYS = np.log([3.0, 4.0, 256.0])
# B_2 through B_20, used only for the elementary sum's endpoint corrections.
BERNOULLI = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6,
             -3617/510, 43867/798, -174611/330]


def count(n, control):
    return n + (10*(n//16) + 16*(n//256) if control else 0)


def counted_sectors(control):
    """Recover the sector scales/weights from one period of the observed jumps."""
    period = 256 if control else 1
    jumps = [0] + [count(n, control) - count(n-1, control) for n in range(1, period+1)]
    sectors = {}
    for n in range(1, period+1):
        excess = jumps[n] - sum(w for r, w in sectors.items() if n % r == 0)
        if excess:
            assert period % n == 0
            sectors[n] = excess
    # Both sides repeat with this period, so one full-period check suffices.
    assert all(jumps[n] == sum(w for r, w in sectors.items() if n % r == 0)
               for n in range(1, period+1))
    return sectors


def continued_unit_count(s, *, density, order):
    """F(s), F'(s) for C(y)=floor(y), from powers and differentiated endpoint terms."""
    n = max(32, int(np.ceil(density * np.max(np.abs(s.imag)))) + 24)
    logs = np.log(np.arange(1, n, dtype=float))
    terms = np.exp(-s[:, None] * logs)
    value = np.sum(terms, axis=1)
    derivative = -np.sum(terms * logs, axis=1)
    endpoint = np.exp(-s*log(n))
    tail = n/(s-1) + 0.5
    tail_derivative = -n/(s-1)**2
    product = np.ones_like(s)
    dproduct = np.zeros_like(s)
    for j in range(2*order - 1):
        factor = (s+j)/n
        dproduct = dproduct*factor + product/n
        product = product*factor
        if j % 2 == 0:
            coefficient = BERNOULLI[j//2] / factorial(j+2)
            tail = tail + coefficient*product
            tail_derivative = tail_derivative + coefficient*dproduct
    return value + endpoint*tail, derivative + endpoint*(tail_derivative-log(n)*tail)


def probe(s):
    z = (s-0.5)/1j
    hat = WIDTH*np.sinc(WIDTH*z/(2*pi))**2
    return hat[:, None]**2 * (2-2*np.cos(z[:, None]*DELAYS))


def log_derivatives(points, sectors, density, order):
    result = np.empty((len(points), len(sectors)), dtype=complex)
    for start in range(0, len(points), 128):
        end = min(start+128, len(points))
        s = points[start:end]
        value, derivative = continued_unit_count(s, density=density, order=order)
        for index, sector in enumerate(sectors):
            finite = np.zeros_like(s)
            dfinite = np.zeros_like(s)
            for r, w in sector.items():
                term = w*np.exp(-s*log(r))
                finite += term
                dfinite -= log(r)*term
            result[start:end, index] = derivative/value + dfinite/finite
    return result


def integrands(points, sectors, density, order):
    return probe(points)[:, :, None] * log_derivatives(points, sectors, density, order)[:, None, :]


def rectangle(height, steps_per_unit, density, order, walls=(-0.5, 1.5)):
    left, right = walls
    sectors = [counted_sectors(False), counted_sectors(True)]
    n = 2*int(np.ceil(height*steps_per_unit/2))
    t = np.linspace(0, height, n+1)
    vertical = integrands(right+1j*t, sectors, density, order).real
    vertical -= integrands(left+1j*t, sectors, density, order).real
    horizontal_steps = 2*int(np.ceil((right-left)*steps_per_unit))
    x = np.linspace(left, right, horizontal_steps+1)
    top = integrands(x+1j*height, sectors, density, order).imag
    result = (simpson(vertical, x=t, axis=0) - simpson(top, x=x, axis=0))/pi
    if left < 1 < right:
        result += probe(np.array([1.0])).real.reshape(-1, 1)
    return result


def tail_bounds(height):
    # For T>=100, N_zeta(T)<=T log T follows e.g. from the uniform estimate
    # in Hasanalizade–Shen–Wong, Cor. 1.2, inequality (1.5) for T>=e:
    # |N(T)-T/(2π) log(T/(2πe))| <= .1038 log T + .2573 log log T + 9.3675.
    # https://arxiv.org/abs/2107.06506
    # The finite control has <= 2 + T log(16)/pi additional positive heights
    # counted with multiplicity. Thus N_control(T)<=2*T log T.
    assert height >= 100
    # |Im z|<=1/2 yields |H(z)|<=C/(Re z)^4. Partial summation bounds the
    # two-sided tail by 8*C*integral_T^infty log(t)/t^4 dt for the base gas.
    bound = 16/WIDTH**2 * cosh(WIDTH/4)**4 * (2+2*np.cosh(DELAYS/2))
    base = 8*bound*(log(height)/3+1/9)/height**3
    return np.stack((base, 2*base), axis=1)


def central_band():
    # The open band is wider than the critical line. Its logarithmic derivative
    # counts every enclosed zero, including any off-line zero inside the band.
    walls = (0.375, 0.625)
    low_height, height = 128.25, 256.25
    low = rectangle(low_height, 64, 0.55, 10, walls)
    coarse = rectangle(height, 40, 0.40, 7, walls)
    refined = rectangle(height, 64, 0.55, 10, walls)
    change = np.max(np.abs(refined-coarse))
    assert change < 2e-6
    # The extra rows are outside the band, so the same ordinary-zero estimate
    # bounds the omitted heights of both band sums, even without global RH.
    exterior = tail_bounds(height)[:, :1]
    assert np.all(np.abs(refined-low) < exterior+tail_bounds(low_height)[:, :1]+2e-6)
    difference = np.max(np.abs(refined[:, 0]-refined[:, 1]))
    assert difference < 2e-6
    print(f"Central band 3/8 < Re(s) < 5/8, height {height:g}:")
    for n, row, bounds in zip([3, 4, 256], refined, exterior):
        print(f"log{n:<3}  {row[0]:.8f}  {row[1]: .8f}     exterior bound {bounds[0]:.2g}")
    print(f"Maximum between-model difference {difference:.3g}; mesh/continuation change {change:.3g}")
    return refined, exterior


def central_log_amplitude():
    # Real weights remain fixed on the center line while the two detector
    # samples move inward. Locally a zero of order m on the line contributes
    # 2m*epsilon / (epsilon^2 + (t-gamma)^2) to this derivative difference.
    height = 64.25
    target = rectangle(height, 64, 0.55, 10, walls=(0.375, 0.625))
    sectors = [counted_sectors(False), counted_sectors(True)]
    discrepancies = []
    print(f"Central log-amplitude measurement at height {height:g} (bare, 27-state):")
    for epsilon in (0.04, 0.02, 0.01):
        # At least eight fine steps across one Lorentzian half-width. A mesh
        # with half as many intervals checks the quadrature at each damping.
        intervals = 4*int(np.ceil(2*height/epsilon))
        t = np.linspace(0, height, intervals+1)
        difference = np.zeros((len(t), len(sectors)))
        for sign in (1, -1):
            s = 0.5 + sign*epsilon + 1j*t
            transfer = np.exp(-log(2)*s)
            detector = log(2)*transfer/(0.5-transfer) - 1/s
            derivative = log_derivatives(s, sectors, 0.55, 10) + detector[:, None]
            difference += sign*derivative.real
        weighted = probe(0.5+1j*t).real[:, :, None] * difference[:, None, :]
        measured = simpson(weighted, x=t, axis=0)/pi
        coarser = simpson(weighted[::2], x=t[::2], axis=0)/pi
        mesh_change = np.max(np.abs(measured-coarser))
        assert mesh_change < 2e-6
        errors = np.abs(measured-target)
        discrepancies.append(errors)
        print(f"  eps={epsilon:.3f}, max errors {errors[:, 0].max():.6g}, "
              f"{errors[:, 1].max():.6g}; mesh change {mesh_change:.2g}")
    ratios = np.array(discrepancies[1:]) / np.array(discrepancies[:-1])
    assert np.all(ratios < 0.70)
    print(f"  Half-damping error ratios over all six cases: {ratios.min():.3f} to {ratios.max():.3f}")
    for n, row, reference in zip([3, 4, 256], measured, target):
        print(f"  log{n}: final pair {row[0]:.8f}, {row[1]:.8f}; "
              f"same-height band {reference[0]:.8f}, {reference[1]:.8f}")
    print("  Finite-height, finite-damping comparison with the central-band contour.")


def compare_after_prediction(full, full_tail, central, central_tail):
    """Cross-check frozen contour outputs against a separate explicit formula."""
    from mpmath import iv
    from verify_scale_mode_trace import jet_trace
    from verify_weil_record_primes import gap, pole_terms, prime_side, width, zero_lag

    allowance = 2e-6  # Numerical mesh tolerance; the finite contours are not certified.
    states = ([1], [1]+[16]*10+[256]*16)
    worst = 0.0
    for row, n in enumerate([3, 4, 256]):
        delay = iv.log(n)
        common = jet_trace(delay, modes=1024) + pole_terms(delay)
        refs = (common + prime_side(states[0], delay),
                common + prime_side(states[1], delay) + 2*gap*zero_lag)
        for model, ref in enumerate(refs):
            error = abs(iv.mpf(float(full[row, model])) - ref)
            assert error.b < full_tail[row, model] + allowance
            worst = max(worst, float(error.b))
            sign = -1 if n == 256 and model == 1 else 1
            assert sign*ref > 0 and sign*full[row, model] > 0
            # Agreement with the full ordinary value is an empirical comparison.
            # Matching a few weighted sums cannot place every ordinary zero.
            assert abs(iv.mpf(float(central[row, model]))-refs[0]).b < central_tail[row, 0]+allowance
        expected_change = 2*gap*zero_lag if n in (3, 4) else -3*gap*width
        assert abs(iv.mpf(float(full[row, 1]-full[row, 0]))-expected_change).b < (
            np.sum(full_tail[row]) + 2*allowance)
    print("All six full contours contain the reference interval after exterior bounds and mesh allowance.")
    print(f"Maximum distance to a full-form interval endpoint {worst:.3g}; signs (++), (++), (+−).")
    print("Both central-band models agree with the ordinary full form within the same band's tail and mesh allowance.")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled to check the refinements.")
    # Refinements separately change the height, contour spacing and analytic
    # continuation parameters without passing any known target to the integrator.
    low_height, high_height = 512.25, 1024.25
    low = rectangle(low_height, 8, 0.40, 7)
    baseline = rectangle(high_height, 8, 0.40, 7)
    grid_refined = rectangle(high_height, 16, 0.40, 7)
    final = rectangle(high_height, 16, 0.55, 10)
    mesh_shift = np.max(np.abs(grid_refined-baseline))
    em_shift = np.max(np.abs(final-grid_refined))
    assert mesh_shift < 2e-6 and em_shift < 2e-6
    high_tail = tail_bounds(high_height)
    assert np.all(np.abs(final-low) < high_tail+tail_bounds(low_height))
    print("Forward count contour predictions (finite contour is numerical):")
    print("delay   bare        27-state     analytic upper bounds on exterior tails")
    for n, row, bounds in zip([3, 4, 256], final, high_tail):
        print(f"log{n:<3}  {row[0]:.8f}  {row[1]: .8f}     {bounds[0]:.2g}, {bounds[1]:.2g}")
    print(f"Maximum mesh change {mesh_shift:.3g}; Euler–Maclaurin change {em_shift:.3g}")
    print(f"Maximum height change {np.max(np.abs(final-low)):.3g}")
    central, central_tail = central_band()
    central_log_amplitude()
    compare_after_prediction(final, high_tail, central, central_tail)


if __name__ == "__main__":
    main()
