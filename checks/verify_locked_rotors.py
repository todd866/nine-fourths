"""Thermal weights of two equal rotors coupled by J(1-cos(theta1-theta2)).

Use hbar^2/I=1. At total angular momentum m the energy is m^2/4 plus the
relative Hamiltonian -d^2/d(delta)^2 + J(1-cos(delta)). Advancing theta1
by 2*pi sends the mean angle up by pi. The relative wavefunction is therefore
periodic for even m and antiperiodic for odd m. The measured odd/even contrast
exp(beta/4) P(m=1)/P(m=0) is the relative trace ratio Z_anti/Z_periodic.

The heat-kernel path integral on the circle assigns each winding w a strictly
positive weight K_w. Periodic and antiperiodic traces sum K_w and (-1)^w K_w.
Since 0 <= V <= 2J, K_w(J) >= exp(-2*beta*J) K_w(0). Thus every finite
coupling leaves a strictly positive even/odd trace difference. This is an
equilibrium winding statement, not a measurement of real-time slip rates.

The collective phase W=exp(i*(theta1+theta2)) is single-valued and raises both
integer momenta by one. It preserves the relative state and sends m to m+2.
Its transition energies are m+1 in these units, independent of V. Thus every
finite-temperature signed correlator C(t)=<W*(t)W(0)> rephases to one at
tau=2*pi*I/hbar. At half that time C=P_odd-P_even. Summing the even and odd
center-of-mass Gaussian factors gives P_odd/P_even = ratio(0)*ratio(J).
This reads the relative free-energy penalty with the same collective phase.

Checker uses standard Python only. Fourier-space kinetic energy is diagonal;
the interaction quadratic form is (J/2) sum_k |v[k+1]-v[k]|^2. Dirichlet
projection gives a lower trace bound by the min-max principle. Dropping the
two boundary bonds gives an upper bound from the finite Neumann block plus
two free kinetic tails. Integer Sturm counts enclose each finite eigenvalue.
"""

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext, localcontext
from fractions import Fraction


SCALE = 2**40
BETA = 12


def on_grid(value):
    scaled = value * SCALE
    assert scaled.denominator == 1
    return scaled.numerator


def below(diagonal, bond_sq, x):
    """Number of eigenvalues strictly below the integer grid point x."""
    previous, current = 1, diagonal[0] - x
    sign = 1
    changes = 0
    for i in range(len(diagonal)):
        if i:
            previous, current = current, (diagonal[i] - x) * current - bond_sq * previous
        if current:
            new_sign = 1 if current > 0 else -1
            changes += new_sign != sign
            sign = new_sign
    return changes


def eigen_boxes(diagonal, off):
    if off == 0:
        return [(value, value) for value in sorted(diagonal)]
    ceiling = max(diagonal) + 2 * abs(off) + 1
    boxes = []
    for index in range(len(diagonal)):
        lo, hi = -1, ceiling
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if below(diagonal, off * off, mid) <= index:
                lo = mid
            else:
                hi = mid
        boxes.append((lo, hi))
    return boxes


def heat_weight(grid_energy, upper):
    # A dyadic denominator of 2^40 converts exactly at the precision used here.
    x = Decimal(-BETA * grid_energy) / SCALE
    value = x.exp()  # Decimal.exp is correctly rounded to nearest.
    return value.next_plus() if upper else value.next_minus()


def trace_bounds(coupling, twisted, cutoff):
    offset = Fraction(1, 2) if twisted else Fraction(0)
    indices = range(-cutoff, cutoff if twisted else cutoff + 1)
    diagonal = [on_grid((k + offset)**2 + coupling) for k in indices]
    edge = on_grid(coupling / 2)
    dirichlet = eigen_boxes(diagonal, -edge)
    diagonal[0] -= edge
    diagonal[-1] -= edge
    neumann = eigen_boxes(diagonal, -edge)
    first = cutoff + (Fraction(1, 2) if twisted else Fraction(1))
    # Each free half-tail is geometric-majorized with ratio < 1/2.
    assert BETA * (2 * first + 1) > 1
    with localcontext(rounding=ROUND_FLOOR):
        lower = sum(heat_weight(hi, False) for _, hi in dirichlet)
    with localcontext(rounding=ROUND_CEILING):
        upper = sum(heat_weight(lo, True) for lo, _ in neumann)
        upper += 4 * heat_weight(on_grid(first**2), True)
    return lower, upper


def ratio_bounds(coupling, cutoff):
    lo_even, hi_even = trace_bounds(coupling, False, cutoff)
    lo_odd, hi_odd = trace_bounds(coupling, True, cutoff)
    with localcontext(rounding=ROUND_FLOOR):
        lo = lo_odd / hi_even
    with localcontext(rounding=ROUND_CEILING):
        hi = hi_odd / lo_even
    return lo, hi


def check_collective_shift():
    # For any global-phase-invariant position potential the potential commutes
    # with W. The algebra below concerns the kinetic energy, sum_j n_j^2/2.
    for momenta in ((0,), (-3,), (0, 0), (-4, 1), (2, 1, -5), (-3, 0, 2, 7)):
        m = sum(momenta)
        n = len(momenta)
        difference = sum(Fraction((k + 1)**2 - k**2, 2) for k in momenta)
        assert difference == m + Fraction(n, 2)
        assert (2 * difference) % 2 == n % 2


def main():
    getcontext().prec = 75
    check_collective_shift()
    free_lower, free_upper = ratio_bounds(Fraction(0), 14)
    print("beta*hbar^2/I = 12; corrected P(1)/P(0) = Z_anti/Z_periodic")
    for coupling in map(Fraction, (0, "1/4", "1/2", 1, 4, 12)):
        coarse = ratio_bounds(coupling, 7)
        lo, hi = ratio_bounds(coupling, 14)
        assert max(lo, coarse[0]) <= min(hi, coarse[1])
        assert 0 < lo <= hi < 1 and hi - lo < Decimal("3e-11")
        with localcontext(rounding=ROUND_FLOOR):
            lower_text = lo.quantize(Decimal("0.000000001"))
        with localcontext(rounding=ROUND_CEILING):
            upper_text = hi.quantize(Decimal("0.000000001"))
        # C=(x-1)/(x+1) increases with x=P_odd/P_even.
        x_low = Fraction(free_lower) * Fraction(lo)
        x_high = Fraction(free_upper) * Fraction(hi)
        c_low = (x_low - 1) / (x_low + 1)
        c_high = (x_high - 1) / (x_high + 1)
        c_lo = Decimal((10**7 * c_low) // 1) / 10**7
        c_hi = Decimal(-((-10**7 * c_high) // 1)) / 10**7
        assert -1 < c_lo <= c_hi < 0
        print(f"J={str(coupling):>3}  [{lower_text}, {upper_text}]"
              f"  C(tau/2)=[{c_lo}, {c_hi}]; C(tau)=1")
        if coupling == Fraction(1, 2):
            # At this fixed thermal preparation, stripping the collective
            # kinetic Boltzmann factor leaves weights 1 (even), r (odd).
            # Their Dirichlet series is [r+(1-r)2^-s] zeta(s). The row of
            # extra zeros lies at log_2((1-r)/r), with no reciprocal-law claim.
            a_low = 1 / Fraction(hi) - 1
            a_high = 1 / Fraction(lo) - 1
            assert 8 < a_low**4 and a_high < 2
            print("  Re(s) of the fixed-preparation parity factor's zeros is in (3/4, 1).")


if __name__ == "__main__":
    main()
