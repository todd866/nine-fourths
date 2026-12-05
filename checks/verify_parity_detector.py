"""Check one point-and-gradient readout of the unit planar oscillator.

H0=(-Delta+|x|^2)/2 has energy E=nx+ny+1. The detector is the distribution
b=sqrt(pi)*(delta + H0^(-1/2) partial_x delta). Each mode sees at most one
term by parity. Shell intensities, rate weights and Mellin zeros are checked
with exact rationals. Direct theta-sum comparisons use double precision.
No heat-kernel formula or zeta zeros enter the shell weights.

For all orders, sum a_m*z^m=(1-z)^(-1/2), so the coefficient of z^k in
its square is one. The even-total-excitation point sum is this coefficient.
For the odd-total-excitation derivative sum, symmetry under m <-> k-m gives
sum_m 2*(2*m+1)*a_m*a_(k-m)=2*k+2=E.
"""

from fractions import Fraction
from math import comb, exp, fsum, isclose, pi, sqrt


def hermite_intensities(index):
    """Return sqrt(pi) times |h_j(0)|^2 and |h'_j(0)|^2, respectively.

    Normalized even Hermite functions have nonzero values at the origin
    of squared magnitude a_m/sqrt(pi), a_m=binom(2m,m)/4^m. The lowering
    relation at x=0 is h'_j(0)=sqrt(2j)*h_{j-1}(0).
    """
    m, parity = divmod(index, 2)
    a = Fraction(comb(2 * m, m), 4**m)
    if parity == 0:
        return a, 0
    return 0, (2 * index) * a


def shell_intensities(energy, modes):
    """Sum the point and the x-derivative intensities over the Cartesian shell."""
    point = gradient = Fraction(0)
    for nx in range(energy):
        ny = energy - 1 - nx
        value_x, derivative_x = modes[nx]
        value_y, _ = modes[ny]
        point_term = value_x * value_y
        gradient_term = derivative_x * value_y
        assert point_term * gradient_term == 0
        point += point_term
        gradient += gradient_term
    return point, gradient


def check_heat_probes(shells):
    """Test the finite shell sums against the closed infinite readouts at q=exp(-u)."""
    cutoff = len(shells)
    for q in (Fraction(1, 4), Fraction(1, 2), Fraction(9, 10)):
        point_sum = gradient_sum = detector_sum = Fraction(0)
        for energy, (point, gradient) in enumerate(shells, start=1):
            point_sum += q**energy * point
            gradient_sum += q**energy * gradient
            detector_sum += q**energy * (point + gradient / energy)

        # For all shells the point weight is at most 1, the gradient weight
        # at most E. The geometric tails below bound those two omitted series.
        mass_tail = q ** (cutoff + 1) / (1 - q)
        energy_tail = mass_tail * (cutoff + 1 + q / (1 - q))
        assert 0 < q / (1 - q**2) - point_sum <= mass_tail
        assert 0 < 2 * q**2 / (1 - q**2) ** 2 - gradient_sum <= energy_tail
        assert q / (1 - q) - detector_sum == mass_tail
        print(f'q={q}: point, derivative and combined heat sums verified.')


def check_randomized_theta():
    """Check positive rate mixing that preserves reflection and introduces off-line zeros.

    The squared-energy readout is theta(t)=1+2*sum exp(-pi*n^2*t), where
    the 1 is a reference zero mode. A scale indexed by j runs at rate
    (16^j)^2. In the completed Mellin transform of theta(t)-1 this gives
    the factor (16^s)^(-j). The j weights below apply to both comparisons.
    """
    weights = {-1: 1, 0: 10, 1: 16}
    total = sum(weights.values())
    assert total == 27 and all(weight > 0 for weight in weights.values())
    for j, weight in weights.items():
        # Jacobi reflection exchanges j and -j and contributes the reciprocal
        # square root of the clock rate. This identity holds for every t>0.
        assert weight / Fraction(16)**j == weights[-j]

    def mellin_multiplier(y):
        return sum(weight * Fraction(y)**(-j) for j, weight in weights.items()) / total

    assert mellin_multiplier(1) == mellin_multiplier(16) == 1  # s=0 and 1
    # 27*y*multiplier(y) has coefficients (16,10,1) in ascending order:
    # it factors as (y+2)*(y+8). At y=16^s the two roots have real parts
    # 1/4 and 3/4 in s, with imaginary frequencies (2*l+1)*pi/log(16).
    polynomial = {1-j: weight for j, weight in weights.items()}
    assert polynomial == {0: 2*8, 1: 2+8, 2: 1}
    assert mellin_multiplier(-2) == mellin_multiplier(-8) == 0
    assert 2**4 == 16 and 8**4 == 16**3

    def theta(t):
        # At the slowest tested rate the omitted Gaussian tail is below 1e-40.
        n = 512
        tail = 2 * exp(-pi*t*(n+1)**2) / (1-exp(-pi*t*(2*n+3)))
        assert tail < 1e-40
        return 1 + 2 * fsum(exp(-pi*t*k*k) for k in range(1, n+1))

    def mixed(t):
        return fsum(weight * theta(256.0**j * t) for j, weight in weights.items()) / total

    for t in (0.125, 1.5, 7.0):
        assert isclose(mixed(t), mixed(1/t) / sqrt(t), rel_tol=3e-15)
    assert abs(mixed(1.5) - theta(1.5)) > 0.1
    print('Positive three-rate theta mixture: reflection verified; pole multipliers both 1.')
    print('Exact added zeros: 16^s = -2, -8, at real parts 1/4 and 3/4.')


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    cutoff = 160
    modes = [hermite_intensities(j) for j in range(cutoff)]
    shells = [shell_intensities(energy, modes) for energy in range(1, cutoff + 1)]
    for energy, (point, gradient) in enumerate(shells, start=1):
        assert point == (energy % 2)
        assert gradient == (energy if energy % 2 == 0 else 0)
        assert point + gradient / energy == 1

    # Controls at E=4: the gradient misses all odd shells, the point misses
    # this even one, and the unfiltered pair assigns E instead of unit weight.
    assert shells[2] == (1, 0) and shells[3] == (0, 4)
    assert sum(shells[3]) == 4
    print(f'Exact Cartesian checks: {cutoff} shells, {cutoff*(cutoff+1)//2} states.')
    print('pi*point intensity: 1 on odd E; pi*gradient intensity: E on even E.')
    print('Combined filtered weight: 1 on every tested shell.')
    check_heat_probes(shells)
    check_randomized_theta()


if __name__ == '__main__':
    main()
