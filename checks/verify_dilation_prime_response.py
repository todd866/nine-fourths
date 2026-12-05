"""Compare primitive prime delays read from planar oscillator shells with the prime sum.

Use Python 3 and mpmath. The reference checker supplies the same test pulse
and an independent Dirichlet-convolution calculation. Both sums stop outside
the pulse autocorrelation's support. Neither calculation uses zeta zeros.
"""

from fractions import Fraction
from math import isqrt

from mpmath import iv

from verify_weil_record_primes import autocorrelation, limit, prime_side


def disk_overlap_squared(area):
    """Squared Hellinger affinity of microcanonical position marginals at energy ratio area.

    With V=|x|²/2 and K=|p|²/2 in the plane, radial area elements are
    2*pi*dV and 2*pi*dK. Integrating delta(E-V-K) against dK leaves a
    constant on 0<V<E. Each position density is therefore uniform on a disk
    of area 2*pi*E. Integrating the square roots over the smaller disk gives
    the intersection area divided by the geometric mean of the two areas.
    """
    return Fraction(min(1, area) ** 2, area)


def gaussian_overlap_squared(area):
    """Squared position affinity for canonical ensembles at temperature ratio area.

    In this case V has density exp(-V/T)/T on V >= 0. The integral of the
    geometric mean at temperatures T and area*T is 2*sqrt(area)/(1+area).
    """
    return Fraction(4 * area, (1 + area) ** 2)


def affinity(overlap_squared, area):
    squared = overlap_squared(area)
    return iv.sqrt(iv.mpf(squared.numerator) / squared.denominator)


def prime_powers(maximum):
    """Yield each primitive prime and the scale reached on each repetition."""
    sieve = bytearray([1]) * (maximum + 1)
    for divisor in range(2, isqrt(maximum) + 1):
        if sieve[divisor]:
            for composite in range(divisor**2, maximum + 1, divisor):
                sieve[composite] = 0
    for prime in range(2, maximum + 1):
        if sieve[prime]:
            area = prime
            while area <= maximum:
                yield prime, area
                area *= prime


def prime_delay_response(overlap_squared):
    response = iv.mpf(0)
    for prime, area in prime_powers(limit):
        overlap = affinity(overlap_squared, area)
        # -d/ds of exp(-s*k*log p)/k leaves the primitive length log p.
        response -= 2 * iv.log(prime) * overlap * autocorrelation(iv.log(area))
    return response


def connected_at_six(overlap_squared):
    """Infer b(6) from all six integer returns a(n)=C(log n).

    For A(s)=sum a(n)n^-s, matching coefficients of A*(-A'/A)=-A'
    gives the recursion below. Degeneracies are absent in this readout.
    """
    counts = [None] + [affinity(overlap_squared, n) for n in range(1, 7)]
    connected = [iv.mpf(0)] * 7
    for n in range(2, 7):
        repeats = sum(connected[d] * counts[n // d] for d in range(2, n) if n % d == 0)
        connected[n] = (counts[n] * iv.log(n) - repeats) / counts[1]
    return connected[6]


def verify_shell_gain_channels():
    """Check the branches V(m,r)|n,j> = |m*n,m*j+r> on finite examples.

    The isotropic planar oscillator at unshifted energy n has n states.
    Uniformly mixing the m distinct branches carries its maximally mixed
    state to the maximally mixed state of the shell at m*n. This is a
    specified external channel with an environment of m labels.
    """
    for n in (1, 2, 5):
        for m, k in ((2, 3), (3, 2), (2, 2)):
            images = set()
            for j in range(n):
                for s in range(k):
                    for r in range(m):
                        composed = m * (k * j + s) + r
                        assert composed == (m * k) * j + (m * s + r)
                        images.add(composed)
            assert images == set(range(m * k * n))
            assert Fraction(1, n) * Fraction(1, k) * Fraction(1, m) == Fraction(1, len(images))


def dyadic_coefficient(sector_shifts, exponent):
    """Return b(2^exponent)/log(2) from integer occupation counts alone."""
    counts = [sum(shift <= j for shift in sector_shifts) for j in range(exponent + 1)]
    assert counts[0] == 1
    coefficients = [0]
    for j in range(1, exponent + 1):
        repeats = sum(coefficients[i] * counts[j - i] for i in range(1, j))
        coefficients.append(j * counts[j] - repeats)
    return coefficients[-1]


def main():
    verify_shell_gain_channels()
    # Disk overlaps multiply along nested enlargements. At the same two
    # delays the Gaussian has C(log 2)^2 = 8/9 and C(log 4) = 4/5.
    assert disk_overlap_squared(2) ** 2 == disk_overlap_squared(4) == Fraction(1, 4)
    assert gaussian_overlap_squared(2) == Fraction(8, 9)
    assert gaussian_overlap_squared(4) == Fraction(4, 5) ** 2

    # This second test infers which scales contribute, instead of imposing
    # primitive prime delays on both apertures. At n=6 the connected weight
    # is [a(6)-a(2)*a(3)]*log(6). The Gaussian parenthesis is -sqrt(6)/21.
    assert disk_overlap_squared(6) == disk_overlap_squared(2) * disk_overlap_squared(3)
    disk_six = connected_at_six(disk_overlap_squared)
    gaussian_six = connected_at_six(gaussian_overlap_squared)
    exact_gaussian_six = -iv.sqrt(6) * iv.log(6) / 21
    gaussian_error = gaussian_six - exact_gaussian_six
    assert disk_six.a <= 0 <= disk_six.b and abs(disk_six) < iv.mpf('1e-30')
    assert gaussian_error.a <= 0 <= gaussian_error.b and abs(gaussian_error) < iv.mpf('1e-30')
    assert gaussian_six < 0

    disk = prime_delay_response(disk_overlap_squared)
    gaussian = prime_delay_response(gaussian_overlap_squared)
    reference = prime_side([1])
    difference = disk - reference
    assert difference.a <= 0 <= difference.b and abs(difference) < iv.mpf('1e-28')
    assert 0 < disk and disk.b < gaussian.a

    # At area 256 the same disk overlap is positive for both gases. The
    # modified 27-state trace nevertheless has a negative connected weight.
    assert disk_overlap_squared(256) == Fraction(1, 256)
    assert dyadic_coefficient([0], 8) == 1
    assert dyadic_coefficient([0] + [4] * 10 + [8] * 16, 8) == -271

    print('Ordinary prime contribution, primitive disk delays:', disk)
    print('Ordinary prime contribution, Dirichlet convolution:', reference)
    print('Same prime delays and pulse, canonical Gaussian:', gaussian)
    print('Connected weight at 6 from all integer returns: disk 0, Gaussian', gaussian_six)
    print('b(256)/log(2): ordinary 1, modified -271. Disk overlap: 1/16.')


if __name__ == '__main__':
    main()
