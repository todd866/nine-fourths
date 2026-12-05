"""Enclose finite-disk oscillator responses using rational arithmetic (Python 3).

A normalized radial eigenfunction is exp(-s/2) L_n(s)/sqrt(pi), s=|x|^2.
For the unit-mass disk of radius R, its dimensionless mode amplitude is
A_n(r) = integral_0^r exp(-s/2) L_n(s) ds / r, r=R^2. Parseval gives
sum_n A_n(r)^2 = 1/r. The point values are A_n(0)=1.
Pass --probe to replay the signed four-mode experiment (requires mpmath).
"""

from argparse import ArgumentParser
from fractions import Fraction as F


def exponential_bracket(x):
    """Alternating Taylor bounds for exp(-x), 0 <= x <= 1."""
    assert 0 <= x <= 1
    term = partial = F(1)
    for k in range(1, 26):
        term *= -x / k
        partial += term
    return partial, partial - term * x / 26


def disk_weights(r, count):
    """Exact intervals for A_n(r)^2 via the Laguerre generating function.

    Summing the defining integral gives (1+t) sum A_n t^n =
    (2/r)[1-exp(-r/2) exp(-rt/(1-t))]. The coefficient of t^n
    in the last exponential is L_n(r)-L_{n-1}(r), with L_{-1}=0.
    Only exp(-r/2) requires enclosure; no measured kernel samples enter.
    """
    exp_low, exp_high = exponential_bracket(r / 2)
    previous, current = F(0), F(1)
    constant, multiplier = F(0), F(0)
    for n in range(count):
        constant = (2 / r if n == 0 else 0) - constant
        multiplier = (2 / r) * (previous - current) - multiplier
        low, high = sorted((constant + multiplier * exp_low,
                            constant + multiplier * exp_high))
        squares = (low**2, high**2)
        yield 0 if low <= 0 <= high else min(squares), max(squares)
        following = ((2 * n + 1 - r) * current - n * previous) / (n + 1)
        previous, current = current, following


def rate(n):
    return 2 * n + F(1, 2)


def mode_response(n, omega):
    a = rate(n)
    return 2 * omega**2 / (a * (a**2 + omega**2))


def point_response(count, omega):
    a = rate(count)
    partial = sum(mode_response(n, omega) for n in range(count))
    # The positive mode tail is bounded by a decreasing sum of 2 omega^2/a_n^3.
    omitted = 2 * omega**2 * (1 / a**3 + 1 / (4 * a**2))
    return partial, partial + omitted


def disk_response(weights, r, omega):
    lower = upper = F(0)
    for n, (weight_lo, weight_hi) in enumerate(weights):
        coefficient = mode_response(n, omega)
        lower += coefficient * weight_lo
        upper += coefficient * weight_hi
    # All radial weights sum to 1/r. Every omitted mode obeys the same bound.
    upper += 2 * omega**2 / (r * rate(len(weights))**3)
    return lower, upper


def sharp_constant(count):
    a = rate(count)
    partial = sum((2 * n + 1) / rate(n)**3 for n in range(count))
    # Integrate (2x+1)/(2x+1/2)^3 from count to infinity, with endpoint error.
    integral = 1 / (2 * a) + 1 / (8 * a**2)
    return partial + integral, partial + integral + (2 * count + 1) / a**3


def format_interval(lower, upper, places=7):
    """Display exact-fraction bounds rounded outwards."""
    scale = 10**places
    def number(n):
        return f"{n // scale}.{n % scale:0{places}d}"
    return f"[{number(lower * scale // 1)}, {number(-(-upper * scale // 1))}]"


def finite_probe_error():
    radius, count = F(1, 64), 128
    # Two disjoint unit-height triangular hats of half-width 1/5.
    derivative_norm_sq = 4 / F(1, 5)
    error = derivative_norm_sq * (9 * radius**2
                                   + 2 / (radius**2 * rate(count)**3))
    # The positive sign has the smaller margin; the approximation lowers
    # both calibrated forms, since both the disk and the radial cut lose response.
    assert 0 < error < F(54, 1000) < F(80, 1000)
    print(f"R=1/64, N=128: two-hat form loss <= {error} ({float(error):.8f}).")


def four_mode_probe():
    """Check finite signed forms directly, without an oscillator tail."""
    from mpmath import iv
    from verify_oscillator_response import psi_quarter, pulse_mode
    from verify_weil_record_primes import gap, pole_terms, prime_side, zero_lag

    def as_interval(value):
        return iv.mpf(value.numerator) / value.denominator

    common = (psi_quarter() - iv.log(iv.pi)) * zero_lag + pole_terms()
    ordinary_primes = prime_side([1])
    control_primes = prime_side([1] + [16] * 10 + [256] * 16) + 2 * gap * zero_lag
    for n, (lo, hi) in enumerate(disk_weights(F(1, 64)**2, 4)):
        weight = iv.mpf([as_interval(lo).a, as_interval(hi).b])
        energy = pulse_mode(n)
        assert energy > 0
        common += weight * energy
        ordinary = common + ordinary_primes
        control = common + control_primes
        assert control < 0
        if n < 3:
            assert ordinary < 0
        if n == 2:
            assert iv.mpf('-.028406') < ordinary and ordinary < iv.mpf('-.028405')
        if n == 3:
            assert iv.mpf('.006065') < ordinary and ordinary < iv.mpf('.006066')
            assert iv.mpf('-1.657489') < control and control < iv.mpf('-1.657487')
        print(f"R=1/64 N={n+1} ordinary={ordinary} control={control}")


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--probe", action="store_true",
                        help="also check the complete signed forms using mpmath")
    options = parser.parse_args()
    count = 128
    c_lo, c_hi = sharp_constant(count)
    assert F("8.3408") < c_lo < c_hi < F("8.3409")
    print(f"Sharp disk coefficient: {format_interval(c_lo, c_hi)}.")
    # Strict interval comparisons use exact fractions. Decimals below are for display.
    for radius in (F(1, 2), F(1, 4), F(1, 8)):
        r = radius**2
        weights = list(disk_weights(r, count))
        assert sum(w[0] for w in weights) <= 1 / r
        assert disk_response(weights, r, F(0)) == (0, 0)
        for omega in (F(1, 8), F(1), F(4)):
            point_lo, point_hi = point_response(count, omega)
            disk_lo, disk_hi = disk_response(weights, r, omega)
            assert 0 < disk_lo <= disk_hi < point_lo
            assert point_hi - disk_lo < c_hi * r * omega**2
            if radius == omega == F(1, 8):
                # This explicit disk rules out the smaller candidate constant 7.8.
                assert (point_lo - disk_hi) > F("7.8") * r * omega**2
            print(f"R={str(radius):>3} omega={str(omega):>3}  "
                  f"disk={format_interval(disk_lo, disk_hi)}  "
                  f"point={format_interval(point_lo, point_hi)}")
    finite_probe_error()
    if options.probe:
        four_mode_probe()


if __name__ == "__main__":
    main()
