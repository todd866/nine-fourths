"""Enclose two complete Guinand–Weil forms from sector counts using mpmath.iv.

For the ordinary gas the sector list is (1,). For the comparison gas each
entry is exp(energy) of one ancillary state. See docs/TIME_RECORD_WEIGHTS.md at the tag full-library-2026-12-23 for
the Fourier convention, the archimedean integral, and the completion factor.
Run with Python 3 and mpmath. All bounds checked below use interval arithmetic.
"""

from mpmath import iv

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

iv.dps = 35
width = iv.mpf(1) / 5
gap = iv.log(16)
shift = 2 * gap
zero_lag = 4 * width / 3
limit = 404
assert iv.exp(6) < limit and shift + 2 * width < 6
assert 2 * width < gap


def hat_overlap_at(x):
    """Autocorrelation of a width-one triangular hat at a point x >= 0."""
    if x <= 1:
        return iv.mpf(2) / 3 - x**2 + x**3 / 2
    if x <= 2:
        return (2 - x)**3 / 6
    return iv.mpf(0)


def hat_overlap(u):
    # The cubic spline decreases with distance. Evaluate its two endpoints.
    distance = abs(u) / width
    low = hat_overlap_at(distance.b)
    high = hat_overlap_at(distance.a)
    return width * iv.mpf([low.a, high.b])


def autocorrelation(u, delay=shift):
    return 2 * hat_overlap(u) - hat_overlap(u - delay) - hat_overlap(u + delay)


def archimedean():
    # psi(1/4) - log(pi) is the integral's constant part.
    constant = -iv.euler - iv.pi / 2 - 3 * iv.log(2) - iv.log(iv.pi)
    step = iv.mpf(1) / 512
    # For 0 <= u <= step the integrand is between 0 and
    # 2*u*(1+2*step)/width, by the central spline and exp(2*u)>=1+2*u.
    result = iv.mpf([0, (step**2 * (1 + 2 * step) / width).b])
    for k in range(1, 6 * 512):
        u = iv.mpf([(k * step).a, ((k + 1) * step).b])
        kernel = 2 * iv.exp(-u / 2) / (-iv.expm1(-2 * u))
        result += step * kernel * (zero_lag - autocorrelation(u))
    # Beyond u=6, g(u)=0. Bound the denominator by its endpoint values.
    tail = 4 * zero_lag * iv.exp(-3)
    return constant * zero_lag + result + iv.mpf([tail.a, (tail / (1 - iv.exp(-12))).b])


def pole_terms(delay=shift):
    # The bilateral Laplace transform of a triangular hat at 1/2.
    hat = 4 * (iv.exp(width / 2) + iv.exp(-width / 2) - 2) / width
    return 2 * hat**2 * (2 - iv.exp(delay / 2) - iv.exp(-delay / 2))


def prime_side(sectors, delay=shift):
    assert delay + 2 * width < 6
    multiplicity = [sum(n % a == 0 for a in sectors) for n in range(limit + 1)]
    # Dirichlet convolution with the raw multiplicities gives d(n)*log(n).
    # Removing each proper-divisor contribution leaves the connected weight.
    remaining = [iv.mpf(0)] + [multiplicity[n] * iv.log(n) for n in range(1, limit + 1)]
    total = iv.mpf(0)
    for n in range(2, limit + 1):
        coefficient = remaining[n] / multiplicity[1]
        total -= 2 * coefficient * autocorrelation(iv.log(n), delay) / iv.sqrt(n)
        for multiple in range(2 * n, limit + 1, n):
            remaining[multiple] -= coefficient * multiplicity[multiple // n]
    return total


def main():
    ordinary_primes = prime_side([1])
    dressed_primes = prime_side([1] + [16] * 10 + [256] * 16)
    # The symmetrically completed finite factor is exp((s-1/2)*gap)*A(s).
    conductor = 2 * gap * zero_lag
    base = pole_terms() + archimedean()
    ordinary = base + ordinary_primes
    dressed = base + conductor + dressed_primes
    difference = conductor + dressed_primes - ordinary_primes
    assert (difference + 3 * width * gap).a <= 0 <= (difference + 3 * width * gap).b
    assert iv.mpf('0.080') < ordinary and ordinary < iv.mpf('0.092')
    assert iv.mpf('-1.584') < dressed and dressed < iv.mpf('-1.571')
    print('Ordinary Weil form enclosed in (0.080, 0.092)')
    print('27-state Weil form enclosed in (-1.584, -1.571)')
    print('Difference agrees with -(3/5)*log(16)')
    print('Computed enclosures:', ordinary, dressed)


if __name__ == '__main__':
    main()
