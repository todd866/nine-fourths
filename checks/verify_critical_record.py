"""Compare the Gibbs critical-limit norm and both complete Weil forms on one probe.

Uses the same pulse shape, centering, Fourier convention, and interval arithmetic
as verify_weil_record_primes. No global zero hypothesis or zero tables enter.
"""

from mpmath import iv
from verify_weil_record_primes import (
    archimedean, gap, hat_overlap, pole_terms, prime_side, shift, width, zero_lag,
)


def real_kernel(u):
    return 1 / (1 + u**2)


def critical_norm():
    # Re 1/(1+i*t) is even. Shift each of the three autocorrelation lobes
    # to zero and integrate over the support of the single-hat overlap.
    n = 1024
    step = 4 * width / n
    total = iv.mpf(0)
    for k in range(n):
        left = -2 * width + k * step
        right = -2 * width + (k + 1) * step
        u = iv.mpf([left.a, right.b])
        kernel = 2 * real_kernel(u) - real_kernel(u + shift) - real_kernel(u - shift)
        total += step * hat_overlap(u) * kernel
    return total


def narrow_probe_bound():
    # Unit-area triangular pulse plus two translates that annihilate both poles.
    halfwidth = iv.mpf(2)**-16
    a = iv.log(iv.mpf(3) / 2)
    end = a / 2
    c = 1 / (iv.exp(a / 2) + iv.exp(-a / 2))
    zero = (1 + 2 * c**2) * 2 / (3 * halfwidth)
    assert 2 * halfwidth < end
    # The autocorrelation is supported in radius 2w of 0, ±a, ±2a.
    # No positive component contains log(n), n >= 2.
    assert a + 2 * halfwidth < iv.log(2)
    assert iv.log(2) < 2 * a - 2 * halfwidth and 2 * a + 2 * halfwidth < iv.log(3)
    # The integrand left after the digamma constant is nonnegative everywhere.
    # On [2w, a/2] the autocorrelation vanishes, and the kernel is >= exp(-a/4)/u.
    constant = -iv.euler - iv.pi / 2 - 3 * iv.log(2) - iv.log(iv.pi)
    weil_lower = zero * (constant + iv.exp(-end / 2) * iv.log(end / (2 * halfwidth)))
    unit_vector_upper = (1 + 2 * c)**2
    assert weil_lower > 160000 and unit_vector_upper < 4
    print('Pole-annihilating narrow probe: ordinary Weil form > 160000;')
    print('  squared norm from any one normalized clock vector < 4.')


def main():
    norm = critical_norm()
    fourier_upper = 2 * width**2 * shift**2 / (1 + shift**2)
    assert iv.mpf('0.076') < norm and norm < iv.mpf('0.077')
    assert norm < fourier_upper and fourier_upper < 2 * width**2

    common = pole_terms() + archimedean()
    ordinary = common + prime_side([1])
    full = common + 2 * gap * zero_lag + prime_side([1] + [16] * 10 + [256] * 16)
    assert iv.mpf('0.080') < ordinary and ordinary < iv.mpf('0.092')
    assert iv.mpf('-1.584') < full and full < iv.mpf('-1.571')
    assert full < 0 < norm and norm < ordinary
    print('Same normalized limiting Gibbs kernel in both models:', norm)
    print('Analytic upper bound for its squared norm:', fourier_upper)
    print('Ordinary complete Weil form:', ordinary)
    print('27-state complete Weil form:', full)
    narrow_probe_bound()


if __name__ == '__main__':
    main()
