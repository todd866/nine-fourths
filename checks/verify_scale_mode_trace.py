"""Enclose finite even-jet traces, then test both full Weil forms.

Rates come from the action on even derivatives at zero under half-density
dilation. The contact constant uses the standard real Fourier normalization.
The full computation reads prime weights solely from the two sector lists.
All reported inequalities use mpmath interval arithmetic.
"""

from mpmath import iv
from verify_weil_record_primes import (
    archimedean, gap, pole_terms, prime_side, width, zero_lag,
)


def rate(j, parity=0):
    return 2 * j + parity + iv.mpf(1) / 2


def contact():
    return -iv.euler - iv.pi / 2 - 3 * iv.log(2) - iv.log(iv.pi)


def inverse_cube_tail(modes, parity=0):
    # 2 sum_{j >= modes} r_j^-3 <= first term plus the integral from modes.
    first = rate(modes, parity)
    return 2 / first**3 + 1 / (2 * first**2)


def phase_density(frequency, modes, parity=0):
    t2 = iv.mpf(frequency)**2
    total = contact() + parity * iv.pi
    for j in range(modes):
        r = rate(j, parity)
        total += 2 * t2 / (r * (r**2 + t2))
    return total + iv.mpf([0, (t2 * inverse_cube_tail(modes, parity)).b])


def jet_trace(delay, modes=512):
    # For f=h-h(.−D), the centered and translated cubic autocorrelation splines
    # have disjoint supports. Integrate g(0)-g(u) on u>0 against exp(-r*u).
    assert delay > 4 * width
    total = contact() * zero_lag
    for j in range(modes):
        r = rate(j)
        x = iv.exp(-r * width)
        center = 4 / (width * r**3) - 2 * (3 - 4*x + x**2) / (width**2 * r**4)
        delayed = iv.exp(-r * (delay - 2*width)) * (1-x)**4 / (width**2 * r**4)
        total += 2 * (center + delayed)
    derivative_energy = 4 / width
    return total + iv.mpf([0, (derivative_energy * inverse_cube_tail(modes)).b])


def theta(x, cutoff=320):
    # Sum over the integer lattice. Bound both omitted Gaussian tails by a
    # geometric series whose ratio is the first omitted consecutive-term ratio.
    a = iv.pi * x**2
    core = 1 + 2 * sum(iv.exp(-a * n**2) for n in range(1, cutoff+1))
    tail = 2 * iv.exp(-a * (cutoff+1)**2) / (-iv.expm1(-a * (2*cutoff+3)))
    return core + iv.mpf([0, tail.b])


def lattice_check():
    x = iv.mpf(2)
    sectors = [(1, 1), (16, 10), (256, 16)]

    def gaussian_record(y, reference):
        return sum(d * theta(r * y / reference) for r, d in sectors)

    bare_error = abs(theta(x) - theta(1/x) / x)
    centered_error = abs(gaussian_record(x, 16) - gaussian_record(1/x, 16) / x)
    uncentered_error = abs(gaussian_record(x, 1) - gaussian_record(1/x, 1) / x)
    assert bare_error < iv.mpf('1e-28') and centered_error < iv.mpf('1e-28')
    assert uncentered_error > 10
    print('Gaussian scale inversion passed for ordinary and centered 27-state lattice sums.')


def main():
    # Independent computations meet only in the final interval comparison.
    from verify_scale_trace_zeros import added, load_ordinates, ordinary as from_zeros
    ordinates = load_ordinates()
    lattice_check()
    for t in (iv.mpf(1) / 2, iv.mpf(2)):
        # Reflection of the digamma function fixes this odd/even difference.
        measured = phase_density(t, 512, parity=1) - phase_density(t, 512)
        expected = 2 * iv.pi / (iv.exp(iv.pi*t) + iv.exp(-iv.pi*t))
        assert measured.a < expected and expected < measured.b
    print('Odd/even phase difference agrees with digamma reflection.')
    for t in (16, 64, 256):
        rho = phase_density(t, modes=16*t)
        main_term = iv.log(t / (2*iv.pi))
        assert abs(rho - main_term) < iv.mpf('0.002')
        count = sum(rate(j) <= t for j in range(t))
        print(f'T={t}, even rates no greater than T: {count}, phase derivative: {rho}')

    ordinary_sectors = [1]
    dressed_sectors = [1] + [16] * 10 + [256] * 16
    conductor = 2 * gap * zero_lag
    for k in (1, 2):
        delay = k * gap
        local = jet_trace(delay)
        poles = pole_terms(delay)
        ordinary = local + poles + prime_side(ordinary_sectors, delay)
        dressed = local + poles + prime_side(dressed_sectors, delay) + conductor
        assert abs(ordinary - dressed) > 1
        assert abs(ordinary - local) > iv.mpf('0.01')
        assert abs(dressed - local) > iv.mpf('0.01')
        # With width 1/5, the only changed positive-lag term is at n=16^k.
        # g(k*L)=-2w/3 and g(0)=4w/3. These predictions use the geometric
        # local factor; prime_side independently uses the Dirichlet recursion.
        hat_energy = 2 * width / 3
        contrast = (4 + 2 * (-1)**(k-1) * (2**k + iv.mpf(2)**(-k))) * gap * hat_energy
        assert abs((dressed - ordinary) - contrast) < iv.mpf('0.00002')
        if k == 2:
            real_place_integral = archimedean()
            assert real_place_integral.a < local.a and local.b < real_place_integral.b
            assert iv.mpf('0.080') < ordinary and ordinary < iv.mpf('0.092')
            assert iv.mpf('-1.584') < dressed and dressed < iv.mpf('-1.571')
        zero_ordinary = from_zeros(ordinates, delay)
        zero_dressed = zero_ordinary + added(k)
        assert zero_ordinary.a < ordinary.a and ordinary.b < zero_ordinary.b
        assert zero_dressed.a < dressed.a and dressed.b < zero_dressed.b
        print(f'delay={k} log 16 (both full intervals contained in independent zero bounds)')
        print('  real-place trace plus contact:', local)
        print('  real-place trace plus both poles:', local + poles)
        print('  ordinary complete form:', ordinary)
        print('  27-state complete form:', dressed)
        print('  exact predicted difference:', contrast)


if __name__ == '__main__':
    main()
