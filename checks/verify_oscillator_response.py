"""Check the oscillator response and replay the ordinary and dressed Weil probes.

Run with Python 3 and mpmath, from any directory. The sibling prime-side checker
supplies only the probe parameters, pole term and connected prime coefficients.
All reported bounds use interval arithmetic, including the truncation errors.
"""

from mpmath import iv

from verify_weil_record_primes import gap, pole_terms, prime_side, shift, width, zero_lag


def rate(index):
    return 2 * index + iv.mpf(1) / 2


def cube_tail(count):
    """Upper bound for sum_{k>=count} 1/a_k^3 by monotone integral comparison."""
    first = rate(count)
    return first**-3 + 1 / (4 * first**2)


def include_positive_tail(partial, bound):
    return partial + iv.mpf([0, bound.b])


def psi_quarter():
    return -iv.euler - iv.pi / 2 - 3 * iv.log(2)


def response(frequency, count):
    square = frequency**2
    total = iv.mpf(0)
    for index in range(count):
        a = rate(index)
        total += 2 * square / (a * (a**2 + square))
    return include_positive_tail(total, 2 * square * cube_tail(count))


def digamma_reference(frequency, steps=256):
    """Independent enclosure of Re psi(1/4+i*frequency/2) - psi(1/4).

    Shift the argument by the digamma recurrence. For Re z > 0, apply the
    trapezoid rule on each unit cell to h(x)=1/(z+x) in the defining limit
    psi(z)=lim_N(log N - sum_{k<N} h(k)). The integrated error is at most
    (1/8) integral |h''(x)| dx <= 1/(8*(Re z)^2). This encloses the error
    of log z - 1/(2z) at the shifted argument without a zero table or a
    complex digamma implementation.
    """
    quarter = iv.mpf(1) / 4
    shifted = quarter + steps
    imag_squared = (frequency / 2) ** 2
    modulus_squared = shifted**2 + imag_squared
    estimate = (iv.log(modulus_squared) - shifted / modulus_squared) / 2
    for index in range(steps):
        re = quarter + index
        estimate -= re / (re**2 + imag_squared)
    bound = 1 / (8 * shifted**2)
    return estimate - psi_quarter() + iv.mpf([-bound.b, bound.b])


def pulse_mode(index):
    """Twice the unilateral Laplace integral of g(0)-g(u) for one mode.

    The pulse is a triangular hat h and its displaced negative copy. For the
    self overlap C, integrating its two cubic pieces gives self_gap below.
    The shifted overlap has Laplace integral exp(-a*shift) times the squared
    bilateral transform of h. Its support lies wholly to the right of zero.
    """
    a = rate(index)
    decay = iv.exp(-a * width)
    denominator = width**2 * a**4
    self_gap = 2 / (width * a**3) - (3 - 4 * decay + decay**2) / denominator
    shifted_overlap = iv.exp(-a * (shift - 2 * width)) * (1 - decay)**4 / denominator
    return 2 * (2 * self_gap + shifted_overlap)


def archimedean_from_modes(count):
    assert shift > 2 * width
    partial = sum((pulse_mode(index) for index in range(count)), iv.mpf(0))
    # Translation by u changes f in L2 by at most u*||f'||_2. The two
    # disjoint triangular hats give ||f'||_2^2=4/width, and the integral of
    # u^2 exp(-a*u) over the positive half-line is 2/a^3.
    remainder = (8 / width) * cube_tail(count)
    return ((psi_quarter() - iv.log(iv.pi)) * zero_lag
            + include_positive_tail(partial, remainder))


def main():
    for value in ("0", "0.5", "5", "50", "200"):
        frequency = iv.mpf(value)
        modes = response(frequency, 2048)
        reference = digamma_reference(frequency)
        assert modes.a <= reference.b and reference.a <= modes.b
        assert modes.delta < iv.mpf("0.002") and reference.delta < iv.mpf("0.000004")
        if value == "0":
            assert modes.a == 0 and modes.b == 0
        print(f"frequency {value}: mode enclosure {modes}, digamma enclosure {reference}")

    arch = archimedean_from_modes(256)
    base = arch + pole_terms()
    ordinary = base + prime_side([1])
    dressed = base + 2 * gap * zero_lag + prime_side([1] + [16] * 10 + [256] * 16)
    assert iv.mpf("0.080") < ordinary and ordinary < iv.mpf("0.092")
    assert iv.mpf("-1.584") < dressed and dressed < iv.mpf("-1.571")
    assert ordinary.delta < iv.mpf("0.00004") and dressed.delta < iv.mpf("0.00004")
    print("Real-place term from oscillator modes:", arch)
    print("Ordinary complete form:", ordinary)
    print("27-state complete form:", dressed)


if __name__ == "__main__":
    main()
