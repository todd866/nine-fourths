"""Locate zeros from an upward count record and certify their multiplicity.

A coarse numerical scan only proposes disks. The proof for each reported disk
uses interval Euler–Maclaurin arithmetic, the measured bound for the causal
record, Cauchy estimates and Rouché. No table of zeros, zeta implementation
or gamma routine enters either step. Requires mpmath and Python 3.
"""

from cmath import exp
from functools import cache
from math import factorial, log
from mpmath import iv

if not __debug__:
    raise SystemExit("Run the certificate with assertions enabled")

iv.dps = 40
BERNOULLI = ((1, 6), (-1, 30), (1, 42), (-1, 30), (5, 66),
             (-691, 2730), (7, 6), (-3617, 510), (43867, 798))
CUTOFF = 64
BARE = ((1, 1),)
CONTROL = ((1, 1), (16, 10), (256, 16))


@cache
def log_int(n, certified):
    return iv.log(n) if certified else log(n)


def transform(s, sectors, certified):
    """Laplace transform of C(exp u)/2 − C(exp u/2) for the specified counts."""
    exponential = iv.exp if certified else exp
    one = iv.mpf(1) if certified else 1.0
    log_n = log_int(CUTOFF, certified)
    n_to_minus_s = exponential(-s * log_n)
    base = sum(exponential(-s * log_int(j, certified)) for j in range(1, CUTOFF))
    base += n_to_minus_s * (CUTOFF / (s - 1) + one / 2)
    rising = 1
    for j, (p, q) in enumerate(BERNOULLI, start=1):
        order = 2 * j
        if j > 1:
            rising *= s + order - 3
        rising *= s + order - 2
        base += (one * p / (q * factorial(order)) * rising * n_to_minus_s
                 / CUTOFF**(order - 1))
    if certified:
        # Integral remainder bounded using sup |B_{2j}(x)|/(2j)! <= 4/(2pi)^(2j).
        power = len(BERNOULLI) * 2
        bound = (4 * abs(rising * (s + power - 1)) / (2*iv.pi)**power
                 * iv.exp((1 - s.real - power) * log_n) / (s.real + power - 1))
        err = iv.mpf([-bound.b, bound.b])
        base += iv.mpc(err, err)
    detector = (one/2 - exponential(-s * log_int(2, certified))) / s
    sectors_transform = sum(a * exponential(-s * log_int(r, certified)) for r, a in sectors)
    return detector * sectors_transform * base


def proposals(sectors, max_height):
    """Blind secant starts on a fixed grid. Completeness of this search is not assumed."""
    out = set()
    for height in range(1, max_height+1, 2):
        for real in (0.2, 0.5, 0.8):
            a = complex(real, height)
            b = a + 0.04 + 0.03j
            fa = transform(a, sectors, False)
            for _ in range(32):
                fb = transform(b, sectors, False)
                if abs(fb) < 1e-13:
                    if 0.1 < b.real < 0.9 and 0.1 < b.imag < max_height:
                        out.add((f'{b.real:.10f}', f'{b.imag:.10f}'))
                    break
                if abs(fb-fa) < 1e-19:
                    break
                step = fb * (b-a) / (fb-fa)
                if abs(step) > 2:
                    step *= 2 / abs(step)
                a, fa, b = b, fb, b-step
                if not (-0.5 < b.real < 1.5 and 0 < b.imag < max_height+1):
                    break
    return sorted(out, key=lambda c: (float(c[1]), float(c[0])))


def certify(center, sectors):
    """An interval proof that Phi winds once on the circle about center."""
    c = iv.mpc(*center)
    radius = iv.mpf('0.000001')
    outer = iv.mpf('0.1')
    step = iv.mpf('0.00000001')
    assert c.real > outer and c.real + outer < 1
    # The base count comparison takes values 0 and 1/2. Dressing is a sum
    # of its delayed copies. Its Laplace transform throughout this larger
    # disk is bounded by integral_0^infty bound * exp(-(Re c - outer)u) du.
    bound = sum(a for _, a in sectors) / (2*(c.real - outer))
    value = transform(c, sectors, True)
    difference = (transform(c + step, sectors, True) - value)/step
    slope = abs(difference) - bound * step / (outer**2 * (1-step/outer))
    remainder = bound * (radius/outer)**2 / (1-radius/outer)
    # On this circle the linear Taylor term strictly dominates its constant
    # and all higher terms. Hence exactly one zero counted with multiplicity.
    assert (abs(value) + remainder).b < (slope * radius).a
    print(f'  {center[0]} + {center[1]}i, radius 1e-6, winding = 1')


def check_direct_signal():
    # Integrate the actual two-cutoff step record to log(N). Each microscopic
    # sector gives a delayed copy of an odd-rank signal of height 1/2.
    nmax = 512
    s = iv.mpc('0.8', '1.2')
    for sectors in (BARE, CONTROL):
        def count(n):
            return sum(a*(n//r) for r, a in sectors)
        partial = iv.mpc(0)
        previous = iv.mpc(1)
        for n in range(1, nmax):
            following = iv.exp(-s * log_int(n+1, True))
            signal = iv.mpf(count(n))/2 - count(n//2)
            partial += signal*(previous-following)/s
            previous = following
        tail = sum(a for _, a in sectors)*iv.exp(-s.real*log_int(nmax, True))/(2*s.real)
        assert abs(transform(s, sectors, True)-partial).b < tail.a


def main():
    check_direct_signal()
    for sectors, height, expected in [(BARE, 18, 1), (CONTROL, 2, 2)]:
        centers = proposals(sectors, height)
        assert len(centers) == expected
        print('Bare count' if sectors == BARE else '27-state microscopic count')
        for center in centers:
            certify(center, sectors)
        if sectors == CONTROL:
            left, right = sorted(float(c[0]) for c in centers)
            assert left < 0.26 and 0.74 < right


if __name__ == '__main__':
    main()
