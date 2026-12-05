"""Rational bounds for one compact smooth Weil probe, for zeta and zeta*A.

Write L=log(16), t0=pi/L, z=(rho-1/2)/i and w=z-t0. With the Fourier
convention G(z)=integral g(u) exp(-izu)du, use

    G(z) = w sinc(w)^6 B(w) (17 + 8 cos(Lw))/27.

Here sinc(w)=sin(w)/w and B is the transform of the probability density
proportional to exp(-1/(1-100u^2)) on |u|<1/10, extended by zero.
Convolve this bump with six uniform [-1,1] densities, apply (1/i)d/du, take
three translates (the cosine multiplier), and modulate by exp(i*t0*u).
This realizes G as the transform of a smooth function supported on
[-6.1-L,6.1+L]. The filter
vanishes at z=±i/2 since cosh(L/2)=17/8. G is real on the real axis, so
the zero-side form sum G(z)*conj(G(conj(z))) is exactly sum G(z)^2.
Reflection rho -> 1-conj(rho) pairs z with conj(z), so the sum is real.
With the pole terms zero, this zero-side sign is the negative of the sum
of local terms in Connes and Consani, eqs. (1)–(4) and Appendix A:
https://arxiv.org/html/2006.13771 .

The completed control is xi(s)*16^(s-1/2)*A(s). Its extra factor equals
16^(s-1/2)+5/2+16^(1/2-s), invariant under s -> 1-s. The exponential
has no zeros. For A=(1+2*16^(-s))(1+8*16^(-s)) the added points are
w=2*k*t0 ± i/4 for all integers k. The cosine multiplier is exactly 1
at each. At k=0, B(i/4)>=1 by evenness and sinc(i/4)>=1, so each of
the two squares is <= -1/16. Away from this pair, bound all terms:
|sin(x+iy)|<=cosh(y) and |B(x+iy)|<=exp(|y|/10).

For the zeta part use the log derivative of the Hadamard product of xi
at 1 and 0. Its difference gives sum Re(1/rho+1/(1-rho)) =
2+EulerGamma-log(4*pi). Each summand is at least 1/(1+t^2) for t=Im(rho):
it equals beta/(beta^2+t^2)+(1-beta)/((1-beta)^2+t^2). This identity
follows from xi'(1)/xi(1)=-xi'(0)/xi(0)=1+(gamma-log(4*pi))/2.
See https://doi.org/10.1006/jnth.1999.2392 for the zero sum lambda_1.
The negative bound uses neither the Riemann hypothesis nor a zero table.

For a strict positive bound for ordinary zeta on this same probe we
also use two published finite results. The first ordinate is in
(14.1,14.2), and all zeros of height <=10000 are on the critical line.
https://flintlib.org/doc/tutorials/numerics/zeta.html (certified interval)
and https://arxiv.org/abs/2004.09765 (verified height).
The remaining infinite tail is bounded here without any assumption on
its real parts. The code checks the rational estimates using these inputs.
These forms probe the analytically continued partition functions. A physical
identification would also require an observable realizing the arithmetic form.
"""

from fractions import Fraction as F


def log_lower(n):
    """Positive partial sum of log(n)=2*atanh((n-1)/(n+1))."""
    y = F(n - 1, n + 1)
    return 2 * sum(y**k / k for k in range(1, 24, 2))


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled to check the bounds.")
    # cosh(L/4)=(2+1/2)/2 and cosh(L/2)=(4+1/4)/2.
    assert 17 + 8 * F(5, 4) == 27
    assert 17 - 8 * F(17, 8) == 0
    # Classical Archimedean bounds 25/8 < pi < 22/7, and 2/3 < log 2
    # < 3/4 (atanh series and its geometric majorant), give 1 < t0 < 5/4.
    assert F(25, 8) > 4 * F(3, 4)
    assert F(22, 7) < F(5, 4) * 4 * F(2, 3)
    # gamma < H_128-log(128), and 512*pi > 1600 = 2^6 * 5^2.
    harmonic = sum(F(1, n) for n in range(1, 129))
    mass = F(1, 16)
    assert 2 + harmonic - 6 * log_lower(2) - 2 * log_lower(5) < mass

    # Thus |t|>sqrt(15)>15/4, and x=|t-t0|>5/2. Since |t|<x+5/4,
    # (1+t^2)/x^2 < (2/5)^2+(3/2)^2 < 3.
    assert F(15, 4)**2 < 15 and F(2, 5)**2 + F(3, 2)**2 < 3
    # exp(u)<=1/(1-u) and cosh(u)<=1/(1-u^2/2) for the u used here.
    bump_squared = F(10, 9)   # exp(2*0.5/10)
    strip_cosh = F(8, 7)      # cosh(1/2)
    local_cosh = F(32, 31)    # cosh(1/4)
    strip_filter = F(34, 27)  # (17 + 8*cosh(L/2))/27
    strip_bound = bump_squared * strip_cosh**12 * strip_filter**2
    # |G(z)^2| <= strip_bound / x^10. Remove x^-2 using the mass.
    zeta_abs = 3 * strip_bound * mass / F(5, 2)**8
    # For k != 0 there are four terms per |k|, x=2*|k|*t0>2*|k|.
    # Sum k^-10 <= 1+integral_1^infinity x^-10 dx.
    local_tail = 4 * bump_squared * local_cosh**12 * F(10, 9) / 2**10
    modified_upper = -F(1, 8) + local_tail + zeta_abs
    assert modified_upper < -F(1168, 10000)

    # At 14.1<t<14.2, 12.85<x<13.2. From the same pi bounds,
    # 1/4 < v=x-4*pi < 1, so sin(x)=sin(v)>=v-v^3/6>=5*v/6>1/5.
    assert F(141, 10) - F(5, 4) - 4 * F(22, 7) > F(1, 4)
    assert F(142, 10) - 1 - 4 * F(25, 8) < 1
    assert F(5, 6) * F(1, 4) > F(1, 5)
    # B(x)>=1-(13.2/10)^2/2>1/8, and the real cosine filter is >=1/3.
    assert 1 - F(132, 100)**2 / 2 > F(1, 8)
    first_square = F(1, 5)**12 * F(1, 8)**2 * F(1, 3)**2 / 14**10
    # All other low zeros give nonnegative squares. Above height 10000
    # use the same mass bound, with x>10000-5/4 instead of x>5/2.
    high_tail = 3 * strip_bound * mass / (10000 - F(5, 4))**8
    zeta_lower = first_square - high_tail
    assert zeta_lower > F(1, 10**25)

    assert zeta_abs < F(11, 10000)
    print("Certified bounds (decimal endpoints below rounded outward):")
    print("  ordinary zeta:           1e-25 < Q < 0.0011")
    print("  modified zeta:                  Q < -0.1168")
    print("Rational majorants (shown to six significant digits):")
    print(f"  entire zeta sum, absolute: {float(zeta_abs):.6g}")
    print(f"  other spectator zeros:     {float(local_tail):.6g}")
    print(f"  full modified upper bound: {float(modified_upper):.6g}")


if __name__ == "__main__":
    main()
