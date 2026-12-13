# When does the finite potential predict the force?

Consider a probe at radius \(r>0\), a positive coupling \(\mu=GM\) and
a core width \(a>0\). Give equal weight to the prime factorizations of
all integers from 1 to \(N\), including composites. The [occupation sum](../lean/mathlib/Unification/HilbertHydrodynamics/Bath.lean)
and its candidate potential are
\[
 Z_N(t)=\frac1N\sum_{j=1}^N e^{-it\log(j/N)},\quad
 V_{N,a}(r)=-\frac{\mu}{a}|Z_N(r/a)|,\qquad
 F_{N,a}(r)=-\frac{dV_{N,a}}{dr}.
\]

A finite force is defined here wherever the potential is differentiable.
At a nonzero amplitude it is
\[
 F_{N,a}(r)=\frac{\mu}{a^2}
 \frac{\operatorname{Re}(\overline{Z_N}Z_N')}{|Z_N|}\Big|_{t=r/a}.
\]
A common phase, even one that varies with radius, cancels in \(V_{N,a}\).
This also removes the need for a separate signed channel. The
[earlier quadrature formula](PRIME_BATH_GRAVITY.md) needs a common phase
reference and can disagree at finite \(N\).

## Where the potential comes from

[PhaseMinimum](../lean/mathlib/Unification/HilbertHydrodynamics/PhaseMinimum.lean)
uses the same [cosine interaction](../lean/mathlib/Unification/HilbertHydrodynamics/PhaseGeometry.lean)
as the single rotor. Introduce **one shared adjustable angle** \(\theta\).
At fixed radius write \(\phi_j=-(r/a)\log(j/N)\) and \(K=\mu/a\).
Couple this angle equally to the \(N\) occupied levels, averaging the
energies \(K(1-\cos(\theta+\phi_j))\). Subtract the constant \(K\) to set
the zero of energy. For \(N\ge1\) the result is
\[
 E(\theta)=-\frac K N\sum_j\cos(\theta+\phi_j)
           =-K\operatorname{Re}(e^{i\theta}Z_N).
\]
At \(\theta=q-\arg Z_N\) the entire energy landscape reduces to
\[
 E(\theta)= -K|Z_N|+K|Z_N|(1-\cos q).
\]
The minimum over the shared angle is exactly \(V_{N,a}\).
Every angle minimizes it at zero coherence. At a nonzero amplitude
the preferred angle cancels the phase of the sum. The individual levels
can remain far apart. The effective rotor's stiffness \(K|Z_N|\) also
equals the transverse curvature of the auxiliary metric at alignment.
This curvature concerns the adjustable angle.

The coupling pattern matters. Giving each level an independently adjustable
angle would let every term attain its minimum, making the energy independent
of radius. Coupling every pair to one another as in
[AlignmentArrow](../lean/mathlib/Unification/AlignmentArrow.lean)
produces a term proportional to the **squared** coherence. A single shared
angle gives the first power needed for this gravitational profile.

This is static energy minimization. It leaves open why a physical system
would track the minimum, where any relaxation energy would go and why a
radial lag \(r/a\) with \(K=GM/a\) would be selected.

## What Lean checks

[PrimeForce](../lean/mathlib/Unification/HilbertHydrodynamics/PrimeForce.lean)
differentiates the finite potential before taking a limit. The ceiling
grid \(q_N(x)=\lceil Nx\rceil/N\) on \(0<x\le1\) gives an exact integral
representation of the finite sum. Since \(x\le q_N(x)\le1\), the derivative
of every integrand is bounded in magnitude by \(-\log x\), whose integral
is one. This justifies differentiation under the integral and convergence
of the derivatives by domination. The limiting amplitude \(Z(t)=(1-it)^{-1}\)
never vanishes at finite lag, so taking a modulus is eventually safe.

* For fixed \(a>0\), along **every** \(N_k\to\infty,\ r_k\to r\),
  the potential is eventually differentiable at \(r_k\) and
  \(F_{N_k,a}(r_k)\to-\mu r/(a^2+r^2)^{3/2}\).
* For fixed \(r>0,\ \mu>0\), there is a \(c>0\) such that **every
  sufficiently large** \(N\) admits arbitrarily small widths \(a>0\)
  where the potential is differentiable and \(F_{N,a}(r)>c/a^2\).
  A finite sum can revisit a negative lag at arbitrarily large positive
  lags, including the derivative. Choosing \(a=r/t\) puts that return
  at the probe. Neither exact synchronization nor a zero of the amplitude
  is needed.
* [PrimeSpine](../lean/mathlib/Unification/HilbertHydrodynamics/PrimeSpine.lean)
  uses the capstone's own coupling, mass and potential. Its theorem
  `from_alignment` starts from the minimum energy above. Under
  [SpinePremises](../lean/mathlib/Unification/Spine.lean), taking the cutoff
  limit first and then \(a\downarrow0\) recovers the capstone's exterior
  acceleration at fixed \(r>0\). A positive fixed width gives a strictly
  weaker inward force after the cutoff limit. The adverse widths above
  give the opposite sign to the capstone.

## A sufficient joint limit by hand

This quantitative argument is separate from the Lean theorems. It gives
a useful way to increase resolution while shrinking the core.

Put \(L=-\log x\), \(L_N=-\log q_N(x)\) and \(D_N=(1+\log N)/N\).
The first grid cell contributes exactly \(1/N\) to \(\int_0^1(L-L_N)\,dx\).
Every subsequent cell \(j\) contributes at most
\(\log(j/(j-1))/N\). The logarithms telescope, giving
\(0\le\int_0^1(L-L_N)\,dx\le D_N\).
Using \(|e^{iu}-e^{iv}|\le|u-v|\) gives
\[
 |Z_N-Z|\le |t|D_N,\qquad
 |Z_N'-Z'|\le (1+|t|\log N)D_N.
\]
For the second bound, split the difference of \(L_N e^{itL_N}\) and
\(Le^{itL}\) into the change in phase with coefficient \(L_N\le\log N\)
and the change in coefficient with phase \(e^{itL}\).

If \(|t|D_N\sqrt{1+t^2}<1\), then \(Z_N\ne0\). The unit complex numbers
in the directions of \(Z_N\) and \(Z\) differ by at most
\(2|Z_N-Z|/|Z|\), by the triangle and reverse triangle inequalities.
In the force formula, multiplying this by \(|Z'|=|Z|^2\) costs at most
\(2D_N\) because \(|t||Z|\le1\). Hence for \(t=r/a\),
\[
 \left|F_{N,a}(r)+\frac{\mu r}{(a^2+r^2)^{3/2}}\right|
 \le \frac{|\mu|}{a^2}\left(3+|t|\log N\right)D_N .
\]

On any \(0<r_0\le r\le R<\infty\), taking \(a_N=a_0N^{-\alpha}\)
with \(a_0>0\) and \(0<\alpha<1/3\) eventually passes the nonzero test
and makes this error \(O(N^{3\alpha-1}(1+\log N)^2)\).
The remaining softening error is at most
\(3|\mu|a_N^2/(2r_0^4)\), by the mean value theorem applied to
\((1+u)^{-3/2}\) on \(u\ge0\). Thus the physical derivative converges
uniformly to \(-\mu/r^2\) on each such interval for this schedule.
The exponent \(1/3\) is a sufficient bound. Optimality is open here.

## Numerical check and scope

[The control](../checks/verify_prime_force.py) differentiates the finite sum,
compares central differences and includes the product rule for a varying
common phase. With \(\mu=r=1,\ a=1/17.169\), the force is about \(+56.73\)
at 50 levels. Holding that width fixed and increasing to 500,000 levels
brings the error against the softened prediction \(-0.99493\) below 0.020.
This example illustrates finite resolution. The recurrence theorem provides
the statement for arbitrarily large cutoffs.

This is a representation of a [Plummer potential](https://galaxiesbook.org/chapters/I-01.-Gravitation_4-Examples-of-spherical-potentials.html).
The spatial lag, attractive coupling, interaction pattern and static
equilibration are inputs. The calculation neither selects the prime
spectrum uniquely nor constructs an instance of the capstone's premises.
Here \(N\) counts occupied energy levels. In
[work on the Vlasov–Poisson mean-field limit](https://doi.org/10.1007/s10955-026-03687-y)
it counts interacting particles. Those cutoff exponents concern a different
dynamics and do not justify a width law for these oscillators.
