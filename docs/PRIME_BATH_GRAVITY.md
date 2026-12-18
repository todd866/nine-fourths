# One amplitude, two observables

The [prime bath](../lean/mathlib/Unification/HilbertHydrodynamics/Bath.lean)
and the [spatial phase calculation](PHASE_GRAVITY.md) have a common limit.
For a positive core radius \(a\), assign dimensionless phase lag \(t=r/a\)
to spatial separation \(r\). Put equal amplitude weights \(1/N\) in the
overlap sum over integers \(j=1,\ldots,N\). Their occupation energies
are \(\log j=\sum_p v_p(j)\log p\), counting each prime with multiplicity.
Subtract the common reference \(\log N\). The result is
\[
 A_N(t)=\frac1N\sum_{j=1}^N e^{-it\log(j/N)}
 \longrightarrow A(t)=\frac{1}{1-it}.
\]
This changes the preparation with the cutoff. The occupied levels include
composites. A single fixed square-summable vector in a discrete set of
prime modes has arbitrarily late returns.

[PrimePotential.decode](../lean/mathlib/Unification/HilbertHydrodynamics/PrimePotential.lean)
takes a signed readout as well as a magnitude. With \(\mu=GM\),
\[
 -\frac{\mu}{a}|A(r/a)|=-\frac{\mu}{\sqrt{a^2+r^2}},\qquad
 -\frac{\mu}{a^2}|A(r/a)|\operatorname{Im} A(r/a)
 =-\frac{\mu r}{(a^2+r^2)^{3/2}} .
\]
The two finite readouts converge jointly to this pair along any sequence
of cutoffs tending to infinity and separations tending to a finite limit.
The second expression is the negative derivative of the first by
`PhasePotential.attraction`. The imaginary quadrature uses the specified
phase reference. It also distinguishes the two slopes at a fixed survival
probability in `Bath.phase_slope`.

There are two useful checks on interpretation.

* `finite_revival` shows that at each finite positive cutoff the potential
  returns arbitrarily near its central value at arbitrarily large separations.
  Taking the large-distance limit first would fail.
* The finite quadrature readout generally differs from the negative derivative
  of the finite potential. The [independent calculation](../checks/prime_potential_control.py)
  compares them with the limiting expressions. The proof differentiates the
  limiting potential. It makes no exchange of differentiation and limits.

These identities relate two mathematical representations of a known field.
The spatial map, length scale, source mass and common coupling are inputs.
Any spectrum giving the same limiting amplitude passes the same test.
The calculation does not select primes uniquely or identify space with time.
