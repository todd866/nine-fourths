# A gravitational potential from spatial phases

Attraction and stretching can coexist. Two falling bodies may both
accelerate towards a source while the nearer one accelerates more. This
is a test that a sum of purely restoring responses fails in [the radial test](../lean/mathlib/Unification/HilbertHydrodynamics/TidalProbe.lean).
[PhasePotential](../lean/mathlib/Unification/HilbertHydrodynamics/PhasePotential.lean) gives a positive example
where different phases have different signs of curvature.

Choose a spatial separation \(r\), a core width \(a>0\), and an oscillator
phase \(2srx\). Neither \(s\) nor \(x\) is a time variable. Let \(x\)
have density \(e^{-x^2}/\sqrt{\pi}\). Its phase average and the second
scale integral are
\[
 C_s(r)=\operatorname{Re}\mathbb E_x e^{2isrx}=e^{-s^2r^2},\qquad
 K_a(r)=\int_{\mathbb R} C_s(r)e^{-a^2s^2}\frac{ds}{\sqrt\pi}
       =\frac{1}{\sqrt{a^2+r^2}}.
\]
The second measure has mass \(1/a\). Each unit phase is a function of
the two labels in the resulting \(L^2\) space, with squared norm \(1/a\).
The real part of the inner product of the functions at two positions
is the displayed kernel. For a spatial vector use three independent
Gaussian coordinates at the same scale. The product of the three
one-coordinate averages depends only on the Euclidean distance by
`isotropic`. The formal calculation evaluates the iterated integrals
and the product identity. The function-space interpretation uses the
usual integral inner product.

Now assign a source of mass \(M\) and potential per unit probe mass
\(\Phi=-GM K_a\). This is the
[Plummer model](https://galaxiesbook.org/chapters/I-01.-Gravitation_4-Examples-of-spherical-potentials.html).
For \(r>0\), write \(g=-\Phi'\) for the signed radial acceleration. The
calculation gives
\[
 g=-\frac{GMr}{(a^2+r^2)^{3/2}},\qquad
 g'=\frac{GM(2r^2-a^2)}{(a^2+r^2)^{5/2}},\qquad
 g'+2g/r=-\frac{3GMa^2}{(a^2+r^2)^{5/2}} .
\]
For positive \(GM\), the force is inward throughout. The radial tide
changes from compression to stretching at \(r=a/\sqrt2\). The theorem
`needs_stretch` applies the earlier sign test beyond this radius.
The last equation is the three-dimensional radial Poisson relation
with density \(3Ma^2/[4\pi(a^2+r^2)^{5/2}]\). The force tends to
\(-GM/r^2\) at each fixed positive radius as \(a\to0^+\). The feature
norm diverges in the same limit. There is no normalizable point at
\(a=0\) in this construction, and no distributional calculation at the
origin is claimed.

This recovers a known Newtonian model **given** a continuous spatial
spectrum, a choice of distance and a universal negative coupling. It
does not derive those choices from the independent log-prime clocks.
The [numerical control](../checks/phase_potential_control.py) integrates the raw
phases and their derivatives. At \(GM=a=r=1\) it gives inward acceleration
\(-0.353553\) and positive radial slope \(0.176777\).

See also the [overview of the oscillator results](HILBERT_OSCILLATORS.md).
