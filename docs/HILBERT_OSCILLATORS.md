# What an oscillator record retains

Two preparations can give the same reading and move in opposite directions.
This is the simplest test of what a low-dimensional record has lost. Start
with the [fluid theorem](../lean/mathlib/Unification/HilbertHydrodynamics.lean)
and the [return theorem](../lean/mathlib/Unification/HilbertHydrodynamics/FieldReturn.lean).
All the declarations here are in the namespace `HilbertSpine`.

## One field, two measurements

The model specifies a periodic three-dimensional domain and the Hilbert
sum of complex three-component Fourier coefficients. The physical
subspace has conjugate symmetry and zero divergence. These choices fix
the spatial dimension, notion of derivative and observation basis.

* A shared phase reference encodes a coefficient \(z\) in the outer
  product of the normalized vector \((1,z)\). Dividing the lower-left
  entry by the upper-left entry recovers \(z\). This uses exact entries.
* A second protocol measures a closed Fourier triad. A linear and a
  quadratic channel acquire the same phase under translation. Their
  cross term retains the signed transfer without an external reference.
  The [balance law](../lean/mathlib/Unification/HilbertHydrodynamics/FilteredBalance.lean)
  relates this to the time derivative of resolved energy at a snapshot.

The theorem `nine_fourths` uses the first protocol. Reconstruction and
fixed-scale flux converge together. With the supplied balance
\(RK^{2/3}=K^2\) at the positive cutoff, the count divided by
\(R^{9/4}\) tends to 24. This is a count of exact records under a specified
cutoff law. Neither the cutoff law nor an experimental bit budget follows
from the Hilbert norm.

## Two different infinite limits

For a fixed square-summable field, independent rotations at log-prime
frequencies have arbitrarily late returns in norm. One sequence of times
works for every fixed field. Any detector continuous at its initial
state recovers its initial reading along that sequence. A small average
return probability is compatible with these recurrences.

[Bath](../lean/mathlib/Unification/HilbertHydrodynamics/Bath.lean) also
changes the state with the cutoff. Put equal weights on the integers
\(1,\ldots,N\), whose logarithms are sums of prime logarithms. Remove
the common phase from \(\log N\). For fixed time, the limiting overlap is
\[
 A(t)=\int_0^1 x^{-it}\,dx=\frac{1}{1-it},\qquad
 P(t)=|A(t)|^2=\frac{1}{1+t^2}.
\]
The distribution of centered frequencies is now continuous. This
observable is a survival probability. Calling it an energy would require
an energy operator. A threshold at half power jumps at \(t=\pm1\), yet the
record remains symmetric in time. Knowing \(P=1/2\) leaves two possible
slopes, \(\pm1/2\). Measuring the missing quadrature \(Q=\operatorname{Im}A\)
resolves the ambiguity via \(P'=-2PQ\). The preparation still matters.

## Three tests of physical interpretation

1. **Transfer.** [Encounter](../lean/mathlib/Unification/HilbertHydrodynamics/Encounter.lean)
   supplies a smooth coupling. At the same coherence and energy the two
   choices of relative phase give opposite currents. Inertia can also
   carry a conservative rotor out of alignment.
2. **Gravity.** [PhaseGeometry](../lean/mathlib/Unification/HilbertHydrodynamics/PhaseGeometry.lean)
   realizes an assigned cosine potential through an auxiliary geodesic
   metric. [TidalProbe](../lean/mathlib/Unification/HilbertHydrodynamics/TidalProbe.lean)
   tests relative acceleration. With identical linear probes for motion
   and response, a convergent sum of restoring terms cannot give the
   radial stretch of a positive point mass. One opposed and two aligned
   axes can fit its three local slopes if the directions and strength
   \(GM/r^3\) are supplied. This leaves the spatial source law open.
3. **Singularities.** [Hidden](../lean/mathlib/Unification/HilbertHydrodynamics/Hidden.lean)
   gives fixed-energy snapshots invisible to a fixed Fourier cut, with
   arbitrarily large gradients. They do not constitute a fluid trajectory.
   [CycleVariation](../lean/mathlib/Unification/HilbertHydrodynamics/CycleVariation.lean)
   takes a scalar differential inequality and an upper rate as explicit
   hypotheses. It bounds variation during each shrinking time interval.
   The result supplies no singular solution.

## Reproduce

Build the aggregate `Unification` in `lean/mathlib` with Lake. For the
independent numerical controls run
`python3 -B checks/verify_prime_encounters.py` from the repository root.
These finite examples check signs, scale and normalization. The proof
of recurrence uses compactness and summable tails, beyond any finite run.
