# How far can a local detector predict?

Two preparations of a prime oscillator bath can give the same bright
record for as many samples as we prescribe. Then they can favor opposite
times for the next measurement.
For a fixed detector and a fixed total squared norm, the worst possible
difference between the two preparations’ predicted magnitudes tends to zero
as the shared record grows.

These statements concern possible preparations. A single whole state has
a unique reversible evolution. The comparison requires neither a change in
that evolution nor information arriving from the future.

## An example with eight identical readings

Use the first eleven primes, a detector with amplitude weights $1/p$,
and one sample per full turn of the prime 2 oscillator. The reference
coefficient is 1. The other ten coefficients have total squared norm 1.
The table shows **intensities** rounded to six decimals.

| Preparation | Every sample from 0 to 7 | Sample 8 | Sample 9 |
| --- | ---: | ---: | ---: |
| X | 0.250000 | 0.335157 | 0.250000 |
| Y | 0.250000 | 0.250000 | 0.349216 |

At each earlier step both complex readings are exactly $1/2$. Run
[the control](../checks/verify_prime_readout.py) from the repository root
with `python3 checks/verify_prime_readout.py` to reconstruct the coefficients,
check the energy and measure interpolation errors. It also tests one and four
earlier samples. The proof works for every finite length.

## A fixed detector over all primes

For reference prime $r$, write $D=2\pi/\log r$ and
$z_p=\exp(-iD\log p)$. At sample $k$ the detector reads

$$
R_c(k)=\sum_p p^{-1} c_p z_p^k,\qquad
\sum_p |c_p|^2=2.
$$

The squared norm stays constant under the rotations. The detector is a
bounded linear functional since $\sum_p p^{-2}<\infty$. Its intensity
is $|R_c(k)|^2$. This normalization makes the reference in the example
particularly simple. No physical energy unit is assigned to the signal.

* [PrimeSampling](../lean/mathlib/Unification/HilbertHydrodynamics/PrimeSampling.lean)
  proves the sampled phases are pairwise distinct. A collision would give
  $\log q-\log p=k\log r$ for an integer $k$. Rational independence
  rules it out, including the cases in which one prime is the reference.
* [FiniteHistory](../lean/mathlib/Unification/HilbertHydrodynamics/FiniteHistory.lean)
  uses the transposed Vandermonde matrix of $m+2$ side modes. Solve for a
  unit impulse at sample $m$ or $m+1$, divide out the detector weights,
  then rescale the side modes to unit squared norm. A positive pulse survives
  the rescaling. Adding the same reference component gives the bright record.
  `no_fixed_predictor` applies even to a rule that can read complex amplitudes.
  The active support grows with $m$. Large inversions can be ill-conditioned.
* [IntensityForecast](../lean/mathlib/Unification/HilbertHydrodynamics/IntensityForecast.lean)
  gives a sufficient horizon for a **fixed known set of n modes**. Their
  intensity is a sum over at most $n^2$ ordered pairs. A first difference
  with a chosen multiplier removes one exponential at a time, so agreement
  on the first $n^2$ exact samples forces agreement on all later samples.
  With unit phases and equal sums of squared **detector-weighted** coefficients,
  the diagonal cancels and $n(n-1)$ suffices. Equal whole-state norms alone
  do not give this last condition. Neither bound is claimed optimal.
  `prepared_sufficient` applies the first bound to the same reference detector.

## What finite resolution changes

[UniformReadout](../lean/mathlib/Unification/HilbertHydrodynamics/UniformReadout.lean)
constructs a delay $L \ge 2$ for each tolerance $\varepsilon>0$ such that

$$
|R_c(k+L)-R_c(k)| < \varepsilon
$$

for **all** starting indices and all preparations on the stated sphere.
Compactness gives late simultaneous coordinate returns. The summable
squared weights let us control the squared detector difference
$\sum_p p^{-2}|z_p^L-1|^2$, independently of the preparation.

Thus a pair of earlier intensity readings ranks the two later intensities
correctly whenever the later **magnitudes** differ by more than
$2\varepsilon$. The margin is a hypothesis about the later readings.
It need not be known in advance. The theorem gives no short waiting time.

More directly, `ambiguity_vanishes` says that for every tolerance there is a
length beyond which any two exactly matching intensity histories give the
next two magnitudes within that tolerance. Rankings can still flip near a
tie. The theorem does not model errors in the recorded history or identify
the whole state.

## Two readings on a calibrated orbit

[DelayReadout](../lean/mathlib/Unification/HilbertHydrodynamics/DelayReadout.lean)
addresses a different preparation. Take the equal-weight occupation grid of
**all integers** through $N$, including composite levels and the vacuum,
and take its continuum limit as in [Bath](../lean/mathlib/Unification/HilbertHydrodynamics/Bath.lean).
On that orbit $S(t)=1/(1+t^2)$. If the previous displacement $d>0$ is
known, the current intensity $s=S(t)$ and previous intensity $p=S(t-d)$
give

$$
p-s+d^2ps=2dtps.
$$

One intensity leaves the signs of $t$ indistinguishable. Two recover $t$,
hence the signed quadrature and each conditional outcome at $t\pm h$.
For $h>0$ the minus drive ranks higher exactly when the left side is
positive. Even the better drive improves the current intensity only when
$h<2|t|$. The two signs describe relative drift over a positive interval.

For clipped observations with absolute errors at most $\delta$, a measured
score of magnitude greater than $(2+2d^2)\delta$ certifies the strict sign
comparison on the calibrated orbit. The sign test can fail on a small
truncation. At $N=2,t=-1/2,d=h=1/4$, the measured score is positive but
the actual minus-drive advantage is about $-0.05857$. `finite_rank`
proves eventual agreement at finite limiting positions away from zero,
with convergent positive limiting displacements and vanishing readout errors.
This gives no uniform guarantee at arbitrarily late times.

## Connecting the two prime conventions

The optional [ArrowTransfer](../checks/prime_readout/ArrowTransfer.lean)
check uses [PrimeBathArrow at the reviewed revision](https://github.com/todd866/nine-fourths/blob/d03c1a7e857fe85595ebad4546743e51dbcee290/lean/mathlib/Unification/PrimeBathArrow.lean).
It reconciles opposite exponential signs by conjugating both the coefficient
and the phase. For the continuous trace $R_c(t)=\sum_p c_p p^{-1}e^{-it\log p}$
the mean intensity over $[0,T]$ tends to $\sum_p |c_p|^2/p^2$.
The same trace sampled at $kD$ admits the uniform delays above.

In a survival measurement the coefficient is instead $|c_p|^2$, giving
a fourth-power mean. A low mean allows late near-returns. The growing
waiting-time bound for successive equal-weight cutoffs concerns the length
needed to guarantee a return in **every** interval. Changing the cutoff
also changes those weights. The results here do not derive a directed
arrow of time, an irreversible transfer of energy or a selection rule.

To run the optional check with both source sets, build
`+Unification.PrimeBathArrow` and `+Unification.HilbertHydrodynamics.UniformReadout`
with Lake in `lean/mathlib`, then run
`lake env lean ../../checks/prime_readout/ArrowTransfer.lean` there.
The main import graph is independent of the companion branch.

For context on recovery from phaseless dynamical samples, see
[Beinert and Hasannasab (2023)](https://link.springer.com/article/10.1007/s10444-023-10059-7).
The target here is a future scalar comparison. Recovering the state or
identifying the frequencies is a different inverse problem.
