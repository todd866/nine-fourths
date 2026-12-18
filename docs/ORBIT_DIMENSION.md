# How many states can share one record?

An infinite collection of oscillators can have zero mean dimension.
A three-channel instrument can be faithful or ambiguous on the same
system of mean dimension two. Both facts matter when comparing the
[prime clock](PRIME_SHEAR_CLOCK.md) with a theorem about generic detectors.

## What the manuscript gives

Gutman, Levin, Liu and Meyerovitch consider a homeomorphism T of a
nonempty compact metric space X. A continuous observable f supplies d
real numbers in the unit cube at each integer tick. Its record includes
**every** tick, past and future. The fibre of a record is the set of
initial states producing exactly that record.

For a system with the marker property, write k for its mean dimension.
For a positive integer d > k, [Theorem A, p. 2](https://www.impan.pl/~gutman/Mean%20dimension%20and%20finite-to-one%20maps.pdf#page=2)
gives a dense Gδ set of observables in the uniform topology for which
every fibre has size at most ⌊d/(d−k)⌋.

| Regime | Inference |
| --- | --- |
| d < k | Some fibre of every such continuous orbit map has positive topological dimension and is uncountable. This follows from Proposition 8.1 and the dimension of the full d-cube shift, without the marker assumption. |
| d = k | Theorem A does not apply. |
| k < d ≤ 2k | The generic upper bound is at least two. A particular observable can still be injective. At d = 2k the bound is exactly two. |
| d > 2k | Generic observables give injective records. Exceptional observables can still discard information. |

The marker property provides an open set with disjoint translates for
any prescribed finite tower height, whose full orbit covers the space.
Genericity here is topological. It supplies no probability distribution
on sensors, and a residual set need not be typical within a constrained
family of mechanical measurements.

[Theorems B–D, pp. 2–3](https://www.impan.pl/~gutman/Mean%20dimension%20and%20finite-to-one%20maps.pdf#page=3)
also require care. B concerns the unit suspension. For a nonzero time step h
the discrete rate scales by |h|, as in equation (2.4). C takes the **infimum**
over scalar sampling rates on the suspension. For finite k its proof uses
irrational rates approaching k from above. Attainment at k is a separate question.
D uses a supremum over a countable cover by closed invariant subsystems.
The [earlier construction by Gutman and Wang](https://arxiv.org/abs/2610.29509)
also gives maps into band-limited function spaces. The factor two here
comes from the fibre bound dropping below two. This comparison alone
does not give a Nyquist theorem for a specified sensor.

## Same dynamics, three channels, different answers

Here is an example illustrating the quantifiers. At each integer j
take an arbitrary pair zⱼ in [0,1]². Shift the entire sequence one
step to the left and advance a circle phase θ by α, where α/(2π) is
irrational. Small arcs give markers for the rotation, and their inverse
images give markers for the product.

The mean dimension is **two**. Give the product the maximum of circle
distance and the weighted sup distance on the sequence, with weight
2^(−|j|) at j. In the maximum metric over N successive iterates, varying
just z₀ through z_{N−1} at fixed phase gives an isometric 2N-dimensional
unit cube. Its width dimension at every scale strictly between zero and
one is 2N by the [cube lemma](https://arxiv.org/pdf/2211.10158#page=11).
Conversely, keeping the phase and the block from −L to N−1+L gives
fibres of diameter at most 2^(−L−1) in the same metric. The target
dimension is 2(N+2L)+1. Fix L for the desired resolution, divide by N,
and let N grow.

For each positive integer m use the three-channel observable

```text
f_m(z, θ) = (z₀[1], z₀[2], (1 + cos(mθ))/2).
```

The first two channels recover the full sequence. From ticks zero and
one of the third, recover cos(mθ) and cos(mθ+mα). Since sin(mα) is
nonzero, the addition formula also gives sin(mθ). Hence the record
determines mθ modulo 2π. Each of its m preimages gives exactly the
same record at every tick.

**Every realised record has precisely m preimages.** With k = 2 and
d = 3 the generic ceiling is three. Values m = 1, 2 and 3 all respect
that ceiling. Values above three illustrate exceptional observables.
The example makes no assertion about which multiplicities are generic.

## The prime preparation has zero mean dimension

For a fixed square-summable state x, let K be the Hilbert norm closure of
its phase rotations under one common real time. Fix any sampling step a.

1. [PrimeOrbitHull](../lean/mathlib/Unification/HilbertHydrodynamics/PrimeOrbitHull.lean)
   proves that K is compact. Even the larger product of coordinate
   circles of radii |xⱼ| maps continuously into the Hilbert space,
   because 4|xⱼ|² bounds the squared coordinate difference and is summable.
   Zero coordinates stay at zero. K need only be a closed subset of
   this compact image. The ambient Hilbert space need not be compact.
2. [PrimeOrbitWidth](../lean/mathlib/Unification/HilbertHydrodynamics/PrimeOrbitWidth.lean)
   proves that both steps a and −a preserve K and that the forward map
   is an isometry. At any fixed resolution δ, one finite cover by
   balls of radius δ/3 works for all orbit lengths. Each image has
   diameter at most 2δ/3.
3. If the cover has M members, its order is at most M−1. The order
   divided by the number N of observed ticks tends to zero.
   [Equation (2.1), p. 3](https://www.impan.pl/~gutman/Mean%20dimension%20and%20finite-to-one%20maps.pdf#page=3)
   therefore gives mean dimension zero. The Lean declaration
   `prepared_cover_rate` verifies the stronger sublinear **cardinality**
   condition for every fixed σ > 1. The last identification with the
   manuscript's definition is a mathematical deduction here.

For each fixed nonzero a, `aperiodic_prime_direction` proves that one of the
two phases at 2 and 3 has no integer period in ticks. Both have nonzero
amplitude in the prime preparation. Projecting onto that coordinate and
normalising gives a circle rotation factor. Its compact nonempty image
is the whole circle by irrationality. Pulling back small marker arcs
and applying Theorem A gives a **generic one-channel embedding of the
hull using the two-sided history**. The circle argument and Theorem A
are external to the Lean proof. At step zero the cover estimate
still holds, but the identity map lacks the marker property.

This gives no uniform guarantee for dating a preparation. The hull
state is compact, while the elapsed time s runs over an unbounded line
that winds back near earlier states. Even the full state can be close
at widely separated dates. The coupled shear after release follows a
different equation. Neither genericity nor this zero-rate calculation
automatically transfers to it.

## A question to ask about a particular record

For a later task Q, an exact answer is determined by a record R
precisely when Q is constant on each fibre of R. Indeed, define the
answer on a realised record using any representative. With additive
error at most ε in the sup norm, records requiring different answers
must be more than 2ε apart for uniform error-free classification.
Otherwise their midpoint is consistent with both. Conversely, if balls for different answers are disjoint, each
possible noisy input has a consistent answer. This criterion
specifies what must survive for the task even when many underlying
states remain possible.
