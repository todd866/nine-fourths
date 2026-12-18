# How much can a continuous record distinguish?

Suppose an instrument gives three real readings each tick. On a compact
metric system of mean dimension greater than three, some complete record
must be compatible with uncountably many initial states. The same
statement holds for any finite number d of channels below the mean
dimension. It holds even if the instrument runs forever in both directions
and its readings are exact.

Start at [MeanDimensionRecords](../lean/mathlib/Unification/MeanDimensionRecords.lean).
This entry imports the dimension comparison, a finite-window test and
the [prime orbit cover estimate](ORBIT_DIMENSION.md). The main proof is
[`ChannelBound.uncountable_below_rate`](../lean/mathlib/Unification/ChannelBound.lean)
in the namespace `Unification`.

## What the definitions count

At resolution δ and horizon n, cover the state space by finitely many
open sets whose images have diameter strictly less than δ at every tick
0 through n−1. The order counts how many sets can overlap at a point,
minus one. Minimise this order, divide by n, take the infimum over
positive n at each resolution and then the supremum over resolutions.

[MeanDimension](../lean/mathlib/Unification/MeanDimension.lean) formalises
this cover formula, equation (2.2) of
[Gutman, Levin, Liu and Meyerovitch](https://www.impan.pl/~gutman/Mean%20dimension%20and%20finite-to-one%20maps.pdf#page=3).
The equivalence with a subadditive limit is outside these proofs.
All results here use the same definition.

## The obstruction in four steps

Write Rⱼ(x) for the d real readings at tick j starting from x. The
dynamics T and each Rⱼ are continuous. We assume the compatibility
law Rⱼ(Tx) = Rⱼ₊₁(x) for every integer j. No marker property is needed.
Suppose every complete record has at most countably many preimages.

1. **Separate one fibre.** At any desired scale δ, cover one compact
   fibre by finitely many disjoint open sets of diameter below δ. Choose
   a small radius avoiding all distances between points of that fibre.
   Remove the earlier closed balls from each open ball in turn. No fibre
   point lies on a removed boundary.
   [CountableFibres](../lean/mathlib/Unification/CountableFibres.lean)
2. **Choose a common window.** Compactness supplies a buffer L and a
   positive tolerance. Any set of states with readings close enough on
   ticks −L through L fits inside such a disjoint family. The family
   may differ from one set to another. L depends on δ and the system.
   [ChannelWindow](../lean/mathlib/Unification/ChannelWindow.lean) and
   [ChannelBlocks](../lean/mathlib/Unification/ChannelBlocks.lean)
3. **Use overlapping observations.** For n successive ticks the windows
   together use just D = (n+2L)d real coordinates. Cover these coordinates
   by D+1 shifted grids of small open boxes. Each scalar lies on a
   boundary for at most one shift. Some grid therefore contains the
   whole vector inside an open box. Within each grid the boxes are
   disjoint.
   [ChannelGrid](../lean/mathlib/Unification/ChannelGrid.lean)
4. **Preserve the overlap bound.** Pull each box back to the state
   space. Refine it by choosing one disjoint piece at each iterate.
   At a point, each original box contributes at most one refined set.
   A finite subcover therefore has order at most D. Dividing by n
   removes the fixed overhead 2Ld. Hence the mean dimension is at most d.
   [ColourRefinement](../lean/mathlib/Unification/ColourRefinement.lean),
   [ChannelBound](../lean/mathlib/Unification/ChannelBound.lean) and
   [RateBound](../lean/mathlib/Unification/RateBound.lean)

The contrapositive gives the opening claim. It does not identify the
ambiguous record, settle the equality case or give a converse.

The [factor comparison](../lean/mathlib/Unification/CountableFactor.lean)
and [fibre partition proof](../lean/mathlib/Unification/FibrePartition.lean)
also give the inequality of
[Proposition 8.1](https://www.impan.pl/~gutman/Mean%20dimension%20and%20finite-to-one%20maps.pdf#page=22).
For compact metric systems with continuous dynamics and a continuous
map commuting with them, mdim(source) ≤ mdim(target) whenever each
fibre is zero-dimensional. This covers countable fibres and can also
handle uncountable fibres with arbitrarily fine clopen partitions.
The map need not be onto. The [cube shift](../lean/mathlib/Unification/CubeRecord.lean)
on bi-infinite sequences of points of the d-dimensional unit cube has mean dimension
at most d by reading its coordinates. This proof only gives the upper
bound. It uses neither the generic multiplicity theorem nor a lower
bound on the dimension of a cube.

## Sampling every k ticks

For each positive integer k, mdim(Tᵏ) = k mdim(T). One direction
[compares covers at the sampled times](../lean/mathlib/Unification/TickUpper.lean).
In the [other direction](../lean/mathlib/Unification/TickLower.lean),
uniform continuity of the first k iterates gives a single tolerance
at the start of a block that controls the entire block.

Consequently d real channels every k ticks require d ≥ k mdim(T)
if every record has countably many possible initial states. For example,
if mdim(T) = 2 and the instrument reads every third tick, five channels
still leave some record with uncountably many possible states. Six
channels meet the necessary inequality. Existence at six remains open
from this argument. The rescaling here is for integer iterates of a
discrete map. The paper's suspension and scalar sampling results
[Theorems B and C](https://www.impan.pl/~gutman/Mean%20dimension%20and%20finite-to-one%20maps.pdf#page=3)
concern a different construction.

## What survives finite precision?

A later question Q can ask for the initial state or just one feature.
[ObservationWindow](../lean/mathlib/Unification/ObservationWindow.lean)
proves the following equivalence for any fixed nonnegative integer M.
The state space is compact. The readings at each tick and the task are
continuous maps to metric spaces.

- Each complete exact history permits at most M distinct values of Q.
- For every required resolution ρ > 0, some finite symmetric window and
  tolerance ε > 0 work for all measured records. Among states fitting
  one such record to error at most ε at every tick, there cannot be M+1
  answers pairwise separated by at least ρ.

For example, with M = 2 the finite experiment rules out three widely
separated answers. A continuum of nearby answers is still possible.
The proof covers the compact space of separated tuples by open sets
on which some observation distinguishes a pair. Compactness supplies
uniform bounds. Conversely, a finite set of distinct answers has a
positive minimum separation whenever it has at least two members.

The theorem gives an existence guarantee. It supplies no numerical
latency, no universal error tolerance and no immediate causal decoder.
The window includes future observations. Past-only use needs a separate
hypothesis on past records. To apply the test to a binary decision at
a threshold, restrict to a compact set on which the required decision
is continuous, for example by excluding a margin around the boundary.

## Why infinitely many modes can have zero rate

[`prime_mdim_zero`](../lean/mathlib/Unification/PrimeMeanDimension.lean)
uses the actual cover definition above. For each fixed square-summable
state the norm-closed hull of the common phase orbit is compact, and
each time step is an isometry. One finite cover at resolution δ works
for every n. Its order divided by n tends to zero. This applies to the
prime preparation for every σ > 1 and every sampling step, including
zero. It makes no assertion about all possible initial preparations
taken together or about arbitrary interacting systems.

The dimension calculation concerns the hull state. The elapsed time
along a recurrent orbit can be unbounded and is a different target.
The [shear clock](PRIME_SHEAR_CLOCK.md) gives a calibrated example in
which exact timing and reliable coarse decisions coexist with unbounded
worst-case timing error under bounded noise.

## Replay

From the repository root run

```sh
(cd lean/mathlib && lake build +Unification.MeanDimensionRecords)
```

This entry does not establish generic finite multiplicity, the
suspension comparison or the full sampling theorem. No biological
interpretation, entropy production or timing direction follows solely
from a zero or positive mean dimension.
