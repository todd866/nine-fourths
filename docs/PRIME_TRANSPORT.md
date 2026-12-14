# What gives a prime oscillator model a positive mean dimension?

Pick two channels and sample a block of three ticks. In the example
below, six real numbers per block suffice to reconstruct the state
from the entire two-sided record. With five, at least one record is
compatible with uncountably many states. Meanwhile, even the complete
past of the six-number instrument cannot determine its next block.

The [Lean entry](../lean/mathlib/Unification/PrimeTransportSpine.lean)
compares two phase laws on compact subsets of the same complex Hilbert
space. Fix σ > 1 and use exactly the same magnitude in every coordinate
in both models.

| Evolution | What is preserved | Mean dimension |
|---|---|---|
| Independent rotation on the closure of a single prepared orbit | Distances and each coordinate magnitude | 0 |
| Reversible transport of an independently prescribed sequence of d phases per site | Each coordinate magnitude and hence the total norm | d |

The two compact sets of allowed initial conditions differ. The second
model explicitly allows all bilateral sequences and adds a shift. It
is an existence example, with no assertion that a fluid produces this
shift or that prime numbers select d.

## One coordinate update

For each positive integer d, [index the primes](../lean/mathlib/Unification/PrimeGauge.lean)
by pairs (j,i), where j is any integer and i is a channel from 0 to d−1.
This is a choice of bijection. Adjacent sites need not be adjacent primes.
Write p for the prime at (j,i), and q for its neighbour at (j+1,i).
Let A(n) = √(Λ(n)/n^σ) on positive integers, with Λ the von Mangoldt
function. Each prime amplitude is positive. Divide z(p) by A(p) to
obtain its unit phase u(j,i).

In one [transport step](../lean/mathlib/Unification/PrimeTransport.lean),

```text
z′(p) / A(p) = exp(−i a log p) · z(q) / A(q).
```

The parameter a sets the rotation. Nonprime entries, including powers
of primes of exponent greater than one, stay at their prepared values.
There is no transfer of squared amplitude between bins in this example.

Define g(0,i) = 1 and g(j,i) = exp(−i a log p) g(j+1,i). This assigns a
unit phase to every site by recursion in both directions. For any
sequence x of points of the d-dimensional unit cube, set

```text
u(j,i) = g(j,i) · (x(j,i) + i √(1 − x(j,i)²)).
```

Here i multiplying the square root is the imaginary unit. The channel
index appears only as an argument. The [encoding](../lean/mathlib/Unification/PrimeCarrier.lean)
is continuous in Hilbert norm. The squared change in coordinate n is
bounded by 4 A(n)², a summable majorant. The real part after undoing g
recovers the input. Compactness makes the inverse on the image continuous.

In these coordinates the update is exactly x′(j,i) = x(j+1,i).
It has a continuous inverse. The phase factors can be removed by a
coordinate change, so even a = 0 gives the same rate. Transport exposes
independent entries already present in the initial condition. The
construction makes no claim that deterministic evolution creates them.

## Why the rate is exactly d

The [d-channel bound](CHANNEL_BOUND.md) supplies the upper bound.
The lower bound needs real topology. A [small open cover of a finite
cube](../lean/mathlib/Unification/CubeCover.lean) must contain at least
n+1 members through one point in dimension n.

1. Label a set by the first upper face it touches, using n if it
   touches none. A set of coordinate widths less than one cannot also
   meet the opposite face.
2. Pick a fine grid. Compactness gives a common radius so that a ball
   around each vertex lies inside some cover member. Give the vertex
   that member's label.
3. [Cubical Sperner](../lean/mathlib/Vendor/Harfe/CubicalSperner.lean)
   gives a simplex with n+1 distinct labels. Its vertices are so close
   that all n+1 selected members contain its first vertex.

[Extend a block of N symbols by zeros](../lean/mathlib/Unification/CubeRate.lean)
outside the block. Pull back any sufficiently fine dynamical cover to
this Nd-dimensional cube. One scale works for every N, since evaluation
at zero is uniformly continuous. The cover order is at least Nd. Dividing
by N gives d. Conjugacy carries this equality to the compact Hilbert image.

The proof uses the cover formula in equation (2.2) of
[Gutman, Levin, Liu and Meyerovitch](https://www.impan.pl/~gutman/Mean%20dimension%20and%20finite-to-one%20maps.pdf#page=3).
It uses no generic multiplicity assumption. The finite combinatorial
proof is adapted under MIT from [harfe's Lean development](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c/FixedPointTheorems).
See the [notices](../THIRD_PARTY_NOTICES.md).

## Reconstruction and forecasting ask different questions

The instrument reads the real part of each normalised phase at site zero.
The [sampling theorem for this example](../lean/mathlib/Unification/PrimeSamplingRate.lean)
groups k successive readings into a vector of length kd. This stores all
k readings, including those between block boundaries. With exact real
values and every block, the record determines the state. Below kd real
channels per block, every continuous record compatible with the sampled
dynamics has some uncountable fibre. Equality here is specific to this
model. The statement does not give an optimal bit rate or settle the
paper's continuous-time sampling theorem.

[Forecasting](../lean/mathlib/Unification/PrimeForecast.lean) is harder.
Fix any reference record through tick N, a channel and any positive
tolerance. Two states can agree exactly with the reference on the entire
past through N and remain closer than that tolerance in Hilbert norm to
each other throughout ticks 0 to N. At some later tick one reads zero
and the other reads one. Any single prediction of the whole future from
that past must err by at least one half somewhere on a compatible state.
The two states were distinct all along. The result is worst-case and
specifies neither a probability nor a universal forecast horizon.

## What a detector alone can do

[Uniform equicontinuity](../lean/mathlib/Unification/EquicontinuousRate.lean)
means one initial tolerance controls a given future error for all ticks.
It forces zero mean dimension on compact systems. This property passes
through a [continuous surjective observation](../lean/mathlib/Unification/EquicontinuousFactor.lean)
when the observed variables themselves evolve by a single map that
commutes with the observation. No restriction on the sizes of the
fibres is needed. In particular no observation of that kind can turn a
fixed free prime orbit into this positive-rate system.

The obstruction leaves open noncompact states, history-dependent
measurement and external inputs. It also distinguishes norm conservation
from an isometry. This transport preserves each coordinate magnitude
on its carrier, but no isometry on the whole Hilbert space agrees with
it there. It supplies neither a unitary law on the ambient space nor a
thermodynamic arrow of time.

## Replay

```sh
(cd lean/mathlib && lake build +Unification.PrimeTransportSpine)
```
