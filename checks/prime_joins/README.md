# Which prime clocks add an independent scale?

Use the angular rate $\log p$ for prime $p$. In these units two
different primes $p,q$ have signed half-turn interval
$$
    T_{pq}=\frac{\pi}{\log q-\log p}.
$$
For $p<q$ the interval is positive. Starting aligned, the oscillators
reach opposition at $T_{pq}$ and return to alignment at $2T_{pq}$.
These numbers depend on the chosen time unit.

## The difference between a star and a loop

Fix a reference prime, say 2. The differences $\log q-\log 2$, for
all other primes $q$, are rationally independent. Exponentiating an
integer relation and comparing prime exponents proves this directly.

[PrimeJoins.lean](PrimeJoins.lean) gives a stronger, conditional result.
Given the upstream independence of π and all prime logarithms,
$$
   \pi,\quad \log 2,\quad T_{2,3},\quad T_{2,5},\quad T_{2,7},\quad\ldots
$$
are jointly algebraically independent over the algebraic numbers. With the upstream exponential
theorem, one can include $e$ too. The proof works for any reference
prime. For each finite list, include π and the reference logarithm and
recover every original logarithm by
$\log q=\log p+\pi/T_{pq}$. The change of coordinates is rational in
both directions. The upstream lemma `AlgebraicIndependent.replace_blocks`
makes this argument work on the whole family.

Adding a clock between 3 and 5 gives the exact identity
$$
     T_{2,3}^{-1} + T_{3,5}^{-1}=T_{2,5}^{-1}.
$$
It follows by subtraction alone. No precision improvement can turn
that third edge into another independent scale.

[ClockFields.lean](ClockFields.lean) makes the distinction precise with
[the field dimension theorem](../../lean/mathlib/Unification/TranscendenceIsDimension.lean).
Assume the upstream `PiAndPrimeLogs` statement. Then $\mathbb Q(\pi)$
and $\mathbb Q(T_{pq})$ for every distinct pair are infinite-dimensional
over $\mathbb Q$. The analogous result for $\mathbb Q(e)$ uses only
`ExpOverLog`. Both inputs are parameters of the small replay.

Now take three primes, say 2, 3 and 5. The interval $T_{2,5}$ already
belongs to the field generated over the rationals by $T_{2,3}$ and
$T_{3,5}$. The proof inverts the two generators, adds them and inverts
the sum. This closure result is unconditional. Thus even when **each**
single interval generates an infinite-dimensional field, adjoining a
third interval can leave the field exactly unchanged.

**Finite graph consequence, by hand.** For distinct prime labels on
vertices, put one oriented half-turn rate $1/T_{pq}$ on each edge.
Loops from a vertex to itself are excluded. In each connected component
choose a root and a spanning tree. Tree rates determine root-relative
rates by signed path sums. Conversely each edge rate is a difference
of root-relative rates. The root-relative family is independent under
the same prime-log hypothesis, by retaining one reference logarithm per
component and π in the coordinate change above. Hence the field of edge
rates over the algebraic numbers has transcendence degree $|V|-c$,
where $c$ counts connected components including isolated vertices.
Inverting nonzero rates leaves the field unchanged. The Lean proofs cover
the common reference and triangle, not this general graph argument.

This measures polynomial constraints on numbers. A single transcendental
number generates a field of infinite vector-space dimension over the
rationals but transcendence degree one. Neither count specifies the
number of physical oscillators. For example, the two-coordinate path
$t\mapsto(e^{it},e^{2it})$ closes perfectly. Independent prime logs
exclude a shared nonzero exact period for two distinct prime rotors.
Approximate returns of fixed summable preparations remain possible.

## What the extended Riemann proof contributes

[GaussianReadout.lean](GaussianReadout.lean) imports the actual Gaussian
window estimates from the ERH library. At a common instant, allow any
absolutely summable complex weights $a_p$, including phase factors.
A smoothed log-frequency window of width $b\ge0$, variance $v\ge1$
and centre $x$ defines $R(x)=\sum_p a_p W(\log p-x)$. Then
$$
   |R(x)-R(y)|\le |x-y|\sum_p |a_p|.
$$
The proof uses no zero-location hypothesis. The imported
`Primes.Gaussian.explicit` has additional analytic and pole assumptions.
We check its axioms separately. Its premise about an off-line pole
cannot be assumed for the ordinary zeta function under RH.

[ZeroResponse.lean](ZeroResponse.lean) combines two existing nine-fourths
modules with the exact Mathlib proposition supplied by the upstream
`riemannHypothesis` theorem. For one nontrivial zero $\rho$, one
scale $x>0$ and $k>1$, let $F_k$ be the clock's
[readout factor](../../lean/mathlib/Unification/ClockRecordTransfer.lean).
Assuming RH, the normalized magnitude satisfies
$$
  0 < k^{-1/2}-k^{-1}
  \le \frac{|\rho|^2}{\sqrt{x}}
       \left|F_k(\rho)\frac{x^\rho}{\rho}\right|
  \le k^{-1/2}+k^{-1}.
$$
The middle term equals $|k^{-1}-e^{-\rho\log k}|$, independent of x.
The bounds say a single mode cannot be erased by this filter. They
give no lower bound on a sum where different phases can cancel.
The frequencies of zeta zeros and the prime angular rates are different
objects. A physical detector for these quantities remains an assumption.

## Reproducibility and scope

These are standalone checks for the [pinned openai/math release](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
with Lean 4.34.1. The main nine-fourths build uses a different toolchain.
This directory does not change its imports, dependencies or axioms.

With that checkout and its pinned Mathlib package objects available, run
`python3 checks/prime_joins/replay.py /path/to/math` from nine-fourths.
The runner reads 21 upstream solution modules from Git, compiles them
in a temporary directory, then compiles three hash-checked nine-fourths
inputs and four local checks. For Lean 4.34.1 it uses `analyticOrderAt_mul`
in place of `analyticOrderAt_fun_mul` in the temporary copy of
ClockRecordTransfer. This is the pointwise product spelling of the same
identity. The temporary copy of TranscendenceIsDimension uses `have`
at two proof bindings where the older linter flags `haveI`. The runner
checks 28 named axiom reports, including the upstream
Gaussian explicit formula. The small run leaves the large transcendence
and RH proof terms as parameters. It uses prebuilt Mathlib dependencies.

The optional `--linked` mode expects full upstream objects for
[`ExponentialAndLogarithmIndependence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean)
and [`ExtendedRiemannHypothesis.Main`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean).
It supplies those terms and checks the two resulting declarations.
Only the small run was exercised for this contribution. The independent
[Schanuel checks](https://math.mit.edu/~drew/schanuel/) and
[ERH checks](https://math.mit.edu/~drew/erh/) describe their own scope.
No upstream proofs are vendored here.
