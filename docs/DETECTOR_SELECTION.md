# Why would one scalar measurement need four numbers?

Two records both return zero. Feed each the same additional pulse. The
first still returns zero and the second returns four. Remembering the
scalar has thrown away a distinction needed for the next answer.

For a continuous response in the intensity model below, **four is the minimum number of continuous
additive real counters needed to compute the scalar on arbitrary finite
records**. This includes implementations with an unrestricted decoder.
No order of arrivals, spatial coordinate or duration is used in the proof.

[Recovery under reversible mixing](SHEAR_SELECTION.md) derives the
blindness requirement used here from a test on the registered interaction
of two pulses. The test only concerns undoing changes of probe labels.
It leaves the four-counter bound for new additions intact.

There are three distinct dimensions in this result.

| Object | What follows |
|---|---|
| Upstream complex vector space | Can be infinite-dimensional |
| Complex probe directions available together to one interface | Exactly two under the detector hypotheses |
| Real counters sufficient to predict the response to all additions | Exactly four under continuous additive storage |

## What does the selecting?

[BranchFreedom](../lean/mathlib/Unification/RegistrationSpine/BranchFreedom.lean)
rules out one tempting explanation. Give a reference as many opposite
leaves as desired. For **every finite number** of leaves the small-loop
limit has one positive sign and one negative sign per leaf. Parity alone
does not select three leaves.

[DetectorSelection](../lean/mathlib/Unification/RegistrationSpine/DetectorSelection.lean)
starts with an arbitrary complex vector space $E$ of distinguishable probe
directions. A pulse $p$ is a complex linear functional. Its intensity table
is the function $r_p(z)=|p(z)|^2$. Separate pulses add their intensities.
A table is **blind** if some nonzero probe gives zero. The model has four requirements.

1. Each single pulse is blind.
2. A scalar response $F$ vanishes on every blind finite record.
3. Some finite record gives a nonzero response.
4. Interactions obey the pairwise sum rule
   $F(x+y+z)+F(x)+F(y)+F(z)=F(x+y)+F(x+z)+F(y+z)$.

No basis, spacetime metric, number of probes or number of counters is
specified. Complex amplitudes, access to all linear pulses and exact
intensity detection are substantial assumptions. Rule 2 is a proposed
physical criterion. It requires a measurement to reach every direction
available to that interface before the scalar can register.

[Thermal selection](THERMAL_SELECTION.md) tests rule 2. It follows when
a live reading needs a normalizable equilibrium on an unbounded probe
space confined by the record alone. A separately confined probe gives a
counterexample. The same analysis provides a repeat test of the dimension.

The proof of *two_modes* uses the following argument.

* If every pair gave zero, the sum rule and zero singles would force
  every finite record to give zero. Hence some pair $p,q$ is live.
* No nonzero probe can be killed by both. The map
  $z\mapsto(p(z),q(z))$ is injective.
* A blind direction of $q$ is visible to $p$, and conversely.
  Scaling and adding those directions reaches any pair of complex
  numbers. The map is surjective.

Thus $E$ is linearly equivalent to $\mathbb C^2$. Conversely that
interface admits such a response. The equivalence in
[DetectorInterval.selection_iff](../lean/mathlib/Unification/RegistrationSpine/DetectorInterval.lean)
does not require continuity.

**A way to challenge the hypothesis.** In three independent modes take
three distinct unit coordinate pulses and use the determinant of the
summed intensity matrix. Every pair misses a direction and the triple
has determinant one. Its third-order residual is one, violating rule 4.
The Rust example calculates this on diagonal inputs. A live response
with silent singles and pairs would falsify this pairwise explanation.

## Where the quadratic law enters

[PhaseArray](../lean/mathlib/Unification/RegistrationSpine/PhaseArray.lean)
allows any number of sensor channels. Their inputs $x_i$ are real
linear readings of the table. Vary the strength $h$ of the two controls
of the [reversible loop](REVERSIBLE_LOOPS.md) together. For a finite array,

$$
 \lim_{h\to 0}\sum_i \frac{h x_i[\cos(q_i+h x_i)-\cos q_i]}{h^2}
 = -\sum_i \sin(q_i)x_i^2 .
$$

This yields the pairwise rule for all phase offsets $q_i$. For an
infinite array the proof sums the local responses under a summability
hypothesis. It makes no exchange of limit and infinite sum.
The array still has to pass the blindness and nonzero tests.
[ProbeCalibration.tested_iff](../lean/mathlib/Unification/RegistrationSpine/ProbeCalibration.lean)
proves that in the four-channel diagonal sensor family those requirements
are exactly three vanishing paired readings and a nonzero paired reference,
using eight finite runs in total.

## Reconciling two complex probes with four real counters

Choose the two probe coordinates the live pair provides. Write a pulse
as $p(z,w)=az+bw$. Evaluate its intensity at $(1,0),(0,1),(1,1),(i,1)$.
The same evaluations work for sums. With measured values $A,B,C,D$
the four recovered coordinates are

$$
 v=(A+B,\ A-B,\ C-A-B,\ D-A-B).
$$

[DetectorCone](../lean/mathlib/Unification/RegistrationSpine/DetectorCone.lean)
reconstructs the entire intensity table from them. The attainable set is
exactly the [additive record cone](RECORD_GEOMETRY.md). In these labels

$$
 J(v)=v_0^2-v_1^2-v_2^2-v_3^2.
$$

On attainable records, blindness is equivalent to $J=0$. With continuity
on signed tables, *DetectorInterval.unique* proves $F=cJ$ on the whole
space of table differences, with $c\ne0$. The scale and its sign still
require calibration. Total intensity labels the distinguished coordinate.
An identification with elapsed physical time would require further work.

## What if the observer only wants one number?

[PredictiveWidth.predictions_iff](../lean/mathlib/Unification/RegistrationSpine/PredictiveWidth.lean)
proves that two attainable tables are equal exactly when they give
identical scalar answers after every possible additional pulse.
The proof only uses the original answer and four test pulses
$(1,0),(0,1),(1,1),(1,i)$ in amplitude coordinates. Thus any state
that predicts every next answer must distinguish all attainable tables,
whatever its representation.

[DetectorWidth](../lean/mathlib/Unification/RegistrationSpine/DetectorWidth.lean)
extends a continuous additive encoder on the attainable cone to a
continuous additive map on signed differences. Every difference can be
represented this way by using a sufficiently large balanced reference.
The extension is real linear and injective, so it needs at least four
real outputs. Four evaluations suffice. *PredictiveWidth.scalar_bound*
combines these arguments even if the decoder only returns $F$.
This is a count of real coordinates. It gives no bit count or bound for
lossy storage, discontinuous codes or access to a separate history.

## How an infinite substrate fits

[ProbeQuotient.quotient_iff](../lean/mathlib/Unification/RegistrationSpine/ProbeQuotient.lean)
distinguishes a direction missed by this pulse from one invisible to
every allowed pulse. Let the latter directions form a subspace $K$ of
an upstream space $H$. Apply the selection theorem to $H/K$. A response
exists exactly when there is a surjective complex linear map from $H$
to two complex coordinates with kernel precisely $K$.

For a concrete example take $H=\mathbb C^{\mathbb N}$ and give window
$n$ access to coordinates $0,n+1$. Lean proves that each window has an
infinite-dimensional kernel. Applying the blindness rule indiscriminately to all
directions of $H$ would make the proposed response impossible.

[ProbeFamily](../lean/mathlib/Unification/RegistrationSpine/ProbeFamily.lean)
studies a single coherent assignment seen through overlapping windows.
Every finite family misses some changes even with the reference fixed.
The entire countable family determines all amplitudes up to one global
phase if coordinate zero is nonzero. A dark reference admits an explicit
ambiguity. This is an identifiability statement about an ideal family
of queries on the same assignment. It supplies neither a time evolution
nor a guarantee that a physical observer can perform all the queries.

## Relation to earlier work

* [Han, Kim and Noz](https://arxiv.org/abs/physics/9707016) describe the
  Lorentzian geometry of the four Stokes parameters.
* [Sorkin](https://arxiv.org/abs/gr-qc/9401003) studies the hierarchy
  of interference sum rules. Here the arguments are sums of intensity
  tables and the scalar can be signed.
* [Alexeev, Bandeira, Fickus and Mixon](https://arxiv.org/abs/1210.7752)
  study phase retrieval using polarization and graphs. Our elementary
  common-reference calculation assumes exact observations.

The focus here is the conditional chain from detector blindness to
minimum predictive storage. No claim of historical priority is made.
This theorem does not explain why physical interactions should enforce
blindness, how a particular invisible subspace is selected, or why an
interval response should measure horizon heat. Those questions remain
upstream of the [conditional Jacobson application](RECORD_GEOMETRY.md#3-where-does-jacobson-enter).

## Reproduce

Follow the [Lean replay instructions](REGISTRATION_SPINE.md#source-map-and-replay).
The [integer experiment](../rust/src/bin/detector_selection.rs) uses
Gaussian integers for the amplitudes. It checks the four readings against
117,649 direct intensity evaluations, compares pair and triple responses,
tests single-pulse predictions and exercises both reference failures.

~~~sh
cargo run --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin detector_selection
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin detector_selection --bin phase_orientation
~~~
