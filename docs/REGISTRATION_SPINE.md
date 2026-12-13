# Which parts of a clock can a record explain?

Import [Unification.RegistrationSpine](../lean/mathlib/Unification/RegistrationSpine.lean)
for the integrated registration development. It uses Hinge, the
[reversible whole](../lean/mathlib/Unification/TimeFromReversibleWhole.lean)
and the [prime bath](../lean/mathlib/Unification/PrimeBathArrow.lean).
The [umbrella module](../lean/mathlib/Unification.lean) imports both
registration and the [spacetime capstone](../lean/mathlib/Unification/Spine.lean).
Import `Unification.RegistrationSpine.CommitUpdate` for the narrower
prime memory chain.

## When can alignment register an event?

[Prime capture](PRIME_CAPTURE.md) starts with a reversible exchange
between a bank of oscillators and a shared receiver. Minimizing their
quadratic mismatch gives an attractive phase potential. A fixed energy
threshold limits which relative signs can pass. The prime-log family
has separated opportunities to write without ever returning to perfect
alignment for three distinct modes. A comparison can be copied reversibly.
A separate energy balance limits how often a memory can be recycled.

[Phase memory](PHASE_MEMORY.md) adds a three-oscillator loop. The same
collective signal can select a sign and leave the memory energetically
open to both signs. The exact threshold and an explicit escape route
are available through `Unification.RegistrationSpine.MemoryRelease`.

[Reliable write intervals](COMMIT_WINDOWS.md) removes the reference
phase from the concentration bound. Finite energy tolerance selects two
usable intervals around a strong encounter. A two-prime detector still
produces unboundedly many histories. The number of possible old memory
states merged by a write depends on the update rule.

## Why four counters?

[Detector selection](DETECTOR_SELECTION.md) starts with an arbitrary complex
probe space. A pairwise scalar response requiring sensitivity to every
available direction selects two complex modes if each pulse misses a
direction and some finite record registers. When the scalar response is
continuous, predicting it needs exactly four continuous additive counters.
The theorem on overlapping probes distinguishes this local requirement
from the dimension of the whole.

[Thermal confinement](THERMAL_SELECTION.md) tests that blindness rule
using an unbounded equilibrium model. Matching two repeat measurements
selects four real probe directions. A fixed confining background changes
the raw signal, and a second difference removes it in the two-mode model.

[Recovery under reversible mixing](SHEAR_SELECTION.md) derives the
silence condition without a thermal premise. It gives a test for when
one interaction reading suffices to undo a change of probe labels.
The resulting reading measures relative confinement for every positive
continuous weight with finite nonzero reference mass. A separate rule
for multiplying weights selects Gibbs form.

## Can addition of records determine a spacetime interval?

[Record geometry and thermodynamic balance](RECORD_GEOMETRY.md) develops a
second order on additive intensity and interference outputs. The product
of two comparisons with a balanced reference recovers a Lorentzian
interval. A response with pairwise composition can be checked on thirteen
single pulses. The conditional Jacobson application uses nine tests per
point once quadraticity is supplied. It requires a separate identification
of the detector outputs with local horizon generators.

[Reversible phase loops](REVERSIBLE_LOOPS.md) gives a mechanism for the
pairwise law. A uniform shift on compact phase space must vanish under
the stated continuity and control hypotheses. A response relative to a
preparation survives. Odd chains of minimum overlaps select one sign
against three, and eight finite loop readings determine the local error.

## What order can we recover before assigning a time?

Start with labels and pairwise phase comparisons. A label has no position,
and a configuration has no timestamp. Allow every phase assignment and keep
the labels on the outcomes of distinct unordered pairs. Say A precedes B if
the answers for B determine the answers for A.

[Intervals](../lean/mathlib/Unification/RegistrationSpine/Intervals.lean)
proves that this order is exactly inclusion and instantiates the existing
[RecordSystem](../lean/spacetime-bridge/SpineBridge/RecordSystem.lean).
Even with infinitely many possible labels, the interval from the empty record
to a record of n answers contains exactly 2ⁿ possible records. For two
answers, the two singletons are incomparable. The four records count
alternatives. No duration, unique actual history or Lorentzian metric follows.

## When does a bounded clock leave something permanently out of reach?

[Access](../lean/mathlib/Unification/RegistrationSpine/Access.lean) defines an
observer by a family of finite records. A query is visible if some member
contains all its answers. A hidden query stays hidden in every refinement
that asks for at least those answers. This is a statement about the full
family, including every record that will ever be accessible.

Three assumptions give a greatest accessible record by `terminal`.

* The family is nonempty and any two records can be retained together in some member.
* The scalar stamps on this family have a common upper bound.
* Each strict refinement costs at least the same positive ε in stamp units.

Choose a member within ε of the supremum. It has no strict extension.
Joint retention makes it contain every visible query. With infinitely many
labels, all but finitely many singleton queries therefore remain hidden.
There is no space coordinate, sequence or elapsed duration in this proof.

**Two ways this can fail.** If retaining records together is impossible,
an observer can access each singleton separately without keeping the rest.
If refinements get cheaper, assign each finite set A the stamp
1 − exp(−|A|). This strictly increases on inclusion and stays below one.
Every finite query can still be visible. In fact, on any finite sample the
observer admitting all finite sets and the observer limited to subsets of
that sample can agree on all sampled records and stamps. Only the latter
permanently misses a label. Theorems `compressed_strict`, `compressed_bound`
and `finite_ambiguity` separate those claims. The example concerns positive
observations and makes no claim about an experiment that can directly
query the entire future.

### How late can a new write start?

Now introduce a motion parameter s. For the oscillator band in
[Beats](../lean/mathlib/Unification/RegistrationSpine/Beats.lean), let A
denote integrated registration. Theorem `remaining` integrates the rate
envelope. For every finite b ≥ a ≥ 0,

$$
A(b)-A(a) \le e^{3-a}-e^{3-b} < e^{3-a}.
$$

A fresh write needing ε > 0 units can never finish if started at or past
a = max(0, 3 − log ε). This is a sufficient cutoff, possibly conservative.
For ε = 0.01 it is about 7.605. Improving resolution tenfold moves this
bound by log 10 in the positive-cutoff regime. These are model units.

**Correction to the all-interval model.** The earlier `stabilized` statement
is true but its charge assumption is too strong for a growing record.
Because the rate is at most one, every interval shorter than ε would have
to leave the record unchanged. Subdivide any finite interval and it follows
that the record never changed at all. This is `continuous_freeze` in
[Completions](../lean/mathlib/Unification/RegistrationSpine/Completions.lean).

The replacement `Ledger` charges only between completed records in a set C.
Partial progress between those points is allowed. During the first quarter
unit every pair gate is idle and A(1/4) − A(0) = 1/4. Theorem `first_write`
uses this to construct a ledger that grows from the empty record to one
answer. By `completed_cap`, **any completed record at or beyond the cutoff
contains every answer ever recorded**. A partly funded write can complete
there. Two distinct completed states beyond the cutoff are impossible.
The theorem does not require a completion to exist there.

### Can relays recover a missing comparison?

[Relay](../lean/mathlib/Unification/RegistrationSpine/Relay.lean) lets the
decoder see the whole table of accessible answers simultaneously. For
unrestricted phase configurations and the detector f(a,b) = 1 + min(0, cos(b−a))/2, the best possible worst-case
absolute error for a requested pair is

| Available information | Error |
|---|---:|
| Requested overlap present | 0 |
| Any collection of other labelled overlaps, even all of them | 1/4 |
| Signed phase differences through an intermediate oscillator | 0 |

For the middle row put the endpoints at π/2 and π/2, and every other
phase at zero. Flip the second endpoint to −π/2. All other comparisons
stay fixed, while the target changes from 1 to 1/2. Whatever a decoder
returns on this shared input, one error is at least 1/4. Always returning
3/4 attains that bound. In the last row signed differences add along
the path, so the intervening phase cancels exactly.

Theorem `pooled_cutoff` applies this argument to the union of all completed
records, including future ones, when a late completion lacks the query.
It assumes a fixed ledger independent of the tested phase assignment and
one static assignment per world. The ledger clock and tested phases are
separate inputs. Adaptive processing of the table is allowed. If phases
evolve, timings carry extra data, physical constraints exclude the witness
pair, or a relay can perturb an oscillator, this bound needs a new argument.
It concerns worst-case recovery of one answer, not all information transfer.

### Can unsigned readings supply their own orientation?

Yes, in a relative sense. The [Orientation proofs](../lean/mathlib/Unification/RegistrationSpine/Orientation.lean)
use the same clipped detector as Relay. The earlier worst case allows every
other oscillator to sit at one phase. This time the observer first checks
whether the recorded comparisons rule out that kind of degeneracy.

**Calibration from readings.** Choose four labelled references a, a′, b, b′.
A reading f(a,a′) = 1/2 certifies that a and a′ are opposite. The same test
applies to b and b′. Subtracting the two clipped responses restores a full
cosine projection. Write

$$
P(x)=2[f(a,x)-f(a',x)],\qquad Q(x)=2[f(b,x)-f(b',x)].
$$

The observer can compute c = P(b) and D = 1 − c². Theorem `measured_rank`
identifies D with sin²(b−a). If D > 0, the eight endpoint readings for x
and y suffice to reconstruct their missing comparison. By `reconstruct`,

$$
\cos(y-x)=P(x)P(y)+\frac{[Q(x)-cP(x)][Q(y)-cP(y)]}{D}.
$$

Applying the original clipping rule gives f(x,y). With D = 0, the best
worst-case error from these two axes is again 1/4. This dichotomy
(`Orientation.accuracy_iff`) fixes the reference configuration and varies
both test phases freely. With extra sensors the degenerate case can change.

**What still cannot be measured?** By `relative_turn`,

$$
P(x)Q(y)-Q(x)P(y)=\sin(y-x)\sin(b-a).
$$

For example, its sign tells whether the two sines have the same sign when
both are nonzero. Reflecting every phase changes both signs and preserves
every unsigned reading. Even a decoder given *all* such readings cannot
distinguish the two reflected worlds (`reflection_obstruction`). For D > 0,
supplying one external bit, the sign of sin(b−a), determines sin(y−x) for
every pair in this frame (`orient_with_bit`). This reconstructs phases
modulo a full turn, with a chosen origin. Winding counts, an arrow of time
and a physical mechanism selecting the references remain open.

**Resolution matters.** Let η bound each of the eight endpoint errors and
hold the calibration readings fixed. For ideal opposite pairs, `stable`
bounds the absolute error of a clipped decoder by

$$
4\eta\left(1+\frac{1+|c|}{\sqrt{D}}\right).
$$

When √D ≤ 4η, the two quarter-turns can give the same noisy sample.
The best worst-case error is then exactly 1/4 (`noisy_quarter`).
This is a sufficient condition for losing the advantage. The proofs
leave a gap between the two bounds at intermediate resolutions.

Perfectly opposite references are optional. If each within-pair reading is
at most 1/2 + τ with τ < 1/2, and 1/2 < f(a,b) < 1, set c = 2[f(a,b)−1].
The theorem `near_reconstruct` gives the same upper bound with η replaced
by η + √τ. Those three calibration readings are exact. The theorem does
not put error bars on them.

The [Rust check](../rust/src/bin/phase_orientation.rs) sweeps 24 phases for
each endpoint and all 256 sign patterns of ±0.01 errors on the eight input
channels. Each row covers 147,456 cases. The last row moves the two opposite
references by +0.01 and −0.01 radians. The grid maxima are observations,
while Lean's bounds cover all phase choices and bounded endpoint errors.

| Angle between poles | Opposite reference offset | Largest grid error | Lean upper bound (rounded) |
|---|---:|---:|---:|
| 90° | 0 | 0.058169 | 0.080000 |
| 120° | 0 | 0.083200 | 0.109282 |
| 120° | 0.01 rad | 0.092526 | 0.163923 |

From the repository root run

```sh
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin phase_orientation
cargo run --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin phase_orientation
```

For the horizon question, loss of a direct reading can coexist with exact
recovery through the other unsigned channels. A physical exclusion argument
must account for the reference configurations the observer can actually use.

### What does this share with a black hole?

[Infall](../lean/mathlib/Unification/RegistrationSpine/Infall.lean) uses
the existing [Schwarzschild model](../lean/mathlib/Unification/BlackHole.lean)
to put two comparisons side by side.

| Setup | Lean result |
|---|---|
| Static clock at a fixed radius strictly outside the horizon | For any start, any positive proper duration is attained after a finite coordinate wait. No actual work rate is guaranteed. |
| Radial fall from rest at r₀, passing a reference radius r₁ outside the horizon | For any L and ε > 0, there is one exterior point where coordinate duration since r₁ exceeds L and proper time left **to crossing** is in (0, ε). |
| Banded oscillator clock | After the cutoff the entire remaining registration at finite endpoints is below ε. |

The second row is the closest analogy. The infaller can continue past
crossing. The clock comparison alone says nothing about an outgoing light
ray. In asymptotically flat relativity an event horizon bounds the region
from which future null infinity cannot be reached
([Gourgoulhon, *Geometry and physics of black holes*, p. 44](https://relativite.obspm.fr/blackholes/bholes.pdf#page=44)).
Our observer family specifies which answers are accessible. To derive an
escape boundary one would still need a rule for signal propagation, a
specified exterior and a proof that no allowed relay can bypass the cut.

## Does writing a record advance an erasure clock?

Take two registers in a finite additive group G, initially (g,g) with g
unknown. Adding an observation o to the first leaves (g+o,g). Subtracting
recovers o. For each fixed o the update is reversible, so the existing
finite-cut merger clock assigns zero elapsed time at every step.

Theorems `preparation` and `capacity` locate the cost in the initial
restriction. For unrestricted inputs, unique decoding is possible precisely
when the second initial register determines the first. At most |G| of the
|G|² possible preparations qualify together. The diagonal attains that bound.
This single-write model leaves preparation, reuse and thermodynamic costs open.

For repeated reads, [the two-prime example](COMMIT_WINDOWS.md#what-the-finite-observer-loses)
uses one signal to drive two one-bit registers. Both lose the ability to
distinguish all past histories. At every update after the first, overwrite
can merge two possible old states for a fixed new observation. XOR always
keeps them distinct given the new observation.

[The readable-memory theorem](COMMIT_WINDOWS.md#how-long-can-a-reversible-register-report-the-latest-sample)
shows why this difference matters. For a reversible source with unbounded
history counts, a register with M states cannot go M consecutive samples
without either a possible merger or an ambiguous latest reading. This
supplies the persistent-merger hypothesis for any always-readable register
on the prime section. The heat result still needs separate step experiments.

## Where does nine-fourths enter?

Give each resolved cell a distinct pair query and retain every subset of
answers. Require componentwise comparison of d real coordinates to reproduce
recoverability in both directions. Then `order_width` combines the minimum
dimension for this order with the [Hinge](../lean/mathlib/Unification/Hinge.lean)
record coverage premise to give d ≥ Re^(9/4). Under H1 and Re > 1,
`square_insufficient` rules out d ≤ Re². This bounds the number of comparison
coordinates. It gives no such bound on space dimensions, storage bits or
oscillator counts without additional hypotheses.

## Can changing the clock hide a recurrent profile?

Here a real similarity parameter s and spatial coordinates enter explicitly.
Use the nonzero, decaying, continuous-in-s, rotating recurrent profile W in
[Profiles](../lean/mathlib/Unification/RegistrationSpine/Profiles.lean).
Compare the profile assumptions with the
[Alpoge–Buckmaster challenge](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Challenge.lean#L41-L54).
The argument uses no fluid equation.

Write r = exp(−s/2). A proposed velocity conversion asks for
q V(t, r y) = r W(s,y). With the specific beat clock, t is accumulated
area and q the instantaneous rate. Under its band assumptions,
`forced_contrast` gives spatial slopes at least (c/D) exp(s−3) on recurring
windows. By `late_violation`, every finite slope bound fails at some
arbitrarily late s with t ≤ 53/54, conditional on exact conversion.

**The stronger test allows conversion error.** By `reconstruction_floor`,
there are ε > 0 and recurring windows of fixed positive length such that,
for each fixed spatial Lipschitz bound L, throughout every sufficiently
late window, for any timestamp t and any 0 ≤ q ≤ exp(3−s), some y satisfies

$$
\|r W(s,y)-q V(t,r y)\| \ge r\varepsilon
$$

whenever that slice of V obeys the bound. Two profile points D apart retain
contrast at least c on each window. After conversion and division by r,
their reconstructed contrast is at most qLD. Once that is at most c/2,
one point must miss by at least c/4. This includes q = 0. The error floor
is uniform in similarity units. In the displayed units rε tends to zero.

The next physical question is whether an independently defined detector
forces this conversion and rate envelope for a fluid. Neither follows from
recurrence, a scalar time series or infinite-dimensional state space alone.
The result leaves the original PDE proof intact.

## Source map and replay

This tree contains the integrated Lean edition of 230 results from
[registration-clocks at 8291d60](https://github.com/todd866/registration-clocks/tree/8291d6060a11099e6afcd86033c934afb7da5e94/lean).
The companion retains Rust experiments and separate biological and renewal
models. Building this entry point needs no checkout of that repository.

| Module under Unification.RegistrationSpine | Companion source modules |
|---|---|
| Relations | RecordOrder, RelationOnly, PairKnowledge |
| Windows | PrimeWindow, ClockObstruction, WindowDensity, SwitchWindow |
| Beats | BeatClock, BeatLimit, BeatBudget, BeatReturn, BeatSensor and the reference-dependent comparison from RelationOnly |
| Conservation | ClockSlice, ClockBalance |
| Profiles | ProfileClock, LocalProfile |
| PrimeTime, ClockShadow, TimingEcho | Same names |

The integrated tree adds 558 results to those 230, including 25 in Orientation,
55 across RecordCone, RecordTests, Composition and HorizonTests, 58
across Loop, LoopBounds, LoopModel, SmallSignal, PhaseBalance and FiniteProbe,
63 in the ten modules on detector selection, prediction and overlapping
probes, 53 in the original eight thermal modules, 54 in the eight modules
on reversible mixing and confinement profiles, 58 in the eight modules
on alignment, capture, resolution and memory reuse, 77 in the eleven
modules on phase memory, joint switching and signal removal, 63
in the eleven modules on reliable writes and the sampled prime cut, and
20 on readable finite memory and the sharp block length.
From the repository root run

```sh
cd lean/mathlib
lake exe cache get
lake build +Unification.RegistrationSpine:olean
lake env python3 ../../tools/replay_registration.py
```

With matching leanexport and nanoda_bin on PATH, append `--nanoda` to the
last command to check the exported dependencies independently and test that
a corrupted proof fails. The audit permits propext, Classical.choice and Quot.sound.
