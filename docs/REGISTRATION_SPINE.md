# Which parts of a clock can a record explain?

Import [Unification.RegistrationSpine](../lean/mathlib/Unification/RegistrationSpine.lean)
for the integrated development. It imports the [main spine](../lean/mathlib/Unification/Spine.lean)
and [reversible whole](../lean/mathlib/Unification/TimeFromReversibleWhole.lean).
The results below have separate hypotheses. A reader interested only in the
first question can import `Unification.RegistrationSpine.Intervals` directly.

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
the detector f(a,b) = 1 + min(0, cos(b−a))/2, the best possible worst-case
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

The integrated tree adds 32 results to those 230, including the quantitative isolation lemma in Relations and the new Completions and Relay modules. From the repository root run

```sh
cd lean/mathlib
lake exe cache get
lake build +Unification.RegistrationSpine:olean
lake env python3 ../../tools/replay_registration.py
```

With matching leanexport and nanoda_bin on PATH, append `--nanoda` to the
last command to check the exported dependencies independently and test that
a corrupted proof fails. The audit permits propext, Classical.choice and Quot.sound.
