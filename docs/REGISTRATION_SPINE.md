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

Intervals adds three results and the entry point adds nine. From the repository root run

```sh
cd lean/mathlib
lake exe cache get
lake build +Unification.RegistrationSpine:olean
lake env python3 ../../tools/replay_registration.py
```

With matching leanexport and nanoda_bin on PATH, append `--nanoda` to the
last command to check the exported dependencies independently and test that
a corrupted proof fails. The audit permits propext, Classical.choice and Quot.sound.
