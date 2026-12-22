# Relativity on the registration core

Premises are in [ONTOLOGY.md](ONTOLOGY.md) and the shared model in [REGISTRATION_CORE.md](REGISTRATION_CORE.md). Many clocks is already native to general relativity: every worldline has its own proper time. What the programme adds is that proper time is a count of registrations, a `RegistrationCore.TickCount`, so every comparison below is a statement about which counts share a clock (`SharedClock`), which end and which are unending.

Each clock here ticks once per `τ₀` of its proper time and is labelled by some coordinate. The label is only a label: a count's value at an event does not depend on which frame supplies it.

Lean: `Unification/RegistrationCoreKinematics.lean` (flat space), `Unification/RegistrationCoreSchwarzschild.lean` (the horizon from the metric, the emergent-time clause), `Unification/SpineEmergentTime.lean` (the spine with that clause).

## Moving clocks (flat 1+1, `c = 1`)

| Theorem | Statement | Status |
| --- | --- | --- |
| `inertialCount` | A clock at velocity `v`, labelled by a rest frame's `t`, has registered `t √(1 − v²) / τ₀`. | Definition |
| `inertial_shares` | Any two massive inertial clocks share a clock: the clock at `v₁` advances `√(1 − v₁²) / √(1 − v₂²)` times as fast as the clock at `v₂`. | THEOREM |
| `inertialCount_frame` | Relabel the same worldline by a frame boosted by `u`. There the clock moves at `(v − u)/(1 − uv)` (`boost_worldline`), and its count between any two of its events is the same number. | THEOREM |
| `inertialCount_elapsed_eq_interval`, `interval_boost`, `segmentTicks_boost` | Between two of its events a clock registers `√(Δt² − Δx²) / τ₀`, and the interval is the same in every frame. | THEOREM |
| `reciprocal_dilation` | By the labels of either clock's rest frame, the other registers `√(1 − v²)` ticks per tick. Both hold. A rate per label compares labels; the frame-free comparison is the count between common events. | THEOREM |
| `twin_reverse_triangle` | Between two events, two causal legs `(A, X)`, `(B, Y)` register at most what the single leg `(A + B, X + Y)` does, and strictly less unless `A Y = B X`. | THEOREM |
| `twin_roundTrip` | A piecewise-inertial round trip registers at most what the clock that stayed registers, and strictly fewer once any leg of positive length moves. | THEOREM |

Two inertial worldlines with different velocities meet at most once, so "two events both pass through" is the twin's case: a traveller that leaves and returns. The comparison is a sum of `segmentTicks`, each of which no frame changes, so which twin registered more is the same statement in every frame.

## Light

| Theorem | Statement | Status |
| --- | --- | --- |
| `properRate_tendsto_zero` | Ticks per label `√(1 − v²)/τ₀ → 0` as `v → 1`. | THEOREM |
| `lightlike_count`, `lightlike_ends` | A lightlike worldline's count is constant at zero, so it ends. | THEOREM |
| `light_no_shared_clock` | It shares a clock with no massive inertial clock (whose count is unending on the unbounded label line). | THEOREM |
| `light_no_global_clock` | In any family of inertial worldlines containing a massive and a lightlike one, no clock is shared by all. | THEOREM |
| `photon_change_without_ticks` | Along a lightlike worldline the position differs between any two labels while the count does not advance. | THEOREM |

READING: a photon registers nothing. It is change without time, the flat-space case of `change_without_time`.

## Acceleration and the Rindler horizon

| Theorem | Statement | Status |
| --- | --- | --- |
| `rindlerCount`, `rindlerCount_own` | A clock of proper acceleration `a` registers `arsinh(a t) / (a τ₀)` by inertial label `t`, which is `τ / τ₀` at its own proper time `τ`. | THEOREM |
| `rindler_no_shared_clock` | It shares a clock with no massive inertial clock: per stretch of label its count grows only like `log t`. | THEOREM |
| `rindler_inertial_no_common_clock` | Both counts are unending and no count shares a clock with both. | THEOREM |
| `rindler_receives_iff` | A ray from an inertial emitter at rest at `x_e < 1/a` reaches the accelerated clock exactly when it is emitted at `t_e < x_e`. | THEOREM |
| `latestReading_eq` | If a tick reaches a receiver exactly when sent before `τh`, the receiver's latest reading is `min τ τh / τ₀`, which is `Horizon.outsideRecord`. | THEOREM |
| `rindler_two_clocks` | The emitter's own count is unending; the accelerated clock's latest reading of it is `Horizon.outsideRecord τ₀ x_e`, derived from light rays; it ends; they share no clock. | THEOREM |
| `unruh_tickDuration`, `unruhCount_own` | The thermal tick `ħβ` at the Unruh temperature `ħ a / 2π` (`k_B = 1`) lasts `2π / a`. A clock with that tick registers `arsinh(a t) / 2π`, and `a τ / 2π` at its own time: one tick per `2π` of rapidity, for every `a` and `ħ`. | THEOREM |

`rindler_inertial_no_common_clock` is new structure for the core: the classes of `sharedClock_equivalence` split without any count ending. Many clocks does not need a horizon or a finite budget; an acceleration is enough.

## The Schwarzschild horizon from the metric

In ingoing Eddington–Finkelstein coordinates an outgoing radial null ray satisfies `dr/dv = (1 − r_s/r)/2` where `r > 0` (`rayRate`).

| Theorem | Statement | Status |
| --- | --- | --- |
| `trapped_segment`, `OutgoingRay.trapped` | A ray that starts at `r ≤ r_s` has `r ≤ r_s` for as long as it exists. Grönwall on `(r − r_s) e^{(s − v)/2r_s}` from the last moment `s` at `r ≤ r_s`; the ray equation is used only where `r > r_s`. | THEOREM |
| `OutgoingRay.escapes` | A ray that starts at `r > r_s` and exists for all later `v` stays outside, never decreases, and reaches every radius. | THEOREM |
| `never_registered` | A signal emitted at or inside the horizon is never registered by a clock at any `R > r_s`. | THEOREM |
| `not_registered_after`, `record_capped` | For a radially infalling clock (radius strictly decreasing, `r_s` at its own time `τh`), no tick sent at `σ ≥ τh` is registered outside, so no reading a distant clock gets exceeds `τh / τ₀`. Metric only. | THEOREM |
| `OutsideSignalsGlobal` | A signal sent from outside the horizon exists for all later advanced time (Picard–Lindelöf with continuation; not proved here). | Named hypothesis |
| `registered_iff` | Under `OutsideSignalsGlobal`, the tick sent at `σ` is registered at `R > r_s` exactly when `σ < τh`. | THEOREM |
| `record_eq_outsideRecord` | Under it, the distant clock's latest reading is `Horizon.outsideRecord τ₀ τh`. The cut-off that `RegistrationCoreHorizon` entered as a definition is a theorem. | THEOREM |
| `horizon_two_clocks_derived` | `Horizon.horizon_two_clocks` with the record derived: the infalling clock's count is unending, the distant record ends, they share no clock, and the dilation is unbounded. | THEOREM |

READING: the horizon does not stop the infalling clock's count. It stops what a distant clock registers of it, because the rays that would carry the later ticks stay at `r ≤ r_s`. Which clock: the distant one. What it registers: nothing sent after `τh`.

## The spine

`EmergentTimeClause` (in `RegistrationCoreSchwarzschild`) collects five items: inertial clocks share clocks at `√(1−v₁²)/√(1−v₂²)`; a lightlike count ends and no clock is shared by a family containing it and a massive clock; the twin; accelerated and inertial counts are both unending and share no clock; the horizon record (metric-only part, and under `OutsideSignalsGlobal` the identification with `Horizon.outsideRecord`). `emergentTimeClause_holds` proves it. `Spine.emergent_spacetime_with_time` (in `SpineEmergentTime`) is the seven clauses of `emergent_spacetime` and this eighth, over the same `SpinePremises`, which are unchanged. The eighth clause uses no field of `SpinePremises`.

## Open

- Prove `OutsideSignalsGlobal` (local existence from Picard–Lindelöf; continuation because `r` increases and `|dr/dv| ≤ 1/2` for `r > r_s`).
- A general timelike worldline (not piecewise inertial) as an integral count, and the twin for it.
- The distant clock's own count of arrivals, labelled by its own time rather than the emitter's, with the gravitational redshift from `RegistrationClock.placeCount`.
- The static places of `RegistrationClock` and the infalling emitter here in one family, to state `no_global_clock` across them.
