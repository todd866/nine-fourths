# The registration core

`Unification/RegistrationCore.lean` states once the objects that the programme's time modules share. It exists because the library had grown several separate notions of time (the clock gauge, merged-bit time, registered time, thermal time, cascade time, the metatime clock), each a partial model of one argument. This page gives the whole argument and says which parts the core now carries. Premises are in [ONTOLOGY.md](ONTOLOGY.md).

## The model

1. **The whole.** Infinitely many prime-rooted oscillators, evolving reversibly and conserving energy, with no clock and no positions.
2. **The shadow.** A finite cut of the whole: the low-dimensional, classical, deterministic part. Space and the fluid live here.
3. **Registration.** The only irreversible thing. The shadow records a relative, local difference, exports the unrecorded distinctions to the whole, and pays heat.
4. **Time.** A count of registrations. Every registering system keeps its own count, so there are as many clocks as there are systems, and no clock belongs to all of them. Two systems share time only to the extent that they register each other. Comparing a pair gives the inside count (what a system registers of itself) and the outside count (what the other registers of it); that is one comparison among many.
5. **Movement and viscosity.** Movement is the whole's reversible dynamics seen in the shadow. Viscosity is the registration of that movement.
6. **Hand-over.** When movement outruns registration, the shadow's classical description stops predicting. Nothing singular happens in the whole.
7. **Instances.** A fluid core near blowup, a neural assembly between commits, a horizon and a thermal state are the same structure with different numbers.

## What the core proves

A history is parametrised by a preordered set `P`. The parameter is a label: every definition is unchanged by a monotone surjective relabelling (`unending_reparam_iff`, `ends_reparam_iff`, `Shares.reparam`). That is how "reality is unclocked" enters the mathematics.

| Object or theorem | Statement |
| --- | --- |
| `TickCount P` | The cumulative count of one system's registrations along the history. Its time is that count. |
| `Unending`, `Ends` | The count exceeds every number; the count is bounded. |
| `SharedClock A B` | Each count advances at a rate bounded above and below by the other's. |
| `sharedClock_equivalence` | Sharing a clock is an equivalence relation. The systems along a history fall into classes; each class is one time. |
| `ends_of_budget` | A count whose ticks are each paid at a fixed price from a nonnegative budget ends. |
| `no_shared_clock` | An unending count and an ending count share no clock. |
| `no_global_clock` | In any family of systems that contains an unending count and an ending count, no count shares a clock with every member. |
| `dilation_unbounded` | From any moment, the unending count advances by any amount while the ending count advances by at most a fixed amount. |
| `two_clocks` | The pairwise case in full: an unending inside count, an outside count paid from a budget. |

`sharedClock_equivalence` and `no_global_clock` are point 4: many clocks, grouped by who registers whom, with no clock over all of them. `two_clocks` is point 6 for one pair. The outside count of a finite-energy system ends; if its inside count is unending, the two decorrelate, and inside time per outside tick is unbounded. Both earlier readings of a blowup, "registered time stops" and "registered time diverges", are this theorem seen from the two sides.

## Instances so far

| Instance | Where | Status |
| --- | --- | --- |
| Fluid, inside count | `fluidCount`, `fluidCount_unending`, `fluid_two_clocks` (from `EmergentNavierStokes`) | Proved, given divergent registered time |
| Thermal clock | `thermalCount`, `thermal_shares`: two thermal clocks share a clock at ratio `τ₁/τ₂` | Proved |
| Static gravity | `RegistrationClock.placeCount`, `places_share`, `static_places_share`: one count per place; any two places share a clock at the ratio of redshifted temperatures; at Tolman–Ehrenfest equilibrium all places agree tick for tick | Proved |
| Cuts of one whole | `cutCount`, `cutCount_unending`, `cuts_no_shared_clock`, `cuts_no_global_clock` (`RegistrationCoreCuts`): each finite cut of a reversible whole keeps its own count of merged bits; a merging cut and a reversible cut share no clock; no count is shared by every cut | Proved |
| Change without time | `change_without_time`: a reversible whole with no fixed state changes at every step while every reversible cut keeps the count zero. `tick_iff_collapse`: the count advances exactly when the update merges distinct memory states | Proved |
| Horizon | `Horizon.insideCount`, `outsideRecord`, `horizon_two_clocks` (`RegistrationCoreHorizon`): the infalling clock's own count is unending; the distant record of its ticks agrees with it before the crossing and then stops; they share no clock. Same conclusion as `fluid_two_clocks` | Proved, with the horizon entered as the definition of the record |
| Horizon from the metric | `Schwarzschild.trapped_segment`, `OutgoingRay.trapped`, `OutgoingRay.escapes`, `never_registered`, `record_eq_outsideRecord`, `horizon_two_clocks_derived` (`RegistrationCoreSchwarzschild`): outgoing Eddington–Finkelstein null rays from `r ≤ r_s` stay at `r ≤ r_s`; for a radially infalling emitter the distant record is `Horizon.outsideRecord`, now a theorem. See [REGISTRATION_GR.md](REGISTRATION_GR.md) | Proved; the record identity uses the named hypothesis `OutsideSignalsGlobal` (outside signals exist for all later advanced time); the cap at `τh / τ₀` uses the metric alone |
| Moving clocks | `Kinematics.inertialCount`, `inertial_shares`, `inertialCount_frame`, `reciprocal_dilation`, `twin_roundTrip`, `twin_reverse_triangle` (`RegistrationCoreKinematics`): a clock at `v` counts `t √(1 − v²)/τ₀`; any two massive inertial clocks share a clock at `√(1−v₁²)/√(1−v₂²)`; the count between two events is the same in every frame; a round trip registers strictly fewer ticks | Proved |
| Light | `lightlike_ends`, `light_no_shared_clock`, `light_no_global_clock`, `photon_change_without_ticks`: a lightlike count is constant, shares no clock with any massive one, and no clock is shared by a family containing both | Proved |
| Accelerated clock | `rindlerCount`, `rindler_inertial_no_common_clock`, `rindler_two_clocks`, `unruhCount_own`: an accelerated count and an inertial count are both unending and share no clock; the Rindler horizon's record is `Horizon.outsideRecord` from light rays; at its Unruh temperature a thermal clock ticks once per `2π` of rapidity | Proved |
| Fluid, outside count | `Fluid.dissipationCount`, `dissipationCount_ends`, `fluid_outside_two_clocks` (`RegistrationCoreFluid`): energy handed to the bath in fixed quanta along Galerkin Navier–Stokes. It is a count only because viscosity gives the exchange a sign; it ends, and shares no clock with any unending count | Proved (Galerkin truncation) |
| Folds | `FoldClock.foldCount`, `foldCount_unending`, `foldCount_rate`, `foldRate_le`, `le_foldRate`, `wholeFoldCount_ends`, `fold_no_global_clock`, `fold_durability` ([FOLDS.md](FOLDS.md)): each finite cut of the prime oscillators counts its own folds; the count is unending at the long-run rate `∫ f d(Haar)`, between two multiples of `(ε/π)^|s|` for a fold of tolerance `ε`; the whole is folded once and its count ends; no count is shared by the cuts and the whole | Proved |
| Metatime from the fold | `FoldClock.forwardShift_hasIntrinsicForwardArrow`: the label shift on the forward orbit from the fold is a `Metatime.InjectiveWhole` with an intrinsic forward arrow, the fold having no predecessor; on the orbit closure or the two-sided orbit the shift is a bijection with no arrow | Proved |
| Registered clock | `workCount`, `ownTimeCount`, `work_le_rate_ownTime` (from `Metatime`) | Proved |
| Heat of registration | `RegistrationHeat` (`RegistrationHeat/Law`): a count in bits, a temperature and a heat ledger with `δQ ≥ T · k_B ln 2 · ΔN` and no heat where the count does not advance; `heat_eq_zero_iff`, `no_registration_no_heat_no_time`. See [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md) | Proved |
| Heat of a collapse, finite cut | `collapse_heat_ge`, `collapse_free_iff`, `cut_step_heat_ge`, `cut_tick_iff_heat` (`RegistrationHeat/Collapse`): every process carrying out a step pays at least `k_B T ln 2` per bit merged (second law, uniform prior on the compatible states); a step can be done at zero heat exactly when nothing is merged; the count advances exactly when some realised branch cannot be done without heat | Proved |
| Quantum count | `QuantumHistory.entropyCount`, `quantum_tick_iff_collapse`, `quantum_change_without_time`, `quantumHeat` (`RegistrationHeat/Collapse`): von Neumann entropy produced by unitaries and pinchings, in bits, is a count; it advances exactly where there is coherence across blocks; with no measurement it stays zero while the state changes | Proved; the ledger is the reversible one, and `RecordedQuantumHistory.quantum_heat_law` (`RegistrationHeat/QuantumBound`) proves it is the floor once the labels fill a finite record |
| A clock costs | `unclocked_le_clocked`, `clock_saving_unbounded`, `clock_costs` (`RegistrationHeat/ClockCost`): a computer with one global clock registers at least as much as the cuts it simulates, and unboundedly more when one cut is reversible | Proved, for the full-register clocked computer (a model) |
| Lost registrations, Unruh rate, Jacobson | `Horizon.lostCount`, `rindler_lost_eq`, `schwarzschild_lost_eq`, `unruh_temperature_is_tick_rate`, `pencilHeat`, `einstein_of_registration` (`RegistrationHeat/Horizon`): the registrations the outside never receives are a count; `T_U` is `ħ` times the Unruh count's tick rate; Jacobson's Clausius input is the registration heat law at `T_U` plus the area law | Proved; named hypotheses `NullEnergy`, `PencilRegistration.area_law` |
| Heat of dephasing from the oscillators | `collapse_coupledModes`, `TripleCoupling.forced_merge`, `RecordHistory.heat_ge` (`RegistrationHeat/Oscillator`, `RegistrationHeat/Capacity`): collapse on the prime torus is the pinching onto labels fixed by the cut; the `n³` triple-coupled modes give `3 ln n` of label per collapse; a record of `n^w` states merges at least `(3 − w) ln n` of it, paid by the second law; `vonNeumann_pinch_sub_le` (`S(Pρ) − S(ρ) ≤ H(p)`) is the quantum form | Proved; named hypotheses `RecordHistory.fresh`, `TripleCoupling` (inhabited) |
<<<<<<< HEAD
=======
| Quantum count | `QuantumHistory.entropyCount`, `quantum_tick_iff_collapse`, `quantum_change_without_time`, `quantumHeat` (`RegistrationHeat/Collapse`): von Neumann entropy produced by unitaries and pinchings, in bits, is a count; it advances exactly where there is coherence across blocks; with no measurement it stays zero while the state changes | Proved; the quantum ledger takes Clausius with equality |
>>>>>>> origin/main
| One heat law | `one_heat_law`, `clockHeat`, `clockHeat_tickRate_deeper` (`RegistrationHeat`): the quantum history and the horizon pencil obey the same law with equality; the registration clock obeys it as an inequality, and at Tolman equilibrium deeper places register faster | Proved |
| Oscillator logic | `OscillatorLogic.reversible_gates_count_zero`, `layer_tick_iff`, `reversible_free_threshold_ticks` ([OSCILLATOR_LOGIC.md](OSCILLATOR_LOGIC.md)): bits are phases 0 and π against a reference mode; NOT and XOR are phase shifts and keep a cut's count at zero; every gate of two or more bits (AND, OR, majority as thresholds on summed phasors) merges inputs, so on one reversible whole its layer's count is unending and shares no clock with a reversible layer | Proved |

## Still to refit

Each is a separate change. Until it is done, the module named keeps its own notion of time.

- **Fluid, inside count without an assumed clock.** The channel clock on `premise-p` gives divergence from the bath model; use it for `hdiv`.
- **The commit law.** A neural assembly between commits: the wait for `M` incommensurate oscillators to align, from `TimeInfiniteD`. This is the instance behind *Coherence Time* (BioSystems 263, 105755).
- **Horizon from a metric.** Done in `RegistrationCoreSchwarzschild`, except `OutsideSignalsGlobal` (existence of the outside signals for all later advanced time).
- **Moving clocks.** Done in `RegistrationCoreKinematics`. Still open: a general timelike worldline as an integral count.
- **Clock gauge.** `Clocks.shiftAction`: say how loop products relate to counts.
- **The spine.** `Spine.emergent_spacetime_with_time` (`SpineEmergentTime`) adds `EmergentTimeClause` to the seven clauses without changing `SpinePremises`. Folding it into `emergent_spacetime` itself is a change to `Spine.lean` for the lead.

## What is not claimed

The core does not show that any physical system has an unending inside count or a budgeted outside count. Those are the instance theorems. The core fixes what the words mean so that the instances cannot disagree about them.
