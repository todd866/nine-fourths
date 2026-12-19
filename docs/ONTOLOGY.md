# The ontology, in plain words

Read this before working on physics in this repository. These are the programme's standing premises, as its author has stated them. Reason from them. Do not rediscover them, re-explain them back, or attach caveats that restate them. Technical premises and what is derived from what are in [PREMISES.md](PREMISES.md); this page is the picture they serve.

## Premises

0. **Change is upstream of time.** A reversible system has change but no time. Measurement is dimensional collapse: degrees of freedom that were distinct are identified, irreversibly. Time is the count of those collapses. So change comes first, measurement second, time third; nothing needs time in order to change.
1. **Reality is unclocked.** There is no global time. Time emerges from registration (measurement). Clock rates depend on mass and energy. Time does not stop even at a horizon.
2. **"High-dimensional" means degrees of freedom.** It never means extra spatial directions.
3. **Spacetime is downstream.** Three-dimensional space and clocked time are the shadow of a higher-dimensional whole. The record is the low-dimensional thing, and a shadow is a dimensional reduction: nothing is the shadow of the record. (Author, 19 December 2026.)
4. **The whole is modelled by prime-rooted oscillators.** Modes at frequencies log p, with reversible, energy-conserving evolution. This is the default high-dimensional model here.
5. **The world is a mix.** Real systems, biology especially, combine low-dimensional classical determinism with high-dimensional reversible non-determinism. A model needs both, and the question is where the boundary sits.
6. **Many clocks.** Every registering system keeps its own count of registrations, so there are as many clocks as there are systems and no global clock. Two systems share time only to the extent that they register each other. Comparing any pair gives an inside count (what a system registers of itself) and an outside count (what the other registers of it). A blowup, a horizon and a mind between commits are the same case: the inside count runs on while the outside count stops.
7. **Causation is not a temporal relation.** What injects new information is upstream of what is measured.
13. **A clock costs, and the universe does not pay for one.** Running a clock is registration, and registration has a thermodynamic cost. A clocked computer doing a job pays that cost at every step for every part. The universe would not pay it unless it had to, and it does not have to: the whole changes reversibly and only what is registered is paid for. So the cost of a clocked simulation of a system is never the system's own cost. (Author, 18 December 2026.)

## The folds

Stated by the author on 18 December 2026. The glosses are a reading; the mathematics cited is standard.

**The substrate.** The underlying oscillatory substrate does not oscillate in three spatial dimensions, or in an added gravitational or electrical dimension. It oscillates in an infinity of possible modes, and it contains no rules. The folds are patterns in that high-dimensional geometry, upstream of three-dimensional spacetime: large collective modes that let parts of it communicate. Each fold adds a dimension, and with it a kind of information that can be represented: the first gives yes/no logic, the second the primes, and so on.

**The first question.** For an oscillatory system the first question is how logic is encoded in oscillatory modes: how dimensions are used as logical rules. That is how such a system is programmed as a computer, and it is how biology and physics work.

1. **Before the first fold there can be no logic.** The undivided whole has no distinguishable states, so nothing in it can carry a truth value. It has change (its resonances) and nothing else. Logic, and so any formal proof, lives downstream of the first fold and cannot define what is upstream of it.
2. **The first fold is the first axis of condensation.** For the prime system, ζ is the partition function, with the real coordinate as inverse temperature (the measurement axis) and the imaginary coordinate as the reversible direction (the resonance axis). The system has a phase transition at real coordinate 1 (Bost–Connes): one symmetric state on the hot side, many distinct states on the cold side. The zeros of ζ, on the line ½, are the resonances of the hot side.
   **The first fold creates metatime.** Before it, change is reversible and has no direction (`Metatime.unitary_change_time_symmetric`). The fold gives an order, before and after, with no clock and no count: an evolution that loses nothing but has states with no predecessor (`Metatime.InjectiveWhole.HasIntrinsicForwardArrow`). Metatime is that order. Time, the count of registrations, comes later and is kept separately by each system.
3. **The primes are the second fold.** The product over primes converges only on the cold side. Separate primes exist only after the first fold; before it there are only the collective resonances. Zeros and primes describe the same object from either side.
4. **The first fold is not durable until the second.** The whole flips in and out of the first fold: a distinction made reversibly can be unmade. It holds only once there are independent parts to hold it, which is the second fold. So durable distinction, durable order (metatime) and the primes arrive together. Standard support: a system with finitely many degrees of freedom cannot keep a broken symmetry, it tunnels back; a broken symmetry is stable only with infinitely many independent ones. For the prime system the two coincide: the region where the product over primes converges is the region where the symmetry is broken.
5. **The folds oscillate: they happened once and they still happen.** For the whole, total alignment of all the prime oscillators occurs at exactly one label and the history never repeats a state. Through any finite set of primes, to any tolerance, the same alignment occurs again after every label, and is left again after every label. Proved in `Unification/Folds.lean` (`primeFlow_eq_zero_iff`, `primeFlow_injective`, `finite_fold_recurs`, `finite_fold_flickers`, `once_and_again`). "Long ago" is the single fold of the whole; "still today" is its recurrence in every finite cut. As counts (`Unification/FoldClock.lean`, [FOLDS.md](FOLDS.md)): every finite cut's count of its folds is unending, at a rate that falls exponentially with the number of primes it reads; the whole's count is one and ends; no clock is shared by the cuts and the whole.

Open: whether premise 4 should now read that the prime oscillators are the first structure downstream of the whole, with the zeros describing the whole itself. Identifying the first fold with the Big Bang is a proposal, not a result.

## Fluids

8. **The movement (advection) term is the upstream part.** It is infinite-dimensional and reversible, and it is upstream of what is measured.
9. **Viscosity is the measurement.** It is the registration of the motion, not a separate force. A measurement registers only relative motion, locally, which is why its rate is ν|k|² and why uniform motion is undamped.
10. **A blowup theorem is about the clocked model.** Proofs of finite-time blowup assume a time coordinate on ℝ³. They are correct mathematics about that model and make no claim about emergent time.
11. **Blowup marks a hand-over.** It is the point where the clocked three-dimensional model needs the higher-dimensional description. Past it, a purely classical model cannot calculate what happens next, because information is processed reversibly there.
12. **Energy stays finite.** Only the peak grows, as more modes add in phase. The whole stays bounded.

## Light and matter

Stated by the author on 18 December 2026.

14. **Light and matter come from the substrate.** Both are patterns of the infinite-dimensional oscillatory substrate. Neither is a thing placed in spacetime.
15. **Light is what is not measured.** It is timeless: it keeps no count. It does not interact with the main 3+1 record until it does, and at that point it tends to be absorbed by matter.
16. **Matter is oscillating energy tied up in spacetime.** Matter is infinite-dimensional oscillating energy whose amplitude is mostly tied up in spacetime. Spacetime has a main oscillatory mode, and matter is what causes the curvature in it.

17. **No central clock, so no separate parts.** The whole lacks a central clock, but it is entangled to itself in time. As a result there is no classical separation between parts: there is one high-dimensional whole. It evolves at the exponent 9/4, the greatest efficiency possible for matrix arithmetic. (Author, 18 December 2026. One direction is proved: keeping a job's histories apart at one step needs a clock registration for each, and every merging record costs less, `HorizonClock.job_merging_lt_separated`.)

18. **Space is exchange that leaves no record; a horizon measures it.** The spatial portion of spacetime is energy being swapped around in a mode of oscillation that does not leave a record. At a black hole event horizon it does: there the exchange causes a dimensional collapse to a measurement, and the result is an area in place of a three-dimensional volume. (Author, 19 December 2026.)

19. **A horizon has no interior: the 3+1 structure breaks down there.** "A horizon has no interior" is a breakdown in the 3+1 structure of spacetime, the same as the singularity in Navier–Stokes (premises 10 and 11). It does not mean that anything ends: the dimensional structure diffracts into the high-dimensional substrate. (Author, 19 December 2026.)

20. **Structure needs alignment, and alignment is when energy enters the record.** Waves in an infinite-dimensional space have to line up at some point if they are to create any kind of structure. When they do line up, there can be sufficient energy for energy transfer to happen in the spacetime record: enough to erase a bit. (Author, 19 December 2026.)

21. **A fold is a dimensional change from which information can be extracted; its thermodynamics is defined from the inside.** The key to a lot of quantum mechanics is that you can create a kind of fold: a dimensional change from which you can extract information. The thermodynamics of that fold is impossible to measure from the outside, but it can be ontologically defined from the inside. (Author, 19 December 2026.)

22. **Thermodynamics is the study of energy and information; information is energy locked into a configuration.** In an infinite-dimensional substrate where energy moves around, information is produced when the energy gets locked into a certain configuration. This is the cosmology of the folds: a first fold is necessary to have any kind of difference, and a second fold produces the prime numbers. (Author, 19 December 2026.)

23. **The folds are also decoherence.** The mathematics of the primes already talks about temperature, and so it involves thermodynamics. The first fold and the second fold are not only the cosmology of how the universe is created: they are directly relevant to how a pure quantum system experiences decoherence and enters the spacetime record. (Author, 19 December 2026.)

## Stock picture against this ontology

A language model arrives with the textbook picture as its default and falls back to it under pressure. Each row is a place where that default differs from the programme. If a draft answer, brief or docstring matches the left column, it has slipped: rewrite it from the right column. Rows are added whenever the author has to correct a slip.

| Stock default | This programme | In practice |
| --- | --- | --- |
| Time is a background coordinate that physics happens in. | Time is produced by registration. A clock rate is a physical registration rate. | Never treat a change of clock as "just a reparametrisation". Ask what registers. |
| A finite-time blowup is an event the fluid reaches. | It is a statement about the clocked model. In registered time nothing singular is ever registered. | Do not equate growth that is unbounded only as registered time goes to infinity with a blowup. One is an event, the other never happens. |
| The Navier–Stokes question is regularity: does the solution stay smooth? | The question is where the clocked three-dimensional model stops being the right description, and what takes over. | Treat blowup theorems as correct and as marking the hand-over, not as a threat to answer. |
| Viscosity is a dissipative force, or friction with a bath. | Viscosity is the measurement of the motion. Advection is the upstream, reversible, infinite-dimensional part. | Derive viscous terms from what a measurement can register (relative, local), not from a posited damping. |
| Dissipation is energy and information lost. | Nothing is lost from the whole. It is exported from the measured shadow and conserved upstream. | State the conservation law for the whole alongside any loss in the shadow. |
| "Higher-dimensional" suggests extra spatial dimensions. | It means degrees of freedom. | Never add a caveat explaining this. |
| Spacetime is the arena; fields live in it. | Spacetime is downstream of the whole. | Do not require the whole (the oscillators) to have positions. Only measurement is local. |
| Classical and quantum are separate regimes with a limit between them. | Real systems are both at once: low-dimensional classical determinism with high-dimensional reversible non-determinism. | Look for the boundary criterion in the system at hand, not a limit that removes one side. |
| Near a singularity, compute harder with the same classical model. | Past the hand-over a classical model cannot calculate what happens next: the information is processed reversibly. | State where the classical model's validity ends before using it. |
| Randomness is noise occurring in time. | What injects new information is upstream of time. Causation is not a temporal relation. | Do not order causes by a clock. |
| A horizon or a divergence is where time stops. | Time does not stop. Clock rates vary with mass and energy. | Say which clock, and what it registers. |
| Change needs time: a state changes over time, so time comes first. | Change is upstream of time. A reversible system changes without any time passing; time is the count of collapses (`change_without_time`, `tick_iff_collapse`). | Never say a reversible system "evolves in time". A parameter along its history is a label, not a time. Time appears only where something is measured. |
| Measurement reads off a value that was already there in a low-dimensional state. | Measurement is dimensional collapse: it identifies degrees of freedom that were distinct. | Model a measurement as a non-injective update, not as a read-out. |
| Turbulence is a three-dimensional flow; its 9/4 is cells packed into 3D space. | Turbulence is the measurement of a high-dimensional system that lives in infinite-dimensional space upstream of spacetime. Three dimensions belong to the record, and are an output. | Never start a turbulence argument from a 3D mesh. Start from the whole and derive the dimension of the record (`CancellationMeet.coincidence_iff_dim` gives d = 3 from the whole's exponent 9/4 and three-index work). |
| The folds are an analogy to cosmology, or a model applied to it; cosmology is a separate domain with its own evidence. | The folds are the cosmology. The making of any durable record from reversible parts is the same process, so a test of it anywhere is a test of the cosmology. | Never write "away from cosmology" or "by analogy with the early universe". Say which instance of the one process is being tested. |
| "Registered time" is one clock, so at a blowup it either stops or diverges. | Every system keeps its own count. At a blowup the outside count stops and the inside count runs on. | Say whose count. Use `RegistrationCore.TickCount`; do not define a new notion of time in a module. |
| There are two clocks: the system's and the observer's. | There are as many clocks as registering systems. "Two" is what comparing one pair looks like. No clock is shared by all (`no_global_clock`). | Never write "the two clocks" as the ontology. State results for a family of counts; give the pair as a case. |
| Lead with the objection a mathematician would raise. | Reason from the physics first. | Test an objection physically before raising it. Label a referee's objection as a referee's. |
| Two costs of the same job are compared as if both were paid on one clock ("turbulence pays n³, matrix multiplication pays n^(9/4), so they are different numbers"). | Cost upstream of time and cost in the record are different things, and their ratio is time. The whole can cancel and pays n^(9/4); the record cannot cancel and pays n³; n^(3/4) ticks is the difference. | Before saying two quantities disagree, ask which side of registration each lives on. If one is upstream and one is in the record, look for the time between them first. |
| The cost of a process is what a step-by-step simulation of it would cost. | A simulation is a clocked computer and pays for its clock at every step. The whole runs no clock and pays only for what is registered. | Never take an operation count that assumes every part is updated at every tick as the physical cost. State what is registered and count that. |
| The record of a job writes every part of it, so its registrations are the full classical count (n³ for the matrix job), and the only saving is the clock. | The record makes every registration only when no high-dimensional content is left unregistered. That is the fully classical limit. In general one registration merges many histories, the rest stays in the whole, and the registrations made are fewer than the classical count. | Never assume full registration. Say what the readout merges and what it leaves in the whole, count only the registrations made, and treat the full count as the limit with nothing left upstream. |
| A claim of the programme is tested with a quick stock calculation, and a mismatch is reported as "this needs tightening" or "this does not work". | A mismatch found by a calculation that assumed a clock, a mesh or three dimensions says nothing about the claim. | Build the check from the premises above. Only report that something fails after the version built from the ontology fails, and say which premise it used. |
| Light is a field or particle that travels through spacetime along null rays; matter is stuff placed in spacetime, described by a stress tensor that is given separately and then sources curvature. | Both come from the infinite-dimensional substrate. Light is what is not measured: timeless, keeping no count, outside the main 3+1 record until it is absorbed, usually by matter. Matter is oscillating energy whose amplitude is mostly tied up in spacetime, and it is what curves spacetime's main oscillatory mode. | Never start light from a null ray in a given spacetime, or matter from a stress tensor on a given metric. Start from the substrate's modes: which are registered by the 3+1 record (matter), which are not (light), and what absorption registers. Kinematic statements are corollaries. |
| "Spacetime is the shadow of the record", or space modelled as a lattice of record cells that fills the volume. | The record is the low-dimensional thing and a shadow is a dimensional reduction. The spatial portion of spacetime is energy swapped around in a mode of oscillation that leaves no record. Only at a black hole event horizon is that exchange measured, and the measurement is a dimensional collapse: an area, not a volume. | Never say "shadow of the record". Do not put record cells in the bulk of space: bulk exchange is unregistered and costs nothing. Cells belong to the horizon, where the exchange is registered. Ask what makes the exchange irreversible there, and why the record it leaves has one dimension fewer. |
| The record, or anything upstream of spacetime, is described as made of "cells": little boxes with a side length that tile a surface or fill a volume. | Upstream of spacetime there are modes, which are degrees of freedom, and registrations, which are distinctions made. A record is counted in registrations (bits), or in the entries of its matrix. Area is what such a count is called once there is spacetime. | Count degrees of freedom and registrations. Do not give a registration a side length or a position: say "area per registered bit" for the conversion, never "cell size". Keep "cell" only for an entry of the record matrix, as in the paper. |
| 3+1 spacetime is the record (the lead's slip, twice). | 3+1 spacetime is a mode of energy transfer. It is the dominant mode, and the record lives within it. Do not say "spacetime is the record" or "the record of those bits is spacetime". (Author, 19 December 2026.) |

### How to use the table

1. Before sending an answer or a brief on physics, check it against the left column.
2. When the author corrects you, add a row in the same change, with his wording on the right.
3. Put this file's path in every brief given to another agent.

## Where each premise is formalised

| Premise | Modules and docs |
| --- | --- |
| 1 | `LerayRegistration`, `EmergentNavierStokes`, `ThermalTime`, `ModularTime`, `RegistrationHeat/ModularFlow` (a record's time is the flow its own state defines); [EMERGENT_NAVIER_STOKES.md](EMERGENT_NAVIER_STOKES.md), [THERMAL_TIME.md](THERMAL_TIME.md) |
| 3, 4 | `PrimeOrbitStates`, `HilbertHydrodynamics/OrbitSector`, `PrimeBathArrow`, `BlowupHandover` |
| 5 | `QuantumClassicalCrossover`, `TimeFromReversibleWhole` |
| 1, 6 | `RegistrationCore` (`two_clocks`), `RegistrationCoreKinematics`, `RegistrationCoreSchwarzschild`; [REGISTRATION_CORE.md](REGISTRATION_CORE.md), [REGISTRATION_GR.md](REGISTRATION_GR.md) |
| 6 | `RegistrationHeat/LostCapacity` (READING: a horizon's entropy is the registrations the outside can no longer make, a supremum over the outside's possible records; `lostCapacity_eq`, `quantumCapacity_eq`, `quantum_not_attained`, `capacity_heat_law`, `capacity_of_stream`, `einstein_of_capacity_links`); [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md) §AC |
| 7 | `CausalTime`; [CAUSAL_TIME.md](CAUSAL_TIME.md) |
| 10, 11 | [METATIME_BLOWUP.md](METATIME_BLOWUP.md) |
| 1, 18 | `RegistrationHeat/LapseRate` (the lapse is the ratio of a record's count to a reference record's count, `StaticRates`, `redshift`; the spatial metric is the exchange's link counts, `LinkLapse.assembled`; `assemble_unique`: unique up to the reference record), `Geometry/StaticEinstein` (`clausius_lapse`: Clausius makes the count ratio obey `ΔN = 4πG N (ρ + tr S)`; `poisson_limit`; `energy_density_flat`: energy density must curve the link geometry); [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md) §AB |
| 19 | `Handover` (`Breakdown`, `Handover`, instances `fluid`, `horizon`, `dustBreakdown`; `who_registers`, `crossing_diffracts`, `noInterior_iff`); [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md) §V |
| 20 | `RegistrationHeat/AlignmentThreshold`, `RegistrationHeat/AlignmentDensity`, `AlignmentRare`, `Folds`; [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md) §X |
| 21 | `RegistrationHeat/FoldThermo` §3–§4 (`trSys_kraus`, `two_wholes`, `no_outside_count`: no record held outside changes when the inside pays for a fold; `inside_cost`: the cost is a function of the inside's own state; `mutualInfo_step`, `bell_fold_only_in_correlation`: the outside sees a fold only through the correlation); [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md) §Y |
| 22 | `RegistrationHeat/FoldThermo` §1–§2 (`fold_is_temperature`: the first fold's `β` is the period of the record's own flow, and the cuts' limit exists exactly where the primes split; `info_eq_locked`, `hasDerivAt_info_locked`: information is `β` times the energy locked, less a relative entropy; `info_eq_zero_iff`: no fold, no difference); [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md) §Y, [CONDENSATION_AXIS.md](CONDENSATION_AXIS.md) |
| 23 | `RegistrationHeat/FoldDecoherence` (the first fold is a reversible copy that registers nothing; a distinction is durable once a part that holds it is lost for ever, and the bit is paid then), `RegistrationHeat/FoldDecoherencePrime` (the prime modes as parts; the finite case); [REGISTRATION_HEAT.md §AA](REGISTRATION_HEAT.md) |
| 24 | `RegistrationHeat/HorizonCollapse` (a registration is forced exactly when the cut cannot undo the exchange: `registers_iff_cannot_undo`, `horizon_links_count_ge`; two-way exchange forces none: `twoWay_buffer_count_zero`), `RegistrationHeat/HorizonForced` (on one history the forced count is the cut's entropy plus the information the crossings carried, and equals the outside's lost capacity at the unfolded reference: `forced_eq_entropy_add_info`, `history_unfolded`, `horizon_whole`; the outside's state is the same whether or not a record beyond makes the forced registrations: `outside_kraus_blind`, `outside_sees_entropy`; under X's `CoherentSupply` a one-way cut forces alignments: `forced_alignment`); [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md) §AG |

Work in progress on premises 8, 9, 11 and 12 (the oscillator derivation of Navier–Stokes, relational viscosity, the reversible hand-over, the finite-energy substrate) is listed in the open pull requests.

## For agents

- The single model that every time module must instantiate is in [REGISTRATION_CORE.md](REGISTRATION_CORE.md). Build from the whole of it, not from one sentence of a brief.

- A new session knows none of this unless it reads this page. Read it first.
- When the author states a premise in conversation that is missing here, add it here in his words, in the same change as the work that uses it.
- Keep two things apart: an objection an outside referee would raise, and something you think is wrong. Label which is which.
