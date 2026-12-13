# Nine fourths

[![Verify](https://github.com/todd866/nine-fourths/actions/workflows/verify.yml/badge.svg)](https://github.com/todd866/nine-fourths/actions/workflows/verify.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean/mathlib/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

A high-dimensional reversible whole has no global clock and no faithful finite separated-product record; any finite cut that keeps fresh records must merge histories and pay Landauer erasure heat, generating a local thermodynamic arrow and an update-sensitive clock. Under local horizon balance and bounded record maintenance, those finite-cut constraints select three spatial dimensions (`d = 3`), Einstein's field equation, and a `9/4 = 3 × 3/4` Kolmogorov-cascade-to-horizon area chain, while matching established quantum, gravitational, cosmological, and physical-chemistry bounds. Readers coming from the submitted *BioSystems* manuscript can jump directly to [For readers of the BioSystems paper](#for-readers-of-the-biosystems-paper).

## The capstone theorem: `emergent_spacetime`

The single canonical entry point of the `lean/mathlib` library is [`Unification.Spine.emergent_spacetime`](lean/mathlib/Unification/Spine.lean#L951), a seven-way conjunction over [`SpinePremises`](lean/mathlib/Unification/Spine.lean#L157):

- **Bulk (`BulkClause`):** Minkowski space admits no boost-invariant global central clock; finite matrix multiplication has no separated cut description and its continuum / infinite counterparts have infinite border rank; real separated matrix-multiplication rank satisfies `ω ≤ 9/4` unconditionally and `ω = 9/4` under the external lower bound; and a reversible whole undergoes nontrivial zero-cost change with Poincaré recurrence.
- **Fixed sector (`FixedSectorClause`):** clock-shift invariant observables on nonzero pair data are precisely functions of closed loop products, polynomial clock records are combinations of closed-loop monomials, word traces classify semisimple complex matrix wholes up to simultaneous similarity, and Lax flows conserve their characteristic polynomial and all trace Casimirs.
- **Mobile sector (`MobileSectorClause`):** any finite cut of a forward or injective whole with persistent memory merges generates an unbounded update-sensitive clock bounded by Landauer heat while exporting merged distinctions; finite-capacity overflow forces collisions and a heat-minimising compressing code; closed-loop steering advantage over open-loop replay is bounded by `k_B T · I(code; whole)`; and the registered past leaves *which* merge occurs undetermined while ruling out complete self-records.
- **Records (`RecordsClause`):** Clausius entropy production equals KL divergence for Gibbs relaxation and `(⟨W⟩ − ΔF) / T` for detailed-balance protocols; Premise P follows from the Second Law plus fixed finite memory; clean records on a full memory require erasure; finite-dimensional quantum measurement is unitary dilation plus partial-trace pinching with entropy jump `D(ρ ‖ P(ρ))`; marginal-cut correlation discard discharges `StosszahlansatzBridge`; and Planck-grain volume filling collides past an explicit threshold.
- **Emergent spacetime (`EmergentSpacetimeClause`):** finite acyclic causal graphs yield strict partial orders with relativity of simultaneity across linear extensions; Einstein's 1905 postulates force Lorentz boosts preserving causal cones and matching Physlib's `LorentzGroup`; Malament's timelike-curve premise fixes topology; bounded record maintenance uniquely selects spatial dimension `P.spatialDim = 3` (discharging local-CLT random-walk return asymptotics, `CleanOverwriteHypothesis`, and horizon registrars); Unruh temperature and Einstein's field equation follow from canonical Second-Law horizon balance; and cut erasure chains into horizon area (`horizonArea < (ln 2 / 32) Re^(9/4) ℓ_P² ≤ 4 ln 2 ℓ_P² · I_bits ≤ ΔA`).
- **Matches observation (`ObservationMatchClause`):** Busch's Born rule and Tsirelson / Bell–CHSH Schmidt-rank certification; Schwarzschild Landauer evaporation, Kerr–Newman Smarr identity, and LIGO GW150914 / GW250114 area-law comparisons; optical-clock path-dependent proper time and torsion-balance `d = 4` exclusion; First Friedmann equation with emergent `Λ`, exact horizon vacuum density, and cosmic-web `1/2` fraction; 2014 Landauer and 2010 Szilard anchors; K41 `-1/3` and `3/4` cascade laws from a self-similar single-bath interface; and unimodal ENAQT, Kramers, Marcus, and kinetic-proofreading turnovers.
- **Per-pulse laws (`PerPulseLawsClause`):** attractive nested multi-band oscillator hierarchies maximise phase-space contraction precisely at `JointPulse`, squeeze all `(∑ N_b) − M` relative phases to a one-dimensional neutral kernel, advance cut time and dissipate Landauer heat per pulse with minimal period set by the slowest band `1 / f₀`, and yield Page–Wootters zero-cost unread relational evolution versus paid registered clock readings.

`Unification.Spine.emergent_spacetime` builds with zero `sorry`, zero `admit`, zero user-declared axioms, zero `native_decide`, and depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Spine map (items 1–7)

| Spine item | Clause in [`Spine.lean`](lean/mathlib/Unification/Spine.lean) | Main theorems used |
| --- | --- | --- |
| **1. Bulk** | [`BulkClause`](lean/mathlib/Unification/Spine.lean#L518) | `no_central_clock`, `not_exists_central_clock_4d` ([`Simultaneity.lean`](lean/mathlib/Unification/Simultaneity.lean)); `no_lorentzGroup_invariant_clock` ([`Physlib/Bridges.lean`](lean/mathlib/Unification/Physlib/Bridges.lean)); `matMulLaw_carriesWhole` ([`QuantumClassical.lean`](lean/mathlib/Unification/QuantumClassical.lean)); `cuts_do_not_fix_whole` ([`Whole/CutsVsWhole.lean`](lean/mathlib/Whole/CutsVsWhole.lean)); `fullSymTriadLaw_no_finite_borderRank`, `infMatMulLaw_borderRank_eq_top` ([`InfiniteWhole.lean`](lean/mathlib/Unification/InfiniteWhole.lean)); `separatedOmega_le_nine_fourths`, `externalOmegaNineFourths_implies_omega_eq_nine_fourths` ([`OmegaUpper.lean`](lean/mathlib/Unification/OmegaUpper.lean)); `contrast_identity_vs_nontrivial_reversible_evolution` ([`StationaryWholeClock.lean`](lean/mathlib/Unification/StationaryWholeClock.lean)); `recurrence` ([`ReversibleSurvival.lean`](lean/mathlib/Unification/ReversibleSurvival.lean)) |
| **2. Fixed sector** | [`FixedSectorClause`](lean/mathlib/Unification/Spine.lean#L552) | `shiftInvariant_iff_factors_through_cycles`, `exists_noninvariant_entry_of_card_ge_two` ([`Clocks.lean`](lean/mathlib/Unification/Clocks.lean)); `pairDataLaw_dichotomy` ([`QuantumClassical.lean`](lean/mathlib/Unification/QuantumClassical.lean)); `clockRecord_iff_closedLoops` ([`Quantum/Records.lean`](lean/mathlib/Unification/Quantum/Records.lean)); `lax_isospectral`, `lax_trace_powers` ([`Quantum/Dynamics.lean`](lean/mathlib/Unification/Quantum/Dynamics.lean)); `loopRecords_determine_up_to_conjugacy` ([`LoopsDetermine.lean`](lean/mathlib/Unification/LoopsDetermine.lean)) |
| **3. Mobile sector** | [`MobileSectorClause`](lean/mathlib/Unification/Spine.lean#L582) | `arrow_at_the_cut_forward`, `arrow_at_the_cut_injective` ([`TimeFromReversibleWhole.lean`](lean/mathlib/Unification/TimeFromReversibleWhole.lean)); `P'.forced`, `H2'.minimum`, `FW.not_which`, `FW.no_selection_from_record`, `FW.no_self_record` ([`Premises.lean`](lean/mathlib/Unification/Premises.lean)); `feedback_work_bound`, `steering_advantage_le_info` ([`FeedbackBound.lean`](lean/mathlib/Unification/FeedbackBound.lean)) |
| **4. Records** | [`RecordsClause`](lean/mathlib/Unification/Spine.lean#L642) | `relaxation_production_eq_kl`, `equilibrium_production` ([`GibbsClausius.lean`](lean/mathlib/Unification/GibbsClausius.lean)); `steady_registrar_heat`, `record_rate_heat` ([`RecordPrice.lean`](lean/mathlib/Unification/RecordPrice.lean)); `record_requires_erasure` ([`RecordRequiresErasure.lean`](lean/mathlib/Unification/RecordRequiresErasure.lean)); `partialTraceRight_measurementDilation`, `vonNeumann_pinch_sub_eq_relEnt`, `vonNeumann_pinch_gt_iff` ([`MeasurementAsErasure.lean`](lean/mathlib/Unification/MeasurementAsErasure.lean)); `classical_cut`, `measurement_ceiling`, `volume_filling_collides_beyond_explicit_size` ([`PhysicsSpine.lean`](lean/mathlib/Unification/PhysicsSpine.lean)); `coarseEntropyIncreaseBits_eq_mutualInfoBits`, `registrar_discarded_correlation_heat_ge` ([`StosszahlFromErasure.lean`](lean/mathlib/Unification/StosszahlFromErasure.lean)) |
| **5. Emergent spacetime** | [`EmergentSpacetimeClause`](lean/mathlib/Unification/Spine.lean#L712) | `CausalGraph.isStrictOrder_ancestor`, `causally_related_never_reversed`, `unrelated_events_orderable_oppositely`, `boost_preserves_minkowskiCausalLt`, `minkowski_spacelike_flips` ([`CausalTime.lean`](lean/mathlib/Unification/CausalTime.lean)); `einstein_postulates_force_lorentz_boost` ([`Simultaneity.lean`](lean/mathlib/Unification/Simultaneity.lean)); `mem_lorentzGroup_iff_jacobson_isometry` ([`Physlib/Bridges.lean`](lean/mathlib/Unification/Physlib/Bridges.lean)); `causalCharacter_invariant` ([`Physlib/Relativity.lean`](lean/mathlib/Unification/Physlib/Relativity.lean)); `stable_dimension_gaussPotential_iff_three` ([`OrbitStability.lean`](lean/mathlib/Unification/OrbitStability.lean)); `finite_variance_pins_nine_fourths` ([`ResetFromCollisions.lean`](lean/mathlib/Unification/ResetFromCollisions.lean)); `ledger_maintenance_bounded_iff_d3_srw` ([`PolyaReturns.lean`](lean/mathlib/Unification/PolyaReturns.lean)) via [`spatialDim_eq_three_of_premises`](lean/mathlib/Unification/Spine.lean#L452); `measurer_temperature`, `measurer_temperature_unique`, `einstein_iff_canonical_landauer_ledgers_balance` ([`MeasuredSpacetime.lean`](lean/mathlib/Unification/MeasuredSpacetime.lean)); `selfSimilarCutoff_implies_uniformExcessCutoff` ([`OneInterface.lean`](lean/mathlib/Unification/OneInterface.lean)) and `viscous_arrow_d3_ordered_area_chain` ([`InterlockChains.lean`](lean/mathlib/Unification/InterlockChains.lean)) via [`viscous_arrow_d3_area_chain_of_premises`](lean/mathlib/Unification/Spine.lean#L471) |
| **6. Matches observation** | [`ObservationMatchClause`](lean/mathlib/Unification/Spine.lean#L800) | `busch_mstate_unique` ([`Physlib/Bridges.lean`](lean/mathlib/Unification/Physlib/Bridges.lean)); `classical_chsh_average_le`, `CHSHObservables.norm_expectation_le`, `bell_chsh_eq` ([`TsirelsonBridge.lean`](lean/mathlib/Unification/TsirelsonBridge.lean)); `certifies_schmidt_rank_gt_one` ([`Anchors/BellCHSH.lean`](lean/mathlib/Unification/Anchors/BellCHSH.lean)); `evaporation_at_landauer_bound` ([`BlackHole.lean`](lean/mathlib/Unification/BlackHole.lean)); `smarr_kerr_newman` ([`KerrNewman.lean`](lean/mathlib/Unification/KerrNewman.lean)); `kerr_area_sum_lt_remnant_over_box`, `gw250114_initial_pos` ([`Anchors/AreaTheoremGW150914.lean`](lean/mathlib/Unification/Anchors/AreaTheoremGW150914.lean)); `witness_broken_proper_time_lt_straight`, `fig2_moving_leg_has_less_proper_time` ([`Anchors/PathDependentTime.lean`](lean/mathlib/Unification/Anchors/PathDependentTime.lean)); `measuredWindow_excludes_d4` ([`Anchors/InverseSquareLaw.lean`](lean/mathlib/Unification/Anchors/InverseSquareLaw.lean)); `friedmann_first_equation_of_registration_and_continuity` ([`Cosmology.lean`](lean/mathlib/Unification/Cosmology.lean)); `horizon_record_vacuum_density_exact` ([`Foundations.lean`](lean/mathlib/Unification/Foundations.lean)); `filament_add_node_mass_eq_half` ([`CosmologicalDelta.lean`](lean/mathlib/Unification/CosmologicalDelta.lean)); `floor_inside_measured_interval`, `heat_excess_lt_of_assumed_ceiling` ([`Anchors/LandauerErasure.lean`](lean/mathlib/Unification/Anchors/LandauerErasure.lean)); `measured_excess_below_feedback_bound` ([`Anchors/SzilardEngine.lean`](lean/mathlib/Unification/Anchors/SzilardEngine.lean)); `selfSimilar_derives_k41`, `selfSimilarCutoff_ratio_eq` ([`OneInterface.lean`](lean/mathlib/Unification/OneInterface.lean)); `enaqtLorentzian_turnover`, `kramersTurnover_properties`, `marcusRate_le_peak`, `proofreading_sharp_dissipation_bound` ([`RegistrationAssistedTransport.lean`](lean/mathlib/Unification/RegistrationAssistedTransport.lean)) |
| **7. Per-pulse laws** | [`PerPulseLawsClause`](lean/mathlib/Unification/Spine.lean#L884) | `contractionRate_max_iff_jointPulse`, `pulse_dimensional_squeeze`, `slow_pulse_grain_and_fast_info` ([`NestedPulse.lean`](lean/mathlib/Unification/NestedPulse.lean)); `pageWootters_relational_evolution`, `clock_registration_pinch_and_heat`, `unregistered_relational_time_zero_cost_no_arrow` ([`StationaryWholeClock.lean`](lean/mathlib/Unification/StationaryWholeClock.lean)) |

## Premises, grouped by class

Every theorem in `lean/mathlib` is conditional only on explicit parameters; nothing is introduced via global `axiom`. Inside [`Spine.lean`](lean/mathlib/Unification/Spine.lean), premises already proved elsewhere in the repository are **discharged inside the proof** rather than carried in [`SpinePremises`](lean/mathlib/Unification/Spine.lean#L157):

- **Discharged inside the proof (not assumed in `SpinePremises`):**
  - `CleanOverwriteHypothesis` (discharged by [`canonicalCleanOverwrite`](lean/mathlib/Unification/Spine.lean#L120) from `Chain.idealBitCycle`);
  - Local horizon and FLRW apparent-horizon registrars with temperature matching (discharged by `Chain.horizonRegistrar` and [`canonicalBathRegistrar`](lean/mathlib/Unification/Spine.lean#L136));
  - Simple random-walk local-CLT return asymptotics `hp` (discharged by `PolyaReturns.srwEvenReturnProb_local_clt_bounds`);
  - `IsUniformExcess`, `eBit`, and K41 scaling rates (discharged by `OneInterface.selfSimilarCutoff_implies_uniformExcessCutoff`);
  - `StosszahlansatzBridge` (discharged by `StosszahlFromErasure.coarseEntropyIncreaseBits_eq_mutualInfoBits` and `registrar_discarded_correlation_heat_ge`);
  - `H1.record_resolves_kolmogorov` (discharged via `Interlock.DimFlowRecorder.k41_channel_lower` at derived `d = 3`);
  - Unruh temperature `T_U = ħ c / (2π ℓ)` (derived in `MeasuredSpacetime.measurer_temperature` and `measurer_temperature_unique`), Premise P from the Second Law + finite memory (`RecordPrice`), Clausius production for Gibbs relaxation and detailed-balance protocols (`GibbsClausius`), and the constructive matrix-multiplication upper bound `ω ≤ 9/4` (`OmegaUpper.separatedOmega_le_nine_fourths`).

The remaining inputs in [`SpinePremises`](lean/mathlib/Unification/Spine.lean#L157) fall into four explicit classes (matching the field labels in `Spine.lean` and the premise audit in [`docs/PREMISES.md`](docs/PREMISES.md) and [`survey/SPINE_ENTRY_AUDIT.md`](survey/SPINE_ENTRY_AUDIT.md)):

1. **Physics inputs** (established physical principles and domain modelling structures):
   - Fundamental constants `pc : BlackHole.PhysicalConstants`, positive Schwarzschild mass `M_bh`, candidate spatial dimension `spatialDim ≥ 1` (not fixed to `3` in advance; `emergent_spacetime` proves `P.spatialDim = 3`), local `(d + 1)`-dimensional coordinate region `spacetimeRegion`, local measurer field `measurerField` with balanced Rindler Clausius ledgers `ledgersBalance`, weak-field Gauss/Poisson limit `weakField`, and a circular equilibrium with bounded simple-random-walk record-maintenance heat (`maintainsOrbit`).
   - Single-bath zero-storage dyadic shell cascade `cascade` with a self-similar cutoff interface `selfSimilar`, supercritical Reynolds number `hRe_gt`, resolved flow recorder `flowRec`, reversible two-component marginal cut (`marginalStep`, `pA`, `pB`, `hDiscard`), bounding balanced local Rindler horizon (`horMeasurer`, `horBalanced`, `horNull`, `hHorEta`), and finite-memory registrar run `stepRun` erasing at least the discarded mutual information (`hErase`).
   - Conserved FLRW history `flrw` obeying Cai–Kim apparent-horizon balance (`flrwBalance`), and sign-symmetric tidal-tensor probability measure `cosmicWebMeasure` with zero singular-set measure (`cosmicWebNeg`, `cosmicWebSing`).
2. **Measurements** (published experimental intervals entered as explicit hypotheses):
   - LIGO GW150914 source-frame mass and remnant-spin intervals (`gwM1 ∈ [32, 41]`, `gwM2 ∈ [25, 33]`, `gwMf ≥ 58`, `gwChi1, gwChi2 ∈ [0, 1]`, `gwChif ∈ [0.60, 0.72]`) and GW250114 lower mass bound (`gw250114M ≥ 30.9`).
   - Loophole-free Bell CHSH lower bound (`bellS ≥ 2.0714`).
   - Optical-clock moving-clock rms speed (`0 < opticalClockV < 10` m/s) and short-range torsion-balance inverse-square window `[52 μm, 3.0 mm]` with fractional deviation `torsionEps < 737 / 763`.
   - 2014 feedback-trap Landauer heat ceiling (`≤ 0.74 k_B T`) and 2010 Szilard feedback excess ceiling (`≤ 0.062 k_B T`).
3. **Conjecture (single physical identification in `SpinePremises`):**
   - **Cut-to-horizon heat export** (`hExport : stepRun.totalHeat ≤ horMeasurer.deltaQ horNull`, [`Spine.lean#L285`](lean/mathlib/Unification/Spine.lean#L285), from [`ErasureIntoGeometry.lean`](lean/mathlib/Unification/ErasureIntoGeometry.lean)): the Landauer erasure heat dissipated by the marginal-cut registrar is bounded above by the Clausius heat flux crossing the bounding local Rindler horizon.
4. **Mathematical statements not proved in `lean/mathlib`:**
   - **Proved theorem, not yet formalized in Lean / Mathlib:** `malament : CausalTime.MalamentTimelikeTopologyPremise MalamentM₁ MalamentM₂` with `hMalamentDist` ([`Spine.lean#L426`](lean/mathlib/Unification/Spine.lean#L426)) — Malament's (1977) theorem that continuous timelike curves determine spacetime topology in past- and future-distinguishing spacetimes.
   - **Proved externally, not in `lean/mathlib` (upstream proof unrefereed):** `omegaLower : RootNineFourths.ExternalOmegaNineFourths` ([`Spine.lean#L434`](lean/mathlib/Unification/Spine.lean#L434)) — the matrix-multiplication bilinear rank lower bound `c · n^(9/4) ≤ Whole.separatedRank ℝ n`. While the upper bound `ω ≤ 9/4` is proved unconditionally in [`Unification/OmegaUpper.lean`](lean/mathlib/Unification/OmegaUpper.lean), the external `ω = 9/4` formalisation ([`openai/math`](https://github.com/openai/math) at commit `3344da5`, where `omega_eq` and `square_exponent` check against Lean's three standard axioms with no `sorry`) is separately bridged in [`lean/omega-bridge`](lean/omega-bridge/README.md) (`omega_lower_is_squeeze`, `compressed_list_is_squeeze`, `formalOmega_lower_bound_via_lists`). Independent upper bounds also appear in [arXiv:2610.30054](https://arxiv.org/abs/2610.30054) and [arXiv:2611.09716](https://arxiv.org/abs/2611.09716).

## Build and audit

<!-- stats -->
656 Lean files, 16,250 theorems and lemmas, 367,409 lines across `lean/` (`lean/core`: 9 files / 433; `Whole/`: 26 files / 322; `Unification/`: 440 files / 12,116; `Speculative/`: 3 files / 32; `Vendor/`: 13 files / 435; `lean/pulse`: 97 files / 2,264; bridges and helpers: 68 files / 648).
<!-- /stats -->

```sh
# 1. Focused capstone build and axiom check (prints #print axioms Unification.Spine.emergent_spacetime)
(cd lean/mathlib && lake exe cache get && lake build Unification.Spine)

# 2. Full Lean + Mathlib build, forbidden-token scan (sorry/admit/axiom/native_decide),
#    and complete theorem-by-theorem #print axioms audit
(cd lean/mathlib && ./verify.sh)

# 3. Core Lean (standard library only, needs elan)
ELAN_TOOLCHAIN="$(cat lean/mathlib/lean-toolchain)" bash lean/core/verify.sh

# 4. Rust exact-arithmetic checks and repository stats/catalogue checks
cargo test --release --locked --manifest-path rust/Cargo.toml
python3 tools/stats.py --check && python3 tools/catalogue.py --check
```

Building `Unification.Spine` runs the `#print axioms` audit block at the bottom of [`lean/mathlib/Unification/Spine.lean`](lean/mathlib/Unification/Spine.lean#L1493), verifying that `Unification.Spine.emergent_spacetime` and all helper and legacy declarations depend only on `[propext, Classical.choice, Quot.sound]`. For the [`v2026.12.03e`](https://github.com/todd866/nine-fourths/tree/v2026.12.03e) snapshot, `Whole`, `Unification`, `Audit`, and their Mathlib dependencies were also exported with `lean4export` and accepted by two independent kernels (`con-leche` and `con-ron`, 708,449 declarations; see [reproduction notes](writeups/records-without-a-clock/records.md#proof-index-and-reproduction)).

## For readers of the BioSystems paper

**The code as submitted** is the tag [`biosystems-submitted-2026-12-05`](https://github.com/todd866/nine-fourths/tree/biosystems-submitted-2026-12-05): it holds every declaration the manuscript's appendix cites, and continuous integration passed on it. Work added since is on `main` and is marked below as added after submission; the paper does not rely on it.

Every statement the paper labels **Theorem** is a declaration in [`lean/pulse`](lean/pulse/README.md), a
self-contained Lean 4.36.0 / Mathlib v4.36.0 project; the paper's appendix names each one. Statements labelled
**Reading** interpret a checked result, and statements labelled **Hypothesis**, above all that a whole does its
arithmetic at exponent nine fourths, are proposals about physical and biological systems, not checked results.
Lean checks that each conclusion follows from its stated premises; whether a tissue meets those premises is a
biological question.

| Paper section | Lean modules |
|---|---|
| The pulse; the three beats | `DimensionalPulse`, `PulseCycle`, `PulseInstances` |
| Information: collision and code, records of records, dephasing, shared correlations, the grain | `CollisionDimension`, `AliasingCode`, `DataProcessingCount`, `Pinching`, `DephasingRecord`, `MonogamyCHSH`, `TsirelsonBound`, `RecordCopy`, `GrainEntropy` |
| Time: clocks, locking, slips | `TwoOscillatorLock`, `PhaseSlipPeriod`, `RecurrenceDepth`, `ClockEntropyCost`, `GraphConsensus` |
| The primes and the Riemann hypothesis | `PrimePulse`, `PrimeClockGap`, `PrimonGas`, `PrimeGasControl`, `TimeRecordMobius` |
| The grain squeeze in the Riemann hypothesis proof | [`lean/rh-bridge`](lean/rh-bridge/README.md): `rh_cap_is_hadamard`, `rh_floor_is_grain`, `rh_star_is_squeeze` (builds against the proof itself) |
| The same squeeze in the ω = 9/4 proof (added after submission) | [`lean/omega-bridge`](lean/omega-bridge/README.md): `omega_lower_is_squeeze`, `compressed_list_is_squeeze` (builds against the proof itself) |
| Spacetime as an order emerging from records (added after submission) | [`lean/spacetime-bridge`](lean/spacetime-bridge/README.md): `RecordSystem`, `minkowski_is_instance`, `lattice_volume_quartic_bounds` (builds against Physlib) |
| Laws and minds as two sectors of one pulse; the forced prime rate; no re-entry; structure before the clock; a pulse that expands and collapses forces a log clock; oscillators give order, recording gives direction; time is metatime registered at a cut; Page-Wootters as the reversible special case (added after submission) | `FixedSector`, `PulseSectors`, `PrimeRateForced`, `NoReentry`, `StructureBeforeClock`, `NestedPulseClock`, `OscillatorArrow`, `MetatimeArrow`, `PageWootters`, `Ingression` in [`lean/pulse`](lean/pulse/README.md) |
| Prediction and observability of the pulse's records, in the low-dimensional corner (added after submission) | `PulseDynamics` (a collapsed record has its own update exactly when its collision classes are preserved by the dynamics; otherwise grouping states by their full future history is the coarsest repair), `PathProductGeometry` (actual path products have rank-one slices; their records are exactly the matrices of rank at most the inner width, so once the hidden width reaches the record width every matrix is reachable), `PathProductDynamics` (two exact records fix every hidden slice only when the hidden width is at most the record width and the rates are known and distinct); notes in [`writeups/pulse-dynamics-geometry`](writeups/pulse-dynamics-geometry/README.md) |

```sh
cd lean/pulse && ./verify.sh   # builds, scans for sorry/axioms, audits every cited declaration
python3 checks/verify_weil_control.py   # interval Weil forms for the 27-state control (needs mpmath)
```

The Riemann hypothesis itself is not proved here: its 2026 proof by Levent Alpöge is independent and separately
checked. `lean/rh-bridge` builds against that proof and shows its decisive comparison is a squeeze between a cap and a
grain, the collapse of a pulse. Continuous integration builds and audits `lean/pulse` on every change.

## Additional companions and layout

- **Bit from It companion:** [`lean/mathlib/Unification/BitFromIt/`](lean/mathlib/Unification/BitFromIt.lean) maps every claim of *Bit from It: Proofs, Ideas, and Machine-Checked Mathematics* to compiled declarations with full axiom and premise residue audits in [docs/BIT_FROM_IT.md](docs/BIT_FROM_IT.md).
- **Multicellular life, surveillance, and ageing:** [`lean/mathlib/Unification/Multicellular/`](lean/mathlib/Unification/Multicellular/) formalises multiscale complexity profiles (`ComplexityProfile.lean`), somatic restraint vs. replicator cheating (`Contract.lean`), kinetic-proofreading surveillance (`Surveillance.lean`), ageing and two-sided immunosenescence (`Ageing.lean`), and the Honest Limit Theorem (`HonestLimit.lean`); plain-English scope in [docs/MULTICELLULAR.md](docs/MULTICELLULAR.md).
- **Guides and catalogues:** [biologists](docs/tracks/BIOLOGISTS.md) · [physicists](docs/tracks/PHYSICISTS.md) · [mathematicians](docs/tracks/MATHEMATICIANS.md) · [sceptics](docs/tracks/SKEPTICS.md) · [illustrated guides](docs/README.md#illustrated-guides) · [module catalogue](docs/CATALOGUE.md) · [premises](docs/PREMISES.md) · [bridges](docs/BRIDGES.md) · [spine audit](survey/SPINE_ENTRY_AUDIT.md) · [changelog](CHANGELOG.md).
- **Repository layout:**
  - `lean/core/` — Core Lean 4 proofs (standard library only).
  - `lean/mathlib/` — Main Lean 4 + Mathlib library (`Whole/`, `Unification/`, `Speculative/`, `Bridges/`, `Vendor/`, [`NeuroImaging/`](lean/mathlib/NeuroImaging/README.md), [`Games/`](docs/GAMES.md)).
  - `lean/pulse/`, `lean/rh-bridge/`, `lean/omega-bridge/`, `lean/spacetime-bridge/` — BioSystems companion project and bridges to external formalisations.
  - `rust/`, `checks/` — Exact-arithmetic verification evaluators and Python scripts.
  - `docs/`, `guides/`, `paper/`, `note/`, `writeups/`, `survey/` — Module catalogue, premises, bridges, guides, drafts, and spine audits.
  - `tools/`, `tests/` — Stats, catalogue, workboard, CI selection tests, and preregistered H1 checks.
- **Downstream:** [42](https://github.com/todd866/42) imports these foundation modules as a Lake dependency pinned to tagged releases.

## Licence

Code and proofs: [MIT](LICENSE). Text: CC BY 4.0. See [CITATION.cff](CITATION.cff) for citation metadata.
