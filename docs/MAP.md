# Map of the Formal Library

This page shows how the Lean 4 + Mathlib modules in `Whole/`, `Unification/`, and `Speculative/` connect into one dependency graph, ending at `Unification.Chain.unification`, `Unification.Spine.spine`, and `Unification.Quantum.quantum_from_nine_fourths`, followed by an accounting of every physical premise, hypothesis, and external input against the theorems that use it.

Every route through the library ends at [`Unification.Spine.emergent_spacetime`](../lean/mathlib/Unification/Spine.lean), and the earlier bundles below are steps toward it.

[When does gravity make a record?](GRAVITY_WRITES.md) connects the restoring-write results to tabletop gravitational entanglement and states the assumptions behind a proposed latency bound.

---

## 1. The web of bridges

Each node names its Lean file and its main proved statement. Each directed edge is labelled with the result used downstream or included in a theorem bundle.

```mermaid
flowchart TD
    %% Core algebraic foundation (Whole/)
    Cuts["Whole/CutsVsWhole.lean: Equal n^2 cuts, no diagonal factorisation of T_n"]
    SepTest["Whole/SeparatingTest.lean: S = M1 adj(M0) M2 - M2 adj(M0) M1 = 0 on diagonal limits, nonzero on T_2"]
    BlockMul["Whole/BlockMul.lean: Block commutator recovers A*B; trace(XYZ) diagonal-gauge invariant"]
    Objections["Whole/Objections.lean: ClockEquiv iff base triangles agree for nonzero data with equal diagonals; cellExp = 9/4 selects d=3 at alpha=1 and alpha=1 at d=3 (alpha > 1/3); polarisation drops linear terms"]
    RecordMatch["Whole/RecordMatch.lean: K41 equal-time NS vertex hosts maximal side of log exponent 9/(4*omega) given log rank exponent omega"]
    ZeitlinWeyl["Whole/ZeitlinWeyl.lean: Weyl shift basis and half-size lift for finite torus fluid"]

    %% Bridge 1: Simultaneity -> Clocks -> QuantumClassical
    Sim["Unification/Simultaneity.lean: Einstein 1905 boosts rule out a free, boost-invariant global clock increasing at fixed position"]
    Clocks["Unification/Clocks.lean: Shift-invariant functions of nonzero pair data factor through closed loop products; entries non-invariant"]
    QC["Unification/QuantumClassical.lean: pairDataLaw dichotomy in the equal-index family, where all legs have size c (CarriesWhole iff alpha ≠ 0 iff S ≠ 0); clocked single-part laws are PartByPart"]

    %% Thermodynamic currency: Landauer -> Registration
    Landauer["Unification/Landauer.lean: Second Law gives Q ≥ k_B T ln 2 for uniform-bit erasure or a complete copy-and-reset cycle"]
    Reg["Unification/Registration.lean: Whole-to-cut heat ratio diverges given an eventual C n^(9/4) product bound and an adequate record"]

    %% Bridge 2 & continuum: Triads, Turbulence, InfiniteWhole
    Triads["Unification/Triads.lean: 3D NS closed triads satisfy S ≠ 0, excluding a two-channel (slice-side) separated form on every truncation K ⊇ witnessK, indep. of nu; the minimal triad response has rank 3 = its largest cut, so it carries no excess (TriadRank)]
    Turb["Unification/Turbulence.lean: K41 N(Re) = Re^(9/4), faster viscous clock lowers Re, adequate recordHeat ≥ kT ln 2 Re^(9/4)"]
    InfWhole["Unification/InfiniteWhole.lean: Finitely supported Z^3 triad law and infMatMulLaw have borderRank = ⊤; no finite record of separated products"]

    %% Bridge 3: Jacobson & Geometry
    Jacobson["Unification/Jacobson.lean: Null-cone lemma and Clausius ↔ Einstein with G_N = 1/(4 hbar eta)"]
    Geometry["Unification/Geometry.lean: Normal-frame Bianchi and equilibrium focusing; Region, Pencils and Clausius give the field equation in d ≥ 3"]

    %% Bridge 4: CodeShadow, CodeTiming, Coherence & CodeOrigin
    CodeShadow["Unification/CodeShadow.lean: Rate-independent shadow within cut size keeps S ≠ 0 at lower minimum heat than separation"]
    Timing["Unification/CodeTiming.lean: SuppliesChange ↔ CodeDriven; on min(v/θ,B) static writes 0 and unbounded response to hard push dilates time"]
    Coherence["Unification/Coherence.lean: Sustained interior capacity log_k|B|, coherence_no_erasure (zero erasure up to capacity; coherence costs a sustaining FlowModel), compress_cheaper"]
    CodeOrigin["Unification/CodeOrigin.lean: First code at overflow floor(log_k|B|)+1, flow_delays_codes, steering_delays_overflow, FeedbackLoop closedRun vs replayRun"]

    %% Quantum branch
    Quantum["Unification/Quantum.lean + Quantum/*.lean: Loop traces, density matrices from positive normalised linear functionals, Busch rule for normalised additive effect probabilities, hbar = 2pi/N, entanglement"]

    %% Hinge & Master Theorem
    Hinge["Unification/Hinge.lean: Packages H1 (turbulent whole), H2 (whole + code layer), and H2Coherent (sustained coherent whole + overflow compression + steering), with finite witnesses at every positive Re and d"]
    Metatime["Unification/Metatime.lean: Change beyond every bounded-rate record on continuous arcs with distinct endpoints; no global registered time"]
    Collapse["Unification/Collapse.lean: 3 is the least dimension at ordinary viscosity whose record exponent beats the n^2 cut floor; mean writes vanish under the cube readout assumptions; separate uniform-density Buchdahl limit"]
    BlackHole["Unification/BlackHole.lean: Schwarzschild lapse gives vanishing work at bounded rate over fixed exterior time; finite proper-time cycloid infall, divergent coordinate time; First Law, Smarr, Landauer energy per equilibrium horizon bit"]
    PhaseCascade["Unification/PhaseCascade.lean: Torus translation nulls (P1, P4b) vs closed triads (P2); cross-cutoff scale flux & bicoherence bound (P3); surrogate & Gaussian zero-cascade theorems (P4a, P4c); viscous damping & collinear shear S=0"]
    KerrNewman["Unification/KerrNewman.lean: Kerr-Newman horizons, ergosphere static-registrar exclusion, ZAMO clock locking, Christodoulou-Ruffini & Penrose bounds, Smarr & partial-derivative First Law, extremal T_H=0 capacity, greybody entropy excess"]
    PageCurve["Unification/PageCurve.lean: Purity & Renyi-2 bounds, bipartite Page-curve turnover & Bell saturation, Lubkin-Page 2-design trace identity, Knill-Laflamme QuantumCodeShadow & [[3,1,2]] qutrit cut-thermal witness"]
    Cosmology["Unification/Cosmology.lean: De Sitter outward registration halt & comoving exit, Gibbons-Hawking fixed- vs varying-Lambda First Law, apparent-horizon heat iff Friedmann with emergent Lambda, holographic Reynolds cap from the K41 cell count"]
    Chain["Unification/Chain.lean: Master theorem Chain.unification bundling Bridges 1-4"]
    Spine["Unification/Spine.lean: Chain.unification AND fields for bridges (5)-(20), with field-specific inputs"]
    Experience["Speculative/Consciousness.lean: Positive change and record-time in a code-bound whole"]
    OrchOR["Speculative/OrchOR.lean: Objective reduction as a registration model"]
    Platonic["Speculative/Platonic.lean: Clock-invariant forms and thresholded registration"]

    %% Edges: Whole -> Unification
    Clocks -->|"shiftAction and equivariance"| QC
    Cuts -->|"cuts_do_not_fix_whole; flattening ranks"| QC
    SepTest -->|"separatingTest_limit_real; witness"| QC
    BlockMul -->|"triangle_diagonal"| QC

    Landauer -->|"toRegistrar (discharges landauer)"| Reg
    Landauer -->|"ThermalBath and ProbDist"| Fluctuations["Unification/WriteFluctuation.lean: Crooks, Jarzynski, and the mean work bound for bit latching"]
    SepTest -->|"separatingTest ≠ 0"| Triads
    Objections -->|"symBilinearOfQuad_indep_linear; ClockEquiv for pairTranslate_clockEquiv"| Triads
    Reg -->|"Registrar.recordHeat"| Turb
    SepTest -->|"separatingTest_simultaneous_diagonal"| Turb

    Triads -->|"truncSymTriadLaw; witnessK"| InfWhole
    BlockMul -->|"physicalP, physicalZ, physical_block"| InfWhole
    Cuts -->|"flattening & rank bounds"| InfWhole
    SepTest -->|"separatingTest_limit_real"| InfWhole
    Reg -->|"Registrar.recordHeat"| InfWhole
    Timing -->|"CodeLayer.bandwidth"| InfWhole

    Jacobson -->|"jacobson_einstein_equation; IsNull"| Geometry

    SepTest -->|"separatingTest_limit_real"| CodeShadow
    Cuts -->|"cutSize bounds"| CodeShadow

    %% Edges: Quantum branch
    Clocks -->|"shiftAction"| Quantum
    ZeitlinWeyl -->|"forwardShift"| Quantum
    RecordMatch -->|"maximalRecordSide, k41Cutoff"| Quantum
    Cuts -->|"cuts_do_not_fix_whole"| Quantum
    SepTest -->|"continuous_separatingTest"| Quantum
    CodeShadow -->|"SliceTriple, HasTriangleContent"| Quantum
    Triads -->|"nsSlicesC → galerkin_quantum"| Quantum

    %% Edges: into Hinge
    Triads -->|"nsSlicesR; witnessK ⊆ K"| Hinge
    Turb -->|"TurbulentFlow; Re^(9/4)"| Hinge
    Reg -->|"Record; WholeProductScaling"| Hinge
    CodeShadow -->|"CodeLayer; triangleObstruction"| Hinge
    Timing -->|"CodeLayer; WholeUpstream; CodeBoundWhole"| Hinge
    Landauer -->|"ThermalBath; shannonEntropy"| Coherence
    Coherence -->|"FlowModel; coherence_overflow; compress_cheaper"| CodeOrigin
    CodeOrigin -->|"first_code_at_capacity; steeredPerturbations; FeedbackLoop"| Hinge

    %% Edges: into Chain.unification
    Sim -->|"Bridge 1: no_central_clock"| Chain
    Clocks -->|"Bridge 1: shiftInvariant_iff_factors_through_cycles"| Chain
    QC -->|"Bridge 1: matMulLaw_carriesWhole, pairDataLaw_dichotomy"| Chain
    Cuts -->|"Bridge 1: cuts_do_not_fix_whole"| Chain
    Landauer -->|"Bridge 2, 3, 4: MemoryRegistrarModel; Second Law for horizonMemoryModel"| Chain
    Reg -->|"Bridge 2, 3, 4: minHeat currency, heat ratio → +∞"| Chain
    Turb -->|"Bridge 2: turbulent_recordHeat_ge_landauer"| Chain
    Triads -->|"Bridge 2: nsSlicesR, indep. of nu"| Chain
    Jacobson -->|"Bridge 3: couplingConstant, clausius_of_einstein_field"| Chain
    Geometry -->|"Bridge 3: einstein_of_coordinate_pencils"| Chain
    CodeShadow -->|"Bridge 4: intelligence_resists_decoherence_of_cut"| Chain
    Timing -->|"Bridge 4: static silence, hypnosis, time dilation"| Chain
    Hinge -->|"H1, ReynoldsLadder, H2"| Chain

    %% Edges: gravity and collapse
    Sim -->|"no_central_clock in GlobalObstruction"| Metatime
    Clocks -->|"cycle factorisation in GlobalObstruction"| Metatime
    InfWhole -->|"border rank and time bounds in ContinuumObstruction"| Metatime
    Hinge -->|"H1 triangle content and K41 record bound"| Metatime
    Hinge -->|"H1 triangle content and K41 record bound"| Collapse
    RecordMatch -->|"recordMatrixRank"| Collapse
    Turb -->|"cellExp, cellExpRat"| Collapse
    Metatime -->|"RegisteredClock.count; metatime_necessary"| BlackHole
    Jacobson -->|"newtonG; clausius_iff_einstein_standard"| BlackHole

    NetworkEnergy["Network energy"] --> ResistanceWhole["Resistance"]
    NetworkEnergy --> OscillatorMass
    OscillatorMass["OscillatorMass"] -->|Spectral gap| PhysicsBudget["PhysicsSpine"]
    OscillatorMass --> RecordTree["RecordTree"]
    RecordTree --> PhaseRecord["PhaseRecord"]
    PhaseRecord --> ChannelSelection["ChannelSelection"]
    ChannelSelection --> PhaseAlignment["PhaseAlignment"]
    PhaseAlignment --> PhaseMoments["PhaseMoments"]
    PhaseMoments --> Resolution["Resolution"]
    PhysicsBudget --> Resolution
    Resolution --> Spine
    PhysicsBudget -->|Shared horizon budget| Spine
    %% Edges: into the spine
    Chain -->|"unification (Bridges 1-4)"| Spine
    Hinge -->|"has_triad for quantum; record_card_ge_re_nine_fourths for horizonRecord; h2coherent_implies_h2 for spine_of_coherent"| Spine
    Quantum -->|"galerkin_quantum on flow.trunc"| Spine
    InfWhole -->|"truncSymTriadLaw_isRestriction_full; fullSymTriadLaw_no_finite_borderRank"| Spine
    InfWhole -->|"continuum_registration_heat_and_time_unbounded with Bridge 2 registrar"| Spine
    Metatime -->|"metatime_from_nine_fourths"| Spine
    Collapse -->|"collapse_ends_registered_time"| Spine
    BlackHole -->|"horizon_capacity_cap; evaporation_at_landauer_bound"| Spine
    Primes["Unification/Primes.lean: unique factorisation as an infinite code; Riemann gas"] -->|"primes_bridge"| Spine
    Triads -->|"ModeField, triForm, translate, nsSlicesR"| PhaseCascade
    Collapse -->|"cubeMean for Rademacher surrogate"| PhaseCascade
    PhaseCascade -->|"phase_cascade_synthesis"| Spine
    BlackHole -->|"PhysicalConstants, jacobsonEta, massOfEntropy"| KerrNewman
    KerrNewman -->|"turbulent_record_exceeds_kerrNewman; smarr_kerr_newman; kn_evaporation_at_landauer_bound"| Spine
    Quantum -->|"reducedLeft, schmidtRank, triangleDensity"| PageCurve
    BlackHole -->|"bhBits, bhEntropy"| PageCurve
    PageCurve -->|"codeShadow_hides_triangleDensity; bhBits_page_time_cap"| Spine
    BlackHole -->|"PhysicalConstants, jacobsonEta"| Cosmology
    Hinge -->|"H1 record_resolves_kolmogorov"| Cosmology
    Cosmology -->|"cosmic_turbulence_reynolds_cap; friedmann_first_equation_of_registration_and_continuity"| Spine
    Timing -->|"CodeBoundWhole"| Experience
    Timing -->|"CodeLayer"| Platonic
    Metatime -->|"RegisteredClock"| OrchOR
    Landauer -->|"ThermalBath and ThermodynamicProcess for hawkingBitErasure"| BlackHole
    Reg -->|"Registrar interface for hawkingRegistrar and horizon_capacity_cap"| BlackHole
```

### Finite records, write cycles, and scale limits

| Module | Inputs and results |
| --- | --- |
| [NoFaithfulGrain](../lean/core/NoFaithfulGrain.lean) | Uses the restriction-monotone exact cost model of `WholeAndCuts`. A fixed-width linear record admits no dimension decoder across all dimensions. Under the stated superlinear production and fixed-degree stepper bounds, the stepper eventually falls short of the required information rate. |
| [WholeWitness](../lean/core/WholeWitness.lean) | Constructs a `NoFaithfulGrain.Whole` and stepper for each matrix-side cutoff. In any `Whole`, a step that contains a positive-side matrix product bounds the sides at every resolution under unrestricted `Contains`. |
| [ComplexityEngine](../lean/mathlib/Unification/ComplexityEngine.lean) | Uses the uniform Boolean cube from `Collapse`, the record distribution from `FeedbackBound`, and synchronisations from `InfiniteWhole`. Adding independent uniform coordinates preserves record entropy and increases unread entropy by `log 2` per new coordinate. A deterministic collapse cannot create new record classes. |
| [WriteResetCycle](../lean/mathlib/Unification/WriteResetCycle.lean) | Uses `ComplexityEngine` and the `Landauer` process model. A write and its inverse can each attain zero heat with the source present. A source-blind reset costs at least `k_B T` times the record entropy, with a construction attaining the bound in this model. |
| [GaussianEngine](../lean/mathlib/Unification/GaussianEngine.lean) | Uses Gaussian determinant formulas to prove expansion and the capacity bound for gain-normalised linear records. The `WriteResetCycle` model gives a reset heat bound for quantised records, with a resolution-dependent bound under a probability cap. |
| [EntropyCertificate](../lean/mathlib/Unification/EntropyCertificate.lean) | For a finite count table with positive total mass and a positive divisor `u`, a decidable integer inequality is equivalent to conditional Shannon entropy of at least `r/u` bits. |
| [LyapunovExponentAccounting](../lean/mathlib/Unification/LyapunovExponentAccounting.lean) | For sequences of eventually positive reals with scaling exponent `HasExponent f e` (`log (f N) / log N → e`), exponents are unique and additive/subtractive under products and quotients. For `tickEntropy b S q t N = b N * N^q * N^t * S N` with `HasExponent b β`, `tickEntropy` has exponent `β + q + t + s` iff `HasExponent S s`; at `β = 1`, `q = 5/4`, `t = 0`, it has exponent `9/4` iff `HasExponent S 0` (`nine_fourths_iff`), equivalently iff `HasExponent (fun N => b N * S N) 1` (`nine_fourths_iff_physical`), and exceeds `9/4` iff `0 < s`. CONJECTURE: identifying `tickEntropy` with the Kolmogorov–Sinai entropy per tick of a physical flow (via Ruelle's inequality, Pesin's formula, and homogeneity of the positive Lyapunov sum) and asserting exponent `9/4` for a concrete ensemble are unformalised physical identifications. |
| [Spine/NetworkEnergy](../lean/mathlib/Unification/Spine/NetworkEnergy.lean) | Shared network, Dirichlet energy and Green identity for resistance and collective modes. |
| [Spine/OscillatorMass](../lean/mathlib/Unification/Spine/OscillatorMass.lean) | Reciprocal mixing gives a collective gap. [The mass interpretation](GRAVITY_RECORD.md#which-oscillator-property-could-play-the-role-of-mass) needs a separate calibration. |
| [Spine/RecordTree](../lean/mathlib/Unification/Spine/RecordTree.lean) | [Order and memory](RECORD_TREE.md) have different thresholds. A binary likelihood update and a shared network coefficient select the same scale under explicit hypotheses. |
| [Spine/PhaseRecord](../lean/mathlib/Unification/Spine/PhaseRecord.lean) | [Two complex channels](RECORD_TREE.md#what-happens-to-phase) give a unique invariant quadratic up to scale under specified operations. Keeping the label separates the detector from a phase noise control. |
| [Spine/ChannelSelection](../lean/mathlib/Unification/Spine/ChannelSelection.lean) | [Two intensity sums](CHANNEL_SELECTION.md) follow from a common probe family and one gain symmetry. Exact probes need unbounded range. The sharp one-sided error is determined for every positive probe count. |
| [Spine/PhaseAlignment](../lean/mathlib/Unification/Spine/PhaseAlignment.lean) | [A finite phase comparison](PHASE_ALIGNMENT.md) selects two sums in the limit and counts updates from intensities. Mirror inputs give the same intensities. A signed detector has a sharp error threshold. |
| [Spine/PhaseMoments](../lean/mathlib/Unification/Spine/PhaseMoments.lean) | For this interaction [two modes](PHASE_ALIGNMENT.md#what-an-infinite-family-can-hide) reproduce every total intensity of a square-summable ensemble. Selective removal can distinguish them. |
| [Spine/Resolution](../lean/mathlib/Unification/Spine/Resolution.lean) | Tests oscillator measurements against the [shared horizon budget](GRAVITY_RECORD.md) under explicit calibration and resolution assumptions. |
| [PhysicsSpine](../lean/mathlib/Unification/PhysicsSpine.lean) | Combines `Spine.OscillatorMass`, `AreaCollision`, `Cosmology`, `GravityRecord`, `LowPassEnergy`, and `MeasurementCentre` to bound record capacity, relate fine and coarse entropies, prove low-pass nesting, and compare horizon exit times. |
| [DimensionEstimateLimit](../lean/mathlib/Unification/DimensionEstimateLimit.lean) | Bounds the log–log correlation-sum slope of an `N`-point sample by `log (N²/2) / log ρ` when at least one pair is counted at the smaller radius and the radius ratio is at least `ρ > 1`. |

### Module breakdown inside `Unification/Quantum/`

`Unification/Quantum.lean` assembles seven focused submodules into `FiniteQuantumLaws` and proves `quantum_from_nine_fourths` and `galerkin_quantum`:

| Submodule | Main definitions and proved theorems |
| --- | --- |
| `Unification/Quantum/Records.lean` | `IsClockRecord`, `ClosedLoops`, `clockRecord_iff_balanced`, `clockRecord_iff_closedLoops`, `clockShift_conjugation`, `wordTrace_clockRecord`, `wordTrace_is_loop_sum`, `closed_walk_trace` |
| `Unification/Quantum/States.lean` | `RecordFunctional`, `recordDensity`, `trace_recordDensity`, `record_density_unique`, `record_hilbert_realization`, `density_defines_record`, `pure_projector`, `pure_born_probability` |
| `Unification/Quantum/Preparation.lean` | `triangleDensity`, `triangle_preparation`, `triangle_record`, `triangleObstruction_conjugate`, `triangleDensity_conjugate`, `triangle_expectation_conjugate` |
| `Unification/Quantum/Effects.lean` | `Effect`, `EffectProbability`, `exists_cone_extension`, `exists_record_extension`, `born_rule`, `projective_born_rule` |
| `Unification/Quantum/Dynamics.lean` | `hbar`, `weylMode`, `weylBasis`, `weyl_sine_bracket`, `modular_weyl_sine_bracket`, `rescaled_weyl_bracket`, `poisson_coefficient_limit`, `lax_trace_powers`, `lax_isospectral`, `propagator_unitary`, `von_neumann_solution`, `propagator_preserves_density` |
| `Unification/Quantum/Scale.lean` | `record_side_tendsto`, `record_side_classical_limit`, `hbar_record_side_exponent` |
| `Unification/Quantum/Entanglement.lean` | `schmidtRank`, `product_iff_schmidt_one`, `reduced_pure_iff_product`, `reduced_projector_iff_product`, `multiplication_cut_ranks`, `multiplication_product_lower_bound`, `separating_excludes_channel_closure`, `tensor_excluded_by_slices` |

---

## 2. Premises, hypotheses, and named principles against the theorems that use them

No physical assumption is entered as a global Lean `axiom`. Every premise, physical principle, or external theorem in the table appears as an explicit parameter or structure field in the theorem statement. The table below maps each one to its Lean representation and the downstream theorems that depend on it.

**Registrar cycle validation.** Bridge 16 now characterizes exactly when a batch of writes, followed by resets in reverse order, restores the occupied set. Each address must be distinct and initially blank. If the registrar starts empty and receives the addresses as raw bits, deciding validity computes element distinctness on those same bits. The pinned companion applies Weis's Boolean circuit theorem to this decision. For batches of $2^w$ addresses of width $2w$, the minimum number of binary gates per input bit grows without bound. This counts gates in an exact verifier. The registrar's heat theorem separately counts irreversible resets under its bath assumptions. [List-distinctness proof and verification](REGISTRAR_CYCLES.md)

| Premise / hypothesis / principle | What it states | Lean structure or parameter | Theorems that use it |
| --- | --- | --- | --- |
| **Pure mathematics (no physical premise)** | Matrix-slice ranks, separating test, 3D $\mathrm{SL}(3,\mathbb{R})$ jet classification, Zeitlin half-side lifts, clock-shift orbit characterisation, finite-truncation 3D Navier–Stokes triad obstruction to a two-channel (slice-side) separated form (the minimal triad response has rank 3 = its largest cut, so it carries no excess), infinite border rank of $\mathbb{Z}^3$ triad law and infinite matrix multiplication, Minkowski null-cone lemma, coordinate Riemann/Ricci/Bianchi/Raychaudhuri identities, Weyl bracket & Poisson limit, Schmidt rank, flat Minkowski Clausius pencils, dimension dial of the record exponent, cube concentration | None (pure theorems in `Whole/` and `Unification/`) | `Whole.cuts_do_not_fix_whole`, `Whole.separatingTest_limit_real`, `Whole.witness_not_limit_of_simultaneous_diagonal`, `Whole.no_pointwise_law`, `Whole.first_solenoidal_law`, `Whole.no_higher_solenoidal_law`, `Whole.bracket_relabelling`, `Whole.record_finite_bounds`, `Whole.cellExp_diffusive_iff`, `Whole.cellExp_threeD_iff`, `Clocks.shiftInvariant_iff_factors_through_cycles`, `Clocks.exists_noninvariant_entry_of_card_ge_two`, `QuantumClassical.matMulLaw_carriesWhole`, `QuantumClassical.pairDataLaw_dichotomy`, `Triads.galerkin_separatingTest_ne_zero`, `Triads.truncated_navierStokes_carries_triangle_content`, `InfiniteWhole.fullSymTriadLaw_borderRank_eq_top`, `InfiniteWhole.infMatMulLaw_borderRank_eq_top`, `InfiniteWhole.continuum_finite_record_is_cut`, `Collapse.matrix_record_cut_floor`, `Collapse.three_is_least_dimension_with_excess`, `Collapse.concentration_kills_information`, `Jacobson.symm_eq_smul_minkowski_of_null_vanish`, `Geometry.flat_clausius`, `Geometry.contracted_bianchi_normal`, `Geometry.einstein_divergence_zero`, `Geometry.raychaudhuri_focusing`, `Geometry.area_second_derivative`, `Quantum.clockRecord_iff_closedLoops`, `Quantum.wordTrace_is_loop_sum`, `Quantum.weyl_sine_bracket`, `Quantum.poisson_coefficient_limit`, `Quantum.record_side_classical_limit`, `Quantum.lax_isospectral`, `Quantum.von_neumann_solution`, `Quantum.product_iff_schmidt_one`, `Quantum.multiplication_product_lower_bound` |
| **Premise P (record-to-product correspondence)** | Record size bounds the separated-product rank. For turbulence the record must resolve $N(\mathrm{Re})$ | `Registration.WholeProductScaling` together with `hwhole : ∀ n, W.r n ≤ (whole n).card`; `Hinge.H1.record_resolves_kolmogorov`; `CodeShadow.SeparatedProductPolicy.approximates_whole`; `InfiniteWhole` record-count hypotheses `HasBorderRankLe R.card ...`; `Collapse.CollapseReadout.premiseP` bounds completed writes by bin disagreement | `Registration.whole_to_cut_heat_ratio_ge`, `Registration.whole_to_cut_heat_ratio_tendsto_atTop`, `Registration.whole_to_arbitrary_cut_ratio_tendsto_atTop`, `Landauer.MemoryRegistrarModel.whole_to_cut_heat_ratio_of_second_law`, `CodeShadow.separated_registration_cost_ge`, `CodeShadow.triangle_registration_cost_gt_cut`, `CodeShadow.intelligence_resists_decoherence`, `CodeShadow.intelligence_resists_decoherence_of_cut`, `InfiniteWhole.continuum_registration_heat_unbounded`, `InfiniteWhole.continuum_registration_heat_and_time_unbounded`, `Collapse.collapse_ends_registered_time`, `Chain.bridge_two_turbulent_whole`, `Chain.bridge_four_intelligence_and_time`, `Chain.unification` |
| **Input: $\omega = 9/4$** (proved, and taken as an input here: over ℝ in the workshop repository, `separatedOmega_real`, last public copy [`OmegaNetworks/Closed.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2026-12-23/lean/mathlib/Unification/OmegaNetworks/Closed.lean); the limit form over every field in `lean/omega-bridge`; see [EXTERNAL_RESULTS.md](EXTERNAL_RESULTS.md)) | $\log(\mathrm{rank}(T_n))/\log n \to 9/4$ for real separated-product rank ([OpenAI, 24 November 2026](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf), with the upper bound over every field by [Amanov, van den Berg & Zuiddam](https://arxiv.org/abs/2610.30054)) | `exponent : Tendsto (fun n => Real.log (recordMatrixRank n) / Real.log n) atTop (𝓝 (9/4))` in `Whole/RecordMatch.lean` and `Quantum/Scale.lean` | `Whole.record_side_nine_fourths`, `Quantum.hbar_record_side_exponent` |
| **Eventual $9/4$ lower bound** | The whole-product count is eventually at least $Cn^{9/4}$ for $C > 0$. The K41 Reynolds ladder supplies this bound for the cell count, and H1 supplies record adequacy | `Registration.WholeProductScaling`; `Hinge.ReynoldsLadder.toWholeProductScaling`; `CodeShadow.NineFourthsScaling` | `Registration.whole_to_cut_heat_ratio_ge`, `Registration.whole_to_cut_heat_ratio_tendsto_atTop`, `CodeShadow.nineFourths_beats_cut_shadow`, `CodeShadow.nineFourths_beats_fixed_shadow`, `CodeShadow.intelligence_resists_decoherence_nineFourths` |
| **Hypothesis H1 (turbulent flow as whole upstream of spacetime)** | A turbulent flow's 3D Navier–Stokes truncation retains the triad witness (`witnessK ⊆ K`, hence $S \neq 0$) while spacetime holds only a finite record resolving at least the Kolmogorov cell count $N(\mathrm{Re}) = \mathrm{Re}^{9/4}$. The continuum bridge separately takes effective slices as the Galerkin limit of finite truncations | `Hinge.H1`, `Hinge.ReynoldsLadder`; `Triads.ContinuumTurbulenceBridge`; `Turbulence.TurbulentWhole`; `QuantumClassical.WholeLawHypothesis`; `CodeTiming.WholeUpstream`; `CodeShadow.HasTriangleContent` | `Hinge.H1.separatingTest_ne_zero`, `Hinge.H1.navierStokes_carries_triangle_content`, `Hinge.record_card_ge_re_nine_fourths`, `Hinge.witnessFlow_h1`, `Triads.continuum_turbulence_carries_triangle_content`, `Turbulence.turbulentWhole_nonseparable_and_heat_bound`, `QuantumClassical.carriesWhole_of_hypothesis`, `Quantum.triangle_preparation`, `Quantum.triangle_born`, `Quantum.quantum_from_nine_fourths`, `Chain.bridge_two_turbulent_whole`, `Chain.unification` |
| **Hypothesis H2 (intelligence = turbulent whole + code-forming layer)** | An intelligence is an `H1` turbulent whole coupled to a low-dimensional (`codeDim ≤ 2`), surjective, rate-independent linear shadow map and a finite-bandwidth, thresholded code-forming layer | `Hinge.H2`; `CodeShadow.CodeLayer`; `CodeTiming.CodeBoundWhole`, `CodeTiming.CodeLayer`, `CodeTiming.PushResponse` | `Hinge.witnessIntelligence_h2`, `Hinge.H2.shadow_cells_eq`, `CodeShadow.shadow_registration_cost_le`, `CodeShadow.whole_survives_shadow_step`, `CodeShadow.intelligence_resists_decoherence_of_cut`, `CodeTiming.hinge_conscious_iff_codeDriven`, `Speculative.Consciousness.hinge_codeChange_implies_conscious`, `Speculative.Consciousness.hinge_metatime_unrecoverable_of_static`, `CodeTiming.pushResponse_time_dilation`, `Chain.bridge_four_intelligence_and_time`, `Chain.unification` |
| **Restated Hypothesis H2 (`H2Coherent`: sustained coherent whole + overflow compression + steering)** | An intelligence is a sustained coherent whole (`FlowModel` with positive flow and strictly increasing nonzero `sustainingCost`; cohering steps have zero Landauer erasure up to capacity via `coherence_no_erasure`, while coherence costs a sustaining flow) whose code layer compresses at overflow (`⌊log_k|B|⌋ + 1`) and feeds back to steer the whole, delaying overflow and beating open-loop replay (`H2.md`) | `Hinge.H2Coherent` (including explicit strict-advantage premises `steer_absorbs_open_overflow` and `closed_absorbs_open_overflow`); `Coherence.FlowModel`, `Coherence.EncodingProcess`; `CodeOrigin.FeedbackLoop` | `Hinge.h2coherent_implies_h2`, `Hinge.h2coherent_satisfiable`, `Hinge.witnessIntelligence_h2coherent`, `Hinge.H2Coherent.sustainingCost_interior_pos`, `Hinge.H2Coherent.codeBits_pos`, `Hinge.H2Coherent.first_code_step_at_overflow`, `Hinge.H2Coherent.steered_overflow_ge`, `Hinge.H2Coherent.steered_strict_advantage`, `Hinge.H2Coherent.closedLoop_beats_replay`, `Coherence.coherence_no_erasure`, `Coherence.coherence_no_erasure_on`, `Coherence.compress_cheaper`, `CodeOrigin.code_pays_at_overflow`, `CodeOrigin.first_code_at_capacity`, `CodeOrigin.flow_delays_codes`, `CodeOrigin.steering_delays_overflow`, `CodeOrigin.steering_strict_advantage_at_overflow`, `CodeOrigin.FeedbackLoop.replayRun_not_injective`, `CodeOrigin.shiftFeedbackLoop_closedRun_injective`, `Spine.spine_of_coherent` |
| **Einstein (1905) relativity & light-signal synchronisation** | Interval invariance, origin velocity, orientation (`EinsteinBoostPostulates`); null light round trips (`LightRoundTrip`); supplied physical synchronising process (`SyncProcess`, `CentralClock`, `ClockedSinglePartLaw`) | `Simultaneity.EinsteinBoostPostulates`, `Simultaneity.LightRoundTrip`, `Simultaneity.SuppliedCentralClock`; `Clocks.SyncProcess`, `Clocks.CentralClock`; `QuantumClassical.ClockedSinglePartLaw` | `Simultaneity.einstein_postulates_force_lorentz_boost`, `Simultaneity.relativity_of_simultaneity`, `Simultaneity.no_central_clock`, `Simultaneity.not_exists_central_clock_4d`, `Simultaneity.LightRoundTrip.einsteinSync_fails_in_boosted_frame`, `Clocks.CentralClock.stateOfOrbit_injective`, `QuantumClassical.ClockedSinglePartLaw.partByPart`, `Chain.bridge_one_from_einstein_postulates`, `Chain.bridge_one_no_clock_to_whole`, `Chain.unification` |
| **Second Law of Thermodynamics (Clausius 1865)** | For any finite memory transition coupled to a single bath at $T > 0$, $\Delta S_{\mathrm{sys}} + Q / T \ge 0$ | `Landauer.ThermodynamicProcess.second_law` (sole physical field in `Landauer.lean`), `Landauer.MemoryRegistrarModel` | `Landauer.heat_ge_of_second_law`, `Landauer.landauer_bit_erasure`, `Landauer.landauer_m_bit_erasure`, `Landauer.BitRegistrationCycle.totalHeat_ge_landauer`, `Landauer.MemoryRegistrarModel.toRegistrar`, `Landauer.MemoryRegistrarModel.whole_to_cut_heat_ratio_of_second_law`, `Chain.bridge_two_turbulent_whole`, `Chain.bridge_three_canonical_horizon_gravity`, `Chain.bridge_four_intelligence_and_time`, `Chain.unification` |
| **Landauer (1961) / Bennett (1982) registration cost** | A complete uniform-bit copy-and-reset cycle dissipates at least $k_B T \ln 2$ per cell (discharged from the Second Law via `Landauer.MemoryRegistrarModel.toRegistrar`) | `Registration.Registrar.landauer`; `CodeShadow.Registrar` | `Registration.Registrar.recordHeat_ge_card_mul_landauer`, `Registration.Registrar.recordHeat_strictMono`, `Registration.whole_to_cut_heat_ratio_tendsto_atTop`, `Turbulence.turbulent_recordHeat_ge_landauer`, `CodeShadow.shadow_registration_cost_le`, `InfiniteWhole.continuum_registration_heat_unbounded`, `InfiniteWhole.empty_record_heat_eq_zero` |
| **Kolmogorov (1941) scaling & viscous clock** | $L / \eta = \mathrm{Re}^{3/4}$ in 3D (`k41_scale`); viscosity as synchronisation rate setting $\mathrm{Re} = \omega_{\mathrm{dyn}} / s$ (`re_eq_clock`) | `Turbulence.KolmogorovScaling`, `Turbulence.ViscousClock`, `Turbulence.TurbulentFlow`; `Whole.k41Cutoff` | `Turbulence.KolmogorovScaling.recordCells_eq_rpow`, `Turbulence.TurbulentFlow.raising_syncRate_lowers_whole_and_cells`, `Turbulence.turbulent_recordHeat_ge_landauer`, `Whole.k41_maximal_record_side`, `Whole.record_side_nine_fourths`, `Quantum.record_side_classical_limit`, `Hinge.record_card_ge_re_nine_fourths`, `Chain.bridge_two_turbulent_whole`, `Chain.unification` |
| **Jacobson (1995) / Unruh (1976) / Bekenstein–Hawking / Einstein conservation** | Local Rindler heat flux $\delta Q = \kappa c k^\top T k$ with the same positive pencil weight $c$ as in $\delta A = c k^\top R k$, Unruh temperature $T_U = \hbar\kappa / (2\pi)$, entropy density $\eta > 0$, Clausius equilibrium $\delta Q = T_U \eta \, \delta A$, stress-energy conservation $\nabla^a T_{ab} = 0$, local normal charts and equilibrium null congruences | `Jacobson.HorizonGeometry`, `Jacobson.HorizonThermo`, `Jacobson.SpacetimeDiffGeom`, `Jacobson.SpacetimeHorizonField`; `Geometry.Region`, `Geometry.Pencils`, `Geometry.Equilibrium`, `Geometry.Clausius` | `Jacobson.jacobson_pointwise`, `Jacobson.jacobson_einstein_equation`, `Jacobson.jacobson_einstein_equation_standard`, `Jacobson.clausius_iff_einstein`, `Jacobson.clausius_iff_einstein_standard`, `Geometry.einstein_of_coordinate_pencils`, `Chain.bridge_three_einstein_of_registration_clausius`, `Chain.bridge_three_horizon_gravity`, `Chain.bridge_three_canonical_horizon_gravity`, `Chain.unification` |
| **Schwarzschild (1916) / Misner–Thorne–Wheeler (1973)** | With the Schwarzschild lapse $d\tau=\sqrt{1-r_s/r}\,dt$, static registrars of uniformly bounded proper rate do vanishing work over fixed exterior time as $r\downarrow r_s$ (eventually zero writes from integer initial work). The cycloid and coordinate-time integrand give finite proper time and divergent coordinate time for radial infall | `BlackHole.StaticRegistrar`, `BlackHole.infallRadius`, `BlackHole.infallProperTime`, `BlackHole.infallCoordTimeIntegrand`. The silent-change theorem also takes a continuous trajectory with distinct endpoints and a clock | `BlackHole.registration_stops_at_horizon`, `BlackHole.infall_geodesic_equation`, `BlackHole.horizonProperTime_pos_and_finite`, `BlackHole.tortoise_integral_tendsto_atTop`, `BlackHole.infall_coord_time_tendsto_atTop`, `BlackHole.horizon_is_silent_change` |
| **Hawking (1975) / Bekenstein (1973)** | The supplied Schwarzschild formulas are $T_H = \hbar c_{\rm light}^3/(8\pi GM k_B)$ and $S_{\rm BH} = A k_B c_{\rm light}^3/(4G\hbar)$. Their equilibrium family gives $dE/dN_{\rm BH} = k_BT_H\ln 2$, realised by an ideal one-bit erasure at $T_H$ | `BlackHole.hawkingTemp`, `BlackHole.bhEntropy`, `BlackHole.hawkingBitErasure`, `BlackHole.hawkingRegistrar`, `BlackHole.jacobsonEta`. The field comparison also assumes `pc.c = 1` and matching constants | `BlackHole.first_law_deriv_mass`, `BlackHole.first_law_hasDerivAt_entropy`, `BlackHole.smarr_schwarzschild`, `BlackHole.evaporation_at_landauer_bound`, `BlackHole.horizon_capacity_cap`, `BlackHole.jacobson_field_consistent_with_bh`, `Spine.turbulent_record_exceeds_horizon`, `Spine.LaterBridges.horizonRecord` |
| **Kerr–Newman (1963/1965), Penrose (1969), Bardeen–Carter–Hawking (1973), & greybody dispersion** | Boyer–Lindquist static and ZAMO proper-time relations, Hawking area non-decrease $S_1 \le S_2$, and irreversible free-streaming entropy-to-energy ratio $\gamma > 1/T_H$ (instantiated at $4/(3T_H)$ for $3+1$ blackbody radiation) | `KerrNewman.BLStaticRegistrar`, `KerrNewman.ZAMORegistrar`, `KerrNewman.AreaLawTransition`, `KerrNewman.GreybodyEmissionChannel` | `KerrNewman.no_static_registrar_in_ergosphere`, `KerrNewman.omegaZAMO_tendsto_horizonOmega`, `KerrNewman.zamo_registration_stops_at_horizon`, `KerrNewman.penrose_extractable_work_le`, `KerrNewman.smarr_kerr_newman`, `KerrNewman.first_law_hasDerivAt_curve`, `KerrNewman.kn_evaporation_at_landauer_bound`, `KerrNewman.extremal_knBits_pos`, `KerrNewman.extremal_tortoise_tendsto_atTop`, `KerrNewman.greybody_evaporation_entropy_pos`, `Spine.turbulent_record_exceeds_kerrNewman` |
| **Inertial cascade & viscous dissipation balance** | Positive cross-cutoff energy flux across an inertial shell $K_{\mathrm{inert}}^2$ and viscous dominance $\Pi_{K_{\mathrm{diss}}} / \Omega_{>K_{\mathrm{diss}}} < \nu$ above a dissipation shell (surrogate and torus-translation zero-cascade results themselves require no physical hypothesis) | `PhaseCascade.InertialCascadeRegime`, `PhaseCascade.SignSymmetricEnsemble` | `PhaseCascade.torusAvg_single_mode_eq_zero`, `PhaseCascade.torusAvg_open_triple_eq_zero`, `PhaseCascade.torusAvg_closed_triad_eq`, `PhaseCascade.bicoherenceSq_le_one`, `PhaseCascade.phaseSurrogate_scaleFlux_expectation_zero`, `PhaseCascade.signSymmetric_expected_scaleFlux_eq_zero`, `PhaseCascade.collinear_separatingTest_eq_zero`, `PhaseCascade.phase_cascade_synthesis` |
| **Page (1993) unitary schedule, 2-design moments, & Knill–Laflamme (1997) decoupling** | Normalized $N$-step bipartite pure states (`N ≤ bhBits` for horizon cap), symmetric-subspace two-copy expectation, and isometric decoupling $V^\dagger (O_A \otimes I_B) V = c(O_A) I_L$ (explicitly instantiated without assumptions by `bellEvaporationSchedule` and `qutritCodeShadow`) | `PageCurve.UnitaryEvaporationSchedule`, `PageCurve.BekensteinBoundedSchedule`, `PageCurve.TwoDesignEnsemble`, `PageCurve.QuantumCodeShadow` | `PageCurve.bipartite_renyiTwo_page_bound`, `PageCurve.bellEvaporation_saturates_pageCurve`, `PageCurve.early_late_radiation_coexists_with_purity`, `PageCurve.lubkin_page_trace_identity`, `PageCurve.twoDesign_expected_purity`, `PageCurve.codeShadow_hides_triangleDensity`, `PageCurve.qutritCode_all_three_cuts_maximally_mixed`, `PageCurve.bhBits_page_time_cap` |
| **De Sitter (1917), Gibbons–Hawking (1977), Cai–Kim (2005) FLRW apparent horizon, & Bousso (1999) cosmic bound** | Static-patch lapse $d\tau = \sqrt{1 - (r/r_H)^2}\,dt$, expanding FLRW apparent-horizon flux $A_A(\rho c^2 + p)c$ with fluid continuity $\dot\rho + 3H(\rho + p/c^2)=0$, and cosmic bit cap $\lvert R\rvert \le N_{\mathrm{dS}}(\Lambda)$ | `Cosmology.DeSitterStaticRegistrar`, `Cosmology.FLRWHistory`, `Cosmology.ConservedFLRW`, `Cosmology.CosmicBoundedWhole` | `Cosmology.deSitter_registration_stops_at_horizon`, `Cosmology.deSitter_horizon_is_silent_change`, `Cosmology.deSitter_smarr`, `Cosmology.padmanabhan_deSitter_first_law`, `Cosmology.apparent_registration_iff_friedmann_raychaudhuri`, `Cosmology.friedmann_first_equation_of_registration_and_continuity`, `Cosmology.cosmic_turbulence_reynolds_cap` |
| **Uniform-density central pressure** | For $M>0$ in $G=c_{\rm light}=1$ units, the uniform-density law gives finite positive central pressure exactly for $R>9M/4$. With positive density continuous at $9M/4$, pressure diverges as $R\downarrow9M/4$ | `Collapse.UniformDensityPressure` | `Collapse.buchdahl_uniform_density`, `Collapse.buchdahl_pressure_diverges` |
| **Busch (2003) operational state & effect axioms** | Complex observable algebra `Matrix ι ι ℂ`; complex-linear positive normalized expectation (`RecordFunctional`) or nonnegative finitely additive normalized effect probability (`EffectProbability`); Lax / Hermitian generator dynamics | `Quantum.RecordFunctional`, `Quantum.EffectProbability`; Lax / von Neumann differential-equation hypotheses in `Quantum/Dynamics.lean` | `Quantum.record_density_unique`, `Quantum.record_hilbert_realization`, `Quantum.EffectProbability.exists_record_extension`, `Quantum.EffectProbability.born_rule`, `Quantum.EffectProbability.projective_born_rule`, `Quantum.born_unitary_transport`, `Quantum.quantum_from_nine_fourths`, `Quantum.galerkin_quantum` |
| **Brinkmann (1925) / Bondi–Pirani–Robinson (1959) / Christodoulou (1991) plane-wave memory** | Sandwich wave profile $k$ supported on $[0, u_1]$ and 1D transverse geodesic deviation $\xi'' = \pm k(u)\,\xi$, with explicit no-caustic positivity `PositivePassage` (`pp_wave_vacuum` and `pp_wave_transverse_deviation` are proved directly from the coordinate metric; see [WAVE_MEMORY.md](WAVE_MEMORY.md)) | `WaveMemory.WavePulse`, `WaveMemory.TransverseDeviation`, `WaveMemory.PositivePassage` | `WaveMemory.pp_wave_vacuum`, `WaveMemory.pp_wave_transverse_deviation`, `WaveMemory.memory_written_only_during_passage`, `WaveMemory.memory_permanent`, `WaveMemory.memory_permanent_plus`, `WaveMemory.displacement_memory`, `WaveMemory.memory_is_a_record`, `WaveMemory.distinct_pulses_same_record` |

---

## 3. Reading the master theorem (`Unification.Chain.unification`)

`Unification.Chain.unification` combines the four bridges in one conjunction:

1. **Bridge 1 (`bridge_one_no_clock_to_whole`)**: `IsEmpty Simultaneity.GlobalCentralClock` and its 4D counterpart `not_exists_central_clock_4d`; shift-invariance iff factorisation through `Clocks.cycleProd`; non-invariance of off-diagonal entries; `QuantumClassical.CarriesWhole (matMulLaw n)`, `Whole.cuts_do_not_fix_whole`, and the dichotomy `CarriesWhole (pairDataLaw n α β) ↔ α ≠ 0`.
2. **Bridge 2 (`bridge_two_turbulent_whole`)**: Under `H1` and `ReynoldsLadder`, 3D Navier–Stokes slices satisfy $S \neq 0$, excluding separated form (`Whole.separatingTest`) independently of viscosity $\nu$; writing `flow.record` through `M_reg.toRegistrar` dissipates at least $\lvert\mathrm{record}\rvert k_B T \ln 2$ and at least $k_B T \ln 2 \, \mathrm{Re}^{9/4}$; the ratio against an ideal $\mathrm{Re}^2$ cut at `minHeat` is at least $\mathrm{Re}^{1/4}$. Along the K41 ladder the heat ratio diverges against both `minHeat (n^2)` and any nonempty cut of size $\le n^2$ with uniformly bounded cell heat.
3. **Bridge 3 (`bridge_three_einstein_of_registration_clausius`, `bridge_three_canonical_horizon_gravity`)**: Over a coordinate region `s : Geometry.Region M d` ($d \ge 3$) with horizon pencils `l : Geometry.Pencils s`, Clausius equilibrium written with `(horizonRegistrar l x).minHeat` applied to the signed entropy variation ($k_B=1$, entropy in bit units) is equivalent to Einstein's field equation with coupling `couplingConstant l.ħ l.η`.
4. **Bridge 4 (`bridge_four_intelligence_and_time`)**: Under `H2`, the rate-independent shadow policy for `system.code` writes `cellsWritten system.code` cells at minimum heat $\le k_B T \ln 2 \cdot \mathrm{codeDim}$ and preserves `HasTriangleContent`. Each `SeparatedProductPolicy` has higher minimum heat and a post-readout rank bound forcing `triangleObstruction = 0`. On the stipulated rate law $\min(v/\theta,B)$, `SuppliesChange ↔ CodeDriven` identifies positive change with positive registered rate. Static wholes write zero records. Slow positive change gives highway hypnosis (`registeredRate → 0`, `interRecordInterval → +∞`). Hard push with unbounded response dilates registered time (`dilationRatio → 0`, `upstreamFraction → 1`).

Alongside `Chain.unification`, `Quantum.quantum_from_nine_fourths` and `Quantum.galerkin_quantum` package finite-dimensional quantum kinematics and the Busch Born rule under their operational axioms, a Gram preparation from the triad witness, the Weyl/Zeitlin $\hbar = 2\pi / N$ bracket and Poisson limit, and entanglement cut-vs-whole separation. No finite record of separated products captures the continuum fluid on finitely supported fields. For any heat and time bounds, one finite truncation defeats both for every adequate record obeying the channel rate bound (`InfiniteWhole.continuum_registration_heat_and_time_unbounded`). Linear synchronisation of two trilinear wholes keeps border rank and the existence of separating witnesses (`InfiniteWhole.TrilinearSync.infinite_borderRank_and_witness`, `InfiniteWhole.continuum_fluid_sync_invariants`). Independently, the empty record costs nothing for any registrar (`InfiniteWhole.empty_record_heat_eq_zero`).

---

## 4. The spine (`Unification.Spine.spine`)

`Unification/Spine.lean` takes `Chain.unification` and adds the bridges proved after it. The table shows which of the `Spine.LaterBridges` fields reuse Bridge 2's `flow`, `h1 : Hinge.H1 flow` or registrar. The `quantum` and `continuum` conclusions are written out, and the remaining fields use `type_of%` on theorem applications at the displayed arguments. Bridge 4's timed code layer uses `CodeTiming.SuppliesChange v τ`, which means `0 < v τ`; the consciousness-specific code-bound experience results live in `Speculative.Consciousness`.

| Field | Theorem | Inputs |
| --- | --- | --- |
| `quantum` (5) | `Quantum.galerkin_quantum`: closed-loop clock records, density matrices, the Born rule under the operational axioms, unitary von Neumann dynamics for a supplied Hamiltonian with $\hbar_N = 2\pi/N$, conserved Casimirs, the multiplication-tensor rank gap, a Gram state prepared from this flow's triangle content | `flow.trunc` and `h1.has_triad` |
| `continuum` (6) | `Spine.turbulent_truncation_in_continuum`: this flow's Fourier truncation is a restriction of the continuum symmetric triad law on finitely supported fields, which has no finite separated-product border rank | `flow.trunc` only |
| `continuumHeat` (6′) | `InfiniteWhole.continuum_registration_heat_and_time_unbounded`: in the registrar of Bridge 2, for any heat and time budgets, one finite truncation exceeds both for every adequate separated-product record obeying the rate bound | `M_reg.toRegistrar`, the supplied channel and budgets |
| `metatime` (7) | `Metatime.metatime_from_nine_fourths`: on any continuous arc with distinct endpoints, a registered clock misses a stretch of positive measure; from reset, completing at least `flow.record.card` writes takes at least $\mathrm{Re}^{9/4}/B$ of the clock's time | Both H1 fields, a supplied trajectory and clock |
| `collapse` (8) | `Collapse.collapse_ends_registered_time`: cube tail entropy and expected completed writes tend to zero under the sensitivity, resolution and premise P assumptions. No dynamics joins this limit to the dimension sequence | Both H1 fields and a supplied `CollapseReadout` with its own clocks |
| `horizonRecord` (9) | `Spine.turbulent_record_exceeds_horizon`: once $\mathrm{Re}^{9/4}$ exceeds the Bekenstein–Hawking bits of a Schwarzschild horizon of mass $M$, the nominal entropy of $\lvert R\rvert$ unbiased bits exceeds the horizon entropy and the registrar's heat for this record exceeds the Smarr budget $Mc_{\rm light}^2/2$ | `flow.record`, its K41 lower bound from H1, positive mass and physical constants, and a separate registrar at the Hawking scale $kT=k_BT_H$ |
| `evaporation` (10) | `BlackHole.evaporation_at_landauer_bound`: along the Schwarzschild equilibrium family, $dE/dN_{\rm BH}=k_BT_H\ln 2$, realised by the constructed one-bit erasure at $T_H$ with zero excess entropy | Positive mass and physical constants, independent of the flow and Bridge 2 registrar |
| `primes` (11) | `Primes.primes_bridge`: unique factorisation as an infinite-dimensional code, the prime Euler product for the Riemann gas, and the formal determinant–trace identity with primitive closed-walk decomposition for matrices | Its own `MemoryRegistrarModel Nat.Primes`, $\beta>1$, a finite prime set, matrix and clock shift on a finite `V : Type`, and $k>0$, independent of the flow and Bridge 2 registrar |
| `fluidQuantum` (12) | `Correspondence.fluid_is_quantum`: conjugation by the ideal matrix fluid's transport yields von Neumann evolution with $\hbar_N = 2\pi/N$, conserved Casimirs, and constant Born probabilities | `Correspondence.ZeitlinFluid`, `Propagator`, and conjugation-equivariant positive functional |
| `viscosity` (13) | `Correspondence.ViscousZeitlinFluid.viscosity_decoheres`: strict enstrophy drop, non-unitarity, spectrum change, and strict purity loss across any active viscous instant | `Correspondence.ViscousZeitlinFluid` |
| `pairSync` (14) | `Synchrony.CoupledPair.pair_synchronises_without_records`: $e^{-2\kappa t}$ error decay with zero threshold writes on the mean and separate coupling-energy accounting | `Synchrony.CoupledPair`, `ClockedReadout`, and `Registration.Registrar` |
| `wholesSync` (15) | `Synchrony.wholes_synchronise_dynamically`: dynamic matrix-whole synchronisation preserving separating witnesses supplied from this flow's `H1` | `flow.trunc`, `h1`, `Synchrony.CoadvectedPair`, and restrictions `hres₁`, `hres₂` |
| `steadyHeat` (16) | `SteadyRegistrar.steady_registration_heat`: bounded-memory registrar pays $\ge (w - C) k_B T \ln 2$ in Bridge 2's bath, vs. zero-heat reversible loophole when $C \ge w$ | `M_reg.bath` from Bridge 2 |
| `phaseCascade` (17) | `PhaseCascade.phase_cascade_synthesis`: torus-translation single-mode and open-triple nulls (`P1`, `P4b`), coherent forward-cascade closed triads (`P2`, `P3`), spectrum-preserving surrogate and sign-symmetric zero-cascade theorems (`P4a`, `P4c`), viscous high-scale damping, and collinear shear $S = 0$ vs. this flow's $S \neq 0$ | `PhaseCascade.InertialCascadeRegime flow` on this flow's truncation and viscosity |
| `kerrNewman` (18) | `Spine.turbulent_record_exceeds_kerrNewman`, `KerrNewman.smarr_kerr_newman`, `KerrNewman.kn_evaporation_at_landauer_bound`: this flow's K41 record against the work-adjusted Kerr–Newman Smarr budget, general Smarr formula, and $\partial E/\partial N_{\mathrm{BH}}\rvert_{J,Q} = k_B T_H \ln 2$ | `flow.record`, `h1`, subextremal `(M, a, Q)`, `PhysicalConstants`, and a registrar at the Kerr–Newman Hawking scale |
| `pageCurve` (19) | `PageCurve.codeShadow_hides_triangleDensity` & `PageCurve.bhBits_page_time_cap`: Knill–Laflamme subsystem decoupling of this flow's `Quantum.triangleDensity (Triads.nsSlicesC flow.trunc)` while preserving global Rényi-2 entropy, plus the Bekenstein–Hawking Page-peak cap $k_B S_2 \le S_{\mathrm{BH}}/2$ | `flow.trunc`, `h1.has_triad`, a `QuantumCodeShadow`, and a `BekensteinBoundedSchedule` |
| `cosmology` (20) | `Cosmology.cosmic_turbulence_reynolds_cap` & `Cosmology.friedmann_first_equation_of_registration_and_continuity`: cosmic holographic bound $\mathrm{Re} \le N_{\mathrm{dS}}(\Lambda)^{4/9}$ on this flow, and apparent-horizon registration balance + continuity $\Rightarrow$ First Friedmann equation with unique emergent $\Lambda$ | `flow`, `h1`, cosmic cap $\lvert R\rvert \le N_{\mathrm{dS}}(\Lambda)$, `ConservedFLRW`, and apparent-horizon registrars |

`Spine.spine` is the conjunction of `Chain.unification` and `Spine.LaterBridges h1 M_reg X` (`Spine.spine_of_coherent` derives the same conjunction directly from `Hinge.H2Coherent` via `Hinge.h2coherent_implies_h2`; see [H2.md](H2.md)). Like `Chain.unification`, it is a conditional theorem and a conjunction: it does not prove P, H1 or H2. It adds one composed inequality and one pairing. In `turbulent_record_exceeds_horizon`, `Hinge.record_card_ge_re_nine_fourths` combines with the assumed strict threshold to give $N_{\rm BH}<\mathrm{Re}^{9/4}\le\lvert R\rvert$, supplying the premise of `BlackHole.horizon_capacity_cap`. `turbulent_truncation_in_continuum` pairs restriction at `flow.trunc` (`InfiniteWhole.truncSymTriadLaw_isRestriction_full`) with the infinite border rank of the full law (`InfiniteWhole.fullSymTriadLaw_no_finite_borderRank`).


### H1 and the two truncations

The Galerkin witness checks `2 × 2` slices, so the required rank of at least three exceeds
the slice side `c = 2`. On centred Galerkin cubes the rank upper bound is 18 times the output
cut. The Reynolds ladder's $n^{9/4}$ record requirement comes from the K41 field of H1.

`Hinge.H1_zeitlin` uses the structure-preserving commutator. The block restriction
`OmegaMoves.matrixMul_restricts_commutator` recovers matrix multiplication. Its embedded
square product has the finite-size rank gap from `InfiniteWhole.matMulLaw_borderRank_ge`.
The K41 requirement gives the one-flow heat bounds in `Spine.zeitlin_registration`. It
also combines with the Zeitlin separating witness to give `Spine.zeitlin_metatime`.
`Spine.zeitlin_wholesSync` uses that witness wherever the co-advected laws restrict to
the Zeitlin bracket. The exact Fourier-specific conclusions in
`Spine.spine_zeitlin` additionally require `Triads.witnessK ⊆ flow.trunc.K` for
the same flow.
