# Map of the Formal Library

This page shows how the Lean 4 + Mathlib modules in `Whole/` and `Unification/` connect into one dependency graph, ending at `Unification.Chain.unification` and `Unification.Quantum.quantum_from_nine_fourths`, followed by an accounting of every physical premise, hypothesis, and external input against the theorems that use it.

---

## 1. The web of bridges

Each node names its Lean file and its main proved statement. Each directed edge is labelled with the exact mathematical object or bound passed downstream.

```mermaid
flowchart TD
    %% Core algebraic foundation (Whole/)
    Cuts["Whole/CutsVsWhole.lean: Equal n^2 cuts, no diagonal factorisation of T_n"]
    SepTest["Whole/SeparatingTest.lean: S = M1 adj(M0) M2 - M2 adj(M0) M1 = 0 on diagonal limits, nonzero on T_2"]
    BlockMul["Whole/BlockMul.lean: Block commutator recovers A*B; trace(XYZ) diagonal-gauge invariant"]
    Objections["Whole/Objections.lean: ClockEquiv iff triangles; cellExp = 9/4 iff d=3, alpha=1; polarisation drops linear terms"]
    RecordMatch["Whole/RecordMatch.lean: K41 equal-time NS vertex hosts maximal side Re^(9/(4*omega))"]
    ZeitlinWeyl["Whole/ZeitlinWeyl.lean: Weyl shift basis and half-size lift for finite torus fluid"]

    %% Bridge 1: Simultaneity -> Clocks -> QuantumClassical
    Sim["Unification/Simultaneity.lean: Einstein 1905 boosts kill any free global central clock"]
    Clocks["Unification/Clocks.lean: Shift-invariant functions factor through closed loop products; entries non-invariant"]
    QC["Unification/QuantumClassical.lean: CarriesWhole dichotomy (alpha ≠ 0 iff S ≠ 0); clocked laws are PartByPart"]

    %% Thermodynamic currency: Landauer -> Registration
    Landauer["Unification/Landauer.lean: Second Law implies Q ≥ k_B T ln 2 per erased or registered bit"]
    Reg["Unification/Registration.lean: Whole-to-cut heat ratio grows as n^(1/4) → +∞ under omega = 9/4"]

    %% Bridge 2 & continuum: Triads, Turbulence, InfiniteWhole
    Triads["Unification/Triads.lean: 3D NS closed triads fail S ≠ 0 on every truncation K ⊇ witnessK, indep. of nu"]
    Turb["Unification/Turbulence.lean: K41 N(Re) = Re^(9/4), viscous clock shrinks Re, recordHeat ≥ kT ln 2 Re^(9/4)"]
    InfWhole["Unification/InfiniteWhole.lean: Full Z^3 triad law and infMatMulLaw have borderRank = ⊤; sync costs 0 heat"]

    %% Bridge 3: Jacobson & Geometry
    Jacobson["Unification/Jacobson.lean: Null-cone lemma and Clausius ↔ Einstein with G_N = 1/(4 hbar eta)"]
    Geometry["Unification/Geometry.lean: Metric → Bianchi & Raychaudhuri → einstein_of_coordinate_pencils"]

    %% Bridge 4: CodeShadow & Consciousness
    CodeShadow["Unification/CodeShadow.lean: Rate-independent k-dim shadow keeps S ≠ 0 cheaply; separation erases S"]
    Consc["Unification/Consciousness.lean: IsConscious ↔ CodeDriven; static writes 0; hard push dilates time"]

    %% Quantum branch
    Quantum["Unification/Quantum.lean + Quantum/*.lean: Traces → density matrices, Busch Born rule, hbar = 2pi/N, entanglement"]

    %% Hinge & Master Theorem
    Hinge["Unification/Hinge.lean: Packages H1 (turbulent whole) and H2 (intelligence = whole + code layer)"]
    Chain["Unification/Chain.lean: Master theorem Chain.unification bundling Bridges 1-4"]

    %% Edges: Whole -> Unification
    Sim -->|"No free central clock"| Clocks
    Clocks -->|"shiftAction = clockConj; loop products"| QC
    Cuts -->|"cuts_do_not_fix_whole; flattening ranks"| QC
    SepTest -->|"separatingTest_limit_real; witness"| QC
    BlockMul -->|"triangle_diagonal"| QC

    Landauer -->|"toRegistrar (discharges landauer)"| Reg
    SepTest -->|"separatingTest ≠ 0"| Triads
    Objections -->|"symBilinearOfQuad_indep_linear"| Triads
    Reg -->|"Registrar.recordHeat"| Turb
    SepTest -->|"separatingTest_simultaneous_diagonal"| Turb

    Triads -->|"truncSymTriadLaw; witnessK"| InfWhole
    BlockMul -->|"physicalP, physicalZ, physical_block"| InfWhole
    Cuts -->|"flattening & rank bounds"| InfWhole
    SepTest -->|"separatingTest_limit_real"| InfWhole
    Reg -->|"Registrar.recordHeat"| InfWhole
    Consc -->|"CodeLayer.bandwidth"| InfWhole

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
    Consc -->|"CodeLayer; WholeUpstream; CodeBoundWhole"| Hinge

    %% Edges: into Chain.unification
    Sim -->|"Bridge 1: no_central_clock"| Chain
    Clocks -->|"Bridge 1: shiftInvariant_iff_factors_through_cycles"| Chain
    QC -->|"Bridge 1: matMulLaw_carriesWhole, pairDataLaw_dichotomy"| Chain
    Cuts -->|"Bridge 1: cuts_do_not_fix_whole"| Chain
    Landauer -->|"Bridge 2, 3, 4: MemoryRegistrarModel, horizonMemoryModel"| Chain
    Reg -->|"Bridge 2, 3, 4: minHeat currency, heat ratio → +∞"| Chain
    Turb -->|"Bridge 2: turbulent_recordHeat_ge_landauer"| Chain
    Triads -->|"Bridge 2: nsSlicesR, indep. of nu"| Chain
    Jacobson -->|"Bridge 3: couplingConstant, clausius_of_einstein_field"| Chain
    Geometry -->|"Bridge 3: einstein_of_coordinate_pencils"| Chain
    CodeShadow -->|"Bridge 4: intelligence_resists_decoherence_of_cut"| Chain
    Consc -->|"Bridge 4: static silence, hypnosis, time dilation"| Chain
    Hinge -->|"H1, ReynoldsLadder, H2"| Chain
```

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

No physical assumption is entered as a global Lean `axiom`. Every premise, physical principle, or external theorem appears as an explicit parameter or structure field in the theorem statement. The table below maps each one to its Lean representation and the downstream theorems that depend on it.

| Premise / hypothesis / principle | What it states | Lean structure or parameter | Theorems that use it |
| --- | --- | --- | --- |
| **Pure mathematics (no physical premise)** | Matrix-slice ranks, separating test, 3D $\mathrm{SL}(3,\mathbb{R})$ jet classification, Zeitlin half-side lifts, clock-shift orbit characterisation, finite-truncation 3D Navier–Stokes triad obstruction, infinite border rank of $\mathbb{Z}^3$ triad law and infinite matrix multiplication, Minkowski null-cone lemma, coordinate Riemann/Ricci/Bianchi/Raychaudhuri identities, Weyl bracket & Poisson limit, Schmidt rank | None (pure theorems in `Whole/` and `Unification/`) | `Whole.cuts_do_not_fix_whole`, `Whole.separatingTest_limit_real`, `Whole.witness_not_limit_of_simultaneous_diagonal`, `Whole.no_pointwise_law`, `Whole.first_solenoidal_law`, `Whole.no_higher_solenoidal_law`, `Whole.bracket_relabelling`, `Whole.record_finite_bounds`, `Whole.cellExp_diffusive_iff`, `Whole.cellExp_threeD_iff`, `Clocks.shiftInvariant_iff_factors_through_cycles`, `Clocks.exists_noninvariant_entry_of_card_ge_two`, `QuantumClassical.matMulLaw_carriesWhole`, `QuantumClassical.pairDataLaw_dichotomy`, `Triads.galerkin_separatingTest_ne_zero`, `Triads.truncated_navierStokes_carries_triangle_content`, `InfiniteWhole.fullSymTriadLaw_borderRank_eq_top`, `InfiniteWhole.infMatMulLaw_borderRank_eq_top`, `InfiniteWhole.continuum_finite_record_is_cut`, `Jacobson.symm_eq_smul_minkowski_of_null_vanish`, `Geometry.contracted_bianchi_normal`, `Geometry.einstein_divergence_zero`, `Geometry.raychaudhuri_focusing`, `Geometry.area_second_derivative`, `Quantum.clockRecord_iff_closedLoops`, `Quantum.wordTrace_is_loop_sum`, `Quantum.weyl_sine_bracket`, `Quantum.poisson_coefficient_limit`, `Quantum.record_side_classical_limit`, `Quantum.lax_isospectral`, `Quantum.von_neumann_solution`, `Quantum.product_iff_schmidt_one`, `Quantum.multiplication_product_lower_bound` |
| **Premise P (record-to-product correspondence)** | Each separated product (each cell of $D_r$ / border-rank decomposition term) of an unclocked whole corresponds to one registered spacetime event, so record size is bounded below by separated-product rank / $N(\mathrm{Re})$ | `Registration.WholeProductScaling` together with `hwhole : ∀ n, W.r n ≤ (whole n).card`; `Hinge.H1.record_resolves_kolmogorov`; `CodeShadow.SeparatedProductPolicy.approximates_whole`; `InfiniteWhole` record-count hypotheses `HasBorderRankLe R.card ...` | `Registration.whole_to_cut_heat_ratio_ge`, `Registration.whole_to_cut_heat_ratio_tendsto_atTop`, `Registration.whole_to_arbitrary_cut_ratio_tendsto_atTop`, `Landauer.MemoryRegistrarModel.whole_to_cut_heat_ratio_of_second_law`, `CodeShadow.separated_registration_cost_ge`, `CodeShadow.triangle_registration_cost_gt_cut`, `CodeShadow.intelligence_resists_decoherence`, `CodeShadow.intelligence_resists_decoherence_of_cut`, `InfiniteWhole.continuum_registration_heat_unbounded`, `InfiniteWhole.continuum_measurement_time_unbounded`, `Chain.bridge_two_turbulent_whole`, `Chain.bridge_four_intelligence_and_time`, `Chain.unification` |
| **External input: $\omega = 9/4$** | The matrix-multiplication tensor-rank exponent is $\omega = 9/4$ (OpenAI, 24 Nov 2026; Amanov, van den Berg & Zuiddam 2026) | `exponent : Tendsto (fun n => Real.log (recordMatrixRank n) / Real.log n) atTop (𝓝 (9/4))` in `Whole/RecordMatch.lean` and `Quantum/Scale.lean`; `WholeProductScaling` (`C * n^(9/4) ≤ r n`) in `Registration.lean`; `NineFourthsScaling` in `CodeShadow.lean` | `Whole.record_side_nine_fourths`, `Quantum.hbar_record_side_exponent`, `Registration.whole_to_cut_heat_ratio_ge`, `Registration.whole_to_cut_heat_ratio_tendsto_atTop`, `CodeShadow.nineFourths_beats_cut_shadow`, `CodeShadow.nineFourths_beats_fixed_shadow`, `CodeShadow.intelligence_resists_decoherence_nineFourths` |
| **Hypothesis H1 (turbulent flow as whole upstream of spacetime)** | A turbulent flow's 3D Navier–Stokes interaction retains active closed-triad content (`witnessK ⊆ K`, hence $S \neq 0$) while spacetime holds only a finite record resolving at least the Kolmogorov cell count $N(\mathrm{Re}) = \mathrm{Re}^{9/4}$; for the continuum PDE, effective slices are the Galerkin limit of finite truncations | `Hinge.H1`, `Hinge.ReynoldsLadder`; `Triads.ContinuumTurbulenceBridge`; `Turbulence.TurbulentWhole`; `QuantumClassical.WholeLawHypothesis`; `Consciousness.WholeUpstream`; `CodeShadow.HasTriangleContent` | `Hinge.H1.separatingTest_ne_zero`, `Hinge.H1.navierStokes_carries_triangle_content`, `Hinge.H1.record_card_ge_re_nine_fourths`, `Triads.continuum_turbulence_carries_triangle_content`, `Turbulence.turbulentWhole_nonseparable_and_heat_bound`, `QuantumClassical.carriesWhole_of_hypothesis`, `Quantum.triangle_preparation`, `Quantum.triangle_born`, `Quantum.quantum_from_nine_fourths`, `Chain.bridge_two_turbulent_whole`, `Chain.unification` |
| **Hypothesis H2 (intelligence = turbulent whole + code-forming layer)** | An intelligence is an `H1` turbulent whole coupled to a low-dimensional (`codeDim ≤ 2`), surjective, rate-independent linear shadow map and a finite-bandwidth, thresholded code-forming layer | `Hinge.H2`; `CodeShadow.CodeLayer`; `Consciousness.CodeBoundWhole`, `Consciousness.CodeLayer`, `Consciousness.PushResponse` | `Hinge.H2.rate_independent`, `Hinge.H2.shadow_cells_eq`, `CodeShadow.shadow_registration_cost_le`, `CodeShadow.whole_survives_shadow_step`, `CodeShadow.intelligence_resists_decoherence_of_cut`, `Consciousness.hinge_conscious_iff_codeDriven`, `Consciousness.hinge_codeChange_implies_conscious`, `Consciousness.hinge_metatime_unrecoverable_of_static`, `Consciousness.pushResponse_time_dilation`, `Chain.bridge_four_intelligence_and_time`, `Chain.unification` |
| **Einstein (1905) relativity & light-signal synchronisation** | Interval invariance, origin velocity, orientation (`EinsteinBoostPostulates`); null light round trips (`LightRoundTrip`); supplied physical synchronising process (`SyncProcess`, `CentralClock`, `ClockedSinglePartLaw`) | `Simultaneity.EinsteinBoostPostulates`, `Simultaneity.LightRoundTrip`, `Simultaneity.SuppliedCentralClock`; `Clocks.SyncProcess`, `Clocks.CentralClock`; `QuantumClassical.ClockedSinglePartLaw` | `Simultaneity.einstein_postulates_force_lorentz_boost`, `Simultaneity.relativity_of_simultaneity`, `Simultaneity.no_central_clock`, `Simultaneity.not_exists_central_clock_4d`, `Simultaneity.LightRoundTrip.einsteinSync_fails_in_boosted_frame`, `Clocks.CentralClock.stateOfOrbit_injective`, `QuantumClassical.ClockedSinglePartLaw.partByPart`, `Chain.bridge_one_from_einstein_postulates`, `Chain.bridge_one_no_clock_to_whole`, `Chain.unification` |
| **Second Law of Thermodynamics (Clausius 1865)** | For any finite memory transition coupled to a single bath at $T > 0$, $\Delta S_{\mathrm{sys}} + Q / T \ge 0$ | `Landauer.ThermodynamicProcess.second_law` (sole physical field in `Landauer.lean`), `Landauer.MemoryRegistrarModel` | `Landauer.heat_ge_of_second_law`, `Landauer.landauer_bit_erasure`, `Landauer.landauer_m_bit_erasure`, `Landauer.BitRegistrationCycle.totalHeat_ge_landauer`, `Landauer.MemoryRegistrarModel.toRegistrar`, `Landauer.MemoryRegistrarModel.whole_to_cut_heat_ratio_of_second_law`, `Chain.bridge_two_turbulent_whole`, `Chain.bridge_three_canonical_horizon_gravity`, `Chain.bridge_four_intelligence_and_time`, `Chain.unification` |
| **Landauer (1961) / Bennett (1982) registration cost** | Writing/resetting one record cell dissipates at least $k_B T \ln 2$ (discharged from Second Law via `Landauer.MemoryRegistrarModel.toRegistrar`) | `Registration.Registrar.landauer`; `CodeShadow.Registrar` | `Registration.Registrar.recordHeat_ge_card_mul_landauer`, `Registration.Registrar.recordHeat_strictMono`, `Registration.whole_to_cut_heat_ratio_tendsto_atTop`, `Turbulence.turbulent_recordHeat_ge_landauer`, `CodeShadow.shadow_registration_cost_le`, `InfiniteWhole.continuum_registration_heat_unbounded`, `InfiniteWhole.sync_zero_registration_cost` |
| **Kolmogorov (1941) scaling & viscous clock** | $L / \eta = \mathrm{Re}^{3/4}$ in 3D (`k41_scale`); viscosity as synchronisation rate setting $\mathrm{Re} = \omega_{\mathrm{dyn}} / s$ (`re_eq_clock`) | `Turbulence.KolmogorovScaling`, `Turbulence.ViscousClock`, `Turbulence.TurbulentFlow`; `Whole.k41Cutoff` | `Turbulence.KolmogorovScaling.recordCells_eq_rpow`, `Turbulence.TurbulentFlow.raising_syncRate_lowers_whole_and_cells`, `Turbulence.turbulent_recordHeat_ge_landauer`, `Whole.k41_maximal_record_side`, `Whole.record_side_nine_fourths`, `Quantum.record_side_classical_limit`, `Hinge.H1.record_card_ge_re_nine_fourths`, `Chain.bridge_two_turbulent_whole`, `Chain.unification` |
| **Jacobson (1995) / Unruh (1976) / Bekenstein–Hawking / Einstein conservation** | Local Rindler heat flux $\delta Q = \kappa k^\top T k$, Unruh temperature $T_U = \hbar\kappa / (2\pi)$, entropy density $\eta > 0$, Clausius equilibrium $\delta Q = T_U \eta \, \delta A$, stress-energy conservation $\nabla^a T_{ab} = 0$, local normal charts and equilibrium null congruences | `Jacobson.HorizonGeometry`, `Jacobson.HorizonThermo`, `Jacobson.SpacetimeDiffGeom`, `Jacobson.SpacetimeHorizonField`; `Geometry.Region`, `Geometry.Pencils`, `Geometry.Equilibrium`, `Geometry.Clausius` | `Jacobson.jacobson_pointwise`, `Jacobson.jacobson_einstein_equation`, `Jacobson.jacobson_einstein_equation_standard`, `Jacobson.clausius_iff_einstein`, `Jacobson.clausius_iff_einstein_standard`, `Geometry.einstein_of_coordinate_pencils`, `Chain.bridge_three_einstein_of_registration_clausius`, `Chain.bridge_three_horizon_gravity`, `Chain.bridge_three_canonical_horizon_gravity`, `Chain.unification` |
| **Busch (2003) operational state & effect axioms** | Complex observable algebra `Matrix ι ι ℂ`; complex-linear positive normalized expectation (`RecordFunctional`) or nonnegative finitely additive normalized effect probability (`EffectProbability`); Lax / Hermitian generator dynamics | `Quantum.RecordFunctional`, `Quantum.EffectProbability`; Lax / von Neumann differential-equation hypotheses in `Quantum/Dynamics.lean` | `Quantum.record_density_unique`, `Quantum.record_hilbert_realization`, `Quantum.EffectProbability.exists_record_extension`, `Quantum.EffectProbability.born_rule`, `Quantum.EffectProbability.projective_born_rule`, `Quantum.born_unitary_transport`, `Quantum.quantum_from_nine_fourths`, `Quantum.galerkin_quantum` |

---

## 3. Reading the master theorem (`Unification.Chain.unification`)

`Unification.Chain.unification` combines the four bridges in one conjunction:

1. **Bridge 1 (`bridge_one_no_clock_to_whole`)**: `IsEmpty Simultaneity.GlobalCentralClock` and its 4D counterpart `not_exists_central_clock_4d`; shift-invariance iff factorisation through `Clocks.cycleProd`; non-invariance of off-diagonal entries; `QuantumClassical.CarriesWhole (matMulLaw n)`, `Whole.cuts_do_not_fix_whole`, and the dichotomy `CarriesWhole (pairDataLaw n α β) ↔ α ≠ 0`.
2. **Bridge 2 (`bridge_two_turbulent_whole`)**: Under `H1` and `ReynoldsLadder`, 3D Navier–Stokes slices fail `Whole.separatingTest` independently of viscosity $\nu$; writing `flow.record` through `M_reg.toRegistrar` dissipates at least $|{\mathrm{record}}| k_B T \ln 2$ and at least $k_B T \ln 2 \, \mathrm{Re}^{9/4}$; the whole-to-cut heat ratio is at least $\mathrm{Re}^{1/4}$ and diverges to $+\infty$ along the ladder against both `minHeat (n^2)` and any bounded-cost cut of size $\le n^2$.
3. **Bridge 3 (`bridge_three_einstein_of_registration_clausius`, `bridge_three_canonical_horizon_gravity`)**: Over a coordinate region `s : Geometry.Region M d` ($d \ge 3$) with horizon pencils `l : Geometry.Pencils s`, Clausius equilibrium written in the Second-Law Landauer currency `horizonRegistrar l` implies (and is equivalent to) Einstein's field equation with coupling `couplingConstant l.ħ l.η l.c`.
4. **Bridge 4 (`bridge_four_intelligence_and_time`)**: Under `H2`, `system.code` is rate-independent; shadow registration writes `cellsWritten system.code` cells at Landauer heat $\le k_B T \ln 2 \cdot \mathrm{codeDim}$ while preserving `HasTriangleContent`, whereas every `SeparatedProductPolicy` costs strictly more and forces `triangleObstruction = 0`; `IsConscious ↔ CodeDriven`; static intervals and static metric trajectories produce zero consciousness and zero records; slow change gives highway hypnosis (`registeredRate → 0`, `interRecordInterval → +∞`); hard push dilates registered time (`dilationRatio → 0`, `upstreamFraction → 1`).

Alongside `Chain.unification`, `Quantum.quantum_from_nine_fourths` and `Quantum.galerkin_quantum` package the finite-dimensional quantum kinematics, Busch Born rule, Weyl/Zeitlin $\hbar = 2\pi / N$ bracket and Poisson limit, and entanglement cut-vs-whole separation, while `InfiniteWhole.continuum_fluid_synchronises_without_records` packages the infinite-dimensional continuum limit.
