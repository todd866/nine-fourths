# Mechanical Premise-Dependency Map of the Lean Spine

Generated mechanically from the compiled Lean 4 environments (`lean/core/` and `lean/mathlib/`) by `scripts/premise_map.lean` and `scripts/premise_map.py`. Zero prose inference: every hypothesis, structure field, transitive constant dependency, axiom set, and conjunction split comes directly from the Lean kernel environment.

## Before / After Refresh (Interlock, Residual-Discharge & Breadth Headlines)

Progression across three snapshots: **initial baseline** (135 headlines: `core` + `SPINE_TIERS` + `PhysicsSpine` + `Chain` + `Spine`), **interlock refresh** (150 headlines: + `Interlock`, `RecordMaintenanceCost`, `LedgerOrbit`, `RecordRequiresErasure`, `TimeFromReversibleWhole`, `PhysicalMatMulFloor`, `Whole.SelfUpdateRecorder`, `AlignmentArrow`, and `CrossDomainInterlock` bundles), and **current** (`160 headlines`: + `K41FromLedger`, `ErasureIntoGeometry`, `StosszahlFromErasure` [`kinetic-theory`], `NestedPulse` + `AlignmentArrow` [`neuro-oscillation`], and `MeasurementAsErasure` [`quantum-measurement`]):

| Metric | Initial baseline (135 headlines) | Interlock refresh (150 headlines) | Current (160 headlines) |
|---|---|---|---|
| **Single-domain premise share** | **79.2%** (57 / 72 distinct premises) | **67.4%** (64 / 95 distinct premises; 64 / 92 = 69.6% excluding 3 bundle-only) | **71.3%** (77 / 108 distinct premises; 77 / 106 = 72.6% excluding 2 bundle-only) |
| **Single non-conjunctive headlines spanning ≥ 2 / ≥ 3 substantive domains** | **5** spanning ≥ 2 (**0** spanning ≥ 3) | **7** spanning ≥ 2 (**1** spanning ≥ 3) | **9** spanning ≥ 2 (**3** spanning ≥ 3) |
| **Conjunction bundles** | **5** top-level spine bundles (**42** multi-leaf conjunction headlines total; **18** cross-domain) | **8** top-level spine/interlock bundles (**50** multi-leaf conjunction headlines total; **25** cross-domain) | **8** top-level spine/interlock bundles (**56** multi-leaf conjunction headlines total; **27** cross-domain) |

*Single non-conjunctive headlines spanning ≥ 2 substantive domains (9):* `InfiniteWhole.continuum_registration_heat_and_time_unbounded` (thermodynamics + turbulence), `Hinge.H2Coherent.steered_strict_advantage` (neural + thermodynamics), `Chain.turbulent_whole_to_cut_ratio_ge_of_record` (thermodynamics + turbulence), `Chain.turbulent_whole_to_cut_ratio_ge` (thermodynamics + turbulence), `Chain.bridge_three_canonical_horizon_gravity` (gravity-horizon + thermodynamics), `Interlock.cut_clock_interlock` (gravity-horizon + thermodynamics + turbulence), `RecordMaintenanceCost.record_maintenance_bounded_iff_d3` (gravity-horizon + thermodynamics), `K41FromLedger.cut_clock_interlock_from_ledger` (gravity-horizon + thermodynamics + turbulence), `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock` (gravity-horizon + thermodynamics + turbulence).

*Single non-conjunctive headlines spanning ≥ 3 substantive domains (3):* `Interlock.cut_clock_interlock` (gravity-horizon + thermodynamics + turbulence), `K41FromLedger.cut_clock_interlock_from_ledger` (gravity-horizon + thermodynamics + turbulence), `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock` (gravity-horizon + thermodynamics + turbulence).

## 1. Plain Summary

- **Headline theorems inspected:** **160** (152 domain theorems + 8 top-level spine/interlock conjunction bundles; all use only standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).
- **Distinct named premises:** **108** substantive premises across the 9 domains (`turbulence`, `gravity-horizon`, `cosmology`, `thermodynamics`, `neural`, `kinetic-theory`, `neuro-oscillation`, `quantum-measurement`, `pure maths`), excluding routine positivity/order side conditions (`0 < M`, `2 ≤ n`, `K ≤ L`, etc.).
- **Shared across ≥ 2 domains:** **29** (expanded, including inherited/nested structure premises such as `H2 → H1` and `MemoryRegistrarModel → second_law`) / **25** (direct signature arguments only).
- **Domain-specific (1 domain only):** **77** premises (71.3% of all distinct premises; 77 / 106 = 72.6% excluding 2 bundle-only).
- **Cross-domain proofs vs conjunctions (substantive domains, excluding `pure maths` scaffolding):**
  - **Genuine non-conjunction cross-domain proofs** (single atomic theorem whose proof transitively calls theorems from ≥ 2 substantive domains): **18**.
  - **Conjunction theorems containing at least one cross-domain atomic leaf:** **22**.
  - **Of the above, cross-domain beyond shared thermodynamic/Landauer currency** (i.e. combining ≥ 2 non-thermodynamic physical domains in one atomic proof): **18**.
  - **Pure conjunction bundles** (touch ≥ 2 substantive domains only by `And.intro` / `LaterBridges.mk`): **2** (plus the top-level spine bundles that wrap both pure-domain and cross-domain leaves).
  - **Shared data-container only** (touch another domain only via `PhysicalConstants` / `Record` / `ThermalBath` types): **4**.

**Bottom line from the code:** Across the three snapshots, single-domain premise share moves from **79.2%** (57/72) at the initial baseline to **67.4%** (64/95) at the interlock refresh and **71.3%** (77/108; 77 / 106 = 72.6% excluding 2 bundle-only) now, as root cut/erasure/reversibility premises (`ReversibleWhole`, `FiniteCut`, `CutThermodynamicBridge`, `ThermalBath`, `ProbDist`, `K41RateBalance`, `ClausiusBitEquilibrium`, `CapacityOverflow`) are reused across 8 substantive domains (`turbulence`, `gravity-horizon`, `cosmology`, `thermodynamics`, `neural`, `kinetic-theory`, `neuro-oscillation`, `quantum-measurement`). The top-level spine (`Chain.unification`, `Spine.spine`, `Spine.laterBridges`, `Spine.spine_zeitlin`, `Spine.spine_of_coherent`) and the three `CrossDomainInterlock` bundles remain **conjunction bundles** (`And.intro` / `LaterBridges.mk`), NOT single-conclusion derivations. Meanwhile, single non-conjunctive headlines spanning ≥ 2 substantive domains rise from **5** → **7** → **9**, and those spanning ≥ 3 substantive domains rise from **0** → **1** → **3** (`Interlock.cut_clock_interlock`, `K41FromLedger.cut_clock_interlock_from_ledger`, `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock`).

## 2. Premises Grouped by Number of Domains

*(Counts are computed across the 9 domain tags `turbulence`, `gravity-horizon`, `cosmology`, `thermodynamics`, `neural`, `kinetic-theory`, `neuro-oscillation`, `quantum-measurement`, `pure maths`; top-level `spine-conjunction` bundles are excluded from domain counts so conjunctions cannot inflate premise sharing.)*

### Used in 8 domains (shared) (1)

| Premise | Domains (expanded) | Domains (direct) | # Thms | What it states |
|---|---|---|---:|---|
| `Landauer.ThermalBath` | gravity-horizon, kinetic-theory, neural, neuro-oscillation, pure maths, quantum-measurement, thermodynamics, turbulence | kinetic-theory, neural, neuro-oscillation, quantum-measurement, thermodynamics, turbulence | 33 | Single thermal bath (`k > 0`, `T > 0`) |

### Used in 6 domains (shared) (1)

| Premise | Domains (expanded) | Domains (direct) | # Thms | What it states |
|---|---|---|---:|---|
| `Landauer.ThermodynamicProcess (second_law)` | gravity-horizon, neural, neuro-oscillation, pure maths, thermodynamics, turbulence | thermodynamics | 24 | Clausius Second Law (`ΔS_sys + Q / (kT) ≥ 0`) on finite state space |

### Used in 5 domains (shared) (2)

| Premise | Domains (expanded) | Domains (direct) | # Thms | What it states |
|---|---|---|---:|---|
| `Registration.Registrar (landauer)` | cosmology, gravity-horizon, kinetic-theory, neural, turbulence | cosmology, gravity-horizon, kinetic-theory, neural, turbulence | 23 | Landauer registration floor (`recordHeat ≥ |R| kT ln 2`) |
| `Landauer.ProbDist` | gravity-horizon, kinetic-theory, neural, quantum-measurement, thermodynamics | kinetic-theory, neural, quantum-measurement, thermodynamics | 15 | Finite classical probability distribution (`nonneg`, `sum = 1`) |

### Used in 4 domains (shared) (4)

| Premise | Domains (expanded) | Domains (direct) | # Thms | What it states |
|---|---|---|---:|---|
| `Hinge.H1` | cosmology, gravity-horizon, neural, turbulence | gravity-horizon, turbulence | 12 | Turbulent flow retains closed 3D triad (`witnessK ⊆ K`) and K41 record (`|record| ≥ Re^(9/4)`) |
| `CapacityOverflow` | gravity-horizon, neural, neuro-oscillation, pure maths | gravity-horizon, neural, neuro-oscillation, pure maths | 8 | State/history space strictly exceeds finite register/alphabet capacity (`|B| < |K|^T` or `k < n`) |
| `TimeFromReversibleWhole.ReversibleWhole` | gravity-horizon, neuro-oscillation, quantum-measurement, thermodynamics | gravity-horizon, neuro-oscillation, quantum-measurement, thermodynamics | 8 | Reversible whole state space with bijective evolution (`T : Omega ≃ Omega`) |
| `TriadWitnessPresent` | cosmology, neural, pure maths, turbulence | pure maths | 7 | Fourier truncation contains minimal 3D solenoidal triad (`Triads.witnessK ⊆ K`) |

### Used in 3 domains (shared) (10)

| Premise | Domains (expanded) | Domains (direct) | # Thms | What it states |
|---|---|---|---:|---|
| `HorizonTempMatch (Hawking/KN/Unruh/FLRW)` | cosmology, gravity-horizon, turbulence | cosmology, gravity-horizon, turbulence | 15 | Registrar bath temperature equated to local horizon temperature (`T_H`, `T_KN`, `T_U`, or `T_A`) |
| `Turbulence.KolmogorovScaling` | cosmology, gravity-horizon, turbulence | turbulence | 11 | Kolmogorov 1941 scaling (`L / η = Re^(3/4)`, `N(Re) = Re^(9/4)`) |
| `ExternalOmegaNineFourths` | pure maths, thermodynamics, turbulence | thermodynamics, turbulence | 10 | External matrix-multiplication exponent `ω = 9/4` (OpenAI Thm 1.1: `SquareNineFourths` / `RectangularNineFourths` / `rankLower`) |
| `K41RecordAdequacy` | cosmology, gravity-horizon, turbulence | turbulence | 10 | Record covers Kolmogorov cell count (`scaling.recordCells ≤ |record|`) |
| `TimeFromReversibleWhole.CutThermodynamicBridge` | gravity-horizon, neuro-oscillation, thermodynamics | gravity-horizon, neuro-oscillation, thermodynamics | 7 | Explicit bridge linking merged-bit clock `cutTime` to `FiniteRegistrarRun.erasedBits` |
| `TimeFromReversibleWhole.FiniteCut` | gravity-horizon, neuro-oscillation, thermodynamics | gravity-horizon, neuro-oscillation, thermodynamics | 7 | Finite cut observing `Omega` into finite memory `M` with update `u : M → O → M` |
| `RecordMaintenanceCost.CleanOverwriteHypothesis` | gravity-horizon, thermodynamics, turbulence | gravity-horizon, thermodynamics, turbulence | 5 | Clean-overwrite thermodynamics: each overwrite erases `≥ 1` bit at Landauer cost `≥ k_B T ln 2` |
| `RecordStabilityD3.LocalCLTReturns` | gravity-horizon, thermodynamics, turbulence | gravity-horizon, thermodynamics, turbulence | 5 | Local-CLT diffusive return probabilities (`c₁ n^(-d/2) ≤ p n ≤ c₂ n^(-d/2)`) |
| `Whole.K41RateBalance` | gravity-horizon, kinetic-theory, turbulence | gravity-horizon, kinetic-theory, turbulence | 4 | Kolmogorov 1941 transfer-vs-viscous rate balance (`γ = Re K^(2/3) = K^2`) |
| `Landauer.MemoryRegistrarModel` | neural, pure maths, turbulence | neural, pure maths, turbulence | 3 | Second-Law copy-and-reset bit registrar model (embeds `ThermalBath` + `second_law`) |

### Used in 2 domains (shared) (11)

| Premise | Domains (expanded) | Domains (direct) | # Thms | What it states |
|---|---|---|---:|---|
| `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)` | cosmology, gravity-horizon | cosmology, gravity-horizon | 16 | Physical constants `G, c, ħ, k_B > 0` supplied as inputs (`G` not derived) |
| `Geometry.Region + Pencils` | gravity-horizon, turbulence | gravity-horizon, turbulence | 14 | Coordinate spacetime normal region + local Rindler horizon pencils (Unruh `T_U = ħκ/2π`) |
| `ClausiusBitEquilibrium` | gravity-horizon, turbulence | gravity-horizon, turbulence | 7 | Local horizon heat flux equals `minHeat(horizonBits)` (`δQ = T_U η δA`) |
| `LedgerOrbit.WeakFieldLimit` | gravity-horizon, turbulence | gravity-horizon, turbulence | 5 | Static weak-field Gauss/Poisson bridge from balanced measurer ledger to radial share law |
| `MatrixMulExponentDef (ω)` | kinetic-theory, turbulence | kinetic-theory, turbulence | 5 | Asymptotic matrix-multiplication rank exponent definition (`log R(MM_n) / log n → ω`) |
| `MeasuredSpacetime.MeasurerField` | gravity-horizon, turbulence | gravity-horizon, turbulence | 5 | Field of local Unruh horizon measurers with gravity-fixed record density `η = 1 / (4 ħ G)` |
| `PhysicalMatMulFloor.SimultaneousCutRun` | gravity-horizon, thermodynamics | gravity-horizon, thermodynamics | 5 | Single-tick simultaneous cut writing `R` interactions onto distinct cells with no native blanks |
| `RecordMaintenanceCost.BoundedMaintenanceHeat` | gravity-horizon, turbulence | gravity-horizon, turbulence | 4 | Single maintenance-heat quantity (return overwrites + orbital instability) stays bounded |
| `Whole.SelfUpdateRecorder` | gravity-horizon, turbulence | gravity-horizon, turbulence | 4 | Exact quadratic self-update recorder matching resolved 3D Navier–Stokes vertex on an open set |
| `CodeShadow.HasTriangleContent` | gravity-horizon, neural | gravity-horizon, neural | 2 | Nonvanishing separating-test obstruction (`S ≠ 0`) |
| `Synchrony.CoadvectedPair + Propagator` | neural, turbulence | neural, turbulence | 2 | Co-advected matrix pair with common transport propagator ODE |

### Used in 1 domain (domain-specific — see Section 3) (77)

### Used in 0 standalone domains (spine-bundle only) (2)

| Premise | Domains (expanded) | Domains (direct) | # Thms | What it states |
|---|---|---|---:|---|
| `MovingSurfaceArrow.StosszahlansatzBridge` | — | *(nested only)* | 0 | Chapman–Enskog kinetic-theory viscosity bridge equating discarded collisions to viscous dissipation |
| `RootNineFourths.ModeDictionary` | — | *(nested only)* | 0 | Monotone dictionary relating matrix side `n` to Reynolds number `Re` |

## 3. Domain-Specific Premises (Used in One Domain Only)

### `turbulence` (16 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `Hinge.H1_zeitlin` | 5 | `Spine.zeitlin_borderRank_ge`, `Spine.zeitlin_metatime`, `Spine.zeitlin_registration`, `Spine.zeitlin_separatingWitness` (+1) | Zeitlin matrix commutator (`m ≥ 2`) + K41 record (`|record| ≥ Re^(9/4)`) |
| `Whole.SideLift` | 4 | `ZeitlinExcess.streamPolarLaw_carriesWhole`, `Whole.zeitlin_corollary_A`, `Whole.zeitlin_exponent`, `Whole.zeitlin_hardness` | Disjoint-block half-side Laplacian lift (`rows`, `cols`, `block`) |
| `Whole.InverseModScalars` | 3 | `MidpointUnroll.doubleCommTorus_midpointUnroll_lower_bound`, `Whole.odd_torus_hardness`, `Whole.zeitlin_hardness` | Linear inverse Laplacian modulo scalar matrices (`inv (Δ S) = S + c•1`) |
| `Correspondence.ConjEquivariant` | 2 | `Correspondence.ViscousZeitlinFluid.viscosity_decoheres`, `Correspondence.fluid_is_quantum` | Unitary-conjugation-equivariant positive matrix state functional |
| `Metatime.RegisteredClock` | 2 | `Metatime.metatime_from_nine_fourths`, `Spine.zeitlin_metatime` | Finite-rate registered clock with continuous non-constant state arc |
| `Collapse.CollapseReadout (premiseP)` | 1 | `Collapse.collapse_ends_registered_time` | Cube readout sensitivity, resolution, and `premiseP` write bound |
| `Correspondence.ViscousZeitlinFluid` | 1 | `Correspondence.ViscousZeitlinFluid.viscosity_decoheres` | Dissipative viscous Zeitlin evolution (`ν > 0`, `L` dissipative) |
| `Correspondence.ZeitlinFluid + Propagator` | 1 | `Correspondence.fluid_is_quantum` | Differentiable anti-Hermitian Zeitlin Lax trajectory `dW/dt = [P(W), W]` + transport propagator |
| `Hinge.ReynoldsLadder` | 1 | `Chain.bridge_two_turbulent_whole` | Family of H1 flows with `Re(n) = n` |
| `InfiniteWhole.BoundedRateChannel` | 1 | `InfiniteWhole.continuum_registration_heat_and_time_unbounded` | Finite-bandwidth registration channel (`rate > 0`) |
| `InfiniteWhole.IsRestriction` | 1 | `Spine.zeitlin_wholesSync` | Trilinear restriction embedding between interaction laws |
| `MidpointUnroll.PolySLP / ComputesWithGates` | 1 | `MidpointUnroll.doubleCommTorus_midpointUnroll_lower_bound` | Division-free polynomial straight-line program gate count for midpoint unrolling |
| `PhaseCascade.InertialCascadeRegime` | 1 | `PhaseCascade.phase_cascade_synthesis` | Positive cross-cutoff inertial flux and viscous dissipation shell dominance |
| `S3Closure.CompactClosure` | 1 | `S3Closure.s3_no_compact_closure` | Sequence of compact-type finite-dim Lie algebras with consistent L²-convergent surjections |
| `S3Closure.KillingCartanInput` | 1 | `S3Closure.s3_no_compact_closure` | Killing–Cartan classification of compact simple Lie algebras (external input) |
| `S3Closure.S3RecordModel` | 1 | `S3Closure.s3_no_compact_closure` | SO(4)-finite divergence-free vector field record model on S³ |

### `gravity-horizon` (11 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `RecordExceedsHorizonBits` | 5 | `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock`, `Interlock.cut_clock_interlock`, `K41FromLedger.cut_clock_interlock_from_ledger`, `Spine.turbulent_record_exceeds_horizon` (+1) | Turbulent K41 count `Re^(9/4)` exceeds horizon bit capacity (`N_BH` or `N_KN`) |
| `KerrNewmanSubextremal` | 4 | `KerrNewman.kn_evaporation_at_landauer_bound`, `KerrNewman.kn_horizon_capacity_cap`, `KerrNewman.smarr_kerr_newman`, `Spine.turbulent_record_exceeds_kerrNewman` | Subextremal Kerr–Newman condition (`a² + q² < m²`) |
| `Interlock.FreshTickObservations` | 3 | `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock`, `Interlock.cut_clock_interlock`, `K41FromLedger.cut_clock_interlock_from_ledger` | Cut sees all `2^m` fresh binary observation patterns across tick `t → t + 1` |
| `ErasureIntoGeometry.HeatExportedToHorizon` | 2 | `ErasureIntoGeometry.no_silent_discard`, `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock` | Cut erasure heat exported across bounding local Rindler horizon (`totalHeat ≤ m.deltaQ k`) |
| `MeasuredSpacetime.Measurer` | 2 | `ErasureIntoGeometry.no_silent_discard`, `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock` | Single local Rindler horizon measurer with gravity-fixed record density `η = 1 / (4 ħ G)` |
| `PlanckVolumeExceedsAreaThreshold` | 2 | `PhysicsSpine.areaBitBudget_lt_planckCells`, `PhysicsSpine.volume_count_exceeds_area_budget` | Region size past Planck area-vs-volume threshold (`L > a ℓP / (4 ln 2)`) |
| `Collapse.UniformDensityPressure` | 1 | `Collapse.buchdahl_uniform_density` | Uniform-density relativistic interior pressure law (Buchdahl `R > 9M/4`) |
| `ErasureIntoGeometry.RenormalizationMap` | 1 | `ErasureIntoGeometry.no_silent_discard` | Coarse-graining cut (`ReversibleWhole`, `FiniteCut`, `CutThermodynamicBridge`) exporting erasure heat across a local Rindler horizon (`Measurer`) |
| `K41FromLedger.CascadeCutoffLedger` | 1 | `K41FromLedger.cut_clock_interlock_from_ledger` | Dyadic shell cascade ledger with no native blanks, quadratic transfer time `τ = 1 / (k u)`, and viscous reset cutoff balance |
| `PageCurve.BekensteinBoundedSchedule` | 1 | `PageCurve.bhBits_page_time_cap` | Normalized bipartite unitary evaporation schedule bounded by `N_BH` |
| `PageCurve.QuantumCodeShadow` | 1 | `PageCurve.codeShadow_hides_triangleDensity` | Knill–Laflamme isometric decoupling of subsystem `A` |

### `cosmology` (5 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `ApparentHorizonClausiusBalance` | 1 | `Cosmology.friedmann_first_equation_of_registration_and_continuity` | FLRW apparent-horizon heat flux equals `minHeat(dN_A/dt)` |
| `CKNAreaBitBudget` | 1 | `PhysicsSpine.vacuum_density_area_bound` | CKN area bit cap (`N ≤ a L² / (4 ℓP² ln 2)`) |
| `CKNEnergyPerBitCap` | 1 | `PhysicsSpine.vacuum_density_area_bound` | CKN per-bit energy cap (`e ≤ c / L`) |
| `Cosmology.ConservedFLRW` | 1 | `Cosmology.friedmann_first_equation_of_registration_and_continuity` | Expanding FLRW history satisfying fluid continuity (`ρ̇ + 3H(ρ + p/c²) = 0`) |
| `Cosmology.CosmicBoundedWhole` | 1 | `Cosmology.cosmic_turbulence_reynolds_cap` | De Sitter holographic bit cap (`|record| ≤ N_dS(Λ)`) on an `H1` flow |

### `thermodynamics` (14 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `GaussianOrthonormalReadout` | 1 | `GaussianEngine.gaussian_capacity` | Orthonormal linear Gaussian readout (`A * Aᵀ = 1`) |
| `GaussianPosDetCov` | 1 | `GaussianEngine.gaussian_expansion` | Positive-determinant covariance matrix (`0 < Cov.det`) |
| `GaussianQuantisedDensityBound` | 1 | `GaussianEngine.gaussian_reset_resolution_floor` | Unproved density bound hypothesis for quantised Gaussian resolution floor |
| `GaussianUnitGainCap` | 1 | `GaussianEngine.gaussian_capacity_le` | Unit total squared gain constraint (`tr(A Aᵀ) = r`) on linear Gaussian readout |
| `PhysicalMatMulFloor.JetCircuit` | 1 | `PhysicalMatMulFloor.singleTick_simultaneous_matmul_heat_floor` | `C²` 2-jet straight-line circuit computing `n × n` matrix multiplication in `R` gates |
| `RecordPrice.FiniteRegistrarRun` | 1 | `RecordRequiresErasure.registrar_no_initial_blanks_heat_floor` | Finite-memory thermodynamic registrar run obeying Clausius Second Law per reset |
| `RecordPrice.UniformCellReset` | 1 | `RecordRequiresErasure.registrar_no_initial_blanks_heat_floor` | Each erased registrar cell resets from a uniform binary distribution (1 bit per reset) |
| `RecordRequiresErasure.CleanRecordRun` | 1 | `RecordRequiresErasure.clean_record_run_uniform_heat_floor` | Run of `R` clean records with no initial blanks (each prior register carries `≥ b` bits) |
| `RecordRequiresErasure.NoInitialBlanks` | 1 | `RecordRequiresErasure.registrar_no_initial_blanks_heat_floor` | Registrar starts full with no pre-prepared blank cells (`start = Finset.univ`) |
| `Registration.WholeProductScaling` | 1 | `SteadyRegistrar.bounded_whole_ratio_tendsto` | Eventual `C n^(9/4)` product scaling (`Premise P` scaling) |
| `SteadyRegistrar.SteadyRegistrar` | 1 | `SteadyRegistrar.bounded_whole_ratio_tendsto` | Finite-memory steady registrar with uniform-bit erasure and Second Law per reset |
| `TimeFromReversibleWhole.RichHistory` | 1 | `TimeFromReversibleWhole.arrow_at_the_cut` | Cut realizes unboundedly many distinct observation histories over time |
| `WriteResetCycle.ThreeStrokeCycle` | 1 | `WriteResetCycle.three_stroke_cycle` | Three-stroke EXPAND–WRITE–RESET cycle on `Cube n` (`Landauer.ThermodynamicProcess` + `second_law`) |
| `WritesCarryWholeScaling` | 1 | `SteadyRegistrar.bounded_whole_ratio_tendsto` | Registrar writes carry `WholeProductScaling` (`W.r n ≤ writes`) |

### `neural` (10 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `Coherence.EncodingProcess` | 5 | `CodeOrigin.first_code_at_capacity`, `Coherence.compress_cheaper`, `Hinge.H2Coherent.closedLoop_beats_replay`, `Hinge.H2Coherent.first_code_step_at_overflow` (+1) | Thermal history-encoding process (`Landauer.ThermodynamicProcess` + `second_law`) |
| `Hinge.H2` | 4 | `Chain.bridge_four_intelligence_and_time`, `Hinge.H2Coherent.closedLoop_beats_replay`, `Hinge.H2Coherent.first_code_step_at_overflow`, `Hinge.H2Coherent.steered_strict_advantage` | Intelligence = `H1` turbulent whole + low-dim (`≤ 2`) surjective linear shadow code |
| `CodeOrigin.FeedbackLoop` | 3 | `Hinge.H2Coherent.closedLoop_beats_replay`, `Hinge.H2Coherent.first_code_step_at_overflow`, `Hinge.H2Coherent.steered_strict_advantage` | Closed-loop read-and-steer whole/code transition dynamics |
| `Coherence.FlowModel` | 3 | `Hinge.H2Coherent.closedLoop_beats_replay`, `Hinge.H2Coherent.first_code_step_at_overflow`, `Hinge.H2Coherent.steered_strict_advantage` | Free-energy throughput model sustaining coherent interior dimensions |
| `Hinge.H2Coherent` | 3 | `Hinge.H2Coherent.closedLoop_beats_replay`, `Hinge.H2Coherent.first_code_step_at_overflow`, `Hinge.H2Coherent.steered_strict_advantage` | Sustained coherent `H2` whole (`FlowModel`, `sustainingCost`) + overflow compression + closed-loop steering |
| `CodeShadow.CodeLayer` | 1 | `CodeShadow.intelligence_resists_decoherence_of_cut` | Rate-independent low-dimensional linear shadow projection |
| `CodeTiming.CodeBoundWhole` | 1 | `CodeTiming.hinge_conscious_iff_codeDriven` | Upstream whole coupled to bandwidth-limited thresholded `CodeLayer` |
| `Coherence.TolerancePartition` | 1 | `Coherence.coherence_no_erasure` | Finite tolerance partition defining distinguishable shadow classes |
| `InfiniteWhole.HasSeparatingWitness` | 1 | `Synchrony.wholes_synchronise_dynamically` | Law admits a trilinear restriction with nonvanishing separating test (`S ≠ 0`) |
| `Synchrony.CoupledPair + ClockedReadout` | 1 | `Synchrony.CoupledPair.pair_synchronises_without_records` | Dissipatively coupled pair (`κ > 0`) with thresholded mean readout |

### `kinetic-theory` (5 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `RootNineFourths.PremiseP` | 1 | `StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged` | Injective registration of distinct bilinear algorithm scalar products (`Premise P`) |
| `StosszahlFromErasure.CorrelationCreatingStep` | 1 | `StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged` | Reversible two-component step `T : (A × B) ≃ (A × B)` creates non-product correlation from `pA × pB` |
| `StosszahlFromErasure.CorrelationRateCoversChannels` | 1 | `StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged` | Discarded correlation rate covers `d` resolved channels over turnover `τ` (`d ≤ (I_bits / δt) · τ`) |
| `StosszahlFromErasure.PerTickLandauerHeat` | 1 | `StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged` | Per-tick dissipated heat obeys Landauer bound `k_B T ln 2 · I_bits(q) ≤ Q_tick` |
| `Whole.RecordRestriction` | 1 | `StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged` | Exact bilinear restriction from resolved 3D Navier–Stokes vertex into `d`-channel diagonal product |

### `neuro-oscillation` (5 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `AlignmentArrow.AttractiveCoupling` | 2 | `AlignmentArrow.contraction_iff_coherent`, `NestedPulse.pulse_dimensional_squeeze` | Attractive Kuramoto phase coupling presupposition (`K > 0`) |
| `AlignmentArrow.CutTracksContraction` | 1 | `AlignmentArrow.cutTime_alignment_heat_rate` | Finite cut records at least `(-div F) dt / ln 2` merged bits of alignment contraction |
| `NestedPulse.CrossBandCoupling` | 1 | `NestedPulse.pulse_dimensional_squeeze` | Attractive cross-band harmonic phase-amplitude coupling (`J_e > 0`) |
| `NestedPulse.JointPulse` | 1 | `NestedPulse.pulse_dimensional_squeeze` | Joint phase-alignment pulse across all nested bands (`r_b = 1` with `q:1` commensurate phases) |
| `NestedPulse.PulseHistoryBranching` | 1 | `NestedPulse.pulse_cutTime_advance_and_heat` | Pre-pulse phase branching (`histCount W C t · K_merge ≤ histCount W C (t + 1)`) |

### `quantum-measurement` (2 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `MeasurementAsErasure.DensityMatrix` | 2 | `MeasurementAsErasure.blockRecord_average_heat_ge`, `MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt` | Finite-dimensional complex density matrix (`PosSemidef`, `trace = 1`) |
| `MeasurementAsErasure.SurjectiveMicroObs` | 1 | `MeasurementAsErasure.measurementCut_step_one_clock` | Micro-observation map realizes all basis microstates (`Function.Surjective microObs`) |

### `pure maths` (9 domain-specific premises)

| Premise | # Thms | Example theorems | What it states |
|---|---:|---|---|
| `WholeAndCuts.LinearContains` | 6 | `NoFaithfulGrain.cost_floor`, `NoFaithfulGrain.cost_floor_unbounded`, `NoFaithfulGrain.integrator_deficit`, `NoFaithfulGrain.no_faithful_grain` (+2) | Linear-encoder bilinear containment between coordinate laws |
| `LyapunovExponentAccounting.HasExponent` | 4 | `LyapunovExponentAccounting.exponent_tickEntropy`, `LyapunovExponentAccounting.exponent_tickEntropy_iff`, `LyapunovExponentAccounting.nine_fourths_iff`, `LyapunovExponentAccounting.nine_fourths_iff_physical` | Power-law sequence exponent premise (`log f(N) / log N → e`) |
| `NoFaithfulGrain.Whole` | 4 | `NoFaithfulGrain.cost_floor`, `NoFaithfulGrain.cost_floor_unbounded`, `NoFaithfulGrain.integrator_deficit`, `NoFaithfulGrain.no_faithful_grain` | Ontological whole (`LinearContainsMatMul`, `omega = 9/4`, `mult_floor`, `Superlinear`, `LinearExactCostModel`) |
| `NoFaithfulGrain.Stepper` | 2 | `NoFaithfulGrain.integrator_deficit`, `NoFaithfulGrain.no_faithful_grain` | Fixed-degree integrator (`stage_linear`, `info_le_mults`) |
| `RadiusRatioFloor` | 2 | `DimensionEstimateLimit.logLogSlope_le_decade`, `DimensionEstimateLimit.logLogSlope_le_of_radius_ratio` | Grassberger–Procaccia radius ratio gap (`r₂ ≥ ρ r₁`, `ρ > 1`) |
| `BoundedDifferencesReadout` | 1 | `Collapse.concentration_kills_information` | Coordinatewise bounded-differences readout (`c / d`) on binary cube |
| `Primes.EulerGasInputs` | 1 | `Primes.primes_bridge` | Inverse temperature `β > 1` and finite prime subset for Riemann gas / matrix Euler product |
| `Simultaneity.EinsteinBoostPostulates` | 1 | `Chain.bridge_one_from_einstein_postulates` | Einstein 1905 1+1 boost postulates (interval invariance, velocity, orientation) |
| `WholeAndCuts.ExactCostModel` | 1 | `WholeWitness.nonlinear_contains_blocks_unbounded_floor` | Unrestricted (nonlinear) exact cost model monotone under `Contains` |

## 4. Cross-Domain Theorems: Genuine Proofs vs Conjunction Bundles

A theorem is classified mechanically from its compiled proof term (`info.value?`) after stripping `lam`/`letE` and decomposing `And.intro`, `Prop`-structure `.mk` (`LaterBridges.mk`), and pure conjunction wrappers into atomic leaves. `pure maths` scaffolding (`Whole.SeparatingTest`, `Whole.CutsVsWhole`, `Clocks`, `Quantum`, etc.) is excluded when testing whether a proof links **two substantive domains** (`turbulence`, `gravity-horizon`, `cosmology`, `thermodynamics`, `neural`, `kinetic-theory`, `neuro-oscillation`, `quantum-measurement`).

### 4a. Genuine Non-Conjunction Cross-Domain Proofs (18)

Single non-conjunction theorems whose proof term transitively invokes **theorems** from ≥ 2 substantive domains:

| Theorem | Primary Domain | Substantive Theorem Domains in Proof | Modules Contributing Theorems |
|---|---|---|---|
| `InfiniteWhole.continuum_registration_heat_and_time_unbounded` | `turbulence` | thermodynamics, turbulence | **thermodynamics**: Unification.Registration; **turbulence**: Unification.InfiniteWhole, Unification.Triads |
| `KerrNewman.kn_horizon_capacity_cap` | `gravity-horizon` | gravity-horizon, thermodynamics | **gravity-horizon**: Unification.KerrNewman; **thermodynamics**: Unification.Registration |
| `Coherence.compress_cheaper` | `neural` | neural, thermodynamics | **neural**: Unification.Coherence; **thermodynamics**: Unification.Landauer |
| `CodeOrigin.first_code_at_capacity` | `neural` | neural, thermodynamics | **neural**: Unification.CodeOrigin, Unification.Coherence; **thermodynamics**: Unification.Landauer |
| `Hinge.H2Coherent.first_code_step_at_overflow` | `neural` | neural, thermodynamics | **neural**: Unification.CodeOrigin, Unification.Coherence; **thermodynamics**: Unification.Landauer |
| `Hinge.H2Coherent.steered_strict_advantage` | `neural` | neural, thermodynamics | **neural**: Unification.CodeOrigin, Unification.Coherence; **thermodynamics**: Unification.Landauer |
| `Hinge.H2Coherent.closedLoop_beats_replay` | `neural` | neural, thermodynamics | **neural**: Unification.CodeOrigin, Unification.Coherence; **thermodynamics**: Unification.Landauer |
| `Chain.turbulent_whole_to_cut_ratio_ge_of_record` | `turbulence` | thermodynamics, turbulence | **thermodynamics**: Unification.Registration; **turbulence**: Unification.Turbulence |
| `Chain.turbulent_whole_to_cut_ratio_ge` | `turbulence` | thermodynamics, turbulence | **thermodynamics**: Unification.Registration; **turbulence**: Unification.Turbulence |
| `Chain.bridge_three_canonical_horizon_gravity` | `gravity-horizon` | gravity-horizon, thermodynamics | **gravity-horizon**: Unification.Geometry, Unification.Jacobson; **thermodynamics**: Unification.Landauer |
| `Spine.turbulent_record_exceeds_horizon` | `gravity-horizon` | gravity-horizon, thermodynamics, turbulence | **gravity-horizon**: Unification.BlackHole; **thermodynamics**: Unification.Registration; **turbulence**: Unification.Hinge, Unification.Turbulence |
| `Spine.turbulent_record_exceeds_kerrNewman` | `gravity-horizon` | gravity-horizon, thermodynamics, turbulence | **gravity-horizon**: Unification.KerrNewman; **thermodynamics**: Unification.Registration; **turbulence**: Unification.Hinge, Unification.Turbulence |
| `Interlock.cut_clock_interlock` | `gravity-horizon` | gravity-horizon, thermodynamics, turbulence | **gravity-horizon**: Unification.BlackHole, Unification.Geometry, Unification.Jacobson, Unification.LedgerOrbit, Unification.MeasuredSpacetime, Unification.RecordLocalityD3, Unification.RecordStabilityD3; **thermodynamics**: Unification.Landauer, Unification.PhysicalMatMulFloor, Unification.RecordMaintenanceCost, Unification.RecordPrice, Unification.RecordRequiresErasure, Unification.Registration, Unification.TimeFromReversibleWhole, Unification.WriteResetCycle; **turbulence**: Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.SelfUpdateRecorder |
| `RecordMaintenanceCost.record_maintenance_bounded_iff_d3` | `thermodynamics` | gravity-horizon, thermodynamics | **gravity-horizon**: Unification.RecordStabilityD3; **thermodynamics**: Unification.Landauer, Unification.RecordMaintenanceCost |
| `K41FromLedger.cut_clock_interlock_from_ledger` | `gravity-horizon` | gravity-horizon, thermodynamics, turbulence | **gravity-horizon**: Unification.BlackHole, Unification.Geometry, Unification.Jacobson, Unification.LedgerOrbit, Unification.MeasuredSpacetime, Unification.RecordLocalityD3, Unification.RecordStabilityD3; **thermodynamics**: Unification.Landauer, Unification.PhysicalMatMulFloor, Unification.RecordMaintenanceCost, Unification.RecordPrice, Unification.RecordRequiresErasure, Unification.Registration, Unification.TimeFromReversibleWhole, Unification.WriteResetCycle; **turbulence**: Unification.K41FromLedger, Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.SelfUpdateRecorder |
| `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock` | `gravity-horizon` | gravity-horizon, thermodynamics, turbulence | **gravity-horizon**: Unification.BlackHole, Unification.ErasureIntoGeometry, Unification.Geometry, Unification.Jacobson, Unification.LedgerOrbit, Unification.MeasuredSpacetime, Unification.RecordLocalityD3, Unification.RecordStabilityD3; **thermodynamics**: Unification.Landauer, Unification.PhysicalMatMulFloor, Unification.RecordMaintenanceCost, Unification.RecordPrice, Unification.RecordRequiresErasure, Unification.Registration, Unification.TimeFromReversibleWhole, Unification.WriteResetCycle; **turbulence**: Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.SelfUpdateRecorder |
| `StosszahlFromErasure.kac_perTick_coarseEntropy_eq_discarded_mutualInfo` | `kinetic-theory` | kinetic-theory, thermodynamics | **kinetic-theory**: Unification.StosszahlFromErasure; **thermodynamics**: Unification.FeedbackBound, Unification.Landauer, Unification.MovingSurfaceArrow |
| `MeasurementAsErasure.blockRecord_average_heat_ge` | `quantum-measurement` | quantum-measurement, thermodynamics | **quantum-measurement**: Unification.MeasurementAsErasure; **thermodynamics**: Unification.Landauer, Unification.RecordRequiresErasure, Unification.WriteResetCycle |

### 4b. Conjunction Theorems Containing ≥ 1 Cross-Domain Atomic Leaf (22)

These theorems have conjunction/structure-bundle conclusions (`And` / `LaterBridges`), and at least one individual leaf inside the bundle invokes theorems from ≥ 2 substantive domains:

| Theorem | Primary Domain | Leaves (Cross / Total) | Cross-Domain Leaf Pairs |
|---|---|---:|---|
| `BlackHole.horizon_capacity_cap` | `gravity-horizon` | 2 / 3 | gravity-horizon+thermodynamics |
| `BlackHole.evaporation_at_landauer_bound` | `gravity-horizon` | 2 / 5 | gravity-horizon+thermodynamics |
| `Synchrony.CoupledPair.pair_synchronises_without_records` | `neural` | 2 / 9 | neural+thermodynamics |
| `Synchrony.wholes_synchronise_dynamically` | `neural` | 1 / 4 | neural+turbulence |
| `KerrNewman.kn_evaporation_at_landauer_bound` | `gravity-horizon` | 2 / 5 | gravity-horizon+thermodynamics |
| `PhysicsSpine.horizon_record_budget` | `gravity-horizon` | 3 / 6 | gravity-horizon+thermodynamics |
| `Chain.bridge_two_turbulent_whole` | `turbulence` | 4 / 8 | thermodynamics+turbulence |
| `Chain.bridge_four_intelligence_and_time` | `neural` | 14 / 14 | neural+thermodynamics+turbulence |
| `Chain.unification` | `spine-conjunction` | 19 / 32 | gravity-horizon+thermodynamics, neural+thermodynamics+turbulence, thermodynamics+turbulence |
| `Spine.laterBridges` | `spine-conjunction` | 15 / 140 | gravity-horizon+thermodynamics, gravity-horizon+thermodynamics+turbulence, gravity-horizon+turbulence, neural+thermodynamics, neural+turbulence, thermodynamics+turbulence |
| `Spine.zeitlin_registration` | `turbulence` | 2 / 2 | thermodynamics+turbulence |
| `Spine.zeitlin_wholesSync` | `turbulence` | 1 / 4 | neural+turbulence |
| `Spine.spine` | `spine-conjunction` | 34 / 172 | gravity-horizon+thermodynamics, gravity-horizon+thermodynamics+turbulence, gravity-horizon+turbulence, neural+thermodynamics, neural+thermodynamics+turbulence, neural+turbulence, thermodynamics+turbulence |
| `Spine.spine_zeitlin` | `spine-conjunction` | 35 / 175 | cosmology+turbulence, gravity-horizon+thermodynamics, gravity-horizon+thermodynamics+turbulence, gravity-horizon+turbulence, neural+thermodynamics, neural+thermodynamics+turbulence, neural+turbulence, thermodynamics+turbulence |
| `Spine.spine_of_coherent` | `spine-conjunction` | 34 / 172 | gravity-horizon+thermodynamics, gravity-horizon+thermodynamics+turbulence, gravity-horizon+turbulence, neural+thermodynamics, neural+thermodynamics+turbulence, neural+turbulence, thermodynamics+turbulence |
| `CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap` | `spine-conjunction` | 4 / 4 | gravity-horizon+turbulence |
| `CrossDomainInterlock.k41_root_fluid_horizon_interlock` | `spine-conjunction` | 5 / 5 | gravity-horizon+thermodynamics+turbulence, thermodynamics+turbulence |
| `CrossDomainInterlock.universal_reversible_cut_interlock` | `spine-conjunction` | 11 / 11 | cosmology+gravity-horizon+neural+thermodynamics+turbulence |
| `Interlock.cut_clock_omega_nine_fourths_iff` | `turbulence` | 1 / 3 | gravity-horizon+thermodynamics+turbulence |
| `AlignmentArrow.cutTime_alignment_heat_rate` | `neuro-oscillation` | 2 / 2 | neuro-oscillation+thermodynamics |
| `ErasureIntoGeometry.no_silent_discard` | `gravity-horizon` | 10 / 12 | gravity-horizon+thermodynamics |
| `StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged` | `kinetic-theory` | 4 / 4 | kinetic-theory+thermodynamics+turbulence |

### 4c. Non-Thermodynamic Cross-Domain Atomic Proofs (18)

Subset of 4a/4b where a single atomic proof leaf combines theorems from ≥ 2 **non-thermodynamic** physical domains (excluding the shared `Landauer`/`Registration` thermodynamic currency):

| Theorem | Verdict | Non-Thermo Theorem Domains | Mechanism in Proof |
|---|---|---|---|
| `Spine.turbulent_record_exceeds_horizon` | `cross-domain-proof` | gravity-horizon, turbulence | **gravity-horizon**: Unification.BlackHole; **turbulence**: Unification.Hinge, Unification.Turbulence |
| `Spine.turbulent_record_exceeds_kerrNewman` | `cross-domain-proof` | gravity-horizon, turbulence | **gravity-horizon**: Unification.KerrNewman; **turbulence**: Unification.Hinge, Unification.Turbulence |
| `Interlock.cut_clock_interlock` | `cross-domain-proof` | gravity-horizon, turbulence | **gravity-horizon**: Unification.BlackHole, Unification.Geometry, Unification.Jacobson, Unification.LedgerOrbit, Unification.MeasuredSpacetime, Unification.RecordLocalityD3, Unification.RecordStabilityD3; **turbulence**: Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.SelfUpdateRecorder |
| `K41FromLedger.cut_clock_interlock_from_ledger` | `cross-domain-proof` | gravity-horizon, turbulence | **gravity-horizon**: Unification.BlackHole, Unification.Geometry, Unification.Jacobson, Unification.LedgerOrbit, Unification.MeasuredSpacetime, Unification.RecordLocalityD3, Unification.RecordStabilityD3; **turbulence**: Unification.K41FromLedger, Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.SelfUpdateRecorder |
| `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock` | `cross-domain-proof` | gravity-horizon, turbulence | **gravity-horizon**: Unification.BlackHole, Unification.ErasureIntoGeometry, Unification.Geometry, Unification.Jacobson, Unification.LedgerOrbit, Unification.MeasuredSpacetime, Unification.RecordLocalityD3, Unification.RecordStabilityD3; **turbulence**: Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.SelfUpdateRecorder |
| `Synchrony.wholes_synchronise_dynamically` | `conjunction-containing-cross-domain-leaf` | neural, turbulence | **neural**: Unification.Synchrony; **turbulence**: Unification.Correspondence, Unification.InfiniteWhole |
| `Chain.bridge_four_intelligence_and_time` | `conjunction-containing-cross-domain-leaf` | neural, turbulence | **neural**: Unification.CodeShadow, Unification.CodeTiming; **turbulence**: Unification.Triads |
| `Chain.unification` | `conjunction-containing-cross-domain-leaf` | gravity-horizon, neural, turbulence | **gravity-horizon**: Unification.Geometry, Unification.Jacobson; **neural**: Unification.CodeShadow, Unification.CodeTiming; **turbulence**: Unification.Triads, Unification.Turbulence |
| `Spine.laterBridges` | `conjunction-containing-cross-domain-leaf` | cosmology, gravity-horizon, neural, turbulence | **cosmology**: Unification.Cosmology; **gravity-horizon**: Unification.BlackHole, Unification.KerrNewman, Unification.PageCurve; **neural**: Unification.CodeShadow, Unification.Synchrony; **turbulence**: Unification.Correspondence, Unification.Hinge, Unification.InfiniteWhole, Unification.PhaseCascade, Unification.Triads, Unification.Turbulence, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank |
| `Spine.zeitlin_wholesSync` | `conjunction-containing-cross-domain-leaf` | neural, turbulence | **neural**: Unification.Synchrony; **turbulence**: Unification.Correspondence, Unification.InfiniteWhole |
| `Spine.spine` | `conjunction-containing-cross-domain-leaf` | cosmology, gravity-horizon, neural, turbulence | **cosmology**: Unification.Cosmology; **gravity-horizon**: Unification.BlackHole, Unification.Geometry, Unification.Jacobson, Unification.KerrNewman, Unification.PageCurve; **neural**: Unification.CodeShadow, Unification.CodeTiming, Unification.Synchrony; **turbulence**: Unification.Correspondence, Unification.InfiniteWhole, Unification.PhaseCascade, Unification.Triads, Unification.Turbulence, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank |
| `Spine.spine_zeitlin` | `conjunction-containing-cross-domain-leaf` | cosmology, gravity-horizon, neural, turbulence | **cosmology**: Unification.Cosmology; **gravity-horizon**: Unification.BlackHole, Unification.Geometry, Unification.Jacobson, Unification.KerrNewman, Unification.PageCurve; **neural**: Unification.CodeShadow, Unification.CodeTiming, Unification.Synchrony; **turbulence**: Unification.Correspondence, Unification.InfiniteWhole, Unification.OmegaMoves, Unification.PhaseCascade, Unification.Triads, Unification.Turbulence, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.ZeitlinSide |
| `Spine.spine_of_coherent` | `conjunction-containing-cross-domain-leaf` | cosmology, gravity-horizon, neural, turbulence | **cosmology**: Unification.Cosmology; **gravity-horizon**: Unification.BlackHole, Unification.Geometry, Unification.Jacobson, Unification.KerrNewman, Unification.PageCurve; **neural**: Unification.CodeShadow, Unification.CodeTiming, Unification.Synchrony; **turbulence**: Unification.Correspondence, Unification.InfiniteWhole, Unification.PhaseCascade, Unification.Triads, Unification.Turbulence, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank |
| `CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap` | `conjunction-containing-cross-domain-leaf` | gravity-horizon, turbulence | **gravity-horizon**: Unification.BlackHole; **turbulence**: Unification.Hinge, Unification.Turbulence |
| `CrossDomainInterlock.k41_root_fluid_horizon_interlock` | `conjunction-containing-cross-domain-leaf` | gravity-horizon, turbulence | **gravity-horizon**: Unification.BlackHole; **turbulence**: Unification.OmegaMoves, Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.ZeitlinSide |
| `CrossDomainInterlock.universal_reversible_cut_interlock` | `conjunction-containing-cross-domain-leaf` | cosmology, gravity-horizon, neural, turbulence | **cosmology**: Unification.CosmicWebAlphabet, Unification.CosmologicalDelta, Unification.Cosmology, Unification.SliceVsContainerDelta; **gravity-horizon**: Unification.BlackHole; **neural**: Unification.Coherence; **turbulence**: Unification.Hinge, Unification.OmegaMoves, Unification.Turbulence, Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank, Whole.ZeitlinSide |
| `Interlock.cut_clock_omega_nine_fourths_iff` | `conjunction-containing-cross-domain-leaf` | gravity-horizon, turbulence | **gravity-horizon**: Unification.Geometry, Unification.Jacobson, Unification.LedgerOrbit, Unification.MeasuredSpacetime, Unification.RecordLocalityD3, Unification.RecordStabilityD3; **turbulence**: Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank |
| `StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged` | `conjunction-containing-cross-domain-leaf` | kinetic-theory, turbulence | **kinetic-theory**: Unification.StosszahlFromErasure; **turbulence**: Whole.K41RecordSide, Whole.RecordFourier, Whole.RecordGrid, Whole.RecordMatch, Whole.RecordRank |

### 4d. Borderline Cases (Definitions Only, Shared Data Containers Only, Pure Conjunctions)

| Theorem | Primary Domain | Classification | Substantive Domains Touched |
|---|---|---|---|
| `Collapse.collapse_ends_registered_time` | `turbulence` | `conjunction-containing-cross-domain-defs` | neural, thermodynamics, turbulence |
| `Cosmology.friedmann_first_equation_of_registration_and_continuity` | `cosmology` | `cross-domain-defs-only` | cosmology, gravity-horizon, thermodynamics |
| `Coherence.coherence_no_erasure` | `neural` | `cross-domain-defs-only` | neural, thermodynamics |
| `Chain.horizonBath_kT` | `gravity-horizon` | `cross-domain-defs-only` | gravity-horizon, thermodynamics |
| `Chain.horizon_minHeat_eq_clausius_rhs` | `gravity-horizon` | `cross-domain-defs-only` | gravity-horizon, thermodynamics |
| `Chain.horizonRegistrar_kT` | `gravity-horizon` | `cross-domain-defs-only` | gravity-horizon, thermodynamics |
| `Chain.clausius_iff_registration_heat` | `gravity-horizon` | `cross-domain-defs-only` | gravity-horizon, thermodynamics |
| `Chain.toCodeShadowRegistrar_cost` | `neural` | `cross-domain-defs-only` | neural, thermodynamics |
| `Chain.bridge_three_einstein_of_registration_clausius` | `gravity-horizon` | `cross-domain-defs-only` | gravity-horizon, thermodynamics |
| `Chain.bridge_three_horizon_gravity` | `gravity-horizon` | `cross-domain-defs-only` | gravity-horizon, thermodynamics |
| `LedgerOrbit.ledger_orbit_stable_iff` | `gravity-horizon` | `cross-domain-defs-only` | gravity-horizon, thermodynamics |
| `TimeFromReversibleWhole.arrow_at_the_cut` | `thermodynamics` | `conjunction-containing-cross-domain-defs` | thermodynamics, turbulence |
| `PhysicalMatMulFloor.singleTick_simultaneous_matmul_heat_floor` | `thermodynamics` | `conjunction-containing-cross-domain-defs` | thermodynamics, turbulence |
| `MeasurementAsErasure.measurementCut_step_one_clock` | `quantum-measurement` | `cross-domain-defs-only` | quantum-measurement, thermodynamics |
| `Quantum.galerkin_quantum` | `pure maths` | `shared-data-container-only` | neural, turbulence |
| `Metatime.metatime_from_nine_fourths` | `turbulence` | `shared-data-container-only` | neural, thermodynamics, turbulence |
| `PageCurve.codeShadow_hides_triangleDensity` | `gravity-horizon` | `shared-data-container-only` | gravity-horizon, neural |
| `Spine.zeitlin_metatime` | `turbulence` | `shared-data-container-only` | neural, thermodynamics, turbulence |
| `Primes.primes_bridge` | `pure maths` | `conjunction-only` | neural, thermodynamics |
| `Cosmology.cosmic_turbulence_reynolds_cap` | `cosmology` | `conjunction-only` | cosmology, gravity-horizon, thermodynamics, turbulence |

## 5. `CONJECTURE`-Tagged Identifications (Unformalised Prose Links, 4 theorems)

Detected mechanically from Lean docstrings:

- **`PhysicsSpine.vacuum_density_area_bound`** (`cosmology`): **CONJECTURE.** That this `C / L²` is the observed cosmological constant, or fixes its size.
- **`PhysicsSpine.grain_composes`** (`turbulence`): **CONJECTURE.** This grain describes the running of couplings in the sense of Wilson (1971).
- **`LedgerOrbit.ledger_orbit_stable_iff`** (`gravity-horizon`): **CONJECTURE (physical reading):** Identifying circular-orbit stability with the persistence of a
- **`ErasureIntoGeometry.turbulent_erasure_area_growth_interlock`** (`gravity-horizon`): Physical identification (CONJECTURE beyond Jacobson 1995): identifying the bounding horizon's

## 6. Full Matrix: Headline Theorems × Premises × Proof Modules (160 theorems)

| Theorem | Domain | Direct Premises | Expanded Premises (incl. nested) | Transitive Project Modules (proof) | Cross-Domain Verdict |
|---|---|---|---|---|---|
| `WholeAndCuts.T2_and_D4_equal_cut_ranks` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `WholeAndCuts` | `single-domain` |
| `WholeAndCuts.T2_not_restriction_equiv_D4` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `WholeAndCuts` | `single-domain` |
| `WholeAndCuts.coordCommLaw_linearContains_matMul` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `WholeAndCuts` | `single-domain` |
| `WholeAndCuts.rankDecomp_pullback_exact` | `pure maths` | `WholeAndCuts.LinearContains` | *(same as direct)* | `WholeAndCuts` | `single-domain` |
| `WholeAndCuts.linearContains_matMul_le_dim` | `pure maths` | `WholeAndCuts.LinearContains` | *(same as direct)* | `WholeAndCuts` | `single-domain` |
| `NoFaithfulGrain.measurement_ceiling` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `NoFaithfulGrain` | `single-domain` |
| `NoFaithfulGrain.measurement_ceiling_no_dimension_decoder` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `NoFaithfulGrain` | `single-domain` |
| `NoFaithfulGrain.cost_floor` | `pure maths` | `NoFaithfulGrain.Whole` | `ExternalOmegaNineFourths`, `WholeAndCuts.LinearContains` | `NoFaithfulGrain`, `WholeAndCuts` | `single-domain` |
| `NoFaithfulGrain.cost_floor_unbounded` | `pure maths` | `NoFaithfulGrain.Whole` | `ExternalOmegaNineFourths`, `WholeAndCuts.LinearContains` | `NoFaithfulGrain`, `WholeAndCuts` | `single-domain` |
| `NoFaithfulGrain.integrator_deficit` | `pure maths` | `NoFaithfulGrain.Stepper`, `NoFaithfulGrain.Whole` | `ExternalOmegaNineFourths`, `WholeAndCuts.LinearContains` | `NoFaithfulGrain`, `WholeAndCuts` | `single-domain` |
| `NoFaithfulGrain.no_faithful_grain` | `pure maths` | `NoFaithfulGrain.Stepper`, `NoFaithfulGrain.Whole` | `ExternalOmegaNineFourths`, `WholeAndCuts.LinearContains` | `NoFaithfulGrain`, `WholeAndCuts` | `single-domain` |
| `WholeWitness.witness_capstone` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `NoFaithfulGrain`, `WholeAndCuts`, `WholeWitness` | `single-domain` |
| `WholeWitness.witness_no_faithful_grain` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `NoFaithfulGrain`, `WholeAndCuts`, `WholeWitness` | `single-domain` |
| `WholeWitness.nonlinear_contains_blocks_unbounded_floor` | `pure maths` | `WholeAndCuts.ExactCostModel` | *(same as direct)* | `WholeAndCuts`, `WholeWitness` | `single-domain` |
| `Whole.zeitlin_hardness` | `turbulence` | `Whole.InverseModScalars`, `Whole.SideLift` | *(same as direct)* | `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `single-domain` |
| `Whole.zeitlin_exponent` | `turbulence` | `MatrixMulExponentDef (ω)`, `Whole.SideLift` | *(same as direct)* | `Whole.ZeitlinHardness` | `single-domain` |
| `Whole.zeitlin_corollary_A` | `turbulence` | `ExternalOmegaNineFourths`, `Whole.SideLift` | *(same as direct)* | `Whole.ZeitlinHardness` | `single-domain` |
| `Whole.odd_torus_hardness` | `turbulence` | `Whole.InverseModScalars` | *(same as direct)* | `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `single-domain` |
| `Whole.even_sphere_hardness` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `Whole.ZeitlinHardness`, `Whole.ZeitlinSide`, `Whole.ZeitlinSphere` | `single-domain` |
| `CenteredKernel.centeredLaplacian_ker_le_scalars` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `CenteredKernel`, `Whole.ZeitlinKernel`, `Whole.ZeitlinSide` | `single-domain` |
| `CenteredKernel.centeredLaplacian_exists_inverseModScalars` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `CenteredKernel`, `OmegaMoves`, `Whole.ZeitlinHardness`, `Whole.ZeitlinKernel`, `Whole.ZeitlinSide` | `single-domain` |
| `CenteredKernel.centered_torus_polar_restriction` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `CenteredKernel`, `OmegaMoves`, `Whole.ZeitlinEven`, `Whole.ZeitlinHardness`, `Whole.ZeitlinKernel`, `Whole.ZeitlinSide` | `single-domain` |
| `ZeitlinIntegrators.doubleCommTorus_exists_inverseModScalars` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `OmegaMoves`, `ZeitlinIntegrators`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `single-domain` |
| `ZeitlinIntegrators.doubleComm_torus_hardness` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `OmegaMoves`, `ZeitlinIntegrators`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide`, `Whole.ZeitlinWeyl` | `single-domain` |
| `ZeitlinIntegrators.midpoint_quadratic_jet` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `Whole.ZeitlinSide` | `single-domain` |
| `ZeitlinIntegrators.h_degeneration_separated_le` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `ZeitlinIntegrators`, `Whole.ZeitlinHardness` | `single-domain` |
| `ZeitlinExcess.commutatorLaw_carriesWhole_of_ge_64` | `turbulence` | `ExternalOmegaNineFourths` | *(same as direct)* | `OmegaMoves`, `QuantumClassical`, `QuantumClassical.GeometricBorderRank`, `QuantumClassical.SpectralRank`, `QuantumClassical.SpectralTensor`, `ZeitlinExcess`, `Whole.CutsVsWhole`, `Whole.ZeitlinSide` | `single-domain` |
| `ZeitlinExcess.commutatorLaw_carriesWhole_of_ge_57` | `turbulence` | `ExternalOmegaNineFourths` | *(same as direct)* | `OmegaMoves`, `QuantumClassical`, `QuantumClassical.GeometricBorderRank`, `QuantumClassical.SpectralRank`, `QuantumClassical.SpectralTensor`, `ZeitlinExcess`, `Whole.CutsVsWhole`, `Whole.ZeitlinSide` | `single-domain` |
| `ZeitlinExcess.streamPolarLaw_carriesWhole` | `turbulence` | `ExternalOmegaNineFourths`, `Whole.SideLift` | *(same as direct)* | `OmegaMoves`, `QuantumClassical`, `QuantumClassical.GeometricBorderRank`, `QuantumClassical.SpectralRank`, `QuantumClassical.SpectralTensor`, `ZeitlinExcess`, `Whole.CutsVsWhole`, `Whole.ZeitlinSide` | `single-domain` |
| `ZeitlinExcess.doubleCommRealTorus_streamPolarLaw_carriesWhole` | `turbulence` | `ExternalOmegaNineFourths` | *(same as direct)* | `OmegaMoves`, `QuantumClassical`, `QuantumClassical.GeometricBorderRank`, `QuantumClassical.SpectralRank`, `QuantumClassical.SpectralTensor`, `ZeitlinExcess`, `ZeitlinIntegrators`, `Whole.CutsVsWhole`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide`, `Whole.ZeitlinWeyl` | `single-domain` |
| `MidpointUnroll.midpointUnroll_h_jet` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `MidpointUnroll`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `single-domain` |
| `MidpointUnroll.integrator_borderRank_lower_bound_omega` | `turbulence` | `MatrixMulExponentDef (ω)` | *(same as direct)* | `MidpointUnroll`, `QuantumClassical.GeometricBorderRank`, `QuantumClassical.SpectralTensor`, `ZeitlinExcess`, `ZeitlinIntegrators`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `single-domain` |
| `MidpointUnroll.doubleCommTorus_midpointUnroll_lower_bound` | `turbulence` | `MidpointUnroll.PolySLP / ComputesWithGates`, `Whole.InverseModScalars` | *(same as direct)* | `MidpointUnroll`, `QuantumClassical.GeometricBorderRank`, `QuantumClassical.SpectralTensor`, `ZeitlinExcess`, `ZeitlinIntegrators`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide`, `Whole.ZeitlinWeyl` | `single-domain` |
| `MidpointUnroll.midpointUnroll_slpCost_exponent` | `turbulence` | `MatrixMulExponentDef (ω)` | *(same as direct)* | `MidpointUnroll`, `QuantumClassical.GeometricBorderRank`, `QuantumClassical.SpectralTensor`, `ZeitlinExcess`, `ZeitlinIntegrators`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `single-domain` |
| `WriteResetCycle.write_free` | `thermodynamics` | `Landauer.ThermalBath` | *(same as direct)* | `FeedbackBound`, `Landauer`, `WriteResetCycle` | `single-domain` |
| `WriteResetCycle.unwrite_free` | `thermodynamics` | `Landauer.ProbDist`, `Landauer.ThermalBath` | *(same as direct)* | `FeedbackBound`, `Landauer`, `WriteResetCycle` | `single-domain` |
| `WriteResetCycle.reset_costs` | `thermodynamics` | `Landauer.ProbDist`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | *(same as direct)* | `FeedbackBound`, `Landauer` | `single-domain` |
| `WriteResetCycle.three_stroke_cycle` | `thermodynamics` | `Landauer.ThermalBath`, `WriteResetCycle.ThreeStrokeCycle` | `Landauer.ThermodynamicProcess (second_law)` | `Collapse`, `ComplexityEngine`, `FeedbackBound`, `Landauer`, `WriteResetCycle` | `single-domain` |
| `WriteResetCycle.no_double_charge` | `thermodynamics` | `Landauer.ThermalBath` | *(same as direct)* | `Collapse`, `ComplexityEngine`, `FeedbackBound`, `Landauer`, `WriteResetCycle` | `single-domain` |
| `GaussianEngine.gaussian_expansion` | `thermodynamics` | `GaussianPosDetCov` | *(same as direct)* | `GaussianEngine` | `single-domain` |
| `GaussianEngine.gaussian_capacity` | `thermodynamics` | `GaussianOrthonormalReadout` | *(same as direct)* | `GaussianEngine` | `single-domain` |
| `GaussianEngine.gaussian_capacity_le` | `thermodynamics` | `GaussianUnitGainCap` | *(same as direct)* | `GaussianEngine` | `single-domain` |
| `GaussianEngine.gaussian_reset_cost` | `thermodynamics` | `Landauer.ProbDist`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | *(same as direct)* | `FeedbackBound`, `Landauer`, `WriteResetCycle` | `single-domain` |
| `GaussianEngine.gaussian_reset_resolution_floor` | `thermodynamics` | `GaussianQuantisedDensityBound`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | *(same as direct)* | `GaussianEngine`, `Landauer` | `single-domain` |
| `EntropyCertificate.certificate_iff_cond_entropy` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `EntropyCertificate` | `single-domain` |
| `DimensionEstimateLimit.logLogSlope_le_of_radius_ratio` | `pure maths` | `RadiusRatioFloor` | *(same as direct)* | `DimensionEstimateLimit` | `single-domain` |
| `DimensionEstimateLimit.logLogSlope_le_decade` | `pure maths` | `RadiusRatioFloor` | *(same as direct)* | `DimensionEstimateLimit` | `single-domain` |
| `Collapse.concentration_kills_information` | `pure maths` | `BoundedDifferencesReadout` | *(same as direct)* | `Collapse`, `Landauer` | `single-domain` |
| `Collapse.collapse_ends_registered_time` | `turbulence` | `Collapse.CollapseReadout (premiseP)`, `Hinge.H1` | `K41RecordAdequacy`, `TriadWitnessPresent`, `Turbulence.KolmogorovScaling` | `Clocks`, `CodeShadow`, `Collapse`, `Hinge`, `Landauer`, `Metatime`, `Registration`, `Triads`, `Turbulence`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-defs` |
| `Collapse.buchdahl_uniform_density` | `gravity-horizon` | `Collapse.UniformDensityPressure` | *(same as direct)* | `Collapse` | `single-domain` |
| `Correspondence.fluid_is_quantum` | `turbulence` | `Correspondence.ConjEquivariant`, `Correspondence.ZeitlinFluid + Propagator` | *(same as direct)* | `Correspondence`, `Quantum.Dynamics`, `Quantum.States` | `single-domain` |
| `Correspondence.ViscousZeitlinFluid.viscosity_decoheres` | `turbulence` | `Correspondence.ConjEquivariant`, `Correspondence.ViscousZeitlinFluid` | *(same as direct)* | `Correspondence` | `single-domain` |
| `S3Closure.s3_no_compact_closure` | `turbulence` | `S3Closure.CompactClosure`, `S3Closure.KillingCartanInput`, `S3Closure.S3RecordModel` | *(same as direct)* | `S3Closure.Casework`, `S3Closure.Characters`, `S3Closure.Skeleton` | `single-domain` |
| `SteadyRegistrar.steady_registration_heat` | `thermodynamics` | `Landauer.ThermalBath` | *(same as direct)* | `Landauer`, `RegistrarCycle`, `SteadyRegistrar` | `single-domain` |
| `SteadyRegistrar.run_roundTrip_iff` | `thermodynamics` | *(none — pure math / side conds only)* | *(same as direct)* | `RegistrarCycle` | `single-domain` |
| `SteadyRegistrar.bounded_whole_ratio_tendsto` | `thermodynamics` | `Registration.WholeProductScaling`, `SteadyRegistrar.SteadyRegistrar`, `WritesCarryWholeScaling` | `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `Landauer`, `RegistrarCycle`, `Registration`, `SteadyRegistrar` | `single-domain` |
| `Quantum.galerkin_quantum` | `pure maths` | `TriadWitnessPresent` | *(same as direct)* | `Clocks`, `CodeShadow`, `Quantum`, `Quantum.Dynamics`, `Quantum.Effects`, `Quantum.Entanglement`, `Quantum.Preparation`, `Quantum.Records`, `Quantum.Scale`, `Quantum.States`, `Triads`, `Whole.CutsVsWhole`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SeparatingTest` | `shared-data-container-only` |
| `InfiniteWhole.continuum_registration_heat_and_time_unbounded` | `turbulence` | `InfiniteWhole.BoundedRateChannel`, `Registration.Registrar (landauer)` | *(same as direct)* | `InfiniteWhole`, `Registration`, `Triads`, `Whole.SeparatingTest` | `cross-domain-proof` |
| `Metatime.metatime_from_nine_fourths` | `turbulence` | `Hinge.H1`, `Metatime.RegisteredClock` | `K41RecordAdequacy`, `TriadWitnessPresent`, `Turbulence.KolmogorovScaling` | `Clocks`, `CodeShadow`, `Hinge`, `InfiniteWhole`, `Metatime`, `Registration`, `Simultaneity`, `Triads`, `Turbulence`, `Whole.SeparatingTest` | `shared-data-container-only` |
| `BlackHole.horizon_capacity_cap` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Registration.Registrar (landauer)` | *(same as direct)* | `BlackHole`, `Registration` | `conjunction-containing-cross-domain-leaf` |
| `BlackHole.evaporation_at_landauer_bound` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)` | *(same as direct)* | `BlackHole`, `Landauer` | `conjunction-containing-cross-domain-leaf` |
| `Primes.primes_bridge` | `pure maths` | `Landauer.MemoryRegistrarModel`, `Primes.EulerGasInputs` | `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `Clocks`, `CodeShadow`, `Landauer`, `Primes`, `Registration` | `conjunction-only` |
| `Synchrony.CoupledPair.pair_synchronises_without_records` | `neural` | `Registration.Registrar (landauer)`, `Synchrony.CoupledPair + ClockedReadout` | *(same as direct)* | `Correspondence`, `Registration`, `Synchrony` | `conjunction-containing-cross-domain-leaf` |
| `Synchrony.wholes_synchronise_dynamically` | `neural` | `InfiniteWhole.HasSeparatingWitness`, `Synchrony.CoadvectedPair + Propagator` | *(same as direct)* | `Correspondence`, `InfiniteWhole`, `Quantum.Dynamics`, `Synchrony`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-leaf` |
| `PhaseCascade.phase_cascade_synthesis` | `turbulence` | `PhaseCascade.InertialCascadeRegime` | `Hinge.H1`, `TriadWitnessPresent` | `Hinge`, `PhaseCascade`, `Triads`, `Whole.SeparatingTest` | `single-domain` |
| `KerrNewman.kn_horizon_capacity_cap` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `KerrNewmanSubextremal`, `Registration.Registrar (landauer)` | *(same as direct)* | `BlackHole`, `KerrNewman`, `Registration` | `cross-domain-proof` |
| `KerrNewman.smarr_kerr_newman` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `KerrNewmanSubextremal` | *(same as direct)* | `BlackHole`, `KerrNewman` | `single-domain` |
| `KerrNewman.kn_evaporation_at_landauer_bound` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `KerrNewmanSubextremal` | *(same as direct)* | `BlackHole`, `KerrNewman`, `Landauer` | `conjunction-containing-cross-domain-leaf` |
| `PageCurve.codeShadow_hides_triangleDensity` | `gravity-horizon` | `CodeShadow.HasTriangleContent`, `PageCurve.QuantumCodeShadow` | *(same as direct)* | `CodeShadow`, `PageCurve`, `Quantum.Preparation`, `Whole.SeparatingTest` | `shared-data-container-only` |
| `PageCurve.bhBits_page_time_cap` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `PageCurve.BekensteinBoundedSchedule` | *(same as direct)* | `BlackHole`, `PageCurve`, `Quantum.Entanglement` | `single-domain` |
| `Cosmology.cosmic_turbulence_reynolds_cap` | `cosmology` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `Cosmology.CosmicBoundedWhole` | `Hinge.H1`, `K41RecordAdequacy`, `TriadWitnessPresent`, `Turbulence.KolmogorovScaling` | `BlackHole`, `Cosmology`, `Hinge`, `Registration`, `Triads`, `Turbulence`, `Whole.SeparatingTest` | `conjunction-only` |
| `Cosmology.friedmann_first_equation_of_registration_and_continuity` | `cosmology` | `ApparentHorizonClausiusBalance`, `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `Cosmology.ConservedFLRW`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Registration.Registrar (landauer)` | *(same as direct)* | `BlackHole`, `Cosmology`, `Landauer`, `Registration` | `cross-domain-defs-only` |
| `CodeShadow.intelligence_resists_decoherence_of_cut` | `neural` | `CodeShadow.CodeLayer`, `CodeShadow.HasTriangleContent`, `Registration.Registrar (landauer)` | *(same as direct)* | `CodeShadow`, `Whole.SeparatingTest` | `single-domain` |
| `CodeTiming.hinge_conscious_iff_codeDriven` | `neural` | `CodeTiming.CodeBoundWhole` | *(same as direct)* | `CodeTiming` | `single-domain` |
| `Coherence.coherence_no_erasure` | `neural` | `Coherence.TolerancePartition`, `Landauer.ProbDist`, `Landauer.ThermalBath` | *(same as direct)* | `Coherence`, `Landauer` | `cross-domain-defs-only` |
| `Coherence.compress_cheaper` | `neural` | `CapacityOverflow`, `Coherence.EncodingProcess`, `Landauer.ThermalBath` | `Landauer.ThermodynamicProcess (second_law)` | `Coherence`, `Landauer` | `cross-domain-proof` |
| `CodeOrigin.first_code_at_capacity` | `neural` | `CapacityOverflow`, `Coherence.EncodingProcess`, `Landauer.ThermalBath` | `Landauer.ThermodynamicProcess (second_law)` | `CodeOrigin`, `Coherence`, `Landauer` | `cross-domain-proof` |
| `Hinge.H2Coherent.first_code_step_at_overflow` | `neural` | `Hinge.H2Coherent` | `CodeOrigin.FeedbackLoop`, `Coherence.EncodingProcess`, `Coherence.FlowModel`, `Hinge.H1`, `Hinge.H2`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `CodeOrigin`, `Coherence`, `Hinge`, `Landauer` | `cross-domain-proof` |
| `Hinge.H2Coherent.steered_strict_advantage` | `neural` | `Hinge.H2Coherent` | `CodeOrigin.FeedbackLoop`, `Coherence.EncodingProcess`, `Coherence.FlowModel`, `Hinge.H1`, `Hinge.H2`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `CodeOrigin`, `Coherence`, `Hinge`, `Landauer` | `cross-domain-proof` |
| `Hinge.H2Coherent.closedLoop_beats_replay` | `neural` | `Hinge.H2Coherent` | `CodeOrigin.FeedbackLoop`, `Coherence.EncodingProcess`, `Coherence.FlowModel`, `Hinge.H1`, `Hinge.H2`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `CodeOrigin`, `Coherence`, `Hinge`, `Landauer` | `cross-domain-proof` |
| `LyapunovExponentAccounting.exponent_tickEntropy` | `pure maths` | `LyapunovExponentAccounting.HasExponent` | *(same as direct)* | `LyapunovExponentAccounting` | `single-domain` |
| `LyapunovExponentAccounting.exponent_tickEntropy_iff` | `pure maths` | `LyapunovExponentAccounting.HasExponent` | *(same as direct)* | `LyapunovExponentAccounting` | `single-domain` |
| `LyapunovExponentAccounting.nine_fourths_iff` | `pure maths` | `LyapunovExponentAccounting.HasExponent` | *(same as direct)* | `LyapunovExponentAccounting` | `single-domain` |
| `LyapunovExponentAccounting.nine_fourths_iff_physical` | `pure maths` | `LyapunovExponentAccounting.HasExponent` | *(same as direct)* | `LyapunovExponentAccounting` | `single-domain` |
| `PhysicsSpine.vacuum_density_area_bound` | `cosmology` | `CKNAreaBitBudget`, `CKNEnergyPerBitCap` | *(same as direct)* | *(none)* | `single-domain` |
| `PhysicsSpine.volume_count_exceeds_area_budget` | `gravity-horizon` | `PlanckVolumeExceedsAreaThreshold` | *(same as direct)* | *(none)* | `single-domain` |
| `PhysicsSpine.areaBitBudget_lt_planckCells` | `gravity-horizon` | `PlanckVolumeExceedsAreaThreshold` | *(same as direct)* | `AreaCollision`, `PhysicsSpine` | `single-domain` |
| `PhysicsSpine.planck_grain_volume_filling_collides` | `gravity-horizon` | *(none — pure math / side conds only)* | *(same as direct)* | `AreaCollision`, `PhysicsSpine` | `single-domain` |
| `PhysicsSpine.volume_filling_collides_beyond_explicit_size` | `gravity-horizon` | *(none — pure math / side conds only)* | *(same as direct)* | `AreaCollision`, `PhysicsSpine` | `single-domain` |
| `PhysicsSpine.bhBits_eq_area_planckUnits` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)` | *(same as direct)* | `BlackHole` | `single-domain` |
| `PhysicsSpine.recordCap_eq_area_planckUnits` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)` | *(same as direct)* | `BlackHole`, `GravityRecord` | `single-domain` |
| `PhysicsSpine.horizon_record_budget` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Registration.Registrar (landauer)` | *(same as direct)* | `BlackHole`, `GravityRecord`, `Jacobson`, `PhysicsSpine`, `Registration` | `conjunction-containing-cross-domain-leaf` |
| `PhysicsSpine.condDist_prob` | `thermodynamics` | `Landauer.ProbDist` | *(same as direct)* | `Landauer`, `MeasurementCentre`, `PhysicsSpine` | `single-domain` |
| `PhysicsSpine.innerEntropy_eq_condDist` | `thermodynamics` | `Landauer.ProbDist` | *(same as direct)* | `Landauer`, `MeasurementCentre`, `PhysicsSpine` | `single-domain` |
| `PhysicsSpine.classical_cut` | `thermodynamics` | `Landauer.ProbDist` | *(same as direct)* | `Landauer`, `MeasurementCentre` | `single-domain` |
| `PhysicsSpine.record_not_invertible` | `pure maths` | `CapacityOverflow` | *(same as direct)* | *(none)* | `single-domain` |
| `PhysicsSpine.measurement_ceiling` | `pure maths` | `CapacityOverflow` | *(same as direct)* | `PhysicsSpine` | `single-domain` |
| `PhysicsSpine.grain_monotone` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `LowPassEnergy` | `single-domain` |
| `PhysicsSpine.grain_composes` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `LowPassEnergy` | `single-domain` |
| `PhysicsSpine.grain_nests` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `LowPassEnergy`, `PhysicsSpine` | `single-domain` |
| `PhysicsSpine.grain_nests_energy` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `LowPassEnergy`, `PhysicsSpine` | `single-domain` |
| `PhysicsSpine.faster_expansion_exits_earlier` | `cosmology` | *(none — pure math / side conds only)* | *(same as direct)* | `Cosmology` | `single-domain` |
| `PhysicsSpine.two_rate_exit_times` | `cosmology` | *(none — pure math / side conds only)* | *(same as direct)* | `Cosmology`, `PhysicsSpine` | `single-domain` |
| `Chain.shiftAction_eq_clockConj` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `Clocks`, `QuantumClassical` | `single-domain` |
| `Chain.pairDataLaw_clocks_shiftEquivariant` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `Chain`, `Clocks`, `QuantumClassical` | `single-domain` |
| `Chain.pairDataLaw_clocks_trilinear_shiftInvariant` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `Chain`, `Clocks`, `QuantumClassical`, `Whole.BlockMul` | `single-domain` |
| `Chain.turbulent_whole_to_cut_ratio_ge_of_record` | `turbulence` | `K41RecordAdequacy`, `Registration.Registrar (landauer)` | `Turbulence.KolmogorovScaling` | `Hinge`, `Registration`, `Turbulence` | `cross-domain-proof` |
| `Chain.turbulent_whole_to_cut_ratio_ge` | `turbulence` | `Hinge.H1`, `Registration.Registrar (landauer)` | `K41RecordAdequacy`, `Turbulence.KolmogorovScaling` | `Chain`, `Hinge`, `Registration`, `Turbulence` | `cross-domain-proof` |
| `Chain.horizon_TU_pos` | `gravity-horizon` | `Geometry.Region + Pencils` | *(same as direct)* | `Geometry` | `single-domain` |
| `Chain.horizonBath_kT` | `gravity-horizon` | `Geometry.Region + Pencils` | *(same as direct)* | `Chain`, `Geometry`, `Landauer` | `cross-domain-defs-only` |
| `Chain.horizon_minHeat_eq_clausius_rhs` | `gravity-horizon` | `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Registration.Registrar (landauer)` | *(same as direct)* | `Chain`, `Geometry`, `Jacobson`, `Landauer`, `Registration` | `cross-domain-defs-only` |
| `Chain.couplingConstant_in_bitDensity` | `gravity-horizon` | `Geometry.Region + Pencils` | *(same as direct)* | `Chain`, `Geometry`, `Jacobson` | `single-domain` |
| `Chain.horizonRegistrar_kT` | `gravity-horizon` | `Geometry.Region + Pencils` | *(same as direct)* | `Chain`, `Geometry`, `Landauer`, `Registration` | `cross-domain-defs-only` |
| `Chain.clausius_iff_registration_heat` | `gravity-horizon` | `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Registration.Registrar (landauer)` | *(same as direct)* | `Chain`, `Geometry`, `Jacobson`, `Landauer`, `Registration` | `cross-domain-defs-only` |
| `Chain.toCodeShadowRegistrar_cost` | `neural` | `Registration.Registrar (landauer)` | *(same as direct)* | `Chain`, `CodeShadow`, `Registration` | `cross-domain-defs-only` |
| `Chain.bridge_one_from_einstein_postulates` | `pure maths` | `Simultaneity.EinsteinBoostPostulates` | *(same as direct)* | `Simultaneity` | `single-domain` |
| `Chain.bridge_one_no_clock_to_whole` | `pure maths` | *(none — pure math / side conds only)* | *(same as direct)* | `Clocks`, `QuantumClassical`, `Simultaneity`, `Whole.CutsVsWhole`, `Whole.SeparatingTest` | `single-domain` |
| `Chain.bridge_two_turbulent_whole` | `turbulence` | `Hinge.H1`, `Hinge.ReynoldsLadder`, `Landauer.MemoryRegistrarModel` | `K41RecordAdequacy`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)`, `TriadWitnessPresent`, `Turbulence.KolmogorovScaling` | `Chain`, `Hinge`, `Landauer`, `Registration`, `Triads`, `Turbulence`, `Whole.Objections`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-leaf` |
| `Chain.bridge_three_einstein_of_registration_clausius` | `gravity-horizon` | `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Registration.Registrar (landauer)` | *(same as direct)* | `Chain`, `Geometry`, `Jacobson`, `Landauer`, `Registration` | `cross-domain-defs-only` |
| `Chain.bridge_three_horizon_gravity` | `gravity-horizon` | `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Registration.Registrar (landauer)` | *(same as direct)* | `Chain`, `Geometry`, `Jacobson`, `Landauer`, `Registration` | `cross-domain-defs-only` |
| `Chain.bridge_three_canonical_horizon_gravity` | `gravity-horizon` | `Geometry.Region + Pencils` | *(same as direct)* | `Chain`, `Geometry`, `Jacobson`, `Landauer`, `Registration` | `cross-domain-proof` |
| `Chain.bridge_four_intelligence_and_time` | `neural` | `Hinge.H2`, `Landauer.MemoryRegistrarModel` | `Hinge.H1`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)`, `TriadWitnessPresent` | `Chain`, `CodeShadow`, `CodeTiming`, `Hinge`, `Landauer`, `Registration`, `Triads`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-leaf` |
| `Chain.unification` | `spine-conjunction` | `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `Hinge.H1`, `Hinge.H2`, `Hinge.ReynoldsLadder`, `Landauer.MemoryRegistrarModel` | `K41RecordAdequacy`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)`, `TriadWitnessPresent`, `Turbulence.KolmogorovScaling` | `Chain`, `Clocks`, `CodeShadow`, `CodeTiming`, `Geometry`, `Hinge`, `Jacobson`, `Landauer`, `QuantumClassical`, `Registration`, `Simultaneity`, `Triads`, `Turbulence`, `Whole.CutsVsWhole`, `Whole.Objections`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-leaf` |
| `Spine.turbulent_record_exceeds_horizon` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `Hinge.H1`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `RecordExceedsHorizonBits`, `Registration.Registrar (landauer)` | `K41RecordAdequacy`, `Turbulence.KolmogorovScaling` | `BlackHole`, `Hinge`, `Registration`, `Turbulence` | `cross-domain-proof` |
| `Spine.turbulent_record_exceeds_kerrNewman` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `Hinge.H1`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `KerrNewmanSubextremal`, `RecordExceedsHorizonBits`, `Registration.Registrar (landauer)` | `K41RecordAdequacy`, `Turbulence.KolmogorovScaling` | `BlackHole`, `Hinge`, `KerrNewman`, `Registration`, `Turbulence` | `cross-domain-proof` |
| `Spine.turbulent_truncation_in_continuum` | `turbulence` | *(none — pure math / side conds only)* | *(same as direct)* | `Hinge`, `InfiniteWhole`, `Triads`, `Whole.SeparatingTest` | `single-domain` |
| `Spine.laterBridges` | `spine-conjunction` | `Hinge.H1`, `Landauer.MemoryRegistrarModel` | `K41RecordAdequacy`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)`, `TriadWitnessPresent`, `Turbulence.KolmogorovScaling` | `BlackHole`, `Clocks`, `CodeShadow`, `Collapse`, `Correspondence`, `Cosmology`, `Hinge`, `InfiniteWhole`, `KerrNewman`, `Landauer`, `Metatime`, `PageCurve`, `PhaseCascade`, `Primes`, `Quantum`, `Quantum.Dynamics`, `Quantum.Effects`, `Quantum.Entanglement`, `Quantum.Preparation`, `Quantum.Records`, `Quantum.Scale`, `Quantum.States`, `RegistrarCycle`, `Registration`, `Simultaneity`, `Spine`, `SteadyRegistrar`, `Synchrony`, `Triads`, `Turbulence`, `Whole.CutsVsWhole`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-leaf` |
| `Spine.zeitlin_separatingWitness` | `turbulence` | `Hinge.H1_zeitlin` | *(same as direct)* | `Hinge`, `InfiniteWhole`, `QuantumClassical`, `Whole.BlockMul`, `Whole.SeparatingTest` | `single-domain` |
| `Spine.zeitlin_borderRank_ge` | `turbulence` | `Hinge.H1_zeitlin` | *(same as direct)* | `Hinge`, `InfiniteWhole`, `Whole.BlockMul`, `Whole.SeparatingTest` | `single-domain` |
| `Spine.zeitlin_registration` | `turbulence` | `Hinge.H1_zeitlin`, `Registration.Registrar (landauer)` | `K41RecordAdequacy`, `Turbulence.KolmogorovScaling` | `Chain`, `Hinge`, `Registration`, `Turbulence` | `conjunction-containing-cross-domain-leaf` |
| `Spine.zeitlin_metatime` | `turbulence` | `Hinge.H1_zeitlin`, `Metatime.RegisteredClock` | `K41RecordAdequacy`, `Turbulence.KolmogorovScaling` | `Clocks`, `CodeShadow`, `Hinge`, `InfiniteWhole`, `Metatime`, `Registration`, `Simultaneity`, `Triads`, `Turbulence`, `Whole.SeparatingTest` | `shared-data-container-only` |
| `Spine.zeitlin_wholesSync` | `turbulence` | `Hinge.H1_zeitlin`, `InfiniteWhole.IsRestriction`, `Synchrony.CoadvectedPair + Propagator` | *(same as direct)* | `Correspondence`, `Hinge`, `InfiniteWhole`, `Quantum.Dynamics`, `QuantumClassical`, `Spine`, `Synchrony`, `Whole.BlockMul`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-leaf` |
| `Spine.spine` | `spine-conjunction` | `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `Hinge.H1`, `Hinge.H2`, `Hinge.ReynoldsLadder`, `Landauer.MemoryRegistrarModel` | `K41RecordAdequacy`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)`, `TriadWitnessPresent`, `Turbulence.KolmogorovScaling` | `BlackHole`, `Chain`, `Clocks`, `CodeShadow`, `CodeTiming`, `Collapse`, `Correspondence`, `Cosmology`, `Geometry`, `Hinge`, `InfiniteWhole`, `Jacobson`, `KerrNewman`, `Landauer`, `Metatime`, `PageCurve`, `PhaseCascade`, `Primes`, `Quantum`, `Quantum.Dynamics`, `Quantum.Effects`, `Quantum.Entanglement`, `Quantum.Preparation`, `Quantum.Records`, `Quantum.Scale`, `Quantum.States`, `QuantumClassical`, `RegistrarCycle`, `Registration`, `Simultaneity`, `Spine`, `SteadyRegistrar`, `Synchrony`, `Triads`, `Turbulence`, `Whole.CutsVsWhole`, `Whole.Objections`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-leaf` |
| `Spine.spine_zeitlin` | `spine-conjunction` | `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `Hinge.H1_zeitlin`, `Hinge.H2`, `Hinge.ReynoldsLadder`, `Landauer.MemoryRegistrarModel`, `TriadWitnessPresent` | `Hinge.H1`, `K41RecordAdequacy`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)`, `Turbulence.KolmogorovScaling` | `BlackHole`, `Chain`, `Clocks`, `CodeShadow`, `CodeTiming`, `Collapse`, `Correspondence`, `Cosmology`, `Geometry`, `Hinge`, `InfiniteWhole`, `Jacobson`, `KerrNewman`, `Landauer`, `Metatime`, `OmegaMoves`, `PageCurve`, `PhaseCascade`, `Primes`, `Quantum`, `Quantum.Dynamics`, `Quantum.Effects`, `Quantum.Entanglement`, `Quantum.Preparation`, `Quantum.Records`, `Quantum.Scale`, `Quantum.States`, `QuantumClassical`, `RegistrarCycle`, `Registration`, `Simultaneity`, `Spine`, `SteadyRegistrar`, `Synchrony`, `Triads`, `Turbulence`, `Whole.BlockMul`, `Whole.CutsVsWhole`, `Whole.Objections`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SeparatingTest`, `Whole.ZeitlinSide` | `conjunction-containing-cross-domain-leaf` |
| `Spine.spine_of_coherent` | `spine-conjunction` | `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `Hinge.H1`, `Hinge.H2Coherent`, `Hinge.ReynoldsLadder`, `Landauer.MemoryRegistrarModel` | `CodeOrigin.FeedbackLoop`, `Coherence.EncodingProcess`, `Coherence.FlowModel`, `Hinge.H2`, `K41RecordAdequacy`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)`, `TriadWitnessPresent`, `Turbulence.KolmogorovScaling` | `BlackHole`, `Chain`, `Clocks`, `CodeShadow`, `CodeTiming`, `Collapse`, `Correspondence`, `Cosmology`, `Geometry`, `Hinge`, `InfiniteWhole`, `Jacobson`, `KerrNewman`, `Landauer`, `Metatime`, `PageCurve`, `PhaseCascade`, `Primes`, `Quantum`, `Quantum.Dynamics`, `Quantum.Effects`, `Quantum.Entanglement`, `Quantum.Preparation`, `Quantum.Records`, `Quantum.Scale`, `Quantum.States`, `QuantumClassical`, `RegistrarCycle`, `Registration`, `Simultaneity`, `Spine`, `SteadyRegistrar`, `Synchrony`, `Triads`, `Turbulence`, `Whole.CutsVsWhole`, `Whole.Objections`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SeparatingTest` | `conjunction-containing-cross-domain-leaf` |
| `CrossDomainInterlock.horizon_vs_container_reynolds_one_ninth_gap` | `spine-conjunction` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)` | *(same as direct)* | `BlackHole`, `CrossDomainInterlock`, `Foundations`, `Hinge`, `Registration`, `SliceVsContainerDelta`, `Turbulence` | `conjunction-containing-cross-domain-leaf` |
| `CrossDomainInterlock.k41_root_fluid_horizon_interlock` | `spine-conjunction` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `ExternalOmegaNineFourths`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `MatrixMulExponentDef (ω)`, `MovingSurfaceArrow.StosszahlansatzBridge`, `RecordExceedsHorizonBits`, `Registration.Registrar (landauer)`, `RootNineFourths.ModeDictionary`, `RootNineFourths.PremiseP`, `Whole.K41RateBalance`, `Whole.RecordRestriction` | *(same as direct)* | `BlackHole`, `CrossDomainInterlock`, `Foundations`, `MovingSurfaceArrow`, `OmegaMoves`, `Registration`, `RootNineFourths`, `Whole.K41RecordSide`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `conjunction-containing-cross-domain-leaf` |
| `CrossDomainInterlock.universal_reversible_cut_interlock` | `spine-conjunction` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `CapacityOverflow`, `Coherence.EncodingProcess`, `Cosmology.ConservedFLRW`, `ExternalOmegaNineFourths`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `MatrixMulExponentDef (ω)`, `MovingSurfaceArrow.StosszahlansatzBridge`, `RecordExceedsHorizonBits`, `Registration.Registrar (landauer)`, `RootNineFourths.ModeDictionary`, `RootNineFourths.PremiseP`, `Whole.K41RateBalance`, `Whole.RecordRestriction` | `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `BlackHole`, `Coherence`, `CosmicWebAlphabet`, `CosmologicalDelta`, `Cosmology`, `CrossDomainInterlock`, `Foundations`, `Hinge`, `Landauer`, `MovingSurfaceArrow`, `OmegaMoves`, `Registration`, `RootNineFourths`, `SliceVsContainerDelta`, `Turbulence`, `Whole.K41RecordSide`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `conjunction-containing-cross-domain-leaf` |
| `Interlock.cut_clock_interlock` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `CapacityOverflow`, `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Interlock.FreshTickObservations`, `LedgerOrbit.WeakFieldLimit`, `MeasuredSpacetime.MeasurerField`, `PhysicalMatMulFloor.SimultaneousCutRun`, `RecordExceedsHorizonBits`, `RecordMaintenanceCost.BoundedMaintenanceHeat`, `RecordMaintenanceCost.CleanOverwriteHypothesis`, `RecordStabilityD3.LocalCLTReturns`, `Registration.Registrar (landauer)`, `TimeFromReversibleWhole.CutThermodynamicBridge`, `TimeFromReversibleWhole.FiniteCut`, `TimeFromReversibleWhole.ReversibleWhole`, `Whole.K41RateBalance`, `Whole.SelfUpdateRecorder` | `Landauer.ProbDist`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `BlackHole`, `Chain`, `FeedbackBound`, `Geometry`, `Interlock`, `Jacobson`, `Landauer`, `LedgerOrbit`, `MeasuredSpacetime`, `PhysicalMatMulFloor`, `RecordLocalityD3`, `RecordMaintenanceCost`, `RecordPrice`, `RecordRequiresErasure`, `RecordStabilityD3`, `RegistrarCycle`, `Registration`, `SteadyRegistrar`, `TimeFromReversibleWhole`, `Unruh`, `WriteResetCycle`, `Whole.K41RecordSide`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SelfUpdateRecorder` | `cross-domain-proof` |
| `Interlock.cut_clock_omega_nine_fourths_iff` | `turbulence` | `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Landauer.ThermalBath`, `LedgerOrbit.WeakFieldLimit`, `MatrixMulExponentDef (ω)`, `MeasuredSpacetime.MeasurerField`, `RecordMaintenanceCost.BoundedMaintenanceHeat`, `RecordMaintenanceCost.CleanOverwriteHypothesis`, `RecordStabilityD3.LocalCLTReturns`, `Registration.Registrar (landauer)`, `Whole.K41RateBalance` | *(same as direct)* | `Chain`, `Geometry`, `Interlock`, `Jacobson`, `Landauer`, `LedgerOrbit`, `MeasuredSpacetime`, `RecordLocalityD3`, `RecordMaintenanceCost`, `RecordStabilityD3`, `Registration`, `Unruh`, `Whole.K41RecordSide`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank` | `conjunction-containing-cross-domain-leaf` |
| `RecordMaintenanceCost.record_maintenance_bounded_iff_d3` | `thermodynamics` | `Landauer.ThermalBath`, `RecordMaintenanceCost.CleanOverwriteHypothesis`, `RecordStabilityD3.LocalCLTReturns` | *(same as direct)* | `Landauer`, `RecordMaintenanceCost`, `RecordStabilityD3` | `cross-domain-proof` |
| `LedgerOrbit.ledger_orbit_stable_iff` | `gravity-horizon` | `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `LedgerOrbit.WeakFieldLimit`, `MeasuredSpacetime.MeasurerField`, `Registration.Registrar (landauer)` | *(same as direct)* | `Chain`, `Geometry`, `Jacobson`, `Landauer`, `LedgerOrbit`, `MeasuredSpacetime`, `RecordLocalityD3`, `RecordStabilityD3`, `Registration`, `Unruh` | `cross-domain-defs-only` |
| `RecordRequiresErasure.clean_record_run_uniform_heat_floor` | `thermodynamics` | `Landauer.ThermalBath`, `RecordRequiresErasure.CleanRecordRun` | `Landauer.ProbDist`, `Landauer.ThermodynamicProcess (second_law)` | `FeedbackBound`, `Landauer`, `RecordRequiresErasure`, `WriteResetCycle` | `single-domain` |
| `RecordRequiresErasure.simultaneousCutRun_no_blank_heat_floor` | `thermodynamics` | `Landauer.ThermalBath`, `PhysicalMatMulFloor.SimultaneousCutRun` | `Landauer.ProbDist`, `Landauer.ThermodynamicProcess (second_law)` | `FeedbackBound`, `Landauer`, `PhysicalMatMulFloor`, `WriteResetCycle` | `single-domain` |
| `RecordRequiresErasure.registrar_no_initial_blanks_heat_floor` | `thermodynamics` | `Landauer.ThermalBath`, `RecordPrice.FiniteRegistrarRun`, `RecordPrice.UniformCellReset`, `RecordRequiresErasure.NoInitialBlanks` | `Landauer.ThermodynamicProcess (second_law)` | `Landauer`, `RecordPrice`, `RecordRequiresErasure`, `RegistrarCycle`, `SteadyRegistrar` | `single-domain` |
| `TimeFromReversibleWhole.arrow_at_the_cut` | `thermodynamics` | `Landauer.ThermalBath`, `TimeFromReversibleWhole.CutThermodynamicBridge`, `TimeFromReversibleWhole.FiniteCut`, `TimeFromReversibleWhole.ReversibleWhole`, `TimeFromReversibleWhole.RichHistory` | `Landauer.ThermodynamicProcess (second_law)` | `InfiniteWhole`, `Landauer`, `Metatime`, `RecordPrice`, `RegistrarCycle`, `SteadyRegistrar`, `TimeFromReversibleWhole` | `conjunction-containing-cross-domain-defs` |
| `PhysicalMatMulFloor.singleTick_simultaneous_matmul_heat_floor` | `thermodynamics` | `ExternalOmegaNineFourths`, `Landauer.ThermalBath`, `PhysicalMatMulFloor.JetCircuit`, `PhysicalMatMulFloor.SimultaneousCutRun` | `Landauer.ProbDist`, `Landauer.ThermodynamicProcess (second_law)` | `FeedbackBound`, `Landauer`, `PhysicalMatMulFloor`, `WriteResetCycle`, `Whole.ZeitlinHardness`, `Whole.ZeitlinSide` | `conjunction-containing-cross-domain-defs` |
| `Whole.self_update_recorder_k41_lower` | `turbulence` | `Turbulence.KolmogorovScaling`, `Whole.SelfUpdateRecorder` | *(same as direct)* | `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SelfUpdateRecorder` | `single-domain` |
| `AlignmentArrow.contraction_iff_coherent` | `neuro-oscillation` | `AlignmentArrow.AttractiveCoupling` | *(same as direct)* | `AlignmentArrow`, `OrderParameter` | `single-domain` |
| `AlignmentArrow.cutTime_alignment_heat_rate` | `neuro-oscillation` | `AlignmentArrow.CutTracksContraction`, `Landauer.ThermalBath`, `TimeFromReversibleWhole.CutThermodynamicBridge`, `TimeFromReversibleWhole.FiniteCut`, `TimeFromReversibleWhole.ReversibleWhole` | `Landauer.ThermodynamicProcess (second_law)` | `AlignmentArrow`, `Landauer`, `RecordPrice`, `RegistrarCycle`, `SteadyRegistrar`, `TimeFromReversibleWhole` | `conjunction-containing-cross-domain-leaf` |
| `K41FromLedger.cut_clock_interlock_from_ledger` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `CapacityOverflow`, `ClausiusBitEquilibrium`, `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Interlock.FreshTickObservations`, `K41FromLedger.CascadeCutoffLedger`, `LedgerOrbit.WeakFieldLimit`, `MeasuredSpacetime.MeasurerField`, `PhysicalMatMulFloor.SimultaneousCutRun`, `RecordExceedsHorizonBits`, `RecordMaintenanceCost.BoundedMaintenanceHeat`, `RecordMaintenanceCost.CleanOverwriteHypothesis`, `RecordStabilityD3.LocalCLTReturns`, `Registration.Registrar (landauer)`, `TimeFromReversibleWhole.CutThermodynamicBridge`, `TimeFromReversibleWhole.FiniteCut`, `TimeFromReversibleWhole.ReversibleWhole`, `Whole.SelfUpdateRecorder` | `Landauer.ProbDist`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `BlackHole`, `Chain`, `FeedbackBound`, `Geometry`, `Interlock`, `Jacobson`, `K41FromLedger`, `Landauer`, `LedgerOrbit`, `MeasuredSpacetime`, `PhysicalMatMulFloor`, `RecordLocalityD3`, `RecordMaintenanceCost`, `RecordPrice`, `RecordRequiresErasure`, `RecordStabilityD3`, `RegistrarCycle`, `Registration`, `SteadyRegistrar`, `TimeFromReversibleWhole`, `Unruh`, `WriteResetCycle`, `Whole.K41RecordSide`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SelfUpdateRecorder` | `cross-domain-proof` |
| `ErasureIntoGeometry.no_silent_discard` | `gravity-horizon` | `ClausiusBitEquilibrium`, `ErasureIntoGeometry.RenormalizationMap` | `ErasureIntoGeometry.HeatExportedToHorizon`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)`, `MeasuredSpacetime.Measurer`, `TimeFromReversibleWhole.CutThermodynamicBridge`, `TimeFromReversibleWhole.FiniteCut`, `TimeFromReversibleWhole.ReversibleWhole` | `ErasureIntoGeometry`, `Jacobson`, `Landauer`, `MeasuredSpacetime`, `RecordPrice`, `RegistrarCycle`, `SteadyRegistrar`, `TimeFromReversibleWhole`, `Unruh` | `conjunction-containing-cross-domain-leaf` |
| `ErasureIntoGeometry.turbulent_erasure_area_growth_interlock` | `gravity-horizon` | `BlackHole.PhysicalConstants (G,c,ħ,kB inputs)`, `CapacityOverflow`, `ClausiusBitEquilibrium`, `ErasureIntoGeometry.HeatExportedToHorizon`, `Geometry.Region + Pencils`, `HorizonTempMatch (Hawking/KN/Unruh/FLRW)`, `Interlock.FreshTickObservations`, `LedgerOrbit.WeakFieldLimit`, `MeasuredSpacetime.Measurer`, `MeasuredSpacetime.MeasurerField`, `PhysicalMatMulFloor.SimultaneousCutRun`, `RecordExceedsHorizonBits`, `RecordMaintenanceCost.BoundedMaintenanceHeat`, `RecordMaintenanceCost.CleanOverwriteHypothesis`, `RecordStabilityD3.LocalCLTReturns`, `Registration.Registrar (landauer)`, `TimeFromReversibleWhole.CutThermodynamicBridge`, `TimeFromReversibleWhole.FiniteCut`, `TimeFromReversibleWhole.ReversibleWhole`, `Whole.K41RateBalance`, `Whole.SelfUpdateRecorder` | `Landauer.ProbDist`, `Landauer.ThermalBath`, `Landauer.ThermodynamicProcess (second_law)` | `BlackHole`, `Chain`, `ErasureIntoGeometry`, `FeedbackBound`, `Geometry`, `Interlock`, `Jacobson`, `Landauer`, `LedgerOrbit`, `MeasuredSpacetime`, `PhysicalMatMulFloor`, `RecordLocalityD3`, `RecordMaintenanceCost`, `RecordPrice`, `RecordRequiresErasure`, `RecordStabilityD3`, `RegistrarCycle`, `Registration`, `SteadyRegistrar`, `TimeFromReversibleWhole`, `Unruh`, `WriteResetCycle`, `Whole.K41RecordSide`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank`, `Whole.SelfUpdateRecorder` | `cross-domain-proof` |
| `StosszahlFromErasure.kac_perTick_coarseEntropy_eq_discarded_mutualInfo` | `kinetic-theory` | *(none — pure math / side conds only)* | *(same as direct)* | `FeedbackBound`, `Landauer`, `MovingSurfaceArrow`, `StosszahlFromErasure` | `cross-domain-proof` |
| `StosszahlFromErasure.stosszahlansatz_k41_heat_floor_discharged` | `kinetic-theory` | `Landauer.ProbDist`, `Landauer.ThermalBath`, `MatrixMulExponentDef (ω)`, `Registration.Registrar (landauer)`, `RootNineFourths.PremiseP`, `StosszahlFromErasure.CorrelationCreatingStep`, `StosszahlFromErasure.CorrelationRateCoversChannels`, `StosszahlFromErasure.PerTickLandauerHeat`, `Whole.K41RateBalance`, `Whole.RecordRestriction` | *(same as direct)* | `FeedbackBound`, `Foundations`, `Landauer`, `MovingSurfaceArrow`, `Registration`, `StosszahlFromErasure`, `Whole.K41RecordSide`, `Whole.RecordFourier`, `Whole.RecordGrid`, `Whole.RecordMatch`, `Whole.RecordRank` | `conjunction-containing-cross-domain-leaf` |
| `NestedPulse.pulse_dimensional_squeeze` | `neuro-oscillation` | `AlignmentArrow.AttractiveCoupling`, `NestedPulse.CrossBandCoupling`, `NestedPulse.JointPulse` | *(same as direct)* | `AlignmentArrow`, `NestedPulse`, `OrderParameter` | `single-domain` |
| `NestedPulse.pulse_cutTime_advance_and_heat` | `neuro-oscillation` | `CapacityOverflow`, `Landauer.ThermalBath`, `NestedPulse.PulseHistoryBranching`, `TimeFromReversibleWhole.CutThermodynamicBridge`, `TimeFromReversibleWhole.FiniteCut`, `TimeFromReversibleWhole.ReversibleWhole` | `Landauer.ThermodynamicProcess (second_law)` | `Landauer`, `RecordPrice`, `RegistrarCycle`, `SteadyRegistrar`, `TimeFromReversibleWhole` | `single-domain` |
| `MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt` | `quantum-measurement` | `MeasurementAsErasure.DensityMatrix` | *(same as direct)* | `MeasurementAsErasure` | `single-domain` |
| `MeasurementAsErasure.blockRecord_average_heat_ge` | `quantum-measurement` | `Landauer.ProbDist`, `Landauer.ThermalBath`, `MeasurementAsErasure.DensityMatrix` | *(same as direct)* | `FeedbackBound`, `Landauer`, `MeasurementAsErasure`, `RecordRequiresErasure`, `WriteResetCycle` | `cross-domain-proof` |
| `MeasurementAsErasure.measurementCut_step_one_clock` | `quantum-measurement` | `MeasurementAsErasure.SurjectiveMicroObs`, `TimeFromReversibleWhole.ReversibleWhole` | *(same as direct)* | `MeasurementAsErasure`, `TimeFromReversibleWhole` | `cross-domain-defs-only` |

## 7. Notes & Reproducibility

- **`SPINE_TIERS.md` filename discrepancies resolved mechanically:** `Unification/ZeitlinHardness.lean` lives at `Whole/ZeitlinHardness.lean`; `FixedStepIntegrators.lean` lives at `Unification/MidpointUnroll.lean`.
- **Pure-math utility helpers excluded from cross-domain theorem counts:** domain-neutral calculus and matrix-adjugate helper lemmas defined inside domain files (`Correspondence.const_of_hasDerivAt_zero`, `Correspondence.matrix_const_of_hasDerivWithinAt_zero`, `Correspondence.hasDerivAt_conjTranspose`, `Correspondence.hasDerivAt_trace`, `Correspondence.lax_one/lax_sandwich_const/lax_transport`, `CodeShadow.adjugate_smul_eq`, `CodeShadow.hasTriangleContent_smul_iff`, `CodeShadow.triangleObstruction_smul`) are treated as `pure maths` utilities rather than substantive cross-domain physics citations, and `Unification.FeedbackBound` (Shannon mutual information on `Landauer.ProbDist`) is tagged `thermodynamics`.
- **Shared data-type containers excluded from cross-domain theorem counts:** `BlackHole.PhysicalConstants` (`G, c, ħ, kB`), `Registration.Record` (`Finset Cell`), and `Landauer.ThermalBath`.
- **Regenerate:**
  ```bash
  export PATH=$HOME/.elan/bin:$PATH
  python3 lean/mathlib/scripts/premise_map.py
  ```
