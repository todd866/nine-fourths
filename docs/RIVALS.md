# Rival ontologies in Lean

Nine-Fourths puts a dimension-free, infinite-border-rank branching structure causally upstream of spacetime, with measurement as finite-cut erasure carrying a Landauer heat floor (`Unification/Rivals/Interface.lean`). Most foundational proposals in physics either add compact dimensions downstream of spacetime (Kaluza–Klein, string compactification) or begin from a different upstream substrate (abstract Hilbert space, configuration space, enfolded holomovement, holographic entanglement, discrete causal posets, counterfactual tasks, multiway hypergraphs, universal mathematical structures, or positive geometries).

This document summarises what is actually formalised and proved in `lean/mathlib/Unification/Rivals/`, using explicit status tags per claim:

> **Standalone six-regime classification:** For the compact Mathlib-only classification theorem contrasting five obstructed dimensional regimes against the surviving variable-dimensional hybrid, see [`S7_DimensionalClassification.lean`](https://github.com/todd866/dimensional-unification/blob/main/DimensionalUnification/S7_DimensionalClassification.lean) in **[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification)**.
- **PROVED**: Lean theorem statement matches the claim verbatim.
- **PROVED-WEAKER**: Lean proves a restricted, finite-dimensional, or toy-model version (exact gap stated).
- **CONDITIONAL**: Lean proves the implication from explicit named structure fields / premises (listed).
- **DEFINITION** / **ILLUSTRATION**: structure definition, functorial embedding, or hardcoded parameter example (not a derived theorem).
- **NAMED PREMISE** / **THESIS**: external physical/mathematical input or philosophical interpretation (not proved in Lean).

---

## 1. The common interface (`Unification/Rivals/Interface.lean`)

- **DEFINITION (`OntologyProfile`, `Verdict`):** Five-axis descriptive metadata catalogue (`arena`, `dynamics`, `spacetimeOrigin`, `recordMechanism`, `pins`). These descriptive tags are **never** used as premises for scoreboard meta-theorems.
- **DEFINITION** In `CertifiedVerdict` and `RivalScoreRow`, each populated comparison carries a kernel-checked `proof : claim`. The verdict, summary, relevance to a rival and choice of which axes to score are editorial judgements.
- **PROVED (`nineFourths_core_capabilities`):** Packages eight audited theorems from `InfiniteWhole`, `Whole.CutsVsWhole`, `Simultaneity`, `Landauer`, `TripodRecord`, and `Jacobson`:
  1. The trace form `trace(A * B * C)` on finitely supported real `ℕ × ℕ` matrices has infinite separated border rank.
  2. For `n ≥ 2`, real `n × n` matrix multiplication cannot factor through coordinatewise multiplication in `ℝ^(n²)` via real-linear input and output maps.
  3. `IsEmpty Simultaneity.GlobalCentralClock` in 1+1 Minkowski spacetime.
  4. `bath.kT * Real.log 2 ≤ P.heat` for uniform-bit erasure under Clausius's second law.
  5. Unit branching tripod `costRatio = 9/4`.
  6. Every `ClassicalCutPrice` has `costRatio = 2`.
  7. For `d ≥ 2`, `OmegaBridge.kCycleRatio d = 9/4 ↔ d = 3`.
  8. For `d ≥ 3` and any `SpacetimeHorizonField`, local null-horizon Clausius balance is equivalent to Einstein's field equation with `G_N = 1 / (4 ħ η)`.

---

## 2. Each rival in its own terms and what is formalised

### 1. Hilbert-Space Fundamentalism (`Unification/Rivals/HilbertFundamentalism.lean`)
*Carroll & Singh (2019; 2018 FQXi essay); Cao, Carroll & Michalakis (2017); Cotler, Penington & Ranard (2019).*
The formal model supplies a Hermitian matrix, a density state and an independent unitary family with `U 0 = 1`. It takes a bipartite basis change as input. Selecting that basis from the spectrum and interpreting correlations as spatial distances are additional physical ideas.

- **DEFINITION:** `MadDogSystem`, `UnitaryEvolution`, `SpectralLocalityHypothesis`, `CCMMetricModel`.
- **PROVED-WEAKER (`ccmDistance_nonneg`, `ccmDistance_symm`, `ccmDistance_self_eq_zero`, `ccmDistance_antiMono`, `ccmDistance_tendsto_atTop`):** Proves nonnegativity, symmetry, zero self-distance, anti-monotonicity, and divergence as $I \to 0^+$ for the abstract logarithmic ansatz $d(x,y) = -L\log(\mathrm{MI}(x,y)/I_0)$ on any positive symmetric function $\mathrm{MI} \le I_0$ with $\mathrm{MI}(x,x) = I_0$. *(Gap: `CCMMetricModel.MI` is an abstract correlation field, not derived from the von Neumann mutual information of a `MadDogSystem` state; triangle inequality / manifold convergence are not proved.)*
- **PROVED (`bridge_unitary_sector_matches_nine_fourths`):** Closed unitary evolution on `MadDogSystem` preserves purity and von Neumann entropy identically, while applying `pinchDensity blk` strictly increases von Neumann entropy iff off-block entries are nonzero.
- **PROVED** For any unit vector $\psi \in \mathbb{C}^{ab}$ with $a,b \ge 2$, one choice of basis gives a product state and another gives reduced entropy $\log(\min(a,b))$ (`entanglement_depends_on_bipartite_basis`).
- **PROVED (`unitary_evolution_no_intrinsic_arrow`):** For every `MadDogSystem` and `UnitaryEvolution`, global entropy change $S(\rho(t_2)) - S(\rho(t_1)) = 0$ identically.
- **PROVED** There is a system of dimension $2^d$ for every natural number $d$ (`madDogSystem_nonempty_two_pow`).

### 2. Wave-Function Realism (`Unification/Rivals/WaveFunctionRealism.lean`)
*Albert (1996); Ney (2021).*
The field is an arbitrary complex function on configuration space. The pair potential takes a grouping into triples as given. A separate density matrix and pointwise unitary family on a finite type represent dynamics abstractly, with no prescribed link to the field.

- **DEFINITION:** `ConfigSpace`, `WaveFunctionField`, `HamiltonianGrouping`, `DiscreteWaveEvolution`.
- **PROVED (`wfr_local_amplitude_nonneg`):** Pointwise squared-modulus density $\|\psi(q)\|^2 \ge 0$ at every $q \in \mathbb{R}^{3N}$. *(Note: this proves nonnegativity of $\|\psi(q)\|^2$ only, not metaphysical local separability.)*
- **PROVED (`wfr_finrank_eq_mul`, `wfr_finrank_three_and_strict_gt`):** $\dim_{\mathbb{R}}(\text{ConfigSpace } N\, d) = N \cdot d$, and for $d = 3, N \ge 2$, $\dim_{\mathbb{R}} = 3N > 3$.
- **CONDITIONAL (`hamiltonian_grouping_translation_invariant`):** Assuming a 3D translation-invariant pairwise potential (`HamiltonianGrouping.trans_inv`), `totalPotential` is invariant under simultaneous 3D translations (`translate3D`).
- **PROVED** For $N \ge 2$ and $n \ge 2$, `configSpace_finrank_gt_three_and_no_factorised_cut` pairs the real finrank bound $3 < \dim_{\mathbb{R}}(\text{ConfigSpace } N\, 3)$ with the real-linear factorisation obstruction in `Whole.cuts_do_not_fix_whole`. The ontological reading of this comparison is an interpretation.
- **PROVED (`bare_config_space_regrouping_ambiguity`, `two_particles_3D_equiv_three_particles_2D`):** Whenever $N_1 d_1 = N_2 d_2$, `ConfigSpace N₁ d₁` and `ConfigSpace N₂ d₂` are linearly isomorphic over $\mathbb{R}$ (in particular 2 particles in 3D $\simeq$ 3 particles in 2D).
- **PROVED (`wfr_finite_dim_vs_infinite_whole`):** `ConfigSpace N 3` has finite real dimension $3N$, while `InfiniteWhole.infMatMulLaw` has separated border rank $\top$.
- **PROVED (`linear_unitary_wf_no_entropy_arrow`):** `DiscreteWaveEvolution` preserves von Neumann entropy identically for all $t : \mathbb{R}$.

### 3. Bohm's Implicate Order (`Unification/Rivals/BohmImplicateOrder.lean`)
*Bohm (1980); Bohm (1952).*
Everyday localized objects form an *explicate order* projected from a deeper, reversibly enfolded *implicate order* (holomovement); in Bohm's 1952 pilot-wave dynamics, configurations follow a trajectory indexed by a global time parameter.

- **DEFINITION:** `ImplicateOrder`, `ImplicateOrder.unfold`, `PilotWaveGuidance`, `ImplicateOrder.toReversibleWhole`, `ImplicateOrder.toFiniteCut`. *(Note: `toReversibleWhole` and `toFiniteCut` are functorial definitions, not theorems.)*
- **PROVED-WEAKER (`inkDrop_enfold_unfold_exact`):** Iterating `O.enfold` $n$ times followed by `O.unfold` $n$ times recovers $w$ and `O.explicate w` identically. *(Algebraic iterate-invertibility consequence of `enfold : Ω ≃ Ω`, not a continuum fluid-dynamics derivation.)*
- **PROVED (`explicate_projection_merges_enfolded_states`):** Whenever $|E| < |\Omega|$ (finite), distinct holomovement states map to the same explicate appearance.
- **CONDITIONAL (`bridge_implicate_with_cut_recovers_forced_erasure`):** Given an `ImplicateOrder Ω E`, finite memory update `u : M → E → M`, and `RichHistory O.toReversibleWhole (O.toFiniteCut u)` (unboundedly many realized explicate histories), `TimeFromReversibleWhole.forced_erasure` forces eventual non-injectivity of `foldHistory` and non-injectivity of `Function.uncurry u`.
- **PROVED (`pure_enfoldment_zero_entropy_change`):** On finite $\Omega$, `O.enfold` preserves Shannon entropy identically ($\Delta S = 0$).
- **PROVED (`implicate_admits_arbitrary_explicate_dim`):** `ImplicateOrder (Fin d → ℝ) (Fin d → ℝ)` is inhabited for every $d : \mathbb{N}$.
- **PROVED (`pilot_wave_no_boost_invariant_foliation`):** An injective `PilotWaveGuidance.trajectory : ℝ → Q` cannot be pulled back along a strictly time-ordering foliation $\tau : \text{Event} \to \mathbb{R}$ to a 1+1 Lorentz-boost-invariant spacetime configuration assignment.

### 4. Spacetime from Entanglement (`Unification/Rivals/EntanglementSpacetime.lean`)
*Ryu & Takayanagi (2006); Van Raamsdonk (2010); Maldacena & Susskind (2013).*
In holographic duality, minimal bulk surface area is proportional to boundary entanglement entropy ($S_{\mathrm{vN}}(\rho_A) = \mathrm{Area}/(4 G_N \hbar)$).

- **DEFINITION:** `HolographicBipartiteModel` (bundles finite-dimensional bipartite pure state $M$, $G_N > 0$, $\hbar > 0$, scalar `bulkArea`, and the premise `rt_law`).
- **CONDITIONAL / PROVED-WEAKER (`rt_area_eq`, `rt_area_nonneg`, `vanRaamsdonk_pinch_off`, `er_epr_bridge_pos_iff_entangled`):** Conditional on the `rt_law` field (`S_vN(ρ_A) = bulkArea / (4 G_N ħ)`), proves `bulkArea ≥ 0`, `bulkArea = 0 ↔ IsProductState H.M`, and `0 < bulkArea ↔ 2 ≤ sharedDim H.M`. *(Gap: these are algebraic consequences of `rt_law` on a scalar `bulkArea`; no bulk spacetime manifold, minimal surface variational problem, or Einstein–Rosen wormhole metric is formalised.)*
- **PROVED (`bridge_rt_matches_jacobson_eta`):** Setting $\eta = 1/(4\hbar G_N)$ in `Jacobson.newtonG` and `Jacobson.couplingConstant` yields $G_N$ and $8\pi G_N$.
- **PROVED (`registration_pinch_destroys_entanglement`):** Applying `pinch Prod.fst` to `pureDensity H.M H.hPure` yields a separable density matrix.
- **PROVED (`holographic_model_admits_arbitrary_boundary_dim`):** `HolographicBipartiteModel (Fin a) (Fin b)` is inhabited for every $a, b \ge 1$ (witnessed by a product state with `bulkArea = 0`).

### 5. Causal Set Theory (`Unification/Rivals/CausalSetTheory.lean`)
*Bombelli, Lee, Meyer & Sorkin (1987); background references: Malament (1977), Kleitman & Rothschild (1975).*
Fundamental spacetime is modelled as a locally finite partially ordered set `(C, ≤)` with discrete Alexandrov interval counts and volume $V(x,y) = |[x,y]|/\rho$. *(Neither Malament's 1977 continuum conformal-structure theorem nor Kleitman & Rothschild's 1975 asymptotic enumeration theorem is formalised here.)*

- **DEFINITION:** `CausalSet`, `CausalSet.interval`, `CausalSet.alexandrovCount`, `CausalSet.discreteVolume`, `threeLayerOrder`, `CausalSet.appendMaximal`.
- **PROVED (`causet_acyclic`, `alexandrovCount_mono`, `discreteVolume_mono`, `alexandrovCount_eq_zero_of_not_le`, `orderIso_preserves_alexandrovCount`, `orderIso_preserves_discreteVolume`):** Asymmetry of `<`, monotonicity of Alexandrov counts and `discreteVolume` (for $\rho > 0$), zero count outside causal cones, and exact preservation under order automorphisms.
- **PROVED (`bridge_antichain_parallels_no_central_clock`):** Incomparable elements have zero mutual Alexandrov counts (paired with `Simultaneity.no_central_clock`).
- **PROVED (`causet_admits_all_dimensions`):** The coordinatewise integer lattice `Fin d → ℤ` carries a locally finite `CausalSet` for every $d : \mathbb{N}$.
- **PROVED (`three_layer_height3_causet_witness`):** For every $n : \mathbb{N}$, exhibits a $3n$-element height-3 `CausalSet` witness containing no 4-element strictly ascending chain. *(Witness family only — NOT Kleitman–Rothschild's asymptotic dominance theorem.)*
- **PROVED (`causet_append_maximal_embeds`):** Appending a new maximal element `none : Option C` above a finite downward-closed past `past ⊆ C` produces a locally finite `CausalSet (Option C)` preserving past order and every Alexandrov count between existing elements.

### 6. Constructor Theory (`Unification/Rivals/ConstructorTheory.lean`)
*Deutsch (2013); Deutsch & Marletto (2015).*
Physical laws are expressed as a counterfactual partition of transformation tasks into `Possible` and `Impossible`, closed under identity, sequential composition, and sub-task restriction.

- **DEFINITION:** `Task`, `idTask`, `seqTask`, `ConstructorSystem`, `CopyTask`, `SuperinformationMedium`, `zeroHeatConstructorSystem`, `bitErasureTask`. *(Note: sequential composition closure `seq_possible` is a structure field of `ConstructorSystem`, not a derived theorem.)*
- **CONDITIONAL (`superinfo_forbids_universal_cloner`, `superinfo_variables_incomparable`):** Given a `SuperinformationMedium` (including `clone_X`, `clone_Y`, `no_joint_clone`, and `ConstructorSystem.sub_possible`), universal cloning on `Set.univ` is `Impossible` and $X, Y$ are incomparable ($\neg(X \subseteq Y) \land \neg(Y \subseteq X)$).
- **PROVED (`bridge_zero_heat_erasure_impossible`):** `zeroHeatConstructorSystem bath` constructs a genuine `ConstructorSystem (ProbDist Bool)` from nonpositive-heat `Landauer.ThermodynamicProcess`es obeying Clausius's second law, and proves `bitErasureTask b₀` is `Impossible` inside it.
- **PROVED (`constructor_laws_admit_arbitrary_dim_and_trivial_models`):** Both maximal ("all tasks possible") and minimal ("only sub-tasks of identity possible") `ConstructorSystem`s exist on `Fin d → ℝ` for every $d : \mathbb{N}$.

### 7a. Wolfram's Hypergraph / Multiway Model (`Unification/Rivals/WolframAndTegmark.lean`)
*Wolfram (2020).*
The step relation is arbitrary. Local hypergraph updates and relativistic foliation independence are interpretations of rewriting and confluence.

- **DEFINITION:** `Hypergraph`, `RewriteSystem`, `RewriteSystem.MultiStep`, `RewriteSystem.HasDiamond`, `RewriteSystem.IsCausallyInvariant`, `gridGrowthSystem`.
- **PROVED** Suppose that any two immediate successors of the same state can be joined in one step from each, even when they coincide. Then any two finite paths from the same start can be joined (`diamond_strip_one_step`, `causal_invariance_of_diamond`).
- **PROVED (`hypergraph_countable`):** For any countable atom type $V$ (in particular $\mathbb{N}$), `Hypergraph V := List (List V)` is countable.
- **PROVED (`nonconfluent_hypergraph_rule_exists`, `nonconfluent_rule_exists`):** Concrete `RewriteSystem (Hypergraph ℕ)` (starting at `[[0, 1]]` and branching to distinct terminal hypergraphs `[[0, 2]]` and `[[0, 3]]`) and 3-state `Fin 3` rewrite rule failing `IsCausallyInvariant`.
- **PROVED (`wolfram_causal_invariance_admits_all_dimensions`):** For every $d : \mathbb{N}$, `gridGrowthSystem d` on `Fin d → ℕ` satisfies `IsCausallyInvariant`.

### 7b. Tegmark's Mathematical Universe Hypothesis (`Unification/Rivals/WolframAndTegmark.lean`)
*Tegmark (2008).*
The model supplies a carrier and a relation. Equal physical existence of such structures is a philosophical interpretation.

- **DEFINITION:** `MathStructure`, `StructIso`, `reversibleWholeToMathStructure`.
- **PROVED (`muh_iso_preserves_basic_properties`, `muh_iso_preserves_reflexivity`):** `StructIso` preserves and reflects reflexivity, symmetry, and transitivity of `Rel`. *(Explicitly these three relational properties, not a general model-theoretic theorem over arbitrary first-order formulas.)*
- **PROVED (`bridge_reversibleWhole_is_mathStructure`):** Under `reversibleWholeToMathStructure W`, the induced relation is both functional ($\forall x, \exists! y, \mathrm{Rel}\, x\, y$) and co-functional ($\forall y, \exists! x, \mathrm{Rel}\, x\, y$).
- **PROVED (`muh_non_selectivity`):** `MathStructure` simultaneously admits a globally reflexive structure, a nonempty globally irreflexive structure, and a structure with carrier `Fin d → ℝ` for every $d : \mathbb{N}$.

### 8. Amplituhedron / Positive Geometry (`Unification/Rivals/Amplituhedron.lean`)
*Arkani-Hamed & Trnka (2014); Arkani-Hamed, Bai & Lam (2017).*
*Scope:* This module formalises the **1D positive-interval base case** (`[a, b] ⊂ ℝ`) and the **$m$-dimensional open unit cube** `(0, 1)^m` as an abstract `PositiveGeometryModel m`. Grassmannian $G_+(k, n)$ amplituhedra and planar $\mathcal{N}=4$ super-Yang–Mills scattering amplitudes are **not** formalised here.

- **DEFINITION:** `PositiveInterval`, `intervalCanonicalForm`, `PositiveGeometryModel`.
- **PROVED-WEAKER (`intervalCanonicalForm_pos_on_interior`, `intervalCanonicalForm_partial_fractions`, `intervalCanonicalForm_triangulation_invariant`, `intervalCanonicalForm_left_residue`, `intervalCanonicalForm_right_residue`):** Proves strict interior positivity on $(a, b)$, partial fractions $\Omega([a,b])(x) = \frac{1}{x-a} + \frac{1}{b-x}$, additive triangulation cancellation $\Omega([a,b]) + \Omega([b,c]) = \Omega([a,c])$ for all $x \notin \{a, b, c\}$, and genuine punctured-limit boundary residues $\lim_{x \to a,\, x \ne a}(x-a)\Omega([a,b])(x) = +1$ and $\lim_{x \to b,\, x \ne b}(x-b)\Omega([a,b])(x) = -1$ ($a \ne b$). *(Gap: 1D interval canonical form only, not higher-dimensional planar QFT amplitudes.)*
- **PROVED (`positive_geometry_admits_all_kinematic_dims`):** For every $m : \mathbb{N}$, the open unit $m$-cube $(0, 1)^m$ with product canonical form $\prod_i \Omega([0,1])(Z_i)$ inhabits `PositiveGeometryModel m`.

### 9. Standard Downstream Unifications: Kaluza–Klein & String Compactification (`Unification/Rivals/DownstreamUnifications.lean`)
*Kaluza (1921); Klein (1926); Candelas, Horowitz, Strominger & Witten (1985).*
*Scope:* This module formalises the algebraic KK mass-tower inequality $m_n = n / R_c$ and a finite-dimensional parameter record `CompactifiedSpacetime`. No compact Riemannian circle $S^1$, gauge bundle, or Calabi–Yau 3-fold geometry is formalised.

- **DEFINITION / ILLUSTRATION:** `CompactifiedSpacetime`, `totalDim`, `kkMass`, `kkCharge`, `chiralGenerations`, `kaluzaKlein5D` ($4 + 1 = 5$), `superstringCY10D` ($4 + 6 = 10$, hardcoded `eulerChar := -6`). *(Parameter records and formulas only — not a Lean derivation of gauge charge quantization or three chiral fermion generations.)*
- **PROVED (`kk_mass_gap_and_decoupling`):** Under `kkMass n = n / radius` (`radius > 0`), $m_0 = 0$, $1/R_c \le m_n$ for all $n \ge 1$, and $E < 1/R_c \implies E < m_n$.
- **CONDITIONAL (`bridge_4d_gravity_meets_jacobson`):** For any `CompactifiedSpacetime C` with `3 ≤ C.macroDim` and any `Jacobson.SpacetimeHorizonField M C.macroDim`, `Jacobson.clausius_iff_einstein_standard` holds.
- **PROVED (`downstream_finite_dim_vs_infinite_whole`):** Every `CompactifiedSpacetime` has finite `C.totalDim < InfiniteWhole.borderRank InfiniteWhole.infMatMulLaw` in $\mathbb{N}_\infty$.
- **ILLUSTRATION / PROVED-WEAKER (`compactification_landscape_multiplicity`):** Choosing `eulerChar := -(2 * g)` inhabits `CompactifiedSpacetime` with `macroDim = 4`, `compactDim = 6`, `totalDim = 10`, and `chiralGenerations = g` for every $g : \mathbb{N}$. *(Arithmetic multiplicity of an integer field, not a construction of Calabi–Yau 3-folds.)*

---

## 3. Scoreboard (`Unification.Rivals.Compare`)

The table summarises `allRivalsScoreboard`. A dash (`none`) means the editors left the axis unscored. Lean checks the proposition in each populated entry and leaves the interpretation to the reader.

| Rival (`Compare` Row) | Arena | Dynamics | Spacetime & Time | Records & Measurement | Predictions & Pins | Strength / Bridge |
| --- | --- | --- | --- | --- | --- | --- |
| **1. Hilbert Fundamentalism** (`hilbertFundamentalismRow`) | **weaker** (`entanglement_depends_on_bipartite_basis`) | **bridge** (`bridge_unitary_sector_matches_nine_fourths`) | **stronger** (`ccmDistance_nonneg`, `ccmDistance_symm`, `ccmDistance_self_eq_zero`, PROVED-WEAKER) | **weaker** (`unitary_evolution_no_intrinsic_arrow`) | **weaker** (`madDogSystem_nonempty_two_pow`) | **stronger** (`ccmDistance_tendsto_atTop`, PROVED-WEAKER) |
| **2. Wave-Function Realism** (`waveFunctionRealismRow`) | **differ** (`wfr_finite_dim_vs_infinite_whole`) | **weaker** (`linear_unitary_wf_no_entropy_arrow`) | **weaker** (`two_particles_3D_equiv_three_particles_2D`) | — (`none`) | **weaker** (`bare_config_space_regrouping_ambiguity`) | **bridge** (`hamiltonian_grouping_translation_invariant`, CONDITIONAL) |
| **3. Bohm Implicate Order** (`bohmImplicateOrderRow`) | **bridge** (`explicate_projection_merges_enfolded_states`) | **bridge** (`inkDrop_enfold_unfold_exact`, PROVED-WEAKER) | **weaker** (`pilot_wave_no_boost_invariant_foliation`) | **weaker** (`pure_enfoldment_zero_entropy_change`) | **weaker** (`implicate_admits_arbitrary_explicate_dim`) | **bridge** (`bridge_implicate_with_cut_recovers_forced_erasure`, CONDITIONAL) |
| **4. Spacetime from Entanglement** (`entanglementSpacetimeRow`) | **differ** (`holographic_model_admits_arbitrary_boundary_dim`) | **bridge** (`bridge_rt_matches_jacobson_eta`) | **stronger** (`vanRaamsdonk_pinch_off`, `er_epr_bridge_pos_iff_entangled`, CONDITIONAL on `rt_law`) | **differ** (`registration_pinch_destroys_entanglement`) | — (`none`) | **stronger** (`er_epr_bridge_pos_iff_entangled`, CONDITIONAL on `rt_law`) |
| **5. Causal Set Theory** (`causalSetTheoryRow`) | **differ** (`causet_admits_all_dimensions`) | **differ** (`causet_append_maximal_embeds`) | **stronger** (`orderIso_preserves_alexandrovCount`, `orderIso_preserves_discreteVolume`) | — (`none`) | **weaker** (`three_layer_height3_causet_witness`, witness only) | **bridge** (`bridge_antichain_parallels_no_central_clock`) |
| **6. Constructor Theory** (`constructorTheoryRow`) | **weaker** (`constructor_laws_admit_arbitrary_dim_and_trivial_models`) | **stronger** (`superinfo_forbids_universal_cloner`, CONDITIONAL) | — (`none`) | **bridge** (`bridge_zero_heat_erasure_impossible`) | — (`none`) | **stronger** (`superinfo_forbids_universal_cloner`, `superinfo_variables_incomparable`, CONDITIONAL) |
| **7a. Wolfram Hypergraph** (`wolframHypergraphRow`) | **differ** (`hypergraph_countable`) | **weaker** (`nonconfluent_hypergraph_rule_exists`) | **stronger** (`causal_invariance_of_diamond`) | — (`none`) | **weaker** (`wolfram_causal_invariance_admits_all_dimensions`) | **stronger** (`causal_invariance_of_diamond`) |
| **7b. Tegmark MUH** (`tegmarkMUHRow`) | **bridge** (`bridge_reversibleWhole_is_mathStructure`) | **differ** (`muh_iso_preserves_basic_properties`) | **weaker** (`muh_non_selectivity`) | — (`none`) | **weaker** (`muh_non_selectivity`) | **bridge** (`bridge_reversibleWhole_is_mathStructure`) |
| **8. Amplituhedron / 1D Pos. Geom.** (`amplituhedronRow`) | **differ** (`positive_geometry_admits_all_kinematic_dims`) | **stronger** (`intervalCanonicalForm_triangulation_invariant`, PROVED-WEAKER) | — (`none`) | — (`none`) | **stronger** (`intervalCanonicalForm_pos_on_interior`, PROVED-WEAKER) | **stronger** (`intervalCanonicalForm_left_residue`, `intervalCanonicalForm_right_residue`, PROVED-WEAKER) |
| **9. Downstream Unifications** (`downstreamUnificationsRow`) | **differ** (`downstream_finite_dim_vs_infinite_whole`) | **differ** (`kk_mass_gap_and_decoupling`) | **bridge** (`bridge_4d_gravity_meets_jacobson`, CONDITIONAL) | — (`none`) | **weaker** (`compactification_landscape_multiplicity`, ILLUSTRATION) | **bridge** (`kk_mass_gap_and_decoupling`) |

### Structural cross-rival comparison theorems (`Unification.Rivals.Compare`)
Rather than checking hand-set `Bool` flags on metadata records, `Compare.lean` proves four structural cross-rival theorems directly over the rival types:
- **PROVED (`all_rivals_admit_every_dimension_d`):** For every $d : \mathbb{N}$, all ten formalised rival structures admit instances at parameter $d$, contrasted with Nine-Fourths' `∀ d ≥ 2, OmegaBridge.kCycleRatio d = 9/4 ↔ d = 3`.
- **PROVED (`reversible_rivals_conserve_entropy`):** Closed unitary/reversible dynamics across `HilbertFundamentalism`, `WaveFunctionRealism`, and `BohmImplicateOrder` identically preserve entropy ($\Delta S = 0$).
- **PROVED (`wolfram_countable_vs_configSpace_uncountable_and_inf_border_rank`):** Wolfram's `Hypergraph ℕ` is countable and admits a nonconfluent rewrite rule, whereas Wave-Function Realism's `ConfigSpace 1 1` is uncountable and `InfiniteWhole.infMatMulLaw` has separated border rank $\top$.
- **PROVED (`finite_dim_rivals_strictly_below_infMatMulLaw`):** For every `CompactifiedSpacetime C` and every $N : \mathbb{N}$, both `C.totalDim` and `Module.finrank ℝ (ConfigSpace N 3)` are strictly less than `InfiniteWhole.borderRank InfiniteWhole.infMatMulLaw` in $\mathbb{N}_\infty$.

---

## 4. What is assumed vs. CONJECTURE / THESIS

- **NAMED PREMISES (explicit structure fields, never global Lean postulates):**
  - *In Nine-Fourths:* Clausius's second law (`Landauer.ThermodynamicProcess.second_law`), 1+1 Lorentz boost postulates (`Simultaneity`), local Rindler horizon fields (`Jacobson.SpacetimeHorizonField`), and finite complex observable algebras (`MeasurementAsErasure`).
  - *In the rivals:* `SpectralLocalityHypothesis`, abstract `CCMMetricModel.MI`, `HamiltonianGrouping.trans_inv`, `HolographicBipartiteModel.rt_law`, `CausalSet.locallyFinite`, `ConstructorSystem` and `SuperinformationMedium`, `RewriteSystem.HasDiamond`, `PositiveGeometryModel`, and `CompactifiedSpacetime`.
- **THESIS / CONJECTURE (physical identifications NOT proved in Lean):**
  - *Nine-Fourths:* Identifying our 3D universe as the finite record of an upstream trilinear whole (`TripodRecord`), Hypothesis H1 (real continuum 3D turbulent flows), and Hypothesis H2 (intelligence as a sustained coherent whole).
  - *Rivals:* That CCM mutual-information graphs converge to smooth 3+1 manifolds; that wave-function realism explains perceptual 3D space; that Bohm's implicate order recovers relativistic QFT; that AdS/CFT holographic entanglement extends to de Sitter spacetimes; that quantum causal-set dynamics suppresses Kleitman–Rothschild 3-layer posets; that a Wolfram hypergraph rule reproduces the Standard Model; that Tegmark's Level IV ensemble admits an observer measure; that positive geometry extends to finite-time measurement; and that string compactification selects a unique realistic vacuum.

---

## 5. Where the comparison stops

1. **Finite-dimensional and toy-model scope:** Quantum modules work over finite-dimensional matrices `Matrix ι ι ℂ`, `Amplituhedron` formalises the 1D canonical form and unit $m$-cube rather than the Grassmannian $G_+(k, n)$ amplituhedron, and `DownstreamUnifications` formalises algebraic KK towers and parameter records rather than compact Riemannian manifolds or Calabi–Yau 3-folds.
2. **Unformalised published theorems:** Malament (1977), Kleitman & Rothschild (1975), Ryu–Takayanagi's bulk minimal-surface derivation, Cotler–Penington–Ranard (2019)'s spectral-locality uniqueness theorem, and Candelas et al. (1985)'s index-theoretic generation count are cited as external literature, not proved in Lean.
3. **Epistemic scope:** Lean verifies deductive consequences of the formalised structures; deciding which physical assumptions nature instantiates lies outside any proof assistant.

---

## 6. Verified bibliography

- **Albert, D. Z. (1996).** "Elementary Quantum Metaphysics." In J. T. Cushing, A. Fine, and S. Goldstein (eds.), *Bohmian Mechanics and Quantum Theory: An Appraisal*, pp. 277–284. Kluwer Academic Publishers.
- **Arkani-Hamed, N., Bai, Y., and Lam, T. (2017).** "Positive Geometries and Canonical Forms." *Journal of High Energy Physics* 11 (2017) 039.
- **Arkani-Hamed, N., and Trnka, J. (2014).** "The Amplituhedron." *Journal of High Energy Physics* 10 (2014) 030.
- **Bohm, D. (1952).** "A Suggested Interpretation of the Quantum Theory in Terms of 'Hidden' Variables. I & II." *Physical Review* 85, 166–193.
- **Bohm, D. (1980).** *Wholeness and the Implicate Order*. Routledge & Kegan Paul, London.
- **Bombelli, L., Lee, J., Meyer, D., and Sorkin, R. D. (1987).** "Space-time as a causal set." *Physical Review Letters* 59, 521–524.
- **Candelas, P., Horowitz, G. T., Strominger, A., and Witten, E. (1985).** "Vacuum configurations for superstrings." *Nuclear Physics B* 258, 46–74.
- **Cao, C., Carroll, S. M., and Michalakis, S. (2017).** "Space from Hilbert Space: Recovering Geometry from Bulk Entanglement." *Physical Review D* 95, 024031.
- **Carroll, S. M., and Singh, A. (2019; arXiv:1801.08132, 2018 FQXi essay).** "Mad-Dog Everettianism: Quantum Mechanics at Its Most Minimal." In A. Aguirre, B. Foster, and Z. Merali (eds.), *What is Fundamental?*, pp. 95–104, Springer.
- **Cotler, J. S., Penington, G. R., and Ranard, D. H. (2019).** "Locality from the Spectrum." *Communications in Mathematical Physics* 368, 1267–1328.
- **Deutsch, D. (2013).** "Constructor theory." *Synthese* 190, 4331–4359.
- **Deutsch, D., and Marletto, C. (2015).** "Constructor theory of information." *Proceedings of the Royal Society A* 471, 20140540.
- **Kaluza, T. (1921).** "Zum Unitätsproblem der Physik." *Sitzungsberichte der Preußischen Akademie der Wissenschaften*, 966–972.
- **Klein, O. (1926).** "Quantentheorie und fünfdimensionale Relativitätstheorie." *Zeitschrift für Physik* 37, 895–906.
- **Kleitman, D. J., and Rothschild, B. L. (1975).** "Asymptotic enumeration of partial orders on a finite set." *Transactions of the American Mathematical Society* 205, 205–220.
- **Malament, D. B. (1977).** "The class of continuous timelike curves determines the topology of spacetime." *Journal of Mathematical Physics* 18, 1399–1404.
- **Maldacena, J., and Susskind, L. (2013).** "Cool horizons for entangled black holes." *Fortschritte der Physik* 61, 781–811.
- **Ney, A. (2021).** *The World in the Wave Function: A Metaphysics for Quantum Physics*. Oxford University Press.
- **Ryu, S., and Takayanagi, T. (2006).** "Holographic Derivation of Entanglement Entropy from the anti-de Sitter Space/Conformal Field Theory Correspondence." *Physical Review Letters* 96, 181602.
- **Tegmark, M. (2008).** "The Mathematical Universe." *Foundations of Physics* 38, 101–150.
- **Van Raamsdonk, M. (2010).** "Building up spacetime with quantum entanglement." *General Relativity and Gravitation* 42, 2323–2329.
- **Wolfram, S. (2020).** "A Class of Models with the Potential to Represent Fundamental Physics." *Complex Systems* 29(2), 107–536.
