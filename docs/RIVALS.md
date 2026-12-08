# Rival Ontologies in Lean: A Machine-Checked Scoreboard

Nine-Fourths puts a dimension-free, infinite-border-rank branching structure causally upstream of spacetime, with measurement as finite-cut erasure producing both time order and a Landauer heat price (`Unification/Rivals/Interface.lean`). Most foundational proposals in physics either embed a few extra dimensions downstream of spacetime (Kaluza–Klein, string compactification) or start from a different upstream substrate (abstract Hilbert space, configuration space, enfolded holomovement, holographic entanglement, discrete causal posets, counterfactual tasks, multiway hypergraphs, universal mathematical structures, or positive geometries).

This document summarises the machine-checked comparison in `lean/mathlib/Unification/Rivals/`. Every rival is formalised in its strongest published form using its own native vocabulary—every physical commitment enters as an explicit Lean structure field, never as a global postulate—and every verdict in `Unification.Rivals.Compare` carries a kernel-checked Lean proof term.

---

## 1. The common five-axis interface

Defined in `Unification/Rivals/Interface.lean` (`Unification.Rivals.OntologyProfile`, `CertifiedVerdict`, `RivalScoreRow`), every ontology supplies:

1. **Upstream arena** (`arena`, `upstreamOfSpacetime`): the fundamental substrate and whether it sits causally upstream of spacetime or is embedded in spacetime.
2. **Dynamics** (`dynamics`): the fundamental evolution law or structural relation on that arena.
3. **Spacetime and time order** (`spacetimeOrigin`, `derivesTimeArrowFromRecords`): how spatial geometry and temporal direction arise, and whether the arrow of time follows from irreversible record-making.
4. **Measurement and records** (`recordMechanism`, `derivesLandauerRecordCost`): how definite records form and whether writing them carries a derived Landauer heat floor $k_B T \ln 2$.
5. **Predictions and pins** (`pins`): concrete quantitative or structural laws derived within the framework.

Nine-Fourths (`Unification.Rivals.nineFourthsProfile`) is anchored by the bundled theorem `Unification.Rivals.nineFourths_core_capabilities`, which pulls directly from `Whole.CutsVsWhole`, `Unification.InfiniteWhole`, `Unification.Simultaneity`, `Unification.Landauer`, `Unification.TripodRecord`, and `Unification.Jacobson`.

---

## 2. Each rival in two sentences (in its own terms) and what was formalised

### 1. Hilbert-Space Fundamentalism (`Unification/Rivals/HilbertFundamentalism.lean`)
*Carroll & Singh (2019/2018); Cao, Carroll & Michalakis (2017); Cotler, Penington & Ranard (2019).*
Fundamental reality consists solely of a state vector evolving unitarily under a Hamiltonian inside an abstract finite-dimensional Hilbert space, with no pre-given space or tensor factorisation. Once a preferred local tensor-product structure is selected from the Hamiltonian spectrum, spatial distance emerges directly from pairwise quantum mutual information as $d(A, B) = -L \log(I(A:B)/I_0)$.

- **Formalised:** `MadDogSystem`, `UnitaryEvolution`, `SpectralLocalityHypothesis`, `CCMMetricModel`.
- **Proved strengths:** Nonnegativity (`ccmDistance_nonneg`), symmetry (`ccmDistance_symm`), zero self-distance (`ccmDistance_self_eq_zero`), anti-monotonicity (`ccmDistance_antiMono`), and disentangling divergence (`ccmDistance_tendsto_atTop`).
- **Bridge to Nine-Fourths:** Closed unitary dynamics matches Nine-Fourths' uncut reversible-whole sector (`bridge_unitary_sector_matches_nine_fourths`).
- **Separations:** A pure vector in $\mathbb{C}^{ab}$ is simultaneously a product state and maximally entangled across different unitary factorisations (`state_alone_does_not_fix_entanglement_or_space`), global unitary entropy change is identically zero (`unitary_evolution_no_intrinsic_arrow`), additive pairwise cuts stay trapped at flat ratio $2$ rather than $9/4$ (`pairwise_cut_trapped_at_flat_ratio_two`), and valid systems exist for every dimension $d$ (`finite_hilbert_admits_all_dimensions`).

### 2. Wave-Function Realism (`Unification/Rivals/WaveFunctionRealism.lean`)
*Albert (1996); Ney (2021).*
The universal wave function is a concrete, locally separable complex field living on fundamental $3N$-dimensional configuration space rather than ordinary three-dimensional space, thereby eliminating three-dimensional Bell nonlocality at the fundamental level. Manifest three-dimensional space emerges dynamically because the Hamiltonian interaction potential groups the $3N$ coordinates into $N$ three-dimensional Euclidean triples.

- **Formalised:** `ConfigSpace`, `WaveFunctionField`, `HamiltonianGrouping`, `DiscreteWaveEvolution`.
- **Proved strengths:** Local nonnegativity of $|\psi(q)|^2$ at every point of $\mathbb{R}^{3N}$ (`wfr_local_amplitude_nonneg`), exact real dimension $3N > 3$ for $N \ge 2$ (`wfr_finrank_three_and_strict_gt`), and 3D translation invariance induced by `HamiltonianGrouping` (`hamiltonian_grouping_translation_invariant`).
- **Bridge to Nine-Fourths:** Both reject 3D space as fundamental (`bridge_3D_not_fundamental`).
- **Separations:** Bare $\mathbb{R}^{3N}$ is linearly isomorphic to $\mathbb{R}^{dM}$ whenever $3N = dM$ (e.g., 2 particles in 3D vs. 3 particles in 2D, `bare_config_space_regrouping_ambiguity`, `two_particles_3D_equiv_three_particles_2D`), so 3D grouping is an external dynamical input; fixed finite dimension $3N$ contrasts with Nine-Fourths' infinite-border-rank whole (`wfr_finite_dim_vs_infinite_whole`); and pure linear Schrödinger evolution keeps entropy constant without an added collapse law or finite-memory cut (`linear_unitary_wf_no_entropy_arrow`).

### 3. Bohm's Implicate Order (`Unification/Rivals/BohmImplicateOrder.lean`)
*Bohm (1980); Bohm (1952).*
Everyday localized objects in space and time form a derivative *explicate order* unfolded from a deeper, undivided *implicate order* (the holomovement) in which global relations are reversibly enfolded across the whole, as illustrated by ink drops enfolded into a rotating cylinder of glycerine. In Bohm's pilot-wave dynamics, particle configurations are guided non-locally by a global quantum potential along a preferred time parameter without wave-function collapse.

- **Formalised:** `ImplicateOrder`, `PilotWaveGuidance`.
- **Proved strengths:** Exact $n$-turn enfoldment–unfoldment recovery (`inkDrop_enfold_unfold_exact`) and many-to-one projection degeneracy when the explicate space is smaller than the whole (`explicate_projection_merges_enfolded_states`).
- **Bridge to Nine-Fourths (closest structural cousin):** `ImplicateOrder.toReversibleWhole` and `ImplicateOrder.toFiniteCut` map Bohm's implicate/explicate split directly into Nine-Fourths' whole/cut architecture; equipping it with a finite memory and Clausius's second law recovers history overflow and the Landauer floor (`bridge_implicate_with_cut_recovers_overflow_and_landauer`).
- **Separations:** Pure reversible enfoldment changes Shannon entropy by identically zero (`pure_enfoldment_zero_entropy_change`), qualitative implicate postulates allow every explicate dimension $d$ (`implicate_admits_arbitrary_explicate_dim`), and a boost-invariant global pilot-wave clock is excluded by Lorentz boosts (`pilot_wave_global_clock_conflicts_with_lorentz_boosts`).

### 4. Spacetime from Entanglement (`Unification/Rivals/EntanglementSpacetime.lean`)
*Ryu & Takayanagi (2006); Van Raamsdonk (2010); Maldacena & Susskind (2013).*
In holographic duality, the geometric connectedness of a bulk gravitational spacetime is literally built out of the quantum entanglement of boundary degrees of freedom, governed quantitatively by the Ryu–Takayanagi area law $S_{\mathrm{vN}}(\rho_A) = \mathrm{Area}(\gamma_A)/(4 G_N \hbar)$. Disentangling two boundary regions stretches and pinches off the connecting bulk geometry to zero area, while maximally entangled black-hole pairs are connected by an Einstein–Rosen wormhole throat (ER = EPR).

- **Formalised:** `HolographicBipartiteModel`, `rt_area_eq`.
- **Proved strengths:** Nonnegative bulk area (`rt_area_nonneg`), Van Raamsdonk's pinch-off theorem $\mathrm{Area} = 0 \iff \text{product state}$ (`vanRaamsdonk_pinch_off`), and ER = EPR positive throat connectivity $\mathrm{Area} > 0 \iff 2 \le \text{Schmidt rank}$ (`er_epr_bridge_pos_iff_entangled`).
- **Bridge to Nine-Fourths:** Identifying $\eta = 1/(4\hbar G_N)$ matches `Jacobson.newtonG` and `Jacobson.couplingConstant` identically (`bridge_rt_matches_jacobson_eta`).
- **Separations:** Projective registration (`pinch Prod.fst`) immediately collapses any pure bipartite state to a separable state (`registration_pinch_destroys_entanglement`), showing RT measures *unregistered* shared structure rather than the paid classical records sustaining macroscopic spacetime in Nine-Fourths; additive bipartition RT areas are trapped at flat ratio $2$ (`bipartite_rt_cuts_trapped_at_flat_ratio_two`); and boundary Hilbert dimension is an unpinned input (`holographic_model_admits_arbitrary_boundary_dim`).

### 5. Causal Set Theory (`Unification/Rivals/CausalSetTheory.lean`)
*Bombelli, Lee, Meyer & Sorkin (1987); Malament (1977); Kleitman & Rothschild (1975).*
Fundamental spacetime is not a smooth continuum but a locally finite partially ordered set of discrete events whose causal relation determines conformal geometry while element counts in Alexandrov intervals determine spacetime volume ("Order + Number = Geometry"). Dynamics proceeds by discrete sequential growth of maximal elements rather than evolution on a pre-existing continuum manifold.

- **Formalised:** `CausalSet`, `CausalSet.interval`, `CausalSet.alexandrovCount`, `CausalSet.discreteVolume`, `threeLayerOrder`.
- **Proved strengths:** Acyclicity / no closed timelike curves (`causet_acyclic`), monotonic Alexandrov volume (`alexandrovCount_mono`), zero volume outside causal cones (`alexandrovCount_eq_zero_of_not_le`), and exact automorphism invariance of Order + Number (`orderIso_preserves_alexandrovCount`).
- **Bridge to Nine-Fourths:** Incomparable antichain elements lack any intrinsic global simultaneity order, paralleling `Simultaneity.no_central_clock` (`bridge_antichain_parallels_no_central_clock`).
- **Separations:** Coordinatewise lattices $\mathbb{Z}^d$ are valid causal sets for every $d$ (`causet_admits_all_dimensions`), explicit $3n$-element 3-layer posets satisfy every causal-set postulate while excluding 4-element chains (`kleitman_rothschild_three_layer_witness`, formalising Kleitman–Rothschild non-manifoldlike dominance), and combinatorial element birth is injective with zero forced Landauer heat (`causet_growth_injective_no_forced_erasure`).

### 6. Constructor Theory (`Unification/Rivals/ConstructorTheory.lean`)
*Deutsch (2013); Deutsch & Marletto (2015).*
Fundamental physical laws are formulated not as initial conditions plus equations of motion, but as counterfactual principles specifying which transformations (tasks) on physical substrates are possible and which are impossible. Information and quantum *superinformation* are then defined purely through which variables can and cannot be copied onto blank target substrates, yielding dynamics-independent proofs of interoperability and no-cloning.

- **Formalised:** `Task`, `ConstructorSystem`, `CopyTask`, `SuperinformationMedium`.
- **Proved strengths:** Dynamics-independent universal no-cloning (`superinfo_forbids_universal_cloner`), forced incompatibility of superinformation observables (`superinfo_variables_incomparable`), and task interoperability under sequential composition (`possible_seq_compose`).
- **Bridge to Nine-Fourths:** Under Clausius's second law, zero-heat uniform-bit erasure is strictly impossible (`bridge_zero_heat_erasure_impossible`), matching `Landauer.landauer_bit_erasure`.
- **Separations:** Counterfactual composition laws alone allow both maximal ("all possible") and minimal ("identity only") models in every dimension $d$ without pinning a dynamical law, $d = 3$, or $9/4$ (`constructor_laws_admit_arbitrary_dim_and_trivial_models`); and `CopyTask` presupposes a pre-given decomposition into separate substrates $S \times S$, whereas Nine-Fourths proves factorisations are cut-relative (`constructor_substrate_split_vs_cut_relativity`).

### 7a. Wolfram's Hypergraph / Multiway Model (`Unification/Rivals/WolframAndTegmark.lean`)
*Wolfram (2020).*
Space is a discrete evolving hypergraph updated by simple local rewrite rules, whose non-deterministic update paths generate a branching multiway graph of quantum-like histories. Relativistic invariance emerges when a rewrite rule obeys *causal invariance* (confluence), ensuring that different update foliations yield isomorphic causal graphs.

- **Formalised:** `Hypergraph`, `RewriteSystem`, `HasDiamond`, `IsCausallyInvariant`, `gridGrowthSystem`.
- **Proved strengths:** Full Church–Rosser causal invariance proved from the local diamond property (`diamond_strip_one_step`, `causal_invariance_of_diamond`).
- **Separations:** An explicit 3-state rewrite rule fails causal invariance (`nonconfluent_rule_exists`), proving confluence is an extra rule-selection restriction; and causally invariant lattice growth rules exist for every spatial dimension $d \ge 1$ (`wolfram_causal_invariance_admits_all_dimensions`), so rewriting + causal invariance does not pin $d = 3$, $9/4$, or a Landauer heat arrow.

### 7b. Tegmark's Mathematical Universe Hypothesis (`Unification/Rivals/WolframAndTegmark.lean`)
*Tegmark (2008).*
Our external physical reality is not merely described by mathematics; it *is* an abstract mathematical structure, defined independently of human notation up to structural isomorphism. Every consistent mathematical structure exists equally in a timeless Level IV ensemble, with perceived time arising only from the internal "frog's-eye" perspective of self-aware substructures.

- **Formalised:** `MathStructure`, `StructIso`, `reversibleWholeToMathStructure`.
- **Proved strengths & bridge:** Isomorphic structures share all intrinsic relational truths (`muh_iso_preserves_reflexivity`), and every Nine-Fourths `ReversibleWhole` embeds canonically into the Level IV ensemble (`bridge_reversibleWhole_is_mathStructure`).
- **Separations:** Because every consistent structure exists equally, the ensemble simultaneously contains incompatible laws (both reflexive and irreflexive structures, and every dimension $d$, `muh_non_selectivity`), yielding zero unconditional physical predictions without an external observer-measure postulate.

### 8. Amplituhedron / Positive Geometry (`Unification/Rivals/Amplituhedron.lean`)
*Arkani-Hamed & Trnka (2014); Arkani-Hamed, Bai & Lam (2017).*
Scattering amplitudes in quantum field theories such as planar $\mathcal{N}=4$ super-Yang–Mills are encoded as the canonical logarithmic differential form of a timeless semi-algebraic *positive geometry* defined in external kinematic space. Locality (poles only at physical factorisation channels) and unitarity (factorisation of boundary residues) emerge directly from the facet structure of the geometry, with spurious internal triangulation poles cancelling identically.

- **Formalised:** `PositiveInterval`, `intervalCanonicalForm`, `PositiveGeometryModel`.
- **Proved strengths:** Interior positivity (`intervalCanonicalForm_pos_on_interior`), partial-fraction boundary-pole structure (`intervalCanonicalForm_partial_fractions`), exact BCFW triangulation independence / spurious-pole cancellation (`intervalCanonicalForm_triangulation_invariant`), and unit facet residues (`intervalCanonicalForm_facet_residues`).
- **Bridge to Nine-Fourths:** Both derive spacetime locality and clock structure as emergent from a timeless/clock-free upstream geometry (`bridge_emergent_locality_from_timeless_geometry`).
- **Separations:** External kinematic dimension $m$ is an unpinned input (`positive_geometry_admits_all_kinematic_dims`, with $m=4$ supplied rather than derived), and timeless on-shell S-matrix forms supply neither finite-time observer records nor a Landauer thermodynamic arrow (`positive_geometry_no_landauer_record_arrow`).

### 9. Standard Downstream Unifications: Kaluza–Klein & String Compactification (`Unification/Rivals/DownstreamUnifications.lean`)
*Kaluza (1921); Klein (1926); Candelas, Horowitz, Strominger & Witten (1985).*
Gravity and gauge forces are unified by embedding a small finite number of compactified extra spatial dimensions ($S^1$ in 5D Kaluza–Klein; a Calabi–Yau 3-fold $K_6$ in 10D superstrings) inside a higher-dimensional Lorentzian spacetime $M_4 \times K_r$. At energies below $1/R_c$, the heavy Kaluza–Klein momentum tower decouples, leaving 4D Einstein gravity unified with quantized gauge charges and chiral matter generations counted by $|\chi(K_6)|/2$.

- **Formalised:** `CompactifiedSpacetime`, `kkMass`, `kkCharge`, `chiralGenerations`, `kaluzaKlein5D`, `superstringCY10D`.
- **Proved strengths (exceeding Nine-Fourths):** Exact KK mass gap and low-energy decoupling below $1/R_c$ (`kk_mass_gap_and_decoupling`), quantized $U(1)$ charges from $S^1$ modes (`kk_charge_quantized`), and the $4 + 6 = 10$ Calabi–Yau vacuum with $3$ chiral generations (`superstring_ten_dim_and_three_generations`).
- **Bridge to Nine-Fourths:** The macroscopic 4D gravity sector ($d = 4 \ge 3$) meets Nine-Fourths' Jacobson Clausius–Einstein equivalence (`bridge_4d_gravity_meets_jacobson`).
- **Separations:** Finite spacetime-embedded total dimension ($5$ or $10$) strictly contrasts with Nine-Fourths' infinite-border-rank upstream whole and $9/4$ tripod ratio (`downstream_finite_dim_vs_infinite_whole`); arbitrary generation counts $g$ occur among $4 + 6 = 10$ vacua (`compactification_landscape_multiplicity`); and background Lorentzian time is presupposed with no measurement or Landauer record arrow (`downstream_no_record_time_arrow`).

---

## 3. Theorem-backed scoreboard (`Unification.Rivals.Compare`)

Every cell below corresponds to a `CertifiedVerdict` field of `allRivalsScoreboard` in `lean/mathlib/Unification/Rivals/Compare.lean`. Verdicts are relative to Nine-Fourths: **agree**, **bridge** (same result from different assumptions), **differ** (incompatible/orthogonal commitment), **stronger** (rival derives something Nine-Fourths does not), **weaker** (rival needs an extra hypothesis to reach a Nine-Fourths result).

| Rival (Row in `Compare`) | Arena | Dynamics | Spacetime & Time | Records & Measurement | Predictions & Pins | Certified Strength / Bridge |
| --- | --- | --- | --- | --- | --- | --- |
| **1. Hilbert Fundamentalism** (`hilbertFundamentalismRow`) | **weaker** (`state_alone_does_not_fix_entanglement_or_space`) | **bridge** (`bridge_unitary_sector_matches_nine_fourths`) | **stronger** (`ccmDistance_nonneg`, `ccmDistance_self_eq_zero`) | **weaker** (`unitary_evolution_no_intrinsic_arrow`) | **weaker** (`finite_hilbert_admits_all_dimensions`, `pairwise_cut_trapped_at_flat_ratio_two`) | **stronger** (`ccmDistance_tendsto_atTop`) |
| **2. Wave-Function Realism** (`waveFunctionRealismRow`) | **differ** (`wfr_finite_dim_vs_infinite_whole`) | **weaker** (`linear_unitary_wf_no_entropy_arrow`) | **weaker** (`two_particles_3D_equiv_three_particles_2D`) | **weaker** (`linear_unitary_wf_no_entropy_arrow`) | **weaker** (`bare_config_space_regrouping_ambiguity`) | **bridge** (`wfr_finrank_three_and_strict_gt`, `wfr_local_amplitude_nonneg`) |
| **3. Bohm Implicate Order** (`bohmImplicateOrderRow`) | **agree** (`ImplicateOrder.toReversibleWhole`) | **bridge** (`inkDrop_enfold_unfold_exact`) | **weaker** (`pilot_wave_global_clock_conflicts_with_lorentz_boosts`) | **weaker** (`pure_enfoldment_zero_entropy_change`) | **weaker** (`implicate_admits_arbitrary_explicate_dim`) | **bridge** (`bridge_implicate_with_cut_recovers_overflow_and_landauer`) |
| **4. Spacetime from Entanglement** (`entanglementSpacetimeRow`) | **differ** (`holographic_model_admits_arbitrary_boundary_dim`) | **bridge** (`bridge_rt_matches_jacobson_eta`) | **stronger** (`vanRaamsdonk_pinch_off`, `er_epr_bridge_pos_iff_entangled`) | **differ** (`registration_pinch_destroys_entanglement`) | **weaker** (`bipartite_rt_cuts_trapped_at_flat_ratio_two`) | **stronger** (`er_epr_bridge_pos_iff_entangled`) |
| **5. Causal Set Theory** (`causalSetTheoryRow`) | **differ** (`causet_admits_all_dimensions`) | **differ** (`causet_growth_injective_no_forced_erasure`) | **stronger** (`orderIso_preserves_alexandrovCount`) | **weaker** (`causet_growth_injective_no_forced_erasure`) | **weaker** (`kleitman_rothschild_three_layer_witness`) | **bridge** (`bridge_antichain_parallels_no_central_clock`) |
| **6. Constructor Theory** (`constructorTheoryRow`) | **differ** (`constructor_substrate_split_vs_cut_relativity`) | **stronger** (`superinfo_forbids_universal_cloner`) | **weaker** (`constructor_laws_admit_arbitrary_dim_and_trivial_models`) | **bridge** (`bridge_zero_heat_erasure_impossible`) | **weaker** (`constructor_laws_admit_arbitrary_dim_and_trivial_models`) | **stronger** (`superinfo_forbids_universal_cloner`, `superinfo_variables_incomparable`) |
| **7a. Wolfram Hypergraph** (`wolframHypergraphRow`) | **differ** (`wolfram_causal_invariance_admits_all_dimensions`) | **weaker** (`nonconfluent_rule_exists`) | **stronger** (`causal_invariance_of_diamond`) | **weaker** (`nonconfluent_rule_exists`) | **weaker** (`wolfram_causal_invariance_admits_all_dimensions`) | **stronger** (`causal_invariance_of_diamond`) |
| **7b. Tegmark MUH** (`tegmarkMUHRow`) | **bridge** (`bridge_reversibleWhole_is_mathStructure`) | **differ** (`muh_iso_preserves_reflexivity`) | **weaker** (`muh_non_selectivity`) | **weaker** (`muh_non_selectivity`) | **weaker** (`muh_non_selectivity`) | **bridge** (`bridge_reversibleWhole_is_mathStructure`) |
| **8. Amplituhedron / Pos. Geom.** (`amplituhedronRow`) | **differ** (`positive_geometry_admits_all_kinematic_dims`) | **stronger** (`intervalCanonicalForm_triangulation_invariant`) | **bridge** (`bridge_emergent_locality_from_timeless_geometry`) | **weaker** (`positive_geometry_no_landauer_record_arrow`) | **stronger** (`intervalCanonicalForm_pos_on_interior`) | **stronger** (`intervalCanonicalForm_facet_residues`) |
| **9. Downstream Unifications** (`downstreamUnificationsRow`) | **differ** (`downstream_finite_dim_vs_infinite_whole`) | **differ** (`kk_mass_gap_and_decoupling`) | **weaker** (`compactification_landscape_multiplicity`) | **weaker** (`downstream_no_record_time_arrow`) | **stronger** (`kk_charge_quantized`, `superstring_ten_dim_and_three_generations`) | **stronger** (`superstring_ten_dim_and_three_generations`) |

### Scoreboard-wide proved meta-theorems (`Unification.Rivals.Compare`)
- `scoreboard_has_ten_rows`: all 9 rival modules (10 distinct ontology profiles) are compiled into `allRivalsScoreboard`.
- `only_nine_fourths_derives_record_time_and_landauer`: Nine-Fourths derives both temporal direction from record-making and a Landauer heat floor; none of the 10 rival profiles derives either natively.
- `only_nine_fourths_pins_d3_and_nine_fourths`: Nine-Fourths pins `d = 3` and the `9/4` branching ratio on its computation/record side; none of the 10 rival profiles pins either.
- `every_rival_has_certified_bridge_or_strength`: every single rival carries a kernel-checked `.bridge` or `.stronger` theorem—confirming none was reduced to a strawman.
- `upstream_vs_downstream_counts`: 7 rival profiles place their arena upstream of spacetime, while 3 (causal sets, constructor theory, and standard Kaluza–Klein / string compactification) presuppose discrete spacetime, separate substrates, or higher-dimensional spacetime $M_4 \times K_r$.

---

## 4. What is proved vs. assumed vs. CONJECTURE

- **Proved in Lean (kernel-checked using only `propext`, `Classical.choice`, `Quot.sound`):**
  Every theorem listed in Section 2 and Section 3—including CCM distance monotonicity and divergence, configuration-space regrouping isomorphisms, Bohm's ink-drop invertibility and zero-entropy-change theorem, Van Raamsdonk's pinch-off and ER = EPR positivity, Kleitman–Rothschild 3-layer causal sets, constructor-theoretic universal no-cloning, Church–Rosser causal invariance from the diamond property, 1D positive-geometry triangulation invariance / spurious-pole cancellation, KK mass-gap decoupling and charge quantization, and all scoreboard meta-theorems.
- **Assumed (explicit structure fields, never global postulates):**
  - *In Nine-Fourths:* Clausius's second law (`Landauer.ThermodynamicProcess.second_law`), Lorentz boost postulates (`Simultaneity`), local Rindler horizon fields (`Jacobson.SpacetimeHorizonField`), and finite complex observable algebras (`MeasurementAsErasure`).
  - *In the rivals:* Cotler–Penington–Ranard spectral locality (`SpectralLocalityHypothesis`), Albert/Ney 3D pairwise potential form (`HamiltonianGrouping`), Ryu–Takayanagi area proportionality (`HolographicBipartiteModel.rt_law`), causal-set local finiteness (`CausalSet.locallyFinite`), counterfactual task composition (`ConstructorSystem`), rewrite diamond property (`RewriteSystem.HasDiamond`), positive-geometry interior positivity (`PositiveGeometryModel`), and compactification manifold topology (`CompactifiedSpacetime`).
- **CONJECTURE (physical identifications NOT proved in Lean):**
  - *Nine-Fourths:* Identifying our 3D universe as the finite record of an upstream trilinear whole whose 3-arm tripod explains why space is 3D (`TripodRecord`), Hypothesis H1 (real continuum 3D turbulent flows retain the triad witness and resolve K41 cells), and Hypothesis H2 (intelligence as a sustained coherent whole steered by a low-dimensional code).
  - *Rivals:* That CCM mutual-information graphs converge to smooth 3+1 Einsteinian manifolds; that wave-function realism's 3D functional emergence explains perceptual experience; that Bohm's implicate order recovers relativistic QFT; that AdS/CFT holographic entanglement extends to cosmological de Sitter spacetimes; that a quantum causal-set dynamics suppresses Kleitman–Rothschild 3-layer posets; that a single Wolfram hypergraph rule reproduces the Standard Model; that Tegmark's Level IV ensemble admits a well-defined observer measure; that positive geometry extends beyond planar scattering amplitudes to finite-time cosmology and measurement; and that string compactification selects a unique realistic vacuum in the landscape.

---

## 5. Where the comparison stops

1. **Finite-dimensional and toy-model scope:** Quantum modules (`HilbertFundamentalism`, `EntanglementSpacetime`, `MeasurementAsErasure`) work over finite-dimensional complex matrices `Matrix ι ι ℂ`, and positive geometry (`Amplituhedron`) formalises the 1D canonical-form base case and abstract kinematic interface rather than the full Grassmannian $G_+(k, n)$ loop amplituhedron.
2. **No Standard Model or full QFT:** Nine-Fourths does not derive $SU(3) \times SU(2) \times U(1)$, particle masses, spin-statistics, or scattering amplitudes. Where downstream unifications (`DownstreamUnifications`) and positive geometry (`Amplituhedron`) supply gauge-charge quantization, chiral generations, or S-matrix amplitudes, the scoreboard explicitly records them as **stronger** than Nine-Fourths on those axes.
3. **No continuum curved-spacetime PDEs or quantum gravity UV completion:** Neither Nine-Fourths' Jacobson thermodynamic equivalence nor the rival modules formalise non-perturbative continuum quantum gravity or curved-manifold PDE existence/regularity.
4. **Epistemic humility on physical reality:** Lean verifies that each separation or bridge follows deductively from the formalised commitments. Deciding which physical assumptions nature actually instantiates remains an empirical and theoretical physics question outside any proof assistant.

---

## 6. Verified bibliography

- **Albert, D. Z. (1996).** "Elementary Quantum Metaphysics." In J. T. Cushing, A. Fine, and S. Goldstein (eds.), *Bohmian Mechanics and Quantum Mechanics: An Appraisal*, pp. 277–284. Kluwer Academic Publishers.
- **Arkani-Hamed, N., Bai, Y., and Lam, T. (2017).** "Positive Geometries and Canonical Forms." *Journal of High Energy Physics* 11 (2017) 039.
- **Arkani-Hamed, N., and Trnka, J. (2014).** "The Amplituhedron." *Journal of High Energy Physics* 10 (2014) 030.
- **Bohm, D. (1952).** "A Suggested Interpretation of the Quantum Theory in Terms of 'Hidden' Variables. I & II." *Physical Review* 85, 166–193.
- **Bohm, D. (1980).** *Wholeness and the Implicate Order*. Routledge & Kegan Paul, London.
- **Bombelli, L., Lee, J., Meyer, D., and Sorkin, R. D. (1987).** "Space-time as a causal set." *Physical Review Letters* 59, 521–524.
- **Candelas, P., Horowitz, G. T., Strominger, A., and Witten, E. (1985).** "Vacuum configurations for superstrings." *Nuclear Physics B* 258, 46–74.
- **Cao, C., Carroll, S. M., and Michalakis, S. (2017).** "Space from Hilbert Space: Recovering Geometry from Bulk Entanglement." *Physical Review D* 95, 024031.
- **Carroll, S. M., and Singh, A. (2019; 2018 FQXi essay).** "Mad-Dog Everettianism: Quantum Mechanics at Its Most Minimal." In *Quantum Mechanics and Fundamentality: Naturalizing Quantum Theory between Scientific Realism and Ontological Indeterminacy*, Springer.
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
