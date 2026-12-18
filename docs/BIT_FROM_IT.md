# Formal Companion to *Bit from It*

This guide covers selected claims from *Bit from It*. It links formal results to [Lean declarations](../lean/mathlib/Unification/BitFromIt.lean) where available. Some theses have no declaration. The module overview covers nine of the twelve imported modules, and the residue table covers only the declarations it lists.

## Quick Verification

```sh
# Build the companion and its imports
cd lean/mathlib
lake exe cache get   # first run only, to fetch prebuilt Mathlib oleans
lake build Unification.BitFromIt

# Run the full Mathlib build, forbidden-keyword scan, and per-theorem axiom audit
./verify.sh

# Return to the repository root for the generated documentation checks
cd ../..
python3 tools/stats.py --check && python3 tools/catalogue.py --check
```

The [residue table](#residue-table-print-axioms-and-named-premises) records the results of selected `#print axioms` checks under Lean 4.36.0 and Mathlib v4.36.0.

---

## Module Overview

| Target | Module | Core content |
| --- | --- | --- |
| 1. Information vs. idea | [`Unification/BitFromIt/InformationVsIdea.lean`](../lean/mathlib/Unification/BitFromIt/InformationVsIdea.lean) | For `n ≥ 2`, the bundle excludes real matrix multiplication via two linear encoders, pointwise multiplication on `n²` channels and a linear decoder. `InformationVsIdea.distinct_wholes_same_cuts` also proves equal flattening ranks. For `n ≥ 1`, the factored expression for `∏ (1 + xᵢ)` uses `2n - 1` binary operations. |
| 2. Proof irrelevance | [`Unification/BitFromIt/ProofIrrelevance.lean`](../lean/mathlib/Unification/BitFromIt/ProofIrrelevance.lean) | Definitional proof irrelevance and invariance of gear-train certification under padding or stripping idle gears. |
| 3. Certification vs. digestion | [`Unification/BitFromIt/CertificationVsDigestion.lean`](../lean/mathlib/Unification/BitFromIt/CertificationVsDigestion.lean) | When two readers differ in grade or understanding on the same trace, the trace alone cannot determine that outcome. A two-reader example exhibits both differences. |
| 4. Measurability horizon | [`Unification/BitFromIt/MeasurabilityHorizon.lean`](../lean/mathlib/Unification/BitFromIt/MeasurabilityHorizon.lean) | `εᵈ → 0` for `0 ≤ ε < 1`. For `ε > 0`, finite covers of `[0, 1]ᵈ` or `[-1, 1]ᵈ` with sup-metric diameters at most `ε` or `2ε`, respectively, require at least `(1 / ε)ᵈ` cells. If `0 < ε < 1` and `N ≥ (1 / ε)ᵈ`, then `d ≤ log N / log (1 / ε)`. Resource corollaries assume the relevant cell or sample count fits its budget. Slope bounds also require at least two samples, a positive correlation sum at `r₁ > 0` and `r₂ ≥ 10 r₁`. |
| 5. Grokking as resonance | [`Unification/BitFromIt/GrokkingResonance.lean`](../lean/mathlib/Unification/BitFromIt/GrokkingResonance.lean) | For `n ≠ 0`, `phaseChar_add` sends addition on `ZMod n` to multiplication. The fundamental character `phaseChar n 1` differs from `1` at every `x ≠ 0` (`phaseChar_one_ne_one_of_ne_zero`), and `phaseChar n k 0 = 1` (`phaseChar_zero`). The resonance score peaks uniquely at `c = a + b`. |
| 6. Incompleteness & extender | [`Unification/BitFromIt/IncompletenessExtender.lean`](../lean/mathlib/Unification/BitFromIt/IncompletenessExtender.lean) | Strict upper bounds lie outside the chain. In the uniform-history thermal model with `1 < card B < (card K)^T`, `thermal_overflow_record_unpredictable` exhibits an instance of `RecordUnpredictability`. Incompleteness and the lift restriction are named premises. |
| 7. The root is time | [`Unification/BitFromIt/TimeRoot.lean`](../lean/mathlib/Unification/BitFromIt/TimeRoot.lean) | Continuous delay histories `C([-τ, 0], ℝ)` form an infinite-dimensional space for `τ > 0`. Timing sensitivity and synchronous updates enter as named premises. |
| 8. Finite lifts | [`Unification/BitFromIt/FiniteLifts.lean`](../lean/mathlib/Unification/BitFromIt/FiniteLifts.lean) | Finite stages form a dense, meagre union in `ℓ²` and approximate any target on a finite family of continuous linear readouts to arbitrary positive tolerance. Infinite-dimensional real Banach spaces have no countable algebraic basis. |
| 9. Dimension ladder | [`Unification/BitFromIt/DimensionLadder.lean`](../lean/mathlib/Unification/BitFromIt/DimensionLadder.lean) | Countable trace images, category results for finite-parameter maps (`dimension_ladder_category`), and a separate small-scale packing comparison (`metric_entropy_ladder`, see claim 44). |
| Aggregator | [`Unification/BitFromIt.lean`](../lean/mathlib/Unification/BitFromIt.lean) | Imports twelve modules and bundles seven statements in `Unification.BitFromIt.bit_from_it_core_bundle` |

---

## Claim-by-Claim Mapping (`CLAIM -> DECLARATION`)

The following entries appear in paper order. A dash in the declaration column indicates that no Lean declaration is assigned. We use these status codes.

- **PROVED** — machine-checked unconditional Lean theorem whose formal statement IS the claim (same quantifiers, same objects).
- **PROVED-WEAKER** — machine-checked Lean theorem that proves a strictly weaker or narrower formal statement than the paper's claim (the Scope / Notes column states exactly what is missing).
- **CONDITIONAL** — machine-checked Lean theorem derived from one or more explicit named premises (`structure` / `Prop` hypotheses), which are listed in the Scope / Notes column.
- **DEFINITION** — formal Lean type, predicate, or construction defining a concept used in the paper (definitions are not proved results).
- **ILLUSTRATION** — definitional equality (`rfl`), constructor witness of a newly defined type, `IsEmpty.false`, or toy-model witness illustrating a structural point rather than proving the empirical/general claim.
- **NAMED PREMISE** — empirical, physical, or external metamathematical hypothesis entered as an explicit `structure` / `Prop` parameter (never a global Lean `axiom`).
- **THESIS** — philosophical, ontological, or empirical-interpretive claim that is not formalisable in pure type theory (the Scope / Notes column states why).

The scope column distinguishes the mathematical statement from its interpretation and records restrictions on the result.

| # | Claim or summary | Section | Lean Declaration | Status | Scope / Missing / Premises / Why not formalisable |
| --- | --- | --- | --- | --- | --- |
| 1 | "Information is produced when a system is read out at some grain; it is the record ... neither the system nor the idea is made of information" (*Bit from It*) | Abstract, §1, §3.2 | `Unification.BitFromIt.InformationVsIdea.ProofTrace`; `distinct_wholes_same_cuts` | **THESIS** (supported by **PROVED-WEAKER** obstruction) | The ontological category claim (that reality and ideas are not made of bits) is metaphysical/interpretive and cannot be settled inside type theory; `distinct_wholes_same_cuts` proves only the algebraic cut-rank non-determination obstruction. |
| 2 | "Certifying and digesting differ in kind, because an idea is not information." | Abstract, §1 | `Unification.BitFromIt.CertificationVsDigestion.DigestionModel`; `digestion_not_function_of_trace`; `exists_model_digestion_undetermined_by_trace` | **THESIS** (with **ILLUSTRATION** in `DigestionModel`) | `digestion_not_function_of_trace` and `exists_model_digestion_undetermined_by_trace` illustrate trace-only vs. reader-dependent separation on a toy `DigestionModel`; the ontological thesis about human understanding is **THESIS**. |
| 3 | "A proof is information: a countable record on a serial channel that certifies with every mind gone." | Abstract, §1, §3.4 | `Unification.BitFromIt.InformationVsIdea.ProofTrace`; `LocalChecker`; `LocalChecker.certify` | **DEFINITION** (+ **THESIS**) | `ProofTrace` is defined as `List Step` and `LocalChecker.certify : ProofTrace Step → Bool` omits any `Reader` argument by definition (not a proved theorem); identifying mathematical proofs with `List Step` is **THESIS**. |
| 4 | "The archive is mechanical proof that an idea exists; what that idea is remains the question." | Abstract, §1, §3.4 | `Unification.BitFromIt.InformationVsIdea.SoundChecker`; `certified_trace_proves_existence`; `certified_trace_nonempty`; `existence_does_not_fix_realisation` | **CONDITIONAL** (`SoundChecker`) + **THESIS** | Conditional on the named premise `SoundChecker`, a certified trace establishes `Claim` / `Nonempty S`, and `existence_does_not_fix_realisation` notes no trace function recovers a unique witness when two distinct objects satisfy `Spec`. Identifying `Nonempty S` with "an idea" is **THESIS**. |
| 5 | "Digested, in short, is not yet understood." (Tao's graded digestion vs. understanding) | §1 | `Unification.BitFromIt.CertificationVsDigestion.EpistemicStage`; `stageGrade`; `stageUnderstood`; `digested_does_not_imply_understood`; `certified_three_epistemic_stages` | **DEFINITION** + **ILLUSTRATION** | `EpistemicStage`, `stageGrade`, and `stageUnderstood` define three stages by hand; `digested_does_not_imply_understood` and `certified_three_epistemic_stages` exhibit constructors of `EpistemicStage` (not a proved theorem about human understanding). |
| 6 | "A text a hundred and fifty times shorter certifies the same five theorems ... two proofs with different middles anchor the same theorem." (Sernau 112k vs. the AI-assisted Alpöge proof 17.4M lines) | §1, §3.4 | `Unification.BitFromIt.ProofIrrelevance.kernel_proof_irrelevance`; `different_traces_same_kernel_certificate`; `exists_gearCertified_of_length_ge` | **ILLUSTRATION** (+ empirical data, not proved) | Sernau's 112k-line and the AI-assisted Alpöge proof's 17.4M-line counts are external empirical data, not proved in Lean. `kernel_proof_irrelevance` and `different_traces_same_kernel_certificate` are `rfl` illustrations of Lean's built-in proof irrelevance; `exists_gearCertified_of_length_ge` holds on the `GearTrain` toy model. |
| 7 | "A kernel is indifferent to names" and vacuous intermediate layers (Nielsen 2026 / `anyGeometry := fun _ => True`). | §1 | `Unification.BitFromIt.ProofIrrelevance.vacuous_layer_irrelevant`; `kernel_function_constant_on_proofs` | **ILLUSTRATION** | Both declarations are definitional equalities (`rfl`) illustrating Lean's kernel proof irrelevance for `Prop`; the Nielsen 2026 episode is empirical context. |
| 8 | Excluded-middle case split certifies a headline theorem without deciding which geometric branch holds (November 2026 `ω = 9/4` ports split over `𝔽₂`, `𝔽₃`). | §1 (Dec. rev.) | `Unification.BitFromIt.ProofIrrelevance.classical_case_split_certifies_without_deciding`; `classical_case_split_eq_direct` | **ILLUSTRATION** | `classical_case_split_certifies_without_deciding` has type `P` only (illustrating `Classical.em Q` without a `Decidable Q` instance) and `classical_case_split_eq_direct` is `rfl`; it does not prove undecidability of `Q` or formalise the November 2026 `ω = 9/4` proof. |
| 9 | "Certified local warrant and a community's grasp of the idea come apart in both directions." (Table 1 four quadrants; RH archive, Bhatt–Kollár resolutions, Perelman 2002, Mochizuki) | §1 (Table 1) | `Unification.BitFromIt.CertificationVsDigestion.QuadrantCase`; `quadrant_four_cells_realised` | **DEFINITION** + **ILLUSTRATION** (+ **THESIS**) | `quadrant_four_cells_realised` merely exhibits the four constructor combinations of `QuadrantCase` defined immediately above; the historical case attributions in Table 1 are empirical context (**THESIS**). |
| 10 | "Measurement is not ontology: that an idea is not a quantity of information is no evidence against its being there." | §1, §3.2 | — | **THESIS** | Epistemic/ontological maxim about the scope of quantitative measurement; not a statement inside formal type theory. |
| 11 | "By *locating* an idea for a reader I mean bringing the reader to it. I do not mean finding where it is stored." | §1 | `Unification.BitFromIt.CertificationVsDigestion.DigestionModel` | **THESIS** | Conceptual/methodological framing ruling out a spatial-storage metaphor for mental ideas; not a formal proposition. |
| 12 | Reversal of Azzouni's derivation-indicator order and new division of labour (author releases checkable trace; readers run models on it to generate cues). | §2 | `Unification.BitFromIt.CertificationVsDigestion.Prover`; `PedagogicalEngine` | **THESIS** (+ **DEFINITION**) | Sociological and methodological claim about mathematical practice; `Prover` and `PedagogicalEngine` only define two functional interface types. |
| 13 | "Suppose [an idea] is fixed to within a fraction `ε < 1` of the available range in each of `n` independent respects. The region within tolerance is then a fraction `εⁿ` ... As `n` grows without bound that fraction goes to zero." | §3.1 | `Unification.BitFromIt.MeasurabilityHorizon.relVolume`; `relVolume_tendsto_zero`; `relVolume_strictAnti` | **PROVED-WEAKER** | Exact real-analysis theorem (`Tendsto (ε ^ ·) atTop (𝓝 0)` and strict antitonicity for `0 < ε < 1`). Applying this geometry to mental ideas is argued by fit (**THESIS**).  Proved: `ε^d → 0` for `0 ≤ ε < 1` (the function `relVolume` is defined as `ε^d`); that `ε^d` is the volume fraction of a product tolerance region is the definition, not a theorem. |
| 14 | "In a dynamical system, a set of zero volume can still be reached and held against perturbation if it is an *attractor*." | §3.1, §3.5 | `Unification.BitFromIt.CertificationVsDigestion.BasinReceiver`; `cue_nudge_enters_attractor` | **DEFINITION** + **ILLUSTRATION** (+ **THESIS**) | `BasinReceiver` defines an abstract `basin_contracts` field without formalising Lebesgue measure zero or dynamical perturbation stability, and `cue_nudge_enters_attractor` unpacks `R.basin_contracts`. Identifying cortical insight with a biological attractor is **THESIS**. |
| 15 | "Differential entropy depends on coordinates ... A change of units or of parametrisation shifts the number by any amount and can change its sign." | §3.2 | `Unification.BitFromIt.MeasurabilityHorizon.differential_entropy_scaling_surjective` | **PROVED-WEAKER** | Proves only surjectivity of the affine log-scaling map `c ↦ h₀ + d * Real.log c` on `(0, ∞)` (`d ≥ 1`). Missing: the integral definition of differential entropy for probability densities and the change-of-variables law `h(cX) = h(X) + d log c`. |
| 16 | Growth of covering numbers as precision increases or dimension rises | §3.2 | `Unification.BitFromIt.MeasurabilityHorizon.unitBall`, `volume_unitBall`, `unitBall_covering_card_ge_diam`, `unitBall_closedBall_covering_card_ge`, `unitCube`, `covering_card_ge_inv_eps_pow`, `closedBall_covering_card_ge`, `covering_diverges_with_dim` | **PROVED-WEAKER** | For `ε > 0`, a finite cover of the unit sup-norm ball by sets of diameter at most `2ε` (including closed `ε`-balls) needs at least `(1 / ε)ᵈ` sets. The same lower bound holds for the unit cube at diameter `ε`. The bound diverges with dimension at fixed `0 < ε < 1`. |
| 17 | Resolvable dimension from `N` samples/cells at precision `ε` is at most `log N / log (1 / ε)`. | §3.2–§3.3 | `Unification.BitFromIt.MeasurabilityHorizon.resolvable_dim_le`; `cover_resolvable_dim_le` | **PROVED** | Direct logarithmic inversion of `(1 / ε)ᵈ ≤ N` (and of the finite-cover bound on `[0, 1]ᵈ`) for `0 < ε < 1`. |
| 18 | Dimension and slope bounds under separate operations and storage budgets | §3.3 | `Unification.BitFromIt.MeasurabilityHorizon.LloydResourceBound`, `lloyd_ops_covering_dim_decade`, `lloyd_ops_covering_dim_bit`, `lloyd_ops_eckmann_ruelle_bound`, `lloyd_bits_covering_dim_decade`, `lloyd_bits_covering_dim_bit`, `lloyd_bits_eckmann_ruelle_bound` (linking `Unification.DimensionEstimateLimit.logLogSlope_le_decade`) | **NAMED PREMISE** + **CONDITIONAL** | For unit-cube covers at diameters `1/10` and `1/2`, the dimension caps are `120` and `398` under `ops ≤ 10¹²⁰`, or `90` and `298` under `bits ≤ 10⁹⁰`. The cell or sample count must fit the respective budget. Slope caps of `240` and `180` also require at least two samples, a positive correlation sum at `r₁ > 0` and `r₂ ≥ 10 r₁`. |
| 19 | "Take `n` signs `X₁, …, Xₙ` drawn uniformly subject to `X₁ ⋯ Xₙ = Y` ... Every proper subset of the coordinates is independent of `Y` ... while the one matched readout, the product of all `n`, gives `Y` exactly." | §3.2 | `Unification.BitFromIt.InformationVsIdea.signParity`; `parity_proper_subset_balanced`; `parity_not_function_of_proper_subset` | **PROVED** | Exact bijection between `false`-parity and `true`-parity completions of any proper subset assignment; no function of a proper subset computes `signParity`, while `signParity` itself computes `Y`. |
| 20 | Distinct wholes share every single-party trace-level cut readout (no linear cut re-encoding recovers matrix multiplication from pointwise multiplication, even in entrywise real limits). | §3.2, §5 | `Unification.BitFromIt.InformationVsIdea.distinct_wholes_same_cuts`; `cut_readout_does_not_separate_wholes`; `whole_obstruction_survives_limits` (instantiating `Whole.cuts_do_not_fix_whole`, `Whole.witness_not_limit_of_simultaneous_diagonal`) | **PROVED** | Pure linear-algebraic and topological theorem over every field `K` (`n ≥ 2`) and over `ℝ` in the border-rank limit. |
| 21 | "An idea can exist in the absence of any human having it ... grounded in how the universe operates rather than a separate static realm" (not an argument against Platonism). | §1, §3.2, §3.4 | — | **THESIS** | Metaphysical stance on mathematical realism (naturalistic structural realism); not formalisable inside a formal proof assistant. |
| 22 | "The root of the difference is time. Where the timing of events among the parts of a system is causally significant and there is no central clock, the system is high-dimensional and relational ... A clocked system is abstract and measurable." | §1, §3.3 | `Unification.BitFromIt.TimeRoot.no_free_central_clock_1d`; `no_free_central_clock_4d`; `supplied_clock_breaks_boost`; `unclocked_entries_not_invariant`; `unclocked_invariants_are_cycles`; `clocked_law_is_partByPart`; `unclocked_triangle_carriesWhole`; `clocked_vs_unclocked_dichotomy`; `silent_change_between_ticks`; `time_root_bundle` | **PROVED-WEAKER** | Proves the relativistic no-global-clock theorems, shift-invariant cycle factorisation, the algebraic `PartByPart` vs. `CarriesWhole` dichotomy on pair-data laws, and silent change between ticks of a `RegisteredClock` (`Simultaneity`, `Clocks`, `QuantumClassical`, `Metatime`). Missing for the full slogan: general non-algebraic physical systems beyond these models. |
| 23 | Delay systems require the continuous history of even one delayed variable. | §3.3 | `Unification.BitFromIt.TimeRoot.DelayWindow`, `continuousDelayHistory_not_finite_dim` | **PROVED-WEAKER** | For `τ > 0`, the full space `C([-τ, 0], ℝ)` is infinite-dimensional. Taking this entire space as the domain of histories is a modelling assumption. |
| 24 | "For a mind to have an idea is for that structure to be realised as an attractor in the pattern of behaviour of a complex system ... That behaviour depends causally on the relative timing of events among the system's very many parts." | §3.3, §4.1 | `Unification.BitFromIt.TimeRoot.UnclockedMindPremise`; `unclocked_mind_not_closed_under_readout` | **NAMED PREMISE** + **CONDITIONAL** (+ **THESIS**) | `UnclockedMindPremise` enters timing sensitivity (`timing_sensitive`) as a named empirical premise; `unclocked_mind_not_closed_under_readout` is a direct contrapositive restatement of `timing_sensitive` (**CONDITIONAL** on `UnclockedMindPremise`). The cortical attractor theory of mind is **THESIS**. |
| 25 | "A proof is a gear train ... padding or stripping idle gears changes the train and not what it is coupled to ... Length is not dimension." | §3.4 | `Unification.BitFromIt.ProofIrrelevance.GearStep`; `GearTrain`; `padIdle`; `stripIdle`; `gearCertified_padIdle_iff`; `gearCertified_stripIdle_iff`; `length_padIdle_gt`; `length_stripIdle_lt`; `gear_train_kernel_invariance`; `exists_gearCertified_of_length_ge` | **DEFINITION** + **PROVED-WEAKER** | Defines the `GearTrain` list model and proves padding/stripping invariance and arbitrary length `≥ train.length` on that model. Missing: formalisation of actual Lean elaboration terms or proof-term syntax rather than tagged lists. |
| 26 | "Remove every mind, human or otherwise, and keep the artifacts together with any mechanical checker ... Certification still gets done ... Conveying the idea does not get done." | §3.4 | `Unification.BitFromIt.InformationVsIdea.LocalChecker.certify`; `CertificationVsDigestion.conveying_fails_without_readers` | **DEFINITION** + **ILLUSTRATION** | `LocalChecker.certify : ProofTrace Step → Bool` omits `Reader` by definition; `conveying_fails_without_readers` is `IsEmpty.false` on `[IsEmpty Reader]` (**ILLUSTRATION**, not a proved theorem about minds). |
| 27 | Extender reading of Gödel's first incompleteness theorem: no consistent effectively generated arithmetical system is complete, and whatever extends an extension chain is not a member of the chain it extends. | §3.4 (Dec. rev.) | `Unification.BitFromIt.IncompletenessExtender.FormalSystem`; `GodelIncompletenessHypothesis`; `godel_incomplete`; `godel_ascending_chain`; `no_member_extends_set_chain`; `no_member_extends_nat_chain`; `no_choice_extender_in_chain`; `no_chain_member_covers_chain` | **NAMED PREMISE** + **CONDITIONAL** (+ **THESIS**) | Strict-order non-membership (`no_member_extends_set_chain`, `no_member_extends_nat_chain`, `no_choice_extender_in_chain`) is unconditional; `godel_incomplete` and `godel_ascending_chain` are **CONDITIONAL** on `GodelIncompletenessHypothesis` (for independent external Lean 4 formalisations, not imported or pinned here, see `FormalizedFormalLogic/Foundation` and `hmonroe/lean4-logic2`). Identifying human mathematical extension with an unformalised meta-agent is **THESIS**. |
| 28 | Record unpredictability at thermal overflow and the interpretation of free will | §3.3–§3.4 | `Unification.BitFromIt.IncompletenessExtender.RecordUnpredictability`, `recordUnpredictability_of_two_continuations`, `thermal_overflow_record_unpredictable`, `no_self_record_from_premises`, `LiftBranch`, `FreeWillNotBindingPremise` | **CONDITIONAL** (record unpredictability) + **NAMED PREMISE** (free will = not binding) | Given a past and a thermal bath in the uniform-history model with `1 < card B < (card K)^T`, `thermal_overflow_record_unpredictable` exhibits a `RecordUnpredictability` instance for minimum-heat merge relations. The lift restriction remains a separate named premise. |
| 29 | "Shortness belongs to the cue ... A cue specifies the basin, which has positive volume, rather than the coordinates of the attractor inside it." | §1, §3.5 | `Unification.BitFromIt.CertificationVsDigestion.Cue`; `BasinReceiver`; `cue_nudge_enters_attractor`; `cue_effect_not_function_of_cue` | **DEFINITION** + **ILLUSTRATION** (+ **THESIS**) | Defines `Cue` and `BasinReceiver` without formalising positive measure of `basin`; `cue_nudge_enters_attractor` unpacks `basin_contracts` and `cue_effect_not_function_of_cue` illustrates receiver dependence. Cognitive interpretation is **THESIS**. |
| 30 | "The limiting case is a cue of no length at all. Between two people who are in step with each other, the choice not to say something can say everything." (Silence as limiting cue) | §3.5 | `Unification.BitFromIt.CertificationVsDigestion.silenceCue`; `silenceCue_length`; `silence_cue_zero_length_effective` | **ILLUSTRATION** (+ **THESIS**) | Exhibits a non-trivial toy `BasinReceiver` witness where the zero-length cue `[]` keeps a synchronised receiver in the attractor while every non-empty cue disturbs it out (and an unsynchronised receiver stays out). Human pragmatics is **THESIS**. |
| 31 | "Kolmogorov complexity ... effective complexity and logical depth ... are theories of strings ... They belong to the trace and to the cue." | §3.6 | `Unification.BitFromIt.InformationVsIdea.ProofTrace`; `CertificationVsDigestion.Cue`; `MeasurabilityHorizon.resolvable_dim_le` | **THESIS** | Conceptual scoping claim about the domain of algorithmic information theory (finite strings and finite-precision readouts vs. unclocked continuous dynamics); not a formal theorem. |
| 32 | "A functioning mind ... is a continuous system in which high-dimensional ideas interact with low-dimensional information. It processes information by means of ideas." | §4 | — | **THESIS** | Core philosophical definition of a mind in the paper's framework; empirical and conceptual, not formalisable as a type-theoretic theorem. |
| 33 | Mathematical thought is dissociated from language (Amalric & Dehaene 2016, 2019; Fedorenko et al. 2024); 39 bits/s (Coupé et al. 2019) is the rate of a transcript readout, not of thought. | §4.1 | — | **THESIS** | Empirical neuroscience interpretation and critique of confusing a transcript metric with cognitive dynamics; outside formal mathematics. |
| 34 | "The transformer is a clocked system ... abstract and measurable ... sits in the moderate-dimensional regime" unlocking verifiable exploration when tethered to a kernel. | §4.2 | `Unification.BitFromIt.TimeRoot.ClockedSystem`; `clocked_state_determines_trajectory`; `TransformerClockedPremise` | **DEFINITION** + **NAMED PREMISE** (+ **THESIS**) | `ClockedSystem` defines discrete tick iteration (`clocked_state_determines_trajectory` is deterministic `Function.iterate`); `TransformerClockedPremise` enters the moderate-D clocked-system characterisation as a named premise; the tripartite regime taxonomy is **THESIS**. |
| 35 | "A product `∏_{i=1}^n (1 + xᵢ)` expands into `2ⁿ` multilinear terms spanning every interaction order up to `n`, yet evaluates through `2n - 1` additions and multiplications." | §4.3 | `Unification.BitFromIt.InformationVsIdea.factored_product_expansion`; `factored_product_term_count`; `ArithExpr`; `factoredProductExpr`; `eval_factoredProductExpr`; `factoredProductExpr_addCount`; `factoredProductExpr_mulCount`; `factoredProductExpr_opCount`; `factored_product_expansion_and_ops` | **PROVED** | Exact commutative-ring identity, `Fintype.card (Finset (Fin n)) = 2 ^ n`, and explicit `ArithExpr` tree `factoredProductExpr n` evaluating to `∏ (1 + xᵢ)` in `n` additions and `n - 1` multiplications (`2n - 1` binary operations for `n ≥ 1`). |
| 36 | Whether a language model has ideas — or holds a "frozen form" of an idea — is explicitly left open. | §4.3, §8 | `Unification.BitFromIt.TimeRoot.TransformerClockedPremise` (deliberately omits any assertion on model ideas) | **THESIS** (explicitly open) | Open empirical/philosophical question; the formalisation intentionally asserts neither possession nor absence of ideas in clocked models. |
| 37 | Phase character representation of modular addition and the interpretation of digestion as resonance | §4.3 | `Unification.BitFromIt.GrokkingResonance.phaseChar`, `phaseChar_add`, `phaseChar_one_ne_one_of_ne_zero`, `phaseChar_norm`, `phaseChar_sub`, `cos_phaseAngle_add`, `sin_phaseAngle_add`, `phaseChar_sum_eq`, `resonanceScore`, `resonanceScore_trig_expand`, `resonanceScore_eq`, `resonanceScore_strict_max` | **PROVED-WEAKER** (+ **THESIS**) | For `n ≠ 0`, every character sends addition to multiplication. The fundamental character differs from `1` at every nonzero input, and every character sends `0` to `1`. The resonance score peaks uniquely at `c = a + b`. Training behaviour and the interpretation of digestion remain empirical or interpretive. |
| 38 | Computational reliabilism (Durán & Formanek 2018) delivers warrant for the proposition, not the idea; the description–realisation gap leaves the realiser undetermined by a closed formal registration. | §5 | `Unification.BitFromIt.InformationVsIdea.certified_trace_proves_existence`; `existence_does_not_fix_realisation`; `distinct_wholes_same_cuts`; `CertificationVsDigestion.digestion_not_function_of_trace` | **THESIS** (supported by **PROVED-WEAKER** structural parallels) | Algebraic cut non-determination (`distinct_wholes_same_cuts`) and non-uniqueness of specification realisers (`existence_does_not_fix_realisation`) are proved for their formal models; applying them to computational reliabilism and Bayesian modelling is **THESIS**. |
| 39 | Trace dependency statistics (Section 6): expected flatter-reuse corollary is withdrawn as unsupported; source-level counts miss 50%–65% of compiled dependencies and reflect the text and parser rather than the idea. | §6 | `Unification.BitFromIt.ProofIrrelevance.exists_gearCertified_of_length_ge`; `gear_train_kernel_invariance` | **THESIS** (empirical data; toy analogue in `GearTrain`) | Empirical corpus statistics on Lean repositories cannot be proved inside Lean; `GearTrain` provides only a toy list-model analogue. |
| 40 | Five Objections (§7.1 objective vs. sequential reader; §7.2 40-page compression; §7.3 testimony vs. transferable competence; §7.4 code model vs. ostensive-inferential cues; §7.5 LLM + kernel as telescope). | §7.1–§7.5 | `CertificationVsDigestion.digestion_not_function_of_trace`; `understanding_not_function_of_trace`; `digested_does_not_imply_understood`; `cue_effect_not_function_of_cue`; `ProofIrrelevance.length_stripIdle_lt` | **THESIS** (with toy-model **ILLUSTRATION**s) | The pragmatic and philosophical replies (including the telescope analogy and refutation conditions) are **THESIS**; the cited Lean declarations supply toy-model structural analogues only. |
| 41 | "What is needed is a pedagogical engine, one whose output is cues tuned to a reader and whose measure of success is that the reader comes to have the idea, where a prover's measure is that the kernel accepts." | Abstract, §7.5, §8 | `Unification.BitFromIt.CertificationVsDigestion.Prover`; `PedagogicalEngine`; `prover_success_does_not_entail_pedagogical_success` | **DEFINITION** + **ILLUSTRATION** (+ **THESIS**) | `Prover` and `PedagogicalEngine` define the two interfaces; `prover_success_does_not_entail_pedagogical_success` is a toy witness (`TwoReader`); building and validating a human pedagogical engine is an open engineering and empirical **THESIS**. |
| 42 | **L1 (Trace < Clocked):** Any map from finite proof traces `List (Fin k)` to a clocked state space `ℝᴺ` (`N ≥ 1`) has countable, meagre, Lebesgue-measure-zero range with dense complement and is not surjective, whatever the encoding. | Dimensionality Ladder (L1) | `Unification.BitFromIt.DimensionLadder.FiniteTrace`; `ClockedState`; `ClockedModel`; `L1_trace_lt_clocked`; `exists_trace_encoding_matching_clocked_readouts` | **PROVED** (on modelling premises) | Unconditional measure/category theorem for arbitrary maps `List (Fin k) → (Fin N → ℝ)` (`N ≥ 1`), with no continuity or linearity hypothesis on the encoding. Identifying mathematical proof structures with `List (Fin k)` and clocked models/LLMs with `ℝᴺ` are **modelling premises** (**THESIS**). |
| 43 | **L2 (Clocked < Unclocked):** In any infinite-dimensional real Banach space `E` — concretely both `ℓ²(ℕ, ℝ)` and the delay history space `C([-τ, 0], ℝ)` (`τ > 0`, proved infinite-dimensional via linear independence of monomials) — the states reachable from any continuous finite-parameter map `ℝᵖ → E` (or any countable union of such maps) are meagre with dense complement and non-surjective, and no linear map `E →ₗ[ℝ] ℝᴺ` is injective. | Dimensionality Ladder (L2) | `Unification.BitFromIt.DimensionLadder.DelayHistory`; `linearIndependent_monomialHistory`; `not_finiteDimensional_delayHistory`; `no_injective_linearMap_to_clocked`; `L2_clocked_lt_unclocked`; `L2_clocked_lt_l2`; `L2_clocked_lt_delayHistory` (reusing `FiniteLifts` T5) | **PROVED** (on modelling premises) | Unconditional functional-analysis theorem reusing `FiniteLifts.isMeagre_range_of_continuous_sigmaCompact` and `not_surjective_of_continuous_sigmaCompact`. Identifying LLMs with finite-parameter continuous maps and biological systems with infinite-dimensional Banach spaces are **modelling premises** (**THESIS**). **Literature caveat (not formalised):** global attractors of dissipative autonomous delay equations are finite-dimensional (Mallet-Paret 1976; Hale 1988); L2 is about state spaces and reachable sets, not attractor dimension, and whether a driven open biological system has a finite-dimensional attractor is not settled here. |
| 44 | Strict three-rung order and approximation of finite readouts | Dimension ladder | `DimensionLadder.metric_entropy_ladder`, `DimensionLadder.dimension_ladder_category`, `DimensionLadder.exists_trace_encoding_matching_clocked_readouts`, `FiniteLifts.finite_stage_matches_readouts` | **PROVED-WEAKER** | The strict order compares packing counts for sufficiently small positive `ε`. It requires bounded trace length, `k ≥ 2`, `N ≥ 1`, a region of `ℝᴺ` between closed balls of positive radii, and the specified compact cubes in `ℓ²` and `C(K, ℝ)` for infinite compact Hausdorff `K`. Category results are separate. A suitable trace encoding in `ℝᴺ` (`k, N ≥ 1`) and finite stages in `ℓ²` can each approximate any target on a finite family of continuous linear readouts to arbitrary positive tolerance. |

---

## Residue Table (`#print axioms` and Named Premises)

<!-- RESIDUE_TABLE_BEGIN -->
The counts cover the 200 declarations listed below from nine modules and the aggregator. The coupling and field modules fall outside this selection.

### Axiom Residue Summary

| Axiom profile | Count | Where `Classical.choice` enters (if used) |
| --- | ---: | --- |
| **None** (pure dependent type theory) | 23 | — |
| `[propext]` | 17 | — |
| `[propext, Quot.sound]` | 6 | — |
| `[Classical.choice]` | 1 | Dependent choice (`Classical.choose`) building the infinite Gödel chain in `godel_ascending_chain` |
| `[propext, Classical.choice, Quot.sound]` | 153 | Real/complex numbers (`ℝ`, `ℂ`), Lebesgue measure, Baire category / `ℓ²(ℕ, ℝ)` / `C([-τ, 0], ℝ)` functional analysis, `Fintype`/linear-algebra constructions, `Classical.em` in excluded-middle case splits, and `Unification.Premises.FW` / `Simultaneity` / `Clocks` / `QuantumClassical` / `Metatime` / `DimensionEstimateLimit` |
| **Total** | **200** | **46 without `Classical.choice` · 154 with `Classical.choice`** |

### Named Premises Summary

The following named parameters record assumptions used by the selected results.

| Named premise | Module | Theorems depending on it |
| --- | --- | --- |
| `SoundChecker` (checker soundness linking trace acceptance to `Claim`) | `InformationVsIdea` | `certified_trace_proves_existence`, `certified_trace_nonempty` |
| `LloydResourceBound` (Lloyd 2002: separate `ops ≤ 10¹²⁰` logical operations and `bits ≤ 10⁹⁰` storable bits, plus explicit cardinality bridge `card ≤ ops` or `card ≤ bits`) | `MeasurabilityHorizon` | `lloyd_ops_covering_dim_decade`, `lloyd_ops_covering_dim_bit`, `lloyd_ops_eckmann_ruelle_bound`, `lloyd_bits_covering_dim_decade`, `lloyd_bits_covering_dim_bit`, `lloyd_bits_eckmann_ruelle_bound` |
| `GodelIncompletenessHypothesis` (Gödel's First Incompleteness Theorem; see `FormalizedFormalLogic/Foundation` and `hmonroe/lean4-logic2` for independent external Lean 4 formalisations, not imported or pinned here) | `IncompletenessExtender` | `godel_incomplete`, `godel_ascending_chain` |
| `ThermalBath` / Second Law (via `Unification.Premises.FW`) | `IncompletenessExtender` | `thermal_overflow_record_unpredictable` (exhibits a `RecordUnpredictability` instance for minimum-heat merge relations when `1 < card B < (card K)^T`) |
| `FreeWillNotBindingPremise` (`branch ≠ LiftBranch.binding` in the lift trichotomy `binding / irremovableSingularity / noCompletedTop`) | `IncompletenessExtender` | Placeholder named premise only (no theorem derives it from record-unpredictability) |
| `UnclockedMindPremise` (causal sensitivity to relative timings not captured by instantaneous readout) | `TimeRoot` | `unclocked_mind_not_closed_under_readout` (direct contrapositive restatement of `timing_sensitive`) |
| `TransformerClockedPremise` (moderate-dimensional clocked system) | `TimeRoot` | Interface structure only (deliberately omits any assertion on model ideas) |
| `SuppliedCentralClock` / `ClockedSinglePartLaw` / `RegisteredClock` (from `Simultaneity`, `QuantumClassical`, `Metatime`) | `TimeRoot` | `supplied_clock_breaks_boost`, `clocked_law_is_partByPart`, `silent_change_between_ticks` |
| Finite traces, clocked states and infinite-dimensional real spaces | `DimensionLadder` | The interpretation of these spaces is a modelling premise. The category comparison uses continuous maps and completeness for dense complement. The packing comparison has the separate hypotheses in claim 44. |

### Selected per-theorem residue

| # | Theorem | Lean Axioms (`#print axioms`) | Uses `Classical.choice`? | Named Premises (`Prop` / structure inputs) |
| ---: | --- | --- | :---: | --- |
| 1 | `InformationVsIdea.LocalChecker.certify_eq_true_iff` | `[propext]` | No | None (pure) |
| 2 | `InformationVsIdea.certified_trace_proves_existence` | `[propext]` | No | `SoundChecker` |
| 3 | `InformationVsIdea.certified_trace_nonempty` | `[propext]` | No | `SoundChecker` |
| 4 | `InformationVsIdea.existence_does_not_fix_realisation` | *none* | No | None (pure) |
| 5 | `InformationVsIdea.distinct_wholes_same_cuts` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra) |
| 6 | `InformationVsIdea.cut_readout_does_not_separate_wholes` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra) |
| 7 | `InformationVsIdea.whole_obstruction_survives_limits` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis/algebra) |
| 8 | `InformationVsIdea.flipCoord_involutive` | `[propext, Quot.sound]` | No | None (pure) |
| 9 | `InformationVsIdea.flipCoord_eq_on_ne` | `[propext]` | No | None (pure) |
| 10 | `InformationVsIdea.signParity_flipCoord` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure combinatorics) |
| 11 | `InformationVsIdea.parity_proper_subset_balanced` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure combinatorics) |
| 12 | `InformationVsIdea.parity_not_function_of_proper_subset` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure combinatorics) |
| 13 | `InformationVsIdea.factored_product_expansion` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra) |
| 14 | `InformationVsIdea.factored_product_term_count` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure combinatorics) |
| 15 | `InformationVsIdea.eval_factoredProductExpr` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra) |
| 16 | `InformationVsIdea.factoredProductExpr_addCount` | `[propext, Quot.sound]` | No | None (pure combinatorics) |
| 17 | `InformationVsIdea.factoredProductExpr_mulCount` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure combinatorics) |
| 18 | `InformationVsIdea.factoredProductExpr_opCount` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure combinatorics) |
| 19 | `InformationVsIdea.factored_product_expansion_and_ops` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra/combinatorics) |
| 20 | `ProofIrrelevance.kernel_proof_irrelevance` | *none* | No | None (illustration, `rfl`) |
| 21 | `ProofIrrelevance.kernel_function_constant_on_proofs` | *none* | No | None (illustration, `rfl`) |
| 22 | `ProofIrrelevance.prop_subsingleton` | *none* | No | None (illustration, `rfl`) |
| 23 | `ProofIrrelevance.different_traces_same_kernel_certificate` | *none* | No | None (illustration, `rfl`) |
| 24 | `ProofIrrelevance.vacuous_layer_irrelevant` | *none* | No | None (illustration, `rfl`) |
| 25 | `ProofIrrelevance.transported_certificate_irrelevant` | *none* | No | None (illustration, `rfl`) |
| 26 | `ProofIrrelevance.classical_case_split_certifies_without_deciding` | `[propext, Classical.choice, Quot.sound]` | Yes | None (illustration, `Classical.em`) |
| 27 | `ProofIrrelevance.classical_case_split_eq_direct` | `[propext, Classical.choice, Quot.sound]` | Yes | None (illustration, `rfl`) |
| 28 | `ProofIrrelevance.filter_isWorking_idle_map` | `[propext]` | No | None (pure) |
| 29 | `ProofIrrelevance.workingSteps_padIdle` | `[propext]` | No | None (pure) |
| 30 | `ProofIrrelevance.workingSteps_stripIdle` | `[propext]` | No | None (pure) |
| 31 | `ProofIrrelevance.stripIdle_idempotent` | `[propext]` | No | None (pure) |
| 32 | `ProofIrrelevance.gearCertified_padIdle_iff` | `[propext]` | No | None (pure) |
| 33 | `ProofIrrelevance.gearCertified_stripIdle_iff` | `[propext]` | No | None (pure) |
| 34 | `ProofIrrelevance.length_padIdle_gt` | `[propext, Quot.sound]` | No | None (pure) |
| 35 | `ProofIrrelevance.length_eq_stripIdle_add_idleCount` | `[propext, Quot.sound]` | No | None (pure) |
| 36 | `ProofIrrelevance.length_stripIdle_lt` | `[propext, Quot.sound]` | No | None (pure) |
| 37 | `ProofIrrelevance.gear_train_kernel_invariance` | `[propext]` | No | None (pure / `rfl`) |
| 38 | `ProofIrrelevance.exists_gearCertified_of_length_ge` | `[propext, Quot.sound]` | No | None (pure, `GearTrain` model) |
| 39 | `CertificationVsDigestion.conveying_fails_without_readers` | *none* | No | None (illustration, `IsEmpty.false`) |
| 40 | `CertificationVsDigestion.digestion_not_function_of_trace` | *none* | No | None (pure) |
| 41 | `CertificationVsDigestion.understanding_not_function_of_trace` | *none* | No | None (pure) |
| 42 | `CertificationVsDigestion.exists_model_digestion_undetermined_by_trace` | `[propext]` | No | None (toy witness) |
| 43 | `CertificationVsDigestion.digested_does_not_imply_understood` | `[propext]` | No | None (constructor witness) |
| 44 | `CertificationVsDigestion.certified_three_epistemic_stages` | `[propext]` | No | None (constructor witness) |
| 45 | `CertificationVsDigestion.quadrant_four_cells_realised` | `[propext]` | No | None (constructor witness) |
| 46 | `CertificationVsDigestion.silenceCue_length` | *none* | No | None (definition `rfl`) |
| 47 | `CertificationVsDigestion.cue_nudge_enters_attractor` | *none* | No | `BasinReceiver` |
| 48 | `CertificationVsDigestion.cue_effect_not_function_of_cue` | *none* | No | `BasinReceiver` |
| 49 | `CertificationVsDigestion.silence_cue_zero_length_effective` | `[propext, Classical.choice, Quot.sound]` | Yes | None (non-trivial toy witness) |
| 50 | `CertificationVsDigestion.prover_success_does_not_entail_pedagogical_success` | `[propext]` | No | None (toy witness) |
| 51 | `MeasurabilityHorizon.relVolume_tendsto_zero` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 52 | `MeasurabilityHorizon.relVolume_strictAnti` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 53 | `MeasurabilityHorizon.volume_unitCube` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 54 | `MeasurabilityHorizon.volume_le_of_dist_le` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 55 | `MeasurabilityHorizon.covering_card_ge_inv_eps_pow` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 56 | `MeasurabilityHorizon.closedBall_covering_card_ge` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure metric/measure) |
| 57 | `MeasurabilityHorizon.unitBall_eq_pi` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure metric) |
| 58 | `MeasurabilityHorizon.volume_unitBall` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 59 | `MeasurabilityHorizon.unitBall_covering_card_ge_diam` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure metric/measure) |
| 60 | `MeasurabilityHorizon.unitBall_closedBall_covering_card_ge` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure metric/measure) |
| 61 | `MeasurabilityHorizon.resolvable_dim_le` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 62 | `MeasurabilityHorizon.cover_resolvable_dim_le` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure metric/measure) |
| 63 | `MeasurabilityHorizon.covering_diverges_with_dim` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 64 | `MeasurabilityHorizon.lloyd_ops_covering_dim_decade` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` + `F.card ≤ L.ops` |
| 65 | `MeasurabilityHorizon.lloyd_ops_covering_dim_bit` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` + `F.card ≤ L.ops` |
| 66 | `MeasurabilityHorizon.lloyd_ops_eckmann_ruelle_bound` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` + `s.card ≤ L.ops` |
| 67 | `MeasurabilityHorizon.lloyd_bits_covering_dim_decade` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` + `F.card ≤ L.bits` |
| 68 | `MeasurabilityHorizon.lloyd_bits_covering_dim_bit` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` + `F.card ≤ L.bits` |
| 69 | `MeasurabilityHorizon.lloyd_bits_eckmann_ruelle_bound` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` + `s.card ≤ L.bits` |
| 70 | `MeasurabilityHorizon.differential_entropy_scaling_surjective` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis, affine log shift only) |
| 71 | `GrokkingResonance.phaseAngle_comm` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 72 | `GrokkingResonance.phaseChar_comm` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 73 | `GrokkingResonance.phaseChar_zero` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 74 | `GrokkingResonance.phaseChar_norm` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 75 | `GrokkingResonance.phaseChar_re` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 76 | `GrokkingResonance.phaseChar_im` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 77 | `GrokkingResonance.phaseChar_add` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 78 | `GrokkingResonance.phaseChar_sub` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 79 | `GrokkingResonance.cos_phaseAngle_add` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 80 | `GrokkingResonance.sin_phaseAngle_add` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 81 | `GrokkingResonance.phaseChar_one_ne_one_of_ne_zero` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 82 | `GrokkingResonance.phaseChar_sum_eq` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 83 | `GrokkingResonance.resonanceScore_trig_expand` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 84 | `GrokkingResonance.resonanceScore_eq` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 85 | `GrokkingResonance.resonanceScore_strict_max` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 86 | `IncompletenessExtender.FormalSystem.strictExtends_irrefl` | *none* | No | None (pure) |
| 87 | `IncompletenessExtender.FormalSystem.strictExtends_trans` | *none* | No | None (pure) |
| 88 | `IncompletenessExtender.FormalSystem.strictExtends_asymm` | *none* | No | None (pure) |
| 89 | `IncompletenessExtender.FormalSystem.isStrictChain_lt` | *none* | No | None (pure) |
| 90 | `IncompletenessExtender.no_member_extends_set_chain` | *none* | No | None (pure order theory) |
| 91 | `IncompletenessExtender.no_member_extends_nat_chain` | *none* | No | None (pure order theory) |
| 92 | `IncompletenessExtender.no_choice_extender_in_chain` | *none* | No | None (pure order theory) |
| 93 | `IncompletenessExtender.no_chain_member_covers_chain` | *none* | No | None (pure) |
| 94 | `IncompletenessExtender.godel_incomplete` | *none* | No | `GodelIncompletenessHypothesis` |
| 95 | `IncompletenessExtender.godel_ascending_chain` | `[Classical.choice]` | Yes | `GodelIncompletenessHypothesis` |
| 96 | `IncompletenessExtender.thermal_overflow_record_unpredictable` | `[propext, Classical.choice, Quot.sound]` | Yes | `ThermalBath` (Second Law via `Unification.Premises.FW`) |
| 97 | `IncompletenessExtender.no_self_record_from_premises` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure counting via `Unification.Premises.FW`) |
| 98 | `TimeRoot.no_free_central_clock_1d` | `[propext, Classical.choice, Quot.sound]` | Yes | None (Einstein boosts via `Simultaneity`) |
| 99 | `TimeRoot.no_free_central_clock_4d` | `[propext, Classical.choice, Quot.sound]` | Yes | None (Einstein boosts via `Simultaneity`) |
| 100 | `TimeRoot.supplied_clock_breaks_boost` | `[propext, Classical.choice, Quot.sound]` | Yes | `SuppliedCentralClock` |
| 101 | `TimeRoot.unclocked_entries_not_invariant` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra via `Clocks`) |
| 102 | `TimeRoot.unclocked_invariants_are_cycles` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra via `Clocks`) |
| 103 | `TimeRoot.clocked_law_is_partByPart` | `[propext, Classical.choice, Quot.sound]` | Yes | `ClockedSinglePartLaw` |
| 104 | `TimeRoot.unclocked_triangle_carriesWhole` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra via `QuantumClassical`) |
| 105 | `TimeRoot.clocked_vs_unclocked_dichotomy` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra via `QuantumClassical`) |
| 106 | `TimeRoot.silent_change_between_ticks` | `[propext, Classical.choice, Quot.sound]` | Yes | `RegisteredClock` |
| 107 | `TimeRoot.continuousDelayHistory_not_finite_dim` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 108 | `TimeRoot.clocked_state_determines_trajectory` | `[propext]` | No | None (`ClockedSystem`) |
| 109 | `TimeRoot.unclocked_mind_not_closed_under_readout` | *none* | No | `UnclockedMindPremise` (restatement of `timing_sensitive`) |
| 110 | `TimeRoot.time_root_bundle` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle) |
| 111 | `BitFromIt.bit_from_it_core_bundle` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle) |
| 112 | `FiniteLifts.stdBasis_apply` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 113 | `FiniteLifts.stdBasis_apply_self` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 114 | `FiniteLifts.stdBasis_apply_ne` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 115 | `FiniteLifts.smul_stdBasis` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 116 | `FiniteLifts.finiteStage_mono` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 117 | `FiniteLifts.stdBasis_mem_finiteStage` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 118 | `FiniteLifts.finiteTrunc_mem_finiteStage` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 119 | `FiniteLifts.lp_sum_apply` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 120 | `FiniteLifts.finiteTrunc_apply` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 121 | `FiniteLifts.apply_eq_zero_of_mem_finiteStage` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 122 | `FiniteLifts.finiteLiftUnion_eq_span` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 123 | `FiniteLifts.finiteLiftUnion_eq_finitelySupported` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 124 | `FiniteLifts.linearIndependent_stdBasis` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 125 | `FiniteLifts.not_finiteDimensional_l2` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 126 | `FiniteLifts.finiteLiftTower_finiteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 127 | `FiniteLifts.stage_ne_top_of_infiniteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 128 | `FiniteLifts.finiteStage_ne_top` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 129 | `FiniteLifts.stdBasis_notMem_finiteStage` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 130 | `FiniteLifts.omega0_isSuccLimit` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure ordinal theory) |
| 131 | `FiniteLifts.omega0_not_isSucc` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure ordinal theory) |
| 132 | `FiniteLifts.natCast_ne_omega0` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure ordinal theory) |
| 133 | `FiniteLifts.T1_no_stage_is_whole` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle, T1) |
| 134 | `FiniteLifts.tendsto_finiteTrunc` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure `ℓ²`) |
| 135 | `FiniteLifts.dense_finiteLiftUnion` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 136 | `FiniteLifts.dense_finiteLiftSubmodule` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 137 | `FiniteLifts.dense_finitelySupported` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 138 | `FiniteLifts.exists_mem_matching_readouts_of_dense` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 139 | `FiniteLifts.finite_stage_matches_readouts_normed` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 140 | `FiniteLifts.finite_stage_matches_readouts` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 141 | `FiniteLifts.T2_indistinguishable` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle, T2) |
| 142 | `FiniteLifts.submodule_isNowhereDense_of_isClosed_ne_top` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 143 | `FiniteLifts.submodule_isNowhereDense_of_finiteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 144 | `FiniteLifts.isMeagre_iUnion_finiteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 145 | `FiniteLifts.finiteStage_isClosed` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 146 | `FiniteLifts.finiteStage_isNowhereDense` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 147 | `FiniteLifts.isMeagre_finiteLiftUnion` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 148 | `FiniteLifts.isMeagre_finiteLiftSubmodule` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 149 | `FiniteLifts.isMeagre_finitelySupported` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 150 | `FiniteLifts.dense_compl_finiteLiftUnion` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 151 | `FiniteLifts.finiteLiftUnion_ne_univ` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 152 | `FiniteLifts.no_countable_hamel_basis` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 153 | `FiniteLifts.not_countable_of_hamel_basis` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 154 | `FiniteLifts.aleph0_lt_rank_of_complete_infiniteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 155 | `FiniteLifts.l2_no_countable_hamel_basis` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 156 | `FiniteLifts.T3_almost_nowhere` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle, T3) |
| 157 | `FiniteLifts.T4_finite_lifts_headline` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle, T4) |
| 158 | `FiniteLifts.T4_finite_lifts_dense_yet_meagre` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle, T4) |
| 159 | `FiniteLifts.isCompact_isNowhereDense_of_infiniteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (Riesz lemma) |
| 160 | `FiniteLifts.isSigmaCompact_isMeagre_of_infiniteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 161 | `FiniteLifts.isMeagre_range_of_continuous_sigmaCompact` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 162 | `FiniteLifts.dense_compl_range_of_continuous_sigmaCompact` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 163 | `FiniteLifts.not_surjective_of_continuous_sigmaCompact` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 164 | `FiniteLifts.isCompact_isNowhereDense_l2` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 165 | `FiniteLifts.isMeagre_range_sigmaCompact_l2` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 166 | `FiniteLifts.isMeagre_range_fin_real_l2` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 167 | `FiniteLifts.isMeagre_range_euclidean_l2` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 168 | `FiniteLifts.isMeagre_iUnion_range_fin_real_l2` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 169 | `FiniteLifts.T5_finitely_parameterised_systems` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle, T5) |
| 170 | `DimensionLadder.countable_finiteTrace` | `[propext, Classical.choice, Quot.sound]` | Yes | None (`FiniteTrace` premise) |
| 171 | `DimensionLadder.clockedModel_trajectory_finiteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (ambient sequence space) |
| 172 | `DimensionLadder.clockedModel_trajectory_finrank` | `[propext, Classical.choice, Quot.sound]` | Yes | None (ambient sequence space) |
| 173 | `DimensionLadder.euclideanClocked_finiteDimensional` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 174 | `DimensionLadder.clockedModel_continuous_run` | `[propext, Classical.choice, Quot.sound]` | Yes | None (`ClockedModel` premise) |
| 175 | `DimensionLadder.isSigmaCompact_reachableFromParams` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure topology) |
| 176 | `DimensionLadder.infiniteDimensional_iff_no_linear_injection` | `[propext, Classical.choice, Quot.sound]` | Yes | None (all finite target widths) |
| 177 | `DimensionLadder.polynomial_eq_zero_of_vanishes_on_Icc` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra) |
| 178 | `DimensionLadder.linearIndependent_monomialHistory` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra/analysis) |
| 179 | `DimensionLadder.not_finiteDimensional_delayHistory` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 180 | `DimensionLadder.L2_not_cardinal` | `[propext, Classical.choice, Quot.sound]` | Yes | None (uncountable image in ℓ²) |
| 181 | `DimensionLadder.isNowhereDense_singleton_clocked` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure topology) |
| 182 | `DimensionLadder.isMeagre_of_countable_clocked` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 183 | `DimensionLadder.volume_eq_zero_of_countable_clocked` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 184 | `DimensionLadder.trace_range_countable` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure set theory) |
| 185 | `DimensionLadder.trace_range_isMeagre` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 186 | `DimensionLadder.trace_range_measure_zero` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 187 | `DimensionLadder.trace_not_surjective_clocked` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Baire category) |
| 188 | `DimensionLadder.L1_trace_lt_clocked` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure headline, L1) |
| 189 | `DimensionLadder.exists_trace_encoding_matching_clocked_readouts` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 190 | `DimensionLadder.clocked_param_range_isMeagre` | `[propext, Classical.choice, Quot.sound]` | Yes | None (reuses `FiniteLifts` T5) |
| 191 | `DimensionLadder.clocked_euclidean_range_isMeagre` | `[propext, Classical.choice, Quot.sound]` | Yes | None (reuses `FiniteLifts` T5) |
| 192 | `DimensionLadder.clocked_param_not_surjective` | `[propext, Classical.choice, Quot.sound]` | Yes | None (reuses `FiniteLifts` T5) |
| 193 | `DimensionLadder.clocked_run_range_isMeagre` | `[propext, Classical.choice, Quot.sound]` | Yes | None (reuses `FiniteLifts` T5) |
| 194 | `DimensionLadder.clocked_all_runs_iUnion_isMeagre` | `[propext, Classical.choice, Quot.sound]` | Yes | None (reuses `FiniteLifts` T5) |
| 195 | `DimensionLadder.no_injective_linearMap_to_clocked` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure linear algebra) |
| 196 | `DimensionLadder.L2_clocked_lt_unclocked` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure headline, L2) |
| 197 | `DimensionLadder.L2_clocked_lt_l2` | `[propext, Classical.choice, Quot.sound]` | Yes | None (L2 on `ℓ²(ℕ, ℝ)`) |
| 198 | `DimensionLadder.L2_clocked_lt_delayHistory` | `[propext, Classical.choice, Quot.sound]` | Yes | None (L2 on `C([-τ, 0], ℝ)`) |
| 199 | `DimensionLadder.dimension_ladder_category` | `[propext, Classical.choice, Quot.sound]` | Yes | None (category for ℓ² and positive delay) |
| 200 | `DimensionLadder.metric_entropy_ladder` | `[propext, Classical.choice, Quot.sound]` | Yes | None (packing bounds and strict order) |
<!-- RESIDUE_TABLE_END -->

---

