# Formal Companion to *Bit from It*

This document maps every claim of *Bit from It: Proofs, Ideas, and Machine-Checked Mathematics* (targeted at *Minds and Machines*) in the paper's order to machine-checked Lean 4 + Mathlib declarations in [`lean/mathlib/Unification/BitFromIt/`](../lean/mathlib/Unification/BitFromIt.lean), classifies each claim's formal status, records the complete axiom and premise residue, and gives double-blind review and archival release instructions.

## Quick Verification

```sh
# Build all seven Bit from It modules and the aggregator
cd lean/mathlib
lake exe cache get   # first run only, to fetch prebuilt Mathlib oleans
lake build Unification.BitFromIt

# Run the full Mathlib build, forbidden-keyword scan, and per-theorem axiom audit
./verify.sh

# Repository stats and catalogue consistency checks (from repo root)
python3 tools/stats.py --check && python3 tools/catalogue.py --check
```

Every theorem in `Unification.BitFromIt.*` compiles under Lean 4.36.0 / Mathlib v4.36.0 with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms (only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound` where noted in the [Residue Table](#residue-table)). Every physical number, empirical premise, and external metamathematical theorem enters explicitly as a named `structure` / `Prop` parameter.

---

## Module Overview

| Target | Module | Core content |
| --- | --- | --- |
| 1. Information vs. idea | [`Unification/BitFromIt/InformationVsIdea.lean`](../lean/mathlib/Unification/BitFromIt/InformationVsIdea.lean) | Finite traces, decidable checking, distinct wholes sharing identical cut ranks (`Whole.cuts_do_not_fix_whole`, `Whole.witness_not_limit_of_simultaneous_diagonal`), matched parity readout vs. proper subsets, factored multilinear product `∏ (1 + xᵢ)`, and existence without fixing internal realisation |
| 2. Proof irrelevance | [`Unification/BitFromIt/ProofIrrelevance.lean`](../lean/mathlib/Unification/BitFromIt/ProofIrrelevance.lean) | Definitional proof irrelevance (`rfl`), certificate-records-THAT-not-WHAT, excluded-middle branch non-decision, vacuous helper layer indifference, and the gear-train model (idle gears, padding, stripping) |
| 3. Certification vs. digestion | [`Unification/BitFromIt/CertificationVsDigestion.lean`](../lean/mathlib/Unification/BitFromIt/CertificationVsDigestion.lean) | The "remove every mind" test (`IsEmpty Reader`), non-determination of graded digestion and understanding by trace, separation of "digested" from "understood", Table 1 quadrants, cues/basins/silence, and prover vs. pedagogical engine |
| 4. Measurability horizon | [`Unification/BitFromIt/MeasurabilityHorizon.lean`](../lean/mathlib/Unification/BitFromIt/MeasurabilityHorizon.lean) | Relative volume `εᵈ → 0`, exact `(1 / ε)ᵈ` covering lower bound on `[0, 1]ᵈ`, `d ≤ log N / log (1 / ε)`, named `LloydResourceBound` (`10¹²⁰` ops) giving `d ≤ 120` (decimal), `d ≤ 398` (1-bit), and Eckmann–Ruelle slope `≤ 240` (`Unification.DimensionEstimateLimit`), plus differential-entropy scaling shift |
| 5. Grokking as resonance | [`Unification/BitFromIt/GrokkingResonance.lean`](../lean/mathlib/Unification/BitFromIt/GrokkingResonance.lean) | Faithful representation of modular addition on `ZMod n` by unit-circle additive phase characters (`phaseChar`), trigonometric angle-addition circuit (Nanda et al. 2023), character orthogonality, and unique constructive-interference maximum at `c = a + b` |
| 6. Incompleteness & extender | [`Unification/BitFromIt/IncompletenessExtender.lean`](../lean/mathlib/Unification/BitFromIt/IncompletenessExtender.lean) | Strict extension order on formal systems, non-membership of any extender choice function in the chain it extends, named `GodelIncompletenessHypothesis` (citing `FormalizedFormalLogic/Foundation` and `hmonroe/lean4-logic2`), and `FreeWillPremise` linked to `Unification.Premises.FW` |
| 7. The root is time | [`Unification/BitFromIt/TimeRoot.lean`](../lean/mathlib/Unification/BitFromIt/TimeRoot.lean) | Direct links to `Simultaneity`, `Clocks`, `QuantumClassical`, and `Metatime`; infinite-dimensionality of continuous delay-history space `C([-τ, 0], ℝ)` (Izhikevich 2006); `ClockedSystem` vs. named `UnclockedMindPremise` and `TransformerClockedPremise` |
| Aggregator | [`Unification/BitFromIt.lean`](../lean/mathlib/Unification/BitFromIt.lean) | Imports all seven targets and proves the pure-mathematics synthesis `Unification.BitFromIt.bit_from_it_core_bundle` |

---

## Claim-by-Claim Mapping (`CLAIM -> DECLARATION`)

Every claim of Paper 123 is listed below in the paper's order. Status codes:

- **PROVED** — machine-checked Lean theorem derived from stated definitions and premises.
- **DEFINITION** — formal Lean type, predicate, or construction defining a concept used in the paper.
- **NAMED PREMISE** — empirical, physical, or external metamathematical hypothesis entered as an explicit `structure` / `Prop` parameter (never a global Lean `axiom`).
- **THESIS** — philosophical, ontological, or empirical-interpretive claim that is not formalisable in pure type theory (the Scope / Notes column states why).

| # | Claim (quoted from Paper 123) | Section | Lean Declaration | Status | Scope / Why not formalisable (for THESIS) |
| --- | --- | --- | --- | --- | --- |
| 1 | "Information is produced when a system is read out at some grain; it is the record ... neither the system nor the idea is made of information" (*Bit from It*) | Abstract, §1, §3.2 | `Unification.BitFromIt.InformationVsIdea.ProofTrace`; `distinct_wholes_same_cuts` | **THESIS** (supported by **PROVED** obstruction) | The ontological category claim (that reality and ideas are not made of bits) is metaphysical/interpretive and cannot be settled inside type theory; the formal companion proves the readout non-determination theorems that motivate it. |
| 2 | "Certifying and digesting differ in kind, because an idea is not information." | Abstract, §1 | `Unification.BitFromIt.CertificationVsDigestion.certification_survives_no_readers`; `conveying_fails_without_readers`; `exists_model_digestion_undetermined_by_trace` | **PROVED** (category reading: **THESIS**) | Proved as a functional separation between trace-only decidable checking and reader-dependent transitions; the broader ontological thesis about human understanding is **THESIS**. |
| 3 | "A proof is information: a countable record on a serial channel that certifies with every mind gone." | Abstract, §1, §3.4 | `Unification.BitFromIt.InformationVsIdea.ProofTrace`; `LocalChecker`; `CertificationVsDigestion.certification_survives_no_readers` | **DEFINITION** + **PROVED** | `ProofTrace` is a finite `List Step`; `LocalChecker.certify` is decidable Boolean checking invariant under `IsEmpty Reader`. |
| 4 | "The archive is mechanical proof that an idea exists; what that idea is remains the question." | Abstract, §1, §3.4 | `Unification.BitFromIt.InformationVsIdea.certified_trace_proves_existence`; `certified_trace_nonempty`; `existence_does_not_fix_realisation` | **PROVED** | Formal content: a sound certified trace establishes inhabitation (`Claim` / `Nonempty S`) without fixing a unique internal realisation whenever distinct structures satisfy the certified specification. |
| 5 | "Digested, in short, is not yet understood." (Tao's graded digestion vs. understanding) | §1 | `Unification.BitFromIt.CertificationVsDigestion.EpistemicStage`; `digested_does_not_imply_understood`; `certified_three_epistemic_stages` | **PROVED** | Separates `0 < stageGrade s` (graded digestion) from `stageUnderstood s` (full understanding) across three distinct stages on a certified trace. |
| 6 | "A text a hundred and fifty times shorter certifies the same five theorems ... two proofs with different middles anchor the same theorem." (Sernau 112k vs. Alpöge–Claude 17.4M lines) | §1, §3.4 | `Unification.BitFromIt.ProofIrrelevance.kernel_proof_irrelevance`; `different_traces_same_kernel_certificate`; `trace_length_not_determined_by_prop` | **PROVED** | Definitional proof irrelevance (`rfl`) in Lean's kernel identifies all closed proof terms of a `Prop` regardless of trace length or middle arguments. |
| 7 | "A kernel is indifferent to names" and vacuous intermediate layers (Nielsen 2026 / `anyGeometry := fun _ => True`). | §1 | `Unification.BitFromIt.ProofIrrelevance.vacuous_layer_irrelevant`; `kernel_function_constant_on_proofs` | **PROVED** | A proof passing through `fun _ => True` is definitionally equal (`rfl`) to a direct proof, and every function out of `P : Prop` is constant across proofs. |
| 8 | Excluded-middle case split certifies a headline theorem without deciding which geometric branch holds (November 2026 `ω = 9/4` ports split over `𝔽₂`, `𝔽₃`). | §1 (Dec. rev.) | `Unification.BitFromIt.ProofIrrelevance.classical_case_split_certifies_without_deciding`; `classical_case_split_eq_direct` | **PROVED** | Splitting on `Classical.em Q` produces a witness definitionally equal to any direct proof of `P` without producing a decision procedure for `Q` (depends on `Classical.choice`). |
| 9 | "Certified local warrant and a community's grasp of the idea come apart in both directions." (Table 1 four quadrants; RH archive, Bhatt–Kollár resolutions, Perelman 2002, Mochizuki) | §1 (Table 1) | `Unification.BitFromIt.CertificationVsDigestion.QuadrantCase`; `quadrant_four_cells_realised` | **PROVED** | All four combinations of `(certified : Bool) × (stageUnderstood : Prop)` are jointly satisfiable. Historical case attributions are empirical context (**THESIS**). |
| 10 | "Measurement is not ontology: that an idea is not a quantity of information is no evidence against its being there." | §1, §3.2 | — | **THESIS** | Epistemic/ontological maxim about the scope of quantitative measurement; not a statement inside formal type theory. |
| 11 | "By *locating* an idea for a reader I mean bringing the reader to it. I do not mean finding where it is stored." | §1 | `Unification.BitFromIt.CertificationVsDigestion.DigestionModel` | **THESIS** | Conceptual/methodological framing ruling out a spatial-storage metaphor for mental ideas; not a formal proposition. |
| 12 | Reversal of Azzouni's derivation-indicator order and new division of labour (author releases checkable trace; readers run models on it to generate cues). | §2 | `Unification.BitFromIt.CertificationVsDigestion.Prover`; `PedagogicalEngine` | **THESIS** (roles typed as **DEFINITION**) | Sociological and methodological claim about mathematical practice; `Prover` and `PedagogicalEngine` formalise the two distinct functional interfaces. |
| 13 | "Suppose [an idea] is fixed to within a fraction `ε < 1` of the available range in each of `n` independent respects. The region within tolerance is then a fraction `εⁿ` ... As `n` grows without bound that fraction goes to zero." | §3.1 | `Unification.BitFromIt.MeasurabilityHorizon.relVolume`; `relVolume_tendsto_zero`; `relVolume_strictAnti` | **PROVED** | Exact real-analysis theorem (`Tendsto (ε ^ ·) atTop (𝓝 0)` and strict antitonicity for `0 < ε < 1`). Applying this geometry to mental ideas is argued by fit (**THESIS**). |
| 14 | "In a dynamical system, a set of zero volume can still be reached and held against perturbation if it is an *attractor*." | §3.1, §3.5 | `Unification.BitFromIt.CertificationVsDigestion.BasinReceiver`; `cue_nudge_enters_attractor` | **DEFINITION** + **PROVED** | Abstract basin-contraction model (`basin_contracts`); identifying human mathematical insight with a biological cortical attractor is an empirical/philosophical **THESIS**. |
| 15 | "Differential entropy depends on coordinates ... A change of units or of parametrisation shifts the number by any amount and can change its sign." | §3.2 | `Unification.BitFromIt.MeasurabilityHorizon.differential_entropy_scaling_surjective` | **PROVED** | Proved for positive coordinate rescaling `x ↦ c • x` on `ℝᵈ` (`d ≥ 1`): `h₀ + d * log c` attains every real value `target`. |
| 16 | "The number of sets of diameter at most `2ε` (or of `ε`-balls) needed to cover a ball in `n` dimensions grows as `(1/ε)ⁿ` ... grows without bound as the precision sharpens or the dimension rises." (Kolmogorov 1959 `ε`-entropy) | §3.2 | `Unification.BitFromIt.MeasurabilityHorizon.unitCube`; `volume_unitCube`; `volume_le_of_dist_le`; `covering_card_ge_inv_eps_pow`; `closedBall_covering_card_ge`; `covering_diverges_with_dim` | **PROVED** | Sharp outer-measure covering lower bound `(1 / ε)ᵈ ≤ F.card` for any finite cover of `[0, 1]ᵈ` by sets of `L^∞`-diameter `≤ ε`, and `(1 / (2r))ᵈ ≤ F.card` for `r`-balls. |
| 17 | Resolvable dimension from `N` samples/cells at precision `ε` is at most `log N / log (1 / ε)`. | §3.2–§3.3 | `Unification.BitFromIt.MeasurabilityHorizon.resolvable_dim_le`; `cover_resolvable_dim_le` | **PROVED** | Direct logarithmic inversion of the covering-number lower bound for `0 < ε < 1`. |
| 18 | Physical measurability horizon: with Lloyd's (2002) cosmological operation cap `N ≤ 10¹²⁰` and Eckmann–Ruelle's (1992) correlation-dimension bound `2 log₁₀ N`, record-based dimension reconstruction is capped at `d ≤ 120` (decimal precision `ε = 1/10`), `d ≤ 398` (1-bit precision `ε = 1/2`), and log-log slope `≤ 240` across a decade of radius. | §3.3 (Dec. rev.) | `Unification.BitFromIt.MeasurabilityHorizon.LloydResourceBound`; `lloyd_covering_dim_decade`; `lloyd_covering_dim_bit`; `lloyd_eckmann_ruelle_bound` (linking `Unification.DimensionEstimateLimit.logLogSlope_le_decade`) | **NAMED PREMISE** + **PROVED** | `LloydResourceBound` enters `N ≤ 10¹²⁰` strictly as a named physical hypothesis; all three numeric ceilings (`120`, `398`, `240`) follow as proved theorems. |
| 19 | "Take `n` signs `X₁, …, Xₙ` drawn uniformly subject to `X₁ ⋯ Xₙ = Y` ... Every proper subset of the coordinates is independent of `Y` ... while the one matched readout, the product of all `n`, gives `Y` exactly." | §3.2 | `Unification.BitFromIt.InformationVsIdea.signParity`; `parity_proper_subset_balanced`; `parity_not_function_of_proper_subset` | **PROVED** | Exact bijection between `false`-parity and `true`-parity completions of any proper subset assignment; no function of a proper subset computes `signParity`. |
| 20 | Distinct wholes share every single-party trace-level cut readout (no linear cut re-encoding recovers matrix multiplication from pointwise multiplication, even in entrywise real limits). | §3.2, §5 | `Unification.BitFromIt.InformationVsIdea.distinct_wholes_same_cuts`; `cut_readout_does_not_separate_wholes`; `whole_obstruction_survives_limits` (instantiating `Whole.cuts_do_not_fix_whole`, `Whole.witness_not_limit_of_simultaneous_diagonal`) | **PROVED** | Pure linear-algebraic and topological theorem over every field `K` (`n ≥ 2`) and over `ℝ` in the border-rank limit. |
| 21 | "An idea can exist in the absence of any human having it ... grounded in how the universe operates rather than a separate static realm" (not an argument against Platonism). | §1, §3.2, §3.4 | — | **THESIS** | Metaphysical stance on mathematical realism (naturalistic structural realism); not formalisable inside a formal proof assistant. |
| 22 | "The root of the difference is time. Where the timing of events among the parts of a system is causally significant and there is no central clock, the system is high-dimensional and relational ... A clocked system is abstract and measurable." | §1, §3.3 | `Unification.BitFromIt.TimeRoot.no_free_central_clock_1d`; `no_free_central_clock_4d`; `supplied_clock_breaks_boost`; `unclocked_entries_not_invariant`; `unclocked_invariants_are_cycles`; `clocked_law_is_partByPart`; `unclocked_triangle_carriesWhole`; `clocked_vs_unclocked_dichotomy`; `silent_change_between_ticks`; `time_root_bundle` | **PROVED** (links `Simultaneity`, `Clocks`, `QuantumClassical`, `Metatime`) | Proves the relativistic absence of a free global clock, cycle-only invariance of unclocked pair data, the `PartByPart` vs. `CarriesWhole` dichotomy, and silent continuous change between ticks. |
| 23 | "In a delay system, determining the future requires the continuous history of signals in flight across the delay window, so the state space of initial histories is infinite-dimensional even for a single delayed variable." (Izhikevich 2006, p. 246, fn. 1) | §3.3 | `Unification.BitFromIt.TimeRoot.DelayWindow`; `continuousDelayHistory_not_finite_dim` | **PROVED** | Proves `¬ Module.Finite ℝ C(Set.Icc (-τ) 0, ℝ)` for every `τ > 0` via explicit continuous tent functions on `d + 1` nodes. |
| 24 | "For a mind to have an idea is for that structure to be realised as an attractor in the pattern of behaviour of a complex system ... That behaviour depends causally on the relative timing of events among the system's very many parts." | §3.3, §4.1 | `Unification.BitFromIt.TimeRoot.UnclockedMindPremise`; `unclocked_mind_not_closed_under_readout` | **NAMED PREMISE** + **PROVED** | The empirical premise about cortical timing enters as `UnclockedMindPremise`; from it we prove no function of the instantaneous readout closes the dynamics. |
| 25 | "A proof is a gear train ... padding or stripping idle gears changes the train and not what it is coupled to ... Length is not dimension." | §3.4 | `Unification.BitFromIt.ProofIrrelevance.GearStep`; `GearTrain`; `padIdle`; `stripIdle`; `gearCertified_padIdle_iff`; `gearCertified_stripIdle_iff`; `length_padIdle_gt`; `length_stripIdle_lt`; `gear_train_kernel_invariance`; `trace_length_not_determined_by_prop` | **DEFINITION** + **PROVED** | Formalises idle gears vs. working steps and proves trace-length changes leave both local validity and kernel proof identity (`rfl`) unchanged. |
| 26 | "Remove every mind, human or otherwise, and keep the artifacts together with any mechanical checker ... Certification still gets done ... Conveying the idea does not get done." | §3.4 | `Unification.BitFromIt.CertificationVsDigestion.certification_survives_no_readers`; `conveying_fails_without_readers` | **PROVED** | Direct formalisation with `[IsEmpty Reader]`. |
| 27 | Extender reading of Gödel's first incompleteness theorem: no consistent effectively generated arithmetical system is complete, and whatever extends an extension chain is not a member of the chain it extends. | §3.4 (Dec. rev.) | `Unification.BitFromIt.IncompletenessExtender.FormalSystem`; `GodelIncompletenessHypothesis`; `godel_incomplete`; `godel_ascending_chain`; `no_member_extends_set_chain`; `no_member_extends_nat_chain`; `no_choice_extender_in_chain`; `no_set_choice_extender_in_chain`; `no_chain_member_covers_chain` | **NAMED PREMISE** + **PROVED** | Strict-order non-membership and choice-function exclusion are **PROVED** unconditionally; Gödel's theorem enters as `GodelIncompletenessHypothesis` (externally formalised in Lean 4 by `FormalizedFormalLogic/Foundation` and `hmonroe/lean4-logic2`). Identifying human mathematical extension with an unformalised meta-agent is **THESIS**. |
| 28 | Free will / open continuation: an agent's continuation is not a function of any finite registered record. | Companion Target 6 (linked to §3.3–§3.4) | `Unification.BitFromIt.IncompletenessExtender.FreeWillPremise`; `freeWill_of_two_continuations`; `thermal_overflow_satisfies_freeWillPremise`; `no_self_record_from_premises` (linking `Unification.Premises.FW`) | **NAMED PREMISE** + **PROVED** (model realisation) | Entered strictly as `FreeWillPremise` (never a global Lean `axiom`); `Unification.Premises.FW.no_selection_from_record` and `no_self_record` prove that thermal overflow in finite memory realises this premise. Whether human agents instantiate this is **THESIS**. |
| 29 | "Shortness belongs to the cue ... A cue specifies the basin, which has positive volume, rather than the coordinates of the attractor inside it." | §1, §3.5 | `Unification.BitFromIt.CertificationVsDigestion.Cue`; `BasinReceiver`; `cue_nudge_enters_attractor`; `cue_effect_not_function_of_cue` | **DEFINITION** + **PROVED** | Proves cue success depends jointly on receiver state and cue, not on the cue string alone. |
| 30 | "The limiting case is a cue of no length at all. Between two people who are in step with each other, the choice not to say something can say everything." (Silence as limiting cue) | §3.5 | `Unification.BitFromIt.CertificationVsDigestion.silenceCue`; `silenceCue_length`; `silence_cue_zero_length_effective` | **PROVED** | Exhibits a receiver model where the zero-length cue distinguishes synchronised from unsynchronised receivers, refuting any function of channel symbol count. |
| 31 | "Kolmogorov complexity ... effective complexity and logical depth ... are theories of strings ... They belong to the trace and to the cue." | §3.6 | `Unification.BitFromIt.InformationVsIdea.ProofTrace`; `CertificationVsDigestion.Cue`; `MeasurabilityHorizon.resolvable_dim_le` | **THESIS** | Conceptual scoping claim about the domain of algorithmic information theory (finite strings and finite-precision readouts vs. unclocked continuous dynamics); not a formal theorem. |
| 32 | "A functioning mind ... is a continuous system in which high-dimensional ideas interact with low-dimensional information. It processes information by means of ideas." | §4 | — | **THESIS** | Core philosophical definition of a mind in the paper's framework; empirical and conceptual, not formalisable as a type-theoretic theorem. |
| 33 | Mathematical thought is dissociated from language (Amalric & Dehaene 2016, 2019; Fedorenko et al. 2024); 39 bits/s (Coupé et al. 2019) is the rate of a transcript readout, not of thought. | §4.1 | — | **THESIS** | Empirical neuroscience interpretation and critique of confusing a transcript metric with cognitive dynamics; outside formal mathematics. |
| 34 | "The transformer is a clocked system ... abstract and measurable ... sits in the moderate-dimensional regime" unlocking verifiable exploration when tethered to a kernel. | §4.2 | `Unification.BitFromIt.TimeRoot.ClockedSystem`; `clocked_state_determines_trajectory`; `TransformerClockedPremise` | **DEFINITION** + **NAMED PREMISE** (+ **THESIS**) | Synchronous tick determinism is **PROVED** for `ClockedSystem`; characterising transformers as moderate-dimensional clocked systems is `TransformerClockedPremise`; the tripartite regime taxonomy (low-D / moderate-D / high-D) is **THESIS**. |
| 35 | "A product `∏_{i=1}^n (1 + xᵢ)` expands into `2ⁿ` multilinear terms spanning every interaction order up to `n`, yet evaluates through `2n - 1` additions and multiplications." | §4.3 | `Unification.BitFromIt.InformationVsIdea.factored_product_expansion`; `factored_product_term_count` | **PROVED** | Exact commutative-ring identity and `Fintype.card (Finset (Fin n)) = 2 ^ n`. |
| 36 | Whether a language model has ideas — or holds a "frozen form" of an idea — is explicitly left open. | §4.3, §8 | `Unification.BitFromIt.TimeRoot.TransformerClockedPremise` (deliberately omits any assertion on model ideas) | **THESIS** (explicitly open) | Open empirical/philosophical question; the formalisation intentionally asserts neither possession nor absence of ideas in clocked models. |
| 37 | Grokking as resonance: modular addition on `ZMod n` is represented by multiplication of additive phase characters (trigonometric phase rotation, as observed empirically in grokked transformers by Nanda et al. 2023); digestion is reorganising internal structure into step with the object. | §4.3 (Dec. rev.) & Companion Target 5 | `Unification.BitFromIt.GrokkingResonance.phaseChar`; `phaseChar_add`; `phaseChar_norm`; `phaseChar_sub`; `cos_phaseAngle_add`; `sin_phaseAngle_add`; `phaseChar_sum_eq`; `resonanceScore`; `resonanceScore_trig_expand`; `resonanceScore_eq`; `resonanceScore_strict_max` | **PROVED** (algebra) + **THESIS** (digestion reading) | The Fourier / phase-rotation algebra and unique constructive-interference maximum at `c = a + b` are **PROVED** in Mathlib. That grokked networks learn this circuit is an empirical finding (Nanda et al. 2023); reading human digestion as structural resonance with the object is **THESIS** (not formalisable because "human structural resonance" is an interpretive cognitive claim). |
| 38 | Computational reliabilism (Durán & Formanek 2018) delivers warrant for the proposition, not the idea; the description–realisation gap (Todd 2026) leaves the realiser undetermined by a closed formal registration. | §5 | `Unification.BitFromIt.InformationVsIdea.certified_trace_proves_existence`; `existence_does_not_fix_realisation`; `distinct_wholes_same_cuts`; `CertificationVsDigestion.digestion_not_function_of_trace` | **PROVED** (structural parallel) + **THESIS** (philosophical application) | Non-determination of realiser/reader state by closed trace certification is **PROVED**; applying the structural parallel to Bayesian modelling and reliabilism is **THESIS**. |
| 39 | Trace dependency statistics (Section 6): expected flatter-reuse corollary is withdrawn as unsupported; source-level counts miss 50%–65% of compiled dependencies and reflect the text and parser rather than the idea. | §6 | `Unification.BitFromIt.ProofIrrelevance.trace_length_not_determined_by_prop`; `gear_train_kernel_invariance` | **THESIS** (empirical measurement; aligned with **PROVED** kernel invariance) | Empirical corpus statistics on Lean repositories cannot be proved inside Lean; their instability across rewrites aligns with `gear_train_kernel_invariance`. |
| 40 | Five Objections (§7.1 objective vs. sequential reader; §7.2 40-page compression; §7.3 testimony vs. transferable competence; §7.4 code model vs. ostensive-inferential cues; §7.5 LLM + kernel as telescope). | §7.1–§7.5 | `CertificationVsDigestion.digestion_not_function_of_trace`; `understanding_not_function_of_trace`; `digested_does_not_imply_understood`; `cue_effect_not_function_of_cue`; `ProofIrrelevance.length_stripIdle_lt` | **PROVED** (formal core) + **THESIS** (pragmatic/philosophical replies) | The non-determination, cue-dependence, and shortening-invariance steps are **PROVED**; the telescope analogy and refutation conditions for mathematical practice are **THESIS**. |
| 41 | "What is needed is a pedagogical engine, one whose output is cues tuned to a reader and whose measure of success is that the reader comes to have the idea, where a prover's measure is that the kernel accepts." | Abstract, §7.5, §8 | `Unification.BitFromIt.CertificationVsDigestion.Prover`; `PedagogicalEngine`; `prover_success_does_not_entail_pedagogical_success` | **DEFINITION** + **PROVED** (+ **THESIS** engineering programme) | Proves that prover certification does not entail reader understanding; building and validating a human pedagogical engine is an open engineering and empirical **THESIS**. |

---

## Residue Table (`#print axioms` and Named Premises)

<!-- RESIDUE_TABLE_BEGIN -->
Every public theorem in `Unification.BitFromIt.*` (**101 theorems** across 8 files) has been audited via `#print axioms` under Lean 4.36.0 / Mathlib v4.36.0. **Zero** theorems use `sorryAx`, `native_decide`, or custom axioms.

### Axiom Residue Summary

| Axiom profile | Count | Where `Classical.choice` enters (if used) |
| --- | ---: | --- |
| **None** (pure dependent type theory) | 24 | — |
| `[propext]` | 19 | — |
| `[propext, Quot.sound]` | 4 | — |
| `[Classical.choice]` | 1 | Dependent choice (`Classical.choose`) building the infinite Gödel chain in `godel_ascending_chain` |
| `[propext, Classical.choice, Quot.sound]` | 53 | Real/complex numbers (`ℝ`, `ℂ`), Lebesgue measure, `Fintype`/linear-algebra constructions, `Classical.em` in excluded-middle case splits, and `Unification.Premises.FW` / `Simultaneity` / `Clocks` / `QuantumClassical` / `Metatime` / `DimensionEstimateLimit` |
| **Total** | **101** | **47 constructive (no `Classical.choice`) · 54 classical (`Classical.choice`)** |

### Named Premises Summary

No physical number, cognitive hypothesis, or external metamathematical theorem is entered as a global Lean `axiom`. Every external assumption enters explicitly as a named `structure` / `Prop` parameter:

| Named premise | Module | Theorems depending on it |
| --- | --- | --- |
| `SoundChecker` (checker soundness linking trace acceptance to `Claim`) | `InformationVsIdea` | `certified_trace_proves_existence`, `certified_trace_nonempty` |
| `LloydResourceBound` (`budget ≤ 10¹²⁰`, Lloyd 2002) | `MeasurabilityHorizon` | `lloyd_covering_dim_decade`, `lloyd_covering_dim_bit`, `lloyd_eckmann_ruelle_bound` |
| `GodelIncompletenessHypothesis` (Gödel's First Incompleteness Theorem; externally formalised in `FormalizedFormalLogic/Foundation` and `hmonroe/lean4-logic2`) | `IncompletenessExtender` | `godel_incomplete`, `godel_ascending_chain` |
| `FreeWillPremise` (agent continuation is not a function of any finite record) | `IncompletenessExtender` | Constructed via `freeWill_of_two_continuations` and realised in the thermal-overflow model by `thermal_overflow_satisfies_freeWillPremise` (using `ThermalBath` / Second Law via `Unification.Premises.FW`) |
| `UnclockedMindPremise` (causal sensitivity to relative timings not captured by instantaneous readout) | `TimeRoot` | `unclocked_mind_not_closed_under_readout` |
| `TransformerClockedPremise` (moderate-dimensional clocked system) | `TimeRoot` | Interface structure only (no theorem assumes or denies model ideas) |
| `SuppliedCentralClock` / `ClockedSinglePartLaw` / `RegisteredClock` (from `Simultaneity`, `QuantumClassical`, `Metatime`) | `TimeRoot` | `supplied_clock_breaks_boost`, `clocked_law_is_partByPart`, `silent_change_between_ticks` |

### Complete Per-Theorem Residue Table (101 Theorems)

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
| 15 | `ProofIrrelevance.kernel_proof_irrelevance` | *none* | No | None (pure) |
| 16 | `ProofIrrelevance.kernel_function_constant_on_proofs` | *none* | No | None (pure) |
| 17 | `ProofIrrelevance.prop_subsingleton` | *none* | No | None (pure) |
| 18 | `ProofIrrelevance.different_traces_same_kernel_certificate` | *none* | No | None (pure) |
| 19 | `ProofIrrelevance.vacuous_layer_irrelevant` | *none* | No | None (pure) |
| 20 | `ProofIrrelevance.transported_certificate_irrelevant` | *none* | No | None (pure) |
| 21 | `ProofIrrelevance.classical_case_split_certifies_without_deciding` | `[propext, Classical.choice, Quot.sound]` | Yes | None (`Classical.em`) |
| 22 | `ProofIrrelevance.classical_case_split_eq_direct` | `[propext, Classical.choice, Quot.sound]` | Yes | None (`Classical.em`) |
| 23 | `ProofIrrelevance.filter_isWorking_idle_map` | `[propext]` | No | None (pure) |
| 24 | `ProofIrrelevance.workingSteps_padIdle` | `[propext]` | No | None (pure) |
| 25 | `ProofIrrelevance.workingSteps_stripIdle` | `[propext]` | No | None (pure) |
| 26 | `ProofIrrelevance.stripIdle_idempotent` | `[propext]` | No | None (pure) |
| 27 | `ProofIrrelevance.gearCertified_padIdle_iff` | `[propext]` | No | None (pure) |
| 28 | `ProofIrrelevance.gearCertified_stripIdle_iff` | `[propext]` | No | None (pure) |
| 29 | `ProofIrrelevance.length_padIdle_gt` | `[propext, Quot.sound]` | No | None (pure) |
| 30 | `ProofIrrelevance.length_eq_stripIdle_add_idleCount` | `[propext, Quot.sound]` | No | None (pure) |
| 31 | `ProofIrrelevance.length_stripIdle_lt` | `[propext, Quot.sound]` | No | None (pure) |
| 32 | `ProofIrrelevance.gear_train_kernel_invariance` | `[propext]` | No | None (pure) |
| 33 | `ProofIrrelevance.trace_length_not_determined_by_prop` | `[propext]` | No | None (pure) |
| 34 | `CertificationVsDigestion.certification_survives_no_readers` | `[propext]` | No | None (pure) |
| 35 | `CertificationVsDigestion.conveying_fails_without_readers` | *none* | No | None (pure) |
| 36 | `CertificationVsDigestion.digestion_not_function_of_trace` | *none* | No | None (pure) |
| 37 | `CertificationVsDigestion.understanding_not_function_of_trace` | *none* | No | None (pure) |
| 38 | `CertificationVsDigestion.exists_model_digestion_undetermined_by_trace` | `[propext]` | No | None (pure) |
| 39 | `CertificationVsDigestion.digested_does_not_imply_understood` | `[propext]` | No | None (pure) |
| 40 | `CertificationVsDigestion.certified_three_epistemic_stages` | `[propext]` | No | None (pure) |
| 41 | `CertificationVsDigestion.quadrant_four_cells_realised` | `[propext]` | No | None (pure) |
| 42 | `CertificationVsDigestion.silenceCue_length` | *none* | No | None (pure) |
| 43 | `CertificationVsDigestion.cue_nudge_enters_attractor` | *none* | No | `BasinReceiver` |
| 44 | `CertificationVsDigestion.cue_effect_not_function_of_cue` | *none* | No | `BasinReceiver` |
| 45 | `CertificationVsDigestion.silence_cue_zero_length_effective` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 46 | `CertificationVsDigestion.prover_success_does_not_entail_pedagogical_success` | `[propext]` | No | None (pure) |
| 47 | `MeasurabilityHorizon.relVolume_tendsto_zero` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 48 | `MeasurabilityHorizon.relVolume_strictAnti` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 49 | `MeasurabilityHorizon.volume_unitCube` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 50 | `MeasurabilityHorizon.volume_le_of_dist_le` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 51 | `MeasurabilityHorizon.covering_card_ge_inv_eps_pow` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure measure theory) |
| 52 | `MeasurabilityHorizon.closedBall_covering_card_ge` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure metric/measure) |
| 53 | `MeasurabilityHorizon.resolvable_dim_le` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 54 | `MeasurabilityHorizon.cover_resolvable_dim_le` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure metric/measure) |
| 55 | `MeasurabilityHorizon.covering_diverges_with_dim` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 56 | `MeasurabilityHorizon.lloyd_covering_dim_decade` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` |
| 57 | `MeasurabilityHorizon.lloyd_covering_dim_bit` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` |
| 58 | `MeasurabilityHorizon.lloyd_eckmann_ruelle_bound` | `[propext, Classical.choice, Quot.sound]` | Yes | `LloydResourceBound` |
| 59 | `MeasurabilityHorizon.differential_entropy_scaling_surjective` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure analysis) |
| 60 | `GrokkingResonance.phaseAngle_comm` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 61 | `GrokkingResonance.phaseChar_comm` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 62 | `GrokkingResonance.phaseChar_zero` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 63 | `GrokkingResonance.phaseChar_norm` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 64 | `GrokkingResonance.phaseChar_re` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 65 | `GrokkingResonance.phaseChar_im` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure) |
| 66 | `GrokkingResonance.phaseChar_add` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 67 | `GrokkingResonance.phaseChar_sub` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 68 | `GrokkingResonance.cos_phaseAngle_add` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 69 | `GrokkingResonance.sin_phaseAngle_add` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 70 | `GrokkingResonance.phaseChar_one_ne_one_of_ne_zero` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 71 | `GrokkingResonance.phaseChar_sum_eq` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 72 | `GrokkingResonance.resonanceScore_trig_expand` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 73 | `GrokkingResonance.resonanceScore_eq` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 74 | `GrokkingResonance.resonanceScore_strict_max` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure Fourier algebra) |
| 75 | `IncompletenessExtender.FormalSystem.strictExtends_irrefl` | *none* | No | None (pure) |
| 76 | `IncompletenessExtender.FormalSystem.strictExtends_trans` | *none* | No | None (pure) |
| 77 | `IncompletenessExtender.FormalSystem.strictExtends_asymm` | *none* | No | None (pure) |
| 78 | `IncompletenessExtender.FormalSystem.isStrictChain_lt` | *none* | No | None (pure) |
| 79 | `IncompletenessExtender.no_member_extends_set_chain` | *none* | No | None (pure order theory) |
| 80 | `IncompletenessExtender.no_member_extends_nat_chain` | *none* | No | None (pure order theory) |
| 81 | `IncompletenessExtender.no_choice_extender_in_chain` | *none* | No | None (pure order theory) |
| 82 | `IncompletenessExtender.no_set_choice_extender_in_chain` | *none* | No | None (pure order theory) |
| 83 | `IncompletenessExtender.no_chain_member_covers_chain` | *none* | No | None (pure) |
| 84 | `IncompletenessExtender.godel_incomplete` | *none* | No | `GodelIncompletenessHypothesis` |
| 85 | `IncompletenessExtender.godel_ascending_chain` | `[Classical.choice]` | Yes | `GodelIncompletenessHypothesis` |
| 86 | `IncompletenessExtender.thermal_overflow_satisfies_freeWillPremise` | `[propext, Classical.choice, Quot.sound]` | Yes | `ThermalBath` (Second Law via `Unification.Premises.FW`) |
| 87 | `IncompletenessExtender.no_self_record_from_premises` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure counting via `Unification.Premises.FW`) |
| 88 | `TimeRoot.no_free_central_clock_1d` | `[propext, Classical.choice, Quot.sound]` | Yes | None (Einstein boosts via `Simultaneity`) |
| 89 | `TimeRoot.no_free_central_clock_4d` | `[propext, Classical.choice, Quot.sound]` | Yes | None (Einstein boosts via `Simultaneity`) |
| 90 | `TimeRoot.supplied_clock_breaks_boost` | `[propext, Classical.choice, Quot.sound]` | Yes | `SuppliedCentralClock` |
| 91 | `TimeRoot.unclocked_entries_not_invariant` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra via `Clocks`) |
| 92 | `TimeRoot.unclocked_invariants_are_cycles` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra via `Clocks`) |
| 93 | `TimeRoot.clocked_law_is_partByPart` | `[propext, Classical.choice, Quot.sound]` | Yes | `ClockedSinglePartLaw` |
| 94 | `TimeRoot.unclocked_triangle_carriesWhole` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra via `QuantumClassical`) |
| 95 | `TimeRoot.clocked_vs_unclocked_dichotomy` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure algebra via `QuantumClassical`) |
| 96 | `TimeRoot.silent_change_between_ticks` | `[propext, Classical.choice, Quot.sound]` | Yes | `RegisteredClock` |
| 97 | `TimeRoot.continuousDelayHistory_not_finite_dim` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure functional analysis) |
| 98 | `TimeRoot.clocked_state_determines_trajectory` | `[propext]` | No | None (`ClockedSystem`) |
| 99 | `TimeRoot.unclocked_mind_not_closed_under_readout` | *none* | No | `UnclockedMindPremise` |
| 100 | `TimeRoot.time_root_bundle` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle) |
| 101 | `BitFromIt.bit_from_it_core_bundle` | `[propext, Classical.choice, Quot.sound]` | Yes | None (pure bundle) |
<!-- RESIDUE_TABLE_END -->

---

## Release Tag Proposal and Double-Blind Review Instructions

### Proposed Stable Release Tag (Not Yet Created)

Once this branch is reviewed and merged into `main`, create the archival tag:

```text
v2026.12-bit-from-it
```

(Do **not** create or push this tag prior to review and merge.) At acceptance, the camera-ready manuscript should cite the exact tagged snapshot `https://github.com/todd866/nine-fourths/tree/v2026.12-bit-from-it` so every theorem name and verification command remains reproducible indefinitely.

### Double-Blind Review Instructions (*Minds and Machines*)

Because *Minds and Machines* enforces double-blind peer review, the submitted manuscript must **not** link directly to `github.com/todd866/nine-fourths` or expose the author's name, institutional affiliation, or commit history during review.

1. **Before submission (anonymised mirror — do not create until ready to submit):**
   - Export a clean archive of the merged `v2026.12-bit-from-it` snapshot with author-identifying metadata stripped (`CITATION.cff`, author lines in `README.md` / file headers, and `.git` history excluded or scrubbed), **or** register the repository via [Anonymous GitHub](https://anonymous.4open.science/) with author names, GitHub handles (`todd866`), institutional names, and personal URLs added to the redaction list.
   - Verify that `lean/mathlib/Unification/BitFromIt/` and `docs/BIT_FROM_IT.md` in the anonymised mirror contain zero identifying strings and that `lake build Unification.BitFromIt` succeeds on the exported tree.
   - Place the resulting anonymous URL (e.g., `https://anonymous.4open.science/r/bit-from-it-lean-XXXX`) in the `\ANONREPO` macro of `manuscript/ideas_and_proofs_anonymous.tex`.
2. **At acceptance (de-anonymised archival citation):**
   - Replace `\ANONREPO` in the camera-ready manuscript with the permanent tagged URL `https://github.com/todd866/nine-fourths/tree/v2026.12-bit-from-it` (and archive a Zenodo DOI of that tag if requested by the journal).
   - Keep `docs/BIT_FROM_IT.md` and the `CLAIM -> DECLARATION` numbering synchronised with the camera-ready `\lean{N}` markers.
