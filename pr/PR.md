# Capstone build fix and README restructuring (`Unification.Spine.emergent_spacetime`)

## Summary

This branch completes the canonical seven-item spine capstone [`Unification.Spine.emergent_spacetime`](../lean/mathlib/Unification/Spine.lean#L951) and restructures [`README.md`](../README.md) around it.

## Part 1: Fixing `lean/mathlib/Unification/Spine.lean`

Fixed all elaboration, instance-synthesis, notation, binder, and universe-metavariable errors in `lean/mathlib/Unification/Spine.lean` without weakening any clause of `emergent_spacetime`, without adding any fields to `SpinePremises`, and while keeping all premise labels intact (**Physics input**, **Measurement**, **Conjecture**, **Proved theorem, not yet formalized in Lean / Mathlib**, **Proved externally**).

### Exact changes and clause restatements to match cited theorems

1. **Scoped notation (`Spine.lean:111`):** added `Matrix` and `TensorProduct` to `open scoped BigOperators ComplexOrder Matrix TensorProduct` so `*ᵥ` (lines 731, 910) and `⊗[ℂ]` (line 816) elaborate cleanly.
2. **Item 1 (`BulkClause`, `Spine.lean:982`):** introduced implicit and instance binders explicitly (`intro X _ μ _ T hT U hU`) when applying `ReversibleSurvival.recurrence hT hU`.
3. **Item 3 (`MobileSectorClause`, `Spine.lean:599–626`, `997–1005`):**
   - Added `[Nonempty B]` to the `Premises.H2'.minimum`, `Premises.FW.not_which`, and `Premises.FW.no_selection_from_record` quantifiers (logically equivalent under `1 < Fintype.card B`, matching the exact signatures in `Unification/Premises.lean`).
   - Restated the `FeedbackBound` clause to match the exact theorems proved in `Unification/FeedbackBound.lean`: the previous draft passed a single `F : FeedbackProcess` (missing `[Nonempty X]`) to `FeedbackBound.steering_advantage_le_info`. It now states **both** `FeedbackBound.feedback_work_bound` (for general `(F : FeedbackProcess (X := X) (M := M) bath)` with `[Nonempty X]`) **and** `FeedbackBound.steering_advantage_le_info` (with its exact `Hinge.H2Coherent` closed-loop vs. open-loop replay signature).
4. **Item 4 (`RecordsClause`, `Spine.lean:649–658`, `1009–1010`):**
   - Supplied `rfl rfl` for `{w C}` in `RecordPrice.steady_registrar_heat R rfl rfl hSteady hUnif`.
   - Restated the `RecordPrice.record_rate_heat` conjunct to match the exact theorem proved in `Unification/RecordPrice.lean` (quantifying over a duration-indexed family `runs : ℝ → RecordPrice.FiniteRegistrarRun Cell bath` with `hRate` and `hUnif`, yielding both the finite-time bound and the `t → ∞` asymptotic limit and eventual rate inequality).
5. **Item 5 (`EmergentSpacetimeClause`, `Spine.lean:717`, `1025–1037`):**
   - Updated the `CausalTime.causally_related_never_reversed` conjunct to the full three-way conjunction `O₁.lin.lt u v ∧ O₂.lin.lt u v ∧ ¬ O₂.lin.lt v u` that the theorem proves.
   - Fixed argument order and membership proof in `Physlib.Causality.causalCharacter_invariant u Λ.2`.
   - Matched post-explicit implicit binders in the `fun` proofs for `causally_related_never_reversed`, `boost_preserves_minkowskiCausalLt`, `stable_dimension_gaussPotential_iff_three`, and `finite_variance_pins_nine_fourths`.
6. **Item 6 (`ObservationMatchClause`, `Spine.lean:828–829`, `844`, `1067`):**
   - Replaced nonexistent `Anchors.AreaTheoremGW150914.naturalConstants` with `BlackHole.naturalUnits` (matching `Anchors.AreaTheoremGW150914.gw250114_initial_pos`).
   - Fixed the universe parameter on `Foundations.horizon_record_vacuum_density_exact.{0} P.pc` to eliminate the universe level metavariable from `ObservationMatchClause`.
7. **Item 7 (`PerPulseLawsClause`, `Spine.lean:888`, `1084–1099`):**
   - Passed the explicit argument `q` to `NestedPulse.contractionRate_max_iff_jointPulse hN q hK hJ ω θ`.
   - Matched post-explicit implicit/instance binders for `contractionRate_max_iff_jointPulse`, `pulse_dimensional_squeeze`, `slow_pulse_grain_and_fast_info`, `pageWootters_relational_evolution`, and `unregistered_relational_time_zero_cost_no_arrow`.

## Part 2: Restructuring `README.md`

Restructured `README.md` around `Unification.Spine.emergent_spacetime`:
- Plain-language thesis in the opening paragraph.
- Prose statement of `emergent_spacetime` with direct line link (`lean/mathlib/Unification/Spine.lean#L951`).
- Seven-row spine table mapping items 1–7 to their clause definitions in `Spine.lean` and the exact defining module files and theorem names.
- Premises grouped by class (discharged inside the proof, Physics inputs, Measurements, the single Conjecture `hExport` for cut-to-horizon heat export, and mathematical statements not proved in `lean/mathlib`: `malament` and the externally proved `ω = 9/4` bound `omegaLower` bridged in `lean/omega-bridge`).
- Build and audit instructions (focused `Unification.Spine` build + `#print axioms`, full `./verify.sh`, core Lean, Rust, and stats/catalogue checks), with updated `<!-- stats -->` block.
- Preserved `## For readers of the BioSystems paper` and the `biosystems-submitted-2026-12-05` tag text verbatim byte-for-byte.

## Verification

- `cd lean/mathlib && heavy-slot -- lake build Unification.Spine`: **PASS** (`Build completed successfully (8571 jobs)`).
- `#print axioms Unification.Spine.emergent_spacetime`: **`[propext, Classical.choice, Quot.sound]`** (and likewise for every other `#print axioms` declaration in `Unification/Spine.lean`).
- `grep -nEw 'sorry|admit|axiom|native_decide' lean/mathlib/Unification/Spine.lean`: **0 matches**.
- `python3 tools/stats.py --check`: **PASS** (`656 Lean files, 16,250 theorems and lemmas, 367,409 lines across lean/`).
- Automated README audit: confirmed byte-for-byte preservation of the BioSystems paper-readers section, existence of every relative file link and `#L` line anchor, existence of every theorem cited in the 7-item table inside its linked `.lean` file, existence of all 41 referenced `SpinePremises` fields, and zero public-text leaks.
- Statement-fidelity check performed on every touched clause and README entry: each restated clause matches the exact signature and conclusion of its cited theorem, and prose matches the checked statements.
