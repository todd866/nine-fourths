/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Unification.Multicellular.Ageing
import Unification.Coherence
import Unification.Premises

/-!
# The Honest Limit Theorem: Every Computable Complexity Measure Is a Readout

States and proves — as a theorem, not a caveat — the fundamental limit of every computable
finite-precision complexity measure, tied explicitly to the algebraic cuts-versus-whole
obstruction (`Whole.CutsVsWhole`, `Whole.SeparatingTest`) and finite interior-capacity overflow
(`Unification.Coherence`, `Unification.Premises`).

## Main Results

1. **No computable complexity measure determines an unreduced whole
   (`ComputableComplexityMeasure`, `honest_limit_complexity_measure_cannot_determine_whole`,
   `honest_limit_finite_battery_cannot_determine_whole`):**
   Any computable finite-precision complexity readout `M : Ω → Fin k` (`k < |Ω|`) — and any
   finite battery of `m` complexity metrics with `k ^ m < |Ω|` — is strictly a low-dimensional
   readout and cannot determine an `OpaqueWhole Ω Val`.
2. **Every computable complexity measure is gameable
   (`honest_limit_measure_is_gameable`, `strict_complexity_policy_errs_on_gamer`):**
   Whenever `k < |Ω|`, there exist distinct states `ωHealthy ≠ ωGamer` with the exact same
   complexity readout `M.score ωGamer = M.score ωHealthy` and strictly distinct whole values
   `W.eval ωGamer ≠ W.eval ωHealthy`. Every deterministic decision rule factoring solely
   through `M.score` assigns them the identical verdict, and therefore errs on at least one of
   the two states whenever an unreduced observer distinguishes them.
3. **Derived readout accuracy floor & two-layer dominance (`empiricalErrorRate`,
   `autonomous_low_dim_policy_error_ge_inv_card`,
   `two_layer_dominates_autonomous_from_readout_limit`,
   `TwoLayerSurveillance`, `two_layer_surveillance_dominates_single_layer`):**
   - **Derived (not assumed):** Because `k < |Ω|` forces every autonomous low-D policy
     `autonomousPolicy ∘ M.score` to err on at least one state against `W.eval`, its uniform
     empirical error rate is bounded below by `1 / |Ω| > 0`, whereas the unreduced whole
     observer `W.eval` has error rate `0`, strictly lowering `combinedSystemLoss` for any
     positive error weight.
   - **Conditional linear monotonicity (`two_layer_surveillance_dominates_single_layer`):**
     For an arbitrary imperfect Layer-2 judge with error `eHighDimJudge`, strict loss dominance
     over censored screening and autonomous low-D execution is **conditional** on the explicit
     premises `0 < betweenVar` and `eHighDimJudge < eLowDimAuto`.
4. **The Honest Limit Theorem tied to Cuts-vs-Whole (`honest_limit_cuts_vs_whole`):**
   Bundles readout non-determination, gaming existence, finite interior-capacity collision
   (`Unification.Premises.P'.forced`), the algebraic cuts-versus-whole obstruction
   (`Whole.cuts_do_not_fix_whole`, `Whole.witness_not_limit_of_simultaneous_diagonal`), and
   the conditional two-layer loss-monotonicity inequality into one theorem.

## Epistemic Status

All theorems below are machine-checked from their stated definitions. Identifying any real
biological assay or physical complexity estimator with `ComputableComplexityMeasure` is an
empirical hypothesis (`ClaimStatus.conjecture`).
-/

namespace Unification.Multicellular.HonestLimit

noncomputable section

open Unification.Multicellular
open Unification.Coherence
open Unification.Premises

/-! ## Section 1: Any Computable Complexity Measure Is a Low-Dimensional Readout -/

/-- A computable finite-precision complexity measure on a state space `Ω`, emitting a score in
`Fin k` (covering quantized multiscale Sample Entropy, kinetic-proofreading scores,
probe-diversity counts, or any finite-bit summary). -/
structure ComputableComplexityMeasure (Ω : Type*) (k : ℕ) where
  /-- Deterministic complexity readout computed from the observed state. -/
  score : Ω → Fin k

/-- **Honest Limit Part A (No Computable Complexity Measure Determines the Whole):**
Whenever `k < |Ω|`, no computable complexity measure `M : ComputableComplexityMeasure Ω k`
determines an `OpaqueWhole Ω Val`. -/
theorem honest_limit_complexity_measure_cannot_determine_whole {Ω Val : Type*} [Fintype Ω]
    {k : ℕ} (M : ComputableComplexityMeasure Ω k) (W : OpaqueWhole Ω Val)
    (hdim : k < Fintype.card Ω) :
    ¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (M.score ω) = W.eval ω :=
  low_dim_readout_cannot_determine_whole M.score W hdim

/-- **Honest Limit Part A' (No Finite Battery of Complexity Metrics Determines the Whole):**
Even combining `m` computable complexity measures (multiscale entropy, kinetic proofreading,
probing) into a joint profile `Fin m → Fin k` cannot determine `W : OpaqueWhole Ω Val`
whenever `k ^ m < |Ω|`. -/
theorem honest_limit_finite_battery_cannot_determine_whole {Ω Val : Type*} [Fintype Ω]
    {m k : ℕ} (battery : Fin m → ComputableComplexityMeasure Ω k) (W : OpaqueWhole Ω Val)
    (hdim : k ^ m < Fintype.card Ω) :
    ¬ ∃ f : (Fin m → Fin k) → Val,
        ∀ ω : Ω, f (readoutFamilyProfile (fun i => (battery i).score) ω) = W.eval ω :=
  finite_readout_family_cannot_determine_whole (fun i => (battery i).score) W hdim

/-- **Honest Limit Part B (Every Computable Complexity Measure Is Gameable):**
For any computable complexity measure `M : ComputableComplexityMeasure Ω k` with `k < |Ω|` and
any `W : OpaqueWhole Ω Val`:
1. There exist distinct states `ωHealthy ≠ ωGamer` with identical complexity readout
   `M.score ωGamer = M.score ωHealthy` yet distinct whole values
   `W.eval ωGamer ≠ W.eval ωHealthy`.
2. Every deterministic clearance rule `accept : Fin k → Bool` factoring solely through `M.score`
   assigns them the exact same decision — so any rule clearing `ωHealthy` lets `ωGamer` pass. -/
theorem honest_limit_measure_is_gameable {Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (M : ComputableComplexityMeasure Ω k) (W : OpaqueWhole Ω Val)
    (hdim : k < Fintype.card Ω) :
    ∃ ωHealthy ωGamer : Ω,
      ωHealthy ≠ ωGamer ∧
      M.score ωGamer = M.score ωHealthy ∧
      W.eval ωGamer ≠ W.eval ωHealthy ∧
      ∀ accept : Fin k → Bool, accept (M.score ωGamer) = accept (M.score ωHealthy) := by
  obtain ⟨x, y, hxy, hscore⟩ := low_dim_readout_merges_states M.score hdim
  have hwne : W.eval y ≠ W.eval x := fun heq => hxy (W.separates heq.symm)
  exact ⟨x, y, hxy, hscore.symm, hwne, fun accept => by rw [hscore]⟩

/-- Whenever a higher-dimensional observer `judge : Ω → Verdict` distinguishes a pair
`(ωHealthy, ωGamer)` merged by `M.score`, every autonomous policy factoring solely through
`M.score` errs on at least one of the two states. -/
theorem strict_complexity_policy_errs_on_gamer {Ω Verdict : Type*} {k : ℕ}
    (M : ComputableComplexityMeasure Ω k) (judge : Ω → Verdict)
    {ωHealthy ωGamer : Ω} (hscore : M.score ωGamer = M.score ωHealthy)
    (hsep : judge ωHealthy ≠ judge ωGamer)
    (autonomousPolicy : Fin k → Verdict) :
    autonomousPolicy (M.score ωHealthy) ≠ judge ωHealthy ∨
      autonomousPolicy (M.score ωGamer) ≠ judge ωGamer := by
  by_cases h : autonomousPolicy (M.score ωHealthy) = judge ωHealthy
  · right
    rw [hscore, h]
    exact hsep
  · left
    exact h

/-! ## Section 2: Derived Readout Error Floor and Two-Layer Surveillance -/

/-- Uniform empirical error rate of a classifier `pred : Ω → Verdict` against `truth : Ω → Verdict`
on a finite state space `Ω`. -/
def empiricalErrorRate {Ω Verdict : Type*} [Fintype Ω] [DecidableEq Verdict]
    (pred truth : Ω → Verdict) : ℝ :=
  ((Finset.univ.filter (fun ω : Ω => pred ω ≠ truth ω)).card : ℝ) / (Fintype.card Ω : ℝ)

/-- An unreduced observer matching `truth` has zero empirical error rate. -/
theorem empiricalErrorRate_self {Ω Verdict : Type*} [Fintype Ω] [DecidableEq Verdict]
    (truth : Ω → Verdict) :
    empiricalErrorRate truth truth = 0 := by
  unfold empiricalErrorRate
  simp

/-- **Derived accuracy floor for every autonomous low-D policy (`autonomous_low_dim_policy_error_ge_inv_card`):**
Whenever `k < |Ω|` and `W : OpaqueWhole Ω Val`, every deterministic policy factoring solely
through `M.score : Ω → Fin k` incurs empirical error rate at least `1 / |Ω| > 0` against `W.eval`.
This derives the strict accuracy gap `0 = err(W.eval) < err(autonomousPolicy ∘ M.score)` directly
from the pigeonhole readout limit rather than assuming it. -/
theorem autonomous_low_dim_policy_error_ge_inv_card {Ω Val : Type*} [Fintype Ω] [DecidableEq Val]
    {k : ℕ} (M : ComputableComplexityMeasure Ω k) (W : OpaqueWhole Ω Val)
    (hdim : k < Fintype.card Ω) (autonomousPolicy : Fin k → Val) :
    0 < (1 : ℝ) / (Fintype.card Ω : ℝ) ∧
    (1 : ℝ) / (Fintype.card Ω : ℝ) ≤
      empiricalErrorRate (fun ω => autonomousPolicy (M.score ω)) W.eval := by
  have hcard_pos_nat : 0 < Fintype.card Ω := Nat.lt_of_le_of_lt (Nat.zero_le k) hdim
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hcard_pos_nat
  refine ⟨div_pos one_pos hcard_pos, ?_⟩
  obtain ⟨ωH, ωG, _, hscore, hwne, _⟩ := honest_limit_measure_is_gameable M W hdim
  have herr := strict_complexity_policy_errs_on_gamer M W.eval hscore hwne.symm autonomousPolicy
  have hmem : ∃ ω : Ω, ω ∈ Finset.univ.filter (fun ω => autonomousPolicy (M.score ω) ≠ W.eval ω) := by
    rcases herr with h1 | h2
    · exact ⟨ωH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    · exact ⟨ωG, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  have hone : 1 ≤ (Finset.univ.filter (fun ω => autonomousPolicy (M.score ω) ≠ W.eval ω)).card :=
    Finset.one_le_card.mpr hmem
  have honeR : (1 : ℝ) ≤
      ((Finset.univ.filter (fun ω => autonomousPolicy (M.score ω) ≠ W.eval ω)).card : ℝ) := by
    exact_mod_cast hone
  unfold empiricalErrorRate
  exact div_le_div_of_nonneg_right honeR hcard_pos.le

/-- Weighted classification error loss `err * ((1 - overlap) * cFP + overlap * cFN)`. -/
def verdictLoss (overlap cFP cFN err : ℝ) : ℝ :=
  err * ((1 - overlap) * cFP + overlap * cFN)

/-- Combined system loss pairing Layer-1 screening variance (`screenWeight * screenVar`) with
Layer-2 discrimination loss (`vLoss`). -/
def combinedSystemLoss (screenWeight screenVar vLoss : ℝ) : ℝ :=
  screenWeight * screenVar + vLoss

/-- **Derived dominance of an unreduced whole observer over every autonomous low-D readout policy:**
Without assuming an accuracy gap as a field, `k < |Ω|` implies `0 = err(W.eval) < 1 / |Ω| ≤
err(autonomousPolicy ∘ M.score)` and therefore strictly lower `combinedSystemLoss` for any
positive weighted error cost `0 < (1 - overlap) * cFP + overlap * cFN`. -/
theorem two_layer_dominates_autonomous_from_readout_limit {Ω Val : Type*} [Fintype Ω]
    [DecidableEq Val] {k : ℕ} (M : ComputableComplexityMeasure Ω k) (W : OpaqueWhole Ω Val)
    (hdim : k < Fintype.card Ω) (autonomousPolicy : Fin k → Val)
    (screenWeight screenVar overlap cFP cFN : ℝ)
    (hCostPos : 0 < (1 - overlap) * cFP + overlap * cFN) :
    combinedSystemLoss screenWeight screenVar
        (verdictLoss overlap cFP cFN (empiricalErrorRate W.eval W.eval)) <
      combinedSystemLoss screenWeight screenVar
        (verdictLoss overlap cFP cFN
          (empiricalErrorRate (fun ω => autonomousPolicy (M.score ω)) W.eval)) := by
  have ⟨hpos, hge⟩ := autonomous_low_dim_policy_error_ge_inv_card M W hdim autonomousPolicy
  have herr_pos : 0 < empiricalErrorRate (fun ω => autonomousPolicy (M.score ω)) W.eval :=
    lt_of_lt_of_le hpos hge
  rw [empiricalErrorRate_self]
  unfold combinedSystemLoss verdictLoss
  have hmul : 0 < empiricalErrorRate (fun ω => autonomousPolicy (M.score ω)) W.eval *
      ((1 - overlap) * cFP + overlap * cFN) := mul_pos herr_pos hCostPos
  linarith

/-- Parameters of a two-layer surveillance architecture:
* **Layer 1 (Screening):** uncensored multiscale complexity / proofreading screen with variance
  `withinVar` (rather than censored `withinVar + betweenVar`, assuming `0 < betweenVar`).
* **Layer 2 (Discrimination):** higher-dimensional coupled observer with **assumed** error
  advantage `judge_more_accurate : eHighDimJudge < eLowDimAuto` (an explicit premise for
  imperfect Layer-2 judges; for an unreduced observer `W.eval`, the strict gap is derived
  without assumption in `two_layer_dominates_autonomous_from_readout_limit`). -/
structure TwoLayerSurveillance where
  withinVar : ℝ
  betweenVar : ℝ
  betweenVar_pos : 0 < betweenVar
  screenWeight : ℝ
  screenWeight_pos : 0 < screenWeight
  overlap : ℝ
  cFP : ℝ
  cFN : ℝ
  weightedCost_pos : 0 < (1 - overlap) * cFP + overlap * cFN
  eLowDimAuto : ℝ
  eHighDimJudge : ℝ
  judge_more_accurate : eHighDimJudge < eLowDimAuto

/-- **Conditional linear loss monotonicity (`two_layer_surveillance_dominates_single_layer`):**
**CONDITIONAL** on the explicit premises `0 < S.betweenVar`, `0 < S.screenWeight`,
`0 < (1 - S.overlap) * S.cFP + S.overlap * S.cFN`, and `S.eHighDimJudge < S.eLowDimAuto`,
`combinedSystemLoss` is strictly smaller than both the censored-variance loss and the
autonomous low-D loss. (Note: the accuracy gap `eHighDimJudge < eLowDimAuto` is an explicit
premise of `TwoLayerSurveillance`; for the derived accuracy gap against an unreduced observer
`W.eval`, see `two_layer_dominates_autonomous_from_readout_limit`.) -/
theorem two_layer_surveillance_dominates_single_layer (S : TwoLayerSurveillance) :
    combinedSystemLoss S.screenWeight S.withinVar
        (verdictLoss S.overlap S.cFP S.cFN S.eHighDimJudge) <
      combinedSystemLoss S.screenWeight (S.withinVar + S.betweenVar)
        (verdictLoss S.overlap S.cFP S.cFN S.eHighDimJudge) ∧
    combinedSystemLoss S.screenWeight S.withinVar
        (verdictLoss S.overlap S.cFP S.cFN S.eHighDimJudge) <
      combinedSystemLoss S.screenWeight S.withinVar
        (verdictLoss S.overlap S.cFP S.cFN S.eLowDimAuto) := by
  unfold combinedSystemLoss verdictLoss
  refine ⟨?_, ?_⟩
  · have hpos : 0 < S.screenWeight * S.betweenVar :=
      mul_pos S.screenWeight_pos S.betweenVar_pos
    linarith
  · have hgap : 0 < (S.eLowDimAuto - S.eHighDimJudge) *
        ((1 - S.overlap) * S.cFP + S.overlap * S.cFN) :=
      mul_pos (sub_pos.mpr S.judge_more_accurate) S.weightedCost_pos
    linarith

/-! ## Section 3: The Honest Limit Theorem Tied to Cuts-vs-Whole and Capacity Overflow -/

/-- **The Honest Limit Theorem Tied to `Whole.CutsVsWhole` and Capacity Overflow:**
States the structural limit of every computable complexity readout as a single theorem:
1. **No computable measure determines the whole:** for `k < |Ω|`, no function of `M.score`
   recovers `W : OpaqueWhole Ω Val`.
2. **Gaming witness exists:** there exist `ωHealthy ≠ ωGamer` with identical complexity score
   `M.score ωGamer = M.score ωHealthy`, distinct whole values, and identical decision under
   every deterministic rule factoring through `M.score`.
3. **Finite-capacity collision (`Unification.Premises.P'.forced`):** every encoding of
   length-`T` perturbation histories `History K T → B` merges distinct histories once
   `|B| < |K| ^ T`.
4. **Algebraic cuts-vs-whole obstruction (`Whole.CutsVsWhole`, `Whole.SeparatingTest`):**
   for `n ≥ 2` over any field `F`, `n × n` matrix multiplication cannot be factored through
   `n²` pointwise cuts (`Whole.cuts_do_not_fix_whole`), and the `2 × 2` witness is not even an
   entrywise real limit of simultaneously diagonalizable triples
   (`Whole.witness_not_limit_of_simultaneous_diagonal`).
5. **Conditional two-layer loss monotonicity:** given `S : TwoLayerSurveillance` (assuming
   `0 < S.betweenVar` and `S.eHighDimJudge < S.eLowDimAuto`), `combinedSystemLoss` is strictly
   lower than both censored screening and autonomous low-D loss (while
   `two_layer_dominates_autonomous_from_readout_limit` derives the accuracy gap directly when
   Layer 2 is an unreduced observer `W.eval`). -/
theorem honest_limit_cuts_vs_whole {F Ω Val K B : Type*} [Field F] [Fintype Ω]
    [Fintype K] [Fintype B] {k n T : ℕ}
    (M : ComputableComplexityMeasure Ω k) (W : OpaqueWhole Ω Val)
    (hdim : k < Fintype.card Ω)
    (hn : 2 ≤ n)
    (encode : History K T → B) (hoverflow : Fintype.card B < Fintype.card K ^ T)
    (S : TwoLayerSurveillance) :
    (¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (M.score ω) = W.eval ω) ∧
    (∃ ωHealthy ωGamer : Ω,
      ωHealthy ≠ ωGamer ∧
      M.score ωGamer = M.score ωHealthy ∧
      W.eval ωGamer ≠ W.eval ωHealthy ∧
      ∀ accept : Fin k → Bool, accept (M.score ωGamer) = accept (M.score ωHealthy)) ∧
    (∃ x y : History K T, encode x = encode y ∧ x ≠ y) ∧
    (¬ ∃ (P Q : Matrix (Fin n) (Fin n) F →ₗ[F] (Fin (n * n) → F))
        (R : (Fin (n * n) → F) →ₗ[F] Matrix (Fin n) (Fin n) F),
        ∀ A B, A * B = R (P A * Q B)) ∧
    (¬ ∃ (U V : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        (d : ℕ → Fin 3 → (Fin 2 × Fin 2) → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
        (∀ t i, Mseq t i = U t * Matrix.diagonal (d t i) * V t) ∧
        let Mw : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
          ![Whole.leftMulMatrix 1,
            Whole.leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)),
            Whole.leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]
        ∀ i r c, Filter.Tendsto (fun t => Mseq t i r c) Filter.atTop (nhds (Mw i r c))) ∧
    (combinedSystemLoss S.screenWeight S.withinVar
        (verdictLoss S.overlap S.cFP S.cFN S.eHighDimJudge) <
      combinedSystemLoss S.screenWeight (S.withinVar + S.betweenVar)
        (verdictLoss S.overlap S.cFP S.cFN S.eHighDimJudge) ∧
     combinedSystemLoss S.screenWeight S.withinVar
        (verdictLoss S.overlap S.cFP S.cFN S.eHighDimJudge) <
      combinedSystemLoss S.screenWeight S.withinVar
        (verdictLoss S.overlap S.cFP S.cFN S.eLowDimAuto)) :=
  ⟨honest_limit_complexity_measure_cannot_determine_whole M W hdim,
   honest_limit_measure_is_gameable M W hdim,
   P'.forced encode hoverflow,
   Whole.cuts_do_not_fix_whole hn,
   Whole.witness_not_limit_of_simultaneous_diagonal,
   two_layer_surveillance_dominates_single_layer S⟩

/-- **CONJECTURE:** Empirical identification of biological or physical complexity assays with
finite-precision `ComputableComplexityMeasure` readouts. -/
def honestLimitEmpiricalStatus : ClaimStatus := .conjecture

end

end Unification.Multicellular.HonestLimit

#print axioms Unification.Multicellular.HonestLimit.honest_limit_complexity_measure_cannot_determine_whole
#print axioms Unification.Multicellular.HonestLimit.honest_limit_finite_battery_cannot_determine_whole
#print axioms Unification.Multicellular.HonestLimit.honest_limit_measure_is_gameable
#print axioms Unification.Multicellular.HonestLimit.strict_complexity_policy_errs_on_gamer
#print axioms Unification.Multicellular.HonestLimit.empiricalErrorRate_self
#print axioms Unification.Multicellular.HonestLimit.autonomous_low_dim_policy_error_ge_inv_card
#print axioms Unification.Multicellular.HonestLimit.two_layer_dominates_autonomous_from_readout_limit
#print axioms Unification.Multicellular.HonestLimit.two_layer_surveillance_dominates_single_layer
#print axioms Unification.Multicellular.HonestLimit.honest_limit_cuts_vs_whole
