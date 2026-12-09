/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Error Management Theory and Ecological Rationality

Decision-theoretic theorems on asymmetric error costs and frugal heuristics under
stated environmental conditions, formalizing:

* M. G. Haselton, D. M. Buss (2000), *Error management theory: A new perspective on
  biases in cross-sex mind reading*, Journal of Personality and Social Psychology
  **78**(1), 81–91, doi `10.1037/0022-3514.78.1.81`.
* M. G. Haselton, D. Nettle (2006), *The Paranoid Optimist: An Integrative Evolutionary
  Model of Cognitive Biases*, Personality and Social Psychology Review **10**(1),
  47–66, doi `10.1207/s15327957pspr1001_3`.
* D. G. Goldstein, G. Gigerenzer (2002), *Models of ecological rationality: The
  recognition heuristic*, Psychological Review **109**(1), 75–90,
  doi `10.1037/0033-295x.109.1.75`.
* A. Tversky, D. Kahneman (1974), *Judgment under Uncertainty: Heuristics and Biases*,
  Science **185**(4157), 1124–1131, doi `10.1126/science.185.4157.1124`.

## Main results

1. **Haselton & Buss (2000) Error Management Theory (EMT)**:
   * `emt_act_optimal_iff`: given false-positive cost `cFP > 0` and false-negative cost
     `cFN > 0`, acting positive minimizes expected cost if and only if the posterior
     probability exceeds `p* = cFP / (cFP + cFN)`.
   * `emtThreshold_lt_half_iff` / `emtThreshold_gt_half_iff`: the optimal threshold is
     strictly biased toward the cheaper error whenever `cFP ≠ cFN`.
   * `emt_likelihood_ratio_threshold` and `emt_log_likelihood_shift`: in terms of prior
     `π ∈ (0, 1)` and cue likelihoods `L₀, L₁ > 0`, the optimal cutoff is
     `L₁ / L₀ ≥ (cFP / cFN) · ((1 - π) / π)`, shifting the log-likelihood threshold by
     `log (cFP / cFN)` relative to symmetric accuracy.
   * `emt_rule_minimizes_expectedCost` and `accuracy_misclassifies_emt_optimum`: over
     any finite cue environment with positive probability mass in the asymmetry wedge
     `(p*, 1/2)` (for `cFP < cFN`), the EMT rule strictly minimizes expected cost over
     all decision rules, yet scoring it against a symmetric accuracy criterion (`cFP = cFN`)
     strictly misclassifies it as having higher error rate and higher false-positive rate.
   * `emt_bias_fails_under_cost_reversal` and `emt_smoke_detector_witness`: mismatch
     failure boundary and an explicit 2-cue finite witness.
2. **Goldstein & Gigerenzer (2002) Recognition Heuristic and Less-Is-More**:
   * `recognitionAccuracy_full`, `recognitionAccuracy_zero`, `recognitionAccuracy_sub_full`:
     exact finite reference-class (`N ≥ 2`) formula for recognition-heuristic accuracy as
     a function of the number of recognized objects `n`, recognition validity `α`, and
     knowledge validity `β`.
   * `less_is_more_at_N_minus_one`: `f(N - 1) - f(N) = (2 / N) · (α - β)`, so recognizing
     strictly fewer than all `N` objects strictly beats full recognition iff `β < α`.
   * `less_is_more_continuous_optimum`: in the large-`N` fraction model, whenever `1/2 < α`
     and `β < α` (stated as explicit environmental hypotheses), the unique global maximum
     occurs at strictly partial recognition `x* = (α - 1/2) / (2α - β - 1/2) ∈ (0, 1)`,
     strictly beating both full recognition (`x = 1`) and zero recognition (`x = 0`).
   * `full_information_dominates_when_knowledge_ge_recognition` and
     `continuous_full_information_dominates`: failure boundary showing that whenever
     `α ≤ β` and `1/2 ≤ β`, full recognition always dominates (or ties) partial recognition.
-/

namespace Unification.Anthro.ErrorManagement

noncomputable section

open Finset BigOperators

section EMTThreshold

/-- Bayes-optimal posterior threshold under asymmetric error costs `cFP` (false positive)
and `cFN` (false negative): `p* = cFP / (cFP + cFN)`. -/
def emtThreshold (cFP cFN : ℝ) : ℝ :=
  cFP / (cFP + cFN)

/-- Expected cost of acting positive (`action = true`) at posterior probability `p`. -/
def actCost (cFP p : ℝ) : ℝ :=
  (1 - p) * cFP

/-- Expected cost of acting negative (`action = false`) at posterior probability `p`. -/
def noActCost (cFN p : ℝ) : ℝ :=
  p * cFN

theorem emtThreshold_pos {cFP cFN : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    0 < emtThreshold cFP cFN :=
  div_pos hFP (add_pos hFP hFN)

theorem emtThreshold_lt_one {cFP cFN : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    emtThreshold cFP cFN < 1 := by
  unfold emtThreshold
  rw [div_lt_one (add_pos hFP hFN)]
  linarith

/-- Affine threshold equivalence: with positive slope, the affine gain `slope * t - cost`
is nonnegative if and only if `cost / slope ≤ t`. -/
theorem affine_threshold_iff {slope cost t : ℝ} (hs : 0 < slope) :
    0 ≤ slope * t - cost ↔ cost / slope ≤ t := by
  rw [div_le_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- Strict affine threshold equivalence: with positive slope, `0 < slope * t - cost`
if and only if `cost / slope < t`. -/
theorem affine_threshold_lt_iff {slope cost t : ℝ} (hs : 0 < slope) :
    0 < slope * t - cost ↔ cost / slope < t := by
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- The difference `noActCost cFN p - actCost cFP p` is affine in `p`, with slope `cFP + cFN` and
offset `-cFP`. -/
theorem emt_gain_affine (cFP cFN p : ℝ) :
    noActCost cFN p - actCost cFP p = (cFP + cFN) * p - cFP := by
  unfold noActCost actCost
  ring

/-- Haselton & Buss (2000) single-cue optimality theorem: acting positive has expected
cost at most acting negative if and only if `p ≥ cFP / (cFP + cFN)`. -/
theorem emt_act_optimal_iff {cFP cFN p : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    actCost cFP p ≤ noActCost cFN p ↔ emtThreshold cFP cFN ≤ p := by
  have h := affine_threshold_iff (slope := cFP + cFN) (cost := cFP) (t := p) (add_pos hFP hFN)
  rw [← emt_gain_affine, sub_nonneg] at h
  exact h

theorem emt_act_strict_optimal_iff {cFP cFN p : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    actCost cFP p < noActCost cFN p ↔ emtThreshold cFP cFN < p := by
  have h := affine_threshold_lt_iff (slope := cFP + cFN) (cost := cFP) (t := p) (add_pos hFP hFN)
  rw [← emt_gain_affine, sub_pos] at h
  exact h

/-- When false negatives are costlier than false positives (`cFP < cFN`), the optimal
threshold is strictly below `1 / 2`, biasing decisions toward false positives. -/
theorem emtThreshold_lt_half_iff {cFP cFN : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    emtThreshold cFP cFN < 1 / 2 ↔ cFP < cFN := by
  unfold emtThreshold
  rw [div_lt_div_iff₀ (add_pos hFP hFN) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- When false positives are costlier than false negatives (`cFN < cFP`), the optimal
threshold is strictly above `1 / 2`, biasing decisions toward false negatives. -/
theorem emtThreshold_gt_half_iff {cFP cFN : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    1 / 2 < emtThreshold cFP cFN ↔ cFN < cFP := by
  unfold emtThreshold
  rw [div_lt_div_iff₀ (by norm_num) (add_pos hFP hFN)]
  constructor <;> intro h <;> linarith

/-- The symmetric accuracy threshold `1 / 2` is expected-cost optimal if and only if
false-positive and false-negative costs are equal. -/
theorem emtThreshold_eq_half_iff {cFP cFN : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    emtThreshold cFP cFN = 1 / 2 ↔ cFP = cFN := by
  unfold emtThreshold
  have hsum : cFP + cFN ≠ 0 := (add_pos hFP hFN).ne'
  rw [div_eq_div_iff hsum (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Bayes posterior probability of state `present` given prior `π` and positive cue
likelihoods `L₀ = P(cue | absent)` and `L₁ = P(cue | present)`. -/
def bayesPosterior (pi L0 L1 : ℝ) : ℝ :=
  (pi * L1) / (pi * L1 + (1 - pi) * L0)

/-- Likelihood-ratio formulation of Haselton & Buss (2000): acting positive minimizes
expected cost iff the likelihood ratio `L₁ / L₀` meets `(cFP / cFN) · ((1 - π) / π)`,
combining the error-cost ratio and the prior odds. -/
theorem emt_likelihood_ratio_threshold {cFP cFN pi L0 L1 : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN)
    (hpi0 : 0 < pi) (hpi1 : pi < 1) (hL0 : 0 < L0) (hL1 : 0 < L1) :
    emtThreshold cFP cFN ≤ bayesPosterior pi L0 L1 ↔
      (cFP / cFN) * ((1 - pi) / pi) ≤ L1 / L0 := by
  unfold emtThreshold bayesPosterior
  have h1pi : 0 < 1 - pi := by linarith
  have hden : 0 < pi * L1 + (1 - pi) * L0 := add_pos (mul_pos hpi0 hL1) (mul_pos h1pi hL0)
  have hsum : 0 < cFP + cFN := add_pos hFP hFN
  rw [div_le_div_iff₀ hsum hden]
  have hrhs : (cFP / cFN) * ((1 - pi) / pi) = (cFP * (1 - pi)) / (cFN * pi) := by ring
  rw [hrhs, div_le_div_iff₀ (mul_pos hFN hpi0) hL0]
  constructor <;> intro h <;> nlinarith

/-- Log-likelihood-ratio shift: the optimal EMT log-likelihood cutoff shifts from the
prior log-odds `log ((1 - π) / π)` by exactly `log (cFP / cFN)`. -/
theorem emt_log_likelihood_shift {cFP cFN pi L0 L1 : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN)
    (hpi0 : 0 < pi) (hpi1 : pi < 1) (hL0 : 0 < L0) (hL1 : 0 < L1) :
    emtThreshold cFP cFN ≤ bayesPosterior pi L0 L1 ↔
      Real.log (cFP / cFN) + Real.log ((1 - pi) / pi) ≤ Real.log (L1 / L0) := by
  rw [emt_likelihood_ratio_threshold hFP hFN hpi0 hpi1 hL0 hL1]
  have h1pi : 0 < 1 - pi := by linarith
  have hc : 0 < cFP / cFN := div_pos hFP hFN
  have ho : 0 < (1 - pi) / pi := div_pos h1pi hpi0
  have hl : 0 < L1 / L0 := div_pos hL1 hL0
  rw [← Real.log_mul hc.ne' ho.ne', Real.log_le_log_iff (mul_pos hc ho) hl]

end EMTThreshold

section FiniteCueEnvironment

variable {ι : Type*}

/-- Pointwise expected cost of choosing Boolean action `a` at posterior `p`. -/
def actionExpectedCost (cFP cFN p : ℝ) (a : Bool) : ℝ :=
  if a then actCost cFP p else noActCost cFN p

/-- False-positive rate of decision rule `d` over cue space `Ω` with weights `μ` and
posteriors `p`. -/
def falsePositiveRate (Ω : Finset ι) (μ p : ι → ℝ) (d : ι → Bool) : ℝ :=
  ∑ x ∈ Ω, μ x * (1 - p x) * (if d x then 1 else 0)

/-- False-negative rate of decision rule `d` over cue space `Ω`. -/
def falseNegativeRate (Ω : Finset ι) (μ p : ι → ℝ) (d : ι → Bool) : ℝ :=
  ∑ x ∈ Ω, μ x * p x * (if d x then 0 else 1)

/-- Expected total error cost of decision rule `d` under asymmetric costs `cFP, cFN`. -/
def expectedCost (Ω : Finset ι) (cFP cFN : ℝ) (μ p : ι → ℝ) (d : ι → Bool) : ℝ :=
  cFP * falsePositiveRate Ω μ p d + cFN * falseNegativeRate Ω μ p d

/-- Symmetric error rate (`1 - accuracy`), corresponding to unit error costs `cFP = cFN = 1`. -/
def errorRate (Ω : Finset ι) (μ p : ι → ℝ) (d : ι → Bool) : ℝ :=
  falsePositiveRate Ω μ p d + falseNegativeRate Ω μ p d

/-- The Bayes-optimal EMT threshold decision rule. -/
def emtRule (cFP cFN : ℝ) (p : ι → ℝ) (x : ι) : Bool :=
  decide (emtThreshold cFP cFN ≤ p x)

/-- The symmetric accuracy-maximizing decision rule (`p x ≥ 1 / 2`). -/
def accuracyRule (p : ι → ℝ) (x : ι) : Bool :=
  decide ((1 / 2 : ℝ) ≤ p x)

lemma expectedCost_eq_sum (Ω : Finset ι) (cFP cFN : ℝ) (μ p : ι → ℝ) (d : ι → Bool) :
    expectedCost Ω cFP cFN μ p d =
      ∑ x ∈ Ω, μ x * actionExpectedCost cFP cFN (p x) (d x) := by
  unfold expectedCost falsePositiveRate falseNegativeRate actionExpectedCost actCost noActCost
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases d x <;> simp <;> ring

lemma errorRate_eq_expectedCost (Ω : Finset ι) (μ p : ι → ℝ) (d : ι → Bool) :
    errorRate Ω μ p d = expectedCost Ω 1 1 μ p d := by
  unfold errorRate expectedCost
  ring

lemma accuracyRule_eq_emtRule (p : ι → ℝ) :
    accuracyRule p = emtRule 1 1 p := by
  funext x
  unfold accuracyRule emtRule emtThreshold
  norm_num

lemma actionExpectedCost_emtRule_le {cFP cFN p : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN)
    (a : Bool) :
    actionExpectedCost cFP cFN p (decide (emtThreshold cFP cFN ≤ p)) ≤
      actionExpectedCost cFP cFN p a := by
  by_cases hp : emtThreshold cFP cFN ≤ p
  · cases a
    · simp only [actionExpectedCost, decide_eq_true hp, ↓reduceIte, Bool.false_eq_true]
      exact (emt_act_optimal_iff hFP hFN).mpr hp
    · simp [actionExpectedCost, decide_eq_true hp]
  · cases a
    · simp [actionExpectedCost, decide_eq_false hp]
    · simp only [actionExpectedCost, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
      have hlt : p < emtThreshold cFP cFN := lt_of_not_ge hp
      have hnot := (emt_act_optimal_iff hFP hFN).not.mpr hp
      linarith

/-- Global optimality of the EMT rule: over any finite cue environment, `emtRule cFP cFN p`
minimizes expected error cost among ALL Boolean decision rules `d : ι → Bool`. -/
theorem emt_rule_minimizes_expectedCost {Ω : Finset ι} {cFP cFN : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN) {μ : ι → ℝ} (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    (p : ι → ℝ) (d : ι → Bool) :
    expectedCost Ω cFP cFN μ p (emtRule cFP cFN p) ≤ expectedCost Ω cFP cFN μ p d := by
  rw [expectedCost_eq_sum, expectedCost_eq_sum]
  refine sum_le_sum fun x hx => ?_
  exact mul_le_mul_of_nonneg_left (actionExpectedCost_emtRule_le hFP hFN (d x)) (hμ x hx)

/-- Global optimality of `accuracyRule` under symmetric error rate (`cFP = cFN = 1`). -/
theorem accuracy_rule_minimizes_errorRate {Ω : Finset ι} {μ : ι → ℝ}
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x) (p : ι → ℝ) (d : ι → Bool) :
    errorRate Ω μ p (accuracyRule p) ≤ errorRate Ω μ p d := by
  rw [errorRate_eq_expectedCost, errorRate_eq_expectedCost, accuracyRule_eq_emtRule]
  exact emt_rule_minimizes_expectedCost (by norm_num) (by norm_num) hμ p d

/-- Main anti-Kahneman / EMT divergence theorem (Haselton & Buss 2000):
When false negatives are costlier than false positives (`cFP < cFN`) and at least one
positive-probability cue `x₀ ∈ Ω` falls strictly inside the asymmetry wedge
`p* < p x₀ < 1 / 2`:
1. The "biased" EMT rule achieves **strictly lower expected cost** than the accuracy rule.
2. Scoring against symmetric accuracy **strictly misclassifies** the EMT rule as having a
   higher error rate (lower accuracy) than the accuracy rule.
3. The EMT rule exhibits a **strictly higher false-positive rate** than the accuracy rule. -/
theorem accuracy_misclassifies_emt_optimum {Ω : Finset ι} {cFP cFN : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN) (hasym : cFP < cFN)
    {μ p : ι → ℝ} (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    {x0 : ι} (hx0 : x0 ∈ Ω) (hμ0 : 0 < μ x0)
    (hwedge_lo : emtThreshold cFP cFN < p x0) (hwedge_hi : p x0 < 1 / 2) :
    expectedCost Ω cFP cFN μ p (emtRule cFP cFN p) <
        expectedCost Ω cFP cFN μ p (accuracyRule p) ∧
      errorRate Ω μ p (accuracyRule p) < errorRate Ω μ p (emtRule cFP cFN p) ∧
      falsePositiveRate Ω μ p (accuracyRule p) < falsePositiveRate Ω μ p (emtRule cFP cFN p) := by
  have hthresh_lt : emtThreshold cFP cFN < 1 / 2 := (emtThreshold_lt_half_iff hFP hFN).mpr hasym
  refine ⟨?_, ?_, ?_⟩
  · -- 1. EMT strictly beats Accuracy on expected cost
    rw [expectedCost_eq_sum, expectedCost_eq_sum]
    refine sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left
      (actionExpectedCost_emtRule_le hFP hFN (accuracyRule p x)) (hμ x hx)) ?_
    refine ⟨x0, hx0, mul_lt_mul_of_pos_left ?_ hμ0⟩
    have hemt : emtRule cFP cFN p x0 = true := decide_eq_true hwedge_lo.le
    have hacc : accuracyRule p x0 = false := decide_eq_false (not_le_of_gt hwedge_hi)
    rw [hemt, hacc]
    simp only [actionExpectedCost, ↓reduceIte, Bool.false_eq_true]
    exact (emt_act_strict_optimal_iff hFP hFN).mpr hwedge_lo
  · -- 2. Accuracy strictly scores EMT as having higher error rate
    rw [errorRate_eq_expectedCost, errorRate_eq_expectedCost, accuracyRule_eq_emtRule,
      expectedCost_eq_sum, expectedCost_eq_sum]
    refine sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left
      (actionExpectedCost_emtRule_le (by norm_num) (by norm_num) (emtRule cFP cFN p x))
      (hμ x hx)) ?_
    refine ⟨x0, hx0, mul_lt_mul_of_pos_left ?_ hμ0⟩
    have hemt : emtRule cFP cFN p x0 = true := decide_eq_true hwedge_lo.le
    have hacc : emtRule 1 1 p x0 = false := by
      unfold emtRule emtThreshold
      exact decide_eq_false (by linarith)
    rw [hemt, hacc]
    simp only [actionExpectedCost, actCost, noActCost, ↓reduceIte, Bool.false_eq_true]
    linarith
  · -- 3. EMT has strictly higher false-positive rate
    unfold falsePositiveRate
    refine sum_lt_sum ?_ ?_
    · intro x hx
      by_cases h12 : (1 / 2 : ℝ) ≤ p x
      · have hemt : emtRule cFP cFN p x = true := decide_eq_true (le_trans hthresh_lt.le h12)
        have hacc : accuracyRule p x = true := decide_eq_true h12
        rw [hemt, hacc]
      · have hacc : accuracyRule p x = false := decide_eq_false h12
        rw [hacc]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
        by_cases he : emtThreshold cFP cFN ≤ p x
        · have hemt : emtRule cFP cFN p x = true := decide_eq_true he
          rw [hemt]
          simp only [↓reduceIte, mul_one]
          have h1p : 0 ≤ 1 - p x := by linarith
          exact mul_nonneg (hμ x hx) h1p
        · have hemt : emtRule cFP cFN p x = false := decide_eq_false he
          rw [hemt]
          simp
    · refine ⟨x0, hx0, ?_⟩
      have hemt : emtRule cFP cFN p x0 = true := decide_eq_true hwedge_lo.le
      have hacc : accuracyRule p x0 = false := decide_eq_false (not_le_of_gt hwedge_hi)
      rw [hemt, hacc]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one]
      exact mul_pos hμ0 (by linarith)

/-- Counterexample / mismatch boundary: if an agent retains a false-positive-biased EMT
threshold (`cFP_old < cFN_old`) after the environment's true costs become symmetric or
reversed (`cFN_true ≤ cFP_true`), and positive cue mass lies in the wedge
`(p*_old, 1 / 2)`, then the biased rule is strictly *worse* in expected cost than the
symmetric accuracy rule. EMT bias is optimal only relative to matching cost asymmetry. -/
theorem emt_bias_fails_under_cost_reversal {Ω : Finset ι}
    {cFP_old cFN_old cFP_true cFN_true : ℝ}
    (hFPo : 0 < cFP_old) (hFNo : 0 < cFN_old) (hasym_old : cFP_old < cFN_old)
    (hFPt : 0 < cFP_true) (hFNt : 0 < cFN_true) (hrev : cFN_true ≤ cFP_true)
    {μ p : ι → ℝ} (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    {x0 : ι} (hx0 : x0 ∈ Ω) (hμ0 : 0 < μ x0)
    (hwedge_lo : emtThreshold cFP_old cFN_old < p x0) (hwedge_hi : p x0 < 1 / 2) :
    expectedCost Ω cFP_true cFN_true μ p (accuracyRule p) <
      expectedCost Ω cFP_true cFN_true μ p (emtRule cFP_old cFN_old p) := by
  have hthresh_old : emtThreshold cFP_old cFN_old < 1 / 2 :=
    (emtThreshold_lt_half_iff hFPo hFNo).mpr hasym_old
  rw [expectedCost_eq_sum, expectedCost_eq_sum]
  refine sum_lt_sum ?_ ?_
  · intro x hx
    by_cases h12 : (1 / 2 : ℝ) ≤ p x
    · have hemt : emtRule cFP_old cFN_old p x = true :=
        decide_eq_true (le_trans hthresh_old.le h12)
      have hacc : accuracyRule p x = true := decide_eq_true h12
      rw [hemt, hacc]
    · have hacc : accuracyRule p x = false := decide_eq_false h12
      rw [hacc]
      by_cases he : emtThreshold cFP_old cFN_old ≤ p x
      · have hemt : emtRule cFP_old cFN_old p x = true := decide_eq_true he
        rw [hemt]
        refine mul_le_mul_of_nonneg_left ?_ (hμ x hx)
        simp only [actionExpectedCost, actCost, noActCost, Bool.false_eq_true, ↓reduceIte]
        have hpx : p x < 1 / 2 := lt_of_not_ge h12
        nlinarith
      · have hemt : emtRule cFP_old cFN_old p x = false := decide_eq_false he
        rw [hemt]
  · refine ⟨x0, hx0, mul_lt_mul_of_pos_left ?_ hμ0⟩
    have hemt : emtRule cFP_old cFN_old p x0 = true := decide_eq_true hwedge_lo.le
    have hacc : accuracyRule p x0 = false := decide_eq_false (not_le_of_gt hwedge_hi)
    rw [hemt, hacc]
    simp only [actionExpectedCost, actCost, noActCost, Bool.false_eq_true, ↓reduceIte]
    nlinarith

/-- Explicit two-cue "smoke detector" witness (`cFP = 1`, `cFN = 9`, `p* = 1 / 10`,
equal cue weights `1 / 2`, posteriors `1 / 4` and `3 / 4`): EMT cuts expected cost from
`5 / 4` down to `1 / 2`, while symmetric accuracy scoring reports double the error rate
(`1 / 2` vs `1 / 4`). -/
theorem emt_smoke_detector_witness :
    let Ω : Finset (Fin 2) := Finset.univ
    let μ : Fin 2 → ℝ := fun _ => 1 / 2
    let p : Fin 2 → ℝ := fun i => if i = 0 then 1 / 4 else 3 / 4
    expectedCost Ω 1 9 μ p (emtRule 1 9 p) = 1 / 2 ∧
      expectedCost Ω 1 9 μ p (accuracyRule p) = 5 / 4 ∧
      errorRate Ω μ p (emtRule 1 9 p) = 1 / 2 ∧
      errorRate Ω μ p (accuracyRule p) = 1 / 4 := by
  intro Ω μ p
  have he0 : emtRule 1 9 p 0 = true := by
    unfold emtRule emtThreshold
    exact decide_eq_true (by norm_num [p])
  have he1 : emtRule 1 9 p 1 = true := by
    unfold emtRule emtThreshold
    exact decide_eq_true (by norm_num [p])
  have ha0 : accuracyRule p 0 = false := by
    unfold accuracyRule
    exact decide_eq_false (by norm_num [p])
  have ha1 : accuracyRule p 1 = true := by
    unfold accuracyRule
    exact decide_eq_true (by norm_num [p])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [expectedCost_eq_sum, Fin.sum_univ_two, he0, he1]
    simp only [actionExpectedCost, actCost, ↓reduceIte]
    norm_num [μ, p]
  · rw [expectedCost_eq_sum, Fin.sum_univ_two, ha0, ha1]
    simp only [actionExpectedCost, actCost, noActCost, Bool.false_eq_true, ↓reduceIte]
    norm_num [μ, p]
  · rw [errorRate_eq_expectedCost, expectedCost_eq_sum, Fin.sum_univ_two, he0, he1]
    simp only [actionExpectedCost, actCost, ↓reduceIte]
    norm_num [μ, p]
  · rw [errorRate_eq_expectedCost, expectedCost_eq_sum, Fin.sum_univ_two, ha0, ha1]
    simp only [actionExpectedCost, actCost, noActCost, Bool.false_eq_true, ↓reduceIte]
    norm_num [μ, p]

end FiniteCueEnvironment

section RecognitionHeuristic

/-!
## Goldstein & Gigerenzer (2002): Recognition Heuristic and the Less-Is-More Effect

In a reference class of `N ≥ 2` objects where an individual recognizes `n ≤ N` objects:
* On pairs with one recognized and one unrecognized object (fraction
  `2 n (N - n) / (N (N - 1))`), the recognition heuristic succeeds with environmental
  **recognition validity** `α ∈ [0, 1]`.
* On pairs with neither object recognized (fraction `(N - n)(N - n - 1) / (N (N - 1))`),
  guessing succeeds with probability `1 / 2`.
* On pairs with both objects recognized (fraction `n (n - 1) / (N (N - 1))`), cue-based
  knowledge ("full information" on known items) succeeds with **knowledge validity**
  `β ∈ [0, 1]`.

All environmental conditions (`N`, `α`, `β`) enter as explicit hypotheses in
`RecognitionEnvironment`.
-/

/-- Environmental hypotheses for the Goldstein & Gigerenzer (2002) recognition heuristic. -/
structure RecognitionEnvironment where
  N : ℕ
  hN : 2 ≤ N
  α : ℝ
  β : ℝ
  hα0 : 0 ≤ α
  hα1 : α ≤ 1
  hβ0 : 0 ≤ β
  hβ1 : β ≤ 1

/-- Exact proportion of correct paired comparisons under the recognition heuristic when
an agent recognizes `n` out of `N` objects (Goldstein & Gigerenzer 2002, Eq. 1). -/
def recognitionAccuracy (N : ℕ) (α β : ℝ) (n : ℕ) : ℝ :=
  (2 * (n : ℝ) * ((N : ℝ) - (n : ℝ)) * α +
    ((N : ℝ) - (n : ℝ)) * ((N : ℝ) - (n : ℝ) - 1) * (1 / 2) +
    (n : ℝ) * ((n : ℝ) - 1) * β) / ((N : ℝ) * ((N : ℝ) - 1))

lemma denom_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have : 1 < N := by omega
    exact_mod_cast this
  nlinarith

/-- Full recognition (`n = N`) reduces accuracy to cue-knowledge validity `β`. -/
theorem recognitionAccuracy_full {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) :
    recognitionAccuracy N α β N = β := by
  unfold recognitionAccuracy
  have hden : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := (denom_pos_of_two_le hN).ne'
  rw [div_eq_iff hden]
  ring

/-- Zero recognition (`n = 0`) yields chance accuracy `1 / 2`. -/
theorem recognitionAccuracy_zero {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) :
    recognitionAccuracy N α β 0 = 1 / 2 := by
  unfold recognitionAccuracy
  have hden : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := (denom_pos_of_two_le hN).ne'
  rw [div_eq_iff hden]
  ring

/-- Exact difference between partial recognition `n` and full recognition `N`. -/
theorem recognitionAccuracy_sub_full {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) (n : ℕ) :
    recognitionAccuracy N α β n - recognitionAccuracy N α β N =
      (((N : ℝ) - (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) *
        (2 * (n : ℝ) * (α - β) + ((N : ℝ) - (n : ℝ) - 1) * (1 / 2 - β)) := by
  rw [recognitionAccuracy_full hN]
  unfold recognitionAccuracy
  have hden : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := (denom_pos_of_two_le hN).ne'
  rw [div_mul_eq_mul_div, sub_eq_iff_eq_add, div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  ring

/-- Goldstein & Gigerenzer (2002) finite-class Less-Is-More Theorem:
recognizing `N - 1` objects (strictly less than full recognition `N`) differs from
full-information accuracy `β` by exactly `(2 / N) · (α - β)`, and therefore strictly
beats full information if and only if recognition validity `α` strictly exceeds
knowledge validity `β`. -/
theorem less_is_more_at_N_minus_one (E : RecognitionEnvironment) :
    recognitionAccuracy E.N E.α E.β (E.N - 1) - recognitionAccuracy E.N E.α E.β E.N =
      (2 / (E.N : ℝ)) * (E.α - E.β) := by
  have hN2 : 2 ≤ E.N := E.hN
  rw [recognitionAccuracy_sub_full hN2]
  have hsub : ((E.N - 1 : ℕ) : ℝ) = (E.N : ℝ) - 1 := Nat.cast_sub (by omega)
  rw [hsub]
  have hNpos : (0 : ℝ) < (E.N : ℝ) := by
    have : 0 < E.N := by omega
    exact_mod_cast this
  have hNm1 : (E.N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (E.N : ℝ) := by
      have : 1 < E.N := by omega
      exact_mod_cast this
    linarith
  have hden : (E.N : ℝ) * ((E.N : ℝ) - 1) ≠ 0 := mul_ne_zero hNpos.ne' hNm1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hden hNpos.ne']
  ring

/-- Equivalence form of finite-class Less-Is-More at `n = N - 1`:
partial recognition strictly beats full recognition iff `β < α`. -/
theorem less_is_more_iff (E : RecognitionEnvironment) :
    recognitionAccuracy E.N E.α E.β E.N < recognitionAccuracy E.N E.α E.β (E.N - 1) ↔
      E.β < E.α := by
  have hN2 : 2 ≤ E.N := E.hN
  have h := less_is_more_at_N_minus_one E
  have hNpos : (0 : ℝ) < (E.N : ℝ) := by
    have : 0 < E.N := by omega
    exact_mod_cast this
  have h2N : (0 : ℝ) < 2 / (E.N : ℝ) := div_pos (by norm_num) hNpos
  constructor
  · intro hlt
    have hpos : 0 < (2 / (E.N : ℝ)) * (E.α - E.β) := by linarith
    nlinarith
  · intro hba
    have hpos : 0 < (2 / (E.N : ℝ)) * (E.α - E.β) := mul_pos h2N (by linarith)
    linarith

/-- Environmental failure boundary (counterexample to universal Less-Is-More):
when knowledge validity is at least chance (`1 / 2 ≤ β`) and at least recognition
validity (`α ≤ β`), full recognition (`n = N`) dominates or ties EVERY partial
recognition level `n ≤ N`. -/
theorem full_information_dominates_when_knowledge_ge_recognition (E : RecognitionEnvironment)
    (hβhalf : 1 / 2 ≤ E.β) (hαβ : E.α ≤ E.β) {n : ℕ} (hn : n ≤ E.N) :
    recognitionAccuracy E.N E.α E.β n ≤ recognitionAccuracy E.N E.α E.β E.N := by
  have hdiff := recognitionAccuracy_sub_full E.hN E.α E.β n
  have hden : (0 : ℝ) < (E.N : ℝ) * ((E.N : ℝ) - 1) := denom_pos_of_two_le E.hN
  have hnonpos : recognitionAccuracy E.N E.α E.β n - recognitionAccuracy E.N E.α E.β E.N ≤ 0 := by
    rw [hdiff]
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simp
    · have hNmn : (0 : ℝ) ≤ (E.N : ℝ) - (n : ℝ) := by
        have : (n : ℝ) ≤ (E.N : ℝ) := by exact_mod_cast hn
        linarith
      have hNmn1 : (0 : ℝ) ≤ (E.N : ℝ) - (n : ℝ) - 1 := by
        have : n + 1 ≤ E.N := hlt
        have : (n : ℝ) + 1 ≤ (E.N : ℝ) := by exact_mod_cast this
        linarith
      have hfac1 : 0 ≤ ((E.N : ℝ) - (n : ℝ)) / ((E.N : ℝ) * ((E.N : ℝ) - 1)) :=
        div_nonneg hNmn hden.le
      have hterm1 : 2 * (n : ℝ) * (E.α - E.β) ≤ 0 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hterm2 : ((E.N : ℝ) - (n : ℝ) - 1) * (1 / 2 - E.β) ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hfac1 (by linarith)
  linarith

/-- Continuous (large-`N`) recognition-heuristic accuracy as a function of recognized
fraction `x ∈ [0, 1]`. -/
def continuousRecognitionAccuracy (α β x : ℝ) : ℝ :=
  2 * x * (1 - x) * α + (1 - x) ^ 2 * (1 / 2) + x ^ 2 * β

/-- Optimal recognized fraction in the continuous Goldstein & Gigerenzer (2002) model
under the ecological condition `1 / 2 < α` and `β < α`. -/
def optimalRecognitionFraction (α β : ℝ) : ℝ :=
  (α - 1 / 2) / (2 * α - β - 1 / 2)

/-- Continuous Less-Is-More Theorem: under the stated environmental hypotheses
`1 / 2 < α` and `β < α`, `x* = (α - 1/2) / (2α - β - 1/2)` lies strictly in `(0, 1)`,
is the unique global maximizer of `continuousRecognitionAccuracy α β`, and strictly
beats both full recognition (`x = 1`, accuracy `β`) and zero recognition (`x = 0`,
accuracy `1 / 2`). -/
theorem less_is_more_continuous_optimum {α β : ℝ} (hα : 1 / 2 < α) (hβα : β < α) :
    let xStar := optimalRecognitionFraction α β
    (0 < xStar ∧ xStar < 1) ∧
      (∀ x : ℝ, x ≠ xStar →
        continuousRecognitionAccuracy α β x < continuousRecognitionAccuracy α β xStar) ∧
      continuousRecognitionAccuracy α β 1 < continuousRecognitionAccuracy α β xStar ∧
      continuousRecognitionAccuracy α β 0 < continuousRecognitionAccuracy α β xStar := by
  intro xStar
  have hA : 0 < 2 * α - β - 1 / 2 := by linarith
  have hx0 : 0 < xStar := div_pos (by linarith) hA
  have hx1 : xStar < 1 := by
    unfold xStar optimalRecognitionFraction
    rw [div_lt_one hA]
    linarith
  have hquad : ∀ x : ℝ,
      continuousRecognitionAccuracy α β xStar - continuousRecognitionAccuracy α β x =
        (2 * α - β - 1 / 2) * (x - xStar) ^ 2 := by
    intro x
    have hxmul : (2 * α - β - 1 / 2) * xStar = α - 1 / 2 := by
      unfold xStar optimalRecognitionFraction
      exact mul_div_cancel₀ _ hA.ne'
    have hident :
        continuousRecognitionAccuracy α β xStar - continuousRecognitionAccuracy α β x -
          (2 * α - β - 1 / 2) * (x - xStar) ^ 2 =
        2 * (xStar - x) * ((α - 1 / 2) - (2 * α - β - 1 / 2) * xStar) := by
      unfold continuousRecognitionAccuracy
      ring
    rw [hxmul, sub_self, mul_zero] at hident
    linarith
  have hmax : ∀ x : ℝ, x ≠ xStar →
      continuousRecognitionAccuracy α β x < continuousRecognitionAccuracy α β xStar := by
    intro x hne
    have hsq : 0 < (x - xStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpos : 0 < (2 * α - β - 1 / 2) * (x - xStar) ^ 2 := mul_pos hA hsq
    linarith [hquad x]
  exact ⟨⟨hx0, hx1⟩, hmax, hmax 1 hx1.ne', hmax 0 hx0.ne⟩

/-- Continuous environmental failure boundary: when `1 / 2 ≤ β` and `α ≤ β`, full
recognition (`x = 1`) dominates or ties every recognition fraction `x ∈ [0, 1]`. -/
theorem continuous_full_information_dominates {α β x : ℝ}
    (hβhalf : 1 / 2 ≤ β) (hαβ : α ≤ β) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    continuousRecognitionAccuracy α β x ≤ continuousRecognitionAccuracy α β 1 := by
  unfold continuousRecognitionAccuracy
  have hdiff :
      (2 * x * (1 - x) * α + (1 - x) ^ 2 * (1 / 2) + x ^ 2 * β) -
        (2 * 1 * (1 - 1) * α + (1 - 1) ^ 2 * (1 / 2) + 1 ^ 2 * β) =
      2 * x * (1 - x) * (α - β) + (1 - x) ^ 2 * (1 / 2 - β) := by ring
  have hnonpos : 2 * x * (1 - x) * (α - β) + (1 - x) ^ 2 * (1 / 2 - β) ≤ 0 := by
    have h1 : 2 * x * (1 - x) * (α - β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) hx0) (by linarith)) (by linarith)
    have h2 : (1 - x) ^ 2 * (1 / 2 - β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  linarith

end RecognitionHeuristic

end

end Unification.Anthro.ErrorManagement

#print axioms Unification.Anthro.ErrorManagement.affine_threshold_iff
#print axioms Unification.Anthro.ErrorManagement.affine_threshold_lt_iff
#print axioms Unification.Anthro.ErrorManagement.emt_gain_affine
#print axioms Unification.Anthro.ErrorManagement.emt_act_optimal_iff
#print axioms Unification.Anthro.ErrorManagement.emtThreshold_lt_half_iff
#print axioms Unification.Anthro.ErrorManagement.emtThreshold_gt_half_iff
#print axioms Unification.Anthro.ErrorManagement.emtThreshold_eq_half_iff
#print axioms Unification.Anthro.ErrorManagement.emt_likelihood_ratio_threshold
#print axioms Unification.Anthro.ErrorManagement.emt_log_likelihood_shift
#print axioms Unification.Anthro.ErrorManagement.emt_rule_minimizes_expectedCost
#print axioms Unification.Anthro.ErrorManagement.accuracy_rule_minimizes_errorRate
#print axioms Unification.Anthro.ErrorManagement.accuracy_misclassifies_emt_optimum
#print axioms Unification.Anthro.ErrorManagement.emt_bias_fails_under_cost_reversal
#print axioms Unification.Anthro.ErrorManagement.emt_smoke_detector_witness
#print axioms Unification.Anthro.ErrorManagement.recognitionAccuracy_full
#print axioms Unification.Anthro.ErrorManagement.recognitionAccuracy_zero
#print axioms Unification.Anthro.ErrorManagement.recognitionAccuracy_sub_full
#print axioms Unification.Anthro.ErrorManagement.less_is_more_at_N_minus_one
#print axioms Unification.Anthro.ErrorManagement.less_is_more_iff
#print axioms Unification.Anthro.ErrorManagement.full_information_dominates_when_knowledge_ge_recognition
#print axioms Unification.Anthro.ErrorManagement.less_is_more_continuous_optimum
#print axioms Unification.Anthro.ErrorManagement.continuous_full_information_dominates
