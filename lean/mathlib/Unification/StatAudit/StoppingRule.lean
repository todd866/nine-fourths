import Unification.StatAudit.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Proportional likelihoods versus tail p-values (stopping-rule blind spot)

Observing `s` successes and `k ≥ 1` failures under a fixed-sample design (`n = s + k`
trials) and under a stop-at-`k`-th-failure design produces likelihood functions that are
strictly proportional in the success probability `θ` (differing only by the parameter-free
constant `(s + k) / k`), so the observed counts and all pairwise likelihood ratios agree
identically. Yet the sampling distributions — and hence the one-sided upper-tail p-values —
differ. For `s = 5`, `k = 1`, and null `θ₀ = 1 / 2`, the fixed-sample tail probability is
`7 / 64` (> `0.05`) while the stop-at-first-failure tail probability is `1 / 32` (< `0.05`).
-/

noncomputable section
namespace Unification.StatAudit

open Finset

/-- Sampling design producing a count of successes and failures. -/
inductive StoppingDesign where
  /-- Fixed total sample size `n = s + k`. -/
  | fixedSample
  /-- Continue independent trials until the `k`-th failure is observed (`k ≥ 1`). -/
  | stopAtFailure
deriving DecidableEq, Repr

/-- Binomial likelihood of observing `s` successes in `s + k` fixed trials at parameter `θ`. -/
def binomLikelihood (s k : ℕ) (θ : ℝ) : ℝ :=
  (Nat.choose (s + k) s : ℝ) * θ ^ s * (1 - θ) ^ k

/-- Negative-binomial likelihood of observing `s` successes before the `k`-th failure (`k ≥ 1`)
at parameter `θ`. -/
def negBinomLikelihood (s k : ℕ) (θ : ℝ) : ℝ :=
  (Nat.choose (s + k - 1) s : ℝ) * θ ^ s * (1 - θ) ^ k

/-- Combinatorial ratio relating fixed-sample and stop-at-`k`-th-failure counts. -/
theorem choose_ratio_stopping (s k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose (s + k) s : ℝ) * (k : ℝ) =
      (Nat.choose (s + k - 1) s : ℝ) * ((s + k : ℝ)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnat : (s + k').choose s * (s + k' + 1) = (s + k' + 1).choose s * (k' + 1) := by
    have h := Nat.choose_mul_succ_eq (s + k') s
    have hsub : s + k' + 1 - s = k' + 1 := by omega
    rwa [hsub] at h
  have hcast :
      ((s + k').choose s : ℝ) * ((s + k' + 1 : ℕ) : ℝ) =
        ((s + k' + 1).choose s : ℝ) * ((k' + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hsub1 : s + (k' + 1) - 1 = s + k' := by omega
  have hadd1 : s + (k' + 1) = s + k' + 1 := by omega
  rw [hsub1, hadd1]
  push_cast at hcast ⊢
  linarith

/-- Proportionality factor `(s + k) / k` is strictly positive for `k ≥ 1`. -/
theorem likelihood_ratio_const_pos (s k : ℕ) (hk : 1 ≤ k) :
    0 < ((s + k : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk_pos : (0 : ℝ) < (s : ℝ) + (k : ℝ) := by positivity
  exact div_pos hsk_pos hk_pos

/-- General likelihood proportionality: for any `s` successes and `k ≥ 1` failures, the
fixed-sample likelihood is `((s + k) / k)` times the stop-at-`k`-th-failure likelihood for
every parameter `θ : ℝ`. -/
theorem likelihood_proportional (s k : ℕ) (hk : 1 ≤ k) (θ : ℝ) :
    binomLikelihood s k θ = ((s + k : ℝ) / (k : ℝ)) * negBinomLikelihood s k θ := by
  unfold binomLikelihood negBinomLikelihood
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hchoose := choose_ratio_stopping s k hk
  have hdiv : (Nat.choose (s + k) s : ℝ) =
      ((s + k : ℝ) / (k : ℝ)) * (Nat.choose (s + k - 1) s : ℝ) := by
    field_simp [hk0]
    linarith
  rw [hdiv]
  ring

/-- Existential form of likelihood proportionality with a parameter-independent positive factor. -/
theorem exists_likelihood_proportional (s k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, binomLikelihood s k θ = c * negBinomLikelihood s k θ :=
  ⟨(s + k : ℝ) / (k : ℝ), likelihood_ratio_const_pos s k hk, likelihood_proportional s k hk⟩

/-- One-sided upper-tail probability `P(X ≥ s)` under the fixed-sample design (`n = s + k`). -/
def binomUpperTail (s k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc s (s + k), (Nat.choose (s + k) j : ℝ) * θ ^ j * (1 - θ) ^ (s + k - j)

/-- One-sided upper-tail probability `P(Y ≥ s) = 1 - P(Y < s)` under the stop-at-`k`-th-failure
design. -/
def negBinomUpperTail (s k : ℕ) (θ : ℝ) : ℝ :=
  1 - ∑ j ∈ Finset.range s, negBinomLikelihood j k θ

/-- Numeric witness (fixed sample): for `s = 5`, `k = 1`, `θ₀ = 1 / 2`, the upper-tail
p-value is `7 / 64`. -/
theorem binomUpperTail_5_1 : binomUpperTail 5 1 (1 / 2) = 7 / 64 := by
  unfold binomUpperTail
  have hIcc : Finset.Icc 5 (5 + 1) = ({5, 6} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide : (5 : ℕ) ≠ 6)]
  norm_num [Nat.choose]

/-- Numeric witness (stop at first failure): for `s = 5`, `k = 1`, `θ₀ = 1 / 2`, the upper-tail
p-value is `1 / 32`. -/
theorem negBinomUpperTail_5_1 : negBinomUpperTail 5 1 (1 / 2) = 1 / 32 := by
  unfold negBinomUpperTail negBinomLikelihood
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]

/-- The two upper-tail probabilities differ on the same observed data `(s = 5, k = 1)` at
`θ₀ = 1 / 2` (`7 / 64 ≠ 1 / 32`). -/
theorem upperTail_5_1_ne :
    binomUpperTail 5 1 (1 / 2) ≠ negBinomUpperTail 5 1 (1 / 2) := by
  rw [binomUpperTail_5_1, negBinomUpperTail_5_1]
  norm_num

/-! ### Shared `BlindSpot` packaging -/

/-- A Bernoulli experiment recording the sampling design, observed success/failure counts
(`failures ≥ 1`), and null hypothesis parameter `nullParam`. -/
structure StoppingExperiment where
  /-- Sampling protocol (fixed sample size vs stop at `k`-th failure). -/
  design : StoppingDesign
  /-- Observed number of successes. -/
  successes : ℕ
  /-- Observed number of failures. -/
  failures : ℕ
  /-- At least one failure is observed. -/
  failures_pos : 1 ≤ failures
  /-- Null hypothesis parameter `θ₀`. -/
  nullParam : ℝ

/-- Likelihood function of the experiment evaluated at parameter `θ`. -/
def StoppingExperiment.likelihood (e : StoppingExperiment) (θ : ℝ) : ℝ :=
  match e.design with
  | .fixedSample => binomLikelihood e.successes e.failures θ
  | .stopAtFailure => negBinomLikelihood e.successes e.failures θ

/-- One-sided upper-tail p-value of the experiment under its design at `e.nullParam`. -/
def StoppingExperiment.upperTailPValue (e : StoppingExperiment) : ℝ :=
  match e.design with
  | .fixedSample => binomUpperTail e.successes e.failures e.nullParam
  | .stopAtFailure => negBinomUpperTail e.successes e.failures e.nullParam

/-- Statistic: observed counts `(s, k)`, null parameter `θ₀`, and the full pairwise
likelihood-ratio function `(θ₁, θ₂) ↦ L(θ₁) / L(θ₂)` (everything invariant under positive
rescaling of the likelihood). -/
def likelihoodProfile (e : StoppingExperiment) : (ℕ × ℕ × ℝ) × (ℝ → ℝ → ℝ) :=
  ((e.successes, e.failures, e.nullParam), fun θ₁ θ₂ => e.likelihood θ₁ / e.likelihood θ₂)

/-- Property: the one-sided upper-tail p-value lies strictly below significance threshold `α`. -/
def PValueBelow (α : ℝ) (e : StoppingExperiment) : Prop :=
  e.upperTailPValue < α

/-- Witness A: stop-at-first-failure design observing 5 successes and 1 failure at `θ₀ = 1 / 2`. -/
def stopAtFirstFailureWitness : StoppingExperiment where
  design := .stopAtFailure
  successes := 5
  failures := 1
  failures_pos := le_rfl
  nullParam := 1 / 2

/-- Witness B: fixed-sample design (`n = 6`) observing 5 successes and 1 failure at `θ₀ = 1 / 2`. -/
def fixedSampleWitness : StoppingExperiment where
  design := .fixedSample
  successes := 5
  failures := 1
  failures_pos := le_rfl
  nullParam := 1 / 2

/-- Any fixed-sample experiment and stop-at-`k`-th-failure experiment with the same counts and
null parameter share the exact same likelihood profile. -/
theorem likelihoodProfile_eq_of_same_counts (s k : ℕ) (hk : 1 ≤ k) (θ₀ : ℝ) :
    likelihoodProfile ⟨.stopAtFailure, s, k, hk, θ₀⟩ =
      likelihoodProfile ⟨.fixedSample, s, k, hk, θ₀⟩ := by
  unfold likelihoodProfile
  congr 1
  funext θ₁ θ₂
  dsimp [StoppingExperiment.likelihood]
  rw [likelihood_proportional s k hk θ₁, likelihood_proportional s k hk θ₂]
  have hc : ((s + k : ℝ) / (k : ℝ)) ≠ 0 := (likelihood_ratio_const_pos s k hk).ne'
  rw [mul_div_mul_left _ _ hc]

/-- Blind spot: the observed counts and full likelihood function (up to proportionality) cannot
decide whether the one-sided p-value is below `0.05` (`1 / 20`). -/
theorem stoppingRule_blindSpot :
    BlindSpot likelihoodProfile (PValueBelow (1 / 20)) :=
  BlindSpot.ofPair
    stopAtFirstFailureWitness
    fixedSampleWitness
    (likelihoodProfile_eq_of_same_counts 5 1 le_rfl (1 / 2))
    (by
      unfold PValueBelow StoppingExperiment.upperTailPValue stopAtFirstFailureWitness
      dsimp only
      rw [negBinomUpperTail_5_1]
      norm_num)
    (by
      unfold PValueBelow StoppingExperiment.upperTailPValue fixedSampleWitness
      dsimp only
      rw [binomUpperTail_5_1]
      norm_num)

/-- Corollary: no predicate on the observed counts and likelihood ratios decides whether the
frequentist p-value falls below `0.05`. -/
theorem stoppingRule_not_decidable :
    ¬ ∃ g : ((ℕ × ℕ × ℝ) × (ℝ → ℝ → ℝ)) → Prop,
      ∀ e : StoppingExperiment, g (likelihoodProfile e) ↔ PValueBelow (1 / 20) e :=
  stoppingRule_blindSpot.not_decidable_by_stat

end Unification.StatAudit
end
