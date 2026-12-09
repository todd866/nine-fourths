/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Flagellar Hook-Length Control via the FliK Stochastic Molecular Ruler

**Tier A** — standard stochastic biophysics (discrete ruler-gated termination / infrequent
molecular ruler model of bacterial flagellar hook assembly; Moriya et al. 2006, *J. Mol. Biol.*
359:466–478; Erhardt et al. 2011, *EMBO J.* 30:2948–2961), upstreamable, no programme ontology.
The Tier-B measurement-cut reading lives solely in `docs/MOTORS.md`.

During hook polymerization, hook subunits are exported incrementally (`k = 0, 1, 2, ...`).
Intermittently secreted FliK ruler molecules measure hook length: while `k < L_R` (ruler
length `L_R`), the FliK C-terminus cannot productively engage the FlhB export gate, so the
specificity-switch probability is `0`. Once `k ≥ L_R`, each growth increment triggers the
export-specificity switch (halting hook growth and switching to filament secretion) with
probability `p(k) ∈ (0, 1]` controlled by ruler stiffness / interaction efficiency.

## Main results (`PROVED` in the stochastic ruler model)

1. **General ruler lower bound (`survival_eq_one_of_le`, `termProb_eq_zero_of_lt`,
   `survival_lt_of_hazard_lt`):**
   - For any ruler with `p(k) = 0` for `k < L_R`, survival is identically `1` up to `L_R` and
     the hook-length termination probability vanishes identically for every `k < L_R` (no hook
     terminates below ruler length `L_R`).
   - Increasing the switching hazard above `L_R` strictly lowers the survival tail `P(L ≥ k)`
     for every `k > L_R`.
2. **Stiff-ruler geometric law (`StiffRuler`):**
   With ruler length `L_R : ℕ` and constant post-threshold switching probability (ruler
   stiffness parameter) `s ∈ (0, 1]`, termination probability at length `k` is
   `P(L = k) = 0` for `k < L_R` and `P(L = L_R + m) = s · (1 - s)^m`:
   - **Exact normalization (`tsum_shifted_prob_eq_one`):** `∑' k, P(L = k) = 1`.
   - **Exact mean (`tsum_meanLength`, `rulerLen_le_meanLength`):**
     `E[L] = L_R + (1 - s) / s ≥ L_R`, strictly decreasing toward `L_R` as `s → 1⁻`.
   - **Exact variance narrowing with ruler stiffness (`variance_eq_second_sub_mean_sq`,
     `varianceLength_strictAnti`, `varianceLength_at_one`):**
     `Var(L) = (1 - s) / s²` is strictly decreasing in stiffness `s ∈ (0, 1]` and vanishes at
     a perfectly stiff ruler (`s = 1`).
   - **Monotone tail narrowing (`tailProb_strictAnti`):**
     `P(L ≥ L_R + m) = (1 - s)^m` is strictly decreasing in `s` for every `m ≥ 1`.
-/

namespace Unification.CellBio.Motors.HookRuler

open Finset Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Section 1: General Stochastic Ruler Model -/

/-- A general discrete-step stochastic ruler model with ruler threshold `rulerLen` and
length-dependent FlhB specificity-switch hazard `hazard k ∈ [0, 1]`, vanishing strictly below
`rulerLen`. -/
structure StochasticRuler where
  /-- Molecular ruler threshold length `L_R` (in discrete growth increments). -/
  rulerLen : ℕ
  /-- Per-step probability `p(k)` of triggering the export-specificity switch at length `k`. -/
  hazard : ℕ → ℝ
  /-- Hazard is bounded in `[0, 1]`. -/
  hazard_nonneg : ∀ k, 0 ≤ hazard k
  hazard_le_one : ∀ k, hazard k ≤ 1
  /-- Below ruler length `L_R`, FliK cannot engage FlhB, so the switch probability is `0`. -/
  subthreshold_zero : ∀ k, k < rulerLen → hazard k = 0

namespace StochasticRuler

variable (R : StochasticRuler)

/-- Survival probability `S(k) = P(L ≥ k) = ∏_{j < k} (1 - hazard j)`. -/
def survival (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - R.hazard j)

/-- Termination probability mass at length `k`: `P(L = k) = S(k) · hazard(k)`. -/
def termProb (k : ℕ) : ℝ :=
  R.survival k * R.hazard k

theorem survival_nonneg (k : ℕ) : 0 ≤ R.survival k :=
  Finset.prod_nonneg fun j _ => sub_nonneg.mpr (R.hazard_le_one j)

theorem termProb_nonneg (k : ℕ) : 0 ≤ R.termProb k :=
  mul_nonneg (R.survival_nonneg k) (R.hazard_nonneg k)

/-- Survival stays identically `1` for every length `k ≤ L_R`. -/
theorem survival_eq_one_of_le {k : ℕ} (hk : k ≤ R.rulerLen) : R.survival k = 1 := by
  unfold survival
  refine Finset.prod_eq_one fun j hj => ?_
  have hjlt : j < R.rulerLen := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  rw [R.subthreshold_zero j hjlt, sub_zero]

/-- **Lower bound by ruler length (`PROVED`):**
the termination probability vanishes identically for every length strictly below `L_R`. -/
theorem termProb_eq_zero_of_lt {k : ℕ} (hk : k < R.rulerLen) : R.termProb k = 0 := by
  unfold termProb
  rw [R.subthreshold_zero k hk, mul_zero]

/-- Telescoping cumulative distribution: `∑_{k < n} P(L = k) = 1 - S(n)`. -/
theorem sum_termProb_eq_one_sub_survival (n : ℕ) :
    ∑ k ∈ Finset.range n, R.termProb k = 1 - R.survival n := by
  induction n with
  | zero => simp [survival]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold termProb survival
      rw [Finset.prod_range_succ]
      ring

/-- Every finite truncation of the expected hook length satisfies `∑_{k < n} S(k) ≥ L_R`
once `n ≥ L_R` (since `S(k) = 1` for `k < L_R`). -/
theorem sum_survival_ge_rulerLen {n : ℕ} (hn : R.rulerLen ≤ n) :
    (R.rulerLen : ℝ) ≤ ∑ k ∈ Finset.range n, R.survival k := by
  have hsub : Finset.range R.rulerLen ⊆ Finset.range n := Finset.range_mono hn
  have hle : ∑ k ∈ Finset.range R.rulerLen, R.survival k ≤ ∑ k ∈ Finset.range n, R.survival k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => R.survival_nonneg k
  have hconst : ∑ k ∈ Finset.range R.rulerLen, R.survival k = (R.rulerLen : ℝ) := by
    have h1 : ∀ k ∈ Finset.range R.rulerLen, R.survival k = 1 := fun k hk =>
      R.survival_eq_one_of_le (Finset.mem_range.mp hk).le
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  linarith

/-- **Stochastic dominance under higher ruler switching hazard (`PROVED`):**
for two rulers with the same threshold `L_R`, if `R₂` has strictly higher switching probability
above `L_R` (and `R₁.hazard k < 1`), then `R₂` has strictly smaller survival tail
`S₂(k) < S₁(k)` for every `k > L_R`. -/
theorem survival_lt_of_hazard_lt {R₁ R₂ : StochasticRuler}
    (hlen : R₁.rulerLen = R₂.rulerLen)
    (hlt : ∀ k, R₁.rulerLen ≤ k → R₁.hazard k < R₂.hazard k)
    {k : ℕ} (hk : R₁.rulerLen < k) :
    R₂.survival k < R₁.survival k := by
  unfold survival
  have hsplit (R : StochasticRuler) (hL : R.rulerLen ≤ k) :
      ∏ j ∈ Finset.range k, (1 - R.hazard j) =
        ∏ j ∈ Finset.Ico R.rulerLen k, (1 - R.hazard j) := by
    have hunion : Finset.range R.rulerLen ∪ Finset.Ico R.rulerLen k = Finset.range k := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range R.rulerLen) (Finset.Ico R.rulerLen k) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [← hunion, Finset.prod_union hdisj]
    have h1 : ∏ j ∈ Finset.range R.rulerLen, (1 - R.hazard j) = 1 :=
      Finset.prod_eq_one fun j hj => by
        rw [R.subthreshold_zero j (Finset.mem_range.mp hj), sub_zero]
    rw [h1, one_mul]
  rw [hsplit R₁ hk.le, hsplit R₂ (hlen ▸ hk.le), ← hlen]
  have hstep : ∀ j ∈ Finset.Ico R₁.rulerLen k, 0 ≤ 1 - R₂.hazard j ∧
      1 - R₂.hazard j < 1 - R₁.hazard j := by
    intro j hj
    have hjL : R₁.rulerLen ≤ j := (Finset.mem_Ico.mp hj).1
    exact ⟨sub_nonneg.mpr (R₂.hazard_le_one j), sub_lt_sub_left (hlt j hjL) 1⟩
  have hne : (Finset.Ico R₁.rulerLen k).Nonempty := ⟨R₁.rulerLen, Finset.mem_Ico.mpr ⟨le_rfl, hk⟩⟩
  clear hsplit
  induction s : Finset.Ico R₁.rulerLen k using Finset.cons_induction with
  | empty => simp [s] at hne
  | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have ha_mem : a ∈ Finset.Ico R₁.rulerLen k := by rw [s]; exact Finset.mem_cons_self a t
      obtain ⟨ha_nn, ha_lt⟩ := hstep a ha_mem
      have ha1_pos : 0 < 1 - R₁.hazard a := lt_of_le_of_lt ha_nn ha_lt
      by_cases ht : t = ∅
      · subst ht; simpa using ha_lt
      · have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
        have ht_sub : ∀ j ∈ t, 0 ≤ 1 - R₂.hazard j ∧ 1 - R₂.hazard j < 1 - R₁.hazard j :=
          fun j hj => hstep j (by rw [s]; exact Finset.mem_cons.mpr (Or.inr hj))
        have ht_le : ∏ j ∈ t, (1 - R₂.hazard j) ≤ ∏ j ∈ t, (1 - R₁.hazard j) := by
          clear ih ha ha_mem ha_nn ha_lt ha1_pos ht ht_ne s
          induction t using Finset.cons_induction with
          | empty => simp
          | cons b u hb ihu =>
              rw [Finset.prod_cons, Finset.prod_cons]
              have hb_sub := ht_sub b (Finset.mem_cons_self b u)
              have hu_sub : ∀ j ∈ u, 0 ≤ 1 - R₂.hazard j ∧ 1 - R₂.hazard j < 1 - R₁.hazard j :=
                fun j hj => ht_sub j (Finset.mem_cons.mpr (Or.inr hj))
              have hu_le := ihu hu_sub
              have hu_nn : 0 ≤ ∏ j ∈ u, (1 - R₂.hazard j) :=
                Finset.prod_nonneg fun j hj => (hu_sub j hj).1
              have hb1_nn : 0 ≤ 1 - R₁.hazard b := le_trans hb_sub.1 hb_sub.2.le
              exact mul_le_mul hb_sub.2.le hu_le hu_nn hb1_nn
        have ht1_pos : 0 < ∏ j ∈ t, (1 - R₁.hazard j) :=
          Finset.prod_pos fun j hj => lt_of_le_of_lt (ht_sub j hj).1 (ht_sub j hj).2
        have h2_nn : 0 ≤ ∏ j ∈ t, (1 - R₂.hazard j) :=
          Finset.prod_nonneg fun j hj => (ht_sub j hj).1
        calc
          (1 - R₂.hazard a) * ∏ j ∈ t, (1 - R₂.hazard j)
              ≤ (1 - R₂.hazard a) * ∏ j ∈ t, (1 - R₁.hazard j) :=
                mul_le_mul_of_nonneg_left ht_le ha_nn
          _ < (1 - R₁.hazard a) * ∏ j ∈ t, (1 - R₁.hazard j) :=
                mul_lt_mul_of_pos_right ha_lt ht1_pos

end StochasticRuler

/-! ### Section 2: Stiff-Ruler Geometric Model (Exact Mean, Variance, and Narrowing) -/

/-- Constant-stiffness stochastic ruler with threshold `L_R` and post-threshold switching
probability `stiffness ∈ (0, 1]`. -/
structure StiffRuler where
  rulerLen : ℕ
  stiffness : ℝ
  hstiff_pos : 0 < stiffness
  hstiff_le_one : stiffness ≤ 1

namespace StiffRuler

variable (R : StiffRuler)

/-- Associated `StochasticRuler` with `hazard k = if k < L_R then 0 else s`. -/
def toStochasticRuler : StochasticRuler where
  rulerLen := R.rulerLen
  hazard := fun k => if k < R.rulerLen then 0 else R.stiffness
  hazard_nonneg := fun k => by split_ifs <;> linarith [R.hstiff_pos]
  hazard_le_one := fun k => by split_ifs <;> linarith [R.hstiff_le_one]
  subthreshold_zero := fun k hk => ite_eq_left hk

/-- Exact tail probability `P(L ≥ L_R + m) = (1 - s)^m`. -/
def tailProb (m : ℕ) : ℝ :=
  (1 - R.stiffness) ^ m

/-- Exact termination probability mass `P(L = k)`. -/
def prob (k : ℕ) : ℝ :=
  if k < R.rulerLen then 0 else R.stiffness * (1 - R.stiffness) ^ (k - R.rulerLen)

/-- Closed-form expected hook length `E[L] = L_R + (1 - s) / s`. -/
def meanLength : ℝ :=
  (R.rulerLen : ℝ) + (1 - R.stiffness) / R.stiffness

/-- Closed-form hook-length variance `Var(L) = (1 - s) / s²`. -/
def varianceLength : ℝ :=
  (1 - R.stiffness) / R.stiffness ^ 2

/-- `toStochasticRuler.survival (L_R + m) = (1 - s)^m`. -/
theorem survival_add_eq (m : ℕ) :
    R.toStochasticRuler.survival (R.rulerLen + m) = R.tailProb m := by
  induction m with
  | zero =>
      rw [Nat.add_zero, tailProb, pow_zero]
      exact R.toStochasticRuler.survival_eq_one_of_le le_rfl
  | succ m ih =>
      unfold StochasticRuler.survival at ih ⊢
      rw [← Nat.add_assoc, Finset.prod_range_succ, ih]
      have hnot : ¬ (R.rulerLen + m < R.rulerLen) := by omega
      simp [toStochasticRuler, hnot, tailProb, pow_succ]

/-- `toStochasticRuler.termProb k = R.prob k` for every `k : ℕ`. -/
theorem termProb_eq_prob (k : ℕ) :
    R.toStochasticRuler.termProb k = R.prob k := by
  by_cases hk : k < R.rulerLen
  · simp [StochasticRuler.termProb, prob, hk, toStochasticRuler]
  · have hge : R.rulerLen ≤ k := Nat.le_of_not_lt hk
    have hkeq : k = R.rulerLen + (k - R.rulerLen) := (Nat.add_sub_of_le hge).symm
    unfold StochasticRuler.termProb prob
    rw [ite_eq_right hk]
    conv_lhs => rw [hkeq, R.survival_add_eq (k - R.rulerLen)]
    simp [toStochasticRuler, tailProb, mul_comm]

/-- Helper geometric series for `q = 1 - s ∈ [0, 1)`. -/
private lemma one_sub_stiff_nonneg : 0 ≤ 1 - R.stiffness := sub_nonneg.mpr R.hstiff_le_one

private lemma one_sub_stiff_lt_one : 1 - R.stiffness < 1 := by linarith [R.hstiff_pos]

/-- Exact normalization: `∑' m : ℕ, s · (1 - s)^m = 1`. -/
theorem tsum_shifted_prob_eq_one :
    ∑' m : ℕ, R.prob (R.rulerLen + m) = 1 := by
  have hfun : (fun m : ℕ => R.prob (R.rulerLen + m)) =
      (fun m : ℕ => R.stiffness * (1 - R.stiffness) ^ m) := by
    funext m
    unfold prob
    have hnot : ¬ (R.rulerLen + m < R.rulerLen) := by omega
    simp [hnot]
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one R.one_sub_stiff_nonneg R.one_sub_stiff_lt_one]
  have h1 : 1 - (1 - R.stiffness) = R.stiffness := by ring
  rw [h1, mul_inv_cancel₀ R.hstiff_pos.ne']

/-- Exact first moment of the excess length `m = L - L_R`: `∑' m, m · s · (1 - s)^m = (1 - s) / s`. -/
theorem tsum_excess_mean :
    ∑' m : ℕ, (m : ℝ) * R.prob (R.rulerLen + m) = (1 - R.stiffness) / R.stiffness := by
  set q := 1 - R.stiffness
  have hq0 : 0 ≤ q := R.one_sub_stiff_nonneg
  have hq1 : q < 1 := R.one_sub_stiff_lt_one
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hfun : (fun m : ℕ => (m : ℝ) * R.prob (R.rulerLen + m)) =
      (fun m : ℕ => R.stiffness * (q * ((m : ℝ) * q ^ (m - 1)))) := by
    funext m
    unfold prob
    have hnot : ¬ (R.rulerLen + m < R.rulerLen) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    cases m with
    | zero => simp
    | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ']
        ring
  have hmul_sum := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have htsum_eq : ∑' m : ℕ, (m : ℝ) * q ^ m = q / (1 - q) ^ 2 := hmul_sum.tsum_eq
  have hfun2 : (fun m : ℕ => (m : ℝ) * R.prob (R.rulerLen + m)) =
      (fun m : ℕ => R.stiffness * ((m : ℝ) * q ^ m)) := by
    funext m
    unfold prob
    have hnot : ¬ (R.rulerLen + m < R.rulerLen) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    ring
  rw [hfun2, tsum_mul_left, htsum_eq]
  have h1q : 1 - q = R.stiffness := by dsimp [q]; ring
  rw [h1q]
  field_simp [R.hstiff_pos.ne']

/-- Exact expected hook length `∑' m, (L_R + m) · P(L = L_R + m) = L_R + (1 - s) / s`. -/
theorem tsum_meanLength :
    ∑' m : ℕ, ((R.rulerLen + m : ℕ) : ℝ) * R.prob (R.rulerLen + m) = R.meanLength := by
  set q := 1 - R.stiffness
  have hq0 : 0 ≤ q := R.one_sub_stiff_nonneg
  have hq1 : q < 1 := R.one_sub_stiff_lt_one
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hs1 : Summable (fun m : ℕ => (R.rulerLen : ℝ) * R.prob (R.rulerLen + m)) := by
    have hrew : (fun m : ℕ => (R.rulerLen : ℝ) * R.prob (R.rulerLen + m)) =
        (fun m : ℕ => ((R.rulerLen : ℝ) * R.stiffness) * q ^ m) := by
      funext m; unfold prob; simp [show ¬ R.rulerLen + m < R.rulerLen by omega]; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hs2 : Summable (fun m : ℕ => (m : ℝ) * R.prob (R.rulerLen + m)) := by
    have hrew : (fun m : ℕ => (m : ℝ) * R.prob (R.rulerLen + m)) =
        (fun m : ℕ => R.stiffness * ((m : ℝ) * q ^ m)) := by
      funext m; unfold prob; simp [show ¬ R.rulerLen + m < R.rulerLen by omega]; ring
    rw [hrew]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left _
  have hsplit : (fun m : ℕ => ((R.rulerLen + m : ℕ) : ℝ) * R.prob (R.rulerLen + m)) =
      (fun m : ℕ => (R.rulerLen : ℝ) * R.prob (R.rulerLen + m) +
        (m : ℝ) * R.prob (R.rulerLen + m)) := by
    funext m; push_cast; ring
  rw [hsplit, hs1.tsum_add hs2, tsum_mul_left, R.tsum_shifted_prob_eq_one, mul_one,
    R.tsum_excess_mean]
  rfl

/-- Expected hook length is always bounded below by ruler length: `L_R ≤ E[L]`. -/
theorem rulerLen_le_meanLength : (R.rulerLen : ℝ) ≤ R.meanLength := by
  unfold meanLength
  have hnn : 0 ≤ (1 - R.stiffness) / R.stiffness :=
    div_nonneg R.one_sub_stiff_nonneg R.hstiff_pos.le
  linarith

/-- Exact second moment identity for excess length `m`:
`∑' m, m^2 · s · (1 - s)^m = (1 - s) · (2 - s) / s²`, hence `Var(L) = (1 - s) / s²`. -/
theorem tsum_excess_sq :
    ∑' m : ℕ, ((m : ℝ) ^ 2) * R.prob (R.rulerLen + m) =
      (1 - R.stiffness) * (2 - R.stiffness) / R.stiffness ^ 2 := by
  set q := 1 - R.stiffness
  have hq0 : 0 ≤ q := R.one_sub_stiff_nonneg
  have hq1 : q < 1 := R.one_sub_stiff_lt_one
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have h1q : 1 - q = R.stiffness := by dsimp [q]; ring
  -- Use `(m+1)^2 q^(m+1) = q (m^2 + 2m + 1) q^m` via `HasSum` telescoping!
  -- First show `Summable (fun m => (m : ℝ)^2 * q^m)` using comparison with geometric series.
  have hsum_m2 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * q ^ m) := by
    rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
    · have h0 : ∀ m : ℕ, m ≠ 0 → (m : ℝ) ^ 2 * q ^ m = 0 := by
        intro m hm
        rw [← hq_zero, zero_pow hm, mul_zero]
      exact summable_of_ne_finset_zero (s := {0}) fun m hm =>
        h0 m (Finset.notMem_singleton.mp hm)
    · set r := (q + 1) / 2 with hr_def
      have hr0 : 0 < r := by rw [hr_def]; linarith
      have hr1 : r < 1 := by rw [hr_def]; linarith
      have hqr : q < r := by rw [hr_def]; linarith
      have hratio_lt : q / r < 1 := (div_lt_one hr0).mpr hqr
      have htend : Tendsto (fun m : ℕ => ((m : ℝ) ^ 2) * (q / r) ^ m) atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg hq0 hr0.le) hratio_lt
      have hev : ∀ᶠ m : ℕ in atTop, ‖(m : ℝ) ^ 2 * q ^ m‖ ≤ r ^ m := by
        filter_upwards [htend.eventually (gt_mem_nhds one_pos)] with m hm
        have hrpow : 0 < r ^ m := pow_pos hr0 m
        have h1 : (m : ℝ) ^ 2 * (q / r) ^ m < 1 := hm
        rw [div_pow, ← mul_div_assoc, div_lt_one hrpow] at h1
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hq0 m))]
        exact h1.le
      exact Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one hr0.le hr1)
        (Nat.cofinite_eq_atTop ▸ hev)
  have hsum_m1 : Summable (fun m : ℕ => (m : ℝ) * q ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hsum_m0 : Summable (fun m : ℕ => q ^ m) := summable_geometric_of_lt_one hq0 hq1
  -- Shift `∑' m, m^2 q^m = ∑' m, (m+1)^2 q^(m+1)`
  have hshift : ∑' m : ℕ, (m : ℝ) ^ 2 * q ^ m =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * q ^ (m + 1) := by
    rw [hsum_m2.tsum_eq_zero_add]
    simp
  have hexp : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 2 * q ^ (m + 1)) =
      (fun m : ℕ => q * ((m : ℝ) ^ 2 * q ^ m) + (2 * q) * ((m : ℝ) * q ^ m) + q * q ^ m) := by
    funext m
    push_cast
    rw [pow_succ]
    ring
  have hS1 : ∑' m : ℕ, (m : ℝ) * q ^ m = q / (1 - q) ^ 2 :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq
  have hS0 : ∑' m : ℕ, q ^ m = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  set S2 := ∑' m : ℕ, (m : ℝ) ^ 2 * q ^ m
  have hS2_eq : S2 = q * S2 + (2 * q) * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹ := by
    calc
      S2 = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * q ^ (m + 1) := hshift
      _ = ∑' m : ℕ, (q * ((m : ℝ) ^ 2 * q ^ m) + (2 * q) * ((m : ℝ) * q ^ m) + q * q ^ m) := by
            rw [hexp]
      _ = (∑' m : ℕ, (q * ((m : ℝ) ^ 2 * q ^ m) + (2 * q) * ((m : ℝ) * q ^ m))) +
            ∑' m : ℕ, q * q ^ m :=
            ((hsum_m2.mul_left q).add (hsum_m1.mul_left (2 * q))).tsum_add (hsum_m0.mul_left q)
      _ = (∑' m : ℕ, q * ((m : ℝ) ^ 2 * q ^ m)) + (∑' m : ℕ, (2 * q) * ((m : ℝ) * q ^ m)) +
            ∑' m : ℕ, q * q ^ m := by
            rw [(hsum_m2.mul_left q).tsum_add (hsum_m1.mul_left (2 * q))]
      _ = q * S2 + (2 * q) * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹ := by
            rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, hS1, hS0]
  have hS2_closed : S2 = q * (1 + q) / R.stiffness ^ 3 := by
    have hsne : R.stiffness ≠ 0 := R.hstiff_pos.ne'
    rw [h1q] at hS2_eq
    have hlin : R.stiffness * S2 = (2 * q) * (q / R.stiffness ^ 2) + q * R.stiffness⁻¹ := by
      have : (1 - q) * S2 = (2 * q) * (q / R.stiffness ^ 2) + q * R.stiffness⁻¹ := by linarith
      rwa [h1q] at this
    have hsolve : S2 = ((2 * q) * (q / R.stiffness ^ 2) + q * R.stiffness⁻¹) / R.stiffness := by
      exact (eq_div_iff hsne).mpr (by linarith)
    rw [hsolve]
    have hq_def : q = 1 - R.stiffness := rfl
    field_simp [hsne]
    rw [hq_def]
    ring
  have hfun : (fun m : ℕ => ((m : ℝ) ^ 2) * R.prob (R.rulerLen + m)) =
      (fun m : ℕ => R.stiffness * ((m : ℝ) ^ 2 * q ^ m)) := by
    funext m
    unfold prob
    simp [show ¬ R.rulerLen + m < R.rulerLen by omega]
    ring
  rw [hfun, tsum_mul_left]
  change R.stiffness * S2 = _
  rw [hS2_closed]
  have hq_def : q = 1 - R.stiffness := rfl
  field_simp [R.hstiff_pos.ne']
  rw [hq_def]
  ring

/-- **Exact variance formula (`PROVED`):**
`E[(L - E[L])²] = E[(L - L_R)²] - (E[L - L_R])² = (1 - s) / s²`. -/
theorem variance_eq_second_sub_mean_sq :
    (∑' m : ℕ, ((m : ℝ) ^ 2) * R.prob (R.rulerLen + m)) -
        (∑' m : ℕ, (m : ℝ) * R.prob (R.rulerLen + m)) ^ 2 =
      R.varianceLength := by
  rw [R.tsum_excess_sq, R.tsum_excess_mean]
  unfold varianceLength
  field_simp [R.hstiff_pos.ne']
  ring

/-- **Distribution narrows with ruler stiffness (`PROVED`):**
`Var(L) = (1 - s) / s²` is strictly decreasing in stiffness `s ∈ (0, 1]`. -/
theorem varianceLength_strictAnti {L_R : ℕ} {s₁ s₂ : ℝ}
    (h1 : 0 < s₁) (h12 : s₁ < s₂) (h2 : s₂ ≤ 1) :
    (StiffRuler.mk L_R s₂ (lt_trans h1 h12) h2).varianceLength <
      (StiffRuler.mk L_R s₁ h1 (h12.le.trans h2)).varianceLength := by
  unfold varianceLength
  dsimp only
  have hs2 : 0 < s₂ := lt_trans h1 h12
  rw [div_lt_div_iff₀ (sq_pos_of_pos hs2) (sq_pos_of_pos h1)]
  have hsq : s₁ ^ 2 < s₂ ^ 2 := by nlinarith
  have h1s2 : 0 ≤ 1 - s₂ := sub_nonneg.mpr h2
  nlinarith

/-- At a perfectly stiff ruler (`s = 1`), hook length is deterministic at `L_R` (`Var(L) = 0`). -/
theorem varianceLength_at_one (L_R : ℕ) :
    (StiffRuler.mk L_R 1 one_pos le_rfl).varianceLength = 0 ∧
      (StiffRuler.mk L_R 1 one_pos le_rfl).meanLength = (L_R : ℝ) := by
  simp [varianceLength, meanLength]

/-- Survival tail `P(L ≥ L_R + m) = (1 - s)^m` strictly narrows with stiffness for all `m ≥ 1`. -/
theorem tailProb_strictAnti {L_R m : ℕ} (hm : 1 ≤ m) {s₁ s₂ : ℝ}
    (h1 : 0 < s₁) (h12 : s₁ < s₂) (h2 : s₂ ≤ 1) :
    (StiffRuler.mk L_R s₂ (lt_trans h1 h12) h2).tailProb m <
      (StiffRuler.mk L_R s₁ h1 (h12.le.trans h2)).tailProb m := by
  unfold tailProb
  dsimp only
  exact pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr h2) (by omega)

end StiffRuler

/-- Non-vacuous witness matching *Salmonella* FliK ruler scale (`L_R = 55` nm, Erhardt et al. 2011). -/
def salmonellaRulerWitness : StiffRuler where
  rulerLen := 55
  stiffness := 1 / 2
  hstiff_pos := by norm_num
  hstiff_le_one := by norm_num

end

end Unification.CellBio.Motors.HookRuler

#print axioms Unification.CellBio.Motors.HookRuler.StochasticRuler.survival_eq_one_of_le
#print axioms Unification.CellBio.Motors.HookRuler.StochasticRuler.termProb_eq_zero_of_lt
#print axioms Unification.CellBio.Motors.HookRuler.StochasticRuler.sum_survival_ge_rulerLen
#print axioms Unification.CellBio.Motors.HookRuler.StochasticRuler.survival_lt_of_hazard_lt
#print axioms Unification.CellBio.Motors.HookRuler.StiffRuler.tsum_shifted_prob_eq_one
#print axioms Unification.CellBio.Motors.HookRuler.StiffRuler.tsum_meanLength
#print axioms Unification.CellBio.Motors.HookRuler.StiffRuler.rulerLen_le_meanLength
#print axioms Unification.CellBio.Motors.HookRuler.StiffRuler.variance_eq_second_sub_mean_sq
#print axioms Unification.CellBio.Motors.HookRuler.StiffRuler.varianceLength_strictAnti
#print axioms Unification.CellBio.Motors.HookRuler.StiffRuler.varianceLength_at_one
#print axioms Unification.CellBio.Motors.HookRuler.StiffRuler.tailProb_strictAnti
