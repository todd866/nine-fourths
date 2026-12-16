/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Companion Renewal (Leslie) Matrices and the Discrete Characteristic Equation

Pure matrix algebra and real analysis of `n × n` companion-type renewal matrices with first
row `F` and subdiagonal `P`, together with the associated discrete characteristic (Euler–Lotka)
sum `∑_{x : Fin n} m x · exp (-r (x + 1))`.

Reusable mathematical helper module under `Unification.Spine`; for the canonical seven-item
capstone theorem of the repository, see `Unification.Spine.emergent_spacetime`.

## Main results

1. **Discrete characteristic equation** (`charSum`, `AdmissibleWeights`, `charSum_strictAnti`,
   `charSum_existsUnique`, `charSum_root_pos_iff`, `charSum_root_zero_iff`,
   `charSum_root_neg_iff`, `charSum_root_lt_iff`, `charSum_root_eq_of_eq_on_support`):
   for any nonnegative vector `m : Fin n → ℝ` with positive sum `∑ x, m x > 0`,
   `charSum m r = 1` has a unique real root `r`, whose sign matches `∑ x, m x ≷ 1`.
2. **Leslie / renewal matrix eigenstructure** (`leslieMatrix`, `subdiagProd`, `eigenVec`,
   `leslieMatrix_mulVec_eigenVec`, `leslieMatrix_eigen_of_charSum`, `eigenVec_pos`,
   `eigenvector_eq_smul_eigenVec`, `charSum_of_leslieMatrix_eigen`,
   `positive_eigenvalue_unique`):
   for `m j = subdiagProd P j * F j`, a root `r` gives the eigenvector equation
   `A v = exp r • v` with `A = leslieMatrix n F P` and `v = eigenVec P (exp r)`.
   Conversely, if `A v = λ • v`, `λ > 0` and `v ≠ 0`, then `log λ` is a root and
   `v` is a multiple of `eigenVec P λ`. For admissible `m`, any such `λ` equals `exp r`.
-/

namespace Unification.Spine.LeslieMatrix

open Finset Real Matrix

noncomputable section

section CharacteristicEquation

variable {n : ℕ}

/-- Discrete exponential characteristic sum `∑_{x : Fin n} m x · exp (-(r * (x + 1)))`. -/
def charSum (m : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ x : Fin n, m x * exp (-(r * ((x : ℝ) + 1)))

/-- Total weight `∑_{x : Fin n} m x`. -/
def totalWeight (m : Fin n → ℝ) : ℝ :=
  ∑ x : Fin n, m x

/-- Admissibility condition on a weight vector: nonnegative entries with strictly positive sum. -/
structure AdmissibleWeights (m : Fin n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ m x
  total_pos : 0 < totalWeight m

theorem charSum_zero (m : Fin n → ℝ) : charSum m 0 = totalWeight m := by
  simp [charSum, totalWeight]

lemma AdmissibleWeights.exists_pos {m : Fin n → ℝ} (h : AdmissibleWeights m) :
    ∃ x, 0 < m x := by
  by_contra hc
  push Not at hc
  have : totalWeight m ≤ 0 := Finset.sum_nonpos fun x _ => hc x
  exact absurd h.total_pos (not_lt.mpr this)

lemma continuous_charSum (m : Fin n → ℝ) : Continuous (charSum m) := by
  unfold charSum
  fun_prop

/-- For an admissible weight vector `m`, `charSum m` is strictly decreasing. -/
theorem charSum_strictAnti {m : Fin n → ℝ} (h : AdmissibleWeights m) :
    StrictAnti (charSum m) := by
  intro r₁ r₂ hr
  obtain ⟨x₀, hx₀⟩ := h.exists_pos
  unfold charSum
  apply Finset.sum_lt_sum
  · intro x _
    apply mul_le_mul_of_nonneg_left _ (h.nonneg x)
    apply exp_le_exp.mpr
    have : (0 : ℝ) < (x : ℝ) + 1 := by positivity
    nlinarith
  · refine ⟨x₀, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ hx₀
    apply exp_lt_exp.mpr
    have : (0 : ℝ) < (x₀ : ℝ) + 1 := by positivity
    nlinarith

private lemma charSum_le_of_nonneg {m : Fin n → ℝ} (h : AdmissibleWeights m)
    {r : ℝ} (hr : 0 ≤ r) :
    charSum m r ≤ totalWeight m * exp (-r) := by
  unfold charSum totalWeight
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (h.nonneg x)
  apply exp_le_exp.mpr
  have : (0 : ℝ) ≤ (x : ℝ) := by positivity
  nlinarith

private lemma one_le_charSum_at {m : Fin n → ℝ} (h : AdmissibleWeights m)
    {x₀ : Fin n} (hx₀ : 0 < m x₀) :
    1 ≤ charSum m (log (m x₀) / ((x₀ : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < (x₀ : ℝ) + 1 := by positivity
  generalize ha : log (m x₀) / ((x₀ : ℝ) + 1) = a
  have hterm : m x₀ * exp (-(a * ((x₀ : ℝ) + 1))) = 1 := by
    rw [← ha, div_mul_cancel₀ _ hpos.ne', exp_neg, exp_log hx₀]
    exact mul_inv_cancel₀ hx₀.ne'
  have hle : m x₀ * exp (-(a * ((x₀ : ℝ) + 1))) ≤ charSum m a := by
    unfold charSum
    exact Finset.single_le_sum (f := fun x : Fin n => m x * exp (-(a * ((x : ℝ) + 1))))
      (fun x _ => mul_nonneg (h.nonneg x) (exp_pos _).le) (Finset.mem_univ x₀)
  linarith

private lemma charSum_le_one_at {m : Fin n → ℝ} (h : AdmissibleWeights m) :
    charSum m (max 0 (log (totalWeight m))) ≤ 1 := by
  have hR := h.total_pos
  refine (charSum_le_of_nonneg h (le_max_left _ _)).trans ?_
  have : exp (-(max 0 (log (totalWeight m)))) ≤ exp (-(log (totalWeight m))) :=
    exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
  calc totalWeight m * exp (-(max 0 (log (totalWeight m))))
        ≤ totalWeight m * exp (-(log (totalWeight m))) :=
          mul_le_mul_of_nonneg_left this hR.le
    _ = 1 := by rw [exp_neg, exp_log hR]; exact mul_inv_cancel₀ hR.ne'

/-- Existence and uniqueness of the real root of `charSum m r = 1` for admissible weights `m`. -/
theorem charSum_existsUnique {m : Fin n → ℝ} (h : AdmissibleWeights m) :
    ∃! r : ℝ, charSum m r = 1 := by
  obtain ⟨x₀, hx₀⟩ := h.exists_pos
  set a := log (m x₀) / ((x₀ : ℝ) + 1)
  set b := max 0 (log (totalWeight m))
  have ha := one_le_charSum_at h hx₀
  have hb := charSum_le_one_at h
  have hab : a ≤ b := by
    by_contra hc
    push Not at hc
    have := charSum_strictAnti h hc
    linarith
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc' hab (continuous_charSum m).continuousOn ⟨hb, ha⟩
  exact ⟨r, hr, fun r' hr' => (charSum_strictAnti h).injective (hr'.trans hr.symm)⟩

/-- For admissible `m`, the root of `charSum m r = 1` is positive iff `totalWeight m > 1`. -/
theorem charSum_root_pos_iff {m : Fin n → ℝ} (h : AdmissibleWeights m) {r : ℝ}
    (hr : charSum m r = 1) : 0 < r ↔ 1 < totalWeight m := by
  rw [← charSum_zero, ← hr]
  exact (charSum_strictAnti h).lt_iff_gt.symm

/-- For admissible `m`, the root of `charSum m r = 1` is zero iff `totalWeight m = 1`. -/
theorem charSum_root_zero_iff {m : Fin n → ℝ} (h : AdmissibleWeights m) {r : ℝ}
    (hr : charSum m r = 1) : r = 0 ↔ totalWeight m = 1 := by
  rw [← charSum_zero, ← hr]
  exact (charSum_strictAnti h).injective.eq_iff.symm.trans eq_comm

/-- For admissible `m`, the root of `charSum m r = 1` is negative iff `totalWeight m < 1`. -/
theorem charSum_root_neg_iff {m : Fin n → ℝ} (h : AdmissibleWeights m) {r : ℝ}
    (hr : charSum m r = 1) : r < 0 ↔ totalWeight m < 1 := by
  rw [← charSum_zero, ← hr]
  exact (charSum_strictAnti h).lt_iff_gt.symm

/-- For roots of `m` and `m'` with `m'` admissible, `r < r'` iff
`∑ (m' x - m x) exp (-r(x + 1)) > 0`. -/
theorem charSum_root_lt_iff {m m' : Fin n → ℝ} (h' : AdmissibleWeights m')
    {r r' : ℝ} (hr : charSum m r = 1) (hr' : charSum m' r' = 1) :
    r < r' ↔ 0 < ∑ x : Fin n, (m' x - m x) * exp (-(r * ((x : ℝ) + 1))) := by
  have hdiff : ∑ x : Fin n, (m' x - m x) * exp (-(r * ((x : ℝ) + 1))) =
      charSum m' r - charSum m r := by
    unfold charSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hdiff, hr, sub_pos, ← hr']
  exact (charSum_strictAnti h').lt_iff_gt.symm

/-- If the product schedule `l' * b` is admissible and `l` agrees with `l'` on the support
of `b`, the characteristic roots of `l * b` and `l' * b` coincide. -/
theorem charSum_root_eq_of_eq_on_support {l l' b : Fin n → ℝ}
    (hl : ∀ x, b x ≠ 0 → l x = l' x)
    {r r' : ℝ} (h' : AdmissibleWeights (fun x => l' x * b x))
    (hr : charSum (fun x => l x * b x) r = 1) (hr' : charSum (fun x => l' x * b x) r' = 1) :
    r = r' := by
  have hm : (fun x => l x * b x) = (fun x => l' x * b x) := by
    funext x
    by_cases hb : b x = 0
    · simp [hb]
    · rw [hl x hb]
  rw [hm] at hr
  exact (charSum_strictAnti h').injective (hr.trans hr'.symm)

end CharacteristicEquation

section MatrixEigenstructure

variable {n : ℕ}

/-- Companion renewal (Leslie) matrix of size `n × n` with top row `F` and subdiagonal `P`. -/
def leslieMatrix (n : ℕ) (F P : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = 0 then F j else if (i : ℕ) = (j : ℕ) + 1 then P j else 0

/-- Cumulative subdiagonal product `∏_{k < i} P k`. -/
def subdiagProd (P : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ k ∈ range i, P k

/-- Candidate right eigenvector `i ↦ (∏_{k < i} P k) · lam⁻¹ ^ i` for eigenvalue `lam`. -/
def eigenVec (P : ℕ → ℝ) (lam : ℝ) : Fin n → ℝ :=
  fun i => subdiagProd P i * lam⁻¹ ^ (i : ℕ)

private lemma mulVec_row_zero (F P : ℕ → ℝ) (v : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) = 0) :
    (leslieMatrix n F P *ᵥ v) i = ∑ j : Fin n, F j * v j := by
  simp [mulVec, dotProduct, leslieMatrix, hi]

private lemma mulVec_row_succ (F P : ℕ → ℝ) (v : Fin n → ℝ) (i : Fin n) {k : ℕ}
    (hi : (i : ℕ) = k + 1) :
    (leslieMatrix n F P *ᵥ v) i = P k * v ⟨k, by omega⟩ := by
  simp only [mulVec, dotProduct, leslieMatrix, hi, Nat.succ_ne_zero, if_false]
  rw [sum_eq_single ⟨k, by omega⟩]
  · simp
  · intro j _ hj
    have : ¬ (k + 1 = (j : ℕ) + 1) := by
      intro h; apply hj; ext; simp only; omega
    rw [if_neg this, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- For a positive solution `lam` of `∑ j, subdiagProd P j * F j * lam⁻¹ ^ (j + 1) = 1`,
`v = eigenVec P lam` satisfies the eigenvector equation `leslieMatrix n F P *ᵥ v = lam • v`. -/
theorem leslieMatrix_mulVec_eigenVec (F P : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hchar : ∑ j : Fin n, subdiagProd P j * F j * lam⁻¹ ^ ((j : ℕ) + 1) = 1) :
    leslieMatrix n F P *ᵥ eigenVec P lam = lam • eigenVec P lam := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) = 0
  · rw [mulVec_row_zero F P _ i hi]
    unfold eigenVec
    rw [hi, subdiagProd, range_zero, prod_empty, pow_zero, one_mul, mul_one]
    have : ∑ j : Fin n, F j * (subdiagProd P j * lam⁻¹ ^ (j : ℕ)) =
        lam * ∑ j : Fin n, subdiagProd P j * F j * lam⁻¹ ^ ((j : ℕ) + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      field_simp
    rw [this, hchar, mul_one]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mulVec_row_succ F P _ i hk]
    unfold eigenVec
    simp only
    rw [hk, subdiagProd, subdiagProd, prod_range_succ, pow_succ]
    field_simp

/-- A root `r` of `charSum (fun j => subdiagProd P j * F j) r = 1` gives the eigenvector
equation `leslieMatrix n F P *ᵥ v = exp r • v` for `v = eigenVec P (exp r)`. -/
theorem leslieMatrix_eigen_of_charSum (F P : ℕ → ℝ) {r : ℝ}
    (hr : charSum (fun j : Fin n => subdiagProd P j * F j) r = 1) :
    leslieMatrix n F P *ᵥ eigenVec P (exp r) = exp r • eigenVec P (exp r) := by
  apply leslieMatrix_mulVec_eigenVec F P (exp_pos r)
  rw [← hr]
  unfold charSum
  refine sum_congr rfl fun j _ => ?_
  rw [← exp_neg, ← exp_nat_mul]
  congr 2
  push_cast
  ring

/-- When the subdiagonal entries `P k` (`k < n`) and `lam` are positive, `eigenVec P lam` is
entrywise strictly positive. -/
theorem eigenVec_pos {P : ℕ → ℝ} (hP : ∀ k < n, 0 < P k) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin n) : 0 < eigenVec P lam i :=
  mul_pos (prod_pos fun k hk => hP k (lt_trans (mem_range.mp hk) i.2))
    (pow_pos (inv_pos.mpr hlam) _)

/-- Every right eigenvector for a nonzero eigenvalue `lam ≠ 0` is a scalar multiple of
`eigenVec P lam`. -/
theorem eigenvector_eq_smul_eigenVec (F P : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) {v : Fin n → ℝ}
    (hv : leslieMatrix n F P *ᵥ v = lam • v) (hn : 0 < n) :
    ∀ i : Fin n, v i = v ⟨0, hn⟩ * eigenVec P lam i := by
  have key : ∀ k : ℕ, ∀ hk : k < n, v ⟨k, hk⟩ = v ⟨0, hn⟩ * eigenVec P lam ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      show v ⟨0, hk⟩ = v ⟨0, hn⟩ * (subdiagProd P 0 * lam⁻¹ ^ 0)
      simp only [subdiagProd, range_zero, prod_empty, pow_zero, mul_one]
    | succ k ih =>
      intro hk
      have hrow := congrFun hv ⟨k + 1, hk⟩
      rw [mulVec_row_succ F P v _ rfl, Pi.smul_apply, smul_eq_mul] at hrow
      have hv1 : v ⟨k + 1, hk⟩ = lam⁻¹ * (P k * v ⟨k, by omega⟩) := by
        rw [hrow]; field_simp
      rw [hv1, ih (by omega)]
      unfold eigenVec
      simp only
      rw [subdiagProd, subdiagProd, prod_range_succ, pow_succ]
      ring
  intro i
  exact key i i.2

/-- Converse: any positive eigenvalue `lam > 0` with a nonzero eigenvector satisfies the
characteristic equation at `log lam`. -/
theorem charSum_of_leslieMatrix_eigen (F P : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {v : Fin n → ℝ} (hv : leslieMatrix n F P *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    charSum (fun j : Fin n => subdiagProd P j * F j) (log lam) = 1 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (funext fun i => i.elim0) hv0
    · exact h
  have hst := eigenvector_eq_smul_eigenVec F P hlam.ne' hv hn
  have hz : v ⟨0, hn⟩ ≠ 0 := by
    intro h; apply hv0; funext i; rw [hst i, h, zero_mul]; rfl
  have hrow := congrFun hv ⟨0, hn⟩
  rw [mulVec_row_zero F P v _ rfl, Pi.smul_apply, smul_eq_mul] at hrow
  have hsum : ∑ j : Fin n, F j * v j = ∑ j : Fin n, F j * (v ⟨0, hn⟩ * eigenVec P lam j) :=
    sum_congr rfl fun j _ => by rw [hst j]
  rw [hsum] at hrow
  have e : ∑ j : Fin n, F j * (v ⟨0, hn⟩ * eigenVec P lam j) =
      v ⟨0, hn⟩ * lam * ∑ j : Fin n, subdiagProd P j * F j * exp (-(log lam * ((j : ℝ) + 1))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold eigenVec
    have : exp (-(log lam * ((j : ℝ) + 1))) = lam⁻¹ ^ ((j : ℕ) + 1) := by
      rw [show lam⁻¹ ^ ((j : ℕ) + 1) = exp (log (lam⁻¹ ^ ((j : ℕ) + 1))) from
        (exp_log (pow_pos (inv_pos.mpr hlam) _)).symm, log_pow, log_inv]
      push_cast
      ring_nf
    rw [this, pow_succ]
    field_simp
  rw [e] at hrow
  show ∑ j : Fin n, subdiagProd P j * F j * exp (-(log lam * ((j : ℝ) + 1))) = 1
  have h2 : v ⟨0, hn⟩ * lam ≠ 0 := mul_ne_zero hz hlam.ne'
  have h3 : v ⟨0, hn⟩ * lam *
      (∑ j : Fin n, subdiagProd P j * F j * exp (-(log lam * ((j : ℝ) + 1))) - 1) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2)

/-- Uniqueness of the positive real eigenvalue of `leslieMatrix n F P` for admissible weights
`m j = subdiagProd P j * F j`. -/
theorem positive_eigenvalue_unique (F P : ℕ → ℝ)
    (hm : AdmissibleWeights (fun j : Fin n => subdiagProd P j * F j))
    {r : ℝ} (hr : charSum (fun j : Fin n => subdiagProd P j * F j) r = 1)
    {lam : ℝ} (hlam : 0 < lam) {v : Fin n → ℝ}
    (hv : leslieMatrix n F P *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    lam = exp r := by
  have h := charSum_of_leslieMatrix_eigen F P hlam hv hv0
  have : log lam = r := (charSum_strictAnti hm).injective (h.trans hr.symm)
  rw [← this, exp_log hlam]

end MatrixEigenstructure

end

end Unification.Spine.LeslieMatrix

#print axioms Unification.Spine.LeslieMatrix.charSum_zero
#print axioms Unification.Spine.LeslieMatrix.charSum_strictAnti
#print axioms Unification.Spine.LeslieMatrix.charSum_existsUnique
#print axioms Unification.Spine.LeslieMatrix.charSum_root_pos_iff
#print axioms Unification.Spine.LeslieMatrix.charSum_root_zero_iff
#print axioms Unification.Spine.LeslieMatrix.charSum_root_neg_iff
#print axioms Unification.Spine.LeslieMatrix.charSum_root_lt_iff
#print axioms Unification.Spine.LeslieMatrix.charSum_root_eq_of_eq_on_support
#print axioms Unification.Spine.LeslieMatrix.leslieMatrix_mulVec_eigenVec
#print axioms Unification.Spine.LeslieMatrix.leslieMatrix_eigen_of_charSum
#print axioms Unification.Spine.LeslieMatrix.eigenVec_pos
#print axioms Unification.Spine.LeslieMatrix.eigenvector_eq_smul_eigenVec
#print axioms Unification.Spine.LeslieMatrix.charSum_of_leslieMatrix_eigen
#print axioms Unification.Spine.LeslieMatrix.positive_eigenvalue_unique
