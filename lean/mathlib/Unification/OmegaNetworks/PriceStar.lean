-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceContinuity

/-!
# Interpolation on a valuation star

Choose enough distinct nodes for each tensor power, with numbers on
each arm growing at most linearly. The valuation of each interpolation
coefficient offsets the excess of its arm price over the proposed bound.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

open Spectral

variable {E : Type*} [Field E]

def armEnd {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ) (u : K0 E) :
    Option (Fin n) → K0 E
  | none => t (-r none) * u
  | some j => c j + t (r (some j)) * u

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-! Interpolation nodes on the arms of a valuation star. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Star

open Prices.Motion Prices.Motion.K0 Finset
open scoped Classical
variable {E : Type} [Field E] {n : ℕ}

abbrev Arm (n : ℕ) := Option (Fin n)

structure Data (E : Type) [Field E] (n : ℕ) where
  c : Fin n → K0 E
  hc : ∀ j, 0 ≤ val E (c j)
  hd : ∀ i j, i ≠ j → val E (c i - c j) = 0
  r : Arm n → ℚ
  hr : ∀ j, 0 < r j
  u : ℕ ↪ E
  hu : ∀ i, u i ≠ 0

variable (D : Data E n) {m : Arm n → ℕ}

abbrev Index (m : Arm n → ℕ) := Σ a, Fin (m a)

def node (i : Index m) := armEnd D.c D.r (C (D.u i.2.val)) i.1

def shift (d : Arm n) : ℚ := d.elim (-D.r none) (fun _ => 0)

def sep : Arm n → Arm n → ℚ
  | some i, some j => if i = j then D.r (some i) else 0
  | _, _ => -D.r none

private theorem scaled (s : ℚ) {a : E} (h : a ≠ 0) : val E (t s * C a) = ↑s := by
  rw [AddValuation.map_mul, val_C h, val_t, add_zero]

private theorem positive (j : Fin n) (k : ℕ) : 0 < val E (t (D.r (some j)) * C (D.u k)) := by
  rw [scaled _ (D.hu _)]
  exact WithTop.coe_pos.mpr (D.hr _)

private theorem integral (j : Fin n) (k : ℕ) :
    0 ≤ val E (D.c j + t (D.r (some j)) * C (D.u k)) :=
  (le_min (D.hc _) (positive D j k).le).trans ((val E).map_add _ _)

private theorem outer (k : ℕ) (x : K0 E) (hx : 0 ≤ val E x) :
    val E (t (-D.r none) * C (D.u k) - x) = ↑(-D.r none) := by
  have h : val E (t (-D.r none) * C (D.u k)) < val E (-x) := by
    rw [scaled _ (D.hu _), AddValuation.map_neg]
    exact (WithTop.coe_lt_coe.mpr (neg_neg_of_pos (D.hr none))).trans_le hx
  rw [sub_eq_add_neg, AddValuation.map_add_of_distinct_val _ h.ne, min_eq_left h.le, scaled _ (D.hu _)]

theorem distance (i j : Index m) (h : i ≠ j) :
    val E (node D i - node D j) = ↑(sep D i.1 j.1) := by
  have same (a : Arm n) (i j : Fin (m a)) (h : (⟨a, i⟩ : Index m) ≠ ⟨a, j⟩) (r : ℚ) :
      val E (t r * C (D.u i.val) - t r * C (D.u j.val)) = ↑r := by
    have hn : D.u i.val ≠ D.u j.val := fun e =>
      h (congrArg (Sigma.mk a) (Fin.ext (D.u.injective e)))
    rw [← mul_sub, ← map_sub, scaled r (sub_ne_zero.mpr hn)]
  obtain ⟨_ | a, i⟩ := i <;> obtain ⟨_ | b, j⟩ := j
  · exact same none i j h _
  · exact outer D _ _ (integral D _ _)
  · rw [AddValuation.map_sub_swap]
    exact outer D _ _ (integral D _ _)
  · simp only [node, armEnd, sep]
    by_cases he : a = b
    · subst b
      rw [ite_eq_left rfl, add_sub_add_left_eq_sub]
      exact same _ i j h _
    rw [ite_eq_right he]
    let x := t (D.r (some a)) * C (D.u i.val)
    let y := t (D.r (some b)) * C (D.u j.val)
    have hh : val E (D.c a - D.c b) < val E (x - y) := by
      rw [D.hd a b he]
      exact (lt_min (positive D _ _) (positive D _ _)).trans_le ((val E).map_sub _ _)
    change val E (D.c a + x - (D.c b + y)) = 0
    rw [show D.c a + x - (D.c b + y) = (D.c a - D.c b) + (x - y) by ring,
      AddValuation.map_add_of_distinct_val _ hh.ne, min_eq_left hh.le, D.hd a b he]

theorem injective : Function.Injective (node D (m := m)) := by
  intro i j e
  by_contra h
  have hb := distance D i j h
  simp [e] at hb

private theorem node_bound (i : Index m) {x : K0 E} (hx : 0 ≤ val E x) :
    ↑(shift D i.1) ≤ val E (x - node D i) := by
  obtain ⟨_ | a, i⟩ := i
  · rw [AddValuation.map_sub_swap]
    exact (outer D _ _ hx).ge
  · exact (le_min hx (integral D _ _)).trans ((val E).map_sub _ _)

theorem lagrange_bound (i : Index m) {x : K0 E} (hx : 0 ≤ val E x) :
    ↑(∑ j ∈ univ.erase i, (shift D j.1 - sep D i.1 j.1)) ≤
      val E ((Lagrange.basis univ (node D) i).eval x) := by
  let f (j : Index m) := (Lagrange.basisDivisor (node D i) (node D j)).eval x
  let g (j : Index m) := shift D j.1 - sep D i.1 j.1
  have h (j : Index m) (hj : j ≠ i) : ↑(g j) ≤ val E (f j) := by
    simp only [f, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, AddValuation.map_mul, AddValuation.map_inv, distance D i j hj.symm]
    rw [show g j = -sep D i.1 j.1 + shift D j.1 by unfold g; ring, WithTop.coe_add]
    exact add_le_add le_rfl (node_bound D j hx)
  have H (s : Finset (Index m)) (hs : i ∉ s) : ↑(∑ j ∈ s, g j) ≤ val E (∏ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj, prod_insert hj, AddValuation.map_mul, WithTop.coe_add]
      exact add_le_add (h j (fun he => hs (he ▸ mem_insert_self _ _)))
        (ih (fun he => hs (mem_insert_of_mem he)))
  rw [Lagrange.basis, Polynomial.eval_prod]
  exact H _ (notMem_erase _ _)

end Unification.OmegaNetworks.Compression.Valued.Star
end

/-!
# Choosing the numbers of interpolation nodes

An inner arm contributes only when its end rate is below the mean.
Its nodes absorb that difference. Their combined multiplicity supplies
the required vanishing order for the outer arm.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Star

open Finset
open scoped Classical
variable {E : Type} [Field E] {n : ℕ} (D : Data E n)

def credit {m : Arm n → ℕ} (i : Index m) := ∑ j ∈ univ.erase i, (shift D j.1 - sep D i.1 j.1)

private theorem credit_none (m : Arm n → ℕ) (i : Fin (m none)) :
    credit D ⟨none, i⟩ = (∑ j, (m (some j) : ℚ)) * D.r none := by
  unfold credit
  rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sigma, Fintype.sum_option]
  simp [shift, sep, sum_mul]

private theorem credit_some (m : Arm n → ℕ) (j : Fin n) (i : Fin (m (some j))) :
    credit D ⟨some j, i⟩ = (1 - (m (some j) : ℚ)) * D.r (some j) := by
  unfold credit
  rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sigma, Fintype.sum_option]
  simp [shift, sep]
  ring

variable (R : Arm n → ℝ) (μ : ℝ) (d N : ℕ)

def weight (j : Arm n) := (μ - R j) / (D.r j : ℝ)

def size : Arm n → ℕ
  | none => N * d + 1
  | some j => ⌈(N : ℝ) * weight D R μ (some j)⌉₊

theorem sufficient : N * d < Fintype.card (Index (size D R μ d N)) := by
  simp only [Index, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_option]
  rw [show size D R μ d N none = N * d + 1 from rfl]
  omega

theorem linear_size : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    (Fintype.card (Index (size D R μ d N)) : ℝ) ≤ C * (N + 1) := by
  let c (j : Fin n) := ⌈weight D R μ (some j)⌉₊
  refine ⟨(d + 1 + ∑ j, c j : ℕ), by positivity, fun N => ?_⟩
  have hs (j : Fin n) : size D R μ d N (some j) ≤ N * c j := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have h := sum_le_sum (s := univ) (fun j _ => hs j)
  rw [← mul_sum] at h
  have hh : Fintype.card (Index (size D R μ d N)) ≤ (d + 1+∑ j, c j) * (N + 1) := by
    simp only [Index, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_option]
    rw [show size D R μ d N none = N * d + 1 from rfl]
    nlinarith only [h, Nat.zero_le (∑ j, c j)]
  exact_mod_cast hh

theorem credit_bound (hμ : 0 ≤ ∑ j, weight D R μ j) (i : Index (size D R μ d N)) :
    (N : ℝ) * (R i.1 - μ) ≤ credit D i := by
  let m := size D R μ d N
  have hr (j) : (0 : ℝ) < D.r j := Rat.cast_pos.mpr (D.hr j)
  obtain ⟨_ | j, i⟩ := i
  · rw [credit_none]
    have hm (j : Fin n) : (N : ℝ) * weight D R μ (some j) ≤ m (some j) := Nat.le_ceil _
    have hsum := sum_le_sum (s := univ) (fun j _ => hm j)
    rw [← mul_sum] at hsum
    rw [Fintype.sum_option] at hμ
    have h : (N : ℝ) * (-weight D R μ none) ≤ ∑ j, (m (some j) : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith only [hμ]) (Nat.cast_nonneg _)).trans hsum
    simp only [weight, ← neg_div, neg_sub, ← mul_div_assoc, div_le_iff₀ (hr _)] at h
    simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_natCast] using h
  · rw [credit_some]
    have hm : 0 < m (some j) := Nat.zero_lt_of_lt i.isLt
    have hx := Nat.ceil_lt_add_one (Nat.ceil_pos.mp hm).le
    change (m (some j) : ℝ) < (N : ℝ) * ((μ - R (some j)) / (D.r (some j) : ℝ)) + 1 at hx
    rw [← mul_div_assoc, ← sub_lt_iff_lt_add, lt_div_iff₀ (hr _)] at hx
    simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]
    linarith only [hx]

end Unification.OmegaNetworks.Compression.Valued.Star
end

/-! A submean bound on a valuation star by polynomial interpolation. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor

open Prices Motion K0 Finset
open scoped Classical

variable {E S U : Type} [Field E] [Fintype S] [Nonempty S] [Fintype U]

variable {A : K0 E → ITensor (integralRing (K0.val E)) (S ⊕ U)} {d : ℕ}

/-- Bounds at the arm ends imply an upper bound at every integral
parameter. Lengths weight the logarithmic prices by their reciprocals. -/
theorem Family.assisted_star [Infinite E] (h : Family A d) (f : ITensor (integralRing (K0.val E)) S →+* ℝ)
    (hf : Monotone f)
    (hscalar : ∀ (z : K0 E) (q : ℚ), val E z = ↑q → f (scalar (integralRing (K0.val E)) S z) = Real.exp (-(q : ℝ)))
    {n : ℕ} (c : Fin n → K0 E) (hc : ∀ j, 0 ≤ val E (c j))
    (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j) (R : Option (Fin n) → ℝ)
    (hR : ∀ j y, 0 ≤ val E y → assisted (pad U) f (A (armEnd c r y j)) ≤ Real.exp (R j))
    (μ : ℝ) (hμ : 0 ≤ ∑ j, (μ - R j) / (r j : ℝ))
    (x : K0 E) (hx : 0 ≤ val E x) : assisted (pad U) f (A x) ≤ Real.exp μ := by
  let v := (Set.finite_singleton (0 : E)).infinite_compl.natEmbedding _
  let D : Star.Data E n := ⟨c, hc, hd, r, hr, v.trans (Function.Embedding.subtype _),
    fun i => (v i).2⟩
  let H := extensionData (U := U) f hf
  obtain ⟨C, hC, hb⟩ := Star.linear_size D R μ d
  refine H.test_with_loss _ (Real.exp_nonneg _) hC fun N _ s hs => ?_
  let I := Star.Index (Star.size D R μ d N)
  let w : I → K0 E := Star.node D
  refine (h.test_nodes f hf N x hs w (Star.injective D) (Star.sufficient D R μ d N)).trans ?_
  calc
    _ ≤ ∑ _i : I, Real.exp μ ^ N := by
      refine sum_le_sum fun i _ => ?_
      have ha : assisted (pad U) f (A (w i)) ≤ Real.exp (R i.1) :=
        hR _ _ (by rw [val_C (D.hu _)])
      have hp := H.aided_nonneg (A (w i))
      have hl := scalar_bound f hscalar (Star.lagrange_bound D i hx)
      refine (mul_le_mul hl (pow_le_pow_left₀ hp ha N) (pow_nonneg hp _) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hc := Star.credit_bound D R μ d N hμ i
      unfold Star.credit at hc
      linarith only [hc]
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hb N) (by positivity)

end Unification.OmegaNetworks.Compression.Valued.ITensor
end
