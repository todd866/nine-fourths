-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceStar
import Unification.OmegaNetworks.PriceGap
import Mathlib.Algebra.BigOperators.Field

/-!
# Mean inequalities for logarithmic prices

On affine families, the logarithmic price at an integral parameter
is bounded by a weighted average over the arms of a valuation star.
A single generic choice works for every tensor on the marked sites.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor
open Set
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S]

def values (d : ℝ) (f : Tensor K S →+* ℝ) (A : Tensor K S) : ℝ :=
  d * (Real.log (f A) / Real.log 2)

variable (K S) in
def ordinary (D : ℝ) : Set (Tensor K S → ℝ) :=
  {P | ∃ d ∈ Icc 0 D, ∃ f : Tensor K S →+* ℝ, Monotone f ∧ P = values d f}

variable [Nonempty S]

theorem value_one_le {f : Tensor K S →+* ℝ} (hf : Monotone f) {A : Tensor K S}
    (h : A ≠ 0) : 1 ≤ f A := by
  simpa using hf (one_le A h)

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

def weight {n : ℕ} (r : Option (Fin n) → ℚ) (j : Option (Fin n)) : ℝ :=
  (r j : ℝ)⁻¹ / ∑ k, (r k : ℝ)⁻¹

variable {n : ℕ} {r : Option (Fin n) → ℚ}

private theorem denominator_pos (h : ∀ j, 0 < r j) : 0 < ∑ j, (r j : ℝ)⁻¹ :=
  Finset.sum_pos (fun i _ => inv_pos.mpr (Rat.cast_pos.mpr (h i))) Finset.univ_nonempty

theorem weight_pos (h : ∀ j, 0 < r j) (j) : 0 < weight r j :=
  div_pos (inv_pos.mpr (Rat.cast_pos.mpr (h j))) (denominator_pos h)

theorem weight_sum (h : ∀ j, 0 < r j) : ∑ j, weight r j = 1 := by
  unfold weight
  rw [← Finset.sum_div, div_self (denominator_pos h).ne']

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-! # Families of tensor products on a valuation disk -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral Prices Motion K0 ITensor Filter

variable {E K S U : Type} [Field E] [Field K] [Fintype S] [Fintype U] [Nonempty S] {O : Subring K}

/-- Countably many polynomial tests can be maximized simultaneously.
The additional supremum over j need not be attained. -/
theorem generic_bounds {I J : Type*} [Countable I] (f : ITensor (RingOf E) S →+* ℝ)
    (hf : Monotone f) (A : I → J → K0 E → ITensor (RingOf E) (S ⊕ U))
    (hA : ∀ i j, ∃ d, Family (A i j) d) :
    ∀ᶠ c : E in cocountable, ∀ i r, (∀ j, assisted (pad U) f (A i j (C c)) ≤ r) →
      ∀ j x, x ∈ RingOf E → assisted (pad U) f (A i j x) ≤ r := by
  have := cocountable_countable E
  apply eventually_countable_forall.mpr
  intro i
  let p j x := assisted (pad U) f (A i j x)
  have ht : ∀ᶠ c : E in cocountable, ∀ t : ℚ, (∃ j x, x ∈ RingOf E ∧ ↑t < p j x) →
      ∃ j, ↑t < p j (C c) := by
    apply eventually_countable_forall.mpr
    intro t
    by_cases h : ∃ j x, x ∈ RingOf E ∧ ↑t < p j x
    · obtain ⟨j, x, hx, ht⟩ := h
      obtain ⟨_, hj⟩ := hA i j
      exact (hj.assisted_max f hf).mono fun c hc _ => ⟨j, ht.trans_le (hc x hx)⟩
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  refine ht.mono fun c hc r hr j x hx => ?_
  by_contra! h
  obtain ⟨t, h₁, h₂⟩ := exists_rat_btwn h
  obtain ⟨k, hk⟩ := hc t ⟨j, x, hx, h₂⟩
  exact (h₁.trans hk).not_ge (hr k)

end Unification.OmegaNetworks.Compression.Valued
end

/-!
# Submean estimates for pinned prices

Genericity is needed uniformly over words of probes. For a given
word take the supremum over the common translation first. Rational
thresholds reduce this extra supremum to countably many comparisons.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Problem
open Spectral ITensor Prices Motion K0 Assignment Filter

variable {F E S I U : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (H : Problem F E S I)

def aff (a b : U → K0 E) (x : K0 E) := fun i => a i + b i * x

theorem affine_family (a b : U → K0 E) (w : List (Test F S I U)) (y : K0 E) :
    ∃ d, Family (fun x => (w.map (H.test (translate (aff a b x) y))).prod) d := by
  have e (x) : translate (aff a b x) y = fun i => (a i + y) + b i * x := by
    funext i
    exact add_right_comm _ _ _
  simp_rw [e]
  exact H.test_family _ _ w

theorem cap_pos (j : Option I) : 0 < H.cap j := by
  cases j with
  | none => exact Real.rpow_pos_of_pos (by norm_num) _
  | some i =>
    obtain ⟨g, hg⟩ := H.feasible 0 (RingOf E).zero_mem
    exact ((g.nonneg _).trans (hg i)).trans_lt (H.slack i)

variable [Fintype I] [Countable F] [Uncountable E]

def charge (z : U → K0 E) : Test F S I U → ℝ
  | .inl (_, i) => Real.log (H.cap i)
  | .inr A => Real.log (H.price z A)

private theorem word_bound (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E)
    (w : List (Test F S I U)) (y : K0 E) (hy : y ∈ RingOf E) :
    H.measure (translate z y) w ≤ Real.exp (w.map (H.charge z)).sum := by
  let p (A : Tensor F (S ⊕ U)) := Real.exp (Real.log (H.price z A))
  obtain ⟨g, hg, hp⟩ := H.price_controls z hz hy
  have h (A) : g.point H.inc A ≤ p A := by
    by_cases ha : A = 0
    · simp [ha, p]
    unfold p
    have hpos : 0 < H.price z A := zero_lt_one.trans_le (Tensor.value_one_le ((H.model z).point_mono H.inc) ha)
    rw [Real.exp_log hpos]
    exact hp A
  have he (i : Test F S I U) : H.scores p i = Real.exp (H.charge z i) := by
    rcases i with ⟨j, i⟩ | A
    · exact (Real.exp_log (H.cap_pos i)).symm
    · rfl
  refine ((H.supports_iff _ p).mp ⟨g, hg, h⟩ w).trans_eq ?_
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons, List.sum_cons, List.prod_cons, Real.exp_add, he, ih]

private theorem generic_affine (a b : U → K0 E)
    (hz : ∀ x ∈ RingOf E, ∀ i, aff a b x i ∈ RingOf E) :
    ∀ᶠ c : E in cocountable, ∀ w, ∀ x ∈ RingOf E, ∀ y ∈ RingOf E,
      H.measure (translate (aff a b x) y) w ≤ Real.exp (w.map (H.charge (aff a b (C c)))).sum := by
  have := countable_tensor (K := F) (S := S ⊕ U)
  let A (w : List (Test F S I U)) (y : RingOf E) (x : K0 E) :=
    (w.map (H.test (translate (aff a b x) y))).prod
  have hA w y : ∃ d, Family (A w y) d := H.affine_family a b w y.val
  refine (generic_bounds H.f H.mono A hA).mono fun c hc w x hx y hy => ?_
  exact hc w _ (fun j => H.word_bound _ (hz _ (C_mem c)) w _ j.2) ⟨y, hy⟩ x hx

variable (cmp : Routing.SpectralComparison F)
include cmp

private theorem profile_bound {J : Type} [Fintype J] (w : J → ℝ) (hw : ∑ j, w j = 1)
    (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) (v : J → U → K0 E)
    (h : ∀ l, ∀ y ∈ RingOf E, H.measure (translate z y) l ≤
      Real.exp (∑ j, w j * (l.map (H.charge (v j))).sum)) (A : Tensor F (S ⊕ U)) :
    Real.log (H.price z A) ≤ ∑ j, w j * Real.log (H.price (v j) A) := by
  let p (A : Tensor F (S ⊕ U)) := Real.exp (∑ j, w j * Real.log (H.price (v j) A))
  have e (i : Test F S I U) : Real.exp (∑ j, w j * H.charge (v j) i) = H.scores p i := by
    rcases i with ⟨j, i⟩ | B
    · simp only [charge, scores, ← Finset.sum_mul, hw, one_mul, Real.exp_log (H.cap_pos i)]
    · rfl
  have e' (l : List (Test F S I U)) :
      Real.exp (∑ j, w j * (l.map (H.charge (v j))).sum) = (l.map (H.scores p)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_add, Finset.sum_add_distrib,
        Real.exp_add, e, ih]
  obtain ⟨x, hx, hp, _⟩ := H.model_peak z hz
  obtain ⟨g, hg, he⟩ := (H.supports_iff _ _).mpr fun l => (h l x hx).trans_eq (e' l)
  by_cases ha : A = 0
  · simp [ha]
  rw [H.price_eq cmp z hz hx hp g hg, Real.log_le_iff_le_exp
    (zero_lt_one.trans_le (Tensor.value_one_le (g.point_mono H.inc) ha))]
  exact he A

theorem star (a b : U → K0 E) (x : K0 E) (hx : x ∈ RingOf E) {n : ℕ}
    (c : Fin n → K0 E) (r : Option (Fin n) → ℚ)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (hr : ∀ j, 0 < r j) (hz : ∀ i, aff a b x i ∈ RingOf E)
    (he : ∀ j y, y ∈ RingOf E → ∀ i, aff a b (armEnd c r y j) i ∈ RingOf E) :
    ∀ᶠ u : E in cocountable, ∀ A : Tensor F (S ⊕ U),
      Real.log (H.price (aff a b x) A) ≤
        ∑ j, weight r j * Real.log (H.price (aff a b (armEnd c r (C u) j)) A) := by
  let e j y := aff a b (armEnd c r y j)
  have affine (j) : ∃ a' b', e j = aff a' b' := by
    cases j with
    | none =>
      refine ⟨a, fun i => b i * t (-r none), ?_⟩
      funext y i
      simp [e, aff, armEnd, mul_assoc]
    | some j =>
      refine ⟨(fun i => a i + b i * c j), fun i => b i * t (r (some j)), ?_⟩
      funext y i
      simp [e, aff, armEnd, mul_add, mul_assoc, add_assoc]
  have ends (j) : ∀ᶠ u : E in cocountable, ∀ w,
      ∀ y ∈ RingOf E, ∀ z ∈ RingOf E, H.measure (translate (e j y) z) w ≤
        Real.exp (w.map (H.charge (e j (C u)))).sum := by
    obtain ⟨v, w, eq⟩ := affine j
    have h : ∀ y ∈ RingOf E, ∀ i, e j y i ∈ RingOf E := he j
    rw [eq] at h ⊢
    exact H.generic_affine v w h
  refine (eventually_all.mpr ends).mono fun u hu => H.profile_bound cmp _ (weight_sum hr) _ hz _ ?_
  intro l y hy
  obtain ⟨d, h⟩ := H.affine_family a b l y
  let R j := (l.map (H.charge (e j (C u)))).sum
  let μ := ∑ j, weight r j * R j
  refine h.assisted_star H.f H.mono H.scal c hc hd r hr R (fun j z hz => hu j l z hz y hy)
    μ ?_ x hx
  have eq : (∑ j, (μ - R j) / (r j : ℝ)) = 0 := by
    have hp : 0 < ∑ j, (r j : ℝ)⁻¹ :=
      Finset.sum_pos (fun j _ => inv_pos.mpr (Rat.cast_pos.mpr (hr j))) Finset.univ_nonempty
    have h : μ * (∑ j, (r j : ℝ)⁻¹) = ∑ j, (r j : ℝ)⁻¹ * R j := by
      simp only [μ, weight, div_mul_eq_mul_div, ← Finset.sum_div, div_mul_cancel₀ _ hp.ne']
    simp only [sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum, h,
      mul_comm (R _), sub_self]
  exact eq.ge

end Unification.OmegaNetworks.Compression.Valued.Problem
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Problem
open Spectral Prices Motion K0 Filter

variable {F E S I U V : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype I] [Countable F] [Uncountable E]
    (H : Problem F E S I) [Fintype U] [DecidableEq U]

def values (p : U → G E) : Tensor F U → ℝ :=
  Tensor.values 1 (H.spectral p) ∘ Tensor.place Sum.inr

variable (cmp : Routing.SpectralComparison F)
include cmp

theorem value_wire (p : U → G E) (i j) : H.values p (Tensor.wire F i j 2) = H.gap (p i) (p j) := by
  rw [values, Function.comp_apply, Tensor.place_wire, gap_eq H cmp]
  exact one_mul _

theorem value_shift (p : U → G E) (g : G E) : H.values (fun i => g * p i) = H.values p := by
  unfold values
  rw [spectral_shift H cmp]

theorem value_star (a b : U → K0 E) (x : K0 E) (hx : 0 ≤ val E x) {n : ℕ}
    (c : Fin n → K0 E) (r : Option (Fin n) → ℚ)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (hr : ∀ j, 0 < r j) (ha : ∀ i, 0 < val E (a i)) (hb : ∀ i, 0 < val E (b i))
    (ho : ∀ i, 0 < val E (t (-r none) * b i)) :
    ∀ᶠ u : E in cocountable, ∀ A : Tensor F U,
      H.values (fun i => shift (aff a b x i)) A ≤ ∑ j, weight r j *
        H.values (fun i => shift (aff a b (armEnd c r (C u) j) i)) A := by
  have prod {v y : K0 E} (hv : 0 < val E v) (hy : 0 ≤ val E y) : 0 < val E (v * y) := by
    rw [(val E).map_mul]
    exact hv.trans_le (le_add_of_nonneg_right hy)
  have hm (i) := (val E).map_lt_add (ha i) (prod (hb i) hx)
  have he (j y) (hy : 0 ≤ val E y) (i) : 0 < val E (aff a b (armEnd c r y j) i) := by
    apply (val E).map_lt_add (ha i)
    cases j with
    | none =>
      rw [armEnd, ← mul_assoc, mul_comm (b i)]
      exact prod (ho i) hy
    | some j =>
      apply prod (hb i) ((val E).map_le_add (hc j) ?_)
      rw [(val E).map_mul, val_t]
      exact add_nonneg (WithTop.coe_nonneg.mpr (hr _).le) hy
  have h := H.star cmp a b x hx c r hc hd hr (fun i => (hm i).le) (fun j y hy i => (he j y hy i).le)
  refine h.mono fun u hu A => ?_
  have eq (p : U → K0 E) (hp : ∀ i, 0 < val E (p i)) :
      H.values (fun i => shift (p i)) A = Real.log (H.price p (Tensor.place Sum.inr A)) / Real.log 2 := by
    have e : idx ∘ (fun i => shift (p i)) = p := funext fun i => idx_shift (hp i)
    simp only [values, spectral, e, Function.comp_apply, Tensor.values, one_mul]
  have h' j := eq _ (he j _ (C_mem u))
  rw [eq (aff a b x) hm]
  simp only [h', ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hu _) (Real.log_nonneg (by norm_num))

end Unification.OmegaNetworks.Compression.Valued.Problem
end
