-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceComparison
import Mathlib.Analysis.MeanInequalities

/-! # Uniform estimates for prices of polynomial tensors on a valuation disk -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

theorem scalar_bound {v : AddValuation K (WithTop ℚ)}
    {W : Subring K} (f : ITensor W S →+* ℝ)
    (hscalar : ∀ (z : K) (q : ℚ), v z = ↑q → f (scalar W S z) = Real.exp (-(q : ℝ)))
    {z : K} {q : ℚ} (hz : ↑q ≤ v z) :
    f (scalar W S z) ≤ Real.exp (-(q : ℝ)) := by
  by_cases h : z = 0
  · rw [h, show scalar W S 0 = 0 from (ofRaw_eq_zero _).mpr (fun y => Spectral.Raw.coeff_ofTable _ _ y),
      map_zero]
    positivity
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp ((v).ne_top_iff.mpr h)
  rw [hscalar z p hp.symm, Real.exp_le_exp]
  exact neg_le_neg (Rat.cast_le.mpr (WithTop.coe_le_coe.mp (hz.trans_eq hp.symm)))

variable {O : Subring K} (X : S → Type) [∀ s, Fintype (X s)]

theorem table_sum {I : Type*} (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (s : Finset I) (A : I → (∀ s, X s) → K) :
    f (table O X (∑ i ∈ s, A i)) ≤ ∑ i ∈ s, f (table O X (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [table_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (hf (table_add _ _ _ _)).trans ?_
    rw [map_add]
    exact add_le_add le_rfl ih

private theorem poly (v : AddValuation K (WithTop ℚ)) (P : Polynomial K) :
    ∃ q : ℚ, ∀ x y, 0 ≤ v x → 0 ≤ v y → ∀ m : ℚ, ↑m ≤ v (x - y) →
      ↑q ≤ v (P.eval x) ∧ ↑(q + m) ≤ v (P.eval x - P.eval y) := by
  induction P using Polynomial.induction_on with
  | C a =>
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ha)
    exact ⟨q, by simp [← hq]⟩
  | add A B ih ig =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := ig
    refine ⟨min q r, fun x y hx hy m hm => ?_⟩
    obtain ⟨h, h'⟩ := hq x y hx hy m hm
    obtain ⟨k, k'⟩ := hr x y hx hy m hm
    simp only [Polynomial.eval_add]
    rw [add_sub_add_comm]
    constructor
    · exact v.map_le_add ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans h)
        ((WithTop.coe_le_coe.mpr (min_le_right _ _)).trans k)
    · exact v.map_le_add ((WithTop.coe_le_coe.mpr (by gcongr; exact min_le_left _ _)).trans h')
        ((WithTop.coe_le_coe.mpr (by gcongr; exact min_le_right _ _)).trans k')
  | monomial n a ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q, fun x y hx hy m hm => ?_⟩
    let P := Polynomial.C a * Polynomial.X ^ n
    obtain ⟨h, h'⟩ := hq x y hx hy m hm
    rw [pow_succ, ← mul_assoc]
    change ↑q ≤ v ((P * Polynomial.X).eval x) ∧
      ↑(q + m) ≤ v ((P * Polynomial.X).eval x - (P * Polynomial.X).eval y)
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    constructor
    · rw [v.map_mul]; exact h.trans (le_add_of_nonneg_right hx)
    · rw [show P.eval x * x - P.eval y * y =
        (P.eval x - P.eval y) * y + P.eval x * (x - y) by ring]
      apply v.map_le_add
      · rw [v.map_mul]; exact h'.trans (le_add_of_nonneg_right hy)
      · rw [v.map_mul, WithTop.coe_add]; exact add_le_add h hm

private theorem coordinate_bound [DecidableEq S] {R : Subring K}
    (f : ITensor R S →+* ℝ) (hf : Monotone f) (X : S → Type) [∀ s, Fintype (X s)]
    (a : (∀ s, X s) → K) :
    f (table R X a) ≤ ∑ i, f (scalar R S (a i)) := by
  classical
  let F i x := if x = i then a i else 0
  have h : (∑ i, F i) = a := by ext x; simp [F]
  calc
    _ = f (table R X (∑ i, F i)) := by rw [h]
    _ ≤ ∑ i, f (table R X (F i)) := table_sum X f hf _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hf (table_single _ _ _ _)

variable {ν : AddValuation K (WithTop ℚ)}
variable {A : K → ITensor (integralRing ν) S} {d : ℕ}

theorem Family.uniform_bound (h : Family A d) :
    ∃ B > (0 : ℝ), ∀ (g : ITensor (integralRing ν) S →+* ℝ), Monotone g →
      (∀ (z : K) (r : ℚ), ν z = ↑r → g (scalar (integralRing ν) S z) = Real.exp (-(r : ℝ))) →
      ∀ x y : K, x ∈ integralRing ν → y ∈ integralRing ν → ∀ m : ℚ, ↑m ≤ ν (x - y) →
        g (A x) ≤ B ∧ |g (A x) - g (A y)| ≤ B * Real.exp (-(m : ℝ)) := by
  classical
  obtain ⟨X, _, P, _, he⟩ := h
  choose q hq using fun i => poly ν (P i)
  let B := ∑ i, Real.exp (-(q i : ℝ))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨B + 1, by linarith, fun g hg hv x y hx hy m hm => ?_⟩
  let v (x : K) (i : ∀ s, X s) := (P i).eval x
  have ha : g (A x) ≤ B := by
    rw [he]
    refine (coordinate_bound g hg _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact scalar_bound g hv (hq i x y hx hy m hm).1
  have diff (x y : K) (hx : x ∈ integralRing ν) (hy : y ∈ integralRing ν) (hm : ↑m ≤ ν (x - y)) :
      g (A x) - g (A y) ≤ B * Real.exp (-(m : ℝ)) := by
    have hb : g (table (integralRing ν) X (v x - v y)) ≤ B * Real.exp (-(m : ℝ)) := by
      unfold B
      rw [Finset.sum_mul]
      refine (coordinate_bound g hg _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Real.exp_add, ← neg_add, ← Rat.cast_add]
      exact scalar_bound g hv (hq i x y hx hy m hm).2
    have hw := hg (table_add (integralRing ν) X (v x - v y) (v y))
    rw [sub_add_cancel, map_add, ← he, ← he] at hw
    linarith
  have hm' : ↑m ≤ ν (y - x) := by rwa [AddValuation.map_sub_swap]
  exact ⟨ha.trans (le_add_of_nonneg_right zero_le_one),
    ((abs_sub_le_iff.mpr ⟨diff x y hx hy hm, diff y x hy hx hm'⟩)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _))⟩

theorem Family.uniform_continuous (h : Family A d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℚ, 0 < m ∧ ∀ (g : ITensor (integralRing ν) S →+* ℝ), Monotone g →
      (∀ (z : K) (r : ℚ), ν z = ↑r → g (scalar (integralRing ν) S z) = Real.exp (-(r : ℝ))) →
      ∀ x y : K, x ∈ integralRing ν → y ∈ integralRing ν → ↑m ≤ ν (x - y) → |g (A x) - g (A y)| ≤ ε := by
  obtain ⟨B, hB, hc⟩ := h.uniform_bound
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
  have hn' := (div_pos hB hε).trans hn
  refine ⟨n, by exact_mod_cast hn', fun g hg hs x y hx hy hm =>
    ((hc g hg hs x y hx hy _ hm).2).trans ?_⟩
  rw [Rat.cast_natCast, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hε).mp (hn.le.trans (by linarith [Real.add_one_le_exp (n : ℝ)]))

end Unification.OmegaNetworks.Compression.Valued.ITensor
end

/-!
# Continuity of minimizing sites

The midpoint of two separated minimizers saves squared radius. A
small interpolation towards a strictly feasible site uses part of
that saving to absorb the change in the polynomial constraints.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Problem
open Spectral Prices Motion K0 ITensor Assignment Routing

variable {F E S I : Type} [Field F] [Field E] [Algebra F (K0 E)]
  [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I] (H : Problem F E S I)

variable (compare : SpectralComparison F)
include compare

omit [Fintype I] in
private theorem absorb (x : K0 E) (hx : x ∈ RingOf E) (t : Fraction)
    (k : Assignment H.f Unit)
    (hk : ∀ i, k.val (H.A i x) ≤ H.q i + t.val * (H.q i - H.p i)) (h : H.minimal x) :
    H.r ^ 2 ≤ radius H.inc H.o k ^ 2 + t.val := by
  obtain ⟨p, hp⟩ := H.feasible x hx
  obtain ⟨b, b₁, b₂⟩ := k.combine p
  let q := b.atSite (.inr ())
  have hq : q.Supports (fun i => H.A i x) H.p := by
    unfold q
    rw [← b.pull_atSite Sum.inr, atUnit]
    exact fun i => (b₂ _).trans (hp i)
  obtain ⟨c, hc, hr⟩ := segment H.inc compare b H.o (.inl ()) (.inr ()) t
  rw [← b.pull_atSite Sum.inl, atUnit, Assignment.ext b₁] at hc hr
  have ht := t.property.1
  have ht' := sub_nonneg.mpr t.property.2
  have hcost : c.Supports (fun i => H.A i x) H.q := by
    intro i
    let A := H.A i x
    have hg := Real.geom_mean_le_arith_mean2_weighted ht' ht (k.nonneg A) (q.nonneg A)
      (sub_add_cancel 1 t.val)
    have h₁ := mul_le_mul_of_nonneg_left (hk i) ht'
    have h₂ := mul_le_mul_of_nonneg_left (hq i) ht
    have h₃ := mul_nonneg (sq_nonneg t.val) (sub_nonneg.mpr (H.slack i).le)
    change c.val A ≤ H.q i
    unfold A at *
    linarith only [(hc _).trans hg, h₁, h₂, h₃]
  have hr' := pow_le_pow_left₀ H.bound.1 (h c hcost) 2
  have h₁ : radius H.inc H.o q ≤ 1 := Tensor.dist_le_one _ (q.point_mono H.inc) _ _
  have h₂ : 0 ≤ radius H.inc H.o q := Assignment.dist_nonneg H.inc _ _ _
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h₁ 2) ht
  have h₄ := mul_nonneg ht (sq_nonneg (radius H.inc H.o k))
  have h₅ := mul_nonneg (mul_nonneg ht ht')
    (sq_nonneg (dist H.inc b (.inr (.inl ())) (.inr (.inr ()))))
  unfold q at h₃
  linarith only [hr', hr, h₃, h₄, h₅]

theorem continuity (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℚ, 0 < N ∧ ∀ (z : Bool → K0 E) (g : Assignment H.f Bool),
      (∀ i, z i ∈ RingOf E) → ↑N ≤ val E (z true - z false) →
      (∀ i, H.minimal (z i)) → H.Joint z g → dist H.inc g (.inr true) (.inr false) ≤ ε := by
  let t : Fraction := ⟨min (ε ^ 2 / 8) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have ht : 0 < t.val := lt_min (by positivity) zero_lt_one
  let δ i := t.val * (H.q i - H.p i)
  have hd i : 0 < δ i := mul_pos ht (sub_pos.mpr (H.slack i))
  choose m _ hm using fun i => (H.poly i).choose_spec.uniform_continuous (hd i)
  obtain ⟨N, hN⟩ := (Set.finite_range m).bddAbove
  refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z g hz hv hl hp => ?_⟩
  have hb (b : Bool) := (pinned_iff H.inc H.o (g.atSite b) _ _ _).mp (hp b)
  have hr (b : Bool) : radius H.inc H.o (g.atSite b) = H.r :=
    le_antisymm (hb b).2 (hl b _ (hb b).1)
  let u : Fraction := ⟨1 / 2, by norm_num⟩
  obtain ⟨k, hk, hr'⟩ := segment H.inc compare g H.o true false u
  rw [hr, hr] at hr'
  have hq (i : I) : k.val (H.A i (z true)) ≤ H.q i + δ i := by
    let j := g.atSite false
    have hv' : ↑(m i) ≤ val E (z true - z false) :=
      (WithTop.coe_le_coe.mpr ((hN ⟨i, rfl⟩).trans (le_max_left _ _))).trans hv
    have he (a : K0 E) (r : ℚ) (ha : val E a = ↑r) :
        j.val (scalar (RingOf E) _ a) = Real.exp (-(r : ℝ)) := by
      rw [← pad_scalar, j.old, H.scal _ _ ha]
    have hdiff := (abs_sub_le_iff.mp (hm i j.val j.mono he _ _ (hz true) (hz false) hv')).1
    have h₁ := (hb true).1 i
    have h₂ := (hb false).1 i
    refine (hk _).trans (mix_le ((g.atSite true).nonneg _) ((g.atSite false).nonneg _) ?_ ?_ u)
    · exact h₁.trans (le_add_of_nonneg_right (hd i).le)
    · unfold j at hdiff
      exact (sub_le_iff_le_add'.mp hdiff).trans (add_le_add_left h₂ _)
  have hk' := H.absorb compare (z true) (hz true) t k hq (hl true)
  have hh : t.val ≤ ε ^ 2 / 8 := min_le_left _ _
  dsimp only [u] at hr'
  nlinarith only [hk', hr', hh, hε]

end Unification.OmegaNetworks.Compression.Valued.Problem
end
