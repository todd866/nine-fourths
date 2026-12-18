-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSites

/-!
# Moving a single leg along a wire

The old and new sites both pin the wire label to the corresponding
leg coordinate. For each target assignment there is exactly one
source assignment satisfying these local conditions and the wire.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Raw

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

private theorem shared_on {U : Finset S} (hU : U.Nonempty) {n : ℕ} (i : Fin n) :
    (shared K U n).coeff (fun s => port U s i) = 1 := by
  change (∑ j : Fin n, ∏ s, if port U s i = port U s j then (1 : K) else 0) = 1
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    obtain ⟨s, hs⟩ := hU
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [port, hs, hj.symm])

private theorem shared_support {U : Finset S} {n : ℕ} (x : S → Fin n)
    (h : (shared K U n).coeff x ≠ 0) : ∃ i, ∀ s, x s = port U s i := by
  change (∑ i : Fin n, ∏ s, if x s = port U s i then (1 : K) else 0) ≠ 0 at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, fun s => by
    by_contra he
    exact hi (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right he))⟩

theorem integral_move {O : Subring K} (A : Raw K T) (f g : T → S) (t : T) (h : ∀ u, u ≠ t → f u = g u) :
    Valued.Restricts O (A.group f * wire K (f t) (g t) (Fintype.card (A.leg t))) (A.group g) := by
  classical
  let e := Fintype.equivFin (A.leg t)
  let U : Finset S := {f t, g t}
  let W := shared K U (Fintype.card (A.leg t))
  let C := A.group f * W
  let ok (s : S) (x : (A.group g).leg s) (y : C.leg s) :=
    (∀ u (hf : f u = s) (hg : g u = s), y.1 ⟨u, hf⟩ = x ⟨u, hg⟩) ∧
    (∀ hf : f t = s, e (y.1 ⟨t, hf⟩) = y.2) ∧
    (∀ hg : g t = s, e (x ⟨t, hg⟩) = y.2)
  change Valued.Restricts O C (A.group g)
  refine (Valued.restricts_iff _ _).mpr ⟨fun s x y => if ok s x y then 1 else 0,
    fun s x y => by by_cases h : ok s x y <;> simp [h], fun x => ?_⟩
  let v (u : T) := x (g u) ⟨u, rfl⟩
  have hv u s (hg : g u = s) : x s ⟨u, hg⟩ = v u := by subst s; rfl
  let z := e (v t)
  let y₀ (s : S) : C.leg s := (fun u => v u, port U s z)
  have ho (s : S) : ok s (x s) (y₀ s) := by
    refine ⟨fun u hf hg => (hv u s hg).symm, ?_, ?_⟩
    · rintro rfl
      simp [y₀, port, U, z]
    · rintro rfl
      simp [y₀, port, U, z, v]
  rw [Fintype.sum_eq_single y₀]
  · simp only [ho, ↓reduceIte, Finset.prod_const_one, one_mul]
    change (A.group g).coeff x = (A.group f * W).coeff y₀
    rw [coeff_mul, coeff_group, coeff_group]
    change A.coeff v = A.coeff v * (shared K U _).coeff (fun s => port U s z)
    rw [shared_on (by simp [U]), mul_one]
  · intro y hy
    by_cases he : ∀ s, ok s (x s) (y s)
    swap
    · obtain ⟨s, hs⟩ := not_forall.mp he
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)) _
    by_cases hw : W.coeff (fun s => (y s).2) = 0
    · simp only [C, coeff_mul, hw, mul_zero]
    obtain ⟨i, hi⟩ := shared_support (fun s => (y s).2) hw
    have hin (s : S) (hs : s ∈ U) : (y s).2 = i := (hi s).trans (ite_eq_left hs)
    have hiz : i = z := (hin (g t) (by simp [U])).symm.trans ((he (g t)).2.2 rfl).symm
    subst i
    exfalso
    apply hy
    funext s
    refine Prod.ext ?_ (hi s)
    funext u
    rcases u with ⟨u, hu⟩
    by_cases hut : u = t
    · subst u
      exact e.injective (((he s).2.1 hu).trans (hin s (by simp [U, hu])))
    · have hg : g u = s := (h u hut).symm.trans hu
      exact ((he s).1 u hu hg).trans (hv u s hg)

end Unification.OmegaNetworks.Compression.Spectral.Raw
end

/-!
# Transporting a tensor between placements
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [Fintype S] [DecidableEq S] in
/-- Iterate a transport bound proved for one leg at a time. -/
theorem move_all {M : Type*} [CommMonoid M] [Preorder M]
    (V : (T → S) → M) (W : T → S → S → M)
    (hmul : ∀ a b c : M, a ≤ b → c * a ≤ c * b)
    (move : ∀ (f g : T → S) (t : T), (∀ u, u ≠ t → f u = g u) →
      V g ≤ V f * W t (f t) (g t)) (f g : T → S) :
    V g ≤ V f * ∏ t, W t (f t) (g t) := by
  let mix (U : Finset T) (t : T) := if t ∈ U then g t else f t
  have step (U : Finset T) : V (mix U) ≤ V f * ∏ t ∈ U, W t (f t) (g t) := by
    induction U using Finset.induction_on with
    | empty => simp [mix]
    | @insert t U ht ih =>
      have hm := move (mix U) (mix (insert t U)) t (by intro u hu; simp [mix, hu])
      have hfg : mix U t = f t := ite_eq_right ht
      have hgg : mix (insert t U) t = g t := ite_eq_left (Finset.mem_insert_self _ _)
      rw [hfg, hgg, mul_comm] at hm
      rw [Finset.prod_insert ht, mul_left_comm]
      exact hm.trans (hmul _ _ _ ih)
  simpa [mix] using step Finset.univ

variable [Nonempty T] (p : Tensor K S →+* ℝ) (hp : Monotone p)
include hp

omit [Nonempty T] [DecidableEq T] in
/-- Convert multiplicative wire bounds into an additive estimate on logs. -/
theorem log_transport (V : (T → S) → ℝ) (n : T → ℕ)
    (pos : ∀ f, 0 < V f) (dim : ∀ t, 0 < n t)
    (h : ∀ f g, V g ≤ V f * ∏ t, p (wire K (f t) (g t) (n t))) (f g : T → S) :
    |Real.log (V f) - Real.log (V g)| ≤ ∑ t, dist p (f t) (g t) * Real.log (n t) := by
  have bound (f g : T → S) :
      Real.log (V g) - Real.log (V f) ≤
        ∑ t, dist p (f t) (g t) * Real.log (n t) := by
    have hg := pos g
    have hf := pos f
    have hW (t : T) : 0 < p (wire K (f t) (g t) (n t)) := by
      rw [price_wire p hp _ _ (dim t)]
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (dim t)) _
    have he := Real.log_le_log hg (h f g)
    rw [Real.log_mul hf.ne' (Finset.prod_pos fun t _ => hW t).ne',
      Real.log_prod (fun t _ => (hW t).ne')] at he
    apply sub_le_iff_le_add'.mpr
    refine he.trans_eq (congrArg _ (Finset.sum_congr rfl fun t _ => ?_))
    rw [price_wire p hp _ _ (dim t), Real.log_rpow (Nat.cast_pos.mpr (dim t))]
  refine abs_sub_le_iff.mpr ⟨?_, bound f g⟩
  simpa only [dist_comm p (g _) (f _)] using bound g f

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

/-! # Transport of valued prices by wires over the base field -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor
open Spectral

variable {K S T E : Type} [Field K] [Field E] [Algebra E K] {O : Subring K}
  [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] (hO : constants E K ≤ O)

theorem transport (A : Raw K T) (f g : T → S) :
    place g (ofRaw A) ≤ place f (ofRaw A) * ∏ t, wire hO (f t) (g t) (Fintype.card (A.leg t)) := by
  refine Tensor.move_all (fun f => place f (ofRaw A))
    (fun t i j => wire hO i j (Fintype.card (A.leg t))) mul_le_mul_left ?_ f g
  intro v w t h
  rw [wire_ofRaw]
  exact Raw.integral_move A v w t h

variable [Nonempty T] (p : ITensor O S →+* ℝ) (hp : Monotone p)
include hp

theorem price_place_pos (f : T → S) {A : ITensor O T} (h : A ≠ 0) : 0 < p (place f A) := by
  let _ : Nonempty S := ⟨f (Classical.arbitrary T)⟩
  revert h
  refine Quotient.inductionOn A fun a ha => ?_
  obtain ⟨x, hx⟩ := not_forall.mp fun he => ha ((ofRaw_eq_zero a).mpr he)
  have h := hp (place_mono f (scalar_coeff a x))
  rw [place_scalar] at h
  exact (positive_scalar p hp _ hx).trans_le h

theorem price_transport (A : Raw K T) (h : ofRaw (O := O) A ≠ 0) (f g : T → S) :
    |Real.log (p (place f (ofRaw A))) - Real.log (p (place g (ofRaw A)))| ≤
      ∑ t, Tensor.dist (p.comp (fromBase hO)) (f t) (g t) * Real.log (Fintype.card (A.leg t)) := by
  have dim (t : T) : 0 < Fintype.card (A.leg t) := by
    obtain ⟨x, _⟩ := not_forall.mp (fun he => h ((ofRaw_eq_zero A).mpr he))
    exact Fintype.card_pos_iff.mpr ⟨x t⟩
  refine Tensor.log_transport (p.comp (fromBase hO)) (hp.comp (fromBase_mono hO))
    (fun v => p (place v (ofRaw A))) _ (fun v => price_place_pos p hp v h) dim ?_ f g
  intro v w
  have H := hp (transport hO A v w)
  rw [p.map_mul, map_prod] at H
  exact H

theorem price_place_eq (f g : T → S) (h : ∀ t, Tensor.dist (p.comp (fromBase hO)) (f t) (g t) = 0)
    (A : ITensor O T) : p (place f A) = p (place g A) := by
  refine Quotient.inductionOn A fun a => ?_
  change p (place f (ofRaw a)) = p (place g (ofRaw a))
  by_cases hz : ofRaw (O := O) a = 0
  · simp only [hz, place_zero]
  have he := price_transport hO p hp a hz f g
  simp only [h, zero_mul, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at he
  exact Real.log_injOn_pos (price_place_pos p hp f hz) (price_place_pos p hp g hz) he

end Unification.OmegaNetworks.Compression.Valued.ITensor
end
