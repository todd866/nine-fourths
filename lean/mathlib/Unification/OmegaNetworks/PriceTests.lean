-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceLift

/-!
# Constant tests suffice for a lifted price

A restriction to an old-site tensor uses finitely many matrix entries.
Power interpolation bounds its value at integral entries by the uniform
bound at constant entries, even if the old tensor itself varies.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor
open Spectral Prices

variable {E K S U : Type} [Field E] [Field K] [Algebra E K]
  [Fintype S] [Nonempty S] [Fintype U] {O : Subring K} (hv : constants E K ≤ O)

theorem fromBase_table (X : S → Type) [∀ s, Fintype (X s)] (u : (∀ s, X s) → E) :
    fromBase hv (Tensor.ofRaw (Raw.ofTable X u)) = table O X (fun x => algebraMap E K (u x)) := by
  apply ofRaw_eq
  refine equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [Raw.coeff_map, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

variable [Infinite E] (f : Tensor E S →+* ℝ) (g : ITensor O S →+* ℝ)
    (hg : Monotone g) (he : ∀ A, g (fromBase hv A) = f A)
include hg he

theorem lift_test (A : Tensor E (S ⊕ U)) {r : ℝ}
    (h : ∀ B, Tensor.pad U B ≤ A → f B ≤ r)
    (B : ITensor O S) (hB : pad U B ≤ fromBase hv A) : g B ≤ r := by
  classical
  revert h hB
  refine Quotient.inductionOn₂ A B fun a b h hB => ?_
  let φ := algebraMap E K
  let I := Σ s, (Raw.pad U b).leg s × a.leg s
  let w (x : ∀ s, b.leg s) : ∀ s, (Raw.pad U b).leg s := Sum.rec x (fun _ => ())
  let X (l : I → K) := table O b.leg
    (fun x => ∑ i : a.term, ∏ s, ∑ y, l ⟨s, w x s, y⟩ * φ (a.factor i s y))
  have hp (l : I → K) (j : I) : ∃ d, Family (fun c => X (Function.update l j c)) d := by
    let L (i : I) := if i = j then Polynomial.X else Polynomial.C (l i)
    have e (i : I) (c : K) : (L i).eval c = Function.update l j c i := by
      by_cases h : i = j <;> simp [L, h]
    let P (x : ∀ s, b.leg s) :=
      ∑ i : a.term, ∏ s, ∑ y, L ⟨s, w x s, y⟩ * Polynomial.C (φ (a.factor i s y))
    obtain ⟨d, hd⟩ := of_polynomial (O := O) b.leg P
    refine ⟨d, ?_⟩
    simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, e] using hd
  have hr (l : I → K) (hl : ∀ i, l i ∈ constants E K) : g (X l) ≤ r := by
    choose v ev using hl
    let F (x : ∀ s, b.leg s) := ∑ i : a.term, ∏ s, ∑ y, v ⟨s, w x s, y⟩ * a.factor i s y
    let C := Raw.ofTable b.leg F
    have e : X l = fromBase hv (Tensor.ofRaw C) := by
      rw [show C = Raw.ofTable _ F from rfl, fromBase_table]
      unfold X F
      simp only [map_sum, map_prod, map_mul, ev]
      rfl
    rw [e, he]
    apply h
    refine ⟨fun s x y => v ⟨s, x, y⟩, fun x => ?_⟩
    erw [Raw.pad_coeff, Raw.coeff_ofTable]
    have hx : w (fun s => x (.inl s)) = x := by funext j; cases j <;> rfl
    unfold F
    rw [hx]
  obtain ⟨L, hi, hL⟩ := hB
  let l (i : I) := L i.1 i.2.1 i.2.2
  have hz := bound_grid X hp g hg (fun c hc => by simpa using hg (scalar_le_one O c hc)) hv hr
    l (fun i => hi _ _ _)
  have e : X l = ofRaw b := by
    rw [← table_coeff O b]
    unfold X
    apply congrArg
    funext x
    have H := hL (w x)
    rw [Raw.pad_coeff] at H
    exact H.symm
  rw [e] at hz
  exact hz

theorem lift_assisted (hf : Monotone f) (A : Tensor E (S ⊕ U)) :
    assisted (pad U) g (fromBase hv A) ≤ Tensor.assisted f A := by
  obtain ⟨k, hk, ek, ea⟩ := (Tensor.assisted_minimum f hf A).1
  refine ((extensionData g hg).test_iff _ _).mpr fun n B hB => ?_
  rw [← map_pow] at hB
  refine lift_test hv f g hg he _ ?_ B hB
  intro C hC
  rw [← ea, ← map_pow, ← ek]
  exact hk hC

end Unification.OmegaNetworks.Compression.Valued.ITensor
end

/-! # Lifting simultaneous parameter tests to the integral ring -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor
open Spectral Prices

variable {F K S I : Type} [Field F] [Field K] [Algebra F K]
    [Fintype S] [Nonempty S] {O : Subring K} (hv : constants F K ≤ O)

/-- Changing the coefficient field commutes with adding trivial sites. -/
theorem fromBase_pad (U : Type) [Fintype U] (A : Tensor F S) :
    fromBase hv (Tensor.pad U A) = pad U (fromBase hv A) := by
  refine Quotient.inductionOn A fun a => ?_
  apply ofRaw_eq
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro i (s | u) x
  · rfl
  · exact map_one (algebraMap F K)

theorem Family.list_prod {I : Type*} (A : I → K → ITensor O S) (h : ∀ i, ∃ d, Family (A i) d)
    (w : List I) : ∃ d, Family (fun x => (w.map (fun i => A i x)).prod) d := by
  induction w with
  | nil =>
    refine ⟨0, fun _ => Unit, inferInstance, fun _ => 1, by simp, fun _ => ?_⟩
    simp only [List.map_nil, List.prod_nil, Polynomial.eval_one]
    exact (scalar_one (S := S) (O := O)).symm
  | cons i w ih =>
    obtain ⟨d, hd⟩ := h i
    obtain ⟨e, he⟩ := ih
    exact ⟨d + e, hd.mul he⟩

def liftFamily (X : S → Type) [∀ s, Fintype (X s)] (A : (∀ s, X s) → Polynomial F)
    (x : K) : ITensor O S :=
  table O X (fun u => ((A u).map (algebraMap F K)).eval x)

theorem liftFamily_constant (X : S → Type) [∀ s, Fintype (X s)]
    (A : (∀ s, X s) → Polynomial F) (x : F) :
    liftFamily X A (algebraMap F K x) = fromBase hv (evalFamily X A x) := by
  unfold evalFamily liftFamily
  rw [fromBase_table]
  simp only [Polynomial.eval_map_apply]

/-- For a fixed integral parameter, a lifted price passes all product
tests if the original tests hold off a finite set in the infinite base. -/
theorem lift_shared [Infinite F] (f : Tensor F S →+* ℝ) (hf : Monotone f)
    (g : ITensor O S →+* ℝ) (hg : Monotone g) (he : ∀ A, g (fromBase hv A) = f A)
    (B : Finset F) (X : I → S ⊕ Unit → Type) [∀ i s, Fintype (X i s)]
    (P : ∀ i, (∀ s, X i s) → Polynomial F) (p : I → ℝ)
    (h : ∀ z ∉ B, ∀ w : List I, ∀ T, Tensor.pad Unit T ≤
      (w.map (fun i => evalFamily (X i) (P i) z)).prod → f T ≤ (w.map p).prod)
    (z : K) (hz : z ∈ O) :
    ∃ k : ITensor O (S ⊕ Unit) →+* ℝ, Monotone k ∧ (∀ T, k (pad Unit T) = g T) ∧
      ∀ i, k (liftFamily (X i) (P i) z) ≤ p i := by
  classical
  let A i : K → ITensor O (S ⊕ Unit) := liftFamily (X i) (P i)
  have hA i : ∃ d, Family (A i) d := of_polynomial _ _
  let H := extensionData (U := Unit) g hg
  apply (H.assisted_extension_iff _ p).mpr
  intro w
  obtain ⟨d, hd⟩ := Family.list_prod A hA w
  let J := (↑B : Set F)ᶜ
  let _ : Infinite J := B.finite_toSet.infinite_compl.to_subtype
  let v (j : J) := algebraMap F K j.val
  have hvi : Function.Injective v := fun _ _ h => Subtype.ext ((algebraMap F K).injective h)
  refine hd.assisted_bound g hg v hvi (fun i => hv ⟨i.val, rfl⟩) ?_ ?_ z hz
  · intro i j
    simp only [v, ← map_sub, ← map_inv₀]
    exact hv ⟨_, rfl⟩
  · intro i
    let T j := evalFamily (X j) (P j) i.val
    have ha : (w.map (fun j => A j (v i))).prod = fromBase hv (w.map T).prod := by
      erw [map_list_prod (fromBase hv), List.map_map]
      exact congrArg List.prod (List.map_congr_left fun j _ => liftFamily_constant hv _ _ _)
    rw [ha]
    exact (lift_assisted hv f g hg he hf _).trans
      ((Tensor.assisted_extension_iff f hf T p).mp ((Tensor.extension_iff f hf T p).mpr (h i.val i.property)) w)

end Unification.OmegaNetworks.Compression.Valued.ITensor
end
