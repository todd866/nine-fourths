-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceExtension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Extending the coefficient field

A field homomorphism acts entrywise on both tensor factors and local
restriction matrices. It therefore induces a monotone semiring homomorphism.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral

variable {K L S : Type} [Field K] [Field L] [Fintype S]

namespace Raw

theorem Restricts.map {A B : Raw K S} (h : A.Restricts B) (f : K →+* L) :
    (A.map f).Restricts (B.map f) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun s x y => f (P s x y), fun x => ?_⟩
  change ∀ s, B.leg s at x
  change (B.map f).coeff x = ∑ i : A.term, ∏ s, ∑ y, f (P s (x s) y) * f (A.factor i s y)
  rw [coeff_map, hP]
  simp only [map_sum, map_prod, map_mul]

end Raw

namespace Tensor

def map (f : K →+* L) : Tensor K S →+* Tensor L S where
  toFun := Quotient.map (fun A => A.map f) fun _ _ h => ⟨h.1.map f, h.2.map f⟩
  map_zero' := by
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun i => Empty.elim i
  map_one' := by
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun _ _ _ => map_one f
  map_mul' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun _ _ _ => map_mul f _ _
  map_add' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    rintro (i | i) s (x | x)
    · rfl
    · exact map_zero f
    · exact map_zero f
    · rfl

@[simp] theorem map_ofRaw (f : K →+* L) (A : Raw K S) :
    map f (ofRaw A) = ofRaw (A.map f) := rfl

theorem map_mono (f : K →+* L) : Monotone (map (S := S) f) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => Raw.Restricts.map h f

end Tensor
end Unification.OmegaNetworks.Compression.Spectral
end

/-!
# Descent of restriction along a finite field extension

One extra diagonal label records one basis index at every site. Its
dimension depends on the field and the sites, and stays fixed even as
the local dimensions grow under tensor powers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Raw

variable {K L S : Type} [Field K] [Field L] [Algebra K L] [Fintype S]

private theorem project_prod [DecidableEq S] {d : ℕ} (b : Module.Basis (Fin d) K L)
    (π : L →ₗ[K] K) (v : S → L) :
    π (∏ s, v s) = ∑ j : S → Fin d, (∏ s, b.repr (v s) (j s)) * π (∏ s, b (j s)) := by
  have e : (∏ s, v s) = ∏ s, ∑ i, b.repr (v s) i • b i :=
    Finset.prod_congr rfl fun s _ => (b.sum_repr _).symm
  rw [e, Fintype.prod_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem repr_sum {d : ℕ} (b : Module.Basis (Fin d) K L) (j : Fin d)
    {X : Type} [Fintype X] (u : X → L) (v : X → K) :
    b.repr (∑ y, u y * algebraMap K L (v y)) j = ∑ y, b.repr (u y) j * v y := by
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

open Classical in
theorem descend [Nonempty S] [Module.Finite K L] {A B : Raw K S}
    (h : (A.map (algebraMap K L)).Restricts (B.map (algebraMap K L))) :
    (diag K S (S → Fin (Module.finrank K L)) * A).Restricts B := by
  classical
  obtain ⟨P, hP⟩ := h
  change (s : S) → B.leg s → A.leg s → L at P
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have hbase (c : K) : π (algebraMap K L c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul, mul_one]
  let b := Module.finBasis K L
  let J := S → Fin (Module.finrank K L)
  let w (j : J) (s : S) := if s = Classical.arbitrary S then π (∏ a, b (j a)) else 1
  let Q (s : S) (x : B.leg s) (z : J × A.leg s) :=
    b.repr (P s x z.2) (z.1 s) * w z.1 s
  have localSum (i : A.term) (j : J) (s : S) (x : B.leg s) :
      (∑ z : J × A.leg s, Q s x z * ((if z.1 = j then 1 else 0) * A.factor i s z.2)) =
      b.repr (∑ y, P s x y * algebraMap K L (A.factor i s y)) (j s) * w j s := by
    rw [repr_sum, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Q, J, mul_ite, ite_mul, mul_right_comm]
  refine ⟨Q, fun x => ?_⟩
  have hh : algebraMap K L (B.coeff x) =
      ∑ i : A.term, ∏ s, ∑ y : A.leg s, P s (x s) y * algebraMap K L (A.factor i s y) :=
    (B.coeff_map _ x).symm.trans (hP x)
  rw [← hbase (B.coeff x), hh, map_sum]
  change _ = ∑ t : J × A.term, ∏ s, ∑ z : J × A.leg s, Q s (x s) z *
    ((if z.1 = t.1 then 1 else 0) * A.factor t.2 s z.2)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [project_prod b π]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [localSum, Finset.prod_mul_distrib]
  simp [w]

end Unification.OmegaNetworks.Compression.Spectral.Raw
end

section
/-!
# Specializing a tensor restriction

The equations in the local matrix entries have coefficients in the base
field. A maximal ideal containing the kernel of evaluation preserves all
the equations simultaneously. Its residue field is a finite extension
since it is finitely generated as an algebra.
-/

namespace Unification.OmegaNetworks.Compression.Spectral.Raw

variable {K L S : Type} [Field K] [Field L] [Algebra K L] [Fintype S]

theorem specialize {A B : Raw K S}
    (h : (A.map (algebraMap K L)).Restricts (B.map (algebraMap K L))) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Module.Finite K E),
      (A.map (algebraMap K E)).Restricts (B.map (algebraMap K E)) := by
  classical
  obtain ⟨M, hM⟩ := h
  change (s : S) → B.leg s → A.leg s → L at M
  let R := MvPolynomial (Σ s, B.leg s × A.leg s) K
  let X (s : S) (x : B.leg s) (y : A.leg s) : R := MvPolynomial.X ⟨s, x, y⟩
  let f : R →ₐ[K] L := MvPolynomial.aeval (fun t => M t.1 t.2.1 t.2.2)
  obtain ⟨m, hm, hker⟩ := Ideal.exists_le_maximal (RingHom.ker f.toRingHom)
    (RingHom.ker_ne_top f.toRingHom)
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let g := Ideal.Quotient.mkₐ K m
  refine ⟨R ⧸ m, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing K _,
    fun s x y => g (X s x y), fun x => ?_⟩
  let t : R := ∑ i : B.term, ∏ s, algebraMap K R (B.factor i s (x s))
  let d : R := ∑ i : A.term, ∏ s, ∑ y : A.leg s, X s (x s) y * algebraMap K R (A.factor i s y)
  have hf : f t = f d := by
    simp only [t, d, map_sum, map_prod, map_mul, AlgHom.commutes]
    simp only [f, X, R, MvPolynomial.aeval_X]
    exact hM x
  have hg : g t = g d := Ideal.Quotient.eq.mpr (hker (by
    change f (t - d) = 0
    rw [map_sub, hf, sub_self]))
  simp only [t, d, map_sum, map_prod, map_mul, AlgHom.commutes] at hg
  exact hg

end Unification.OmegaNetworks.Compression.Spectral.Raw
end

/-!
# Extension of spectral points under extension of scalars

One restriction specializes to a single finite extension. All powers
then descend with the same overhead, so every spectral point respects
the new comparison. Compact spectral extension yields agreement on
every tensor over the base field simultaneously.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S]

theorem powers_le {A B : Tensor K S} (h : A ≤ B) (r : ℕ) : A ^ r ≤ B ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ']
    exact (mul_le_mul_left A B _ h).trans (by
      rw [mul_comm]
      exact mul_le_mul_left _ _ B ih)

variable [Nonempty S] {L : Type} [Field L] [Algebra K L]

private theorem finite_descent [Module.Finite K L] (A B : Tensor K S)
    (h : map (algebraMap K L) A ≤ map (algebraMap K L) B) :
    A ≤ ((Module.finrank K L ^ Fintype.card S : ℕ) : Tensor K S) * B := by
  classical
  revert h
  refine Quotient.inductionOn₂ A B fun a b hab => ?_
  have hd : ofRaw a ≤ ofRaw (Raw.diag K S (S → Fin (Module.finrank K L)) * b) :=
    Raw.descend hab
  rw [ofRaw_mul, diag_eq_natCast, Fintype.card_fun, Fintype.card_fin] at hd
  exact hd

theorem descent_powers (A B : Tensor K S)
    (h : map (algebraMap K L) A ≤ map (algebraMap K L) B) :
    ∃ C : ℕ, ∀ r : ℕ, A ^ r ≤ (C : Tensor K S) * B ^ r := by
  revert h
  refine Quotient.inductionOn₂ A B fun a b hab => ?_
  obtain ⟨E, _, _, _, hE⟩ := Raw.specialize (L := L) (A := b) (B := a) hab
  have he : map (algebraMap K E) (ofRaw a) ≤ map (algebraMap K E) (ofRaw b) := hE
  refine ⟨Module.finrank K E ^ Fintype.card S, fun r => finite_descent (L := E) (ofRaw a ^ r) (ofRaw b ^ r) ?_⟩
  rw [map_pow, map_pow]
  exact powers_le he r

theorem extend_field (L : Type) [Field L] [Algebra K L]
    (f : Tensor K S →+* ℝ≥0) (hf : Monotone f) :
    ∃ g : Tensor L S →+* ℝ≥0, Monotone g ∧ ∀ A, g (map (algebraMap K L) A) = f A := by
  apply Spectrum.extension add_le_add_right mul_le_mul_left zero_le one_le exists_bound
  intro A B h
  obtain ⟨C, hc⟩ := descent_powers A B h
  apply Spectrum.le_of_powers_le (C := C)
  intro r
  rw [← map_pow, ← map_pow, ← map_natCast f, ← map_mul f]
  exact hf (hc r)

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor
open scoped NNReal

variable {K L S : Type} [Field K] [Field L] [Fintype S] [DecidableEq S]

theorem map_wire (φ : K →+* L) (x y : S) (n : ℕ) :
    map φ (wire K x y n) = wire L x y n := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s j => ?_
  change Fin n at i j
  change φ (if j = Raw.port {x, y} s i then 1 else 0) = if j = Raw.port {x, y} s i then 1 else 0
  split <;> simp

end Unification.OmegaNetworks.Compression.Spectral.Tensor

end
