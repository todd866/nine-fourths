import Mathlib

/-!
# S³ Closure No-Go, Part 4: Step (b), the Algebraic Half

Text `turbulence-ninefourths/docs/S3_NOGO_PROOF.md`, §3. A connected group acting by Lie
automorphisms on the semisimple part `s` of a compact-type Lie algebra differentiates to a Lie map
`so(4) → Der(s)`. This file proves the algebraic half: for a finite-dimensional real Lie algebra
with a positive-definite ad-invariant symmetric form and trivial centre (compact type, semisimple
part), the Killing form is nondegenerate (`isKilling_of_posDef_invariant`), hence every derivation
is inner (Mathlib's `LieDerivation.IsKilling.exists_eq_ad`), and every Lie homomorphism into the
derivations factors through `ad` (`lift_through_ad`, `compactType_lift_through_ad`).

The analytic half (a continuous homomorphism of Lie groups is smooth, and its derivative is a Lie
map into `Der(s)`) is standard and stays in the text.
-/

namespace Unification.S3Closure

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
/-- In an orthogonal basis, the coefficient of `y` on `v i` is `B (v i) y / B (v i) (v i)`. -/
theorem repr_mul_self_of_isOrthoᵢ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ L) (v : Module.Basis ι ℝ L) (hv : LinearMap.IsOrthoᵢ B v) (y : L)
    (i : ι) : v.repr y i * B (v i) (v i) = B (v i) y := by
  conv_rhs => rw [← v.sum_repr y]
  rw [map_sum, Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    have := LinearMap.isOrthoᵢ_def.1 hv i j (Ne.symm hji)
    simp [this]
  · simp

/-- **Compact type ⇒ Killing.** A positive-definite, symmetric, ad-invariant bilinear form and a
trivial centre make the Killing form nondegenerate: `tr (ad x)² = -Σᵢ B(ad x vᵢ, ad x vᵢ)/B(vᵢ,vᵢ)`
in a `B`-orthogonal basis, which vanishes only if `ad x = 0`. -/
theorem isKilling_of_posDef_invariant (B : LinearMap.BilinForm ℝ L) (hsymm : B.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hcentre : LieAlgebra.center ℝ L = ⊥) : LieAlgebra.IsKilling ℝ L := by
  classical
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 hsymm)
  have hd : ∀ i, 0 < B (v i) (v i) := fun i => hpos _ (v.ne_zero i)
  have hskew : ∀ x u w : L, B ⁅x, u⁆ w = -B u ⁅x, w⁆ := by
    intro x u w
    have := hinv u x w
    rw [← lie_skew, map_neg, LinearMap.neg_apply] at this
    linarith
  refine ⟨(LieSubmodule.eq_bot_iff _).2 fun x hx => ?_⟩
  have hxx : killingForm ℝ L x x = 0 := (LieIdeal.mem_killingCompl ℝ L ⊤).1 hx x trivial
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ v, Matrix.trace] at hxx
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply] at hxx
  have hterm : ∀ i, v.repr (LieAlgebra.ad ℝ L x (LieAlgebra.ad ℝ L x (v i))) i =
      -B ⁅x, v i⁆ ⁅x, v i⁆ / B (v i) (v i) := by
    intro i
    rw [eq_div_iff (hd i).ne', repr_mul_self_of_isOrthoᵢ B v hv, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, hskew x (v i) ⁅x, v i⁆, neg_neg]
  simp only [hterm] at hxx
  have hnonpos : ∀ i ∈ Finset.univ, -B ⁅x, v i⁆ ⁅x, v i⁆ / B (v i) (v i) ≤ 0 := by
    intro i _
    by_cases h0 : ⁅x, v i⁆ = 0
    · simp [h0]
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hpos _ h0]) (hd i).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hxx
  have hadv : ∀ i, ⁅x, v i⁆ = 0 := by
    intro i
    by_contra h0
    have := hzero i (Finset.mem_univ i)
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith [hpos _ h0]
    · exact (hd i).ne' h
  have had : ∀ y : L, ⁅x, y⁆ = 0 := by
    intro y
    have : LieAlgebra.ad ℝ L x = 0 := v.ext fun i => by simp [LieAlgebra.ad_apply, hadv i]
    simpa using LinearMap.congr_fun this y
  have hc : x ∈ LieAlgebra.center ℝ L := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro y
    rw [← lie_skew, had, neg_zero]
  rw [hcentre] at hc
  exact hc

/-- **Every Lie homomorphism into the derivations factors through `ad`** (Killing Lie algebras).
This is how the infinitesimal `SO(4)` action becomes a Lie map `so(4) → s` (text §3). -/
theorem lift_through_ad [LieAlgebra.IsKilling ℝ L] {K : Type*} [LieRing K] [LieAlgebra ℝ K]
    (ρ : K →ₗ⁅ℝ⁆ LieDerivation ℝ L L) :
    ∃ φ : K →ₗ⁅ℝ⁆ L, ∀ k, LieDerivation.ad ℝ L (φ k) = ρ k := by
  have hinj : Function.Injective (LieDerivation.ad ℝ L) :=
    LieDerivation.injective_ad_of_center_eq_bot (LieAlgebra.center_eq_bot ℝ L)
  have hsurj : Function.Surjective (LieDerivation.ad ℝ L) :=
    fun D => LieDerivation.IsKilling.exists_eq_ad D
  let e := LieEquiv.ofBijective (LieDerivation.ad ℝ L) ⟨hinj, hsurj⟩
  exact ⟨(e.symm : LieDerivation ℝ L L →ₗ⁅ℝ⁆ L).comp ρ, fun k => e.apply_symm_apply (ρ k)⟩

/-- **Step (b), algebraic half.** For a finite-dimensional real Lie algebra with a positive-definite
symmetric ad-invariant form and trivial centre, every Lie homomorphism `K → Der(L)` is `ad ∘ φ` for
a Lie homomorphism `φ : K → L`. -/
theorem compactType_lift_through_ad (B : LinearMap.BilinForm ℝ L) (hsymm : B.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hcentre : LieAlgebra.center ℝ L = ⊥) {K : Type*} [LieRing K] [LieAlgebra ℝ K]
    (ρ : K →ₗ⁅ℝ⁆ LieDerivation ℝ L L) :
    ∃ φ : K →ₗ⁅ℝ⁆ L, ∀ k, LieDerivation.ad ℝ L (φ k) = ρ k := by
  have := isKilling_of_posDef_invariant B hsymm hpos hinv hcentre
  exact lift_through_ad ρ

end Unification.S3Closure

/-! ### Audit -/
#print axioms Unification.S3Closure.repr_mul_self_of_isOrthoᵢ
#print axioms Unification.S3Closure.isKilling_of_posDef_invariant
#print axioms Unification.S3Closure.lift_through_ad
#print axioms Unification.S3Closure.compactType_lift_through_ad
