import Unification.OmegaMoves
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real-to-Complex Transfer, Double-Commutator Torus Kernel, and One-Step Integrators

Machine-checked extensions supporting the algebraic-complexity theorem for the
Euler–Zeitlin vector field `Q_N(W) = [Δ⁻¹ W, W]`:

1. **Real `su(N)` to `sl_N(ℂ)` transfer (`complexify_productForm`, `real_quadraticCount_ge_complex`):**
   Any `ProductForm ℝ` for a real matrix commutator law lifts with identical multiplication
   count to a `ProductForm ℂ` for its `ℂ`-complexification, so real straight-line lower bounds
   follow from complex tensor restrictions.
2. **Double-commutator torus Laplacian kernel and assembled polar restriction
   (`doubleCommTorus_exists_inverseModScalars`, `doubleComm_torus_hardness`,
   `doubleComm_torus_polar_restriction`):**
   Fourier diagonalization of `doubleCommTorusLaplacian N ζ` on `Square N ℂ` proves
   `LinearMap.ker (doubleCommTorusLaplacian N ζ) ≤ ℂ ∙ 1` for every `N ≥ 1` and every complex
   primitive `N`-th root of unity `ζ`, unconditionally yielding `InverseModScalars`.
   Combining this with the odd, `N ≡ 2 (mod 4)` standard-basis, and `4 ∣ N` Weyl-basis
   half-side lifts gives unconditional `Whole.Hardness` and polar restriction at side `N / 2`
   for every `N ≥ 1` (forcing multiplicative cost exponent `ω`).
3. **One-step integrators and formal-`h` polarization (`midpoint_quadratic_jet`,
   `h_degeneration_separated_le`):**
   Exact matrix identity for Modin–Viviani's isospectral midpoint step and polar-form scaling
   over `K(h)` transferring multiplicative complexity of a one-step method to `2 * L`.
-/

namespace Unification.ZeitlinIntegrators

open Matrix Whole
open scoped BigOperators

section RealComplexTransfer

variable {N : ℕ}

private def rePart (W : Square N ℂ) : Square N ℝ := W.map Complex.re
private def imPart (W : Square N ℂ) : Square N ℝ := W.map Complex.im
private def toComplexMat (A : Square N ℝ) : Square N ℂ := A.map Complex.ofReal

private theorem decomp_complex (W : Square N ℂ) :
    W = toComplexMat (rePart W) + Complex.I • toComplexMat (imPart W) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, toComplexMat, rePart, imPart,
    Matrix.map_apply]
  exact (Complex.re_add_im (W i j)).symm.trans (by ring)

private theorem toComplexMat_add (A B : Square N ℝ) :
    toComplexMat (A + B) = toComplexMat A + toComplexMat B := by
  ext i j; simp [toComplexMat]

private theorem toComplexMat_sub (A B : Square N ℝ) :
    toComplexMat (A - B) = toComplexMat A - toComplexMat B := by
  ext i j; simp [toComplexMat]

private theorem toComplexMat_mul (A B : Square N ℝ) :
    toComplexMat (A * B) = toComplexMat A * toComplexMat B := by
  ext i j
  simp [toComplexMat, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Complexification of an `ℝ`-linear matrix map `Square N ℝ →ₗ[ℝ] Square N ℝ`. -/
noncomputable def complexifyMap (L : Square N ℝ →ₗ[ℝ] Square N ℝ) :
    Square N ℂ →ₗ[ℂ] Square N ℂ where
  toFun W := toComplexMat (L (rePart W)) + Complex.I • toComplexMat (L (imPart W))
  map_add' W V := by
    have hre : rePart (W + V) = rePart W + rePart V := by ext i j; simp [rePart]
    have him : imPart (W + V) = imPart W + imPart V := by ext i j; simp [imPart]
    rw [hre, him, map_add, map_add, toComplexMat_add, toComplexMat_add, smul_add]
    abel
  map_smul' c W := by
    have hre : rePart (c • W) = c.re • rePart W - c.im • imPart W := by
      ext i j; simp [rePart, imPart, Complex.mul_re]
    have him : imPart (c • W) = c.im • rePart W + c.re • imPart W := by
      ext i j; simp [rePart, imPart, Complex.mul_im]; ring
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, toComplexMat,
      Matrix.map_apply, RingHom.id_apply]
    apply Complex.ext
    · simp
    · simp; ring

private theorem complexifyMap_real (L : Square N ℝ →ₗ[ℝ] Square N ℝ) (A : Square N ℝ) :
    complexifyMap L (toComplexMat A) = toComplexMat (L A) := by
  have hre : rePart (toComplexMat A) = A := by ext i j; simp [rePart, toComplexMat]
  have him : imPart (toComplexMat A) = 0 := by ext i j; simp [imPart, toComplexMat]
  dsimp [complexifyMap]
  rw [hre, him, map_zero]
  ext i j
  simp [toComplexMat]

/-- Complexification of an `ℝ`-linear scalar functional `Square N ℝ →ₗ[ℝ] ℝ`. -/
noncomputable def complexifyScalar (f : Square N ℝ →ₗ[ℝ] ℝ) :
    Square N ℂ →ₗ[ℂ] ℂ where
  toFun W := (f (rePart W) : ℂ) + Complex.I * (f (imPart W) : ℂ)
  map_add' W V := by
    have hre : rePart (W + V) = rePart W + rePart V := by ext i j; simp [rePart]
    have him : imPart (W + V) = imPart W + imPart V := by ext i j; simp [imPart]
    rw [hre, him, map_add, map_add]
    push_cast
    ring
  map_smul' c W := by
    have hre : rePart (c • W) = c.re • rePart W - c.im • imPart W := by
      ext i j; simp [rePart, imPart, Complex.mul_re]
    have him : imPart (c • W) = c.im • rePart W + c.re • imPart W := by
      ext i j; simp [rePart, imPart, Complex.mul_im]; ring
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, RingHom.id_apply]
    push_cast
    apply Complex.ext
    · simp
    · simp; ring

private theorem complexifyScalar_real (f : Square N ℝ →ₗ[ℝ] ℝ) (A : Square N ℝ) :
    complexifyScalar f (toComplexMat A) = (f A : ℂ) := by
  have hre : rePart (toComplexMat A) = A := by ext i j; simp [rePart, toComplexMat]
  have him : imPart (toComplexMat A) = 0 := by ext i j; simp [imPart, toComplexMat]
  dsimp [complexifyScalar]
  rw [hre, him, map_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- If two `ℂ`-bilinear maps have equal diagonals on every real matrix `toComplexMat A`,
they have equal diagonals on every complex matrix `W`. -/
private theorem complex_diag_eq_of_real
    (B₁ B₂ : Square N ℂ →ₗ[ℂ] Square N ℂ →ₗ[ℂ] Square N ℂ)
    (hreal : ∀ A : Square N ℝ, B₁ (toComplexMat A) (toComplexMat A) = B₂ (toComplexMat A) (toComplexMat A))
    (W : Square N ℂ) :
    B₁ W W = B₂ W W := by
  let X := rePart W
  let Y := imPart W
  have hpol (B : Square N ℂ →ₗ[ℂ] Square N ℂ →ₗ[ℂ] Square N ℂ) (U V : Square N ℂ) :
      B U V + B V U = B (U + V) (U + V) - B U U - B V V := by
    simp only [map_add, LinearMap.add_apply]
    abel
  have hsum : B₁ (toComplexMat X) (toComplexMat Y) + B₁ (toComplexMat Y) (toComplexMat X) =
      B₂ (toComplexMat X) (toComplexMat Y) + B₂ (toComplexMat Y) (toComplexMat X) := by
    rw [hpol B₁, hpol B₂, ← toComplexMat_add, hreal (X + Y), hreal X, hreal Y]
  have hexp (B : Square N ℂ →ₗ[ℂ] Square N ℂ →ₗ[ℂ] Square N ℂ) :
      B (toComplexMat X + Complex.I • toComplexMat Y) (toComplexMat X + Complex.I • toComplexMat Y) =
        B (toComplexMat X) (toComplexMat X) +
          Complex.I • (B (toComplexMat X) (toComplexMat Y) + B (toComplexMat Y) (toComplexMat X)) -
          B (toComplexMat Y) (toComplexMat Y) := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
      smul_smul, Complex.I_mul_I]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [decomp_complex W, hexp B₁, hexp B₂, hreal X, hreal Y, hsum]

/-- Complexification of `ProductForm ℝ` for Euler–Zeitlin vector fields preserves cardinality. -/
theorem complexify_productForm
    (Δ inv : Square N ℝ →ₗ[ℝ] Square N ℝ) {ι : Type*} [Fintype ι]
    (h : Whole.ProductForm ℝ (Whole.zeitlinField ℝ Δ inv) ι) :
    Whole.ProductForm ℂ (Whole.zeitlinField ℂ (complexifyMap Δ) (complexifyMap inv)) ι := by
  obtain ⟨p, q, w, hform⟩ := h
  refine ⟨fun i => complexifyScalar (p i), fun i => complexifyScalar (q i),
    fun i => toComplexMat (w i), fun W => ?_⟩
  let B₁ : Square N ℂ →ₗ[ℂ] Square N ℂ →ₗ[ℂ] Square N ℂ :=
    { toFun := fun X =>
        { toFun := fun Y => complexifyMap inv X * Y - Y * complexifyMap inv X
          map_add' := fun Y₁ Y₂ => by simp [Matrix.mul_add, Matrix.add_mul]; abel
          map_smul' := fun c Y => by
            ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
              smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun X₁ X₂ => by
        ext Y i j; simp [map_add, Matrix.add_mul, Matrix.mul_add]; ring
      map_smul' := fun c X => by
        ext Y i j
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }
  let B₂ : Square N ℂ →ₗ[ℂ] Square N ℂ →ₗ[ℂ] Square N ℂ :=
    { toFun := fun X =>
        { toFun := fun Y => ∑ i, (complexifyScalar (p i) X * complexifyScalar (q i) Y) •
            toComplexMat (w i)
          map_add' := fun Y₁ Y₂ => by
            simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c Y => by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul]
            congr 1
            ring }
      map_add' := fun X₁ X₂ => by
        ext Y i j
        simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, add_mul, add_smul,
          Finset.sum_add_distrib, LinearMap.add_apply, Matrix.add_apply]
      map_smul' := fun c X => by
        ext Y a b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Matrix.smul_apply,
          Matrix.sum_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring }
  change B₁ W W = B₂ W W
  refine complex_diag_eq_of_real B₁ B₂ (fun A => ?_) W
  have hre_form := hform A
  change inv A * A - A * inv A = ∑ i, (p i A * q i A) • w i at hre_form
  have hlhs : B₁ (toComplexMat A) (toComplexMat A) = toComplexMat (inv A * A - A * inv A) := by
    change complexifyMap inv (toComplexMat A) * toComplexMat A -
        toComplexMat A * complexifyMap inv (toComplexMat A) = _
    rw [complexifyMap_real, toComplexMat_sub, toComplexMat_mul, toComplexMat_mul]
  have hrhs : B₂ (toComplexMat A) (toComplexMat A) = toComplexMat (∑ i, (p i A * q i A) • w i) := by
    dsimp only [B₂, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [complexifyScalar_real]
    ext a b
    simp [toComplexMat, Matrix.sum_apply, Matrix.smul_apply]
  rw [hlhs, hrhs, hre_form]

/-- Real `quadraticCount` of `zeitlinField` is at least its complexified `quadraticCount`. -/
theorem real_quadraticCount_ge_complex
    (Δ inv : Square N ℝ →ₗ[ℝ] Square N ℝ)
    (hne : ∃ (ι : Type) (_ : Fintype ι), Whole.ProductForm ℝ (Whole.zeitlinField ℝ Δ inv) ι) :
    Whole.quadraticCount ℂ (Whole.zeitlinField ℂ (complexifyMap Δ) (complexifyMap inv)) ≤
      Whole.quadraticCount ℝ (Whole.zeitlinField ℝ Δ inv) := by
  apply le_csInf
  · rcases hne with ⟨ι, inst, h⟩
    exact ⟨Fintype.card ι, ι, inst, rfl, h⟩
  · rintro d ⟨ι, inst, rfl, h⟩
    exact Nat.sInf_le ⟨ι, inst, rfl, complexify_productForm Δ inv h⟩

end RealComplexTransfer

section DoubleCommTorus

variable {N : ℕ} [NeZero N]

/-- Diagonal multiplier of the double-commutator torus Laplacian
`(4 - ζ^(j-i) - ζ^(i-j))`. -/
noncomputable def doubleCommDiag (N : ℕ) [NeZero N] (ζ : ℂ) : Square N ℂ :=
  Matrix.of fun i j => 4 - ζ ^ (j - i).val - ζ ^ (i - j).val

/-- Double-commutator torus Laplacian `[U, [U*, W]] + [V, [V*, W]]` as an instance of
`Whole.localLaplacian`. -/
noncomputable def doubleCommTorusLaplacian (N : ℕ) [NeZero N] (ζ : ℂ) :
    Square N ℂ →ₗ[ℂ] Square N ℂ :=
  Whole.localLaplacian (doubleCommDiag N ζ) (Matrix.of fun _ _ => -1) (Matrix.of fun _ _ => -1)

/-- Spectral symbol of `doubleCommTorusLaplacian` at centered Fourier mode `(k, d)`. -/
noncomputable def doubleCommSymbol (N : ℕ) (ζ : ℂ) (k d : Fin N) : ℂ :=
  let ξ := ζ ^ k.val / ζ ^ (N / 2)
  let η := ζ ^ d.val
  (2 - ξ - ξ⁻¹) + (2 - η - η⁻¹)

private def differenceCoordinates : Square N ℂ ≃ₗ[ℂ] Square N ℂ where
  toFun W := Matrix.of fun i d => W i (i - d)
  invFun W := Matrix.of fun i j => W i (i - j)
  left_inv W := by ext i j; simp
  right_inv W := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def synthesis (ζ : ℂ) : Square N ℂ :=
  Matrix.of fun i k => (ζ ^ i.val) ^ k.val / (ζ ^ i.val) ^ (N / 2)

private noncomputable def analysis (ζ : ℂ) : Square N ℂ :=
  Matrix.of fun k i => ((synthesis ζ : Square N ℂ) i k)⁻¹ / N

private theorem synthesis_analysis_entry {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (i l k : Fin N) :
    synthesis ζ i k * analysis ζ k l =
      ((ζ ^ i.val / ζ ^ l.val) ^ (N / 2))⁻¹ / N * (ζ ^ i.val / ζ ^ l.val) ^ k.val := by
  have hζ := hz.ne_zero (NeZero.ne N)
  simp only [synthesis, analysis, Matrix.of_apply, div_pow]
  field_simp [pow_ne_zero _ hζ]

private theorem synthesis_mul_analysis {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    (synthesis ζ : Square N ℂ) * analysis ζ = 1 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hζ := hz.ne_zero (NeZero.ne N)
  ext i l
  rw [Matrix.mul_apply]
  simp only [synthesis_analysis_entry hz, ← Finset.mul_sum]
  by_cases h : i = l
  · subst l
    simp [pow_ne_zero _ hζ, hN]
  · let x := ζ ^ i.val / ζ ^ l.val
    have hx : x ≠ 1 := fun heq =>
      h (Fin.ext (hz.pow_inj i.isLt l.isLt ((div_eq_one_iff_eq (pow_ne_zero _ hζ)).mp heq)))
    have hxN : x ^ N = 1 := by
      dsimp [x]
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i.val N, Nat.mul_comm l.val N,
        pow_mul, pow_mul, hz.pow_eq_one]
      simp
    have hsum : ∑ k : Fin N, x ^ k.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (mul_eq_zero.mp (by rw [geom_sum_mul, hxN, sub_self])).resolve_right (sub_ne_zero.mpr hx)
    change (x ^ (N / 2))⁻¹ / N * (∑ k : Fin N, x ^ k.val) = _
    rw [hsum, mul_zero]
    simp [h]

/-- Centered finite Fourier transform along difference diagonals on `Square N ℂ`. -/
noncomputable def centeredFourier {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    Square N ℂ ≃ₗ[ℂ] Square N ℂ where
  toFun W := analysis ζ * differenceCoordinates W
  invFun A := (differenceCoordinates : Square N ℂ ≃ₗ[ℂ] Square N ℂ).symm (synthesis ζ * A)
  left_inv W := by
    dsimp only
    rw [← Matrix.mul_assoc, synthesis_mul_analysis hz, one_mul, LinearEquiv.symm_apply_apply]
  right_inv A := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp (synthesis_mul_analysis hz), one_mul]
  map_add' W V := by rw [map_add, Matrix.mul_add]
  map_smul' c W := by simp

private theorem unit_pow_add_one {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (l : Fin N) :
    ζ ^ (l + 1 : Fin N).val = ζ * ζ ^ l.val := by
  have hk : l.val < N := l.isLt
  by_cases hlt : l.val + 1 < N
  · have hval : (l + 1 : Fin N).val = l.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
    rw [hval, pow_succ']
  · have heq : l.val + 1 = N := by omega
    have hval : (l + 1 : Fin N).val = 0 := by
      simp [Fin.val_add, heq]
    rw [hval, pow_zero, ← pow_succ', heq, hz.pow_eq_one]

private theorem analysis_shift_add {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (k l : Fin N) :
    ((ζ ^ (l + 1 : Fin N).val) ^ k.val / (ζ ^ (l + 1 : Fin N).val) ^ (N / 2))⁻¹ =
      (ζ ^ k.val / ζ ^ (N / 2))⁻¹ *
        ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ := by
  have hζ := hz.ne_zero (NeZero.ne N)
  rw [unit_pow_add_one hz l, mul_pow, mul_pow]
  field_simp [pow_ne_zero _ hζ]

private theorem analysis_shift_sub {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (k l : Fin N) :
    ((ζ ^ (l - 1 : Fin N).val) ^ k.val / (ζ ^ (l - 1 : Fin N).val) ^ (N / 2))⁻¹ =
      (ζ ^ k.val / ζ ^ (N / 2)) *
        ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ := by
  have hζ := hz.ne_zero (NeZero.ne N)
  have h := analysis_shift_add hz k (l - 1)
  rw [sub_add_cancel] at h
  field_simp [pow_ne_zero _ hζ] at h ⊢
  linear_combination -h

private theorem fourier_shift_plus {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (W : Square N ℂ)
    (k d : Fin N) :
    (centeredFourier hz (Matrix.of fun i j => W (i + 1) (j + 1)) k d) =
      (ζ ^ k.val / ζ ^ (N / 2)) * centeredFourier hz W k d := by
  change (∑ l : Fin N, ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ / N *
      W (l + 1) ((l - d) + 1)) =
    (ζ ^ k.val / ζ ^ (N / 2)) *
      (∑ m : Fin N, ((ζ ^ m.val) ^ k.val / (ζ ^ m.val) ^ (N / 2))⁻¹ / N * W m (m - d))
  have hid (l : Fin N) : (l + 1) - d = l - d + 1 := by abel
  calc (∑ l : Fin N, ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ / N *
        W (l + 1) ((l - d) + 1))
      = ∑ l : Fin N, ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ / N *
          W (l + 1) ((l + 1) - d) := by
        refine Finset.sum_congr rfl fun l _ => by rw [hid l]
    _ = ∑ m : Fin N, ((ζ ^ (m - 1 : Fin N).val) ^ k.val /
          (ζ ^ (m - 1 : Fin N).val) ^ (N / 2))⁻¹ / N * W m (m - d) := by
        exact Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ (fun l => by simp)
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [analysis_shift_sub hz k m]
        ring

private theorem fourier_shift_minus {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (W : Square N ℂ)
    (k d : Fin N) :
    (centeredFourier hz (Matrix.of fun i j => W (i - 1) (j - 1)) k d) =
      (ζ ^ k.val / ζ ^ (N / 2))⁻¹ * centeredFourier hz W k d := by
  change (∑ l : Fin N, ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ / N *
      W (l - 1) ((l - d) - 1)) =
    (ζ ^ k.val / ζ ^ (N / 2))⁻¹ *
      (∑ m : Fin N, ((ζ ^ m.val) ^ k.val / (ζ ^ m.val) ^ (N / 2))⁻¹ / N * W m (m - d))
  have hid (l : Fin N) : (l - 1) - d = l - d - 1 := by abel
  calc (∑ l : Fin N, ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ / N *
        W (l - 1) ((l - d) - 1))
      = ∑ l : Fin N, ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ / N *
          W (l - 1) ((l - 1) - d) := by
        refine Finset.sum_congr rfl fun l _ => by rw [hid l]
    _ = ∑ m : Fin N, ((ζ ^ (m + 1 : Fin N).val) ^ k.val /
          (ζ ^ (m + 1 : Fin N).val) ^ (N / 2))⁻¹ / N * W m (m - d) := by
        exact Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) _ _ (fun l => by simp)
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [analysis_shift_add hz k m]
        ring

/-- In centered Fourier coordinates, `doubleCommTorusLaplacian N ζ` acts diagonally by
`doubleCommSymbol N ζ k d`. -/
theorem doubleCommTorus_fourier {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (W : Square N ℂ)
    (k d : Fin N) :
    centeredFourier hz (doubleCommTorusLaplacian N ζ W) k d =
      doubleCommSymbol N ζ k d * centeredFourier hz W k d := by
  have hinv_d : ζ ^ ((-d : Fin N).val) = (ζ ^ d.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_add]
    by_cases hd0 : d.val = 0
    · have hdeq : d = 0 := Fin.ext hd0
      subst d; simp
    · have hdne : d ≠ 0 := fun h => hd0 (congrArg Fin.val h)
      have hdneg : (-d : Fin N).val = N - d.val := by
        rw [Fin.val_neg]
        exact ite_eq_right_iff.mpr fun h => absurd h hdne
      have hsum : d.val + (-d : Fin N).val = N := by rw [hdneg]; exact Nat.add_sub_cancel' d.isLt.le
      rw [hsum, hz.pow_eq_one]
  have hdiag :
      centeredFourier hz (Matrix.of fun i j => doubleCommDiag N ζ i j * W i j) k d =
        (4 - (ζ ^ d.val)⁻¹ - ζ ^ d.val) * centeredFourier hz W k d := by
    change (∑ l : Fin N, ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ / N *
        (doubleCommDiag N ζ l (l - d) * W l (l - d))) =
      (4 - (ζ ^ d.val)⁻¹ - ζ ^ d.val) *
        (∑ l : Fin N, ((ζ ^ l.val) ^ k.val / (ζ ^ l.val) ^ (N / 2))⁻¹ / N * W l (l - d))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (l - d) - l = -d := by abel
    have h2 : l - (l - d) = d := by abel
    simp only [doubleCommDiag, Matrix.of_apply, h1, h2, hinv_d]
    ring
  have hsplit : doubleCommTorusLaplacian N ζ W =
      (Matrix.of fun i j => doubleCommDiag N ζ i j * W i j) -
        (Matrix.of fun i j => W (i + 1) (j + 1)) -
        (Matrix.of fun i j => W (i - 1) (j - 1)) := by
    ext i j
    simp [doubleCommTorusLaplacian, Whole.localLaplacian]
    ring
  rw [hsplit, map_sub, map_sub, Matrix.sub_apply, Matrix.sub_apply, hdiag,
    fourier_shift_plus hz, fourier_shift_minus hz]
  simp only [doubleCommSymbol]
  ring

private theorem prim_norm_one {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) : ‖ζ‖ = 1 := by
  have hp : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hz.pow_eq_one, norm_one]
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_contra hne
  rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
  · have hlt_pow : ‖ζ‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
    rw [one_pow, hp] at hlt_pow
    exact lt_irrefl 1 hlt_pow
  · exact hne heq
  · have hgt_pow : 1 ^ N < ‖ζ‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
    rw [one_pow, hp] at hgt_pow
    exact lt_irrefl 1 hgt_pow

private theorem unit_inv_eq_star {z : ℂ} (hnorm : ‖z‖ = 1) : z⁻¹ = star z := by
  have hsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [Complex.inv_def, hsq]
  norm_num

private theorem unit_circle_sym_re_nonneg {z : ℂ} (hnorm : ‖z‖ = 1) :
    0 ≤ (2 - z - z⁻¹).re := by
  rw [unit_inv_eq_star hnorm]
  simp only [Complex.sub_re, Complex.re_ofNat]
  have hconj : ((star z : ℂ).re) = z.re := Complex.conj_re z
  rw [hconj]
  change 0 ≤ 2 - z.re - z.re
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  nlinarith [sq_nonneg (1 - z.re), sq_nonneg z.im]

private theorem unit_circle_eq_one_of_sym_re_zero {z : ℂ} (hnorm : ‖z‖ = 1)
    (hz : (2 - z - z⁻¹).re = 0) : z = 1 := by
  rw [unit_inv_eq_star hnorm] at hz
  simp only [Complex.sub_re, Complex.re_ofNat] at hz
  have hconj : ((star z : ℂ).re) = z.re := Complex.conj_re z
  rw [hconj] at hz
  have hreeq : z.re = 1 := by linarith
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have himzero : z.im = 0 := by nlinarith
  exact Complex.ext hreeq himzero

/-- At a primitive root the double-commutator symbol vanishes exactly at row frequency
`N / 2` on the main diagonal. -/
theorem doubleCommSymbol_eq_zero {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (k d : Fin N) :
    doubleCommSymbol N ζ k d = 0 ↔ k.val = N / 2 ∧ d = 0 := by
  have hnorm : ‖ζ‖ = 1 := prim_norm_one hz
  have hξ_norm : ‖ζ ^ k.val / ζ ^ (N / 2)‖ = 1 := by simp [hnorm]
  have hη_norm : ‖ζ ^ d.val‖ = 1 := by simp [hnorm]
  constructor
  · intro h
    have hre : (doubleCommSymbol N ζ k d).re = 0 := by rw [h, Complex.zero_re]
    simp only [doubleCommSymbol, Complex.add_re] at hre
    have h1 := unit_circle_sym_re_nonneg hξ_norm
    have h2 := unit_circle_sym_re_nonneg hη_norm
    have hz1 := unit_circle_eq_one_of_sym_re_zero hξ_norm (by linarith)
    have hz2 := unit_circle_eq_one_of_sym_re_zero hη_norm (by linarith)
    have hk_eq : k.val = N / 2 :=
      hz.pow_inj k.isLt (Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide))
        ((div_eq_one_iff_eq (pow_ne_zero _ (hz.ne_zero (NeZero.ne N)))).mp hz1)
    have hd_eq : d = 0 :=
      Fin.ext (Nat.eq_zero_of_dvd_of_lt ((hz.pow_eq_one_iff_dvd d.val).mp hz2) d.isLt)
    exact ⟨hk_eq, hd_eq⟩
  · rintro ⟨hk, rfl⟩
    simp [doubleCommSymbol, hk, pow_ne_zero _ (hz.ne_zero (NeZero.ne N))]
    norm_num

/-- Kernel of the double-commutator torus Laplacian consists strictly of scalar matrices. -/
theorem doubleCommTorus_ker_le_scalars {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    LinearMap.ker (doubleCommTorusLaplacian N ζ) ≤ ℂ ∙ (1 : Square N ℂ) := by
  intro W hW
  let A := centeredFourier hz W
  let k₀ : Fin N := ⟨N / 2, Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) (by decide)⟩
  have hζ := hz.ne_zero (NeZero.ne N)
  have support (k d : Fin N) (h : k ≠ k₀ ∨ d ≠ 0) : A k d = 0 := by
    have hsym : doubleCommSymbol N ζ k d ≠ 0 := by
      rw [ne_eq, doubleCommSymbol_eq_zero hz]
      exact fun ⟨hk, hd⟩ => h.elim (fun hn => hn (Fin.ext hk)) (fun hn => hn hd)
    have hh := doubleCommTorus_fourier hz W k d
    rw [LinearMap.mem_ker.mp hW, map_zero, Matrix.zero_apply] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hsym
  apply Submodule.mem_span_singleton.mpr
  refine ⟨A k₀ 0, ?_⟩
  have reconstruct := (centeredFourier hz).symm_apply_apply W
  change (differenceCoordinates : Square N ℂ ≃ₗ[ℂ] Square N ℂ).symm
    (synthesis ζ * A) = W at reconstruct
  rw [← reconstruct]
  ext i j
  change A k₀ 0 * (1 : Square N ℂ) i j =
    ∑ k : Fin N, ((ζ ^ i.val) ^ k.val / (ζ ^ i.val) ^ (N / 2)) * A k (i - j)
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ k₀)
    (fun k _ hk => by rw [support k (i - j) (Or.inl hk), mul_zero])]
  have hcenter : (ζ ^ i.val) ^ k₀.val / (ζ ^ i.val) ^ (N / 2) = 1 := by
    simp [k₀, pow_ne_zero _ hζ]
  rw [hcenter, one_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst j; simp
  · simp [hij, support k₀ (i - j) (Or.inr (sub_ne_zero.mpr hij))]

/-- Unconditional existence of `InverseModScalars` for the double-commutator torus Laplacian. -/
theorem doubleCommTorus_exists_inverseModScalars {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    ∃ inv, InverseModScalars ℂ (doubleCommTorusLaplacian N ζ) inv :=
  OmegaMoves.exists_inverseModScalars_of_ker_le 0 _ (doubleCommTorus_ker_le_scalars hz)

/-- `doubleCommTorusLaplacian N ζ` annihilates the identity matrix `1`. -/
theorem doubleCommTorusLaplacian_one_eq_zero (ζ : ℂ) :
    doubleCommTorusLaplacian N ζ 1 = 0 := by
  ext i j
  simp only [doubleCommTorusLaplacian, Whole.localLaplacian, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply, add_left_inj, sub_left_inj]
  by_cases hij : i = j
  · subst j
    simp [doubleCommDiag]
    norm_num
  · simp [hij]

/-- Every matrix in the image of `doubleCommTorusLaplacian N ζ` has trace zero. -/
theorem doubleCommTorusLaplacian_trace_eq_zero (ζ : ℂ) (W : Square N ℂ) :
    Matrix.trace (doubleCommTorusLaplacian N ζ W) = 0 := by
  simp only [Matrix.trace, Matrix.diag, doubleCommTorusLaplacian, Whole.localLaplacian,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hdiag (i : Fin N) : doubleCommDiag N ζ i i = 2 := by
    simp [doubleCommDiag]
    norm_num
  simp_rw [hdiag, neg_one_mul, ← sub_eq_add_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hplus : (∑ i : Fin N, W (i + 1) (i + 1)) = ∑ i : Fin N, W i i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun i => W i i)
  have hminus : (∑ i : Fin N, W (i - 1) (i - 1)) = ∑ i : Fin N, W i i :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin N)) (fun i => W i i)
  rw [hplus, hminus]
  ring

private theorem pow_sub_fin {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (a b : Fin N) :
    ζ ^ (a - b).val = ζ ^ a.val / ζ ^ b.val := by
  have hζ := hz.ne_zero (NeZero.ne N)
  have hmod : ((a - b).val + b.val) % N = a.val := by
    rw [← Fin.val_add, sub_add_cancel]
  rw [eq_div_iff (pow_ne_zero _ hζ), ← pow_add, pow_eq_pow_mod _ hz.pow_eq_one, hmod]

private theorem doubleCommTorusLaplacian_eq_weyl {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (W : Square N ℂ) :
    let U : Square N ℂ := Matrix.diagonal (fun i => ζ ^ i.val)
    let Ui : Square N ℂ := Matrix.diagonal (fun i => (ζ ^ i.val)⁻¹)
    let V : Square N ℂ := Whole.forwardShift (fun _ : Fin N => (1 : ℂ))
    let Vi : Square N ℂ := Whole.reverseShift (fun _ : Fin N => (1 : ℂ))
    doubleCommTorusLaplacian N ζ W =
      (4 : ℂ) • W - U * W * Ui - Ui * W * U - V * W * Vi - Vi * W * V := by
  intro U Ui V Vi
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [(Whole.shift_conjugations (fun _ : Fin N => (1 : ℂ)) W i j).1,
    (Whole.shift_conjugations (fun _ : Fin N => (1 : ℂ)) W i j).2]
  have hU1 : (U * W * Ui) i j = (ζ ^ i.val / ζ ^ j.val) * W i j := by
    dsimp [U, Ui]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hU2 : (Ui * W * U) i j = (ζ ^ j.val / ζ ^ i.val) * W i j := by
    dsimp [U, Ui]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [hU1, hU2, ← pow_sub_fin hz i j, ← pow_sub_fin hz j i]
  simp [doubleCommTorusLaplacian, doubleCommDiag, Whole.localLaplacian]
  ring

/-- In the eigenvector basis of `U V⁻¹` (`Whole.weyl_shift_basis`), `doubleCommTorusLaplacian N ζ`
conjugates to `Whole.twistedStencil ζ (Matrix.of fun _ _ => 4)`. -/
private theorem doubleCommTorus_conj_twistedStencil {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    ∃ g gi : Square N ℂ, g * gi = 1 ∧ gi * g = 1 ∧
      ∀ M : Square N ℂ,
        gi * doubleCommTorusLaplacian N ζ (g * M * gi) * g =
          Whole.twistedStencil ζ (Matrix.of fun _ _ => 4) M := by
  classical
  have hζ := hz.ne_zero (NeZero.ne N)
  let U : Square N ℂ := Matrix.diagonal (fun i => ζ ^ i.val)
  let Ui : Square N ℂ := Matrix.diagonal (fun i => (ζ ^ i.val)⁻¹)
  let V : Square N ℂ := Whole.forwardShift (fun _ : Fin N => (1 : ℂ))
  let Vi : Square N ℂ := Whole.reverseShift (fun _ : Fin N => (1 : ℂ))
  have hUUi : U * Ui = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [U, Ui, pow_ne_zero _ hζ]
    · simp [U, Ui, Matrix.diagonal_apply_ne, hij]
  have hUiU : Ui * U = 1 := mul_eq_one_comm.mp hUUi
  obtain ⟨hVVi, hViV⟩ :=
    Whole.reverse_shift_inverse (fun _ : Fin N => (1 : ℂ)) (fun _ => one_ne_zero)
  have hTVi : (U * Vi) * (V * Ui) = 1 := by
    calc (U * Vi) * (V * Ui) = U * (Vi * V) * Ui := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hViV, mul_one, hUUi]
  have hTiV : (V * Ui) * (U * Vi) = 1 := mul_eq_one_comm.mp hTVi
  let V_equiv : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
    { toLinearMap := V.mulVecLin
      invFun := Vi.mulVec
      left_inv := fun v => by
        change (Vi.mulVec (V.mulVec v)) = v
        rw [Matrix.mulVec_mulVec, show Vi * V = 1 from hViV, Matrix.one_mulVec]
      right_inv := fun v => by
        change (V.mulVec (Vi.mulVec v)) = v
        rw [Matrix.mulVec_mulVec, show V * Vi = 1 from hVVi, Matrix.one_mulVec] }
  let T_equiv : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
    { toLinearMap := (U * Vi).mulVecLin
      invFun := (V * Ui).mulVec
      left_inv := fun v => by
        change ((V * Ui).mulVec ((U * Vi).mulVec v)) = v
        rw [Matrix.mulVec_mulVec, show (V * Ui) * (U * Vi) = 1 from hTiV, Matrix.one_mulVec]
      right_inv := fun v => by
        change ((U * Vi).mulVec ((V * Ui).mulVec v)) = v
        rw [Matrix.mulVec_mulVec, show (U * Vi) * (V * Ui) = 1 from hTVi, Matrix.one_mulVec] }
  have hV_apply (v : Fin N → ℂ) (i : Fin N) : V_equiv v i = v (i - 1) := by
    change (V.mulVec v) i = v (i - 1)
    simp only [Matrix.mulVec, dotProduct, V, Whole.forwardShift, Matrix.of_apply]
    have htest (j : Fin N) : (i = j + 1) ↔ j = i - 1 :=
      sub_eq_iff_eq_add.symm.trans eq_comm
    simp_rw [htest, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (i - 1)]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hVi_apply (v : Fin N → ℂ) (i : Fin N) : Vi.mulVec v i = v (i + 1) := by
    simp only [Matrix.mulVec, dotProduct, Vi, Whole.reverseShift, Matrix.of_apply, inv_one,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (i + 1)]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hV_pow (k : ℕ) (v : Fin N → ℂ) (i : Fin N) :
      ((V_equiv ^ k) v) i = v (i - k • (1 : Fin N)) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hV_apply, ih, succ_nsmul]
      congr 1
      abel
  have hperiod : V_equiv ^ N = 1 := by
    ext v i
    rw [hV_pow N v i]
    have hN0 : N • (1 : Fin N) = 0 := (ZMod.finEquiv N).injective (by simp)
    rw [hN0, sub_zero]
    rfl
  have hweyl (v : Fin N → ℂ) : T_equiv (V_equiv v) = ζ • V_equiv (T_equiv v) := by
    ext i
    have hlhs : T_equiv (V_equiv v) i = ζ ^ i.val * v i := by
      change ((U * Vi).mulVec (V.mulVec v)) i = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hViV, mul_one]
      simp [U, Matrix.mulVec_diagonal]
    have hrhs : (ζ • V_equiv (T_equiv v)) i = ζ ^ i.val * v i := by
      simp only [Pi.smul_apply, smul_eq_mul, hV_apply]
      change ζ * ((U * Vi).mulVec v) (i - 1) = _
      rw [← Matrix.mulVec_mulVec]
      simp only [U, Matrix.mulVec_diagonal, hVi_apply, sub_add_cancel]
      rw [← mul_assoc, ← unit_pow_add_one hz (i - 1), sub_add_cancel]
    rw [hlhs, hrhs]
  obtain ⟨l, b, hl, _, hbV, hbTV⟩ := Whole.weyl_shift_basis hz T_equiv V_equiv hperiod hweyl
  let g : Square N ℂ := Matrix.of fun i j => b j i
  let gi : Square N ℂ := Matrix.of fun j i => b.repr (Pi.single i 1) j
  have hggi : g * gi = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    dsimp [g, gi]
    have hsum : (∑ j : Fin N, b j i * b.repr (Pi.single k 1) j) =
        (∑ j : Fin N, b.repr (Pi.single k 1) j • b j) i := by
      simp [Finset.sum_apply, Pi.smul_apply, mul_comm]
    rw [hsum, b.sum_repr, Matrix.one_apply]
    by_cases hik : i = k
    · subst k; simp
    · simp [Pi.single_eq_of_ne hik, hik]
  have hgig : gi * g = 1 := mul_eq_one_comm.mp hggi
  let w (i : Fin N) : ℂ := l * ζ ^ i.val
  let u : Square N ℂ := Whole.forwardShift w
  let ui : Square N ℂ := Whole.reverseShift w
  obtain ⟨huui, huiu⟩ :=
    Whole.reverse_shift_inverse w (fun i => mul_ne_zero hl (pow_ne_zero _ hζ))
  have hVg : V * g = g * V := by
    ext i j
    have hlhs : (V * g) i j = b (j + 1) i := by
      have hv := congrFun (hbV j) i
      change (V.mulVec (b j)) i = b (j + 1) i at hv
      rw [Matrix.mul_apply]
      simpa [Matrix.mulVec, dotProduct, g] using hv
    have hrhs : (g * V) i j = b (j + 1) i := by
      rw [Matrix.mul_apply]
      simp only [g, V, Whole.forwardShift, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (j + 1)]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    rw [hlhs, hrhs]
  have hgiVg : gi * V * g = V := by
    rw [Matrix.mul_assoc, hVg, ← Matrix.mul_assoc, hgig, one_mul]
  have hgiVig : gi * Vi * g = Vi := by
    have hmul : V * (gi * Vi * g) = 1 := by
      calc V * (gi * Vi * g) = (gi * V * g) * (gi * Vi * g) := by rw [hgiVg]
        _ = gi * (V * (g * gi) * Vi) * g := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hggi, mul_one, hVVi, mul_one, hgig]
    calc gi * Vi * g = (Vi * V) * (gi * Vi * g) := by rw [hViV, one_mul]
      _ = Vi * (V * (gi * Vi * g)) := by simp only [Matrix.mul_assoc]
      _ = Vi := by rw [hmul, mul_one]
  have hUg : U * g = g * u := by
    ext i j
    have hlhs : (U * g) i j = w (j + 1) * b (j + 1) i := by
      have hu_vec : (U.mulVec (b j)) i = (T_equiv (V_equiv (b j))) i := by
        change (U.mulVec (b j)) i = ((U * Vi).mulVec (V.mulVec (b j))) i
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hViV, mul_one]
      have htv := congrFun (hbTV j) i
      simp only [Pi.smul_apply, smul_eq_mul] at htv
      have hpow : ζ ^ (j.val + 1) = ζ ^ (j + 1).val := by
        rw [pow_succ', ← unit_pow_add_one hz j]
      have hmul : (U * g) i j = (U.mulVec (b j)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, g]
      rw [hmul, hu_vec, htv, hpow]
    have hrhs : (g * u) i j = w (j + 1) * b (j + 1) i := by
      rw [Matrix.mul_apply]
      simp only [g, u, Whole.forwardShift, Matrix.of_apply, mul_ite, mul_zero]
      rw [Finset.sum_eq_single (j + 1)]
      · simp [mul_comm]
      · intro k _ hk; simp [hk]
      · simp
    rw [hlhs, hrhs]
  have hgiUg : gi * U * g = u := by
    rw [Matrix.mul_assoc, hUg, ← Matrix.mul_assoc, hgig, one_mul]
  have hgiUig : gi * Ui * g = ui := by
    have hmul : u * (gi * Ui * g) = 1 := by
      calc u * (gi * Ui * g) = (gi * U * g) * (gi * Ui * g) := by rw [hgiUg]
        _ = gi * (U * (g * gi) * Ui) * g := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hggi, mul_one, hUUi, mul_one, hgig]
    calc gi * Ui * g = (ui * u) * (gi * Ui * g) := by rw [huiu, one_mul]
      _ = ui * (u * (gi * Ui * g)) := by simp only [Matrix.mul_assoc]
      _ = ui := by rw [hmul, mul_one]
  refine ⟨g, gi, hggi, hgig, fun M => ?_⟩
  have hweyl_lap : doubleCommTorusLaplacian N ζ (g * M * gi) =
      (4 : ℂ) • (g * M * gi) - U * (g * M * gi) * Ui - Ui * (g * M * gi) * U -
        V * (g * M * gi) * Vi - Vi * (g * M * gi) * V :=
    doubleCommTorusLaplacian_eq_weyl hz (g * M * gi)
  rw [hweyl_lap]
  have hconj (A B : Square N ℂ) :
      gi * (A * (g * M * gi) * B) * g = (gi * A * g) * M * (gi * B * g) := by
    simp only [Matrix.mul_assoc]
  have hsmul : gi * ((4 : ℂ) • (g * M * gi)) * g = (4 : ℂ) • M := by
    have hinner : gi * (g * M * gi) * g = M := by
      calc gi * (g * M * gi) * g = (gi * g) * M * (gi * g) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hgig, one_mul, mul_one]
    rw [Matrix.mul_smul, Matrix.smul_mul, hinner]
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsmul, hconj U Ui, hconj Ui U, hconj V Vi, hconj Vi V,
    hgiUg, hgiUig, hgiVg, hgiVig]
  exact Whole.weyl_conjugation_stencil hz hl M

private def conjLinMap {K : Type*} [CommRing K] {n : ℕ}
    (left right : Square n K) : Square n K →ₗ[K] Square n K where
  toFun M := left * M * right
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp

private theorem hardness_of_conj {K : Type*} [CommRing K] {n m : ℕ}
    (Δ inv Δ' inv' : Square n K →ₗ[K] Square n K) (g gi : Square n K)
    (_hggi : g * gi = 1) (hgig : gi * g = 1)
    (_hΔ' : ∀ M, Δ' M = gi * Δ (g * M * gi) * g)
    (hinv' : ∀ M, inv' M = gi * inv (g * M * gi) * g)
    (hhard : Whole.Hardness K Δ' inv' m) :
    Whole.Hardness K Δ inv m := by
  let conj := conjLinMap gi g
  let unconj := conjLinMap g gi
  have hfield (M : Square n K) :
      conj (zeitlinField K Δ inv (unconj M)) = zeitlinField K Δ' inv' M := by
    change gi * (inv (g * M * gi) * (g * M * gi) - (g * M * gi) * inv (g * M * gi)) * g =
      inv' M * M - M * inv' M
    rw [hinv' M, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc gi * (inv (g * M * gi) * (g * M * gi)) * g
          = gi * inv (g * M * gi) * g * M * (gi * g) := by simp only [Matrix.mul_assoc]
        _ = gi * inv (g * M * gi) * g * M := by rw [hgig, mul_one]
    · calc gi * (g * M * gi * inv (g * M * gi)) * g
          = (gi * g) * M * (gi * inv (g * M * gi) * g) := by simp only [Matrix.mul_assoc]
        _ = M * (gi * inv (g * M * gi) * g) := by rw [hgig, one_mul]
  obtain ⟨⟨E', F', D', heval', hpol'⟩, hlow', _⟩ := hhard
  refine ⟨⟨unconj.comp E', unconj.comp F', D'.comp conj, fun X Y => ?_, fun X Y => ?_⟩, ?_, ?_⟩
  · simp only [LinearMap.comp_apply, ← map_add, hfield]
    exact heval' X Y
  · simp only [LinearMap.comp_apply, ← map_add]
    rw [map_sub conj, map_sub conj, hfield, hfield, hfield]
    exact hpol' X Y
  · refine hlow'.trans (Nat.mul_le_mul_left 2 ?_)
    apply le_csInf ⟨_, Whole.quadraticCount_nonempty K Δ inv⟩
    rintro d ⟨ι, inst, rfl, ⟨p, q, w, hform⟩⟩
    apply Nat.sInf_le
    refine ⟨ι, inst, rfl, ⟨fun i => (p i).comp unconj, fun i => (q i).comp unconj,
      fun i => conj (w i), fun M => ?_⟩⟩
    rw [← hfield M, hform (unconj M), map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  · obtain ⟨ι, hι, hcard, scheme⟩ := Nat.sInf_mem ⟨_, Whole.separatedRank_nonempty K n⟩
    let _ : Fintype ι := hι
    change Fintype.card ι = Whole.separatedRank K n at hcard
    have hle : Whole.quadraticCount K (zeitlinField K Δ inv) ≤ Fintype.card ι + Fintype.card ι :=
      Nat.sInf_le ⟨ι ⊕ ι, inferInstance, by simp, Whole.zeitlin_upper K Δ inv scheme⟩
    omega

/-- Streamfunction-polarized matrix multiplication restriction at side `N / 2` for
`doubleCommTorusLaplacian N ζ` at every positive `N` and every primitive `N`-th root `ζ`. -/
theorem doubleComm_torus_streamPolar_restriction {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    ∃ (E F : Square (N / 2) ℂ →ₗ[ℂ] Square N ℂ)
      (D : Square N ℂ →ₗ[ℂ] Square (N / 2) ℂ),
      ∀ A B, D (doubleCommTorusLaplacian N ζ (E A) * F B -
        F B * doubleCommTorusLaplacian N ζ (E A) +
        (doubleCommTorusLaplacian N ζ (F B) * E A -
          E A * doubleCommTorusLaplacian N ζ (F B))) = A * B := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, N = 2 * m ∨ N = 2 * m + 1 := ⟨N / 2, by omega⟩
  · have : NeZero m := ⟨fun hm => NeZero.ne (2 * m) (by simp [hm])⟩
    have hdiv : (2 * m) / 2 = m := by omega
    let eIdx : Fin ((2 * m) / 2) ≃ Fin m := finCongr hdiv
    let toM : Square ((2 * m) / 2) ℂ →ₗ[ℂ] Square m ℂ :=
      { toFun := fun X => X.submatrix eIdx.symm eIdx.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let fromM : Square m ℂ →ₗ[ℂ] Square ((2 * m) / 2) ℂ :=
      { toFun := fun X => X.submatrix eIdx eIdx
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmul_reidx (A B : Square ((2 * m) / 2) ℂ) :
        fromM (toM A * toM B) = A * B := by
      change ((A.submatrix eIdx.symm eIdx.symm * B.submatrix eIdx.symm eIdx.symm).submatrix
        eIdx eIdx) = A * B
      rw [Matrix.submatrix_mul_equiv _ _ eIdx.symm eIdx.symm eIdx.symm]
      ext i j
      simp
    rcases Nat.even_or_odd m with heven | hodd
    · obtain ⟨g, gi, hggi, hgig, htw⟩ := doubleCommTorus_conj_twistedStencil hz
      let conj := conjLinMap gi g
      let unconj := conjLinMap g gi
      let fourMat : Square (2 * m) ℂ := Matrix.of fun _ _ => 4
      obtain ⟨H⟩ := Whole.twisted_torus_half_side heven hz fourMat
      obtain ⟨E', F', D', hpol'⟩ := OmegaMoves.matrixMul_restricts_streamPolar
        (Whole.twistedStencil ζ fourMat)
        (fun i => Whole.parityIndex false (ZMod.finEquiv m i))
        (fun j => Whole.parityIndex true (ZMod.finEquiv m j))
        (fun i j h => by
          have hv := congrArg Fin.val h
          simp [Whole.parityIndex] at hv
          omega)
        ((Whole.parity_odd_injective (K := ℂ) (m := m)).comp (ZMod.finEquiv m).injective)
        H
      refine ⟨unconj.comp (E'.comp toM), unconj.comp (F'.comp toM),
        fromM.comp (D'.comp conj), fun A B => ?_⟩
      simp only [LinearMap.comp_apply]
      have hcomm (X Y : Square (2 * m) ℂ) :
          conj (doubleCommTorusLaplacian (2 * m) ζ (unconj X) * unconj Y -
            unconj Y * doubleCommTorusLaplacian (2 * m) ζ (unconj X)) =
          Whole.twistedStencil ζ fourMat X * Y -
            Y * Whole.twistedStencil ζ fourMat X := by
        change gi * (doubleCommTorusLaplacian (2 * m) ζ (g * X * gi) * (g * Y * gi) -
          (g * Y * gi) * doubleCommTorusLaplacian (2 * m) ζ (g * X * gi)) * g = _
        have h1 : gi * (doubleCommTorusLaplacian (2 * m) ζ (g * X * gi) * (g * Y * gi)) * g =
            (gi * doubleCommTorusLaplacian (2 * m) ζ (g * X * gi) * g) * Y := by
          calc gi * (doubleCommTorusLaplacian (2 * m) ζ (g * X * gi) * (g * Y * gi)) * g
              = gi * doubleCommTorusLaplacian (2 * m) ζ (g * X * gi) * g * Y * (gi * g) := by
                  simp only [Matrix.mul_assoc]
            _ = _ := by rw [hgig, mul_one]
        have h2 : gi * ((g * Y * gi) * doubleCommTorusLaplacian (2 * m) ζ (g * X * gi)) * g =
            Y * (gi * doubleCommTorusLaplacian (2 * m) ζ (g * X * gi) * g) := by
          calc gi * ((g * Y * gi) * doubleCommTorusLaplacian (2 * m) ζ (g * X * gi)) * g
              = (gi * g) * Y * (gi * doubleCommTorusLaplacian (2 * m) ζ (g * X * gi) * g) := by
                  simp only [Matrix.mul_assoc]
            _ = _ := by rw [hgig, one_mul]
        rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, htw]
      rw [map_add conj, hcomm, hcomm, hpol', hmul_reidx]
    · obtain ⟨H⟩ := Whole.even_standard_torus_half_side hodd (doubleCommDiag (2 * m) ζ)
      obtain ⟨E', F', D', hpol'⟩ := OmegaMoves.matrixMul_restricts_streamPolar
        (doubleCommTorusLaplacian (2 * m) ζ)
        (fun i => Whole.parityIndex false (ZMod.finEquiv m i))
        (fun j => Whole.parityIndex true (ZMod.finEquiv m j))
        (fun i j h => by
          have hv := congrArg Fin.val h
          simp [Whole.parityIndex] at hv
          omega)
        ((Whole.parity_odd_injective (K := ℂ) (m := m)).comp (ZMod.finEquiv m).injective)
        H
      refine ⟨E'.comp toM, F'.comp toM, fromM.comp D', fun A B => ?_⟩
      simp only [LinearMap.comp_apply, hpol', hmul_reidx]
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    let eIdx : Fin ((2 * m + 1) / 2) ≃ Fin m := finCongr hdiv
    let toM : Square ((2 * m + 1) / 2) ℂ →ₗ[ℂ] Square m ℂ :=
      { toFun := fun X => X.submatrix eIdx.symm eIdx.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let fromM : Square m ℂ →ₗ[ℂ] Square ((2 * m + 1) / 2) ℂ :=
      { toFun := fun X => X.submatrix eIdx eIdx
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmul_reidx (A B : Square ((2 * m + 1) / 2) ℂ) :
        fromM (toM A * toM B) = A * B := by
      change ((A.submatrix eIdx.symm eIdx.symm * B.submatrix eIdx.symm eIdx.symm).submatrix
        eIdx eIdx) = A * B
      rw [Matrix.submatrix_mul_equiv _ _ eIdx.symm eIdx.symm eIdx.symm]
      ext i j
      simp
    obtain ⟨H⟩ := Whole.odd_torus_half_side (doubleCommDiag (2 * m + 1) ζ)
    obtain ⟨E', F', D', hpol'⟩ := OmegaMoves.matrixMul_restricts_streamPolar
      (doubleCommTorusLaplacian (2 * m + 1) ζ) Whole.evenRow Whole.oddRow
      (fun i j h => by
        have hv := congrArg Fin.val h
        simp [Whole.evenRow, Whole.oddRow] at hv
        omega)
      (fun x y h => by
        have hv := congrArg Fin.val h
        simp [Whole.oddRow] at hv
        exact Fin.ext (by omega))
      H
    refine ⟨E'.comp toM, F'.comp toM, fromM.comp D', fun A B => ?_⟩
    simp only [LinearMap.comp_apply, hpol', hmul_reidx]

/-- Full `Whole.Hardness` at side `N / 2` for `doubleCommTorusLaplacian N ζ` given any
`InverseModScalars` witness, uniformly across odd `N`, `N ≡ 2 (mod 4)`, and `4 ∣ N`. -/
theorem doubleComm_torus_hardness_of_inverse {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (inv : Square N ℂ →ₗ[ℂ] Square N ℂ)
    (hinv : InverseModScalars ℂ (doubleCommTorusLaplacian N ζ) inv) :
    Whole.Hardness ℂ (doubleCommTorusLaplacian N ζ) inv (N / 2) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, N = 2 * m ∨ N = 2 * m + 1 := ⟨N / 2, by omega⟩
  · have : NeZero m := ⟨fun hm => NeZero.ne (2 * m) (by simp [hm])⟩
    rcases Nat.even_or_odd m with heven | hodd
    · obtain ⟨g, gi, hggi, hgig, htw⟩ := doubleCommTorus_conj_twistedStencil hz
      let conj := conjLinMap gi g
      let unconj := conjLinMap g gi
      let fourMat : Square (2 * m) ℂ := Matrix.of fun _ _ => 4
      let inv' := conj.comp (inv.comp unconj)
      have hinv'_ims : InverseModScalars ℂ (Whole.twistedStencil ζ fourMat) inv' := by
        intro S
        obtain ⟨c, hc⟩ := hinv (g * S * gi)
        refine ⟨c, ?_⟩
        change gi * inv (g * (Whole.twistedStencil ζ fourMat S) * gi) * g = S + c • 1
        rw [← htw S]
        let M₀ := doubleCommTorusLaplacian (2 * m) ζ (g * S * gi)
        have hinner : g * (gi * M₀ * g) * gi = M₀ := by
          calc g * (gi * M₀ * g) * gi = (g * gi) * M₀ * (g * gi) := by simp only [Matrix.mul_assoc]
            _ = M₀ := by rw [hggi, one_mul, mul_one]
        rw [hinner, hc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          mul_one, hgig]
        have hS : gi * (g * S * gi) * g = S := by
          calc gi * (g * S * gi) * g = (gi * g) * S * (gi * g) := by simp only [Matrix.mul_assoc]
            _ = S := by rw [hgig, one_mul, mul_one]
        rw [hS]
      have hhard_tw : Whole.Hardness ℂ (Whole.twistedStencil ζ fourMat) inv' ((2 * m) / 2) :=
        Whole.twisted_torus_hardness heven hz fourMat inv' hinv'_ims
      exact hardness_of_conj (doubleCommTorusLaplacian (2 * m) ζ) inv
        (Whole.twistedStencil ζ fourMat) inv' g gi hggi hgig
        (fun M => (htw M).symm) (fun _ => rfl) hhard_tw
    · exact Whole.even_standard_torus_hardness hodd (doubleCommDiag (2 * m) ζ) inv hinv
  · exact Whole.odd_torus_hardness (doubleCommDiag (2 * m + 1) ζ) inv hinv

/-- Unconditional `Whole.Hardness` at side `N / 2` for `doubleCommTorusLaplacian N ζ` at every
positive `N` and every primitive `N`-th root `ζ`, discharging `InverseModScalars` via
`doubleCommTorus_exists_inverseModScalars`. -/
theorem doubleComm_torus_hardness {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    ∃ inv, InverseModScalars ℂ (doubleCommTorusLaplacian N ζ) inv ∧
      Whole.Hardness ℂ (doubleCommTorusLaplacian N ζ) inv (N / 2) := by
  obtain ⟨inv, hinv⟩ := doubleCommTorus_exists_inverseModScalars hz
  exact ⟨inv, hinv, doubleComm_torus_hardness_of_inverse hz inv hinv⟩

/-- Unconditional polar and one-evaluation restriction at side `N / 2` for
`doubleCommTorusLaplacian N ζ` at any primitive `N`-th root of unity `ζ`. -/
theorem doubleComm_torus_polar_restriction_of_root {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    let Δ := doubleCommTorusLaplacian N ζ
    ∃ inv, InverseModScalars ℂ Δ inv ∧
      ∃ (E F : Square (N / 2) ℂ →ₗ[ℂ] Square N ℂ)
        (D : Square N ℂ →ₗ[ℂ] Square (N / 2) ℂ),
        (∀ A B, D (zeitlinField ℂ Δ inv (E A + F B)) = A * B) ∧
        (∀ A B, D (zeitlinField ℂ Δ inv (E A + F B) -
          zeitlinField ℂ Δ inv (E A) - zeitlinField ℂ Δ inv (F B)) = A * B) := by
  obtain ⟨inv, hinv, ⟨E, F, D, heval, hpol⟩, _, _⟩ := doubleComm_torus_hardness hz
  exact ⟨inv, hinv, E, F, D, heval, hpol⟩

/-- For the standard exponential root at every positive size, the double-commutator torus
field admits a linear inverse modulo scalars and its vorticity polarization restricts to
matrix multiplication at side `N / 2` (the exact double-commutator analogue of
`Unification.CenteredKernel.centered_torus_polar_restriction`). -/
theorem doubleComm_torus_polar_restriction (N : ℕ) [NeZero N] :
    let Δ := doubleCommTorusLaplacian N (Complex.exp (2 * Real.pi * Complex.I / N))
    ∃ inv, InverseModScalars ℂ Δ inv ∧
      ∃ (E F : Square (N / 2) ℂ →ₗ[ℂ] Square N ℂ)
        (D : Square N ℂ →ₗ[ℂ] Square (N / 2) ℂ),
        ∀ A B, D (zeitlinField ℂ Δ inv (E A + F B) -
          zeitlinField ℂ Δ inv (E A) - zeitlinField ℂ Δ inv (F B)) = A * B := by
  dsimp only
  obtain ⟨inv, hinv, E, F, D, _, hpol⟩ :=
    doubleComm_torus_polar_restriction_of_root (Complex.isPrimitiveRoot_exp N (NeZero.ne N))
  exact ⟨inv, hinv, E, F, D, hpol⟩

end DoubleCommTorus

section OneStepIntegrators

/-- Exact Modin–Viviani midpoint quadratic jet:
`(1 + (h/2) • P) * W * (1 - (h/2) • P) - (1 - (h/2) • P) * W * (1 + (h/2) • P) = h • (P * W - W * P)`. -/
theorem midpoint_quadratic_jet {K : Type*} [Field K] {N : ℕ} (h2 : (2 : K) ≠ 0)
    (h : K) (P W : Square N K) :
    (1 + (h / 2) • P) * W * (1 - (h / 2) • P) -
        (1 - (h / 2) • P) * W * (1 + (h / 2) • P) =
      h • (P * W - W * P) := by
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [h2]
  ring

/-- Formal-`h` polarization for any quadratic one-step integrator map
`F(W) = h • Q(W) + (h^2) • R(W)` over a field `K` (such as `RatFunc ℂ`).
If `F` has a product form of length `card ι`, the normalized remainder polar form
`fun X Y => B_Q X Y + h • B_R X Y` has a separated bilinear decomposition of size `2 * card ι`,
yielding `borderRank(B_Q) ≤ 2 * L(F)`. -/
theorem h_degeneration_separated_le {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {F Q R : V → W} {ι : Type*} [Fintype ι]
    (h : K) (hh : h ≠ 0)
    (hstep : ∀ x, F x = h • Q x + (h ^ 2) • R x)
    (hpf : Whole.ProductForm K F ι) :
    Whole.Separated K (fun x y => h⁻¹ • (F (x + y) - F x - F y)) (ι ⊕ ι) ∧
      ∀ x y, h⁻¹ • (F (x + y) - F x - F y) =
        (Q (x + y) - Q x - Q y) + h • (R (x + y) - R x - R y) := by
  obtain ⟨p, q, w, hform⟩ := hpf
  constructor
  · refine ⟨Sum.elim p q, Sum.elim q p, fun s => h⁻¹ • w (Sum.elim id id s), fun x y => ?_⟩
    have hpol : F (x + y) - F x - F y =
        ∑ i : ι, ((p i x * q i y) • w i + (q i x * p i y) • w i) := by
      rw [hform (x + y), hform x, hform y]
      simp only [map_add, add_mul, mul_add, add_smul, Finset.sum_add_distrib]
      rw [show (∑ i, (p i x * q i y) • w i + ∑ i, (q i x * p i y) • w i) =
            (∑ i, (p i x * q i y) • w i + ∑ i, (p i y * q i x) • w i) from by
          congr 1; refine Finset.sum_congr rfl fun i _ => by rw [mul_comm (q i x)]]
      abel
    change h⁻¹ • (F (x + y) - F x - F y) = _
    rw [hpol, Finset.smul_sum, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, smul_add, smul_smul, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => by rw [mul_comm (h⁻¹)]
    · refine Finset.sum_congr rfl fun i _ => by rw [mul_comm (h⁻¹)]
  · intro x y
    rw [hstep (x + y), hstep x, hstep y]
    have hp1 : h⁻¹ • (h • (Q (x + y) - Q x - Q y) + (h ^ 2) • (R (x + y) - R x - R y)) =
        (Q (x + y) - Q x - Q y) + h • (R (x + y) - R x - R y) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hh, one_smul, smul_smul, pow_two,
        ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    rw [← hp1]
    congr 1
    simp only [smul_sub]
    abel

end OneStepIntegrators

end Unification.ZeitlinIntegrators

#print axioms Unification.ZeitlinIntegrators.decomp_complex
#print axioms Unification.ZeitlinIntegrators.toComplexMat_add
#print axioms Unification.ZeitlinIntegrators.toComplexMat_sub
#print axioms Unification.ZeitlinIntegrators.toComplexMat_mul
#print axioms Unification.ZeitlinIntegrators.complexifyMap_real
#print axioms Unification.ZeitlinIntegrators.complexifyScalar_real
#print axioms Unification.ZeitlinIntegrators.complex_diag_eq_of_real
#print axioms Unification.ZeitlinIntegrators.complexify_productForm
#print axioms Unification.ZeitlinIntegrators.real_quadraticCount_ge_complex
#print axioms Unification.ZeitlinIntegrators.synthesis_analysis_entry
#print axioms Unification.ZeitlinIntegrators.synthesis_mul_analysis
#print axioms Unification.ZeitlinIntegrators.unit_pow_add_one
#print axioms Unification.ZeitlinIntegrators.analysis_shift_add
#print axioms Unification.ZeitlinIntegrators.analysis_shift_sub
#print axioms Unification.ZeitlinIntegrators.fourier_shift_plus
#print axioms Unification.ZeitlinIntegrators.fourier_shift_minus
#print axioms Unification.ZeitlinIntegrators.doubleCommTorus_fourier
#print axioms Unification.ZeitlinIntegrators.prim_norm_one
#print axioms Unification.ZeitlinIntegrators.unit_inv_eq_star
#print axioms Unification.ZeitlinIntegrators.unit_circle_sym_re_nonneg
#print axioms Unification.ZeitlinIntegrators.unit_circle_eq_one_of_sym_re_zero
#print axioms Unification.ZeitlinIntegrators.doubleCommSymbol_eq_zero
#print axioms Unification.ZeitlinIntegrators.doubleCommTorus_ker_le_scalars
#print axioms Unification.ZeitlinIntegrators.doubleCommTorus_exists_inverseModScalars
#print axioms Unification.ZeitlinIntegrators.doubleCommTorusLaplacian_one_eq_zero
#print axioms Unification.ZeitlinIntegrators.doubleCommTorusLaplacian_trace_eq_zero
#print axioms Unification.ZeitlinIntegrators.pow_sub_fin
#print axioms Unification.ZeitlinIntegrators.doubleCommTorusLaplacian_eq_weyl
#print axioms Unification.ZeitlinIntegrators.doubleCommTorus_conj_twistedStencil
#print axioms Unification.ZeitlinIntegrators.hardness_of_conj
#print axioms Unification.ZeitlinIntegrators.doubleComm_torus_streamPolar_restriction
#print axioms Unification.ZeitlinIntegrators.doubleComm_torus_hardness_of_inverse
#print axioms Unification.ZeitlinIntegrators.doubleComm_torus_hardness
#print axioms Unification.ZeitlinIntegrators.doubleComm_torus_polar_restriction_of_root
#print axioms Unification.ZeitlinIntegrators.doubleComm_torus_polar_restriction
#print axioms Unification.ZeitlinIntegrators.midpoint_quadratic_jet
#print axioms Unification.ZeitlinIntegrators.h_degeneration_separated_le
