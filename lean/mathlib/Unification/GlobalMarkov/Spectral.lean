import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Complex spectral calculus for Hermitian matrices

`hfun hA g = U diag(g ∘ λ) Uᴴ` for a Hermitian matrix `A` with eigenvector unitary `U`
and a complex-valued function `g : ℝ → ℂ` of the eigenvalues. It is multiplicative,
`star`-compatible, linear in `g`, returns `A` on the identity, and is differentiable in a
parameter whenever `g` is. Complex powers `A ^ z = hfun hA (x ↦ exp (z log x))` and the
Gibbs family `σ ^ z` are special cases.
-/

namespace Unification.GlobalMarkov

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The eigenvector unitary of a Hermitian matrix, as a bare matrix. -/
abbrev eU {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ)

theorem eU_star_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) : star (eU hA) * eU hA = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2

theorem eU_mul_star {A : Matrix n n ℂ} (hA : A.IsHermitian) : eU hA * star (eU hA) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2

/-- Spectral calculus `g(A) = U diag(g(λᵢ)) Uᴴ` with a complex-valued `g`. -/
def hfun {A : Matrix n n ℂ} (hA : A.IsHermitian) (g : ℝ → ℂ) : Matrix n n ℂ :=
  eU hA * diagonal (fun i => g (hA.eigenvalues i)) * star (eU hA)

variable {A : Matrix n n ℂ} (hA : A.IsHermitian)

theorem hfun_mul (g h : ℝ → ℂ) : hfun hA g * hfun hA h = hfun hA (g * h) := by
  unfold hfun
  have := eU_star_mul hA
  calc eU hA * diagonal (fun i => g (hA.eigenvalues i)) * star (eU hA) *
        (eU hA * diagonal (fun i => h (hA.eigenvalues i)) * star (eU hA))
      = eU hA * diagonal (fun i => g (hA.eigenvalues i)) * (star (eU hA) * eU hA) *
          diagonal (fun i => h (hA.eigenvalues i)) * star (eU hA) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [this, Matrix.mul_one, Matrix.mul_assoc (eU hA), diagonal_mul_diagonal]; rfl

theorem hfun_star (g : ℝ → ℂ) : star (hfun hA g) = hfun hA (fun x => star (g x)) := by
  unfold hfun
  rw [star_mul, star_mul, star_star, ← Matrix.mul_assoc]
  congr 2
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  rfl

/-- The linear map `v ↦ U diag(v) Uᴴ`. -/
def conjDiag : (n → ℂ) →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => eU hA * diagonal v * star (eU hA)
      map_add' := fun v w => by
        rw [show diagonal (v + w) = diagonal v + diagonal w from (diagonal_add v w).symm,
          Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c v => by
        rw [show diagonal (c • v) = c • diagonal v from diagonal_smul c v,
          Matrix.mul_smul, Matrix.smul_mul]; rfl }

theorem hfun_eq_conjDiag (g : ℝ → ℂ) :
    hfun hA g = conjDiag hA (fun i => g (hA.eigenvalues i)) := rfl

theorem hfun_add (g h : ℝ → ℂ) : hfun hA (g + h) = hfun hA g + hfun hA h := by
  simp only [hfun_eq_conjDiag, ← map_add]; rfl

theorem hfun_smul (c : ℂ) (g : ℝ → ℂ) : hfun hA (c • g) = c • hfun hA g := by
  simp only [hfun_eq_conjDiag, ← map_smul]; rfl

theorem hfun_sub (g h : ℝ → ℂ) : hfun hA (g - h) = hfun hA g - hfun hA h := by
  simp only [hfun_eq_conjDiag, ← map_sub]; rfl

theorem hfun_const (c : ℂ) : hfun hA (fun _ => c) = c • (1 : Matrix n n ℂ) := by
  unfold hfun
  have : (diagonal fun _ : n => c) = c • (1 : Matrix n n ℂ) := by
    ext i j; by_cases h : i = j <;> simp [diagonal, h]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, eU_mul_star]

theorem hfun_one : hfun hA (fun _ => 1) = 1 := by
  rw [hfun_const, one_smul]

theorem hfun_id : hfun hA (fun x => (x : ℂ)) = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

theorem hfun_congr {g h : ℝ → ℂ} (hgh : ∀ i, g (hA.eigenvalues i) = h (hA.eigenvalues i)) :
    hfun hA g = hfun hA h := by
  unfold hfun
  congr 3
  funext i
  exact hgh i

theorem trace_hfun (g : ℝ → ℂ) : (hfun hA g).trace = ∑ i, g (hA.eigenvalues i) := by
  unfold hfun
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eU_star_mul, Matrix.one_mul, trace_diagonal]

/-- Differentiating `hfun` in a parameter, eigenvalue by eigenvalue. -/
theorem hasDerivAt_hfun {G : ℂ → ℝ → ℂ} {G' : ℝ → ℂ} {z₀ : ℂ}
    (hG : ∀ i, HasDerivAt (fun z => G z (hA.eigenvalues i)) (G' (hA.eigenvalues i)) z₀) :
    HasDerivAt (fun z => hfun hA (G z)) (hfun hA G') z₀ := by
  simp only [hfun_eq_conjDiag]
  have hv : HasDerivAt (fun z => fun i => G z (hA.eigenvalues i))
      (fun i => G' (hA.eigenvalues i)) z₀ := hasDerivAt_pi.mpr hG
  exact (conjDiag hA).hasFDerivAt.comp_hasDerivAt z₀ hv

/-! ### Complex powers -/

/-- `A ^ z = U diag(exp(z log λᵢ)) Uᴴ`. For positive definite `A` this is the usual power. -/
def mpow (z : ℂ) : Matrix n n ℂ := hfun hA (fun x => cexp (z * (Real.log x : ℂ)))

/-- `log A = U diag(log λᵢ) Uᴴ`. -/
def mlog : Matrix n n ℂ := hfun hA (fun x => (Real.log x : ℂ))

theorem mpow_mul_mpow (a b : ℂ) : mpow hA a * mpow hA b = mpow hA (a + b) := by
  unfold mpow
  rw [hfun_mul]
  congr 1
  funext x
  simp only [Pi.mul_apply, ← Complex.exp_add, add_mul]

theorem mpow_zero : mpow hA 0 = 1 := by
  unfold mpow
  simp only [zero_mul, Complex.exp_zero]
  exact hfun_one hA

theorem mpow_one (hpos : ∀ i, 0 < hA.eigenvalues i) : mpow hA 1 = A := by
  unfold mpow
  refine (hfun_congr hA (h := fun x => (x : ℂ)) fun i => ?_).trans (hfun_id hA)
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (hpos i)]

theorem star_mpow (z : ℂ) : star (mpow hA z) = mpow hA (starRingEnd ℂ z) := by
  unfold mpow
  rw [hfun_star]
  congr 1
  funext x
  rw [star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem mpow_conjTranspose (z : ℂ) : (mpow hA z)ᴴ = mpow hA (starRingEnd ℂ z) :=
  star_mpow hA z

theorem trace_mpow (z : ℂ) : (mpow hA z).trace = ∑ i, cexp (z * Real.log (hA.eigenvalues i)) :=
  trace_hfun hA _

theorem mlog_mul_mpow (z : ℂ) :
    mlog hA * mpow hA z = hfun hA (fun x => (Real.log x : ℂ) * cexp (z * (Real.log x : ℂ))) := by
  unfold mlog mpow; rw [hfun_mul]; rfl

/-- `d/dz A^(a + b z) = b · log A · A^(a + b z)`. -/
theorem hasDerivAt_mpow_affine (a b z₀ : ℂ) :
    HasDerivAt (fun z => mpow hA (a + b * z)) (b • (mlog hA * mpow hA (a + b * z₀))) z₀ := by
  rw [mlog_mul_mpow, ← hfun_smul]
  unfold mpow
  refine hasDerivAt_hfun hA (G := fun z x => cexp ((a + b * z) * (Real.log x : ℂ))) fun i => ?_
  have h1 : HasDerivAt (fun z : ℂ => (a + b * z) * (Real.log (hA.eigenvalues i) : ℂ))
      (b * (Real.log (hA.eigenvalues i) : ℂ)) z₀ := by
    have := ((hasDerivAt_id z₀).const_mul b).const_add a
    simpa using this.mul_const (Real.log (hA.eigenvalues i) : ℂ)
  convert h1.cexp using 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `A^(it)` is unitary. -/
theorem star_mpow_I_mul (t : ℝ) : star (mpow hA (I * t)) * mpow hA (I * t) = 1 := by
  rw [star_mpow, mpow_mul_mpow, ← mpow_zero hA]
  congr 1
  simp

theorem mpow_I_mul_star (t : ℝ) : mpow hA (I * t) * star (mpow hA (I * t)) = 1 := by
  rw [star_mpow, mpow_mul_mpow, ← mpow_zero hA]
  congr 1
  simp

end

end Unification.GlobalMarkov
