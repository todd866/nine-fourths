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

/-! ### Exponential families `exp(z e(A))` and complex powers -/

/-- `exp(z · e(A)) = U diag(exp(z e(λᵢ))) Uᴴ` for a real function `e` of the eigenvalues. -/
def epow (e : ℝ → ℝ) (z : ℂ) : Matrix n n ℂ := hfun hA (fun x => cexp (z * (e x : ℂ)))

/-- `e(A) = U diag(e(λᵢ)) Uᴴ`, the generator of `epow`. -/
def egen (e : ℝ → ℝ) : Matrix n n ℂ := hfun hA (fun x => (e x : ℂ))

theorem epow_mul_epow (e : ℝ → ℝ) (a b : ℂ) : epow hA e a * epow hA e b = epow hA e (a + b) := by
  unfold epow
  rw [hfun_mul]
  congr 1
  funext x
  simp only [Pi.mul_apply, ← Complex.exp_add, add_mul]

theorem epow_zero (e : ℝ → ℝ) : epow hA e 0 = 1 := by
  unfold epow
  simp only [zero_mul, Complex.exp_zero]
  exact hfun_one hA

theorem star_epow (e : ℝ → ℝ) (z : ℂ) : star (epow hA e z) = epow hA e (starRingEnd ℂ z) := by
  unfold epow
  rw [hfun_star]
  congr 1
  funext x
  rw [star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem epow_conjTranspose (e : ℝ → ℝ) (z : ℂ) : (epow hA e z)ᴴ = epow hA e (starRingEnd ℂ z) :=
  star_epow hA e z

/-- Real exponents give self-adjoint operators. -/
theorem epow_ofReal_conjTranspose (e : ℝ → ℝ) (r : ℝ) : (epow hA e r)ᴴ = epow hA e r := by
  rw [epow_conjTranspose, Complex.conj_ofReal]

theorem trace_epow (e : ℝ → ℝ) (z : ℂ) :
    (epow hA e z).trace = ∑ i, cexp (z * e (hA.eigenvalues i)) :=
  trace_hfun hA _

theorem egen_mul_epow (e : ℝ → ℝ) (z : ℂ) :
    egen hA e * epow hA e z = hfun hA (fun x => (e x : ℂ) * cexp (z * (e x : ℂ))) := by
  unfold egen epow; rw [hfun_mul]; rfl

/-- `d/dz exp((a + b z) e(A)) = b · e(A) · exp((a + b z₀) e(A))`. -/
theorem hasDerivAt_epow_affine (e : ℝ → ℝ) (a b z₀ : ℂ) :
    HasDerivAt (fun z => epow hA e (a + b * z)) (b • (egen hA e * epow hA e (a + b * z₀))) z₀ := by
  rw [egen_mul_epow, ← hfun_smul]
  unfold epow
  refine hasDerivAt_hfun hA (G := fun z x => cexp ((a + b * z) * (e x : ℂ))) fun i => ?_
  have h1 : HasDerivAt (fun z : ℂ => (a + b * z) * (e (hA.eigenvalues i) : ℂ))
      (b * (e (hA.eigenvalues i) : ℂ)) z₀ := by
    have := ((hasDerivAt_id z₀).const_mul b).const_add a
    simpa using this.mul_const (e (hA.eigenvalues i) : ℂ)
  convert h1.cexp using 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Imaginary exponents give unitaries. -/
theorem star_epow_I_mul (e : ℝ → ℝ) (t : ℝ) :
    star (epow hA e (I * t)) * epow hA e (I * t) = 1 := by
  rw [star_epow, epow_mul_epow, ← epow_zero hA e]
  congr 1
  simp

theorem epow_I_mul_star (e : ℝ → ℝ) (t : ℝ) :
    epow hA e (I * t) * star (epow hA e (I * t)) = 1 := by
  rw [star_epow, epow_mul_epow, ← epow_zero hA e]
  congr 1
  simp

/-- `A ^ z = U diag(exp(z log λᵢ)) Uᴴ`. For positive definite `A` this is the usual power. -/
abbrev mpow (z : ℂ) : Matrix n n ℂ := epow hA Real.log z

/-- `log A = U diag(log λᵢ) Uᴴ`. -/
abbrev mlog : Matrix n n ℂ := egen hA Real.log

theorem mpow_mul_mpow (a b : ℂ) : mpow hA a * mpow hA b = mpow hA (a + b) :=
  epow_mul_epow hA _ a b

theorem mpow_zero : mpow hA 0 = 1 := epow_zero hA _

theorem mpow_one (hpos : ∀ i, 0 < hA.eigenvalues i) : mpow hA 1 = A := by
  unfold mpow epow
  refine (hfun_congr hA (h := fun x => (x : ℂ)) fun i => ?_).trans (hfun_id hA)
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (hpos i)]

theorem mpow_conjTranspose (z : ℂ) : (mpow hA z)ᴴ = mpow hA (starRingEnd ℂ z) :=
  epow_conjTranspose hA _ z

theorem egen_affine (c d : ℝ) : egen hA (fun x => c * x + d) = (c : ℂ) • A + (d : ℂ) • 1 := by
  unfold egen
  have : (fun x : ℝ => ((c * x + d : ℝ) : ℂ)) =
      (c : ℂ) • (fun x : ℝ => (x : ℂ)) + (fun _ : ℝ => (d : ℂ)) := by
    funext x; simp
  rw [this, hfun_add, hfun_smul, hfun_id, hfun_const]

theorem trace_mlog_mul_self :
    (mlog hA * A).trace = ∑ i, ((hA.eigenvalues i * Real.log (hA.eigenvalues i) : ℝ) : ℂ) := by
  have h : mlog hA * A = mlog hA * hfun hA (fun x => (x : ℂ)) := by rw [hfun_id]
  rw [h]
  unfold mlog egen
  rw [hfun_mul, trace_hfun]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

end

end Unification.GlobalMarkov
