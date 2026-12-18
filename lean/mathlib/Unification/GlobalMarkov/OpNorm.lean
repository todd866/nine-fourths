import Mathlib.Analysis.CStarAlgebra.Matrix
import Unification.GlobalMarkov.Tripartite

/-!
# Operator and Hilbert–Schmidt norms on the tripartite system

The operator norm is Mathlib's `ℓ²` operator norm on matrices
(`Matrix.Norms.L2Operator`). We bound it through the squared Euclidean norm
`sqNorm v = ∑ ‖vᵢ‖²` and show that the lifts `L ⊗ 1` and `1 ⊗ R` do not increase it.
The Hilbert–Schmidt norm `hsNorm X = (∑ ‖Xᵢⱼ‖²)^{1/2}` obeys Cauchy–Schwarz for the
trace pairing and `‖X M‖₂ ≤ ‖X‖₂ ‖M‖`.
-/

namespace Unification.GlobalMarkov

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Squared Euclidean norm of a vector. -/
def sqNorm (v : n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem sqNorm_nonneg (v : n → ℂ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqNorm_eq (v : n → ℂ) : ‖(EuclideanSpace.equiv n ℂ).symm v‖ ^ 2 = sqNorm v := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem mulVec_sqNorm_le (M : Matrix m n ℂ) (v : n → ℂ) :
    sqNorm (M *ᵥ v) ≤ ‖M‖ ^ 2 * sqNorm v := by
  have h := M.l2_opNorm_mulVec ((EuclideanSpace.equiv n ℂ).symm v)
  rw [← sqNorm_eq, ← sqNorm_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem opNorm_le_of_sqNorm {M : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, sqNorm (M *ᵥ v) ≤ c ^ 2 * sqNorm v) : ‖M‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have key : ‖((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x‖ ^ 2 ≤
      (c * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [sqNorm, toLpLin_apply] using h (WithLp.ofLp x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key

theorem one_le_opNorm_one [Nonempty n] : 1 ≤ ‖(1 : Matrix n n ℂ)‖ := by
  exact (norm_one (α := Matrix n n ℂ)).ge

theorem opNorm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 :=
  opNorm_le_of_sqNorm zero_le_one fun v => by simp

theorem opNorm_one [Nonempty n] : ‖(1 : Matrix n n ℂ)‖ = 1 :=
  le_antisymm opNorm_one_le one_le_opNorm_one

/-- An isometry (`Uᴴ U = 1`) has operator norm at most one. -/
theorem opNorm_le_one_of_isometry {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  nlinarith [norm_nonneg U, opNorm_one_le (n := n)]

/-- A unitary (`Uᴴ U = 1`, nonempty index) has operator norm one. -/
theorem opNorm_eq_one_of_isometry [Nonempty n] {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    ‖U‖ = 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [hU, opNorm_one] at h
  nlinarith [norm_nonneg U, opNorm_le_one_of_isometry hU]

/-! ### The lifts do not increase the operator norm -/

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem liftBC_mulVec (R : Matrix (B × C) (B × C) ℂ) (v : A × B × C → ℂ) (a : A) (q : B × C) :
    (liftBC A R *ᵥ v) (a, q) = (R *ᵥ fun q' => v (a, q')) q := by
  simp only [mulVec, dotProduct, liftBC_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem liftAB_mulVec (L : Matrix (A × B) (A × B) ℂ) (v : A × B × C → ℂ) (a : A) (b : B) (c : C) :
    (liftAB C L *ᵥ v) (a, b, c) = (L *ᵥ fun p => v (p.1, p.2, c)) (a, b) := by
  simp only [mulVec, dotProduct, liftAB_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem opNorm_liftBC_le (R : Matrix (B × C) (B × C) ℂ) : ‖liftBC A R‖ ≤ ‖R‖ := by
  refine opNorm_le_of_sqNorm (norm_nonneg _) fun v => ?_
  have h1 : sqNorm (liftBC A R *ᵥ v) = ∑ a, sqNorm (R *ᵥ fun q => v (a, q)) := by
    simp only [sqNorm, Fintype.sum_prod_type (f := fun x : A × B × C => ‖(liftBC A R *ᵥ v) x‖ ^ 2)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by rw [liftBC_mulVec]
  have h2 : sqNorm v = ∑ a, sqNorm fun q : B × C => v (a, q) := by
    simp only [sqNorm]
    rw [Fintype.sum_prod_type (f := fun x : A × B × C => ‖v x‖ ^ 2)]
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mulVec_sqNorm_le R _

theorem opNorm_liftAB_le (L : Matrix (A × B) (A × B) ℂ) : ‖liftAB C L‖ ≤ ‖L‖ := by
  refine opNorm_le_of_sqNorm (norm_nonneg _) fun v => ?_
  have hsplit : ∀ w : A × B × C → ℂ,
      sqNorm w = ∑ c, sqNorm fun p : A × B => w (p.1, p.2, c) := by
    intro w
    simp only [sqNorm]
    rw [Fintype.sum_equiv (assocAB (A := A) (B := B) (C := C)) (fun x => ‖w x‖ ^ 2)
      (fun y : (A × B) × C => ‖w (y.1.1, y.1.2, y.2)‖ ^ 2) (fun x => rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsplit, hsplit v, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have : (fun p : A × B => (liftAB C L *ᵥ v) (p.1, p.2, c)) = L *ᵥ fun p => v (p.1, p.2, c) := by
    funext p; exact liftAB_mulVec L v p.1 p.2 c
  rw [this]
  exact mulVec_sqNorm_le L _

/-! ### Hilbert–Schmidt norm -/

/-- `‖X‖₂² = ∑ᵢⱼ ‖Xᵢⱼ‖²`. -/
def hsSq (X : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

/-- Hilbert–Schmidt (Frobenius) norm. -/
def hsNorm (X : Matrix m n ℂ) : ℝ := Real.sqrt (hsSq X)

theorem hsSq_nonneg (X : Matrix m n ℂ) : 0 ≤ hsSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsNorm_nonneg (X : Matrix m n ℂ) : 0 ≤ hsNorm X := Real.sqrt_nonneg _

theorem hsNorm_sq (X : Matrix m n ℂ) : hsNorm X ^ 2 = hsSq X :=
  Real.sq_sqrt (hsSq_nonneg X)

theorem trace_conjTranspose_mul_self (X : Matrix m n ℂ) : (Xᴴ * X).trace = (hsSq X : ℂ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, hsSq, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
  rfl

theorem hsSq_conjTranspose (X : Matrix m n ℂ) : hsSq Xᴴ = hsSq X := by
  simp only [hsSq, conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem hsNorm_conjTranspose (X : Matrix m n ℂ) : hsNorm Xᴴ = hsNorm X := by
  rw [hsNorm, hsNorm, hsSq_conjTranspose]

/-- Cauchy–Schwarz for the trace pairing: `|Tr(X Y)| ≤ ‖X‖₂ ‖Y‖₂`. -/
theorem norm_trace_mul_le (X : Matrix m n ℂ) (Y : Matrix n m ℂ) :
    ‖(X * Y).trace‖ ≤ hsNorm X * hsNorm Y := by
  have h1 : ‖(X * Y).trace‖ ≤ ∑ p : m × n, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    simp only [trace, diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
  simp only [hsNorm, hsSq]
  congr 2
  · rw [Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem hsSq_mul_le_left (M : Matrix m m ℂ) (X : Matrix m n ℂ) :
    hsSq (M * X) ≤ ‖M‖ ^ 2 * hsSq X := by
  have hcol : ∀ Y : Matrix m n ℂ, hsSq Y = ∑ j, sqNorm fun i => Y i j := by
    intro Y; simp only [hsSq, sqNorm]; exact Finset.sum_comm
  rw [hcol, hcol, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have : (fun i => (M * X) i j) = M *ᵥ fun i => X i j := by
    funext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [this]
  exact mulVec_sqNorm_le M _

theorem hsSq_mul_le_right (X : Matrix m n ℂ) (M : Matrix n n ℂ) :
    hsSq (X * M) ≤ hsSq X * ‖M‖ ^ 2 := by
  rw [← hsSq_conjTranspose, conjTranspose_mul, ← hsSq_conjTranspose X, mul_comm,
    ← l2_opNorm_conjTranspose M]
  exact hsSq_mul_le_left _ _

theorem hsNorm_mul_le_left (M : Matrix m m ℂ) (X : Matrix m n ℂ) :
    hsNorm (M * X) ≤ ‖M‖ * hsNorm X := by
  rw [hsNorm, hsNorm, ← Real.sqrt_sq (norm_nonneg M), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (hsSq_mul_le_left M X)

theorem hsNorm_mul_le_right (X : Matrix m n ℂ) (M : Matrix n n ℂ) :
    hsNorm (X * M) ≤ hsNorm X * ‖M‖ := by
  rw [hsNorm, hsNorm, ← Real.sqrt_sq (norm_nonneg M), ← Real.sqrt_mul (hsSq_nonneg _)]
  exact Real.sqrt_le_sqrt (hsSq_mul_le_right X M)

/-- Hilbert–Schmidt norm is unchanged by an isometry on the left. -/
theorem hsSq_isometry_mul {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (X : Matrix m n ℂ) :
    hsSq (U * X) = hsSq X := by
  have h := trace_conjTranspose_mul_self (U * X)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
    trace_conjTranspose_mul_self] at h
  exact_mod_cast h.symm

end

end Unification.GlobalMarkov
