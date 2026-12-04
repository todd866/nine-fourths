import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Quaternion
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quaternion frame on `S³`

Stage 0 of `turbulence-ninefourths/docs/S3_MODEL_PLAN.md`.

`UnitQuat` is the group of norm-one quaternions on `S³`.
The left-invariant frame is right multiplication by `i, j, k`.
`spinAct (g, h)` is `q ↦ g * q * star h`, a monoid homomorphism into `ℍ ≃ₗ[ℝ] ℍ`.
Its kernel on the sphere is `{(1, 1), (−1, −1)}`, and the matrix in the basis `1, i, j, k`
lands in `SO(4)`. Left multiplication fixes each frame field. Right multiplication pushes
`E ξ` to `E (h ξ star h)` on the imaginary 3-space, the adjoint representation of dimension 3
(doubled spin 2: kernel `{±1}`).

The coordinate isometry `ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)` is Mathlib's
`Quaternion.linearIsometryEquivTuple`. This Mathlib pin has no constants `I, J, K`;
they are defined here.
-/

noncomputable section

namespace Unification.S3Model

open Module Quaternion
open scoped Quaternion Matrix RealInnerProductSpace

/-- The Mathlib coordinate isometry `ℍ ≃ₗᵢ[ℝ] ℝ⁴`. -/
abbrev toEuclidean : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple

/-- Basis `1, i, j, k`, in that order. -/
abbrev quatBasis : Basis (Fin 4) ℝ ℍ :=
  QuaternionAlgebra.basisOneIJK (-1 : ℝ) (0 : ℝ) (-1 : ℝ)

lemma repr_apply (q : ℍ) (i : Fin 4) :
    quatBasis.repr q i = ![q.re, q.imI, q.imJ, q.imK] i :=
  congrFun (QuaternionAlgebra.coe_basisOneIJK_repr (-1 : ℝ) (0 : ℝ) (-1 : ℝ) q) i

/-- The norm-one quaternion subtype, representing `S³`. -/
abbrev UnitQuat : Type := {q : ℍ // normSq q = 1}

namespace UnitQuat

instance : Group UnitQuat where
  mul g h := ⟨g.1 * h.1, by rw [normSq.map_mul, g.2, h.2, mul_one]⟩
  mul_assoc g h k := Subtype.ext (mul_assoc _ _ _)
  one := ⟨1, normSq.map_one⟩
  one_mul g := Subtype.ext (one_mul _)
  mul_one g := Subtype.ext (mul_one _)
  inv g := ⟨star g.1, by rw [normSq_star, g.2]⟩
  inv_mul_cancel g := Subtype.ext <| by
    show star g.1 * g.1 = 1
    rw [star_mul_self, g.2, coe_one]

@[simp] lemma val_one : (1 : UnitQuat).1 = 1 := rfl

@[simp] lemma val_mul (g h : UnitQuat) : (g * h).1 = g.1 * h.1 := rfl

@[simp] lemma val_inv (g : UnitQuat) : (g⁻¹).1 = star g.1 := rfl

end UnitQuat

/-- Imaginary units. This pin of Mathlib does not name them. -/
def I : ℍ := ⟨0, 1, 0, 0⟩
def J : ℍ := ⟨0, 0, 1, 0⟩
def K : ℍ := ⟨0, 0, 0, 1⟩

def imagUnit : Fin 3 → ℍ
  | 0 => I
  | 1 => J
  | 2 => K

@[simp] lemma re_I : I.re = 0 := rfl
@[simp] lemma imI_I : I.imI = 1 := rfl
@[simp] lemma imJ_I : I.imJ = 0 := rfl
@[simp] lemma imK_I : I.imK = 0 := rfl
@[simp] lemma re_J : J.re = 0 := rfl
@[simp] lemma imI_J : J.imI = 0 := rfl
@[simp] lemma imJ_J : J.imJ = 1 := rfl
@[simp] lemma imK_J : J.imK = 0 := rfl
@[simp] lemma re_K : K.re = 0 := rfl
@[simp] lemma imI_K : K.imI = 0 := rfl
@[simp] lemma imJ_K : K.imJ = 0 := rfl
@[simp] lemma imK_K : K.imK = 1 := rfl

lemma normSq_I : normSq I = 1 := by simp [I, normSq_def']
lemma normSq_J : normSq J = 1 := by simp [J, normSq_def']
lemma normSq_K : normSq K = 1 := by simp [K, normSq_def']

lemma normSq_imagUnit (i : Fin 3) : normSq (imagUnit i) = 1 := by
  fin_cases i <;> simp [imagUnit, normSq_I, normSq_J, normSq_K]

lemma re_imagUnit (i : Fin 3) : (imagUnit i).re = 0 := by
  fin_cases i <;> simp [imagUnit]

/-- Right multiplication by a fixed quaternion. -/
def rightMul (a : ℍ) : ℍ →ₗ[ℝ] ℍ where
  toFun q := q * a
  map_add' q q' := add_mul q q' a
  map_smul' r q := Algebra.smul_mul_assoc r q a

/-- Left multiplication by a fixed quaternion. -/
def leftMul (a : ℍ) : ℍ →ₗ[ℝ] ℍ where
  toFun q := a * q
  map_add' := mul_add a
  map_smul' r q := Algebra.mul_smul_comm r a q

@[simp] lemma rightMul_apply (a q : ℍ) : rightMul a q = q * a := rfl
@[simp] lemma leftMul_apply (a q : ℍ) : leftMul a q = a * q := rfl

def leftMulEquiv (g : UnitQuat) : ℍ ≃ₗ[ℝ] ℍ :=
  LinearEquiv.ofLinearMap (leftMul g.1) (leftMul (star g.1))
    (LinearMap.ext fun q => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, leftMul_apply]
      rw [← mul_assoc, self_mul_star, g.2, coe_one, one_mul])
    (LinearMap.ext fun q => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, leftMul_apply]
      rw [← mul_assoc, star_mul_self, g.2, coe_one, one_mul])

def rightMulEquiv (h : UnitQuat) : ℍ ≃ₗ[ℝ] ℍ :=
  LinearEquiv.ofLinearMap (rightMul (star h.1)) (rightMul h.1)
    (LinearMap.ext fun q => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rightMul_apply]
      rw [mul_assoc, self_mul_star, h.2, coe_one, mul_one])
    (LinearMap.ext fun q => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rightMul_apply]
      rw [mul_assoc, star_mul_self, h.2, coe_one, mul_one])

/-- Underlying map of `spinAct`, before the monoid-homomorphism proofs. -/
def spinToFun (gh : UnitQuat × UnitQuat) : ℍ ≃ₗ[ℝ] ℍ :=
  (rightMulEquiv gh.2).trans (leftMulEquiv gh.1)

lemma spinToFun_apply (p : UnitQuat × UnitQuat) (q : ℍ) :
    spinToFun p q = p.1.1 * q * star p.2.1 := by
  change leftMul p.1.1 (rightMul (star p.2.1) q) = _
  simp [leftMul_apply, rightMul_apply, mul_assoc]

/-- `(g, h) • q = g * q * star h`. -/
def spinAct : UnitQuat × UnitQuat →* (ℍ ≃ₗ[ℝ] ℍ) where
  toFun := spinToFun
  map_one' := by
    apply DFunLike.ext
    intro q
    rw [spinToFun_apply]
    simp
  map_mul' a b := by
    apply DFunLike.ext
    intro q
    rw [LinearEquiv.mul_apply, spinToFun_apply, spinToFun_apply, spinToFun_apply]
    simp [UnitQuat.val_mul, star_mul, mul_assoc]

@[simp] lemma spinAct_apply (g h : UnitQuat) (q : ℍ) :
    spinAct (g, h) q = g.1 * q * star h.1 := by
  change spinToFun (g, h) q = _
  exact spinToFun_apply (g, h) q

/-- Left-invariant frame field: `(E i) q = q * imagUnit i`. -/
def E (i : Fin 3) (q : ℍ) : ℍ := q * imagUnit i

/-- `Re(q p star q) = ‖q‖² Re(p)`. -/
lemma re_conj_mul (q p : ℍ) : (q * p * star q).re = normSq q * p.re := by
  have hsum : (↑(2 * (q * p * star q).re) : ℍ) = ↑(2 * (normSq q * p.re)) := by
    calc
      (↑(2 * (q * p * star q).re) : ℍ)
          = q * p * star q + star (q * p * star q) := (self_add_star' _).symm
      _ = q * p * star q + q * star p * star q := by
          rw [show star (q * p * star q) = q * star p * star q by
            simp [star_mul, star_star, mul_assoc]]
      _ = (q * p + q * star p) * star q := by rw [← add_mul]
      _ = (q * (p + star p)) * star q := by rw [← mul_add]
      _ = q * ↑(2 * p.re) * star q := by rw [self_add_star']
      _ = ↑(2 * p.re) * (q * star q) := by rw [← coe_commutes, mul_assoc]
      _ = ↑(2 * p.re) * ↑(normSq q) := by rw [self_mul_star]
      _ = ↑((2 * p.re) * normSq q) := by rw [← coe_mul]
      _ = ↑(2 * (normSq q * p.re)) := by congr 1; ring
  exact mul_left_cancel₀ two_ne_zero (coe_injective hsum)

/-- Each frame field is orthogonal to the radius, at every point. -/
theorem tangent_E (i : Fin 3) (q : ℍ) : ((E i q) * star q).re = 0 := by
  rw [E, re_conj_mul, re_imagUnit, mul_zero]

lemma imag_inner (i j : Fin 3) :
    (imagUnit i * star (imagUnit j)).re = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [imagUnit]

/-- Left multiplication by `q` scales the inner products of the imaginary basis vectors
by `normSq q`. -/
theorem orthonormal_E (i j : Fin 3) (q : ℍ) :
    ((E i q) * star (E j q)).re = (if i = j then (1 : ℝ) else 0) * normSq q := by
  have hprod : (E i q) * star (E j q) =
      q * (imagUnit i * star (imagUnit j)) * star q := by
    simp [E, star_mul, mul_assoc]
  rw [hprod, re_conj_mul, imag_inner, mul_comm]

/-- Left multiplication fixes every frame field. -/
theorem left_fixes_frame (g : UnitQuat) (i : Fin 3) (q : ℍ) :
    E i (g.1 * q) = g.1 * E i q := by
  simp [E, mul_assoc]

/-- Push-forward of `E i` by right multiplication `q ↦ q * star h` is right multiplication
by the conjugate `h * imagUnit i * star h`. -/
theorem right_acts_by_adjoint (h : UnitQuat) (i : Fin 3) (q : ℍ) :
    spinAct (1, h) (E i ((spinAct (1, h))⁻¹ q)) = q * (h.1 * imagUnit i * star h.1) := by
  have hinv : (spinAct (1, h))⁻¹ q = q * h.1 := by
    rw [(map_inv spinAct (1, h)).symm]
    change spinToFun ((1, h)⁻¹) q = q * h.1
    rw [spinToFun_apply]
    simp [UnitQuat.val_one, UnitQuat.val_inv, star_star]
  rw [hinv, spinAct_apply, E, UnitQuat.val_one, one_mul]
  simp [mul_assoc]

lemma basis_one : quatBasis 0 = 1 := by
  apply quatBasis.repr.injective
  ext k
  fin_cases k <;> simp [repr_apply]

lemma basis_I : quatBasis 1 = I := by
  apply quatBasis.repr.injective
  ext k
  fin_cases k <;> simp [repr_apply, I]

lemma basis_J : quatBasis 2 = J := by
  apply quatBasis.repr.injective
  ext k
  fin_cases k <;> simp [repr_apply, J]

lemma basis_K : quatBasis 3 = K := by
  apply quatBasis.repr.injective
  ext k
  fin_cases k <;> simp [repr_apply, K]

lemma imagUnit_basis (i : Fin 3) : imagUnit i = quatBasis i.succ := by
  fin_cases i <;> simp [imagUnit, basis_I, basis_J, basis_K]

lemma imagUnit_eq_basis : imagUnit = fun i : Fin 3 => quatBasis i.succ := by
  funext i
  exact imagUnit_basis i

lemma linearIndependent_imag : LinearIndependent ℝ imagUnit := by
  rw [imagUnit_eq_basis]
  exact quatBasis.linearIndependent.comp Fin.succ (Fin.succ_injective _)

/-- The frame span is 3-dimensional. Doubled spin 2 has dimension `2 + 1 = 3`. -/
theorem finrank_frame : Module.finrank ℝ (Submodule.span ℝ (Set.range imagUnit)) = 3 := by
  rw [finrank_span_eq_card linearIndependent_imag, Fintype.card_fin]

lemma pure_eq_coords (q : ℍ) (hq : q.re = 0) :
    q = q.imI • I + q.imJ • J + q.imK • K := by
  ext
  · simp [hq]
  · simp
  · simp
  · simp

lemma pure_mem_span (q : ℍ) (hq : q.re = 0) :
    q ∈ Submodule.span ℝ (Set.range imagUnit) := by
  rw [pure_eq_coords q hq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

/-- Conjugates of the frame stay in the imaginary span. -/
theorem adjoint_mem_span (h : UnitQuat) (i : Fin 3) :
    h.1 * imagUnit i * star h.1 ∈ Submodule.span ℝ (Set.range imagUnit) := by
  apply pure_mem_span
  rw [re_conj_mul, re_imagUnit, mul_zero]

lemma commute_I_components (g : ℍ) (hg : g * I = I * g) : g.imJ = 0 ∧ g.imK = 0 := by
  have hJ := congrArg (fun q : ℍ => q.imJ) hg
  have hK := congrArg (fun q : ℍ => q.imK) hg
  simp only [imJ_mul, imK_mul, re_I, imI_I, imJ_I, imK_I] at hJ hK
  constructor <;> linarith

/-- Commutation with `J` kills the `i` coordinate. The `k` component of `g * J = J * g`
is `g.imI = -g.imI`. -/
lemma commute_J_component (g : ℍ) (hg : g * J = J * g) : g.imI = 0 := by
  have hK := congrArg (fun q : ℍ => q.imK) hg
  simp only [imK_mul, re_J, imI_J, imJ_J, imK_J] at hK
  linarith

lemma commutes_basis_real (g : ℍ) (hI : g * I = I * g) (hJ : g * J = J * g) :
    g = ↑g.re := by
  obtain ⟨hJ0, hK0⟩ := commute_I_components g hI
  have hI0 := commute_J_component g hJ
  apply Quaternion.ext
  · rfl
  · simpa using hI0
  · simpa using hJ0
  · simpa using hK0

/-- A unit quaternion that fixes `i` and `j` under conjugation is `±1`. -/
lemma adjoint_fixes_frame (h : UnitQuat)
    (hI : h.1 * I * star h.1 = I) (hJ : h.1 * J * star h.1 = J) :
    h.1 = 1 ∨ h.1 = -1 := by
  have hcI : h.1 * I = I * h.1 := by
    have := congrArg (· * h.1) hI
    simpa [mul_assoc, star_mul_self, h.2] using this
  have hcJ : h.1 * J = J * h.1 := by
    have := congrArg (· * h.1) hJ
    simpa [mul_assoc, star_mul_self, h.2] using this
  have hreal := commutes_basis_real h.1 hcI hcJ
  have hsq : h.1.re ^ 2 = 1 := by
    have := h.2
    rw [hreal, normSq_coe] at this
    simpa [sq] using this
  rcases sq_eq_one_iff.mp hsq with hr | hr
  · left
    rw [hreal, hr, coe_one]
  · right
    rw [hreal, hr]
    simp

/-- Kernel of the action on the sphere. -/
theorem spinAct_ker (g h : UnitQuat) :
    (∀ q : ℍ, normSq q = 1 → spinAct (g, h) q = q) ↔
      (g.1 = 1 ∧ h.1 = 1) ∨ (g.1 = -1 ∧ h.1 = -1) := by
  constructor
  · intro hfix
    have hone : g.1 * star h.1 = 1 := by
      simpa [spinAct_apply] using hfix 1 normSq.map_one
    have hgh : g.1 = h.1 := by
      have := congrArg (· * h.1) hone
      simpa [mul_assoc, star_mul_self, h.2] using this
    have hIconj : g.1 * I * star g.1 = I := by
      simpa [spinAct_apply, hgh] using hfix I normSq_I
    have hJconj : g.1 * J * star g.1 = J := by
      simpa [spinAct_apply, hgh] using hfix J normSq_J
    rcases adjoint_fixes_frame g hIconj hJconj with hg | hg
    · exact Or.inl ⟨hg, hgh.symm.trans hg⟩
    · exact Or.inr ⟨hg, hgh.symm.trans hg⟩
  · rintro (⟨hg, hh⟩ | ⟨hg, hh⟩) q hq
    · simp [spinAct_apply, hg, hh]
    · simp [spinAct_apply, hg, hh, star_neg, neg_mul, mul_neg, neg_neg]

/-! ### Matrix in the basis `1, i, j, k`, landing in `SO(4)` -/

def spinLinear (g h : ℍ) : ℍ →ₗ[ℝ] ℍ := (leftMul g).comp (rightMul (star h))

@[simp] lemma spinLinear_apply (g h q : ℍ) : spinLinear g h q = g * q * star h := by
  simp [spinLinear, mul_assoc]

def spinMatrixOf (g h : ℍ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix quatBasis quatBasis (spinLinear g h)

def spinMatrix (g h : UnitQuat) : Matrix (Fin 4) (Fin 4) ℝ :=
  spinMatrixOf g.1 h.1

lemma spinMatrix_eq_toMatrix (g h : UnitQuat) :
    spinMatrix g h =
      LinearMap.toMatrix quatBasis quatBasis (spinAct (g, h)).toLinearMap := by
  change LinearMap.toMatrix quatBasis quatBasis (spinLinear g.1 h.1) = _
  apply congrArg (LinearMap.toMatrix quatBasis quatBasis)
  apply LinearMap.ext
  intro q
  simp [spinLinear_apply, spinAct_apply]

/-- Coordinates of `quatBasis` agree with the Mathlib Euclidean isometry. -/
lemma repr_eq_lp (q : ℍ) (i : Fin 4) : quatBasis.repr q i = toEuclidean q i := by
  rw [repr_apply, Quaternion.linearIsometryEquivTuple_apply]

lemma coord_dot (a b : ℍ) :
    (∑ k : Fin 4, quatBasis.repr a k * quatBasis.repr b k) = (a * star b).re := by
  simp_rw [repr_eq_lp]
  calc
    ∑ k : Fin 4, toEuclidean a k * toEuclidean b k
        = ∑ k : Fin 4, ⟪toEuclidean a k, toEuclidean b k⟫ := by
          simp [RCLike.inner_apply, mul_comm]
    _ = ⟪toEuclidean a, toEuclidean b⟫ := by
          rw [PiLp.inner_apply]
    _ = ⟪a, b⟫ := toEuclidean.inner_map_map a b
    _ = (a * star b).re := inner_def a b

lemma basis_coord_dot (i j : Fin 4) :
    (∑ k : Fin 4, quatBasis.repr (quatBasis i) k * quatBasis.repr (quatBasis j) k) =
      if i = j then (1 : ℝ) else 0 := by
  have hr : ∀ (a k : Fin 4), quatBasis.repr (quatBasis a) k =
      if k = a then (1 : ℝ) else 0 := by
    intro a k
    simpa [eq_comm] using
      (Basis.repr_self_apply (b := quatBasis) (i := a) (j := k))
  simp_rw [hr]
  by_cases hij : i = j
  · subst hij
    simp [Finset.mem_univ]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · simp [hk, hij]
    · simp [hk]

lemma gram_one (T : ℍ →ₗ[ℝ] ℍ)
    (hT : ∀ a b, (T a * star (T b)).re = (a * star b).re) :
    (LinearMap.toMatrix quatBasis quatBasis T)ᵀ *
        LinearMap.toMatrix quatBasis quatBasis T = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  rw [Matrix.one_apply, coord_dot, hT, ← coord_dot, basis_coord_dot]

lemma spin_preserves_re (g h a b : ℍ) (hg : normSq g = 1) (hh : normSq h = 1) :
    ((g * a * star h) * star (g * b * star h)).re = (a * star b).re := by
  have hstar : star (g * b * star h) = h * star b * star g := by
    calc
      star (g * b * star h) = star (star h) * star (g * b) := by
        simp [star_mul, mul_assoc]
      _ = h * (star b * star g) := by simp [star_star, star_mul]
      _ = h * star b * star g := by simp [mul_assoc]
  rw [hstar]
  have hassoc :
      (g * a * star h) * (h * star b * star g) = g * (a * star b) * star g := by
    calc
      (g * a * star h) * (h * star b * star g)
          = g * a * (star h * h) * star b * star g := by simp [mul_assoc]
      _ = g * a * ↑(normSq h) * star b * star g := by rw [star_mul_self]
      _ = g * a * star b * star g := by rw [hh, coe_one, mul_one]
      _ = g * (a * star b) * star g := by simp [mul_assoc]
  rw [hassoc, re_conj_mul, hg, one_mul]

def sphereSet : Set ℍ := {q | normSq q = 1}

lemma sphereSet_eq_sphere : sphereSet = Metric.sphere (0 : ℍ) 1 := by
  ext q
  simp only [sphereSet, Set.mem_ofPred, Metric.mem_sphere, dist_eq_norm, sub_zero]
  rw [normSq_eq_norm_mul_self]
  constructor
  · intro h
    have hsq : ‖q‖ ^ 2 = 1 := by simpa [sq] using h
    rcases sq_eq_one_iff.mp hsq with hr | hr
    · exact hr
    · have := norm_nonneg q
      linarith
  · intro h
    simp [h]

lemma isPathConnected_sphereSet : IsPathConnected sphereSet := by
  rw [sphereSet_eq_sphere]
  refine isPathConnected_sphere ?_ (0 : ℍ) (by norm_num)
  rw [Quaternion.rank_eq_four]
  norm_num

lemma continuous_repr (i : Fin 4) : Continuous fun q : ℍ => quatBasis.repr q i := by
  have hfun : (fun q : ℍ => quatBasis.repr q i) = fun q : ℍ => quatBasis.equivFun q i := by
    ext q
    exact congrFun (Basis.equivFun_apply quatBasis q) i
  rw [hfun]
  exact (continuous_apply i).comp quatBasis.equivFun.toLinearMap.continuous_of_finiteDimensional

/-- Real-linear conjugation. Star fixes `ℝ`, so this is `ℝ`-linear, hence continuous. -/
def conjLinear : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' r q := by
    rw [Algebra.smul_def, Algebra.smul_def, star_mul, algebraMap_def, star_coe]
    exact (coe_commutes r (star q)).symm

lemma continuous_spinMatrixOf : Continuous fun p : ℍ × ℍ => spinMatrixOf p.1 p.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hentry : (fun p : ℍ × ℍ => spinMatrixOf p.1 p.2 i j) =
      fun p => quatBasis.repr (p.1 * (quatBasis j * star p.2)) i := by
    ext p
    simp [spinMatrixOf, LinearMap.toMatrix_apply, spinLinear_apply, mul_assoc]
  rw [hentry]
  exact (continuous_repr i).comp
    (continuous_fst.mul
      (continuous_const.mul (conjLinear.continuous_of_finiteDimensional.comp continuous_snd)))

lemma continuous_det_spin : Continuous fun p : ℍ × ℍ => (spinMatrixOf p.1 p.2).det :=
  continuous_spinMatrixOf.matrix_det

lemma gram_spin (g h : ℍ) (hg : normSq g = 1) (hh : normSq h = 1) :
    (spinMatrixOf g h)ᵀ * spinMatrixOf g h = 1 := by
  simpa [spinMatrixOf] using
    gram_one (spinLinear g h) fun a b => by
      simpa [spinLinear_apply] using spin_preserves_re g h a b hg hh

/-- `SO(4)`. -/
abbrev G := Matrix.specialOrthogonalGroup (Fin 4) ℝ

lemma det_spin_one : (spinMatrixOf (1 : ℍ) 1).det = 1 := by
  have hid : spinLinear (1 : ℍ) 1 = LinearMap.id :=
    LinearMap.ext fun q => by simp [spinLinear_apply]
  simp [spinMatrixOf, hid, Matrix.det_one]

lemma det_sq_of_orthogonal {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * A = 1) : A.det = 1 ∨ A.det = -1 := by
  have hdet : A.det ^ 2 = 1 := by
    have := congrArg Matrix.det hA
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, sq] using this
  exact sq_eq_one_iff.mp hdet

/-- On unit quaternions the spin matrix has determinant `1`. The sphere is path-connected,
the determinant is continuous, and an orthogonal matrix has determinant `±1`. A value `-1`
would force `0` into the image by the intermediate-value property of a preconnected subset
of `ℝ`. -/
lemma det_spinMatrix_sphere (g h : ℍ) (hg : normSq g = 1) (hh : normSq h = 1) :
    (spinMatrixOf g h).det = 1 := by
  let f : ℍ × ℍ → ℝ := fun p => (spinMatrixOf p.1 p.2).det
  let S := sphereSet ×ˢ sphereSet
  have hS : IsPathConnected S := isPathConnected_sphereSet.prod isPathConnected_sphereSet
  have hf : Continuous f := continuous_det_spin
  have him : IsPathConnected (f '' S) := hS.image hf
  have hmem (g' h' : ℍ) (hg' : normSq g' = 1) (hh' : normSq h' = 1) :
      (g', h') ∈ S := by
    rw [Set.mem_prod]
    exact ⟨by simpa [sphereSet] using hg', by simpa [sphereSet] using hh'⟩
  have hsub : f '' S ⊆ ({1, -1} : Set ℝ) := by
    rintro y ⟨⟨g', h'⟩, hgS, rfl⟩
    rw [Set.mem_prod] at hgS
    have horth := gram_spin g' h' (by simpa [sphereSet] using hgS.1)
      (by simpa [sphereSet] using hgS.2)
    have hd := det_sq_of_orthogonal horth
    simpa [f, Set.mem_insert_iff, Set.mem_singleton_iff] using hd
  have hone : (1 : ℝ) ∈ f '' S := by
    refine ⟨(1, 1), hmem 1 1 normSq.map_one normSq.map_one, ?_⟩
    simpa [f] using det_spin_one
  by_cases hneg : (-1 : ℝ) ∈ f '' S
  · exfalso
    have hpre : IsPreconnected (f '' S) := him.isConnected.isPreconnected
    have hI : Set.Icc (-1 : ℝ) 1 ⊆ f '' S := hpre.Icc_subset hneg hone
    have h0 : (0 : ℝ) ∈ f '' S := hI ⟨by norm_num, by norm_num⟩
    have h0s : (0 : ℝ) ∈ ({1, -1} : Set ℝ) := hsub h0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0s
    rcases h0s with h | h <;> linarith
  · have hy : f (g, h) ∈ f '' S := ⟨(g, h), hmem g h hg hh, rfl⟩
    have hymem : f (g, h) ∈ ({1, -1} : Set ℝ) := hsub hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hymem
    rcases hymem with h1 | hm1
    · exact h1
    · exact absurd (hm1 ▸ hy) hneg

theorem spinAct_mem_SO4 (g h : UnitQuat) : spinMatrix g h ∈ G := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, det_spinMatrix_sphere g.1 h.1 g.2 h.2⟩
  rw [Matrix.mem_orthogonalGroup_iff']
  exact gram_spin g.1 h.1 g.2 h.2

#print axioms tangent_E
#print axioms orthonormal_E
#print axioms left_fixes_frame
#print axioms right_acts_by_adjoint
#print axioms spinAct_ker
#print axioms finrank_frame
#print axioms spinAct_mem_SO4
#print axioms adjoint_mem_span

end Unification.S3Model
end
