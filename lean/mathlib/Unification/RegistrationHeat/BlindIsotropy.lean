import Mathlib
import Unification.RegistrationHeat.LinkCrofton

/-!
# An exchange that records no direction counts areas as a metric does

Section AI. (Docstring completed below.)
-/

namespace Unification.RegistrationCore.BlindIsotropy

open Matrix MeasureTheory
open Unification.RegistrationCore.AreaMetric (gram areas_exist_iff)
open Unification.RegistrationCore.LinkCrofton

/-! ## 1. The classical theorem: a norm with a transitive symmetry set is Euclidean -/

section Classical

variable {n : ℕ}

/-- The quadratic form of the matrix `g`. -/
abbrev qf (g : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ g *ᵥ x

/-- What is used of a count function `N` on area vectors: continuous, absolutely homogeneous
(`N(c x) = |c| N(x)`), positive off zero. -/
structure CountFn (N : (Fin n → ℝ) → ℝ) : Prop where
  cont : Continuous N
  hom : ∀ (c : ℝ) (x : Fin n → ℝ), N (c • x) = |c| * N x
  pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < N x

variable {N : (Fin n → ℝ) → ℝ}

theorem qf_smul (g : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    qf g (c • x) = c ^ 2 * qf g x := by
  simp only [qf, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem CountFn.zero (hN : CountFn N) : N 0 = 0 := by
  simpa using hN.hom 0 0

theorem CountFn.nonneg (hN : CountFn N) (x : Fin n → ℝ) : 0 ≤ N x := by
  by_cases hx : x = 0
  · rw [hx, hN.zero]
  · exact (hN.pos x hx).le

/-- `x / N(x)` lies on the unit sphere of `N`. -/
theorem CountFn.normalize (hN : CountFn N) {x : Fin n → ℝ} (hx : x ≠ 0) :
    N ((N x)⁻¹ • x) = 1 := by
  have h := hN.pos x hx
  rw [hN.hom, abs_of_pos (inv_pos.2 h), inv_mul_cancel₀ h.ne']

/-- A symmetry of `N`: a matrix that leaves the count unchanged. -/
def Preserves (N : (Fin n → ℝ) → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, N (A *ᵥ x) = N x

/-- **THEOREM**. A symmetry of a count that is positive off zero is invertible. -/
theorem Preserves.det_ne_zero (hN : CountFn N) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Preserves N A) : A.det ≠ 0 := by
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    by_contra hne
    have h0 : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have := hA (x - y)
    rw [h0, hN.zero] at this
    exact (hN.pos _ (sub_ne_zero.2 hne)).ne' this.symm
  have := (Matrix.mulVec_injective_iff_isUnit).1 hinj
  exact ((isUnit_iff_isUnit_det A).1 this).ne_zero

/-- **THEOREM** (transitivity and an invariant form). If a set `G` of symmetries of `N` acts
transitively on the unit sphere `{N = 1}` and preserves a positive-definite form `P`, then `N²`
is a positive multiple of `P`'s quadratic form. -/
theorem quadratic_of_transitive (hN : CountFn N) (G : Set (Matrix (Fin n) (Fin n) ℝ))
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hGP : ∀ A ∈ G, ∀ x, qf P (A *ᵥ x) = qf P x)
    (htr : ∀ x y, N x = 1 → N y = 1 → ∃ A ∈ G, A *ᵥ x = y) :
    ∃ g : Matrix (Fin n) (Fin n) ℝ, g.PosDef ∧ ∀ x, N x ^ 2 = qf g x := by
  by_cases h1 : ∃ x₀, N x₀ = 1
  · obtain ⟨x₀, hx₀⟩ := h1
    have hx0ne : x₀ ≠ 0 := by
      rintro rfl; rw [hN.zero] at hx₀; exact zero_ne_one hx₀
    have hq0 : 0 < qf P x₀ := by simpa using hP.dotProduct_mulVec_pos hx0ne
    refine ⟨(qf P x₀)⁻¹ • P, hP.smul (inv_pos.2 hq0), fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [hN.zero]
    have hNx := hN.pos x hx
    obtain ⟨A, hA, hAy⟩ := htr x₀ _ hx₀ (hN.normalize hx)
    have key : qf P ((N x)⁻¹ • x) = qf P x₀ := by rw [← hAy, hGP A hA]
    rw [qf_smul] at key
    have hqx : 0 < qf P x := by simpa using hP.dotProduct_mulVec_pos hx
    show N x ^ 2 = x ⬝ᵥ ((qf P x₀)⁻¹ • P) *ᵥ x
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← key]
    have hq' : x ⬝ᵥ P *ᵥ x ≠ 0 := hqx.ne'
    field_simp
  · push Not at h1
    refine ⟨P, hP, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [hN.zero]
    · exact absurd (hN.normalize hx) (h1 _)

/-! ### Every count of this kind has an invariant positive-definite form (the Binet average) -/

/-- **THEOREM**. The count is bounded below by a multiple of the sup norm. -/
theorem CountFn.lower (hN : CountFn N) : ∃ a : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ ≤ N x := by
  by_cases hS : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty
  · obtain ⟨x₁, hx₁, hmin⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hS hN.cont.continuousOn
    have hx1 : x₁ ≠ 0 := by rintro rfl; simp at hx₁
    refine ⟨N x₁, hN.pos x₁ hx1, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [hN.zero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [norm_smul, hnx.ne']
      have h : N x₁ ≤ N (‖x‖⁻¹ • x) := hmin hmem
      rw [hN.hom, abs_of_pos (inv_pos.2 hnx)] at h
      rw [le_inv_mul_iff₀ hnx] at h
      linarith [mul_comm (N x₁) ‖x‖]
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [hN.zero]
    · exfalso; apply hS
      exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.2 hx).ne']⟩

/-- The unit ball of the count. -/
def unitBall (N : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) := {x | N x ≤ 1}

theorem unitBall_compact (hN : CountFn N) : IsCompact (unitBall N) := by
  obtain ⟨a, ha, hlow⟩ := hN.lower
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_le hN.cont continuous_const)
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := a⁻¹)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : N x ≤ 1 := hx
  calc ‖x‖ = a⁻¹ * (a * ‖x‖) := by field_simp
    _ ≤ a⁻¹ * 1 := by gcongr; linarith [hlow x]
    _ = a⁻¹ := mul_one _

theorem unitBall_measurable (hN : CountFn N) : MeasurableSet (unitBall N) :=
  (isClosed_le hN.cont continuous_const).measurableSet

theorem unitBall_volume_pos (hN : CountFn N) : 0 < volume (unitBall N) := by
  have hU : IsOpen {x : Fin n → ℝ | N x < 1} := isOpen_lt hN.cont continuous_const
  have h0 : (0 : Fin n → ℝ) ∈ {x | N x < 1} := by simp [hN.zero]
  exact (hU.measure_pos volume ⟨0, h0⟩).trans_le (measure_mono fun x (hx : N x < 1) => (le_of_lt hx : N x ≤ 1))

theorem unitBall_volume_real_pos (hN : CountFn N) : 0 < volume.real (unitBall N) :=
  ENNReal.toReal_pos (unitBall_volume_pos hN).ne' (unitBall_compact hN).measure_lt_top.ne

/-- **THEOREM** (change of variables on the unit ball). A symmetry of the count maps its unit ball
onto itself, and Lebesgue measure scales by `|det A|⁻¹`. -/
theorem setIntegral_comp (hN : CountFn N) {A : Matrix (Fin n) (Fin n) ℝ} (hA : Preserves N A)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    ∫ x in unitBall N, f (A *ᵥ x) = |A.det|⁻¹ * ∫ x in unitBall N, f x := by
  have hdet := hA.det_ne_zero hN
  have hB := unitBall_measurable hN
  have hpre : ∀ x, A *ᵥ x ∈ unitBall N ↔ x ∈ unitBall N := fun x => by
    simp only [unitBall, Set.mem_ofPred_eq, hA x]
  rw [← integral_indicator hB, ← integral_indicator hB]
  have hfun : (unitBall N).indicator (fun x => f (A *ᵥ x)) =
      fun x => (unitBall N).indicator f (toLin' A x) := by
    ext x
    have h := hpre x
    by_cases hx : x ∈ unitBall N
    · simp [Set.indicator, hx, h.2 hx]
    · simp [Set.indicator, hx, mt h.1 hx]
  rw [hfun, ← integral_map (toLin' A).continuous_of_finiteDimensional.measurable.aemeasurable
      ((hf.measurable.indicator hB).aestronglyMeasurable),
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]

/-- **THEOREM**. A symmetry of the count has `|det A| = 1`. -/
theorem Preserves.abs_det (hN : CountFn N) {A : Matrix (Fin n) (Fin n) ℝ} (hA : Preserves N A) :
    |A.det| = 1 := by
  have h := setIntegral_comp hN hA (fun _ => 1) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  have hv := unitBall_volume_real_pos hN
  have h1 : |A.det|⁻¹ = 1 := by
    have := mul_right_cancel₀ hv.ne' (h.symm.trans (one_mul _).symm)
    exact this
  rw [← inv_inv |A.det|, h1, inv_one]

/-- **THEOREM**. Integrals over the unit ball are unchanged by a symmetry. -/
theorem setIntegral_preserves (hN : CountFn N) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Preserves N A) (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    ∫ x in unitBall N, f (A *ᵥ x) = ∫ x in unitBall N, f x := by
  rw [setIntegral_comp hN hA f hf, hA.abs_det hN, inv_one, one_mul]

/-- The second-moment matrix of the unit ball (its Binet inertia): `M_ij = ∫_{N ≤ 1} xᵢ xⱼ`. -/
noncomputable def moment (N : (Fin n → ℝ) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x in unitBall N, x i * x j

theorem integral_bilin (hN : CountFn N) (c : Fin n → Fin n → ℝ) :
    ∫ x in unitBall N, ∑ k, ∑ l, c k l * (x k * x l) = ∑ k, ∑ l, c k l * moment N k l := by
  have hK := unitBall_compact hN
  have hint : ∀ k l, Integrable (fun x : Fin n → ℝ => c k l * (x k * x l))
      (volume.restrict (unitBall N)) := fun k l =>
    (by fun_prop : Continuous fun x : Fin n → ℝ => c k l * (x k * x l)).continuousOn.integrableOn_compact hK
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hint k l)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => hint k l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]; rfl

/-- **THEOREM** (the moment matrix is invariant): `A M Aᵀ = M` for every symmetry `A`. -/
theorem moment_invariant (hN : CountFn N) {A : Matrix (Fin n) (Fin n) ℝ} (hA : Preserves N A) :
    A * moment N * Aᵀ = moment N := by
  ext i j
  have hx : ∀ x : Fin n → ℝ, (A *ᵥ x) i * (A *ᵥ x) j =
      ∑ k, ∑ l, (A i k * A j l) * (x k * x l) := by
    intro x
    simp only [mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h0 : (A * moment N * Aᵀ) i j = ∑ k, ∑ l, (A i k * A j l) * moment N k l := by
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∫ x in unitBall N, (A *ᵥ x) i * (A *ᵥ x) j =
      ∑ k, ∑ l, (A i k * A j l) * moment N k l := by
    simp_rw [hx]
    exact integral_bilin hN _
  rw [h0, ← h1, setIntegral_preserves hN hA (fun x => x i * x j) (by fun_prop)]
  rfl

/-- **THEOREM** (the moment matrix is positive definite). -/
theorem moment_posDef (hN : CountFn N) : (moment N).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_
  · refine IsHermitian.ext fun i j => ?_
    simp only [star_trivial, moment, of_apply]
    congr 1; ext x; ring
  · have hexp : star y ⬝ᵥ (moment N *ᵥ y) = ∫ x in unitBall N, (x ⬝ᵥ y) ^ 2 := by
      have hx : ∀ x : Fin n → ℝ, (x ⬝ᵥ y) ^ 2 = ∑ k, ∑ l, (y k * y l) * (x k * x l) := by
        intro x
        simp only [dotProduct, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hx]
      rw [integral_bilin hN]
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp]
    have hK := unitBall_compact hN
    have hcont : Continuous fun x : Fin n → ℝ => (x ⬝ᵥ y) ^ 2 := by
      unfold dotProduct; fun_prop
    have hint : Integrable (fun x : Fin n → ℝ => (x ⬝ᵥ y) ^ 2) (volume.restrict (unitBall N)) :=
      hcont.continuousOn.integrableOn_compact hK
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint,
      Measure.restrict_apply' (unitBall_measurable hN)]
    set U : Set (Fin n → ℝ) := {x | N x < 1} ∩ {x | x ⬝ᵥ y ≠ 0}
    have hU : IsOpen U := (isOpen_lt hN.cont continuous_const).inter
      (isOpen_ne_fun (by unfold dotProduct; fun_prop) continuous_const)
    have hyy : 0 < y ⬝ᵥ y := by
      have h0 : y ⬝ᵥ y ≠ 0 := fun h => hy (dotProduct_self_eq_zero.1 h)
      exact lt_of_le_of_ne (dotProduct_self_star_nonneg y) (Ne.symm h0)
    have hNy := hN.pos y hy
    have hne : U.Nonempty := by
      refine ⟨(2 * N y)⁻¹ • y, ?_, ?_⟩
      · show N _ < 1
        rw [hN.hom, abs_of_pos (by positivity)]
        field_simp; linarith
      · show _ ≠ 0
        rw [smul_dotProduct, smul_eq_mul]
        exact mul_ne_zero (by positivity) hyy.ne'
    refine (hU.measure_pos volume hne).trans_le (measure_mono fun x hx => ⟨?_, ?_⟩)
    · exact pow_ne_zero 2 hx.2
    · exact (le_of_lt hx.1 : N x ≤ 1)

theorem dotProduct_mulVec_left (A : Matrix (Fin n) (Fin n) ℝ) (x w : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

/-- **THEOREM** (an invariant positive-definite form). Every symmetry of the count preserves the
form `M⁻¹`, `M` the moment matrix of its unit ball. No compactness of the symmetry set is
assumed: the average is over the unit ball, not over the group. -/
theorem invariant_form (hN : CountFn N) {A : Matrix (Fin n) (Fin n) ℝ} (hA : Preserves N A)
    (x : Fin n → ℝ) : qf (moment N)⁻¹ (A *ᵥ x) = qf (moment N)⁻¹ x := by
  have hdet := hA.det_ne_zero hN
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hut : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hM : Aᵀ * (moment N)⁻¹ * A = (moment N)⁻¹ := by
    have e : (moment N)⁻¹ = Aᵀ⁻¹ * (moment N)⁻¹ * A⁻¹ := by
      conv_lhs => rw [← moment_invariant hN hA]
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    calc Aᵀ * (moment N)⁻¹ * A = Aᵀ * (Aᵀ⁻¹ * (moment N)⁻¹ * A⁻¹) * A := by rw [← e]
      _ = (Aᵀ * Aᵀ⁻¹) * (moment N)⁻¹ * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hut, nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_one]
  simp only [qf]
  rw [dotProduct_mulVec_left, mulVec_mulVec, mulVec_mulVec, hM]

/-- **THEOREM** (the classical theorem). Let `N` be continuous, absolutely homogeneous and
positive off zero on `ℝⁿ`. If some set `G` of matrices preserving `N` acts transitively on the
unit sphere `{N = 1}`, then `N²` is a positive-definite quadratic form. Known mathematics: the
invariant form is Binet's second-moment form of the unit ball. -/
theorem euclidean_of_transitive (hN : CountFn N) (G : Set (Matrix (Fin n) (Fin n) ℝ))
    (hG : ∀ A ∈ G, Preserves N A) (htr : ∀ x y, N x = 1 → N y = 1 → ∃ A ∈ G, A *ᵥ x = y) :
    ∃ g : Matrix (Fin n) (Fin n) ℝ, g.PosDef ∧ ∀ x, N x ^ 2 = qf g x :=
  quadratic_of_transitive hN G _ (moment_posDef hN).inv
    (fun A hA x => invariant_form hN (hG A hA) x) htr

/-! ### The converse: a quadratic count has a transitive symmetry set (reflections) -/

theorem bilin_symm {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.IsHermitian) (a b : Fin n → ℝ) :
    a ⬝ᵥ g *ᵥ b = b ⬝ᵥ g *ᵥ a := by
  have ht : gᵀ = g := by simpa [conjTranspose_eq_transpose_of_trivial] using hg.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]

theorem qf_sub {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.IsHermitian) (a b : Fin n → ℝ) :
    qf g (a - b) = qf g a - 2 * (a ⬝ᵥ g *ᵥ b) + qf g b := by
  simp only [qf, mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [bilin_symm hg b a]; ring

/-- The reflection, for the form `g`, in the hyperplane `g`-orthogonal to `v`. -/
noncomputable def reflectG (g : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / qf g v) • vecMulVec v (g *ᵥ v)

theorem reflectG_mulVec (g : Matrix (Fin n) (Fin n) ℝ) (v z : Fin n → ℝ) :
    reflectG g v *ᵥ z = z - (2 / qf g v * (z ⬝ᵥ g *ᵥ v)) • v := by
  rw [reflectG, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm (g *ᵥ v) z]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

/-- **THEOREM** (the converse: reflections). For a positive-definite `g`, any two vectors with
`xᵀ g x = yᵀ g y = 1` are exchanged by a `g`-reflection, which preserves the form. -/
theorem reflect_transitive {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (x y : Fin n → ℝ)
    (hx : qf g x = 1) (hy : qf g y = 1) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ z, qf g (A *ᵥ z) = qf g z) ∧ A *ᵥ x = y := by
  by_cases hxy : x = y
  · exact ⟨1, fun z => by simp, by simp [hxy]⟩
  set v := x - y with hvdef
  have hv : v ≠ 0 := sub_ne_zero.2 hxy
  have hqv : 0 < qf g v := by simpa using hg.dotProduct_mulVec_pos hv
  refine ⟨reflectG g v, fun z => ?_, ?_⟩
  · rw [reflectG_mulVec, show ∀ t : ℝ, z - t • v = z - t • v from fun _ => rfl]
    have e : ∀ t : ℝ, qf g (z - t • v) = qf g z - 2 * t * (z ⬝ᵥ g *ᵥ v) + t ^ 2 * qf g v := by
      intro t
      rw [qf_sub hg.1, qf_smul]
      simp only [mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [e]
    field_simp
    ring
  · rw [reflectG_mulVec]
    have e1 : qf g v = 2 - 2 * (x ⬝ᵥ g *ᵥ y) := by rw [hvdef, qf_sub hg.1, hx, hy]; ring
    have e2 : x ⬝ᵥ g *ᵥ v = 1 - (x ⬝ᵥ g *ᵥ y) := by
      rw [hvdef, mulVec_sub, dotProduct_sub]; simp only [qf] at hx; rw [hx]
    have h1 : 2 / qf g v * (x ⬝ᵥ g *ᵥ v) = 1 := by
      rw [e2, div_mul_eq_mul_div, div_eq_one_iff_eq hqv.ne', e1]; ring
    rw [h1, one_smul, hvdef, sub_sub_cancel]

/-- **THEOREM** (the converse). If `N ≥ 0` and `N²` is a positive-definite quadratic form, the
matrices preserving `N` act transitively on `{N = 1}`. -/
theorem transitive_of_quadratic (hN0 : ∀ x, 0 ≤ N x) {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hq : ∀ x, N x ^ 2 = qf g x) :
    ∀ x y, N x = 1 → N y = 1 → ∃ A ∈ {A | Preserves N A}, A *ᵥ x = y := by
  intro x y hx hy
  obtain ⟨A, hA, hAx⟩ := reflect_transitive hg x y (by rw [← hq, hx]; norm_num)
    (by rw [← hq, hy]; norm_num)
  refine ⟨A, fun z => ?_, hAx⟩
  have : N (A *ᵥ z) ^ 2 = N z ^ 2 := by rw [hq, hq, hA]
  exact (pow_left_inj₀ (hN0 _) (hN0 _) two_ne_zero).1 this

end Classical

/-! ## 2. The link count, and the exchange that records no direction -/

section Links

variable {μ : Measure (Fin 3 → ℝ)}

/-- **THEOREM** (absolutely homogeneous, so even). `N(c x) = |c| N(x)`. -/
theorem linkCount_smul (μ : Measure (Fin 3 → ℝ)) (c : ℝ) (x : Fin 3 → ℝ) :
    linkCount μ (c • x) = |c| * linkCount μ x := by
  unfold linkCount
  rw [← integral_const_mul]
  congr 1; ext m
  rw [dotProduct_smul, smul_eq_mul, abs_mul]

theorem linkCount_neg (μ : Measure (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    linkCount μ (-x) = linkCount μ x := by
  simpa using linkCount_smul μ (-1) x

theorem linkCount_nonneg (μ : Measure (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : 0 ≤ linkCount μ x :=
  integral_nonneg fun _ => abs_nonneg _

/-- Every link count `|n · x|` is integrable. -/
def LinksIntegrable (μ : Measure (Fin 3 → ℝ)) : Prop :=
  ∀ x : Fin 3 → ℝ, Integrable (fun m : Fin 3 → ℝ => |m ⬝ᵥ x|) μ

/-- **THEOREM** (subadditive). -/
theorem linkCount_add_le (hI : LinksIntegrable μ) (x y : Fin 3 → ℝ) :
    linkCount μ (x + y) ≤ linkCount μ x + linkCount μ y := by
  unfold linkCount
  rw [← integral_add (hI x) (hI y)]
  exact integral_mono (hI (x + y)) ((hI x).add (hI y)) fun m => by
    simp only [dotProduct_add]; exact abs_add_le _ _

/-- **THEOREM** (convex). With the two theorems above, the link count is a seminorm. -/
theorem linkCount_convex (hI : LinksIntegrable μ) : ConvexOn ℝ Set.univ (linkCount μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  calc linkCount μ (a • x + b • y) ≤ linkCount μ (a • x) + linkCount μ (b • y) :=
        linkCount_add_le hI _ _
    _ = a • linkCount μ x + b • linkCount μ y := by
        rw [linkCount_smul, linkCount_smul, abs_of_nonneg ha, abs_of_nonneg hb]; rfl

theorem abs_dot_le (m x : Fin 3 → ℝ) : |m ⬝ᵥ x| ≤ ∑ i, |x i| * |m i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, mul_comm]

theorem dot_continuous_left (x : Fin 3 → ℝ) : Continuous fun m : Fin 3 → ℝ => |m ⬝ᵥ x| := by
  unfold dotProduct; fun_prop

/-- **THEOREM**. If the exchange crosses every surface (`N(x) > 0` for `x ≠ 0`), every link
count is integrable. -/
theorem integrable_of_pos (hpos : ∀ x, x ≠ 0 → 0 < linkCount μ x) : LinksIntegrable μ := by
  have hb : ∀ i : Fin 3, Integrable (fun m : Fin 3 → ℝ => |m i|) μ := by
    intro i
    by_contra h
    have hi : (Pi.single i 1 : Fin 3 → ℝ) ≠ 0 := by
      intro h'; have := congrFun h' i; simp at this
    have hp := hpos _ hi
    unfold linkCount at hp
    simp only [dotProduct_single, mul_one] at hp
    rw [integral_undef h] at hp
    exact lt_irrefl _ hp
  intro x
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (hb i).const_mul |x i|)
    (dot_continuous_left x).aestronglyMeasurable (Filter.Eventually.of_forall fun m => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_dot_le m x

/-- **THEOREM**. An integrable link count is continuous. -/
theorem linkCount_continuous (hI : LinksIntegrable μ) : Continuous (linkCount μ) := by
  have hb : ∀ i : Fin 3, Integrable (fun m : Fin 3 → ℝ => |m i|) μ := fun i => by
    simpa [dotProduct_single] using hI (Pi.single i 1)
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine continuousAt_of_dominated (bound := fun m => ∑ i, (|x₀ i| + 1) * |m i|)
    (Filter.Eventually.of_forall fun x => (dot_continuous_left x).aestronglyMeasurable) ?_
    (integrable_finsetSum Finset.univ fun i _ => (hb i).const_mul _)
    (Filter.Eventually.of_forall fun m => by
      have : Continuous fun x : Fin 3 → ℝ => |m ⬝ᵥ x| := by unfold dotProduct; fun_prop
      exact this.continuousAt)
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  refine Filter.Eventually.of_forall fun m => ?_
  rw [Real.norm_eq_abs, abs_abs]
  refine (abs_dot_le m x).trans (Finset.sum_le_sum fun i _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |x i - x₀ i| ≤ ‖x - x₀‖ := by
    simpa using norm_le_pi_norm (x - x₀) i
  have h2 : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
  have := abs_sub_abs_le_abs_sub (x i) (x₀ i)
  linarith

/-- **THEOREM**. A link count that is positive off zero satisfies the hypotheses of section 1. -/
theorem countFn_of_pos (hpos : ∀ x, x ≠ 0 → 0 < linkCount μ x) : CountFn (linkCount μ) :=
  ⟨linkCount_continuous (integrable_of_pos hpos), linkCount_smul μ, hpos⟩

/-- **The exchange records no direction.** Some set `G` of linear maps of area vectors leaves the
link count unchanged and carries any surface with unit count to any other: nothing in the counts
distinguishes one orientation from another. -/
def DirectionBlind (μ : Measure (Fin 3 → ℝ)) : Prop :=
  ∃ G : Set (Matrix (Fin 3) (Fin 3) ℝ), (∀ A ∈ G, Preserves (linkCount μ) A) ∧
    ∀ x y, linkCount μ x = 1 → linkCount μ y = 1 → ∃ A ∈ G, A *ᵥ x = y

/-- **THEOREM**. A direction-blind exchange that crosses every surface has a squared count that is
a positive-definite quadratic form in the bivector. -/
theorem blind_quadratic (hpos : ∀ x, x ≠ 0 → 0 < linkCount μ x) (hb : DirectionBlind μ) :
    ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧ ∀ x, linkCount μ x ^ 2 = x ⬝ᵥ h *ᵥ x := by
  obtain ⟨G, hG, htr⟩ := hb
  exact euclidean_of_transitive (countFn_of_pos hpos) G hG htr

/-- **THEOREM** (W's metric statement from blindness). If the exchange crosses every surface and
records no direction, a positive-definite metric has as the squared area of every parallelogram
its squared link count. -/
theorem blind_links_metric (hpos : ∀ x, x ≠ 0 → 0 < linkCount μ x) (hb : DirectionBlind μ) :
    ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧ ∀ u v, gram g u v = linkCount μ (u ⨯₃ v) ^ 2 := by
  obtain ⟨h, hh, hq⟩ := blind_quadratic hpos hb
  obtain ⟨g, hg, H⟩ := (areas_exist_iff fun u v => linkCount μ (u ⨯₃ v) ^ 2).2
    ⟨h, hh, fun u v => hq _⟩
  exact ⟨g, hg, fun u v => (H u v).symm⟩

/-- **THEOREM** (the converse). If a metric's areas are the link counts, the exchange records no
direction: the symmetries of the count (the metric's orthogonal maps, acting on bivectors) are
transitive. -/
theorem metric_links_blind
    (hm : ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = linkCount μ (u ⨯₃ v) ^ 2) : DirectionBlind μ := by
  obtain ⟨h, hh, hA⟩ := (areas_exist_iff fun u v => linkCount μ (u ⨯₃ v) ^ 2).1
    (by obtain ⟨g, hg, H⟩ := hm; exact ⟨g, hg, fun u v => (H u v).symm⟩)
  have hq : ∀ x, linkCount μ x ^ 2 = qf h x := fun x => by
    obtain ⟨u, v, rfl⟩ := cross_surj x; exact hA u v
  exact ⟨_, fun A hA => hA, transitive_of_quadratic (linkCount_nonneg μ) hh hq⟩

/-- **THEOREM** (areas counted in links are a metric's areas ⇔ no direction is recorded), for an
exchange that crosses every surface. -/
theorem blind_iff_metric (hpos : ∀ x, x ≠ 0 → 0 < linkCount μ x) :
    DirectionBlind μ ↔ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = linkCount μ (u ⨯₃ v) ^ 2 :=
  ⟨blind_links_metric hpos, metric_links_blind⟩

/-- **THEOREM**. W's isotropic exchange is direction-blind. -/
theorem isotropic_blind (hμ : Isotropic μ) (hc : 0 < linkCount μ e₀) : DirectionBlind μ :=
  metric_links_blind (isotropic_links_metric hμ hc)

/-- **THEOREM**. So is every linear image of one. -/
theorem linear_image_blind {μ₀ : Measure (Fin 3 → ℝ)} (hμ : Isotropic μ₀)
    (hc : 0 < linkCount μ₀ e₀) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) :
    DirectionBlind (μ₀.map (A *ᵥ ·)) :=
  metric_links_blind (linear_image_links_metric hμ hc hA)

/-- **THEOREM** (the witness). The uniform distribution of link directions in a ball. -/
theorem ballDirections_blind : DirectionBlind ballDirections :=
  isotropic_blind ballDirections_isotropic ballDirections_count_pos

/-- **THEOREM** (finitely many link directions record a direction). An exchange along finitely
many directions (one positive weight on a nonzero direction) is not both crossing every surface
and direction-blind. -/
theorem finite_links_not_blind {ι : Type*} [Fintype ι] (m : ι → Fin 3 → ℝ) (w : ι → NNReal)
    (i₀ : ι) (hw0 : 0 < w i₀) (hn0 : m i₀ ≠ 0) :
    ¬ (DirectionBlind (Measure.sum fun i => (w i : ENNReal) • Measure.dirac (m i)) ∧
      ∀ x, x ≠ 0 → 0 < linkCount (Measure.sum fun i => (w i : ENNReal) • Measure.dirac (m i)) x) :=
  fun ⟨hb, hpos⟩ => finite_measure_links_not_metric m w i₀ hw0 hn0 (blind_links_metric hpos hb)

end Links

end Unification.RegistrationCore.BlindIsotropy
