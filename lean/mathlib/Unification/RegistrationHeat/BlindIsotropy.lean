import Mathlib
import Unification.RegistrationHeat.LinkCrofton

/-!
# An exchange that records no direction counts areas as a metric does

Section AI of `docs/REGISTRATION_HEAT.md`. Section W showed that the links of the exchange
through a flat parallelogram with bivector `x`, `N(x) = ∫ |n · x| dμ(n)` (`LinkCrofton.linkCount`),
are the areas of a metric when the distribution `μ` of link directions is isotropic or a linear
image of an isotropic one, and never when it has finitely many directions. Isotropy was assumed.

READING (premises 18 and 22). Premise 18: the spatial portion of spacetime is energy swapped
around in a mode of oscillation that does not leave a record. Premise 22: information is produced
when energy gets locked into a certain configuration. A link count that told one orientation of a
surface from another would be such a configuration: a record of direction. `DirectionBlind μ`
says the counts record none: some set of linear maps of area vectors leaves `N` unchanged and
carries any surface of unit count to any other. Identifying "leaves no record" with
`DirectionBlind` is the reading; everything below is proved.

**1. The classical theorem** (known mathematics: a norm whose symmetries act transitively on its
unit sphere is Euclidean). For `N` on `ℝⁿ` continuous, `N(c x) = |c| N(x)`, `N > 0` off zero
(`CountFn`):
* `invariant_form`: every symmetry of `N` preserves the positive-definite form `M⁻¹`, `M` the
  second-moment matrix of the unit ball `{N ≤ 1}` (Binet). A symmetry maps the ball onto itself,
  so `|det A| = 1` (`Preserves.abs_det`) and `A M Aᵀ = M` (`moment_invariant`). The average is
  over the ball, not over a group, so no compactness or Haar measure is needed.
* `quadratic_of_transitive`, `euclidean_of_transitive`: if a set of symmetries acts transitively
  on `{N = 1}`, then `N² = xᵀ g x` with `g` positive definite.
* `transitive_of_quadratic` (converse, by `g`-reflections, `reflect_transitive`).

**2. Joined to W** (`n = 3`, `N = linkCount μ`):
* `linkCount_smul`, `linkCount_neg`, `linkCount_add_le`, `linkCount_convex`: the count is a
  seminorm; `integrable_of_pos`, `linkCount_continuous`, `countFn_of_pos`: if it is positive off
  zero (the exchange crosses every surface), it satisfies `CountFn`.
* `blind_links_metric`, `metric_links_blind`, `blind_iff_metric`: for an exchange that crosses
  every surface, **the link counts are the areas of a positive-definite metric if and only if the
  exchange records no direction.** W's isotropy becomes a theorem's consequence
  (`isotropic_blind`, `linear_image_blind`, `ballDirections_blind`).
* `finite_links_not_blind`: finitely many link directions are never both crossing and blind.
  `single_direction_blind`, `single_direction_not_metric`: the crossing hypothesis is needed; one
  link direction is blind, crosses no surface containing it, and is no metric's.

**3. A preferred direction is information** (premise 22):
* `klDiv_ne_zero_of_not_invariant`: a distribution of link directions that some symmetry of an
  invariant reference changes has positive relative entropy to it (Gibbs, Mathlib).
* `relEnt_orbit_nonneg`, `relEnt_orbit_eq_zero_iff`: for finitely many directions and a finite
  symmetry group, the relative entropy of a weighting to its symmetry average is zero exactly
  when the weighting is invariant. The continuum orbit version is NOT SHOWN.

**4. With time.** `lorentz_of_transitive`: a quadratic form on `ℝ^{1+k}` preserved by a set of
maps that carries the vector at rest to every point of the future unit hyperboloid (every frame)
is a multiple of the Lorentz form. `mink_boost`, `boost_transitive`, `boost_invariant_form`: in
`1 + 1` the boosts do this. `gram_eta3`, `area_form_2p1`: in `2 + 1` the squared Lorentzian area
is minus the Lorentz form of the bivector, so an area form that records no frame (invariant under
maps transitive on the unit spacelike planes of one orientation) is the Lorentzian area form up to
scale. In `3 + 1` (six bivector components, the Plücker direction) it is proved in
`FrameBlindArea` (section AQ).

**5. Field.** `blind_field_metric`: blindness at every point gives a unique metric at every
point. Smoothness in the point and the count over a finite curved surface (section AE's
`SpheresCounted`) are NOT SHOWN.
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
is a positive-definite quadratic form (the proof takes a positive multiple of `P`). -/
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
direction: the matrices preserving the count act transitively on its unit sphere (reflections for
the quadratic form of the squared count in the bivector). -/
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

/-- **THEOREM** (blindness needs crossing). An exchange along the single direction `m` is
direction-blind: the maps `z ↦ z + ((m·z)/(m·x)) (y − x)` preserve `|m · z|` whenever
`|m · x| = |m · y|`. Its count vanishes on every surface containing `m`, so it does not cross every
surface; no metric has its counts as areas (`single_direction_not_metric`). -/
theorem single_direction_blind (m : Fin 3 → ℝ) : DirectionBlind (Measure.dirac m) := by
  have hN : ∀ z, linkCount (Measure.dirac m) z = |m ⬝ᵥ z| := fun z => by
    simp [linkCount, integral_dirac]
  refine ⟨{A | Preserves (linkCount (Measure.dirac m)) A}, fun A hA => hA, fun x y hx hy => ?_⟩
  rw [hN] at hx hy
  have hmx : m ⬝ᵥ x ≠ 0 := by intro h; rw [h, abs_zero] at hx; exact zero_ne_one hx
  set A : Matrix (Fin 3) (Fin 3) ℝ := 1 + (m ⬝ᵥ x)⁻¹ • vecMulVec (y - x) m
  have hA : ∀ z, A *ᵥ z = z + ((m ⬝ᵥ z) / (m ⬝ᵥ x)) • (y - x) := fun z => by
    simp only [A, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring
  refine ⟨A, fun z => ?_, ?_⟩
  · rw [hN, hN, hA, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sub]
    have : m ⬝ᵥ z + m ⬝ᵥ z / (m ⬝ᵥ x) * (m ⬝ᵥ y - m ⬝ᵥ x) =
        (m ⬝ᵥ z) * ((m ⬝ᵥ y) / (m ⬝ᵥ x)) := by field_simp; ring
    rw [this, abs_mul, abs_div, hx, hy, div_one, mul_one]
  · rw [hA, div_self hmx, one_smul, add_sub_cancel]

/-- **THEOREM**. The single-direction exchange is not a metric's. -/
theorem single_direction_not_metric {m : Fin 3 → ℝ} (hm : m ≠ 0) :
    ¬ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = linkCount (Measure.dirac m) (u ⨯₃ v) ^ 2 := by
  rintro ⟨g, hg, H⟩
  refine finite_links_not_metric (fun _ : Unit => m) (fun _ => 1) (fun _ => zero_le_one) ()
    one_pos hm ⟨g, hg, fun u v => ?_⟩
  rw [H]
  simp [atomCount, linkCount, integral_dirac]

end Links

/-! ## 3. A preferred direction is information (premise 22) -/

section Information

/-- **THEOREM** (measure form; Gibbs, from Mathlib's `klDiv_eq_zero_iff`). Let `ν` be a finite
distribution of link directions left unchanged by every map in `G`. A finite distribution `μ`
that some `T ∈ G` changes has strictly positive relative entropy to `ν`. -/
theorem klDiv_ne_zero_of_not_invariant {μ ν : Measure (Fin 3 → ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (G : Set ((Fin 3 → ℝ) → (Fin 3 → ℝ))) (hν : ∀ T ∈ G, ν.map T = ν)
    (h : ∃ T ∈ G, μ.map T ≠ μ) : InformationTheory.klDiv μ ν ≠ 0 := by
  intro h0
  obtain ⟨T, hT, hne⟩ := h
  have := (InformationTheory.klDiv_eq_zero_iff).1 h0
  subst this
  exact hne (hν T hT)

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Group Γ] [MulAction Γ Ω]

/-- The relative entropy `Σ p log(p/q)` of two weightings of finitely many link directions. -/
noncomputable def relEnt (p q : Ω → ℝ) : ℝ := ∑ ω, p ω * Real.log (p ω / q ω)

/-- The average of `p` over the symmetry group `Γ`: what is left of `p` once directions that a
symmetry exchanges are not told apart. -/
noncomputable def orbitAvg (Γ : Type*) [Fintype Γ] [Group Γ] [MulAction Γ Ω] (p : Ω → ℝ)
    (ω : Ω) : ℝ :=
  (Fintype.card Γ : ℝ)⁻¹ * ∑ g : Γ, p (g • ω)

omit [Fintype Ω] in
theorem orbitAvg_smul (p : Ω → ℝ) (h : Γ) (ω : Ω) : orbitAvg Γ p (h • ω) = orbitAvg Γ p ω := by
  unfold orbitAvg
  congr 1
  simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

theorem orbitAvg_sum (p : Ω → ℝ) : ∑ ω, orbitAvg Γ p ω = ∑ ω, p ω := by
  unfold orbitAvg
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ g : Γ, ∑ ω, p (g • ω) = ∑ ω, p ω := fun g =>
    Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun ω => rfl)
  simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype Ω] in
theorem orbitAvg_ge {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (ω : Ω) :
    (Fintype.card Γ : ℝ)⁻¹ * p ω ≤ orbitAvg Γ p ω := by
  unfold orbitAvg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := Finset.single_le_sum (f := fun g : Γ => p (g • ω)) (fun g _ => hp _)
    (Finset.mem_univ (1 : Γ))
  simpa using this

omit [Fintype Ω] in
theorem orbitAvg_of_invariant {p : Ω → ℝ} (hp : ∀ (g : Γ) ω, p (g • ω) = p ω) :
    orbitAvg Γ p = p := by
  ext ω
  unfold orbitAvg
  simp_rw [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem relEnt_eq_klFun {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) :
    relEnt p (orbitAvg Γ p) =
      ∑ ω, orbitAvg Γ p ω * InformationTheory.klFun (p ω / orbitAvg Γ p ω) := by
  have hc : (0 : ℝ) < (Fintype.card Γ : ℝ)⁻¹ := by
    have : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
    positivity
  have hpt : ∀ ω, orbitAvg Γ p ω * InformationTheory.klFun (p ω / orbitAvg Γ p ω) =
      p ω * Real.log (p ω / orbitAvg Γ p ω) + orbitAvg Γ p ω - p ω := by
    intro ω
    by_cases hq : orbitAvg Γ p ω = 0
    · have h0 : p ω = 0 := by
        have := orbitAvg_ge (Γ := Γ) hp ω
        rw [hq] at this
        nlinarith [hp ω]
      simp [hq, h0]
    · unfold InformationTheory.klFun
      field_simp
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, orbitAvg_sum]
  unfold relEnt; ring

/-- **THEOREM** (finite orbit form, Gibbs). For a weighting `p ≥ 0` of finitely many link
directions and a finite symmetry group `Γ` acting on them, the relative entropy of `p` to its
`Γ`-average is `≥ 0`. -/
theorem relEnt_orbit_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) : 0 ≤ relEnt p (orbitAvg Γ p) := by
  rw [relEnt_eq_klFun hp]
  have hq : ∀ ω, 0 ≤ orbitAvg Γ p ω := fun ω =>
    le_trans (mul_nonneg (by positivity) (hp ω)) (orbitAvg_ge hp ω)
  exact Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hq ω) (InformationTheory.klFun_nonneg (div_nonneg (hp ω) (hq ω)))

/-- **THEOREM** (finite orbit form). The relative entropy of `p` to its `Γ`-average is zero
exactly when `p` is unchanged by every symmetry: a distribution holds information about direction
exactly when it singles directions out. -/
theorem relEnt_orbit_eq_zero_iff {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) :
    relEnt p (orbitAvg Γ p) = 0 ↔ ∀ (g : Γ) ω, p (g • ω) = p ω := by
  have hq : ∀ ω, 0 ≤ orbitAvg Γ p ω := fun ω =>
    le_trans (mul_nonneg (by positivity) (hp ω)) (orbitAvg_ge hp ω)
  constructor
  · intro h0
    rw [relEnt_eq_klFun hp, Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
      mul_nonneg (hq ω) (InformationTheory.klFun_nonneg (div_nonneg (hp ω) (hq ω)))] at h0
    have hpq : ∀ ω, p ω = orbitAvg Γ p ω := by
      intro ω
      rcases mul_eq_zero.1 (h0 ω (Finset.mem_univ ω)) with h | h
      · have := orbitAvg_ge (Γ := Γ) hp ω
        rw [h] at this ⊢
        have hc : (0 : ℝ) < (Fintype.card Γ : ℝ)⁻¹ := by
          have : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
          positivity
        nlinarith [hp ω]
      · rw [InformationTheory.klFun_eq_zero_iff (div_nonneg (hp ω) (hq ω))] at h
        have hne : orbitAvg Γ p ω ≠ 0 := by intro h'; rw [h'] at h; simp at h
        exact (div_eq_one_iff_eq hne).1 h
    intro g ω
    rw [hpq, hpq ω, orbitAvg_smul]
  · intro hinv
    rw [orbitAvg_of_invariant hinv]
    unfold relEnt
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases h : p ω = 0
    · simp [h]
    · rw [div_self h, Real.log_one, mul_zero]

end Information

/-! ## 4. With time: a form that records no frame -/

section Lorentz

variable {k : ℕ}

/-- The Lorentz form `−x₀² + Σᵢ xᵢ²` on `ℝ^{1+k}`. -/
def mink (x : Fin (k + 1) → ℝ) : ℝ := -(x 0) ^ 2 + ∑ i : Fin k, (x i.succ) ^ 2

/-- The future sheet of the unit hyperboloid: unit timelike vectors pointing forward. -/
def sheet (k : ℕ) : Set (Fin (k + 1) → ℝ) := {x | mink x = -1 ∧ 0 < x 0}

/-- The unit vector at rest. -/
def t0 (k : ℕ) : Fin (k + 1) → ℝ := Pi.single 0 1

theorem mink_t0 : mink (t0 k) = -1 := by simp [mink, t0]

theorem t0_mem_sheet : t0 k ∈ sheet k := ⟨mink_t0, by simp [t0]⟩

theorem mink_smul (c : ℝ) (x : Fin (k + 1) → ℝ) : mink (c • x) = c ^ 2 * mink x := by
  simp only [mink, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [mul_add, Finset.mul_sum]
  ring

theorem mink_parallelogram (a b : Fin (k + 1) → ℝ) :
    mink (a + b) + mink (a - b) = 2 * mink a + 2 * mink b := by
  simp only [mink, Pi.add_apply, Pi.sub_apply]
  have : ∑ i : Fin k, (a i.succ + b i.succ) ^ 2 + ∑ i : Fin k, (a i.succ - b i.succ) ^ 2 =
      2 * ∑ i : Fin k, a i.succ ^ 2 + 2 * ∑ i : Fin k, b i.succ ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem qf_parallelogram {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ) :
    qf Q (a + b) + qf Q (a - b) = 2 * qf Q a + 2 * qf Q b := by
  simp only [qf, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct]
  ring

/-- **THEOREM** (a form that records no frame is the Lorentz form). Let `Q` be any quadratic form
on `ℝ^{1+k}` and `G` a set of matrices preserving it that carries the unit vector at rest to
every point of the future unit hyperboloid (every frame). Then `Q = c · (−x₀² + Σ xᵢ²)` with
`c = −Q(t₀)`. -/
theorem lorentz_of_transitive (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (G : Set (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))
    (hGQ : ∀ A ∈ G, ∀ x, qf Q (A *ᵥ x) = qf Q x)
    (htr : ∀ x ∈ sheet k, ∃ A ∈ G, A *ᵥ t0 k = x) :
    ∀ y, qf Q y = -qf Q (t0 k) * mink y := by
  -- on the open future cone
  have cone : ∀ x : Fin (k + 1) → ℝ, mink x < 0 → 0 < x 0 → qf Q x = -mink x * qf Q (t0 k) := by
    intro x hm hx0
    set s := Real.sqrt (-mink x)
    have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = -mink x := Real.sq_sqrt (by linarith)
    have hmem : s⁻¹ • x ∈ sheet k := by
      refine ⟨?_, ?_⟩
      · rw [mink_smul, inv_pow, hs2, inv_mul_eq_iff_eq_mul₀ (by linarith)]; ring
      · simp only [Pi.smul_apply, smul_eq_mul]; positivity
    obtain ⟨A, hA, hAx⟩ := htr _ hmem
    have := hGQ A hA (t0 k)
    rw [hAx, qf_smul] at this
    rw [← this, ← hs2]; field_simp
  intro y
  set S := ∑ i, y i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hy0 : y 0 ^ 2 ≤ S := Finset.single_le_sum (f := fun i => y i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
  have hys : ∑ i : Fin k, y i.succ ^ 2 ≤ S := by
    have : S = y 0 ^ 2 + ∑ i : Fin k, y i.succ ^ 2 := Fin.sum_univ_succ _
    nlinarith [sq_nonneg (y 0)]
  set t : ℝ := (4 * (1 + S))⁻¹
  have ht : 0 < t := by positivity
  have htS : t ^ 2 * S ≤ 1 / 16 := by
    have h1 : t * (4 * (1 + S)) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [mul_nonneg ht.le hS, sq_nonneg (t * S)]
  have hty : (t * y 0) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg t]
  have hty' : |t * y 0| ≤ 1 / 4 := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    calc Real.sqrt ((t * y 0) ^ 2) ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hty
      _ = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hab := abs_le.1 hty'
  have hrest : t ^ 2 * ∑ i : Fin k, y i.succ ^ 2 ≤ 1 / 16 :=
    le_trans (mul_le_mul_of_nonneg_left hys (sq_nonneg t)) htS
  have hmk : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      mink (t0 k + (σ * t) • y) < 0 ∧ 0 < (t0 k + (σ * t) • y) 0 := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
    have e0 : (t0 k + (σ * t) • y) 0 = 1 + σ * (t * y 0) := by
      simp [t0]; ring
    have es : ∀ i : Fin k, (t0 k + (σ * t) • y) i.succ = σ * t * y i.succ := by
      intro i; simp [t0, Fin.succ_ne_zero]
    have hpos : 0 < 1 + σ * (t * y 0) := by rcases hσ with h | h <;> subst h <;> linarith
    refine ⟨?_, by rw [e0]; exact hpos⟩
    simp only [mink, e0, es]
    have : ∑ i : Fin k, (σ * t * y i.succ) ^ 2 = t ^ 2 * ∑ i : Fin k, y i.succ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, mul_pow, hσ2]; ring
    rw [this]
    have : (3 / 4 : ℝ) ≤ 1 + σ * (t * y 0) := by
      rcases hσ with h | h <;> subst h <;> linarith
    nlinarith
  obtain ⟨hp1, hp1'⟩ := hmk 1 (Or.inl rfl)
  obtain ⟨hm1, hm1'⟩ := hmk (-1) (Or.inr rfl)
  have ep : t0 k + (1 * t) • y = t0 k + t • y := by rw [one_mul]
  have em : t0 k + (-1 * t) • y = t0 k - t • y := by rw [neg_one_mul, neg_smul, ← sub_eq_add_neg]
  rw [ep] at hp1 hp1'
  rw [em] at hm1 hm1'
  have hQ := qf_parallelogram Q (t0 k) (t • y)
  have hM := mink_parallelogram (t0 k) (t • y)
  rw [cone _ hp1 hp1', cone _ hm1 hm1', qf_smul] at hQ
  rw [mink_smul, mink_t0] at hM
  have ht2 : t ^ 2 ≠ 0 := by positivity
  have : t ^ 2 * (qf Q y + qf Q (t0 k) * mink y) = 0 := by
    linear_combination (-1 / 2 : ℝ) * hQ + (-(qf Q (t0 k)) / 2) * hM
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h ht2
  · linarith

/-- The boost of rapidity `φ` in `1 + 1` dimensions. -/
noncomputable def boost (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh φ, Real.sinh φ; Real.sinh φ, Real.cosh φ]

theorem mink_two (x : Fin 2 → ℝ) : mink x = -(x 0) ^ 2 + (x 1) ^ 2 := by
  simp [mink]

/-- **THEOREM**. Boosts preserve the Lorentz form. -/
theorem mink_boost (φ : ℝ) (x : Fin 2 → ℝ) : mink (boost φ *ᵥ x) = mink x := by
  rw [mink_two, mink_two]
  simp [boost, mulVec, dotProduct, Fin.sum_univ_two]
  have := Real.cosh_sq_sub_sinh_sq φ
  nlinarith [this]

/-- **THEOREM**. The boosts carry the vector at rest to every point of the future unit
hyperbola. -/
theorem boost_transitive (x : Fin 2 → ℝ) (hx : x ∈ sheet 1) :
    boost (Real.arsinh (x 1)) *ᵥ t0 1 = x := by
  obtain ⟨hm, hx0⟩ := hx
  rw [mink_two] at hm
  have h0 : x 0 = Real.sqrt (1 + x 1 ^ 2) := by
    rw [← Real.sqrt_sq hx0.le]; congr 1; linarith
  ext i
  fin_cases i
  · simp [boost, t0, mulVec, dotProduct, Fin.sum_univ_two, Real.cosh_arsinh, h0]
  · simp [boost, t0, mulVec, dotProduct, Fin.sum_univ_two, Real.sinh_arsinh]

/-- **THEOREM** (1 + 1: a form that records no frame). A quadratic form unchanged by every boost
is `−Q(t₀)` times the Lorentz form (that the Lorentz form itself is unchanged is `mink_boost`). -/
theorem boost_invariant_form (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : ∀ φ x, qf Q (boost φ *ᵥ x) = qf Q x) : ∀ y, qf Q y = -qf Q (t0 1) * mink y :=
  lorentz_of_transitive Q (Set.range boost) (by rintro _ ⟨φ, rfl⟩ x; exact hQ φ x)
    (fun x hx => ⟨_, ⟨_, rfl⟩, boost_transitive x hx⟩)

/-- The squared area of the 2-plane on `u, v` in `2 + 1` dimensions for `η = diag(−1, 1, 1)`,
written in its bivector `b₁₂ = u₁v₂ − u₂v₁, b₀₁, b₀₂` (ordered `(b₁₂, b₀₁, b₀₂)`). -/
def biv3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0]

/-- The Minkowski metric in `2 + 1`. -/
def eta3 : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-1, 1, 1]

/-- **THEOREM**. In `2 + 1` the Lorentzian squared area is minus the Lorentz form of the
bivector, with `b₁₂` in the time slot: spacelike planes have `b₁₂² > b₀₁² + b₀₂²`, and the unit
spacelike planes of one orientation are the future sheet `sheet 2` of the bivector space. -/
theorem gram_eta3 (u v : Fin 3 → ℝ) : gram eta3 u v = -mink (biv3 u v) := by
  simp [AreaMetric.gram, eta3, biv3, mink, dotProduct, mulVec, Fin.sum_univ_three,
    Fin.sum_univ_two, diagonal]
  ring

/-- **THEOREM** (2 + 1: an area form that records no frame). Let the squared area of every
2-plane be a quadratic form `Q` in its bivector (ordered as in `biv3`), unchanged by a set of
maps of bivectors that carries one unit spacelike plane to every unit spacelike plane of the same
orientation. Then the squared areas are `Q(t₀)` times the Lorentzian squared areas of `η`. -/
theorem area_form_2p1 (Q : Matrix (Fin 3) (Fin 3) ℝ) (G : Set (Matrix (Fin 3) (Fin 3) ℝ))
    (hGQ : ∀ A ∈ G, ∀ b, qf Q (A *ᵥ b) = qf Q b)
    (htr : ∀ b ∈ sheet 2, ∃ A ∈ G, A *ᵥ t0 2 = b) (u v : Fin 3 → ℝ) :
    qf Q (biv3 u v) = qf Q (t0 2) * gram eta3 u v := by
  rw [lorentz_of_transitive Q G hGQ htr, gram_eta3]; ring

end Lorentz

/-! ## 5. From a point to a field -/

section Field

/-- **THEOREM** (a metric at every point). If at every point `p` the exchange crosses every
surface and records no direction, there is a positive-definite metric at every point whose areas
are the link counts there, and it is unique at each point. No smoothness in `p` is claimed. -/
theorem blind_field_metric {P : Type*} (μ : P → Measure (Fin 3 → ℝ))
    (hpos : ∀ p x, x ≠ 0 → 0 < linkCount (μ p) x) (hb : ∀ p, DirectionBlind (μ p)) :
    ∃ g : P → Matrix (Fin 3) (Fin 3) ℝ, ∀ p, (g p).PosDef ∧
      (∀ u v, gram (g p) u v = linkCount (μ p) (u ⨯₃ v) ^ 2) ∧
      ∀ g' : Matrix (Fin 3) (Fin 3) ℝ, g'.PosDef →
        (∀ u v, gram g' u v = linkCount (μ p) (u ⨯₃ v) ^ 2) → g' = g p := by
  choose g hg hA using fun p => blind_links_metric (hpos p) (hb p)
  refine ⟨g, fun p => ⟨hg p, hA p, fun g' hg' hA' => ?_⟩⟩
  exact AreaMetric.metric_of_areas_unique hg' (hg p) fun u v => by rw [hA', hA]

end Field

end Unification.RegistrationCore.BlindIsotropy

#print axioms Unification.RegistrationCore.BlindIsotropy.qf_smul
#print axioms Unification.RegistrationCore.BlindIsotropy.CountFn.zero
#print axioms Unification.RegistrationCore.BlindIsotropy.CountFn.nonneg
#print axioms Unification.RegistrationCore.BlindIsotropy.CountFn.normalize
#print axioms Unification.RegistrationCore.BlindIsotropy.Preserves.det_ne_zero
#print axioms Unification.RegistrationCore.BlindIsotropy.quadratic_of_transitive
#print axioms Unification.RegistrationCore.BlindIsotropy.CountFn.lower
#print axioms Unification.RegistrationCore.BlindIsotropy.unitBall_compact
#print axioms Unification.RegistrationCore.BlindIsotropy.unitBall_measurable
#print axioms Unification.RegistrationCore.BlindIsotropy.unitBall_volume_pos
#print axioms Unification.RegistrationCore.BlindIsotropy.unitBall_volume_real_pos
#print axioms Unification.RegistrationCore.BlindIsotropy.setIntegral_comp
#print axioms Unification.RegistrationCore.BlindIsotropy.Preserves.abs_det
#print axioms Unification.RegistrationCore.BlindIsotropy.setIntegral_preserves
#print axioms Unification.RegistrationCore.BlindIsotropy.integral_bilin
#print axioms Unification.RegistrationCore.BlindIsotropy.moment_invariant
#print axioms Unification.RegistrationCore.BlindIsotropy.moment_posDef
#print axioms Unification.RegistrationCore.BlindIsotropy.dotProduct_mulVec_left
#print axioms Unification.RegistrationCore.BlindIsotropy.invariant_form
#print axioms Unification.RegistrationCore.BlindIsotropy.euclidean_of_transitive
#print axioms Unification.RegistrationCore.BlindIsotropy.bilin_symm
#print axioms Unification.RegistrationCore.BlindIsotropy.qf_sub
#print axioms Unification.RegistrationCore.BlindIsotropy.reflectG_mulVec
#print axioms Unification.RegistrationCore.BlindIsotropy.reflect_transitive
#print axioms Unification.RegistrationCore.BlindIsotropy.transitive_of_quadratic
#print axioms Unification.RegistrationCore.BlindIsotropy.linkCount_smul
#print axioms Unification.RegistrationCore.BlindIsotropy.linkCount_neg
#print axioms Unification.RegistrationCore.BlindIsotropy.linkCount_nonneg
#print axioms Unification.RegistrationCore.BlindIsotropy.linkCount_add_le
#print axioms Unification.RegistrationCore.BlindIsotropy.linkCount_convex
#print axioms Unification.RegistrationCore.BlindIsotropy.abs_dot_le
#print axioms Unification.RegistrationCore.BlindIsotropy.dot_continuous_left
#print axioms Unification.RegistrationCore.BlindIsotropy.integrable_of_pos
#print axioms Unification.RegistrationCore.BlindIsotropy.linkCount_continuous
#print axioms Unification.RegistrationCore.BlindIsotropy.countFn_of_pos
#print axioms Unification.RegistrationCore.BlindIsotropy.blind_quadratic
#print axioms Unification.RegistrationCore.BlindIsotropy.blind_links_metric
#print axioms Unification.RegistrationCore.BlindIsotropy.metric_links_blind
#print axioms Unification.RegistrationCore.BlindIsotropy.blind_iff_metric
#print axioms Unification.RegistrationCore.BlindIsotropy.isotropic_blind
#print axioms Unification.RegistrationCore.BlindIsotropy.linear_image_blind
#print axioms Unification.RegistrationCore.BlindIsotropy.ballDirections_blind
#print axioms Unification.RegistrationCore.BlindIsotropy.finite_links_not_blind
#print axioms Unification.RegistrationCore.BlindIsotropy.single_direction_blind
#print axioms Unification.RegistrationCore.BlindIsotropy.single_direction_not_metric
#print axioms Unification.RegistrationCore.BlindIsotropy.klDiv_ne_zero_of_not_invariant
#print axioms Unification.RegistrationCore.BlindIsotropy.orbitAvg_smul
#print axioms Unification.RegistrationCore.BlindIsotropy.orbitAvg_sum
#print axioms Unification.RegistrationCore.BlindIsotropy.orbitAvg_ge
#print axioms Unification.RegistrationCore.BlindIsotropy.orbitAvg_of_invariant
#print axioms Unification.RegistrationCore.BlindIsotropy.relEnt_eq_klFun
#print axioms Unification.RegistrationCore.BlindIsotropy.relEnt_orbit_nonneg
#print axioms Unification.RegistrationCore.BlindIsotropy.relEnt_orbit_eq_zero_iff
#print axioms Unification.RegistrationCore.BlindIsotropy.mink_t0
#print axioms Unification.RegistrationCore.BlindIsotropy.t0_mem_sheet
#print axioms Unification.RegistrationCore.BlindIsotropy.mink_smul
#print axioms Unification.RegistrationCore.BlindIsotropy.mink_parallelogram
#print axioms Unification.RegistrationCore.BlindIsotropy.qf_parallelogram
#print axioms Unification.RegistrationCore.BlindIsotropy.lorentz_of_transitive
#print axioms Unification.RegistrationCore.BlindIsotropy.mink_two
#print axioms Unification.RegistrationCore.BlindIsotropy.mink_boost
#print axioms Unification.RegistrationCore.BlindIsotropy.boost_transitive
#print axioms Unification.RegistrationCore.BlindIsotropy.boost_invariant_form
#print axioms Unification.RegistrationCore.BlindIsotropy.gram_eta3
#print axioms Unification.RegistrationCore.BlindIsotropy.area_form_2p1
#print axioms Unification.RegistrationCore.BlindIsotropy.blind_field_metric
