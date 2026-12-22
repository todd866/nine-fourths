import Unification.Geometry.SmallBall
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Small spheres and balls of a slice of space, to second order

**Given.** The curvature tensor of a three-dimensional slice at a point (`SliceCurvature`), and a slice of space (`Slice`)
whose metric in normal coordinates there is `δᵢⱼ - ⅓ R_ikjl xᵏ xˡ` to second order (`jetMetric`).

**Proved.** `density_lim`: its volume density is `1 - Ric(x, x)/6` to second order. `Slice.mean_lims`: the means of the density
over small spheres and balls; only the scalar curvature enters. `equal_volume`: a small sphere that holds the volume of a flat
ball falls short of the flat sphere by half the scalar curvature, for each unit of the ball's weight. `Slice.round`,
`Slice.exists_radii`: slices of any curvature exist, and each has balls of every small volume.

These are limits. No error bound is given for a sphere of one given size.
-/

open MeasureTheory Metric Real

namespace Unification.Geometry.NormalJet

open Unification.EntanglementEquilibrium (areaDeficitCoefficient)

noncomputable section

/-! ## The curvature tensor of a 3-slice and its normal-coordinate jet -/

/-- A curvature tensor on a 3-slice at a point, in an orthonormal frame, with the antisymmetries of
a Riemann tensor. -/
structure SliceCurvature where
  R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  skew_first : ∀ i k j l, R i k j l = -R k i j l
  skew_last : ∀ i k j l, R i k j l = -R i k l j

namespace SliceCurvature

variable (S : SliceCurvature)

/-- `Ric_kl = Σᵢ R_ikil`. -/
def ric (k l : Fin 3) : ℝ := ∑ i, S.R i k i l

/-- The scalar curvature `R = Σ_k Ric_kk`. -/
def scal : ℝ := ∑ k, S.ric k k

/-- `Ric(x, x)`. -/
def ricQ (x : Fin 3 → ℝ) : ℝ := ∑ k, ∑ l, S.ric k l * x k * x l

/-- The metric of the 2-jet in normal coordinates: `h_ij(x) = δ_ij − ⅓ R_ikjl x^k x^l`. -/
def jetMetric (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1 / 3 * ∑ k, ∑ l, S.R i k j l * x k * x l

/-- The second-order volume density: `1 − Ric(x, x)/6`. -/
def jetDensity (x : Fin 3 → ℝ) : ℝ := 1 - S.ricQ x / 6

/-- **THEOREM**. `tr h(x) = 3 − ⅓ Ric(x, x)`. -/
theorem jetMetric_trace (x : Fin 3 → ℝ) :
    ∑ i, S.jetMetric x i i = 3 - S.ricQ x / 3 := by
  simp only [jetMetric, Matrix.of_apply, ite_true, Finset.sum_sub_distrib, ricQ, ric,
    ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∑ k, ∑ i, ∑ l, S.R i k i l * x k * x l = ∑ k, ∑ l, ∑ i, S.R i k i l * x k * x l :=
    Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [this]
  push_cast
  ring

/-- The jet's departure from `δ`: `E_ij(x) = −⅓ R_ikjl x^k x^l`. -/
def eps (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => -(1 / 3) * ∑ k, ∑ l, S.R i k j l * x k * x l

theorem eps_trace (x : Fin 3 → ℝ) : S.eps x 0 0 + S.eps x 1 1 + S.eps x 2 2 = -(S.ricQ x / 3) := by
  have h := S.jetMetric_trace x
  simp only [Fin.sum_univ_three, jetMetric, eps, Matrix.of_apply, ite_true] at h ⊢
  linarith

theorem jetMetric_smul (t : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    S.jetMetric (t • x) i j = (if i = j then 1 else 0) + t ^ 2 * S.eps x i j := by
  simp only [jetMetric, eps, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `0 ≤ 1 + s/2 − √(1 + s) ≤ s²/2` for `s ≥ −1`. -/
theorem sqrt_one_add_bound {s : ℝ} (hs : -1 ≤ s) :
    0 ≤ 1 + s / 2 - √(1 + s) ∧ 1 + s / 2 - √(1 + s) ≤ s ^ 2 / 2 := by
  set y := √(1 + s) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have e : 1 + s / 2 - y = (y - 1) ^ 2 / 2 := by nlinarith
  rw [e]
  refine ⟨by positivity, ?_⟩
  have hs' : s = (y - 1) * (y + 1) := by nlinarith
  rw [hs']
  have : (y - 1) ^ 2 * 1 ≤ (y - 1) ^ 2 * (y + 1) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); nlinarith
  nlinarith

end SliceCurvature

/-! ## The second moments of a Euclidean ball -/

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A linear isometry preserves integrals over a centred ball. -/
theorem ball_comp (L : E3 ≃ₗᵢ[ℝ] E3) (f : E3 → ℝ) (r : ℝ) :
    ∫ x in ball (0 : E3) r, f (L x) = ∫ x in ball (0 : E3) r, f x := by
  have hpre : L ⁻¹' (ball 0 r) = ball 0 r := by
    ext x; simp
  have := L.measurePreserving.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding f
    (ball 0 r)
  rw [hpre] at this
  exact this

/-- The reflection `x_k ↦ −x_k`. -/
def flipE (k : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flipE_apply (k i : Fin 3) (x : E3) : flipE k x i = if i = k then -x i else x i := by
  simp only [flipE, LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : i = k <;> simp [h]

/-- The swap of two coordinates. -/
def swapE (i j : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

theorem swapE_apply (i j k : Fin 3) (x : E3) : swapE i j x k = x (Equiv.swap i j k) := by
  simp only [swapE]
  change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) x).ofLp k = _
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft'_apply]

/-- **THEOREM**. The ball of radius `r ≥ 0` in `ℝ³` has volume `4πr³/3`. -/
theorem ball_volume_real {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : E3) r) = 4 * π * r ^ 3 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

theorem integrableOn_ball_of_continuous {f : E3 → ℝ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (ball (0 : E3) r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

/-- **THEOREM**. `∫_{|x|<r} |x|² = 4πr⁵/5`. -/
theorem ball_norm_sq {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in ball (0 : E3) r, ‖x‖ ^ 2 = 4 * π * r ^ 5 / 5 := by
  set g : ℝ → ℝ := fun t => if t < r then t ^ 2 else 0 with hg
  have h1 : ∫ x in ball (0 : E3) r, ‖x‖ ^ 2 = ∫ x : E3, g ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; ext x
    by_cases h : ‖x‖ < r <;> simp [hg, Set.indicator_of_mem, Set.indicator_of_notMem, h]
  have key := integral_fun_norm_addHaar (volume : Measure E3) g
  rw [h1, key, finrank_euclideanSpace, Fintype.card_fin, ball_volume_real zero_le_one]
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • g y =
      ∫ y in Set.Ioi (0 : ℝ), (Set.Iio r).indicator (fun y => y ^ 4) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [hg, Set.indicator_apply, Set.mem_Iio, smul_eq_mul]
    split_ifs <;> ring
  rw [h2, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, integral_pow]
  simp
  ring

theorem ball_moment_offdiag {i j : Fin 3} (hij : i ≠ j) (r : ℝ) :
    ∫ x in ball (0 : E3) r, x i * x j = 0 := by
  have h := ball_comp (flipE i) (fun x => x i * x j) r
  simp only [flipE_apply, ite_true, Ne.symm hij, ite_false] at h
  have : ∫ x in ball (0 : E3) r, -x i * x j = -∫ x in ball (0 : E3) r, x i * x j := by
    rw [← integral_neg]; congr 1; ext x; ring
  rw [this] at h
  linarith

theorem ball_moment_diag_eq (i j : Fin 3) (r : ℝ) :
    ∫ x in ball (0 : E3) r, x i * x i = ∫ x in ball (0 : E3) r, x j * x j := by
  have h := ball_comp (swapE i j) (fun x => x i * x i) r
  simp only [swapE_apply, Equiv.swap_apply_left] at h
  exact h.symm

/-- **THEOREM** (the second moments of the ball). `∫_{|x|<r} xᵢ xⱼ = δᵢⱼ · 4πr⁵/15`, `r ≥ 0`. -/
theorem ball_moment {r : ℝ} (hr : 0 ≤ r) (i j : Fin 3) :
    ∫ x in ball (0 : E3) r, x i * x j = if i = j then 4 * π * r ^ 5 / 15 else 0 := by
  split_ifs with hij
  · subst hij
    have hsum : ∫ x in ball (0 : E3) r, ‖x‖ ^ 2 =
        ∑ k : Fin 3, ∫ x in ball (0 : E3) r, x k * x k := by
      rw [← integral_finsetSum]
      · congr 1; ext x
        rw [EuclideanSpace.norm_sq_eq]
        simp [sq]
      · intro k _
        exact integrableOn_ball_of_continuous (by fun_prop) r
    rw [ball_norm_sq hr, Fin.sum_univ_three, ← ball_moment_diag_eq i 0, ← ball_moment_diag_eq i 1,
      ← ball_moment_diag_eq i 2] at hsum
    linarith
  · exact ball_moment_offdiag hij r

/-! ## Small spheres and balls -/

section Spheres

open Filter Topology Asymptotics Matrix

/-- The surface measure of the unit sphere. -/
abbrev dS : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere

/-- A function that scales with a power: its integral over the unit sphere from that over the unit ball. -/
theorem sphere_integral {f : E3 → ℝ} {k : ℕ} (hf : ∀ (s : ℝ) x, 0 < s → f (s • x) = s ^ k * f x) :
    ∫ ω, f ω ∂dS = (k + 3) * ∫ x in ball (0 : E3) 1, f x := by
  have h1 : ∫ s : Set.Ioi (0 : ℝ), (Set.Iio (1 : ℝ)).indicator (fun s => s ^ k) s ∂.volumeIoiPow 2 = 1 / (k + 3) := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
      integral_subtype_comap measurableSet_Ioi fun a : ℝ =>
        Real.toNNReal (a ^ 2) • (Set.Iio (1 : ℝ)).indicator (fun s => s ^ k) a,
      setIntegral_congr_fun (g := (Set.Iio (1 : ℝ)).indicator fun s => s ^ (k + 2)) measurableSet_Ioi fun a ha => ?_,
      setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    · simp; ring
    · simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg a), smul_eq_mul, Set.indicator_apply]
      split <;> ring
  have h := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (homeomorphUnitSphereProd E3).measurableEmbedding
    (fun p : sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) => f p.1 * (Set.Iio (1 : ℝ)).indicator (fun s => s ^ k) (p.2 : ℝ))
  rw [show Module.finrank ℝ E3 - 1 = 2 by rw [finrank_euclideanSpace, Fintype.card_fin],
    integral_prod_mul (fun ω : sphere (0 : E3) 1 => f ω)
      (fun s : Set.Ioi (0 : ℝ) => (Set.Iio (1 : ℝ)).indicator (fun s => s ^ k) (s : ℝ)), h1] at h
  have h0 : ∫ x in ball (0 : E3) 1, f x =
      ∫ x : ({0}ᶜ : Set E3), (ball (0 : E3) 1).indicator f x ∂(volume : Measure E3).comap (↑) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton,
      integral_indicator measurableSet_ball]
  have e : ∫ x in ball (0 : E3) 1, f x = (∫ ω, f ω ∂dS) * (1 / (k + 3)) := by
    rw [← h, h0]
    refine congrArg _ (funext fun x => ?_)
    have hx : 0 < ‖(x : E3)‖ := norm_pos_iff.mpr x.2
    have := hf ‖(x : E3)‖ (‖(x : E3)‖⁻¹ • (x : E3)) hx
    rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul] at this
    by_cases h1 : ‖(x : E3)‖ < 1
    · simp [h1, this, mul_comm]
    · simp [h1]
  rw [e]; field_simp

/-- A quadratic form over the unit ball and over the unit sphere: only its trace enters. -/
theorem quad_means (H : Fin 3 → Fin 3 → ℝ) :
    ∫ x in ball (0 : E3) 1, ∑ k, ∑ l, H k l * x k * x l = 4 * π / 15 * ∑ k, H k k ∧
      ∫ ω : sphere (0 : E3) 1, ∑ k, ∑ l, H k l * ω.1 k * ω.1 l ∂dS = 4 * π / 3 * ∑ k, H k k := by
  have h1 : ∫ x in ball (0 : E3) 1, ∑ k, ∑ l, H k l * x k * x l = 4 * π / 15 * ∑ k, H k k := by
    have hi : ∀ k l, Integrable (fun x : E3 => H k l * x k * x l) (volume.restrict (ball 0 1)) := fun k l =>
      integrableOn_ball_of_continuous (by fun_prop) 1
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hi k l]
    simp only [mul_assoc, integral_const_mul, ball_moment zero_le_one, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  refine ⟨h1, ?_⟩
  rw [sphere_integral (f := fun x : E3 => ∑ k, ∑ l, H k l * x k * x l) (k := 2) fun s x _ => ?_, h1]
  · push_cast; ring
  · simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem ball_real : (volume : Measure E3).real (ball 0 1) = 4 * π / 3 := by rw [ball_volume_real zero_le_one]; ring

theorem sphere_real : dS.real Set.univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, ball_real, finrank_euclideanSpace, Fintype.card_fin]; push_cast; ring

variable (S : SliceCurvature)

theorem ric_smul (r : ℝ) (x : Fin 3 → ℝ) : S.ricQ (r • x) = r ^ 2 * S.ricQ x := by
  simp only [SliceCurvature.ricQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem continuous_ric : Continuous fun x : E3 => S.ricQ x := by unfold SliceCurvature.ricQ; fun_prop

/-- The volume density of a metric with curvature `S` at the centre is `1 - Ric(x, x)/6`, to second order. -/
theorem density_lim {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hj : ∀ i j, (fun x : E3 => h x i j - S.jetMetric x i j) =o[𝓝 0] fun x => ‖x‖ ^ 2) :
    (fun x : E3 => √(h x).det - S.jetDensity x) =o[𝓝 0] fun x => ‖x‖ ^ 2 := by
  set N : E3 → ℝ := fun x => ‖x‖ ^ 2
  have hN : N =o[𝓝 0] fun _ => (1 : ℝ) := by
    rw [isLittleO_one_iff]
    exact (by fun_prop : Continuous N).tendsto' 0 0 (by simp [N])
  have hx : ∀ k, (fun x : E3 => x k) =O[𝓝 0] fun x => ‖x‖ := fun k =>
    .of_bound 1 (.of_forall fun x => by rw [one_mul, norm_norm]; exact PiLp.norm_apply_le x k)
  have he : ∀ i j, (fun x : E3 => S.eps x i j) =O[𝓝 0] N := fun i j => by
    show (fun x : E3 => -(1 / 3) * ∑ k, ∑ l, S.R i k j l * x k * x l) =O[𝓝 0] N
    refine IsBigO.const_mul_left (IsBigO.fun_sum fun k _ => IsBigO.fun_sum fun l _ => ?_) _
    simpa [N, sq] using ((hx k).const_mul_left (S.R i k j l)).mul (hx l)
  set y : Fin 3 → Fin 3 → E3 → ℝ := fun i j x => h x i j - if i = j then 1 else 0 with hy
  have ey : ∀ i j x, y i j x = (h x i j - S.jetMetric x i j) + S.eps x i j := fun i j x => by
    have := S.jetMetric_smul 1 x i j
    rw [one_smul, one_pow, one_mul] at this
    rw [hy, this]; ring
  have hO : ∀ i j, y i j =O[𝓝 0] N := fun i j =>
    ((hj i j).isBigO.add (he i j)).congr_left fun x => (ey i j x).symm
  have ho : ∀ i j, y i j =o[𝓝 0] fun _ => (1 : ℝ) := fun i j => (hO i j).trans_isLittleO hN
  have h2 : ∀ a b c d, (fun x => y a b x * y c d x) =o[𝓝 0] N := fun a b c d => by
    simpa using (ho a b).mul_isBigO (hO c d)
  have h3 : ∀ a b c d e f, (fun x => y a b x * y c d x * y e f x) =o[𝓝 0] N := fun a b c d e f => by
    simpa using (h2 a b c d).mul_isBigO (ho e f).isBigO
  have hd : (fun x => (h x).det - (1 - S.ricQ x / 3)) =o[𝓝 0] N := by
    have := (((((((((((hj 0 0).add (hj 1 1)).add (hj 2 2)).add (h2 0 0 1 1)).add (h2 0 0 2 2)).add (h2 1 1 2 2)).add
      (h3 0 0 1 1 2 2)).sub (h2 0 1 1 0)).sub (h2 0 2 2 0)).sub (h2 1 2 2 1)).sub (h3 0 0 1 2 2 1)).sub
      (h3 0 1 1 0 2 2)
    refine (((this.add (h3 0 1 1 2 2 0)).add (h3 0 2 1 0 2 1)).sub (h3 0 2 1 1 2 0)).congr_left fun x => ?_
    have e0 := ey 0 0 x; have e1 := ey 1 1 x; have e2 := ey 2 2 x
    have g : ∀ i j, h x i j = y i j x + if i = j then 1 else 0 := fun i j => by simp [hy]
    rw [Matrix.det_fin_three]
    simp only [g] at e0 e1 e2 ⊢
    simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false] at e0 e1 e2 ⊢
    linear_combination (-1 : ℝ) * e0 - e1 - e2 - S.eps_trace x
  have hs : (fun x => (h x).det - 1) =O[𝓝 0] N := by
    refine (hd.isBigO.add (((he 0 0).add (he 1 1)).add (he 2 2))).congr_left fun x => ?_
    linear_combination S.eps_trace x
  have hs1 : (fun x => (h x).det - 1) =o[𝓝 0] fun _ => (1 : ℝ) := hs.trans_isLittleO hN
  have hr : (fun x => √(h x).det - (1 + ((h x).det - 1) / 2)) =o[𝓝 0] N := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) (by simpa using hs1.mul_isBigO hs)
    filter_upwards [((isLittleO_one_iff ℝ).mp hs1).eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with x hx1
    obtain ⟨b0, b1⟩ := SliceCurvature.sqrt_one_add_bound (le_of_lt hx1)
    rw [add_sub_cancel] at b0 b1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul_self, abs_sub_comm, abs_of_nonneg b0]
    nlinarith [sq_nonneg ((h x).det - 1)]
  refine (hr.add (hd.const_mul_left (1 / 2))).congr_left fun x => ?_
  rw [SliceCurvature.jetDensity]; ring

/-- The mean of such a density over small copies of the unit ball, or of the unit sphere, to second order. -/
theorem mean_lim {q : E3 → ℝ} (hc : Continuous q)
    (hq : (fun x : E3 => q x - S.jetDensity x) =o[𝓝 0] fun x => ‖x‖ ^ 2) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (φ : X → E3) (h1 : ∀ᵐ y ∂μ, ‖φ y‖ ≤ 1)
    (hint : ∀ f : E3 → ℝ, Continuous f → Integrable (fun y => f (φ y)) μ) :
    Tendsto (fun r : ℝ => (∫ y, q (r • φ y) ∂μ - μ.real Set.univ) / r ^ 2) (𝓝[≠] 0)
      (𝓝 (-(∫ y, S.ricQ (φ y) ∂μ) / 6)) := by
  have key : (fun r : ℝ => ∫ y, (q (r • φ y) - S.jetDensity (r • φ y : E3)) ∂μ) =o[𝓝 0] fun r : ℝ => r ^ 2 := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    have hM : 0 < μ.real Set.univ + 1 := by positivity
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp hq (div_pos hε hM))
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with r hr
    rw [mem_ball_zero_iff] at hr
    refine (norm_integral_le_of_norm_le_const (C := ε / (μ.real Set.univ + 1) * ‖r ^ 2‖) ?_).trans ?_
    · filter_upwards [h1] with y hy
      have hy' : ‖r • φ y‖ ≤ ‖r‖ := by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg r) hy
      refine (h (by rw [dist_zero_right]; exact hy'.trans_lt hr)).trans ?_
      rw [norm_pow, norm_norm, norm_pow]
      gcongr
    · rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]
      nlinarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
  have h := key.tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine ((h.add_const (-(∫ y, S.ricQ (φ y) ∂μ) / 6)).congr' ?_).trans_eq (by rw [zero_add])
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : r ≠ 0 := hr
  have hj : ∫ y, S.jetDensity (r • φ y : E3) ∂μ = μ.real Set.univ - r ^ 2 * (∫ y, S.ricQ (φ y) ∂μ) / 6 := by
    have : ∀ y, S.jetDensity (r • φ y : E3) = 1 - r ^ 2 / 6 * S.ricQ (φ y) := fun y => by
      show 1 - S.ricQ (r • (φ y : Fin 3 → ℝ)) / 6 = _
      rw [ric_smul]; ring
    simp only [this]
    rw [integral_sub (integrable_const _) ((hint _ (continuous_ric S)).const_mul _), integral_const, smul_eq_mul, mul_one,
      integral_const_mul]
    ring
  rw [integral_sub (hint (fun x => q (r • x)) (by fun_prop)) (hint (fun x => S.jetDensity (r • x : E3)) ?_), hj]
  · field_simp; ring
  · show Continuous fun x : E3 => 1 - S.ricQ (r • x : E3) / 6
    exact continuous_const.sub (((continuous_ric S).comp (continuous_const_smul r)).div_const 6)

/-- **Equal volume.** The sphere of radius `r n` has area `4πr² a(r)` and holds the volume `(4π/3)r³ b(r)`, with the
second-order terms of a slice of scalar curvature `R`. If it holds the volume of the flat ball of radius `ℓ n`, it falls
short of the flat sphere by `R/2` for each unit of weight. -/
theorem equal_volume {a b : ℝ → ℝ} {R : ℝ} (ha : Tendsto (fun r => (a r - 1) / r ^ 2) (𝓝[>] 0) (𝓝 (-R / 18)))
    (hb : Tendsto (fun r => (b r - 1) / r ^ 2) (𝓝[>] 0) (𝓝 (-R / 30))) {r ℓ : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (hℓ : ∀ n, 0 < ℓ n) (hV : ∀ᶠ n in atTop, r n ^ 3 * b (r n) = ℓ n ^ 3) :
    Tendsto (fun n => (4 * π * ℓ n ^ 2 - 4 * π * r n ^ 2 * a (r n)) / areaDeficitCoefficient 4 (ℓ n)) atTop
      (𝓝 (R / 2)) := by
  have hr0 : ∀ᶠ n in atTop, 0 < r n := hr.eventually self_mem_nhdsWithin
  have h1 : Tendsto (fun n => ((ℓ n / r n) ^ 3 - 1) / r n ^ 2) atTop (𝓝 (-R / 30)) := by
    refine (hb.comp hr).congr' ?_
    filter_upwards [hr0, hV] with n h0 h
    rw [Function.comp_apply, div_pow, ← h, mul_div_cancel_left₀ _ (pow_pos h0 3).ne']
  have h0 : Tendsto (fun n => (ℓ n / r n) ^ 3 - 1) atTop (𝓝 0) := by
    have := h1.mul ((tendsto_nhds_of_tendsto_nhdsWithin hr).pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hr0] with n h; field_simp
  have ht : Tendsto (fun n => ℓ n / r n) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h0.norm)
    filter_upwards [hr0] with n h
    have : 0 < ℓ n / r n := div_pos (hℓ n) h
    rw [show (ℓ n / r n) ^ 3 - 1 = (ℓ n / r n - 1) * ((ℓ n / r n) ^ 2 + ℓ n / r n + 1) by ring, norm_mul]
    refine le_mul_of_one_le_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith
  have h2 := (((h1.mul ((ht.add_const 1).div (((ht.pow 2).add ht).add_const 1) (by norm_num))).sub (ha.comp hr)).const_mul
    15).div (ht.pow 4) (by norm_num)
  refine (h2.congr' ?_).trans_eq (by norm_num; ring)
  filter_upwards [hr0] with n h
  have := hℓ n
  have h3 : (ℓ n / r n) ^ 2 + ℓ n / r n + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, Pi.div_apply]
  rw [Unification.Geometry.SmallBall.areaDeficitCoefficient_four]
  field_simp
  ring

end Spheres

/-- The constant-curvature tensor `R_ikjl = k (δ_ij δ_kl − δ_il δ_kj)`. -/
def constCurv (k : ℝ) : SliceCurvature where
  R i a j l := k * ((if i = j then 1 else 0) * (if a = l then 1 else 0) -
    (if i = l then 1 else 0) * (if a = j then 1 else 0))
  skew_first i a j l := by
    by_cases h1 : i = j <;> by_cases h2 : a = l <;> by_cases h3 : i = l <;> by_cases h4 : a = j <;>
      simp [h1, h2, h3, h4] <;> subst_vars <;> simp_all
  skew_last i a j l := by ring

/-- **THEOREM**. `R = 6k`: section AE's slice of curvature `K` has `R = 6K`. -/
theorem scal_constCurv (k : ℝ) : (constCurv k).scal = 6 * k := by
  simp only [SliceCurvature.scal, SliceCurvature.ric, constCurv, Fin.sum_univ_three]
  simp
  ring

/-! ## A slice of space -/

open Filter Topology Asymptotics Matrix

local notation "η₄" => (Unification.Jacobson.minkowskiMatrix 4 : Matrix (Fin 4) (Fin 4) ℝ)

/-- **A slice of space near a point**, in normal coordinates. `F x` holds the three coordinate directions at `x`, read in
some rest frame there, so `(F x)ᵀ η F x` is the slice's metric. Lines through the centre are straight and of unit speed
(`radial`), and `K` is the curvature at the centre (`jet`). Only what happens near the centre is used. -/
structure Slice where
  F : E3 → Matrix (Fin 4) (Fin 3) ℝ
  K : SliceCurvature
  cont : Continuous fun x => (F x)ᵀ * η₄ * F x
  radial : ∀ x : E3, ((F x)ᵀ * η₄ * F x) *ᵥ x = x
  jet : ∀ i j, (fun x : E3 => ((F x)ᵀ * η₄ * F x) i j - K.jetMetric x i j) =o[𝓝 0] fun x => ‖x‖ ^ 2

namespace Slice

variable (X : Slice)

/-- The metric of the slice. -/
def g (x : E3) : Matrix (Fin 3) (Fin 3) ℝ := (X.F x)ᵀ * η₄ * X.F x

/-- The volume of the ball of radius `r`. -/
def vol (r : ℝ) : ℝ := ∫ x in ball (0 : E3) r, √(X.g x).det

theorem g_symm (x : E3) : (X.g x).IsSymm := by
  unfold g IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, (Unification.Jacobson.minkowskiMatrix_isSymm 4).eq,
    Matrix.mul_assoc]

theorem continuous_det : Continuous fun x => (X.g x).det := X.cont.matrix_det

theorem det_pos : ∀ᶠ x in 𝓝 (0 : E3), 0 < (X.g x).det := by
  have h0 : X.g 0 = 1 := by
    ext i j
    have h := (isLittleO_iff.mp (X.jet i j) one_pos).self_of_nhds
    have e := X.K.jetMetric_smul 0 0 i j
    rw [smul_zero] at e
    simp only [norm_zero, show ((0 : E3) : Fin 3 → ℝ) = 0 from rfl, e] at h
    simp [Matrix.one_apply] at h ⊢
    exact sub_eq_zero.mp h
  exact X.continuous_det.continuousAt.eventually (Ioi_mem_nhds (by simp only [h0, det_one]; exact one_pos))

/-- The mean of `√(det g)` over the sphere of radius `r`, and over its ball. -/
def mean (r : ℝ) : ℝ := (∫ ω, √(X.g (r • ω.1)).det ∂dS) / (4 * π)

@[inherit_doc mean]
def ballMean (r : ℝ) : ℝ := (∫ x in ball (0 : E3) 1, √(X.g (r • x)).det) / (4 * π / 3)

/-- Both means to second order. -/
theorem mean_lims : Tendsto (fun r => (X.mean r - 1) / r ^ 2) (𝓝[>] 0) (𝓝 (-X.K.scal / 18)) ∧
    Tendsto (fun r => (X.ballMean r - 1) / r ^ 2) (𝓝[>] 0) (𝓝 (-X.K.scal / 30)) := by
  have hπ := Real.pi_ne_zero
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have hq := density_lim X.K X.jet
  have hc := X.continuous_det.sqrt
  have : IsFiniteMeasure ((volume : Measure E3).restrict (ball (0 : E3) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have A := (mean_lim X.K hc hq dS (fun ω => ω.1) (.of_forall fun ω => (norm_eq_of_mem_sphere ω).le) fun f hf =>
    (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono_left hle
  have V := (mean_lim X.K hc hq (volume.restrict (ball (0 : E3) 1)) id (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using (mem_ball_zero_iff.mp hx).le) fun f hf =>
      integrableOn_ball_of_continuous hf 1).mono_left hle
  simp only [id, SliceCurvature.ricQ, (quad_means X.K.ric).1, (quad_means X.K.ric).2, sphere_real,
    measureReal_restrict_apply_univ, ball_real] at A V
  constructor
  · refine ((A.div_const (4 * π)).congr' (.of_forall fun r => ?_)).trans_eq ?_
    · unfold mean g; field_simp
    · unfold SliceCurvature.scal; field_simp; ring_nf
  · refine ((V.div_const (4 * π / 3)).congr' (.of_forall fun r => ?_)).trans_eq ?_
    · unfold ballMean g; field_simp
    · unfold SliceCurvature.scal; field_simp; ring_nf

theorem vol_eq {r : ℝ} (hr : 0 < r) : X.vol r = 4 * π / 3 * (r ^ 3 * X.ballMean r) := by
  have e := Measure.setIntegral_comp_smul_of_pos volume (fun x => √(X.g x).det) (ball (0 : E3) 1) hr
  rw [smul_unitBall_of_pos hr, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at e
  have := Real.pi_ne_zero; have := hr.ne'
  rw [vol, ballMean, e]; field_simp

/-- The frame of a slice of curvature `k` at the centre. -/
def roundF (k : ℝ) (x : E3) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![0, 0, 0; 1 - k / 6 * (x 1 ^ 2 + x 2 ^ 2), k / 6 * (x 0 * x 1), k / 6 * (x 0 * x 2);
    k / 6 * (x 0 * x 1), 1 - k / 6 * (x 0 ^ 2 + x 2 ^ 2), k / 6 * (x 1 * x 2);
    k / 6 * (x 0 * x 2), k / 6 * (x 1 * x 2), 1 - k / 6 * (x 0 ^ 2 + x 1 ^ 2)]

theorem roundF_metric (k : ℝ) (x : E3) (i j : Fin 3) : ((roundF k x)ᵀ * η₄ * roundF k x) i j =
    (constCurv k).jetMetric x i j + k ^ 2 / 36 * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) *
      ((if i = j then x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 else 0) - x i * x j)) := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Unification.Jacobson.minkowskiMatrix, diagonal_apply,
    Fin.sum_univ_succ, roundF, SliceCurvature.jetMetric, constCurv] <;> ring

/-- Slices of any curvature at the centre exist. -/
def round (k : ℝ) : Slice where
  F := roundF k
  K := constCurv k
  cont := by
    refine continuous_matrix fun i j => ?_
    simp only [roundF_metric, SliceCurvature.jetMetric, constCurv]
    split_ifs <;> fun_prop
  radial x := by
    ext i
    simp only [mulVec, dotProduct, roundF_metric, SliceCurvature.jetMetric, constCurv, of_apply, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  jet i j := by
    simp only [roundF_metric, add_sub_cancel_left]
    have hx : ∀ k, (fun x : E3 => x k) =O[𝓝 0] fun x => ‖x‖ := fun k =>
      .of_bound 1 (.of_forall fun x => by rw [one_mul, norm_norm]; exact PiLp.norm_apply_le x k)
    have hp : ∀ i j, (fun x : E3 => x i * x j) =O[𝓝 0] fun x => ‖x‖ ^ 2 := fun i j => by
      simpa [sq] using (hx i).mul (hx j)
    have hN : (fun x : E3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
      simpa [sq] using ((hp 0 0).add (hp 1 1)).add (hp 2 2)
    have h1 : (fun x : E3 => ‖x‖ ^ 2) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]; exact (by fun_prop : Continuous fun x : E3 => ‖x‖ ^ 2).tendsto' 0 0 (by simp)
    refine IsLittleO.const_mul_left ?_ _
    have h2 : (fun x : E3 => (if i = j then x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 else 0) - x i * x j) =O[𝓝 0]
        fun x => ‖x‖ ^ 2 := by
      split
      · exact hN.sub (hp i j)
      · exact (isBigO_zero _ _).sub (hp i j)
    simpa using (hN.trans_isLittleO h1).mul_isBigO h2

/-- Every small volume is that of a ball of the slice. -/
theorem exists_radius (X : Slice) :
    ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∃ r, 0 < r ∧ r ≤ 2 * ℓ ∧ X.vol r = 4 * π * ℓ ^ 3 / 3 := by
  have hπ := Real.pi_pos
  set J : ℝ → ℝ := fun r => ∫ x in closedBall (0 : E3) 1, √(X.g (r • x)).det
  have hJ : Continuous J := continuous_parametric_integral_of_continuous (f := fun (r : ℝ) (x : E3) => √(X.g (r • x)).det)
    (X.continuous_det.sqrt.comp (continuous_fst.smul continuous_snd)) (isCompact_closedBall _ _)
  have eJ : ∀ r, 4 * π / 3 * X.ballMean r = J r := fun r => by
    rw [ballMean, mul_div_cancel₀ _ (by positivity)]
    exact setIntegral_congr_set (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball _ _ _).le measurableSet_ball.nullMeasurableSet
        measure_closedBall_lt_top.ne)
  have hv : ∀ r, 0 < r → X.vol r = r ^ 3 * J r := fun r hr => by rw [X.vol_eq hr, ← eJ]; ring
  have h1 : Tendsto X.ballMean (𝓝[>] 0) (𝓝 1) := by
    have := (X.mean_lims.2.mul ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left nhdsWithin_le_nhds)).add_const 1
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have : r ≠ 0 := ne_of_gt hr
    field_simp; ring
  have h2 : Tendsto (fun ℓ : ℝ => 2 * ℓ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    exact mul_pos two_pos (Set.mem_Ioi.mp hℓ)
  filter_upwards [self_mem_nhdsWithin, (h1.comp h2).eventually (lt_mem_nhds (show (1 / 8 : ℝ) < 1 by norm_num))]
    with ℓ hℓ h8
  have hℓ : 0 < ℓ := hℓ
  have h8 : 1 / 8 < X.ballMean (2 * ℓ) := h8
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * ℓ)
    ((continuous_pow 3).mul hJ).continuousOn (show 4 * π * ℓ ^ 3 / 3 ∈ _ from ⟨by simp; positivity, by
      show _ ≤ (2 * ℓ) ^ 3 * J (2 * ℓ)
      rw [← eJ]
      have : 0 < 4 * π / 3 * (2 * ℓ) ^ 3 := by positivity
      nlinarith⟩)
  have h0 : 0 < r := lt_of_le_of_ne hr.1 fun h => by
    have : (4 : ℝ) * π * ℓ ^ 3 / 3 = 0 := by rw [← e, ← h]; simp
    have : 0 < 4 * π * ℓ ^ 3 / 3 := by positivity
    linarith
  exact ⟨r, h0, hr.2, (hv r h0).trans e⟩

/-- Balls of any given small volumes. -/
theorem exists_radii (X : Slice) {ℓ : ℕ → ℝ} (h0 : ∀ n, 0 < ℓ n) (hℓ : Tendsto ℓ atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ ∀ᶠ n in atTop, X.vol (r n) = 4 * π * ℓ n ^ 3 / 3 := by
  have hex := (tendsto_nhdsWithin_iff.mpr ⟨hℓ, .of_forall h0⟩).eventually X.exists_radius
  choose! r hr using fun n (h : ∃ r, 0 < r ∧ r ≤ 2 * ℓ n ∧ X.vol r = 4 * π * ℓ n ^ 3 / 3) => h
  have hr := hex.mono hr
  refine ⟨r, tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (hr.mono fun n h => h.1.le) (hr.mono fun n h => h.2.1) ?_,
    hr.mono fun n h => h.1⟩, hr.mono fun n h => h.2.2⟩
  simpa using hℓ.const_mul 2

end Slice

end

end Unification.Geometry.NormalJet

#print axioms Unification.Geometry.NormalJet.equal_volume
#print axioms Unification.Geometry.NormalJet.Slice.mean_lims
#print axioms Unification.Geometry.NormalJet.Slice.exists_radii
