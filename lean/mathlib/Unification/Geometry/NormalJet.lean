import Unification.Geometry.SmallBall
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The small ball of a slice from its curvature at the centre: only the scalar enters (section AN, step 1)

Section AN of `docs/archive/REGISTRATION_HEAT_LOG.md`. Section AE proved the fixed-volume area
deficit of a small ball for slices of constant curvature. A slice that is not constant-curvature
(the slice orthogonal to a boosted rest frame) is described at its centre `p` by its 2-jet in normal
coordinates, `h_ij(x) = δ_ij − ⅓ R_ikjl x^k x^l` (DEFINITION of the 2-jet with curvature tensor
`R_ikjl`, `jetMetric`; COMPARISON: Riemann normal coordinates). Here the ball's volume and the
sphere's area are computed from that jet, and only the scalar curvature `R` survives.

**The model.** `SliceCurvature`: a tensor `R_ikjl` on `Fin 3` with the antisymmetries of a Riemann
tensor. `ric k l = Σᵢ R_ikil`, `scal = Σ_k ric k k`.
* `jetMetric_radial` (THEOREM): `h(x) x = x` exactly. The radial direction is unit and orthogonal to
  the coordinate spheres (Gauss's lemma holds exactly for the jet), so the area of the coordinate
  sphere of radius `r` is `dV/dr`.
* `jetMetric_trace` (THEOREM): `tr h(x) = 3 − ⅓ Ric(x, x)`. `det_jet` (THEOREM):
  `det h(t x) = 1 − ⅓ t² Ric(x, x) + t⁴ c₂ + t⁶ c₃`. `sqrt_det_jet` (THEOREM): along every ray,
  `|√det h(t x) − (1 − t² Ric(x, x)/6)| ≤ M' t⁴` with an explicit `M'`: the volume density to second
  order is `jetDensity x = 1 − Ric(x, x)/6`.
* `ball_moment` (THEOREM): `∫_{|x|<r} xᵢ xⱼ = δᵢⱼ · 4πr⁵/15` on Euclidean `ℝ³`
  (`integral_fun_norm_addHaar` for the trace; reflections and swaps, which preserve Lebesgue
  measure and the ball, for the rest).
* `jetVolume S r = ∫_{|x|<r} jetDensity` (DEFINITION: the ball's volume to second order);
  `jetArea S r = d/dr jetVolume S r` (DEFINITION: the sphere's area, by `jetMetric_radial`).
  `jetVolume_eq`: `jetVolume = (4π/3) r³ (1 − R r²/30)`; `jetArea_eq`:
  `jetArea = 4π r² (1 − R r²/18)`. `only_scalar`: two slices with the same scalar curvature have
  the same jet volume and jet area: the trace-free Ricci tensor drops out.
* `constCurv`, `scal_constCurv`: the constant-curvature tensor `k(δᵢⱼδₖₗ − δᵢₗδₖⱼ)` has `R = 6k`;
  `ae_check_area`, `ae_check_volume`: AE's exact areas and volumes agree with the jet's to
  `4πk²r⁶/15` and `πk²r⁷/30`.
* `polyVolume K r = (4π/3)(r³ − Kr⁵/5)`, `polyArea K r = 4π(r² − Kr⁴/3)`, `K = R/6`.
  `exists_poly_fixed_volume`, `poly_deficit_bound`: at fixed volume, with `16|K|ℓ² ≤ 1` and the
  radius at most `2ℓ`, `|δA + (4πℓ⁴/15)(R/2)| ≤ (6π/5)(R/6)²ℓ⁶`. `jet_deficit`: the same for
  `jetArea`, `jetVolume`.

**What is not shown.** That the jet is the 2-jet of an actual metric in normal coordinates, and the
remainder beyond second order for a metric that is not exactly quadratic: the volume and area here
are those of the second-order density (stated as such), not of `√det h` itself. The pointwise
remainder of the density along rays is `sqrt_det_jet`; its integral over the ball and the induced
surface measure of the coordinate sphere are not formalised.
-/

open MeasureTheory Metric Real

namespace Unification.Geometry.NormalJet

open Unification.Geometry.SmallBall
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

/-- **THEOREM** (Gauss's lemma for the jet, exact). `h(x) x = x`. -/
theorem jetMetric_radial (x : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, S.jetMetric x i j * x j = x i := by
  have hz : ∀ k, ∑ j, ∑ l, S.R i k j l * x j * x l = 0 := by
    intro k
    set T := ∑ j, ∑ l, S.R i k j l * x j * x l with hT
    have : T = -T := by
      conv_lhs => rw [hT, Finset.sum_comm]
      rw [hT, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [S.skew_last]; ring
    linarith
  simp only [jetMetric, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, 1 / 3 * (∑ k, ∑ l, S.R i k j l * x k * x l) * x j =
      1 / 3 * ∑ k, x k * ∑ l, ∑ j, S.R i k j l * x j * x l := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hz' : ∀ k, ∑ l, ∑ j, S.R i k j l * x j * x l = 0 := fun k => by
    rw [Finset.sum_comm]; exact hz k
  rw [this]
  simp [hz']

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

/-- `σ₂` of the jet's departure. -/
def c₂ (x : Fin 3 → ℝ) : ℝ :=
  S.eps x 0 0 * S.eps x 1 1 - S.eps x 0 1 * S.eps x 1 0 + S.eps x 0 0 * S.eps x 2 2 -
    S.eps x 0 2 * S.eps x 2 0 + S.eps x 1 1 * S.eps x 2 2 - S.eps x 1 2 * S.eps x 2 1

/-- `det` of the jet's departure. -/
def c₃ (x : Fin 3 → ℝ) : ℝ := (S.eps x).det

/-- **THEOREM**. `det h(t x) = 1 − ⅓ t² Ric(x, x) + t⁴ c₂(x) + t⁶ c₃(x)`. -/
theorem det_jet (t : ℝ) (x : Fin 3 → ℝ) :
    (S.jetMetric (t • x)).det = 1 - t ^ 2 * (S.ricQ x / 3) + t ^ 4 * S.c₂ x + t ^ 6 * S.c₃ x := by
  have htr := S.eps_trace x
  rw [Matrix.det_fin_three, c₃, Matrix.det_fin_three]
  simp only [jetMetric_smul, c₂]
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  linear_combination t ^ 2 * htr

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

/-- **THEOREM** (the second-order volume density). Along every ray, with
`M = |Ric(x, x)|/3 + |c₂(x)| + |c₃(x)|`, for `|t| ≤ 1` and `t² M ≤ 1`:
`|√det h(t x) − (1 − t² Ric(x, x)/6)| ≤ t⁴ (M²/2 + M/2)`. -/
theorem sqrt_det_jet (x : Fin 3 → ℝ) {t : ℝ} (ht : |t| ≤ 1)
    (hM : t ^ 2 * (|S.ricQ x| / 3 + |S.c₂ x| + |S.c₃ x|) ≤ 1) :
    |√(S.jetMetric (t • x)).det - (1 - t ^ 2 * S.ricQ x / 6)| ≤
      t ^ 4 * ((|S.ricQ x| / 3 + |S.c₂ x| + |S.c₃ x|) ^ 2 / 2 +
        (|S.ricQ x| / 3 + |S.c₂ x| + |S.c₃ x|) / 2) := by
  set M := |S.ricQ x| / 3 + |S.c₂ x| + |S.c₃ x| with hMdef
  set s := -(t ^ 2 * (S.ricQ x / 3)) + t ^ 4 * S.c₂ x + t ^ 6 * S.c₃ x with hsdef
  have ht2 : t ^ 2 ≤ 1 := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [this]; nlinarith [abs_nonneg t]
  have ht2' : 0 ≤ t ^ 2 := sq_nonneg t
  have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith
  have ht6 : t ^ 6 ≤ t ^ 4 := by nlinarith [pow_nonneg ht2' 2]
  have ht4' : 0 ≤ t ^ 4 := by positivity
  have ht6' : 0 ≤ t ^ 6 := by positivity
  -- `|s| ≤ t² M`
  have hq : |s + t ^ 2 * (S.ricQ x / 3)| ≤ t ^ 4 * (|S.c₂ x| + |S.c₃ x|) := by
    rw [hsdef]
    have e : -(t ^ 2 * (S.ricQ x / 3)) + t ^ 4 * S.c₂ x + t ^ 6 * S.c₃ x + t ^ 2 * (S.ricQ x / 3) =
        t ^ 4 * S.c₂ x + t ^ 6 * S.c₃ x := by ring
    rw [e]
    calc |t ^ 4 * S.c₂ x + t ^ 6 * S.c₃ x| ≤ |t ^ 4 * S.c₂ x| + |t ^ 6 * S.c₃ x| := abs_add_le _ _
      _ = t ^ 4 * |S.c₂ x| + t ^ 6 * |S.c₃ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht4', abs_of_nonneg ht6']
      _ ≤ t ^ 4 * |S.c₂ x| + t ^ 4 * |S.c₃ x| := by
          gcongr
      _ = _ := by ring
  have hs1 : |s| ≤ t ^ 2 * M := by
    have h1 : |t ^ 2 * (S.ricQ x / 3)| = t ^ 2 * (|S.ricQ x| / 3) := by
      rw [abs_mul, abs_of_nonneg ht2', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc |s| = |(s + t ^ 2 * (S.ricQ x / 3)) - t ^ 2 * (S.ricQ x / 3)| := by ring_nf
      _ ≤ |s + t ^ 2 * (S.ricQ x / 3)| + |t ^ 2 * (S.ricQ x / 3)| := abs_sub _ _
      _ ≤ t ^ 4 * (|S.c₂ x| + |S.c₃ x|) + t ^ 2 * (|S.ricQ x| / 3) := by rw [h1]; gcongr
      _ ≤ t ^ 2 * (|S.c₂ x| + |S.c₃ x|) + t ^ 2 * (|S.ricQ x| / 3) := by
          gcongr
      _ = t ^ 2 * M := by rw [hMdef]; ring
  have hsm : -1 ≤ s := by
    have := neg_abs_le s; linarith
  have hdet : (S.jetMetric (t • x)).det = 1 + s := by rw [det_jet, hsdef]; ring
  rw [hdet]
  obtain ⟨b0, b1⟩ := sqrt_one_add_bound hsm
  have e : √(1 + s) - (1 - t ^ 2 * S.ricQ x / 6) =
      -(1 + s / 2 - √(1 + s)) + (s + t ^ 2 * (S.ricQ x / 3)) / 2 := by ring
  rw [e]
  have hM0 : 0 ≤ M := by positivity
  calc |-(1 + s / 2 - √(1 + s)) + (s + t ^ 2 * (S.ricQ x / 3)) / 2|
      ≤ |-(1 + s / 2 - √(1 + s))| + |(s + t ^ 2 * (S.ricQ x / 3)) / 2| := abs_add_le _ _
    _ = (1 + s / 2 - √(1 + s)) + |s + t ^ 2 * (S.ricQ x / 3)| / 2 := by
        rw [abs_neg, abs_of_nonneg b0, abs_div, abs_two]
    _ ≤ s ^ 2 / 2 + t ^ 4 * (|S.c₂ x| + |S.c₃ x|) / 2 := by gcongr
    _ ≤ (t ^ 2 * M) ^ 2 / 2 + t ^ 4 * M / 2 := by
        have hss : s ^ 2 ≤ (t ^ 2 * M) ^ 2 := by
          rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
        have hc : |S.c₂ x| + |S.c₃ x| ≤ M := by rw [hMdef]; have := abs_nonneg (S.ricQ x); linarith
        gcongr
    _ = t ^ 4 * (M ^ 2 / 2 + M / 2) := by ring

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

/-! ## The jet's volume and area: only the scalar curvature enters -/

namespace SliceCurvature

variable (S : SliceCurvature)

/-- The ball's volume to second order: `∫_{|x|<r} (1 − Ric(x, x)/6) dx`. -/
def jetVolume (r : ℝ) : ℝ := ∫ x in ball (0 : E3) r, S.jetDensity (fun i => x i)

/-- The coordinate sphere's area to second order: `dV/dr` (the radial direction is unit and
orthogonal to the spheres, `jetMetric_radial`). -/
def jetArea (r : ℝ) : ℝ := deriv S.jetVolume r

/-- `(4π/3)(r³ − K r⁵/5)`. -/
def _root_.Unification.Geometry.NormalJet.polyVolume (K r : ℝ) : ℝ := 4 * π / 3 * (r ^ 3 - K * r ^ 5 / 5)

/-- `4π(r² − K r⁴/3)`. -/
def _root_.Unification.Geometry.NormalJet.polyArea (K r : ℝ) : ℝ := 4 * π * (r ^ 2 - K * r ^ 4 / 3)

/-- **THEOREM**. `jetVolume S r = (4π/3)(r³ − (R/6) r⁵/5) = (4π/3) r³ (1 − R r²/30)`. -/
theorem jetVolume_eq {r : ℝ} (hr : 0 ≤ r) : S.jetVolume r = polyVolume (S.scal / 6) r := by
  have hint : ∀ k l : Fin 3, IntegrableOn (fun x : E3 => S.ric k l * x k * x l) (ball 0 r) :=
    fun k l => integrableOn_ball_of_continuous (by fun_prop) r
  have hint2 : ∀ k : Fin 3, IntegrableOn (fun x : E3 => ∑ l, S.ric k l * x k * x l) (ball 0 r) :=
    fun k => integrable_finsetSum _ fun l _ => hint k l
  have hsum : IntegrableOn (fun x : E3 => ∑ k, ∑ l, S.ric k l * x k * x l) (ball 0 r) :=
    integrable_finsetSum _ fun k _ => hint2 k
  have h1 : S.jetVolume r = volume.real (ball (0 : E3) r) -
      (∫ x in ball (0 : E3) r, ∑ k, ∑ l, S.ric k l * x k * x l) / 6 := by
    rw [jetVolume]
    simp only [jetDensity, ricQ]
    rw [integral_sub (integrableOn_ball_of_continuous continuous_const r) (hsum.div_const 6),
      setIntegral_const, smul_eq_mul, mul_one, integral_div]
  have h2 : ∫ x in ball (0 : E3) r, ∑ k, ∑ l, S.ric k l * x k * x l =
      ∑ k, ∑ l, S.ric k l * (if k = l then 4 * π * r ^ 5 / 15 else 0) := by
    rw [integral_finsetSum _ fun k _ => hint2 k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hint k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← ball_moment hr k l, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    simp only
    ring
  have h3 : ∑ k, ∑ l, S.ric k l * (if k = l then 4 * π * r ^ 5 / 15 else 0) =
      4 * π * r ^ 5 / 15 * S.scal := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, scal,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, h3, ball_volume_real hr, polyVolume]
  ring

/-- **THEOREM**. For `r > 0`: `jetArea S r = 4π(r² − (R/6) r⁴/3) = 4π r² (1 − R r²/18)`. -/
theorem jetArea_eq {r : ℝ} (hr : 0 < r) : S.jetArea r = polyArea (S.scal / 6) r := by
  have hev : S.jetVolume =ᶠ[nhds r] polyVolume (S.scal / 6) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact S.jetVolume_eq hs.le
  have hd : HasDerivAt (polyVolume (S.scal / 6)) (polyArea (S.scal / 6) r) r := by
    have h5 := ((hasDerivAt_pow 5 r).const_mul (S.scal / 6)).div_const (5 : ℝ)
    have := ((hasDerivAt_pow 3 r).sub h5).const_mul (4 * π / 3)
    convert this using 1
    · ext s; simp only [polyVolume, Pi.sub_apply]
    · simp only [polyArea]; push_cast; ring
  rw [jetArea, (hd.congr_of_eventuallyEq hev).deriv]

/-- **THEOREM** (only the scalar curvature enters). Two slice curvatures with the same scalar
curvature have the same second-order ball volume for every `r ≥ 0` and the same sphere area for
every `r > 0`: the trace-free part of the Ricci tensor drops out by angular averaging. -/
theorem only_scalar (S S' : SliceCurvature) (h : S.scal = S'.scal) :
    (∀ r, 0 ≤ r → S.jetVolume r = S'.jetVolume r) ∧ (∀ r, 0 < r → S.jetArea r = S'.jetArea r) :=
  ⟨fun r hr => by rw [S.jetVolume_eq hr, S'.jetVolume_eq hr, h],
    fun r hr => by rw [S.jetArea_eq hr, S'.jetArea_eq hr, h]⟩

end SliceCurvature

/-! ## The check against section AE -/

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

/-- **THEOREM** (AE's area against the jet's). For `4|K|r² ≤ 1`:
`|sphereArea K r − polyArea K r| ≤ 4πK²r⁶/15`. With `K = R/6` the jet's leading term is AE's. -/
theorem ae_check_area {K r : ℝ} (h : 4 * |K| * r ^ 2 ≤ 1) :
    |sphereArea K r - polyArea K r| ≤ 4 * π * K ^ 2 * r ^ 6 / 15 := by
  have hb := sk_sq_bound h
  have e : sphereArea K r - polyArea K r = 4 * π * (sk K r ^ 2 - (r ^ 2 - K * r ^ 4 / 3)) := by
    rw [sphereArea, polyArea]; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 4 * π * |sk K r ^ 2 - (r ^ 2 - K * r ^ 4 / 3)| ≤ 4 * π * (K ^ 2 * r ^ 6 / 15) := by gcongr
    _ = _ := by ring

/-- **THEOREM** (AE's volume against the jet's). For `r ≥ 0`, `4|K|r² ≤ 1`:
`|ballVolume K r − polyVolume K r| ≤ πK²r⁷/30`. -/
theorem ae_check_volume {K r : ℝ} (hr : 0 ≤ r) (h : 4 * |K| * r ^ 2 ≤ 1) :
    |ballVolume K r - polyVolume K r| ≤ π * K ^ 2 * r ^ 7 / 30 := by
  have hb := ballVolume_bound hr h
  have e : ballVolume K r - polyVolume K r =
      4 * π / 3 * (3 * ballVolume K r / (4 * π) - (r ^ 3 - K * r ^ 5 / 5)) := by
    rw [polyVolume]; field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 4 * π / 3 * |3 * ballVolume K r / (4 * π) - (r ^ 3 - K * r ^ 5 / 5)|
      ≤ 4 * π / 3 * (K ^ 2 * r ^ 7 / 40) := by gcongr
    _ = _ := by ring

/-! ## The fixed-volume deficit of the jet -/

theorem polyVolume_zero (ℓ : ℝ) : polyVolume 0 ℓ = 4 * π * ℓ ^ 3 / 3 := by
  rw [polyVolume]; ring

theorem polyArea_zero (ℓ : ℝ) : polyArea 0 ℓ = 4 * π * ℓ ^ 2 := by
  rw [polyArea]; ring

/-- **THEOREM** (a fixed-volume ball exists). For `ℓ > 0`, `16|K|ℓ² ≤ 1` there is
`r ∈ [0, 2ℓ]` with `polyVolume K r = polyVolume 0 ℓ`. -/
theorem exists_poly_fixed_volume {K ℓ : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K| * ℓ ^ 2 ≤ 1) :
    ∃ r, 0 ≤ r ∧ r ≤ 2 * ℓ ∧ polyVolume K r = polyVolume 0 ℓ := by
  have hc : ContinuousOn (polyVolume K) (Set.Icc 0 (2 * ℓ)) := by
    unfold polyVolume; fun_prop
  have h0 : polyVolume K 0 ≤ polyVolume 0 ℓ := by
    rw [polyVolume_zero]; simp [polyVolume]; positivity
  have h2 : polyVolume 0 ℓ ≤ polyVolume K (2 * ℓ) := by
    rw [polyVolume_zero, polyVolume]
    have hKl : K * ℓ ^ 2 ≤ 1 / 16 := by
      have := le_abs_self K; nlinarith [sq_nonneg ℓ]
    have hπ := Real.pi_pos
    have hℓ3 : 0 < ℓ ^ 3 := by positivity
    have : K * (2 * ℓ) ^ 5 / 5 = 32 / 5 * (K * ℓ ^ 2) * ℓ ^ 3 := by ring
    rw [this]
    have : 32 / 5 * (K * ℓ ^ 2) * ℓ ^ 3 ≤ 32 / 5 * (1 / 16) * ℓ ^ 3 := by gcongr
    nlinarith
  obtain ⟨r, hr, hv⟩ := intermediate_value_Icc (by linarith) hc ⟨h0, h2⟩
  exact ⟨r, hr.1, hr.2, hv⟩

/-- **THEOREM** (the fixed-volume deficit of the jet). For `ℓ > 0`, `16|K|ℓ² ≤ 1`, and a radius
`0 ≤ r ≤ 2ℓ` with `polyVolume K r = polyVolume 0 ℓ`:
`|(polyArea K r − 4πℓ²) + (4πℓ⁴/15)(3K)| ≤ (6π/5) K² ℓ⁶`. With `K = R/6`, `3K = R/2`. -/
theorem poly_deficit_bound {K ℓ r : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K| * ℓ ^ 2 ≤ 1) (hr : 0 ≤ r)
    (hr2 : r ≤ 2 * ℓ) (hV : polyVolume K r = polyVolume 0 ℓ) :
    |(polyArea K r - polyArea 0 ℓ) + areaDeficitCoefficient 4 ℓ * (3 * K)| ≤
      6 * π / 5 * (K ^ 2 * ℓ ^ 6) := by
  have hπ := Real.pi_pos
  have hr0 : 0 < r := by
    rcases hr.lt_or_eq with h | h
    · exact h
    · subst h; rw [polyVolume_zero] at hV; simp [polyVolume] at hV
      have : 0 < ℓ ^ 3 := by positivity
      nlinarith
  have h4 : 4 * |K| * r ^ 2 ≤ 1 := by
    have : r ^ 2 ≤ (2 * ℓ) ^ 2 := pow_le_pow_left₀ hr hr2 2
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * |K|)
    nlinarith
  have hr2' : 0 < r ^ 2 := by positivity
  have hr3 : 0 < r ^ 3 := by positivity
  set u := K * r ^ 2 with hu
  have hu1 : |u| ≤ 1 / 4 := by rw [hu, abs_mul, abs_of_pos hr2']; linarith
  have hα : |(1 - u / 3) - (1 - u / 3)| ≤ u ^ 2 / 15 := by simp; positivity
  have hω : |(ℓ / r) ^ 3 - (1 - u / 5)| ≤ u ^ 2 / 40 := by
    have hV' : r ^ 3 - K * r ^ 5 / 5 = ℓ ^ 3 := by
      rw [polyVolume_zero, polyVolume] at hV
      have : 4 * π / 3 ≠ 0 := by positivity
      field_simp at hV; linarith
    have e : (ℓ / r) ^ 3 - (1 - u / 5) = 0 := by
      rw [hu, div_pow, ← hV']; field_simp; ring
    rw [e]; simp; positivity
  obtain ⟨hcore, ht⟩ := fixed_volume_core hu1 hα hω (by positivity) rfl
  have hb : |r ^ 2 - K * r ^ 4 / 3 - ℓ ^ 2 + K / 5 * ℓ ^ 4| ≤ K ^ 2 * r ^ 6 / 4 := by
    have e : r ^ 2 - K * r ^ 4 / 3 - ℓ ^ 2 + K / 5 * ℓ ^ 4 =
        ((1 - u / 3) - (ℓ / r) ^ 2 + u / 5 * (ℓ / r) ^ 4) * r ^ 2 := by
      rw [hu]; field_simp
    rw [e, abs_mul, abs_of_pos hr2']
    calc _ ≤ u ^ 2 / 4 * r ^ 2 := mul_le_mul_of_nonneg_right hcore hr2'.le
      _ = K ^ 2 * r ^ 6 / 4 := by rw [hu]; ring
  have hrl : r ≤ 50 / 49 * ℓ := by rw [le_div_iff₀ hr0] at ht; linarith
  have e : (polyArea K r - polyArea 0 ℓ) + areaDeficitCoefficient 4 ℓ * (3 * K) =
      4 * π * (r ^ 2 - K * r ^ 4 / 3 - ℓ ^ 2 + K / 5 * ℓ ^ 4) := by
    rw [areaDeficitCoefficient_four, polyArea, polyArea_zero]; ring
  have hr6 : r ^ 6 ≤ (50 / 49 * ℓ) ^ 6 := pow_le_pow_left₀ hr hrl 6
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 4 * π * |r ^ 2 - K * r ^ 4 / 3 - ℓ ^ 2 + K / 5 * ℓ ^ 4| ≤ 4 * π * (K ^ 2 * r ^ 6 / 4) := by
        gcongr
    _ ≤ 4 * π * (K ^ 2 * (50 / 49 * ℓ) ^ 6 / 4) := by gcongr
    _ ≤ 6 * π / 5 * (K ^ 2 * ℓ ^ 6) := by
        have : 0 ≤ π * (K ^ 2 * ℓ ^ 6) := by positivity
        have e2 : 4 * π * (K ^ 2 * (50 / 49 * ℓ) ^ 6 / 4) = (50 / 49) ^ 6 * (π * (K ^ 2 * ℓ ^ 6)) := by
          ring
        rw [e2, show 6 * π / 5 * (K ^ 2 * ℓ ^ 6) = 6 / 5 * (π * (K ^ 2 * ℓ ^ 6)) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) this

/-- **THEOREM** (the fixed-volume area deficit of a slice from its 2-jet). For a slice curvature
with scalar curvature `R`, `ℓ > 0`, `16|R/6|ℓ² ≤ 1`, and a radius `0 ≤ r ≤ 2ℓ` whose second-order
ball has the flat volume `4πℓ³/3`:
`|(jetArea r − 4πℓ²) + (4πℓ⁴/15)(R/2)| ≤ (6π/5)(R/6)² ℓ⁶`. -/
theorem jet_deficit (S : SliceCurvature) {ℓ r : ℝ} (hℓ : 0 < ℓ)
    (hK : 16 * |S.scal / 6| * ℓ ^ 2 ≤ 1) (hr : 0 ≤ r) (hr2 : r ≤ 2 * ℓ)
    (hV : S.jetVolume r = 4 * π * ℓ ^ 3 / 3) :
    |(S.jetArea r - 4 * π * ℓ ^ 2) + 4 * π * ℓ ^ 4 / 15 * (S.scal / 2)| ≤
      6 * π / 5 * ((S.scal / 6) ^ 2 * ℓ ^ 6) := by
  rw [S.jetVolume_eq hr, ← polyVolume_zero] at hV
  have hb := poly_deficit_bound hℓ hK hr hr2 hV
  have hr0 : 0 < r := by
    rcases hr.lt_or_eq with h | h
    · exact h
    · subst h; rw [polyVolume_zero] at hV; simp [polyVolume] at hV
      have : 0 < ℓ ^ 3 := by positivity
      nlinarith [Real.pi_pos]
  rw [S.jetArea_eq hr0]
  rw [areaDeficitCoefficient_four, polyArea_zero] at hb
  convert hb using 2; ring

end

end Unification.Geometry.NormalJet

#print axioms Unification.Geometry.NormalJet.SliceCurvature.jetMetric_radial
#print axioms Unification.Geometry.NormalJet.SliceCurvature.jetMetric_trace
#print axioms Unification.Geometry.NormalJet.SliceCurvature.eps_trace
#print axioms Unification.Geometry.NormalJet.SliceCurvature.jetMetric_smul
#print axioms Unification.Geometry.NormalJet.SliceCurvature.det_jet
#print axioms Unification.Geometry.NormalJet.SliceCurvature.sqrt_one_add_bound
#print axioms Unification.Geometry.NormalJet.SliceCurvature.sqrt_det_jet
#print axioms Unification.Geometry.NormalJet.ball_comp
#print axioms Unification.Geometry.NormalJet.flipE_apply
#print axioms Unification.Geometry.NormalJet.swapE_apply
#print axioms Unification.Geometry.NormalJet.ball_volume_real
#print axioms Unification.Geometry.NormalJet.integrableOn_ball_of_continuous
#print axioms Unification.Geometry.NormalJet.ball_norm_sq
#print axioms Unification.Geometry.NormalJet.ball_moment_offdiag
#print axioms Unification.Geometry.NormalJet.ball_moment_diag_eq
#print axioms Unification.Geometry.NormalJet.ball_moment
#print axioms Unification.Geometry.NormalJet.SliceCurvature.jetVolume_eq
#print axioms Unification.Geometry.NormalJet.SliceCurvature.jetArea_eq
#print axioms Unification.Geometry.NormalJet.SliceCurvature.only_scalar
#print axioms Unification.Geometry.NormalJet.constCurv
#print axioms Unification.Geometry.NormalJet.scal_constCurv
#print axioms Unification.Geometry.NormalJet.ae_check_area
#print axioms Unification.Geometry.NormalJet.ae_check_volume
#print axioms Unification.Geometry.NormalJet.polyVolume_zero
#print axioms Unification.Geometry.NormalJet.polyArea_zero
#print axioms Unification.Geometry.NormalJet.exists_poly_fixed_volume
#print axioms Unification.Geometry.NormalJet.poly_deficit_bound
#print axioms Unification.Geometry.NormalJet.jet_deficit
