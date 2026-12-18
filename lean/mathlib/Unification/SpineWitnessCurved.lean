import Unification.SpineWitnessMatter
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# One chart for the source and the exterior

The region is the connected plane of origins `(0,0,y,z)` in **one** smooth four-dimensional
chart. The stress on that plane has positive density on the open disk of radius 1/2 and
vanishes off it. Its plane integral is the mass in the exterior flux condition. Both
entries of the balanced ledger are positive along `e₀ + e₁` in the disk. The plane stress
extends to a smooth conserved tensor on the whole chart with positive central density
and support in the closed four-ball. The ledger is proved on the plane only.

The inverse-distance law and the radial equation hold at every ordinary exterior radius.
The unique positive circular equilibrium is at radius one, with bounded maintenance heat.

There are two limitations. In `Geometry.lean:1328–1331`, `Frames.normal` requires
`NormalAt` (`Geometry.lean:238–240`) at every origin. A fixed chart normal throughout an
open set has zero Ricci tensor there. The region therefore samples a plane. A full
curved domain needs moving normal coordinates related to a common metric, as in
`CommonChart`. The abstract region operators use differences of values and normalised
traces. Conservation of the ambient tensor uses the actual chart divergence.
In `LedgerOrbit.lean:386–401`, vacuum is required at **every** positive radial parameter
and the flux is prescribed at zero. We extend the exterior parametrisation inward through
vacuum. It agrees with ordinary radius from one onwards. We match the mass by
normalisation. No three-dimensional interior field equation is derived.

This is a consistency model of the premises, not a claim about the physical world.
The rank lower bound remains an input.
-/

namespace Unification.SpineWitnessCurved

open Filter Topology Set Matrix MeasureTheory
open scoped Matrix

open Unification.Spine Unification.SpineWitness Unification.SpineWitnessMatter
open Unification.Geometry Unification.Jacobson

noncomputable section

section
open scoped ContDiff

/-- A fixed chart normal on a neighbourhood has zero Ricci tensor at its centre. -/
theorem ricci_zero_of_normal_near (m : Geometry.Metric 4) (p : Vec 4)
    (h : ∀ᶠ q in 𝓝 p, NormalAt m q) : atPoint p (ricci m) = 0 := by
  have hz (a b c : Fin 4) : (gamma m a b c).val =ᶠ[𝓝 p] 0 :=
    h.mono fun _ hn => gamma_zero hn a b c
  ext b t
  simp [atPoint, ricci, riemann, gamma_zero h.self_of_nhds,
    fun a b c i => partial_zero_of_germ (hz a b c) i]

/-- Extra data for a full coordinate domain. Each normal chart must be a local
diffeomorphism pulling back the same ambient metric near its origin. -/
structure CommonChart (s : Region (Vec 4) 4) where
  ambient : Geometry.Metric 4
  chart : Vec 4 → OpenPartialHomeomorph (Vec 4) (Vec 4)
  source : ∀ x, s.origin x ∈ (chart x).source
  center : ∀ x, chart x (s.origin x) = x
  smooth : ∀ x, ContDiffOn ℝ ∞ (chart x) (chart x).source
  smoothInv : ∀ x, ContDiffOn ℝ ∞ (chart x).symm (chart x).target
  pullback : ∀ x, ∀ᶠ p in 𝓝 (s.origin x), ∀ i j,
    ev p ((s.metric x).g i j) =
      ∑ a, ∑ b, ev (chart x p) (ambient.g a b) *
        fderiv ℝ (chart x) p (Pi.single i 1) a * fderiv ℝ (chart x) p (Pi.single j 1) b

/-- The plane of evaluation points. -/
def embed (x : Vec 2) : Vec 4 := ![0, 0, x 0, x 1]

/-- A smooth circular density before normalisation. -/
def disk (x : Vec 2) : ℝ := Real.smoothTransition (1 - 4 * (x 0 ^ 2 + x 1 ^ 2))

private theorem disk_cont : Continuous disk := by
  unfold disk
  exact (Real.smoothTransition.contDiff (n := 1)).continuous.comp (by fun_prop)

private theorem disk_zero (x : Vec 2) (hx : 1 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2)) :
    disk x = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)

private theorem disk_compact : HasCompactSupport disk := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec 2) 1)
  intro x hx
  have h : 4 * (x 0 ^ 2 + x 1 ^ 2) < 1 := lt_of_not_ge fun h => hx (disk_zero x h)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> norm_num <;> constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

def total : ℝ := ∫ x : Vec 2, disk x

private theorem total_pos : 0 < total := by
  exact disk_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero disk_compact
    (fun _ => Real.smoothTransition.nonneg _) (x := 0) (by simp [disk])

def scale : ℝ := (2 * stressScale wEta * total)⁻¹

private theorem scale_pos : 0 < scale := by
  have := wEta_pos
  have := total_pos
  unfold scale stressScale
  positivity

/-- Squared distance to the chart centre. -/
def radiusSq : Scalar 4 := coordS 0 * coordS 0 + coordS 1 * coordS 1 +
  (coordS 2 * coordS 2 + coordS 3 * coordS 3)

def cutoff : Scalar 4 :=
  ⟨fun p => Real.smoothTransition (1 - 4 * radiusSq.val p),
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (show ContDiff ℝ ∞ radiusSq.val from radiusSq.property)))⟩

/-- Log conformal factor, identically zero outside the ball of radius 1/2. -/
def exponent : Scalar 4 := quadS scale * cutoff

theorem exterior_factor (p : Vec 4) (hp : 1 ≤ 4 * ev p radiusSq) :
    ev p (expS exponent) = 1 := by
  have hz : ev p cutoff = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp)
  change Real.exp (ev p (quadS scale * cutoff)) = 1
  rw [map_mul, hz, mul_zero, Real.exp_zero]

private theorem inverse_factor (p : Vec 4) :
    ev p (expS exponent) * ev p (expS (-exponent)) = 1 := by
  rw [← map_mul, expS_mul_neg, map_one]

/-- A single metric, independent of the evaluation point. -/
def chartMetric : Metric 4 where
  g i j := expS exponent * C (minkowskiMatrix 4 i j)
  inv i j := expS (-exponent) * C (minkowskiMatrix 4 i j)
  symm i j := congrArg (fun r => expS exponent * C r) ((minkowskiMatrix_isSymm 4).apply j i)
  invSymm i j := congrArg (fun r => expS (-exponent) * C r) ((minkowskiMatrix_isSymm 4).apply j i)
  inverse := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    funext p
    let G : Tensor 4 := fun i j => expS exponent * C (minkowskiMatrix 4 i j)
    let H : Tensor 4 := fun i j => expS (-exponent) * C (minkowskiMatrix 4 i j)
    change ev p ((G * H) i j) = ev p ((1 : Tensor 4) i j)
    rw [Matrix.mul_apply, map_sum]
    have hterm : ∀ e : Fin 4,
        ev p (G i e * H e j) = minkowskiMatrix 4 i e * minkowskiMatrix 4 e j := by
      intro e
      show ev p (expS exponent * C (minkowskiMatrix 4 i e) * (expS (-exponent) * C (minkowskiMatrix 4 e j))) = _
      simp only [map_mul, ev_C]
      linear_combination
        (minkowskiMatrix 4 i e * minkowskiMatrix 4 e j) * inverse_factor p
    rw [Finset.sum_congr rfl fun e _ => hterm e]
    change (minkowskiMatrix 4 * minkowskiMatrix 4) i j = ev p ((1 : Tensor 4) i j)
    rw [minkowskiMatrix_mul_self]
    by_cases hab : i = j <;> simp [Matrix.one_apply, hab]

private theorem chart_null (u : Vec 4) (hu : IsNull u) (x : Vec 4) :
    ev x (tangentSquare chartMetric (fun c => expS (-exponent) * C (u c))) = 0 := by
  show ev x (∑ i, ∑ j, expS exponent * C (minkowskiMatrix 4 i j) * (expS (-exponent) * C (u i)) *
    (expS (-exponent) * C (u j))) = 0
  have hN : ∑ i, ∑ j, u i * (minkowskiMatrix 4 i j * u j) = 0 := by
    have h := hu.1
    simpa only [minkowskiForm, dotProduct, Matrix.mulVec, Finset.mul_sum] using h
  have hterm : ∀ i : Fin 4,
      ev x (∑ j, expS exponent * C (minkowskiMatrix 4 i j) * (expS (-exponent) * C (u i)) *
        (expS (-exponent) * C (u j))) =
      (ev x (expS exponent) * ev x (expS (-exponent)) * ev x (expS (-exponent))) *
        ∑ j, u i * (minkowskiMatrix 4 i j * u j) := by
    intro i
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, ev_C]
    ring
  rw [map_sum, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, hN, mul_zero]

/-- That field is affinely geodesic in the curved chart. -/
private theorem chart_geodesic (u : Vec 4) (hu : IsNull u) (c : Fin 4) :
    acceleration chartMetric (fun c => expS (-exponent) * C (u c)) c = 0 := by
  apply Subtype.ext
  funext x
  change ev x (acceleration chartMetric (fun c => expS (-exponent) * C (u c)) c) = 0
  have hwv := inverse_factor x
  have hN : -(u 0 * u 0) + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 = 0 := by
    have h := hu.1
    simp [minkowskiForm, dotProduct, Matrix.mulVec, Fin.sum_univ_four, minkowskiMatrix,
      Matrix.diagonal_apply] at h
    linarith
  simp only [acceleration, deformation, gamma, firstKind, chartMetric, map_mul,
    map_add, map_sub, map_neg, ev_C, D_mul, D_const, D_expS, mul_zero, add_zero,
    Fin.sum_univ_four]
  generalize ev x (expS exponent) = w at hwv ⊢
  generalize ev x (expS (-exponent)) = v at hwv ⊢
  generalize ev x (D 0 exponent) = l0
  generalize ev x (D 1 exponent) = l1
  generalize ev x (D 2 exponent) = l2
  generalize ev x (D 3 exponent) = l3
  fin_cases c <;> simp [minkowskiMatrix]
  · linear_combination
      (v ^ 2 * u 0 * (u 0 * l0 + u 1 * l1 + u 2 * l2 + u 3 * l3)) * hwv +
        (1 / 2 * v ^ 3 * w * l0) * hN
  · linear_combination
      (v ^ 2 * u 1 * (u 0 * l0 + u 1 * l1 + u 2 * l2 + u 3 * l3)) * hwv -
        (1 / 2 * v ^ 3 * w * l1) * hN
  · linear_combination
      (v ^ 2 * u 2 * (u 0 * l0 + u 1 * l1 + u 2 * l2 + u 3 * l3)) * hwv -
        (1 / 2 * v ^ 3 * w * l2) * hN
  · linear_combination
      (v ^ 2 * u 3 * (u 0 * l0 + u 1 * l1 + u 2 * l2 + u 3 * l3)) * hwv -
        (1 / 2 * v ^ 3 * w * l3) * hN

private theorem quad_zero (x : Vec 2) : ev (embed x) (quadS scale) = 0 := by
  simp [quadS, ev_C, ev_coordS, embed]

private theorem grad_zero (x : Vec 2) (i : Fin 4) : ev (embed x) (gradS scale i) = 0 := by
  simp [gradS, ev_C, ev_coordS, embed]

private theorem exponent_zero (x : Vec 2) : ev (embed x) exponent = 0 := by
  rw [exponent, map_mul, quad_zero, zero_mul]

private theorem d_zero (x : Vec 2) (i : Fin 4) : ev (embed x) (D i exponent) = 0 := by
  simp [exponent, D_quadS, grad_zero, quad_zero]

private theorem factor_one (x : Vec 2) : ev (embed x) (expS exponent) = 1 :=
  (congrArg Real.exp (exponent_zero x)).trans Real.exp_zero

private theorem normal (x : Vec 2) : NormalAt chartMetric (embed x) where
  metric_at i e := by
    simp only [chartMetric, map_mul, factor_one, one_mul, ev_C]
    by_cases h : i = e <;> simp [minkowskiMatrix, sign, h]
  dg_zero i b c := by simp [chartMetric, D_expS, d_zero]

private def pencil (x : Vec 2) (u : Vec 4) (hu : IsNull u) :
    Equilibrium chartMetric (embed x) u where
  k c := expS (-exponent) * C (u c)
  tangent := by
    have h := inverse_factor (embed x)
    rw [factor_one, one_mul] at h
    funext c
    show ev (embed x) (expS (-exponent) * C (u c)) = u c
    rw [map_mul, h, one_mul, ev_C]
  nonzero := hu.2
  null_near := Eventually.of_forall (chart_null u hu)
  geodesic c := by
    rw [chart_geodesic u hu c]
    exact Eventually.of_forall fun _ => rfl
  screen_zero v _ := by
    have hz : atPoint (embed x) (deformation chartMetric
        (fun c => expS (-exponent) * C (u c))) = 0 := by
      ext c i
      simp [atPoint, deformation, gamma_zero (normal x), D_expS, d_zero]
    exact ⟨0, by rw [hz, Matrix.zero_mulVec, zero_smul]⟩

/-! ## Curvature on the plane -/

private theorem cutoff_on_plane (x : Vec 2) : ev (embed x) cutoff = disk x := by
  change Real.smoothTransition (1 - 4 * ev (embed x) radiusSq) = _
  simp [disk, radiusSq, ev_coordS, embed, sq]

private theorem cutoff_normal_deriv (x : Vec 2) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    ev (embed x) (D i cutoff) = 0 := by
  have hz : ev (embed x) (D i radiusSq) = 0 := by
    rcases hi with rfl | rfl <;> simp [radiusSq, D_coordS, ev_coordS, ev_C, embed]
  let f : Vec 4 → ℝ := fun p => 1 - 4 * radiusSq.val p
  have hr := (show ContDiff ℝ ∞ radiusSq.val from radiusSq.property).differentiable
    (by simp) (embed x)
  have hf : DifferentiableAt ℝ f (embed x) :=
    differentiableAt_const _ |>.sub (hr.const_mul 4)
  have ht := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (f (embed x))
  change fderiv ℝ (Real.smoothTransition ∘ f) (embed x) (Pi.single i 1) = 0
  rw [fderiv_comp _ ht hf, ContinuousLinearMap.comp_apply]
  change fderiv ℝ radiusSq.val (embed x) (Pi.single i 1) = 0 at hz
  unfold f
  rw [fderiv_const_sub, fderiv_const_mul hr]
  simp [hz]

private theorem metric_second (x : Vec 2) (i j b c : Fin 4) :
    ev (embed x) (D i (D j (chartMetric.g b c))) =
      ev 0 (D i (D j ((curvedMetric (scale * disk x)).g b c))) := by
  rw [g_d2]
  simp only [chartMetric, D_mul, D_const, D_expS, map_add, map_mul, factor_one, d_zero,
    mul_zero, add_zero, zero_add, one_mul, ev_C]
  simp only [exponent, D_mul, D_quadS, D_gradS, map_add, map_mul, quad_zero, grad_zero,
    ev_C, cutoff_on_plane, hessR]
  ring

/-- Ricci in the single chart has two equal nonzero entries wherever the bump is positive. -/
theorem chart_ricci (x : Vec 2) :
    atPoint (embed x) (ricci chartMetric) =
      Matrix.diagonal ![2 * (scale * disk x), 2 * (scale * disk x), 0, 0] := by
  rw [← curved_ricci]
  ext b t
  simp only [atPoint, ricci_normal (normal x), ricci_normal (curved_normal _),
    firstKind, D_mul, D_const, zero_mul, zero_add, map_mul, map_add, map_sub, ev_C, metric_second]

private theorem metric_third (x : Vec 2) (i j k b c : Fin 4) :
    ev (embed x) (D i (D j (D k (chartMetric.g b c)))) =
      (hessR scale k j * ev (embed x) (D i cutoff) +
       hessR scale k i * ev (embed x) (D j cutoff) +
       hessR scale j i * ev (embed x) (D k cutoff)) * minkowskiMatrix 4 b c := by
  simp only [chartMetric, D_mul, D_const, D_expS, map_add, map_mul, factor_one, d_zero,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, ev_C]
  simp [exponent, D_quadS, D_gradS, quad_zero, grad_zero, ev_C]

private theorem scalar_deriv (x : Vec 2) (b : Fin 4) :
    ev (embed x) (D b (scalarCurvature chartMetric)) = 0 := by
  rw [scalar_partial_normal (normal x)]
  simp only [ricci_partial_normal (normal x), ricciJetTerm, firstKind, D_mul, D_const,
    zero_mul, zero_add, map_sub, map_add, map_mul, ev_C, metric_third, Fin.sum_univ_four]
  simp [minkowskiMatrix, sign, hessR, cutoff_normal_deriv x 0 (.inl rfl),
    cutoff_normal_deriv x 1 (.inr rfl)]

end

/-! ## Region and measurements -/

def frames : Frames (Vec 2) 4 where
  metric _ := chartMetric
  origin := embed
  normal := normal

private theorem compare_R (x : Vec 2) :
    frames.R x = (mixedFrames (scale * disk x)).R true :=
  (chart_ricci x).trans (mixedFrames_R_true _).symm

private theorem trace_zero (x : Vec 2) : minkowskiTrace (frames.R x) = 0 := by
  rw [compare_R, mixedFrames_trace]

/-- The region interface acts on arbitrary functions. Use differences from the centre
on scalars and on normalised traces, as for the flat region. -/
private def difference : (Vec 2 → ℝ) →ₗ[ℝ] (Vec 2 → Vec 4) where
  toFun f x _ := f x - f 0
  map_add' f g := by ext; simp; ring
  map_smul' r f := by ext; simp [mul_sub]

private def divergence : (Vec 2 → Matrix (Fin 4) (Fin 4) ℝ) →ₗ[ℝ] (Vec 2 → Vec 4) where
  toFun A := difference (fun x => minkowskiTrace (A x) / 4)
  map_add' A B := by
    rw [← map_add]
    congr 1
    ext x
    simp [minkowskiTrace_add, add_div]
  map_smul' r A := by
    rw [← map_smul]
    congr 1
    ext x
    simp [minkowskiTrace_smul, mul_div_assoc]

section
variable (F : Frames (Vec 2) 4) (htr : ∀ x, minkowskiTrace (F.R x) = 0)

include htr in
private theorem div_R : divergence F.R = 0 := by
  change difference (fun x => minkowskiTrace (F.R x) / 4) = 0
  simp only [htr, zero_div]
  exact map_zero difference

private def makeRegion (htrace : ∀ x, minkowskiTrace (F.R x) = 0)
    (hf : ∀ x b, ev (F.origin x) (D b (scalarCurvature (F.metric x))) = 0) :
    Region (Vec 2) 4 where
  toFrames := F
  T x := stressScale wEta • F.R x
  div := divergence
  extDeriv := difference
  div_in_frame x b := by
    rw [div_R F htrace, contracted_bianchi_normal (F.normal x)]
    rw [hf, mul_zero]
    rfl
  dtrace_in_frame x b := by
    simp only [htrace]
    rw [hf]
    exact sub_self (0 : ℝ)
  conserved := by
    change divergence (stressScale wEta • F.R) = 0
    rw [map_smul, div_R F htrace, smul_zero]
  div_scalar_metric f := by
    change difference (fun x => minkowskiTrace (f x • minkowskiMatrix 4) / 4) = difference f
    congr 1
    funext x
    rw [minkowskiTrace_smul, minkowskiTrace_minkowskiMatrix]
    norm_num
  connected_const f hf :=
    ⟨f 0, fun x => sub_eq_zero.mp (congrFun (congrFun hf x) 0)⟩

end

/-- The source and the entire exterior use the same metric. -/
def region : Region (Vec 2) 4 := makeRegion frames trace_zero scalar_deriv

def field : MeasuredSpacetime.MeasurerField region where
  ℓ _ := 1
  ℓ_pos _ := one_pos
  c := 1
  c_pos := one_pos
  η := wEta
  η_pos := wEta_pos
  ħ := 1
  ħ_pos := one_pos
  pencil := 1
  pencil_pos := one_pos
  deltaQ x u := ((1 : ℝ) / 1 * 1) * (u ⬝ᵥ (region.T x *ᵥ u))
  T_symm x := (ricci_at_symmetric chartMetric (embed x)).smul _
  generators := pencil
  heat_flux _ _ _ := rfl

private theorem registrar_temp (x : Vec 2) :
    (Chain.horizonRegistrar field.toPencils x).kT = (field.measurer x).temperature := by
  rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT, field.measurer_temperature_eq_TU]

/-- Registration balances at every point and in every null direction. -/
theorem balance (x : Vec 2) :
    MeasuredSpacetime.registrationLedger (field.measurer x)
      (Chain.horizonRegistrar field.toPencils x) := by
  rw [MeasuredSpacetime.registrationLedger_iff_ledger _ _ (registrar_temp x)]
  intro k hk
  rw [(field.measurer x).raychaudhuri_area k hk, MeasuredSpacetime.measurer_temperature]
  show ((1 : ℝ) / 1 * 1) * (k ⬝ᵥ ((stressScale wEta • frames.R x) *ᵥ k)) =
    (1 : ℝ) * 1 / (2 * Real.pi * 1) * wEta * (1 * (k ⬝ᵥ (frames.R x *ᵥ k)))
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  unfold stressScale
  ring

private theorem density (x : Vec 2) :
    region.T x 0 0 = 2 * stressScale wEta * scale * disk x := by
  change (stressScale wEta • frames.R x) 0 0 = _
  rw [compare_R, mixedFrames_R_true, Matrix.smul_apply, smul_eq_mul]
  simp
  ring

private theorem heat (x : Vec 2) :
    field.deltaQ x nullVec4 = stressScale wEta * (4 * (scale * disk x)) := by
  change ((1 : ℝ) / 1 * 1) * (nullVec4 ⬝ᵥ ((stressScale wEta • frames.R x) *ᵥ nullVec4)) = _
  rw [compare_R, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, curved_null_contraction]
  norm_num

/-- The entire open disk has positive density and both entries of the ledger are
strictly positive along the specified null generator. -/
theorem interior_positive (x : Vec 2) (hx : 4 * (x 0 ^ 2 + x 1 ^ 2) < 1) :
    0 < region.T x 0 0 ∧ 0 < field.deltaQ x nullVec4 ∧
    0 < (Chain.horizonRegistrar field.toPencils x).minHeat ((field.measurer x).recordBits nullVec4) := by
  have hd : 0 < disk x := Real.smoothTransition.pos_of_pos (sub_pos.mpr hx)
  have hs := scale_pos
  have ht := wEta_pos
  rw [← balance x nullVec4 nullVec4_isNull]
  change 0 < region.T x 0 0 ∧ 0 < field.deltaQ x nullVec4 ∧ 0 < field.deltaQ x nullVec4
  rw [density, heat]
  unfold stressScale
  exact ⟨by positivity, by positivity, by positivity⟩

/-- The nonzero stress set contains a neighbourhood of the centre. -/
theorem source_interior : (0 : Vec 2) ∈ interior {x | region.T x ≠ 0} := by
  apply mem_interior_iff_mem_nhds.mpr
  have hc : Continuous (fun x : Vec 2 => 4 * (x 0 ^ 2 + x 1 ^ 2)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by norm_num :
    4 * ((0 : Vec 2) 0 ^ 2 + (0 : Vec 2) 1 ^ 2) < 1))] with x hx
  intro hz
  have h := (interior_positive x hx).1
  simp [hz] at h

/-- All components vanish on and beyond the boundary. -/
theorem exterior_vacuum (x : Vec 2) (hx : 1 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2)) :
    region.R x = 0 ∧ region.T x = 0 := by
  have hr : frames.R x = 0 := by
    change atPoint (embed x) (ricci chartMetric) = 0
    rw [chart_ricci, disk_zero x hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨hr, by change stressScale wEta • frames.R x = 0; rw [hr, smul_zero]⟩

/-! ## Extension of the stress off the plane

The ambient tensor uses the chart's covariant divergence. The region's difference
operators are only used for the abstract identities on the plane.
-/

def ambientStress : Tensor 4 := (C (stressScale wEta) : Scalar 4) • einsteinTensor chartMetric

/-- The plane stress is the restriction of the scaled curvature tensor of the chart. -/
theorem ambient_restrict (x : Vec 2) : atPoint (embed x) ambientStress = region.T x := by
  have h : atPoint (embed x) (einsteinTensor chartMetric) = frames.R x := by
    rw [einsteinTensor_atPoint_eq (normal x)]
    change frames.R x - ((1 / 2 : ℝ) * minkowskiTrace (frames.R x)) • _ = frames.R x
    rw [trace_zero, mul_zero, zero_smul, sub_zero]
  change _ = stressScale wEta • frames.R x
  rw [← h]
  ext i j
  simp only [ambientStress, atPoint, Matrix.smul_apply, smul_eq_mul, map_mul, ev_C]

private theorem div_const (m : Geometry.Metric 4) (A : Tensor 4) (c : ℝ) (b : Fin 4) :
    divTensor m ((C c : Scalar 4) • A) b = C c * divTensor m A b := by
  unfold divTensor
  simp only [Matrix.smul_apply, smul_eq_mul, D_mul, D_const, zero_mul, zero_add,
    Finset.mul_sum, mul_sub, mul_add]
  simp only [mul_left_comm, mul_comm]

/-- The ambient stress has zero covariant divergence throughout the chart. -/
theorem ambient_conserved (b : Fin 4) : divTensor chartMetric ambientStress b = 0 := by
  rw [ambientStress, div_const, einstein_divergence_zero_chart, mul_zero]

section
open scoped ContDiff

/-- Positivity extends to a four-dimensional neighbourhood of the centre. -/
theorem ambient_interior :
    ∀ᶠ p in 𝓝 (embed 0), 0 < ev p (ambientStress 0 0) := by
  have hp : 0 < atPoint (embed 0) ambientStress 0 0 := by
    rw [ambient_restrict]
    exact (interior_positive 0 (by norm_num)).1
  have hc : ContDiff ℝ ∞ (ambientStress 0 0).val := (ambientStress 0 0).property
  exact hc.continuous.continuousAt.eventually (lt_mem_nhds hp)

private theorem normal_outside (p : Vec 4) (hp : 1 < 4 * ev p radiusSq) :
    ∀ᶠ q in 𝓝 p, NormalAt chartMetric q := by
  have hc : Continuous (fun q => 4 * ev q radiusSq) :=
    continuous_const.mul (show ContDiff ℝ ∞ radiusSq.val from radiusSq.property).continuous
  have hz : exponent.val =ᶠ[𝓝 p] 0 := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    have h : ev q cutoff = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq.le)
    change ev q (quadS scale * cutoff) = 0
    rw [map_mul, h, mul_zero]
  filter_upwards [hz.eventuallyEq_nhds] with q hq
  have he : ev q (expS exponent) = 1 :=
    (congrArg Real.exp (show ev q exponent = 0 from hq.self_of_nhds)).trans Real.exp_zero
  exact {
    metric_at := fun i j => by
      simp only [chartMetric, map_mul, he, one_mul, ev_C]
      exact (flat_normal q).metric_at i j
    dg_zero := fun i j k => by simp [chartMetric, D_expS, partial_zero_of_germ hq] }

end

/-- Strictly outside the closed ball, the ambient stress vanishes as well. -/
theorem ambient_exterior (p : Vec 4) (hp : 1 < 4 * ev p radiusSq) :
    atPoint p ambientStress = 0 := by
  have hn := normal_outside p hp
  have hr := ricci_zero_of_normal_near chartMetric p hn
  have he : atPoint p (einsteinTensor chartMetric) = 0 := by
    rw [einsteinTensor_atPoint_eq hn.self_of_nhds, hr]
    simp [minkowskiTrace]
  ext i j
  have hij : ev p (einsteinTensor chartMetric i j) = 0 := congrFun (congrFun he i) j
  simp [ambientStress, atPoint, hij]

/-! ## Exterior field -/

/-- A continuous radial parametrisation of the vacuum ray. Below radius one,
compress the parameter interval (0,1) into the annulus (1/2,1). -/
def ray (r : ℝ) : Vec 2 := ![max r ((1 + r) / 2), 0]

/-- The radial map is continuous and strictly increasing in its first coordinate. -/
theorem ray_embedding : Continuous ray ∧ StrictMono (fun r => ray r 0) := by
  constructor
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [ray] <;> fun_prop
  · intro a b hab
    change max a ((1 + a) / 2) < max b ((1 + b) / 2)
    exact max_lt (lt_of_lt_of_le hab (le_max_left _ _))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))

theorem ray_exterior (r : ℝ) (hr : 0 < r) :
    region.R (ray r) = 0 ∧ region.T (ray r) = 0 := by
  apply exterior_vacuum
  change 1 ≤ 4 * (max r ((1 + r) / 2) ^ 2 + (0 : ℝ) ^ 2)
  have h : 1 / 2 < max r ((1 + r) / 2) :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  nlinarith

theorem ray_eq (r : ℝ) (hr : 1 ≤ r) : ray r = ![r, 0] := by
  unfold ray
  rw [max_eq_left (by linarith : (1 + r) / 2 ≤ r)]

/-- Use the unit-mass potential on the vacuum ray. -/
def weak : LedgerOrbit.WeakFieldLimit 3 region field where
  unitSphereArea := 4 * Real.pi
  unitSphereArea_pos := by positivity
  sourceMass := 1
  sourceMass_pos := one_pos
  radialPoint := ray
  potential := pointPotential wEta
  potential_differentiable := (matterWeakField 1 wEta wEta_pos).potential_differentiable
  lambda_zero Λ h := by
    have h0 := congrFun (congrFun (h (ray 1)) 0) 0
    rw [(ray_exterior 1 one_pos).1, (ray_exterior 1 one_pos).2] at h0
    simpa [minkowskiTrace, minkowskiMatrix] using h0
  exterior_static_vacuum r hr i := by rw [(ray_exterior r hr).2]; rfl
  linearised_ricci00_eq_laplacian r hr := by
    rw [(ray_exterior r hr).1]
    have he : (fun x => LedgerOrbit.sphereArea 3 (4 * Real.pi) x * deriv (pointPotential wEta) x)
        =ᶠ[𝓝 r] fun _ => 4 * Real.pi * pointCoupling wEta * 1 := by
      filter_upwards [lt_mem_nhds hr] with x hx using pointPotential_flux wEta hx
    simpa using (hasDerivAt_const r _).congr_of_eventuallyEq he
  inner_gauss_flux := (matterWeakField 1 wEta wEta_pos).inner_gauss_flux
  potential_tendsto_zero := (matterWeakField 1 wEta wEta_pos).potential_tendsto_zero

/-- The mass in the flux condition is exactly the integral of the plane density. -/
theorem source_mass : (∫ x : Vec 2, region.T x 0 0) = weak.sourceMass := by
  simp_rw [density]
  rw [integral_const_mul]
  change 2 * stressScale wEta * scale * total = 1
  have ht := total_pos
  have hw := wEta_pos
  unfold scale stressScale
  field_simp

private theorem coupling : pointCoupling wEta = 1 := by
  unfold pointCoupling LedgerOrbit.newtonGd newtonG wEta BlackHole.jacobsonEta
  norm_num [BlackHole.naturalUnits]
  field_simp
  norm_num

/-- At every ordinary exterior radius, all points on the circle are vacuum,
the potential is minus the integrated plane density divided by the radius, and
the radial flux derivative equals the area times the local time-time Ricci entry. -/
theorem exterior_law (r : ℝ) (hr : 1 / 2 ≤ r) (x : Vec 2) (hx : x 0 ^ 2 + x 1 ^ 2 = r ^ 2) :
    region.T x = 0 ∧ weak.potential r = -(∫ y : Vec 2, region.T y 0 0) / r ∧
    HasDerivAt (fun t => LedgerOrbit.sphereArea 3 weak.unitSphereArea t * deriv weak.potential t)
      (LedgerOrbit.sphereArea 3 weak.unitSphereArea r * region.R x 0 0) r := by
  have hp : 0 < r := by linarith
  obtain ⟨hR, hT⟩ := exterior_vacuum x (by rw [hx]; nlinarith)
  refine ⟨hT, ?_, ?_⟩
  · rw [source_mass]
    change -(pointCoupling wEta) * r⁻¹ = -(1 : ℝ) / r
    rw [coupling, div_eq_mul_inv]
  · have h := weak.linearised_ricci00_eq_laplacian r hp
    have hz : region.R (weak.radialPoint r) = 0 := (ray_exterior r hp).1
    rw [hz] at h
    rw [hR]
    exact h

/-- The only positive circular equilibrium lies at ordinary radius one. -/
theorem critical_iff (r : ℝ) (hr : 0 < r) :
    deriv (LedgerOrbit.effectivePotential 1 weak.potential) r = 0 ↔ r = 1 := by
  have hv : ∀ x : ℝ, 0 < x → weak.potential x = -(1 * x ^ (2 - ((3 : ℕ) : ℝ))) := by
    intro x hx
    change -(pointCoupling wEta) * x⁻¹ = _
    rw [coupling]
    norm_num [Real.rpow_neg_one]
  rw [LedgerOrbit.deriv_effectivePotential_eq_scaled one_pos hv hr, one_mul,
    RecordStabilityD3.vEff_deriv_eq_zero_iff hr]
  norm_num [eq_comm]

/-- At radius one the effective potential is stationary and maintenance heat is bounded. -/
theorem orbit :
    deriv (LedgerOrbit.effectivePotential 1 weak.potential) 1 = 0 ∧
    BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat
      (BlackHole.hawkingBath BlackHole.naturalUnits 1 one_pos) (PolyaReturns.srwReturnProb 3) 1 1
      (deriv (deriv (LedgerOrbit.effectivePotential 1 weak.potential)) 1) 1 1 1 1 1)) := by
  let bath := BlackHole.hawkingBath BlackHole.naturalUnits 1 one_pos
  obtain ⟨r, hr, hcrit, hb⟩ :=
    (PolyaReturns.ledger_maintenance_bounded_iff_d3_srw (d := 3) (by norm_num)
      bath (canonicalCleanOverwrite bath) one_pos one_pos one_pos one_pos one_pos one_pos
      region field (Chain.horizonRegistrar field.toPencils) registrar_temp balance weak).mpr rfl
  obtain rfl := (critical_iff r hr).mp hcrit
  exact ⟨hcrit, hb⟩

/-! ## Assembly -/

set_option maxHeartbeats 1600000 in
/-- Retain the other premise groups of the matter witness, replacing the region,
its measurements, the exterior bridge and the orbit proof together. -/
def curvedWitness (ω : RootNineFourths.ExternalOmegaNineFourths) : SpinePremises :=
  { matterWitness ω with
    Spacetime := Vec 2
    spacetimeRegion := region
    measurerField := field
    ledgersBalance := balance
    weakField := weak
    maintainsOrbit := ⟨1, one_pos, orbit⟩ }

/-- The connected carrier has one chart with distinct origins, including the centre
and the ordinary unit-radius exterior point. -/
theorem one_chart (ω : RootNineFourths.ExternalOmegaNineFourths) :
    IsConnected (Set.univ : Set (Vec 2)) ∧
    (∀ x : Vec 2, (curvedWitness ω).spacetimeRegion.metric x = chartMetric) ∧
    Function.Injective (curvedWitness ω).spacetimeRegion.origin ∧
    (curvedWitness ω).weakField.radialPoint 1 = ![(1 : ℝ), 0] := by
  refine ⟨isConnected_univ, fun _ => rfl, ?_, ray_eq 1 le_rfl⟩
  change Function.Injective embed
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 2
  · exact congrFun h 3

/-- Positive central stress and Ricci components, vacuum and strictly negative
potential at the unit-radius orbit, and decay to zero at infinity. -/
theorem curvedWitness_nontrivial (ω : RootNineFourths.ExternalOmegaNineFourths) :
    0 < (curvedWitness ω).spacetimeRegion.T (0 : Vec 2) 0 0 ∧
    0 < (curvedWitness ω).spacetimeRegion.R (0 : Vec 2) 0 0 ∧
    (curvedWitness ω).spacetimeRegion.T ((curvedWitness ω).weakField.radialPoint 1) = 0 ∧
    (curvedWitness ω).weakField.potential 1 < 0 ∧
    Tendsto (curvedWitness ω).weakField.potential atTop (𝓝 0) := by
  refine ⟨(interior_positive 0 (by norm_num)).1, ?_, (ray_exterior 1 one_pos).2, ?_,
    weak.potential_tendsto_zero⟩
  · change 0 < frames.R 0 0 0
    rw [compare_R, mixedFrames_R_true]
    simpa [disk] using scale_pos
  · change -(pointCoupling wEta) * (1 : ℝ)⁻¹ < 0
    rw [coupling]
    norm_num

/-- The seven clauses at the single-chart witness, conditional on the rank input. -/
theorem emergent_spacetime_curved (ω : RootNineFourths.ExternalOmegaNineFourths) :
    BulkClause (curvedWitness ω) ∧
    FixedSectorClause ∧
    MobileSectorClause ∧
    RecordsClause ∧
    EmergentSpacetimeClause (curvedWitness ω) ∧
    ObservationMatchClause (curvedWitness ω) ∧
    PerPulseLawsClause :=
  emergent_spacetime (curvedWitness ω)

end

end Unification.SpineWitnessCurved
