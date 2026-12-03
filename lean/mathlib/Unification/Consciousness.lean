import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Consciousness, Code-Forming Layers, Highway Hypnosis, and Time Dilation

Formalization of Assignment E in the Unification library: a high-dimensional whole
evolving along metatime `τ` bound to a finite-bandwidth, thresholded code-forming layer.

Physical source (author's account, 3 December 2026):
> "when you push on the high dimensional system it forms an output in the code-forming
> layer. And if you push really hard then consciousness moves way upstream and you get
> time dilation. Consciousness only exists when there's change. Likewise, highway
> hypnosis, the high dimensional layer becomes *very* static and struggles to support
> consciousness."

Main results:
- **(E1)** Push forms an output: sustained push keeping `change ≥ c > 0` over length `L`
  with `c * L ≥ θ` crosses the threshold (`thresholdCrossings ≥ 1`), produces strictly
  positive registered output, and writes at least one bandwidth-respecting record
  (`recordsWritten ≥ 1`) whenever the window accommodates one bandwidth cycle
  (`1 ≤ B * L`, automatic in the unsaturated regime `c ≤ B * θ`).
- **(E2)** Consciousness only exists when there is change: `IsConscious ↔ CodeDriven`,
  static intervals (`change = 0`) and constant metric trajectories produce zero
  consciousness and zero records, and contrapositively any written record forces a
  metatime at which the whole is conscious.
- **(E3)** Highway hypnosis: as the change rate approaches `0`, the registered-time rate
  tends to `0`, the inter-record interval tends to `+∞`, and interval registered time
  tends to `0`.
- **(E4)** Time dilation under hard push: once push drives `change / θ > B`, the
  registered-time rate saturates at `B`, registered time per unit change drops strictly
  below `1 / θ`, both the instantaneous ratio `registeredRate / change` and the
  interval ratio `registeredTime / accumulatedChange` tend to `0` as `push → +∞`, and
  the upstream unregistered fraction tends to `1`.
- **(E5)** Connection to the Hinge (H1 & H2): under `CodeBoundWhole`, consciousness is
  equivalent to driving the code layer; distinct code outputs require consciousness;
  record-time is the only time held by the subject's record (factorization on equal-time
  fibers, unrecoverability of metatime across static intervals, reparametrization
  invariance of unsaturated record-time, and saturation blindness to excess upstream
  speed).
-/

namespace Unification.Consciousness

open Filter MeasureTheory Set
open scoped Topology

/-! ## Section 1: Metatime, Metric Speed, Consciousness, and Code-Forming Layer -/

section MetricSpeed

/-- `HasMetricSpeed w v τ` means `v` is the instantaneous metric speed (metric derivative)
of a trajectory `w : ℝ → W` in a pseudometric space `W` at metatime `τ`:
`dist (w (τ + h)) (w τ) / |h| → v` as `h → 0` with `h ≠ 0`. -/
def HasMetricSpeed {W : Type*} [PseudoMetricSpace W] (w : ℝ → W) (v : ℝ) (τ : ℝ) : Prop :=
  Tendsto (fun h : ℝ => dist (w (τ + h)) (w τ) / |h|) (𝓝[≠] 0) (𝓝 v)

/-- Metric speed is always nonnegative. -/
theorem HasMetricSpeed.nonneg {W : Type*} [PseudoMetricSpace W] {w : ℝ → W} {v τ : ℝ}
    (hv : HasMetricSpeed w v τ) : 0 ≤ v := by
  refine ge_of_tendsto hv (Eventually.of_forall fun h => ?_)
  exact div_nonneg dist_nonneg (abs_nonneg h)

/-- Metric speed at a metatime `τ` is unique. -/
theorem HasMetricSpeed.unique {W : Type*} [PseudoMetricSpace W] {w : ℝ → W} {v₁ v₂ τ : ℝ}
    (h₁ : HasMetricSpeed w v₁ τ) (h₂ : HasMetricSpeed w v₂ τ) : v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A trajectory that is locally constant near `τ` has metric speed `0` at `τ`. -/
theorem hasMetricSpeed_zero_of_eventuallyEq {W : Type*} [PseudoMetricSpace W]
    {w : ℝ → W} {τ : ℝ} (hconst : w =ᶠ[𝓝 τ] fun _ => w τ) :
    HasMetricSpeed w 0 τ := by
  have hshift : Tendsto (fun h : ℝ => τ + h) (𝓝[≠] 0) (𝓝 τ) := by
    have h0 : Tendsto (fun h : ℝ => τ + h) (𝓝 0) (𝓝 (τ + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, dist (w (τ + h)) (w τ) / |h| = 0 := by
    filter_upwards [hshift.eventually hconst] with h hh
    simp [hh]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- A trajectory constant on `[a, b]` has metric speed `0` at every interior point
`τ ∈ (a, b)`. -/
theorem hasMetricSpeed_zero_on_Ioo {W : Type*} [PseudoMetricSpace W]
    {w : ℝ → W} {a b τ : ℝ} (hconst : ∀ x ∈ Icc a b, w x = w a) (hτ : τ ∈ Ioo a b) :
    HasMetricSpeed w 0 τ := by
  apply hasMetricSpeed_zero_of_eventuallyEq
  have hmem : Ioo a b ∈ 𝓝 τ := Ioo_mem_nhds hτ.1 hτ.2
  filter_upwards [hmem] with x hx
  rw [hconst x (Ioo_subset_Icc_self hx), hconst τ (Ioo_subset_Icc_self hτ)]

/-- In any normed space, a differentiable trajectory `w` with derivative `w'` at `τ`
has metric speed `‖w'‖` at `τ`. -/
theorem hasMetricSpeed_of_hasDerivAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : ℝ → W} {w' : W} {τ : ℝ} (hd : HasDerivAt w w' τ) :
    HasMetricSpeed w ‖w'‖ τ := by
  have hslope : Tendsto (fun h : ℝ => h⁻¹ • (w (τ + h) - w τ)) (𝓝[≠] 0) (𝓝 w') := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).comp
      (show Tendsto (fun h : ℝ => τ + h) (𝓝[≠] 0) (𝓝[≠] τ) by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun h : ℝ => τ + h) (𝓝 0) (𝓝 (τ + 0)) :=
            tendsto_const_nhds.add tendsto_id
          rw [add_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          have hne : h ≠ 0 := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
          simp [hne])
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope_def_module]
  have hnorm : Tendsto (fun h : ℝ => ‖h⁻¹ • (w (τ + h) - w τ)‖) (𝓝[≠] 0) (𝓝 ‖w'‖) :=
    hslope.norm
  refine hnorm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div, dist_eq_norm]

end MetricSpeed

/-- Consciousness at metatime `τ`: the high-dimensional whole is undergoing strictly
positive change. (Author's account, 3 December 2026: "Consciousness only exists when
there's change.") -/
def IsConscious {T : Type*} (change : T → ℝ) (τ : T) : Prop :=
  0 < change τ

/-- A code-forming layer coupled to a high-dimensional whole.
(Author's account, 3 December 2026: records are emitted when accumulated change exceeds a
threshold `θ`, up to a maximum write bandwidth `B` records per unit metatime.) -/
structure CodeLayer where
  /-- Maximum number of records the code layer can write per unit metatime (`B > 0`). -/
  bandwidth : ℝ
  /-- Accumulated change of the whole required to form one output record (`θ > 0`). -/
  threshold : ℝ
  /-- Physical positivity of code-layer write bandwidth (`B > 0`). -/
  bandwidth_pos : 0 < bandwidth
  /-- Physical positivity of the change threshold per record (`θ > 0`). -/
  threshold_pos : 0 < threshold

namespace CodeLayer

/-- Continuum registered-time rate `dt/dτ = min(change / θ, B)` (records per unit metatime). -/
noncomputable def registeredRate (L : CodeLayer) (v : ℝ) : ℝ :=
  min (v / L.threshold) L.bandwidth

/-- Metatime interval between consecutive records at steady change rate `v`:
`(dt/dτ)⁻¹ = (min(v / θ, B))⁻¹`. -/
noncomputable def interRecordInterval (L : CodeLayer) (v : ℝ) : ℝ :=
  (L.registeredRate v)⁻¹

/-- Instantaneous time-dilation ratio: registered time elapsed per unit change of the whole,
`(dt/dτ) / v`. -/
noncomputable def dilationRatio (L : CodeLayer) (v : ℝ) : ℝ :=
  L.registeredRate v / v

/-- Fraction of the whole's change rate occurring upstream of what the code layer registers:
`(v - θ · dt/dτ) / v`. -/
noncomputable def upstreamFraction (L : CodeLayer) (v : ℝ) : ℝ :=
  (v - L.threshold * L.registeredRate v) / v

/-- Predicate asserting that the code-forming layer is actively driven (writing records at
a strictly positive rate) at metatime `τ`. -/
def CodeDriven (L : CodeLayer) {T : Type*} (change : T → ℝ) (τ : T) : Prop :=
  0 < L.registeredRate (change τ)

/-- Total accumulated (metatime-weighted) change of the whole on `[a, b]`: `∫ τ in a..b, v τ`. -/
noncomputable def accumulatedChange (v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ τ in a..b, v τ

/-- Continuum registered time written by the code layer on `[a, b]`:
`∫ τ in a..b, min(v τ / θ, B)`. -/
noncomputable def registeredTime (L : CodeLayer) (v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ τ in a..b, L.registeredRate (v τ)

/-- Discrete count of threshold crossings of accumulated change on `[a, b]`:
`⌊(∫_a^b v) / θ⌋₊`. -/
noncomputable def thresholdCrossings (L : CodeLayer) (v : ℝ → ℝ) (a b : ℝ) : ℕ :=
  ⌊accumulatedChange v a b / L.threshold⌋₊

/-- Discrete count of bandwidth-respecting records written on `[a, b]`:
`⌊∫_a^b min(v / θ, B)⌋₊`. -/
noncomputable def recordsWritten (L : CodeLayer) (v : ℝ → ℝ) (a b : ℝ) : ℕ :=
  ⌊L.registeredTime v a b⌋₊

theorem registeredRate_nonneg (L : CodeLayer) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ L.registeredRate v :=
  le_min (div_nonneg hv L.threshold_pos.le) L.bandwidth_pos.le

theorem registeredRate_le_bandwidth (L : CodeLayer) (v : ℝ) :
    L.registeredRate v ≤ L.bandwidth :=
  min_le_right _ _

theorem registeredRate_le_div_threshold (L : CodeLayer) (v : ℝ) :
    L.registeredRate v ≤ v / L.threshold :=
  min_le_left _ _

theorem registeredRate_zero (L : CodeLayer) : L.registeredRate 0 = 0 := by
  simp [registeredRate, L.bandwidth_pos.le]

theorem registeredRate_pos_iff (L : CodeLayer) (v : ℝ) :
    0 < L.registeredRate v ↔ 0 < v := by
  simp [registeredRate, L.bandwidth_pos, div_pos_iff_of_pos_right L.threshold_pos]

theorem registeredRate_mono (L : CodeLayer) : Monotone L.registeredRate := by
  intro v₁ v₂ h
  exact min_le_min_right L.bandwidth (div_le_div_of_nonneg_right h L.threshold_pos.le)

theorem continuous_registeredRate (L : CodeLayer) : Continuous L.registeredRate :=
  (continuous_id.div_const L.threshold).min continuous_const

/-- If `v` is interval-integrable and nonnegative on `[a, b]`, then `L.registeredRate ∘ v`
is automatically interval-integrable on `[a, b]` (being measurable and bounded by `B`). -/
theorem registeredRate_intervalIntegrable (L : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hv : IntervalIntegrable v volume a b) (hnonneg : ∀ τ ∈ uIcc a b, 0 ≤ v τ) :
    IntervalIntegrable (fun τ => L.registeredRate (v τ)) volume a b := by
  have hpart : ∀ {x y : ℝ}, IntegrableOn v (Ioc x y) volume →
      (∀ τ ∈ Ioc x y, 0 ≤ v τ) →
      IntegrableOn (fun τ => L.registeredRate (v τ)) (Ioc x y) volume := by
    intro x y hxy hnn
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := L.bandwidth)).mono'
      (L.continuous_registeredRate.comp_aestronglyMeasurable hxy.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [Real.norm_of_nonneg (L.registeredRate_nonneg (hnn τ hτ))]
    exact L.registeredRate_le_bandwidth (v τ)
  refine ⟨hpart hv.1 fun τ hτ => hnonneg τ (Ioc_subset_Icc_self.trans Icc_subset_uIcc hτ),
          hpart hv.2 fun τ hτ => hnonneg τ (Ioc_subset_Icc_self.trans Icc_subset_uIcc' hτ)⟩

/-- Registered time on `[a, b]` (`a ≤ b`) is nonnegative whenever change rate is nonnegative. -/
theorem registeredTime_nonneg (L : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hnonneg : ∀ τ ∈ Icc a b, 0 ≤ v τ) :
    0 ≤ L.registeredTime v a b := by
  unfold registeredTime
  exact intervalIntegral.integral_nonneg hab fun τ hτ =>
    L.registeredRate_nonneg (hnonneg τ hτ)

/-- Bandwidth ceiling: registered time on `[a, b]` can never exceed `B * (b - a)`. -/
theorem registeredTime_le_bandwidth_mul (L : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hnonneg : ∀ τ ∈ Icc a b, 0 ≤ v τ) :
    L.registeredTime v a b ≤ L.bandwidth * (b - a) := by
  have hint : IntervalIntegrable (fun τ => L.registeredRate (v τ)) volume a b :=
    L.registeredRate_intervalIntegrable hv (by simpa [uIcc_of_le hab] using hnonneg)
  have hle := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
    (fun τ _ => L.registeredRate_le_bandwidth (v τ))
  simpa [registeredTime, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle

/-- Threshold ceiling: registered time on `[a, b]` never exceeds `accumulatedChange / θ`. -/
theorem registeredTime_le_accumulatedChange_div (L : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hnonneg : ∀ τ ∈ Icc a b, 0 ≤ v τ) :
    L.registeredTime v a b ≤ accumulatedChange v a b / L.threshold := by
  have hint : IntervalIntegrable (fun τ => L.registeredRate (v τ)) volume a b :=
    L.registeredRate_intervalIntegrable hv (by simpa [uIcc_of_le hab] using hnonneg)
  have hdiv : IntervalIntegrable (fun τ => v τ / L.threshold) volume a b :=
    hv.div_const L.threshold
  have hle := intervalIntegral.integral_mono_on hab hint hdiv
    (fun τ _ => L.registeredRate_le_div_threshold (v τ))
  simpa [registeredTime, accumulatedChange, intervalIntegral.integral_div] using hle

end CodeLayer

/-! ## Push Response and Driven Whole -/

/-- Monotone push-to-change response of a high-dimensional whole.
(Author's account, 3 December 2026: pushing the high-dimensional system increases its
change rate; zero push leaves a static whole with zero change.) -/
structure PushResponse where
  /-- Change rate induced by push intensity `p ≥ 0`. -/
  response : ℝ → ℝ
  /-- Zero push leaves a static whole with zero change rate. -/
  response_zero : response 0 = 0
  /-- Higher push intensity produces at least as large a change rate (`p ≥ 0`). -/
  response_mono : MonotoneOn response (Ici 0)

theorem PushResponse.response_nonneg (P : PushResponse) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ P.response p := by
  rw [← P.response_zero]
  exact P.response_mono (by simp : (0 : ℝ) ∈ Ici 0) hp hp

/-- A high-dimensional whole evolving along metatime `τ : ℝ` in a pseudometric space `W`,
driven by a nonnegative push profile `push : ℝ → ℝ` through a monotone `PushResponse`. -/
structure DrivenWhole (W : Type*) [PseudoMetricSpace W] where
  /-- State trajectory `w : ℝ → W` of the whole along metatime `τ`. -/
  state : ℝ → W
  /-- Instantaneous change rate of the whole at metatime `τ`. -/
  change : ℝ → ℝ
  /-- `change τ` is the metric speed of `state` at metatime `τ`. -/
  hasSpeed : ∀ τ, HasMetricSpeed state (change τ) τ
  /-- Applied push intensity along metatime `τ`. -/
  push : ℝ → ℝ
  /-- Push intensity is nonnegative. -/
  push_nonneg : ∀ τ, 0 ≤ push τ
  /-- Monotone push-to-change response law of the whole. -/
  drive : PushResponse
  /-- The whole's change rate is determined by the push via `drive`. -/
  change_eq_response : ∀ τ, change τ = drive.response (push τ)

theorem DrivenWhole.change_nonneg {W : Type*} [PseudoMetricSpace W]
    (DW : DrivenWhole W) (τ : ℝ) : 0 ≤ DW.change τ :=
  (DW.hasSpeed τ).nonneg

/-! ## Section 2: (E1) Push Forms an Output -/

section PushFormsOutput

/-- **(E1a) Push accumulates threshold and forms output**:
if the whole's change rate stays at least `c > 0` on an interval `[a, a + len]` of length
`len > 0` with `c * len ≥ θ`, then:
1. accumulated change on `[a, a + len]` is at least `θ`,
2. at least one threshold crossing occurs (`1 ≤ thresholdCrossings`), and
3. continuum registered time is strictly positive (`≥ min 1 (B * len) > 0`). -/
theorem push_accumulates_threshold (L : CodeLayer) {v : ℝ → ℝ} {a len c : ℝ}
    (hc : 0 < c) (hlen : 0 < len) (hCL : L.threshold ≤ c * len)
    (hv : IntervalIntegrable v volume a (a + len))
    (hge : ∀ τ ∈ Icc a (a + len), c ≤ v τ) :
    L.threshold ≤ CodeLayer.accumulatedChange v a (a + len) ∧
    1 ≤ L.thresholdCrossings v a (a + len) ∧
    min 1 (L.bandwidth * len) ≤ L.registeredTime v a (a + len) ∧
    0 < L.registeredTime v a (a + len) := by
  have hab : a ≤ a + len := by linarith
  have hnonneg : ∀ τ ∈ Icc a (a + len), 0 ≤ v τ := fun τ hτ => le_trans hc.le (hge τ hτ)
  have hacc : c * len ≤ CodeLayer.accumulatedChange v a (a + len) := by
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hv hge
    simpa [CodeLayer.accumulatedChange, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm] using hmono
  have hth : L.threshold ≤ CodeLayer.accumulatedChange v a (a + len) := hCL.trans hacc
  have hcross : 1 ≤ L.thresholdCrossings v a (a + len) := by
    unfold CodeLayer.thresholdCrossings
    rw [Nat.one_le_floor_iff, le_div_iff₀ L.threshold_pos, one_mul]
    exact hth
  have hrate_int : IntervalIntegrable (fun τ => L.registeredRate (v τ)) volume a (a + len) :=
    L.registeredRate_intervalIntegrable hv (by simpa [uIcc_of_le hab] using hnonneg)
  have hrate_ge : ∀ τ ∈ Icc a (a + len), L.registeredRate c ≤ L.registeredRate (v τ) :=
    fun τ hτ => L.registeredRate_mono (hge τ hτ)
  have hreg_ge : L.registeredRate c * len ≤ L.registeredTime v a (a + len) := by
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hrate_int hrate_ge
    simpa [CodeLayer.registeredTime, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm] using hmono
  have hmin_eq : L.registeredRate c * len = min (c * len / L.threshold) (L.bandwidth * len) := by
    unfold CodeLayer.registeredRate
    rw [min_mul_of_nonneg _ _ hlen.le, div_mul_eq_mul_div]
  have h1_le_cl : 1 ≤ c * len / L.threshold := by
    rw [le_div_iff₀ L.threshold_pos, one_mul]
    exact hCL
  have hmin_bound : min 1 (L.bandwidth * len) ≤ L.registeredTime v a (a + len) := by
    calc
      min 1 (L.bandwidth * len)
        ≤ min (c * len / L.threshold) (L.bandwidth * len) := min_le_min_right _ h1_le_cl
      _ = L.registeredRate c * len := hmin_eq.symm
      _ ≤ L.registeredTime v a (a + len) := hreg_ge
  have hmin_pos : 0 < min 1 (L.bandwidth * len) :=
    lt_min zero_lt_one (mul_pos L.bandwidth_pos hlen)
  exact ⟨hth, hcross, hmin_bound, lt_of_lt_of_le hmin_pos hmin_bound⟩

/-- **(E1b) Bandwidth-limited full record formation**:
under the conditions of `push_accumulates_threshold`, if the interval is also at least one
bandwidth cycle wide (`1 ≤ B * len`), then continuum registered time is at least `1` and
the code layer writes at least one full bandwidth-respecting record (`1 ≤ recordsWritten`). -/
theorem push_writes_record_of_bandwidth_window (L : CodeLayer) {v : ℝ → ℝ} {a len c : ℝ}
    (hc : 0 < c) (hlen : 0 < len) (hCL : L.threshold ≤ c * len)
    (hBL : 1 ≤ L.bandwidth * len)
    (hv : IntervalIntegrable v volume a (a + len))
    (hge : ∀ τ ∈ Icc a (a + len), c ≤ v τ) :
    1 ≤ L.registeredTime v a (a + len) ∧
    1 ≤ L.recordsWritten v a (a + len) := by
  have ⟨_, _, hmin, _⟩ := push_accumulates_threshold L hc hlen hCL hv hge
  have h1 : 1 ≤ L.registeredTime v a (a + len) := by
    have : min 1 (L.bandwidth * len) = 1 := min_eq_left hBL
    rwa [this] at hmin
  refine ⟨h1, ?_⟩
  unfold CodeLayer.recordsWritten
  rwa [Nat.one_le_floor_iff]

/-- **(E1c) Unsaturated record formation**:
in the unsaturated regime (`c ≤ B * θ`), the threshold condition `c * len ≥ θ` alone
automatically implies `1 ≤ B * len`, so the code layer writes at least one full record
with no separate bandwidth-window assumption. -/
theorem push_writes_record_unsaturated (L : CodeLayer) {v : ℝ → ℝ} {a len c : ℝ}
    (hc : 0 < c) (hlen : 0 < len) (hCL : L.threshold ≤ c * len)
    (hunsat : c ≤ L.bandwidth * L.threshold)
    (hv : IntervalIntegrable v volume a (a + len))
    (hge : ∀ τ ∈ Icc a (a + len), c ≤ v τ) :
    1 ≤ L.registeredTime v a (a + len) ∧
    1 ≤ L.recordsWritten v a (a + len) := by
  have hBL : 1 ≤ L.bandwidth * len := by
    have h1 : L.threshold ≤ (L.bandwidth * L.threshold) * len :=
      hCL.trans (mul_le_mul_of_nonneg_right hunsat hlen.le)
    have h2 : 1 * L.threshold ≤ (L.bandwidth * len) * L.threshold := by
      linarith
    exact le_of_mul_le_mul_right h2 L.threshold_pos
  exact push_writes_record_of_bandwidth_window L hc hlen hCL hBL hv hge

/-- **(E1d) Push-driven output on a `DrivenWhole`**:
if a sustained push `p ≥ p₀ ≥ 0` on `[a, a + len]` drives the response above `c > 0`
with `c * len ≥ θ`, monotonicity of `PushResponse` ensures threshold crossing and
positive registered output, and a full bandwidth-respecting record whenever `1 ≤ B * len`. -/
theorem drivenWhole_push_forms_output {W : Type*} [PseudoMetricSpace W]
    (DW : DrivenWhole W) (L : CodeLayer) {a len p₀ c : ℝ}
    (hp₀ : 0 ≤ p₀) (hc : 0 < c) (hlen : 0 < len)
    (hresp : c ≤ DW.drive.response p₀) (hCL : L.threshold ≤ c * len)
    (hpush : ∀ τ ∈ Icc a (a + len), p₀ ≤ DW.push τ)
    (hv : IntervalIntegrable DW.change volume a (a + len)) :
    1 ≤ L.thresholdCrossings DW.change a (a + len) ∧
    0 < L.registeredTime DW.change a (a + len) ∧
    (1 ≤ L.bandwidth * len → 1 ≤ L.recordsWritten DW.change a (a + len)) := by
  have hge : ∀ τ ∈ Icc a (a + len), c ≤ DW.change τ := by
    intro τ hτ
    rw [DW.change_eq_response τ]
    exact hresp.trans (DW.drive.response_mono hp₀ (DW.push_nonneg τ) (hpush τ hτ))
  have ⟨_, hcross, _, hpos⟩ := push_accumulates_threshold L hc hlen hCL hv hge
  refine ⟨hcross, hpos, fun hBL => ?_⟩
  exact (push_writes_record_of_bandwidth_window L hc hlen hCL hBL hv hge).2

end PushFormsOutput

/-! ## Section 3: (E2) Consciousness Only Exists When There Is Change -/

section ConsciousnessAndChange

/-- **(E2a) Consciousness iff the code layer is actively driven**:
at any metatime `τ` (for any metatime type `T`), `change τ > 0` if and only if the code
layer's registered-time rate is strictly positive. -/
theorem conscious_iff_codeDriven (L : CodeLayer) {T : Type*} (change : T → ℝ) (τ : T) :
    IsConscious change τ ↔ L.CodeDriven change τ := by
  unfold IsConscious CodeLayer.CodeDriven
  exact (L.registeredRate_pos_iff (change τ)).symm

/-- **(E2b) Static interval produces neither consciousness nor records**:
if the whole is static on `[a, b]` (`change = 0` on `[a, b]`), then the subject is not
conscious at any point of `[a, b]`, accumulated change and registered time vanish, and
zero records are written. -/
theorem static_interval_no_consciousness_no_record (L : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hstatic : ∀ τ ∈ Icc a b, v τ = 0) :
    (∀ τ ∈ Icc a b, ¬ IsConscious v τ) ∧
    CodeLayer.accumulatedChange v a b = 0 ∧
    L.registeredTime v a b = 0 ∧
    L.recordsWritten v a b = 0 ∧
    L.thresholdCrossings v a b = 0 := by
  have hnotc : ∀ τ ∈ Icc a b, ¬ IsConscious v τ := by
    intro τ hτ hpos
    unfold IsConscious at hpos
    linarith [hstatic τ hτ]
  have hacc : CodeLayer.accumulatedChange v a b = 0 := by
    unfold CodeLayer.accumulatedChange
    have heq : EqOn v (fun _ => (0 : ℝ)) (uIcc a b) := by
      intro τ hτ
      rw [uIcc_of_le hab] at hτ
      exact hstatic τ hτ
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hreg : L.registeredTime v a b = 0 := by
    unfold CodeLayer.registeredTime
    have heq : EqOn (fun τ => L.registeredRate (v τ)) (fun _ => (0 : ℝ)) (uIcc a b) := by
      intro τ hτ
      rw [uIcc_of_le hab] at hτ
      simp [hstatic τ hτ, L.registeredRate_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  refine ⟨hnotc, hacc, hreg, ?_, ?_⟩
  · simp [CodeLayer.recordsWritten, hreg]
  · simp [CodeLayer.thresholdCrossings, hacc]

/-- **(E2c) Constant metric trajectory on `[a, b]`**:
if the whole's trajectory `w : ℝ → W` is constant on `[a, b]` and `v` is its metric speed,
then `w` is not conscious anywhere on the open interval `(a, b)`, and zero accumulated
change, zero registered time, and zero records occur on `[a, b]` (even without assuming
anything about `w` outside `[a, b]`). -/
theorem static_trajectory_no_consciousness_no_record {W : Type*} [PseudoMetricSpace W]
    (L : CodeLayer) {w : ℝ → W} {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hspeed : ∀ τ, HasMetricSpeed w (v τ) τ)
    (hconst : ∀ τ ∈ Icc a b, w τ = w a) :
    (∀ τ ∈ Ioo a b, ¬ IsConscious v τ) ∧
    CodeLayer.accumulatedChange v a b = 0 ∧
    L.registeredTime v a b = 0 ∧
    L.recordsWritten v a b = 0 := by
  have hv_zero : ∀ τ ∈ Ioo a b, v τ = 0 := fun τ hτ =>
    (hspeed τ).unique (hasMetricSpeed_zero_on_Ioo hconst hτ)
  have hnotc : ∀ τ ∈ Ioo a b, ¬ IsConscious v τ := by
    intro τ hτ hpos
    unfold IsConscious at hpos
    linarith [hv_zero τ hτ]
  have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc a b → v τ = 0 := by
    have hneq : ∀ᵐ τ ∂volume, τ ≠ b := by
      rw [ae_iff]
      simp
    filter_upwards [hneq] with τ hτb hmem
    rw [uIoc_of_le hab] at hmem
    exact hv_zero τ ⟨hmem.1, lt_of_le_of_ne hmem.2 hτb⟩
  have hacc : CodeLayer.accumulatedChange v a b = 0 := by
    unfold CodeLayer.accumulatedChange
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hreg : L.registeredTime v a b = 0 := by
    unfold CodeLayer.registeredTime
    have hae_reg : ∀ᵐ τ ∂volume, τ ∈ uIoc a b → L.registeredRate (v τ) = 0 := by
      filter_upwards [hae] with τ hτ hmem
      simp [hτ hmem, L.registeredRate_zero]
    rw [intervalIntegral.integral_congr_ae hae_reg, intervalIntegral.integral_zero]
  refine ⟨hnotc, hacc, hreg, ?_⟩
  simp [CodeLayer.recordsWritten, hreg]

/-- **(E2d) Zero push on a `DrivenWhole` gives no consciousness and no records**. -/
theorem zero_push_no_consciousness_no_record {W : Type*} [PseudoMetricSpace W]
    (DW : DrivenWhole W) (L : CodeLayer) {a b : ℝ}
    (hab : a ≤ b) (hzero : ∀ τ ∈ Icc a b, DW.push τ = 0) :
    (∀ τ ∈ Icc a b, ¬ IsConscious DW.change τ) ∧
    L.registeredTime DW.change a b = 0 ∧
    L.recordsWritten DW.change a b = 0 := by
  have hstatic : ∀ τ ∈ Icc a b, DW.change τ = 0 := fun τ hτ => by
    rw [DW.change_eq_response τ, hzero τ hτ, DW.drive.response_zero]
  have ⟨hnotc, _, hreg, hrec, _⟩ :=
    static_interval_no_consciousness_no_record L hab hstatic
  exact ⟨hnotc, hreg, hrec⟩

/-- **(E2e) Contrapositive**: if strictly positive registered time accumulates on `[a, b]`
(in particular, if at least one record is written on `[a, b]`), then there exists a
metatime `τ ∈ [a, b]` at which the whole is conscious (`change τ > 0`). -/
theorem exists_conscious_of_registeredTime_pos (L : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hnonneg : ∀ τ ∈ Icc a b, 0 ≤ v τ)
    (hpos : 0 < L.registeredTime v a b) :
    ∃ τ ∈ Icc a b, IsConscious v τ := by
  by_contra hall
  push Not at hall
  have hstatic : ∀ τ ∈ Icc a b, v τ = 0 := by
    intro τ hτ
    have hle : v τ ≤ 0 := not_lt.mp (hall τ hτ)
    exact le_antisymm hle (hnonneg τ hτ)
  have ⟨_, _, hreg, _, _⟩ := static_interval_no_consciousness_no_record L hab hstatic
  linarith

/-- Corollary of `(E2e)`: writing at least one record on `[a, b]` implies consciousness
at some metatime in `[a, b]`. -/
theorem exists_conscious_of_recordsWritten_pos (L : CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hnonneg : ∀ τ ∈ Icc a b, 0 ≤ v τ)
    (hrec : 1 ≤ L.recordsWritten v a b) :
    ∃ τ ∈ Icc a b, IsConscious v τ := by
  have hge1 : 1 ≤ L.registeredTime v a b := by
    unfold CodeLayer.recordsWritten at hrec
    rwa [Nat.one_le_floor_iff] at hrec
  exact exists_conscious_of_registeredTime_pos L hab hnonneg (lt_of_lt_of_le zero_lt_one hge1)

end ConsciousnessAndChange

/-! ## Section 4: (E3) Highway Hypnosis -/

section HighwayHypnosis

/-- **(E3a) Highway hypnosis — registered-time rate vanishes**:
as the high-dimensional change rate approaches `0`, the registered-time rate tends to `0`. -/
theorem highway_hypnosis_rate (L : CodeLayer) :
    Tendsto L.registeredRate (𝓝 0) (𝓝 0) := by
  have hcont := L.continuous_registeredRate.tendsto 0
  rwa [L.registeredRate_zero] at hcont

/-- One-sided nonnegative approach (`v → 0⁺` in `𝓝[≥] 0`): registered-time rate tends to `0`. -/
theorem highway_hypnosis_rate_nonneg (L : CodeLayer) :
    Tendsto L.registeredRate (𝓝[≥] 0) (𝓝 0) :=
  (highway_hypnosis_rate L).mono_left nhdsWithin_le_nhds

/-- Positive approach (`v → 0⁺` in `𝓝[>] 0`): registered-time rate approaches `0` through
strictly positive values. -/
theorem highway_hypnosis_rate_pos (L : CodeLayer) :
    Tendsto L.registeredRate (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(highway_hypnosis_rate L).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (L.registeredRate_pos_iff v).mpr hv

/-- **(E3b) Highway hypnosis — inter-record interval diverges**:
as the change rate approaches `0` from above (`𝓝[>] 0`), the metatime interval between
consecutive records `interRecordInterval = (dt/dτ)⁻¹` diverges to `+∞`. -/
theorem highway_hypnosis_interval (L : CodeLayer) :
    Tendsto L.interRecordInterval (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp (highway_hypnosis_rate_pos L)

/-- **(E3c) Highway hypnosis along an arbitrary filter**:
if a change-rate process `v : α → ℝ` tends to `0` along a filter `l`, then its
registered-time rate tends to `0`; if `v` tends to `0` through positive values
(`𝓝[>] 0`), then the interval between records diverges to `+∞`. -/
theorem highway_hypnosis_along_filter (L : CodeLayer) {α : Type*} {l : Filter α}
    {v : α → ℝ} :
    (Tendsto v l (𝓝 0) → Tendsto (fun x => L.registeredRate (v x)) l (𝓝 0)) ∧
    (Tendsto v l (𝓝[>] 0) → Tendsto (fun x => L.interRecordInterval (v x)) l atTop) :=
  ⟨fun h => (highway_hypnosis_rate L).comp h,
   fun h => (highway_hypnosis_interval L).comp h⟩

/-- **(E3d) Highway hypnosis on a metatime interval**:
if a family of change-rate profiles `v x` on `[a, b]` (`a ≤ b`) is uniformly bounded by
`ε x → 0`, then the total registered time written on `[a, b]` tends to `0`. -/
theorem highway_hypnosis_interval_registeredTime (L : CodeLayer) {α : Type*} {l : Filter α}
    {v : α → ℝ → ℝ} {ε : α → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hε : Tendsto ε l (𝓝 0))
    (hint : ∀ᶠ x in l, IntervalIntegrable (v x) volume a b)
    (hbounds : ∀ᶠ x in l, ∀ τ ∈ Icc a b, 0 ≤ v x τ ∧ v x τ ≤ ε x) :
    Tendsto (fun x => L.registeredTime (v x) a b) l (𝓝 0) := by
  have hupper : Tendsto (fun x => (ε x * (b - a)) / L.threshold) l (𝓝 0) := by
    simpa using ((hε.mul_const (b - a)).div_const L.threshold)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hbounds] with x hx
    exact L.registeredTime_nonneg hab fun τ hτ => (hx τ hτ).1
  · filter_upwards [hint, hbounds] with x hix hx
    have hnn : ∀ τ ∈ Icc a b, 0 ≤ v x τ := fun τ hτ => (hx τ hτ).1
    have hle1 : L.registeredTime (v x) a b ≤ CodeLayer.accumulatedChange (v x) a b / L.threshold :=
      L.registeredTime_le_accumulatedChange_div hab hix hnn
    have hacc : CodeLayer.accumulatedChange (v x) a b ≤ ε x * (b - a) := by
      have hm := intervalIntegral.integral_mono_on hab hix intervalIntegrable_const
        (fun τ hτ => (hx τ hτ).2)
      simpa [CodeLayer.accumulatedChange, intervalIntegral.integral_const, smul_eq_mul,
        mul_comm] using hm
    exact hle1.trans (div_le_div_of_nonneg_right hacc L.threshold_pos.le)

end HighwayHypnosis

/-! ## Section 5: (E4) Time Dilation Under Hard Push -/

section TimeDilation

/-- **(E4a) Saturation above bandwidth**:
whenever `change / θ ≥ B`, the registered-time rate saturates identically at `B`. -/
theorem registeredRate_eq_bandwidth_of_saturated (L : CodeLayer) {v : ℝ}
    (hsat : L.bandwidth ≤ v / L.threshold) :
    L.registeredRate v = L.bandwidth :=
  min_eq_right hsat

/-- **(E4b) Strict slowdown of registered time per unit change above bandwidth**:
below saturation (`0 < v ≤ B * θ`), `dilationRatio = 1 / θ`; above saturation
(`v / θ > B`), `dilationRatio = B / v < 1 / θ`. -/
theorem dilationRatio_eq_inv_threshold_of_unsaturated (L : CodeLayer) {v : ℝ}
    (hv : 0 < v) (hunsat : v / L.threshold ≤ L.bandwidth) :
    L.dilationRatio v = 1 / L.threshold := by
  unfold CodeLayer.dilationRatio CodeLayer.registeredRate
  rw [min_eq_left hunsat]
  field_simp [hv.ne', L.threshold_pos.ne']

theorem dilationRatio_lt_unsaturated_of_saturated (L : CodeLayer) {v : ℝ}
    (hsat : L.bandwidth < v / L.threshold) :
    L.dilationRatio v < 1 / L.threshold := by
  have hv : 0 < v := by
    have h1 : 0 < v / L.threshold := lt_trans L.bandwidth_pos hsat
    exact (div_pos_iff_of_pos_right L.threshold_pos).mp h1
  unfold CodeLayer.dilationRatio
  rw [registeredRate_eq_bandwidth_of_saturated L hsat.le]
  rw [div_lt_div_iff₀ hv L.threshold_pos, one_mul]
  exact (lt_div_iff₀ L.threshold_pos).mp hsat

/-- **(E4c) Registered-time rate saturates to `B` as push drives `change → +∞`**. -/
theorem time_dilation_rate_saturates (L : CodeLayer) {v : ℝ → ℝ}
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun p => L.registeredRate (v p)) atTop (𝓝 L.bandwidth) := by
  have hev : ∀ᶠ p in atTop, L.registeredRate (v p) = L.bandwidth := by
    filter_upwards [hv.eventually_ge_atTop (L.bandwidth * L.threshold)] with p hp
    apply registeredRate_eq_bandwidth_of_saturated
    exact (le_div_iff₀ L.threshold_pos).mpr hp
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- **(E4d) Instantaneous time dilation under hard push**:
if `change p → +∞` as push `p → +∞`, then the ratio
`(registered-time rate) / (change of the whole)` tends to `0`. -/
theorem time_dilation_ratio_tendsto_zero (L : CodeLayer) {v : ℝ → ℝ}
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun p => L.dilationRatio (v p)) atTop (𝓝 0) := by
  have hev : ∀ᶠ p in atTop, L.dilationRatio (v p) = L.bandwidth * (v p)⁻¹ := by
    filter_upwards [hv.eventually_ge_atTop (L.bandwidth * L.threshold)] with p hp
    unfold CodeLayer.dilationRatio
    rw [registeredRate_eq_bandwidth_of_saturated L ((le_div_iff₀ L.threshold_pos).mpr hp),
      div_eq_mul_inv]
  have hlim : Tendsto (fun p => L.bandwidth * (v p)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hv).const_mul L.bandwidth
  exact hlim.congr' (hev.mono fun _ h => h.symm)

/-- **(E4e) Interval time dilation under hard push**:
on any nondegenerate metatime interval `[a, b]` (`a < b`), if a push-parameterized family
of nonnegative integrable change rates `v p` has metatime-weighted change
`accumulatedChange (v p) a b → +∞` as `p → +∞`, then the ratio
`(registered time on [a, b]) / (metatime-weighted change on [a, b])` tends to `0`. -/
theorem time_dilation_interval_ratio_tendsto_zero (L : CodeLayer) {v : ℝ → ℝ → ℝ}
    {a b : ℝ} (hab : a < b)
    (hint : ∀ᶠ p in atTop, IntervalIntegrable (v p) volume a b)
    (hnonneg : ∀ᶠ p in atTop, ∀ τ ∈ Icc a b, 0 ≤ v p τ)
    (hgrow : Tendsto (fun p => CodeLayer.accumulatedChange (v p) a b) atTop atTop) :
    Tendsto (fun p => L.registeredTime (v p) a b / CodeLayer.accumulatedChange (v p) a b)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun p => (L.bandwidth * (b - a)) *
      (CodeLayer.accumulatedChange (v p) a b)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hgrow).const_mul (L.bandwidth * (b - a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hnonneg, hgrow.eventually_gt_atTop 0] with p hp hpos
    exact div_nonneg (L.registeredTime_nonneg hab.le hp) hpos.le
  · filter_upwards [hint, hnonneg, hgrow.eventually_gt_atTop 0] with p hix hp hpos
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (L.registeredTime_le_bandwidth_mul hab.le hix hp) hpos.le

/-- **(E4f) Activity moves upstream of the code layer**:
under hard push (`change p → +∞`), the fraction of the whole's change rate occurring
upstream of what is registered `(v - θ · dt/dτ) / v` tends to `1`. -/
theorem upstream_fraction_tendsto_one (L : CodeLayer) {v : ℝ → ℝ}
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun p => L.upstreamFraction (v p)) atTop (𝓝 1) := by
  have hev : ∀ᶠ p in atTop, L.upstreamFraction (v p) = 1 - L.threshold * L.dilationRatio (v p) := by
    filter_upwards [hv.eventually_gt_atTop 0] with p hp
    unfold CodeLayer.upstreamFraction CodeLayer.dilationRatio
    field_simp [hp.ne']
  have hlim : Tendsto (fun p => 1 - L.threshold * L.dilationRatio (v p)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun p => L.threshold * L.dilationRatio (v p)) atTop (𝓝 0) := by
      simpa using (time_dilation_ratio_tendsto_zero L hv).const_mul L.threshold
    simpa using tendsto_const_nhds.sub h0
  exact hlim.congr' (hev.mono fun _ h => h.symm)

/-- In the saturated regime (`B * θ ≤ v₁ ≤ v₂`), registered time per unit change slows
monotonically as change grows. -/
theorem dilationRatio_antitone_of_saturated (L : CodeLayer) {v₁ v₂ : ℝ}
    (hsat : L.bandwidth * L.threshold ≤ v₁) (hle : v₁ ≤ v₂) :
    L.dilationRatio v₂ ≤ L.dilationRatio v₁ := by
  have hv₁ : 0 < v₁ := lt_of_lt_of_le (mul_pos L.bandwidth_pos L.threshold_pos) hsat
  have hv₂ : 0 < v₂ := lt_of_lt_of_le hv₁ hle
  unfold CodeLayer.dilationRatio
  rw [registeredRate_eq_bandwidth_of_saturated L ((le_div_iff₀ L.threshold_pos).mpr hsat),
      registeredRate_eq_bandwidth_of_saturated L
        ((le_div_iff₀ L.threshold_pos).mpr (hsat.trans hle))]
  exact div_le_div_of_nonneg_left L.bandwidth_pos.le hv₁ hle

/-- **(E4g) Combined hard-push time dilation for a `PushResponse`**:
if a whole's monotone push response diverges (`P.response p → +∞` as `p → +∞`), then
(1) the registered-time rate saturates to `B`,
(2) the registered-time-to-change ratio tends to `0`, and
(3) the upstream unregistered fraction tends to `1`. -/
theorem pushResponse_time_dilation (L : CodeLayer) (P : PushResponse)
    (hgrow : Tendsto P.response atTop atTop) :
    Tendsto (fun p => L.registeredRate (P.response p)) atTop (𝓝 L.bandwidth) ∧
    Tendsto (fun p => L.dilationRatio (P.response p)) atTop (𝓝 0) ∧
    Tendsto (fun p => L.upstreamFraction (P.response p)) atTop (𝓝 1) :=
  ⟨time_dilation_rate_saturates L hgrow,
   time_dilation_ratio_tendsto_zero L hgrow,
   upstream_fraction_tendsto_one L hgrow⟩

end TimeDilation

/-! ## Section 6: (E5) Connection to the Hinge (H1 & H2) -/

section HingeConnection

/-- **Hypothesis (H1)** (author, 3 December 2026): a turbulent flow is a whole upstream of
spacetime whose law carries nonzero triangle content (`S law ≠ 0`, instantiated in
`Unification/Hinge.lean` by `Whole.separatingTest`). -/
structure WholeUpstream (W Law TestVal : Type*) [PseudoMetricSpace W] [Zero TestVal] where
  /-- Separating test functional `S` detecting triangle content of the whole's law. -/
  separatingTest : Law → TestVal
  /-- Dynamical law of the high-dimensional whole. -/
  law : Law
  /-- (H1) Nonzero triangle content: `S law ≠ 0`. -/
  triangleContent : separatingTest law ≠ 0

/-- **Hypothesis (H2)** (author, 3 December 2026): an intelligence is a whole upstream of
spacetime (H1) bound to a code-forming layer via a low-dimensional, rate-independent map
from the whole's states onto records describing its high-dimensional structure. -/
structure CodeBoundWhole (W Law TestVal Record : Type*)
    [PseudoMetricSpace W] [Zero TestVal] extends WholeUpstream W Law TestVal where
  /-- The finite-bandwidth, thresholded code-forming layer. -/
  layer : CodeLayer
  /-- (H2) Rate-independent map from states of the whole onto low-dimensional records. -/
  codeMap : W → Record

/-- Cumulative record-time anchored at reference metatime `τ₀`:
`t(τ) = ∫ τ₀..τ, min(change / θ, B)`. -/
noncomputable def CodeBoundWhole.recordTime {W Law TestVal Record : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) (v : ℝ → ℝ) (τ₀ τ : ℝ) : ℝ :=
  H.layer.registeredTime v τ₀ τ

/-- **(E5a) Under H2, consciousness is equivalent to driving the code layer**:
for a whole upstream of spacetime (H1) bound to a code layer (H2), consciousness at any
metatime `τ` holds if and only if the code layer is actively being driven (`dt/dτ > 0`). -/
theorem hinge_conscious_iff_codeDriven {W Law TestVal Record T : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) (v : T → ℝ) (τ : T) :
    IsConscious v τ ↔ H.layer.CodeDriven v τ :=
  conscious_iff_codeDriven H.layer v τ

/-- **(E5b) Distinct code outputs require consciousness and positive registered time**:
under H2 (with `W` a metric space), if the trajectory's distance is bounded by its
accumulated change `dist (w a) (w b) ≤ ∫_a^b v`, then whenever the code output changes
between `a` and `b` (`codeMap (w a) ≠ codeMap (w b)`), strictly positive accumulated
change and registered time occur and the subject is conscious at some metatime in `[a, b]`. -/
theorem hinge_codeChange_implies_conscious {W Law TestVal Record : Type*}
    [MetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) {w : ℝ → W} {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hnonneg : ∀ τ ∈ Icc a b, 0 ≤ v τ)
    (harc : dist (w a) (w b) ≤ CodeLayer.accumulatedChange v a b)
    (hcode : H.codeMap (w a) ≠ H.codeMap (w b)) :
    0 < CodeLayer.accumulatedChange v a b ∧
    0 < H.layer.registeredTime v a b ∧
    ∃ τ ∈ Icc a b, IsConscious v τ := by
  have hwne : w a ≠ w b := fun h => hcode (congrArg H.codeMap h)
  have hdist_pos : 0 < dist (w a) (w b) := dist_pos.mpr hwne
  have hacc_pos : 0 < CodeLayer.accumulatedChange v a b := lt_of_lt_of_le hdist_pos harc
  have hreg_pos : 0 < H.layer.registeredTime v a b := by
    by_contra hle
    have hzero : H.layer.registeredTime v a b = 0 :=
      le_antisymm (not_lt.mp hle) (H.layer.registeredTime_nonneg hab hnonneg)
    have hint_reg : IntegrableOn (fun τ => H.layer.registeredRate (v τ)) (Ioc a b) volume :=
      (H.layer.registeredRate_intervalIntegrable hv
        (by simpa [uIcc_of_le hab] using hnonneg)).1
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun τ => H.layer.registeredRate (v τ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact H.layer.registeredRate_nonneg (hnonneg τ (Ioc_subset_Icc_self hτ))
    have hint_eq0 : ∫ τ in Ioc a b, H.layer.registeredRate (v τ) = 0 := by
      simpa [CodeLayer.registeredTime, intervalIntegral.integral_of_le hab] using hzero
    have hae_reg0 : (fun τ => H.layer.registeredRate (v τ)) =ᵐ[volume.restrict (Ioc a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_reg).mp hint_eq0
    have hae_v0 : v =ᵐ[volume.restrict (Ioc a b)] 0 := by
      filter_upwards [hae_reg0, ae_restrict_mem measurableSet_Ioc] with τ hτ0 hτmem
      have hnn := hnonneg τ (Ioc_subset_Icc_self hτmem)
      rcases lt_or_eq_of_le hnn with hpos | heq
      · have hpos' : 0 < H.layer.registeredRate (v τ) :=
          (H.layer.registeredRate_pos_iff (v τ)).mpr hpos
        change H.layer.registeredRate (v τ) = 0 at hτ0
        linarith
      · exact heq.symm
    have hacc_zero : CodeLayer.accumulatedChange v a b = 0 := by
      unfold CodeLayer.accumulatedChange
      rw [intervalIntegral.integral_of_le hab, integral_congr_ae hae_v0]
      simp
    linarith
  exact ⟨hacc_pos, hreg_pos,
    exists_conscious_of_registeredTime_pos H.layer hab hnonneg hreg_pos⟩

/-- **(E5c) Record-time factorization**:
an observable along metatime `obs : ℝ → α` factors through the subject's record-time
`t := H.recordTime v τ₀` if and only if it cannot distinguish metatimes with equal
record-time. -/
theorem hinge_record_factors_through_recordTime {W Law TestVal Record α : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) (v : ℝ → ℝ) (τ₀ : ℝ) (obs : ℝ → α) :
    (∃ f : ℝ → α, ∀ τ, obs τ = f (H.recordTime v τ₀ τ)) ↔
      (∀ τ₁ τ₂, H.recordTime v τ₀ τ₁ = H.recordTime v τ₀ τ₂ → obs τ₁ = obs τ₂) := by
  constructor
  · rintro ⟨f, hf⟩ τ₁ τ₂ heq
    rw [hf τ₁, hf τ₂, heq]
  · intro hinv
    classical
    refine ⟨fun r => if hr : ∃ τ, H.recordTime v τ₀ τ = r then obs (Classical.choose hr)
        else obs τ₀, fun τ => ?_⟩
    have hex : ∃ τ', H.recordTime v τ₀ τ' = H.recordTime v τ₀ τ := ⟨τ, rfl⟩
    dsimp only
    simp only [hex, ↓reduceDIte]
    exact hinv τ (Classical.choose hex) (Classical.choose_spec hex).symm

/-- **(E5d) Metatime is not held in the subject's record**:
if the whole is static on any nondegenerate interval `[a, b]` (`a < b`), then record-time
takes the same value at `a` and `b`, so no function of record-time (and hence no readout
from a record stream indexed by record-time) can recover metatime `τ`. -/
theorem hinge_metatime_unrecoverable_of_static {W Law TestVal Record : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) {v : ℝ → ℝ} {τ₀ a b : ℝ}
    (hab : a < b)
    (hstatic : ∀ τ ∈ Icc a b, v τ = 0)
    (hint₀a : IntervalIntegrable (fun τ => H.layer.registeredRate (v τ)) volume τ₀ a) :
    H.recordTime v τ₀ a = H.recordTime v τ₀ b ∧
    ¬ ∃ decode : ℝ → ℝ, ∀ τ, decode (H.recordTime v τ₀ τ) = τ := by
  have hint_ab : IntervalIntegrable (fun τ => H.layer.registeredRate (v τ)) volume a b := by
    have heq : EqOn (fun τ => H.layer.registeredRate (v τ)) (fun _ => (0 : ℝ)) (uIcc a b) := by
      intro τ hτ
      rw [uIcc_of_le hab.le] at hτ
      simp [hstatic τ hτ, H.layer.registeredRate_zero]
    exact intervalIntegrable_const.congr (fun τ hτ => (heq (uIoc_subset_uIcc hτ)).symm)
  have hzero_ab : H.layer.registeredTime v a b = 0 :=
    (static_interval_no_consciousness_no_record H.layer hab.le hstatic).2.2.1
  have hrt_eq : H.recordTime v τ₀ a = H.recordTime v τ₀ b := by
    unfold CodeBoundWhole.recordTime CodeLayer.registeredTime at hzero_ab ⊢
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint₀a hint_ab
    linarith
  refine ⟨hrt_eq, ?_⟩
  rintro ⟨decode, hdec⟩
  have ha := hdec a
  have hb := hdec b
  rw [hrt_eq] at ha
  linarith

/-- **(E5e) Rate-independence of record-time under metatime reparametrization**:
for any continuous monotone reparametrization `φ : ℝ → ℝ` of metatime (`φ' ≥ 0` on
`(min a b, max a b)`), as long as both the original and reparametrized change rates
remain below bandwidth saturation (`≤ B * θ`), the record-time elapsed over `[a, b]`
under the reparametrized metatime equals the record-time elapsed over `[φ a, φ b]` under
the original metatime. -/
theorem hinge_recordTime_reparametrization_invariant {W Law TestVal Record : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) {φ φ' v : ℝ → ℝ} {a b : ℝ}
    (hφ_cont : ContinuousOn φ (uIcc a b))
    (hφ : ∀ τ ∈ Ioo (min a b) (max a b), HasDerivAt φ (φ' τ) τ)
    (hφ'_nonneg : ∀ τ ∈ Ioo (min a b) (max a b), 0 ≤ φ' τ)
    (hunsat₁ : ∀ u ∈ uIcc (φ a) (φ b), v u ≤ H.layer.bandwidth * H.layer.threshold)
    (hunsat₂ : ∀ τ ∈ uIcc a b, v (φ τ) * φ' τ ≤ H.layer.bandwidth * H.layer.threshold) :
    H.layer.registeredTime (fun τ => v (φ τ) * φ' τ) a b =
      H.layer.registeredTime v (φ a) (φ b) := by
  unfold CodeLayer.registeredTime
  have hlhs : EqOn (fun τ => H.layer.registeredRate (v (φ τ) * φ' τ))
      (fun τ => ((fun u => v u / H.layer.threshold) ∘ φ) τ * φ' τ) (uIcc a b) := by
    intro τ hτ
    dsimp only [CodeLayer.registeredRate, Function.comp_apply]
    have hle : (v (φ τ) * φ' τ) / H.layer.threshold ≤ H.layer.bandwidth :=
      (div_le_iff₀ H.layer.threshold_pos).mpr (hunsat₂ τ hτ)
    rw [min_eq_left hle, mul_div_right_comm]
  have hrhs : EqOn (fun u => H.layer.registeredRate (v u))
      (fun u => v u / H.layer.threshold) (uIcc (φ a) (φ b)) := by
    intro u hu
    dsimp only [CodeLayer.registeredRate]
    have hle : v u / H.layer.threshold ≤ H.layer.bandwidth :=
      (div_le_iff₀ H.layer.threshold_pos).mpr (hunsat₁ u hu)
    exact min_eq_left hle
  rw [intervalIntegral.integral_congr hlhs, intervalIntegral.integral_congr hrhs]
  exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hφ_cont hφ hφ'_nonneg

/-- **(E5f) Record-time blindness above saturation**:
once two change-rate profiles `v₁, v₂` both saturate the code layer on `[a, b]`
(`B * θ ≤ v₁ τ` and `B * θ ≤ v₂ τ`), they produce the exact same record-time `B * (b - a)`
regardless of how much faster one evolves upstream. -/
theorem hinge_recordTime_blind_above_saturation {W Law TestVal Record : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) {v₁ v₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hsat₁ : ∀ τ ∈ Icc a b, H.layer.bandwidth * H.layer.threshold ≤ v₁ τ)
    (hsat₂ : ∀ τ ∈ Icc a b, H.layer.bandwidth * H.layer.threshold ≤ v₂ τ) :
    H.layer.registeredTime v₁ a b = H.layer.bandwidth * (b - a) ∧
    H.layer.registeredTime v₁ a b = H.layer.registeredTime v₂ a b := by
  have heq : ∀ {v : ℝ → ℝ}, (∀ τ ∈ Icc a b, H.layer.bandwidth * H.layer.threshold ≤ v τ) →
      H.layer.registeredTime v a b = H.layer.bandwidth * (b - a) := by
    intro v hsat
    unfold CodeLayer.registeredTime
    have hcongr : EqOn (fun τ => H.layer.registeredRate (v τ)) (fun _ => H.layer.bandwidth)
        (uIcc a b) := by
      intro τ hτ
      rw [uIcc_of_le hab] at hτ
      exact registeredRate_eq_bandwidth_of_saturated H.layer
        ((le_div_iff₀ H.layer.threshold_pos).mpr (hsat τ hτ))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
  have h1 := heq hsat₁
  have h2 := heq hsat₂
  exact ⟨h1, h1.trans h2.symm⟩

end HingeConnection

end Unification.Consciousness

/-! ## Axiom Audit -/

#print axioms Unification.Consciousness.HasMetricSpeed.nonneg
#print axioms Unification.Consciousness.HasMetricSpeed.unique
#print axioms Unification.Consciousness.hasMetricSpeed_zero_of_eventuallyEq
#print axioms Unification.Consciousness.hasMetricSpeed_zero_on_Ioo
#print axioms Unification.Consciousness.hasMetricSpeed_of_hasDerivAt
#print axioms Unification.Consciousness.CodeLayer.registeredRate_nonneg
#print axioms Unification.Consciousness.CodeLayer.registeredRate_le_bandwidth
#print axioms Unification.Consciousness.CodeLayer.registeredRate_le_div_threshold
#print axioms Unification.Consciousness.CodeLayer.registeredRate_zero
#print axioms Unification.Consciousness.CodeLayer.registeredRate_pos_iff
#print axioms Unification.Consciousness.CodeLayer.registeredRate_mono
#print axioms Unification.Consciousness.CodeLayer.continuous_registeredRate
#print axioms Unification.Consciousness.CodeLayer.registeredRate_intervalIntegrable
#print axioms Unification.Consciousness.CodeLayer.registeredTime_nonneg
#print axioms Unification.Consciousness.CodeLayer.registeredTime_le_bandwidth_mul
#print axioms Unification.Consciousness.CodeLayer.registeredTime_le_accumulatedChange_div
#print axioms Unification.Consciousness.PushResponse.response_nonneg
#print axioms Unification.Consciousness.DrivenWhole.change_nonneg
#print axioms Unification.Consciousness.push_accumulates_threshold
#print axioms Unification.Consciousness.push_writes_record_of_bandwidth_window
#print axioms Unification.Consciousness.push_writes_record_unsaturated
#print axioms Unification.Consciousness.drivenWhole_push_forms_output
#print axioms Unification.Consciousness.conscious_iff_codeDriven
#print axioms Unification.Consciousness.static_interval_no_consciousness_no_record
#print axioms Unification.Consciousness.static_trajectory_no_consciousness_no_record
#print axioms Unification.Consciousness.zero_push_no_consciousness_no_record
#print axioms Unification.Consciousness.exists_conscious_of_registeredTime_pos
#print axioms Unification.Consciousness.exists_conscious_of_recordsWritten_pos
#print axioms Unification.Consciousness.highway_hypnosis_rate
#print axioms Unification.Consciousness.highway_hypnosis_rate_nonneg
#print axioms Unification.Consciousness.highway_hypnosis_rate_pos
#print axioms Unification.Consciousness.highway_hypnosis_interval
#print axioms Unification.Consciousness.highway_hypnosis_along_filter
#print axioms Unification.Consciousness.highway_hypnosis_interval_registeredTime
#print axioms Unification.Consciousness.registeredRate_eq_bandwidth_of_saturated
#print axioms Unification.Consciousness.dilationRatio_eq_inv_threshold_of_unsaturated
#print axioms Unification.Consciousness.dilationRatio_lt_unsaturated_of_saturated
#print axioms Unification.Consciousness.dilationRatio_antitone_of_saturated
#print axioms Unification.Consciousness.time_dilation_rate_saturates
#print axioms Unification.Consciousness.time_dilation_ratio_tendsto_zero
#print axioms Unification.Consciousness.time_dilation_interval_ratio_tendsto_zero
#print axioms Unification.Consciousness.upstream_fraction_tendsto_one
#print axioms Unification.Consciousness.pushResponse_time_dilation
#print axioms Unification.Consciousness.hinge_conscious_iff_codeDriven
#print axioms Unification.Consciousness.hinge_codeChange_implies_conscious
#print axioms Unification.Consciousness.hinge_record_factors_through_recordTime
#print axioms Unification.Consciousness.hinge_metatime_unrecoverable_of_static
#print axioms Unification.Consciousness.hinge_recordTime_reparametrization_invariant
#print axioms Unification.Consciousness.hinge_recordTime_blind_above_saturation
