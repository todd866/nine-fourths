import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Jacobson
import Unification.Landauer
import Unification.Registration
import Unification.Metatime
import Unification.CodeShadow

/-!
# Black Hole Horizons, Metatime, Landauer Saturation, and Jacobson Consistency

This module formalizes the mathematical spine of the black-hole programme:

- **Part B1 (Schwarzschild horizon as a registration boundary):**
  Schwarzschild radius `r_s = 2 G M / c²`, horizon area `A = 4 π r_s²`, and static
  gravitational redshift factor `f(r) = √(1 - r_s / r)` for `r > r_s`. We prove that `f`
  is continuous, strictly increasing, tends to `0` as `r → r_s⁺`, and tends to `1` as
  `r → +∞`. Modelling a static observer's registrar at radius `r` as a
  `Metatime.RegisteredClock` subject to gravitational time dilation `dτ = f(r) dt`
  (Schwarzschild 1916), its effective rate per unit far-away coordinate time is bounded
  by `B f(r)`, so the work accumulated and completed writes over any finite far-away
  interval tend to `0` as `r → r_s⁺` (`registration_stops_at_horizon`).

- **Part B2 (Finite proper-time infall, divergent coordinate time, and silent change):**
  Using the exact cycloid solution `(r(η), τ(η))` of the Schwarzschild radial free-fall
  geodesic from rest at `r₀ > r_s` (Misner–Thorne–Wheeler 1973), we verify the exact
  radial geodesic differential equation (`infall_geodesic_equation`) and prove that the
  horizon is reached in strictly positive, finite proper time
  `0 < τ_H < (π / 2) √(r₀³ / (2 G M))` (`horizonProperTime_pos_and_finite`). Meanwhile,
  the tortoise integral `∫_r^{r₀} du / f(u)²` and the actual Schwarzschild coordinate
  time elapsed along the radial infall both diverge to `+∞` as `r → r_s⁺`
  (`tortoise_integral_tendsto_atTop`, `infall_coord_time_tendsto_atTop`). Combining this
  with `Unification.Metatime` gives `horizon_is_silent_change`.

- **Part B3 (Black hole thermodynamics, Landauer saturation, and capacity):**
  With `T_H(M) = ħ c³ / (8 π G M k_B)` (Hawking 1975) and
  `S(M) = 4 π G M² k_B / (ħ c) = A k_B c³ / (4 G ħ)` (Bekenstein 1973; Hawking 1975),
  we prove the First Law `d(M c²) / dS = T_H` both as a ratio of mass derivatives and as
  a direct `HasDerivAt` identity (`first_law_deriv_mass`, `first_law_hasDerivAt_entropy`),
  the Schwarzschild Smarr relation `M c² = 2 T_H S` (`smarr_schwarzschild`), exact
  Landauer saturation `dE / dN = k_B T_H ln 2` linked to `Unification.Landauer`
  (`evaporation_at_landauer_bound`), and the Bekenstein–Hawking record-cell capacity cap
  linked to `Unification.Registration` (`horizon_capacity_cap`).

- **Part B4 (Consistency with `Unification.Jacobson` and shadow remark):**
  Setting Jacobson's entropy density `η = c³ / (4 G ħ)` gives `S = η A k_B` in all units
  and matches `Jacobson.newtonG` and `Jacobson.clausius_iff_einstein_standard` in the
  `c = 1` normalisation of `Unification.Jacobson` (`jacobson_newtonG_consistent_c_eq_one`,
  `jacobson_field_consistent_with_bh`), as well as the general SI coupling `8 π G / c⁴`
  (`jacobson_coupling_general`). We also record a `CodeShadow` survival lemma
  (`radiation_shadow_preserves_interior`) supporting the paper's interpretative reading.

Every physical constant enters as a positive real field of `PhysicalConstants`, and every
physical law (Schwarzschild gravitational time dilation, Second Law / Landauer bound,
Jacobson Clausius relation) enters as a named structure field. Natural-units (`G = c = ħ =
k_B = 1`) corollaries are provided alongside the full-unit statements.
-/

namespace Unification.BlackHole

open Filter Set Topology MeasureTheory
open scoped Topology

/-! ### Section 0: Physical Constants and Natural Units -/

/-- Fundamental positive physical constants `(G, c, ħ, k_B)`. -/
structure PhysicalConstants where
  /-- Newton's gravitational constant `G > 0`. -/
  G : ℝ
  /-- Speed of light in vacuum `c > 0`. -/
  c : ℝ
  /-- Reduced Planck constant `ħ > 0`. -/
  ħ : ℝ
  /-- Boltzmann constant `k_B > 0`. -/
  kB : ℝ
  /-- Positivity of `G`. -/
  hG : 0 < G
  /-- Positivity of `c`. -/
  hc : 0 < c
  /-- Positivity of `ħ`. -/
  hħ : 0 < ħ
  /-- Positivity of `k_B`. -/
  hkB : 0 < kB

/-- Natural (Planck) units `G = c = ħ = k_B = 1`. -/
def naturalUnits : PhysicalConstants where
  G := 1
  c := 1
  ħ := 1
  kB := 1
  hG := zero_lt_one
  hc := zero_lt_one
  hħ := zero_lt_one
  hkB := zero_lt_one

/-! ### Section 1 (B1): Schwarzschild Geometry, Redshift Factor, and Static Registration -/

/-- Schwarzschild radius `r_s = 2 G M / c²` (Schwarzschild 1916). -/
noncomputable def schwarzschildRadius (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  2 * pc.G * M / pc.c ^ 2

theorem schwarzschildRadius_pos (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    0 < schwarzschildRadius pc M := by
  unfold schwarzschildRadius
  have hG := pc.hG
  have hc := pc.hc
  positivity

theorem schwarzschildRadius_natural (M : ℝ) :
    schwarzschildRadius naturalUnits M = 2 * M := by
  simp [schwarzschildRadius, naturalUnits]

/-- Event-horizon area `A = 4 π r_s²` of a Schwarzschild black hole. -/
noncomputable def horizonArea (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  4 * Real.pi * (schwarzschildRadius pc M) ^ 2

theorem horizonArea_eq (pc : PhysicalConstants) (M : ℝ) :
    horizonArea pc M = 16 * Real.pi * pc.G ^ 2 * M ^ 2 / pc.c ^ 4 := by
  unfold horizonArea schwarzschildRadius
  have hc : pc.c ≠ 0 := pc.hc.ne'
  field_simp [hc]
  ring

theorem horizonArea_pos (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    0 < horizonArea pc M := by
  unfold horizonArea
  have hrs := schwarzschildRadius_pos pc hM
  have hpi := Real.pi_pos
  positivity

theorem horizonArea_natural (M : ℝ) :
    horizonArea naturalUnits M = 16 * Real.pi * M ^ 2 := by
  rw [horizonArea_eq]
  simp [naturalUnits]

/-- Static gravitational redshift factor `f(r) = √(1 - r_s / r)` in the Schwarzschild metric
    (Schwarzschild 1916). -/
noncomputable def redshift (rs r : ℝ) : ℝ :=
  Real.sqrt (1 - rs / r)

theorem one_sub_div_pos {rs r : ℝ} (hrs : 0 < rs) (hr : rs < r) :
    0 < 1 - rs / r := by
  have hrpos : 0 < r := hrs.trans hr
  rw [sub_pos, div_lt_one hrpos]
  exact hr

theorem one_sub_div_nonneg {rs r : ℝ} (hrs : 0 < rs) (hr : rs ≤ r) :
    0 ≤ 1 - rs / r := by
  have hrpos : 0 < r := hrs.trans_le hr
  rw [sub_nonneg, div_le_one hrpos]
  exact hr

theorem redshift_pos {rs r : ℝ} (hrs : 0 < rs) (hr : rs < r) :
    0 < redshift rs r :=
  Real.sqrt_pos.mpr (one_sub_div_pos hrs hr)

theorem redshift_nonneg (rs r : ℝ) : 0 ≤ redshift rs r :=
  Real.sqrt_nonneg _

theorem redshift_lt_one {rs r : ℝ} (hrs : 0 < rs) (hr : rs < r) :
    redshift rs r < 1 := by
  have hrpos : 0 < r := hrs.trans hr
  have hlt : 1 - rs / r < 1 := by
    have hdiv : 0 < rs / r := div_pos hrs hrpos
    linarith
  unfold redshift
  calc
    Real.sqrt (1 - rs / r) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (one_sub_div_pos hrs hr).le hlt
    _ = 1 := Real.sqrt_one

theorem redshift_sq {rs r : ℝ} (hrs : 0 < rs) (hr : rs ≤ r) :
    (redshift rs r) ^ 2 = 1 - rs / r :=
  Real.sq_sqrt (one_sub_div_nonneg hrs hr)

theorem redshift_at_horizon {rs : ℝ} (hrs : 0 < rs) :
    redshift rs rs = 0 := by
  unfold redshift
  rw [div_self hrs.ne', sub_self, Real.sqrt_zero]

/-- (B1) The redshift factor `f(r) = √(1 - r_s / r)` is continuous on `[r_s, ∞)`. -/
theorem redshift_continuousOn {rs : ℝ} (hrs : 0 < rs) :
    ContinuousOn (redshift rs) (Ici rs) := by
  unfold redshift
  refine ContinuousOn.sqrt ?_
  refine continuousOn_const.sub ?_
  refine continuousOn_const.div continuousOn_id ?_
  intro r hr
  exact (hrs.trans_le hr).ne'

/-- (B1) The redshift factor `f(r) = √(1 - r_s / r)` is continuous on `(r_s, ∞)`. -/
theorem redshift_continuousOn_Ioi {rs : ℝ} (hrs : 0 < rs) :
    ContinuousOn (redshift rs) (Ioi rs) :=
  (redshift_continuousOn hrs).mono Ioi_subset_Ici_self

/-- (B1) The redshift factor `f(r) = √(1 - r_s / r)` is strictly increasing on `[r_s, ∞)`. -/
theorem redshift_strictMonoOn {rs : ℝ} (hrs : 0 < rs) :
    StrictMonoOn (redshift rs) (Ici rs) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := hrs.trans_le hr₁
  have hdiv : rs / r₂ < rs / r₁ := div_lt_div_of_pos_left hrs hr₁_pos hlt
  unfold redshift
  exact Real.sqrt_lt_sqrt (one_sub_div_nonneg hrs hr₁) (by linarith)

/-- (B1) The redshift factor `f(r) = √(1 - r_s / r)` is strictly increasing on `(r_s, ∞)`. -/
theorem redshift_strictMonoOn_Ioi {rs : ℝ} (hrs : 0 < rs) :
    StrictMonoOn (redshift rs) (Ioi rs) :=
  (redshift_strictMonoOn hrs).mono Ioi_subset_Ici_self

/-- (B1) As `r → r_s⁺`, the redshift factor `f(r) = √(1 - r_s / r)` tends to `0`. -/
theorem redshift_tendsto_horizon {rs : ℝ} (hrs : 0 < rs) :
    Tendsto (redshift rs) (𝓝[>] rs) (𝓝 0) := by
  have hcont : ContinuousWithinAt (redshift rs) (Ioi rs) rs :=
    ((redshift_continuousOn hrs) rs (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  simpa [redshift_at_horizon hrs] using hcont.tendsto

/-- (B1) As `r → +∞`, the redshift factor `f(r) = √(1 - r_s / r)` tends to `1`. -/
theorem redshift_tendsto_atTop (rs : ℝ) :
    Tendsto (redshift rs) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun r : ℝ => rs / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun r : ℝ => 1 - rs / r) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hsub
  have hsqrt : Tendsto (fun r : ℝ => Real.sqrt (1 - rs / r)) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp hsub
  rw [Real.sqrt_one] at hsqrt
  exact hsqrt

/-- A static observer's registrar stationed at Schwarzschild radius `r > r_s`, whose
    proper time `clock.ownTime` advances relative to far-away Schwarzschild coordinate
    time `t` by the gravitational redshift factor `f(r) = √(1 - r_s / r)`
    (Schwarzschild 1916; Einstein 1915). -/
structure StaticRegistrar (rs r : ℝ) where
  /-- Underlying finite-rate registrar (`Unification.Metatime.RegisteredClock`) parameterized
      by far-away Schwarzschild coordinate time `t`, with `ownTime t` equal to the static
      observer's proper time and `channel.rate` equal to its proper-rate bound `B > 0`. -/
  clock : Metatime.RegisteredClock
  /-- Gravitational time dilation for a static clock at radius `r > r_s` in the Schwarzschild
      metric: `Δτ = √(1 - r_s / r) Δt` (Schwarzschild 1916). -/
  static_proper_time : ∀ s t : ℝ, clock.ownTime t - clock.ownTime s = redshift rs r * (t - s)

namespace StaticRegistrar

/-- (B1) Re-expressing a static observer's registrar at radius `r > r_s` directly as a
    `Metatime.RegisteredClock` in far-away Schwarzschild coordinate time (`ownTime = id`)
    with redshifted channel rate `B * f(r)`. -/
noncomputable def asFarClock {rs r : ℝ} (hrs : 0 < rs) (hr : rs < r)
    (S : StaticRegistrar rs r) : Metatime.RegisteredClock where
  work := S.clock.work
  work_nonneg := S.clock.work_nonneg
  work_mono := S.clock.work_mono
  ownTime := id
  time_mono := monotone_id
  channel := ⟨S.clock.channel.rate * redshift rs r,
    mul_pos S.clock.channel.rate_pos (redshift_pos hrs hr)⟩
  rate_bound := by
    intro s t hst
    have h := S.clock.rate_bound s t hst
    rw [S.static_proper_time s t] at h
    simpa [mul_assoc] using h

/-- (B1) Over any far-away coordinate interval `[s, t]`, a static registrar at `r` with
    proper-rate bound `B = S.clock.channel.rate` accumulates at most `B * f(r) * (t - s)`
    units of registration work. -/
theorem far_rate_bound {rs r : ℝ} (S : StaticRegistrar rs r) {s t : ℝ} (hst : s ≤ t) :
    S.clock.work t - S.clock.work s ≤ (S.clock.channel.rate * redshift rs r) * (t - s) := by
  have h := S.clock.rate_bound s t hst
  rw [S.static_proper_time s t] at h
  linarith

/-- (B1) From an empty accumulator (`work s = 0`), the completed integer write count of a
    static registrar at radius `r` over `[s, t]` is bounded by `B * f(r) * (t - s)`. -/
theorem count_from_reset {rs r : ℝ} (S : StaticRegistrar rs r) {s t : ℝ}
    (hst : s ≤ t) (hreset : S.clock.work s = 0) :
    (S.clock.count t : ℝ) ≤ (S.clock.channel.rate * redshift rs r) * (t - s) := by
  have h := S.clock.count_from_reset hst hreset
  rw [S.static_proper_time s t] at h
  linarith

/-- If a registrar begins at an integer work level (`work s = count s`, no partial write
    carried over), its completed write count on `[s, t]` is bounded by `B * f(r) * (t - s)`. -/
theorem writes_card_le_of_int_start {rs r : ℝ} (S : StaticRegistrar rs r) {s t : ℝ}
    (hst : s ≤ t) (hint : S.clock.work s = (S.clock.count s : ℝ)) :
    (((S.clock.writes s t).card : ℕ) : ℝ) ≤ (S.clock.channel.rate * redshift rs r) * (t - s) := by
  have hrate := S.far_rate_bound hst
  have hmono : S.clock.count s ≤ S.clock.count t := S.clock.count_mono hst
  have hcard : (S.clock.writes s t).card = S.clock.count t - S.clock.count s := by
    simp [Metatime.RegisteredClock.writes, Nat.card_Ioc]
  rw [hcard, Nat.cast_sub hmono]
  have hle : (S.clock.count t : ℝ) ≤ S.clock.work t := Nat.floor_le (S.clock.work_nonneg t)
  linarith

end StaticRegistrar

/-- (B1, main theorem) **Registration stops at the horizon:**
    For any family of static registrars `S r` at radii `r > r_s` with uniform proper-rate
    bound `B > 0` (`(S r).clock.channel.rate ≤ B`) and any finite far-away Schwarzschild
    interval `[s, t]` (`s ≤ t`):
    1. The accumulated registration work `(S r).clock.work t - (S r).clock.work s` tends
       to `0` as `r → r_s⁺`.
    2. Whenever each registrar starts from an integer work level (in particular from reset
       `work s = 0`), the completed write count `((S r).clock.writes s t).card` is eventually
       `0` near the horizon and tends to `0` as `r → r_s⁺`. -/
theorem registration_stops_at_horizon {rs B s t : ℝ} (hrs : 0 < rs) (_hB : 0 < B) (hst : s ≤ t)
    (S : ∀ r : ℝ, StaticRegistrar rs r)
    (hRate : ∀ r : ℝ, rs < r → (S r).clock.channel.rate ≤ B) :
    Tendsto (fun r : ℝ => (S r).clock.work t - (S r).clock.work s) (𝓝[>] rs) (𝓝 0) ∧
    ((∀ r : ℝ, rs < r → (S r).clock.work s = ((S r).clock.count s : ℝ)) →
      (∀ᶠ r in 𝓝[>] rs, ((S r).clock.writes s t).card = 0) ∧
      Tendsto (fun r : ℝ => (((S r).clock.writes s t).card : ℝ)) (𝓝[>] rs) (𝓝 0)) := by
  have hbound_tendsto : Tendsto (fun r : ℝ => (B * redshift rs r) * (t - s)) (𝓝[>] rs) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (B * redshift rs r) * (t - s))
        (𝓝[>] rs) (𝓝 ((B * 0) * (t - s))) :=
      (tendsto_const_nhds.mul (redshift_tendsto_horizon hrs)).mul tendsto_const_nhds
    simpa using h1
  have hupper : ∀ r : ℝ, rs < r →
      (S r).clock.work t - (S r).clock.work s ≤ (B * redshift rs r) * (t - s) := by
    intro r hr
    have h1 := (S r).far_rate_bound hst
    have h2 : (S r).clock.channel.rate * redshift rs r ≤ B * redshift rs r :=
      mul_le_mul_of_nonneg_right (hRate r hr) (redshift_nonneg rs r)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hst))
  have hwork_tendsto :
      Tendsto (fun r : ℝ => (S r).clock.work t - (S r).clock.work s) (𝓝[>] rs) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto ?_ ?_
    · exact Eventually.of_forall fun r => sub_nonneg.mpr ((S r).clock.work_mono hst)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hupper r hr
  refine ⟨hwork_tendsto, fun hint => ?_⟩
  have hev_lt_one : ∀ᶠ r in 𝓝[>] rs, (B * redshift rs r) * (t - s) < 1 :=
    hbound_tendsto.eventually (gt_mem_nhds zero_lt_one)
  have hev_zero : ∀ᶠ r in 𝓝[>] rs, ((S r).clock.writes s t).card = 0 := by
    filter_upwards [self_mem_nhdsWithin, hev_lt_one] with r hr hlt
    have hcard_le : (((S r).clock.writes s t).card : ℝ) ≤ (B * redshift rs r) * (t - s) := by
      have h1 := (S r).writes_card_le_of_int_start hst (hint r hr)
      have h2 : (S r).clock.channel.rate * redshift rs r ≤ B * redshift rs r :=
        mul_le_mul_of_nonneg_right (hRate r hr) (redshift_nonneg rs r)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hst))
    have hcard_lt : (((S r).clock.writes s t).card : ℝ) < 1 := hcard_le.trans_lt hlt
    have hnat_lt : ((S r).clock.writes s t).card < 1 := by exact_mod_cast hcard_lt
    omega
  refine ⟨hev_zero, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_zero] with r hr
  simp [hr]

/-! ### Section 2 (B2): Radial Free Fall, Divergent Coordinate Time, and Silent Change -/

/-- Cycloid radius `r(η) = (r₀ / 2) (1 + cos η)` for radial free fall from rest at `r₀`
    in the Schwarzschild metric (Misner–Thorne–Wheeler 1973, §25.5). -/
noncomputable def infallRadius (r₀ η : ℝ) : ℝ :=
  (r₀ / 2) * (1 + Real.cos η)

/-- Cycloid proper time `τ(η) = √(r₀³ / (8 G M)) (η + sin η)` for radial free fall from
    rest at `r₀` in the Schwarzschild metric (Misner–Thorne–Wheeler 1973, §25.5). -/
noncomputable def infallProperTime (pc : PhysicalConstants) (M r₀ η : ℝ) : ℝ :=
  Real.sqrt (r₀ ^ 3 / (8 * pc.G * M)) * (η + Real.sin η)

/-- Exact cycloid angle `η_s = arccos(2 r_s / r₀ - 1)` at which the infaller crosses the
    event horizon `r = r_s` when released from rest at `r₀ > r_s`. -/
noncomputable def horizonCycloidAngle (rs r₀ : ℝ) : ℝ :=
  Real.arccos (2 * rs / r₀ - 1)

/-- Exact proper time elapsed during radial free fall from rest at `r₀ > r_s` to the
    event horizon `r = r_s`. -/
noncomputable def horizonProperTime (pc : PhysicalConstants) (M r₀ : ℝ) : ℝ :=
  infallProperTime pc M r₀ (horizonCycloidAngle (schwarzschildRadius pc M) r₀)

/-- Exact proper time `(π / 2) √(r₀³ / (2 G M))` elapsed during radial free fall from rest
    at `r₀` all the way to `r = 0` (`η = π`). -/
noncomputable def singularityProperTime (pc : PhysicalConstants) (M r₀ : ℝ) : ℝ :=
  (Real.pi / 2) * Real.sqrt (r₀ ^ 3 / (2 * pc.G * M))

theorem infallRadius_zero (r₀ : ℝ) : infallRadius r₀ 0 = r₀ := by
  unfold infallRadius
  rw [Real.cos_zero]
  ring

theorem infallRadius_pi (r₀ : ℝ) : infallRadius r₀ Real.pi = 0 := by
  unfold infallRadius
  rw [Real.cos_pi]
  ring

theorem infallProperTime_zero (pc : PhysicalConstants) (M r₀ : ℝ) :
    infallProperTime pc M r₀ 0 = 0 := by
  unfold infallProperTime
  rw [Real.sin_zero]
  ring

theorem infallProperTime_pi (pc : PhysicalConstants) {M r₀ : ℝ} (hM : 0 < M) (hr₀ : 0 < r₀) :
    infallProperTime pc M r₀ Real.pi = singularityProperTime pc M r₀ := by
  unfold infallProperTime singularityProperTime
  rw [Real.sin_pi, add_zero]
  have hG := pc.hG
  have hrew : r₀ ^ 3 / (8 * pc.G * M) = (1 / 4) * (r₀ ^ 3 / (2 * pc.G * M)) := by
    field_simp [hG.ne', hM.ne']
    ring
  rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hhalf : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hhalf]
  ring

theorem singularityProperTime_natural (M r₀ : ℝ) :
    singularityProperTime naturalUnits M r₀ = (Real.pi / 2) * Real.sqrt (r₀ ^ 3 / (2 * M)) := by
  simp [singularityProperTime, naturalUnits]

theorem horizonCycloidAngle_mem_Ioo {rs r₀ : ℝ} (hrs : 0 < rs) (hr₀ : rs < r₀) :
    horizonCycloidAngle rs r₀ ∈ Ioo 0 Real.pi := by
  have hr₀_pos : 0 < r₀ := hrs.trans hr₀
  have harg_gt : -1 < 2 * rs / r₀ - 1 := by
    have hdiv : 0 < 2 * rs / r₀ := div_pos (by linarith) hr₀_pos
    linarith
  have harg_lt : 2 * rs / r₀ - 1 < 1 := by
    have hdiv : rs / r₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀
    have h2 : 2 * rs / r₀ = 2 * (rs / r₀) := by ring
    linarith
  unfold horizonCycloidAngle
  exact ⟨Real.arccos_pos.mpr harg_lt, Real.arccos_lt_pi.mpr harg_gt⟩

theorem infallRadius_horizon {rs r₀ : ℝ} (hrs : 0 < rs) (hr₀ : rs < r₀) :
    infallRadius r₀ (horizonCycloidAngle rs r₀) = rs := by
  have hr₀_pos : 0 < r₀ := hrs.trans hr₀
  have harg_ge : -1 ≤ 2 * rs / r₀ - 1 := by
    have hdiv : 0 < 2 * rs / r₀ := div_pos (by linarith) hr₀_pos
    linarith
  have harg_le : 2 * rs / r₀ - 1 ≤ 1 := by
    have hdiv : rs / r₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀
    have h2 : 2 * rs / r₀ = 2 * (rs / r₀) := by ring
    linarith
  unfold infallRadius horizonCycloidAngle
  rw [Real.cos_arccos harg_ge harg_le]
  field_simp [hr₀_pos.ne']
  ring

theorem infallRadius_strictAntiOn {r₀ : ℝ} (hr₀ : 0 < r₀) :
    StrictAntiOn (infallRadius r₀) (Icc 0 Real.pi) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have hcos : Real.cos η₂ < Real.cos η₁ :=
    Real.strictAntiOn_cos hη₁ hη₂ hlt
  unfold infallRadius
  nlinarith

theorem infallProperTime_strictMonoOn (pc : PhysicalConstants) {M r₀ : ℝ}
    (hM : 0 < M) (hr₀ : 0 < r₀) :
    StrictMonoOn (infallProperTime pc M r₀) (Icc 0 Real.pi) := by
  have hG := pc.hG
  have hcoeff : 0 < Real.sqrt (r₀ ^ 3 / (8 * pc.G * M)) := Real.sqrt_pos.mpr (by positivity)
  have hg_mono : StrictMonoOn (fun η : ℝ => η + Real.sin η) (Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) ?_ ?_
    · exact (continuous_id.add Real.continuous_sin).continuousOn
    · intro η hη
      rw [interior_Icc] at hη
      have hd : HasDerivAt (fun x : ℝ => x + Real.sin x) (1 + Real.cos η) η :=
        (hasDerivAt_id η).add (Real.hasDerivAt_sin η)
      rw [hd.deriv]
      have hcos : Real.cos Real.pi < Real.cos η :=
        Real.strictAntiOn_cos ⟨hη.1.le, hη.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hη.2
      rw [Real.cos_pi] at hcos
      linarith
  intro η₁ hη₁ η₂ hη₂ hlt
  unfold infallProperTime
  exact mul_lt_mul_of_pos_left (hg_mono hη₁ hη₂ hlt) hcoeff

/-- (B2) Verification that the cycloid `(r(η), τ(η))` satisfies the exact Schwarzschild
    radial free-fall geodesic equation `(dr/dη)² = 2 G M (1/r - 1/r₀) (dτ/dη)²` on `[0, π)`. -/
theorem infall_geodesic_equation (pc : PhysicalConstants) {M r₀ η : ℝ}
    (hM : 0 < M) (hr₀ : 0 < r₀) (hη : η ∈ Ico 0 Real.pi) :
    HasDerivAt (infallRadius r₀) (-(r₀ / 2) * Real.sin η) η ∧
    HasDerivAt (infallProperTime pc M r₀)
      (Real.sqrt (r₀ ^ 3 / (8 * pc.G * M)) * (1 + Real.cos η)) η ∧
    (-(r₀ / 2) * Real.sin η) ^ 2 =
      (2 * pc.G * M * (1 / infallRadius r₀ η - 1 / r₀)) *
        (Real.sqrt (r₀ ^ 3 / (8 * pc.G * M)) * (1 + Real.cos η)) ^ 2 := by
  have hG := pc.hG
  have hdr : HasDerivAt (infallRadius r₀) (-(r₀ / 2) * Real.sin η) η := by
    have h1 : HasDerivAt (fun x => (r₀ / 2) * (1 + Real.cos x))
        ((r₀ / 2) * (0 + -Real.sin η)) η :=
      ((hasDerivAt_const η (1 : ℝ)).add (Real.hasDerivAt_cos η)).const_mul (r₀ / 2)
    have h2 : (r₀ / 2) * (0 + -Real.sin η) = -(r₀ / 2) * Real.sin η := by ring
    rw [h2] at h1
    exact h1
  have hdτ : HasDerivAt (infallProperTime pc M r₀)
      (Real.sqrt (r₀ ^ 3 / (8 * pc.G * M)) * (1 + Real.cos η)) η := by
    have h1 : HasDerivAt (fun x => Real.sqrt (r₀ ^ 3 / (8 * pc.G * M)) * (x + Real.sin x))
        (Real.sqrt (r₀ ^ 3 / (8 * pc.G * M)) * (1 + Real.cos η)) η :=
      ((hasDerivAt_id η).add (Real.hasDerivAt_sin η)).const_mul _
    exact h1
  refine ⟨hdr, hdτ, ?_⟩
  have hcos_gt : -1 < Real.cos η := by
    have h := Real.strictAntiOn_cos ⟨hη.1, hη.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hη.2
    simpa [Real.cos_pi] using h
  have h1c : 0 < 1 + Real.cos η := by linarith
  have hrad_ne : infallRadius r₀ η ≠ 0 := by
    unfold infallRadius
    positivity
  have hsq : (Real.sqrt (r₀ ^ 3 / (8 * pc.G * M))) ^ 2 = r₀ ^ 3 / (8 * pc.G * M) :=
    Real.sq_sqrt (by positivity)
  have hsin : Real.sin η ^ 2 = 1 - Real.cos η ^ 2 := Real.sin_sq η
  rw [mul_pow, mul_pow, hsq]
  unfold infallRadius at hrad_ne ⊢
  calc
    (-(r₀ / 2)) ^ 2 * Real.sin η ^ 2
        = (r₀ ^ 2 / 4) * Real.sin η ^ 2 := by ring
    _ = (r₀ ^ 2 / 4) * (1 - Real.cos η ^ 2) := by rw [hsin]
    _ = (2 * pc.G * M * (1 / ((r₀ / 2) * (1 + Real.cos η)) - 1 / r₀)) *
          (r₀ ^ 3 / (8 * pc.G * M) * (1 + Real.cos η) ^ 2) := by
          field_simp [hG.ne', hM.ne', hr₀.ne', h1c.ne']
          ring

/-- (B2) Proper time to fall radially from rest at `r₀ > r_s` to the event horizon `r_s`
    is strictly positive and finite, strictly bounded above by the exact singularity-crossing
    proper time `(π / 2) √(r₀³ / (2 G M))`. -/
theorem horizonProperTime_pos_and_finite (pc : PhysicalConstants) {M r₀ : ℝ}
    (hM : 0 < M) (hr₀ : schwarzschildRadius pc M < r₀) :
    0 < horizonProperTime pc M r₀ ∧
    horizonProperTime pc M r₀ < singularityProperTime pc M r₀ := by
  have hrs : 0 < schwarzschildRadius pc M := schwarzschildRadius_pos pc hM
  have hr₀_pos : 0 < r₀ := hrs.trans hr₀
  have hη := horizonCycloidAngle_mem_Ioo hrs hr₀
  have hmono := infallProperTime_strictMonoOn pc hM hr₀_pos
  have hpos : infallProperTime pc M r₀ 0 < horizonProperTime pc M r₀ :=
    hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hη.1.le, hη.2.le⟩ hη.1
  have hlt : horizonProperTime pc M r₀ < infallProperTime pc M r₀ Real.pi :=
    hmono ⟨hη.1.le, hη.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hη.2
  rw [infallProperTime_zero] at hpos
  rw [infallProperTime_pi pc hM hr₀_pos] at hlt
  exact ⟨hpos, hlt⟩

/-- Tortoise antiderivative `r*(r) = r + r_s ln(r - r_s)` for `r > r_s`, satisfying
    `dr*/dr = 1 / (1 - r_s / r) = 1 / f(r)²`. -/
noncomputable def tortoise (rs r : ℝ) : ℝ :=
  r + rs * Real.log (r - rs)

theorem hasDerivAt_tortoise {rs r : ℝ} (hrs : 0 < rs) (hr : rs < r) :
    HasDerivAt (tortoise rs) (1 / (redshift rs r) ^ 2) r := by
  have hsub : 0 < r - rs := sub_pos.mpr hr
  have hrpos : 0 < r := hrs.trans hr
  have h1 : HasDerivAt (fun u : ℝ => u - rs) 1 r := by
    have h := (hasDerivAt_id r).sub (hasDerivAt_const r rs)
    rw [sub_zero] at h
    exact h
  have h2 : HasDerivAt (fun u : ℝ => Real.log (u - rs)) (1 / (r - rs)) r := by
    simpa [div_eq_mul_inv] using h1.log hsub.ne'
  have h3 : HasDerivAt (tortoise rs) (1 + rs * (1 / (r - rs))) r :=
    (hasDerivAt_id r).add (h2.const_mul rs)
  have hval : 1 + rs * (1 / (r - rs)) = 1 / (redshift rs r) ^ 2 := by
    rw [redshift_sq hrs hr.le]
    have h1r : 1 - rs / r ≠ 0 := (one_sub_div_pos hrs hr).ne'
    field_simp [hsub.ne', hrpos.ne', h1r]
    ring
  rw [hval] at h3
  exact h3

/-- (B2) Exact evaluation of the tortoise integral `∫_r^{r₀} du / f(u)²` for `r_s < r ≤ r₀`. -/
theorem tortoise_integral_eq {rs r r₀ : ℝ} (hrs : 0 < rs) (hr : rs < r) (hrr₀ : r ≤ r₀) :
    ∫ u in r..r₀, 1 / (redshift rs u) ^ 2 =
      (r₀ - r) + rs * Real.log ((r₀ - rs) / (r - rs)) := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / (redshift rs u) ^ 2) (Icc r r₀) := by
    refine continuousOn_const.div ?_ ?_
    · exact ((redshift_continuousOn_Ioi hrs).mono ((Icc_subset_Ioi_iff hrr₀).2 hr)).pow 2
    · intro u hu
      exact pow_ne_zero 2 (redshift_pos hrs (hr.trans_le hu.1)).ne'
  have hint : IntervalIntegrable (fun u : ℝ => 1 / (redshift rs u) ^ 2) volume r r₀ :=
    hcont.intervalIntegrable_of_Icc hrr₀
  have hderiv : ∀ u ∈ uIcc r r₀, HasDerivAt (tortoise rs) (1 / (redshift rs u) ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hrr₀] at hu
    exact hasDerivAt_tortoise hrs (hr.trans_le hu.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold tortoise
  have hsub_r : 0 < r - rs := sub_pos.mpr hr
  have hsub_r₀ : 0 < r₀ - rs := sub_pos.mpr (hr.trans_le hrr₀)
  rw [Real.log_div hsub_r₀.ne' hsub_r.ne']
  ring

/-- (B2) Divergence of the tortoise integral `∫_r^{r₀} du / f(u)² → +∞` as `r → r_s⁺`. -/
theorem tortoise_integral_tendsto_atTop {rs r₀ : ℝ} (hrs : 0 < rs) (hr₀ : rs < r₀) :
    Tendsto (fun r : ℝ => ∫ u in r..r₀, 1 / (redshift rs u) ^ 2) (𝓝[>] rs) atTop := by
  have hsub_r₀ : 0 < r₀ - rs := sub_pos.mpr hr₀
  have hdiff_tendsto : Tendsto (fun r : ℝ => r - rs) (𝓝[>] rs) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun r : ℝ => r - rs) (𝓝[>] rs) (𝓝 (rs - rs)) :=
        tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.sub continuous_const).tendsto rs)
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr (mem_Ioi.mp hr)
  have hquot_tendsto : Tendsto (fun r : ℝ => (r₀ - rs) / (r - rs)) (𝓝[>] rs) atTop := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop hsub_r₀ (tendsto_inv_nhdsGT_zero.comp hdiff_tendsto)
  have hlog_tendsto :
      Tendsto (fun r : ℝ => rs * Real.log ((r₀ - rs) / (r - rs))) (𝓝[>] rs) atTop :=
    Tendsto.const_mul_atTop hrs (Real.tendsto_log_atTop.comp hquot_tendsto)
  have hlin_tendsto : Tendsto (fun r : ℝ => r₀ - r) (𝓝[>] rs) (𝓝 (r₀ - rs)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.sub continuous_id).tendsto rs)
  have hsum_tendsto :
      Tendsto (fun r : ℝ => (r₀ - r) + rs * Real.log ((r₀ - rs) / (r - rs))) (𝓝[>] rs) atTop :=
    Filter.Tendsto.add_atTop hlin_tendsto hlog_tendsto
  refine hsum_tendsto.congr' ?_
  have hev : ∀ᶠ r in 𝓝[>] rs, r < r₀ :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (gt_mem_nhds hr₀)
  filter_upwards [self_mem_nhdsWithin, hev] with r hr hlt
  exact (tortoise_integral_eq hrs hr hlt.le).symm

/-- Schwarzschild coordinate-time integrand `dt / d(-r)` along radial free fall from rest
    at `r₀ > r_s`: `dt/d(-r) = (1 / c) √(1 - r_s / r₀) / [(1 - r_s / r) √(r_s / r - r_s / r₀)]`
    (Misner–Thorne–Wheeler 1973, §25.5). -/
noncomputable def infallCoordTimeIntegrand (pc : PhysicalConstants) (M r₀ u : ℝ) : ℝ :=
  let rs := schwarzschildRadius pc M
  (1 / pc.c) * Real.sqrt (1 - rs / r₀) /
    ((1 - rs / u) * Real.sqrt (rs / u - rs / r₀))

/-- Pointwise comparison: for every `u ∈ (r_s, r₀)`, the radial free-fall coordinate-time
    integrand strictly exceeds `(1 / c) / f(u)²` (the null tortoise integrand). -/
theorem infallCoordTimeIntegrand_ge_tortoise (pc : PhysicalConstants) {M r₀ u : ℝ}
    (hM : 0 < M) (hu_gt : schwarzschildRadius pc M < u) (hu_lt : u < r₀) :
    (1 / pc.c) * (1 / (redshift (schwarzschildRadius pc M) u) ^ 2) ≤
      infallCoordTimeIntegrand pc M r₀ u := by
  set rs := schwarzschildRadius pc M
  have hrs : 0 < rs := schwarzschildRadius_pos pc hM
  have hu_pos : 0 < u := hrs.trans hu_gt
  have hr₀_pos : 0 < r₀ := hu_pos.trans hu_lt
  have hf_sq : (redshift rs u) ^ 2 = 1 - rs / u := redshift_sq hrs hu_gt.le
  have h1u : 0 < 1 - rs / u := one_sub_div_pos hrs hu_gt
  have hdiff_pos : 0 < rs / u - rs / r₀ := by
    have hdiv : rs / r₀ < rs / u := div_lt_div_of_pos_left hrs hu_pos hu_lt
    linarith
  have hdiff_lt : rs / u - rs / r₀ < 1 - rs / r₀ := by
    have hdiv : rs / u < 1 := (div_lt_one hu_pos).mpr hu_gt
    linarith
  have hsqrt_le : Real.sqrt (rs / u - rs / r₀) ≤ Real.sqrt (1 - rs / r₀) :=
    Real.sqrt_le_sqrt hdiff_lt.le
  have hsqrt_pos : 0 < Real.sqrt (rs / u - rs / r₀) := Real.sqrt_pos.mpr hdiff_pos
  have hratio : 1 ≤ Real.sqrt (1 - rs / r₀) / Real.sqrt (rs / u - rs / r₀) :=
    (one_le_div hsqrt_pos).mpr hsqrt_le
  have hbase_pos : 0 < (1 / pc.c) * (1 / (1 - rs / u)) :=
    mul_pos (one_div_pos.mpr pc.hc) (one_div_pos.mpr h1u)
  unfold infallCoordTimeIntegrand
  rw [hf_sq]
  have hrhs :
      (1 / pc.c) * Real.sqrt (1 - rs / r₀) / ((1 - rs / u) * Real.sqrt (rs / u - rs / r₀)) =
        ((1 / pc.c) * (1 / (1 - rs / u))) *
          (Real.sqrt (1 - rs / r₀) / Real.sqrt (rs / u - rs / r₀)) := by
    field_simp [pc.hc.ne', h1u.ne', hsqrt_pos.ne']
  rw [hrhs]
  simpa using mul_le_mul_of_nonneg_left hratio hbase_pos.le

/-- (B2) Divergence of the far-away Schwarzschild coordinate time elapsed along radial free
    fall from rest at `r₀ > r_s`, integrated from any intermediate radius `r₁ ∈ (r_s, r₀)`
    down to `r → r_s⁺`. -/
theorem infall_coord_time_tendsto_atTop (pc : PhysicalConstants) {M r₁ r₀ : ℝ}
    (hM : 0 < M) (hr₁ : schwarzschildRadius pc M < r₁) (hr₁₀ : r₁ < r₀) :
    Tendsto (fun r : ℝ => ∫ u in r..r₁, infallCoordTimeIntegrand pc M r₀ u)
      (𝓝[>] (schwarzschildRadius pc M)) atTop := by
  set rs := schwarzschildRadius pc M
  have hrs : 0 < rs := schwarzschildRadius_pos pc hM
  have hbase :
      Tendsto (fun r : ℝ => (1 / pc.c) * ∫ u in r..r₁, 1 / (redshift rs u) ^ 2)
        (𝓝[>] rs) atTop :=
    Tendsto.const_mul_atTop (one_div_pos.mpr pc.hc) (tortoise_integral_tendsto_atTop hrs hr₁)
  refine tendsto_atTop_mono' (𝓝[>] rs) ?_ hbase
  have hev : ∀ᶠ r in 𝓝[>] rs, r < r₁ :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (gt_mem_nhds hr₁)
  filter_upwards [self_mem_nhdsWithin, hev] with r hr hlt
  have hcont_left : ContinuousOn (fun u : ℝ => (1 / pc.c) * (1 / (redshift rs u) ^ 2)) (Icc r r₁) := by
    refine continuousOn_const.mul (continuousOn_const.div ?_ ?_)
    · exact ((redshift_continuousOn_Ioi hrs).mono ((Icc_subset_Ioi_iff hlt.le).2 hr)).pow 2
    · intro u hu
      exact pow_ne_zero 2 (redshift_pos hrs (hr.trans_le hu.1)).ne'
  have hcont_right : ContinuousOn (infallCoordTimeIntegrand pc M r₀) (Icc r r₁) := by
    unfold infallCoordTimeIntegrand
    refine continuousOn_const.div ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · refine continuousOn_const.sub (continuousOn_const.div continuousOn_id ?_)
        intro u hu
        exact (hrs.trans (hr.trans_le hu.1)).ne'
      · refine ContinuousOn.sqrt ?_
        refine (continuousOn_const.div continuousOn_id ?_).sub continuousOn_const
        intro u hu
        exact (hrs.trans (hr.trans_le hu.1)).ne'
    · intro u hu
      have hu_gt : rs < u := hr.trans_le hu.1
      have hu_lt : u < r₀ := hu.2.trans_lt hr₁₀
      have h1u : 0 < 1 - rs / u := one_sub_div_pos hrs hu_gt
      have hdiff : 0 < rs / u - rs / r₀ := by
        have hdiv : rs / r₀ < rs / u := div_lt_div_of_pos_left hrs (hrs.trans hu_gt) hu_lt
        linarith
      exact mul_ne_zero h1u.ne' (Real.sqrt_pos.mpr hdiff).ne'
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hlt.le
    (hcont_left.intervalIntegrable_of_Icc hlt.le)
    (hcont_right.intervalIntegrable_of_Icc hlt.le)
    fun u hu => infallCoordTimeIntegrand_ge_tortoise pc hM (hr.trans_le hu.1) (hu.2.trans_lt hr₁₀)

/-- (B2, main synthesis with `Unification.Metatime`) **The horizon is silent change:**
    For a Schwarzschild black hole of mass `M > 0` and an infalling system released from
    rest at `r₀ > r_s`, with continuous state trajectory `x : ℝ → X` along the finite
    proper-time horizon-crossing arc `[0, τ_H]` (`x 0 ≠ x τ_H`) and carrying triangle
    content `hW : CodeShadow.HasTriangleContent W` (H1), monitored by any finite-rate
    `RegisteredClock` `C` and any family of static near-horizon registrars `S r` with
    uniform proper-rate bound `B > 0` over a far-away window `[t₀, t₁]` (`t₀ ≤ t₁`):
    1. Proper time to cross the horizon is strictly positive and finite
       (`0 < τ_H < singularityProperTime pc M r₀`), while the far-away Schwarzschild
       coordinate time along radial infall diverges to `+∞` as `r → r_s⁺`.
    2. `Unification.Metatime.metatime_necessary` holds on `[0, τ_H]`, yielding silent
       change between writes, an ordered complete parameter, and the impossibility of any
       complete parameter factoring through `C.count`.
    3. For every `r > r_s`, the static near-horizon registrar's work satisfies
       `(S r).clock.work t₁ ≤ (S r).clock.work t₀ + B * f(r) * (t₁ - t₀)` where the
       increment `δ(r) = B * f(r) * (t₁ - t₀)` tends to `0` as `r → r_s⁺`; and whenever
       `(S r).clock.work t₀ = ((S r).clock.count t₀ : ℝ)`, the far count satisfies
       `((S r).clock.count t₁ : ℝ) ≤ ((S r).clock.count t₀ : ℝ) + δ(r)` with `δ(r) → 0`. -/
theorem horizon_is_silent_change {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
    (pc : PhysicalConstants) {M r₀ r₁ B t₀ t₁ : ℝ}
    (hM : 0 < M) (hr₁ : schwarzschildRadius pc M < r₁) (hr₁₀ : r₁ < r₀)
    (_hB : 0 < B) (ht : t₀ ≤ t₁)
    {W : CodeShadow.SliceTriple ι ℝ} (hW : CodeShadow.HasTriangleContent W)
    (x : ℝ → X) (C : Metatime.RegisteredClock)
    (hx : ContinuousOn x (Icc 0 (horizonProperTime pc M r₀)))
    (hne : x 0 ≠ x (horizonProperTime pc M r₀))
    (S : ∀ r : ℝ, StaticRegistrar (schwarzschildRadius pc M) r)
    (hRate : ∀ r : ℝ, schwarzschildRadius pc M < r → (S r).clock.channel.rate ≤ B) :
    (0 < horizonProperTime pc M r₀ ∧
      horizonProperTime pc M r₀ < singularityProperTime pc M r₀) ∧
    Tendsto (fun r : ℝ => ∫ u in r..r₁, infallCoordTimeIntegrand pc M r₀ u)
      (𝓝[>] (schwarzschildRadius pc M)) atTop ∧
    Metatime.MetatimeDescription W x C ∧
    (∃ δ : ℝ → ℝ,
      Tendsto δ (𝓝[>] (schwarzschildRadius pc M)) (𝓝 0) ∧
      (∀ r : ℝ, schwarzschildRadius pc M < r →
        (S r).clock.work t₁ ≤ (S r).clock.work t₀ + δ r) ∧
      (∀ r : ℝ, schwarzschildRadius pc M < r →
        (S r).clock.work t₀ = ((S r).clock.count t₀ : ℝ) →
        ((S r).clock.count t₁ : ℝ) ≤ ((S r).clock.count t₀ : ℝ) + δ r)) := by
  let rs := schwarzschildRadius pc M
  have hrs : 0 < rs := schwarzschildRadius_pos pc hM
  have hr₀ : rs < r₀ := hr₁.trans hr₁₀
  have hτ := horizonProperTime_pos_and_finite pc hM hr₀
  refine ⟨hτ, infall_coord_time_tendsto_atTop pc hM hr₁ hr₁₀,
    Metatime.metatime_necessary hW x C hτ.1 hx hne, ?_⟩
  refine ⟨fun r => (B * redshift rs r) * (t₁ - t₀), ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun r : ℝ => (B * redshift rs r) * (t₁ - t₀))
        (𝓝[>] rs) (𝓝 ((B * 0) * (t₁ - t₀))) :=
      (tendsto_const_nhds.mul (redshift_tendsto_horizon hrs)).mul tendsto_const_nhds
    simpa using h1
  · intro r hr
    have h1 := (S r).far_rate_bound ht
    have h2 : (S r).clock.channel.rate * redshift rs r ≤ B * redshift rs r :=
      mul_le_mul_of_nonneg_right (hRate r hr) (redshift_nonneg rs r)
    have h3 : (S r).clock.work t₁ - (S r).clock.work t₀ ≤ (B * redshift rs r) * (t₁ - t₀) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht))
    linarith
  · intro r hr hint
    have h1 := (S r).far_rate_bound ht
    have h2 : (S r).clock.channel.rate * redshift rs r ≤ B * redshift rs r :=
      mul_le_mul_of_nonneg_right (hRate r hr) (redshift_nonneg rs r)
    have h3 : (S r).clock.work t₁ - (S r).clock.work t₀ ≤ (B * redshift rs r) * (t₁ - t₀) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht))
    have hle : ((S r).clock.count t₁ : ℝ) ≤ (S r).clock.work t₁ :=
      Nat.floor_le ((S r).clock.work_nonneg t₁)
    linarith

/-! ### Section 3 (B3): Thermodynamics, First Law, Smarr, Landauer Saturation, and Capacity -/

/-- Rest mass-energy `E(M) = M c²` (Einstein 1905). -/
def massEnergy (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  M * pc.c ^ 2

/-- Planck area `l_P² = ħ G / c³`. -/
noncomputable def planckArea (pc : PhysicalConstants) : ℝ :=
  pc.ħ * pc.G / pc.c ^ 3

theorem planckArea_pos (pc : PhysicalConstants) : 0 < planckArea pc := by
  unfold planckArea
  have hG := pc.hG
  have hc := pc.hc
  have hħ := pc.hħ
  positivity

/-- Hawking temperature `T_H(M) = ħ c³ / (8 π G M k_B)` of a Schwarzschild black hole
    (Hawking 1975, Commun. Math. Phys. 43:199). -/
noncomputable def hawkingTemp (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  pc.ħ * pc.c ^ 3 / (8 * Real.pi * pc.G * M * pc.kB)

theorem hawkingTemp_pos (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    0 < hawkingTemp pc M := by
  unfold hawkingTemp
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  positivity

theorem hawkingTemp_natural (M : ℝ) :
    hawkingTemp naturalUnits M = 1 / (8 * Real.pi * M) := by
  simp [hawkingTemp, naturalUnits]

/-- Bekenstein–Hawking entropy `S(M) = 4 π G M² k_B / (ħ c)` of a Schwarzschild black hole
    (Bekenstein 1973; Hawking 1975). -/
noncomputable def bhEntropy (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  4 * Real.pi * pc.G * M ^ 2 * pc.kB / (pc.ħ * pc.c)

theorem bhEntropy_pos (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    0 < bhEntropy pc M := by
  unfold bhEntropy
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  positivity

/-- Equivalence of the mass formula and the area formula `S = A k_B c³ / (4 G ħ)`. -/
theorem bhEntropy_eq_area (pc : PhysicalConstants) (M : ℝ) :
    bhEntropy pc M = horizonArea pc M * pc.kB * pc.c ^ 3 / (4 * pc.G * pc.ħ) := by
  rw [horizonArea_eq]
  unfold bhEntropy
  have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
  field_simp [hG, hc, hħ]
  ring

/-- Area formula in Planck units: `S = k_B A / (4 l_P²)`. -/
theorem bhEntropy_eq_planckArea (pc : PhysicalConstants) (M : ℝ) :
    bhEntropy pc M = pc.kB * horizonArea pc M / (4 * planckArea pc) := by
  rw [bhEntropy_eq_area]
  unfold planckArea
  have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
  field_simp [hG, hc, hħ]

theorem bhEntropy_natural (M : ℝ) :
    bhEntropy naturalUnits M = 4 * Real.pi * M ^ 2 := by
  simp [bhEntropy, naturalUnits]

theorem bhEntropy_natural_eq_area_div_four (M : ℝ) :
    bhEntropy naturalUnits M = horizonArea naturalUnits M / 4 := by
  rw [bhEntropy_natural, horizonArea_natural]
  ring

/-- Horizon bit capacity (record cells) `N_BH(M) = S(M) / (k_B ln 2)`
    (Bekenstein 1973, 1981). -/
noncomputable def bhBits (pc : PhysicalConstants) (M : ℝ) : ℝ :=
  bhEntropy pc M / (pc.kB * Real.log 2)

theorem bhBits_pos (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    0 < bhBits pc M :=
  div_pos (bhEntropy_pos pc hM) (mul_pos pc.hkB (Real.log_pos one_lt_two))

theorem bhBits_eq_area (pc : PhysicalConstants) (M : ℝ) :
    bhBits pc M = horizonArea pc M * pc.c ^ 3 / (4 * pc.G * pc.ħ * Real.log 2) := by
  unfold bhBits
  rw [bhEntropy_eq_area]
  have hG := pc.hG.ne'; have hħ := pc.hħ.ne'; have hkB := pc.hkB.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hG, hħ, hkB, hlog]

theorem bhBits_natural (M : ℝ) :
    bhBits naturalUnits M = 4 * Real.pi * M ^ 2 / Real.log 2 := by
  unfold bhBits
  rw [bhEntropy_natural]
  simp [naturalUnits]

theorem hasDerivAt_massEnergy (pc : PhysicalConstants) (M : ℝ) :
    HasDerivAt (massEnergy pc) (pc.c ^ 2) M := by
  unfold massEnergy
  simpa using (hasDerivAt_id M).mul_const (pc.c ^ 2)

theorem hasDerivAt_bhEntropy (pc : PhysicalConstants) (M : ℝ) :
    HasDerivAt (bhEntropy pc) (8 * Real.pi * pc.G * M * pc.kB / (pc.ħ * pc.c)) M := by
  have hfun : bhEntropy pc = fun x : ℝ =>
      (4 * Real.pi * pc.G * pc.kB / (pc.ħ * pc.c)) * x ^ 2 := by
    funext x
    unfold bhEntropy
    ring
  rw [hfun]
  have hd : HasDerivAt (fun x : ℝ => (4 * Real.pi * pc.G * pc.kB / (pc.ħ * pc.c)) * x ^ 2)
      ((4 * Real.pi * pc.G * pc.kB / (pc.ħ * pc.c)) * (2 * M ^ (2 - 1))) M :=
    (hasDerivAt_pow 2 M).const_mul _
  convert hd using 1
  ring

theorem hasDerivAt_bhBits (pc : PhysicalConstants) (M : ℝ) :
    HasDerivAt (bhBits pc) (8 * Real.pi * pc.G * M / (pc.ħ * pc.c * Real.log 2)) M := by
  unfold bhBits
  have hd := (hasDerivAt_bhEntropy pc M).div_const (pc.kB * Real.log 2)
  convert hd using 1
  have hkB := pc.hkB.ne'
  have hħ := pc.hħ.ne'
  have hc := pc.hc.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hkB, hħ, hc, hlog]

/-- (B3, First Law via mass derivatives) For a Schwarzschild black hole of mass `M > 0`,
    `d(M c²)/dM = T_H(M) · dS/dM`, equivalently `(dE/dM) / (dS/dM) = T_H(M)`
    (Bardeen–Carter–Hawking 1973; Hawking 1975). -/
theorem first_law_deriv_mass (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    deriv (massEnergy pc) M = hawkingTemp pc M * deriv (bhEntropy pc) M ∧
    deriv (massEnergy pc) M / deriv (bhEntropy pc) M = hawkingTemp pc M := by
  rw [(hasDerivAt_massEnergy pc M).deriv, (hasDerivAt_bhEntropy pc M).deriv]
  unfold hawkingTemp
  have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'; have hpi := Real.pi_pos.ne'
  constructor
  · field_simp [hG, hc, hħ, hkB, hpi, hM.ne']
  · field_simp [hG, hc, hħ, hkB, hpi, hM.ne']

/-- Mass expressed as a function of Bekenstein–Hawking entropy `S > 0`. -/
noncomputable def massOfEntropy (pc : PhysicalConstants) (S : ℝ) : ℝ :=
  Real.sqrt (pc.ħ * pc.c * S / (4 * Real.pi * pc.G * pc.kB))

/-- Rest mass-energy `E(S) = M(S) c²` as a function of Bekenstein–Hawking entropy `S`. -/
noncomputable def energyOfEntropy (pc : PhysicalConstants) (S : ℝ) : ℝ :=
  massEnergy pc (massOfEntropy pc S)

/-- Rest mass-energy `E(N)` as a function of horizon bit count `N = S / (k_B ln 2)`. -/
noncomputable def energyOfBits (pc : PhysicalConstants) (N : ℝ) : ℝ :=
  energyOfEntropy pc (N * (pc.kB * Real.log 2))

theorem massOfEntropy_bhEntropy (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    massOfEntropy pc (bhEntropy pc M) = M := by
  unfold massOfEntropy bhEntropy
  have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'; have hpi := Real.pi_pos.ne'
  have hinner :
      pc.ħ * pc.c * (4 * Real.pi * pc.G * M ^ 2 * pc.kB / (pc.ħ * pc.c)) /
        (4 * Real.pi * pc.G * pc.kB) = M ^ 2 := by
    field_simp [hG, hc, hħ, hkB, hpi]
  rw [hinner, Real.sqrt_sq hM.le]

/-- (B3, First Law as a direct derivative with respect to entropy)
    `dE / dS = T_H(M)` evaluated at `S = S(M)`. -/
theorem first_law_hasDerivAt_entropy (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    HasDerivAt (energyOfEntropy pc) (hawkingTemp pc M) (bhEntropy pc M) := by
  set α : ℝ := pc.ħ * pc.c / (4 * Real.pi * pc.G * pc.kB)
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  have hα_pos : 0 < α := by positivity
  have hS_pos : 0 < bhEntropy pc M := bhEntropy_pos pc hM
  have hinner_val : α * bhEntropy pc M = M ^ 2 := by
    unfold α bhEntropy
    field_simp [hG.ne', hc.ne', hħ.ne', hkB.ne', hpi.ne']
  have hinner_deriv : HasDerivAt (fun S : ℝ => α * S) α (bhEntropy pc M) := by
    simpa using (hasDerivAt_id (bhEntropy pc M)).const_mul α
  have hsqrt_deriv :
      HasDerivAt (fun S : ℝ => Real.sqrt (α * S))
        (1 / (2 * Real.sqrt (α * bhEntropy pc M)) * α) (bhEntropy pc M) :=
    (Real.hasDerivAt_sqrt (mul_pos hα_pos hS_pos).ne').comp (bhEntropy pc M) hinner_deriv
  have hE_eq : energyOfEntropy pc = fun S : ℝ => Real.sqrt (α * S) * pc.c ^ 2 := by
    funext S
    unfold energyOfEntropy massEnergy massOfEntropy α
    congr 2
    ring
  rw [hE_eq]
  have hd := hsqrt_deriv.mul_const (pc.c ^ 2)
  have hval : 1 / (2 * Real.sqrt (α * bhEntropy pc M)) * α * pc.c ^ 2 = hawkingTemp pc M := by
    rw [hinner_val, Real.sqrt_sq hM.le]
    unfold hawkingTemp α
    field_simp [hG.ne', hc.ne', hħ.ne', hkB.ne', hpi.ne', hM.ne']
    ring
  rw [hval] at hd
  exact hd

/-- (B3) Smarr relation for a Schwarzschild black hole: `M c² = 2 T_H S` (Smarr 1973). -/
theorem smarr_schwarzschild (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    massEnergy pc M = 2 * hawkingTemp pc M * bhEntropy pc M := by
  unfold massEnergy hawkingTemp bhEntropy
  have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'; have hpi := Real.pi_pos.ne'
  field_simp [hG, hc, hħ, hkB, hpi, hM.ne']
  ring

theorem smarr_schwarzschild_natural {M : ℝ} (hM : 0 < M) :
    M = 2 * hawkingTemp naturalUnits M * bhEntropy naturalUnits M := by
  have h := smarr_schwarzschild naturalUnits hM
  simpa [massEnergy, naturalUnits] using h

/-- The Hawking radiation field at mass `M > 0` as a `Unification.Landauer.ThermalBath`. -/
noncomputable def hawkingBath (pc : PhysicalConstants) (M : ℝ) (hM : 0 < M) :
    Landauer.ThermalBath where
  k := pc.kB
  T := hawkingTemp pc M
  hk := pc.hkB
  hT := hawkingTemp_pos pc hM

theorem hawkingBath_kT (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    (hawkingBath pc M hM).kT = pc.kB * hawkingTemp pc M :=
  rfl

/-- A single-bit erasure process coupled to the Hawking thermal bath at mass `M > 0`,
    delivering heat equal to the exact Hawking evaporation energy per bit
    `Q = (dE/dM) / (dN/dM) = k_B T_H ln 2`. Its Second-Law field holds with exact equality. -/
noncomputable def hawkingBitErasure (pc : PhysicalConstants) (M : ℝ) (hM : 0 < M)
    (b₀ : Bool) : Landauer.ThermodynamicProcess (Ω := Bool) (hawkingBath pc M hM) where
  initial := Landauer.ProbDist.uniformBit
  final := Landauer.ProbDist.pointMass b₀
  heat := deriv (massEnergy pc) M / deriv (bhBits pc) M
  second_law := by
    rw [(hasDerivAt_massEnergy pc M).deriv, (hasDerivAt_bhBits pc M).deriv]
    rw [Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
    dsimp only [Landauer.ThermalBath.entropyChange, hawkingBath]
    unfold hawkingTemp
    have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
    have hkB := pc.hkB.ne'; have hpi := Real.pi_pos.ne'
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hzero :
        (0 : ℝ) - pc.kB * Real.log 2 +
          (pc.c ^ 2 / (8 * Real.pi * pc.G * M / (pc.ħ * pc.c * Real.log 2))) /
            (pc.ħ * pc.c ^ 3 / (8 * Real.pi * pc.G * M * pc.kB)) = 0 := by
      field_simp [hG, hc, hħ, hkB, hpi, hM.ne', hlog]
      ring
    linarith

/-- (B3, main theorem) **Hawking evaporation saturates Landauer's bound:**
    For a Schwarzschild black hole of mass `M > 0`:
    1. The energy carried per radiated bit `dE / dN = (dE/dM) / (dN/dM)` equals
       `k_B T_H ln 2 = (hawkingBath pc M hM).kT * ln 2` identically.
    2. Directly as a derivative with respect to horizon bit count `N`,
       `HasDerivAt (energyOfBits pc) (k_B T_H ln 2) (bhBits pc M)`.
    3. For every reference state `b₀ : Bool`, the Hawking 1-bit erasure process
       `hawkingBitErasure pc M hM b₀` obeys `Landauer.landauer_bit_erasure` with exact
       equality and zero excess entropy production (`ΔS_sys + ΔS_bath = 0`). -/
theorem evaporation_at_landauer_bound (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    deriv (massEnergy pc) M / deriv (bhBits pc) M = (hawkingBath pc M hM).kT * Real.log 2 ∧
    HasDerivAt (energyOfBits pc) ((hawkingBath pc M hM).kT * Real.log 2) (bhBits pc M) ∧
    ∀ b₀ : Bool,
      let proc := hawkingBitErasure pc M hM b₀
      (hawkingBath pc M hM).kT * Real.log 2 ≤ proc.heat ∧
      proc.heat = (hawkingBath pc M hM).kT * Real.log 2 ∧
      Landauer.gibbsEntropy (hawkingBath pc M hM).k proc.final -
        Landauer.gibbsEntropy (hawkingBath pc M hM).k proc.initial +
        (hawkingBath pc M hM).entropyChange proc.heat = 0 := by
  have hbit_eq :
      deriv (massEnergy pc) M / deriv (bhBits pc) M = (hawkingBath pc M hM).kT * Real.log 2 := by
    rw [(hasDerivAt_massEnergy pc M).deriv, (hasDerivAt_bhBits pc M).deriv]
    unfold hawkingBath Landauer.ThermalBath.kT hawkingTemp
    have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
    have hkB := pc.hkB.ne'; have hpi := Real.pi_pos.ne'
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hG, hc, hħ, hkB, hpi, hM.ne', hlog]
  have hderiv_bits :
      HasDerivAt (energyOfBits pc) ((hawkingBath pc M hM).kT * Real.log 2) (bhBits pc M) := by
    have hlin : HasDerivAt (fun N : ℝ => N * (pc.kB * Real.log 2))
        (pc.kB * Real.log 2) (bhBits pc M) := by
      simpa using (hasDerivAt_id (bhBits pc M)).mul_const (pc.kB * Real.log 2)
    have hval : bhBits pc M * (pc.kB * Real.log 2) = bhEntropy pc M := by
      unfold bhBits
      have hden : pc.kB * Real.log 2 ≠ 0 := (mul_pos pc.hkB (Real.log_pos one_lt_two)).ne'
      exact div_mul_cancel₀ _ hden
    have hcomp := (hval ▸ first_law_hasDerivAt_entropy pc hM).comp (bhBits pc M) hlin
    have hd_val : hawkingTemp pc M * (pc.kB * Real.log 2) =
        (hawkingBath pc M hM).kT * Real.log 2 := by
      rw [hawkingBath_kT]
      ring
    rw [hd_val] at hcomp
    exact hcomp
  refine ⟨hbit_eq, hderiv_bits, fun b₀ => ?_⟩
  refine ⟨Landauer.landauer_bit_erasure (hawkingBitErasure pc M hM b₀) b₀ rfl rfl, hbit_eq, ?_⟩
  change Landauer.gibbsEntropy (hawkingBath pc M hM).k (Landauer.ProbDist.pointMass b₀) -
      Landauer.gibbsEntropy (hawkingBath pc M hM).k Landauer.ProbDist.uniformBit +
      (hawkingBath pc M hM).entropyChange (deriv (massEnergy pc) M / deriv (bhBits pc) M) = 0
  rw [hbit_eq, Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
  unfold Landauer.ThermalBath.entropyChange Landauer.ThermalBath.kT
  have hT : (hawkingBath pc M hM).T ≠ 0 := (hawkingBath pc M hM).hT.ne'
  field_simp [hT]
  ring

/-- Natural-units corollary (`G = c = ħ = k_B = 1`): energy per radiated bit equals
    `ln 2 / (8 π M) = T_H ln 2`. -/
theorem evaporation_at_landauer_bound_natural {M : ℝ} (hM : 0 < M) :
    deriv (massEnergy naturalUnits) M / deriv (bhBits naturalUnits) M =
      Real.log 2 / (8 * Real.pi * M) := by
  have h := (evaporation_at_landauer_bound naturalUnits hM).1
  rw [h, hawkingBath_kT, hawkingTemp_natural]
  simp [naturalUnits]
  ring

/-- A Landauer-saturating `Unification.Registration.Registrar` operating at the Hawking
    temperature `T_H(M)`. -/
noncomputable def hawkingRegistrar (Cell : Type*) (pc : PhysicalConstants) (M : ℝ) (hM : 0 < M) :
    Registration.Registrar Cell where
  kT := pc.kB * hawkingTemp pc M
  hkT := mul_pos pc.hkB (hawkingTemp_pos pc hM)
  cellHeat _ := pc.kB * hawkingTemp pc M * Real.log 2
  landauer _ := le_rfl

/-- (B3, Bekenstein–Hawking capacity cap connected to `Unification.Registration`)
    For any `Registration.Registrar` operating at the instantaneous Hawking temperature
    `reg.kT = k_B T_H(M)` and any finite record `R : Registration.Record Cell`:
    1. If `R` contains more bits than the Bekenstein–Hawking horizon capacity
       (`bhBits pc M < R.card`), then its Gibbs bit entropy exceeds `S(M)` AND writing `R`
       dissipates strictly more heat than `T_H S = M c² / 2` (by Landauer + Smarr).
    2. Contrapositively, any record written within the Smarr heat budget
       `reg.recordHeat R ≤ M c² / 2` obeys the horizon capacity cap `R.card ≤ bhBits pc M`. -/
theorem horizon_capacity_cap {Cell : Type*} (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell) (hTemp : reg.kT = pc.kB * hawkingTemp pc M)
    (R : Registration.Record Cell) :
    (bhBits pc M < (R.card : ℝ) →
      bhEntropy pc M < (R.card : ℝ) * (pc.kB * Real.log 2) ∧
      massEnergy pc M / 2 < reg.recordHeat R) ∧
    (reg.recordHeat R ≤ massEnergy pc M / 2 → (R.card : ℝ) ≤ bhBits pc M) := by
  have hklog : 0 < pc.kB * Real.log 2 := mul_pos pc.hkB (Real.log_pos one_lt_two)
  have hT : 0 < hawkingTemp pc M := hawkingTemp_pos pc hM
  have hsmarr : hawkingTemp pc M * bhEntropy pc M = massEnergy pc M / 2 := by
    linarith [smarr_schwarzschild pc hM]
  have hlandauer : (R.card : ℝ) * (pc.kB * hawkingTemp pc M * Real.log 2) ≤ reg.recordHeat R := by
    simpa [hTemp] using reg.recordHeat_ge_card_mul_landauer R
  have hcap_imp :
      bhBits pc M < (R.card : ℝ) →
        bhEntropy pc M < (R.card : ℝ) * (pc.kB * Real.log 2) ∧
        massEnergy pc M / 2 < reg.recordHeat R := by
    intro hgt
    have hent : bhEntropy pc M < (R.card : ℝ) * (pc.kB * Real.log 2) := by
      unfold bhBits at hgt
      exact (div_lt_iff₀ hklog).mp hgt
    have hheat : massEnergy pc M / 2 < reg.recordHeat R := by
      have hmul : hawkingTemp pc M * bhEntropy pc M <
          hawkingTemp pc M * ((R.card : ℝ) * (pc.kB * Real.log 2)) :=
        mul_lt_mul_of_pos_left hent hT
      have heq : hawkingTemp pc M * ((R.card : ℝ) * (pc.kB * Real.log 2)) =
          (R.card : ℝ) * (pc.kB * hawkingTemp pc M * Real.log 2) := by ring
      linarith
    exact ⟨hent, hheat⟩
  refine ⟨hcap_imp, fun hbudget => ?_⟩
  by_contra hnot
  push Not at hnot
  have hlt := (hcap_imp hnot).2
  linarith

/-! ### Section 4 (B4): Consistency with `Unification.Jacobson` and Shadow Remark -/

/-- Horizon entropy per unit area `η = c³ / (4 G ħ)` in dimensionless (nat) units,
    matching Bekenstein–Hawking `S = η A k_B` and Jacobson (1995). -/
noncomputable def jacobsonEta (pc : PhysicalConstants) : ℝ :=
  pc.c ^ 3 / (4 * pc.G * pc.ħ)

theorem jacobsonEta_pos (pc : PhysicalConstants) : 0 < jacobsonEta pc := by
  unfold jacobsonEta
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ
  positivity

/-- (B4) In arbitrary positive units `(G, c, ħ, k_B)`, Jacobson's area entropy density
    `η = c³ / (4 G ħ)` reproduces the exact Bekenstein–Hawking entropy `S = η A k_B`
    and horizon bit capacity `N_BH = η A / ln 2`. -/
theorem bhEntropy_eq_jacobsonEta_mul_area (pc : PhysicalConstants) (M : ℝ) :
    bhEntropy pc M = jacobsonEta pc * horizonArea pc M * pc.kB ∧
    bhBits pc M = jacobsonEta pc * horizonArea pc M / Real.log 2 := by
  constructor
  · rw [bhEntropy_eq_area]
    unfold jacobsonEta
    ring
  · rw [bhBits_eq_area]
    unfold jacobsonEta
    have hG := pc.hG.ne'; have hħ := pc.hħ.ne'
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hG, hħ, hlog]

/-- (B4) Consistency with `Unification.Jacobson` in its `c = 1` normalisation:
    when `pc.c = 1`, `Jacobson.newtonG pc.ħ (jacobsonEta pc) = pc.G` and
    `Jacobson.couplingConstant pc.ħ (jacobsonEta pc) = 8 π G`. -/
theorem jacobson_newtonG_consistent_c_eq_one (pc : PhysicalConstants) (hc1 : pc.c = 1) :
    Jacobson.newtonG pc.ħ (jacobsonEta pc) = pc.G ∧
    Jacobson.couplingConstant pc.ħ (jacobsonEta pc) = 8 * Real.pi * pc.G := by
  unfold Jacobson.newtonG Jacobson.couplingConstant jacobsonEta
  rw [hc1]
  have hG := pc.hG.ne'; have hħ := pc.hħ.ne'
  constructor
  · field_simp [hG, hħ]
  · field_simp [hG, hħ]
    ring

/-- (B4) General-units coupling identity: for arbitrary `c > 0`,
    `Jacobson.newtonG pc.ħ (jacobsonEta pc) = G / c³` and
    `Jacobson.couplingConstant pc.ħ (jacobsonEta pc) = 8 π G / c³`, that is `8 π` times
    Jacobson's Newton constant in units with `c_light = 1`. -/
theorem jacobson_coupling_general (pc : PhysicalConstants) :
    Jacobson.newtonG pc.ħ (jacobsonEta pc) = pc.G / pc.c ^ 3 ∧
    Jacobson.couplingConstant pc.ħ (jacobsonEta pc) = 8 * Real.pi * pc.G / pc.c ^ 3 := by
  unfold Jacobson.newtonG Jacobson.couplingConstant jacobsonEta
  have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
  constructor
  · field_simp [hG, hc, hħ]
  · field_simp [hG, hc, hħ]
    ring

/-- (B4, field-level consistency) For any connected `d`-dimensional (`d ≥ 3`) spacetime
    horizon field `F : Jacobson.SpacetimeHorizonField M d` in Jacobson's standard
    normalisation (`pc.c = 1`; any positive pencil weight `F.c`) whose universal constants match `(pc.ħ, jacobsonEta pc)`:
    1. `F.η` yields the exact Bekenstein–Hawking horizon entropy `S = F.η * A * k_B` for
       every Schwarzschild mass `mass > 0`.
    2. Local Rindler Clausius equilibrium on `F` is equivalent to Einstein's field equation
       with gravitational coupling `8 π G` (via `Jacobson.clausius_iff_einstein_standard`). -/
theorem jacobson_field_consistent_with_bh {M : Type*} {d : ℕ} (hd : 3 ≤ d)
    (pc : PhysicalConstants) (hc1 : pc.c = 1)
    (F : Jacobson.SpacetimeHorizonField M d)
    (hFħ : F.ħ = pc.ħ) (hFη : F.η = jacobsonEta pc)
    (mass : ℝ) :
    F.η * horizonArea pc mass * pc.kB = bhEntropy pc mass ∧
    ((∀ x : M, ∀ k : Fin d → ℝ, Jacobson.IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) ↔
      (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * Jacobson.minkowskiTrace (F.R x)) • Jacobson.minkowskiMatrix d +
          Λ • Jacobson.minkowskiMatrix d = (8 * Real.pi * pc.G) • F.T x)) := by
  constructor
  · rw [hFη]
    exact (bhEntropy_eq_jacobsonEta_mul_area pc mass).1.symm
  · have hG : Jacobson.newtonG F.ħ F.η = pc.G := by
      rw [hFħ, hFη]
      exact (jacobson_newtonG_consistent_c_eq_one pc hc1).1
    simpa only [hG] using Jacobson.clausius_iff_einstein_standard hd F

/-- Interpretative shadow lemma (connected to `Unification.CodeShadow`):
    if an interior whole `W` carries triangle content (`S(W) ≠ 0`) and a radiation shadow
    channel registers at most `k` cells through a `k`-dimensional `CodeShadow.CodeLayer`,
    the shadow write costs at most `k * cost_per_cell` and leaves the interior triangle
    content intact (`S ≠ 0`). This is a mathematical lemma supporting the paper's reading;
    it does not claim to resolve the black hole information paradox. -/
theorem radiation_shadow_preserves_interior {ι State Shadow Record : Type*}
    [Fintype ι] [DecidableEq ι]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [AddCommGroup Record] [Module ℝ Record]
    {k : ℕ} (L : CodeShadow.CodeLayer State Shadow k)
    (writeLin : Shadow →ₗ[ℝ] Record) (writeStep : Shadow → Record → Record)
    (x : State) (W : CodeShadow.SliceTriple ι ℝ) (rec : Record)
    (hW : CodeShadow.HasTriangleContent W) (reg : CodeShadow.Registrar) :
    reg.cost (CodeShadow.cellsWritten (writeLin.comp L.code)) ≤ reg.cost_per_cell * (k : ℝ) ∧
    CodeShadow.HasTriangleContent (CodeShadow.shadowRegisterStep L writeStep x (W, rec)).1 :=
  ⟨CodeShadow.shadow_registration_cost_le L writeLin reg,
   CodeShadow.whole_survives_shadow_step L writeStep x W rec hW⟩

end Unification.BlackHole

#print axioms Unification.BlackHole.schwarzschildRadius_pos
#print axioms Unification.BlackHole.schwarzschildRadius_natural
#print axioms Unification.BlackHole.horizonArea_eq
#print axioms Unification.BlackHole.horizonArea_pos
#print axioms Unification.BlackHole.horizonArea_natural
#print axioms Unification.BlackHole.one_sub_div_pos
#print axioms Unification.BlackHole.one_sub_div_nonneg
#print axioms Unification.BlackHole.redshift_pos
#print axioms Unification.BlackHole.redshift_nonneg
#print axioms Unification.BlackHole.redshift_lt_one
#print axioms Unification.BlackHole.redshift_sq
#print axioms Unification.BlackHole.redshift_at_horizon
#print axioms Unification.BlackHole.redshift_continuousOn
#print axioms Unification.BlackHole.redshift_continuousOn_Ioi
#print axioms Unification.BlackHole.redshift_strictMonoOn
#print axioms Unification.BlackHole.redshift_strictMonoOn_Ioi
#print axioms Unification.BlackHole.redshift_tendsto_horizon
#print axioms Unification.BlackHole.redshift_tendsto_atTop
#print axioms Unification.BlackHole.StaticRegistrar.far_rate_bound
#print axioms Unification.BlackHole.StaticRegistrar.count_from_reset
#print axioms Unification.BlackHole.StaticRegistrar.writes_card_le_of_int_start
#print axioms Unification.BlackHole.registration_stops_at_horizon
#print axioms Unification.BlackHole.infallRadius_zero
#print axioms Unification.BlackHole.infallRadius_pi
#print axioms Unification.BlackHole.infallProperTime_zero
#print axioms Unification.BlackHole.infallProperTime_pi
#print axioms Unification.BlackHole.singularityProperTime_natural
#print axioms Unification.BlackHole.horizonCycloidAngle_mem_Ioo
#print axioms Unification.BlackHole.infallRadius_horizon
#print axioms Unification.BlackHole.infallRadius_strictAntiOn
#print axioms Unification.BlackHole.infallProperTime_strictMonoOn
#print axioms Unification.BlackHole.infall_geodesic_equation
#print axioms Unification.BlackHole.horizonProperTime_pos_and_finite
#print axioms Unification.BlackHole.hasDerivAt_tortoise
#print axioms Unification.BlackHole.tortoise_integral_eq
#print axioms Unification.BlackHole.tortoise_integral_tendsto_atTop
#print axioms Unification.BlackHole.infallCoordTimeIntegrand_ge_tortoise
#print axioms Unification.BlackHole.infall_coord_time_tendsto_atTop
#print axioms Unification.BlackHole.horizon_is_silent_change
#print axioms Unification.BlackHole.planckArea_pos
#print axioms Unification.BlackHole.hawkingTemp_pos
#print axioms Unification.BlackHole.hawkingTemp_natural
#print axioms Unification.BlackHole.bhEntropy_pos
#print axioms Unification.BlackHole.bhEntropy_eq_area
#print axioms Unification.BlackHole.bhEntropy_eq_planckArea
#print axioms Unification.BlackHole.bhEntropy_natural
#print axioms Unification.BlackHole.bhEntropy_natural_eq_area_div_four
#print axioms Unification.BlackHole.bhBits_pos
#print axioms Unification.BlackHole.bhBits_eq_area
#print axioms Unification.BlackHole.bhBits_natural
#print axioms Unification.BlackHole.hasDerivAt_massEnergy
#print axioms Unification.BlackHole.hasDerivAt_bhEntropy
#print axioms Unification.BlackHole.hasDerivAt_bhBits
#print axioms Unification.BlackHole.first_law_deriv_mass
#print axioms Unification.BlackHole.massOfEntropy_bhEntropy
#print axioms Unification.BlackHole.first_law_hasDerivAt_entropy
#print axioms Unification.BlackHole.smarr_schwarzschild
#print axioms Unification.BlackHole.smarr_schwarzschild_natural
#print axioms Unification.BlackHole.hawkingBath_kT
#print axioms Unification.BlackHole.evaporation_at_landauer_bound
#print axioms Unification.BlackHole.evaporation_at_landauer_bound_natural
#print axioms Unification.BlackHole.horizon_capacity_cap
#print axioms Unification.BlackHole.jacobsonEta_pos
#print axioms Unification.BlackHole.bhEntropy_eq_jacobsonEta_mul_area
#print axioms Unification.BlackHole.jacobson_newtonG_consistent_c_eq_one
#print axioms Unification.BlackHole.jacobson_coupling_general
#print axioms Unification.BlackHole.jacobson_field_consistent_with_bh
#print axioms Unification.BlackHole.radiation_shadow_preserves_interior
