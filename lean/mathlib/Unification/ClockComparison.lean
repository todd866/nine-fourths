import Unification.BlackHole
import Unification.Physlib.Relativity

/-!
# Comparing pulse histories

In flat spacetime, the transverse light path gives the same time dilation as
the Minkowski interval. Comparing pulses by reception adds a propagation term.
In Schwarzschild spacetime, radial null propagation bounds the exterior record
while the infaller's proper time continues through the horizon.
-/

namespace Unification.ClockComparison

open Filter Set Physlib
open scoped Topology BigOperators

noncomputable section

local notation "γ" => Physlib.LorentzGroup.γ

private theorem sub_sq_pos {β : ℝ} (hβ : |β| < 1) : 0 < 1 - β ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hβ
  nlinarith [mul_pos (show 0 < 1 - β by linarith) (show 0 < 1 + β by linarith)]

private theorem gamma_pos {β : ℝ} (hβ : |β| < 1) : 0 < γ β :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (sub_sq_pos hβ))

private theorem lightClock_leg {c L v t : ℝ} (hc : 0 < c) (hL : 0 < L) (ht : 0 < t)
    (hpath : (c * t) ^ 2 = L ^ 2 + (v * t) ^ 2) :
    t * Real.sqrt (1 - (v / c) ^ 2) = L / c := by
  have hsq : t ^ 2 * (1 - (v / c) ^ 2) = (L / c) ^ 2 := by
    field_simp [hc.ne']
    nlinarith only [hpath]
  have hfactor : 0 ≤ 1 - (v / c) ^ 2 := by
    by_contra! h
    exact (not_lt_of_ge (sq_nonneg (L / c)))
      (hsq ▸ mul_neg_of_pos_of_neg (pow_pos ht 2) h)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rwa [mul_pow, Real.sq_sqrt hfactor]

/-- Each leg crosses the transverse mirror separation and follows the moving
mirror's longitudinal displacement. The two positive leg times are determined
by those right triangles, including the rest case at zero speed. -/
theorem lightClock_roundTrip {c L v outbound inbound : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hv : |v| < c) (hout : 0 < outbound) (hin : 0 < inbound)
    (hpathOut : (c * outbound) ^ 2 = L ^ 2 + (v * outbound) ^ 2)
    (hpathIn : (c * inbound) ^ 2 = L ^ 2 + (v * inbound) ^ 2) :
    outbound + inbound = (2 * L / c) / Real.sqrt (1 - v ^ 2 / c ^ 2) := by
  have hβ : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hv
  rw [← div_pow]
  apply (eq_div_iff (Real.sqrt_pos.mpr (sub_sq_pos hβ)).ne').mpr
  rw [add_mul, lightClock_leg hc hL hout hpathOut, lightClock_leg hc hL hin hpathIn]
  ring

/-- In units with light speed one, any two events on a straight worldline have
this proper-time separation. The spatial squared displacement determines the
speed, and the formula is independent of the mechanism producing the events. -/
theorem properTime_eq_coordinateTime_div_gamma {d : ℕ} {p q : Fin 1 ⊕ Fin d → ℝ}
    {β : ℝ} (hβ : |β| < 1) (ht : 0 < p (Sum.inl 0) - q (Sum.inl 0))
    (hx : ∑ i, (p (Sum.inr i) - q (Sum.inr i)) ^ 2 =
      β ^ 2 * (p (Sum.inl 0) - q (Sum.inl 0)) ^ 2) :
    Causality.properTime q p = (p (Sum.inl 0) - q (Sum.inl 0)) / γ β := by
  have hinterval : minkowskiProduct (p - q) (p - q) =
      (p (Sum.inl 0) - q (Sum.inl 0)) ^ 2 * (1 - β ^ 2) := by
    simp only [minkowskiProduct_toCoord, Pi.sub_apply, ← pow_two]
    rw [hx]
    ring
  rw [Causality.properTime, hinterval, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ht.le, Physlib.LorentzGroup.γ]
  field_simp [(Real.sqrt_pos.mpr (sub_sq_pos hβ)).ne']

/-- Position at time `t` on an inertial worldline. Velocity is in units of light speed. -/
def inertialEvent {d : ℕ} (x w : Fin d → ℝ) (t : ℝ) : Fin 1 ⊕ Fin d → ℝ :=
  Sum.elim (fun _ => t) (fun i => x i + w i * t)

/-- Every pair of ordered ticks on the same inertial worldline has the same conversion factor. -/
theorem inertialTicks_properTime {d : ℕ} (x w : Fin d → ℝ) {s t : ℝ} (hst : s < t)
    (hw : ∑ i, w i ^ 2 < 1) :
    Causality.properTime (inertialEvent x w s) (inertialEvent x w t) =
      (t - s) / γ (Real.sqrt (∑ i, w i ^ 2)) := by
  have hnonneg : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  have hsquare := Real.sq_sqrt hnonneg
  have hβ : |Real.sqrt (∑ i, w i ^ 2)| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sqrt_nonneg (∑ i, w i ^ 2)]
  apply properTime_eq_coordinateTime_div_gamma hβ (sub_pos.mpr hst)
  simp only [inertialEvent, Sum.elim_inr, Sum.elim_inl, hsquare]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A longitudinal event with time `t` and position `x`. -/
def longitudinalEvent (t x : ℝ) : Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ => t) (fun _ => x)

private theorem longitudinalInterval (s x t y : ℝ) :
    let Δ := longitudinalEvent t y - longitudinalEvent s x
    minkowskiProduct Δ Δ = (t - s) ^ 2 - (y - x) ^ 2 := by
  simp [minkowskiProduct_toCoord, longitudinalEvent, pow_two]

/-- A future-directed longitudinal light signal between two events. -/
def LongitudinalNullPropagation (s x t y : ℝ) : Prop :=
  s ≤ t ∧ let Δ := longitudinalEvent t y - longitudinalEvent s x
    minkowskiProduct Δ Δ = 0

/-- Future-directed longitudinal null propagation takes a time equal to the separation. -/
theorem longitudinalNull_travelTime {s x t y r : ℝ} (hsep : |y - x| = r)
    (h : LongitudinalNullPropagation s x t y) : t - s = r := by
  obtain ⟨ht, hnull⟩ := h
  change minkowskiProduct (longitudinalEvent t y - longitudinalEvent s x)
    (longitudinalEvent t y - longitudinalEvent s x) = 0 at hnull
  rw [longitudinalInterval, ← sq_abs (y - x), hsep] at hnull
  exact (sq_eq_sq₀ (sub_nonneg.mpr ht) (hsep ▸ abs_nonneg _)).mp (sub_eq_zero.mp hnull)

private theorem longitudinalProperTime {s x t y β : ℝ} (ht : s < t) (hβ : |β| < 1)
    (hw : y - x = β * (t - s)) :
    Causality.properTime (longitudinalEvent s x) (longitudinalEvent t y) = (t - s) / γ β := by
  apply properTime_eq_coordinateTime_div_gamma hβ (sub_pos.mpr ht)
  simp [longitudinalEvent, hw, mul_pow]

/-- Received period per unit of emitted proper period for signed longitudinal speed. -/
def longitudinalPeriodRatio (β : ℝ) : ℝ := γ β * (1 + β)

/-- The station is at the origin. Positive `β` increases the emitter's distance
between the two emission events. The null interval fixes each reception time.
The emission interval is the proper time along the straight segment between
the emission events. -/
theorem longitudinalDoppler_period {s t x y a b β : ℝ}
    (ht : s < t) (hβ : |β| < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : y - x = β * (t - s))
    (hnull₁ : LongitudinalNullPropagation s x a 0)
    (hnull₂ : LongitudinalNullPropagation t y b 0) :
    b - a = longitudinalPeriodRatio β *
      Causality.properTime (longitudinalEvent s x) (longitudinalEvent t y) := by
  have h₁ := longitudinalNull_travelTime (r := x) (by simp [abs_of_nonneg hx]) hnull₁
  have h₂ := longitudinalNull_travelTime (r := y) (by simp [abs_of_nonneg hy]) hnull₂
  rw [longitudinalProperTime ht hβ hw, longitudinalPeriodRatio]
  calc
    b - a = (1 + β) * (t - s) := by linarith
    _ = γ β * (1 + β) * ((t - s) / γ β) := by
      field_simp [(gamma_pos hβ).ne']

/-- The ratio of received frequency to emitted frequency. -/
def longitudinalFrequencyRatio (β : ℝ) : ℝ := Real.sqrt ((1 - β) / (1 + β))

theorem longitudinalFrequencyRatio_eq_inv_periodRatio {β : ℝ} (hβ : |β| < 1) :
    longitudinalFrequencyRatio β = (longitudinalPeriodRatio β)⁻¹ := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hβ
  have hm : 0 < 1 - β := by linarith
  have hp : 0 < 1 + β := by linarith
  have hs : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr hp
  rw [longitudinalFrequencyRatio, longitudinalPeriodRatio, Physlib.LorentzGroup.γ,
    show 1 - β ^ 2 = (1 - β) * (1 + β) by ring, Real.sqrt_mul hm.le, Real.sqrt_div hm.le]
  field_simp [hs.ne', (Real.sqrt_pos.mpr hm).ne']
  nlinarith only [Real.sq_sqrt hp.le]

/-- The ratio of the inverse reception interval to the inverse straight-line
proper time between the emission events. For an emitter moving inertially
between those events, this is the received-to-emitted frequency ratio. -/
theorem longitudinalDoppler_frequency {s t x y a b β : ℝ}
    (ht : s < t) (hβ : |β| < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : y - x = β * (t - s))
    (hnull₁ : LongitudinalNullPropagation s x a 0)
    (hnull₂ : LongitudinalNullPropagation t y b 0) :
    (b - a)⁻¹ / (Causality.properTime (longitudinalEvent s x) (longitudinalEvent t y))⁻¹ =
      longitudinalFrequencyRatio β := by
  have hτ : 0 < Causality.properTime (longitudinalEvent s x) (longitudinalEvent t y) := by
    rw [longitudinalProperTime ht hβ hw]
    exact div_pos (sub_pos.mpr ht) (gamma_pos hβ)
  have hp : 0 < longitudinalPeriodRatio β :=
    mul_pos (gamma_pos hβ) (by linarith [(abs_lt.mp hβ).1])
  rw [longitudinalDoppler_period ht hβ hx hy hw hnull₁ hnull₂,
    longitudinalFrequencyRatio_eq_inv_periodRatio hβ]
  field_simp [hτ.ne', hp.ne']

theorem longitudinalFrequencyRatio_eq_gamma_mul {β : ℝ} (hβ : |β| < 1) :
    longitudinalFrequencyRatio β = γ β * (1 - β) := by
  have hp : 0 < longitudinalPeriodRatio β :=
    mul_pos (gamma_pos hβ) (by linarith [(abs_lt.mp hβ).1])
  rw [longitudinalFrequencyRatio_eq_inv_periodRatio hβ, ← one_div]
  apply (div_eq_iff hp.ne').mpr
  calc
    1 = (1 / (1 - β ^ 2)) * (1 - β ^ 2) :=
      (div_mul_cancel₀ 1 (sub_sq_pos hβ).ne').symm
    _ = γ β * (1 - β) * longitudinalPeriodRatio β := by
      rw [← Physlib.LorentzGroup.γ_sq β hβ, longitudinalPeriodRatio]
      ring

/-- At any nonzero subluminal speed the one-way frequency ratio differs
from the time dilation factor. -/
theorem longitudinalDoppler_ne_gamma {β : ℝ} (hβ : |β| < 1) (hne : β ≠ 0) :
    longitudinalFrequencyRatio β ≠ γ β := by
  rw [longitudinalFrequencyRatio_eq_gamma_mul hβ]
  intro h
  have hmul : γ β * (1 - β) = γ β * 1 := by simpa only [mul_one] using h
  have hzero := mul_left_cancel₀ (gamma_pos hβ).ne' hmul
  exact hne (by linarith)

theorem gamma_abs (β : ℝ) : γ |β| = γ β := by
  simp [Physlib.LorentzGroup.γ, sq_abs]

theorem gamma_neg (β : ℝ) : γ (-β) = γ β := by
  simp [Physlib.LorentzGroup.γ]

/-- Reversing a subluminal longitudinal velocity inverts the frequency ratio. -/
theorem longitudinalDoppler_approach (β : ℝ) (_hβ : |β| < 1) :
    longitudinalFrequencyRatio (-β) = (longitudinalFrequencyRatio β)⁻¹ := by
  rw [longitudinalFrequencyRatio, longitudinalFrequencyRatio, sub_neg_eq_add, ← sub_eq_add_neg,
    ← Real.sqrt_inv, inv_div]

theorem longitudinalDoppler_red_blue {β : ℝ} (hpos : 0 < β) (hβ : β < 1) :
    longitudinalFrequencyRatio β < 1 ∧ 1 < longitudinalFrequencyRatio (-β) := by
  have hd : 0 < (1 - β) / (1 + β) := div_pos (by linarith) (by positivity)
  have hred : longitudinalFrequencyRatio β < 1 := by
    calc
      longitudinalFrequencyRatio β < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hd.le ((div_lt_one (by positivity)).mpr (by linarith))
      _ = 1 := Real.sqrt_one
  rw [longitudinalDoppler_approach β (abs_lt.mpr ⟨by linarith, hβ⟩)]
  exact ⟨hred, (one_lt_inv₀ (Real.sqrt_pos.mpr hd)).mpr hred⟩

/-- The two propagation terms cancel when the signed period ratios are averaged. -/
theorem longitudinalPeriodRatio_average (β : ℝ) :
    (longitudinalPeriodRatio β + longitudinalPeriodRatio (-β)) / 2 = γ β := by
  rw [longitudinalPeriodRatio, longitudinalPeriodRatio, gamma_neg]
  ring

/-- Two radar round trips. The station sends at `aᵢ`, the moving clock reflects
at its tick, and the station receives at `bᵢ`. The change of midpoint time
per unit of straight-line proper time between the ticks is the Lorentz factor. -/
theorem roundTrip_midpoint_dilation {s t x y a₁ a₂ b₁ b₂ β : ℝ}
    (ht : s < t) (hβ : |β| < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : y - x = β * (t - s))
    (hOut₁ : LongitudinalNullPropagation a₁ 0 s x)
    (hBack₁ : LongitudinalNullPropagation s x b₁ 0)
    (hOut₂ : LongitudinalNullPropagation a₂ 0 t y)
    (hBack₂ : LongitudinalNullPropagation t y b₂ 0) :
    ((a₂ - a₁) + (b₂ - b₁)) / 2 =
      γ β * Causality.properTime (longitudinalEvent s x) (longitudinalEvent t y) := by
  have h₁ := longitudinalNull_travelTime (r := x) (by simp [abs_of_nonneg hx]) hOut₁
  have h₂ := longitudinalNull_travelTime (r := x) (by simp [abs_of_nonneg hx]) hBack₁
  have h₃ := longitudinalNull_travelTime (r := y) (by simp [abs_of_nonneg hy]) hOut₂
  have h₄ := longitudinalNull_travelTime (r := y) (by simp [abs_of_nonneg hy]) hBack₂
  rw [longitudinalProperTime ht hβ hw, mul_div_cancel₀ _ (gamma_pos hβ).ne']
  linarith

/-! ## The Schwarzschild exterior and the local record -/

open BlackHole

/-- A regular radial chart for Schwarzschild at positive radius. In ingoing
Eddington–Finkelstein coordinates the radial metric is
`−(1 − rs/r) du² + 2 du dr`, where advanced time `u` is in length units.
The outgoing branch has increasing advanced time. -/
def OutgoingRadialNull (rs : ℝ) (u r : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ z ∈ Icc a b, 0 < r z ∧ ∃ du dr : ℝ,
    HasDerivAt u du z ∧ HasDerivAt r dr z ∧ 0 < du ∧
      -(1 - rs / r z) * du ^ 2 + 2 * du * dr = 0

private theorem null_radial_slope {rs r du dr : ℝ} (hdu : 0 < du)
    (hnull : -(1 - rs / r) * du ^ 2 + 2 * du * dr = 0) :
    dr = (1 - rs / r) * du / 2 := by
  apply (mul_left_cancel₀ hdu.ne' : du * dr = du * _ → _)
  linarith only [hnull]

/-- The outgoing radial null equation preserves
`(r − rs) exp((r − u/2)/rs)` across the regular chart. -/
theorem outgoingRadialNull_invariant {rs a b : ℝ} {u r : ℝ → ℝ}
    (hrs : 0 < rs) (hab : a < b) (h : OutgoingRadialNull rs u r a b) :
    (r b - rs) * Real.exp ((r b - u b / 2) / rs) =
      (r a - rs) * Real.exp ((r a - u a / 2) / rs) := by
  let f (z : ℝ) := (r z - rs) * Real.exp ((r z - u z / 2) / rs)
  have hd : ∀ z ∈ Icc a b, HasDerivAt f 0 z := by
    intro z hz
    obtain ⟨hr, du, dr, hdu, hdr, hpos, hnull⟩ := h z hz
    have hExp := (hdr.sub (hdu.div_const 2)).div_const rs |>.exp
    have hprod := (hdr.sub_const rs).mul hExp
    convert hprod using 1
    rw [null_radial_slope hpos hnull]
    field_simp [hr.ne', hrs.ne']
    ring
  obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope f hab
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hd z ⟨hz.1.le, hz.2.le⟩).deriv, eq_comm, div_eq_zero_iff] at hslope
  exact sub_eq_zero.mp (hslope.resolve_right (sub_ne_zero.mpr hab.ne'))

/-- Any outgoing radial null ray reaching the exterior must have started
strictly outside the horizon. This includes exclusion of emission on the horizon. -/
theorem outgoingRadialNull_start_exterior {rs a b : ℝ} {u r : ℝ → ℝ}
    (hrs : 0 < rs) (hab : a < b) (h : OutgoingRadialNull rs u r a b) (hb : rs < r b) :
    rs < r a := by
  have hprod : 0 < (r a - rs) * Real.exp ((r a - u a / 2) / rs) := by
    rw [← outgoingRadialNull_invariant hrs hab h]
    exact mul_pos (sub_pos.mpr hb) (Real.exp_pos _)
  exact sub_pos.mp (pos_of_mul_pos_left hprod (Real.exp_nonneg _))

/-- Schwarzschild arrival time for a pulse emitted at radius `r` and coordinate
time `t`, received at fixed radius `R > r > rs`. -/
def outgoingArrivalTime (pc : PhysicalConstants) (rs r t R : ℝ) : ℝ :=
  t + (tortoise rs R - tortoise rs r) / pc.c

/-- In the exterior, parametrize the ray from `r` to `R > r` by its radius. Substitution of
`u = c t + r*` into the radial null equation verifies the arrival formula. -/
theorem outgoingArrivalTime_ray (pc : PhysicalConstants) {rs r R t : ℝ}
    (hrs : 0 < rs) (hr : rs < r) (_hR : r < R) :
    OutgoingRadialNull rs
      (fun ρ => pc.c * outgoingArrivalTime pc rs r t ρ + tortoise rs ρ) id r R := by
  intro ρ hρ
  have hρs : rs < ρ := hr.trans_le hρ.1
  have hfactor := one_sub_div_pos hrs hρs
  have hd : HasDerivAt (tortoise rs) (1 / (1 - rs / ρ)) ρ := by
    simpa only [redshift_sq hrs hρs.le] using hasDerivAt_tortoise hrs hρs
  have hform : (fun ρ => pc.c * outgoingArrivalTime pc rs r t ρ + tortoise rs ρ) =
      fun ρ => 2 * tortoise rs ρ + (pc.c * t - tortoise rs r) := by
    funext ρ
    unfold outgoingArrivalTime
    field_simp [pc.hc.ne']
    ring
  rw [hform]
  refine ⟨hrs.trans hρs, 2 * (1 / (1 - rs / ρ)), 1,
    (hd.const_mul 2).add_const _, hasDerivAt_id ρ, by positivity, ?_⟩
  dsimp only [id_eq]
  field_simp [hfactor.ne']
  ring

/-- The outward flight delay is the exterior tortoise integral divided by light speed. -/
theorem outgoingArrivalTime_eq_integral (pc : PhysicalConstants) {rs r R t : ℝ}
    (hrs : 0 < rs) (hr : rs < r) (hR : r ≤ R) :
    outgoingArrivalTime pc rs r t R =
      t + (∫ q in r..R, 1 / (redshift rs q) ^ 2) / pc.c := by
  rw [tortoise_integral_eq hrs hr hR, outgoingArrivalTime, tortoise, tortoise,
    Real.log_div (sub_pos.mpr (hr.trans_le hR)).ne' (sub_pos.mpr hr).ne']
  ring

/-- Along radial free fall from rest at `r₀`, set the coordinate time origin at
an intermediate radius `r₁`. Both the emission time and the outgoing light
travel delay diverge as the emission radius approaches the horizon. -/
theorem infall_arrivalTime_tendsto_atTop (pc : PhysicalConstants) {M r₁ r₀ R : ℝ}
    (hM : 0 < M) (hr₁ : schwarzschildRadius pc M < r₁) (hr₁₀ : r₁ < r₀)
    (hR : schwarzschildRadius pc M < R) :
    Tendsto (fun r => outgoingArrivalTime pc (schwarzschildRadius pc M) r
      (∫ q in r..r₁, infallCoordTimeIntegrand pc M r₀ q) R)
      (𝓝[>] (schwarzschildRadius pc M)) atTop := by
  have hrs := schwarzschildRadius_pos pc hM
  have ht := infall_coord_time_tendsto_atTop pc hM hr₁ hr₁₀
  have hf := Tendsto.const_mul_atTop (inv_pos.mpr pc.hc) (tortoise_integral_tendsto_atTop hrs hR)
  refine (ht.atTop_add_atTop hf).congr' ?_
  have hlt : ∀ᶠ r in 𝓝[>] (schwarzschildRadius pc M), r < R :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (gt_mem_nhds hR)
  filter_upwards [self_mem_nhdsWithin, hlt] with r hr hrR
  rw [outgoingArrivalTime_eq_integral pc hrs hr hrR.le, div_eq_inv_mul]

private theorem infallProperTime_continuous (pc : PhysicalConstants) (M r₀ : ℝ) :
    Continuous (infallProperTime pc M r₀) :=
  continuous_const.mul (continuous_id.add Real.continuous_sin)

/-- The horizon crossing occurs at the claimed positive finite proper time,
and the same infalling worldline has a positive proper-time interval beyond it. -/
theorem infall_horizonCrossing (pc : PhysicalConstants) {M r₀ : ℝ} (hM : 0 < M)
    (hr₀ : schwarzschildRadius pc M < r₀) :
    infallRadius r₀ (horizonCycloidAngle (schwarzschildRadius pc M) r₀) =
      schwarzschildRadius pc M ∧
    0 < horizonProperTime pc M r₀ ∧
      horizonProperTime pc M r₀ < singularityProperTime pc M r₀ :=
  ⟨infallRadius_horizon (schwarzschildRadius_pos pc hM) hr₀,
    horizonProperTime_pos_and_finite pc hM hr₀⟩

/-- Pulse index zero is the first tick, one proper period after release.
Reception requires an outgoing radial null ray from that tick to the station.
The station is at fixed radius, so reception can be tested at any choice
of advanced time origin for the emission event. -/
def ReceivedPulse (pc : PhysicalConstants) (M r₀ R period : ℝ) (n : ℕ) : Prop :=
  ∃ η ∈ Ico 0 Real.pi, infallProperTime pc M r₀ η = ((n : ℝ) + 1) * period ∧
    ∀ uEmit : ℝ, ∃ (u r : ℝ → ℝ) (a b : ℝ), a < b ∧
      OutgoingRadialNull (schwarzschildRadius pc M) u r a b ∧
      u a = uEmit ∧ r a = infallRadius r₀ η ∧ r b = R

/-- For a station beyond the release radius, the received pulse indices are
exactly the ticks strictly before crossing. -/
theorem receivedPulse_iff (pc : PhysicalConstants) {M r₀ R period : ℝ}
    (hM : 0 < M) (hr₀ : schwarzschildRadius pc M < r₀) (hR : r₀ < R)
    (hp : 0 < period) (n : ℕ) :
    ReceivedPulse pc M r₀ R period n ↔ ((n : ℝ) + 1) * period < horizonProperTime pc M r₀ := by
  let rs := schwarzschildRadius pc M
  let ηH := horizonCycloidAngle rs r₀
  have hrs : 0 < rs := schwarzschildRadius_pos pc hM
  have hr₀pos := hrs.trans hr₀
  have hηH := horizonCycloidAngle_mem_Ioo hrs hr₀
  have hηH' : ηH ∈ Icc 0 Real.pi := ⟨hηH.1.le, hηH.2.le⟩
  have hcross : infallRadius r₀ ηH = rs := infallRadius_horizon hrs hr₀
  have hanti := infallRadius_strictAntiOn hr₀pos
  have hmono := infallProperTime_strictMonoOn pc hM hr₀pos
  constructor
  · rintro ⟨η, hη, hτ, hreceive⟩
    obtain ⟨u, r, a, b, hab, hray, _, hra, hrb⟩ := hreceive 0
    have hstart : rs < infallRadius r₀ η := by
      rw [← hra]
      exact outgoingRadialNull_start_exterior hrs hab hray (hrb ▸ hr₀.trans hR)
    have hbefore : η < ηH := by
      by_contra! hle
      exact (not_le_of_gt hstart) (hcross ▸ hanti.antitoneOn hηH' ⟨hη.1, hη.2.le⟩ hle)
    rw [← hτ]
    exact hmono ⟨hη.1, hη.2.le⟩ hηH' hbefore
  · intro hbefore
    have himage : infallProperTime pc M r₀ '' Ioo 0 ηH = Ioo 0 (horizonProperTime pc M r₀) := by
      rw [(infallProperTime_continuous pc M r₀).continuousOn.image_Ioo_of_strictMonoOn
        hηH.1.le (hmono.mono (Icc_subset_Icc_right hηH.2.le)), infallProperTime_zero]
      rfl
    obtain ⟨η, hη, hτ⟩ := himage.symm ▸
      (show ((n : ℝ) + 1) * period ∈ Ioo 0 (horizonProperTime pc M r₀) from
        ⟨by positivity, hbefore⟩)
    have hη' : η ∈ Icc 0 Real.pi := ⟨hη.1.le, (hη.2.trans hηH.2).le⟩
    have hstart : rs < infallRadius r₀ η := hcross ▸ hanti hη' hηH' hη.2
    have hend : infallRadius r₀ η < R := by
      have hle := hanti.antitoneOn ⟨le_rfl, Real.pi_pos.le⟩ hη' hη.1.le
      rw [infallRadius_zero] at hle
      exact hle.trans_lt hR
    refine ⟨η, ⟨hη.1.le, hη.2.trans hηH.2⟩, hτ, fun uEmit => ?_⟩
    let t := (uEmit - tortoise rs (infallRadius r₀ η)) / pc.c
    refine ⟨_, id, infallRadius r₀ η, R, hend, outgoingArrivalTime_ray pc (t := t) hrs hstart hend,
      ?_, rfl, rfl⟩
    dsimp [outgoingArrivalTime, t]
    field_simp [pc.hc.ne']
    ring

/-- A positive proper period yields a finite exterior pulse record. -/
theorem receivedPulses_finite (pc : PhysicalConstants) {M r₀ R period : ℝ}
    (hM : 0 < M) (hr₀ : schwarzschildRadius pc M < r₀) (hR : r₀ < R)
    (hp : 0 < period) : {n | ReceivedPulse pc M r₀ R period n}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (horizonProperTime pc M r₀ / period)
  refine (finite_lt_nat N).subset ?_
  intro n hn
  have h := (div_lt_div_iff_of_pos_right hp).mpr ((receivedPulse_iff pc hM hr₀ hR hp n).mp hn)
  rw [mul_div_cancel_right₀ _ hp.ne'] at h
  exact_mod_cast (show (n : ℝ) < N by linarith [h.trans hN])

/-- An equally spaced pulse whose proper time lies between horizon crossing
and the singularity has a local emission event strictly inside the horizon. -/
theorem infall_localPulse_after_crossing (pc : PhysicalConstants) {M r₀ period : ℝ}
    (hM : 0 < M) (hr₀ : schwarzschildRadius pc M < r₀) {n : ℕ}
    (hafter : horizonProperTime pc M r₀ < ((n : ℝ) + 1) * period)
    (hbefore : ((n : ℝ) + 1) * period < singularityProperTime pc M r₀) :
    ∃ η ∈ Ioo (horizonCycloidAngle (schwarzschildRadius pc M) r₀) Real.pi,
      infallProperTime pc M r₀ η = ((n : ℝ) + 1) * period ∧
      0 < infallRadius r₀ η ∧ infallRadius r₀ η < schwarzschildRadius pc M := by
  have hrs := schwarzschildRadius_pos pc hM
  have hr₀pos := hrs.trans hr₀
  let ηH := horizonCycloidAngle (schwarzschildRadius pc M) r₀
  have hηH := horizonCycloidAngle_mem_Ioo hrs hr₀
  have himage : infallProperTime pc M r₀ '' Ioo ηH Real.pi =
      Ioo (horizonProperTime pc M r₀) (singularityProperTime pc M r₀) := by
    rw [(infallProperTime_continuous pc M r₀).continuousOn.image_Ioo_of_strictMonoOn hηH.2.le
      ((infallProperTime_strictMonoOn pc hM hr₀pos).mono (Icc_subset_Icc_left hηH.1.le)),
      infallProperTime_pi pc hM hr₀pos]
    rfl
  obtain ⟨η, hη, hτ⟩ := himage.symm ▸
    (show ((n : ℝ) + 1) * period ∈
        Ioo (horizonProperTime pc M r₀) (singularityProperTime pc M r₀) from ⟨hafter, hbefore⟩)
  have hη' : η ∈ Icc 0 Real.pi := ⟨(hηH.1.trans hη.1).le, hη.2.le⟩
  have hanti := infallRadius_strictAntiOn hr₀pos
  refine ⟨η, hη, hτ, ?_, ?_⟩
  · rw [← infallRadius_pi r₀]
    exact hanti hη' ⟨Real.pi_pos.le, le_rfl⟩ hη.2
  · rw [← infallRadius_horizon hrs hr₀]
    exact hanti ⟨hηH.1.le, hηH.2.le⟩ hη' hη.1

/-- If the period is shorter than the remaining proper time, at least one
more local pulse is emitted strictly after crossing. -/
theorem infall_localPulses_continue (pc : PhysicalConstants) {M r₀ period : ℝ}
    (hM : 0 < M) (hr₀ : schwarzschildRadius pc M < r₀) (hp : 0 < period)
    (hshort : period < singularityProperTime pc M r₀ - horizonProperTime pc M r₀) :
    ∃ (n : ℕ) (η : ℝ), η ∈ Ioo (horizonCycloidAngle (schwarzschildRadius pc M) r₀) Real.pi ∧
      infallProperTime pc M r₀ η = ((n : ℝ) + 1) * period ∧
      0 < infallRadius r₀ η ∧ infallRadius r₀ η < schwarzschildRadius pc M := by
  let T := horizonProperTime pc M r₀
  have hT := (horizonProperTime_pos_and_finite pc hM hr₀).1
  let n := ⌊T / period⌋₊
  have hafter : T < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (T / period))
  have hle : (n : ℝ) * period ≤ T :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hT.le hp.le))
  have hbefore : ((n : ℝ) + 1) * period < singularityProperTime pc M r₀ := by
    rw [add_mul, one_mul]
    linarith
  obtain ⟨η, hη, hτ, hrad, hinterior⟩ :=
    infall_localPulse_after_crossing pc hM hr₀ hafter hbefore
  exact ⟨n, η, hη, hτ, hrad, hinterior⟩

/-- The arrival-time limit also holds along the cycloid of emission events,
whose parameter increases with the infaller's proper time. -/
theorem infall_arrivalTime_along_worldline_tendsto_atTop (pc : PhysicalConstants)
    {M r₁ r₀ R : ℝ} (hM : 0 < M) (hr₁ : schwarzschildRadius pc M < r₁)
    (hr₁₀ : r₁ < r₀) (hR : schwarzschildRadius pc M < R) :
    Tendsto (fun η => outgoingArrivalTime pc (schwarzschildRadius pc M) (infallRadius r₀ η)
      (∫ q in infallRadius r₀ η..r₁, infallCoordTimeIntegrand pc M r₀ q) R)
      (𝓝[<] (horizonCycloidAngle (schwarzschildRadius pc M) r₀)) atTop := by
  have hrs := schwarzschildRadius_pos pc hM
  have hr₀ := hr₁.trans hr₁₀
  let ηH := horizonCycloidAngle (schwarzschildRadius pc M) r₀
  have hηH := horizonCycloidAngle_mem_Ioo hrs hr₀
  have hcross : infallRadius r₀ ηH = schwarzschildRadius pc M := infallRadius_horizon hrs hr₀
  have hcont : Continuous (infallRadius r₀) :=
    continuous_const.mul (continuous_const.add Real.continuous_cos)
  have hlim : Tendsto (infallRadius r₀) (𝓝[<] ηH) (𝓝[>] (schwarzschildRadius pc M)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← hcross]
      exact (hcont.tendsto ηH).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hηH.1] with η hη
      rw [mem_Ioi, ← hcross]
      exact infallRadius_strictAntiOn (hrs.trans hr₀)
        ⟨hη.1.le, (hη.2.trans hηH.2).le⟩ ⟨hηH.1.le, hηH.2.le⟩ hη.2
  exact (infall_arrivalTime_tendsto_atTop pc hM hr₁ hr₁₀ hR).comp hlim

end

end Unification.ClockComparison

#print axioms Unification.ClockComparison.lightClock_roundTrip
#print axioms Unification.ClockComparison.properTime_eq_coordinateTime_div_gamma
#print axioms Unification.ClockComparison.inertialTicks_properTime
#print axioms Unification.ClockComparison.longitudinalDoppler_frequency
#print axioms Unification.ClockComparison.longitudinalDoppler_approach
#print axioms Unification.ClockComparison.longitudinalDoppler_red_blue
#print axioms Unification.ClockComparison.longitudinalDoppler_ne_gamma
#print axioms Unification.ClockComparison.gamma_abs
#print axioms Unification.ClockComparison.longitudinalPeriodRatio_average
#print axioms Unification.ClockComparison.roundTrip_midpoint_dilation
#print axioms Unification.ClockComparison.outgoingRadialNull_start_exterior
#print axioms Unification.ClockComparison.infall_horizonCrossing
#print axioms Unification.ClockComparison.receivedPulse_iff
#print axioms Unification.ClockComparison.receivedPulses_finite
#print axioms Unification.ClockComparison.infall_localPulses_continue
#print axioms Unification.ClockComparison.infall_arrivalTime_along_worldline_tendsto_atTop
