import Unification.BlackHole
import Unification.KerrNewman
import Unification.MetatimeClock
import Unification.Unruh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gravity's own record

The reading is Ian Todd's (4 December 2026): "Gravity is upstream of measurement." and
"The only time gravity can measure anything is at the event horizon."

The model assigns the area-based cap `A / (4 ħ G)`. With Jacobson's `G`, that formula
gives `η A` (`recordCap_newtonG`). Its use as a bound for the record of a measurer's
horizon is a model assumption.

* A **measurer's horizon** is a local Rindler horizon (`MeasurerHorizon`). It carries a
  boost `κ` and therefore an observer-dependent Unruh temperature. Its record is a named
  input below the cap. A boost rescales its temperature and leaves its record alone.
* A **Schwarzschild event horizon** (`EventHorizon`) carries `A = 16 π G² M² / c⁴` and the
  standard asymptotically normalized `κ = c⁴ / (4 G M)`, both fixed by `M` for given
  constants. Its entropy in nats equals its area-based cap by a computation from
  `BlackHole.bhEntropy`.

The link to the clock (`clock_diverges_where_record_saturates`): along
`MetatimeClock.RadialInfall` the external time diverges while the radius tends to `2 M`,
the unique radius whose sphere cap matches the hole's fixed entropy in nats.

The rest is named input with small consequences: perfect absorption and the greybody
filter, classical extraction against Hawking's area theorem, Hawking evaporation with the
graviton as one channel of Page's split, the lifetime under `dM/dt = −α/M²`, and the
exponent arithmetic of the `D`-dimensional lead.

**What is input, and what is not formalised.** Event horizons are global: an event horizon
is the boundary of the causal past of future null infinity, defined by the whole future of
the spacetime. That definition is not formalised here. `EventHorizon` is the Schwarzschild
horizon of a mass parameter `M`, and `KerrNewman.AreaLawTransition` takes the area theorem
as a hypothesis.
Jacobson's result is his (1995, `Unification.Jacobson`); the entropy, temperature and area
are Bekenstein's and Hawking's (`Unification.BlackHole`).
-/

namespace Unification.GravityRecord

open Filter Set Topology MeasureTheory
open Unification.BlackHole Unification.MetatimeClock Unification.Unruh

noncomputable section

/-! ### 1. The record cap -/

/-- The model's area-based cap in nats, `A / (4 ħ G)`. -/
def recordCap (ħ G A : ℝ) : ℝ := A / (4 * ħ * G)

theorem recordCap_pos (ħ G A : ℝ) (hħ : 0 < ħ) (hG : 0 < G) (hA : 0 < A) :
    0 < recordCap ħ G A := by
  unfold recordCap
  positivity

theorem recordCap_one_one (A : ℝ) : recordCap 1 1 A = A / 4 := by
  unfold recordCap
  ring

/-- At `G = Jacobson.newtonG ħ η = 1 / (4 ħ η)`, the cap formula gives `η A`. -/
theorem recordCap_newtonG (ħ η A : ℝ) (hħ : 0 < ħ) (hη : 0 < η) :
    recordCap ħ (Jacobson.newtonG ħ η) A = η * A := by
  unfold recordCap Jacobson.newtonG
  field_simp [ne_of_gt hħ, ne_of_gt hη]

/-- In `BlackHole`'s units the Newton constant of `Jacobson.newtonG` is `G / c³`, and the
cap is `A c³ / (4 G ħ)` nats, which is Jacobson's `η A` (`BlackHole.jacobsonEta`). With
`c = 1` it is `A / (4 ħ G)`. -/
theorem recordCap_blackHole (pc : PhysicalConstants) (A : ℝ) :
    recordCap pc.ħ (pc.G / pc.c ^ 3) A = jacobsonEta pc * A := by
  unfold recordCap jacobsonEta
  field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne']

/-- A larger surface has a larger cap: the cap determines the area. -/
theorem recordCap_inj {ħ g A₁ A₂ : ℝ} (h : 0 < 4 * ħ * g) :
    recordCap ħ g A₁ = recordCap ħ g A₂ ↔ A₁ = A₂ := by
  have h0 : (4 * ħ * g)⁻¹ ≠ 0 := by positivity
  unfold recordCap
  rw [div_eq_mul_inv, div_eq_mul_inv]
  constructor
  · intro h'
    exact mul_right_cancel₀ h0 h'
  · intro h'
    rw [h']

/-- **The event horizon's entropy is its record cap.** This is a computation from
`BlackHole.bhEntropy_eq_area` and `BlackHole.horizonArea_eq`, not a definition. -/
theorem bhEntropy_eq_recordCap (pc : PhysicalConstants) (M : ℝ) :
    bhEntropy pc M = pc.kB * recordCap pc.ħ (pc.G / pc.c ^ 3) (horizonArea pc M) := by
  rw [bhEntropy_eq_area, horizonArea_eq]
  unfold recordCap
  field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne']

/-- The same saturation in bits. -/
theorem bhBits_eq_recordCap (pc : PhysicalConstants) (M : ℝ) :
    bhBits pc M = recordCap pc.ħ (pc.G / pc.c ^ 3) (horizonArea pc M) / Real.log 2 := by
  rw [bhBits_eq_area, recordCap_blackHole]
  unfold jacobsonEta
  field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne', ne_of_gt (Real.log_pos one_lt_two)]

theorem recordCap_eq_entropy_div (pc : PhysicalConstants) (M : ℝ) :
    recordCap pc.ħ (pc.G / pc.c ^ 3) (horizonArea pc M) = bhEntropy pc M / pc.kB := by
  rw [eq_div_iff (ne_of_gt pc.hkB), bhEntropy_eq_recordCap, mul_comm]

/-- With `c = 1` the cap is `A / (4 ħ G)` and the horizon saturates it. -/
theorem bhEntropy_eq_recordCap_c_eq_one (pc : PhysicalConstants) (hc1 : pc.c = 1) (M : ℝ) :
    bhEntropy pc M = pc.kB * recordCap pc.ħ pc.G (horizonArea pc M) := by
  rw [bhEntropy_eq_recordCap]
  congr 2
  simp only [hc1, one_pow, div_one]

/-! ### 2. Two kinds of horizon -/

/-- A measurer's horizon: a local Rindler horizon. It carries a boost `κ`, hence an
observer-dependent Unruh temperature. Its record is a named input below the cap. -/
structure MeasurerHorizon where
  /-- Reduced Planck constant `ħ > 0`. -/
  ħ : ℝ
  ħ_pos : 0 < ħ
  /-- Newton's constant `G > 0`. -/
  G : ℝ
  G_pos : 0 < G
  /-- Boost parameter `κ > 0` of the local Rindler horizon. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- Area `A > 0` of a cross-section. -/
  A : ℝ
  A_pos : 0 < A
  /-- The record on the horizon, in nats. A named input. -/
  record : ℝ
  record_nonneg : 0 ≤ record
  /-- An assumed bound on this model's record, motivated by Bousso's conjecture. The
  conjecture bounds entropy on a light sheet generated by surface-orthogonal null
  geodesics with nonpositive expansion. This model assumes the inequality directly.
  [Bousso, JHEP 07 (1999) 004](https://arxiv.org/abs/hep-th/9905177). -/
  record_le_cap : record ≤ recordCap ħ G A

namespace MeasurerHorizon

/-- Unruh temperature of the boost (`Unification.Unruh.unruhTemperature`, `k_B = 1`). -/
def temperature (H : MeasurerHorizon) : ℝ := unruhTemperature H.ħ H.κ

theorem temperature_pos (H : MeasurerHorizon) : 0 < temperature H := by
  unfold temperature unruhTemperature
  have := H.ħ_pos
  have := H.κ_pos
  positivity

/-- The same horizon under a rescaling of its boost, `κ ↦ λ κ`. The area and the record
do not move. -/
def boosted (H : MeasurerHorizon) (scale : ℝ) (hscale : 0 < scale) : MeasurerHorizon where
  ħ := H.ħ
  ħ_pos := H.ħ_pos
  G := H.G
  G_pos := H.G_pos
  κ := scale * H.κ
  κ_pos := mul_pos hscale H.κ_pos
  A := H.A
  A_pos := H.A_pos
  record := H.record
  record_nonneg := H.record_nonneg
  record_le_cap := H.record_le_cap

theorem boosted_record (H : MeasurerHorizon) {scale : ℝ} (hscale : 0 < scale) :
    (H.boosted scale hscale).record = H.record := rfl

theorem boosted_record_le_cap (H : MeasurerHorizon) {scale : ℝ} (hscale : 0 < scale) :
    (H.boosted scale hscale).record ≤
      recordCap (H.boosted scale hscale).ħ (H.boosted scale hscale).G (H.boosted scale hscale).A :=
  H.record_le_cap

/-- **A boost changes the measurer's temperature**, by the same factor. -/
theorem temperature_boosted (H : MeasurerHorizon) {scale : ℝ} (hscale : 0 < scale) :
    (H.boosted scale hscale).temperature = scale * temperature H := by
  unfold temperature boosted unruhTemperature
  ring

theorem temperature_boosted_ne (H : MeasurerHorizon) {scale : ℝ} (hscale : 0 < scale) (hscale1 : scale ≠ 1) :
    (H.boosted scale hscale).temperature ≠ temperature H := by
  rw [temperature_boosted H hscale]
  intro h
  exact hscale1 (mul_right_cancel₀ (temperature_pos H).ne' (by linarith))

theorem cap_denominator_pos (H : MeasurerHorizon) : 0 < 4 * H.ħ * H.G := by
  have := H.ħ_pos
  have := H.G_pos
  positivity

/-- **Only saturation gives equality.** The record equals the cap exactly when the area is
the area that record needs, `A = 4 ħ G · record`. -/
theorem saturated_iff (H : MeasurerHorizon) :
    H.record = recordCap H.ħ H.G H.A ↔ 4 * H.ħ * H.G * H.record = H.A := by
  rw [show recordCap H.ħ H.G H.A = H.A / (4 * H.ħ * H.G) from rfl,
    eq_div_iff (H.cap_denominator_pos).ne']
  constructor <;> intro h <;> nlinarith [h]

theorem record_eq_cap_of_area_eq (H : MeasurerHorizon) (h : H.A = 4 * H.ħ * H.G * H.record) :
    H.record = recordCap H.ħ H.G H.A :=
  (H.saturated_iff).mpr (by linarith [h])

/-- A surface with room to spare is not saturated. -/
theorem record_ne_cap_of_area_gt (H : MeasurerHorizon) (h : 4 * H.ħ * H.G * H.record < H.A) :
    H.record ≠ recordCap H.ħ H.G H.A := by
  intro he
  linarith [H.saturated_iff.mp he]

end MeasurerHorizon

/-- Surface gravity of the Schwarzschild event horizon of mass `M`: `κ = c⁴ / (4 G M)`. -/
def eventKappa (pc : PhysicalConstants) (M : ℝ) : ℝ := pc.c ^ 4 / (4 * pc.G * M)

theorem eventKappa_pos (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    0 < eventKappa pc M := by
  unfold eventKappa
  have := pc.hG
  have := pc.hc
  positivity

/-- `κ = c² / (2 r_s)`. -/
theorem eventKappa_eq (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    eventKappa pc M = pc.c ^ 2 / (2 * schwarzschildRadius pc M) := by
  unfold eventKappa schwarzschildRadius
  field_simp [pc.hG.ne', pc.hc.ne']
  ring

/-- In natural units the event horizon's `κ` is `1 / (4 M)`, the `surfaceGravity` of the
`MetatimeClock.RadialInfall` clock. -/
theorem eventKappa_natural {M : ℝ} :
    eventKappa naturalUnits M = surfaceGravity M := by
  simp [eventKappa, naturalUnits, surfaceGravity]

/-- The Unruh temperature of the event horizon's own `κ` is the Hawking temperature
(Hawking 1975). With `c` restored, the boost passed to `unruhTemperature` is `κ / c`, as in
`MeasuredSpacetime.Measurer.boost`. -/
theorem unruh_eventKappa (pc : PhysicalConstants) (M : ℝ) :
    unruhTemperature pc.ħ (eventKappa pc M / pc.c) = pc.kB * hawkingTemp pc M := by
  unfold unruhTemperature eventKappa hawkingTemp
  field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne', ne_of_gt pc.hkB, Real.pi_pos.ne']
  ring

/-- An event horizon of a Schwarzschild black hole of mass `M > 0`. For fixed physical
constants, its area, entropy and standard asymptotically normalized `κ` are functions
of `M`. The model uses that normalization in `eventKappa`.

An event horizon is global: the boundary of the causal past of future null infinity,
defined by the whole future of the spacetime. That definition is not formalised here. This
is the Schwarzschild exterior's horizon, as a mass parameter and the constants. -/
structure EventHorizon where
  pc : PhysicalConstants
  M : ℝ
  M_pos : 0 < M

namespace EventHorizon

/-- Surface gravity `κ = c⁴ / (4 G M)`. -/
def kappa (E : EventHorizon) : ℝ := eventKappa E.pc E.M
/-- The boost passed to `unruhTemperature`, `κ / c`. -/
def boost (E : EventHorizon) : ℝ := E.kappa / E.pc.c
/-- Horizon area. -/
def area (E : EventHorizon) : ℝ := horizonArea E.pc E.M
/-- Bekenstein–Hawking entropy. -/
def entropy (E : EventHorizon) : ℝ := bhEntropy E.pc E.M
/-- The record cap of the horizon area. -/
def cap (E : EventHorizon) : ℝ := recordCap E.pc.ħ (E.pc.G / E.pc.c ^ 3) (area E)
/-- Temperature of the horizon's own boost. -/
def temperature (E : EventHorizon) : ℝ := unruhTemperature E.pc.ħ (boost E)

theorem kappa_eq (E : EventHorizon) : kappa E = E.pc.c ^ 4 / (4 * E.pc.G * E.M) := rfl

theorem area_eq (E : EventHorizon) :
    area E = 16 * Real.pi * E.pc.G ^ 2 * E.M ^ 2 / E.pc.c ^ 4 := horizonArea_eq _ _

theorem entropy_eq (E : EventHorizon) :
    entropy E = 4 * Real.pi * E.pc.G * E.M ^ 2 * E.pc.kB / (E.pc.ħ * E.pc.c) := rfl

theorem temperature_eq (E : EventHorizon) : temperature E = E.pc.kB * hawkingTemp E.pc E.M :=
  unruh_eventKappa _ _

/-- In natural units the event horizon's boost is the `surfaceGravity` of the
`MetatimeClock.RadialInfall` clock. -/
theorem boost_natural {M : ℝ} (hM : 0 < M) :
    (EventHorizon.mk naturalUnits M hM).boost = surfaceGravity M := by
  rw [EventHorizon.boost, EventHorizon.kappa, eventKappa_natural]
  simp [naturalUnits]

/-- Rescaling leaves the numerical value of `κ` unchanged exactly when `λ = 1`, by
cancellation of the positive `κ`. The same cancellation applies to a measurer's `κ`. -/
theorem kappa_rescale_iff (E : EventHorizon) {scale : ℝ} : scale * kappa E = kappa E ↔ scale = 1 := by
  have hκ := eventKappa_pos E.pc E.M_pos
  constructor
  · intro h
    exact mul_right_cancel₀ hκ.ne'
      (show scale * kappa E = 1 * kappa E by rw [one_mul]; exact h)
  · intro h
    rw [h, one_mul]

/-- **Saturation.** The event horizon's entropy is its record cap, by computation from
`bhEntropy`. -/
theorem entropy_eq_cap (E : EventHorizon) : entropy E = E.pc.kB * cap E :=
  bhEntropy_eq_recordCap _ _

/-- Gravity's own record, in nats, fills the cap. -/
theorem record_eq_cap (E : EventHorizon) : entropy E / E.pc.kB = cap E := by
  rw [div_eq_iff (ne_of_gt E.pc.hkB), entropy_eq_cap]
  ring

/-- An event horizon read as a horizon with a boost. Its record is exactly the cap. -/
def asMeasurer (E : EventHorizon) : MeasurerHorizon where
  ħ := E.pc.ħ
  ħ_pos := E.pc.hħ
  G := E.pc.G / E.pc.c ^ 3
  G_pos := by
    have := E.pc.hG
    have := E.pc.hc
    positivity
  κ := boost E
  κ_pos := by
    have := E.pc.hc
    exact div_pos (eventKappa_pos E.pc E.M_pos) this
  A := area E
  A_pos := horizonArea_pos E.pc E.M_pos
  record := entropy E / E.pc.kB
  record_nonneg := div_nonneg (bhEntropy_pos E.pc E.M_pos).le E.pc.hkB.le
  record_le_cap := (record_eq_cap E).le

theorem asMeasurer_saturates (E : EventHorizon) :
    (asMeasurer E).record = recordCap (asMeasurer E).ħ (asMeasurer E).G (asMeasurer E).A :=
  record_eq_cap E

/-- The event horizon's temperature is the Hawking temperature: no free parameter. -/
theorem asMeasurer_temperature (E : EventHorizon) :
    (asMeasurer E).temperature = E.pc.kB * hawkingTemp E.pc E.M :=
  temperature_eq E

end EventHorizon

/-- Area of the sphere of radius `r` about the hole. -/
def sphereArea (r : ℝ) : ℝ := 4 * Real.pi * r ^ 2

theorem continuous_sphereArea : Continuous sphereArea := by
  unfold sphereArea
  fun_prop

/-- Holding the hole's entropy `S(M)` fixed, the sphere cap in entropy units matches it
at exactly one positive radius, `r = r_s`. -/
theorem sphere_saturates_iff (pc : PhysicalConstants) {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    bhEntropy pc M = pc.kB * recordCap pc.ħ (pc.G / pc.c ^ 3) (sphereArea r) ↔
      r = schwarzschildRadius pc M := by
  have hrs := schwarzschildRadius_pos pc hM
  rw [bhEntropy_eq_recordCap]
  have hd : 0 < 4 * pc.ħ * (pc.G / pc.c ^ 3) := by
    have := pc.hG
    have := pc.hc
    have := pc.hħ
    positivity
  have h1 : recordCap pc.ħ (pc.G / pc.c ^ 3) (horizonArea pc M) =
        recordCap pc.ħ (pc.G / pc.c ^ 3) (sphereArea r) ↔ horizonArea pc M = sphereArea r :=
    recordCap_inj hd
  constructor
  · intro h
    have h' := h1.mp (mul_left_cancel₀ (ne_of_gt pc.hkB) h)
    unfold horizonArea sphereArea at h'
    have hsq := mul_left_cancel₀ (by positivity : (4 : ℝ) * Real.pi ≠ 0) h'
    have hz : (schwarzschildRadius pc M - r) * (schwarzschildRadius pc M + r) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hz with h'' | h''
    · linarith
    · linarith
  · intro h
    subst h
    simp [sphereArea, horizonArea]

/-- In natural units the sphere cap matches the hole's fixed entropy at `r = 2 M`. -/
theorem sphere_saturates_iff_natural {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    bhEntropy naturalUnits M =
        naturalUnits.kB * recordCap naturalUnits.ħ (naturalUnits.G / naturalUnits.c ^ 3)
          (sphereArea r) ↔
      r = 2 * M := by
  rw [sphere_saturates_iff naturalUnits hM hr, schwarzschildRadius_natural]

/-! ### 3. The clock -/

/-- External time along the radial infall diverges as the horizon is approached. This
follows from `RadialInfall.coordinateTime_properTime_bigO`:
`t = −(1/(2κ)) log(T★ − τ) + O(1)`. -/
theorem RadialInfall.coordinateTime_tendsto_atTop (I : RadialInfall) :
    Tendsto I.tCoord (𝓝[<] I.Tstar) atTop := by
  obtain ⟨B, τ1, hτ1a, hτ1T, hB⟩ := I.coordinateTime_properTime_bigO
  have hc : 0 < 1 / (2 * surfaceGravity I.M) := by
    have := surfaceGravity_pos I.M_pos
    positivity
  have hlog : Tendsto (fun τ => Real.log (I.Tstar - τ)) (𝓝[<] I.Tstar) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_remaining_nhdsLT (T := I.Tstar))
  have hneg : Tendsto (fun τ => -Real.log (I.Tstar - τ)) (𝓝[<] I.Tstar) atTop :=
    tendsto_neg_atBot_atTop.comp hlog
  have hlow : Tendsto (fun τ =>
      (1 / (2 * surfaceGravity I.M)) * -Real.log (I.Tstar - τ) + -B)
      (𝓝[<] I.Tstar) atTop :=
    (Tendsto.const_mul_atTop hc hneg).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[<] I.Tstar) ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT hτ1T] with τ hτ
  have h := abs_le.mp (hB τ hτ.1 hτ.2)
  linarith

/-- Along a `MetatimeClock.RadialInfall` in natural units, as proper time `τ → T★⁻`:

1. external time `tCoord τ → +∞` (`RadialInfall.coordinateTime_tendsto_atTop`);
2. the radius tends to `2 M` (`RadialInfall.r_lim`);
3. the area of the sphere through the infaller tends to the horizon area;
4. `2 M` is the unique positive radius whose sphere cap matches the hole's fixed entropy
   (`sphere_saturates_iff_natural`). -/
theorem clock_diverges_where_record_saturates (I : RadialInfall) :
    Tendsto I.tCoord (𝓝[<] I.Tstar) atTop ∧
    Tendsto I.r (𝓝[<] I.Tstar) (𝓝 (2 * I.M)) ∧
    Tendsto (fun τ => sphereArea (I.r τ)) (𝓝[<] I.Tstar)
      (𝓝 (horizonArea naturalUnits I.M)) ∧
    ∀ r : ℝ, 0 < r →
      (bhEntropy naturalUnits I.M =
          naturalUnits.kB * recordCap naturalUnits.ħ (naturalUnits.G / naturalUnits.c ^ 3)
            (sphereArea r) ↔
        r = 2 * I.M) := by
  refine ⟨RadialInfall.coordinateTime_tendsto_atTop I, I.r_lim, ?_,
    fun r hr => sphere_saturates_iff_natural I.M_pos hr⟩
  have h : Tendsto (fun τ => sphereArea (I.r τ)) (𝓝[<] I.Tstar) (𝓝 (sphereArea (2 * I.M))) :=
    (continuous_sphereArea.tendsto _).comp I.r_lim
  have harea : sphereArea (2 * I.M) = horizonArea naturalUnits I.M := by
    rw [horizonArea_natural]
    unfold sphereArea
    ring
  rw [harea] at h
  exact h

/-! ### 4. Absorption -/

/-- A perfect absorber. Everything that reaches it is absorbed. The model leaves which
waves reach the surface to the predicate `reaches`. -/
structure PerfectAbsorber (Wave : Type*) where
  /-- The wave reaches the surface. -/
  reaches : Wave → Prop
  /-- The wave is absorbed. -/
  absorbed : Wave → Prop
  /-- Perfect absorption: what reaches the surface is taken in. -/
  absorbs : ∀ w, reaches w → absorbed w

/-- Nothing that reaches a perfect absorber is reflected. -/
theorem PerfectAbsorber.no_reflection {Wave : Type*} (X : PerfectAbsorber Wave)
    (reflected : Wave → Prop) (hdisjoint : ∀ w, reflected w → ¬ X.absorbed w) :
    ∀ w, X.reaches w → ¬ reflected w :=
  fun w hw hr => hdisjoint w hr (X.absorbs w hw)

/-- The greybody filter of a Schwarzschild horizon, as a named input. `γ x` is the
absorption probability (greybody factor) of a mode with `x = ω r_s`.

Input: at low frequency the wave mostly scatters off the potential barrier. Sources:
Don N. Page, "Particle emission rates from a black hole. I. Massless particles from a
nonrotating hole", Phys. Rev. D 13, 198 (1976),
[doi:10.1103/PhysRevD.13.198](https://doi.org/10.1103/PhysRevD.13.198) (identifier
resolved on Crossref and the abstract read on 4 December 2026; body not opened);
W. G. Unruh, "Notes on black-hole evaporation", Phys. Rev. D 14, 870 (1976),
[doi:10.1103/PhysRevD.14.870](https://doi.org/10.1103/PhysRevD.14.870) (identifier resolved
on Crossref the same day; not opened); Panagiota Kanti, "Black Holes at the LHC", Lecture
Notes in Physics 769, 387 (2009), [arXiv:0802.2218](https://arxiv.org/abs/0802.2218),
[doi:10.1007/978-3-540-88460-6_10](https://doi.org/10.1007/978-3-540-88460-6_10) (text
read: the barrier reflects some modes and transmits others, and the zero-frequency
absorption probability vanishes in the flat limit).

No claim of equal coupling at all wavelengths is made: `not_uniform_coupling` is the
opposite. -/
structure GreybodyFilter where
  /-- Schwarzschild radius `r_s > 0`. -/
  rs : ℝ
  rs_pos : 0 < rs
  /-- Absorption probability `γ x ∈ [0, 1]` of a mode with `x = ω r_s`. -/
  γ : ℝ → ℝ
  γ_nonneg : ∀ x, 0 ≤ γ x
  γ_le_one : ∀ x, γ x ≤ 1
  /-- Low-frequency limit: the absorption probability tends to `0` as `ω r_s → 0`. -/
  low_frequency : Tendsto γ (𝓝[>] 0) (𝓝 0)

theorem GreybodyFilter.eventually_lt (F : GreybodyFilter) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), F.γ x < ε :=
  F.low_frequency (Iio_mem_nhds hε)

/-- **Long waves mostly scatter.** With `x = ω r_s = 2 π r_s / λ`, the absorption
probability of a wave of wavelength `λ` tends to `0` as `λ → +∞`. -/
theorem GreybodyFilter.long_wavelength_tendsto (F : GreybodyFilter) :
    Tendsto (fun L => F.γ (2 * Real.pi * F.rs / L)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun L : ℝ => 2 * Real.pi * F.rs / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hpos : Tendsto (fun L : ℝ => 2 * Real.pi * F.rs / L) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have := F.rs_pos
    exact Set.mem_Ioi.mpr (div_pos (by positivity) hL)
  exact F.low_frequency.comp hpos

/-- **No wavelength-independent coupling.** A filter whose absorption probability is one
positive constant at every frequency contradicts the low-frequency limit. The coupling
either vanishes or depends on wavelength. -/
theorem GreybodyFilter.not_uniform_coupling (F : GreybodyFilter) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ x : ℝ, 0 < x → F.γ x = c := by
  intro h
  have heq : F.γ =ᶠ[𝓝[>] (0 : ℝ)] fun _ => c := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h x hx
  have hconst : Tendsto F.γ (𝓝[>] (0 : ℝ)) (𝓝 c) := tendsto_const_nhds.congr' heq.symm
  linarith [tendsto_nhds_unique F.low_frequency hconst]

/-! ### 5. Leaving -/

/-- A wave scattered by the hole. -/
structure Scattering where
  /-- Energy of the incoming wave. -/
  incoming : ℝ
  /-- Energy of the outgoing wave. -/
  outgoing : ℝ
  incoming_pos : 0 < incoming

/-- Superradiance in the energy ledger: the wave leaves with more energy than it arrived
with. For amplification by a rotating black hole, see
[Starobinsky, Sov. Phys. JETP 37, 28 (1973)](https://jetp.ras.ru/cgi-bin/e/index/e/37/1/p28?a=list). -/
def IsSuperradiant (s : Scattering) : Prop := s.outgoing > s.incoming

/-- **Classical.** The area-law hypothesis gives nondecreasing irreducible mass and an
upper bound on `E₁ − E₂`. `KerrNewman.AreaLawTransition` assumes that the horizon area,
hence the entropy, is nondecreasing
(S. W. Hawking, "Gravitational Radiation from Colliding Black Holes", Phys. Rev. Lett. 26,
1344 (1971), [doi:10.1103/PhysRevLett.26.1344](https://doi.org/10.1103/PhysRevLett.26.1344);
identifier resolved on Crossref on 4 December 2026, body not opened). -/
theorem classical_leaves_record_intact (pc : PhysicalConstants) (tr : KerrNewman.AreaLawTransition) :
    KerrNewman.irreducibleMass pc tr.S₁ ≤ KerrNewman.irreducibleMass pc tr.S₂ ∧
    KerrNewman.knEnergy pc tr.S₁ tr.J₁ tr.Q₁ - KerrNewman.knEnergy pc tr.S₂ tr.J₂ tr.Q₂ ≤
      KerrNewman.knEnergy pc tr.S₁ tr.J₁ tr.Q₁ - KerrNewman.irreducibleMass pc tr.S₁ * pc.c ^ 2 :=
  ⟨KerrNewman.irreducibleMass_mono pc tr.area_nondecreasing,
    KerrNewman.penrose_extractable_work_le pc tr⟩

/-- A scattering energy balance in the reversible case `S₂ = S₁`. The ledger permits
changes in angular momentum and charge. Strict amplification is a separate condition
(`IsSuperradiant`). -/
structure FixedRecordScattering (pc : PhysicalConstants)
    extends KerrNewman.AreaLawTransition, Scattering where
  /-- The irreducible record is fixed: `S₂ = S₁`. -/
  fixed_record : S₂ = S₁
  /-- The hole's signed energy loss equals the wave's signed energy gain. -/
  conserves : KerrNewman.knEnergy pc S₁ J₁ Q₁ - KerrNewman.knEnergy pc S₂ J₂ Q₂ =
    outgoing - incoming

theorem FixedRecordScattering.irreducibleMass_eq (X : FixedRecordScattering pc) :
    KerrNewman.irreducibleMass pc X.S₁ = KerrNewman.irreducibleMass pc X.S₂ := by
  rw [X.fixed_record]

/-- The signed wave energy gain is at most the initial rotational and electrostatic free
energy above the irreducible mass floor. -/
theorem FixedRecordScattering.gain_le_free (X : FixedRecordScattering pc) :
    X.outgoing - X.incoming ≤
      KerrNewman.knEnergy pc X.S₁ X.J₁ X.Q₁ - KerrNewman.irreducibleMass pc X.S₁ * pc.c ^ 2 := by
  rw [← X.conserves]
  exact KerrNewman.penrose_extractable_work_le pc X.toAreaLawTransition

/-- For positive initial entropy, the wave gains the full free energy exactly when the
remnant is static and uncharged. -/
theorem FixedRecordScattering.gain_eq_free_iff (X : FixedRecordScattering pc) (hS₁ : 0 < X.S₁) :
    X.outgoing - X.incoming =
        KerrNewman.knEnergy pc X.S₁ X.J₁ X.Q₁ - KerrNewman.irreducibleMass pc X.S₁ * pc.c ^ 2 ↔
      X.J₂ = 0 ∧ X.Q₂ = 0 := by
  rw [← X.conserves]
  refine (KerrNewman.penrose_extractable_work_eq_iff pc X.toAreaLawTransition hS₁).trans ?_
  constructor
  · rintro ⟨_, hJ, hQ⟩
    exact ⟨hJ, hQ⟩
  · rintro ⟨hJ, hQ⟩
    exact ⟨X.fixed_record, hJ, hQ⟩

/-- If the wave is amplified, conservation gives a strictly positive hole energy loss. -/
theorem FixedRecordScattering.gain_pos (X : FixedRecordScattering pc)
    (hSup : IsSuperradiant X.toScattering) :
    0 < KerrNewman.knEnergy pc X.S₁ X.J₁ X.Q₁ - KerrNewman.knEnergy pc X.S₂ X.J₂ X.Q₂ := by
  rw [X.conserves]
  exact sub_pos.mpr hSup

/-- **Quantum.** Hawking evaporation into all massless fields: a fraction of the power in
each channel, the fractions summing to one (Hawking 1975). -/
structure EmissionSpectrum (ι : Type*) [Fintype ι] where
  /-- Fraction of the emitted power in channel `i`. -/
  fraction : ι → ℝ
  nonneg : ∀ i, 0 ≤ fraction i
  total : ∑ i, fraction i = 1

/-- **Gravitons are one channel.** One channel's share is at most the whole; the other
channels together carry the rest. -/
theorem EmissionSpectrum.one_channel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : EmissionSpectrum ι) (g : ι) :
    s.fraction g ≤ 1 ∧ ∑ i ∈ Finset.univ.erase g, s.fraction i = 1 - s.fraction g := by
  have h := s.total
  rw [← Finset.insert_erase (Finset.mem_univ g),
    Finset.sum_insert (by simp)] at h
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase g, s.fraction i :=
    Finset.sum_nonneg fun i _ => s.nonneg i
  exact ⟨by linarith, by linarith⟩

/-- Page's split of the power of a nonrotating hole among the known massless particles:
neutrinos, photons, gravitons. Don N. Page, Phys. Rev. D 13, 198 (1976),
[doi:10.1103/PhysRevD.13.198](https://doi.org/10.1103/PhysRevD.13.198). The abstract
(resolved and read on 4 December 2026) gives a total power of `2 × 10⁻⁴ ħ c⁶ G⁻² M⁻²` for
`M ≫ 10¹⁷ g`, "of which 81% is in neutrinos, 17% is in photons, and 2% is in gravitons".
The fractions are rounded there, and they are for the massless channels only. -/
def pageFraction : Fin 3 → ℝ := ![81 / 100, 17 / 100, 2 / 100]

/-- Page's three channels as an `EmissionSpectrum`: index `0` neutrinos, `1` photons,
`2` gravitons. -/
def pageSpectrum : EmissionSpectrum (Fin 3) where
  fraction := pageFraction
  nonneg := by
    intro i
    fin_cases i <;> norm_num [pageFraction]
  total := by
    norm_num [pageFraction, Fin.sum_univ_three]

/-- In Page's split the graviton is the smallest of the three channels, and all channels
but the graviton carry `1 − 2 %`. -/
theorem page_graviton_is_smallest_channel :
    pageFraction 2 < pageFraction 1 ∧ pageFraction 1 < pageFraction 0 ∧
      ∑ i ∈ Finset.univ.erase 2, pageSpectrum.fraction i = 1 - 2 / 100 :=
  ⟨by norm_num [pageFraction], by norm_num [pageFraction], (pageSpectrum.one_channel 2).2⟩

/-! ### 6. Return time grows with depth -/

/-- A four-dimensional Schwarzschild hole evaporating under `dM/dt = −α / M²`, run to
completion. `BlackHole.evaporation_at_landauer_bound` fixes the energy per radiated bit,
`k_B T_H ln 2`; it does not fix a rate in time, so the law is a named input here
(Stefan–Boltzmann emission at `T_H ∝ 1/M` from an area `∝ M²`: see `KerrNewman.KN4`). -/
structure Evaporation (α : ℝ) where
  α_pos : 0 < α
  /-- Lifetime `T ≥ 0`: the time at which the hole is gone. -/
  T : ℝ
  T_nonneg : 0 ≤ T
  /-- Initial mass. -/
  M₀ : ℝ
  M₀_pos : 0 < M₀
  /-- Mass as a function of time. -/
  m : ℝ → ℝ
  m_zero : m 0 = M₀
  m_pos : ∀ t ∈ Ico 0 T, 0 < m t
  m_cont : ContinuousOn m (Icc 0 T)
  /-- The rate law, as an input. -/
  m_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt m (-α / m t ^ 2) t
  /-- Nothing is left at `T`. -/
  m_end : m T = 0

theorem Evaporation.T_pos (E : Evaporation α) : 0 < E.T := by
  by_contra h
  have hT0 : E.T = 0 := le_antisymm (by linarith) E.T_nonneg
  have hm := E.m_end
  have h0 := E.m_zero
  have hM := E.M₀_pos
  rw [hT0] at hm
  linarith

theorem Evaporation.hasDerivAt_cube (E : Evaporation α) {t : ℝ} (ht : t ∈ Ioo 0 E.T) :
    HasDerivAt (fun t => E.m t ^ 3) (-3 * α) t := by
  have hne : E.m t ≠ 0 := (E.m_pos t ⟨ht.1.le, ht.2⟩).ne'
  have hx : E.m t ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hval : 3 * E.m t ^ (3 - 1) * (-α / E.m t ^ 2) = -3 * α := by
    rw [show (3 - 1 : ℕ) = 2 by norm_num, mul_assoc, mul_comm (E.m t ^ 2),
      div_mul_cancel₀ _ hx]
    ring
  exact ((E.m_deriv t ht).pow 3).congr_deriv hval

/-- The cube of the mass falls linearly in time. -/
theorem Evaporation.mass_cube (E : Evaporation α) {t : ℝ} (ht : t ∈ Ico 0 E.T) :
    E.m t ^ 3 = E.M₀ ^ 3 - 3 * α * t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    rw [E.m_zero, mul_zero, sub_zero]
  · obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t => E.m t ^ 3) (fun _ => -3 * α) h
        ((E.m_cont.pow 3).mono fun u hu => ⟨hu.1, hu.2.trans ht.2.le⟩)
        (fun u hu => E.hasDerivAt_cube ⟨hu.1, hu.2.trans ht.2⟩)
    rw [E.m_zero, sub_zero, eq_div_iff (ne_of_gt h)] at hslope
    nlinarith

/-- **Lifetime is cubic in the mass**: `t_evap = M³ / (3 α)`. -/
theorem Evaporation.lifetime (E : Evaporation α) : E.T = E.M₀ ^ 3 / (3 * α) := by
  have hα := E.α_pos
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun t => E.m t ^ 3) (fun _ => -3 * α) E.T_pos
      (E.m_cont.pow 3) (fun u hu => E.hasDerivAt_cube hu)
  rw [E.m_end, E.m_zero, sub_zero, eq_div_iff (ne_of_gt E.T_pos)] at hslope
  rw [eq_div_iff (by positivity : (3 : ℝ) * α ≠ 0)]
  nlinarith

/-- Evaporation time under `dM/dt = −α/M²`. -/
def evapTime (α M : ℝ) : ℝ := M ^ 3 / (3 * α)

theorem Evaporation.lifetime_eq (E : Evaporation α) : E.T = evapTime α E.M₀ := E.lifetime

/-- `t_evap ∝ M³` and `S ∝ M²`, so `t_evap ∝ S^{3/2}`: the return time grows with depth.
Units `G = c = ħ = k_B = 1`. -/
theorem evapTime_entropy_three_halves {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    evapTime α M =
      bhEntropy naturalUnits M ^ ((3 : ℝ) / 2) /
        (3 * α * (4 * Real.pi) ^ ((3 : ℝ) / 2)) := by
  have hc : 0 < 4 * Real.pi := by positivity
  have h1 : bhEntropy naturalUnits M ^ ((3 : ℝ) / 2) =
      (4 * Real.pi) ^ ((3 : ℝ) / 2) * M ^ 3 := by
    rw [bhEntropy_natural, Real.mul_rpow hc.le (by positivity),
      ← Real.rpow_natCast M 2, ← Real.rpow_natCast M 3, ← Real.rpow_mul hM.le,
      show (((2 : ℕ) : ℝ) * ((3 : ℝ) / 2)) = ((3 : ℕ) : ℝ) from by push_cast; ring]
  rw [h1]
  unfold evapTime
  have hpow : (4 * Real.pi) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  field_simp [hpow, ne_of_gt hα]

/-- The entropy falls at a rate inversely proportional to the mass. With
`mass_cube`, `m ∝ (T − t)^{1/3}`, so `dS/dt ∝ −(T − t)^{−1/3}` near the end. -/
theorem Evaporation.hasDerivAt_entropy (E : Evaporation α) {t : ℝ} (ht : t ∈ Ioo 0 E.T) :
    HasDerivAt (fun t => bhEntropy naturalUnits (E.m t))
      (-8 * Real.pi * α / E.m t) t := by
  have hne : E.m t ≠ 0 := (E.m_pos t ⟨ht.1.le, ht.2⟩).ne'
  have hfun : (fun x => bhEntropy naturalUnits (E.m x)) = fun x => 4 * Real.pi * E.m x ^ 2 := by
    funext x
    rw [bhEntropy_natural]
  have hval : (4 : ℝ) * Real.pi * (2 * E.m t * (-α / E.m t ^ 2)) =
      -8 * Real.pi * α / E.m t := by
    field_simp [hne]
    ring
  rw [hfun]
  exact (((E.m_deriv t ht).pow 2).const_mul (4 * Real.pi)).congr_deriv (by
    simpa using hval)

/-! ### 7. Dimension: arithmetic of the lead -/

/-- Entropy exponent of a `D`-dimensional Schwarzschild–Tangherlini hole:
`S ∝ M^{(D−2)/(D−3)}`. The horizon radius obeys `r_s^{D−3} ∝ G_D M`
(F. R. Tangherlini, "Schwarzschild field in n dimensions and the dimensionality of space
problem", Nuovo Cim. 27, 636 (1963),
[doi:10.1007/BF02784569](https://doi.org/10.1007/BF02784569), identifier resolved on
Crossref on 4 December 2026), and the horizon is a `(D−2)`-sphere. -/
def entropyExponent (D : ℝ) : ℝ := (D - 2) / (D - 3)

/-- Lifetime exponent: with Stefan–Boltzmann power `A T^D`, `dM/dt ∝ −M^{−2/(D−3)}`, so
`t_evap ∝ M^{(D−1)/(D−3)}`. -/
def lifetimeExponent (D : ℝ) : ℝ := (D - 1) / (D - 3)

theorem entropyExponent_eq {D : ℝ} (hD : 3 < D) : entropyExponent D = 1 + 1 / (D - 3) := by
  unfold entropyExponent
  have hd : D - 3 ≠ 0 := by linarith
  field_simp [hd]
  ring

theorem lifetimeExponent_eq {D : ℝ} (hD : 3 < D) : lifetimeExponent D = 1 + 2 / (D - 3) := by
  unfold lifetimeExponent
  have hd : D - 3 ≠ 0 := by linarith
  field_simp [hd]
  ring

theorem entropyExponent_four : entropyExponent 4 = 2 := by
  norm_num [entropyExponent]

theorem lifetimeExponent_four : lifetimeExponent 4 = 3 := by
  norm_num [lifetimeExponent]

/-- **`t_evap ∝ S^{(D−1)/(D−2)}`.** Raising `S ∝ M^{(D−2)/(D−3)}` to `(D−1)/(D−2)` gives
`M^{(D−1)/(D−3)}`. -/
theorem rpow_entropyExponent {D M : ℝ} (hD : 3 < D) (hM : 0 < M) :
    (M ^ entropyExponent D) ^ ((D - 1) / (D - 2)) = M ^ lifetimeExponent D := by
  rw [← Real.rpow_mul hM.le]
  congr 1
  have hd3 : D - 3 ≠ 0 := by linarith
  have hd2 : D - 2 ≠ 0 := by linarith
  unfold entropyExponent lifetimeExponent
  field_simp [hd3, hd2]

/-- **The two exponents agree only at `D = 4`.** The evaporation exponent `(D−1)/(D−2)`
equals the blow-up demand exponent `d / 2 = (D−1)/2` of
`Unification.MetatimeBlowup.demandExponent` (with `d = D − 1` spatial directions) exactly
when `D = 4`, where both are `3/2`. -/
theorem exponents_agree_iff_four {D : ℝ} (hD : 3 < D) :
    ((D - 1) / (D - 2) = (D - 1) / 2) ↔ D = 4 := by
  have hd2 : 0 < D - 2 := by linarith
  rw [div_eq_div_iff (ne_of_gt hd2) (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · intro h
    have hz : (D - 1) * (D - 4) = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp hz with h' | h'
    · linarith
    · linarith
  · intro h
    subst h
    norm_num

end

end Unification.GravityRecord

#print axioms Unification.GravityRecord.recordCap_pos
#print axioms Unification.GravityRecord.recordCap_one_one
#print axioms Unification.GravityRecord.recordCap_newtonG
#print axioms Unification.GravityRecord.recordCap_blackHole
#print axioms Unification.GravityRecord.recordCap_inj
#print axioms Unification.GravityRecord.bhEntropy_eq_recordCap
#print axioms Unification.GravityRecord.bhBits_eq_recordCap
#print axioms Unification.GravityRecord.recordCap_eq_entropy_div
#print axioms Unification.GravityRecord.bhEntropy_eq_recordCap_c_eq_one
#print axioms Unification.GravityRecord.MeasurerHorizon.temperature_pos
#print axioms Unification.GravityRecord.MeasurerHorizon.boosted_record
#print axioms Unification.GravityRecord.MeasurerHorizon.boosted_record_le_cap
#print axioms Unification.GravityRecord.MeasurerHorizon.temperature_boosted
#print axioms Unification.GravityRecord.MeasurerHorizon.temperature_boosted_ne
#print axioms Unification.GravityRecord.MeasurerHorizon.cap_denominator_pos
#print axioms Unification.GravityRecord.MeasurerHorizon.saturated_iff
#print axioms Unification.GravityRecord.MeasurerHorizon.record_eq_cap_of_area_eq
#print axioms Unification.GravityRecord.MeasurerHorizon.record_ne_cap_of_area_gt
#print axioms Unification.GravityRecord.eventKappa_pos
#print axioms Unification.GravityRecord.eventKappa_eq
#print axioms Unification.GravityRecord.eventKappa_natural
#print axioms Unification.GravityRecord.unruh_eventKappa
#print axioms Unification.GravityRecord.EventHorizon.kappa_eq
#print axioms Unification.GravityRecord.EventHorizon.area_eq
#print axioms Unification.GravityRecord.EventHorizon.entropy_eq
#print axioms Unification.GravityRecord.EventHorizon.temperature_eq
#print axioms Unification.GravityRecord.EventHorizon.boost_natural
#print axioms Unification.GravityRecord.EventHorizon.kappa_rescale_iff
#print axioms Unification.GravityRecord.EventHorizon.entropy_eq_cap
#print axioms Unification.GravityRecord.EventHorizon.record_eq_cap
#print axioms Unification.GravityRecord.EventHorizon.asMeasurer_saturates
#print axioms Unification.GravityRecord.EventHorizon.asMeasurer_temperature
#print axioms Unification.GravityRecord.continuous_sphereArea
#print axioms Unification.GravityRecord.sphere_saturates_iff
#print axioms Unification.GravityRecord.sphere_saturates_iff_natural
#print axioms Unification.GravityRecord.RadialInfall.coordinateTime_tendsto_atTop
#print axioms Unification.GravityRecord.clock_diverges_where_record_saturates
#print axioms Unification.GravityRecord.PerfectAbsorber.no_reflection
#print axioms Unification.GravityRecord.GreybodyFilter.eventually_lt
#print axioms Unification.GravityRecord.GreybodyFilter.long_wavelength_tendsto
#print axioms Unification.GravityRecord.GreybodyFilter.not_uniform_coupling
#print axioms Unification.GravityRecord.classical_leaves_record_intact
#print axioms Unification.GravityRecord.FixedRecordScattering.irreducibleMass_eq
#print axioms Unification.GravityRecord.FixedRecordScattering.gain_le_free
#print axioms Unification.GravityRecord.FixedRecordScattering.gain_eq_free_iff
#print axioms Unification.GravityRecord.FixedRecordScattering.gain_pos
#print axioms Unification.GravityRecord.EmissionSpectrum.one_channel
#print axioms Unification.GravityRecord.page_graviton_is_smallest_channel
#print axioms Unification.GravityRecord.Evaporation.T_pos
#print axioms Unification.GravityRecord.Evaporation.hasDerivAt_cube
#print axioms Unification.GravityRecord.Evaporation.mass_cube
#print axioms Unification.GravityRecord.Evaporation.lifetime
#print axioms Unification.GravityRecord.Evaporation.lifetime_eq
#print axioms Unification.GravityRecord.evapTime_entropy_three_halves
#print axioms Unification.GravityRecord.Evaporation.hasDerivAt_entropy
#print axioms Unification.GravityRecord.entropyExponent_eq
#print axioms Unification.GravityRecord.lifetimeExponent_eq
#print axioms Unification.GravityRecord.entropyExponent_four
#print axioms Unification.GravityRecord.lifetimeExponent_four
#print axioms Unification.GravityRecord.rpow_entropyExponent
#print axioms Unification.GravityRecord.exponents_agree_iff_four
