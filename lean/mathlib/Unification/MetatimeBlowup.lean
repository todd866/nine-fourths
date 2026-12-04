import Unification.MetatimeClock
import Unification.RecordPrice
import Unification.WriteRate

/-!
an infinite dimensional system doesn't blow up, it just stops registering measurable change in its 3d shadow.

# Blow-up is absorbed by metatime


The shadow half proved here is that a finite-rate record never reaches the singular time `T★`.
The whole half — no blow-up in the whole — is the programme's starting assumption, not a theorem
of this file.

What is assumed:

* Premise P: each resolved distinction is one recorded event.
* A self-similar profile `ℓ(t) = c (T★ − t)^{1/2}` is an input, not a theorem about Navier–Stokes.
  Leray (1934) introduced self-similar profiles. Nečas–Růžička–Šverák (1996) and Tsai (1998)
  rule out exact Leray self-similar blow-up in some classes, so the scaling used below is a
  hypothesised profile.

What is not claimed: nothing about whether the Navier–Stokes equations blow up. That is the
Clay problem. The claim proved here is the shadow half: if a history on `[0, T★)` demands
registrations whose cumulative count diverges, a registrar of finite rate never reaches `T★`
on its own clock.

Blow-up analysts use the Giga–Kohn change of time as a technique (Giga–Kohn 1985, Comm. Pure
Appl. Math. 38:297). The claim that the registered clock is the physical one is not proved here.
-/

namespace Unification.MetatimeBlowup

open Set Filter MeasureTheory intervalIntegral
open Unification.MetatimeClock
open scoped Topology

noncomputable section

/-! ## 1. Abstract absorption -/

/-- Cumulative registration demand of a coordinate-time history on `[0, T★)`. -/
structure Demand (T : ℝ) where
  T_pos : 0 < T
  D : ℝ → ℝ
  mono : MonotoneOn D (Ico 0 T)

/-- Registered time needed to record the history up to coordinate time `t`, at rate `rMax`. -/
def registeredTime {T : ℝ} (H : Demand T) (rMax t : ℝ) : ℝ := H.D t / rMax

/-- Divergent demand is never finished: every registered time `τ` leaves some `t < T★`
not yet registered. -/
theorem not_yet_registered {T : ℝ} (H : Demand T) {rMax : ℝ} (hr : 0 < rMax)
    (hdiv : Tendsto H.D (𝓝[<] T) atTop) :
    ∀ τ : ℝ, ∃ t, 0 ≤ t ∧ t < T ∧ τ < registeredTime H rMax t := by
  intro τ
  obtain ⟨t, htD, htI⟩ :=
    ((hdiv.eventually (eventually_gt_atTop (τ * rMax))).and (Ioo_mem_nhdsLT H.T_pos)).exists
  refine ⟨t, htI.1.le, htI.2, ?_⟩
  rw [registeredTime, lt_div_iff₀ hr]
  exact htD

/-- Bounded demand is finished in finite registered time: one `τ` covers every `t < T★`. -/
theorem reached_of_bounded {T : ℝ} (H : Demand T) {rMax : ℝ} (hr : 0 < rMax)
    (hb : BddAbove (H.D '' Ico 0 T)) :
    ∃ τ, ∀ t, 0 ≤ t → t < T → registeredTime H rMax t ≤ τ := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨M / rMax, ?_⟩
  intro t ht0 htT
  rw [registeredTime]
  exact div_le_div_of_nonneg_right (hM ⟨t, ⟨ht0, htT⟩, rfl⟩) hr.le

/-- Absorption happens exactly when demand diverges. Monotonicity turns "unbounded" into
`D(t) → ∞`, so the two directions are the same fact. -/
theorem absorption_iff {T : ℝ} (H : Demand T) {rMax : ℝ} (hr : 0 < rMax) :
    (∀ τ : ℝ, ∃ t, 0 ≤ t ∧ t < T ∧ τ < registeredTime H rMax t) ↔
      Tendsto H.D (𝓝[<] T) atTop := by
  constructor
  · intro hsurj
    apply (tendsto_atTop_iff_not_bddAbove_of_monotoneOn H.T_pos H.mono).2
    intro hb
    obtain ⟨τ, hτ⟩ := reached_of_bounded H hr hb
    obtain ⟨t, ht0, htT, hgt⟩ := hsurj (τ + 1)
    linarith [hτ t ht0 htT]
  · exact not_yet_registered H hr

/-! ## 2. Finite energy, finite power -/

/-- Mandelstam–Tamm write rate `2 ΔE / (π ħ)` from `WriteRate.max_write_rate`. -/
def mandelstamRate (ΔE ħ : ℝ) : ℝ := 2 * ΔE / (Real.pi * ħ)

theorem mandelstamRate_pos {ΔE ħ : ℝ} (hΔ : 0 < ΔE) (hħ : 0 < ħ) : 0 < mandelstamRate ΔE ħ := by
  unfold mandelstamRate
  positivity

theorem mandelstamRate_eq_max_write_rate {ι : Type*} [Fintype ι]
    (p : Landauer.ProbDist ι) (E : ι → ℝ) {ħ t : ℝ}
    (hħ : 0 < ħ) (ht : 0 ≤ t) (hw : WriteRate.overlap p E ħ t = 0) :
    1 / t ≤ mandelstamRate (WriteRate.energySpread p E) ħ := by
  simpa [mandelstamRate] using WriteRate.max_write_rate p E hħ ht hw

/-- A finite energy spread is a finite rate, so divergent demand is absorbed. -/
theorem finite_energy_absorbed {T : ℝ} (H : Demand T) {ΔE ħ : ℝ}
    (hΔ : 0 < ΔE) (hħ : 0 < ħ) (hdiv : Tendsto H.D (𝓝[<] T) atTop) :
    ∀ τ : ℝ, ∃ t, 0 ≤ t ∧ t < T ∧ τ < registeredTime H (mandelstamRate ΔE ħ) t :=
  not_yet_registered H (mandelstamRate_pos hΔ hħ) hdiv

/-- Finite power `P` at temperature `T` bounds the erasure rate by `P / (k_B T ln 2)`.
`RecordPrice.record_rate_heat` supplies the long-run heat `≥ r k_B T ln 2`. -/
theorem finite_power_bounds_erasure {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} {C : ℕ} (hC : Fintype.card Cell = C)
    (r : ℝ) (runs : ℝ → RecordPrice.FiniteRegistrarRun Cell bath)
    (hRate : ∀ t : ℝ, 0 < t → r * t ≤ (SteadyRegistrar.writes (runs t).ops : ℝ))
    (hUniform : ∀ t : ℝ, 0 < t → (runs t).UniformCellReset)
    {P : ℝ} (hP : ∀ᶠ t in atTop, (runs t).totalHeat / t ≤ P) :
    r ≤ P / (bath.kT * Real.log 2) := by
  have hq : 0 < bath.kT * Real.log 2 :=
    mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  obtain ⟨_, _, htail⟩ := RecordPrice.record_rate_heat hC r runs hRate hUniform
  have hprod : r * (bath.kT * Real.log 2) ≤ P := by
    by_contra hgt
    have hlt : P < r * (bath.kT * Real.log 2) := lt_of_not_ge hgt
    have hε : 0 < (r * (bath.kT * Real.log 2) - P) / 2 := by linarith
    obtain ⟨t, htε, htP⟩ := ((htail _ hε).and hP).exists
    linarith
  rwa [le_div_iff₀ hq]

/-! ## 3. Demand exponent -/

/-- `α = d / 2` when the active scale is `(T★ − t)^{1/2}` and the mode count is `d`-dimensional. -/
def demandExponent (d : ℕ) : ℝ := (d : ℝ) / 2

theorem demandExponent_three : demandExponent 3 = 3 / 2 := by
  unfold demandExponent
  norm_num

theorem demandExponent_two : demandExponent 2 = 1 := by
  unfold demandExponent
  norm_num

lemma powerIntegral_eq_inv {T t : ℝ} (ht0 : 0 ≤ t) (ht : t < T) :
    ∫ s in (0 : ℝ)..t, (T - s) ^ (-(1 : ℝ)) = ∫ s in (0 : ℝ)..t, (T - s)⁻¹ := by
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le ht0] at hs
  have hsT : s < T := lt_of_le_of_lt hs.2 ht
  rw [Real.rpow_neg (sub_nonneg.mpr hsT.le), Real.rpow_one]

lemma powerIntegral_eq_log {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (ht : t < T) :
    ∫ s in (0 : ℝ)..t, (T - s) ^ (-(1 : ℝ)) = Real.log T - Real.log (T - t) := by
  rw [powerIntegral_eq_inv ht0 ht, logClock_integral hT ht0 ht]

lemma powerIntegral_mono_gt {α T : ℝ} (hα : 1 < α) (hT : 0 < T) :
    MonotoneOn (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) (Ico 0 T) := by
  intro x hx y hy hxy
  dsimp
  rw [powerClock_integral (ne_of_gt hα) hT hx.1 hx.2,
    powerClock_integral (ne_of_gt hα) hT hy.1 hy.2]
  have hβ : 1 - α < 0 := by linarith
  have hxpos : 0 < T - x := sub_pos.mpr hx.2
  have hypos : 0 < T - y := sub_pos.mpr hy.2
  have hbase : T - y ≤ T - x := by linarith
  have hpow : (T - x) ^ (1 - α) ≤ (T - y) ^ (1 - α) :=
    (Real.rpow_le_rpow_iff_of_neg hxpos hypos hβ).2 hbase
  have hnum : T ^ (1 - α) - (T - y) ^ (1 - α) ≤ T ^ (1 - α) - (T - x) ^ (1 - α) := by
    linarith
  exact (div_le_div_right_of_neg hβ).2 hnum

lemma powerIntegral_mono_lt {α T : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) :
    MonotoneOn (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) (Ico 0 T) := by
  intro x hx y hy hxy
  dsimp
  rw [powerClock_integral (by linarith) hT hx.1 hx.2,
    powerClock_integral (by linarith) hT hy.1 hy.2]
  have hβ : 0 < 1 - α := by linarith
  have hbase : T - y ≤ T - x := by linarith
  have hpow : (T - y) ^ (1 - α) ≤ (T - x) ^ (1 - α) :=
    Real.rpow_le_rpow (sub_pos.mpr hy.2).le hbase hβ.le
  have hnum : T ^ (1 - α) - (T - x) ^ (1 - α) ≤ T ^ (1 - α) - (T - y) ^ (1 - α) := by
    linarith
  exact div_le_div_of_nonneg_right hnum hβ.le

lemma powerIntegral_mono_eq {T : ℝ} (hT : 0 < T) :
    MonotoneOn (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-(1 : ℝ))) (Ico 0 T) := by
  intro x hx y hy hxy
  dsimp
  rw [powerIntegral_eq_log hT hx.1 hx.2, powerIntegral_eq_log hT hy.1 hy.2]
  have hlog := Real.log_le_log (sub_pos.mpr hy.2) (by linarith : T - y ≤ T - x)
  linarith

lemma powerIntegral_mono {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    MonotoneOn (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) (Ico 0 T) := by
  by_cases hlt : α < 1
  · exact powerIntegral_mono_lt hα hlt hT
  by_cases heq : α = 1
  · subst heq
    exact powerIntegral_mono_eq hT
  · exact powerIntegral_mono_gt (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)) hT

/-- Cumulative demand with rate `(T★ − t)^{-α}` absorbs `T★` if and only if `α ≥ 1`. -/
theorem absorption_iff_exponent {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) (𝓝[<] T) atTop ↔ 1 ≤ α :=
  powerClock_tendsto_atTop_iff hα hT

theorem exponent_not_yet {α T rMax : ℝ} (hα0 : 0 < α) (hα : 1 ≤ α) (hT : 0 < T) (hr : 0 < rMax) :
    ∀ τ : ℝ, ∃ t, 0 ≤ t ∧ t < T ∧
      τ < (∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) / rMax := by
  have hdiv := (absorption_iff_exponent hα0 hT).2 hα
  intro τ
  obtain ⟨t, htD, htI⟩ :=
    ((hdiv.eventually (eventually_gt_atTop (τ * rMax))).and (Ioo_mem_nhdsLT hT)).exists
  refine ⟨t, htI.1.le, htI.2, ?_⟩
  rw [lt_div_iff₀ hr]
  exact htD

/-- Active scale of a self-similar profile, `ℓ(t) = c (T★ − t)^{1/2}`. -/
def activeScale (c T t : ℝ) : ℝ := c * (T - t) ^ (1 / 2 : ℝ)

/-- In a domain of size `L`, the demanded registration rate is the active mode count
`(L / ℓ(t))^3`. For `ℓ ∝ (T★ − t)^{1/2}` this is demand exponent `3/2`. -/
theorem modeCount_demand {L c T t : ℝ} (_hc : 0 < c) (ht : t < T) :
    (L / activeScale c T t) ^ 3 = (L / c) ^ 3 * (T - t) ^ (-(3 / 2 : ℝ)) := by
  have hs : 0 < T - t := sub_pos.mpr ht
  unfold activeScale
  rw [← div_div, div_pow, ← Real.rpow_natCast ((T - t) ^ (1 / 2 : ℝ)) 3,
    ← Real.rpow_mul hs.le]
  rw [show (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 2 by norm_num]
  rw [div_eq_mul_inv, ← Real.rpow_neg hs.le (3 / 2)]

lemma modeIntegral_eq {L c T t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t) (ht : t < T) :
    ∫ s in (0 : ℝ)..t, (L / activeScale c T s) ^ 3 =
      (L / c) ^ 3 * ∫ s in (0 : ℝ)..t, (T - s) ^ (-(3 / 2 : ℝ)) := by
  have hcongr :
      ∫ s in (0 : ℝ)..t, (L / activeScale c T s) ^ 3 =
        ∫ s in (0 : ℝ)..t, (L / c) ^ 3 * (T - s) ^ (-(3 / 2 : ℝ)) := by
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le ht0] at hs
    exact modeCount_demand hc (lt_of_le_of_lt hs.2 ht)
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Three-dimensional mode counting diverges, so the singular time is absorbed. -/
theorem three_d_demand_diverges {L c T : ℝ} (hL : 0 < L) (hc : 0 < c) (hT : 0 < T) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, (L / activeScale c T s) ^ 3) (𝓝[<] T) atTop := by
  have hk : 0 < (L / c) ^ 3 := by positivity
  have heq : (fun t => ∫ s in (0 : ℝ)..t, (L / activeScale c T s) ^ 3) =ᶠ[𝓝[<] T]
      fun t => (L / c) ^ 3 * ∫ s in (0 : ℝ)..t, (T - s) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact modeIntegral_eq hc ht.1.le ht.2
  exact (Tendsto.const_mul_atTop hk (blowupDemand_clock_diverges hT)).congr' heq.symm

/-- The scale `ℓ ∝ (T★ − t)^{1/2}` gives `α = d/2`. Absorption is `α ≥ 1`. -/
theorem scale_absorption_iff {d : ℕ} {T : ℝ} (hd : 0 < d) (hT : 0 < T) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-demandExponent d)) (𝓝[<] T) atTop ↔
      1 ≤ demandExponent d := by
  have hα : 0 < demandExponent d := by
    unfold demandExponent
    exact div_pos (Nat.cast_pos.mpr hd) (by norm_num)
  exact absorption_iff_exponent hα hT

/-!
Two dimensions give `α = 1`, a logarithm. Two-dimensional Navier–Stokes is globally regular,
so this borderline divergence is a consistency remark, not a prediction that a 2D solution
blows up. Global regularity is not proved here.
-/
theorem two_d_borderline_diverges {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-demandExponent 2)) (𝓝[<] T) atTop :=
  (scale_absorption_iff (d := 2) (by norm_num) hT).2 (by rw [demandExponent_two])

/-! ## 3b. Smaller is slower -/

/-- Registered clock `dτ/dt = (T★ − t)^{-α} / r_max`. -/
def registeredClock (α rMax T t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) / rMax

/-- For `α > 1`, `τ ~ (T★ − t)^{1 − α}`. -/
theorem dilation_gt {α T : ℝ} (hα : 1 < α) (hT : 0 < T) :
    Tendsto (fun t => (∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) / (T - t) ^ (1 - α))
      (𝓝[<] T) (𝓝 (1 / (α - 1))) := by
  have heq :
      (fun t => (∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) / (T - t) ^ (1 - α)) =ᶠ[𝓝[<] T]
        fun t => (1 - T ^ (1 - α) / (T - t) ^ (1 - α)) / (α - 1) := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [powerClock_integral (ne_of_gt hα) hT ht.1.le ht.2]
    have hden : 1 - α = -(α - 1) := by ring
    have hpos : (T - t) ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).ne'
    rw [hden]
    field_simp [hpos, (sub_pos.mpr hα).ne']
    ring
  have hpow : Tendsto (fun t => (T - t) ^ (1 - α)) (𝓝[<] T) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : 1 - α < 0)).comp
      (tendsto_remaining_nhdsLT (T := T))
  have hratio : Tendsto (fun t => T ^ (1 - α) / (T - t) ^ (1 - α)) (𝓝[<] T) (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hpow
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := T ^ (1 - α))).mul hinv
  have hlim : Tendsto (fun t => (1 - T ^ (1 - α) / (T - t) ^ (1 - α)) / (α - 1))
      (𝓝[<] T) (𝓝 ((1 - 0) / (α - 1))) := by
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] T) (𝓝 1) := tendsto_const_nhds
    exact (hone.sub hratio).div_const (α - 1)
  simp only [sub_zero] at hlim
  exact hlim.congr' heq.symm

/-- For `α = 1`, `τ ~ −log(T★ − t)`. -/
theorem dilation_eq {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t => (∫ s in (0 : ℝ)..t, (T - s) ^ (-(1 : ℝ))) / (-Real.log (T - t)))
      (𝓝[<] T) (𝓝 1) := by
  have heq :
      (fun t => (∫ s in (0 : ℝ)..t, (T - s) ^ (-(1 : ℝ))) / (-Real.log (T - t))) =ᶠ[𝓝[<] T]
        fun t => 1 + Real.log T / (-Real.log (T - t)) := by
    filter_upwards [(tendsto_remaining_nhdsLT (T := T)).eventually (Ioo_mem_nhdsGT one_pos),
      Ioo_mem_nhdsLT hT] with t hsmall ht
    have hint := powerIntegral_eq_log hT ht.1.le ht.2
    have hlogneg : Real.log (T - t) < 0 := by
      rw [← Real.log_one]
      exact Real.log_lt_log hsmall.1 hsmall.2
    have hne : -Real.log (T - t) ≠ 0 := by linarith
    rw [hint]
    have hsum : Real.log T - Real.log (T - t) = -Real.log (T - t) + Real.log T := by ring
    rw [hsum, add_div, div_self hne]
  have hden : Tendsto (fun t => -Real.log (T - t)) (𝓝[<] T) atTop := by
    exact tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp (tendsto_remaining_nhdsLT (T := T)))
  have hfrac : Tendsto (fun t => Real.log T / (-Real.log (T - t))) (𝓝[<] T) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.log T)).mul (tendsto_inv_atTop_zero.comp hden)
  have hlim : Tendsto (fun t => 1 + Real.log T / (-Real.log (T - t))) (𝓝[<] T) (𝓝 1) := by
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] T) (𝓝 1) := tendsto_const_nhds
    simpa using hone.add hfrac
  exact hlim.congr' heq.symm

/-- For `α < 1` the registered integral stays bounded: it tends to `T^{1−α} / (1−α)`. -/
theorem dilation_lt {α T : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) (𝓝[<] T)
      (𝓝 (T ^ (1 - α) / (1 - α))) := by
  have hpow : Tendsto (fun t => (T - t) ^ (1 - α)) (𝓝[<] T) (𝓝 0) := by
    have hlog := Real.tendsto_log_nhdsGT_zero.comp (tendsto_remaining_nhdsLT (T := T))
    have hmul : Tendsto (fun t => (1 - α) * Real.log (T - t)) (𝓝[<] T) atBot :=
      (tendsto_const_mul_atBot_of_pos (by linarith : 0 < 1 - α)).2 hlog
    refine (Real.tendsto_exp_atBot.comp hmul).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [Function.comp_apply, Real.rpow_def_of_pos (sub_pos.mpr ht.2), mul_comm]
  have hclosed : Tendsto (fun t => (T ^ (1 - α) - (T - t) ^ (1 - α)) / (1 - α))
      (𝓝[<] T) (𝓝 (T ^ (1 - α) / (1 - α))) := by
    have hconst : Tendsto (fun _ : ℝ => T ^ (1 - α)) (𝓝[<] T) (𝓝 (T ^ (1 - α))) :=
      tendsto_const_nhds
    simpa [sub_zero] using (hconst.sub hpow).div_const (1 - α)
  refine hclosed.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  exact (powerClock_integral (by linarith) hT ht.1.le ht.2).symm

theorem dilation_lt_bound {α T t : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (ht0 : 0 ≤ t) (ht : t < T) :
    ∫ s in (0 : ℝ)..t, (T - s) ^ (-α) ≤ T ^ (1 - α) / (1 - α) := by
  rw [powerClock_integral (by linarith) hT ht0 ht]
  have hβ : 0 < 1 - α := by linarith
  have hsub : 0 ≤ (T - t) ^ (1 - α) := (Real.rpow_pos_of_pos (sub_pos.mpr ht) _).le
  exact div_le_div_of_nonneg_right (by linarith) hβ.le

theorem registered_dilation_gt {α rMax T : ℝ} (hα : 1 < α) (_hr : 0 < rMax) (hT : 0 < T) :
    Tendsto (fun t => registeredClock α rMax T t / (T - t) ^ (1 - α))
      (𝓝[<] T) (𝓝 ((1 / (α - 1)) / rMax)) := by
  have h := (dilation_gt hα hT).div_const rMax
  have heq : (fun t => registeredClock α rMax T t / (T - t) ^ (1 - α)) =ᶠ[𝓝[<] T]
      fun t => ((∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) / (T - t) ^ (1 - α)) / rMax := by
    filter_upwards with t
    simp only [registeredClock]
    rw [div_div, mul_comm, ← div_div]
  exact h.congr' heq.symm

theorem registered_dilation_eq {rMax T : ℝ} (_hr : 0 < rMax) (hT : 0 < T) :
    Tendsto (fun t => registeredClock 1 rMax T t / (-Real.log (T - t)))
      (𝓝[<] T) (𝓝 (1 / rMax)) := by
  have h := (dilation_eq hT).div_const rMax
  have heq : (fun t => registeredClock 1 rMax T t / (-Real.log (T - t))) =ᶠ[𝓝[<] T]
      fun t => ((∫ s in (0 : ℝ)..t, (T - s) ^ (-(1 : ℝ))) / (-Real.log (T - t))) / rMax := by
    filter_upwards with t
    simp only [registeredClock]
    rw [div_div, mul_comm, ← div_div]
  exact h.congr' heq.symm

theorem registered_dilation_lt {α rMax T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (_hr : 0 < rMax)
    (hT : 0 < T) :
    Tendsto (fun t => registeredClock α rMax T t) (𝓝[<] T)
      (𝓝 (T ^ (1 - α) / (1 - α) / rMax)) := by
  simpa [registeredClock] using (dilation_lt hα0 hα1 hT).div_const rMax

/-- In coordinate time the profile speeds up, `|u| ~ (T★ − t)^{-1/2}`. -/
theorem coordinate_profile_speeds_up {T : ℝ} (_hT : 0 < T) :
    Tendsto (fun t => (T - t) ^ (-(1 / 2 : ℝ))) (𝓝[<] T) atTop :=
  (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)).comp
    (tendsto_remaining_nhdsLT (T := T))

/-- Registered speed of that profile: coordinate speed divided by `dτ/dt`.
For `α > 1/2` it tends to 0. Three-dimensional mode counting has `α = 3/2`. -/
def shadowRate (α rMax T t : ℝ) : ℝ := rMax * (T - t) ^ (α - 1 / 2)

theorem shadow_slows {α rMax T : ℝ} (hα : 1 / 2 < α) (_hr : 0 < rMax) (hT : 0 < T) :
    Tendsto (fun t => shadowRate α rMax T t) (𝓝[<] T) (𝓝 0) := by
  have hβ : 0 < α - 1 / 2 := by linarith
  have hlog := Real.tendsto_log_nhdsGT_zero.comp (tendsto_remaining_nhdsLT (T := T))
  have hmul : Tendsto (fun t => (α - 1 / 2) * Real.log (T - t)) (𝓝[<] T) atBot :=
    (tendsto_const_mul_atBot_of_pos hβ).2 hlog
  have hpow : Tendsto (fun t => (T - t) ^ (α - 1 / 2)) (𝓝[<] T) (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp hmul).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [Function.comp_apply, Real.rpow_def_of_pos (sub_pos.mpr ht.2), mul_comm]
  simpa [shadowRate] using hpow.const_mul rMax

theorem three_d_shadow_slows {rMax T : ℝ} (hr : 0 < rMax) (hT : 0 < T) :
    Tendsto (fun t => shadowRate (demandExponent 3) rMax T t) (𝓝[<] T) (𝓝 0) := by
  rw [demandExponent_three]
  exact shadow_slows (by norm_num) hr hT

/-- The Giga–Kohn clock is the registered clock of demand exponent 1, up to `log T★`
and the constant rate `r_max`. -/
theorem gigaKohn_is_registered_clock {T t rMax : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (ht : t < T)
    (_hr : 0 < rMax) :
    registeredClock 1 rMax T t = (-Real.log (T - t) + Real.log T) / rMax := by
  simp [registeredClock]
  rw [powerIntegral_eq_log hT ht0 ht]
  ring

/-- Giga–Kohn time `−log(T★ − t)` is that registered clock, shifted by `log T★`. -/
theorem gigaKohn_clock_eq_registered {T t rMax : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (ht : t < T)
    (hr : 0 < rMax) :
    -Real.log (T - t) = rMax * registeredClock 1 rMax T t - Real.log T := by
  rw [gigaKohn_is_registered_clock hT ht0 ht hr]
  field_simp [hr.ne']
  ring

/-! ## 4. Non-vacuity -/

/-- Explicit divergent demand: the `α = 1` clock `log T★ − log(T★ − t)`. -/
def logDemand (T : ℝ) (hT : 0 < T) : Demand T where
  T_pos := hT
  D := fun t => Real.log T - Real.log (T - t)
  mono := by
    intro x hx y hy hxy
    have hlog := Real.log_le_log (sub_pos.mpr hy.2) (by linarith : T - y ≤ T - x)
    linarith

theorem logDemand_diverges (T : ℝ) (hT : 0 < T) :
    Tendsto (logDemand T hT).D (𝓝[<] T) atTop := by
  have hdiv := (absorption_iff_exponent (by norm_num : (0 : ℝ) < 1) hT).2 le_rfl
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  simpa [logDemand] using powerIntegral_eq_log hT ht.1.le ht.2

/-- A constant-rate registrar meets the rate bound and still never finishes this demand. -/
theorem divergent_demand_full_rate (T : ℝ) (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    RunsAtFullRate (constantRateClock r hr) ∧
      ∀ τ : ℝ, ∃ t, 0 ≤ t ∧ t < T ∧ τ < registeredTime (logDemand T hT) r t :=
  ⟨constantRateClock_fullRate r hr,
    not_yet_registered (logDemand T hT) hr (logDemand_diverges T hT)⟩

/-- Explicit bounded demand `D(t) = t`. It reaches `T★` by registered time `T★ / r`. -/
def linearDemand (T : ℝ) (hT : 0 < T) : Demand T where
  T_pos := hT
  D := id
  mono := fun _ _ _ _ hxy => hxy

theorem linearDemand_reaches (T : ℝ) (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    ∀ t, 0 ≤ t → t < T → registeredTime (linearDemand T hT) r t ≤ T / r := by
  intro t _ htT
  have : t / r ≤ T / r := div_le_div_of_nonneg_right htT.le hr.le
  simpa [linearDemand, registeredTime] using this

theorem linearDemand_bounded (T : ℝ) (hT : 0 < T) :
    BddAbove ((linearDemand T hT).D '' Ico 0 T) :=
  ⟨T, fun y hy => by
    obtain ⟨t, ht, rfl⟩ := hy
    exact ht.2.le⟩

end

end Unification.MetatimeBlowup

#print axioms Unification.MetatimeBlowup.not_yet_registered
#print axioms Unification.MetatimeBlowup.reached_of_bounded
#print axioms Unification.MetatimeBlowup.absorption_iff
#print axioms Unification.MetatimeBlowup.mandelstamRate_eq_max_write_rate
#print axioms Unification.MetatimeBlowup.finite_energy_absorbed
#print axioms Unification.MetatimeBlowup.finite_power_bounds_erasure
#print axioms Unification.MetatimeBlowup.absorption_iff_exponent
#print axioms Unification.MetatimeBlowup.modeCount_demand
#print axioms Unification.MetatimeBlowup.three_d_demand_diverges
#print axioms Unification.MetatimeBlowup.two_d_borderline_diverges
#print axioms Unification.MetatimeBlowup.dilation_gt
#print axioms Unification.MetatimeBlowup.dilation_eq
#print axioms Unification.MetatimeBlowup.dilation_lt
#print axioms Unification.MetatimeBlowup.shadow_slows
#print axioms Unification.MetatimeBlowup.gigaKohn_is_registered_clock
#print axioms Unification.MetatimeBlowup.logDemand_diverges
#print axioms Unification.MetatimeBlowup.divergent_demand_full_rate
#print axioms Unification.MetatimeBlowup.linearDemand_reaches
