import Unification.RegistrationHeat.Law
import Unification.RegistrationCoreSchwarzschild

/-!
# The heat of a horizon: registrations lost, at the Unruh tick rate

**Registrations the outside can no longer make.** At a horizon the inside count runs on while the
outside record ends (`Horizon.horizon_two_clocks`). Their difference, `lostCount`, is itself a
`TickCount`: zero up to the crossing, then advancing tick for tick with the inside count, and
unending. For a Rindler horizon the record is derived from light rays
(`Kinematics.rindler_two_clocks`) and for Schwarzschild from outgoing null rays
(`Schwarzschild.record_eq_outsideRecord`); `rindler_lost_eq`, `schwarzschild_lost_eq` express the
lost registrations through those derived records.

**Temperature is a tick rate.** `unruh_temperature_is_tick_rate`: a clock of proper acceleration
`a` whose tick is the thermal tick at its Unruh temperature registers `T_U / ħ` ticks per unit of
its own proper time (`k_B = 1`, `c = 1`). The Unruh temperature is `ħ` times the accelerated count's
tick rate.

**Jacobson's input is the registration heat law.** `Jacobson.HorizonThermo` takes as input, for
every null generator `k` of a local Rindler horizon, the Clausius relation
`δQ(k) = T_U · η δA(k)`, with `T_U = ħ κ / 2π`, the heat flux `δQ = κ c (k·T k)` and the area
change `δA = c (k·R k)` from Raychaudhuri focusing; from it `jacobson_pointwise` gives Einstein's
equation at the point. Here:

* `horizon_entropy_nonneg`: under the null energy condition (**NAMED HYPOTHESIS**
  `NullEnergy`, `k·T k ≥ 0`), the horizon entropy change `η δA` is nonnegative.
* `pencilHeat`: for one generator, a `RegistrationHeat` ledger on the two moments before and after
  the pencil crosses, whose count is `η δA / ln 2` bits, whose temperature is `T_U` and whose heat
  is `δQ`. It is reversible (`pencilHeat_reversible`): Jacobson's Clausius relation is the
  registration heat law with equality.
* `PencilRegistration`: a count of bits lost across each pencil obeying the registration heat law
  at `T_U`, plus the **NAMED HYPOTHESIS** `area_law`: `ln 2 × (bits lost) = η δA`, entropy
  proportional to area. `PencilRegistration.toThermo` and `einstein_of_registration`: those two
  give Jacobson's input and hence Einstein's equation pointwise. `registration_of_thermo`: every
  `HorizonThermo` arises this way. So, given the geometric fields, Jacobson's Clausius input is
  equivalent to the registration heat law plus the area law.

**NOT SHOWN.** The area law. Nothing in this repository derives that the registrations lost
across a pencil are proportional to its area; `area_law` is where that enters. `lostCount` counts
one emitter's lost ticks; that a horizon's entropy is the sum of such counts over the fields
behind it is the reading the area law would have to make precise.
-/

namespace Unification.RegistrationCore

open Real TickCount

/-! ## Registrations lost at a horizon -/

namespace Horizon

/-- Registrations of the inside count that the outside record never receives. -/
noncomputable def lostCount (τ₀ : ℝ) (hτ₀ : 0 < τ₀) (τh : ℝ) : TickCount ℝ :=
  ⟨fun τ => (τ - min τ τh) / τ₀, fun a b h => by
    refine div_le_div_of_nonneg_right ?_ hτ₀.le
    rcases le_total a τh with ha | ha <;> rcases le_total b τh with hb | hb <;>
      simp [min_eq_left, min_eq_right, ha, hb] <;> linarith⟩

variable {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (τh : ℝ)

/-- **THEOREM**. The lost registrations are the inside count minus the outside record. -/
theorem lostCount_eq (τ : ℝ) :
    (lostCount τ₀ hτ₀ τh).count τ =
      (insideCount τ₀ hτ₀).count τ - (outsideRecord τ₀ hτ₀ τh).count τ := by
  simp [lostCount, insideCount, outsideRecord, thermalCount, sub_div]

/-- **THEOREM**. Nothing is lost before the crossing. -/
theorem lostCount_before {τ : ℝ} (h : τ ≤ τh) : (lostCount τ₀ hτ₀ τh).count τ = 0 := by
  simp [lostCount, min_eq_left h]

/-- **THEOREM**. After the crossing, every tick of the inside count is lost to the outside. -/
theorem lostCount_after {p q : ℝ} (hp : τh ≤ p) (hpq : p ≤ q) :
    (lostCount τ₀ hτ₀ τh).elapsed p q = (insideCount τ₀ hτ₀).elapsed p q := by
  simp only [elapsed, lostCount, insideCount, thermalCount, min_eq_right hp,
    min_eq_right (hp.trans hpq)]
  ring

/-- **THEOREM**. The lost registrations are unending. -/
theorem lostCount_unending : (lostCount τ₀ hτ₀ τh).Unending := by
  intro K
  refine ⟨τh + (|K| + 1) * τ₀, ?_⟩
  have h : τh ≤ τh + (|K| + 1) * τ₀ := by have := abs_nonneg K; nlinarith
  simp only [lostCount, min_eq_right h, add_sub_cancel_left]
  rw [mul_div_cancel_right₀ _ hτ₀.ne']
  linarith [le_abs_self K]

end Horizon

open Horizon Kinematics

/-- **THEOREM** (Rindler, from light rays). For an emitter at rest at `x_e < 1/a`, the
registrations the accelerated clock never receives are its own count minus its latest reading. -/
theorem rindler_lost_eq {a : ℝ} (ha : 0 < a) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {xe : ℝ} (hxe : xe < 1 / a)
    (τ : ℝ) :
    (lostCount τ₀ hτ₀ xe).count τ =
      (insideCount τ₀ hτ₀).count τ - latestReading τ₀ (RindlerReceives a xe) τ := by
  rw [lostCount_eq, congrFun (rindler_two_clocks hτ₀ ha hxe 0).1 τ]

/-- **THEOREM** (Schwarzschild, from null rays). For a radially infalling emitter under
`OutsideSignalsGlobal`, the registrations a distant clock at `R > r_s` never receives are the
emitter's own count minus the distant record. -/
theorem schwarzschild_lost_eq {rs : ℝ} (hrs : 0 < rs) (E : Schwarzschild.RadialEmitter rs)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hG : Schwarzschild.OutsideSignalsGlobal E) {R : ℝ} (hR : rs < R)
    (τ : ℝ) :
    (lostCount τ₀ hτ₀ E.τh).count τ =
      (insideCount τ₀ hτ₀).count τ - Schwarzschild.record E τ₀ R τ := by
  rw [lostCount_eq, Schwarzschild.record_eq_outsideRecord hrs E hτ₀ hG hR]

/-! ## Temperature is a tick rate -/

/-- **THEOREM** (the Unruh temperature is `ħ` times a tick rate). A clock of proper acceleration
`a` whose tick is the thermal tick `ħ / T_U` registers, between its own proper times `τ₁` and
`τ₂`, exactly `(T_U / ħ) (τ₂ − τ₁)` ticks. -/
theorem unruh_temperature_is_tick_rate {a : ℝ} (ha : 0 < a) {ħ : ℝ} (hħ : 0 < ħ) (τ₁ τ₂ : ℝ) :
    (rindlerCount a ha _ (unruh_tickDuration_pos ha hħ)).elapsed (rindlerT a τ₁) (rindlerT a τ₂) =
      Unruh.unruhTemperature ħ a / ħ * (τ₂ - τ₁) := by
  unfold elapsed
  rw [(unruhCount_own ha hħ 0 τ₂).2, (unruhCount_own ha hħ 0 τ₁).2]
  unfold Unruh.unruhTemperature
  field_simp

/-! ## Jacobson's Clausius relation as the registration heat law -/

open Jacobson Matrix

variable {d : ℕ}

/-- **NAMED HYPOTHESIS** (null energy condition along `k`): `T_{ab} kᵃ kᵇ ≥ 0`. -/
def NullEnergy (H : HorizonGeometry d) (k : Fin d → ℝ) : Prop := 0 ≤ k ⬝ᵥ (H.T *ᵥ k)

theorem horizon_TU_pos (H : HorizonGeometry d) : 0 < H.TU := by
  rw [H.unruh_temp]; exact div_pos (mul_pos H.ħ_pos H.κ_pos) (by positivity)

/-- **THEOREM**. Under the null energy condition, the entropy `η δA` assigned to the pencil
generated by `k` is nonnegative. -/
theorem horizon_entropy_nonneg (H : HorizonThermo d) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : NullEnergy H.toHorizonGeometry k) : 0 ≤ H.η * H.deltaA k := by
  have hQ : 0 ≤ H.deltaQ k := by
    rw [H.heat_flux k hk]; exact mul_nonneg (mul_pos H.κ_pos H.c_pos).le hN
  have hc := H.clausius k hk
  have hT := horizon_TU_pos H.toHorizonGeometry
  rw [mul_assoc] at hc
  by_contra hn
  push Not at hn
  have := mul_neg_of_pos_of_neg hT hn
  linarith

/-- The registration count of one pencil: zero before it crosses, `η δA / ln 2` bits after. -/
noncomputable def pencilCount (H : HorizonThermo d) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : NullEnergy H.toHorizonGeometry k) : TickCount Bool where
  count b := if b then H.η * H.deltaA k / Real.log 2 else 0
  mono := by
    intro a b h
    have := div_nonneg (horizon_entropy_nonneg H hk hN) (Real.log_pos one_lt_two).le
    cases a <;> cases b
    · exact le_rfl
    · simpa using this
    · exact absurd h (by decide)
    · exact le_rfl

/-- One pencil of a local Rindler horizon as a registration heat ledger: count `η δA / ln 2`
bits, temperature `T_U`, heat `δQ` (`k_B = 1`). -/
noncomputable def pencilHeat (H : HorizonThermo d) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : NullEnergy H.toHorizonGeometry k) : RegistrationHeat Bool where
  count := pencilCount H hk hN
  kB := 1
  kB_pos := one_pos
  T := H.TU
  T_pos := horizon_TU_pos H.toHorizonGeometry
  ħ := H.ħ
  ħ_pos := H.ħ_pos
  heat b := if b then H.deltaQ k else 0
  clausius p q h := by
    have hl := (Real.log_pos one_lt_two).ne'
    cases p <;> cases q
    · simp [elapsed]
    · simp only [elapsed, pencilCount, ite_true, Bool.false_eq_true, ite_false, sub_zero]
      rw [H.clausius k hk]; field_simp; exact le_rfl
    · exact absurd h (by decide)
    · simp [elapsed]
  paid_only_registered p q h h0 := by
    have hl := (Real.log_pos one_lt_two).ne'
    cases p <;> cases q
    · simp
    · simp only [elapsed, pencilCount, ite_true, Bool.false_eq_true, ite_false, sub_zero] at h0 ⊢
      rw [H.clausius k hk, mul_assoc, (div_eq_zero_iff.1 h0).resolve_right hl, mul_zero]
    · exact absurd h (by decide)
    · simp

/-- **THEOREM** (Jacobson's Clausius relation is the registration heat law with equality). -/
theorem pencilHeat_reversible (H : HorizonThermo d) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : NullEnergy H.toHorizonGeometry k) : (pencilHeat H hk hN).Reversible := by
  intro p q h
  have hl := (Real.log_pos one_lt_two).ne'
  cases p <;> cases q
  · simp [pencilHeat, RegistrationHeat.entropy, elapsed]
  · simp only [pencilHeat, RegistrationHeat.entropy, elapsed, pencilCount, ite_true,
      Bool.false_eq_true, ite_false, sub_zero]
    rw [H.clausius k hk]; field_simp
  · exact absurd h (by decide)
  · simp [pencilHeat, RegistrationHeat.entropy, elapsed]

/-- **THEOREM**. The pencil ledger's temperature is `ħ` times the tick rate `κ / 2π` of a clock
accelerated at `κ` ticking at its Unruh temperature. -/
theorem pencilHeat_T (H : HorizonThermo d) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : NullEnergy H.toHorizonGeometry k) :
    (pencilHeat H hk hN).T = H.ħ * (H.κ / (2 * Real.pi)) ∧
      ∀ τ₁ τ₂ : ℝ,
        (rindlerCount H.κ H.κ_pos _ (unruh_tickDuration_pos H.κ_pos H.ħ_pos)).elapsed
            (rindlerT H.κ τ₁) (rindlerT H.κ τ₂) = (pencilHeat H hk hN).T / H.ħ * (τ₂ - τ₁) := by
  have hT : (pencilHeat H hk hN).T = Unruh.unruhTemperature H.ħ H.κ := H.unruh_temp
  refine ⟨by rw [hT, Unruh.unruhTemperature]; ring, fun τ₁ τ₂ => ?_⟩
  rw [hT]
  exact unruh_temperature_is_tick_rate H.κ_pos H.ħ_pos τ₁ τ₂

/-- Registrations lost across each pencil of a local Rindler horizon, obeying the registration
heat law at the Unruh temperature, together with the area law. -/
structure PencilRegistration (H : HorizonGeometry d) where
  /-- Bits the outside can no longer register across the pencil generated by `k`. -/
  bits : (Fin d → ℝ) → ℝ
  /-- **The registration heat law** at `T_U` (`k_B = 1`): `δQ = T_U · ln 2 · (bits)`. -/
  heat_law : ∀ k, IsNull k → H.deltaQ k = H.TU * (Real.log 2 * bits k)
  /-- **NAMED HYPOTHESIS** (area law): the entropy of the lost bits is `η δA`. -/
  area_law : ∀ k, IsNull k → Real.log 2 * bits k = H.η * H.deltaA k

/-- The registration heat law plus the area law give Jacobson's Clausius input. -/
def PencilRegistration.toThermo {H : HorizonGeometry d} (R : PencilRegistration H) :
    HorizonThermo d :=
  ⟨H, fun k hk => by rw [R.heat_law k hk, R.area_law k hk, mul_assoc]⟩

/-- **THEOREM** (Einstein from registration heat). In dimension `d ≥ 3`, the registration heat
law at the Unruh temperature and the area law give `(2π / ħη) T = R + f G` for a unique `f`. -/
theorem einstein_of_registration (hd : 3 ≤ d) {H : HorizonGeometry d} (R : PencilRegistration H) :
    ∃! f : ℝ, couplingConstant H.ħ H.η • H.T = H.R + f • minkowskiMatrix d :=
  jacobson_pointwise hd R.toThermo

/-- **CONSTRUCTION** (the converse). Every `HorizonThermo` is a `PencilRegistration` with
`η δA / ln 2` bits lost per pencil. -/
noncomputable def registration_of_thermo (H : HorizonThermo d) :
    PencilRegistration H.toHorizonGeometry where
  bits k := H.η * H.deltaA k / Real.log 2
  heat_law k hk := by
    rw [H.clausius k hk]; field_simp [(Real.log_pos one_lt_two).ne']
  area_law k _ := by field_simp [(Real.log_pos one_lt_two).ne']

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.Horizon.lostCount_eq
#print axioms Unification.RegistrationCore.Horizon.lostCount_after
#print axioms Unification.RegistrationCore.Horizon.lostCount_unending
#print axioms Unification.RegistrationCore.rindler_lost_eq
#print axioms Unification.RegistrationCore.schwarzschild_lost_eq
#print axioms Unification.RegistrationCore.unruh_temperature_is_tick_rate
#print axioms Unification.RegistrationCore.horizon_entropy_nonneg
#print axioms Unification.RegistrationCore.pencilHeat_reversible
#print axioms Unification.RegistrationCore.pencilHeat_T
#print axioms Unification.RegistrationCore.einstein_of_registration
#print axioms Unification.RegistrationCore.registration_of_thermo
