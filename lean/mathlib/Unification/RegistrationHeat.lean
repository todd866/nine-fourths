import Unification.RegistrationHeat.Law
import Unification.RegistrationHeat.Collapse
import Unification.RegistrationHeat.ClockCost
import Unification.RegistrationHeat.Horizon
import Unification.RegistrationClock

/-!
# One heat law for a quantum collapse and for a horizon

`RegistrationCore.RegistrationHeat` (in `RegistrationHeat/Law.lean`) is a count of registrations
in bits, a temperature, and a heat ledger obeying `δQ ≥ T · k_B ln 2 · ΔN` with no heat where the
count does not advance. This module collects its instances and states the law once for them.

**Instances.**
1. `QuantumHistory.quantumHeat` (`RegistrationHeat/Collapse.lean`): a finite quantum history of
   unitaries and pinchings; count = von Neumann entropy produced, in bits; reversible. It is the
   floor of every implementation whose labels enter a full record of finite capacity
   (`RecordedQuantumHistory.quantum_heat_law`, `RegistrationHeat/QuantumBound.lean`).
2. `cutHeat`: a finite cut of a reversible whole; count = bits merged (`cutCount`); the Landauer
   floor, which every implementation of each step pays (`cut_step_heat_ge`).
3. `pencilHeat` (`RegistrationHeat/Horizon.lean`): one pencil of a local Rindler horizon under the
   null energy condition; count = `η δA / ln 2`; temperature `T_U`; heat `δQ`; reversible.
4. `clockHeat` (here): one place of a `RegistrationClock`; count = ticks, one bit each; heat = the
   heat of the write-and-reset cycles; the Landauer inequality from the second law. In a static
   field at Tolman–Ehrenfest equilibrium its thermal rate times the lapse is the same at every
   place (`clockHeat_tickRate_mul_lapse`), and deeper places register faster
   (`clockHeat_tickRate_deeper`): gravity as a gradient of registration rate.

**THEOREM** `one_heat_law`. For a quantum history and a horizon pencil, the heat between any two
moments is `k_B T ln 2 ×` the registrations, and it is zero exactly when the count does not
advance; for the quantum history this is exactly when the state carries no coherence across the
blocks the cut distinguishes, and for the pencil exactly when `δA = 0`. The horizon's temperature
is `ħ` times the tick rate of a clock accelerated at `κ` at its Unruh temperature.

**THEOREM** `no_registration_no_heat_no_time`. For every instance: between two moments, no heat
is exported if and only if no registration is made, if and only if no time passes for that
system.

**NAMED HYPOTHESES** used anywhere in this family: `NullEnergy` (the pencil's count is monotone),
`PencilRegistration.area_law` (entropy proportional to area, for the Einstein equation),
`SpeedLimit` (Margolus–Levitin, for the crossover rate), and the existing
`Schwarzschild.OutsideSignalsGlobal` for the Schwarzschild lost count.
-/

namespace Unification.RegistrationCore

open Finset

/-! ## The registration clock as a ledger -/

/-- One place `x` of a registration clock: one bit per tick, heat from the write-and-reset cycles
in the bath at `T x`. -/
noncomputable def clockHeat {M : Type*} (C : RegistrationClock M) (x : M) : RegistrationHeat ℕ where
  count := ⟨fun n => (n : ℝ), Nat.mono_cast⟩
  kB := C.kB
  kB_pos := C.kB_pos
  T := C.T x
  T_pos := C.T_pos x
  ħ := C.ħ
  ħ_pos := C.ħ_pos
  heat := C.heat x
  clausius p q h := by
    simp only [TickCount.elapsed]
    rw [RegistrationClock.heat, RegistrationClock.heat, ← Finset.sum_Ico_eq_sub _ h]
    have hs := Finset.card_nsmul_le_sum (Ico p q) (C.tickHeat x) (C.kB * C.T x * Real.log 2)
      fun i _ => C.tickHeat_ge x i
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h] at hs
    linarith
  paid_only_registered p q h h0 := by
    simp only [TickCount.elapsed, sub_eq_zero, Nat.cast_inj] at h0
    rw [h0, sub_self]

theorem clockHeat_tickRate {M : Type*} (C : RegistrationClock M) (x : M) :
    (clockHeat C x).tickRate = C.tickRate x := rfl

/-- **THEOREM** (Tolman–Ehrenfest as one registration rate). At equilibrium in a static field, the
thermal registration rate at each place times its lapse is `k_B T∞ / ħ`, the same everywhere. -/
theorem clockHeat_tickRate_mul_lapse {M : Type*} (S : StaticRegistrationClock M) (x : M) :
    (clockHeat S.toRegistrationClock x).tickRate * S.N x = S.kB * S.Tinf / S.ħ :=
  S.tickRate_mul_lapse x

/-- **THEOREM** (gravity as a gradient of registration rate). Where the lapse is smaller, the
registration rate is higher, and so is the Landauer floor per tick. -/
theorem clockHeat_tickRate_deeper {M : Type*} (S : StaticRegistrationClock M) {x y : M}
    (hxy : S.N y < S.N x) :
    (clockHeat S.toRegistrationClock x).tickRate < (clockHeat S.toRegistrationClock y).tickRate ∧
      (clockHeat S.toRegistrationClock x).bitCost < (clockHeat S.toRegistrationClock y).bitCost := by
  refine ⟨S.tickRate_deeper hxy, ?_⟩
  have hT := S.temperature_deeper hxy
  simp only [RegistrationHeat.bitCost, clockHeat]
  have := mul_lt_mul_of_pos_left hT S.kB_pos
  exact mul_lt_mul_of_pos_right this (Real.log_pos one_lt_two)

/-! ## One law -/

/-- **THEOREM** (no registration ⇔ no heat ⇔ no time). For any registration heat ledger, between
two moments: no heat is exported exactly when the count does not advance, and the count is the
system's time. -/
theorem no_registration_no_heat_no_time {P : Type*} [Preorder P] (R : RegistrationHeat P)
    {p q : P} (h : p ≤ q) :
    (R.heat q - R.heat p = 0 ↔ R.count.elapsed p q = 0) ∧
      (0 < R.heat q - R.heat p ↔ 0 < R.count.elapsed p q) :=
  ⟨R.heat_eq_zero_iff h, R.heat_pos_iff h⟩

open MeasurementAsErasure Jacobson Kinematics

/-- **THEOREM** (one heat law for a quantum collapse and for a horizon). Let `Hq` be a finite
quantum history at temperature `T`, and let `k` generate a pencil of a local Rindler horizon `Hh`
satisfying the null energy condition. Then:
* both ledgers are reversible: heat between two moments is `k_B T ln 2 ×` the registrations;
* the quantum ledger exports heat at step `j` exactly when the state before the pinching has
  coherence across blocks, and none exactly when it is block-diagonal;
* the horizon ledger exports heat exactly when `η δA > 0`, and its temperature `T_U` is `ħ` times
  the tick rate `κ / 2π` of the Unruh count;
* for both, no heat ⇔ no registration. -/
theorem one_heat_law {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (Hq : QuantumHistory ι β) {kB T ħ : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ)
    {d : ℕ} (Hh : HorizonThermo d) {k : Fin d → ℝ} (hnull : IsNull k)
    (hN : NullEnergy Hh.toHorizonGeometry k) :
    -- the same law, with equality, for both
    (∀ p q, p ≤ q → (Hq.quantumHeat hk hT hħ).heat q - (Hq.quantumHeat hk hT hħ).heat p =
        (Hq.quantumHeat hk hT hħ).bitCost * (Hq.quantumHeat hk hT hħ).count.elapsed p q) ∧
    (∀ p q, p ≤ q → (pencilHeat Hh hnull hN).heat q - (pencilHeat Hh hnull hN).heat p =
        (pencilHeat Hh hnull hN).bitCost * (pencilHeat Hh hnull hN).count.elapsed p q) ∧
    -- quantum: heat ⇔ collapse
    (∀ j, (0 < (Hq.quantumHeat hk hT hħ).heat (j + 1) - (Hq.quantumHeat hk hT hħ).heat j ↔
        ∃ i i', Hq.blk j i ≠ Hq.blk j i' ∧ (Hq.pre j).mat i i' ≠ 0) ∧
      ((Hq.quantumHeat hk hT hħ).heat (j + 1) - (Hq.quantumHeat hk hT hħ).heat j = 0 ↔
        IsBlockDiagonal (Hq.blk j) (Hq.pre j).mat)) ∧
    -- horizon: heat ⇔ area, temperature = ħ × Unruh tick rate
    ((0 < (pencilHeat Hh hnull hN).heat true - (pencilHeat Hh hnull hN).heat false ↔
        0 < Hh.η * Hh.deltaA k) ∧
      (pencilHeat Hh hnull hN).T = Hh.ħ * (Hh.κ / (2 * Real.pi))) := by
  refine ⟨fun p q h => (Hq.quantumHeat_reversible hk hT hħ).heat_eq h,
    fun p q h => (pencilHeat_reversible Hh hnull hN).heat_eq h, fun j => ⟨Hq.quantum_heat_pos_iff
      hk hT hħ j, ?_⟩, ?_, (pencilHeat_T Hh hnull hN).1⟩
  · rw [RegistrationHeat.heat_eq_zero_iff _ (Nat.le_succ j)]
    exact Hq.quantum_no_tick_iff j
  · rw [RegistrationHeat.heat_pos_iff _ (show false ≤ true by decide)]
    simp only [pencilHeat, pencilCount, TickCount.elapsed, ite_true, Bool.false_eq_true, ite_false,
      sub_zero]
    exact div_pos_iff_of_pos_right (Real.log_pos one_lt_two)

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.clockHeat
#print axioms Unification.RegistrationCore.clockHeat_tickRate_mul_lapse
#print axioms Unification.RegistrationCore.clockHeat_tickRate_deeper
#print axioms Unification.RegistrationCore.no_registration_no_heat_no_time
#print axioms Unification.RegistrationCore.one_heat_law
