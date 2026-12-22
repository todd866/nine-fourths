import Unification.RegistrationHeat.MatterHorizon
import Unification.RegistrationHeat.LightSubstrate

/-!
# The action of a tick

Section M of `docs/archive/REGISTRATION_HEAT_LOG.md` took one tick of a registered mode to be one
full turn of its phase, and found that the horizon pricing `flux_is_lost_heat` then holds exactly
when a tick carries the action `ħ ln 2 / 2π` (`MatterSubstrate.energyIsTickCost_iff_action`),
failing for one quantum per mode by the factor `4π² / ln 2` (`MatterSubstrate.one_quantum_ticks`).
The programme's tick is not a turn: it is a registration, a merge of histories by a finite record
(`RegistrationCore.tick_iff_collapse`), priced at Landauer's floor `k_B T ln 2`. This module redoes
the count with that tick.

**§1. A turn is not a registration.** On a reversible whole the record of an overwrite cut merges
the same number of bits at every step after the first (`overwrite_merge_uniform`,
`overwrite_count_eq`); what that number is depends on the read map, not on the whole. Witness
(`Turn`): one mode's phase, read at quarter turns (`Fin 4` with `v ↦ v + 1`). The record that reads
the quarter exactly keeps count zero for ever (`Turn.exact_count`): the mode turns and nothing is
registered. The record that reads only which half the phase is in merges one bit per step, four
per turn (`Turn.half_count`). Same mode, same turns, counts `0` and `4` per turn
(`Turn.bits_per_turn_depend_on_record`). So the bits per turn are a property of the record. With
the energy of `MatterSubstrate`, they are also independent of the amplitude: the tied-up energy per unit
of M's count rate (`MatterSubstrate.countRate`) takes every positive value on one set of modes
(`actionPerTurn_free`).

**§2. What the energy does fix: a bound.** A record whose heat over a stretch is drawn from a
budget `E` registers at most `E / (k_B T ln 2)` bits (`bits_le_budget`), with equality exactly when
the whole budget leaves as heat and every bit is paid at the floor (`bits_eq_budget_iff`). At the
Unruh temperature `T = ħ κ / 2π`, for the boost energy `κ K` of boost charge `K` (energy × label,
an action), the bound is `(2π / ln 2) · K / ħ` bits (`bits_le_boostCharge`): `κ` cancels.

**§3. M's condition in invariant form.** `EnergyIsTickCost` at `T_U` is the saturation of that
bound, emitter by emitter: the lost ticks after the crossing equal `(2π / ln 2) · K / ħ`, with
`K = E (q − s)` the emitter's boost charge over the stretch (`energyIsTickCost_iff_bits`). No `κ`,
no `τ₀`, no `r` remains on the right. For tied-up patterns with action `J` per radian, the
condition `2πJ = ħ ln 2 / 2π` of `MatterSubstrate.tied_energyIsTickCost_iff` is: one turn carries
exactly one bit at the floor, `(2π / ln 2)(2πJ / ħ) = 1` (`turn_is_one_bit_iff`).

**§4. The factor `4π² / ln 2`.** It is `(2π) · (2π / ln 2)` (`four_pi_sq_decomp`): a mode carrying
one quantum has boost charge `2πħ` per turn (`one_quantum_turn_charge`), and the floor at `T_U`
gives `2π / ln 2` bits per `ħ` of boost charge, so one turn of it is worth `4π² / ln 2` floor bits
(`one_quantum_bits_per_turn`, `one_quantum_ticks_iff_bits`). `one_quantum_ticks` is therefore not
a discrepancy in the pricing: it is the number of floor bits in one turn, and says the tick that
`flux_is_lost_heat` charges is a bit at `T_U`, not a turn.

**What remains free.** No numerical constant: once the tick is a bit, `2π / ln 2` is fixed by
`T_U = ħ κ / 2π` (a field of `HorizonGeometry`, not derived here) and by `ln 2` per bit. What the
model does not supply is whether the registrations of what crosses saturate the bound (all of its
boost energy exported as heat, every bit at the floor). That is the content of `EnergyIsTickCost`
in this form, and it stays a NAMED HYPOTHESIS.

COMPARISON (not used in any proof): the Bisognano–Wichmann statement that the vacuum restricted
to a wedge has modular Hamiltonian `2π K / ħ`, i.e. entropy `2π K / ħ` nats for boost charge `K`
at equilibrium, is `(2π / ln 2) K / ħ` bits: the saturated case of §2.
-/

namespace Unification.RegistrationCore.TickAction

open Unification.RegistrationCore Unification.RegistrationCore.HorizonPencil
open TimeFromReversibleWhole LightSubstrate Real Finset

noncomputable section

/-! ## §1. A turn is not a registration -/

section Uniform

variable {Omega M : Type*} [Fintype M]

/-- **THEOREM**. For an overwrite record of a whole whose step is onto, the memories compatible
with an observation at step `k + 1` are those at step `1`. -/
theorem compatibleMem_overwrite_succ (W : ForwardWhole Omega) (hT : Function.Surjective W.T)
    (C : FiniteCut Omega M M) (hu : ∀ m o, C.u m o = o) (m₀ : M) (k : ℕ) (o : M) :
    compatibleMem W C m₀ (k + 1) o = compatibleMem W C m₀ 1 o := by
  ext m
  rw [mem_compatibleMem, mem_compatibleMem]
  constructor
  · rintro ⟨w, hm, ho⟩
    refine ⟨W.T^[k] w, ?_, ?_⟩
    · rw [recordAtF_overwrite C hu] at hm ⊢; simpa using hm
    · rw [Function.iterate_succ_apply'] at ho; simpa using ho
  · rintro ⟨v, hm, ho⟩
    obtain ⟨w, rfl⟩ := hT.iterate k v
    refine ⟨w, ?_, ?_⟩
    · rw [recordAtF_overwrite C hu] at hm ⊢; simpa using hm
    · rw [Function.iterate_succ_apply']; simpa using ho

theorem realizedObs_succ (W : ForwardWhole Omega) (hT : Function.Surjective W.T)
    {O : Type*} (C : FiniteCut Omega O M) (k : ℕ) : realizedObs W C (k + 1) = realizedObs W C 1 := by
  ext o
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨W.T^[k] w, by simp only [Function.iterate_one, ← Function.iterate_succ_apply']⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hT.iterate k v
    exact ⟨w, by simp only [Function.iterate_one, ← Function.iterate_succ_apply']⟩

/-- **THEOREM** (uniform merging). For an overwrite record of a whole whose step is onto (every
reversible whole), the bits merged at every step `k + 1` are the bits merged at step `1`. -/
theorem overwrite_merge_uniform (W : ForwardWhole Omega) (hT : Function.Surjective W.T)
    (C : FiniteCut Omega M M) (hu : ∀ m o, C.u m o = o) (m₀ : M) (k : ℕ) :
    stepMergedBits W C m₀ (k + 1) = stepMergedBits W C m₀ 1 := by
  unfold stepMergedBits stepMergedBitsAt postUpdateMem
  rw [realizedObs_succ W hT C k]
  simp only [compatibleMem_overwrite_succ W hT C hu m₀ k]

/-- **THEOREM**. At step `0` no record merges: its memory is `m₀` on every history. -/
theorem stepMergedBits_zero {O : Type*} (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) : stepMergedBits W C m₀ 0 = 0 := by
  refine (stepMergedBits_eq_zero_iff W C m₀ 0).2 fun o _ => ?_
  intro a ha b hb _
  rw [Finset.mem_coe, mem_compatibleMem] at ha hb
  obtain ⟨_, rfl, _⟩ := ha
  obtain ⟨_, rfl, _⟩ := hb
  rfl

/-- **THEOREM**. The count of an overwrite record of a whole whose step is onto is `t` times the
bits merged at step `1`, after `t + 1` steps. -/
theorem overwrite_count_eq (W : ForwardWhole Omega) (hT : Function.Surjective W.T)
    (C : FiniteCut Omega M M) (hu : ∀ m o, C.u m o = o) (m₀ : M) (t : ℕ) :
    (cutCount W C m₀).count (t + 1) = t * stepMergedBits W C m₀ 1 := by
  simp only [cutCount, updateCutTime]
  rw [Finset.sum_range_succ', stepMergedBits_zero, add_zero]
  simp only [overwrite_merge_uniform W hT C hu m₀, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

end Uniform

/-! ### Witness: one mode's phase, read at quarter turns

The whole `v ↦ v + 1` on `Fin 4`: a discretisation of the flow of one registered mode, one step
per quarter turn. It is reversible. -/
namespace Turn

/-- The mode's phase advances one quarter turn per step. -/
def whole : ForwardWhole (Fin 4) := ⟨fun v => v + 1⟩

theorem whole_surjective : Function.Surjective whole.T := fun v => ⟨v - 1, by simp [whole]⟩

/-- The record that reads the quarter exactly and overwrites. -/
def exact : FiniteCut (Fin 4) (Fin 4) (Fin 4) := ⟨id, fun _ o => o⟩

/-- The record that reads only which half of the turn the phase is in, and overwrites. -/
def half : FiniteCut (Fin 4) Bool Bool := ⟨fun v => decide (v.val < 2), fun _ o => o⟩

theorem exact_step_one : stepMergedBits whole exact 0 1 = 0 := by
  refine (stepMergedBits_eq_zero_iff whole exact 0 1).2 fun o _ => ?_
  intro a ha b hb _
  rw [Finset.mem_coe, mem_compatibleMem] at ha hb
  obtain ⟨w, rfl, hw⟩ := ha
  obtain ⟨w', rfl, hw'⟩ := hb
  rw [recordAtF_overwrite exact (fun _ _ => rfl), recordAtF_overwrite exact (fun _ _ => rfl)]
  simp only [exact, whole, Function.iterate_zero, id, Function.iterate_one] at hw hw' ⊢
  rw [← hw'] at hw
  exact add_right_cancel hw

/-- **THEOREM**. The exact record of the turning mode keeps count zero at every step: the mode
turns and nothing is registered. -/
theorem exact_count (t : ℕ) : (cutCount whole exact 0).count t = 0 := by
  cases t with
  | zero => simp [cutCount, updateCutTime]
  | succ t =>
    rw [overwrite_count_eq whole whole_surjective exact (fun _ _ => rfl), exact_step_one, mul_zero]

theorem half_compat (o : Bool) : compatibleMem whole half false 1 o = Finset.univ := by
  ext m
  simp only [Finset.mem_univ, iff_true]
  rw [mem_compatibleMem]
  have key : ∀ w : Fin 4, recordAtF whole half false 1 w = half.obs w := fun w => by
    rw [recordAtF_overwrite half (fun _ _ => rfl)]; rfl
  cases o <;> cases m
  · exact ⟨2, key 2, by decide⟩
  · exact ⟨1, key 1, by decide⟩
  · exact ⟨3, key 3, by decide⟩
  · exact ⟨0, key 0, by decide⟩

theorem half_stepAt (o : Bool) : stepMergedBitsAt whole half false 1 o = 1 := by
  unfold stepMergedBitsAt
  have hpost : postUpdateMem whole half false 1 o = {o} := by
    unfold postUpdateMem
    rw [half_compat]
    ext m; simp [half]
  rw [hpost, half_compat]
  simp

theorem half_step_one : stepMergedBits whole half false 1 = 1 := by
  have hreal : true ∈ realizedObs whole half 1 := ⟨0, by decide⟩
  apply le_antisymm
  · unfold stepMergedBits
    apply csSup_le (Set.Nonempty.image _ ⟨true, hreal⟩)
    rintro _ ⟨o, _, rfl⟩
    exact (half_stepAt o).le
  · rw [← half_stepAt true]
    exact stepMergedBitsAt_le_stepMergedBits whole half false 1 hreal

/-- **THEOREM**. The half record of the same turning mode merges one bit at every step after the
first: after `t + 1` steps its count is `t`. -/
theorem half_count (t : ℕ) : (cutCount whole half false).count (t + 1) = t := by
  rw [overwrite_count_eq whole whole_surjective half (fun _ _ => rfl), half_step_one, mul_one]

/-- **THEOREM** (the bits per turn depend on the record). Over every full turn after the first
step (four steps), the exact record of the mode registers `0` bits and the half record `4`. -/
theorem bits_per_turn_depend_on_record (t : ℕ) :
    (cutCount whole exact 0).elapsed (t + 1) (t + 5) = 0 ∧
      (cutCount whole half false).elapsed (t + 1) (t + 5) = 4 := by
  refine ⟨by simp [TickCount.elapsed, exact_count], ?_⟩
  simp only [TickCount.elapsed]
  rw [show t + 5 = (t + 4) + 1 by ring, half_count, half_count]
  push_cast; ring

end Turn

/-- **THEOREM** (the action per turn of the record's count is free). For a pattern with positive
tied-up energy and positive count rate, every positive value `A` is the tied-up energy per unit
count rate of a rescaled pattern on the same modes: the record's count fixes no action. -/
theorem actionPerTurn_free {ι : Type*} [Fintype ι] (s : Finset Nat.Primes)
    (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (ht : 0 < MatterSubstrate.tied s κ a)
    (hc : 0 < MatterSubstrate.countRate s κ a) {A : ℝ} (hA : 0 < A) :
    ∃ c : ℂ, c ≠ 0 ∧ MatterSubstrate.tied s κ (c • a) = A * MatterSubstrate.countRate s κ (c • a) := by
  set x : ℝ := A * MatterSubstrate.countRate s κ a / MatterSubstrate.tied s κ a
  have hx : 0 < x := by positivity
  refine ⟨((Real.sqrt x : ℝ) : ℂ), by exact_mod_cast (Real.sqrt_pos.2 hx).ne', ?_⟩
  rw [MatterSubstrate.tied_smul, MatterSubstrate.countRate_smul s κ a
    (by exact_mod_cast (Real.sqrt_pos.2 hx).ne')]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx.le]
  simp only [x]; field_simp

/-! ## §2. What the energy fixes: a bound -/

section Budget

variable {P : Type*} [Preorder P] (R : RegistrationHeat P)

/-- **THEOREM** (the budget bound). If the heat a record exports over a stretch is drawn from a
budget `E`, it registers at most `E / (k_B T ln 2)` bits over that stretch. -/
theorem bits_le_budget {p q : P} (hpq : p ≤ q) {E : ℝ} (hE : R.heat q - R.heat p ≤ E) :
    R.count.elapsed p q ≤ E / R.bitCost := by
  rw [le_div_iff₀ R.bitCost_pos, mul_comm]
  linarith [R.heat_ge_bitCost hpq]

/-- **THEOREM** (saturation). Under the budget, the record registers exactly `E / (k_B T ln 2)`
bits exactly when the whole budget leaves as heat and every bit is paid at the floor. -/
theorem bits_eq_budget_iff {p q : P} (hpq : p ≤ q) {E : ℝ} (hE : R.heat q - R.heat p ≤ E) :
    R.count.elapsed p q = E / R.bitCost ↔
      R.heat q - R.heat p = E ∧ R.heat q - R.heat p = R.bitCost * R.count.elapsed p q := by
  have hb := R.bitCost_pos
  have hf := R.heat_ge_bitCost hpq
  rw [eq_div_iff hb.ne', mul_comm]
  constructor
  · intro h; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; linarith

/-- **THEOREM**. At the Unruh temperature the floor price of boost energy `κ K` is
`(2π / ln 2) · K / ħ` bits: `κ` cancels. -/
theorem unruh_floor_bits {ħ κ T K : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ)
    (hT : T = ħ * κ / (2 * Real.pi)) :
    κ * K / (T * Real.log 2) = 2 * Real.pi / Real.log 2 * (K / ħ) := by
  have hpi := Real.pi_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [hT]; field_simp

/-- **THEOREM** (the bound in boost charge). A record with `k_B = 1` at the Unruh temperature,
whose heat over a stretch is drawn from boost energy `κ K`, registers at most
`(2π / ln 2) · K / ħ` bits over it. -/
theorem bits_le_boostCharge (hkB : R.kB = 1) {κ : ℝ} (hκ : 0 < κ)
    (hT : R.T = R.ħ * κ / (2 * Real.pi)) {p q : P} (hpq : p ≤ q) {K : ℝ}
    (hE : R.heat q - R.heat p ≤ κ * K) :
    R.count.elapsed p q ≤ 2 * Real.pi / Real.log 2 * (K / R.ħ) := by
  have h := bits_le_budget R hpq hE
  rwa [RegistrationHeat.bitCost, hkB, one_mul, unruh_floor_bits R.ħ_pos hκ hT] at h

end Budget

/-! ## §3. M's condition in invariant form -/

/-- **THEOREM** (`EnergyIsTickCost` in invariant form). At `T = ħ κ / 2π`, for emitters crossing at
labels `s i` on a pencil ending at `q ≠ s i`, `EnergyIsTickCost` holds exactly when each emitter's
lost ticks are `(2π / ln 2) · K / ħ`, with `K = E (q − s)` its boost charge over the stretch. The
right side contains no `κ`, `r` or `τ₀`: it is the saturated budget bound (`bits_le_boostCharge`). -/
theorem energyIsTickCost_iff_bits {ι : Type*} {S : Finset ι} {ħ κ T r τ₀ q : ℝ} (hħ : 0 < ħ)
    (hκ : 0 < κ) (hT : T = ħ * κ / (2 * Real.pi)) (E s : ι → ℝ) (hw : ∀ i ∈ S, q - s i ≠ 0) :
    EnergyIsTickCost S κ T r τ₀ E ↔
      ∀ i ∈ S, lostTicksAt r τ₀ q (s i) = 2 * Real.pi / Real.log 2 * (E i * (q - s i) / ħ) := by
  unfold EnergyIsTickCost
  refine forall₂_congr fun i hi => ?_
  have hpi := Real.pi_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set x := r / τ₀
  have hL : lostTicksAt r τ₀ q (s i) = x * (q - s i) := by
    simp only [lostTicksAt, x]; ring
  have key1 : κ * E i - T * Real.log 2 * x =
      κ * ħ * Real.log 2 / (2 * Real.pi) * (2 * Real.pi * E i / (ħ * Real.log 2) - x) := by
    rw [hT]; field_simp
  have key2 : x * (q - s i) - 2 * Real.pi / Real.log 2 * (E i * (q - s i) / ħ) =
      (q - s i) * (x - 2 * Real.pi * E i / (ħ * Real.log 2)) := by
    field_simp
  have h1 : κ * ħ * Real.log 2 / (2 * Real.pi) ≠ 0 := by positivity
  rw [hL, ← sub_eq_zero, key1, ← sub_eq_zero (a := x * (q - s i)), key2, mul_eq_zero,
    mul_eq_zero, or_iff_right h1, or_iff_right (hw i hi), sub_eq_zero, sub_eq_zero, eq_comm]

/-- **THEOREM** (M's tied-up condition: a turn is one bit). For a registered mode of action `J` per
radian (energy `ω J`, action `2πJ` per turn), the condition `2πJ = ħ ln 2 / 2π` of
`MatterSubstrate.tied_energyIsTickCost_iff` says exactly that one turn is worth one floor bit at
`T_U`: `(2π / ln 2)(2πJ / ħ) = 1`. -/
theorem turn_is_one_bit_iff {ħ J : ℝ} (hħ : 0 < ħ) :
    2 * Real.pi * J = ħ * Real.log 2 / (2 * Real.pi) ↔
      2 * Real.pi / Real.log 2 * (2 * Real.pi * J / ħ) = 1 := by
  have hpi := Real.pi_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · intro h; rw [h]; field_simp
  · intro h; field_simp at h ⊢; exact h

/-! ## §4. The factor `4π² / ln 2` -/

/-- **THEOREM** (arithmetic). `4π² / ln 2 = (2π) · (2π / ln 2)`. -/
theorem four_pi_sq_decomp : 4 * Real.pi ^ 2 / Real.log 2 = 2 * Real.pi * (2 * Real.pi / Real.log 2) := by
  ring

/-- **THEOREM**. A mode with one quantum, energy `ħ ω`, has boost charge `2πħ` over one turn
(label `2π / ω`). -/
theorem one_quantum_turn_charge {ħ ω : ℝ} (hω : ω ≠ 0) : ħ * ω * (2 * Real.pi / ω) = 2 * Real.pi * ħ := by
  field_simp

/-- **THEOREM**. One turn of a one-quantum mode is worth `4π² / ln 2` floor bits at `T_U`:
`(2π / ln 2) · (boost charge per turn) / ħ`. -/
theorem one_quantum_bits_per_turn {ħ ω : ℝ} (hħ : 0 < ħ) (hω : ω ≠ 0) :
    2 * Real.pi / Real.log 2 * (ħ * ω * (2 * Real.pi / ω) / ħ) = 4 * Real.pi ^ 2 / Real.log 2 := by
  rw [one_quantum_turn_charge hω]
  field_simp; ring

/-- **THEOREM** (`one_quantum_ticks` read as bits). The tick rate that `one_quantum_ticks` requires,
`(4π² / ln 2) ν` for a mode of energy `2πħν`, is the floor-bit rate at `T_U`:
`(2π / ln 2) · (energy per label) / ħ`. -/
theorem one_quantum_ticks_iff_bits {ħ ν x : ℝ} (hħ : 0 < ħ) :
    x = 4 * Real.pi ^ 2 / Real.log 2 * ν ↔
      x = 2 * Real.pi / Real.log 2 * (2 * Real.pi * ħ * ν / ħ) := by
  have : 2 * Real.pi / Real.log 2 * (2 * Real.pi * ħ * ν / ħ) = 4 * Real.pi ^ 2 / Real.log 2 * ν := by
    field_simp; ring
  rw [this]

end

end Unification.RegistrationCore.TickAction

#print axioms Unification.RegistrationCore.TickAction.compatibleMem_overwrite_succ
#print axioms Unification.RegistrationCore.TickAction.realizedObs_succ
#print axioms Unification.RegistrationCore.TickAction.overwrite_merge_uniform
#print axioms Unification.RegistrationCore.TickAction.stepMergedBits_zero
#print axioms Unification.RegistrationCore.TickAction.overwrite_count_eq
#print axioms Unification.RegistrationCore.TickAction.Turn.whole_surjective
#print axioms Unification.RegistrationCore.TickAction.Turn.exact_step_one
#print axioms Unification.RegistrationCore.TickAction.Turn.exact_count
#print axioms Unification.RegistrationCore.TickAction.Turn.half_compat
#print axioms Unification.RegistrationCore.TickAction.Turn.half_stepAt
#print axioms Unification.RegistrationCore.TickAction.Turn.half_step_one
#print axioms Unification.RegistrationCore.TickAction.Turn.half_count
#print axioms Unification.RegistrationCore.TickAction.Turn.bits_per_turn_depend_on_record
#print axioms Unification.RegistrationCore.TickAction.actionPerTurn_free
#print axioms Unification.RegistrationCore.TickAction.bits_le_budget
#print axioms Unification.RegistrationCore.TickAction.bits_eq_budget_iff
#print axioms Unification.RegistrationCore.TickAction.unruh_floor_bits
#print axioms Unification.RegistrationCore.TickAction.bits_le_boostCharge
#print axioms Unification.RegistrationCore.TickAction.energyIsTickCost_iff_bits
#print axioms Unification.RegistrationCore.TickAction.turn_is_one_bit_iff
#print axioms Unification.RegistrationCore.TickAction.four_pi_sq_decomp
#print axioms Unification.RegistrationCore.TickAction.one_quantum_turn_charge
#print axioms Unification.RegistrationCore.TickAction.one_quantum_bits_per_turn
#print axioms Unification.RegistrationCore.TickAction.one_quantum_ticks_iff_bits
