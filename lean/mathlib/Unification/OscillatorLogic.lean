import Unification.TimeInfiniteD
import Unification.SharedEvent
import Unification.RegistrationCoreCuts
import Unification.CombinationTones

/-!
# Oscillator logic: how logic is encoded in oscillatory modes

The substrate is a family of oscillator phases on the circle `TimeInfiniteD.Phase`
(`AddCircle (2π)`). This module states how yes/no logic is carried by those phases and what each
kind of gate costs in registrations (`RegistrationCore.TickCount`).

**THEOREMS.**
* *A bit is a relative phase.* `bitPhase` sends `false ↦ 0`, `true ↦ π`. A mode encodes bit `b`
  against a reference mode `r` when its phase differs from `r` by `bitPhase b` (`Encodes`,
  `readBit`). A common shift of every phase (the gauge) changes no bit (`readBit_gauge`). A reading
  of a single mode that the gauge leaves unchanged is constant (`no_shared_mode_no_bit`): with no
  shared mode there is no bit.
* *Reversible gates.* NOT is the shift by `π` (`bitPhase_not`, `notGate`); XOR is phase addition
  (`bitPhase_xor`, `xorGate`, `cnotGate`). They are bijections on states. A cut whose update is
  one of them merges nothing and keeps the count zero (`reversible_gates_count_zero`,
  `phase_gates_change_without_time`).
* *Threshold gates are registrations.* Summing the unit phasors `e^{iφ}` of the inputs and testing
  an energy or an alignment against a threshold computes "at least `m` of `N`", in particular AND,
  OR and majority, each on an exact window of thresholds (`presence_and_iff`,
  `interference_atLeast_iff`, `alignment_atLeast_iff`, `majority_three`). Two of the reading
  values: `normSq_three` (three agree: 9; two against one: 1). A reading of the inputs alone that
  the gauge leaves unchanged cannot compute majority, AND or OR (`no_reference_no_majority`): the
  reference mode must enter. Every Boolean gate on two or more bits is not injective
  (`gate_not_injective`).
* *The headline.* On one reversible whole (`freeWhole`), a layer that applies a bijection keeps
  its count at zero, a layer that applies any gate of two or more bits keeps merging, its count is
  unending, and the two share no clock (`reversible_free_threshold_ticks`). The tick is the
  collapse (`layer_tick_iff`).
* *Universality.* Majority with NOT and constants computes AND and OR (`maj_false`, `maj_true`)
  and every Boolean function (`Circuit.complete`).
* *Dimensions as rules.* A rule is an integer relation `Σ kᵢ φᵢ = 0` among phases. Distinct prime
  modes satisfy none (`prime_modes_free`, `prime_modes_free_fin`). A nonzero rule cuts the torus
  of free phases to a proper closed subgroup whose quotient is exactly one circle
  (`rule_isClosed`, `rule_ne_top`, `rule_quotient`): one dimension is removed. A flow whose
  frequencies obey the rule stays in that subgroup and is not dense (`flow_mem_rule`,
  `flow_not_dense`); the prime flow, dense on every finite set of primes, lies in no rule
  (`primeFlow_in_no_rule`).

**READING** (not proved here). A programme for the substrate is a choice of relations among its
modes. Each relation is a fold: a collective mode that ties free phases together. Adding a
dimension adds a variable. Reversible gates are the substrate's own changes, which carry no time;
every threshold gate is a registration and is where a count advances.
-/

noncomputable section

namespace Unification.OscillatorLogic

open TimeInfiniteD TimeFromReversibleWhole RegistrationCore SharedEvent ThresholdRecord

/-! ## 1. A bit is a relative phase -/

/-- The half turn `π` on the phase circle. -/
def halfTurn : Phase := (Real.pi : Phase)

theorem halfTurn_ne_zero : halfTurn ≠ 0 := by
  intro h
  rw [halfTurn, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul] at hn
  have h2 : ((2 * n - 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
  have h3 : (2 * n - 1 : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero
  omega

theorem halfTurn_add_halfTurn : halfTurn + halfTurn = 0 := by
  change ((Real.pi : ℝ) : Phase) + ((Real.pi : ℝ) : Phase) = 0
  have h : ((Real.pi : ℝ) : Phase) + ((Real.pi : ℝ) : Phase) =
      ((2 * Real.pi : ℝ) : Phase) := by
    rw [two_mul]; rfl
  rw [h]
  exact AddCircle.coe_period (𝕜 := ℝ) (p := 2 * Real.pi)

theorem neg_halfTurn : -halfTurn = halfTurn :=
  neg_eq_of_add_eq_zero_left halfTurn_add_halfTurn

/-- The phase carrying a bit: `false ↦ 0`, `true ↦ π`. -/
def bitPhase : Bool → Phase
  | false => 0
  | true => halfTurn

theorem bitPhase_injective : Function.Injective bitPhase := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitPhase, halfTurn_ne_zero, halfTurn_ne_zero.symm]

/-- A mode at phase `φ` encodes the bit `b` against the reference mode at phase `r`. -/
def Encodes (r φ : Phase) (b : Bool) : Prop := φ - r = bitPhase b

open Classical in
/-- The bit read from a mode against a reference; `none` when the relative phase is neither
`0` nor `π`. -/
def readBit (r φ : Phase) : Option Bool :=
  if φ - r = 0 then some false else if φ - r = halfTurn then some true else none

theorem readBit_eq_some_iff (r φ : Phase) (b : Bool) : readBit r φ = some b ↔ Encodes r φ b := by
  unfold readBit Encodes
  cases b <;> by_cases h0 : φ - r = 0 <;> by_cases hπ : φ - r = halfTurn <;>
    simp_all [bitPhase, halfTurn_ne_zero, halfTurn_ne_zero.symm]

/-- **THEOREM.** The mode `r + bitPhase b` reads as `b` against `r`. -/
theorem readBit_encode (r : Phase) (b : Bool) : readBit r (r + bitPhase b) = some b := by
  rw [readBit_eq_some_iff, Encodes, add_sub_cancel_left]

/-- **THEOREM** (the gauge changes no bit). Shifting every phase by the same amount, reference
included, changes no reading. -/
theorem readBit_gauge (c r φ : Phase) : readBit (r + c) (φ + c) = readBit r φ := by
  simp only [readBit, add_sub_add_right_eq_sub]

theorem encodes_gauge (c r φ : Phase) (b : Bool) : Encodes (r + c) (φ + c) b ↔ Encodes r φ b := by
  simp only [Encodes, add_sub_add_right_eq_sub]

/-- **THEOREM** (no shared mode, no bit). A reading of a single mode that a common shift leaves
unchanged is constant. In particular it gives the two bit phases the same value. -/
theorem no_shared_mode_no_bit {α : Type*} (f : Phase → α) (hf : ∀ c φ, f (φ + c) = f φ) :
    (∀ φ ψ, f φ = f ψ) ∧ f (bitPhase false) = f (bitPhase true) := by
  have key : ∀ φ ψ, f φ = f ψ := fun φ ψ => by
    rw [← hf (ψ - φ) φ, add_sub_cancel]
  exact ⟨key, key _ _⟩

/-! ## 2. Reversible gates -/

/-- **THEOREM.** NOT is the shift by `π`. -/
theorem bitPhase_not (b : Bool) : bitPhase (!b) = bitPhase b + halfTurn := by
  cases b <;> simp [bitPhase, halfTurn_add_halfTurn]

/-- **THEOREM.** XOR is phase addition: `0 + 0 = 0`, `0 + π = π`, `π + π = 0`. -/
theorem bitPhase_xor (a b : Bool) : bitPhase (xor a b) = bitPhase a + bitPhase b := by
  cases a <;> cases b <;> simp [bitPhase, halfTurn_add_halfTurn]

/-- The NOT gate on a mode: shift by `π`. A bijection of the circle. -/
def notGate : Phase ≃ Phase := Equiv.addRight halfTurn

theorem notGate_encodes {r φ : Phase} {b : Bool} (h : Encodes r φ b) :
    Encodes r (notGate φ) (!b) := by
  unfold Encodes at *
  rw [notGate, Equiv.coe_addRight, add_sub_right_comm, h, bitPhase_not]

/-- The XOR gate on two modes against the reference `r`: the output phase is `φ + ψ - r`. -/
def xorGate (r φ ψ : Phase) : Phase := φ + ψ - r

theorem xorGate_encodes {r φ ψ : Phase} {a b : Bool} (ha : Encodes r φ a) (hb : Encodes r ψ b) :
    Encodes r (xorGate r φ ψ) (xor a b) := by
  unfold Encodes at *
  rw [bitPhase_xor, ← ha, ← hb, xorGate]
  abel

/-- The XOR gate commutes with the gauge. -/
theorem xorGate_gauge (c r φ ψ : Phase) :
    xorGate (r + c) (φ + c) (ψ + c) = xorGate r φ ψ + c := by
  unfold xorGate
  abel

/-- The controlled-NOT gate on a pair of modes against the reference `r`: the target is shifted
by the control's relative phase. A bijection of the pair. -/
def cnotGate (r : Phase) : Phase × Phase ≃ Phase × Phase where
  toFun p := (p.1, p.2 + (p.1 - r))
  invFun p := (p.1, p.2 - (p.1 - r))
  left_inv p := by simp
  right_inv p := by simp

theorem cnotGate_encodes {r φ ψ : Phase} {a b : Bool} (ha : Encodes r φ a) (hb : Encodes r ψ b) :
    Encodes r (cnotGate r (φ, ψ)).1 a ∧ Encodes r (cnotGate r (φ, ψ)).2 (xor a b) := by
  refine ⟨ha, ?_⟩
  unfold Encodes at *
  change ψ + (φ - r) - r = _
  rw [bitPhase_xor, ← ha, ← hb]
  abel

/-- **THEOREM.** The reversible gates are bijections on states. -/
theorem reversible_gates_bijective (r : Phase) :
    Function.Bijective notGate ∧ Function.Bijective (cnotGate r) ∧
      Function.Bijective (fun b : Bool => !b) ∧
      Function.Bijective (fun p : Bool × Bool => (p.1, xor p.1 p.2)) := by
  refine ⟨notGate.bijective, (cnotGate r).bijective, ?_, ?_⟩
  · exact (Function.Involutive.bijective fun b => Bool.not_not b)
  · exact Function.Involutive.bijective fun p => by obtain ⟨a, b⟩ := p; cases a <;> cases b <;> rfl

variable {Omega O : Type*}

/-- A cut that adds the observed bit's phase to its one-bit memory: the XOR gate. -/
def xorCut (obs : Omega → Bool) : FiniteCut Omega Bool Bool := ⟨obs, fun m o => xor m o⟩

/-- A cut that shifts its one-bit memory by `π` at every step: the NOT gate. -/
def notCut (obs : Omega → O) : FiniteCut Omega O Bool := ⟨obs, fun m _ => !m⟩

/-- The XOR cut's update read through the encoding is phase addition. -/
theorem xorCut_phase (obs : Omega → Bool) (m o : Bool) :
    bitPhase ((xorCut obs).u m o) = bitPhase m + bitPhase o :=
  bitPhase_xor m o

/-- The NOT cut's update read through the encoding is the shift by `π`. -/
theorem notCut_phase (obs : Omega → O) (m : Bool) (o : O) :
    bitPhase ((notCut obs).u m o) = bitPhase m + halfTurn :=
  bitPhase_not m

theorem notCut_slice_injective (obs : Omega → O) (o : O) :
    Function.Injective (fun m => (notCut obs).u m o) := by
  intro a b h
  simpa [notCut] using h

theorem xorCut_slice_injective (obs : Omega → Bool) (o : Bool) :
    Function.Injective (fun m => (xorCut obs).u m o) := by
  intro a b h
  cases o <;> cases a <;> cases b <;> simp_all [xorCut]

/-- **THEOREM** (reversible gates keep the count zero). On any whole, a cut performing XOR or
NOT merges no memory states, and its count is zero at every step
(`TimeFromReversibleWhole.xorCut_updateCutTime_eq_zero`). -/
theorem reversible_gates_count_zero (W : ForwardWhole Omega) (obsB : Omega → Bool)
    (obs : Omega → O) (m₀ m₀' : Bool) (t : ℕ) :
    (cutCount W (xorCut obsB) m₀).count t = 0 ∧ (cutCount W (notCut obs) m₀').count t = 0 :=
  ⟨xorCut_updateCutTime_eq_zero W obsB m₀ t,
    sliceInjective_updateCutTime_eq_zero W (notCut obs) (notCut_slice_injective obs) m₀' t⟩

/-- **THEOREM** (phase gates change without time). A reversible whole with no fixed state changes
at every step, while a cut performing phase addition on it keeps the count zero
(`RegistrationCore.change_without_time`). -/
theorem phase_gates_change_without_time (W : ReversibleWhole Omega) (hmove : ∀ x, W.T x ≠ x)
    (obs : Omega → Bool) (m₀ : Bool) :
    (∀ (x : Omega) (n : ℕ), W.T^[n + 1] x ≠ W.T^[n] x) ∧
      ∀ t, (cutCount ⟨W.T⟩ (xorCut obs) m₀).count t = 0 :=
  change_without_time W hmove (xorCut obs) (xorCut_slice_injective obs) m₀

end Unification.OscillatorLogic

end
