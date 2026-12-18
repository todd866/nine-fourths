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

/-! ## 3. Threshold gates are registrations -/

/-- The unit phasor `e^{iφ}` of a phase. -/
def phasor (φ : Phase) : ℂ := (AddCircle.toCircle φ : ℂ)

theorem phasor_add (φ ψ : Phase) : phasor (φ + ψ) = phasor φ * phasor ψ := by
  simp [phasor, AddCircle.toCircle_add]

theorem phasor_zero : phasor 0 = 1 := by simp [phasor]

theorem norm_phasor (φ : Phase) : ‖phasor φ‖ = 1 := by simp [phasor]

theorem phasor_halfTurn : phasor halfTurn = -1 := by
  rw [phasor, halfTurn, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h : 2 * Real.pi / (2 * Real.pi) * Real.pi = Real.pi := by
    field_simp
  rw [h]
  exact Complex.exp_pi_mul_I

theorem phasor_bitPhase (b : Bool) : phasor (bitPhase b) = if b then -1 else 1 := by
  cases b <;> simp [bitPhase, phasor_zero, phasor_halfTurn]

variable {N : ℕ}

/-- The register `b` written into `N` modes against the reference `r`. -/
def encode (r : Phase) (b : Fin N → Bool) : Fin N → Phase := fun i => r + bitPhase (b i)

theorem encode_encodes (r : Phase) (b : Fin N → Bool) (i : Fin N) : Encodes r (encode r b i) (b i) :=
  add_sub_cancel_left r _

/-- Number of `true` bits in a register. -/
def ones (b : Fin N → Bool) : ℕ := (Finset.univ.filter fun i => b i = true).card

theorem ones_le (b : Fin N → Bool) : ones b ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem ones_true : ones (fun _ : Fin N => true) = N := by simp [ones]

theorem ones_false : ones (fun _ : Fin N => false) = 0 := by simp [ones]

theorem exists_ones {j : ℕ} (hj : j ≤ N) : ∃ b : Fin N → Bool, ones b = j :=
  ⟨fun i => decide (i.val < j), by simp [ones, Fin.card_filter_val_lt, hj]⟩

theorem sum_sign (b : Fin N → Bool) :
    ∑ i, (if b i then (-1 : ℂ) else 1) = (N : ℂ) - 2 * ones b := by
  have h : ∀ i, (if b i then (-1 : ℂ) else 1) = 1 - 2 * (if b i = true then 1 else 0) := by
    intro i; cases b i <;> norm_num
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, ones]
  simp

theorem sum_phasor_encode (r : Phase) (b : Fin N → Bool) :
    ∑ i, phasor (encode r b i) = phasor r * ((N : ℂ) - 2 * ones b) := by
  simp only [encode, phasor_add, ← Finset.mul_sum, phasor_bitPhase, sum_sign]

/-! ### A threshold on a count of inputs -/

/-- The "at least `m` of `N`" gate. -/
def atLeast (m : ℕ) (b : Fin N → Bool) : Bool := decide (m ≤ ones b)

theorem atLeast_all (b : Fin N → Bool) : atLeast N b = decide (∀ i, b i = true) := by
  have h : N ≤ ones b ↔ ∀ i, b i = true := by
    constructor
    · intro h i
      by_contra hi
      have hlt := Finset.card_lt_card ((Finset.filter_ssubset (p := fun i => b i = true)).mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      exact absurd h (not_le.mpr hlt)
    · intro h
      simp [ones, h]
  simp only [atLeast, h]

theorem atLeast_one (b : Fin N → Bool) : atLeast 1 b = decide (∃ i, b i = true) := by
  have h : 1 ≤ ones b ↔ ∃ i, b i = true := by
    rw [ones, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne,
      ← Finset.nonempty_iff_ne_empty, Finset.filter_nonempty_iff]
    simp
  simp only [atLeast, h]

/-- Majority of three bits. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem atLeast_two_three : ∀ b : Fin 3 → Bool, atLeast 2 b = maj (b 0) (b 1) (b 2) := by
  decide

/-- A threshold on a strictly increasing reading of the number of `true` inputs computes
"at least `m`" on the window `f (m - 1) < θ ≤ f m`. -/
theorem threshold_atLeast {f : ℕ → ℝ} (hf : StrictMono f) {m : ℕ} (hm : 0 < m) {θ : ℝ}
    (lo : f (m - 1) < θ) (hi : θ ≤ f m) (c : ℕ) : threshold θ (f c) = decide (m ≤ c) := by
  by_cases h : m ≤ c
  · simp [threshold, h, hi.trans (hf.monotone h)]
  · have hc : f c < θ := (hf.monotone (by omega : c ≤ m - 1)).trans_lt lo
    simp [threshold, h, not_le.mpr hc]

/-- The window is exact: no other threshold computes "at least `m` of `N`". -/
theorem atLeast_iff {f : ℕ → ℝ} (hf : StrictMono f) {m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    {θ : ℝ} :
    (∀ b : Fin N → Bool, threshold θ (f (ones b)) = atLeast m b) ↔ f (m - 1) < θ ∧ θ ≤ f m := by
  refine ⟨fun h => ?_, fun h b => threshold_atLeast hf hm h.1 h.2 _⟩
  obtain ⟨b₁, hb₁⟩ := exists_ones hmN
  obtain ⟨b₀, hb₀⟩ := exists_ones ((Nat.sub_le m 1).trans hmN)
  have h₁ := h b₁
  have h₀ := h b₀
  have hlt : ¬ m ≤ m - 1 := by omega
  rw [atLeast, hb₁] at h₁
  rw [atLeast, hb₀] at h₀
  simp only [threshold, le_refl, decide_true, decide_eq_true_eq, hlt, decide_false,
    decide_eq_false_iff_not, not_le] at h₁ h₀
  exact ⟨h₀, h₁⟩

/-! ### Three readings of the summed phasors -/

/-- Presence encoding: an input that is on contributes the phasor `u`, an input that is off
contributes nothing. -/
def presence (u : ℂ) (b : Fin N → Bool) : Fin N → ℂ := fun i => if b i then u else 0

theorem portN_presence (u : ℂ) (hu : ‖u‖ = 1) (b : Fin N → Bool) :
    portN (presence u b) = (ones b : ℝ) ^ 2 / N := by
  have h : ∑ i, presence u b i = (ones b : ℂ) * u := by
    simp only [presence, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ones]
  rw [portN, h, norm_mul, hu, mul_one, Complex.norm_natCast]

theorem presence_strictMono (hN : 0 < N) : StrictMono fun c : ℕ => (c : ℝ) ^ 2 / N := by
  intro a b h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity)
    two_ne_zero) hN'

/-- **THEOREM** (k-of-N in the presence encoding). With every present input carrying the same
unit phasor, the normalised energy port computes "at least `m` of `N`" exactly on the window
`(m - 1)² / N < θ ≤ m² / N`. -/
theorem presence_atLeast_iff (hN : 0 < N) {m : ℕ} (hm : 0 < m) (hmN : m ≤ N) {θ : ℝ} :
    (∀ u : ℂ, ‖u‖ = 1 → ∀ b : Fin N → Bool,
        threshold θ (portN (presence u b)) = atLeast m b) ↔
      ((m - 1 : ℕ) : ℝ) ^ 2 / N < θ ∧ θ ≤ (m : ℝ) ^ 2 / N := by
  rw [← atLeast_iff (presence_strictMono hN) hm hmN]
  constructor
  · intro h b
    simpa [portN_presence 1 (by simp)] using h 1 (by simp) b
  · intro h u hu b
    rw [portN_presence u hu]
    exact h b

/-- **THEOREM** (AND is a threshold event). In the presence encoding, the port computes the AND
of `N` bits, at every common phase, exactly when `(N - 1)² / N < θ ≤ N`: the window of
`SharedEvent.order_registration_iff`. -/
theorem presence_and_iff (hN : 0 < N) {θ : ℝ} :
    (∀ u : ℂ, ‖u‖ = 1 → ∀ b : Fin N → Bool,
        threshold θ (portN (presence u b)) = decide (∀ i, b i = true)) ↔
      subsetCeiling N < θ ∧ θ ≤ N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have key := presence_atLeast_iff hN hN le_rfl (θ := θ)
  simp only [atLeast_all] at key
  rw [key, subsetCeiling, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    show (N : ℝ) ^ 2 / N = N by field_simp]

/-- The AND gate in the presence encoding is the order registration of `SharedEvent`. -/
theorem presence_and_iff_orderRegistration (hN : 0 < N) {θ : ℝ} :
    (∀ u : ℂ, ‖u‖ = 1 → ∀ b : Fin N → Bool,
        threshold θ (portN (presence u b)) = decide (∀ i, b i = true)) ↔
      OrderRegistration N θ :=
  (presence_and_iff hN).trans (order_registration_iff hN).symm

/-- Interference port: each input is compared with one copy of the reference mode, and the
energy of the summed difference is read. -/
def interference (r : Phase) (φ : Fin N → Phase) : ℝ := ‖∑ i, (phasor (φ i) - phasor r)‖ ^ 2

/-- The interference port is unchanged by the gauge. -/
theorem interference_gauge (c r : Phase) (φ : Fin N → Phase) :
    interference (r + c) (fun i => φ i + c) = interference r φ := by
  have h : ∑ i, (phasor (φ i + c) - phasor (r + c)) = (∑ i, (phasor (φ i) - phasor r)) * phasor c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [phasor_add, phasor_add]
    ring
  rw [interference, interference, h, norm_mul, norm_phasor, mul_one]

/-- **THEOREM.** On a register written against the reference, the interference port reads
`4 · (number of true bits)²`. -/
theorem interference_encode (r : Phase) (b : Fin N → Bool) :
    interference r (encode r b) = 4 * (ones b : ℝ) ^ 2 := by
  have h : ∑ i, (phasor (encode r b i) - phasor r) = -(((2 * ones b : ℕ) : ℂ)) * phasor r := by
    rw [Finset.sum_sub_distrib, sum_phasor_encode]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [interference, h, norm_mul, norm_phasor, mul_one, norm_neg, Complex.norm_natCast]
  push_cast
  ring

/-- **THEOREM** (k-of-N with the reference). The interference port computes "at least `m` of
`N`" on registers written against any reference exactly on the window
`4 (m - 1)² < θ ≤ 4 m²`. -/
theorem interference_atLeast_iff {m : ℕ} (hm : 0 < m) (hmN : m ≤ N) {θ : ℝ} :
    (∀ (r : Phase) (b : Fin N → Bool), threshold θ (interference r (encode r b)) = atLeast m b) ↔
      4 * ((m - 1 : ℕ) : ℝ) ^ 2 < θ ∧ θ ≤ 4 * (m : ℝ) ^ 2 := by
  have hf : StrictMono fun c : ℕ => 4 * (c : ℝ) ^ 2 := by
    intro a b h
    have := pow_lt_pow_left₀ (show (a : ℝ) < b by exact_mod_cast h) (by positivity) two_ne_zero
    linarith
  rw [← atLeast_iff hf hm hmN]
  constructor
  · intro h b
    simpa [interference_encode] using h 0 b
  · intro h r b
    rw [interference_encode]
    exact h b

/-- **THEOREM** (OR). The interference port computes OR exactly on `0 < θ ≤ 4`. -/
theorem interference_or_iff (hN : 0 < N) {θ : ℝ} :
    (∀ (r : Phase) (b : Fin N → Bool),
        threshold θ (interference r (encode r b)) = decide (∃ i, b i = true)) ↔
      0 < θ ∧ θ ≤ 4 := by
  have key := interference_atLeast_iff (N := N) (m := 1) one_pos hN (θ := θ)
  simp only [atLeast_one] at key
  rw [key]
  norm_num

/-- **THEOREM** (AND with the reference). The interference port computes AND exactly on
`4 (N - 1)² < θ ≤ 4 N²`. -/
theorem interference_and_iff (hN : 0 < N) {θ : ℝ} :
    (∀ (r : Phase) (b : Fin N → Bool),
        threshold θ (interference r (encode r b)) = decide (∀ i, b i = true)) ↔
      4 * ((N - 1 : ℕ) : ℝ) ^ 2 < θ ∧ θ ≤ 4 * (N : ℝ) ^ 2 := by
  have key := interference_atLeast_iff (N := N) (m := N) hN le_rfl (θ := θ)
  simp only [atLeast_all] at key
  exact key

/-- Alignment of the inputs with the reference: `Re Σ e^{i(φᵢ - r)}`. -/
def alignment (r : Phase) (φ : Fin N → Phase) : ℝ := (∑ i, phasor (φ i - r)).re

theorem alignment_gauge (c r : Phase) (φ : Fin N → Phase) :
    alignment (r + c) (fun i => φ i + c) = alignment r φ := by
  simp only [alignment, add_sub_add_right_eq_sub]

/-- **THEOREM.** On a register written against the reference, the alignment is
`N - 2 · (number of true bits)`. -/
theorem alignment_encode (r : Phase) (b : Fin N → Bool) :
    alignment r (encode r b) = N - 2 * ones b := by
  simp only [alignment, encode, add_sub_cancel_left, phasor_bitPhase, sum_sign]
  simp

/-- **THEOREM** (k-of-N on the real part). A threshold on minus the alignment with the reference
computes "at least `m` of `N`" exactly on the window `2 (m - 1) - N < θ ≤ 2 m - N`. -/
theorem alignment_atLeast_iff {m : ℕ} (hm : 0 < m) (hmN : m ≤ N) {θ : ℝ} :
    (∀ (r : Phase) (b : Fin N → Bool), threshold θ (-alignment r (encode r b)) = atLeast m b) ↔
      2 * ((m - 1 : ℕ) : ℝ) - N < θ ∧ θ ≤ 2 * (m : ℝ) - N := by
  have hf : StrictMono fun c : ℕ => 2 * (c : ℝ) - N := by
    intro a b h
    have : (a : ℝ) < b := by exact_mod_cast h
    linarith
  rw [← atLeast_iff hf hm hmN]
  constructor
  · intro h b
    simpa [alignment_encode, neg_sub, two_mul, sub_sub] using h 0 b
  · intro h r b
    rw [alignment_encode, neg_sub, ← h b]

/-- **THEOREM** (majority). On three modes written against a reference, the interference port
computes majority exactly on `4 < θ ≤ 16`, and minus the alignment computes it exactly on
`-1 < θ ≤ 1`. -/
theorem majority_three {θ : ℝ} :
    ((∀ (r : Phase) (b : Fin 3 → Bool),
        threshold θ (interference r (encode r b)) = maj (b 0) (b 1) (b 2)) ↔ 4 < θ ∧ θ ≤ 16) ∧
    ((∀ (r : Phase) (b : Fin 3 → Bool),
        threshold θ (-alignment r (encode r b)) = maj (b 0) (b 1) (b 2)) ↔ -1 < θ ∧ θ ≤ 1) := by
  simp only [← atLeast_two_three]
  rw [interference_atLeast_iff (by norm_num) (by norm_num),
    alignment_atLeast_iff (by norm_num) (by norm_num)]
  norm_num

theorem ones_three (b : Fin 3 → Bool) :
    ((b 0 = b 1 ∧ b 1 = b 2) → ones b = 0 ∨ ones b = 3) ∧
      (¬ (b 0 = b 1 ∧ b 1 = b 2) → ones b = 1 ∨ ones b = 2) := by
  revert b
  decide

/-- **THEOREM** (energy of three summed phasors). Three bit-phases that agree give `9`; two
against one give `1`. -/
theorem normSq_three (r : Phase) (b : Fin 3 → Bool) :
    ‖∑ i, phasor (encode r b i)‖ ^ 2 = if b 0 = b 1 ∧ b 1 = b 2 then 9 else 1 := by
  rw [sum_phasor_encode, norm_mul, norm_phasor, one_mul,
    show ((3 : ℕ) : ℂ) - 2 * (ones b : ℂ) = ((3 - 2 * (ones b : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨h₁, h₂⟩ := ones_three b
  split_ifs with h
  · rcases h₁ h with h | h <;> rw [h] <;> norm_num
  · rcases h₂ h with h | h <;> rw [h] <;> norm_num

theorem encode_not (r : Phase) (b : Fin N → Bool) :
    encode r (fun i => !b i) = fun i => encode r b i + halfTurn := by
  funext i
  simp [encode, bitPhase_not, add_assoc]

/-- A reading of the input modes that a common shift leaves unchanged gives a register and its
complement the same value. -/
theorem invariant_reading_complement {α : Type*} (F : (Fin N → Phase) → α)
    (hF : ∀ c φ, F (fun i => φ i + c) = F φ) (r : Phase) (b : Fin N → Bool) :
    F (encode r (fun i => !b i)) = F (encode r b) := by
  rw [encode_not, hF]

/-- **THEOREM** (no shared mode, no majority). A reading of the input modes alone that the gauge
leaves unchanged computes no "at least `m` of `N`" gate with `0 < m ≤ N`: not AND, not OR, not
majority. The reference must enter the reading. -/
theorem no_reference_no_majority (F : (Fin N → Phase) → Bool)
    (hF : ∀ c φ, F (fun i => φ i + c) = F φ) (r : Phase) {m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    ¬ ∀ b, F (encode r b) = atLeast m b := by
  intro h
  have h₁ := h (fun _ => true)
  have h₀ := h (fun _ => false)
  rw [← invariant_reading_complement F hF r (fun _ => true)] at h₁
  simp only [Bool.not_true] at h₁
  rw [h₁, atLeast, atLeast, ones_true, ones_false] at h₀
  simp [hmN, hm.ne'] at h₀

/-- The energy of the summed input phasors alone is unchanged by the gauge. -/
theorem inputEnergy_gauge (c : Phase) (φ : Fin N → Phase) :
    ‖∑ i, phasor (φ i + c)‖ ^ 2 = ‖∑ i, phasor (φ i)‖ ^ 2 := by
  simp only [phasor_add, ← Finset.sum_mul, norm_mul, norm_phasor, mul_one]

/-- **THEOREM.** No threshold on the energy of the summed input phasors computes majority, AND
or OR. -/
theorem no_threshold_on_inputEnergy (r : Phase) {m : ℕ} (hm : 0 < m) (hmN : m ≤ N) (θ : ℝ) :
    ¬ ∀ b : Fin N → Bool, threshold θ (‖∑ i, phasor (encode r b i)‖ ^ 2) = atLeast m b :=
  no_reference_no_majority (fun φ => threshold θ (‖∑ i, phasor (φ i)‖ ^ 2))
    (fun c φ => by simp only [inputEnergy_gauge]) r hm hmN

/-! ### Every gate on two or more bits merges states -/

/-- **THEOREM.** A Boolean gate on two or more bits is not injective. -/
theorem gate_not_injective (hN : 2 ≤ N) (g : (Fin N → Bool) → Bool) : ¬ Function.Injective g := by
  intro h
  have hc := Fintype.card_le_of_injective g h
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hc
  have : 2 ^ 2 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  omega

/-- Pointwise XOR of registers: phase addition mode by mode. -/
def vxor (a b : Fin N → Bool) : Fin N → Bool := fun i => xor (a i) (b i)

theorem bitPhase_vxor (a b : Fin N → Bool) (i : Fin N) :
    bitPhase (vxor a b i) = bitPhase (a i) + bitPhase (b i) :=
  bitPhase_xor _ _

theorem vxor_vxor_cancel (a b : Fin N → Bool) : vxor (vxor a b) b = a := by
  funext i
  simp [vxor]

theorem vxor_injective (o : Fin N → Bool) : Function.Injective (vxor o) := by
  intro a b h
  funext i
  have := congrFun h i
  cases ha : a i <;> cases hb : b i <;> cases ho : o i <;> simp_all [vxor]

/-! ### Layers on one reversible whole -/

/-- The two-sided shift on sequences: a reversible whole that loses nothing. -/
def freeShift (X : Type*) : (ℤ → X) ≃ (ℤ → X) where
  toFun w n := w (n + 1)
  invFun w n := w (n - 1)
  left_inv w := by funext n; simp
  right_inv w := by funext n; simp

/-- The reversible whole whose `n`-th entry is the register delivered at label `n`. -/
def freeWhole (X : Type*) : ReversibleWhole (ℤ → X) := ⟨freeShift X⟩

theorem freeShift_iterate {X : Type*} (k : ℕ) (w : ℤ → X) (n : ℤ) :
    ((freeShift X)^[k] w) n = w (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show freeShift X ((freeShift X)^[k] w) n = ((freeShift X)^[k] w) (n + 1) from rfl, ih]
    congr 1
    push_cast
    ring

/-- A layer: the cut reads the register delivered at this label and adds to it, mode by mode,
the phases `g m` computed from its memory `m`. -/
def layerCut (g : (Fin N → Bool) → (Fin N → Bool)) :
    FiniteCut (ℤ → (Fin N → Bool)) (Fin N → Bool) (Fin N → Bool) :=
  ⟨fun w => w 0, fun m o => vxor o (g m)⟩

/-- On the free whole every register is reachable at every positive step, with any observation. -/
theorem layer_compatible (g : (Fin N → Bool) → (Fin N → Bool)) (m₀ : Fin N → Bool) (k : ℕ)
    (r o : Fin N → Bool) :
    r ∈ compatibleMem (freeWhole _).toForwardWhole (layerCut g) m₀ (k + 1) o ∧
      o ∈ realizedObs (freeWhole _).toForwardWhole (layerCut g) (k + 1) := by
  classical
  set W := (freeWhole (Fin N → Bool)).toForwardWhole
  let z : ℤ → (Fin N → Bool) := fun _ _ => false
  let c := recordAtF W (layerCut g) m₀ k z
  let w : ℤ → (Fin N → Bool) := fun n =>
    if n = k then vxor r (g c) else if n = k + 1 then o else z n
  have hT : ∀ (v : ℤ → (Fin N → Bool)) (j : ℕ), (layerCut g).obs (W.T^[j] v) = v j := by
    intro v j
    change ((freeShift _)^[j] v) 0 = v j
    rw [freeShift_iterate, zero_add]
  have hpre : historyF W (layerCut g) k w = historyF W (layerCut g) k z := by
    funext i
    simp only [historyF, hT]
    have h1 : (i.val : ℤ) ≠ k := by have := i.isLt; omega
    have h2 : (i.val : ℤ) ≠ k + 1 := by have := i.isLt; omega
    simp [w, h1, h2]
  have hrec : recordAtF W (layerCut g) m₀ (k + 1) w = r := by
    change (layerCut g).u (foldHistory (layerCut g) m₀ (prefixHistory (historyF W (layerCut g) (k + 1) w)))
      (historyF W (layerCut g) (k + 1) w (Fin.last k)) = r
    rw [prefixHistory_historyF, hpre]
    have hl : historyF W (layerCut g) (k + 1) w (Fin.last k) = vxor r (g c) := by
      simp only [historyF, hT, Fin.val_last]
      simp [w]
    rw [hl]
    exact vxor_vxor_cancel r (g c)
  have hobs : (layerCut g).obs (W.T^[k + 1] w) = o := by
    rw [hT]
    simp [w]
  exact ⟨(mem_compatibleMem W (layerCut g) m₀ (k + 1) o r).mpr ⟨w, hrec, hobs⟩, ⟨w, hobs⟩⟩

/-- A layer whose map `g` is not injective merges realised memory states at every positive
step. -/
theorem layer_merges {g : (Fin N → Bool) → (Fin N → Bool)} (hg : ¬ Function.Injective g)
    (m₀ : Fin N → Bool) (k : ℕ) :
    ∃ o ∈ realizedObs (freeWhole _).toForwardWhole (layerCut g) (k + 1),
      ¬ Set.InjOn (fun m => (layerCut g).u m o)
        (compatibleMem (freeWhole _).toForwardWhole (layerCut g) m₀ (k + 1) o : Set _) := by
  let o : Fin N → Bool := fun _ => false
  refine ⟨o, (layer_compatible g m₀ k o o).2, fun hinj => hg fun a b hab => ?_⟩
  exact hinj (Finset.mem_coe.mpr (layer_compatible g m₀ k a o).1)
    (Finset.mem_coe.mpr (layer_compatible g m₀ k b o).1) (by simp [layerCut, hab])

/-- **THEOREM** (the tick is the collapse). At every positive step a layer's count advances
exactly when its map `g` is not injective. -/
theorem layer_tick_iff (g : (Fin N → Bool) → (Fin N → Bool)) (m₀ : Fin N → Bool) (k : ℕ) :
    0 < (cutCount (freeWhole _).toForwardWhole (layerCut g) m₀).elapsed (k + 1) (k + 1 + 1) ↔
      ¬ Function.Injective g := by
  rw [tick_iff_collapse]
  refine ⟨fun ⟨o, _, hno⟩ hg => hno fun a _ b _ hab => hg (vxor_injective o hab),
    fun hg => layer_merges hg m₀ k⟩

/-- A layer whose map is injective keeps its count at zero. -/
theorem layer_count_zero {g : (Fin N → Bool) → (Fin N → Bool)} (hg : Function.Injective g)
    (m₀ : Fin N → Bool) (t : ℕ) :
    (cutCount (freeWhole _).toForwardWhole (layerCut g) m₀).count t = 0 :=
  sliceInjective_updateCutTime_eq_zero _ (layerCut g) (fun o _ _ h => hg (vxor_injective o h)) m₀ t

/-- A layer whose map is not injective has an unending count. -/
theorem layer_unending {g : (Fin N → Bool) → (Fin N → Bool)} (hg : ¬ Function.Injective g)
    (m₀ : Fin N → Bool) : (cutCount (freeWhole _).toForwardWhole (layerCut g) m₀).Unending :=
  cutCount_unending _ _ _ fun n => ⟨n + 1, by omega, layer_merges hg m₀ n⟩

/-- A gate's output added to every mode of the next register. -/
def broadcast (gate : (Fin N → Bool) → Bool) : (Fin N → Bool) → (Fin N → Bool) :=
  fun b _ => gate b

theorem broadcast_not_injective (hN : 2 ≤ N) (gate : (Fin N → Bool) → Bool) :
    ¬ Function.Injective (broadcast gate) := fun h =>
  gate_not_injective hN gate fun _ _ hab => h (funext fun _ => hab)

/-- **THEOREM** (headline: reversible gates leave every count at zero; every threshold gate is a
registration). On one reversible whole, take a layer that applies any bijection `R` of registers
(products of NOT and controlled-NOT, for example) and a layer that applies any gate of two or
more bits (AND, OR, majority, any threshold of `interference_atLeast_iff`). The first keeps its
count at zero. The second ticks at every positive step, its count is unending, and the two share
no clock. -/
theorem reversible_free_threshold_ticks (hN : 2 ≤ N) (R : (Fin N → Bool) ≃ (Fin N → Bool))
    (gate : (Fin N → Bool) → Bool) (m₀ m₀' : Fin N → Bool) :
    (∀ t, (cutCount (freeWhole _).toForwardWhole (layerCut R) m₀).count t = 0) ∧
      (∀ k, 0 < (cutCount (freeWhole _).toForwardWhole (layerCut (broadcast gate)) m₀').elapsed
        (k + 1) (k + 1 + 1)) ∧
      (cutCount (freeWhole _).toForwardWhole (layerCut (broadcast gate)) m₀').Unending ∧
      ¬ (cutCount (freeWhole _).toForwardWhole (layerCut (broadcast gate)) m₀').SharedClock
        (cutCount (freeWhole _).toForwardWhole (layerCut R) m₀) :=
  ⟨layer_count_zero R.injective m₀,
    fun k => (layer_tick_iff _ m₀' k).mpr (broadcast_not_injective hN gate),
    layer_unending (broadcast_not_injective hN gate) m₀',
    cuts_no_shared_clock _ _ m₀' (fun n => ⟨n + 1, by omega,
      layer_merges (broadcast_not_injective hN gate) m₀' n⟩) _
      (fun o _ _ h => R.injective (vxor_injective o h)) m₀⟩

/-! ## 4. Universality: majority, NOT and constants -/

theorem maj_false (a b : Bool) : maj a b false = (a && b) := by cases a <;> cases b <;> rfl

theorem maj_true (a b : Bool) : maj a b true = (a || b) := by cases a <;> cases b <;> rfl

/-- Circuits over majority, NOT, constants and the input bits. -/
inductive Circuit (n : ℕ) where
  | var : Fin n → Circuit n
  | const : Bool → Circuit n
  | not : Circuit n → Circuit n
  | maj : Circuit n → Circuit n → Circuit n → Circuit n

namespace Circuit

variable {n : ℕ}

/-- The Boolean function a circuit computes. -/
def eval : Circuit n → (Fin n → Bool) → Bool
  | var i, x => x i
  | const b, _ => b
  | not c, x => !(eval c x)
  | maj a b c, x => OscillatorLogic.maj (eval a x) (eval b x) (eval c x)

/-- AND is majority with the constant `false`. -/
def and (a b : Circuit n) : Circuit n := maj a b (const false)

/-- OR is majority with the constant `true`. -/
def or (a b : Circuit n) : Circuit n := maj a b (const true)

theorem eval_and (a b : Circuit n) (x : Fin n → Bool) :
    eval (and a b) x = (eval a x && eval b x) := maj_false _ _

theorem eval_or (a b : Circuit n) (x : Fin n → Bool) :
    eval (or a b) x = (eval a x || eval b x) := maj_true _ _

def andAll : List (Circuit n) → Circuit n
  | [] => const true
  | c :: cs => and c (andAll cs)

def orAll : List (Circuit n) → Circuit n
  | [] => const false
  | c :: cs => or c (orAll cs)

theorem eval_andAll (l : List (Circuit n)) (x : Fin n → Bool) :
    eval (andAll l) x = l.all fun c => eval c x := by
  induction l with
  | nil => rfl
  | cons c cs ih => rw [andAll, eval_and, ih, List.all_cons]

theorem eval_orAll (l : List (Circuit n)) (x : Fin n → Bool) :
    eval (orAll l) x = l.any fun c => eval c x := by
  induction l with
  | nil => rfl
  | cons c cs ih => rw [orAll, eval_or, ih, List.any_cons]

/-- The literal "input `i` equals `b`". -/
def literal (i : Fin n) (b : Bool) : Circuit n := if b then var i else not (var i)

theorem eval_literal (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    eval (literal i b) x = (x i == b) := by
  cases b <;> cases h : x i <;> simp [literal, eval, h]

/-- The minterm of an assignment: true exactly at that assignment. -/
def minterm (v : Fin n → Bool) : Circuit n :=
  andAll ((List.finRange n).map fun i => literal i (v i))

theorem eval_minterm (v x : Fin n → Bool) : eval (minterm v) x = decide (x = v) := by
  rw [minterm, eval_andAll, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, funext_iff]
  simp [eval_literal]

/-- The disjunctive normal form of a Boolean function. -/
def dnf (f : (Fin n → Bool) → Bool) : Circuit n :=
  orAll ((Finset.univ.filter fun v => f v = true).toList.map minterm)

theorem eval_dnf (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : eval (dnf f) x = f x := by
  rw [dnf, eval_orAll, Bool.eq_iff_iff, List.any_eq_true]
  simp [eval_minterm]

/-- **THEOREM** (universality). Every Boolean function of `n` bits is computed by a circuit of
majority gates, NOT gates and constants. -/
theorem complete (f : (Fin n → Bool) → Bool) : ∃ c : Circuit n, eval c = f :=
  ⟨dnf f, funext (eval_dnf f)⟩

end Circuit

/-! ## 5. Dimensions as rules -/

open CombinationTones in
/-- **THEOREM** (the prime modes are free). The prime frequencies `log p` satisfy no nontrivial
integer relation. -/
theorem prime_modes_free (m : Nat.Primes →₀ ℤ) (h : integerCombinationTone m = 0) : m = 0 :=
  integerCombinationTone_injective (h.trans (by simp [integerCombinationTone]))

/-- **THEOREM** (the prime modes are free, finite form). For distinct primes `pᵢ`, the only
integer relation `Σ kᵢ log pᵢ = 0` is `k = 0`. -/
theorem prime_modes_free_fin {ι : Type*} [Fintype ι] (p : ι → Nat.Primes)
    (hp : Function.Injective p) (k : ι → ℤ)
    (h : ∑ i, (k i : ℝ) * Real.log ((p i).val : ℝ) = 0) : k = 0 := by
  have hli : LinearIndependent ℤ (Primes.modeEnergy ∘ p) :=
    (LinearIndependent.restrict_scalars' (R := ℤ)
      PrimePhaseCycles.modeEnergy_linearIndependent).comp p hp
  funext i
  refine Fintype.linearIndependent_iff.mp hli k ?_ i
  simpa [Primes.modeEnergy, zsmul_eq_mul] using h

variable {ι : Type*} [Fintype ι]

/-- The integer relation `k` evaluated on phases: `φ ↦ Σ kᵢ φᵢ`. -/
def ruleHom (k : ι → ℤ) : (ι → Phase) →+ Phase where
  toFun φ := ∑ i, k i • φ i
  map_zero' := by simp
  map_add' φ ψ := by simp [smul_add, Finset.sum_add_distrib]

/-- The phases obeying the rule `Σ kᵢ φᵢ = 0`. -/
def rule (k : ι → ℤ) : AddSubgroup (ι → Phase) := (ruleHom k).ker

theorem mem_rule (k : ι → ℤ) (φ : ι → Phase) : φ ∈ rule k ↔ ∑ i, k i • φ i = 0 :=
  AddMonoidHom.mem_ker

theorem ruleHom_continuous (k : ι → ℤ) : Continuous (ruleHom k) :=
  continuous_finsetSum _ fun i _ => (continuous_zsmul (k i)).comp (continuous_apply i)

/-- **THEOREM.** A rule cuts out a closed subgroup of the torus of free phases. -/
theorem rule_isClosed (k : ι → ℤ) : IsClosed (rule k : Set (ι → Phase)) := by
  have h : (rule k : Set (ι → Phase)) = ruleHom k ⁻¹' {0} := by
    ext φ
    simp [rule]
  rw [h]
  exact isClosed_singleton.preimage (ruleHom_continuous k)

theorem ruleHom_surjective {k : ι → ℤ} (hk : k ≠ 0) : Function.Surjective (ruleHom k) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  intro ψ
  induction ψ using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨Pi.single i ((x / k i : ℝ) : Phase), ?_⟩
    have hk' : (k i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
    change ∑ j, k j • (Pi.single i ((x / k i : ℝ) : Phase) : ι → Phase) j = _
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    rw [Pi.single_eq_same, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hk']

/-- **THEOREM.** A nonzero rule is a proper constraint: some phases violate it. -/
theorem rule_ne_top {k : ι → ℤ} (hk : k ≠ 0) : rule k ≠ ⊤ := by
  obtain ⟨φ, hφ⟩ := ruleHom_surjective hk halfTurn
  intro h
  have hmem : φ ∈ rule k := h ▸ AddSubgroup.mem_top φ
  exact halfTurn_ne_zero (hφ ▸ (AddMonoidHom.mem_ker.mp hmem))

/-- **THEOREM** (a rule removes one dimension). The torus of free phases modulo a nonzero rule is
one circle. -/
def rule_quotient {k : ι → ℤ} (hk : k ≠ 0) : ((ι → Phase) ⧸ rule k) ≃+ Phase :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ (ruleHom_surjective hk)

/-- The rule "mode `j` is at phase zero" leaves the other coordinates free. -/
theorem mem_rule_single [DecidableEq ι] (j : ι) (φ : ι → Phase) :
    φ ∈ rule (Pi.single j 1) ↔ φ j = 0 := by
  rw [mem_rule, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- Free oscillation at frequencies `ω`: phase `t ωᵢ` on mode `i` at label `t`. -/
def flow (ω : ι → ℝ) (t : ℝ) : ι → Phase := fun i => ((t * ω i : ℝ) : Phase)

/-- **THEOREM.** A flow whose frequencies obey the rule `Σ kᵢ ωᵢ = 0` stays in the rule at every
label. -/
theorem flow_mem_rule (k : ι → ℤ) (ω : ι → ℝ) (h : ∑ i, (k i : ℝ) * ω i = 0) (t : ℝ) :
    flow ω t ∈ rule k := by
  rw [mem_rule]
  have h2 : ∑ i, k i • (t * ω i) = 0 := by
    simp only [zsmul_eq_mul]
    rw [show ∑ i, (k i : ℝ) * (t * ω i) = t * ∑ i, (k i : ℝ) * ω i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, h, mul_zero]
  have e := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)))
    (fun i => k i • (t * ω i)) Finset.univ
  rw [h2, map_zero] at e
  simp only [map_zsmul] at e
  exact e.symm

/-- **THEOREM.** The orbit closure of such a flow lies in the rule. -/
theorem flow_closure_subset (k : ι → ℤ) (ω : ι → ℝ) (h : ∑ i, (k i : ℝ) * ω i = 0) :
    closure (Set.range (flow ω)) ⊆ rule k :=
  (rule_isClosed k).closure_subset_iff.mpr (by rintro _ ⟨t, rfl⟩; exact flow_mem_rule k ω h t)

/-- **THEOREM.** A flow whose frequencies obey a nonzero rule is not dense in the torus. -/
theorem flow_not_dense {k : ι → ℤ} (hk : k ≠ 0) (ω : ι → ℝ) (h : ∑ i, (k i : ℝ) * ω i = 0) :
    ¬ Dense (Set.range (flow ω)) := by
  intro hd
  apply rule_ne_top hk
  rw [eq_top_iff]
  intro φ _
  exact flow_closure_subset k ω h (hd.closure_eq ▸ Set.mem_univ φ)

/-- **THEOREM** (the prime flow obeys no rule). On any finite set of primes, and from any label
on, the prime flow lies in no nonzero rule. -/
theorem primeFlow_in_no_rule (s : Finset Nat.Primes) {k : s → ℤ} (hk : k ≠ 0) (a : ℝ) :
    ¬ ((fun t (p : s) => primeFlow t p) '' Set.Ici a ⊆ rule k) := by
  intro hsub
  have hcl := (rule_isClosed k).closure_subset_iff.mpr hsub
  rw [(dense_primeFlow_projection s a).closure_eq] at hcl
  exact rule_ne_top hk (eq_top_iff.mpr fun φ _ => hcl (Set.mem_univ φ))

end Unification.OscillatorLogic

end

#print axioms Unification.OscillatorLogic.halfTurn_ne_zero
#print axioms Unification.OscillatorLogic.halfTurn_add_halfTurn
#print axioms Unification.OscillatorLogic.neg_halfTurn
#print axioms Unification.OscillatorLogic.bitPhase_injective
#print axioms Unification.OscillatorLogic.readBit_eq_some_iff
#print axioms Unification.OscillatorLogic.readBit_encode
#print axioms Unification.OscillatorLogic.readBit_gauge
#print axioms Unification.OscillatorLogic.encodes_gauge
#print axioms Unification.OscillatorLogic.no_shared_mode_no_bit
#print axioms Unification.OscillatorLogic.bitPhase_not
#print axioms Unification.OscillatorLogic.bitPhase_xor
#print axioms Unification.OscillatorLogic.notGate_encodes
#print axioms Unification.OscillatorLogic.xorGate_encodes
#print axioms Unification.OscillatorLogic.xorGate_gauge
#print axioms Unification.OscillatorLogic.cnotGate_encodes
#print axioms Unification.OscillatorLogic.reversible_gates_bijective
#print axioms Unification.OscillatorLogic.xorCut_phase
#print axioms Unification.OscillatorLogic.notCut_phase
#print axioms Unification.OscillatorLogic.notCut_slice_injective
#print axioms Unification.OscillatorLogic.xorCut_slice_injective
#print axioms Unification.OscillatorLogic.reversible_gates_count_zero
#print axioms Unification.OscillatorLogic.phase_gates_change_without_time
#print axioms Unification.OscillatorLogic.phasor_add
#print axioms Unification.OscillatorLogic.phasor_zero
#print axioms Unification.OscillatorLogic.norm_phasor
#print axioms Unification.OscillatorLogic.phasor_halfTurn
#print axioms Unification.OscillatorLogic.phasor_bitPhase
#print axioms Unification.OscillatorLogic.encode_encodes
#print axioms Unification.OscillatorLogic.ones_le
#print axioms Unification.OscillatorLogic.ones_true
#print axioms Unification.OscillatorLogic.ones_false
#print axioms Unification.OscillatorLogic.exists_ones
#print axioms Unification.OscillatorLogic.sum_sign
#print axioms Unification.OscillatorLogic.sum_phasor_encode
#print axioms Unification.OscillatorLogic.atLeast_all
#print axioms Unification.OscillatorLogic.atLeast_one
#print axioms Unification.OscillatorLogic.atLeast_two_three
#print axioms Unification.OscillatorLogic.threshold_atLeast
#print axioms Unification.OscillatorLogic.atLeast_iff
#print axioms Unification.OscillatorLogic.portN_presence
#print axioms Unification.OscillatorLogic.presence_strictMono
#print axioms Unification.OscillatorLogic.presence_atLeast_iff
#print axioms Unification.OscillatorLogic.presence_and_iff
#print axioms Unification.OscillatorLogic.presence_and_iff_orderRegistration
#print axioms Unification.OscillatorLogic.interference_gauge
#print axioms Unification.OscillatorLogic.interference_encode
#print axioms Unification.OscillatorLogic.interference_atLeast_iff
#print axioms Unification.OscillatorLogic.interference_or_iff
#print axioms Unification.OscillatorLogic.interference_and_iff
#print axioms Unification.OscillatorLogic.alignment_gauge
#print axioms Unification.OscillatorLogic.alignment_encode
#print axioms Unification.OscillatorLogic.alignment_atLeast_iff
#print axioms Unification.OscillatorLogic.majority_three
#print axioms Unification.OscillatorLogic.ones_three
#print axioms Unification.OscillatorLogic.normSq_three
#print axioms Unification.OscillatorLogic.encode_not
#print axioms Unification.OscillatorLogic.invariant_reading_complement
#print axioms Unification.OscillatorLogic.no_reference_no_majority
#print axioms Unification.OscillatorLogic.inputEnergy_gauge
#print axioms Unification.OscillatorLogic.no_threshold_on_inputEnergy
#print axioms Unification.OscillatorLogic.gate_not_injective
#print axioms Unification.OscillatorLogic.bitPhase_vxor
#print axioms Unification.OscillatorLogic.vxor_vxor_cancel
#print axioms Unification.OscillatorLogic.vxor_injective
#print axioms Unification.OscillatorLogic.freeShift_iterate
#print axioms Unification.OscillatorLogic.layer_compatible
#print axioms Unification.OscillatorLogic.layer_merges
#print axioms Unification.OscillatorLogic.layer_tick_iff
#print axioms Unification.OscillatorLogic.layer_count_zero
#print axioms Unification.OscillatorLogic.layer_unending
#print axioms Unification.OscillatorLogic.broadcast_not_injective
#print axioms Unification.OscillatorLogic.reversible_free_threshold_ticks
#print axioms Unification.OscillatorLogic.maj_false
#print axioms Unification.OscillatorLogic.maj_true
#print axioms Unification.OscillatorLogic.Circuit.eval_and
#print axioms Unification.OscillatorLogic.Circuit.eval_or
#print axioms Unification.OscillatorLogic.Circuit.eval_andAll
#print axioms Unification.OscillatorLogic.Circuit.eval_orAll
#print axioms Unification.OscillatorLogic.Circuit.eval_literal
#print axioms Unification.OscillatorLogic.Circuit.eval_minterm
#print axioms Unification.OscillatorLogic.Circuit.eval_dnf
#print axioms Unification.OscillatorLogic.Circuit.complete
#print axioms Unification.OscillatorLogic.prime_modes_free
#print axioms Unification.OscillatorLogic.prime_modes_free_fin
#print axioms Unification.OscillatorLogic.mem_rule
#print axioms Unification.OscillatorLogic.ruleHom_continuous
#print axioms Unification.OscillatorLogic.rule_isClosed
#print axioms Unification.OscillatorLogic.ruleHom_surjective
#print axioms Unification.OscillatorLogic.rule_ne_top
#print axioms Unification.OscillatorLogic.mem_rule_single
#print axioms Unification.OscillatorLogic.flow_mem_rule
#print axioms Unification.OscillatorLogic.flow_closure_subset
#print axioms Unification.OscillatorLogic.flow_not_dense
#print axioms Unification.OscillatorLogic.primeFlow_in_no_rule
#print axioms Unification.OscillatorLogic.rule_quotient
