import Unification.Premises
import Unification.BitFromIt.InformationVsIdea
import Unification.TimeFromReversibleWhole
import Unification.HilbertHydrodynamics.Bath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A reversible phase clock with arbitrary-order hidden correlations

The same invertible rule is used for every observation horizon.
The controller is an initial two-sided bit tape. The probe and reference
start aligned or in opposition. One controlled frequency interval gives
a half turn of relative phase precisely for a marked site.

The setting is a controlled discrete clock. Nothing here selects the tape,
derives the switching rule, or identifies an unknown correlation with agency.
-/

noncomputable section
namespace HilbertSpine.ParityClock

open Unification.TimeFromReversibleWhole Unification.BitFromIt.InformationVsIdea
open Unification.Primes Bath

structure State where
  tape : ℤ → Bool
  cursor : ℤ
  opposed : Bool

def step (s : State) : State :=
  ⟨s.tape, s.cursor + 1, xor s.opposed (s.tape s.cursor)⟩

def back (s : State) : State :=
  ⟨s.tape, s.cursor - 1, xor s.opposed (s.tape (s.cursor - 1))⟩

theorem undo (s : State) : back (step s) = s ∧ step (back s) = s := by
  cases s with
  | mk x i b =>
    simp only [step, back, add_sub_cancel_right, sub_add_cancel]
    cases b <;> cases x i <;> cases x (i-1) <;> exact ⟨rfl, rfl⟩

def clock : ReversibleWhole State :=
  ⟨⟨step, back, fun s => (undo s).1, fun s => (undo s).2⟩⟩

def cut : FiniteCut State Bool Bool := ⟨State.opposed, fun _ b => b⟩

/-- A trajectory in both time directions. The controller contains one
difference bit per transition. This is a realization, not compression. -/
theorem any_history (h : ℤ → Bool) :
    ∃ path : ℤ → State, ∀ i, clock.T (path i) = path (i+1) ∧ cut.obs (path i) = h i := by
  refine ⟨fun i => ⟨fun k => xor (h k) (h (k+1)), i, h i⟩, fun i => ⟨?_, rfl⟩⟩
  change State.mk _ _ (xor (h i) (xor (h i) (h (i+1)))) = _
  have e (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl
  rw [e]

/-- The complete two-sided observation fixes every switch on a given
indexed trajectory. A low-order statistical snapshot generally does not. -/
theorem recover_switch (s : State) :
    xor (cut.obs s) (cut.obs (clock.T s)) = s.tape s.cursor := by
  change xor s.opposed (xor s.opposed (s.tape s.cursor)) = _
  cases s.opposed <;> cases s.tape s.cursor <;> rfl

def init (u : ℤ → Bool) : State := ⟨u, 0, false⟩

theorem scan (u : ℤ → Bool) (n : ℕ) :
    clock.T^[n] (init u) =
      ⟨u, (n : ℤ), signParity (fun i : Fin n => u (i.val : ℤ))⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change step _ = _
    simp only [step, signParity, List.finRange_succ_last, List.foldl_append,
      List.foldl_map, List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last,
      Nat.cast_add, Nat.cast_one]

def load {n : ℕ} (x : Fin n → Bool) (k : ℤ) :=
  if h : k.toNat < n then x ⟨k.toNat, h⟩ else false

def outcome {n : ℕ} (x : Fin n → Bool) :=
  cut.obs (clock.T^[n] (init (load x)))

theorem final_bit {n : ℕ} (x : Fin n → Bool) : outcome x = signParity x := by
  rw [outcome, scan]
  change signParity (fun i : Fin n => load x (i.val : ℤ)) = signParity x
  congr 1
  funext i
  simp [load, i.isLt]

/-- Within the two preparations defined by the final phase, every proper
subset of the initial switches has exactly the same pattern counts. -/
theorem matching {n : ℕ} (S : Finset (Fin n)) (hs : S ≠ Finset.univ) (v : Fin n → Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool => (∀ i ∈ S, x i = v i) ∧ outcome x = false)).card =
    (Finset.univ.filter (fun x : Fin n → Bool => (∀ i ∈ S, x i = v i) ∧ outcome x = true)).card := by
  simp only [final_bit]
  exact parity_proper_subset_balanced S hs v

/-- A preparation gives each odd word weight p and each even word weight 1-p.
For a probability model take p in [0,1] and divide by the total at S = ∅. -/
def mass {n : ℕ} (p : ℝ) (S : Finset (Fin n)) (v : Fin n → Bool) (b : Bool) : ℝ :=
  (if b then p else 1-p) *
    (Finset.univ.filter (fun x : Fin n → Bool => (∀ i ∈ S, x i = v i) ∧ outcome x = b)).card

/-- For every proper observation, its total weight is positive and independent
of p. The conditional probability of opposition is exactly p. -/
theorem conditional {n : ℕ} (S : Finset (Fin n)) (hs : S ≠ Finset.univ)
    (v : Fin n → Bool) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    let total := mass p S v false + mass p S v true
    0 ≤ mass p S v false ∧ 0 ≤ mass p S v true ∧ 0 < total ∧
      total = mass 1 S v true ∧ mass p S v true / total = p := by
  let c (b : Bool) := (Finset.univ.filter
    (fun x : Fin n → Bool => (∀ i ∈ S, x i = v i) ∧ outcome x = b)).card
  have he : c false = c true := matching S hs v
  have hw : 0 < c (outcome v) := Finset.card_pos.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl, rfl⟩⟩
  have hc : 0 < c true := by cases h : outcome v <;> rw [h] at hw <;> omega
  have hr : (0:ℝ) < c true := by exact_mod_cast hc
  have hm : mass p S v false = (1-p) * c true := by rw [← he]; rfl
  have ht : mass p S v true = p * c true := rfl
  dsimp only
  rw [hm, ht, show mass 1 S v true = 1 * (c true : ℝ) from rfl, one_mul,
      show (1-p) * (c true : ℝ) + p * c true = c true by ring]
  exact ⟨mul_nonneg (sub_nonneg.mpr hp.2) hr.le, mul_nonneg hp.1 hr.le, hr, rfl,
    mul_div_cancel_right₀ _ hr.ne'⟩

theorem intervene {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    outcome (flipCoord i x) = !(outcome x) := by
  rw [final_bit, final_bit, signParity_flipCoord]

theorem no_predictor {n : ℕ} (S : Finset (Fin n)) (hs : S ≠ Finset.univ) :
    ¬ ∃ f : (S → Bool) → Bool, ∀ x : Fin n → Bool, f (fun i => x i.1) = outcome x := by
  simp only [final_bit]
  exact parity_not_function_of_proper_subset S hs

/-- Each input admits a partner with the same entire visible prefix and
opposite next observation. This pairing preserves uniform counting. -/
theorem same_history {n : ℕ} (x : Fin (n+1) → Bool) :
    history clock cut (n+1) (init (load (flipCoord (Fin.last n) x))) =
      history clock cut (n+1) (init (load x)) ∧
    outcome (flipCoord (Fin.last n) x) = !(outcome x) := by
  refine ⟨?_, intervene x (Fin.last n)⟩
  funext i
  unfold history
  rw [scan, scan]
  change signParity (fun j : Fin i.val => load (flipCoord (Fin.last n) x) (j.val : ℤ)) =
    signParity (fun j : Fin i.val => load x (j.val : ℤ))
  congr 1
  funext j
  have hj : j.val < n := by omega
  have hj' : j.val < n+1 := by omega
  have hne : (⟨j.val, hj'⟩ : Fin (n+1)) ≠ Fin.last n := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  simp only [load, Int.toNat_natCast, hj', ↓reduceDIte]
  exact flipCoord_eq_on_ne hne x

/-- One externally specified interval for two unequal log-prime angular rates. -/
def duration (p q : Nat.Primes) := Real.pi / (modeEnergy q - modeEnergy p)

def ref (p q : Nat.Primes) (s : State) :=
  rotor ((s.cursor : ℝ) * duration p q) (modeEnergy p)

def probe (p q : Nat.Primes) (s : State) :=
  if s.opposed then -ref p q s else ref p q s

theorem synchronized (p q : Nat.Primes) (s : State) :
    probe p q s = ref p q s ↔ cut.obs s = false := by
  have hn : ref p q s ≠ 0 := by unfold ref rotor; exact Complex.exp_ne_zero _
  change _ ↔ s.opposed = false
  unfold probe
  cases s.opposed <;> simp [CharZero.neg_eq_self_iff, hn]

theorem rate_order {p q : Nat.Primes} (h : p.val < q.val) : modeEnergy p < modeEnergy q := by
  apply Real.log_lt_log
  · exact_mod_cast p.property.pos
  · exact_mod_cast h

private theorem detuning {p q : Nat.Primes} (hpq : modeEnergy p < modeEnergy q) :
    rotor (duration p q) (modeEnergy q) = -rotor (duration p q) (modeEnergy p) := by
  have e : -(duration p q * modeEnergy q) = -Real.pi + -(duration p q * modeEnergy p) := by
    have h := div_mul_cancel₀ Real.pi (sub_pos.mpr hpq).ne'
    unfold duration
    linarith
  rw [rotor, rotor, e, Complex.ofReal_add, add_mul, Complex.ofReal_neg, neg_mul,
    Complex.exp_add, Complex.exp_neg_pi_mul_I, neg_one_mul]

/-- The reference keeps its rate. The second rotor switches between the
same two rates at each step according to the next hidden bit. -/
theorem oscillator_step {p q : Nat.Primes} (hpq : modeEnergy p < modeEnergy q) (s : State) :
    0 < duration p q ∧
    ref p q (clock.T s) = ref p q s * rotor (duration p q) (modeEnergy p) ∧
    probe p q (clock.T s) = probe p q s * rotor (duration p q)
      (if s.tape s.cursor then modeEnergy q else modeEnergy p) := by
  have hr : ref p q (clock.T s) = ref p q s * rotor (duration p q) (modeEnergy p) := by
    change ref p q (step s) = _
    unfold ref rotor
    rw [← Complex.exp_add]
    simp only [step, Int.cast_add, Int.cast_one]
    push_cast
    congr 1
    ring
  refine ⟨div_pos Real.pi_pos (sub_pos.mpr hpq), hr, ?_⟩
  unfold probe
  rw [hr]
  change (if xor s.opposed (s.tape s.cursor) then _ else _) = _
  cases s.opposed <;> cases s.tape s.cursor <;> simp [detuning hpq]


/-- Every length-t visible history occurs, with the same fixed clock and
any memory update. This counts possibilities without assigning a prior. -/
theorem full (u : Bool → Bool → Bool) (t : ℕ) :
    realizedHistoriesF clock.toForwardWhole ⟨State.opposed, u⟩ t = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨path, hp⟩ := any_history (load v)
  have hit (m : ℕ) : clock.T^[m] (path 0) = path (m : ℤ) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, (hp _).1, Nat.cast_add, Nat.cast_one]
  refine ⟨path 0, ?_⟩
  funext i
  change cut.obs (clock.T^[i.val] (path 0)) = v i
  rw [hit, (hp _).2]
  simp [load, i.isLt]

/-- A one-bit reversible recorder can see every binary history. Capacity
overflow therefore does not imply a destructive memory update. -/
theorem overflow_without_merges (b : Bool) {t : ℕ} (ht : 1 ≤ t) :
    let C : FiniteCut State Bool Bool := ⟨State.opposed, fun m o => xor m o⟩
    historyOverflowBits clock.toForwardWhole C t = (t : ℝ) - 1 ∧
      updateCutTime clock.toForwardWhole C b t = 0 := by
  intro C
  refine ⟨?_, xorCut_updateCutTime_eq_zero _ State.opposed b t⟩
  unfold historyOverflowBits historyOverflowRaw histCountF C
  rw [full]
  have hc : (Set.univ : Set (Fin t → Bool)).ncard = 2 ^ t := by simp
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one]
  simp only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  have h : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  exact max_eq_right (sub_nonneg.mpr h)

/-! ## Which histories become indistinguishable?

A policy supplies a switch for the next interval. The free act itself is
outside this model. We compare possible physical registrations at fixed
past, heat and output statistics. Only the supplied switch is read.
-/

open Unification Unification.Coherence Unification.Landauer Unification.Premises

def response (p q : Nat.Primes) (s : State) (mark : Bool) :=
  probe p q (clock.T {s with tape := fun _ => mark})

/-- For a common initial phase, equality of the observed phases at the
next sample is exactly equality of the two control bits. -/
theorem same_response (p q : Nat.Primes) (s : State) (a b : Bool) :
    response p q s a = response p q s b ↔ a = b := by
  let z := rotor (((s.cursor + 1 : ℤ) : ℝ) * duration p q) (modeEnergy p)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  change (if xor s.opposed a then -z else z) = (if xor s.opposed b then -z else z) ↔ _
  cases s.opposed <;> cases a <;> cases b <;>
    simp [eq_comm (a := z), CharZero.neg_eq_self_iff, hz.symm]

/-- A uniform reversal relabels the two phase readings and preserves
the partition of histories. -/
theorem relabel (p q : Nat.Primes) (s : State) (a b : Bool) :
    response p q s (!a) = response p q s (!b) ↔ response p q s a = response p q s b := by
  cases a <;> cases b <;> simp [same_response]

private theorem send_pair {A : Type*} (x y u v : A) (h : x ≠ y) (k : u ≠ v) :
    ∃ e : Equiv.Perm A, e x = u ∧ e y = v := by
  classical
  let f := Equiv.swap x u
  have hx : f x = u := Equiv.swap_apply_left _ _
  have hu : u ≠ f y := hx ▸ f.injective.ne h
  exact ⟨f.trans (Equiv.swap (f y) v), by
    rw [Equiv.trans_apply, hx, Equiv.swap_apply_of_ne_of_ne hu k],
    Equiv.swap_apply_left _ _⟩

/-- Strengthen FW.not_which for a binary register. Fix a past, one output
law and one minimum heat. For *any* given pair of distinct histories,
a policy with those data can either merge or distinguish their phases.
The policy may depend on the pair. This uses uniform histories and the
full class of encodings, with ideal attainment in the thermal model. -/
theorem phase_partitions {K Past : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    {T : ℕ} (past : Past) (bath : ThermalBath) (overflow : 2 < Fintype.card K ^ T)
    (p q : Nat.Primes) (s : State) :
    ∃ (law : ProbDist Bool) (heat : ℝ), ∀ x y : Coherence.History K T, x ≠ y →
      ∀ together : Bool, ∃ c : FW.Choice Past K Bool T, c.past = past ∧
        outputDistribution c.next = law ∧
        (∃ run : EncodingProcess bath c.next, IsMinimum run ∧ run.process.heat = heat) ∧
        (response p q s (c.next x) = response p q s (c.next y) ↔ together = true) := by
  classical
  obtain ⟨_, b, _, _, _, run, _, hmin, _, i, j, _, hsep⟩ :=
    FW.not_which (K := K) (T := T) (B := Bool) past bath (by simp) (by simpa using overflow)
  have hni : ¬ Function.Injective b.next := by
    intro inj
    have hle := Fintype.card_le_of_injective _ inj
    exact (not_le_of_gt overflow) (by simpa [Coherence.History, Fintype.card_fun] using hle)
  obtain ⟨k, l, heq, hkl⟩ := Function.not_injective_iff.mp hni
  refine ⟨outputDistribution b.next, run.process.heat, fun x y hxy together => ?_⟩
  have pair : ∃ u v, u ≠ v ∧ (b.next u = b.next v ↔ together = true) := by
    cases together
    · exact ⟨i, j, fun h => hsep (congrArg b.next h), by simp [hsep]⟩
    · exact ⟨k, l, hkl, by simp [heq]⟩
  obtain ⟨u, v, huv, hval⟩ := pair
  obtain ⟨e, hx, hy⟩ := send_pair x y u v hxy huv
  let g := b.next ∘ e
  have law : outputDistribution g = outputDistribution b.next := by
    apply ProbDist.ext
    intro w
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have charge (f : Coherence.History K T → Bool) :
      (idealEncoding bath f).process.heat = encodingCharge bath f := by
    simp [idealEncoding, CodeOrigin.idealEncodingProcess, encodingCharge, shannonEntropy_prod,
      shannonEntropy_pointMass, shannonEntropy_uniform]
  have cost : (idealEncoding bath g).process.heat = run.process.heat := by
    rw [charge, encodingCharge, law]
    refine le_antisymm (encoding_heat_ge run) ?_
    simpa only [charge, encodingCharge] using hmin b.next (idealEncoding bath b.next)
  refine ⟨⟨past, g⟩, rfl, law, ⟨idealEncoding bath g,
    fun other candidate => cost.trans_le (hmin other candidate), cost⟩, ?_⟩
  simpa only [same_response, g, Function.comp_apply, hx, hy] using hval

end HilbertSpine.ParityClock

#print axioms HilbertSpine.ParityClock.undo
#print axioms HilbertSpine.ParityClock.any_history
#print axioms HilbertSpine.ParityClock.recover_switch
#print axioms HilbertSpine.ParityClock.scan
#print axioms HilbertSpine.ParityClock.final_bit
#print axioms HilbertSpine.ParityClock.matching
#print axioms HilbertSpine.ParityClock.conditional
#print axioms HilbertSpine.ParityClock.intervene
#print axioms HilbertSpine.ParityClock.no_predictor
#print axioms HilbertSpine.ParityClock.same_history
#print axioms HilbertSpine.ParityClock.synchronized
#print axioms HilbertSpine.ParityClock.rate_order
#print axioms HilbertSpine.ParityClock.oscillator_step
#print axioms HilbertSpine.ParityClock.full
#print axioms HilbertSpine.ParityClock.overflow_without_merges
#print axioms HilbertSpine.ParityClock.same_response
#print axioms HilbertSpine.ParityClock.relabel
#print axioms HilbertSpine.ParityClock.phase_partitions

/-! ## Local comparison of two reversible phase shifts

Here t is the current relative phase parameter on the bath orbit. Both
candidate drives act over one positive interval h. Their signs describe
relative phase drift. We assume access to the signed quadrature and the
ability to implement either drive. No future observation enters the input.
-/

namespace HilbertSpine.Prospect
open Bath

def move (h : ℝ) (minus : Bool) (t : ℝ) : ℝ := if minus then t - h else t + h

def preview (strength signedPhase h : ℝ) (minus : Bool) :=
  signal (move h minus (signedPhase / strength))

/-- The present two readings predict each conditional intensity on this
specific orbit. There is no prediction of which control will be used. -/
theorem exact_preview (t h : ℝ) (b : Bool) :
    preview (signal t) (quadrature t) h b = signal (move h b t) := by
  have hp : 0 < signal t := by unfold signal; positivity
  rw [preview, quadrature_eq, mul_div_cancel_right₀ _ hp.ne']

/-- An arbitrarily short horizon suffices to distinguish the better
alignment whenever the signed quadrature is nonzero. -/
theorem better (t : ℝ) {h : ℝ} (hh : 0 < h) :
    signal (move h false t) < signal (move h true t) ↔ 0 < quadrature t := by
  have hp : 0 < signal t := by unfold signal; positivity
  rw [quadrature_eq, mul_pos_iff_of_pos_right hp]
  change (1 + (t+h)^2)⁻¹ < (1 + (t-h)^2)⁻¹ ↔ _
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  constructor
  · intro hc
    by_contra! ht
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ht hh.le]
  · intro ht
    nlinarith [mul_pos ht hh]

/-- Maximizing the prospective overlap can still overshoot the peak. -/
theorem improvement (t : ℝ) {h : ℝ} (hh : 0 < h) :
    signal t < signal (move h (decide (0 < quadrature t)) t) ↔ h < 2 * |t| := by
  have hp : 0 < signal t := by unfold signal; positivity
  simp only [move, decide_eq_true_eq, quadrature_eq, mul_pos_iff_of_pos_right hp]
  split
  · rename_i ht
    rw [abs_of_pos ht, signal, signal, inv_lt_inv₀ (by positivity) (by positivity)]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hh]
    constructor <;> intro hx <;> nlinarith
  · rename_i ht
    rw [abs_of_nonpos (le_of_not_gt ht), signal, signal,
        inv_lt_inv₀ (by positivity) (by positivity)]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hh]
    constructor <;> intro hx <;> nlinarith

/-- Reversing the shift while retaining its label recovers the input. -/
theorem undo (h t : ℝ) (b : Bool) : move (-h) b (move h b t) = t := by
  cases b <;> simp [move]

/-- Two incoming phases have identical intensity. The only moves that
reach the peak differ. Their unlabeled endpoints coincide, so a selector
cannot always hit that peak from the current intensity alone. -/
theorem opposite_routes {h : ℝ} (hh : 0 < h) :
    signal h = signal (-h) ∧ move h true h = 0 ∧ move h false (-h) = 0 ∧
    ¬ ∃ choose : ℝ → Bool, ∀ t ∈ ({h, -h} : Set ℝ), move h (choose (signal t)) t = 0 := by
  refine ⟨(smooth_cut.2 h).symm, sub_self _, neg_add_cancel _, ?_⟩
  rintro ⟨choose, works⟩
  have ha := works h (by simp)
  have hb := works (-h) (by simp)
  rw [smooth_cut.2] at hb
  cases hc : choose (signal h) <;> simp [move, hc] at ha hb <;> linarith

end HilbertSpine.Prospect

#print axioms HilbertSpine.Prospect.exact_preview
#print axioms HilbertSpine.Prospect.better
#print axioms HilbertSpine.Prospect.improvement
#print axioms HilbertSpine.Prospect.undo
#print axioms HilbertSpine.Prospect.opposite_routes
