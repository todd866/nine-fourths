import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Reciprocal clock alignment, the winding obstruction and reversible storage

A clock has p phases. Each site on an n-cycle compares only its current phase
and those of both neighbours. If all phases fit in an open semicircle, the
leading phase spreads in at most the diameter of the ring. A nonzero winding
can defeat every deterministic rule respecting both relevant shifts.

The visible alignment rule loses information. A separate reversible lift
specifies exactly where the previous phases go.
-/

namespace Speculative.Regeneration.ClockAlignment

variable {n p : ℕ}

abbrev Clocks (n p : ℕ) := ZMod n → ZMod p

/-- Follow a proposed phase if it is less than half a turn ahead.
At exactly half a turn, keep the first argument. -/
def lead (x y : ZMod p) : ZMod p := if 2 * (y-x).val < p then y else x

/-- Both neighbours influence the same update at every site. -/
def step (x : Clocks n p) : Clocks n p :=
  fun i => lead (x i) (lead (x (i-1)) (x (i+1))) + 1

def run (x : Clocks n p) : ℕ → Clocks n p
  | 0 => x
  | t+1 => step (run x t)

theorem lead_shift (x y c : ZMod p) : lead (x+c) (y+c) = lead x y + c := by
  unfold lead
  rw [add_sub_add_right_eq_sub]
  split <;> rfl

theorem shift_phase (x : Clocks n p) (c : ZMod p) :
    step (fun i => x i + c) = fun i => step x i + c := by
  funext i
  simp only [step, lead_shift]
  abel

theorem shift_site (x : Clocks n p) (d : ZMod n) :
    step (fun i => x (i+d)) = fun i => step x (i+d) := by
  funext i
  simp only [step, show i-1+d = i+d-1 by abel, show i+1+d = i+d+1 by abel]

/-- In a common short arc, the leading clock is the one with smaller lag.
The anchor q is used for this proof and is absent from the dynamics. -/
theorem lead_lag (q : ZMod p) (a b : ℕ) (ha : 2*a < p) (hb : 2*b < p) :
    lead (q-(a : ZMod p)) (q-(b : ZMod p)) = q - (↑(min a b) : ZMod p) := by
  unfold lead
  rw [show q-(b : ZMod p)-(q-(a : ZMod p)) = (a : ZMod p) - b by abel]
  by_cases h : b ≤ a
  · rw [← Nat.cast_sub h, ZMod.val_natCast_of_lt (show a-b < p by omega),
      min_eq_right h, ite_eq_left (by omega)]
  · have e : (a : ZMod p)-b = ↑(p-(b-a)) := by
      rw [Nat.cast_sub (show b-a ≤ p by omega), Nat.cast_sub (show a ≤ b by omega),
          ZMod.natCast_self]
      abel
    rw [e, ZMod.val_natCast_of_lt (show p-(b-a) < p by omega),
        min_eq_left (by omega), ite_eq_right (by omega)]

/-- Lags in the frame rotating with the leading phase. -/
def spread (d : ZMod n → ℕ) : ℕ → ZMod n → ℕ
  | 0 => d
  | t+1 => fun i => min (spread d t i) (min (spread d t (i-1)) (spread d t (i+1)))

theorem lag_bound (d : ZMod n → ℕ) (t : ℕ) (i : ZMod n) :
    spread d t i ≤ d i := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (min_le_left _ _).trans ih

theorem rotating_frame (q : ZMod p) (d : ZMod n → ℕ) (arc : ∀ i, 2*d i < p)
    (t : ℕ) (i : ZMod n) :
    run (fun j => q - (d j : ZMod p)) t i = q + (t : ZMod p) - (spread d t i : ZMod p) := by
  induction t generalizing i with
  | zero => simp [run, spread]
  | succ t ih =>
    have h (j : ZMod n) : 2 * spread d t j < p :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (lag_bound d t j)) (arc j)
    simp only [run, step, ih, spread]
    rw [lead_lag _ _ _ (h (i-1)) (h (i+1)), lead_lag _ _ _ (h i)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (min_le_left _ _)) (h (i-1))), Nat.cast_succ]
    abel

theorem stays_zero (d : ZMod n → ℕ) {t s : ℕ} (le : t ≤ s) (i : ZMod n)
    (h : spread d t i = 0) : spread d s i = 0 := by
  induction s, le using Nat.le_induction with
  | base => exact h
  | succ u _ ih => simp [spread, ih]

theorem fronts (d : ZMod n → ℕ) (j : ZMod n) (h : d j = 0) (t : ℕ) :
    spread d t (j+t) = 0 ∧ spread d t (j-t) = 0 := by
  induction t with
  | zero => simp [spread, h]
  | succ t ih =>
    constructor
    · simp only [spread, Nat.cast_succ]
      rw [show j+(t+1 : ZMod n)-1 = j+t by abel, ih.1]
      simp
    · simp only [spread, Nat.cast_succ]
      rw [show j-(t+1 : ZMod n)+1 = j-t by abel, ih.2]
      simp

theorem reaches [NeZero n] (d : ZMod n → ℕ) (j : ZMod n) (h : d j = 0)
    (t : ℕ) (ht : n/2 ≤ t) (i : ZMod n) : spread d t i = 0 := by
  let k := (i-j).val
  have hk : k < n := ZMod.val_lt _
  have he : (k : ZMod n) = i-j := ZMod.natCast_zmod_val _
  by_cases small : k ≤ t
  · have f := (fronts d j h k).1
    rw [he, add_sub_cancel] at f
    exact stays_zero d small i f
  · have f := (fronts d j h (n-k)).2
    rw [Nat.cast_sub hk.le, he, ZMod.natCast_self, show j-(0-(i-j)) = i by abel] at f
    exact stays_zero d (show n-k ≤ t by omega) i f

/-- Synchronisation within the ring diameter for any period and size.
At least one clock starts at the leading phase and all lags are short. -/
theorem align [NeZero n] (q : ZMod p) (d : ZMod n → ℕ)
    (arc : ∀ i, 2*d i < p) (front : ∃ j, d j = 0)
    (t : ℕ) (ht : n/2 ≤ t) : run (fun i => q - (d i : ZMod p)) t = fun _ => q + (t : ZMod p) := by
  obtain ⟨j,hj⟩ := front
  funext i
  rw [rotating_frame q d arc, reaches d j hj t ht, Nat.cast_zero, sub_zero]

/-- Rotation and change of phase origin are symmetries of the rule.
Any deterministic map with both symmetries preserves a winding state,
up to a uniform offset. No locality hypothesis is needed. -/
theorem winding (F : Clocks n n → Clocks n n)
    (space : ∀ x d, F (fun i => x (i+d)) = fun i => F x (i+d))
    (phase : ∀ x d, F (fun i => x i + d) = fun i => F x i + d)
    (i : ZMod n) : F id i = F id 0 + i := by
  have e := (space id i).symm.trans (phase id i)
  simpa using congrFun e 0

theorem winding_run (t : ℕ) (i : ZMod n) :
    run (id : Clocks n n) t i = run (id : Clocks n n) t 0 + i := by
  apply winding (fun x => run x t)
  · intro x d
    induction t with
    | zero => rfl
    | succ t ih => rw [run, ih, shift_site]; rfl
  · intro x d
    induction t with
    | zero => rfl
    | succ t ih => rw [run, ih, shift_phase]; rfl

theorem no_lock (t : ℕ) :
    ¬ ∃ q : ZMod 31, run (id : Clocks 31 31) t = fun _ => q := by
  rintro ⟨q,h⟩
  have e := winding_run (n := 31) t 1
  rw [h] at e
  exact (by decide : (0 : ZMod 31) ≠ 1)
    (add_left_cancel (show q + 0 = q + 1 by simpa using e))

/-- Finite reversible storage. Each site has m clock registers whose
indices rotate. Slot zero is visible. The predecessor of zero receives the
next phase by addition, so an occupied slot never loses its old value. -/
abbrev Tape (m n p : ℕ) := ZMod m → Clocks n p

variable {m : ℕ}

def push (s : Tape m n p) : Tape m n p := fun j =>
  if j = 0 then s (j-1) + step (s 0) else s (j-1)

def pop (s : Tape m n p) : Tape m n p := fun j =>
  if j+1 = 0 then s (j+1) - step (s 1) else s (j+1)

/-- The inverse uses the old visible layer retained in slot one. -/
theorem push_pop (hm : (1 : ZMod m) ≠ 0) (s : Tape m n p) :
    pop (push s) = s ∧ push (pop s) = s := by
  constructor <;> funext j <;> simp [push, pop, hm] <;> split <;> simp_all

def start (m : ℕ) (x : Clocks n p) : Tape m n p := fun j => if j = 0 then x else 0

def roll (s : Tape m n p) : ℕ → Tape m n p
  | 0 => s
  | t+1 => push (roll s t)

def rewind (s : Tape m n p) : ℕ → Tape m n p
  | 0 => s
  | t+1 => rewind (pop s) t

theorem rewind_roll (hm : (1 : ZMod m) ≠ 0) (s : Tape m n p) (t : ℕ) :
    rewind (roll s t) t = s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [roll, rewind, (push_pop hm _).1, ih]

/-- Before the tape fills up, the visible layer follows the unlifted
local coupling exactly. The tail is still clean. -/
theorem visible (x : Clocks n p) (t : ℕ) (ht : t < m) :
    roll (start m x) t 0 = run x t ∧
    ∀ j : ℕ, t < j → j < m → roll (start m x) t (j : ZMod m) = 0 := by
  induction t with
  | zero =>
    constructor
    · simp [roll, start, run]
    · intro j hj lt
      have ne : (j : ZMod m) ≠ 0 := by
        intro e
        have a := ZMod.val_natCast_of_lt lt
        rw [e, ZMod.val_zero] at a
        omega
      simp [roll, start, ne]
  | succ t ih =>
    obtain ⟨head, tail⟩ := ih (by omega)
    constructor
    · have last := tail (m-1) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, ZMod.natCast_self] at last
      simp only [roll, push, ↓reduceIte, last, head, zero_add, run]
    · intro j hj lt
      have ne : (j : ZMod m) ≠ 0 := by
        intro e
        have a := ZMod.val_natCast_of_lt lt
        rw [e, ZMod.val_zero] at a
        omega
      rw [roll]
      simp only [push, ite_eq_right ne]
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ j)]
      exact tail _ (by omega) (by omega)

/-- At tick 15 the 31 clocks agree. Running the inverse then recovers
the entire pre-alignment state, including the original phase differences. -/
theorem reversible_alignment (q : ZMod 31) (d : ZMod 31 → ℕ)
    (arc : ∀ i, d i ≤ 15) (front : ∃ j, d j = 0) :
    let x : Clocks 31 31 := fun i => q - (d i : ZMod 31)
    let s := start 16 x
    roll s 15 0 = (fun _ => q + 15) ∧ rewind (roll s 15) 15 = s := by
  dsimp only
  constructor
  · rw [(visible _ 15 (by decide : 15 < 16)).1]
    exact align q d (fun i => by specialize arc i; omega) front 15 (by decide)
  · exact rewind_roll (by decide) _ _

end Speculative.Regeneration.ClockAlignment

#print axioms Speculative.Regeneration.ClockAlignment.lead_shift
#print axioms Speculative.Regeneration.ClockAlignment.shift_phase
#print axioms Speculative.Regeneration.ClockAlignment.shift_site
#print axioms Speculative.Regeneration.ClockAlignment.lead_lag
#print axioms Speculative.Regeneration.ClockAlignment.lag_bound
#print axioms Speculative.Regeneration.ClockAlignment.rotating_frame
#print axioms Speculative.Regeneration.ClockAlignment.stays_zero
#print axioms Speculative.Regeneration.ClockAlignment.fronts
#print axioms Speculative.Regeneration.ClockAlignment.reaches
#print axioms Speculative.Regeneration.ClockAlignment.align
#print axioms Speculative.Regeneration.ClockAlignment.winding
#print axioms Speculative.Regeneration.ClockAlignment.winding_run
#print axioms Speculative.Regeneration.ClockAlignment.no_lock
#print axioms Speculative.Regeneration.ClockAlignment.push_pop
#print axioms Speculative.Regeneration.ClockAlignment.rewind_roll
#print axioms Speculative.Regeneration.ClockAlignment.visible
#print axioms Speculative.Regeneration.ClockAlignment.reversible_alignment
