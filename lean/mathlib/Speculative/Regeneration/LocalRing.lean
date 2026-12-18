import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Abel

/-!
# Reversible pattern readout on a ring

Two signals move one site per tick in opposite directions. At every site a
local clock controls a reversible tally of unequal symbols. A comparison
on the return lap stores one bit. The two laps restore the *received*
signals, including any errors. The code corrects the output pattern.

The only common timing assumption in the recovery theorem is that the
local clocks start at zero. No step has access to a centre or a template.
-/

namespace Speculative.Regeneration.LocalRing

open Finset

variable {n : ℕ} {A : Type*} [DecidableEq A]

/-- Local phase, signed mismatch count, visible bit and spare bit. -/
structure Cell (n : ℕ) where
  clock : ZMod (n + n)
  tally : ℤ
  bits : Bool × Bool

/-- Each site holds the two passing symbols and its own cell. -/
structure State (n : ℕ) (A : Type*) where
  left : ZMod n → A
  right : ZMod n → A
  cell : ZMod n → Cell n

/-- Store the prior display in the second slot and toggle the incoming
spare exactly when the score is within the threshold. -/
def write (k : ℕ) (z : ℤ) (bits : Bool × Bool) : Bool × Bool :=
  (if z ≤ k then !bits.2 else bits.2, bits.1)

def unwrite (k : ℕ) (z : ℤ) (bits : Bool × Bool) : Bool × Bool :=
  (bits.2, if z ≤ k then !bits.1 else bits.1)

theorem write_inverse (k : ℕ) (z : ℤ) (b : Bool × Bool) :
    unwrite k z (write k z b) = b ∧ write k z (unwrite k z b) = b := by
  by_cases h : z ≤ k <;> simp [write, unwrite, h]

def delta (p : ZMod (n+n)) (d : ℕ) : ℤ := if p.val < n then d else -(d : ℤ)

/-- Same rule at every site on every tick. A cell reads its own counter
at the start of the return lap, before removing the first mismatch. -/
def tick (k d : ℕ) (c : Cell n) : Cell n :=
  ⟨c.clock + 1, c.tally + delta c.clock d,
    if c.clock.val = n then write k c.tally c.bits else c.bits⟩

def untick (k d : ℕ) (c : Cell n) : Cell n :=
  let p := c.clock - 1
  let z := c.tally - delta p d
  ⟨p, z, if p.val = n then unwrite k z c.bits else c.bits⟩

theorem untick_tick (k d : ℕ) (c : Cell n) : untick k d (tick k d c) = c := by
  by_cases h : c.clock.val = n <;> simp [tick, untick, h, (write_inverse k _ _).1]

theorem tick_untick (k d : ℕ) (c : Cell n) : tick k d (untick k d c) = c := by
  by_cases h : (c.clock-1).val = n <;> simp [tick, untick, h, (write_inverse k _ _).2]

def miss (a b : A) : ℕ := if a ≠ b then 1 else 0

def step (k : ℕ) (s : State n A) : State n A :=
  ⟨fun i => s.left (i+1), fun i => s.right (i-1),
   fun i => tick k (miss (s.left i) (s.right i)) (s.cell i)⟩

def unstep (k : ℕ) (s : State n A) : State n A :=
  ⟨fun i => s.left (i-1), fun i => s.right (i+1),
   fun i => untick k (miss (s.left (i-1)) (s.right (i+1))) (s.cell i)⟩

/-- Invertibility holds even for unsynchronised clocks, nonzero
tallies and occupied spare bits. -/
theorem reversible (k : ℕ) (s : State n A) :
    unstep k (step k s) = s ∧ step k (unstep k s) = s := by
  simp [step, unstep, untick_tick, tick_untick]

/-- Only this site and its two immediate neighbours determine its next state. -/
theorem radius_one (k : ℕ) (s u : State n A) (i : ZMod n)
    (l : s.left (i+1) = u.left (i+1)) (r : s.right (i-1) = u.right (i-1))
    (a : s.left i = u.left i) (b : s.right i = u.right i) (c : s.cell i = u.cell i) :
    (step k s).left i = (step k u).left i ∧
    (step k s).right i = (step k u).right i ∧ (step k s).cell i = (step k u).cell i :=
  ⟨l, r, by simp only [step, a, b, c]⟩

def run (k : ℕ) (s : State n A) : ℕ → State n A
  | 0 => s
  | t+1 => step k (run k s t)

theorem travel (k : ℕ) (s : State n A) (t : ℕ) (i : ZMod n) :
    (run k s t).left i = s.left (i+t) ∧ (run k s t).right i = s.right (i-t) := by
  induction t generalizing i with
  | zero => simp [run]
  | succ t ih =>
    simp only [run, step, (ih (i+1)).1, (ih (i-1)).2, Nat.cast_succ]
    constructor <;> congr 1 <;> abel

def load (a b : ZMod n → A) (bits : ZMod n → Bool × Bool) : State n A :=
  ⟨a, b, fun i => ⟨0, 0, bits i⟩⟩

def sample (a b : ZMod n → A) (i : ZMod n) (t : ℕ) : ℕ :=
  miss (a (i+t)) (b (i-t))

def score (a b : ZMod n → A) (i : ZMod n) (t : ℕ) : ℕ :=
  ∑ j ∈ range t, sample a b i j

theorem score_succ (a b : ZMod n → A) (i : ZMod n) (t : ℕ) :
    score a b i (t+1) = score a b i t + sample a b i t := sum_range_succ _ _

theorem cell_succ (k : ℕ) (a b : ZMod n → A) (bits : ZMod n → Bool × Bool)
    (i : ZMod n) (t : ℕ) :
    (run k (load a b bits) (t+1)).cell i =
      tick k (sample a b i t) ((run k (load a b bits) t).cell i) := by
  have h := travel k (load a b bits) t i
  rw [run]
  simp only [step, h.1, h.2]
  rfl

theorem first_lap (k : ℕ) (a b : ZMod n → A) (bits : ZMod n → Bool × Bool)
    (i : ZMod n) {t : ℕ} (ht : t ≤ n) :
    (run k (load a b bits) t).cell i = ⟨t, score a b i t, bits i⟩ := by
  induction t with
  | zero => simp [run, load, score]
  | succ t ih =>
    have lt : t < n := ht
    rw [cell_succ, ih lt.le, score_succ]
    simp [tick, delta, ZMod.val_natCast_of_lt (show t < n+n by omega), lt, lt.ne]

theorem second_lap (k : ℕ) (a b : ZMod n → A) (bits : ZMod n → Bool × Bool)
    (i : ZMod n) {t : ℕ} (ht : t ≤ n) :
    (run k (load a b bits) (n+t)).cell i =
      ⟨↑(n+t), (score a b i n : ℤ) - score a b i t,
       if t = 0 then bits i else write k (score a b i n) (bits i)⟩ := by
  induction t with
  | zero =>
    rw [Nat.add_zero, first_lap k a b bits i le_rfl]
    simp [score]
  | succ t ih =>
    have lt : t < n := ht
    have val : ((↑(n+t) : ZMod (n+n))).val = n+t :=
      ZMod.val_natCast_of_lt (by omega)
    have periodic : sample a b i (n+t) = sample a b i t := by
      simp [sample]
    rw [Nat.add_succ, cell_succ, ih lt.le, periodic, score_succ]
    by_cases z : t = 0
    · subst t
      simp only [tick, delta, val]
      simp [score, sub_eq_add_neg]
    · simp only [tick, delta, val]
      simp only [ite_eq_right (show ¬ n+t < n by omega),
        ite_eq_right (show n+t ≠ n by omega), ite_eq_right z, ite_eq_right (Nat.succ_ne_zero t),
        Nat.cast_succ, Nat.cast_add]
      congr 1
      abel

/-- A reflection pairs the left symbol at 2i-x with the right symbol at x. -/
def reflect (i : ZMod n) (a : ZMod n → A) : ZMod n → A := fun x => a (i+i-x)

variable [NeZero n]

/-- One full pass computes a Hamming distance without a global read. -/
theorem score_eq_distance (a b : ZMod n → A) (i : ZMod n) :
    score a b i n = hammingDist (reflect i a) b := by
  unfold score hammingDist
  rw [Finset.card_filter]
  refine Finset.sum_bij (fun t _ => i - (t : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro t ht u hu eq
    have e := congrArg ZMod.val (sub_right_inj.mp eq)
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ht),
      ZMod.val_natCast_of_lt (mem_range.mp hu)] using e
  · intro x _
    exact ⟨(i-x).val, mem_range.mpr (ZMod.val_lt _), by simp⟩
  · intro t _
    have h : i+i-(i-(t : ZMod n)) = i+t := by abel
    simp only [sample, miss, reflect, h]

/-- On the second lap all cells clear their tallies. No errors are
erased from the incoming signals. The old display goes into the spare. -/
theorem two_laps (k : ℕ) (a b : ZMod n → A) (bits : ZMod n → Bool × Bool) :
    run k (load a b bits) (n+n) =
      load a b (fun i => write k (hammingDist (reflect i a) b) (bits i)) := by
  have left : (run k (load a b bits) (n+n)).left = a := by
    funext i
    rw [(travel _ _ _ _).1]
    simp [load]
  have right : (run k (load a b bits) (n+n)).right = b := by
    funext i
    rw [(travel _ _ _ _).2]
    simp [load]
  have cells : (run k (load a b bits) (n+n)).cell =
      fun i => (⟨0, 0, write k (hammingDist (reflect i a) b) (bits i)⟩ : Cell n) := by
    funext i
    rw [second_lap k a b bits i le_rfl]
    simp only [ZMod.natCast_self, sub_self, ite_eq_right (NeZero.ne n), score_eq_distance]
  let s := run k (load a b bits) (n+n)
  change State.mk s.left s.right s.cell = _
  rw [show s.left = a from left, show s.right = b from right,
    show s.cell = _ from cells]
  rfl

/-- Reflection permutes a lane and preserves its number of errors. -/
theorem reflect_distance (i : ZMod n) (a a' : ZMod n → A) :
    hammingDist (reflect i a) (reflect i a') = hammingDist a a' := by
  unfold hammingDist
  refine Finset.card_bij (fun x _ => i+i-x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => sub_right_inj.mp h
  · intro y hy
    refine ⟨i+i-y, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    simpa only [reflect, sub_sub_cancel] using (mem_filter.mp hy).2

/-- The score at *every* site changes by at most the total damage across
the two signals. The two sets of corruptions can be chosen adversarially. -/
theorem score_perturbation (i : ZMod n) (a b a' b' : ZMod n → A) :
    hammingDist (reflect i a') b' ≤ hammingDist (reflect i a) b +
      (hammingDist a a' + hammingDist b b') := by
  have h := hammingDist_triangle (reflect i a') (reflect i a) b'
  rw [reflect_distance, hammingDist_comm a' a] at h
  have l := hammingDist_triangle (reflect i a) b b'
  omega

/-- A separated family of reflected copies is a code for a single centre.
The template a and centre c are hypotheses on the input, never step parameters. -/
def Separated (a : ZMod n → A) (c : ZMod n) (k : ℕ) : Prop :=
  ∀ i, i ≠ c → 2*k < hammingDist (reflect i a) (reflect c a)

theorem decode_iff (a a' b' : ZMod n → A) (c : ZMod n) (k : ℕ)
    (sep : Separated a c k) (err : hammingDist a a' + hammingDist (reflect c a) b' ≤ k)
    (i : ZMod n) : hammingDist (reflect i a') b' ≤ k ↔ i = c := by
  constructor
  · intro h
    by_contra ne
    have d := sep i ne
    have g := score_perturbation i a' b' a (reflect c a)
    rw [hammingDist_comm a' a, hammingDist_comm b' (reflect c a)] at g
    omega
  · rintro rfl
    have h := score_perturbation i a (reflect i a) a' b'
    rw [hammingDist_self] at h
    omega

/-- Every initial visible pattern is replaced with the correct centre
indicator. The old pattern remains in the spare bits, as reversibility requires. -/
theorem recover (a a' b' : ZMod n → A) (c : ZMod n) (k : ℕ)
    (sep : Separated a c k) (err : hammingDist a a' + hammingDist (reflect c a) b' ≤ k)
    (old : ZMod n → Bool) :
    run k (load a' b' (fun i => (old i, false))) (n+n) =
      load a' b' (fun i => (decide (i = c), old i)) := by
  rw [two_laps]
  apply congrArg (load a' b')
  funext i
  simp [write, decode_iff a a' b' c k sep err i]

omit [NeZero n] [DecidableEq A] in
/-- If two centres have the same double, the noiseless input is identical.
Even a decoder with unrestricted access cannot distinguish them. -/
theorem indistinguishable_centres (a : ZMod n → A) {c d : ZMod n} (he : c+c = d+d) (ne : c ≠ d) :
    ¬ ∃ f : (ZMod n → A) → ZMod n, f (reflect c a) = c ∧ f (reflect d a) = d := by
  rintro ⟨f, hc, hd⟩
  have e : reflect c a = reflect d a := by
    funext x
    unfold reflect
    rw [he]
  exact ne (hc.symm.trans ((congrArg f e).trans hd))

/-- Distinct symbols give maximum separation whenever doubling is injective. -/
theorem injective_code (a : ZMod n → A) (ha : Function.Injective a)
    (dbl : Function.Injective (fun i : ZMod n => i+i)) (c : ZMod n) {k : ℕ}
    (hk : 2*k < n) : Separated a c k := by
  intro i ne
  have h (x : ZMod n) : reflect i a x ≠ reflect c a x :=
    fun eq => ne (dbl (sub_left_inj.mp (ha eq)))
  unfold hammingDist
  rw [Finset.filter_true_of_mem (fun x _ => h x), Finset.card_univ, ZMod.card]
  exact hk

/-- The binary word with ones at the three nonzero quadratic residues mod 7. -/
def seven (x : ZMod 7) : Bool := decide (x = 1 ∨ x = 2 ∨ x = 4)

theorem seven_distance : ∀ i j : ZMod 7, i ≠ j →
    hammingDist (reflect i seven) (reflect j seven) = 4 := by
  decide +kernel

theorem seven_recovers (a b : ZMod 7 → Bool) (c : ZMod 7)
    (err : hammingDist seven a + hammingDist (reflect c seven) b ≤ 1)
    (old : ZMod 7 → Bool) :
    run 1 (load a b (fun i => (old i, false))) 14 =
      load a b (fun i => (decide (i = c), old i)) := by
  refine recover seven a b c 1 ?_ err old
  intro i hi
  rw [seven_distance i c hi]
  decide

/-- Two missing ones erase the distinction between centres zero and one.
This obstruction applies to every decoder, even one that sees both full lanes. -/
theorem seven_two_errors :
    ¬ ∃ f : (ZMod 7 → Bool) → (ZMod 7 → Bool) → ZMod 7,
      ∀ c a b, hammingDist seven a + hammingDist (reflect c seven) b ≤ 2 → f a b = c := by
  rintro ⟨f, ok⟩
  let b : ZMod 7 → Bool := fun x => decide (x = 5)
  have h0 : hammingDist (reflect 0 seven) b = 2 := by unfold b; decide +kernel
  have h1 : hammingDist (reflect 1 seven) b = 2 := by unfold b; decide +kernel
  have p := ok 0 seven b (by simp [h0])
  have q := ok 1 seven b (by simp [h1])
  exact (by decide : (0 : ZMod 7) ≠ 1) (p.symm.trans q)

/-- A margin at every site guarantees an arbitrary pattern of output bits.
e is the total error allowance for the two incoming lanes together. -/
theorem recover_pattern (a b a' b' : ZMod n → A) (target old : ZMod n → Bool)
    (k e : ℕ) (err : hammingDist a a' + hammingDist b b' ≤ e)
    (margin : ∀ i, if target i then hammingDist (reflect i a) b + e ≤ k
      else k + e < hammingDist (reflect i a) b) :
    run k (load a' b' (fun i => (old i, false))) (n+n) =
      load a' b' (fun i => (target i, old i)) := by
  rw [two_laps]
  apply congrArg (load a' b')
  funext i
  have up := score_perturbation i a b a' b'
  have down := score_perturbation i a' b' a b
  rw [hammingDist_comm a' a, hammingDist_comm b' b] at down
  specialize margin i
  cases h : target i <;> simp [h] at margin
  · have gt : ¬ hammingDist (reflect i a') b' ≤ k := by omega
    simp [write, gt]
  · have le : hammingDist (reflect i a') b' ≤ k := by omega
    simp [write, le]

/-! A 31-site binary example. The constants are masks in little-endian
site order. The fixed left lane marks the nonzero quadratic residues.
The two right lanes were selected by finite search. The mode parameter
only labels the examples and never enters the transition rule. -/

def left31 (i : ZMod 31) : Bool := Nat.testBit 303908790 i.val

def right31 (two : Bool) (i : ZMod 31) : Bool :=
  Nat.testBit (if two then 1328267972 else 297241313) i.val

def target31 (two : Bool) (i : ZMod 31) : Bool :=
  if two then decide (i = 2 ∨ i = 17) else decide (i = 28)

theorem margin31 : ∀ two : Bool, ∀ i : ZMod 31,
    if target31 two i then hammingDist (reflect i left31) (right31 two) + 2 ≤ 10
    else 10 + 2 < hammingDist (reflect i left31) (right31 two) := by
  decide +kernel

/-- One fixed rule with threshold ten restores one or two designated sites
in 62 ticks, for every pattern on the display and up to two signal errors. -/
theorem recover31 (two : Bool) (a b old : ZMod 31 → Bool)
    (he : hammingDist left31 a + hammingDist (right31 two) b ≤ 2) :
    run 10 (load a b (fun i => (old i, false))) 62 =
      load a b (fun i => (target31 two i, old i)) :=
  recover_pattern left31 (right31 two) a b (target31 two) old 10 2 he (margin31 two)

/-- A rotation shifts signals and cells together. -/
def rotate (d : ZMod n) (s : State n A) : State n A :=
  ⟨fun i => s.left (i-d), fun i => s.right (i-d), fun i => s.cell (i-d)⟩

omit [NeZero n] in
/-- No site is distinguished. Rotation commutes with every finite run. -/
theorem run_rotate (k t : ℕ) (d : ZMod n) (s : State n A) :
    run k (rotate d s) t = rotate d (run k s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a (i : ZMod n) : i+1-d = i-d+1 := by abel
    have b (i : ZMod n) : i-1-d = i-d-1 := by abel
    rw [run, ih, run]
    simp only [step, rotate, a, b]

theorem rotated_recovery (two : Bool) (d : ZMod 31) (a b old : ZMod 31 → Bool)
    (he : hammingDist left31 a + hammingDist (right31 two) b ≤ 2) :
    run 10 (rotate d (load a b (fun i => (old i, false)))) 62 =
      rotate d (load a b (fun i => (target31 two i, old i))) := by
  rw [run_rotate, recover31 two a b old he]

/-- Some right lane three flips from the clean one leaves target site 2 off, so the
two-error guarantee of `recover31` is tight for this rule. (The witness flips sites 1, 2
and 4; the score rising from eight to eleven is computed in the proof, not stated.) -/
theorem third_error :
    ∃ b : ZMod 31 → Bool, hammingDist (right31 true) b = 3 ∧
      target31 true 2 = true ∧
      ((run 10 (load left31 b (fun _ => (false, false))) 62).cell 2).bits.1 = false := by
  let b : ZMod 31 → Bool := fun i => Nat.testBit 1328267986 i.val
  have d : hammingDist (reflect 2 left31) b = 11 := by unfold b; decide +kernel
  refine ⟨b, by unfold b; decide +kernel, by decide, ?_⟩
  rw [show 62 = 31+31 from rfl, two_laps]
  simp [load, write, d]

/-- Both incoming symbols at a site and at its clockwise neighbour. -/
def block (two : Bool) (i : ZMod 31) : (Bool × Bool) × (Bool × Bool) :=
  ((left31 i, right31 two i), (left31 (i+1), right31 two (i+1)))

/-- A certificate pairing the 31 local observations in the two examples. -/
def matchSites (i : ZMod 31) : ZMod 31 :=
  [17, 4, 10, 3, 1, 14, 6, 7, 8, 9, 5, 30, 12, 0, 20, 15, 16, 24, 19, 18, 25, 21, 23, 26, 27, 28, 11, 13, 2, 22, 29][i.val]?.getD 0

def undoMatch (i : ZMod 31) : ZMod 31 :=
  [13, 4, 28, 3, 1, 10, 6, 7, 8, 9, 2, 26, 12, 27, 5, 15, 16, 0, 19, 18, 14, 21, 29, 22, 17, 20, 23, 24, 25, 30, 11][i.val]?.getD 0

def matching : ZMod 31 ≃ ZMod 31 where
  toFun := matchSites
  invFun := undoMatch
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem block_match : ∀ i, block false i = block true (matching i) := by
  decide +kernel

def histogram (two : Bool) (w : (Bool × Bool) × (Bool × Bool)) : ℕ :=
  ∑ i : ZMod 31, if block two i = w then 1 else 0

/-- The entire histogram of directed adjacent pairs of input sites agrees. -/
theorem matched_histograms : histogram false = histogram true := by
  funext w
  unfold histogram
  exact Fintype.sum_equiv matching _ _ (fun i => by rw [block_match i])

/-- Even all sixteen frequencies together cannot predict the number of
active sites for these two clean inputs. Spatial order matters. -/
theorem no_histogram_decoder :
    ¬ ∃ f : (((Bool × Bool) × (Bool × Bool)) → ℕ) → ℕ, ∀ two,
        f (histogram two) = (Finset.univ.filter (fun i => target31 two i)).card := by
  rintro ⟨f,h⟩
  have d : (Finset.univ.filter (fun i => target31 false i)).card ≠
      (Finset.univ.filter (fun i => target31 true i)).card := by decide +kernel
  exact d ((h false).symm.trans ((congrArg f matched_histograms).trans (h true)))

end Speculative.Regeneration.LocalRing

#print axioms Speculative.Regeneration.LocalRing.write_inverse
#print axioms Speculative.Regeneration.LocalRing.untick_tick
#print axioms Speculative.Regeneration.LocalRing.tick_untick
#print axioms Speculative.Regeneration.LocalRing.reversible
#print axioms Speculative.Regeneration.LocalRing.radius_one
#print axioms Speculative.Regeneration.LocalRing.travel
#print axioms Speculative.Regeneration.LocalRing.score_succ
#print axioms Speculative.Regeneration.LocalRing.cell_succ
#print axioms Speculative.Regeneration.LocalRing.first_lap
#print axioms Speculative.Regeneration.LocalRing.second_lap
#print axioms Speculative.Regeneration.LocalRing.score_eq_distance
#print axioms Speculative.Regeneration.LocalRing.two_laps
#print axioms Speculative.Regeneration.LocalRing.reflect_distance
#print axioms Speculative.Regeneration.LocalRing.score_perturbation
#print axioms Speculative.Regeneration.LocalRing.decode_iff
#print axioms Speculative.Regeneration.LocalRing.recover
#print axioms Speculative.Regeneration.LocalRing.indistinguishable_centres
#print axioms Speculative.Regeneration.LocalRing.injective_code
#print axioms Speculative.Regeneration.LocalRing.seven_distance
#print axioms Speculative.Regeneration.LocalRing.seven_recovers
#print axioms Speculative.Regeneration.LocalRing.seven_two_errors
#print axioms Speculative.Regeneration.LocalRing.recover_pattern
#print axioms Speculative.Regeneration.LocalRing.margin31
#print axioms Speculative.Regeneration.LocalRing.recover31
#print axioms Speculative.Regeneration.LocalRing.run_rotate
#print axioms Speculative.Regeneration.LocalRing.rotated_recovery
#print axioms Speculative.Regeneration.LocalRing.third_error
#print axioms Speculative.Regeneration.LocalRing.block_match
#print axioms Speculative.Regeneration.LocalRing.matched_histograms
#print axioms Speculative.Regeneration.LocalRing.no_histogram_decoder
