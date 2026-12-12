import Speculative.Regeneration.LocalRing

/-!
# When retaining the timing of local comparisons improves correction

The local cell can compare its binary mismatch signal with a fixed
periodic reference instead of always comparing it with zero. All sites
use the same reference. This file proves the resulting two-lap computation
and sharp worst-case error bounds for the two selected 31-site examples.
-/

namespace Speculative.Regeneration.PhaseReadout

open LocalRing

variable {n : ℕ}

/-- The binary collision signal observed by a single site during one lap. -/
def history (i : ZMod n) (a b : ZMod n → Bool) (t : ZMod n) : Bool :=
  a (i+t) != b (i-t)

/-- The same free propagation, with a phase-dependent comparison.
The local 2n clock supplies the reference phase modulo n. -/
def advance (k : ℕ) (wave : ZMod n → Bool) (s : State n Bool) : State n Bool :=
  ⟨fun i => s.left (i+1), fun i => s.right (i-1),
   fun i => tick k (miss (s.left i != s.right i) (wave (s.cell i).clock.val)) (s.cell i)⟩

def retreat (k : ℕ) (wave : ZMod n → Bool) (s : State n Bool) : State n Bool :=
  ⟨fun i => s.left (i-1), fun i => s.right (i+1),
   fun i => untick k (miss (s.left (i-1) != s.right (i+1))
    (wave ((s.cell i).clock-1).val)) (s.cell i)⟩

theorem reversible (k : ℕ) (wave : ZMod n → Bool) (s : State n Bool) :
    retreat k wave (advance k wave s) = s ∧ advance k wave (retreat k wave s) = s := by
  have f (d : ℕ) (c : Cell n) : (tick k d c).clock = c.clock + 1 := rfl
  have g (d : ℕ) (c : Cell n) : (untick k d c).clock = c.clock - 1 := rfl
  simp [advance, retreat, f, g, untick_tick, tick_untick]

theorem zero_wave (k : ℕ) (s : State n Bool) :
    advance k (fun _ => false) s = step k s := by
  have h (x y : Bool) : miss (x != y) false = miss x y := by cases x <;> cases y <;> rfl
  simp only [advance, step, h]

def evolve (k : ℕ) (wave : ZMod n → Bool) (s : State n Bool) : ℕ → State n Bool
  | 0 => s
  | t+1 => advance k wave (evolve k wave s t)

theorem waves (k : ℕ) (wave : ZMod n → Bool) (s : State n Bool) (t : ℕ) (i : ZMod n) :
    (evolve k wave s t).left i = s.left (i+t) ∧
    (evolve k wave s t).right i = s.right (i-t) := by
  induction t generalizing i with
  | zero => simp [evolve]
  | succ t ih =>
    simp only [evolve, advance, (ih (i+1)).1, (ih (i-1)).2, Nat.cast_succ]
    constructor <;> congr 1 <;> abel

theorem clock (k : ℕ) (wave a b : ZMod n → Bool) (bits : ZMod n → Bool × Bool)
    (t : ℕ) (i : ZMod n) :
    ((evolve k wave (load a b bits) t).cell i).clock = t := by
  induction t with
  | zero => simp [evolve, load]
  | succ t ih => simp only [evolve, advance, tick, ih, Nat.cast_succ]

/-- Reduce one detector to the original model at site zero with two
virtual lanes. This changes the proof coordinates only. No node is fed
the history or an initial template by the transition. -/
theorem local_view (k : ℕ) (wave a b : ZMod n → Bool) (bits : ZMod n → Bool × Bool)
    (i : ZMod n) {t : ℕ} (ht : t ≤ n+n) :
    (evolve k wave (load a b bits) t).cell i =
      (run k (load (history i a b) (reflect 0 wave) (fun _ => bits i)) t).cell 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := waves k wave (load a b bits) t i
    rw [evolve, cell_succ]
    simp only [advance, h.1, h.2, clock, ZMod.val_natCast_of_lt (show t < n+n from ht)]
    rw [ih (by omega)]
    simp [sample, reflect, history, load]

variable [NeZero n]

/-- Every site evaluates the distance between its ordered history and
the reference. The workspace and the local clocks reset after two laps. -/
theorem readout (k : ℕ) (wave a b : ZMod n → Bool) (bits : ZMod n → Bool × Bool) :
    evolve k wave (load a b bits) (n+n) =
      load a b (fun i => write k (hammingDist (history i a b) wave) (bits i)) := by
  let s := evolve k wave (load a b bits) (n+n)
  have left : s.left = a := by
    funext i
    rw [show s.left i = _ from (waves k wave (load a b bits) (n+n) i).1]
    simp [load]
  have right : s.right = b := by
    funext i
    rw [show s.right i = _ from (waves k wave (load a b bits) (n+n) i).2]
    simp [load]
  have cells : s.cell =
      fun i => (⟨0, 0, write k (hammingDist (history i a b) wave) (bits i)⟩ : Cell n) := by
    funext i
    unfold s
    rw [local_view k wave a b bits i le_rfl, two_laps]
    simp only [load, reflect_distance]
  change State.mk s.left s.right s.cell = _
  rw [left, right, cells]
  rfl

/-- One flip in a passing lane changes at most one sample per observer. -/
theorem history_errors (i : ZMod n) (a b a' b' : ZMod n → Bool) :
    hammingDist (history i a b) (history i a' b') ≤
      hammingDist a a' + hammingDist b b' := by
  have f (x y : ZMod n → Bool) (e : ZMod n ≃ ZMod n) :
      hammingDist (fun t => x (e t)) (fun t => y (e t)) = hammingDist x y := by
    unfold hammingDist
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  refine (hammingDist_triangle _ (history i a' b) _).trans (Nat.add_le_add ?_ ?_)
  · have e := f a a' (Equiv.addLeft i)
    rw [← e]
    exact hammingDist_comp_le_hammingDist (fun t x => x != b (i-t))
  · let rev : ZMod n ≃ ZMod n := ⟨fun t => i-t, fun t => i-t, by intro t; simp,
      by intro t; simp⟩
    rw [← f b b' rev]
    exact hammingDist_comp_le_hammingDist (fun t x => a' (i+t) != x)

/-- The two nonzero phases were selected by discrete search on these
examples. They are fixed for both patterns and all sites. -/
def reference (t : ZMod 31) : Bool := decide (t = 19 ∨ t = 27)

theorem phase_margin : ∀ two : Bool, ∀ i : ZMod 31,
    if target31 two i then hammingDist (history i left31 (right31 two)) reference ≤ 6
    else 14 ≤ hammingDist (history i left31 (right31 two)) reference := by
  decide +kernel

theorem phase_correct (two : Bool) (a b : ZMod 31 → Bool)
    (he : hammingDist left31 a + hammingDist (right31 two) b ≤ 3) (i : ZMod 31) :
    hammingDist (history i a b) reference ≤ 10 ↔ target31 two i = true := by
  have noisy := (history_errors i left31 (right31 two) a b).trans he
  have up := hammingDist_triangle_left (history i a b) reference (history i left31 (right31 two))
  have down := hammingDist_triangle (history i left31 (right31 two)) (history i a b) reference
  have g := phase_margin two i
  cases h : target31 two i <;> simp [h] at g ⊢ <;> omega

theorem phase_recovery (two : Bool) (a b old : ZMod 31 → Bool)
    (he : hammingDist left31 a + hammingDist (right31 two) b ≤ 3) :
    evolve 10 reference (load a b (fun i => (old i, false))) 62 =
      load a b (fun i => (target31 two i, old i)) := by
  rw [show 62 = 31+31 from rfl, readout]
  apply congrArg (load a b)
  funext i
  simp [write, phase_correct two a b he i]

/-- Bits stored in little-endian order, as in the masks of LocalRing. -/
def lane (v : ℕ) (t : ZMod 31) : Bool := v.testBit t.val

/-- Even an arbitrary function of the mismatch *count* cannot tolerate
three errors uniformly. Sites 2 and 0 can both present a score of 11. -/
theorem no_count_decoder :
    ¬ ∃ f : ℕ → Bool, ∀ (b : ZMod 31 → Bool), hammingDist (right31 true) b ≤ 3 →
      ∀ i, f (hammingDist (reflect i left31) b) = target31 true i := by
  rintro ⟨f, ok⟩
  have x := ok (lane 1328267986) (by decide +kernel) 2
  have y := ok (lane 1328267848) (by decide +kernel) 0
  rw [show hammingDist (reflect 2 left31) (lane 1328267986) = 11 by decide +kernel] at x
  rw [show hammingDist (reflect 0 left31) (lane 1328267848) = 11 by decide +kernel] at y
  exact (by decide : target31 true 2 ≠ target31 true 0) (x.symm.trans y)

/-- Four flips on each of two possible inputs make the entire mismatch
history identical at sites with opposite targets. Even an unrestricted
common function of these ordered local comparisons cannot correct four. -/
theorem no_history_decoder :
    ¬ ∃ f : (ZMod 31 → Bool) → Bool, ∀ (b : ZMod 31 → Bool),
      hammingDist (right31 true) b ≤ 4 → ∀ i, f (history i left31 b) = target31 true i := by
  rintro ⟨f, ok⟩
  have x := ok (lane 791397058) (by decide +kernel) 2
  have y := ok (lane 1326105092) (by decide +kernel) 1
  have eq : history 2 left31 (lane 791397058) = history 1 left31 (lane 1326105092) := by
    apply funext
    decide +kernel
  exact (by decide : target31 true 2 ≠ target31 true 1)
    (x.symm.trans ((congrArg f eq).trans y))

end Speculative.Regeneration.PhaseReadout

#print axioms Speculative.Regeneration.PhaseReadout.reversible
#print axioms Speculative.Regeneration.PhaseReadout.zero_wave
#print axioms Speculative.Regeneration.PhaseReadout.waves
#print axioms Speculative.Regeneration.PhaseReadout.clock
#print axioms Speculative.Regeneration.PhaseReadout.local_view
#print axioms Speculative.Regeneration.PhaseReadout.readout
#print axioms Speculative.Regeneration.PhaseReadout.history_errors
#print axioms Speculative.Regeneration.PhaseReadout.phase_margin
#print axioms Speculative.Regeneration.PhaseReadout.phase_correct
#print axioms Speculative.Regeneration.PhaseReadout.phase_recovery
#print axioms Speculative.Regeneration.PhaseReadout.no_count_decoder
#print axioms Speculative.Regeneration.PhaseReadout.no_history_decoder
