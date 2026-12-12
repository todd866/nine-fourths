import Speculative.Regeneration.PhaseReadout

/-!
# Local decoding with an unknown time origin

For the two binary rings in LocalRing a detector can correct three symbol
errors even if each site begins its period at an independent phase. Only
a count of eleven needs any information about the ordering of the samples.
At that count, two sets of relative delays resolve the ambiguity.
-/

namespace Speculative.Regeneration.RelativeTime

open LocalRing PhaseReadout Finset

abbrev Word := ZMod 31 → Bool

def ones (x : Word) := univ.filter fun i => x i ≠ false

def weight (x : Word) := (ones x).card

/-- Starting a recording d ticks later. -/
def later (d : ZMod 31) (x : Word) : Word := fun t => x (t+d)

/-- The two six-sample patterns found by search. Missing positions
are unconstrained, and the delays wrap around the ring. -/
def delays (b : Bool) : Finset (ZMod 31) :=
  if b then {0, 6, 9, 17, 18, 21} else {0, 4, 5, 8, 11, 14}

abbrev marked (x : Word) : Prop :=
  ∃ (b : Bool) (t : ZMod 31), ∀ j ∈ delays b, x (t+j) ≠ false

def decode (x : Word) : Bool :=
  decide (weight x ≤ 10 ∨ (weight x = 11 ∧ marked x))

theorem weight_later (d : ZMod 31) (x : Word) : weight (later d x) = weight x := by
  unfold weight ones
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)

theorem marked_later (d : ZMod 31) (x : Word) : marked (later d x) ↔ marked x := by
  constructor
  · rintro ⟨b,t,h⟩
    refine ⟨b,t+d,fun j hj => ?_⟩
    rw [show t+d+j = t+j+d by abel]
    exact h j hj
  · rintro ⟨b,t,h⟩
    refine ⟨b,t-d,fun j hj => ?_⟩
    unfold later
    rw [show t-d+j+d = t+j by abel]
    exact h j hj

/-- The decision is invariant to the choice of local time origin,
including on words outside the two example families. -/
theorem decode_later (d : ZMod 31) (x : Word) : decode (later d x) = decode x := by
  simp only [decode, weight_later, marked_later]

theorem marked_mono {x y : Word} (sub : ones x ⊆ ones y) (h : marked x) : marked y := by
  obtain ⟨b,t,h⟩ := h
  exact ⟨b,t,fun j hj => (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _, h j hj⟩))).2⟩

def diff (x y : Word) := univ.filter fun i => x i ≠ y i

theorem cover (x y : Word) : ones y ⊆ ones x ∪ diff x y := by
  intro i hi
  by_cases h : x i = y i
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by rw [h]; exact (mem_filter.mp hi).2⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem weight_le (x y : Word) : weight y ≤ weight x + hammingDist x y :=
  (card_le_card (cover x y)).trans (card_union_le _ _)

/-- If every allowed change was needed to increase the weight, no
existing one could have been lost. -/
theorem no_losses (x y : Word) (tight : weight x + hammingDist x y ≤ weight y) :
    ones x ⊆ ones y := by
  have e : ones y = ones x ∪ diff x y :=
    eq_of_subset_of_card_le (cover x y) ((card_union_le _ _).trans tight)
  rw [e]
  exact subset_union_left

/-- A certificate on the clean signals only. At the boundary weights
eight and fourteen the two labels have opposite pattern tests. -/
theorem clean : ∀ two : Bool, ∀ i : ZMod 31,
    let x := history i left31 (right31 two)
    if target31 two i then weight x ≤ 8 ∧ (weight x = 8 → marked x)
    else 14 ≤ weight x ∧ (weight x = 14 → ¬ marked x) := by
  decide +kernel

/-- All words within three comparisons of a clean history decode correctly. -/
theorem correct (two : Bool) (i : ZMod 31) (y : Word)
    (err : hammingDist (history i left31 (right31 two)) y ≤ 3) :
    decode y = target31 two i := by
  let x := history i left31 (right31 two)
  change hammingDist x y ≤ 3 at err
  have lo := weight_le y x
  rw [hammingDist_comm y x] at lo
  have hi := weight_le x y
  have g := clean two i
  cases h : target31 two i
  · have m : 14 ≤ weight x ∧ (weight x = 14 → ¬ marked x) := by simpa only [h, Bool.false_eq_true, ↓reduceIte] using g
    have fail : ¬ (weight y ≤ 10 ∨ (weight y = 11 ∧ marked y)) := by
      rintro (small | ⟨tie,hm⟩)
      · omega
      · have sub := no_losses y x (by rw [hammingDist_comm y x]; omega)
        exact m.2 (by omega) (marked_mono sub hm)
    exact decide_eq_false fail
  · have m : weight x ≤ 8 ∧ (weight x = 8 → marked x) := by simpa only [h, ↓reduceIte] using g
    apply decide_eq_true
    by_cases small : weight y ≤ 10
    · exact Or.inl small
    · exact Or.inr ⟨by omega, marked_mono (no_losses x y (by omega)) (m.2 (by omega))⟩

/-- Offsets are arbitrary and need not agree between sites. Errors
are counted once across the two received lanes. -/
theorem arbitrary_origins (two : Bool) (a b : Word) (offset : ZMod 31 → ZMod 31)
    (err : hammingDist left31 a + hammingDist (right31 two) b ≤ 3) :
    (fun i => decode (later (offset i) (history i a b))) = target31 two := by
  funext i
  rw [decode_later]
  exact correct two i _ ((history_errors i left31 (right31 two) a b).trans err)

/-- An observer starting d ticks late sees exactly the rotated history. -/
theorem sample_origin (i d t : ZMod 31) (a b : Word) :
    later d (history i a b) t = (a (i+d+t) != b (i-d-t)) := by
  unfold later history
  rw [show i+(t+d) = i+d+t by abel, show i-(t+d) = i-d-t by abel]

/-- This local register stores samples by toggling the addressed slot.
The same rule on the next pass erases them again. -/
def capture (x scratch : Word) : ℕ → Word
  | 0 => scratch
  | t+1 => fun j => if j = (t : ZMod 31) then
      (capture x scratch t j != x t) else capture x scratch t j

theorem partial_capture (x scratch : Word) (t : ℕ) (ht : t ≤ 31) (j : ZMod 31) :
    capture x scratch t j = if j.val < t then (scratch j != x j) else scratch j := by
  induction t with
  | zero => simp [capture]
  | succ t ih =>
    simp only [capture, ih (by omega)]
    by_cases h : j = (t : ZMod 31)
    · subst j
      simp [ZMod.val_natCast_of_lt (show t < 31 by omega)]
    · have ne : j.val ≠ t := fun e => h (by rw [← e, ZMod.natCast_zmod_val])
      simp only [ite_eq_right h, show j.val < t+1 ↔ j.val < t by omega]

theorem capture_lap (x scratch : Word) (j : ZMod 31) :
    capture x scratch 31 j = (scratch j != x j) := by
  rw [partial_capture x scratch 31 le_rfl, ite_eq_left (ZMod.val_lt j)]

theorem restore_scratch (x scratch : Word) :
    capture x (capture x scratch 31) 31 = scratch := by
  funext j
  rw [capture_lap, capture_lap]
  cases scratch j <;> cases x j <;> rfl

/-- Store the decision in a separate bit, then uncompute the local trace.
Repeated application to the same input reverses the entire operation. -/
def echo (x : Word) (s : Word × Bool) : Word × Bool :=
  let trace := capture x s.1 31
  (capture x trace 31, s.2 != decode trace)

theorem echo_involutive (x : Word) : Function.Involutive (echo x) := by
  rintro ⟨s,b⟩
  simp only [echo, restore_scratch]
  cases b <;> cases decode (capture x s 31) <;> rfl

/-- Each clock may start at its own phase. Both the signal and its
local scratch are retained or restored, with only the output bit changed. -/
theorem relative_echo (two : Bool) (a b : Word)
    (err : hammingDist left31 a + hammingDist (right31 two) b ≤ 3)
    (i d : ZMod 31) (out : Bool) :
    echo (later d (history i a b)) (fun _ => false, out) =
      (fun _ => false, out != target31 two i) := by
  have cleanLap (x : Word) : capture x (fun _ => false) 31 = x := by
    funext j
    rw [capture_lap]
    cases x j <;> rfl
  simp only [echo, restore_scratch]
  simp only [cleanLap, decode_later,
    correct two i (history i a b) ((history_errors i left31 (right31 two) a b).trans err)]

/-- Admitting arbitrary starting phases does not weaken the existing
four-error obstruction, since it still includes the aligned case. -/
theorem no_four :
    ¬ ∃ f : Word → Bool, ∀ (b : Word), hammingDist (right31 true) b ≤ 4 →
      ∀ i d, f (later d (history i left31 b)) = target31 true i := by
  rintro ⟨f,h⟩
  apply no_history_decoder
  refine ⟨f, fun b e i => ?_⟩
  have z (x : Word) : later 0 x = x := by funext k; simp [later]
  simpa only [z] using h b e i 0

end Speculative.Regeneration.RelativeTime

#print axioms Speculative.Regeneration.RelativeTime.weight_later
#print axioms Speculative.Regeneration.RelativeTime.marked_later
#print axioms Speculative.Regeneration.RelativeTime.decode_later
#print axioms Speculative.Regeneration.RelativeTime.marked_mono
#print axioms Speculative.Regeneration.RelativeTime.cover
#print axioms Speculative.Regeneration.RelativeTime.weight_le
#print axioms Speculative.Regeneration.RelativeTime.no_losses
#print axioms Speculative.Regeneration.RelativeTime.clean
#print axioms Speculative.Regeneration.RelativeTime.correct
#print axioms Speculative.Regeneration.RelativeTime.arbitrary_origins
#print axioms Speculative.Regeneration.RelativeTime.sample_origin
#print axioms Speculative.Regeneration.RelativeTime.partial_capture
#print axioms Speculative.Regeneration.RelativeTime.capture_lap
#print axioms Speculative.Regeneration.RelativeTime.restore_scratch
#print axioms Speculative.Regeneration.RelativeTime.echo_involutive
#print axioms Speculative.Regeneration.RelativeTime.relative_echo
#print axioms Speculative.Regeneration.RelativeTime.no_four
