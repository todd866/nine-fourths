import Unification.RegistrationSpine.Composition

/-!
# Reversible controls with a state-independent loop reading

The hidden state can be arbitrary. Each family of controls composes by
addition of its input and commutes with offsets of a real register. No
composition rule for the register reading of a loop is assumed.
-/
namespace Unification.RegistrationSpine.Loop
open RecordCone RecordTests _root_.Unification.RegistrationSpine.Composition

variable {S : Type*}

def shift (r : ℝ) (z : S × ℝ) : S × ℝ := (z.1, z.2 + r)

theorem shift_add (a b : ℝ) (z : S × ℝ) :
    shift (a+b) z = shift a (shift b z) := by
  simp [shift,add_comm,add_left_comm]

theorem shift_unique {a b : ℝ} {z : S × ℝ} (h : shift a z = shift b z) : a = b :=
  add_left_cancel (show z.2 + a = z.2 + b from congrArg Prod.snd h)

/-- The register is a passive, signed accumulator. The control is free
to change the hidden state and to add a state-dependent offset. -/
structure Control (S : Type*) where
  act : V → S × ℝ → S × ℝ
  zero : ∀ z, act 0 z = z
  merge : ∀ x y z, act (x+y) z = act x (act y z)
  passive : ∀ x r z, act x (shift r z) = shift r (act x z)

variable (A B : Control S)

theorem undo (x : V) (z : S × ℝ) : A.act (-x) (A.act x z) = z := by
  rw [← A.merge,neg_add_cancel,A.zero]

theorem redo (x : V) (z : S × ℝ) : A.act x (A.act (-x) z) = z := by
  rw [← A.merge,add_neg_cancel,A.zero]

/-- A, B, undo A, undo B. This is an algebraic word, with no duration
and no location assigned to a control. -/
def run (x y : V) (z : S × ℝ) : S × ℝ :=
  B.act (-y) (A.act (-x) (B.act y (A.act x z)))

theorem reverse (x y : V) (z : S × ℝ) :
    run B A y x (run A B x y z) = z := by
  unfold run
  rw [redo,redo,undo,undo]

/-- A test on the dynamics. Every rectangular loop restores the entire
hidden state. Its register increment depends only on the two controls. -/
def Clean (w : V → V → ℝ) : Prop :=
  ∀ x y z, run A B x y z = shift (w x y) z

variable {A B} {w : V → V → ℝ}

theorem exchange_iff : Clean A B w ↔
    ∀ x y z, B.act y (A.act x z) = shift (w x y) (A.act x (B.act y z)) := by
  constructor
  · intro h x y z
    have e := congrArg (fun s => A.act x (B.act y s)) (h x y z)
    simpa only [run,redo,A.passive,B.passive] using e
  · intro e x y z
    unfold run
    rw [e x y z,A.passive,B.passive,undo,undo]

theorem reversed_reading (h : Clean A B w) :
    Clean B A (fun y x => -w x y) := by
  rw [exchange_iff]
  intro y x z
  rw [exchange_iff.mp h x y z,← shift_add,neg_add_cancel]
  simp [shift]

/-- Hidden states need no linear structure. The two exchange orders
compute the same net shift, hence the reading adds in the first input. -/
theorem add_left (s : S) (h : Clean A B w) (x y z : V) :
    w (x+y) z = w x z + w y z := by
  have e := exchange_iff.mp h
  have q := e (x+y) z (s,0)
  rw [A.merge,A.merge,e x,e y,A.passive,← shift_add] at q
  exact (shift_unique q).symm

theorem add_right (s : S) (h : Clean A B w) (x y z : V) :
    w x (y+z) = w x y + w x z := by
  have e : -w x (y+z) = -w x y + -w x z :=
    add_left s (reversed_reading h) y z x
  linarith

def response (w : V → V → ℝ) (x : V) : ℝ := w x x

theorem composition (s : S) (h : Clean A B w) : Pairwise (response w) := by
  intro x y z
  simp only [response,add_left s h,add_right s h]
  ring

/-- A doubled loop has quadruple reading. No linear component is possible. -/
theorem doubling (s : S) (h : Clean A B w) (x : V) :
    response w (x+x) = 4 * response w x := by
  simp only [response,add_left s h,add_right s h]
  ring

theorem repeats (s : S) (h : Clean A B w) {t : ℝ}
    (tests : Nine t (fun k => response w k = 0)) : Repeats (response w) := by
  refine ⟨fun i hi => ?_,?_⟩
  · rw [doubling s h,(tests.1 i hi).1,mul_zero]
  · rw [doubling s h,(tests.1 1 (by decide)).2,mul_zero]

theorem interval (s : S) (h : Clean A B w) (c : Continuous (response w))
    {t : ℝ} (ht : Resolves t) (p : Nine t (fun k => response w k = 0))
    {k : V} {lo hi : ℝ} (b : Brackets k lo hi) :
    response w k = response w (balanced 1) * (lo * hi) :=
  from_composition c (composition s h) ht p (repeats s h p) b

theorem recover_order (s : S) (h : Clean A B w) (c : Continuous (response w))
    {t : ℝ} (ht : Resolves t) (p : Nine t (fun k => response w k = 0))
    (pos : 0 < response w (balanced 1)) (x y : V) :
    Before x y ↔ x 0 ≤ y 0 ∧ 0 ≤ response w (y-x) :=
  order_from_response c (composition s h) ht p (repeats s h p) pos x y

end Unification.RegistrationSpine.Loop
#print axioms Unification.RegistrationSpine.Loop.shift_add
#print axioms Unification.RegistrationSpine.Loop.shift_unique
#print axioms Unification.RegistrationSpine.Loop.undo
#print axioms Unification.RegistrationSpine.Loop.redo
#print axioms Unification.RegistrationSpine.Loop.reverse
#print axioms Unification.RegistrationSpine.Loop.exchange_iff
#print axioms Unification.RegistrationSpine.Loop.reversed_reading
#print axioms Unification.RegistrationSpine.Loop.add_left
#print axioms Unification.RegistrationSpine.Loop.add_right
#print axioms Unification.RegistrationSpine.Loop.composition
#print axioms Unification.RegistrationSpine.Loop.doubling
#print axioms Unification.RegistrationSpine.Loop.repeats
#print axioms Unification.RegistrationSpine.Loop.interval
#print axioms Unification.RegistrationSpine.Loop.recover_order
