module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A reversible exchange hidden behind a scalar record

The visible coordinate exchanges amplitude with two one-sided reservoirs.
The update is reversible, while the visible amplitude can decay when the
incoming reservoir is empty.  This is a toy state-space construction only.
-/

namespace FoldExchange
noncomputable section

structure State where
  visible : ℝ
  incoming : ℕ → ℝ
  outgoing : ℕ → ℝ

def tail (u : ℕ → ℝ) : ℕ → ℝ := fun n => u (n + 1)

def cons (head : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => head
  | n + 1 => u n

@[simp] theorem tail_cons (head : ℝ) (u : ℕ → ℝ) : tail (cons head u) = u := by
  funext n
  cases n <;> rfl

@[simp] theorem cons_tail (u : ℕ → ℝ) : cons (u 0) (tail u) = u := by
  funext n
  cases n with
  | zero => rfl
  | succ n => rfl

def step (a b : ℝ) (s : State) : State :=
  { visible := a * s.visible + b * s.incoming 0
    incoming := tail s.incoming
    outgoing := cons (-b * s.visible + a * s.incoming 0) s.outgoing }

def unstep (a b : ℝ) (s : State) : State :=
  { visible := a * s.visible - b * s.outgoing 0
    incoming := cons (b * s.visible + a * s.outgoing 0) s.incoming
    outgoing := tail s.outgoing }

theorem step_unstep (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (s : State) :
    step a b (unstep a b s) = s := by
  cases s with
  | mk x u v =>
    simp only [step, unstep, State.mk.injEq]
    constructor
    · simp [cons]
      ring_nf at h ⊢
      linear_combination x * h
    constructor
    · exact tail_cons _ _
    · funext n
      cases n <;> simp [cons, tail]
      ring_nf at h ⊢
      linear_combination v 0 * h

theorem unstep_step (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (s : State) :
    unstep a b (step a b s) = s := by
  cases s with
  | mk x u v =>
    simp only [step, unstep, State.mk.injEq]
    constructor
    · simp [cons]
      ring_nf at h ⊢
      linear_combination x * h
    constructor
    · funext n
      cases n
      · simp [cons]
        ring_nf at h ⊢
        linear_combination u 0 * h
      · rfl
    · exact tail_cons _ _

def reversibleStep (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : State ≃ State where
  toFun := step a b
  invFun := unstep a b
  left_inv s := unstep_step a b h s
  right_inv s := step_unstep a b h s

theorem exchange_energy (a b x u : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (a * x + b * u) ^ 2 + (-b * x + a * u) ^ 2 = x ^ 2 + u ^ 2 := by
  linear_combination (x^2 + u^2) * h

theorem visible_energy_balance (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (s : State) :
    (step a b s).visible ^ 2 +
        ((step a b s).outgoing 0) ^ 2 =
      s.visible ^ 2 + (s.incoming 0) ^ 2 := by
  exact exchange_energy a b s.visible (s.incoming 0) h

def zeroIncoming (x : ℝ) : State :=
  { visible := x, incoming := fun _ => 0, outgoing := fun _ => 0 }

theorem zeroIncoming_step (a b x : ℝ) :
    (step a b (zeroIncoming x)).visible = a * x := by
  simp [step, zeroIncoming]

theorem zeroIncoming_incoming (a b x : ℝ) (n m : ℕ) :
    ((step a b)^[n] (zeroIncoming x)).incoming m = 0 := by
  induction n generalizing m with
  | zero => simp [zeroIncoming]
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp [step, tail]
      exact ih (m + 1)

theorem zeroIncoming_iterate (a b x : ℝ) (n : ℕ) :
    ((step a b)^[n] (zeroIncoming x)).visible = a ^ n * x := by
  induction n with
  | zero => simp [zeroIncoming]
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp [step, zeroIncoming_incoming, ih, pow_succ]
      ring

theorem recover_visible_when_a_zero (b : ℝ) (h : b ^ 2 = 1) (s : State) :
    (unstep 0 b (step 0 b s)).visible = s.visible := by
  exact congrArg State.visible (unstep_step 0 b (by simpa using h) s)

end
end FoldExchange
