module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-!
# Classical signalling, as a finite bridge

Spence (1973, *Q. J. Econ.* 87, 355–374), Zahavi (1975, *J. Theor. Biol.* 53, 205–214)
and Grafen (1990, *J. Theor. Biol.* 144, 517–546) treat a signal as information about a
type the sender already has. Crawford and Sobel (1982, *Econometrica* 50, 1431–1451)
treat cheap talk the same way: the sender knows its type and speaks for free.

Two calibrations from the later literature are stated here as theorems, not as
extra assumptions. Lachmann, Számadó and Bergstrom (2001, *Proc. Natl. Acad. Sci.
USA* 98, 13189–13194) and Penn and Számadó (2020, *Biol. Rev.* 95, 267–290): what
separates types is a difference in cost, and that difference can sit entirely on
the deviation. A separating equilibrium can therefore have zero cost on the path
that is played.

Players are individual senders and receivers. A firm, a commune or a species is
not an agent in this file.

The known-type hypothesis is the type of a classical strategy, `SenderType → Msg`
or `Fin 3 → Fin 3`. `Unification.Signalling.SelfOpaque` is what remains when that
argument is replaced by a channel.
-/

namespace Unification.Signalling.Classical

/-- The two types of a finite Spence–Grafen sender. -/
inductive SenderType
  | low
  | high
  deriving DecidableEq

/-- A quiet message and an ornate one. -/
inductive Msg
  | quiet
  | ornate
  deriving DecidableEq

/-- A finite Spence education game, or Grafen's handicap game in the same shape.

The receiver pays a wage according to the type it believes, not according to the
type the sender is. `cost t s` is what type `t` pays to send `s`. Quiet is free
for both types. -/
structure SpenceGrafen where
  wageLow : ℚ
  wageHigh : ℚ
  wage_lt : wageLow < wageHigh
  cost : SenderType → Msg → ℚ
  quiet_low : cost .low .quiet = 0
  quiet_high : cost .high .quiet = 0
  cost_nonneg : ∀ t s, 0 ≤ cost t s

namespace SpenceGrafen

/-- The wage gain from being believed high rather than low. -/
def wageGap (M : SpenceGrafen) : ℚ := M.wageHigh - M.wageLow

theorem wageGap_pos (M : SpenceGrafen) : 0 < M.wageGap := by
  unfold wageGap
  linarith [M.wage_lt]

/-- Wage paid when the receiver's belief is `believed`. -/
def wageOf (M : SpenceGrafen) : SenderType → ℚ
  | .low => M.wageLow
  | .high => M.wageHigh

/-- Sender payoff: the wage attached to the receiver's belief about the message,
minus the cost of sending it. -/
def senderPayoff (M : SpenceGrafen) (t : SenderType) (s : Msg)
    (belief : Msg → SenderType) : ℚ :=
  M.wageOf (belief s) - M.cost t s

/-- Each type strictly prefers its own message to the other one. -/
def StrictIC (M : SpenceGrafen) (send : SenderType → Msg)
    (belief : Msg → SenderType) : Prop :=
  ∀ t s, s ≠ send t → M.senderPayoff t (send t) belief > M.senderPayoff t s belief

/-- Each type weakly prefers its own message. -/
def WeakIC (M : SpenceGrafen) (send : SenderType → Msg)
    (belief : Msg → SenderType) : Prop :=
  ∀ t s, M.senderPayoff t (send t) belief ≥ M.senderPayoff t s belief

/-- The two types send different messages. -/
def Separating (send : SenderType → Msg) : Prop :=
  send .low ≠ send .high

/-- Both types send the same message. -/
def Pooling (send : SenderType → Msg) : Prop :=
  send .low = send .high

/-- On-path beliefs of the separating profile: quiet was sent by the low type,
ornate by the high type. -/
def separatingBelief : Msg → SenderType
  | .quiet => .low
  | .ornate => .high

/-- Low sends quiet, high sends ornate. -/
def separatingSend : SenderType → Msg
  | .low => .quiet
  | .high => .ornate

/-- Both types send quiet. The receiver's belief, below, ignores the message. -/
def poolingSend : SenderType → Msg
  | .low => .quiet
  | .high => .quiet

/-- Belief that ignores the message and treats every sender as low. -/
def poolingBelief : Msg → SenderType := fun _ => .low

/-- Single crossing, as a differential cost. Quiet is free, so the extra cost of
the ornate message is `cost t ornate`. The wage gap sits strictly between the
high type's extra cost and the low type's. -/
def DifferentialCost (M : SpenceGrafen) : Prop :=
  M.cost .high .ornate < M.wageGap ∧ M.wageGap < M.cost .low .ornate

/-- The two types pay the same cost for each message. -/
def EqualCost (M : SpenceGrafen) : Prop :=
  ∀ s, M.cost .low s = M.cost .high s

theorem separatingSend_separating : Separating separatingSend := by
  simp [Separating, separatingSend]

theorem separatingSend_reveals (t : SenderType) :
    separatingBelief (separatingSend t) = t := by
  cases t <;> rfl

theorem poolingSend_pooling : Pooling poolingSend := by
  unfold Pooling poolingSend
  rfl

/-- Under differential cost the separating profile is a strict equilibrium, the
two types send different messages, and the receiver who hears the message
recovers the type. The signal is informative. -/
theorem separating_of_differential (M : SpenceGrafen) (h : M.DifferentialCost) :
    M.StrictIC separatingSend separatingBelief ∧
      Separating separatingSend ∧
        ∀ t, separatingBelief (separatingSend t) = t := by
  refine ⟨?_, separatingSend_separating, separatingSend_reveals⟩
  intro t s hs
  cases t with
  | low =>
      cases s with
      | quiet => exact absurd rfl hs
      | ornate =>
          have hgap : M.wageGap < M.cost .low .ornate := h.2
          simp only [senderPayoff, wageOf, separatingSend, separatingBelief,
            M.quiet_low, sub_zero]
          show M.wageLow > M.wageHigh - M.cost .low .ornate
          unfold wageGap at hgap
          linarith
  | high =>
      cases s with
      | ornate => exact absurd rfl hs
      | quiet =>
          have hgap : M.cost .high .ornate < M.wageGap := h.1
          simp only [senderPayoff, wageOf, separatingSend, separatingBelief,
            M.quiet_high, sub_zero]
          show M.wageHigh - M.cost .high .ornate > M.wageLow
          unfold wageGap at hgap
          linarith

/-- Differential cost is a strict single-crossing gap: the low type's extra cost
of the ornate message exceeds the high type's. -/
theorem differential_single_crossing (M : SpenceGrafen) (h : M.DifferentialCost) :
    M.cost .high .ornate - M.cost .high .quiet <
      M.cost .low .ornate - M.cost .low .quiet := by
  rw [M.quiet_low, M.quiet_high, sub_zero, sub_zero]
  linarith [h.1, h.2]

/-- Lachmann, Számadó and Bergstrom (2001); Penn and Számadó (2020). If the high
type's ornate message is free, differential cost still separates, and neither
type pays anything on the path that is played. The cost that does the work is
the low type's cost of mimicking. -/
theorem unpaid_separating_equilibrium (M : SpenceGrafen) (h : M.DifferentialCost)
    (hfree : M.cost .high .ornate = 0) :
    M.StrictIC separatingSend separatingBelief ∧
      M.cost .low (separatingSend .low) = 0 ∧
        M.cost .high (separatingSend .high) = 0 ∧
          M.wageGap < M.cost .low .ornate := by
  refine ⟨(separating_of_differential M h).1, ?_, ?_, h.2⟩
  · simp [separatingSend, M.quiet_low]
  · simp [separatingSend, hfree]

theorem equalCost_not_differential (M : SpenceGrafen) (h : M.EqualCost) :
    ¬ M.DifferentialCost := by
  intro hd
  have heq := h .ornate
  linarith [hd.1, hd.2]

/-- On-path beliefs of a separating strategy name the type that sent the message. -/
def OnPath (send : SenderType → Msg) (belief : Msg → SenderType) : Prop :=
  ∀ t, belief (send t) = t

/-- Equal costs: no strict separating equilibrium with correct on-path beliefs.
Whichever type is asked to send the ornate message, strict incentive
compatibility fails. -/
theorem equalCost_no_strict_separating (M : SpenceGrafen) (hEq : M.EqualCost)
    (send : SenderType → Msg) (belief : Msg → SenderType)
    (hSep : Separating send) (hOn : OnPath send belief)
    (hIC : M.StrictIC send belief) : False := by
  have hne : send .low ≠ send .high := hSep
  cases hL : send .low <;> cases hH : send .high
  · exact hne (by simp [hL, hH])
  · -- low sends quiet, high sends ornate
    have hBL : belief .quiet = .low := by simpa [hL] using hOn .low
    have hBH : belief .ornate = .high := by simpa [hH] using hOn .high
    have hLow := hIC .low .ornate (by simp [hL])
    have hHigh := hIC .high .quiet (by simp [hH])
    simp only [senderPayoff, wageOf, hL, hH, hBL, hBH, M.quiet_low, M.quiet_high,
      sub_zero] at hLow hHigh
    have hcost := hEq .ornate
    linarith
  · -- low sends ornate, high sends quiet
    have hBH : belief .quiet = .high := by simpa [hH] using hOn .high
    have hBL : belief .ornate = .low := by simpa [hL] using hOn .low
    have hLow := hIC .low .quiet (by simp [hL])
    simp only [senderPayoff, wageOf, hL, hBL, hBH, M.quiet_low, sub_zero] at hLow
    have hcost : 0 ≤ M.cost .low .ornate := M.cost_nonneg _ _
    linarith [M.wage_lt, hcost]
  · exact hne (by simp [hL, hH])

/-- Equal costs: both types sending quiet, and a receiver who ignores the
message, is a weak equilibrium. The informative strict equilibrium is the one
that failed above. -/
theorem equalCost_pooling_equilibrium (M : SpenceGrafen) (_hEq : M.EqualCost) :
    Pooling poolingSend ∧ M.WeakIC poolingSend poolingBelief := by
  refine ⟨poolingSend_pooling, ?_⟩
  intro t s
  cases t <;> cases s <;>
    simp only [senderPayoff, wageOf, poolingSend, poolingBelief, M.quiet_low,
      M.quiet_high, sub_zero] <;>
    linarith [M.cost_nonneg .low .ornate, M.cost_nonneg .high .ornate]

end SpenceGrafen

/-! ## Witnesses

`witnessFree` separates with both on-path costs equal to zero.
`witnessPaid` is the older picture, in which the high type pays on the path. -/

def freeCost : SenderType → Msg → ℚ
  | .low, .quiet => 0
  | .low, .ornate => 2
  | .high, .quiet => 0
  | .high, .ornate => 0

def paidCost : SenderType → Msg → ℚ
  | .low, .quiet => 0
  | .low, .ornate => 2
  | .high, .quiet => 0
  | .high, .ornate => (1 : ℚ) / 2

def witnessFree : SpenceGrafen where
  wageLow := 0
  wageHigh := 1
  wage_lt := by norm_num
  cost := freeCost
  quiet_low := rfl
  quiet_high := rfl
  cost_nonneg := by intro t s; cases t <;> cases s <;> norm_num [freeCost]

def witnessPaid : SpenceGrafen where
  wageLow := 0
  wageHigh := 1
  wage_lt := by norm_num
  cost := paidCost
  quiet_low := rfl
  quiet_high := rfl
  cost_nonneg := by intro t s; cases t <;> cases s <;> norm_num [paidCost]

theorem witnessFree_differential : witnessFree.DifferentialCost := by
  unfold SpenceGrafen.DifferentialCost SpenceGrafen.wageGap witnessFree freeCost
  norm_num

theorem witnessPaid_differential : witnessPaid.DifferentialCost := by
  unfold SpenceGrafen.DifferentialCost SpenceGrafen.wageGap witnessPaid paidCost
  norm_num

theorem witnessFree_unpaid :
    witnessFree.StrictIC SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ∧
      witnessFree.cost .low .quiet = 0 ∧
        witnessFree.cost .high .ornate = 0 := by
  have h :=
    SpenceGrafen.unpaid_separating_equilibrium witnessFree witnessFree_differential rfl
  refine ⟨h.1, ?_, ?_⟩
  · simpa [SpenceGrafen.separatingSend] using h.2.1
  · simpa [SpenceGrafen.separatingSend] using h.2.2.1

theorem witnessPaid_high_pays :
    witnessPaid.StrictIC SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ∧
      witnessPaid.cost .high .ornate = (1 : ℚ) / 2 := by
  refine ⟨(SpenceGrafen.separating_of_differential witnessPaid witnessPaid_differential).1, rfl⟩

def equalCostWitness : SpenceGrafen where
  wageLow := 0
  wageHigh := 1
  wage_lt := by norm_num
  cost := fun _ s =>
    match s with
    | .quiet => 0
    | .ornate => 2
  quiet_low := rfl
  quiet_high := rfl
  cost_nonneg := by
    intro _ s
    cases s <;> norm_num

theorem equalCostWitness_pools :
    equalCostWitness.EqualCost ∧
      ¬ equalCostWitness.DifferentialCost ∧
        SpenceGrafen.Pooling SpenceGrafen.poolingSend ∧
          equalCostWitness.WeakIC SpenceGrafen.poolingSend SpenceGrafen.poolingBelief := by
  have hEq : equalCostWitness.EqualCost := by
    intro s
    cases s <;> rfl
  refine ⟨hEq, SpenceGrafen.equalCost_not_differential _ hEq,
    (SpenceGrafen.equalCost_pooling_equilibrium _ hEq).1,
    (SpenceGrafen.equalCost_pooling_equilibrium _ hEq).2⟩

/-! ## Crawford–Sobel, finite

Types and actions are `Fin 3`. Payoff is the negative square of the distance
between the action and the sender's target. The receiver's target is the type.
The sender's target is the type plus `bias`. Bias `0` is aligned interest.
Bias `1` is misaligned: each type wants an action one step higher than the truth,
clipped only by the arithmetic, not by a separate bound.

A strategy of type `Fin 3 → Fin 3` is the known-type hypothesis. The sender
conditions on its type. -/

/-- Negative squared distance from `action` to `target + bias`. -/
def csPayoff (bias target action : ℤ) : ℤ :=
  -((action - (target + bias)) * (action - (target + bias)))

/-- A cheap-talk protocol. `send` reads the type. `act` reads only the message. -/
structure CheapTalk where
  send : Fin 3 → Fin 3
  act : Fin 3 → Fin 3

/-- The receiver's action equals the sender's type. -/
def fullyRevealing (p : CheapTalk) : Prop :=
  ∀ t, p.act (p.send t) = t

def senderPayoff (bias : ℤ) (t a : Fin 3) : ℤ :=
  csPayoff bias (t.val : ℤ) (a.val : ℤ)

def receiverPayoff (t a : Fin 3) : ℤ :=
  senderPayoff 0 t a

/-- The sender, who knows `t`, does not gain by naming some other message. -/
def senderIC (bias : ℤ) (p : CheapTalk) : Prop :=
  ∀ t m, senderPayoff bias t (p.act (p.send t)) ≥ senderPayoff bias t (p.act m)

/-- The receiver, told the type by a fully revealing message, does not gain by
playing some other action. Stated for every type against the action the
protocol actually plays for that type. -/
def receiverIC (p : CheapTalk) : Prop :=
  ∀ t a, receiverPayoff t (p.act (p.send t)) ≥ receiverPayoff t a

/-- Honest transmission: the message is the type, and the action is the message. -/
def honest : CheapTalk where
  send := id
  act := id

theorem csPayoff_self (t : ℤ) : csPayoff 0 t t = 0 := by
  unfold csPayoff
  ring

theorem senderPayoff_aligned_self (t : Fin 3) : senderPayoff 0 t t = 0 := by
  unfold senderPayoff csPayoff
  ring

theorem csPayoff_aligned_le (target action : ℤ) : csPayoff 0 target action ≤ 0 := by
  unfold csPayoff
  have : 0 ≤ (action - (target + 0)) * (action - (target + 0)) := mul_self_nonneg _
  linarith

theorem senderPayoff_aligned_le (t a : Fin 3) : senderPayoff 0 t a ≤ 0 :=
  csPayoff_aligned_le (t.val : ℤ) (a.val : ℤ)

theorem fullyRevealing_honest : fullyRevealing honest := fun _ => rfl

/-- Aligned interests, and a sender who knows its type: honest cheap talk is a
fully revealing equilibrium. -/
theorem aligned_cheap_talk_fully_informative :
    fullyRevealing honest ∧ senderIC 0 honest ∧ receiverIC honest := by
  refine ⟨fullyRevealing_honest, ?_, ?_⟩
  · intro t m
    simp only [honest, id, senderPayoff_aligned_self]
    exact senderPayoff_aligned_le t m
  · intro t a
    simp only [honest, id, receiverPayoff, senderPayoff_aligned_self]
    exact senderPayoff_aligned_le t a

theorem misaligned_break_payoff : senderPayoff 1 0 1 = 0 := by
  unfold senderPayoff csPayoff
  norm_num

theorem misaligned_keep_payoff : senderPayoff 1 0 0 = -1 := by
  unfold senderPayoff csPayoff
  norm_num

/-- Misaligned interests: no fully revealing protocol is incentive-compatible
for the sender, even though the sender knows its type. Type `0` gains by
naming the message that draws action `1`. -/
theorem misaligned_no_fully_revealing :
    ∀ p : CheapTalk, fullyRevealing p → ¬ senderIC 1 p := by
  intro p hrev hic
  have hineq := hic 0 (p.send 1)
  rw [hrev 0, hrev 1] at hineq
  rw [misaligned_keep_payoff, misaligned_break_payoff] at hineq
  linarith

end Unification.Signalling.Classical

#print axioms Unification.Signalling.Classical.SpenceGrafen.wageGap_pos
#print axioms Unification.Signalling.Classical.SpenceGrafen.separatingSend_separating
#print axioms Unification.Signalling.Classical.SpenceGrafen.separatingSend_reveals
#print axioms Unification.Signalling.Classical.SpenceGrafen.poolingSend_pooling
#print axioms Unification.Signalling.Classical.SpenceGrafen.separating_of_differential
#print axioms Unification.Signalling.Classical.SpenceGrafen.differential_single_crossing
#print axioms Unification.Signalling.Classical.SpenceGrafen.unpaid_separating_equilibrium
#print axioms Unification.Signalling.Classical.SpenceGrafen.equalCost_not_differential
#print axioms Unification.Signalling.Classical.SpenceGrafen.equalCost_no_strict_separating
#print axioms Unification.Signalling.Classical.SpenceGrafen.equalCost_pooling_equilibrium
#print axioms Unification.Signalling.Classical.witnessFree_differential
#print axioms Unification.Signalling.Classical.witnessPaid_differential
#print axioms Unification.Signalling.Classical.witnessFree_unpaid
#print axioms Unification.Signalling.Classical.witnessPaid_high_pays
#print axioms Unification.Signalling.Classical.equalCostWitness_pools
#print axioms Unification.Signalling.Classical.csPayoff_self
#print axioms Unification.Signalling.Classical.senderPayoff_aligned_self
#print axioms Unification.Signalling.Classical.csPayoff_aligned_le
#print axioms Unification.Signalling.Classical.senderPayoff_aligned_le
#print axioms Unification.Signalling.Classical.fullyRevealing_honest
#print axioms Unification.Signalling.Classical.aligned_cheap_talk_fully_informative
#print axioms Unification.Signalling.Classical.misaligned_break_payoff
#print axioms Unification.Signalling.Classical.misaligned_keep_payoff
#print axioms Unification.Signalling.Classical.misaligned_no_fully_revealing
