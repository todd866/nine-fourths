import Unification.CellBio.Folding.JointRenewal

/-!
# Functional identity with continuing turnover

A role has an occupant at each hidden state. A change of occupant
ends a tenure even if the previous occupant returns later.
The deadline counts transitions. A bound of B allows at most B
consecutive transitions without a change in each designated role.
The deadline for the first change is therefore B+1. For ongoing
turnover take at least one role and a process that can always step.
The algebra also covers empty role sets and dead ends. Probability
statements assume stochastic kernels. The visible label need not show
who holds a role.
-/

namespace RenewingIdentity
open JointRenewal DisorderedExchange
variable {X A R P S : Type}

/-- A supported segment ending at x along which the same occupant
has held the role through n consecutive transitions. -/
inductive Tenure (K : A → X → X → ℝ) (owner : X → P) : X → ℕ → Prop
  | start (x : X) : Tenure K owner x 0
  | step {x y : X} {a : A} {n : ℕ} : Tenure K owner x n →
      0 < K a x y → owner x = owner y → Tenure K owner y (n+1)

/-- The longest unbroken tenure ending at each state is a bounded
rank. Conversely every such rank bounds all supported tenures. -/
theorem tenure_iff (K : A → X → X → ℝ) (owner : X → P) (B : ℕ) :
    (∀ x n, Tenure K owner x n → n ≤ B) ↔
    ∃ age : X → ℕ, (∀ x, age x ≤ B) ∧
      ∀ a x y, 0 < K a x y → owner x = owner y → age x < age y := by
  constructor
  · intro bound
    let D := fun x => {n | Tenure K owner x n}
    have ne (x : X) : (D x).Nonempty := ⟨0,Tenure.start x⟩
    have bd (x : X) : BddAbove (D x) := ⟨B,fun _ h => bound x _ h⟩
    refine ⟨fun x => sSup (D x),fun x => csSup_le (ne x) (fun _ h => bound x _ h),?_⟩
    intro a x y edge same
    exact Nat.succ_le_iff.mp (le_csSup (bd y)
      (Tenure.step (Nat.sSup_mem (ne x) (bd x)) edge same))
  · rintro ⟨age,cap,inc⟩ x n h
    suffices n ≤ age x from this.trans (cap x)
    induction h with
    | start => exact Nat.zero_le _
    | step _ edge same ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (inc _ _ _ edge same))

/-- The three demands apply to the same kernel. Each role may have
a different deadline and a different rank. -/
theorem renewing_identity_iff [Fintype X] [Fintype S]
    (read : X → S) (K loss : A → X → X → ℝ) (M : A → S → S → ℝ)
    (C : ℝ) (owner : R → X → P) (B : R → ℕ) :
    (((∀ (choose : List S → A) (score : List S → ℝ) n history x,
       recordScore read K choose score n history x =
       recordScore id M choose score n history (read x)) ∧
      (∀ x d, ReachDebt K loss x d → d ≤ C)) ∧
     ∀ r x n, Tenure K (owner r) x n → n ≤ B r) ↔
    (((∀ a x (f : S → ℝ), ∑ y, K a x y * f (read y) =
       ∑ s, M a (read x) s * f s) ∧
      ∃ p : X → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ C) ∧
        ∀ a x y, 0 < K a x y → p x + loss a x y ≤ p y) ∧
     ∀ r, ∃ age : X → ℕ, (∀ x, age x ≤ B r) ∧
       ∀ a x y, 0 < K a x y → owner r x = owner r y → age x < age y) := by
  exact and_congr (functional_identity_iff read K loss M C)
    (forall_congr' fun r => tenure_iff K (owner r) (B r))

/-- At each state and action choose between two kernels. If both give
the same visible transitions and share the same reserve potential,
every such mixture preserves the visible response and service. -/
theorem mixed_service [Fintype X] [Fintype S] (read : X → S)
    (K H loss : A → X → X → ℝ) (M : A → S → S → ℝ) (q : A → X → ℝ)
    (C : ℝ) (p : X → ℝ) (cap : ∀ x, 0 ≤ p x ∧ p x ≤ C)
    (prob : ∀ a x, 0 ≤ q a x ∧ q a x ≤ 1)
    (fast : ∀ a x (f : S → ℝ), ∑ y, K a x y * f (read y) =
       ∑ s, M a (read x) s * f s)
    (slow : ∀ a x (f : S → ℝ), ∑ y, H a x y * f (read y) =
       ∑ s, M a (read x) s * f s)
    (safe : ∀ a x y, 0 < K a x y ∨ 0 < H a x y → p x + loss a x y ≤ p y) :
    let L := fun a x y => q a x * K a x y + (1-q a x) * H a x y
    (∀ (choose : List S → A) (score : List S → ℝ) n history x,
       recordScore read L choose score n history x =
       recordScore id M choose score n history (read x)) ∧
    (∀ x d, ReachDebt L loss x d → d ≤ C) := by
  dsimp only
  apply (functional_identity_iff read _ loss M C).mpr
  constructor
  · intro a x f
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [fast,slow]
    ring
  · refine ⟨p,cap,?_⟩
    intro a x y pos
    apply safe
    by_contra! h
    exact (not_lt.mpr (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (prob a x).1 h.1)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (prob a x).2) h.2))) pos

/-- One supported self-loop permits unbroken tenures of any finite
length at that state, even when the loop probability is tiny. -/
theorem unbounded_tenure (K : A → X → X → ℝ) (owner : X → P)
    (a : A) (x : X) (hold : 0 < K a x x) (n : ℕ) : Tenure K owner x n := by
  induction n with
  | zero => exact Tenure.start x
  | succ n ih => exact Tenure.step ih hold rfl

end RenewingIdentity

#print axioms RenewingIdentity.tenure_iff
#print axioms RenewingIdentity.renewing_identity_iff
#print axioms RenewingIdentity.mixed_service
#print axioms RenewingIdentity.unbounded_tenure
