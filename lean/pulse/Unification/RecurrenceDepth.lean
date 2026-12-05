import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Recurrence depth

Reading. Each cycle acts as a clock. In this finite permutation model the whole
returns in principle, but with sufficiently many independent clocks the number
of ticks before a return can exceed any fixed horizon expressed in ticks. A
record describes the whole, and its dimension belongs to that description.
-/

namespace Unification.RecurrenceDepth

open Function

/-- The joint period of two permutation points is the least common multiple
of their individual periods. -/
theorem period_prod {A B : Type*} (σ : Equiv.Perm A) (τ : Equiv.Perm B) (a : A) (b : B) :
    minimalPeriod (Prod.map σ τ) (a, b) = Nat.lcm (minimalPeriod σ a) (minimalPeriod τ b) :=
  minimalPeriod_prodMap σ τ (a, b)

/-- Coprime component periods multiply. -/
theorem period_coprime_prod {A B : Type*} (σ : Equiv.Perm A) (τ : Equiv.Perm B) (a : A) (b : B)
    (h : Nat.Coprime (minimalPeriod σ a) (minimalPeriod τ b)) :
    minimalPeriod (Prod.map σ τ) (a, b) = minimalPeriod σ a * minimalPeriod τ b :=
  (period_prod σ τ a b).trans h.lcm_eq_mul

/-- For `k` cycles with pairwise coprime periods at least two, the joint
period is at least `2 ^ k`. The bound holds for any ordering of the cycles. -/
theorem deep_return {k : ℕ} {A : Fin k → Type*} (σ : ∀ i, Equiv.Perm (A i))
    (a : ∀ i, A i)
    (hcop : Pairwise fun i j =>
      Nat.Coprime (minimalPeriod (σ i) (a i)) (minimalPeriod (σ j) (a j)))
    (htwo : ∀ i, 2 ≤ minimalPeriod (σ i) (a i)) :
    2 ^ k ≤ minimalPeriod (Pi.map (fun i => ⇑(σ i))) a := by
  rw [minimalPeriod_piMap_fintype, Finset.lcm_eq_prod (fun i _ j _ hij => hcop hij)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Finset.prod_le_prod (s := Finset.univ) (f := fun _ => (2 : ℕ))
      (g := fun i => minimalPeriod (σ i) (a i)) fun i _ => htwo i)

/-- Every point of a finite permutation has a positive period. -/
theorem finite_returns {A : Type*} [Finite A] (σ : Equiv.Perm A) (a : A) :
    0 < minimalPeriod σ a :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts a)

end Unification.RecurrenceDepth

#print axioms Unification.RecurrenceDepth.period_prod
#print axioms Unification.RecurrenceDepth.period_coprime_prod
#print axioms Unification.RecurrenceDepth.deep_return
#print axioms Unification.RecurrenceDepth.finite_returns
