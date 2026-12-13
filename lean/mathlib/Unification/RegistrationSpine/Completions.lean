import Unification.RegistrationSpine.Access

/-!
# Paying only between completed records

A fixed charge on every real subinterval would freeze the record from
the outset. Restrict comparisons to actual completion points instead.
-/
namespace Unification.RegistrationSpine.Access
open BeatClock Real Set
variable {I : Type*} {ω x : State} {ε : ℝ}

/-- A detector may accumulate partial credit between members of C. -/
structure Ledger (ω x : State) (ε : ℝ) (C : Set ℝ) (R : ℝ → Finset I) : Prop where
  nonneg : ∀ a ∈ C, 0 ≤ a
  keep : MonotoneOn R C
  pay : ∀ a ∈ C, ∀ b ∈ C, a ≤ b → R a < R b → ε ≤ area ω x b - area ω x a

variable {C : Set ℝ} {R : ℝ → Finset I}

/-- Diagnostic for the all-interval version of the charge assumption. -/
theorem continuous_freeze (h : Band ω x) (pos : 0 < ε)
    (book : Ledger ω x ε (Ici 0) R) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    R a = R b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/ε)
  have localEq : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v-u < ε → R u = R v := by
    intro u v hu huv short
    by_contra ne
    have cost := book.pay u hu v (hu.trans huv) huv
      (lt_of_le_of_ne (book.keep hu (hu.trans huv) huv) ne)
    have ub := increment h hu huv (c := 1) (fun s _ => by
      simpa [BeatClock.read] using rate_le (flow ω s x) 0)
    linarith
  have steps : ∀ k : ℕ, ∀ t : ℝ, a ≤ t → t-a < k*ε → R a = R t := by
    intro k
    induction k with
    | zero => intro t ht hlt; push_cast at hlt; linarith
    | succ k ih =>
      intro t ht hlt
      push_cast at hlt
      by_cases small : t-a < ε
      · exact localEq a t ha ht small
      · by_cases step : t-a < k*ε
        · exact ih t ht step
        · let v := t - (ε + (t-a-k*ε))/2
          have av : a ≤ v := by unfold v; linarith
          have vt : v ≤ t := by unfold v; linarith
          exact (ih v av (by unfold v; linarith)).trans
            (localEq v t (ha.trans av) vt (by unfold v; linarith))
  exact steps n b hab ((div_lt_iff₀ pos).mp hn)

/-- Once one completion lies past the cutoff, it covers even the older
records. A partially funded write can still be that first completion. -/
theorem completed_cap (h : Band ω x) (pos : 0 < ε) (book : Ledger ω x ε C R)
    {a : ℝ} (ha : a ∈ C) (late : 3 - log ε ≤ a) :
    ∀ b ∈ C, R b ⊆ R a := by
  intro b hb
  rcases le_total b a with le|le
  · exact book.keep hb ha le
  · have eq : R a = R b := by
      by_contra ne
      exact (cutoff h (book.nonneg a ha) pos late b le).not_ge
        (book.pay a ha b hb le (lt_of_le_of_ne (book.keep ha hb le) ne))
    exact Finset.subset_of_eq eq.symm

theorem initial_credit (h : Band ω x) :
    area ω x (1/4) - area ω x 0 = 1/4 := by
  have eq : area ω x (1/4) = ∫ _t in (0:ℝ)..(1/4), (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)]
    intro t ht
    change rate (flow ω t x) = 1
    rw [rate_eq h ht.1 (N := 8) (by norm_num; linarith [ht.2])]
    exact Finset.prod_eq_one (fun i _ => inactive h i ht.1 (by
      linarith [ht.2, Nat.cast_nonneg (α := ℝ) i]))
  rw [eq]
  norm_num [area]

/-- A genuinely growing two-checkpoint ledger for every band. -/
theorem first_write (h : Band ω x) (i : I) :
    ∃ F : ℝ → Finset I, Ledger ω x (1/4) {0,1/4} F ∧ F 0 = ∅ ∧ F (1/4) = {i} := by
  let F : ℝ → Finset I := fun t => if t = 0 then ∅ else {i}
  refine ⟨F,⟨?_,?_,?_⟩,by simp [F],by norm_num [F]⟩
  · intro a ha
    rcases ha with rfl|ha
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp ha]; norm_num
  · intro a ha b hb le
    simp only [mem_insert_iff,mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [F] at *
  · intro a ha b hb le lt
    simp only [mem_insert_iff,mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first
      | exact (initial_credit h).ge
      | exact False.elim (lt_irrefl _ lt)
      | norm_num at le

end Unification.RegistrationSpine.Access
#print axioms Unification.RegistrationSpine.Access.continuous_freeze
#print axioms Unification.RegistrationSpine.Access.completed_cap
#print axioms Unification.RegistrationSpine.Access.initial_credit
#print axioms Unification.RegistrationSpine.Access.first_write
