import Unification.RegistrationSpine.CommitRotation

/-!
# Unbounded histories on a prime section without an equality trigger

Only availability of a protected write is sampled. The phase update is
reversible. Richness concerns distinguishable histories across possible
preparations. It does not count actual writes or assert heat loss.
-/
namespace Unification.RegistrationSpine.CommitHistory
open TimeInfiniteD PrimeBathArrow TimeFromReversibleWhole CommitRotation CommitClock Set Filter
noncomputable section
open scoped Classical

def available (x : PrimeTorus) := decide ((0:ℝ) ∈ ready 3 x (1/16) (1/16))
def whole := primeBathWhole primeStep2

variable {M : Type*} [Fintype M]
def detector (u : M → Bool → M) : FiniteCut PrimeTorus Bool M := ⟨available,u⟩

theorem alignment : available 0 = false := decide_eq_false aligned_closed

theorem witness {k : ℕ} (pk : 0 < k) : ∃ m : ℕ, available ((m*k) • step) = true := by
  obtain ⟨m,h⟩ := ready_multiple pk
  exact ⟨m,decide_eq_true h⟩

theorem iterate (n : ℕ) (x : PrimeTorus) : whole.T^[n] x = x + n • step := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,succ_nsmul,← add_assoc]
    rfl

/-- Two distinct backward translates of the aligned state have
different forward availability records. -/
theorem separates {i j : ℕ} (lt : i < j) :
    ∃ l : ℕ, available (whole.T^[l] (-(i • step))) ≠ available (whole.T^[l] (-(j • step))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from lt)
  by_contra! eq
  have all (m : ℕ) : available ((m*(k+1)) • step) = false := by
    induction m with
    | zero => simpa using alignment
    | succ m ih =>
      have c := eq (i+(k+1)+m*(k+1))
      rw [iterate,iterate] at c
      rw [show -(i • step) + (i+(k+1)+m*(k+1)) • step = ((m+1)*(k+1)) • step by
            rw [show i+(k+1)+m*(k+1)=i+(m+1)*(k+1) by ring,add_smul]; abel,
          show -((i+1+k) • step) + (i+(k+1)+m*(k+1)) • step = (m*(k+1)) • step by
            rw [show i+(k+1)+m*(k+1)=i+1+k+m*(k+1) by omega,
              add_smul (i+1+k) (m*(k+1))]; abel] at c
      exact c.trans ih
  obtain ⟨m,h⟩ := witness (Nat.succ_pos k)
  rw [all] at h
  contradiction

theorem rich (u : M → Bool → M) : RichHistory whole (detector u) := by
  refine ⟨finiteStepHistories_of_fintype _ _,fun N => ?_⟩
  let state (i : Fin (N+1)) := -(i.val • step)
  have h : ∀ p : Fin (N+1) × Fin (N+1), ∃ t : ℕ, p.1.val < p.2.val →
      available (whole.T^[t] (state p.1)) ≠ available (whole.T^[t] (state p.2)) := by
    intro p
    by_cases a : p.1.val < p.2.val
    · obtain ⟨t,b⟩ := separates a
      exact ⟨t,fun _ => b⟩
    exact ⟨0,fun l => (a l).elim⟩
  choose f hf using h
  let T := Finset.univ.sup f + 1
  let H (i : Fin (N+1)) := history whole (detector u) T (state i)
  have sep (i j : Fin (N+1)) (l : i.val < j.val) : H i ≠ H j := by
    intro e
    have b : f (i,j) < T := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ _))
    exact hf (i,j) l (congrFun e ⟨_,b⟩)
  have inj : Function.Injective H := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l | a | l
    · exact (sep i j l e).elim
    · exact Fin.ext a
    exact (sep j i l e.symm).elim
  have sub : range H ⊆ realizedHistories whole (detector u) T := by
    rintro _ ⟨i,rfl⟩
    exact ⟨state i,rfl⟩
  refine ⟨T,?_⟩
  have bound := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin] at bound
  exact bound

theorem overflow [Nonempty M] (u : M → Bool → M) (m : M) :
    Tendsto (cutTime whole (detector u)) atTop atTop ∧
    ∃ N : ℕ, ∀ t ≥ N,
      ¬ Set.InjOn (foldHistory (detector u) m) (realizedHistories whole (detector u) t) ∧
      ¬ Function.Injective (recordAt whole (detector u) m t) :=
  ⟨cutTime_tendsto_atTop _ _ (rich u),(forced_erasure _ _ m (rich u)).1⟩

end
end Unification.RegistrationSpine.CommitHistory
#print axioms Unification.RegistrationSpine.CommitHistory.alignment
#print axioms Unification.RegistrationSpine.CommitHistory.witness
#print axioms Unification.RegistrationSpine.CommitHistory.iterate
#print axioms Unification.RegistrationSpine.CommitHistory.separates
#print axioms Unification.RegistrationSpine.CommitHistory.rich
#print axioms Unification.RegistrationSpine.CommitHistory.overflow
