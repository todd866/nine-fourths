import Unification.RegistrationSpine.HistoryGrowth

/-!
# Reusable readable memory

The decoder can change with the sample index. It sees only the new
register. A lossless interval of readable updates encodes its entire
observation word, including when the incoming memory has a past.
-/
namespace Unification.RegistrationSpine.ReadableMemory
open TimeFromReversibleWhole Set HistoryGrowth
noncomputable section
variable {X O M : Type*} [Fintype M] (W : ReversibleWhole X)
  (C : FiniteCut X O M) (m : M)

def Readable (k : ℕ) : Prop :=
  ∀ x y, recordAt W C m (k+1) x = recordAt W C m (k+1) y →
    C.obs (W.T^[k] x) = C.obs (W.T^[k] y)

def Merge (k : ℕ) : Prop :=
  ∃ o ∈ realizedObs W.toForwardWhole C k,
    ¬ InjOn (fun a => C.u a o) (compatibleMem W.toForwardWhole C m k o : Set M)

theorem undo {k : ℕ} (readable : Readable W C m k) (lossless : ¬ Merge W C m k)
    (x y : X) (e : recordAt W C m (k+1) x = recordAt W C m (k+1) y) :
    recordAt W C m k x = recordAt W C m k y := by
  have obs := readable x y e
  let o := C.obs (W.T^[k] x)
  have inj : InjOn (fun a => C.u a o) (compatibleMem W.toForwardWhole C m k o : Set M) :=
    Classical.byContradiction fun h => lossless ⟨o,⟨x,rfl⟩,h⟩
  apply inj ((mem_compatibleMem ..).mpr ⟨x,rfl,rfl⟩) ((mem_compatibleMem ..).mpr ⟨y,rfl,obs.symm⟩)
  change C.u (recordAt W C m k x) (C.obs (W.T^[k] x)) =
    C.u (recordAt W C m k y) (C.obs (W.T^[k] y)) at e
  rw [← obs] at e
  exact e

theorem recover (s n : ℕ)
    (good : ∀ k, s ≤ k → k < s+n → Readable W C m k ∧ ¬ Merge W C m k)
    (x y : X) (e : recordAt W C m (s+n) x = recordAt W C m (s+n) y) :
    history W C n (W.T^[s] x) = history W C n (W.T^[s] y) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨r,l⟩ := good (s+n) (by omega) (by omega)
    have prev := ih (fun k a b => good k a (by omega)) (undo W C m r l x y e)
    funext i
    by_cases h : i.val < n
    · exact congrFun prev ⟨i.val,h⟩
    simp only [history,← Function.iterate_add_apply,show i.val = n by omega, Nat.add_comm n s]
    exact r x y e

theorem capacity (s n : ℕ)
    (good : ∀ k, s ≤ k → k < s+n → Readable W C m k ∧ ¬ Merge W C m k) :
    histCount W C n ≤ Fintype.card M := by
  let f := recordAt W C m (s+n)
  let g := history W C n ∘ W.T^[s]
  have hg : range g = realizedHistories W C n := by
    ext h
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨W.T^[s] x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := W.T.surjective.iterate s x
      exact ⟨z,rfl⟩
  have bound := factor_bound f g (Set.toFinite _) (recover W C m s n good)
  rw [hg] at bound
  have cap := bound.trans (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at cap
  exact cap

theorem block (rich : RichHistory W C) (s : ℕ)
    (readable : ∀ k, s ≤ k → k < s+Fintype.card M → Readable W C m k) :
    ∃ k, s ≤ k ∧ k < s+Fintype.card M ∧ Merge W C m k := by
  by_contra! h
  exact (lower W C rich (Fintype.card M)).not_ge (capacity W C m s _
    fun k a b => ⟨readable k a b,h k a b⟩)

theorem persistent (rich : RichHistory W C) (readable : ∀ k, Readable W C m k) :
    PersistentMemoryMerges W.toForwardWhole C m := by
  intro s
  obtain ⟨k,a,_,b⟩ := block W C m rich s (fun k _ _ => readable k)
  exact ⟨k,a,b⟩

end
end Unification.RegistrationSpine.ReadableMemory
#print axioms Unification.RegistrationSpine.ReadableMemory.undo
#print axioms Unification.RegistrationSpine.ReadableMemory.recover
#print axioms Unification.RegistrationSpine.ReadableMemory.capacity
#print axioms Unification.RegistrationSpine.ReadableMemory.block
#print axioms Unification.RegistrationSpine.ReadableMemory.persistent
