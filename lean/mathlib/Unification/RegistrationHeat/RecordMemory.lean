import Unification.RegistrationHeat.RecordRecovery

/-!
# Reversible storage for one absorption

On a supported input, the visible output is the new record and the
emptied label slot. An auxiliary register starts blank. Its state count
limits how many different inputs can give the same visible output.
Off the support the permutation is unconstrained.

The permutation establishes logical reversibility. Clearing the
auxiliary register while keeping the result uses the separate
second-law process model.
-/

namespace Unification.RegistrationCore.RecordRecovery

open Unification.Landauer

noncomputable section

variable {R L M : Type} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
  {bath : ThermalBath} (H : HorizonRecord bath R L) (k : ℕ)

def Fibre (r : R) := {z : R × L // 0 < (H.joint k).prob z ∧ H.absorb k z = r}

instance (r : R) : Fintype (Fibre H k r) := by
  unfold Fibre
  infer_instance

def Implements (blank : M) (U : Equiv.Perm ((R × L) × M)) :=
  ∀ z, 0 < (H.joint k).prob z → (U (z,blank)).1 = (H.absorb k z,H.slot)

variable (blank : M) (U : Equiv.Perm ((R × L) × M))

theorem stored_injective (ok : Implements H k blank U) :
    Set.InjOn (fun z => ((U (z,blank)).2,H.absorb k z)) {z | 0 < (H.joint k).prob z} := by
  intro x hx y hy eq
  have vis : (U (x,blank)).1 = (U (y,blank)).1 := by
    rw [ok x hx,ok y hy,show H.absorb k x = H.absorb k y from congrArg Prod.snd eq]
  exact congrArg Prod.fst (U.injective (Prod.ext vis (congrArg Prod.fst eq)))

theorem fibre_bound [Fintype M] (ok : Implements H k blank U) (r : R) :
    Fintype.card (Fibre H k r) ≤ Fintype.card M := by
  apply Fintype.card_le_of_injective (fun z : Fibre H k r => (U (z.val,blank)).2)
  intro x y eq
  exact Subtype.ext (stored_injective H k blank U ok x.property.1 y.property.1
    (Prod.ext eq (x.property.2.trans y.property.2.symm)))

private theorem extend_pair {S D : Type} [Finite S] [Finite D] (a b : S → D)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ V : Equiv.Perm D, ∀ s, V (a s) = b s := by
  classical
  let e := (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective b hb)
  refine ⟨e.extendSubtype,fun s => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ (show a s ∈ Set.range a from ⟨s,rfl⟩)]
  simp [e]

theorem implementation_iff [Fintype M] :
    (∃ V, Implements H k blank V) ↔
      ∀ r, Fintype.card (Fibre H k r) ≤ Fintype.card M := by
  classical
  constructor
  · rintro ⟨V,h⟩
    exact fibre_bound H k blank V h
  · intro room
    let enc := fun r => Classical.choice (Function.Embedding.nonempty_of_card_le (room r))
    let S := {z : R × L // 0 < (H.joint k).prob z}
    let src := fun z : S => (z.val,blank)
    let dst := fun z : S => ((H.absorb k z.val,H.slot),
      enc (H.absorb k z.val) ⟨z.val,z.property,rfl⟩)
    have inj : Function.Injective dst := by
      intro x y heq
      have out : H.absorb k x.val = H.absorb k y.val := congrArg (fun w => w.1.1) heq
      have tag : enc (H.absorb k x.val) ⟨x.val,x.property,rfl⟩ =
          enc (H.absorb k y.val) ⟨y.val,y.property,rfl⟩ := congrArg Prod.snd heq
      have move (r : R) (h : H.absorb k x.val = r) :
          enc (H.absorb k x.val) ⟨x.val,x.property,rfl⟩ = enc r ⟨x.val,x.property,h⟩ := by
        subst r
        rfl
      have eq := (enc (H.absorb k y.val)).injective ((move _ out).symm.trans tag)
      exact Subtype.ext (congrArg (fun z : Fibre H k (H.absorb k y.val) => z.val) eq)
    obtain ⟨V,hV⟩ := extend_pair src dst (fun _ _ h => Subtype.ext (congrArg Prod.fst h)) inj
    exact ⟨V,fun z hz => congrArg Prod.fst (hV ⟨z,hz⟩)⟩

theorem clear_storage [Fintype M] [DecidableEq M] (ok : Implements H k blank U) (Q : ℝ) :
    ClearGiven bath (H.joint k) (fun z => (U (z,blank)).2) (H.absorb k) blank Q ↔
      (efficient H).heat k (k+1) ≤ Q := by
  rw [clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr
    (stored_injective H k blank U ok),efficient_heat,HorizonRecord.mergedInfo,
    Finset.sum_Ico_succ_top (le_refl k),Finset.Ico_self,Finset.sum_empty,zero_add,HorizonRecord.merged,H.record_succ]

theorem no_extra_memory :
    (∃ V, Implements H k () V) ↔ H.merged k = 0 := by
  rw [implementation_iff,H.merged_eq_zero_iff_injOn]
  simp only [Fintype.card_unit,Fintype.card_le_one_iff_subsingleton]
  constructor
  · intro h x hx y hy eq
    have same := (h (H.absorb k y)).allEq ⟨x,hx,eq⟩ ⟨y,hy,rfl⟩
    exact congrArg (fun z : Fibre H k (H.absorb k y) => z.val) same
  · intro inj r
    exact ⟨fun x y => Subtype.ext (inj x.property.1 y.property.1
      (x.property.2.trans y.property.2.symm))⟩

/-- Step-dependent permutations. Each uses the existing record and
label registers alone and returns the label carrier to its slot. -/
def InPlace (p q : ℕ) := ∀ j ∈ Finset.Ico p q, ∃ V, Implements H j () V

theorem inPlace_iff (p q : ℕ) (le : p ≤ q) :
    InPlace H p q ↔ Decodes H p q := by
  rw [decodes_iff_unique,unique_iff H p q le]
  simp only [InPlace,no_extra_memory,HorizonRecord.MergeFree]

#print axioms stored_injective
#print axioms fibre_bound
#print axioms extend_pair
#print axioms implementation_iff
#print axioms clear_storage
#print axioms no_extra_memory
#print axioms inPlace_iff

/-- The same auxiliary alphabet is available at each step. After
absorption only the new record is available for clearing that memory.
The second-law model specifies the resulting distribution. -/
def StorageBudget [Fintype M] [DecidableEq M] (p q : ℕ) (Q : ℝ) :=
  ∃ costs : ℕ → ℝ, (∀ j ∈ Finset.Ico p q, ∃ V, Implements H j blank V ∧
    ClearGiven bath (H.joint j) (fun z => (V (z,blank)).2) (H.absorb j) blank (costs j)) ∧
    ∑ j ∈ Finset.Ico p q, costs j ≤ Q

theorem storage_iff [Fintype M] [DecidableEq M] (p q : ℕ) (Q : ℝ) :
    StorageBudget H blank p q Q ↔
      (∀ j ∈ Finset.Ico p q, ∀ r, Fintype.card (Fibre H j r) ≤ Fintype.card M) ∧
      (efficient H).heat p q ≤ Q := by
  have step (j : ℕ) : (efficient H).heat j (j+1) = ((efficient H).proc j).heat := by
    simp [CorrRecordHistory.heat]
  constructor
  · rintro ⟨costs,ok,le⟩
    constructor
    · intro j hj
      obtain ⟨V,hV,_⟩ := ok j hj
      exact fibre_bound H j blank V hV
    · apply le_trans _ le
      unfold CorrRecordHistory.heat
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨V,hV,clear⟩ := ok j hj
      rw [← step]
      exact (clear_storage H j blank V hV _).mp clear
  · rintro ⟨room,le⟩
    refine ⟨fun j => ((efficient H).proc j).heat,?_,le⟩
    intro j hj
    obtain ⟨V,hV⟩ := (implementation_iff H j blank).mpr (room j hj)
    exact ⟨V,hV,(clear_storage H j blank V hV _).mpr (step j).le⟩

theorem storage_full (seed : R × L) (p q : ℕ) :
    {Q | StorageBudget H seed p q Q} = Budgets H p q := by
  ext Q
  rw [Set.mem_ofPred,storage_iff,budget_iff_implementation]
  constructor
  · rintro ⟨_,le⟩
    exact ⟨efficient H,efficient_same H,le⟩
  · rintro ⟨G,hG,le⟩
    refine ⟨fun j _ r => ?_,((least_heat H p q).2 ⟨G,hG,rfl⟩).trans le⟩
    exact Fintype.card_le_of_injective (fun z : Fibre H j r => z.val) Subtype.val_injective

#print axioms storage_iff
#print axioms storage_full

/-- The budget criterion in einstein_iff_minimum can be tested using
reversible absorption followed by conditional erasure. -/
theorem pencil_storage (P : HorizonPencil.PencilRecord) (seed : P.R × P.β) :
    PencilBudget P ↔ IsLeast {Q | StorageBudget P.hist seed P.p P.q Q}
      (P.bath.kT * (P.hist.deficit P.q - P.hist.deficit P.p)) := by
  rw [storage_full]
  rfl

#print axioms pencil_storage

end
end Unification.RegistrationCore.RecordRecovery
