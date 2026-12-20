import Unification.RegistrationHeat.RecordRecovery

/-!
# Reversible storage for single and repeated absorptions

On a supported input, the visible output is the new record and the
emptied label slot. An auxiliary register starts blank. Its state count
limits how many different inputs can give the same visible output.
The energy-conserving version preserves a specified total energy on every state.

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

theorem extend_energy {I X : Type} [Finite I]
    (H : X → ℝ) (src dst : I → X) (hi : Function.Injective src)
    (ho : Function.Injective dst) (same : ∀ i, H (dst i) = H (src i)) :
    ∃ U : Equiv.Perm X, (∀ x, H (U x) = H x) ∧ ∀ i, U (src i) = dst i := by
  classical
  have build (a : ℝ) : ∃ U : Equiv.Perm {x // H x = a},
      ∀ i (h : H (src i) = a), U ⟨src i,h⟩ = ⟨dst i,(same i).trans h⟩ := by
    let s : {i // H (src i) = a} → {x // H x = a} := fun i => ⟨src i.val,i.property⟩
    let d : {i // H (src i) = a} → {x // H x = a} :=
      fun i => ⟨dst i.val,(same i.val).trans i.property⟩
    obtain ⟨U,h⟩ := Equiv.Perm.exists_extending_pair s d
      (fun _ _ eq => Subtype.ext (hi (congrArg Subtype.val eq)))
      (fun _ _ eq => Subtype.ext (ho (congrArg Subtype.val eq)))
    exact ⟨U,fun i hi' => h ⟨i,hi'⟩⟩
  choose U ok using build
  let e := Equiv.sigmaFiberEquiv H
  exact ⟨e.symm.trans ((Equiv.sigmaCongrRight U).trans e),
    fun x => (U (H x) ⟨x,rfl⟩).property,fun i => congrArg Subtype.val (ok _ i rfl)⟩

theorem level_embedding {I J A : Type} [Finite I] [Finite J]
    (f : I → A) (g : J → A)
    (room : ∀ a, Nat.card {i // f i = a} ≤ Nat.card {j // g j = a}) :
    ∃ h : I → J, Function.Injective h ∧ ∀ i, g (h i) = f i := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let enc (a : A) : {i // f i = a} ↪ {j // g j = a} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by simpa only [Nat.card_eq_fintype_card] using room a))
  let h := fun i => (enc (f i) ⟨i,rfl⟩).val
  have law (i) : g (h i) = f i := (enc _ _).property
  refine ⟨h,?_,law⟩
  intro i j eq
  have same := (law i).symm.trans ((congrArg g eq).trans (law j))
  have changeLevel (a : A) (ha : f i = a) : h i = (enc a ⟨i,ha⟩).val := by
    subst a
    rfl
  rw [changeLevel _ same] at eq
  exact congrArg Subtype.val ((enc (f j)).injective
    (show enc (f j) ⟨i,same⟩ = enc (f j) ⟨j,rfl⟩ from Subtype.ext eq))

#print axioms extend_energy
#print axioms level_embedding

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
    obtain ⟨V,hV⟩ := Equiv.Perm.exists_extending_pair src dst (fun _ _ h => Subtype.ext (congrArg Prod.fst h)) inj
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

section Energy

variable (E : (R × L) × M → ℝ)

section Support

variable (slot : L) (active : R × L → Prop) (target : R × L → R)

/-- Compare supported inputs with available outputs separately at
each pair of visible result and total energy. Interaction energy is
allowed. The input memory and output label carrier are fixed. -/
def RoomFor :=
  ∀ a : R × ℝ,
    Nat.card {z : {x // active x} //
      (target z.val,E (z.val,blank)) = a} ≤
    Nat.card {y : R × M // (y.1,E ((y.1,slot),y.2)) = a}

omit [DecidableEq R] [DecidableEq L] in
theorem room_iff [Fintype M] :
    (∃ V : Equiv.Perm ((R × L) × M), (∀ z, active z → (V (z,blank)).1 = (target z,slot)) ∧ ∀ x, E (V x) = E x) ↔ RoomFor blank E slot active target := by
  let S := {x // active x}
  let f := fun z : S => (target z.val,E (z.val,blank))
  let g := fun y : R × M => (y.1,E ((y.1,slot),y.2))
  let output := fun y : R × M => ((y.1,slot),y.2)
  constructor
  · rintro ⟨V,ok,cons⟩ a
    let h := fun z : S => (target z.val,(V (z.val,blank)).2)
    have read (z : S) : output (h z) = V (z.val,blank) :=
      Prod.ext (ok _ z.property).symm rfl
    have inj : Function.Injective h := by
      intro i j eq
      exact Subtype.ext (congrArg Prod.fst (V.injective
        ((read i).symm.trans ((congrArg output eq).trans (read j)))))
    have law (z : S) : g (h z) = f z := by
      refine Prod.ext rfl ?_
      change E (output (h z)) = E (z.val,blank)
      rw [read,cons]
    exact Nat.card_le_card_of_injective
      (fun z : {z // f z = a} => (⟨h z.val,(law _).trans z.property⟩ : {y // g y = a}))
      (fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq)))
  · intro room
    obtain ⟨h,inj,law⟩ := level_embedding f g room
    have out : Function.Injective output :=
      fun x y eq => by simpa [output,Prod.ext_iff] using eq
    obtain ⟨V,cons,ok⟩ := extend_energy E (fun z : S => (z.val,blank)) (output ∘ h)
      (fun _ _ eq => Subtype.ext (congrArg Prod.fst eq)) (out.comp inj)
      (fun z => congrArg Prod.snd (law z))
    refine ⟨V,?_,cons⟩
    intro z hz
    have eq := congrArg Prod.fst (ok ⟨z,hz⟩)
    exact eq.trans (Prod.ext (congrArg (fun w : R × ℝ => w.1) (law ⟨z,hz⟩)) rfl)

#print axioms room_iff

end Support

def EnergyRoom := RoomFor blank E H.slot (fun z => 0 < (H.joint k).prob z) (H.absorb k)

theorem conserving_iff [Fintype M] :
    (∃ V, Implements H k blank V ∧ ∀ x, E (V x) = E x) ↔ EnergyRoom H k blank E :=
  room_iff blank E H.slot _ (H.absorb k)

/-- Energy conservation constrains the permutation. Subsequent
conditional erasure is priced separately in the entropy model. -/
theorem conserving_clear [Fintype M] [DecidableEq M] (Q : ℝ) :
    (∃ V, Implements H k blank V ∧ (∀ x, E (V x) = E x) ∧
      ClearGiven bath (H.joint k) (fun z => (V (z,blank)).2) (H.absorb k) blank Q) ↔
      EnergyRoom H k blank E ∧ (efficient H).heat k (k+1) ≤ Q := by
  rw [← conserving_iff]
  constructor
  · rintro ⟨V,h,c,clear⟩
    exact ⟨⟨V,h,c⟩,(clear_storage H k blank V h Q).mp clear⟩
  · rintro ⟨⟨V,h,c⟩,le⟩
    exact ⟨V,h,c,(clear_storage H k blank V h Q).mpr le⟩

#print axioms conserving_clear
#print axioms conserving_iff

/-- Repeated appearances of an input count once. Its prescribed
visible result must agree across all appearances. -/
def SharedRoom (p q : ℕ) :=
  ∃ target : R × L → R,
    (∀ j ∈ Finset.Ico p q, ∀ z, 0 < (H.joint j).prob z → target z = H.absorb j z) ∧
    RoomFor blank E H.slot (fun z => ∃ j ∈ Finset.Ico p q, 0 < (H.joint j).prob z) target

theorem fixed_iff [Fintype M] (p q : ℕ) :
    (∃ V, (∀ j ∈ Finset.Ico p q, Implements H j blank V) ∧ ∀ x, E (V x) = E x) ↔
      SharedRoom H blank E p q := by
  constructor
  · rintro ⟨V,ok,cons⟩
    refine ⟨fun z => (V (z,blank)).1.1,fun j hj z hz => congrArg Prod.fst (ok j hj z hz),
      (room_iff _ _ _ _ _).mp ⟨V,?_,cons⟩⟩
    rintro z ⟨j,hj,hz⟩
    have h := congrArg Prod.snd (ok j hj z hz)
    exact Prod.ext rfl h
  · rintro ⟨target,agree,room⟩
    obtain ⟨V,ok,cons⟩ := (room_iff _ _ _ _ _).mpr room
    refine ⟨V,?_,cons⟩
    intro j hj z hz
    rw [ok z ⟨j,hj,hz⟩,agree j hj z hz]

/-- Only the absorption gate is fixed. The clearing process may use
the current distribution, and restores the blank before the next use. -/
def FixedBudget [Fintype M] [DecidableEq M] (p q : ℕ) (Q : ℝ) :=
  ∃ (V : Equiv.Perm ((R × L) × M)) (costs : ℕ → ℝ), (∀ x, E (V x) = E x) ∧
    (∀ j ∈ Finset.Ico p q, Implements H j blank V ∧
      ClearGiven bath (H.joint j) (fun z => (V (z,blank)).2) (H.absorb j) blank (costs j)) ∧
    ∑ j ∈ Finset.Ico p q, costs j ≤ Q

theorem fixed_budget_iff [Fintype M] [DecidableEq M] (p q : ℕ) (Q : ℝ) :
    FixedBudget H blank E p q Q ↔ SharedRoom H blank E p q ∧ (efficient H).heat p q ≤ Q := by
  rw [← fixed_iff]
  constructor
  · rintro ⟨V,c,cons,ok,le⟩
    exact ⟨⟨V,fun j hj => (ok j hj).1,cons⟩,
      ((storage_iff H blank p q Q).mp ⟨c,fun j hj => ⟨V,ok j hj⟩,le⟩).2⟩
  · rintro ⟨⟨V,ok,cons⟩,le⟩
    refine ⟨V,fun j => ((efficient H).proc j).heat,cons,?_,le⟩
    intro j hj
    exact ⟨ok j hj,(clear_storage H j blank V (ok j hj) _).mpr (by simp [CorrRecordHistory.heat])⟩

#print axioms fixed_iff
#print axioms fixed_budget_iff

/-- A fixed gate attains the geometric minimum precisely when it fits
the full interval and the pencil satisfies the original budget law. -/
theorem fixed_pencil [Fintype M] [DecidableEq M] (P : HorizonPencil.PencilRecord)
    (energy : (P.R × P.β) × M → ℝ) :
    IsLeast {Q | FixedBudget P.hist blank energy P.p P.q Q}
      (P.bath.kT * (P.hist.deficit P.q - P.hist.deficit P.p)) ↔
      SharedRoom P.hist blank energy P.p P.q ∧ PencilBudget P := by
  have eq (room : SharedRoom P.hist blank energy P.p P.q) :
      {Q | FixedBudget P.hist blank energy P.p P.q Q} = Budgets P.hist P.p P.q := by
    ext Q
    rw [Set.mem_ofPred,fixed_budget_iff,and_iff_right room,budget_iff_implementation]
    exact ⟨fun h => ⟨efficient P.hist,efficient_same _,h⟩,
      fun ⟨G,hG,h⟩ => ((least_heat P.hist P.p P.q).2 ⟨G,hG,rfl⟩).trans h⟩
  constructor
  · intro h
    have room := ((fixed_budget_iff _ _ _ _ _ _).mp h.1).1
    rw [eq room] at h
    exact ⟨room,h⟩
  · rintro ⟨room,h⟩
    rw [eq room]
    exact h

#print axioms fixed_pencil

end Energy

end
end Unification.RegistrationCore.RecordRecovery
