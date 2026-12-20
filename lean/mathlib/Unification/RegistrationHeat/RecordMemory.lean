import Unification.RegistrationHeat.RecordRecovery
import Unification.RegistrationHeat.HorizonCollapse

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

/-- Every prepared state must work for every supported input.
Outside that set the permutation is constrained only by energy. -/
def Prepared (S : Finset M) (E : (R × L) × M → ℝ) :=
  ∃ V, (∀ m ∈ S, Implements H k m V) ∧ ∀ x, E (V x) = E x

theorem prepared_iff [Fintype M] (S : Finset M) (E : (R × L) × M → ℝ) :
    Prepared H k S E ↔ ∀ r a,
      Nat.card {i : Fibre H k r × ↥S // E (i.1.val,i.2.val) = a} ≤
      Nat.card {m : M // E ((r,H.slot),m) = a} := by
  classical
  let f := fun r (i : Fibre H k r × ↥S) => E (i.1.val,i.2.val)
  let g := fun r (m : M) => E ((r,H.slot),m)
  constructor
  · rintro ⟨V,ok,cons⟩ r a
    let src := fun i : Fibre H k r × ↥S => (i.1.val,i.2.val)
    have read (i : Fibre H k r × ↥S) : (V (src i)).1 = (r,H.slot) := by
      exact (ok _ i.2.property _ i.1.property.1).trans (Prod.ext i.1.property.2 rfl)
    have law (i) : g r (V (src i)).2 = f r i := by
      unfold g
      rw [← read i,Prod.mk.eta]
      exact cons _
    apply Nat.card_le_card_of_injective (fun i : {i // f r i = a} =>
      (⟨(V (src i.val)).2,(law _).trans i.property⟩ : {m // g r m = a}))
    intro i j h
    have same := V.injective (Prod.ext ((read i.val).trans (read j.val).symm)
      (congrArg Subtype.val h))
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst same))
      (Subtype.ext (congrArg Prod.snd same)))
  · intro room
    choose enc inj law using fun r => level_embedding (f r) (g r) (room r)
    let I := (r : R) × (Fibre H k r × ↥S)
    let src := fun i : I => (i.2.1.val,i.2.2.val)
    let dst := fun i : I => ((i.1,H.slot),enc i.1 i.2)
    have hi : Function.Injective src := by
      rintro ⟨r,x,m⟩ ⟨s,y,n⟩ eq
      have hx : x.val = y.val := congrArg Prod.fst eq
      have hr := x.property.2.symm.trans ((congrArg (H.absorb k) hx).trans y.property.2)
      subst s
      have hm : m = n := Subtype.ext (congrArg Prod.snd eq)
      rw [show x = y from Subtype.ext hx,hm]
    have ho : Function.Injective dst := by
      rintro ⟨r,x⟩ ⟨s,y⟩ eq
      have hr : r = s := congrArg (fun w => w.1.1) eq
      subst s
      rw [show x = y from inj r (congrArg Prod.snd eq)]
    obtain ⟨V,cons,ok⟩ := extend_energy E src dst hi ho (fun i => law _ _)
    refine ⟨V,?_,cons⟩
    intro m hm z hz
    exact congrArg Prod.fst (ok ⟨H.absorb k z,⟨z,hz,rfl⟩,⟨m,hm⟩⟩)

theorem prepared_flat [Fintype M] (S : Finset M) :
    Prepared H k S (fun _ => 0) ↔
      ∀ r, Fintype.card (Fibre H k r) * S.card ≤ Fintype.card M := by
  rw [prepared_iff]
  constructor
  · intro h r
    simpa [Nat.card_eq_fintype_card] using h r 0
  · intro h r a
    by_cases ha : (0 : ℝ) = a
    · subst a
      simpa [Nat.card_eq_fintype_card] using h r
    · simp [ha]

def largestFibre := Finset.univ.sup fun r => Fintype.card (Fibre H k r)

/-- For a uniform reservoir with constant energy, divide this maximum
by its size to get the probability of drawing a state guaranteed to
work for every supported input. No input weighting is used. -/
theorem prepared_max (B : Type) [Fintype B] :
    IsGreatest {n | ∃ S : Finset B, Prepared H k S (fun _ => 0) ∧ S.card = n}
      (Fintype.card B / largestFibre H k) := by
  classical
  have pos : ∃ z, 0 < (H.joint k).prob z := by
    by_contra! h
    have le := Finset.sum_nonpos (s := Finset.univ) (fun z _ => h z)
    rw [(H.joint k).sum_eq_one] at le
    exact one_pos.not_ge le
  obtain ⟨z,hz⟩ := pos
  have upper (r : R) : Fintype.card (Fibre H k r) ≤ largestFibre H k :=
    Finset.le_sup (f := fun t => Fintype.card (Fibre H k t)) (Finset.mem_univ r)
  have hp : 0 < largestFibre H k :=
    lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨⟨z,hz,rfl⟩⟩) (upper (H.absorb k z))
  constructor
  · obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset B)) (show Fintype.card B / largestFibre H k ≤ _ by
        rw [Finset.card_univ]
        exact Nat.div_le_self _ _)
    refine ⟨S,(prepared_flat H k S).mpr fun r => ?_,hs⟩
    rw [hs,mul_comm]
    exact (Nat.mul_le_mul_left _ (upper r)).trans (Nat.div_mul_le_self _ _)
  · rintro n ⟨S,hS,rfl⟩
    obtain ⟨r,_,hr⟩ := Finset.exists_mem_eq_sup Finset.univ
      (show (Finset.univ : Finset R).Nonempty from ⟨z.1,Finset.mem_univ _⟩)
      (fun t => Fintype.card (Fibre H k t))
    rw [Nat.le_div_iff_mul_le hp,mul_comm,largestFibre,hr]
    exact (prepared_flat H k S).mp hS r

#print axioms prepared_max
#print axioms prepared_iff
#print axioms prepared_flat

theorem implementation_iff [Fintype M] :
    (∃ V, Implements H k blank V) ↔
      ∀ r, Fintype.card (Fibre H k r) ≤ Fintype.card M := by
  classical
  simpa [Prepared] using prepared_flat H k ({blank} : Finset M)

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

section Reservoir

variable {B : Type} [Fintype B] [Nonempty B] (e : R × L → ℝ) (u : B → ℝ)

/-- The bath can change freely subject to total energy conservation.
The same permutation must work from every bath state. There is no
other storage available at the boundaries. -/
def ExactCycle (p q : ℕ) :=
  ∃ V : Equiv.Perm ((R × L) × B),
    (∀ x, e (V x).1 + u (V x).2 = e x.1 + u x.2) ∧
    ∀ j ∈ Finset.Ico p q, ∀ z, 0 < (H.joint j).prob z →
      ∀ b, (V (z,b)).1 = (H.absorb j z,H.slot)

/-- A finite reservoir with unrestricted starting state adds no
capacity for exact registration. The system energy is additive at
the boundaries. No assumption on the final bath distribution. -/
theorem exact_cycle_iff (p q : ℕ) :
    ExactCycle H e u p q ↔ SharedRoom H () (fun x => e x.1) p q := by
  rw [← fixed_iff]
  constructor
  · rintro ⟨V,cons,ok⟩
    obtain ⟨b,hb,minimal⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
    let S := {z : R × L // ∃ j ∈ Finset.Ico p q, 0 < (H.joint j).prob z}
    let out := fun z : S => (V (z.val,b)).1
    let move := fun (z : S) (a : B) => (V (z.val,a)).2
    have read (z : S) (a : B) : (V (z.val,a)).1 = out z := by
      obtain ⟨j,hj,hz⟩ := z.property
      exact (ok j hj _ hz a).trans (ok j hj _ hz b).symm
    have onto (z : S) : Function.Surjective (move z) := by
      apply Finite.surjective_of_injective
      intro a c h
      exact congrArg Prod.snd (V.injective (Prod.ext ((read z a).trans (read z c).symm) h))
    have inj : Function.Injective out := by
      intro x y h
      obtain ⟨a,ha⟩ := onto x (move y b)
      exact Subtype.ext (congrArg Prod.fst (V.injective
        (Prod.ext ((read x a).trans h) ha)))
    have keep (z : S) : e (out z) = e z.val := by
      have law (a : B) : e (out z) + u (move z a) = e z.val + u a := by
        rw [← read z a]
        exact cons (z.val,a)
      obtain ⟨a,ha⟩ := onto z b
      have h := law a
      rw [ha] at h
      linarith [law b,minimal a (Finset.mem_univ _),minimal (move z b) (Finset.mem_univ _)]
    obtain ⟨W,hW,run⟩ := extend_energy e (fun z : S => z.val) out Subtype.val_injective inj keep
    refine ⟨W.prodCongr (Equiv.refl Unit),?_,fun x => hW x.1⟩
    intro j hj z hz
    exact (run ⟨z,j,hj,hz⟩).trans (ok j hj z hz b)
  · rintro ⟨W,ok,cons⟩
    let i := Equiv.prodPUnit (R × L)
    let T := i.symm.trans (W.trans i)
    refine ⟨T.prodCongr (Equiv.refl B),fun x => congrArg (· + u x.2) (cons (x.1,())),?_⟩
    exact fun j hj z hz _ => ok j hj z hz

#print axioms exact_cycle_iff

/-- Allow a different permutation for each step. The two remaining
requirements are recoverability of the history and energy matching
on the supported inputs. -/
theorem scheduled_iff (p q : ℕ) (le : p ≤ q) :
    (∀ j ∈ Finset.Ico p q, ExactCycle H e u j (j+1)) ↔
      Decodes H p q ∧ ∀ j ∈ Finset.Ico p q, ∀ z, 0 < (H.joint j).prob z →
        e (H.absorb j z,H.slot) = e z := by
  rw [← inPlace_iff H p q le]
  have one (j : ℕ) : Finset.Ico j (j+1) = {j} := by
    ext i
    rw [Finset.mem_Ico, Finset.mem_singleton]
    omega
  simp only [exact_cycle_iff,← fixed_iff,one,Finset.mem_singleton,
    forall_eq,InPlace]
  constructor
  · intro h
    constructor
    · intro j hj
      obtain ⟨V,ok,_⟩ := h j hj
      exact ⟨V,ok⟩
    · intro j hj z hz
      obtain ⟨V,ok,cons⟩ := h j hj
      rw [← ok z hz]
      exact cons (z,())
  · rintro ⟨works,law⟩ j hj
    obtain ⟨V,ok⟩ := works j hj
    let S := {z // 0 < (H.joint j).prob z}
    let src := fun z : S => (z.val,())
    have inj : Function.Injective src := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
    have keep (z : S) : e (V (src z)).1 = e (src z).1 := by
      unfold src
      rw [ok _ z.property]
      exact law j hj _ z.property
    obtain ⟨W,cons,run⟩ := extend_energy (fun x => e x.1) src (V ∘ src) inj
      (V.injective.comp inj) keep
    refine ⟨W,?_,cons⟩
    intro z hz
    exact (congrArg Prod.fst (run ⟨z,hz⟩)).trans (ok z hz)

theorem scheduled_pencil (P : HorizonPencil.PencilRecord) (h : PencilBudget P)
    (energy : P.R × P.β → ℝ) :
    (∀ j ∈ Finset.Ico P.p P.q, ExactCycle P.hist energy u j (j+1)) ↔
      P.hist.deficit P.q = P.hist.deficit P.p ∧
      ∀ j ∈ Finset.Ico P.p P.q, ∀ z, 0 < (P.hist.joint j).prob z →
        energy (P.hist.absorb j z,P.hist.slot) = energy z := by
  rw [scheduled_iff _ _ _ _ _ P.hpq,pencil_decodes P h]

#print axioms scheduled_iff
#print axioms scheduled_pencil

end Reservoir

section Reuse

variable (p : ℕ) (S : Finset M)

/-- A local history together with the original reservoir seed. -/
abbrev Seeded (n : ℕ) (r : R) :=
  {xs // Path H p n xs r} × ↥S

def advance {n : ℕ} (z : R × L) (hz : 0 < (H.joint (p+n)).prob z)
    (x : Seeded H p S n z.1) : Seeded H p S (n+1) (H.absorb (p+n) z) :=
  (⟨z :: x.1.val,.step z x.1.property hz⟩,x.2)

instance [Fintype M] (n : ℕ) (r : R) : Finite (Seeded H p S n r) := by
  induction n generalizing r with
  | zero =>
    apply Finite.of_injective (fun x : Seeded H p S 0 r => x.2)
    rintro ⟨⟨xs,hx⟩,a⟩ ⟨⟨ys,hy⟩,b⟩ eq
    cases hx
    cases hy
    exact Prod.ext rfl eq
  | succ n ih =>
    let I := (z : Fibre H (p+n) r) × Seeded H p S n z.val.1
    let tail : I → Seeded H p S (n+1) r := fun i => (⟨i.1.val :: i.2.1.val, by
      exact Eq.mp (congrArg (Path H p (n+1) (i.1.val :: i.2.1.val)) i.1.property.2)
        (Path.step _ i.2.1.property i.1.property.1)⟩,i.2.2)
    apply Finite.of_surjective tail
    rintro ⟨⟨xs,hx⟩,a⟩
    cases hx with
    | step z past pos => exact ⟨⟨⟨z,pos,rfl⟩,⟨_,past⟩,a⟩,rfl⟩

/-- Only the current record, new label and carried reservoir enter the
gate. The function c describes the resulting reservoir state on each
path and is not supplied as an input to the permutation. -/
def Reuse (d : ℕ) :=
  ∃ c : ∀ n r, Seeded H p S n r → M,
    (∀ r x, c 0 r x = x.2.val) ∧
    ∀ n < d, ∃ V : Equiv.Perm ((R × L) × M),
      ∀ z (hz : 0 < (H.joint (p+n)).prob z) (x : Seeded H p S n z.1),
        V (z,c n z.1 x) = ((H.absorb (p+n) z,H.slot),
          c (n+1) _ (advance H p S z hz x))

theorem reuse_iff [Fintype M] (d : ℕ) :
    Reuse H p S d ↔ ∀ n ≤ d, ∀ r, Nat.card (Seeded H p S n r) ≤ Nat.card M := by
  classical
  constructor
  · rintro ⟨c,start,run⟩ n hn r
    apply Nat.card_le_card_of_injective (c n r)
    induction n generalizing r with
    | zero =>
      rintro ⟨⟨xs,hx⟩,a⟩ ⟨⟨ys,hy⟩,b⟩ eq
      rw [start,start] at eq
      cases hx
      cases hy
      exact Prod.ext rfl (Subtype.ext eq)
    | succ n ih =>
      obtain ⟨V,ok⟩ := run n hn
      have back (t : R) (x : Seeded H p S (n+1) t) :
          ∃ (z : R × L) (y : Seeded H p S n z.1),
            x.1.val = z :: y.1.val ∧ x.2 = y.2 ∧
            V (z,c n z.1 y) = ((t,H.slot),c (n+1) t x) := by
        rcases x with ⟨⟨xs,hx⟩,a⟩
        cases hx with
        | step z px hz => exact ⟨z,(⟨_,px⟩,a),rfl,rfl,ok z hz _⟩
      intro x y eq
      obtain ⟨z,i,hx,ax,vx⟩ := back _ x
      obtain ⟨w,j,hy,ay,vy⟩ := back _ y
      rw [eq] at vx
      have same := V.injective (vx.trans vy.symm)
      have zw := congrArg Prod.fst same
      change z = w at zw
      subst w
      have ij : i = j := ih (Nat.le_of_succ_le hn) z.1 (congrArg Prod.snd same)
      subst j
      exact Prod.ext (Subtype.ext (hx.trans hy.symm)) (ax.trans ay.symm)
  · intro room
    have encode (n : ℕ) (r : R) (hn : n ≤ d) :
        Nonempty (Seeded H p S n r ↪ M) := by
      let := Fintype.ofFinite (Seeded H p S n r)
      exact Function.Embedding.nonempty_of_card_le (by simpa only [Nat.card_eq_fintype_card] using room n hn r)
    let c := fun n r (x : Seeded H p S n r) =>
      if h : n ≠ 0 ∧ n ≤ d then (Classical.choice (encode n r h.2)) x else x.2.val
    have inj (n : ℕ) (hn : n ≤ d) (r : R) : Function.Injective (c n r) := by
      by_cases h : n = 0
      · subst n
        rintro ⟨⟨xs,hx⟩,a⟩ ⟨⟨ys,hy⟩,b⟩ eq
        cases hx
        cases hy
        exact Prod.ext rfl (Subtype.ext (by simpa [c] using eq))
      · simpa only [c,dite_eq_left (And.intro h hn)] using
          (Classical.choice (encode n r hn)).injective
    refine ⟨c,by simp [c],?_⟩
    intro n hn
    let I := (z : {z // 0 < (H.joint (p+n)).prob z}) × Seeded H p S n z.val.1
    let src := fun i : I => (i.1.val,c n _ i.2)
    let dst := fun i : I => ((H.absorb (p+n) i.1.val,H.slot),
      c (n+1) _ (advance H p S _ i.1.property i.2))
    have hi : Function.Injective src := by
      rintro ⟨z,x⟩ ⟨w,y⟩ eq
      have zw : z = w := Subtype.ext (congrArg Prod.fst eq)
      subst w
      rw [show x = y from inj n hn.le _ (congrArg Prod.snd eq)]
    have ho : Function.Injective dst := by
      rintro ⟨z,x⟩ ⟨w,y⟩ eq
      have out : H.absorb (p+n) z.val = H.absorb (p+n) w.val :=
        congrArg (fun t => t.1.1) eq
      have recover (r : R) (e : H.absorb (p+n) z.val = r) :
          ∃ a : Seeded H p S (n+1) r, a.1.val = z.val :: x.1.val ∧
          c (n+1) r a = c (n+1) _ (advance H p S _ z.property x) := by
        subst r
        exact ⟨_,rfl,rfl⟩
      obtain ⟨a,ha,ca⟩ := recover _ out
      have ax := inj (n+1) hn _ (ca.trans (congrArg Prod.snd eq))
      have zw : z = w := Subtype.ext (List.cons.inj
        (ha.symm.trans (congrArg (fun t => t.1.val) ax))).1
      subst w
      have xy := inj (n+1) hn _ (congrArg Prod.snd eq)
      have tails := (List.cons.inj (congrArg (fun t => t.1.val) xy)).2
      have seed := congrArg Prod.snd xy
      rw [show x = y from Prod.ext (Subtype.ext tails) seed]
    obtain ⟨V,ok⟩ := Equiv.Perm.exists_extending_pair src dst hi ho
    exact ⟨V,fun z hz x => ok ⟨⟨z,hz⟩,x⟩⟩

#print axioms reuse_iff

/-- With every seed allowed, carrying the reservoir through all steps
has exactly the same feasibility criterion as decoding the past. -/
theorem reuse_full (B : Type) [Fintype B] [Nonempty B] (d : ℕ) :
    Reuse H p (Finset.univ : Finset B) d ↔ Decodes H p (p+d) := by
  classical
  rw [reuse_iff,decodes_iff_unique,Nat.add_sub_cancel_left]
  constructor
  · intro room r xs ys hx hy
    let T := {zs // Path H p d zs r}
    let b := Classical.arbitrary B
    have : Finite T := Finite.of_injective
      (fun x : T => ((x,⟨b,Finset.mem_univ _⟩) : Seeded H p Finset.univ d r))
      (fun _ _ h => congrArg Prod.fst h)
    let := Fintype.ofFinite T
    have bound : Fintype.card T * Fintype.card B ≤ 1 * Fintype.card B := by
      simpa only [Seeded,Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe,
        Finset.card_univ,one_mul,T] using room d le_rfl r
    have sub := Fintype.card_le_one_iff_subsingleton.mp
      (Nat.le_of_mul_le_mul_right bound (Fintype.card_pos (α := B)))
    exact congrArg Subtype.val (sub.allEq ⟨xs,hx⟩ ⟨ys,hy⟩)
  · intro unique n hn r
    have earlier : UniquePast H p n := by
      induction d,hn using Nat.le_induction with
      | base => exact unique
      | succ m le ih => exact ih ((past_step H p m).mp unique).1
    apply Nat.card_le_card_of_injective (fun x : Seeded H p (Finset.univ : Finset B) n r => x.2.val)
    intro x y eq
    exact Prod.ext (Subtype.ext (earlier _ _ _ x.1.property y.1.property)) (Subtype.ext eq)

#print axioms reuse_full


/-- The stored list is newest first, so foldr feeds the oldest label
to the gate first. There is no step index in the gate input. -/
def carry (V : Equiv.Perm ((R × L) × M)) (xs : List (R × L)) (b : M) :=
  xs.foldr (fun z m => (V (z,m)).2) b

variable (E : (R × L) × M → ℝ) (d : ℕ)

def Stationary :=
  ∃ V : Equiv.Perm ((R × L) × M), (∀ x, E (V x) = E x) ∧
    ∀ n < d, ∀ z, 0 < (H.joint (p+n)).prob z →
      ∀ xs, Path H p n xs z.1 → ∀ b ∈ S,
        (V (z,carry V xs b)).1 = (H.absorb (p+n) z,H.slot)

/-- A proposed transition graph may visit the same edge many times.
It extends to a conserving permutation exactly when it preserves
energy and equality of states in both directions. -/
theorem transition_iff {X I : Type} [Finite X] (energy : X → ℝ) (src dst : I → X) :
    (∃ V : Equiv.Perm X, (∀ x, energy (V x) = energy x) ∧ ∀ i, V (src i) = dst i) ↔
      (∀ i, energy (dst i) = energy (src i)) ∧
      ∀ i j, src i = src j ↔ dst i = dst j := by
  constructor
  · rintro ⟨V,cons,ok⟩
    exact ⟨fun i => by rw [← ok,cons],fun i j => by rw [← ok,← ok,V.injective.eq_iff]⟩
  · rintro ⟨cons,same⟩
    let T := Set.range (fun i => (src i,dst i))
    have pair (x y : T) : x.val.1 = y.val.1 ↔ x.val.2 = y.val.2 := by
      rcases x with ⟨_,i,rfl⟩
      rcases y with ⟨_,j,rfl⟩
      exact same i j
    have law (x : T) : energy x.val.2 = energy x.val.1 := by
      rcases x with ⟨_,i,rfl⟩
      exact cons i
    obtain ⟨V,hV,ok⟩ := extend_energy energy (fun x : T => x.val.1) (fun x => x.val.2)
      (fun x y h => Subtype.ext (Prod.ext h ((pair x y).mp h)))
      (fun x y h => Subtype.ext (Prod.ext ((pair x y).mpr h) h)) law
    exact ⟨V,hV,fun i => ok ⟨_,i,rfl⟩⟩

abbrev Visit :=
  (n : Fin d) × (z : {z // 0 < (H.joint (p+n.val)).prob z}) × Seeded H p S n.val z.val.1

def Compatible :=
  ∃ c : ∀ n r, Seeded H p S n r → M,
    (∀ r x, c 0 r x = x.2.val) ∧
    let src := fun i : Visit H p S d => (i.2.1.val,c i.1.val _ i.2.2)
    let dst := fun i : Visit H p S d => ((H.absorb (p+i.1.val) i.2.1.val,H.slot),
      c (i.1.val+1) _ (advance H p S _ i.2.1.property i.2.2))
    (∀ i, E (dst i) = E (src i)) ∧ ∀ i j, src i = src j ↔ dst i = dst j

theorem stationary_iff [Fintype M] :
    Stationary H p S E d ↔ Compatible H p S E d := by
  constructor
  · rintro ⟨V,cons,ok⟩
    refine ⟨fun _ _ x => carry V x.1.val x.2.val,?_,?_⟩
    · rintro r ⟨⟨xs,hx⟩,b⟩
      cases hx
      rfl
    · apply (transition_iff _ _ _).mp
      refine ⟨V,cons,?_⟩
      rintro ⟨⟨n,hn⟩,⟨z,hz⟩,⟨xs,hx⟩,b⟩
      exact Prod.ext (ok n hn z hz xs hx _ b.property) rfl
  · rintro ⟨c,start,fit⟩
    obtain ⟨V,cons,ok⟩ := (transition_iff _ _ _).mpr fit
    have run (n : ℕ) (hn : n < d) (z) (hz : 0 < (H.joint (p+n)).prob z)
        (x : Seeded H p S n z.1) :
        V (z,c n z.1 x) = ((H.absorb (p+n) z,H.slot),c (n+1) _ (advance H p S z hz x)) :=
      ok ⟨⟨n,hn⟩,⟨z,hz⟩,x⟩
    have realises (n : ℕ) (hn : n ≤ d) (r) (x : Seeded H p S n r) :
        carry V x.1.val x.2.val = c n r x := by
      rcases x with ⟨⟨xs,hx⟩,b⟩
      induction hx with
      | start r => exact (start r _).symm
      | step z past pos ih =>
        have prev := ih (Nat.le_of_succ_le hn)
        exact (congrArg (fun m => (V (z,m)).2) prev).trans
          (congrArg Prod.snd (run _ hn z pos (⟨_,past⟩,b)))
    refine ⟨V,cons,?_⟩
    intro n hn z hz xs hx b hb
    let x : Seeded H p S n z.1 := (⟨xs,hx⟩,⟨b,hb⟩)
    exact (congrArg (fun m => (V (z,m)).1) (realises n hn.le _ x)).trans
      (congrArg Prod.fst (run n hn z hz x))

#print axioms transition_iff
#print axioms stationary_iff

theorem stationary_reuse (h : Stationary H p S E d) : Reuse H p S d := by
  obtain ⟨V,_,ok⟩ := h
  refine ⟨fun _ _ x => carry V x.1.val x.2.val,?_,?_⟩
  · rintro r ⟨⟨xs,hx⟩,b⟩
    cases hx
    rfl
  · intro n hn
    exact ⟨V,fun z hz x => Prod.ext (ok n hn z hz _ x.1.property _ x.2.property) rfl⟩

/-- At full support, the reservoir states after any one supported
prefix exhaust the reservoir again. Thus requiring all seeds just at
the start already forces the exact-cycle condition at each step. -/
theorem stationary_full [Fintype M] (e : R × L → ℝ) (u : M → ℝ) :
    Stationary H p Finset.univ (fun x => e x.1 + u x.2) d ↔
      ExactCycle H e u p (p+d) := by
  constructor
  · rintro ⟨V,cons,ok⟩
    have inj (n : ℕ) (hn : n ≤ d) (r xs) (hx : Path H p n xs r) :
        Function.Injective (carry V xs) := by
      induction hx with
      | start => exact Function.injective_id
      | step z past pos ih =>
        intro a b eq
        have vis := fun m => ok _ hn z pos _ past m (Finset.mem_univ _)
        exact ih (Nat.le_of_succ_le hn) (congrArg Prod.snd
          (V.injective (Prod.ext ((vis a).trans (vis b).symm) eq)))
    refine ⟨V,cons,?_⟩
    intro j hj z hz b
    rw [Finset.mem_Ico] at hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hn := Nat.lt_of_add_lt_add_left hj.2
    obtain ⟨xs,hx⟩ := path_exists H p n z.1 (hz.trans_le (le_pushDist_prob Prod.fst _ z))
    obtain ⟨a,rfl⟩ := Finite.surjective_of_injective (inj n hn.le _ _ hx) b
    exact ok n hn z hz xs hx a (Finset.mem_univ _)
  · rintro ⟨V,cons,ok⟩
    exact ⟨V,cons,fun n hn z hz _ _ _ _ => ok (p+n)
      (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hn _⟩) z hz _⟩

#print axioms stationary_reuse
#print axioms stationary_full

/-- One reservoir and one gate for arbitrarily long runs. The label
stream is supplied, as in Stationary. -/
def Perpetual :=
  ∃ V : Equiv.Perm ((R × L) × M), (∀ x, E (V x) = E x) ∧
    ∀ n z, 0 < (H.joint (p+n)).prob z →
      ∀ xs, Path H p n xs z.1 → ∀ b ∈ S,
        (V (z,carry V xs b)).1 = (H.absorb (p+n) z,H.slot)

/-- Even if different gates are proposed for different finite depths,
one of the finitely many permutations must work at all depths. -/
theorem perpetual_iff [Fintype M] :
    Perpetual H p S E ↔ ∀ n, Stationary H p S E n := by
  classical
  constructor
  · rintro ⟨V,cons,ok⟩ n
    exact ⟨V,cons,fun j _ => ok j⟩
  · intro works
    by_contra fail
    let G := {V : Equiv.Perm ((R × L) × M) // ∀ x, E (V x) = E x}
    have bad (V : G) : ∃ n, ¬ ∀ z, 0 < (H.joint (p+n)).prob z →
        ∀ xs, Path H p n xs z.1 → ∀ b ∈ S,
          (V.val (z,carry V.val xs b)).1 = (H.absorb (p+n) z,H.slot) := by
      by_contra h
      exact fail ⟨V.val,V.property,fun n => Classical.byContradiction (fun no => h ⟨n,no⟩)⟩
    choose failure miss using bad
    obtain ⟨V,cons,ok⟩ := works (Finset.univ.sup failure + 1)
    let W : G := ⟨V,cons⟩
    exact miss W (ok _ (Nat.lt_succ_of_le (Finset.le_sup (f := failure) (Finset.mem_univ W))))

variable (e : R × L → ℝ) (u : M → ℝ)

/-- Signed energy transferred to the reservoir during registrations.
Supplying each next label is outside this accounting boundary. -/
def deposit : List (R × L) → ℝ
  | [] => 0
  | z :: xs => deposit xs + (e z - e (H.absorb (p+xs.length) z,H.slot))

theorem path_length {n xs r} (hx : Path H p n xs r) : xs.length = n := by
  induction hx with
  | start => rfl
  | step _ _ _ ih => simp [ih]

theorem deposit_law (V : Equiv.Perm ((R × L) × M))
    (cons : ∀ x, e (V x).1 + u (V x).2 = e x.1 + u x.2)
    (ok : ∀ n < d, ∀ z, 0 < (H.joint (p+n)).prob z →
      ∀ xs, Path H p n xs z.1 → ∀ b ∈ S,
        (V (z,carry V xs b)).1 = (H.absorb (p+n) z,H.slot))
    {n xs r} (hn : n ≤ d) (hx : Path H p n xs r) {b} (hb : b ∈ S) :
    u (carry V xs b) = u b + deposit H p e xs := by
  induction hx with
  | start => simp [carry,deposit]
  | @step n xs z past pos ih =>
    have law := cons (z,carry V xs b)
    rw [ok n hn z pos xs past b hb] at law
    rw [deposit,path_length H p past]
    change u (V (z,carry V xs b)).2 = _
    change _ + _ = e z + u (carry V xs b) at law
    linarith [ih (Nat.le_of_succ_le hn)]

#print axioms perpetual_iff
#print axioms path_length
#print axioms deposit_law

/-- Count strictly positive transfers, allowing any number of steps
that exchange no energy. -/
def rises : List (R × L) → ℕ
  | [] => 0
  | z :: xs => rises xs + if e (H.absorb (p+xs.length) z,H.slot) < e z then 1 else 0

/-- With no withdrawal along the run, every positive transfer uses a
new level, even when there is no prescribed minimum transfer size. -/
theorem level_limit [Fintype M]
    (works : Stationary H p S (fun x => e x.1 + u x.2) d)
    (ready : S.Nonempty)
    (up : ∀ j < d, ∀ z, 0 < (H.joint (p+j)).prob z →
      e (H.absorb (p+j) z,H.slot) ≤ e z)
    {n xs r} (hn : n ≤ d) (hx : Path H p n xs r) :
    rises H p e xs < (Finset.univ.image u).card := by
  obtain ⟨V,cons,ok⟩ := works
  obtain ⟨b,hb⟩ := ready
  let levels := Finset.univ.image u
  let below := fun a : M => levels.filter (fun t => t ≤ u a)
  have bound : rises H p e xs < (below (carry V xs b)).card := by
    induction hx with
    | start =>
      exact Finset.card_pos.mpr ⟨u b,Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,le_rfl⟩⟩
    | @step n xs z past pos ih =>
      let a := carry V xs b
      let c := carry V (z :: xs) b
      have diff : u c = u a + (e z - e (H.absorb (p+n) z,H.slot)) := by
        have h := cons (z,a)
        change e (V (z,carry V xs b)).1 + u c = e z + u a at h
        rw [ok n hn z pos xs past b hb] at h
        linarith
      have le : u a ≤ u c := by linarith [up n hn z pos]
      have sub : below a ⊆ below c := fun t ht =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
          (Finset.mem_filter.mp ht).2.trans le⟩
      have prev : rises H p e xs < (below a).card := ih (Nat.le_of_succ_le hn)
      rw [rises,path_length H p past]
      split
      · next h =>
          have lt : u a < u c := by linarith
          have strict : below a ⊂ below c := by
            refine ⟨sub,fun back => lt.not_ge ?_⟩
            exact (Finset.mem_filter.mp (back (show u c ∈ below c from Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,le_rfl⟩))).2
          exact lt_of_le_of_lt prev (Finset.card_lt_card strict)
      · exact lt_of_lt_of_le prev (Finset.card_le_card sub)
  exact lt_of_lt_of_le bound (Finset.card_le_card (Finset.filter_subset _ _))

#print axioms level_limit

/-- Even with withdrawals, all cumulative transfers across all depths
must translate every allowed seed energy into the fixed spectrum. -/
theorem perpetual_spectrum
    (works : Perpetual H p S (fun x => e x.1 + u x.2)) {b} (hb : b ∈ S) :
    {q | ∃ n xs r, Path H p n xs r ∧ deposit H p e xs = q} ⊆
      Set.range (fun a => u a - u b) := by
  obtain ⟨V,cons,ok⟩ := works
  rintro _ ⟨n,xs,r,hx,rfl⟩
  refine ⟨carry V xs b,?_⟩
  have law := deposit_law H p S n e u V cons (fun j _ => ok j) le_rfl hx hb
  exact sub_eq_iff_eq_add'.mpr law

theorem finite_failure [Fintype M] {b} (hb : b ∈ S)
    (many : Set.Infinite {q | ∃ n xs r, Path H p n xs r ∧ deposit H p e xs = q}) :
    ∃ d, ¬ Stationary H p S (fun x => e x.1 + u x.2) d := by
  by_contra! all
  exact many ((Set.finite_range _).subset
    (perpetual_spectrum H p S e u ((perpetual_iff _ _ _ _).mpr all) hb))

#print axioms perpetual_spectrum
#print axioms finite_failure

end Reuse

section Supply

variable (slot : L) (price : L → ℝ) (label : ℕ → L)

/-- A finite source takes the empty carrier and emits the next label.
Its phase and energy levels can be chosen for this particular trace. -/
def Supplies :=
  ∃ (d : ℕ) (u : Fin d → ℝ) (s : ℕ → Fin d) (U : Equiv.Perm (L × Fin d)),
    (∀ x, price (U x).1 + u (U x).2 = price x.1 + u x.2) ∧
    ∀ n, U (slot,s n) = (label n,s (n+1))

variable (V : Equiv.Perm ((R × L) × M)) (y : ℕ → R × M)
  (run : ∀ n, V (((y n).1,label n),(y n).2) = (((y (n+1)).1,slot),(y (n+1)).2))

omit [DecidableEq R] [DecidableEq L] in
include run in
theorem supply_period [Fintype M] (h : Supplies slot price label) :
    ∃ d : ℕ, 0 < d ∧ Function.Periodic y d ∧ Function.Periodic label d := by
  classical
  obtain ⟨k,_,s,U,_,emit⟩ := h
  let T := fun x : ((R × L) × M) × Fin k =>
    let q := U (x.1.1.2,x.2)
    (V ((x.1.1.1,q.1),x.1.2),q.2)
  have inj : Function.Injective T := by
    rintro ⟨⟨⟨r,l⟩,m⟩,a⟩ ⟨⟨⟨r',l'⟩,m'⟩,a'⟩ eq
    have same := V.injective (congrArg Prod.fst eq)
    have last := congrArg Prod.snd eq
    have mem := congrArg Prod.snd same
    have src : (l,a) = (l',a') := U.injective
      (Prod.ext (congrArg (fun x => x.1.2) same) last)
    cases Prod.mk.inj src with
    | intro hl ha =>
      subst l'
      subst a'
      exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun x => x.1.1) same) rfl)
        mem) rfl
  let state := fun n => ((((y n).1,slot),(y n).2),s n)
  have step (n) : T (state n) = state (n+1) := by
    simp only [T,state,emit,run]
  obtain ⟨d,hd,back⟩ := (HorizonCollapse.finite_whole_returns (R := R) inj).1
  have cycle (n) : state (n+d) = state n := by
    have it (j : ℕ) : state (n+j) = T^[j] (state n) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [← Nat.add_assoc,← step,ih,Function.iterate_succ_apply']
    exact (it d).trans (back _)
  refine ⟨d,hd,fun n => ?_,fun n => ?_⟩
  · exact Prod.ext (congrArg (fun x => x.1.1.1) (cycle n)) (congrArg (fun x => x.1.2) (cycle n))
  · have hs : s (n+d) = s n := congrArg Prod.snd (cycle n)
    exact congrArg Prod.fst ((emit (n+d)).symm.trans
      ((congrArg (fun a => U (slot,a)) hs).trans (emit n)))

variable (energy : R × M → ℝ)
  (cons : ∀ x, energy ((V x).1.1,(V x).2) + price (V x).1.2 =
    energy (x.1.1,x.2) + price x.1.2)

omit [DecidableEq R] [DecidableEq L] in
include run cons in
theorem supply_iff [Fintype M] :
    Supplies slot price label ↔
      ∃ d : ℕ, 0 < d ∧ Function.Periodic y d ∧ Function.Periodic label d := by
  constructor
  · exact supply_period slot price label V y run
  · rintro ⟨d,hd,hy,hl⟩
    let s := fun n : ℕ => (⟨n % d,Nat.mod_lt _ hd⟩ : Fin d)
    let u := fun i : Fin d => -energy (y i.val)
    let src := fun n => (slot,s n)
    let dst := fun n => (label n,s (n+1))
    have value (n) : u (s n) = -energy (y n) := congrArg (fun z => -energy z) (hy.map_mod_nat n)
    refine ⟨d,u,s,?_⟩
    apply (transition_iff (fun x => price x.1 + u x.2) src dst).mpr
    constructor
    · intro n
      have law := cons (((y n).1,label n),(y n).2)
      rw [run n] at law
      simp only [Prod.mk.eta] at law
      simp only [src,dst,value]
      linarith
    · intro i j
      constructor
      · intro eq
        have h : i ≡ j [MOD d] := congrArg Fin.val (congrArg Prod.snd eq)
        exact Prod.ext ((hl.map_mod_nat i).symm.trans
          ((congrArg label h).trans (hl.map_mod_nat j))) (Fin.ext (h.add_right 1))
      · intro eq
        have h : i+1 ≡ j+1 [MOD d] := congrArg Fin.val (congrArg Prod.snd eq)
        exact Prod.ext rfl (Fin.ext (Nat.ModEq.add_right_cancel' 1 h))

/- Net label energy relative to returning the empty slot. -/
omit [DecidableEq R] [DecidableEq L] [Fintype R] [Fintype L] in
include run cons in
theorem label_balance (n : ℕ) :
    ∑ i ∈ Finset.range n, (price (label i) - price slot) =
      energy (y n) - energy (y 0) := by
  rw [← Finset.sum_range_sub (fun i => energy (y i)) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := cons (((y i).1,label i),(y i).2)
  rw [run i] at h
  simp only [Prod.mk.eta] at h
  linarith

omit [DecidableEq R] [DecidableEq L] in
include run cons in
theorem supply_balance [Fintype M] (h : Supplies slot price label) :
    ∃ d : ℕ, 0 < d ∧ Function.Periodic y d ∧ Function.Periodic label d ∧
      ∑ i ∈ Finset.range d, (price (label i) - price slot) = 0 := by
  obtain ⟨d,hd,hy,hl⟩ := supply_period slot price label V y run h
  refine ⟨d,hd,hy,hl,?_⟩
  rw [label_balance slot price label V y run energy cons d,
    show y d = y 0 by simpa using hy 0,sub_self]

#print axioms label_balance
#print axioms supply_balance
#print axioms supply_period
#print axioms supply_iff

end Supply

section Ensemble

open Filter

variable {I : Type} (slot : L) (price : L → ℝ) (labels : I → ℕ → L) (N : ℕ)

/-- One emitter with a selectable starting phase for each trace. -/
def SharedSource :=
  ∃ (u : Fin N → ℝ) (s : I → ℕ → Fin N) (U : Equiv.Perm (L × Fin N)),
    (∀ x, price (U x).1 + u (U x).2 = price x.1 + u x.2) ∧
    ∀ i n, U (slot,s i n) = (labels i n,s i (n+1))

def future (x : I × ℕ) := fun j : ℕ => labels x.1 (x.2+j)

def transfer (f : ℕ → L) (n : ℕ) := ∑ j ∈ Finset.range n, (price (f j) - price slot)

/- The upper limit of cumulative transfers assigns a common energy
to identical futures, independent of which trace produced them. -/
omit [DecidableEq L] [Fintype L] in
theorem future_energy (f : ℕ → L)
    (fin : (Set.range (transfer slot price (fun n => f (n+1)))).Finite) :
    limsup (transfer slot price f) atTop = price (f 0) - price slot +
      limsup (transfer slot price (fun n => f (n+1))) atTop := by
  let g := transfer slot price (fun n => f (n+1))
  obtain ⟨a,ha⟩ := fin.bddAbove
  obtain ⟨b,hb⟩ := fin.bddBelow
  have above : IsBoundedUnder (· ≤ ·) atTop g :=
    ⟨a,eventually_map.mpr (Eventually.of_forall fun n => ha ⟨n,rfl⟩)⟩
  have below : IsBoundedUnder (· ≥ ·) atTop g :=
    ⟨b,eventually_map.mpr (Eventually.of_forall fun n => hb ⟨n,rfl⟩)⟩
  rw [← limsup_nat_add (transfer slot price f) 1,
    ← limsup_const_add atTop g _ above below.isCoboundedUnder_le]
  congr 1
  funext n
  simp only [g,transfer,Finset.sum_range_succ',add_comm]

omit [DecidableEq L] [Fintype L] in
theorem phase_future (s : I → ℕ → Fin N) (U : Equiv.Perm (L × Fin N))
    (ok : ∀ i n, U (slot,s i n) = (labels i n,s i (n+1))) (x y : I × ℕ)
    (eq : s x.1 x.2 = s y.1 y.2) : future labels x = future labels y := by
  let next := fun x : I × ℕ => (x.1,x.2+1)
  have tail (x : I × ℕ) (j : ℕ) : future labels (next x) j = future labels x (j+1) := by
    simp only [next,future,Nat.add_assoc,Nat.add_comm 1 j]
  let phase := fun x : I × ℕ => s x.1 x.2
  have read (x) : U (slot,phase x) = (future labels x 0,phase (next x)) := ok _ _
  change phase x = phase y at eq
  funext j
  induction j generalizing x y with
  | zero => exact congrArg Prod.fst ((read x).symm.trans
      ((congrArg (fun a => U (slot,a)) eq).trans (read y)))
  | succ j ih =>
    rw [← tail,← tail]
    exact ih _ _ (congrArg Prod.snd ((read x).symm.trans
      ((congrArg (fun a => U (slot,a)) eq).trans (read y))))

omit [DecidableEq L] in
theorem minimal_source (enc : ↥(Set.range (future labels)) ↪ Fin N)
    (fin : ∀ x, (Set.range (transfer slot price (future labels x))).Finite) :
    ∃ (u : Fin N → ℝ) (s : I → ℕ → Fin N) (U : Equiv.Perm (L × Fin N)),
      (∀ x, price (U x).1 + u (U x).2 = price x.1 + u x.2) ∧
      (∀ i n, U (slot,s i n) = (labels i n,s i (n+1))) ∧
      ∀ x y : I × ℕ, s x.1 x.2 = s y.1 y.2 ↔ future labels x = future labels y := by
  classical
  let next := fun x : I × ℕ => (x.1,x.2+1)
  have tail (x : I × ℕ) (j : ℕ) : future labels (next x) j = future labels x (j+1) := by
    simp only [next,future,Nat.add_assoc,Nat.add_comm 1 j]
  let code := fun x => enc ⟨future labels x,x,rfl⟩
  have same (x y) : code x = code y ↔ future labels x = future labels y := by
    exact ⟨fun h => congrArg Subtype.val (enc.injective h),fun h => congrArg enc (Subtype.ext h)⟩
  let value := fun f => limsup (transfer slot price f) atTop
  let u := Function.extend enc (fun x => value x.val) (fun _ => 0)
  have energy (x) : u (code x) = value (future labels x) :=
    enc.injective.extend_apply _ _ _
  let src := fun x => (slot,code x)
  let dst := fun x => (future labels x 0,code (next x))
  have fit : ∀ x, price (dst x).1 + u (dst x).2 = price (src x).1 + u (src x).2 := by
    intro x
    have h := fin (next x)
    rw [funext (tail x)] at h
    have law := future_energy slot price _ h
    simp only [src,dst,energy,value,funext (tail x)]
    linarith
  have agree (x y) : src x = src y ↔ dst x = dst y := by
    simp only [src,dst,Prod.mk.injEq,true_and,same]
    constructor
    · intro eq
      exact ⟨congrFun eq 0,funext fun j => by rw [tail,tail,eq]⟩
    · rintro ⟨h,t⟩
      funext j
      cases j with
      | zero => exact h
      | succ j => rw [← tail,← tail,t]
  obtain ⟨U,cons,ok⟩ := (transition_iff (fun x => price x.1 + u x.2) src dst).mpr ⟨fit,agree⟩
  exact ⟨u,fun i n => code (i,n),U,cons,(fun i n => ok (i,n)),same⟩

#print axioms phase_future
#print axioms minimal_source

omit [DecidableEq L] in
theorem shared_source_iff :
    SharedSource slot price labels N ↔
      Nonempty (↥(Set.range (future labels)) ↪ Fin N) ∧
      ∀ x, (Set.range (transfer slot price (future labels x))).Finite := by
  classical
  constructor
  · rintro ⟨u,s,U,cons,ok⟩
    let phase := fun x : I × ℕ => s x.1 x.2
    have same := phase_future slot labels N s U ok
    constructor
    · let pick := fun x : ↥(Set.range (future labels)) => x.property.choose
      refine ⟨⟨fun x => phase (pick x),?_⟩⟩
      intro x y eq
      exact Subtype.ext (x.property.choose_spec.symm.trans
        ((same _ _ eq).trans y.property.choose_spec))
    · intro x
      apply (Set.finite_range (fun a => u (phase x) - u a)).subset
      rintro _ ⟨n,rfl⟩
      refine ⟨s x.1 (x.2+n),?_⟩
      induction n with
      | zero => simp [phase,transfer]
      | succ n ih =>
        have law := cons (slot,s x.1 (x.2+n))
        rw [ok] at law
        rw [← Nat.add_assoc]
        unfold transfer at *
        rw [Finset.sum_range_succ]
        simp only [future] at *
        linarith
  · rintro ⟨⟨enc⟩,fin⟩
    obtain ⟨u,s,U,cons,ok,_⟩ := minimal_source slot price labels N enc fin
    exact ⟨u,s,U,cons,ok⟩

#print axioms future_energy
#print axioms shared_source_iff

omit [DecidableEq R] [DecidableEq L] in
theorem shared_registrar_iff [Fintype M] (V : Equiv.Perm ((R × L) × M))
    (y : I → ℕ → R × M)
    (run : ∀ i n, V (((y i n).1,labels i n),(y i n).2) =
      (((y i (n+1)).1,slot),(y i (n+1)).2))
    (energy : R × M → ℝ)
    (cons : ∀ x, energy ((V x).1.1,(V x).2) + price (V x).1.2 =
      energy (x.1.1,x.2) + price x.1.2) :
    SharedSource slot price labels N ↔ Nonempty (↥(Set.range (future labels)) ↪ Fin N) := by
  rw [shared_source_iff]
  refine and_iff_left ?_
  rintro ⟨i,k⟩
  let z := fun n => y i (k+n)
  apply (Set.finite_range (fun a => energy a - energy (z 0))).subset
  rintro _ ⟨n,rfl⟩
  refine ⟨z n,?_⟩
  exact (label_balance slot price (future labels (i,k)) V z
    (fun j => run i (k+j)) energy cons n).symm

#print axioms shared_registrar_iff

variable {X A B C : Type} [Fintype X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  (bath : ThermalBath) (p : ProbDist X) (keep : X → B)

theorem clear_coarser (fine : X → A) (coarse : X → C)
    (a : A) (c : C) (Q : ℝ) (dep : Predicts p coarse fine)
    (paid : ClearGiven bath p fine keep a Q) : ClearGiven bath p coarse keep c Q := by
  rw [clear_given_iff] at paid ⊢
  let f := fun x => (fine x,keep x)
  let g := fun x => (coarse x,keep x)
  have bound := (entropy_iff p g f).mpr (by
    intro x y hx hy eq
    have kept := congrArg Prod.snd eq
    exact Prod.ext (dep x y hx hy (congrArg Prod.fst eq)) kept)
  have proj := shannonEntropy_push_le Prod.fst (pushDist (fun x => (g x,f x)) p)
  rw [pushDist_pushDist] at proj
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (proj.trans bound) _)
    bath.kT_pos.le) paid

variable (sample : X → I × ℕ) (blank : Fin N)

/-- The sampled phase is cleared once while retaining the observation.
The emitter is exact on all requested traces, including unsampled ones.
The clearing process is the separate second-law model. -/
def SourceBudget (Q : ℝ) :=
  ∃ (u : Fin N → ℝ) (s : I → ℕ → Fin N) (U : Equiv.Perm (L × Fin N)),
    (∀ x, price (U x).1 + u (U x).2 = price x.1 + u x.2) ∧
    (∀ i n, U (slot,s i n) = (labels i n,s i (n+1))) ∧
    ClearGiven bath p (fun x => s (sample x).1 (sample x).2) keep blank Q

omit [DecidableEq L] in
theorem source_budget_iff (code : X → A) (a : A) (Q : ℝ)
    (exactCode : ∀ x y, 0 < p.prob x → 0 < p.prob y →
      (code x = code y ↔ future labels (sample x) = future labels (sample y))) :
    SourceBudget slot price labels N bath p keep sample blank Q ↔
      SharedSource slot price labels N ∧ ClearGiven bath p code keep a Q := by
  constructor
  · rintro ⟨u,s,U,cons,ok,paid⟩
    refine ⟨⟨u,s,U,cons,ok⟩,clear_coarser bath p keep _ _ blank a Q ?_ paid⟩
    intro x y hx hy eq
    exact (exactCode x y hx hy).mpr (phase_future slot labels N s U ok _ _ eq)
  · rintro ⟨source,paid⟩
    obtain ⟨⟨enc⟩,fin⟩ := (shared_source_iff slot price labels N).mp source
    obtain ⟨u,s,U,cons,ok,same⟩ := minimal_source slot price labels N enc fin
    refine ⟨u,s,U,cons,ok,clear_coarser bath p keep _ _ a blank Q ?_ paid⟩
    intro x y hx hy eq
    exact (same _ _).mpr ((exactCode x y hx hy).mp eq)

omit [DecidableEq L] in
theorem source_free_iff :
    SourceBudget slot price labels N bath p keep sample blank 0 ↔
      SharedSource slot price labels N ∧
      ∀ x y, 0 < p.prob x → 0 < p.prob y → keep x = keep y →
        future labels (sample x) = future labels (sample y) := by
  by_cases h : SharedSource slot price labels N
  · obtain ⟨⟨enc⟩,_⟩ := (shared_source_iff slot price labels N).mp h
    let code := fun x => enc ⟨future labels (sample x),sample x,rfl⟩
    have same (x y) : code x = code y ↔ future labels (sample x) = future labels (sample y) :=
      ⟨fun eq => congrArg Subtype.val (enc.injective eq),fun eq => congrArg enc (Subtype.ext eq)⟩
    rw [source_budget_iff slot price labels N bath p keep sample blank code blank 0
      (fun x y _ _ => same x y),predict_iff]
    simp only [Predicts,same]
  · exact iff_of_false (fun ⟨u,s,U,cons,ok,_⟩ => h ⟨u,s,U,cons,ok⟩) (fun hb => h hb.1)

#print axioms clear_coarser
#print axioms source_budget_iff
#print axioms source_free_iff

/-- The window begins at the sampled offset and includes the current label. -/
def window (d : ℕ) (x : I × ℕ) : Fin d → L := fun i => future labels x i.val

def Resolves (d : ℕ) :=
  ∀ x y, window labels d x = window labels d y → future labels x = future labels y

omit [Fintype L] [DecidableEq L] in
theorem resolves_iff (d : ℕ) :
    Resolves labels d ↔ ∀ x y, window labels d x = window labels d y →
      future labels x d = future labels y d := by
  constructor
  · intro h x y eq
    exact congrFun (h x y eq) d
  · intro step x y eq
    let shift := fun (x : I × ℕ) (j : ℕ) => (x.1,x.2+j)
    have read (x : I × ℕ) (j k) : future labels (shift x j) k = future labels x (j+k) := by
      simp only [future,shift,Nat.add_assoc]
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases small : n < d
      · exact congrFun eq ⟨n,small⟩
      have agree : window labels d (shift x (n-d)) = window labels d (shift y (n-d)) := by
        funext i
        rw [window,window,read,read]
        exact ih _ (by omega)
      have next := step _ _ agree
      rwa [read,read,Nat.sub_add_cancel (by omega : d ≤ n)] at next

omit [DecidableEq L] in
theorem window_growth (d : ℕ) (h : ¬ Resolves labels d) :
    Nat.card (Set.range (window labels d)) < Nat.card (Set.range (window labels (d+1))) := by
  classical
  rw [resolves_iff] at h
  push Not at h
  obtain ⟨x,y,same,diff⟩ := h
  let W := fun n => ↥(Set.range (window labels n))
  let cut : W (d+1) → W d := fun w => ⟨fun i => w.val i.castSucc,by
    obtain ⟨z,hz⟩ := w.property
    exact ⟨z,by rw [← hz]; rfl⟩⟩
  have onto : Function.Surjective cut := by
    rintro ⟨_,z,rfl⟩
    exact ⟨⟨_,z,rfl⟩,rfl⟩
  have split : ¬ Function.Injective cut := by
    intro inj
    have eq := inj (a₁ := (⟨_,x,rfl⟩ : W (d+1))) (a₂ := ⟨_,y,rfl⟩) (Subtype.ext same)
    exact diff (congrFun (congrArg Subtype.val eq) (Fin.last d))
  let := Fintype.ofFinite (W d)
  let := Fintype.ofFinite (W (d+1))
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_surjective_not_injective cut onto split

omit [DecidableEq L] in
theorem window_bound (h : SharedSource slot price labels N) : Resolves labels (N-1) := by
  classical
  obtain ⟨⟨enc⟩,_⟩ := (shared_source_iff slot price labels N).mp h
  let F := ↥(Set.range (future labels))
  have : Finite F := Finite.of_injective enc enc.injective
  let := Fintype.ofFinite F
  have cap (d : ℕ) : Nat.card (Set.range (window labels d)) ≤ N := by
    let project : F → ↥(Set.range (window labels d)) := fun f =>
      ⟨fun i => f.val i.val,by
        obtain ⟨x,hx⟩ := f.property
        exact ⟨x,by rw [← hx]; rfl⟩⟩
    have onto : Function.Surjective project := by
      rintro ⟨_,x,rfl⟩
      exact ⟨⟨_,x,rfl⟩,rfl⟩
    have bound := (Fintype.card_le_of_surjective project onto).trans
      (Fintype.card_le_of_injective enc enc.injective)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using bound
  by_contra fail
  have bad (d : ℕ) (hd : d ≤ N-1) : ¬ Resolves labels d := by
    intro ready
    apply fail
    intro x y eq
    exact ready x y (funext fun i => congrFun eq (Fin.castLE hd i))
  have lower (d : ℕ) (hd : d ≤ N) : d+1 ≤ Nat.card (Set.range (window labels d)) := by
    induction d with
    | zero =>
      obtain ⟨x,_⟩ := not_forall.mp (show ¬ ∀ x y, window labels (N-1) x = window labels (N-1) y →
        future labels x = future labels y from fail)
      exact Nat.card_pos_iff.mpr ⟨⟨⟨_,x,rfl⟩⟩,inferInstance⟩
    | succ d ih =>
      exact lt_of_le_of_lt (ih (by omega)) (window_growth labels d (bad d (by omega)))
  exact (Nat.not_succ_le_self N) ((lower N le_rfl).trans (cap N))

#print axioms resolves_iff
#print axioms window_growth
#print axioms window_bound

theorem window_budget (h : SharedSource slot price labels N) (Q : ℝ) :
    SourceBudget slot price labels N bath p keep sample blank Q ↔
      bath.kT * (shannonEntropy (pushDist (fun x =>
        (window labels (N-1) (sample x),keep x)) p) -
        shannonEntropy (pushDist keep p)) ≤ Q := by
  have exactCode (x y : X) : window labels (N-1) (sample x) = window labels (N-1) (sample y) ↔
      future labels (sample x) = future labels (sample y) :=
    ⟨window_bound slot price labels N h _ _,fun eq => funext fun i => congrFun eq i.val⟩
  rw [source_budget_iff slot price labels N bath p keep sample blank
    (fun x => window labels (N-1) (sample x)) (fun _ => slot) Q
    (fun x y _ _ => exactCode x y),and_iff_right h,clear_given_iff]

#print axioms window_budget

end Ensemble

end
end Unification.RegistrationCore.RecordRecovery
