import Unification.RegistrationHeat.HorizonCollapse

/-!
# Thrifty finite-cut records and exact horizon link count

Under `ThriftyRecord`, the cut count at step `t + 1` equals `t · (|Y_open| · log₂ |S|)` for
unclosable links only; closable two-way links contribute zero. Witnesses show thrift is necessary.
-/
namespace Unification.RecordDimension.Count

open Finset
open Unification.TimeFromReversibleWhole
open Unification.RegistrationCore
open Unification.RegistrationCore.ExchangeSpace
open Unification.RegistrationCore.HorizonCollapse

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## §1. Product wholes and additivity of counts -/

section Product

variable {Ω₁ Ω₂ O₁ O₂ M₁ M₂ : Type*}

/-- The product of two independent forward wholes. -/
def prodWhole (W₁ : ForwardWhole Ω₁) (W₂ : ForwardWhole Ω₂) : ForwardWhole (Ω₁ × Ω₂) :=
  ⟨fun w => (W₁.T w.1, W₂.T w.2)⟩

theorem prodWhole_iterate (W₁ : ForwardWhole Ω₁) (W₂ : ForwardWhole Ω₂) (k : ℕ) (w : Ω₁ × Ω₂) :
    (prodWhole W₁ W₂).T^[k] w = (W₁.T^[k] w.1, W₂.T^[k] w.2) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (W₁.T w.1, W₂.T w.2)

/-- The product of two independent finite-cut records. -/
def prodCut [Fintype M₁] [Fintype M₂] (C₁ : FiniteCut Ω₁ O₁ M₁) (C₂ : FiniteCut Ω₂ O₂ M₂) :
    FiniteCut (Ω₁ × Ω₂) (O₁ × O₂) (M₁ × M₂) where
  obs w := (C₁.obs w.1, C₂.obs w.2)
  u m o := (C₁.u m.1 o.1, C₂.u m.2 o.2)

theorem prodCut_keepsLatest [Fintype M₁] [Fintype M₂] {C₁ : FiniteCut Ω₁ O₁ M₁}
    {C₂ : FiniteCut Ω₂ O₂ M₂} (h₁ : KeepsLatest C₁) (h₂ : KeepsLatest C₂) :
    KeepsLatest (prodCut C₁ C₂) := by
  intro m m' o o' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (h₁ _ _ _ _ h1) (h₂ _ _ _ _ h2)

theorem recordAtF_prodCut [Fintype M₁] [Fintype M₂] (W₁ : ForwardWhole Ω₁) (W₂ : ForwardWhole Ω₂)
    (C₁ : FiniteCut Ω₁ O₁ M₁) (C₂ : FiniteCut Ω₂ O₂ M₂) (m₁ : M₁) (m₂ : M₂) (k : ℕ)
    (w : Ω₁ × Ω₂) :
    recordAtF (prodWhole W₁ W₂) (prodCut C₁ C₂) (m₁, m₂) k w =
      (recordAtF W₁ C₁ m₁ k w.1, recordAtF W₂ C₂ m₂ k w.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (prodCut C₁ C₂).u (recordAtF (prodWhole W₁ W₂) (prodCut C₁ C₂) (m₁, m₂) k w)
      ((prodCut C₁ C₂).obs ((prodWhole W₁ W₂).T^[k] w)) = _
    rw [ih, prodWhole_iterate]
    rfl

theorem mem_realizedObs_prodCut [Fintype M₁] [Fintype M₂] (W₁ : ForwardWhole Ω₁)
    (W₂ : ForwardWhole Ω₂) (C₁ : FiniteCut Ω₁ O₁ M₁) (C₂ : FiniteCut Ω₂ O₂ M₂) (k : ℕ)
    (o : O₁ × O₂) :
    o ∈ realizedObs (prodWhole W₁ W₂) (prodCut C₁ C₂) k ↔
      o.1 ∈ realizedObs W₁ C₁ k ∧ o.2 ∈ realizedObs W₂ C₂ k := by
  constructor
  · rintro ⟨w, hw⟩
    dsimp only at hw
    rw [prodWhole_iterate] at hw
    exact ⟨⟨w.1, congrArg Prod.fst hw⟩, ⟨w.2, congrArg Prod.snd hw⟩⟩
  · rintro ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩
    refine ⟨(w₁, w₂), ?_⟩
    dsimp only
    rw [prodWhole_iterate]
    exact Prod.ext h₁ h₂

theorem compatibleMem_prodCut [Fintype M₁] [Fintype M₂] (W₁ : ForwardWhole Ω₁)
    (W₂ : ForwardWhole Ω₂) (C₁ : FiniteCut Ω₁ O₁ M₁) (C₂ : FiniteCut Ω₂ O₂ M₂) (m₁ : M₁) (m₂ : M₂)
    (k : ℕ) (o : O₁ × O₂) :
    compatibleMem (prodWhole W₁ W₂) (prodCut C₁ C₂) (m₁, m₂) k o =
      compatibleMem W₁ C₁ m₁ k o.1 ×ˢ compatibleMem W₂ C₂ m₂ k o.2 := by
  ext ⟨a, b⟩
  rw [mem_compatibleMem, Finset.mem_product, mem_compatibleMem, mem_compatibleMem]
  constructor
  · rintro ⟨⟨w₁, w₂⟩, hrec, hobs⟩
    rw [recordAtF_prodCut, Prod.mk.injEq] at hrec
    rw [prodWhole_iterate] at hobs
    exact ⟨⟨w₁, hrec.1, congrArg Prod.fst hobs⟩, ⟨w₂, hrec.2, congrArg Prod.snd hobs⟩⟩
  · rintro ⟨⟨w₁, hr₁, ho₁⟩, ⟨w₂, hr₂, ho₂⟩⟩
    refine ⟨(w₁, w₂), ?_, ?_⟩
    · rw [recordAtF_prodCut]; exact Prod.ext hr₁ hr₂
    · rw [prodWhole_iterate]; exact Prod.ext ho₁ ho₂

theorem postUpdateMem_prodCut [Fintype M₁] [Fintype M₂] (W₁ : ForwardWhole Ω₁)
    (W₂ : ForwardWhole Ω₂) (C₁ : FiniteCut Ω₁ O₁ M₁) (C₂ : FiniteCut Ω₂ O₂ M₂) (m₁ : M₁) (m₂ : M₂)
    (k : ℕ) (o : O₁ × O₂) :
    postUpdateMem (prodWhole W₁ W₂) (prodCut C₁ C₂) (m₁, m₂) k o =
      postUpdateMem W₁ C₁ m₁ k o.1 ×ˢ postUpdateMem W₂ C₂ m₂ k o.2 := by
  ext ⟨a', b'⟩
  rw [mem_postUpdateMem, Finset.mem_product, mem_postUpdateMem, mem_postUpdateMem]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, hu⟩
    rw [compatibleMem_prodCut, Finset.mem_product] at hmem
    exact ⟨⟨a, hmem.1, congrArg Prod.fst hu⟩, ⟨b, hmem.2, congrArg Prod.snd hu⟩⟩
  · rintro ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
    refine ⟨(a, b), ?_, Prod.ext hua hub⟩
    rw [compatibleMem_prodCut, Finset.mem_product]
    exact ⟨ha, hb⟩

theorem stepMergedBitsAt_prodCut [Fintype M₁] [Fintype M₂] (W₁ : ForwardWhole Ω₁)
    (W₂ : ForwardWhole Ω₂) (C₁ : FiniteCut Ω₁ O₁ M₁) (C₂ : FiniteCut Ω₂ O₂ M₂) (m₁ : M₁) (m₂ : M₂)
    (k : ℕ) {o : O₁ × O₂} (ho : o ∈ realizedObs (prodWhole W₁ W₂) (prodCut C₁ C₂) k) :
    stepMergedBitsAt (prodWhole W₁ W₂) (prodCut C₁ C₂) (m₁, m₂) k o =
      stepMergedBitsAt W₁ C₁ m₁ k o.1 + stepMergedBitsAt W₂ C₂ m₂ k o.2 := by
  obtain ⟨ho₁, ho₂⟩ := (mem_realizedObs_prodCut W₁ W₂ C₁ C₂ k o).1 ho
  have hc₁ : 0 < ((compatibleMem W₁ C₁ m₁ k o.1).card : ℝ) :=
    Nat.cast_pos.2 (compatibleMem_nonempty_of_mem_realizedObs W₁ C₁ m₁ k ho₁).card_pos
  have hc₂ : 0 < ((compatibleMem W₂ C₂ m₂ k o.2).card : ℝ) :=
    Nat.cast_pos.2 (compatibleMem_nonempty_of_mem_realizedObs W₂ C₂ m₂ k ho₂).card_pos
  have hp₁ : 0 < ((postUpdateMem W₁ C₁ m₁ k o.1).card : ℝ) :=
    Nat.cast_pos.2 ((compatibleMem_nonempty_of_mem_realizedObs W₁ C₁ m₁ k ho₁).image _).card_pos
  have hp₂ : 0 < ((postUpdateMem W₂ C₂ m₂ k o.2).card : ℝ) :=
    Nat.cast_pos.2 ((compatibleMem_nonempty_of_mem_realizedObs W₂ C₂ m₂ k ho₂).image _).card_pos
  unfold stepMergedBitsAt
  rw [compatibleMem_prodCut, postUpdateMem_prodCut, Finset.card_product, Finset.card_product]
  push_cast
  rw [Real.logb_mul hc₁.ne' hc₂.ne', Real.logb_mul hp₁.ne' hp₂.ne']
  ring

theorem exists_realizedObs_eq_stepMergedBits [Nonempty Ω₁] [Fintype M₁] (W₁ : ForwardWhole Ω₁)
    (C₁ : FiniteCut Ω₁ O₁ M₁) (m₁ : M₁) (k : ℕ) :
    ∃ o ∈ realizedObs W₁ C₁ k, stepMergedBitsAt W₁ C₁ m₁ k o = stepMergedBits W₁ C₁ m₁ k := by
  obtain ⟨w⟩ := (inferInstance : Nonempty Ω₁)
  have hne : ((fun o => stepMergedBitsAt W₁ C₁ m₁ k o) '' realizedObs W₁ C₁ k).Nonempty :=
    ⟨_, ⟨C₁.obs (W₁.T^[k] w), ⟨w, rfl⟩, rfl⟩⟩
  have hmem := Set.Nonempty.csSup_mem hne (stepMergedBits_image_finite W₁ C₁ m₁ k)
  obtain ⟨o, ho, heq⟩ := hmem
  exact ⟨o, ho, heq⟩

/-- **THEOREM** (per-step additivity over independent sectors). -/
theorem stepMergedBits_prodCut [Nonempty Ω₁] [Nonempty Ω₂] [Fintype M₁] [Fintype M₂]
    (W₁ : ForwardWhole Ω₁) (W₂ : ForwardWhole Ω₂) (C₁ : FiniteCut Ω₁ O₁ M₁)
    (C₂ : FiniteCut Ω₂ O₂ M₂) (m₁ : M₁) (m₂ : M₂) (k : ℕ) :
    stepMergedBits (prodWhole W₁ W₂) (prodCut C₁ C₂) (m₁, m₂) k =
      stepMergedBits W₁ C₁ m₁ k + stepMergedBits W₂ C₂ m₂ k := by
  refine le_antisymm ?_ ?_
  · refine stepMergedBits_le_of_forall _ _ _ _
      (add_nonneg (stepMergedBits_nonneg W₁ C₁ m₁ k) (stepMergedBits_nonneg W₂ C₂ m₂ k))
      fun o ho => ?_
    rw [stepMergedBitsAt_prodCut W₁ W₂ C₁ C₂ m₁ m₂ k ho]
    obtain ⟨ho₁, ho₂⟩ := (mem_realizedObs_prodCut W₁ W₂ C₁ C₂ k o).1 ho
    exact add_le_add (stepMergedBitsAt_le_stepMergedBits W₁ C₁ m₁ k ho₁)
      (stepMergedBitsAt_le_stepMergedBits W₂ C₂ m₂ k ho₂)
  · obtain ⟨o₁, ho₁, he₁⟩ := exists_realizedObs_eq_stepMergedBits W₁ C₁ m₁ k
    obtain ⟨o₂, ho₂, he₂⟩ := exists_realizedObs_eq_stepMergedBits W₂ C₂ m₂ k
    have ho : (o₁, o₂) ∈ realizedObs (prodWhole W₁ W₂) (prodCut C₁ C₂) k :=
      (mem_realizedObs_prodCut W₁ W₂ C₁ C₂ k (o₁, o₂)).2 ⟨ho₁, ho₂⟩
    rw [← he₁, ← he₂, ← stepMergedBitsAt_prodCut W₁ W₂ C₁ C₂ m₁ m₂ k ho]
    exact stepMergedBitsAt_le_stepMergedBits _ _ _ _ ho

/-- **THEOREM** (additivity of counts over independent sectors). -/
theorem cutCount_prodWhole [Nonempty Ω₁] [Nonempty Ω₂] [Fintype M₁] [Fintype M₂]
    (W₁ : ForwardWhole Ω₁) (W₂ : ForwardWhole Ω₂) (C₁ : FiniteCut Ω₁ O₁ M₁)
    (C₂ : FiniteCut Ω₂ O₂ M₂) (m₁ : M₁) (m₂ : M₂) (t : ℕ) :
    (cutCount (prodWhole W₁ W₂) (prodCut C₁ C₂) (m₁, m₂)).count t =
      (cutCount W₁ C₁ m₁).count t + (cutCount W₂ C₂ m₂).count t := by
  simp only [count_eq_sum, stepMergedBits_prodCut, Finset.sum_add_distrib]

end Product

/-! ## §2. Two-way (closable) links contribute zero -/

section TwoWayZero

/-- **THEOREM** (a two-way link sector contributes zero). Adjoining any two-way (involutive,
`T^[2] = id`) sector handled by `buffer` adds `0` to the count at every step `t`, directly reusing
`HorizonCollapse.twoWay_buffer_count_zero`. -/
theorem twoWay_link_contributes_zero {Ω₁ Ω₂ O₁ L₂ M₁ : Type*} [Nonempty Ω₁] [Nonempty Ω₂]
    [Fintype M₁] [Fintype L₂] (W₁ : ForwardWhole Ω₁) (C₁ : FiniteCut Ω₁ O₁ M₁) (m₁ : M₁)
    (W₂ : ForwardWhole Ω₂) (hW₂ : ∀ w, W₂.T^[2] w = w) (obs₂ : Ω₂ → L₂) (m₂ : L₂ × L₂) (t : ℕ) :
    (cutCount (prodWhole W₁ W₂) (prodCut C₁ (buffer obs₂)) (m₁, m₂)).count t =
      (cutCount W₁ C₁ m₁).count t := by
  rw [cutCount_prodWhole, twoWay_buffer_count_zero W₂ hW₂ obs₂ m₂ t, add_zero]

/-- **THEOREM** (pure two-way cut: count zero at every step). For a cut of `|Y_closed|` two-way
swap links (`swapWhole` on `Y_closed → S`), the buffered record has count zero at every step `t`. -/
theorem twoWay_only_count_zero {Y_closed S : Type*} [Fintype Y_closed] [Fintype S]
    (m₀ : (Y_closed → S) × (Y_closed → S)) (t : ℕ) :
    (cutCount (swapWhole (L := Y_closed → S)) (buffer Prod.fst) m₀).count t = 0 :=
  twoWay_buffer_count_zero (swapWhole (L := Y_closed → S)) Prod.swap_swap Prod.fst m₀ t

/-- **THEOREM** (1-step recoverability vs 2-step closing loop). For a nonempty family of two-way
swap links with `|S| ≥ 2`:
1. The swap is not 1-step `Recoverable`, so by `registers_iff_cannot_undo` the description-only
   record ticks at every step after step `0`.
2. Yet the loop closes in 2 steps (`Prod.swap^[2] = id`), so by `twoWay_buffer_count_zero` the
   buffered record has count zero at every step. -/
theorem oneStep_vs_twoStep_loop {Y_closed S : Type*} [Fintype Y_closed] [Nonempty Y_closed]
    [Fintype S] [Nonempty S] (hS : 2 ≤ Fintype.card S)
    (m₀ : Y_closed → S) (m₁ : (Y_closed → S) × (Y_closed → S)) :
    ¬ Recoverable (swapWhole (L := Y_closed → S)).T Prod.fst ∧
    (∀ k, 0 < (cutCount (swapWhole (L := Y_closed → S)) (descRecord Prod.fst) m₀).elapsed
      (k + 1) (k + 1 + 1)) ∧
    ∀ t, (cutCount (swapWhole (L := Y_closed → S)) (buffer Prod.fst) m₁).count t = 0 := by
  have hsurj : Function.Surjective (swapWhole (L := Y_closed → S)).T :=
    fun p => ⟨p.swap, Prod.swap_swap p⟩
  have hnotrec : ¬ Recoverable (swapWhole (L := Y_closed → S)).T Prod.fst := by
    rw [recoverable_iff_not_oneWay, not_not]
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y_closed)
    obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card S) (m₀ y₀)
    refine ⟨(fun _ => a, m₀), (m₀, m₀), ?_, rfl⟩
    intro heq
    exact ha (congrFun heq y₀)
  exact ⟨hnotrec, (registers_iff_cannot_undo swapWhole hsurj Prod.fst m₀).2 hnotrec,
    twoWay_only_count_zero m₁⟩

end TwoWayZero

/-! ## §3. The minimal-record (thrift) condition and exact equality -/

section Thrift

variable {Y_open S Ω_closed O_closed M : Type*}

/-- **Thrift (no wasteful merges)**: at every step `k + 1`, the pre-update memory is uniquely
determined by the current observation `C.obs (T^[k+1] w)`, the post-update memory
`recordAtF ... (k+2) w`, and the single just-crossed unclosable link state `w.1 k`.
Physically: nothing that a closing loop could undo is erased, and no earlier unclosable crossing is
erased a second time. -/
def ThriftyMerge [Fintype M] (W_closed : ForwardWhole Ω_closed)
    (C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M) (m₀ : M) : Prop :=
  ∀ (k : ℕ) (w w' : (ℤ → (Y_open → S)) × Ω_closed),
    C.obs ((prodWhole inflowWhole W_closed).T^[k + 1] w) =
      C.obs ((prodWhole inflowWhole W_closed).T^[k + 1] w') →
    recordAtF (prodWhole inflowWhole W_closed) C m₀ (k + 2) w =
      recordAtF (prodWhole inflowWhole W_closed) C m₀ (k + 2) w' →
    w.1 k = w'.1 k →
    recordAtF (prodWhole inflowWhole W_closed) C m₀ (k + 1) w =
      recordAtF (prodWhole inflowWhole W_closed) C m₀ (k + 1) w'

/-- **Immediate writing of unclosable crossings (no unclosable buffer)**: at step `k + 1`, the
just-crossed unclosable state `w₁ k` is written and discarded rather than buffered into step
`k + 2`. -/
def WritesWhenLeaving [Fintype M] (W_closed : ForwardWhole Ω_closed)
    (C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M) (m₀ : M) : Prop :=
  ∀ (k : ℕ) (w₁ : ℤ → (Y_open → S)) (w₂ : Ω_closed) (s : Y_open → S),
    recordAtF (prodWhole inflowWhole W_closed) C m₀ (k + 2) (Function.update w₁ k s, w₂) =
      recordAtF (prodWhole inflowWhole W_closed) C m₀ (k + 2) (w₁, w₂)

/-- **Full thrift condition** on a mixed cut: the record keeps its latest observation
(`KeepsLatest`), merges nothing beyond the current step's unclosable crossing (`ThriftyMerge`),
and writes each unclosable crossing when it leaves (`WritesWhenLeaving`). -/
structure ThriftyRecord [Fintype M] (W_closed : ForwardWhole Ω_closed)
    (C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M) (m₀ : M) : Prop where
  keepsLatest : KeepsLatest C
  thriftyMerge : ThriftyMerge W_closed C m₀
  writesWhenLeaving : WritesWhenLeaving W_closed C m₀

/-! ### 3a. Upper bound from `ThriftyMerge` alone -/

/-- **THEOREM** (exact fiber-count upper bound). Under `ThriftyMerge`, at every step `k + 1` and
every observation `o`, the compatible memories number at most
`|postUpdateMem| · |S| ^ |Y_open|`. -/
theorem thriftyMerge_card_le [Fintype Y_open] [Fintype S] [Fintype M]
    {W_closed : ForwardWhole Ω_closed}
    {C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M} {m₀ : M}
    (hT : ThriftyMerge W_closed C m₀) (k : ℕ) (o : (Y_open → S) × O_closed) :
    (compatibleMem (prodWhole inflowWhole W_closed) C m₀ (k + 1) o).card ≤
      (postUpdateMem (prodWhole inflowWhole W_closed) C m₀ (k + 1) o).card *
        Fintype.card S ^ Fintype.card Y_open := by
  set W := prodWhole (inflowWhole (L := Y_open → S)) W_closed
  let A := compatibleMem W C m₀ (k + 1) o
  let B := postUpdateMem W C m₀ (k + 1) o
  let f : {m // m ∈ A} → {m' // m' ∈ B} × (Y_open → S) := fun x =>
    let w := ((mem_compatibleMem W C m₀ (k + 1) o x.1).1 x.2).choose
    (⟨C.u x.1 o, (mem_postUpdateMem W C m₀ (k + 1) o (C.u x.1 o)).2 ⟨x.1, x.2, rfl⟩⟩, w.1 k)
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : C.u x.1 o = C.u y.1 o := congrArg (fun p => p.1.1) hxy
    have h2 : ((mem_compatibleMem W C m₀ (k + 1) o x.1).1 x.2).choose.1 k =
        ((mem_compatibleMem W C m₀ (k + 1) o y.1).1 y.2).choose.1 k := congrArg Prod.snd hxy
    have hwx := ((mem_compatibleMem W C m₀ (k + 1) o x.1).1 x.2).choose_spec
    have hwy := ((mem_compatibleMem W C m₀ (k + 1) o y.1).1 y.2).choose_spec
    have hobs : C.obs (W.T^[k + 1] ((mem_compatibleMem W C m₀ (k + 1) o x.1).1 x.2).choose) =
        C.obs (W.T^[k + 1] ((mem_compatibleMem W C m₀ (k + 1) o y.1).1 y.2).choose) :=
      hwx.2.trans hwy.2.symm
    have hrec2 : recordAtF W C m₀ (k + 2) ((mem_compatibleMem W C m₀ (k + 1) o x.1).1 x.2).choose =
        recordAtF W C m₀ (k + 2) ((mem_compatibleMem W C m₀ (k + 1) o y.1).1 y.2).choose := by
      change C.u (recordAtF W C m₀ (k + 1) _) (C.obs (W.T^[k + 1] _)) =
        C.u (recordAtF W C m₀ (k + 1) _) (C.obs (W.T^[k + 1] _))
      rw [hwx.1, hwx.2, hwy.1, hwy.2, h1]
    have hrec1 := hT k _ _ hobs hrec2 h2
    rw [hwx.1, hwy.1] at hrec1
    exact Subtype.ext hrec1
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun] using hcard

/-- **THEOREM** (per-step upper bound). Under `ThriftyMerge`, at every step `k + 1`, the bits
merged are at most `|Y_open| · log₂ |S|`. -/
theorem thriftyMerge_stepMergedBits_le [Fintype Y_open] [Fintype S] [Nonempty S] [Fintype M]
    {W_closed : ForwardWhole Ω_closed}
    {C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M} {m₀ : M}
    (hT : ThriftyMerge W_closed C m₀) (k : ℕ) :
    stepMergedBits (prodWhole inflowWhole W_closed) C m₀ (k + 1) ≤
      Fintype.card Y_open * Real.logb 2 (Fintype.card S) := by
  set W := prodWhole (inflowWhole (L := Y_open → S)) W_closed
  have hnn : 0 ≤ (Fintype.card Y_open : ℝ) * Real.logb 2 (Fintype.card S) :=
    mul_nonneg (Nat.cast_nonneg _)
      (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))
  refine stepMergedBits_le_of_forall W C m₀ (k + 1) hnn fun o ho => ?_
  have hAne : (compatibleMem W C m₀ (k + 1) o).Nonempty :=
    compatibleMem_nonempty_of_mem_realizedObs W C m₀ (k + 1) ho
  have hBne : (postUpdateMem W C m₀ (k + 1) o).Nonempty := hAne.image _
  have hApos : (0 : ℝ) < (compatibleMem W C m₀ (k + 1) o).card := Nat.cast_pos.2 hAne.card_pos
  have hBpos : (0 : ℝ) < (postUpdateMem W C m₀ (k + 1) o).card := Nat.cast_pos.2 hBne.card_pos
  have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) ^ Fintype.card Y_open :=
    pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
  have hle : ((compatibleMem W C m₀ (k + 1) o).card : ℝ) ≤
      ((postUpdateMem W C m₀ (k + 1) o).card : ℝ) * (Fintype.card S : ℝ) ^ Fintype.card Y_open := by
    exact_mod_cast thriftyMerge_card_le hT k o
  have hlog := Real.logb_le_logb_of_le one_lt_two hApos hle
  rw [Real.logb_mul hBpos.ne' hSpos.ne', Real.logb_pow] at hlog
  unfold stepMergedBitsAt
  linarith

/-- **THEOREM** (cumulative upper bound matching `horizon_links_count_ge`). Under `ThriftyMerge`,
the count up to step `t + 1` is at most `t · (|Y_open| · log₂ |S|)`. -/
theorem thriftyMerge_count_le [Fintype Y_open] [Fintype S] [Nonempty S] [Fintype M]
    {W_closed : ForwardWhole Ω_closed}
    {C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M} {m₀ : M}
    (hT : ThriftyMerge W_closed C m₀) (t : ℕ) :
    (cutCount (prodWhole inflowWhole W_closed) C m₀).count (t + 1) ≤
      t * (Fintype.card Y_open * Real.logb 2 (Fintype.card S)) := by
  induction t with
  | zero =>
    rw [count_eq_sum, Finset.sum_range_one, stepMergedBits_zero_eq_zero]
    simp
  | succ t ih =>
    rw [count_eq_sum, Finset.sum_range_succ, ← count_eq_sum]
    have hstep := thriftyMerge_stepMergedBits_le hT t
    push_cast
    linarith

/-! ### 3b. Matching lower bound on a mixed cut (generalizing `horizon_links_count_ge`) -/

private theorem recordAtF_congr_open [Fintype M] (W_closed : ForwardWhole Ω_closed)
    (C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M)
    {obs₂ : Ω_closed → O_closed} (hobs : ∀ w₁ w₂, C.obs (w₁, w₂) = (w₁ 0, obs₂ w₂))
    (m₀ : M) (k : ℕ) {w₁ w₁' : ℤ → (Y_open → S)} (w₂ : Ω_closed)
    (heq : ∀ i < k, w₁ (i : ℤ) = w₁' (i : ℤ)) :
    recordAtF (prodWhole inflowWhole W_closed) C m₀ k (w₁, w₂) =
      recordAtF (prodWhole inflowWhole W_closed) C m₀ k (w₁', w₂) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [recordAtF_succ', recordAtF_succ', ih (fun i hi => heq i (Nat.lt_succ_of_lt hi))]
    simp only [prodWhole_iterate, hobs, inflow_iterate, zero_add, heq k (Nat.lt_succ_self k)]

/-- **THEOREM** (forced lower bound on a mixed cut). For ANY finite record reading both the
unclosable links `Y_open` (via `inflowWhole`) and an arbitrary second sector `W_closed` and
keeping its latest observation, the count up to step `t` is at least
`t · (|Y_open| · log₂ |S|) − log₂ |M|`. -/
theorem mixed_horizon_links_count_ge [Fintype Y_open] [Fintype S] [Nonempty S] [Nonempty Ω_closed]
    [Fintype O_closed] [Fintype M] [DecidableEq M]
    (W_closed : ForwardWhole Ω_closed)
    (C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M)
    {obs₂ : Ω_closed → O_closed} (hobs : ∀ w₁ w₂, C.obs (w₁, w₂) = (w₁ 0, obs₂ w₂))
    (hK : KeepsLatest C) (m₀ : M) (t : ℕ) :
    t * (Fintype.card Y_open * Real.logb 2 (Fintype.card S)) - Real.logb 2 (Fintype.card M) ≤
      (cutCount (prodWhole inflowWhole W_closed) C m₀).count t := by
  set W := prodWhole (inflowWhole (L := Y_open → S)) W_closed
  have hstep : ∀ k, Fintype.card Y_open * Real.logb 2 (Fintype.card S) +
      Real.logb 2 (reach W C m₀ k).card - stepMergedBits W C m₀ k ≤
        Real.logb 2 (reach W C m₀ (k + 1)).card := by
    intro k
    let obs₂At : Finset O_closed :=
      Finset.univ.filter fun o₂ => ∃ w₂ : Ω_closed, obs₂ (W_closed.T^[k] w₂) = o₂
    -- `compatibleMem` at `(o₁, o₂)` is independent of `o₁`
    have hcompat_indep : ∀ (o₁ o₁' : Y_open → S) (o₂ : O_closed),
        compatibleMem W C m₀ k (o₁, o₂) = compatibleMem W C m₀ k (o₁', o₂) := by
      intro o₁ o₁' o₂
      ext m
      rw [mem_compatibleMem, mem_compatibleMem]
      constructor <;> rintro ⟨⟨w₁, w₂⟩, hrec, ho⟩
      · refine ⟨(fun r => if r < (k : ℤ) then w₁ r else o₁', w₂), ?_, ?_⟩
        · rw [recordAtF_congr_open W_closed C hobs m₀ k w₂ (w₁' := fun r => if r < (k : ℤ) then w₁ r else o₁')
            (fun i hi => by
              have hlt : (i : ℤ) < (k : ℤ) := by exact_mod_cast hi
              simp only [hlt, ↓reduceIte])] at hrec
          exact hrec
        · simp only [W, prodWhole_iterate, hobs, inflow_iterate, zero_add, lt_irrefl,
            ↓reduceIte] at ho ⊢
          exact Prod.ext rfl (Prod.mk.inj ho).2
      · refine ⟨(fun r => if r < (k : ℤ) then w₁ r else o₁, w₂), ?_, ?_⟩
        · rw [recordAtF_congr_open W_closed C hobs m₀ k w₂ (w₁' := fun r => if r < (k : ℤ) then w₁ r else o₁)
            (fun i hi => by
              have hlt : (i : ℤ) < (k : ℤ) := by exact_mod_cast hi
              simp only [hlt, ↓reduceIte])] at hrec
          exact hrec
        · simp only [W, prodWhole_iterate, hobs, inflow_iterate, zero_add, lt_irrefl,
            ↓reduceIte] at ho ⊢
          exact Prod.ext rfl (Prod.mk.inj ho).2
    let o₁₀ : Y_open → S := fun _ => Classical.arbitrary S
    -- every state in `reach k` lies in `compatibleMem (o₁₀, o₂)` for some `o₂ ∈ obs₂At`
    have hreach_sub : reach W C m₀ k ⊆ obs₂At.biUnion (fun o₂ => compatibleMem W C m₀ k (o₁₀, o₂)) := by
      intro m hm
      obtain ⟨⟨w₁, w₂⟩, hw⟩ := (Finset.mem_filter.1 hm).2
      refine Finset.mem_biUnion.2 ⟨obs₂ (W_closed.T^[k] w₂),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, w₂, rfl⟩, ?_⟩
      rw [hcompat_indep o₁₀ (w₁ k), mem_compatibleMem]
      refine ⟨(w₁, w₂), hw, ?_⟩
      rw [prodWhole_iterate, hobs, inflow_iterate, zero_add]
    have hreach_le_sum : ((reach W C m₀ k).card : ℝ) ≤
        ∑ o₂ ∈ obs₂At, ((compatibleMem W C m₀ k (o₁₀, o₂)).card : ℝ) := by
      have h1 : (reach W C m₀ k).card ≤
          ∑ o₂ ∈ obs₂At, (compatibleMem W C m₀ k (o₁₀, o₂)).card :=
        (Finset.card_le_card hreach_sub).trans Finset.card_biUnion_le
      exact_mod_cast h1
    -- for each realized `(o₁, o₂)`, `|compat| ≤ 2^(stepMergedBits k) * |post|`
    set s := stepMergedBits W C m₀ k
    have hpair_le : ∀ o₁ : Y_open → S, ∀ o₂ ∈ obs₂At,
        ((compatibleMem W C m₀ k (o₁₀, o₂)).card : ℝ) ≤
          (2 : ℝ) ^ s * ((postUpdateMem W C m₀ k (o₁, o₂)).card : ℝ) := by
      intro o₁ o₂ ho₂
      obtain ⟨w₂, hw₂⟩ := (Finset.mem_filter.1 ho₂).2
      have hreal : (o₁, o₂) ∈ realizedObs W C k := by
        refine ⟨(fun _ => o₁, w₂), ?_⟩
        dsimp only
        rw [prodWhole_iterate, hobs, inflow_iterate]
        exact Prod.ext rfl hw₂
      have hAne := compatibleMem_nonempty_of_mem_realizedObs W C m₀ k hreal
      have hBne : (postUpdateMem W C m₀ k (o₁, o₂)).Nonempty := by
        rw [postUpdateMem_eq]; exact hAne.image _
      have hApos : (0 : ℝ) < (compatibleMem W C m₀ k (o₁, o₂)).card := Nat.cast_pos.2 hAne.card_pos
      have hBpos : (0 : ℝ) < (postUpdateMem W C m₀ k (o₁, o₂)).card := Nat.cast_pos.2 hBne.card_pos
      have hbits : Real.logb 2 ((compatibleMem W C m₀ k (o₁, o₂)).card : ℝ) -
          Real.logb 2 ((postUpdateMem W C m₀ k (o₁, o₂)).card : ℝ) ≤ s :=
        stepMergedBitsAt_le_stepMergedBits W C m₀ k hreal
      rw [← Real.logb_div hApos.ne' hBpos.ne'] at hbits
      have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hbits
      rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (div_pos hApos hBpos)] at hrpow
      rw [div_le_iff₀ hBpos] at hrpow
      rwa [hcompat_indep o₁₀ o₁ o₂]
    -- sum over `o₁ ∈ univ` and `o₂ ∈ obs₂At`
    have hsum_post : ∑ p ∈ (Finset.univ : Finset (Y_open → S)) ×ˢ obs₂At,
        (postUpdateMem W C m₀ k p).card ≤ (reach W C m₀ (k + 1)).card := by
      have hdisj : (↑((Finset.univ : Finset (Y_open → S)) ×ˢ obs₂At) :
          Set ((Y_open → S) × O_closed)).PairwiseDisjoint (fun p => postUpdateMem W C m₀ k p) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro m hma hmb
        obtain ⟨_, _, rfl⟩ := (mem_postUpdateMem W C m₀ k a m).1 hma
        obtain ⟨_, _, he⟩ := (mem_postUpdateMem W C m₀ k b _).1 hmb
        exact hab (hK _ _ _ _ he).symm
      have hsub : ((Finset.univ : Finset (Y_open → S)) ×ˢ obs₂At).biUnion
          (fun p => postUpdateMem W C m₀ k p) ⊆ reach W C m₀ (k + 1) := by
        intro m hm
        obtain ⟨p, _, hm'⟩ := Finset.mem_biUnion.1 hm
        obtain ⟨m', hm'c, rfl⟩ := (mem_postUpdateMem W C m₀ k p m).1 hm'
        obtain ⟨w, hw1, hw2⟩ := (mem_compatibleMem W C m₀ k p m').1 hm'c
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, w, ?_⟩
        rw [recordAtF_succ', hw1, hw2]
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hmul_le : (Fintype.card (Y_open → S) : ℝ) * ((reach W C m₀ k).card : ℝ) ≤
        (2 : ℝ) ^ s * ((reach W C m₀ (k + 1)).card : ℝ) := by
      calc (Fintype.card (Y_open → S) : ℝ) * ((reach W C m₀ k).card : ℝ)
          ≤ (Fintype.card (Y_open → S) : ℝ) *
              ∑ o₂ ∈ obs₂At, ((compatibleMem W C m₀ k (o₁₀, o₂)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hreach_le_sum (Nat.cast_nonneg _)
        _ = ∑ _o₁ : Y_open → S, ∑ o₂ ∈ obs₂At, ((compatibleMem W C m₀ k (o₁₀, o₂)).card : ℝ) := by
            simp [Finset.sum_const]
        _ ≤ ∑ o₁ : Y_open → S, ∑ o₂ ∈ obs₂At,
              (2 : ℝ) ^ s * ((postUpdateMem W C m₀ k (o₁, o₂)).card : ℝ) :=
            Finset.sum_le_sum fun o₁ _ => Finset.sum_le_sum fun o₂ ho₂ => hpair_le o₁ o₂ ho₂
        _ = (2 : ℝ) ^ s * ∑ p ∈ (Finset.univ : Finset (Y_open → S)) ×ˢ obs₂At,
              ((postUpdateMem W C m₀ k p).card : ℝ) := by
            rw [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun o₁ _ => ?_
            rw [Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ s * ((reach W C m₀ (k + 1)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_post) (by positivity)
    obtain ⟨w₂₀⟩ := (inferInstance : Nonempty Ω_closed)
    have hreach_pos : ∀ j, (0 : ℝ) < (reach W C m₀ j).card := fun j => by
      have hne : (reach W C m₀ j).Nonempty :=
        ⟨recordAtF W C m₀ j (fun _ => o₁₀, w₂₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, _, rfl⟩⟩
      exact Nat.cast_pos.2 hne.card_pos
    have hLpos : (0 : ℝ) < Fintype.card (Y_open → S) := Nat.cast_pos.2 Fintype.card_pos
    have hlog := Real.logb_le_logb_of_le one_lt_two (mul_pos hLpos (hreach_pos k)) hmul_le
    rw [Real.logb_mul hLpos.ne' (hreach_pos k).ne',
      Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) s).ne' (hreach_pos (k + 1)).ne',
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
      Fintype.card_fun, Nat.cast_pow, Real.logb_pow] at hlog
    linarith
  have hP : ∀ t, t * (Fintype.card Y_open * Real.logb 2 (Fintype.card S)) -
      (cutCount W C m₀).count t ≤ Real.logb 2 (reach W C m₀ t).card := by
    intro t
    induction t with
    | zero =>
      obtain ⟨w₂₀⟩ := (inferInstance : Nonempty Ω_closed)
      have h0 : reach W C m₀ 0 = {m₀} := by
        ext m
        simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, hw⟩ => hw.symm, fun h => ⟨(fun _ _ => Classical.arbitrary S, w₂₀), h.symm⟩⟩
      simp [h0, count_eq_sum]
    | succ t ih =>
      have := hstep t
      rw [count_eq_sum, Finset.sum_range_succ, ← count_eq_sum]
      push_cast
      linarith
  have hM : Real.logb 2 (reach W C m₀ t).card ≤ Real.logb 2 (Fintype.card M) := by
    obtain ⟨w₂₀⟩ := (inferInstance : Nonempty Ω_closed)
    have hne : (reach W C m₀ t).Nonempty :=
      ⟨recordAtF W C m₀ t (fun _ _ => Classical.arbitrary S, w₂₀),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, _, rfl⟩⟩
    exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 hne.card_pos)
      (by exact_mod_cast Finset.card_le_univ _)
  linarith [hP t]


/-! ### 3d. Pure open horizon: direct matching with `HorizonCollapse.horizon_links_count_ge` -/

/-- `ThriftyMerge` stated directly on `inflowWhole (L := Y → S)` (no closed sector). -/
def PureThriftyMerge {Y S M : Type*} [Fintype M]
    (C : FiniteCut (ℤ → (Y → S)) (Y → S) M) (m₀ : M) : Prop :=
  ∀ (k : ℕ) (w w' : ℤ → (Y → S)),
    C.obs (inflowWhole.T^[k + 1] w) = C.obs (inflowWhole.T^[k + 1] w') →
    recordAtF inflowWhole C m₀ (k + 2) w = recordAtF inflowWhole C m₀ (k + 2) w' →
    w k = w' k →
    recordAtF inflowWhole C m₀ (k + 1) w = recordAtF inflowWhole C m₀ (k + 1) w'

/-! ### 3e. Exact finite-`t` equality on a general mixed cut under `ThriftyRecord` -/

/-- **THEOREM** (exact fiber cardinality on a mixed cut). Under `ThriftyRecord`, at every step
`k + 1` and every realized observation `o`, the compatible memories number **exactly**
`|postUpdateMem| · |S| ^ |Y_open|` (in `ℕ`). -/
theorem thrifty_card_compat_eq [Fintype Y_open] [Fintype S] [Fintype M]
    {W_closed : ForwardWhole Ω_closed}
    {C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M} {m₀ : M}
    {obs₂ : Ω_closed → O_closed} (hobs : ∀ w₁ w₂, C.obs (w₁, w₂) = (w₁ 0, obs₂ w₂))
    (hTh : ThriftyRecord W_closed C m₀) (k : ℕ) {o : (Y_open → S) × O_closed} :
    (compatibleMem (prodWhole inflowWhole W_closed) C m₀ (k + 1) o).card =
      (postUpdateMem (prodWhole inflowWhole W_closed) C m₀ (k + 1) o).card *
        Fintype.card S ^ Fintype.card Y_open := by
  set W := prodWhole (inflowWhole (L := Y_open → S)) W_closed
  refine le_antisymm (thriftyMerge_card_le hTh.thriftyMerge k o) ?_
  let A := compatibleMem W C m₀ (k + 1) o
  let B := postUpdateMem W C m₀ (k + 1) o
  -- For each `m' ∈ B`, choose a preimage `m ∈ A` and a trajectory `w` realizing `(m, o)`.
  let g : {m' // m' ∈ B} × (Y_open → S) → {m // m ∈ A} := fun p =>
    let hm := (mem_postUpdateMem W C m₀ (k + 1) o p.1.1).1 p.1.2
    let m := hm.choose
    let hw := (mem_compatibleMem W C m₀ (k + 1) o m).1 hm.choose_spec.1
    let w := hw.choose
    let ws : (ℤ → (Y_open → S)) × Ω_closed := (Function.update w.1 (k : ℤ) p.2, w.2)
    ⟨recordAtF W C m₀ (k + 1) ws, (mem_compatibleMem W C m₀ (k + 1) o _).2 ⟨ws, rfl, by
      have hwo := hw.choose_spec.2
      rw [prodWhole_iterate, hobs, inflow_iterate, zero_add] at hwo ⊢
      have hne : ((k + 1 : ℕ) : ℤ) ≠ (k : ℤ) := by push_cast; omega
      simp only [ws, Function.update_of_ne hne]
      exact hwo⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨m'₁, hm'₁⟩, s₁⟩ ⟨⟨m'₂, hm'₂⟩, s₂⟩ hEq
    have hval : (g (⟨m'₁, hm'₁⟩, s₁)).1 = (g (⟨m'₂, hm'₂⟩, s₂)).1 := congrArg Subtype.val hEq
    -- Extract the witnesses for both sides
    have hm₁_spec := ((mem_postUpdateMem W C m₀ (k + 1) o m'₁).1 hm'₁).choose_spec
    have hm₂_spec := ((mem_postUpdateMem W C m₀ (k + 1) o m'₂).1 hm'₂).choose_spec
    have hw₁_spec := ((mem_compatibleMem W C m₀ (k + 1) o _).1 hm₁_spec.1).choose_spec
    have hw₂_spec := ((mem_compatibleMem W C m₀ (k + 1) o _).1 hm₂_spec.1).choose_spec
    set w₁ := ((mem_compatibleMem W C m₀ (k + 1) o _).1 hm₁_spec.1).choose
    set w₂ := ((mem_compatibleMem W C m₀ (k + 1) o _).1 hm₂_spec.1).choose
    have hobs₁ : C.obs (W.T^[k + 1] (Function.update w₁.1 (k : ℤ) s₁, w₁.2)) = o := by
      have hwo := hw₁_spec.2
      rw [prodWhole_iterate, hobs, inflow_iterate, zero_add] at hwo ⊢
      have hne : ((k + 1 : ℕ) : ℤ) ≠ (k : ℤ) := by push_cast; omega
      simp only [Function.update_of_ne hne]
      exact hwo
    have hobs₂ : C.obs (W.T^[k + 1] (Function.update w₂.1 (k : ℤ) s₂, w₂.2)) = o := by
      have hwo := hw₂_spec.2
      rw [prodWhole_iterate, hobs, inflow_iterate, zero_add] at hwo ⊢
      have hne : ((k + 1 : ℕ) : ℤ) ≠ (k : ℤ) := by push_cast; omega
      simp only [Function.update_of_ne hne]
      exact hwo
    -- First: `m'₁ = m'₂` via `WritesWhenLeaving`
    have hval' : recordAtF W C m₀ (k + 1) (Function.update w₁.1 (k : ℤ) s₁, w₁.2) =
        recordAtF W C m₀ (k + 1) (Function.update w₂.1 (k : ℤ) s₂, w₂.2) := hval
    have hm' : m'₁ = m'₂ := by
      have hL : C.u (recordAtF W C m₀ (k + 1) (Function.update w₁.1 (k : ℤ) s₁, w₁.2)) o = m'₁ := by
        rw [← hobs₁, ← recordAtF_succ', hTh.writesWhenLeaving k w₁.1 w₁.2 s₁, recordAtF_succ',
          hw₁_spec.1, hw₁_spec.2, hm₁_spec.2]
      have hR : C.u (recordAtF W C m₀ (k + 1) (Function.update w₂.1 (k : ℤ) s₂, w₂.2)) o = m'₂ := by
        rw [← hobs₂, ← recordAtF_succ', hTh.writesWhenLeaving k w₂.1 w₂.2 s₂, recordAtF_succ',
          hw₂_spec.1, hw₂_spec.2, hm₂_spec.2]
      rw [← hL, ← hR, hval']
    -- Second: `s₁ = s₂` via `KeepsLatest` at step `k`
    have hs : s₁ = s₂ := by
      rw [recordAtF_succ', recordAtF_succ'] at hval'
      have ho_eq := hTh.keepsLatest _ _ _ _ hval'
      simp only [W, prodWhole_iterate, hobs, inflow_iterate, zero_add,
        Function.update_self] at ho_eq
      exact congrArg Prod.fst ho_eq
    exact Prod.ext (Subtype.ext hm') hs
  have hcard := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun] using hcard

/-- **THEOREM** (exact per-step bits under thrift). Under `ThriftyRecord`, at every step `k + 1`
the bits merged equal **exactly** `|Y_open| · log₂ |S|`. -/
theorem thrifty_stepMergedBits_eq [Fintype Y_open] [Fintype S] [Nonempty S] [Nonempty Ω_closed]
    [Fintype M] {W_closed : ForwardWhole Ω_closed}
    {C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M} {m₀ : M}
    {obs₂ : Ω_closed → O_closed} (hobs : ∀ w₁ w₂, C.obs (w₁, w₂) = (w₁ 0, obs₂ w₂))
    (hTh : ThriftyRecord W_closed C m₀) (k : ℕ) :
    stepMergedBits (prodWhole inflowWhole W_closed) C m₀ (k + 1) =
      Fintype.card Y_open * Real.logb 2 (Fintype.card S) := by
  set W := prodWhole (inflowWhole (L := Y_open → S)) W_closed
  have hat : ∀ o ∈ realizedObs W C (k + 1),
      stepMergedBitsAt W C m₀ (k + 1) o = Fintype.card Y_open * Real.logb 2 (Fintype.card S) := by
    intro o ho
    have hAne := compatibleMem_nonempty_of_mem_realizedObs W C m₀ (k + 1) ho
    have hBne := hAne.image (fun m => C.u m o)
    have hBpos : (0 : ℝ) < (postUpdateMem W C m₀ (k + 1) o).card := Nat.cast_pos.2 hBne.card_pos
    have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) ^ Fintype.card Y_open :=
      pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
    unfold stepMergedBitsAt
    rw [thrifty_card_compat_eq hobs hTh k]
    push_cast
    rw [Real.logb_mul hBpos.ne' hSpos.ne', Real.logb_pow]
    ring
  have hnn : 0 ≤ (Fintype.card Y_open : ℝ) * Real.logb 2 (Fintype.card S) :=
    mul_nonneg (Nat.cast_nonneg _)
      (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))
  refine le_antisymm (stepMergedBits_le_of_forall W C m₀ (k + 1) hnn fun o ho => (hat o ho).le) ?_
  obtain ⟨w₂₀⟩ := (inferInstance : Nonempty Ω_closed)
  let w₀ : (ℤ → (Y_open → S)) × Ω_closed := (fun _ _ => Classical.arbitrary S, w₂₀)
  have ho₀ : C.obs (W.T^[k + 1] w₀) ∈ realizedObs W C (k + 1) := ⟨w₀, rfl⟩
  rw [← hat _ ho₀]
  exact stepMergedBitsAt_le_stepMergedBits W C m₀ (k + 1) ho₀

/-- **THEOREM** (exact cumulative count under thrift). Under `ThriftyRecord`, the count up to step
`t + 1` equals **exactly** `t · (|Y_open| · log₂ |S|)`: number of unclosable cut links times
`log₂ |S|` per step after step `0`, with closable links contributing zero. -/
theorem thrifty_count_eq [Fintype Y_open] [Fintype S] [Nonempty S] [Nonempty Ω_closed] [Fintype M]
    {W_closed : ForwardWhole Ω_closed}
    {C : FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed) M} {m₀ : M}
    {obs₂ : Ω_closed → O_closed} (hobs : ∀ w₁ w₂, C.obs (w₁, w₂) = (w₁ 0, obs₂ w₂))
    (hTh : ThriftyRecord W_closed C m₀) (t : ℕ) :
    (cutCount (prodWhole inflowWhole W_closed) C m₀).count (t + 1) =
      t * (Fintype.card Y_open * Real.logb 2 (Fintype.card S)) := by
  induction t with
  | zero =>
    rw [count_eq_sum, Finset.sum_range_one, stepMergedBits_zero_eq_zero]
    simp
  | succ t ih =>
    rw [count_eq_sum, Finset.sum_range_succ, ← count_eq_sum, ih,
      thrifty_stepMergedBits_eq hobs hTh t]
    push_cast
    ring

/-- **COROLLARY** (single link set `Y` partitioned by unclosable subset `U : Finset Y`).
Under `ThriftyRecord`, the count up to step `t + 1` is `t · (U.card · log₂ |S|)`. -/
theorem thrifty_subset_count_eq {Y S Ω_closed O_closed M : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype S] [Nonempty S] [Nonempty Ω_closed] [Fintype M] (U : Finset Y)
    {W_closed : ForwardWhole Ω_closed}
    {C : FiniteCut ((ℤ → ({y // y ∈ U} → S)) × Ω_closed) (({y // y ∈ U} → S) × O_closed) M}
    {m₀ : M} {obs₂ : Ω_closed → O_closed} (hobs : ∀ w₁ w₂, C.obs (w₁, w₂) = (w₁ 0, obs₂ w₂))
    (hTh : ThriftyRecord W_closed C m₀) (t : ℕ) :
    (cutCount (prodWhole inflowWhole W_closed) C m₀).count (t + 1) =
      t * (U.card * Real.logb 2 (Fintype.card S)) := by
  simpa [Fintype.card_coe] using thrifty_count_eq hobs hTh t

end Thrift

/-! ## §4. Non-vacuity: a satisfying record and two violating records -/

section NonVacuity

/-! ### 4a. Satisfying witness: `descRecord` on unclosable links × `buffer` on closable links -/

/-- The canonical thrifty record on a mixed cut: overwrites the unclosable links once per step and
buffers the closable (two-way) links so they leave no record. -/
def thriftyCut {Y_open S Ω_closed O_closed : Type*} [Fintype Y_open] [Fintype S] [Fintype O_closed]
    (obs₂ : Ω_closed → O_closed) :
    FiniteCut ((ℤ → (Y_open → S)) × Ω_closed) ((Y_open → S) × O_closed)
      ((Y_open → S) × (O_closed × O_closed)) :=
  prodCut (descRecord (fun x : ℤ → (Y_open → S) => x 0)) (buffer obs₂)

/-- **THEOREM** (thrift is non-vacuous: `thriftyCut` satisfies `ThriftyRecord`). For every
involutive (`T^[2] = id`) closable sector `W_closed`, `thriftyCut obs₂` satisfies all three clauses
of `ThriftyRecord`. -/
theorem thriftyCut_is_thrifty {Y_open S Ω_closed O_closed : Type*} [Fintype Y_open] [Fintype S]
    [Fintype O_closed] (W_closed : ForwardWhole Ω_closed) (hW₂ : ∀ w, W_closed.T^[2] w = w)
    (obs₂ : Ω_closed → O_closed) (m₀ : (Y_open → S) × (O_closed × O_closed)) :
    ThriftyRecord W_closed (thriftyCut (Y_open := Y_open) (S := S) obs₂) m₀ where
  keepsLatest := prodCut_keepsLatest (keepsLatest_desc _) (buffer_keepsLatest obs₂)
  thriftyMerge := by
    intro k w w' hobs hrec2 hopen
    rw [thriftyCut, recordAtF_prodCut, recordAtF_prodCut] at hrec2 ⊢
    rw [Prod.mk.injEq] at hrec2 ⊢
    refine ⟨?_, ?_⟩
    · simp only [desc_record_succ, inflow_iterate, zero_add]
      exact hopen
    · rcases k with _ | j
      · have h1 : (recordAtF W_closed (buffer obs₂) m₀.2 2 w.2).1 =
            (recordAtF W_closed (buffer obs₂) m₀.2 2 w'.2).1 := congrArg Prod.fst hrec2.2
        change obs₂ (W_closed.T^[0] w.2) = obs₂ (W_closed.T^[0] w'.2) at h1
        change (m₀.2.2, obs₂ (W_closed.T^[0] w.2)) = (m₀.2.2, obs₂ (W_closed.T^[0] w'.2))
        rw [h1]
      · rw [buffer_record_two, buffer_record_two] at hrec2 ⊢
        have hret : ∀ v : Ω_closed, W_closed.T^[j + 2] v = W_closed.T^[j] v := fun v => by
          rw [Function.iterate_add_apply, hW₂]
        have hfst : obs₂ (W_closed.T^[j + 1] w.2) = obs₂ (W_closed.T^[j + 1] w'.2) :=
          congrArg Prod.fst hrec2.2
        have hsnd : obs₂ (W_closed.T^[j + 2] w.2) = obs₂ (W_closed.T^[j + 2] w'.2) :=
          congrArg Prod.snd hrec2.2
        rw [hret, hret] at hsnd
        exact Prod.ext hsnd hfst
  writesWhenLeaving := by
    intro k w₁ w₂ s
    rw [thriftyCut, recordAtF_prodCut, recordAtF_prodCut]
    refine Prod.ext ?_ rfl
    simp only [desc_record_succ, inflow_iterate, zero_add]
    have hne : ((k + 1 : ℕ) : ℤ) ≠ (k : ℤ) := by push_cast; omega
    exact Function.update_of_ne hne s w₁

/-- **THEOREM** (exact count of `thriftyCut`, verified directly). -/
theorem thriftyCut_count_eq {Y_open S Ω_closed O_closed : Type*} [Fintype Y_open] [Fintype S]
    [Nonempty S] [Nonempty Ω_closed] [Fintype O_closed]
    (W_closed : ForwardWhole Ω_closed) (hW₂ : ∀ w, W_closed.T^[2] w = w)
    (obs₂ : Ω_closed → O_closed) (m₀ : (Y_open → S) × (O_closed × O_closed)) (t : ℕ) :
    (cutCount (prodWhole inflowWhole W_closed)
      (thriftyCut (Y_open := Y_open) (S := S) obs₂) m₀).count (t + 1) =
      t * (Fintype.card Y_open * Real.logb 2 (Fintype.card S)) :=
  thrifty_count_eq (fun _ _ => rfl) (thriftyCut_is_thrifty W_closed hW₂ obs₂ m₀) t

/-! ### 4b. Violating witness 1: overwriting closable (two-way) loops -/

/-- The naive description record on a mixed cut of unclosable (`Y_open`) and two-way swap
(`Y_closed`) links: it overwrites both sectors every step. -/
def naiveCut {Y_open Y_closed S : Type*} [Fintype Y_open] [Fintype Y_closed] [Fintype S] :
    FiniteCut ((ℤ → (Y_open → S)) × ((Y_closed → S) × (Y_closed → S)))
      ((Y_open → S) × (Y_closed → S)) ((Y_open → S) × (Y_closed → S)) :=
  prodCut (descRecord (fun x : ℤ → (Y_open → S) => x 0)) (descRecord Prod.fst)

theorem naiveCut_keepsLatest {Y_open Y_closed S : Type*} [Fintype Y_open] [Fintype Y_closed]
    [Fintype S] : KeepsLatest (naiveCut (Y_open := Y_open) (Y_closed := Y_closed) (S := S)) :=
  prodCut_keepsLatest (keepsLatest_desc _) (keepsLatest_desc _)

/-- On `swapWhole (L := L)`, `descRecord Prod.fst` merges `log₂ |L|` bits at every step `k + 1`. -/
theorem swap_desc_stepMergedBits {L : Type*} [Fintype L] [Nonempty L] (m₀ : L) (k : ℕ) :
    stepMergedBits (swapWhole (L := L)) (descRecord Prod.fst) m₀ (k + 1) =
      Real.logb 2 (Fintype.card L) := by
  have hcompat : ∀ o : L, compatibleMem (swapWhole (L := L)) (descRecord Prod.fst) m₀ (k + 1) o =
      Finset.univ := by
    intro o
    ext m
    simp only [Finset.mem_univ, iff_true]
    rw [mem_compat_desc_succ]
    have hsurj : Function.Surjective ((swapWhole (L := L)).T^[k]) :=
      Function.Surjective.iterate (fun p : L × L => ⟨p.swap, Prod.swap_swap p⟩) k
    obtain ⟨w, hw⟩ := hsurj (m, o)
    refine ⟨w, by rw [hw], ?_⟩
    rw [Function.iterate_succ_apply', hw]
    rfl
  have hat : ∀ o : L, stepMergedBitsAt (swapWhole (L := L)) (descRecord Prod.fst) m₀ (k + 1) o =
      Real.logb 2 (Fintype.card L) := by
    intro o
    have hpost : postUpdateMem (swapWhole (L := L)) (descRecord Prod.fst) m₀ (k + 1) o = {o} := by
      rw [postUpdateMem_eq, hcompat]
      ext m; simp [descRecord, eq_comm]
    unfold stepMergedBitsAt
    rw [hpost, hcompat, Finset.card_singleton, Finset.card_univ]
    simp
  refine le_antisymm (stepMergedBits_le_of_forall _ _ _ _
    (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)) fun o _ => (hat o).le) ?_
  let w₀ : L × L := (Classical.arbitrary L, Classical.arbitrary L)
  rw [← hat ((swapWhole.T^[k + 1] w₀).1)]
  exact stepMergedBitsAt_le_stepMergedBits _ _ _ _ ⟨w₀, rfl⟩

/-- **THEOREM** (`naiveCut` pays for both open and closed links). At every step `k + 1`,
`naiveCut` merges `(|Y_open| + |Y_closed|) · log₂ |S|` bits. -/
theorem naiveCut_stepMergedBits {Y_open Y_closed S : Type*} [Fintype Y_open] [Fintype Y_closed]
    [Fintype S] [Nonempty S] (m₀ : (Y_open → S) × (Y_closed → S)) (k : ℕ) :
    stepMergedBits (prodWhole inflowWhole (swapWhole (L := Y_closed → S)))
      (naiveCut (Y_open := Y_open) (Y_closed := Y_closed) (S := S)) m₀ (k + 1) =
      (Fintype.card Y_open + Fintype.card Y_closed) * Real.logb 2 (Fintype.card S) := by
  rw [naiveCut, stepMergedBits_prodCut]
  have h1 : stepMergedBits (inflowWhole (L := Y_open → S))
      (descRecord (fun x : ℤ → (Y_open → S) => x 0)) m₀.1 (k + 1) =
      Fintype.card Y_open * Real.logb 2 (Fintype.card S) := by
    have := (horizon_desc_heat (L := Y_open → S) ⟨1, 1, one_pos, one_pos⟩ m₀.1 k).1
    rwa [Fintype.card_fun, Nat.cast_pow, Real.logb_pow] at this
  have h2 : stepMergedBits (swapWhole (L := Y_closed → S)) (descRecord Prod.fst) m₀.2 (k + 1) =
      Fintype.card Y_closed * Real.logb 2 (Fintype.card S) := by
    rw [swap_desc_stepMergedBits, Fintype.card_fun, Nat.cast_pow, Real.logb_pow]
  rw [h1, h2]
  ring

/-- **THEOREM** (non-vacuity, violating witness 1: writing closable loops violates thrift).
Whenever there is at least one two-way link (`Nonempty Y_closed`) and `2 ≤ |S|`, `naiveCut` keeps
its latest observation yet strictly exceeds the thrifty count and violates `ThriftyMerge` (and
hence `ThriftyRecord`). -/
theorem naiveCut_violates_thrift {Y_open Y_closed S : Type*} [Fintype Y_open] [Fintype Y_closed]
    [Nonempty Y_closed] [Fintype S] [Nonempty S] (hS : 2 ≤ Fintype.card S)
    (m₀ : (Y_open → S) × (Y_closed → S)) :
    ¬ ThriftyMerge (swapWhole (L := Y_closed → S))
        (naiveCut (Y_open := Y_open) (Y_closed := Y_closed) (S := S)) m₀ ∧
    Fintype.card Y_open * Real.logb 2 (Fintype.card S) <
      stepMergedBits (prodWhole inflowWhole (swapWhole (L := Y_closed → S)))
        (naiveCut (Y_open := Y_open) (Y_closed := Y_closed) (S := S)) m₀ 1 := by
  have hlog : 0 < Real.logb 2 (Fintype.card S) := Real.logb_pos one_lt_two (by exact_mod_cast hS)
  have hY : (0 : ℝ) < Fintype.card Y_closed := Nat.cast_pos.2 Fintype.card_pos
  have hstrict : Fintype.card Y_open * Real.logb 2 (Fintype.card S) <
      stepMergedBits (prodWhole inflowWhole (swapWhole (L := Y_closed → S)))
        (naiveCut (Y_open := Y_open) (Y_closed := Y_closed) (S := S)) m₀ 1 := by
    rw [naiveCut_stepMergedBits]
    nlinarith
  refine ⟨fun hT => ?_, hstrict⟩
  have hle := thriftyMerge_stepMergedBits_le hT 0
  linarith

/-! ### 4c. Violating witness 2: buffering and flushing an unclosable loop (0 closable links) -/

/-- A wasteful record on a single unclosable Boolean link (`Y_open = Unit`, `S = Bool`):
on `false` it shifts `(a, b) ↦ (b, false)` (buffering the previous bit); on `true` it resets to
`(true, true)` (flushing 3 reachable states into 1, merging `log₂ 3 > 1` bits). -/
def flushCut : FiniteCut (ℤ → (Unit → Bool)) (Unit → Bool) (Bool × Bool) where
  obs x := x 0
  u m o := if o () then (true, true) else (m.2, false)

theorem flushCut_keepsLatest : KeepsLatest flushCut := by
  intro m m' o o' h
  funext u
  cases u
  have h2 : (flushCut.u m o).2 = (flushCut.u m' o').2 := congrArg Prod.snd h
  simp only [flushCut] at h2
  cases ho : o () <;> cases ho' : o' () <;> simp [ho, ho'] at h2 ⊢

/-- **THEOREM** (non-vacuity, violating witness 2: re-writing an unclosable loop violates thrift
even with zero closable links). On `inflowWhole (L := Unit → Bool)` (1 unclosable link, `|S| = 2`,
so the thrifty rate is `1 · log₂ 2 = 1`), `flushCut` keeps its latest observation yet merges at
least `log₂ 3 > 1` bits at every step `k + 2`, violating `PureThriftyMerge`. -/
theorem flushCut_violates_thrift (k : ℕ) :
    Real.logb 2 3 ≤ stepMergedBits inflowWhole flushCut (false, false) (k + 2) ∧
    (Fintype.card Unit : ℝ) * Real.logb 2 (Fintype.card Bool) <
      stepMergedBits inflowWhole flushCut (false, false) (k + 2) ∧
    ¬ PureThriftyMerge flushCut (false, false) := by
  let oTrue : Unit → Bool := fun _ => true
  -- Build three trajectories reaching `(false, false)`, `(true, false)`, `(true, true)` at `k + 2`,
  -- all observing `oTrue` at step `k + 2`.
  let wFF : ℤ → (Unit → Bool) := fun r _ => decide (r = (k : ℤ) + 2)
  let wTF : ℤ → (Unit → Bool) := fun r _ => decide (r = (k : ℤ) ∨ r = (k : ℤ) + 2)
  let wTT : ℤ → (Unit → Bool) := fun _ _ => true
  have hrec_step : ∀ (w : ℤ → (Unit → Bool)) (j : ℕ),
      recordAtF inflowWhole flushCut (false, false) (j + 1) w =
        if w (j : ℤ) () then (true, true)
        else ((recordAtF inflowWhole flushCut (false, false) j w).2, false) := by
    intro w j
    change flushCut.u (recordAtF inflowWhole flushCut (false, false) j w)
      (flushCut.obs (inflowWhole.T^[j] w)) = _
    simp [flushCut, inflow_iterate]
  have hTT_val : ∀ j : ℕ, recordAtF inflowWhole flushCut (false, false) (j + 1) wTT =
      (true, true) := fun j => by
    rw [hrec_step]; simp [wTT]
  have hFF_snd : ∀ j : ℕ, j ≤ k + 1 →
      (recordAtF inflowWhole flushCut (false, false) j wFF).2 = false := by
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      rw [hrec_step]
      have hw : wFF (j : ℤ) () = false := decide_eq_false (by omega)
      simp [hw]
  have hFF_val : recordAtF inflowWhole flushCut (false, false) (k + 2) wFF = (false, false) := by
    rw [hrec_step (j := k + 1)]
    have hw : wFF ((k + 1 : ℕ) : ℤ) () = false := decide_eq_false (by omega)
    rw [hw]
    simp [hFF_snd (k + 1) le_rfl]
  have hTF_val : recordAtF inflowWhole flushCut (false, false) (k + 2) wTF = (true, false) := by
    rw [hrec_step (j := k + 1)]
    have hw1 : wTF ((k + 1 : ℕ) : ℤ) () = false := decide_eq_false (by omega)
    have hprev : recordAtF inflowWhole flushCut (false, false) (k + 1) wTF = (true, true) := by
      rw [hrec_step (j := k)]
      have hw0 : wTF (k : ℤ) () = true := decide_eq_true (Or.inl rfl)
      rw [hw0]
      rfl
    rw [hw1]
    simp [hprev]
  have hobs_FF : flushCut.obs (inflowWhole.T^[k + 2] wFF) = oTrue := by
    funext u; cases u
    change (inflowWhole.T^[k + 2] wFF) 0 () = true
    rw [inflow_iterate, zero_add]
    exact decide_eq_true (by push_cast; ring)
  have hobs_TF : flushCut.obs (inflowWhole.T^[k + 2] wTF) = oTrue := by
    funext u; cases u
    change (inflowWhole.T^[k + 2] wTF) 0 () = true
    rw [inflow_iterate, zero_add]
    exact decide_eq_true (Or.inr (by push_cast; ring))
  have hobs_TT : flushCut.obs (inflowWhole.T^[k + 2] wTT) = oTrue := by
    funext u; cases u
    change (inflowWhole.T^[k + 2] wTT) 0 () = true
    rw [inflow_iterate]
  have hsub : ({(false, false), (true, false), (true, true)} : Finset (Bool × Bool)) ⊆
      compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue := by
    intro m hm
    rw [mem_compatibleMem]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨wFF, hFF_val, hobs_FF⟩
    · exact ⟨wTF, hTF_val, hobs_TF⟩
    · exact ⟨wTT, hTT_val (k + 1), hobs_TT⟩
  have hcard3 : 3 ≤ (compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue).card := by
    have h3 : ({(false, false), (true, false), (true, true)} : Finset (Bool × Bool)).card = 3 := by
      decide
    exact h3 ▸ Finset.card_le_card hsub
  have hpost1 : postUpdateMem inflowWhole flushCut (false, false) (k + 2) oTrue = {(true, true)} := by
    ext m
    rw [mem_postUpdateMem, Finset.mem_singleton]
    constructor
    · rintro ⟨a, _, rfl⟩; simp [flushCut, oTrue]
    · rintro rfl
      refine ⟨(true, true), hsub (by simp), ?_⟩
      simp [flushCut, oTrue]
  have hge3 : Real.logb 2 3 ≤ stepMergedBits inflowWhole flushCut (false, false) (k + 2) := by
    have hreal : oTrue ∈ realizedObs inflowWhole flushCut (k + 2) := ⟨wTT, hobs_TT⟩
    refine le_trans ?_ (stepMergedBitsAt_le_stepMergedBits inflowWhole flushCut (false, false)
      (k + 2) hreal)
    unfold stepMergedBitsAt
    rw [hpost1, Finset.card_singleton, Nat.cast_one, Real.logb_one, sub_zero]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hcard3)
  have hgt1 : (Fintype.card Unit : ℝ) * Real.logb 2 (Fintype.card Bool) < Real.logb 2 3 := by
    simp only [Fintype.card_unique, Nat.cast_one, one_mul, Fintype.card_bool, Nat.cast_ofNat]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  refine ⟨hge3, hgt1.trans_le hge3, fun hT => ?_⟩
  have hcard_le : (compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue).card ≤
      (postUpdateMem inflowWhole flushCut (false, false) (k + 2) oTrue).card * 2 := by
    let A := compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue
    let B := postUpdateMem inflowWhole flushCut (false, false) (k + 2) oTrue
    let f : {m // m ∈ A} → {m' // m' ∈ B} × (Unit → Bool) := fun x =>
      let w := ((mem_compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue x.1).1
        x.2).choose
      (⟨flushCut.u x.1 oTrue,
        (mem_postUpdateMem inflowWhole flushCut (false, false) (k + 2) oTrue _).2
          ⟨x.1, x.2, rfl⟩⟩, w (k + 1 : ℕ))
    have hf : Function.Injective f := by
      intro x y hxy
      have h1 : flushCut.u x.1 oTrue = flushCut.u y.1 oTrue := congrArg (fun p => p.1.1) hxy
      have h2 := congrArg Prod.snd hxy
      set wx := ((mem_compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue x.1).1
        x.2).choose
      set wy := ((mem_compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue y.1).1
        y.2).choose
      have hwx := ((mem_compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue x.1).1
        x.2).choose_spec
      have hwy := ((mem_compatibleMem inflowWhole flushCut (false, false) (k + 2) oTrue y.1).1
        y.2).choose_spec
      have hrec2 : recordAtF inflowWhole flushCut (false, false) (k + 3) wx =
          recordAtF inflowWhole flushCut (false, false) (k + 3) wy := by
        change flushCut.u (recordAtF inflowWhole flushCut (false, false) (k + 2) wx)
            (flushCut.obs (inflowWhole.T^[k + 2] wx)) =
          flushCut.u (recordAtF inflowWhole flushCut (false, false) (k + 2) wy)
            (flushCut.obs (inflowWhole.T^[k + 2] wy))
        rw [hwx.1, hwx.2, hwy.1, hwy.2, h1]
      have hrec1 := hT (k + 1) wx wy (hwx.2.trans hwy.2.symm) hrec2 h2
      rw [hwx.1, hwy.1] at hrec1
      exact Subtype.ext hrec1
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun] using
      Fintype.card_le_of_injective f hf
  rw [hpost1, Finset.card_singleton, one_mul] at hcard_le
  omega

end NonVacuity

#print axioms Unification.RecordDimension.Count.cutCount_prodWhole
#print axioms Unification.RecordDimension.Count.twoWay_link_contributes_zero
#print axioms Unification.RecordDimension.Count.twoWay_only_count_zero
#print axioms Unification.RecordDimension.Count.oneStep_vs_twoStep_loop
#print axioms Unification.RecordDimension.Count.thriftyMerge_card_le
#print axioms Unification.RecordDimension.Count.thriftyMerge_stepMergedBits_le
#print axioms Unification.RecordDimension.Count.thriftyMerge_count_le
#print axioms Unification.RecordDimension.Count.mixed_horizon_links_count_ge
#print axioms Unification.RecordDimension.Count.thrifty_card_compat_eq
#print axioms Unification.RecordDimension.Count.thrifty_stepMergedBits_eq
#print axioms Unification.RecordDimension.Count.thrifty_count_eq
#print axioms Unification.RecordDimension.Count.thrifty_subset_count_eq
#print axioms Unification.RecordDimension.Count.thriftyCut_is_thrifty
#print axioms Unification.RecordDimension.Count.thriftyCut_count_eq
#print axioms Unification.RecordDimension.Count.naiveCut_stepMergedBits
#print axioms Unification.RecordDimension.Count.naiveCut_violates_thrift
#print axioms Unification.RecordDimension.Count.flushCut_keepsLatest
#print axioms Unification.RecordDimension.Count.flushCut_violates_thrift
