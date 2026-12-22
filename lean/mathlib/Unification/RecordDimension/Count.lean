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

end Product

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


end Thrift

end

end Unification.RecordDimension.Count

#print axioms Unification.RecordDimension.Count.thrifty_count_eq
