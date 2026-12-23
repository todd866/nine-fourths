import Unification.TimeFromCancellation
import Unification.CodesFromCollisions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The merging record: registrations made when content is left in the whole

A registration is a collapse: it identifies histories that were distinct
(`RegistrationCore.tick_iff_collapse`). A record of the bilinear job is a readout `f` that sends
the `n ^ 3` index triples (the histories) onto cells (the record's entries). The registrations
made are the cells written, `registrations f`. Each cell merges its fibre, the collision class of
histories it does not separate. What the readout does not separate stays in the reversible whole.

## Status of each statement

* **THEOREM** (Lean, standard axioms only): every `theorem` below.
* **NAMED HYPOTHESIS**: the structures `MergingRegistrar`, `HistoryReadout` (the physical model of
  a merge: a Second-Law process from the uniform distribution on a class to a point, or on all
  histories to the written cells) and `LedgerIsMergingRecord` (the cascade ledger's cells and job
  are the record's cells and histories). Each enters as an explicit argument.
* **READING**: `docs/MERGING_RECORD.md`. Readings are not theorems.

## The unregistered content

`unregisteredBits f = log₂ (#histories) − log₂ (#cells written)` is the merged-bits quantity of
the core, `TimeFromReversibleWhole.stepMergedBitsAt` (`log₂ |compatible memories| −
log₂ |their image|`), at the readout step of the readout cut: `readout_mergedBits_eq` proves the
equality. `fibreBits f = ∑ c, log₂ |fibre c|` is the same quantity summed over the cells, one
merge per registration. Under a uniform cover of class size `T`, `unregisteredBits = log₂ T` (one
history) and `fibreBits = r · log₂ T` (the record of the whole job).

## Contents

1. *Readouts* (`fibre`, `written`, `registrations`, `unregisteredBits`, `fibreBits`).
2. *The readout cut and the limit theorem.* A cut of a reversible whole that loads a history and
   applies the readout. Its count is zero at every label iff the readout is injective; a readout
   that merges ticks at the readout step (`readout_tick_of_merge`, `readoutCount_zero_iff`), and
   the tick is exactly `unregisteredBits f` merged bits (`readout_elapsed_eq`).
   `full_registration_iff`: `registrations = n ^ 3` ⇔ singleton fibres ⇔ no unregistered bits ⇔
   no merged bits ⇔ the whole gives the record no tick. `separated_record_needs_clock`.
3. *The general count* (`cellOf`, `fibre_cellOf`, `meanCount_is_mean_class_size`). Under
   `UniformCover`, `TimeFromCancellation.meanCount` ends at the class size `T`; the registrations
   made are the `r` cells; `r · T = n ^ 3`; at `r = n ^ ω`, `T = n ^ (3 − ω)`.
4. *Heat* (`mergeHeat_ge`, `historyHeat_ge`, `writeHeat_ge`, the ratio theorems).
5. *Interpolation* (`cellsAt`, `classAt`, `bitsAt`, `mergeHeatAt`; three exact readouts
   `separateReadout`, `productReadout`, `totalReadout`; coarsening monotonicity; the ledger).
-/

set_option linter.unusedSectionVars false

namespace Unification.MergingRecord

open Unification.NineFourthsTime Unification.RegistrationCore Unification.TimeFromCancellation
open Unification.Landauer Unification.TimeFromReversibleWhole Unification.MeshBridge
open Filter Asymptotics
open scoped BigOperators Topology

/-! ## §1 Readouts -/

section Readout

variable {H κ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ]

/-- The fibre of cell `c`: the histories the readout `f` sends to `c`. Writing `c` merges them
into one entry; it is the collision class of `c`. -/
def fibre (f : H → κ) (c : κ) : Finset H := Finset.univ.filter (fun x => f x = c)

/-- The cells the readout writes: its image. -/
def written (f : H → κ) : Finset κ := Finset.univ.image f

/-- **Registrations made**: the number of cells written. One registration per record entry. -/
def registrations (f : H → κ) : ℕ := (written f).card

/-- **Unregistered bits**: `log₂ (#histories) − log₂ (#cells written)`, what the readout does not
separate. It is the core's merged bits at the readout step (`readout_mergedBits_eq`). -/
noncomputable def unregisteredBits (f : H → κ) : ℝ :=
  Real.logb 2 (Fintype.card H : ℝ) - Real.logb 2 (registrations f : ℝ)

/-- **Merged bits of the whole record**: `∑ c, log₂ |fibre c|`, one merge for each registration.
Empty fibres contribute `log₂ 0 = 0`. -/
noncomputable def fibreBits (f : H → κ) : ℝ := ∑ c, Real.logb 2 ((fibre f c).card : ℝ)

theorem mem_fibre {f : H → κ} {c : κ} {x : H} : x ∈ fibre f c ↔ f x = c := by
  simp [fibre]

theorem mem_written_iff {f : H → κ} {c : κ} : c ∈ written f ↔ (fibre f c).Nonempty := by
  simp [written, fibre, Finset.Nonempty]

theorem fibre_eq_empty_of_not_mem {f : H → κ} {c : κ} (hc : c ∉ written f) : fibre f c = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, ← mem_written_iff]
  exact hc

/-- The fibre is the collision class of `CodesFromCollisions`, with the readout as the cut. -/
theorem fibre_eq_collisionClass (f : H → κ) (c : κ) :
    fibre f c = CodesFromCollisions.collisionClass f c := rfl

/-- The cells written are the code image of `CodesFromCollisions`. -/
theorem written_eq_codeImage (f : H → κ) : written f = CodesFromCollisions.codeImage f := rfl

/-- The fibres partition the histories. -/
theorem sum_fibre_card (f : H → κ) : ∑ c, (fibre f c).card = Fintype.card H := by
  rw [← Finset.card_univ (α := H), Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rfl

/-- The fibres of the written cells partition the histories. -/
theorem sum_written_fibre_card (f : H → κ) :
    ∑ c ∈ written f, (fibre f c).card = Fintype.card H := by
  rw [← sum_fibre_card f]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  rw [fibre_eq_empty_of_not_mem hc, Finset.card_empty]

theorem registrations_le_card (f : H → κ) : registrations f ≤ Fintype.card H :=
  Finset.card_image_le.trans (le_of_eq Finset.card_univ)

theorem registrations_pos [Nonempty H] (f : H → κ) : 0 < registrations f :=
  Finset.card_pos.mpr (Finset.univ_nonempty.image f)

/-- Every history registered separately exactly when the readout is injective. -/
theorem registrations_eq_card_iff (f : H → κ) :
    registrations f = Fintype.card H ↔ Function.Injective f := by
  rw [registrations, written, ← Finset.card_univ (α := H), Finset.card_image_iff,
    Finset.coe_univ, Set.injOn_univ]

/-- Singleton (or empty) fibres exactly when the readout is injective. -/
theorem fibre_card_le_one_iff (f : H → κ) :
    (∀ c, (fibre f c).card ≤ 1) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    exact Finset.card_le_one.mp (h (f y)) x (mem_fibre.mpr hxy) y (mem_fibre.mpr rfl)
  · intro hf c
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hf ((mem_fibre.mp ha).trans (mem_fibre.mp hb).symm)

theorem unregisteredBits_nonneg [Nonempty H] (f : H → κ) : 0 ≤ unregisteredBits f :=
  sub_nonneg.mpr (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast registrations_pos f)
    (by exact_mod_cast registrations_le_card f))

/-- No unregistered bits exactly when the readout is injective. -/
theorem unregisteredBits_eq_zero_iff [Nonempty H] (f : H → κ) :
    unregisteredBits f = 0 ↔ Function.Injective f := by
  rw [← registrations_eq_card_iff, unregisteredBits, sub_eq_zero]
  constructor
  · intro h
    have hc : (Fintype.card H : ℝ) ∈ Set.Ioi 0 :=
      Set.mem_Ioi.mpr (by exact_mod_cast Fintype.card_pos)
    have hr : (registrations f : ℝ) ∈ Set.Ioi 0 :=
      Set.mem_Ioi.mpr (by exact_mod_cast registrations_pos f)
    have := Real.logb_injOn_pos one_lt_two hc hr h
    exact_mod_cast this.symm
  · intro h
    rw [h]

theorem logb_two_natCast_nonneg (k : ℕ) : 0 ≤ Real.logb 2 (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hk)

theorem logb_two_natCast_eq_zero_iff (k : ℕ) : Real.logb 2 (k : ℝ) = 0 ↔ k ≤ 1 := by
  rw [Real.logb_eq_zero]
  constructor
  · rintro (h | h | h | h | h | h)
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · have : k = 0 := by exact_mod_cast h
      omega
    · have : k = 1 := by exact_mod_cast h
      omega
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  · intro h
    interval_cases k <;> simp

theorem fibreBits_nonneg (f : H → κ) : 0 ≤ fibreBits f :=
  Finset.sum_nonneg fun _ _ => logb_two_natCast_nonneg _

/-- No merged bits in the record exactly when the readout is injective. -/
theorem fibreBits_eq_zero_iff (f : H → κ) : fibreBits f = 0 ↔ Function.Injective f := by
  rw [fibreBits, Finset.sum_eq_zero_iff_of_nonneg (fun c _ => logb_two_natCast_nonneg _),
    ← fibre_card_le_one_iff]
  simp only [Finset.mem_univ, true_implies, logb_two_natCast_eq_zero_iff]

theorem fibreBits_eq_sum_written (f : H → κ) :
    fibreBits f = ∑ c ∈ written f, Real.logb 2 ((fibre f c).card : ℝ) := by
  rw [fibreBits]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  rw [fibre_eq_empty_of_not_mem hc]
  simp

/-- **Uniform classes: `r · T` histories.** If every written cell merges `T` histories, the
histories number `registrations · T`. -/
theorem card_eq_registrations_mul {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) :
    Fintype.card H = registrations f * T := by
  rw [← sum_written_fibre_card f, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul]
  rfl

/-- Uniform classes: `r · (T − 1)` histories lose an entry of their own, `T − 1` per
registration. -/
theorem card_sub_registrations_uniform {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) :
    Fintype.card H - registrations f = registrations f * (T - 1) := by
  rw [card_eq_registrations_mul hT, Nat.mul_sub_one]

/-- Uniform classes: the record merges `r · log₂ T` bits. -/
theorem fibreBits_uniform {f : H → κ} {T : ℕ} (hT : ∀ c ∈ written f, (fibre f c).card = T) :
    fibreBits f = registrations f * Real.logb 2 (T : ℝ) := by
  rw [fibreBits_eq_sum_written, Finset.sum_congr rfl (fun c hc => by rw [hT c hc]),
    Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Uniform classes: one history leaves `log₂ T` bits in the whole. -/
theorem unregisteredBits_uniform [Nonempty H] {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) : unregisteredBits f = Real.logb 2 (T : ℝ) := by
  have hcard := card_eq_registrations_mul hT
  have hr : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · have : Fintype.card H = 0 := by rw [hcard, h, mul_zero]
      exact absurd this Fintype.card_ne_zero
    · exact h
  have hT' : (0 : ℝ) < T := by exact_mod_cast hTpos
  rw [unregisteredBits, hcard, Nat.cast_mul, Real.logb_mul hr.ne' hT'.ne']
  ring

/-- **Coarsening merges more.** A readout that factors through another writes no more cells. -/
theorem registrations_comp_le {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (g : H → κ)
    (φ : κ → κ') : registrations (φ ∘ g) ≤ registrations g := by
  rw [registrations, registrations, written, written, ← Finset.image_image]
  exact Finset.card_image_le

/-- Coarsening leaves at least as many bits in the whole. -/
theorem unregisteredBits_comp_ge [Nonempty H] {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (g : H → κ) (φ : κ → κ') : unregisteredBits g ≤ unregisteredBits (φ ∘ g) := by
  unfold unregisteredBits
  have h := Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast registrations_pos (φ ∘ g))
    (by exact_mod_cast registrations_comp_le g φ : ((registrations (φ ∘ g) : ℕ) : ℝ) ≤
      registrations g)
  linarith

/-- Coarsening keeps every merge: if `g` merges two histories, so does `φ ∘ g`. -/
theorem not_injective_comp {κ' : Type*} (g : H → κ) (φ : κ → κ')
    (hg : ¬ Function.Injective g) : ¬ Function.Injective (φ ∘ g) :=
  fun h => hg (Function.Injective.of_comp h)

end Readout

/-! ## §2 The readout cut and the limit theorem -/

section ReadoutCut

variable {H κ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ]

/-- The whole of the readout: a history `x` with a phase bit that flips at every step. It is
reversible and leaves no state fixed. -/
def phaseWhole (H : Type*) : ReversibleWhole (H × Bool) where
  T :=
    { toFun := fun p => (p.1, !p.2)
      invFun := fun p => (p.1, !p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

theorem phaseWhole_moves (p : H × Bool) : (phaseWhole H).T p ≠ p := by
  obtain ⟨x, b⟩ := p
  cases b <;> simp [phaseWhole]

/-- The cut observes the history in phase `false` and nothing in phase `true`. -/
def phaseObs (p : H × Bool) : Option H := bif p.2 then none else some p.1

/-- The cut's memory: blank, a loaded history, or a record cell. -/
abbrev Mem (H κ : Type*) := Option (H ⊕ κ)

/-- Loading history `x` into memory: the transposition of blank and `x`, a bijection. -/
def load (x : H) : Mem H κ → Mem H κ := Equiv.swap none (some (Sum.inl x))

open Classical in
/-- The readout step: a loaded history `x` becomes the record entry `f x`. On cells it sends
`f x` back to a chosen preimage, so it is a bijection when `f` is injective. -/
noncomputable def readoutMap (f : H → κ) : Mem H κ → Mem H κ
  | none => none
  | some (Sum.inl x) => some (Sum.inr (f x))
  | some (Sum.inr c) => if h : ∃ x, f x = c then some (Sum.inl h.choose) else some (Sum.inr c)

/-- **The readout cut.** Observing `some x`, it loads `x`; observing nothing, it applies the
readout. -/
noncomputable def readoutCut (f : H → κ) : FiniteCut (H × Bool) (Option H) (Mem H κ) where
  obs := phaseObs
  u m o := o.elim (readoutMap f m) (fun x => load x m)

/-- The count the readout cut keeps, from blank memory. -/
noncomputable def readoutCount (f : H → κ) : TickCount ℕ :=
  cutCount ⟨(phaseWhole H).T⟩ (readoutCut f) none

theorem readoutMap_injective {f : H → κ} (hf : Function.Injective f) :
    Function.Injective (readoutMap f) := by
  intro a b h
  rcases a with _ | (x | c) <;> rcases b with _ | (y | d) <;> simp only [readoutMap] at h
  · rfl
  · simp at h
  · split_ifs at h
  · simp at h
  · simp only [Option.some.injEq, Sum.inr.injEq] at h
    rw [hf h]
  · split_ifs at h with hd
    · simp at h
    · simp only [Option.some.injEq, Sum.inr.injEq] at h
      exact absurd ⟨x, h⟩ hd
  · split_ifs at h
  · split_ifs at h with hc
    · simp at h
    · simp only [Option.some.injEq, Sum.inr.injEq] at h
      exact absurd ⟨y, h.symm⟩ hc
  · split_ifs at h with hc hd hd
    · simp only [Option.some.injEq, Sum.inl.injEq] at h
      rw [← hc.choose_spec, ← hd.choose_spec, h]
    · simp at h
    · simp at h
    · simp only [Option.some.injEq, Sum.inr.injEq] at h
      rw [h]

/-- With an injective readout every update slice of the cut is injective. -/
theorem readoutCut_sliceInjective {f : H → κ} (hf : Function.Injective f) :
    ∀ o : Option H, Function.Injective (fun m => (readoutCut f).u m o) := by
  intro o
  cases o with
  | none => exact readoutMap_injective hf
  | some x => exact (Equiv.swap _ _).injective

theorem recordAtF_one_false (f : H → κ) (x : H) :
    recordAtF ⟨(phaseWhole H).T⟩ (readoutCut f) none 1 (x, false) = some (Sum.inl x) := by
  simp [recordAtF, foldHistory, historyF, readoutCut, phaseObs, load]

theorem recordAtF_one_true (f : H → κ) (x : H) :
    recordAtF ⟨(phaseWhole H).T⟩ (readoutCut f) none 1 (x, true) = none := by
  simp [recordAtF, foldHistory, historyF, readoutCut, phaseObs, readoutMap]

/-- At the readout step the compatible memories, given no observation, are the loaded
histories: one memory state per history. -/
theorem compatibleMem_one_none (f : H → κ) :
    compatibleMem ⟨(phaseWhole H).T⟩ (readoutCut f) none 1 none =
      Finset.univ.image (fun x : H => (some (Sum.inl x) : Mem H κ)) := by
  ext m
  rw [mem_compatibleMem]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, b⟩, hrec, hobs⟩
    cases b
    · exact ⟨x, by rw [← hrec, recordAtF_one_false]⟩
    · simp [readoutCut, phaseObs, phaseWhole] at hobs
  · rintro ⟨x, rfl⟩
    exact ⟨(x, false), recordAtF_one_false f x, by simp [readoutCut, phaseObs, phaseWhole]⟩

/-- **The unregistered bits are the merged bits of the readout step.** The core's
`stepMergedBitsAt` at step `1`, given no observation, is `unregisteredBits f`. -/
theorem readout_mergedBits_eq (f : H → κ) :
    stepMergedBitsAt ⟨(phaseWhole H).T⟩ (readoutCut f) none 1 none = unregisteredBits f := by
  classical
  have hinj : Function.Injective (fun x : H => (some (Sum.inl x) : Mem H κ)) :=
    fun a b h => by simpa using h
  have hinj' : Function.Injective (fun c : κ => (some (Sum.inr c) : Mem H κ)) :=
    fun a b h => by simpa using h
  have hcomp : (compatibleMem ⟨(phaseWhole H).T⟩ (readoutCut f) none 1 none).card =
      Fintype.card H := by
    rw [compatibleMem_one_none, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hpost : (postUpdateMem ⟨(phaseWhole H).T⟩ (readoutCut f) none 1 none).card =
      registrations f := by
    have : postUpdateMem ⟨(phaseWhole H).T⟩ (readoutCut f) none 1 none =
        (written f).image (fun c : κ => (some (Sum.inr c) : Mem H κ)) := by
      unfold postUpdateMem
      rw [compatibleMem_one_none]
      ext m
      simp [written, readoutCut, readoutMap]
    rw [this, Finset.card_image_of_injective _ hinj']
    rfl
  unfold stepMergedBitsAt unregisteredBits
  rw [hcomp, hpost]

/-- **A merge is a tick of the whole.** If the readout identifies two distinct histories, the
readout cut's count advances at the readout step (`tick_iff_collapse`). -/
theorem readout_tick_of_merge {f : H → κ} {x y : H} (hxy : x ≠ y) (hf : f x = f y) :
    0 < (readoutCount f).elapsed 1 2 := by
  refine (tick_iff_collapse ⟨(phaseWhole H).T⟩ (readoutCut f) none 1).mpr ⟨none, ⟨(x, false),
    by simp [readoutCut, phaseObs, phaseWhole]⟩, ?_⟩
  intro hinj
  rw [compatibleMem_one_none] at hinj
  have hx : (some (Sum.inl x) : Mem H κ) ∈
      ((Finset.univ.image (fun x : H => (some (Sum.inl x) : Mem H κ)) : Finset _) : Set _) := by
    simp
  have hy : (some (Sum.inl y) : Mem H κ) ∈
      ((Finset.univ.image (fun x : H => (some (Sum.inl x) : Mem H κ)) : Finset _) : Set _) := by
    simp
  have := hinj hx hy (by simp [readoutCut, readoutMap, hf])
  exact hxy (by simpa using this)

/-- **The whole's tick at the readout step is the unregistered bits.** The readout cut's count
advances from label `1` to label `2` by exactly `unregisteredBits f`; for uniform classes of size
`T` that is `log₂ T` (`unregisteredBits_uniform`). -/
theorem readout_elapsed_eq [Nonempty H] (f : H → κ) :
    (readoutCount f).elapsed 1 2 = unregisteredBits f := by
  have hel : (readoutCount f).elapsed 1 (1 + 1) =
      stepMergedBits ⟨(phaseWhole H).T⟩ (readoutCut f) none 1 := by
    simp only [TickCount.elapsed, readoutCount, cutCount, updateCutTime_succ]
    ring
  rw [show (2 : ℕ) = 1 + 1 from rfl, hel]
  apply le_antisymm
  · apply stepMergedBits_le_of_forall _ _ _ _ (unregisteredBits_nonneg f)
    intro o _
    cases o with
    | none => rw [readout_mergedBits_eq]
    | some x =>
      rw [(stepMergedBitsAt_eq_zero_iff_injOn _ _ _ _ _).mpr
        ((Equiv.swap _ _).injective.injOn)]
      exact unregisteredBits_nonneg f
  · rw [← readout_mergedBits_eq]
    exact stepMergedBitsAt_le_stepMergedBits _ _ _ _
      ⟨(Classical.arbitrary H, false), by simp [readoutCut, phaseObs, phaseWhole]⟩

/-- **The readout cut makes no time iff the readout merges nothing.** Its count is zero at every
label exactly when `f` is injective: with `f` injective this is `change_without_time`; otherwise
`readout_tick_of_merge` gives a tick. -/
theorem readoutCount_zero_iff (f : H → κ) :
    (∀ t, (readoutCount f).count t = 0) ↔ Function.Injective f := by
  constructor
  · intro h0
    by_contra hf
    obtain ⟨x, y, hxy, hne⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
      by_contra hc
      push Not at hc
      exact hf fun a b hab => hc a b hab
    have := readout_tick_of_merge hne hxy
    simp [TickCount.elapsed, h0] at this
  · intro hf
    exact (change_without_time (phaseWhole H) phaseWhole_moves (readoutCut f)
      (readoutCut_sliceInjective hf) none).2

/-- **THE LIMIT THEOREM.** For a readout of the `n ^ 3` histories of the bilinear job
(`n ≥ 1`), each of the following holds exactly when the readout is injective:
`registrations f = n ^ 3`; every fibre has at most one history; no unregistered bits; no merged
bits; the readout cut's count is zero at every label. So the record makes all `n ^ 3`
registrations exactly when it leaves nothing in the whole, and then the whole gives it no
tick. -/
theorem full_registration_iff {n : ℕ} (hn : 0 < n) (f : Triple n → κ) :
    (registrations f = n ^ 3 ↔ Function.Injective f) ∧
      ((∀ c, (fibre f c).card ≤ 1) ↔ Function.Injective f) ∧
      (unregisteredBits f = 0 ↔ Function.Injective f) ∧
      (fibreBits f = 0 ↔ Function.Injective f) ∧
      ((∀ t, (readoutCount f).count t = 0) ↔ Function.Injective f) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, fibre_card_le_one_iff f, unregisteredBits_eq_zero_iff f, fibreBits_eq_zero_iff f,
    readoutCount_zero_iff f⟩
  rw [← card_triple n]
  exact registrations_eq_card_iff f

/-- **A fully separated record takes its ticks from a clock.** Let the readout be injective
(`n ≥ 1`). It makes `n ^ 3` registrations, the readout cut never ticks, and no count that
reaches `n ^ 3` at some label is the readout cut's count. A clocked layout that orders the
`n ^ 3` writes has at least `n ^ 3` slots (`ClockedLayout.work_le`), and its heat floor is
`clocked_heat_ge`. -/
theorem separated_record_needs_clock {n : ℕ} (hn : 0 < n) {f : Triple n → κ}
    (hf : Function.Injective f) :
    registrations f = n ^ 3 ∧ (∀ k, ¬ 0 < (readoutCount f).elapsed k (k + 1)) ∧
      (∀ G : TickCount ℕ, (∃ k, G.count k = ((n ^ 3 : ℕ) : ℝ)) →
        ∃ k, G.count k ≠ (readoutCount f).count k) ∧
      (∀ {V T : ℕ}, ClockedLayout n V T → n ^ 3 ≤ V * T) := by
  have h0 := (readoutCount_zero_iff f).mpr hf
  refine ⟨(full_registration_iff hn f).1.mpr hf, fun k => ?_, fun G ⟨k, hk⟩ => ⟨k, ?_⟩,
    fun L => L.work_le⟩
  · simp [TickCount.elapsed, h0]
  · rw [hk, h0]
    have : 0 < n ^ 3 := pow_pos hn 3
    exact_mod_cast this.ne'

end ReadoutCut

/-! ## §3 The general count: ticks per cell is the size of the collision class -/

section GeneralCount

variable {S : Type*} [Semiring S] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The readout of a decomposition in which each triple lies in exactly one term: a triple is
registered in the cell of its term. -/
noncomputable def cellOf (D : Decomp S n ι) (once : ∀ x, ∃! t, Covers D t x) : Triple n → ι :=
  fun x => (once x).exists.choose

/-- **The fibre of a cell is its covered set.** The histories merged into cell `t` are the
triples term `t` covers. -/
theorem fibre_cellOf (D : Decomp S n ι) (once : ∀ x, ∃! t, Covers D t x) (t : ι) :
    fibre (cellOf D once) t = covSet D t := by
  ext x
  rw [mem_fibre]
  simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    exact (once x).exists.choose_spec
  · intro h
    exact (once x).unique (once x).exists.choose_spec h

/-- **What `cellCount` counts.** Once every triple is registered, a cell's count is the size of
its collision class: the number of histories merged into its one entry. -/
theorem cellCount_final_eq_class (D : Decomp S n ι) (once : ∀ x, ∃! t, Covers D t x)
    (order : Triple n → ℕ) {k : ℕ} (hk : ∀ x, order x < k) (t : ι) :
    (cellCount D order t).count k = (fibre (cellOf D once) t).card := by
  rw [cellCount_final D order t hk, fibre_cellOf]

/-- The registrations made never exceed the number of cells. -/
theorem registrations_cellOf_le (D : Decomp S n ι) (once : ∀ x, ∃! t, Covers D t x) :
    registrations (cellOf D once) ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- Under `UniformCover` with `T > 0`, every cell is written: `r` registrations. -/
theorem registrations_of_uniform {D : Decomp S n ι} {T : ℕ} (hU : UniformCover D T)
    (hT : 0 < T) : registrations (cellOf D hU.once) = Fintype.card ι := by
  rw [registrations, ← Finset.card_univ]
  congr 1
  ext c
  simp only [Finset.mem_univ, iff_true]
  rw [mem_written_iff, ← Finset.card_pos, fibre_cellOf, hU.fibre c]
  exact hT

/-- **The general count.** Let the whole of a `CancellationJob` be a uniform cover with class
size `T` (`n ≥ 1`). Then the mean count `TimeFromCancellation.meanCount` ends at `T`, every
cell's collision class has `T` histories, the registrations made are the `r = wholeCost` cells,
and `T · r = n ^ 3`. So `meanCount` counts the histories each registration merges, not separate
writes; the writes number `r`. -/
theorem meanCount_is_mean_class_size {R S' : Type*} [Ring R] [Nontrivial R] [Semiring S']
    {κ' : Type*} [Fintype κ'] (J : CancellationJob R S' n ι κ') {T : ℕ}
    (hU : UniformCover J.whole T) (hn : 0 < n) (order : Triple n → ℕ) {k : ℕ}
    (hk : ∀ x, order x < k) :
    (J.meanCount order).count k = T ∧ (∀ t, (fibre (cellOf J.whole hU.once) t).card = T) ∧
      registrations (cellOf J.whole hU.once) = J.wholeCost ∧ T * J.wholeCost = n ^ 3 := by
  have hTr := hU.ticks_mul_rank
  have hpos : 0 < T * Fintype.card ι := by rw [hTr]; exact pow_pos hn 3
  have hT : 0 < T := Nat.pos_of_mul_pos_right hpos
  have hr : 0 < J.wholeCost := Nat.pos_of_mul_pos_left hpos
  refine ⟨?_, fun t => by rw [fibre_cellOf, hU.fibre t], registrations_of_uniform hU hT, hTr⟩
  obtain ⟨-, hTeq⟩ := J.cellCount_final_of_uniform hU order hk
    (Classical.choice (Fintype.card_pos_iff.mp hr)) hr
  rw [J.meanCount_final_of_once order hk hU.once, ← hTeq]

/-- With more than one history per class, the record makes fewer than `n ^ 3` registrations. -/
theorem registrations_lt_of_uniform {D : Decomp S n ι} {T : ℕ} (hU : UniformCover D T)
    (hT : 1 < T) (hn : 0 < n) : registrations (cellOf D hU.once) < n ^ 3 := by
  rw [registrations_of_uniform hU (by omega), ← hU.ticks_mul_rank]
  have hpos : 0 < T * Fintype.card ι := by rw [hU.ticks_mul_rank]; exact pow_pos hn 3
  have hr : 0 < Fintype.card ι := Nat.pos_of_mul_pos_left hpos
  calc Fintype.card ι = 1 * Fintype.card ι := (one_mul _).symm
    _ < T * Fintype.card ι := Nat.mul_lt_mul_of_pos_right hT hr

/-- **At the cancelling optimum** (`r = N ^ ω` registrations, `r · T = N ^ 3` histories), the
class size is `T = N ^ (3 − ω)`. -/
theorem classSize_at_optimum {N ω r T : ℝ} (hN : 0 < N) (hr : r = N ^ ω)
    (h : r * T = N ^ (3 : ℝ)) : T = N ^ (3 - ω) := by
  have hpos : 0 < N ^ ω := Real.rpow_pos_of_pos hN ω
  rw [Real.rpow_sub hN, ← h, hr]
  field_simp

end GeneralCount

/-! ## §4 Heat -/

section Heat

variable {H κ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ]

/-- **NAMED HYPOTHESIS: the physical model of a merging registration.** For each cell `c`, a
Second-Law process on the histories (`Landauer.ThermodynamicProcess`) from the uniform
distribution on the fibre of `c` (its histories, equally likely) to a point mass (the one
entry). Every written cell is merged by its own process. -/
structure MergingRegistrar (f : H → κ) where
  /-- The common bath. -/
  bath : ThermalBath
  /-- The entry each cell's merge ends on. -/
  rep : κ → H
  /-- One process per cell. -/
  proc : κ → ThermodynamicProcess (Ω := H) bath
  /-- Before the merge, the cell's histories are equally likely. -/
  initial_eq : ∀ c (hc : (fibre f c).Nonempty),
    (proc c).initial = ProbDist.uniformOn (fibre f c) hc
  /-- After the merge, one entry. -/
  final_eq : ∀ c, (proc c).final = ProbDist.pointMass (rep c)

namespace MergingRegistrar

variable {f : H → κ} (M : MergingRegistrar f)

/-- The heat of the merging record: the written cells' merges. -/
noncomputable def mergeHeat : ℝ := ∑ c ∈ written f, (M.proc c).heat

/-- **One merging registration costs `k_B T ln |class|`.** -/
theorem cellHeat_ge {c : κ} (hc : (fibre f c).Nonempty) :
    M.bath.kT * Real.log ((fibre f c).card : ℝ) ≤ (M.proc c).heat := by
  have h := erasure_to_pointMass_heat_ge (M.proc c) (M.rep c) (M.final_eq c)
  rwa [M.initial_eq c hc, shannonEntropy_uniformOn] at h

/-- **The merging record costs at least `k_B T ln 2 · fibreBits`.** -/
theorem mergeHeat_ge : M.bath.kT * Real.log 2 * fibreBits f ≤ M.mergeHeat := by
  rw [fibreBits_eq_sum_written, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  have h := M.cellHeat_ge (mem_written_iff.mp hc)
  have e : M.bath.kT * Real.log 2 * Real.logb 2 ((fibre f c).card : ℝ) =
      M.bath.kT * Real.log ((fibre f c).card : ℝ) := by
    rw [Real.logb]
    field_simp [(Real.log_pos one_lt_two).ne']
  linarith

/-- **Uniform classes: `r · k_B T ln T`.** -/
theorem mergeHeat_ge_uniform {T : ℕ} (hT : ∀ c ∈ written f, (fibre f c).card = T) :
    (registrations f : ℝ) * (M.bath.kT * Real.log T) ≤ M.mergeHeat := by
  have h := M.mergeHeat_ge
  rw [fibreBits_uniform hT] at h
  have e : M.bath.kT * Real.log 2 * ((registrations f : ℝ) * Real.logb 2 (T : ℝ)) =
      (registrations f : ℝ) * (M.bath.kT * Real.log T) := by
    rw [Real.logb]
    field_simp [(Real.log_pos one_lt_two).ne']
  linarith

/-- A fully separated record merges nothing: its merging floor is zero. -/
theorem mergeFloor_eq_zero_of_injective (hf : Function.Injective f) :
    M.bath.kT * Real.log 2 * fibreBits f = 0 := by
  rw [(fibreBits_eq_zero_iff f).mpr hf, mul_zero]

end MergingRegistrar

/-- **NAMED HYPOTHESIS: one history read out.** A Second-Law process from the uniform
distribution on all histories to the uniform distribution on the written entries (one
representative per cell). -/
structure HistoryReadout (f : H → κ) [Nonempty H] where
  /-- The bath. -/
  bath : ThermalBath
  /-- The readout process on the histories. -/
  proc : ThermodynamicProcess (Ω := H) bath
  /-- One representative per written cell. -/
  entries : Finset H
  entries_nonempty : entries.Nonempty
  entries_card : entries.card = registrations f
  /-- Before: every history equally likely. -/
  initial_eq : proc.initial = ProbDist.uniform
  /-- After: every written entry equally likely. -/
  final_eq : proc.final = ProbDist.uniformOn entries entries_nonempty

/-- **One history read out costs `k_B T ln 2 · unregisteredBits`**, which is `k_B T ln T` for
uniform classes (`unregisteredBits_uniform`). -/
theorem historyHeat_ge [Nonempty H] {f : H → κ} (B : HistoryReadout f) :
    B.bath.kT * Real.log 2 * unregisteredBits f ≤ B.proc.heat := by
  have h := heat_ge_of_second_law B.proc
  rw [B.initial_eq, B.final_eq, shannonEntropy_uniform, shannonEntropy_uniformOn,
    B.entries_card] at h
  have e : B.bath.kT * Real.log 2 * unregisteredBits f =
      B.bath.kT * (Real.log (Fintype.card H : ℝ) - Real.log (registrations f : ℝ)) := by
    unfold unregisteredBits
    simp only [Real.logb]
    field_simp [(Real.log_pos one_lt_two).ne']
  linarith

/-- **Per-write accounting.** Through the write-and-reset registrar (`Landauer`), the written
cells cost at least `registrations · k_B T ln 2`. -/
theorem writeHeat_ge (f : H → κ) (M : MemoryRegistrarModel κ) :
    (registrations f : ℝ) * (M.bath.kT * Real.log 2) ≤ M.toRegistrar.recordHeat (written f) :=
  M.toRegistrar_recordHeat_ge (written f)

theorem log_div_rpow_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero

/-- **The merging floor over the separated floor tends to zero.** For `ω < 3`,
`N ^ ω · ln (N ^ (3 − ω)) / (N ^ 3 · ln 2) → 0`: the cancelling record's merging heat
`r · k_B T ln T` over the separated record's `n ^ 3 k_B T ln 2`. -/
theorem mergeHeat_ratio_tendsto_zero {ω : ℝ} (hω : ω < 3) :
    Tendsto (fun x : ℝ => x ^ ω * Real.log (x ^ (3 - ω)) / (x ^ (3 : ℝ) * Real.log 2)) atTop
      (𝓝 0) := by
  have ha : 0 < 3 - ω := by linarith
  have h := (log_div_rpow_tendsto_zero ha).const_mul ((3 - ω) / Real.log 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h3 : x ^ (3 : ℝ) = x ^ (3 - ω) * x ^ ω := by
    rw [← Real.rpow_add hx, sub_add_cancel]
  have h1 : 0 < x ^ ω := Real.rpow_pos_of_pos hx ω
  have h2 : 0 < x ^ (3 - ω) := Real.rpow_pos_of_pos hx _
  have hl := Real.log_pos one_lt_two
  rw [Real.log_rpow hx, h3]
  field_simp

/-- **Per-write floors**: `N ^ ω · ln 2 / (N ^ 3 · ln 2) = N ^ (ω − 3) → 0`. -/
theorem writeHeat_ratio_tendsto_zero {ω : ℝ} (hω : ω < 3) :
    Tendsto (fun x : ℝ => x ^ ω * Real.log 2 / (x ^ (3 : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  have ha : 0 < 3 - ω := by linarith
  refine (tendsto_rpow_neg_atTop ha).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hl := (Real.log_pos one_lt_two).ne'
  rw [show -(3 - ω) = ω - 3 by ring, Real.rpow_sub hx, mul_div_mul_right _ _ hl]

/-- **Both floors together.** The cancelling record's floor, writes plus merges
`r (ln 2 + ln T)` with `r = N ^ ω`, `T = N ^ (3 − ω)`, over the separated record's
`N ^ 3 ln 2`, tends to zero. -/
theorem recordFloor_ratio_tendsto_zero {ω : ℝ} (hω : ω < 3) :
    Tendsto (fun x : ℝ => x ^ ω * (Real.log 2 + Real.log (x ^ (3 - ω))) /
      (x ^ (3 : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  have h := (writeHeat_ratio_tendsto_zero hω).add (mergeHeat_ratio_tendsto_zero hω)
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_add, add_div]

/-- The same along job sizes `n : ℕ`. -/
theorem recordFloor_ratio_tendsto_zero_nat {ω : ℝ} (hω : ω < 3) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ω * (Real.log 2 + Real.log ((n : ℝ) ^ (3 - ω))) /
      ((n : ℝ) ^ (3 : ℝ) * Real.log 2)) atTop (𝓝 0) :=
  (recordFloor_ratio_tendsto_zero hω).comp tendsto_natCast_atTop_atTop

/-- The case `ω = 9/4`. That this is the real rank exponent is the input
`TimeFromCancellation.MatMulExponent (9 / 4)`, which this statement does not use. -/
theorem recordFloor_ratio_tendsto_zero_nine_fourths :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((9 : ℝ) / 4) *
      (Real.log 2 + Real.log ((n : ℝ) ^ (3 - (9 : ℝ) / 4))) /
      ((n : ℝ) ^ (3 : ℝ) * Real.log 2)) atTop (𝓝 0) :=
  recordFloor_ratio_tendsto_zero_nat (by norm_num)

end Heat

/-! ## §5 Interpolation: from merging nothing to merging everything -/

section Interpolation

/-- Cells written at cell exponent `w`: `N ^ w`. -/
noncomputable def cellsAt (N w : ℝ) : ℝ := N ^ w

/-- Histories merged per registration: `N ^ (3 − w)`. -/
noncomputable def classAt (N w : ℝ) : ℝ := N ^ (3 - w)

/-- Bits one history leaves in the whole: `(3 − w) log₂ N`. -/
noncomputable def bitsAt (N w : ℝ) : ℝ := (3 - w) * Real.logb 2 N

/-- The merging floor of the record, in units of `k_B T`: `N ^ w · ln (N ^ (3 − w))`. -/
noncomputable def mergeHeatAt (N w : ℝ) : ℝ := N ^ w * Real.log (N ^ (3 - w))

/-- The per-write floor of the record, in units of `k_B T`: `N ^ w · ln 2`. -/
noncomputable def writeHeatAt (N w : ℝ) : ℝ := N ^ w * Real.log 2

theorem cellsAt_mul_classAt {N : ℝ} (hN : 0 < N) (w : ℝ) :
    cellsAt N w * classAt N w = N ^ (3 : ℝ) := by
  rw [cellsAt, classAt, ← Real.rpow_add hN]
  congr 1
  ring

theorem bitsAt_eq_logb_classAt {N : ℝ} (hN : 0 < N) (w : ℝ) :
    bitsAt N w = Real.logb 2 (classAt N w) := by
  rw [bitsAt, classAt, Real.logb_rpow_eq_mul_logb_of_pos hN]

theorem mergeHeatAt_eq {N : ℝ} (hN : 0 < N) (w : ℝ) :
    mergeHeatAt N w = cellsAt N w * ((3 - w) * Real.log N) := by
  rw [mergeHeatAt, cellsAt, Real.log_rpow hN]

/-- **Merge nothing** (`w = 3`): `N ^ 3` cells, class size `1`, no bits left, no merging heat. -/
theorem separated_end (N : ℝ) :
    cellsAt N 3 = N ^ (3 : ℝ) ∧ classAt N 3 = 1 ∧ bitsAt N 3 = 0 ∧ mergeHeatAt N 3 = 0 := by
  simp [cellsAt, classAt, bitsAt, mergeHeatAt]

/-- **The cancelling optimum** (`w = ω`): `N ^ ω` cells, class size `N ^ (3 − ω)`. -/
theorem optimum_point (N ω : ℝ) : cellsAt N ω = N ^ ω ∧ classAt N ω = N ^ (3 - ω) :=
  ⟨rfl, rfl⟩

/-- **Merge everything** (`w = 0`): one cell, class size `N ^ 3`, `3 log₂ N` bits left. -/
theorem total_end (N : ℝ) :
    cellsAt N 0 = 1 ∧ classAt N 0 = N ^ (3 : ℝ) ∧ bitsAt N 0 = 3 * Real.logb 2 N := by
  simp [cellsAt, classAt, bitsAt]

/-- **Monotonicity.** For `N > 1`, as `w` rises the cells written rise strictly, the class size
and the bits left in the whole fall strictly, and the per-write floor rises strictly. -/
theorem interpolation_monotone {N : ℝ} (hN : 1 < N) :
    StrictMono (cellsAt N) ∧ StrictAnti (classAt N) ∧ StrictAnti (bitsAt N) ∧
      StrictMono (writeHeatAt N) := by
  have hl : 0 < Real.logb 2 N := Real.logb_pos one_lt_two hN
  have h2 := Real.log_pos one_lt_two
  refine ⟨fun a b h => Real.rpow_lt_rpow_of_exponent_lt hN h,
    fun a b h => Real.rpow_lt_rpow_of_exponent_lt hN (by linarith),
    fun a b h => mul_lt_mul_of_pos_right (by linarith) hl,
    fun a b h => mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hN h) h2⟩

theorem exp_neg_one_lt_log_two : Real.exp (-1) < Real.log 2 :=
  lt_trans Real.exp_neg_one_lt_d9 (lt_trans (by norm_num) Real.log_two_gt_d9)

/-- **Every merging floor is below `N ^ 3 / e`.** For `N > 0` and every `w`,
`N ^ w ln (N ^ (3 − w)) ≤ N ^ 3 e⁻¹`: with `s = (3 − w) ln N`, it is `N ^ 3 · s e^{−s}`. -/
theorem mergeHeatAt_le {N : ℝ} (hN : 0 < N) (w : ℝ) :
    mergeHeatAt N w ≤ N ^ (3 : ℝ) * Real.exp (-1) := by
  rw [mergeHeatAt, Real.log_rpow hN, Real.rpow_def_of_pos hN, Real.rpow_def_of_pos hN]
  set s := (3 - w) * Real.log N with hs
  have e1 : Real.exp (Real.log N * w) = Real.exp (Real.log N * 3) * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    rw [hs]
    ring
  have e2 : Real.exp (s - 1) * Real.exp (-s) = Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have key : s * Real.exp (-s) ≤ Real.exp (-1) := by
    rw [← e2]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (s - 1)]
  rw [e1]
  calc Real.exp (Real.log N * 3) * Real.exp (-s) * s
      = Real.exp (Real.log N * 3) * (s * Real.exp (-s)) := by ring
    _ ≤ Real.exp (Real.log N * 3) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

/-- **Every point of the family merges for less than the separated record writes.** For `N > 0`
and every `w`, the merging floor `N ^ w ln (N ^ (3 − w))` is strictly below `N ^ 3 ln 2`, the
per-write floor of the fully separated record (`record_heat_ge`). -/
theorem mergeHeatAt_lt_separated {N : ℝ} (hN : 0 < N) (w : ℝ) :
    mergeHeatAt N w < N ^ (3 : ℝ) * Real.log 2 :=
  lt_of_le_of_lt (mergeHeatAt_le hN w)
    (mul_lt_mul_of_pos_left exp_neg_one_lt_log_two (Real.rpow_pos_of_pos hN _))

/-- The merging floor is not monotone in `w`: it is `3 ln N > 0` at `w = 0` and `0` at `w = 3`,
and below `N ^ 3 / e` throughout. -/
theorem mergeHeatAt_ends {N : ℝ} (hN : 0 < N) :
    mergeHeatAt N 0 = 3 * Real.log N ∧ mergeHeatAt N 3 = 0 := by
  refine ⟨?_, (separated_end N).2.2.2⟩
  rw [mergeHeatAt_eq hN, cellsAt, Real.rpow_zero]
  ring

/-! ### Three exact readouts of the bilinear job -/

/-- Merge nothing: each triple its own cell. -/
def separateReadout (n : ℕ) : Triple n → Triple n := id

/-- Merge the summed index: the triple `(i, k, j)` goes to the entry `(i, j)` of the product
matrix, which sums over `k`. -/
def productReadout (n : ℕ) : Triple n → Fin n × Fin n := fun x => (x.1, x.2.2)

/-- Merge everything: one cell. -/
def totalReadout (n : ℕ) : Triple n → Unit := fun _ => ()

theorem separateReadout_registrations (n : ℕ) : registrations (separateReadout n) = n ^ 3 := by
  unfold separateReadout
  rw [(registrations_eq_card_iff _).mpr Function.injective_id, card_triple]

theorem productReadout_fibre_card (n : ℕ) (e : Fin n × Fin n) :
    (fibre (productReadout n) e).card = n := by
  obtain ⟨i, j⟩ := e
  have : fibre (productReadout n) (i, j) = Finset.univ.image (fun k : Fin n => (i, k, j)) := by
    ext ⟨a, b, c⟩
    simp only [mem_fibre, productReadout, Prod.mk.injEq, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨b, rfl, rfl, rfl⟩
    · rintro ⟨k, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  rw [this, Finset.card_image_of_injective _ (fun k k' h => by simpa using h), Finset.card_univ,
    Fintype.card_fin]

theorem productReadout_written (n : ℕ) : written (productReadout n) = Finset.univ := by
  ext ⟨i, j⟩
  simp only [Finset.mem_univ, iff_true, written, Finset.mem_image]
  exact ⟨(i, i, j), by simp [productReadout]⟩

theorem productReadout_registrations (n : ℕ) : registrations (productReadout n) = n ^ 2 := by
  rw [registrations, productReadout_written, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq]

theorem totalReadout_registrations {n : ℕ} (hn : 0 < n) : registrations (totalReadout n) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := registrations_pos (totalReadout n)
  have hle : registrations (totalReadout n) ≤ 1 := by
    rw [registrations]
    exact (Finset.card_le_univ _).trans (by simp)
  omega

theorem totalReadout_fibre_card (n : ℕ) : (fibre (totalReadout n) ()).card = n ^ 3 := by
  have : fibre (totalReadout n) () = Finset.univ := by
    ext x
    simp [mem_fibre, totalReadout]
  rw [this, Finset.card_univ, card_triple]

/-- **The three readouts sit on the family.** With `N = n`: the separated readout is `w = 3`
(class `1`), the product readout is `w = 2` (class `n`), the total readout is `w = 0` (class
`n ^ 3`). Each is a coarsening of the one before, so its unregistered bits are at least as
large (`unregisteredBits_comp_ge`). -/
theorem readouts_on_family {n : ℕ} (hn : 0 < n) :
    ((registrations (separateReadout n) : ℝ) = cellsAt n 3 ∧ classAt n 3 = 1) ∧
      ((registrations (productReadout n) : ℝ) = cellsAt n 2 ∧
        (∀ e, ((fibre (productReadout n) e).card : ℝ) = classAt n 2)) ∧
      ((registrations (totalReadout n) : ℝ) = cellsAt n 0 ∧
        ((fibre (totalReadout n) ()).card : ℝ) = classAt n 0) ∧
      productReadout n = productReadout n ∘ separateReadout n ∧
      totalReadout n = (fun _ => ()) ∘ productReadout n := by
  refine ⟨⟨?_, (separated_end _).2.1⟩, ⟨?_, fun e => ?_⟩, ⟨?_, ?_⟩, rfl, rfl⟩
  · rw [separateReadout_registrations, cellsAt]
    norm_cast
  · rw [productReadout_registrations, cellsAt]
    norm_cast
  · rw [productReadout_fibre_card, classAt]
    norm_num
  · rw [totalReadout_registrations hn, cellsAt, Real.rpow_zero]
    norm_cast
  · rw [totalReadout_fibre_card, classAt, sub_zero]
    norm_cast

/-- The product readout leaves `log₂ n` bits of each history in the whole, and (for `n ≥ 2`) it
ticks at the readout step: summing over `k` is a merge. -/
theorem productReadout_merges {n : ℕ} (hn : 2 ≤ n) :
    unregisteredBits (productReadout n) = Real.logb 2 (n : ℝ) ∧
      0 < (readoutCount (productReadout n)).elapsed 1 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨unregisteredBits_uniform (fun c _ => productReadout_fibre_card n c), ?_⟩
  refine readout_tick_of_merge (x := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩))
    (y := (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)) ?_ rfl
  simp

/-! ### The ledger and viscosity -/

/-- **The cascade ledger is the cancelling optimum of the family at `N = Re`.** Its cells are
`cellsAt Re (9/4)` and its crossing ticks are `classAt Re (9/4)`; their product is `Re ^ 3`. -/
theorem ledger_is_optimum_point (CL : K41FromLedger.CascadeCutoffLedger) :
    kolmogorovCells CL = cellsAt CL.reynolds (9 / 4) ∧
      kolmogorovCrossingTicks CL = classAt CL.reynolds (9 / 4) ∧
      kolmogorovCells CL * kolmogorovCrossingTicks CL = CL.reynolds ^ (3 : ℝ) := by
  have H := turbulence_is_optimal_3space_cubic_layout CL
  refine ⟨H.2.1, ?_, H.2.2.2.2.2.1⟩
  rw [H.2.2.2.1, classAt, show (3 : ℝ) - 9 / 4 = 3 / 4 by norm_num]

/-- **Class size falls as viscosity rises.** With `U, L > 0` fixed, the ledger's class size
`classAt (U L / ν) (9/4) = (U L / ν) ^ (3/4)` is strictly decreasing in `ν > 0`, and at
`Re = 1` it is `1` for every `w`. The ledger's own `Re` is `U L / ν` (`CascadeLedger.reynolds`). -/
theorem classAt_strictAnti_viscosity {U L : ℝ} (hU : 0 < U) (hL : 0 < L) :
    StrictAntiOn (fun ν => classAt (U * L / ν) (9 / 4)) (Set.Ioi 0) ∧
      (∀ w, classAt 1 w = 1) := by
  refine ⟨fun a ha b hb hab => ?_, fun w => by simp [classAt]⟩
  have hUL : 0 < U * L := mul_pos hU hL
  have hb' : (0 : ℝ) < b := hb
  have ha' : (0 : ℝ) < a := ha
  simp only [classAt]
  exact Real.rpow_lt_rpow (div_pos hUL hb').le (div_lt_div_of_pos_left hUL ha' hab)
    (by norm_num)

theorem ledger_class_eq (CL : K41FromLedger.CascadeCutoffLedger) :
    kolmogorovCrossingTicks CL =
      classAt (CL.integralVelocity * CL.integralLength / CL.nu) (9 / 4) :=
  (ledger_is_optimum_point CL).2.1

/-- **NAMED HYPOTHESIS: the ledger is a merging record.** The ledger's Kolmogorov cells are the
cells a readout writes, and its histories are the `Re ^ 3` histories of the job at `n = Re`
(the identification `MeshBridge` states as a conjecture). -/
structure LedgerIsMergingRecord {H κ : Type*} [Fintype H] [Fintype κ] [DecidableEq κ]
    (CL : K41FromLedger.CascadeCutoffLedger) (f : H → κ) : Prop where
  cells : (registrations f : ℝ) = kolmogorovCells CL
  histories : (Fintype.card H : ℝ) = CL.reynolds ^ (3 : ℝ)

/-- Under the named hypothesis, the mean class size is the ledger's crossing ticks, `Re ^ (3/4)`;
with uniform classes of size `T`, `T` is the crossing ticks. -/
theorem LedgerIsMergingRecord.class_eq_ticks {H κ : Type*} [Fintype H] [DecidableEq H]
    [Fintype κ] [DecidableEq κ] {CL : K41FromLedger.CascadeCutoffLedger} {f : H → κ}
    (h : LedgerIsMergingRecord CL f) :
    (Fintype.card H : ℝ) / registrations f = kolmogorovCrossingTicks CL ∧
      ∀ {T : ℕ}, (∀ c ∈ written f, (fibre f c).card = T) →
        (T : ℝ) = kolmogorovCrossingTicks CL := by
  have hc := kolmogorovCells_pos CL
  have hmean : (Fintype.card H : ℝ) / registrations f = kolmogorovCrossingTicks CL := by
    rw [h.cells, h.histories, ← (ledger_is_optimum_point CL).2.2]
    field_simp
  refine ⟨hmean, fun {T} hT => ?_⟩
  rw [← hmean, card_eq_registrations_mul hT, Nat.cast_mul, h.cells]
  field_simp

end Interpolation

end Unification.MergingRecord

#print axioms Unification.MergingRecord.mem_fibre
#print axioms Unification.MergingRecord.mem_written_iff
#print axioms Unification.MergingRecord.fibre_eq_empty_of_not_mem
#print axioms Unification.MergingRecord.fibre_eq_collisionClass
#print axioms Unification.MergingRecord.written_eq_codeImage
#print axioms Unification.MergingRecord.sum_fibre_card
#print axioms Unification.MergingRecord.sum_written_fibre_card
#print axioms Unification.MergingRecord.registrations_le_card
#print axioms Unification.MergingRecord.registrations_pos
#print axioms Unification.MergingRecord.registrations_eq_card_iff
#print axioms Unification.MergingRecord.fibre_card_le_one_iff
#print axioms Unification.MergingRecord.unregisteredBits_nonneg
#print axioms Unification.MergingRecord.unregisteredBits_eq_zero_iff
#print axioms Unification.MergingRecord.logb_two_natCast_nonneg
#print axioms Unification.MergingRecord.logb_two_natCast_eq_zero_iff
#print axioms Unification.MergingRecord.fibreBits_nonneg
#print axioms Unification.MergingRecord.fibreBits_eq_zero_iff
#print axioms Unification.MergingRecord.fibreBits_eq_sum_written
#print axioms Unification.MergingRecord.card_eq_registrations_mul
#print axioms Unification.MergingRecord.card_sub_registrations_uniform
#print axioms Unification.MergingRecord.fibreBits_uniform
#print axioms Unification.MergingRecord.unregisteredBits_uniform
#print axioms Unification.MergingRecord.registrations_comp_le
#print axioms Unification.MergingRecord.unregisteredBits_comp_ge
#print axioms Unification.MergingRecord.not_injective_comp
#print axioms Unification.MergingRecord.phaseWhole_moves
#print axioms Unification.MergingRecord.readoutMap_injective
#print axioms Unification.MergingRecord.readoutCut_sliceInjective
#print axioms Unification.MergingRecord.recordAtF_one_false
#print axioms Unification.MergingRecord.recordAtF_one_true
#print axioms Unification.MergingRecord.compatibleMem_one_none
#print axioms Unification.MergingRecord.readout_mergedBits_eq
#print axioms Unification.MergingRecord.readout_tick_of_merge
#print axioms Unification.MergingRecord.readout_elapsed_eq
#print axioms Unification.MergingRecord.readoutCount_zero_iff
#print axioms Unification.MergingRecord.full_registration_iff
#print axioms Unification.MergingRecord.separated_record_needs_clock
#print axioms Unification.MergingRecord.fibre_cellOf
#print axioms Unification.MergingRecord.cellCount_final_eq_class
#print axioms Unification.MergingRecord.registrations_cellOf_le
#print axioms Unification.MergingRecord.registrations_of_uniform
#print axioms Unification.MergingRecord.meanCount_is_mean_class_size
#print axioms Unification.MergingRecord.registrations_lt_of_uniform
#print axioms Unification.MergingRecord.classSize_at_optimum
#print axioms Unification.MergingRecord.MergingRegistrar.cellHeat_ge
#print axioms Unification.MergingRecord.MergingRegistrar.mergeHeat_ge
#print axioms Unification.MergingRecord.MergingRegistrar.mergeHeat_ge_uniform
#print axioms Unification.MergingRecord.MergingRegistrar.mergeFloor_eq_zero_of_injective
#print axioms Unification.MergingRecord.historyHeat_ge
#print axioms Unification.MergingRecord.writeHeat_ge
#print axioms Unification.MergingRecord.log_div_rpow_tendsto_zero
#print axioms Unification.MergingRecord.mergeHeat_ratio_tendsto_zero
#print axioms Unification.MergingRecord.writeHeat_ratio_tendsto_zero
#print axioms Unification.MergingRecord.recordFloor_ratio_tendsto_zero
#print axioms Unification.MergingRecord.recordFloor_ratio_tendsto_zero_nat
#print axioms Unification.MergingRecord.recordFloor_ratio_tendsto_zero_nine_fourths
#print axioms Unification.MergingRecord.cellsAt_mul_classAt
#print axioms Unification.MergingRecord.bitsAt_eq_logb_classAt
#print axioms Unification.MergingRecord.mergeHeatAt_eq
#print axioms Unification.MergingRecord.separated_end
#print axioms Unification.MergingRecord.optimum_point
#print axioms Unification.MergingRecord.total_end
#print axioms Unification.MergingRecord.interpolation_monotone
#print axioms Unification.MergingRecord.exp_neg_one_lt_log_two
#print axioms Unification.MergingRecord.mergeHeatAt_le
#print axioms Unification.MergingRecord.mergeHeatAt_lt_separated
#print axioms Unification.MergingRecord.mergeHeatAt_ends
#print axioms Unification.MergingRecord.separateReadout_registrations
#print axioms Unification.MergingRecord.productReadout_fibre_card
#print axioms Unification.MergingRecord.productReadout_written
#print axioms Unification.MergingRecord.productReadout_registrations
#print axioms Unification.MergingRecord.totalReadout_registrations
#print axioms Unification.MergingRecord.totalReadout_fibre_card
#print axioms Unification.MergingRecord.readouts_on_family
#print axioms Unification.MergingRecord.productReadout_merges
#print axioms Unification.MergingRecord.ledger_is_optimum_point
#print axioms Unification.MergingRecord.classAt_strictAnti_viscosity
#print axioms Unification.MergingRecord.ledger_class_eq
#print axioms Unification.MergingRecord.LedgerIsMergingRecord.class_eq_ticks
