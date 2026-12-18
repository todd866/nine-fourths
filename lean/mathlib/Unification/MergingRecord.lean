import Unification.TimeFromCancellation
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
   that merges ticks at the readout step (`readout_tick_of_merge`, `readoutCount_zero_iff`).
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

end Unification.MergingRecord
