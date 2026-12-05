import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-!
# Collision dimension of a finite record

A dimension-`d` record with `m` values per axis has `m^d` distinguishable cells.
The domain `Fin N` indexes the items to be written into those cells.

**Reading.** The dimension is that of a record describing the whole. Collapse
below the minimum dimension forces distinct items into a shared fibre. The
nonempty fibres are the letters of the code formed by the record.
-/

namespace Unification.CollisionDimension

/-- An injective record exists exactly when there are at least as many cells as items. -/
theorem exists_injective_iff {N m d : ℕ} :
    (∃ record : Fin N → (Fin d → Fin m), Function.Injective record) ↔ N ≤ m ^ d := by
  constructor
  · rintro ⟨record, hinj⟩
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective record hinj
  · intro h
    have hcard : Fintype.card (Fin N) ≤ Fintype.card (Fin d → Fin m) := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨e, e.injective⟩

/-- Every record map has a collision exactly when its cells are too few. -/
theorem collision_forced_iff {N m d : ℕ} :
    (∀ record : Fin N → (Fin d → Fin m), ¬ Function.Injective record) ↔ m ^ d < N := by
  rw [← not_le, ← exists_injective_iff, not_exists]

private theorem exists_capacity (N : ℕ) {m : ℕ} (hm : 2 ≤ m) : ∃ d : ℕ, N ≤ m ^ d :=
  ⟨N, (Nat.lt_pow_self hm).le⟩

/-- The least dimension with enough record cells for all `N` items. -/
def minDim (N m : ℕ) (hm : 2 ≤ m) : ℕ :=
  Nat.find (exists_capacity N hm)

/-- At the minimum dimension there are enough cells. -/
theorem le_pow_minDim (N : ℕ) {m : ℕ} (hm : 2 ≤ m) : N ≤ m ^ minDim N m hm :=
  Nat.find_spec (exists_capacity N hm)

/-- The least sufficient dimension is the natural ceiling logarithm. -/
theorem minDim_eq_clog (N : ℕ) {m : ℕ} (hm : 2 ≤ m) : minDim N m hm = Nat.clog m N :=
  Nat.le_antisymm
    (Nat.find_min' (exists_capacity N hm) (Nat.le_pow_clog hm N))
    ((Nat.clog_le_iff_le_pow hm).2 (le_pow_minDim N hm))

/-- The minimum dimension is the ceiling of the real logarithm ratio.
For `N = 0` this uses Lean's convention `Real.log 0 = 0`. -/
theorem minDim_eq_ceil_log (N : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    minDim N m hm = ⌈Real.log (N : ℝ) / Real.log (m : ℝ)⌉₊ := by
  simpa only [Real.logb] using (minDim_eq_clog N hm).trans (Real.natCeil_logb_natCast m N).symm

/-- One dimension below the minimum gives too few cells when two or more items are written. -/
theorem pow_pred_minDim_lt {N m : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N) :
    m ^ (minDim N m hm - 1) < N := by
  rw [minDim_eq_clog]
  exact Nat.pow_pred_clog_lt_self m hN

/-- A dimension is at least the minimum precisely when its cells suffice. -/
theorem minDim_le_iff {N m d : ℕ} (hm : 2 ≤ m) : minDim N m hm ≤ d ↔ N ≤ m ^ d := by
  rw [minDim_eq_clog, Nat.clog_le_iff_le_pow hm]

/-- More items can only increase the minimum dimension. -/
theorem minDim_mono {m : ℕ} (hm : 2 ≤ m) : Monotone (fun N => minDim N m hm) := by
  intro N₁ N₂ h
  simpa only [minDim_eq_clog] using Nat.clog_mono_right m h

/-- More resolvable values per axis can only decrease the minimum dimension. -/
theorem minDim_antitone (N : ℕ) {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (h : m₁ ≤ m₂) :
    minDim N m₂ hm₂ ≤ minDim N m₁ hm₁ := by
  simpa only [minDim_eq_clog] using (Nat.clog_anti_left (n := N) hm₁ h)

/-- Below the minimum dimension, some fibre contains at least two items, and the
occupied cells count the nonempty fibres. Their number is at most the cell capacity,
which is strictly less than the number of items. -/
theorem collapse_creates_classes {N m d : ℕ} (hm : 2 ≤ m) (hd : d < minDim N m hm)
    (record : Fin N → (Fin d → Fin m)) :
    (∃ cell : Fin d → Fin m, 2 ≤ (Finset.univ.filter (fun x => record x = cell)).card) ∧
      (Finset.univ.image record).card ≤ m ^ d ∧ m ^ d < N := by
  have hcapacity : m ^ d < N :=
    lt_of_not_ge fun enough => hd.not_ge ((minDim_le_iff hm).2 enough)
  obtain ⟨x, y, hxy, hne⟩ :=
    Function.not_injective_iff.mp (collision_forced_iff.mpr hcapacity record)
  refine ⟨⟨record x, Finset.one_lt_card_iff.mpr ⟨x, y, by simp, by simpa using hxy.symm, hne⟩⟩,
    ?_, hcapacity⟩
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    (Finset.univ.image record).card_le_univ

end Unification.CollisionDimension

#print axioms Unification.CollisionDimension.exists_injective_iff
#print axioms Unification.CollisionDimension.collision_forced_iff
#print axioms Unification.CollisionDimension.minDim
#print axioms Unification.CollisionDimension.le_pow_minDim
#print axioms Unification.CollisionDimension.minDim_eq_clog
#print axioms Unification.CollisionDimension.minDim_eq_ceil_log
#print axioms Unification.CollisionDimension.pow_pred_minDim_lt
#print axioms Unification.CollisionDimension.minDim_le_iff
#print axioms Unification.CollisionDimension.minDim_mono
#print axioms Unification.CollisionDimension.minDim_antitone
#print axioms Unification.CollisionDimension.collapse_creates_classes
