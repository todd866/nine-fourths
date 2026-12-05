import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collisions at the area budget

Reading. Gravity's area budget forces collisions at large scale. The fibres of the
record map are the collision classes that form the code the region can hold.
Each record describes the same whole.
-/

namespace Unification.AreaCollision

/-- The area-law bit budget, rounded down to a whole number of bits. Here `A` is
the record's boundary area and `ℓP` is the Planck length. -/
noncomputable def areaBitBudget (A ℓP : ℝ) : ℕ :=
  ⌊A / (4 * ℓP ^ 2 * Real.log 2)⌋₊

/-- A record with more inputs than area-budgeted bit strings has a collision. -/
theorem forced_collision_of_area {A ℓP : ℝ} {N : ℕ}
    (record : Fin N → Fin (2 ^ areaBitBudget A ℓP))
    (overflow : 2 ^ areaBitBudget A ℓP < N) :
    ∃ i j, i ≠ j ∧ record i = record j :=
  Fintype.exists_ne_map_eq_of_card_lt record (by simpa only [Fintype.card_fin] using overflow)

/-- Pairwise distinct records are bounded in number by the area-budgeted alphabet. -/
theorem max_distinct_records {A ℓP : ℝ} {N : ℕ}
    (record : Fin N → Fin (2 ^ areaBitBudget A ℓP))
    (distinct : Function.Injective record) : N ≤ 2 ^ areaBitBudget A ℓP := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective record distinct

/-- The fixed-grain volume hypothesis. At radius `R`, each cell carries an independent
bit. The cell count grows at least cubically in `R / grain`, and the boundary area
is bounded above by a fixed multiple of `R²`. -/
structure FixedGrainVolumeRecord where
  grain : ℝ
  grain_pos : 0 < grain
  density : ℝ
  density_pos : 0 < density
  areaCoefficient : ℝ
  areaCoefficient_nonneg : 0 ≤ areaCoefficient
  area : ℝ → ℝ
  area_nonneg : ∀ R ≥ 0, 0 ≤ area R
  area_le : ∀ R ≥ 0, area R ≤ areaCoefficient * R ^ 2
  cellCount : ℝ → ℕ
  volume_le : ∀ R ≥ 0, density * (R / grain) ^ 3 ≤ (cellCount R : ℝ)

/-- Beyond a fixed radius, the area budget has fewer bits than the cell count.
The `2 ^ cellCount` possible assignments of the independent cell bits then force
a collision in every area-budgeted record. -/
theorem volume_filling_collides (model : FixedGrainVolumeRecord) {ℓP : ℝ}
    (hℓP : 0 < ℓP) :
    ∃ R₀ : ℝ, ∀ R > R₀,
      ∀ record : Fin (2 ^ model.cellCount R) → Fin (2 ^ areaBitBudget (model.area R) ℓP),
        ∃ i j, i ≠ j ∧ record i = record j := by
  let denominator : ℝ := 4 * ℓP ^ 2 * Real.log 2
  let areaRate : ℝ := model.areaCoefficient / denominator
  let volumeRate : ℝ := model.density / model.grain ^ 3
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdenominator : 0 < denominator := by dsimp [denominator]; positivity
  have hareaRate : 0 ≤ areaRate := div_nonneg model.areaCoefficient_nonneg hdenominator.le
  have hvolumeRate : 0 < volumeRate := div_pos model.density_pos (pow_pos model.grain_pos _)
  refine ⟨areaRate / volumeRate, ?_⟩
  intro R hR record
  have hRpos : 0 < R := (div_nonneg hareaRate hvolumeRate.le).trans_lt hR
  have hrates : areaRate < R * volumeRate := (div_lt_iff₀ hvolumeRate).mp hR
  have harea : model.area R / denominator ≤ areaRate * R ^ 2 := by
    calc
      model.area R / denominator ≤ model.areaCoefficient * R ^ 2 / denominator :=
        div_le_div_of_nonneg_right (model.area_le R hRpos.le) hdenominator.le
      _ = areaRate * R ^ 2 := by unfold areaRate; ring
  have hgrowth : areaRate * R ^ 2 < volumeRate * R ^ 3 := by
    calc
      _ < (R * volumeRate) * R ^ 2 := mul_lt_mul_of_pos_right hrates (pow_pos hRpos _)
      _ = _ := by ring
  have hvolume : volumeRate * R ^ 3 ≤ (model.cellCount R : ℝ) := by
    calc
      volumeRate * R ^ 3 = model.density * (R / model.grain) ^ 3 := by
        unfold volumeRate
        rw [div_pow]
        ring
      _ ≤ _ := model.volume_le R hRpos.le
  have hbits : areaBitBudget (model.area R) ℓP < model.cellCount R :=
    (Nat.floor_lt (div_nonneg (model.area_nonneg R hRpos.le) hdenominator.le)).mpr
      (harea.trans_lt (hgrowth.trans_le hvolume))
  exact forced_collision_of_area record ((pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mpr hbits)

end Unification.AreaCollision

#print axioms Unification.AreaCollision.forced_collision_of_area
#print axioms Unification.AreaCollision.max_distinct_records
#print axioms Unification.AreaCollision.volume_filling_collides
