import Unification.AreaFromCut
import Unification.SpineFromRecords

/-!
# The seven spine clauses from cell counts

We assume that areas on both finite fans come in whole cells of one positive
size, that both entropy densities are calibrated to that size and the same
number of bits per cell, and that fan heat equals the reversible cost of
erasing those cells. We retain the other common premises, including the
cosmological balance. Neither the regional nor the bounding horizon ledger
balance is assumed as a field. Given counting and calibration, the fan heat
identification is itself equivalent to balance on the whole null cone.

Counting applies only at the chosen fan normalisations. Even there a balanced
ledger can have two areas with irrational ratio.
-/

namespace Unification.SpineFromCells

open Spine SpineFromRecords AreaFromCut LedgerFromRecords MeasuredSpacetime Jacobson Matrix

noncomputable section

/-- One cell size and bit capacity for the region and its separate horizon. -/
structure CellPremises extends CommonPremises where
  hd : 3 ≤ spatialDim + 1
  horHd : 3 ≤ horDim
  cellArea : ℝ
  cellArea_pos : 0 < cellArea
  bits : ℕ
  counts : Spacetime → (Fin (spatialDim + 1) → ℝ) → ℕ
  horCounts : (Fin horDim → ℝ) → ℕ
  fanCounts : ∀ x, FanCounts (measurerField.measurer x) (counts x) hd cellArea
  horFanCounts : FanCounts horMeasurer horCounts horHd cellArea
  calibration : measurerField.η = bits * Real.log 2 / cellArea
  horCalibration : horMeasurer.η = bits * Real.log 2 / cellArea
  heat : ∀ x, ∀ k ∈ fan hd,
    (measurerField.measurer x).deltaQ k = (cells (measurerField.measurer x) bits (counts x) k).heat
  horHeat : ∀ k ∈ fan horHd, horMeasurer.deltaQ k = (cells horMeasurer bits horCounts k).heat

/-- Shared calibration equates the two densities even for different dimensions. -/
theorem CellPremises.density_eq (C : CellPremises) : C.measurerField.η = C.horMeasurer.η :=
  C.calibration.trans C.horCalibration.symm

/-- Extend both fan heat identities to the full null cones. -/
def CellPremises.toSpinePremises (C : CellPremises) : SpinePremises :=
  { C.toCommonPremises with
    ledgersBalance := fun x => (canonical_registrationLedger_iff C.measurerField x).mpr
      ((fan_ledger _ C.bits _ C.hd C.cellArea_pos (C.fanCounts x) C.calibration).mp (C.heat x))
    horBalanced := (fan_ledger _ C.bits _ C.horHd C.cellArea_pos C.horFanCounts
      C.horCalibration).mp C.horHeat }

/-- All seven conclusions for the spine obtained from the cell data. -/
theorem emergent_spacetime_of_cells (C : CellPremises) :
    BulkClause C.toSpinePremises ∧
    FixedSectorClause ∧
    MobileSectorClause ∧
    RecordsClause ∧
    EmergentSpacetimeClause C.toSpinePremises ∧
    ObservationMatchClause C.toSpinePremises ∧
    PerPulseLawsClause :=
  emergent_spacetime C.toSpinePremises

/-- Both expressions for the area quantum use the supplied natural count. -/
def Quantized {d : ℕ} (m : Measurer d) (b : ℕ) (N : (Fin d → ℝ) → ℕ) (hd : 3 ≤ d) : Prop :=
  ∀ k ∈ fan hd, m.deltaA k = N k * (b * Real.log 2 / m.η) ∧
    m.deltaA k = N k * (4 * b * Real.log 2 * m.ħ * newtonG m.ħ m.η)

/-- Area quantisation at every regional fan and at the bounding horizon. -/
theorem cell_area_quantum (C : CellPremises) :
    (∀ x, Quantized (C.measurerField.measurer x) C.bits (C.counts x) C.hd) ∧
    Quantized C.horMeasurer C.bits C.horCounts C.horHd := by
  have quant {d : ℕ} (m : Measurer d) (N : (Fin d → ℝ) → ℕ) (hd : 3 ≤ d)
      (hA : FanCounts m N hd C.cellArea) (hη : m.η = C.bits * Real.log 2 / C.cellArea) :
      Quantized m C.bits N hd := by
    have size : C.cellArea = C.bits * Real.log 2 / m.η := by
      rw [eq_div_iff m.η_pos.ne', mul_comm]
      exact (eq_div_iff C.cellArea_pos.ne').mp hη
    intro k hk
    rw [← area_quantum_newtonG, ← size, hA k hk, mul_comm]
    exact ⟨rfl, rfl⟩
  exact ⟨fun x => quant _ _ _ (C.fanCounts x) C.calibration,
    quant _ _ _ C.horFanCounts C.horCalibration⟩

/-- The two positive axis generators have areas 1 and √2. A common cell
would make their ratio a quotient of natural numbers. -/
theorem cells_not_forced :
    ∃ m : Measurer 3, LedgerBalances m ∧
      ¬ ∃ (a : ℝ) (N : (Fin 3 → ℝ) → ℕ), 0 < a ∧ FanCounts m N (le_refl 3) a := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 1, Real.sqrt 2]
  have hR : R.IsSymm := isSymm_diagonal _
  let m := quadraticMeasurer 3 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one (stressedMeasurer.temperature • R) R (hR.smul _) hR
  refine ⟨m, ?_, ?_⟩
  · intro k _
    change (1 / 1 * 1 : ℝ) * (k ⬝ᵥ ((stressedMeasurer.temperature • R) *ᵥ k)) =
      stressedMeasurer.temperature * 1 * (1 * (k ⬝ᵥ (R *ᵥ k)))
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_one, one_mul, one_mul,
      mul_one, one_mul]
  · rintro ⟨a, N, _, hA⟩
    have axis (i : Fin 3) (hi : i.val ≠ 0) : ∃ n : ℕ, R i i = a * n := by
      have h := hA _ ((mem_fan _ _).mpr (InFan.plus i hi))
      let k := (1 : ℝ) • basisVec (0 : Fin 3) + (1 : ℝ) • basisVec i
      refine ⟨N k, ?_⟩
      change 1 * (k ⬝ᵥ (R *ᵥ k)) = a * N k at h
      unfold k at h
      rw [symm_quad_two hR] at h
      have hi' : i ≠ 0 := fun e => hi (congrArg Fin.val e)
      simpa [k, R, diagonal_apply, Ne.symm hi'] using h
    obtain ⟨p, hp⟩ := axis 1 (by decide)
    obtain ⟨q, hq⟩ := axis 2 (by decide)
    change 1 = a * (p : ℝ) at hp
    change Real.sqrt 2 = a * (q : ℝ) at hq
    have hp0 : (p : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hp
      exact one_ne_zero hp
    apply irrational_sqrt_two
    refine ⟨(q : ℚ) / p, ?_⟩
    push_cast
    rw [div_eq_iff hp0, hq, mul_right_comm, ← hp, one_mul]

/-- A nonzero instance of the three horizon cell conditions with unit
area and one bit per cell, independent of the other common premises. -/
theorem nonzero_horizon_cells :
    FanCounts unitCellMeasurer unitCellCount (le_refl 3) 1 ∧
    unitCellMeasurer.η = (1 : ℕ) * Real.log 2 / 1 ∧
    (∀ k ∈ fan (le_refl 3),
      unitCellMeasurer.deltaQ k = (cells unitCellMeasurer 1 unitCellCount k).heat) ∧
    ∃ k ∈ fan (le_refl 3), unitCellCount k ≠ 0 :=
  ⟨nonzero_fan_cells.1, nonzero_fan_cells.2.1, nonzero_fan_cells.2.2.1,
    nonzero_fan_cells.2.2.2.2⟩

/-- The seven clauses and both area formulas follow under the cell premises.
Balance alone does not force even a single fan to be countable in equal cells. -/
theorem spine_from_cells (C : CellPremises) :
    (BulkClause C.toSpinePremises ∧ FixedSectorClause ∧ MobileSectorClause ∧ RecordsClause ∧
      EmergentSpacetimeClause C.toSpinePremises ∧ ObservationMatchClause C.toSpinePremises ∧
      PerPulseLawsClause) ∧
    ((∀ x, Quantized (C.measurerField.measurer x) C.bits (C.counts x) C.hd) ∧
      Quantized C.horMeasurer C.bits C.horCounts C.horHd) ∧
    ∃ m : Measurer 3, LedgerBalances m ∧
      ¬ ∃ (a : ℝ) (N : (Fin 3 → ℝ) → ℕ), 0 < a ∧ FanCounts m N (le_refl 3) a :=
  ⟨emergent_spacetime_of_cells C, cell_area_quantum C, cells_not_forced⟩

end

end Unification.SpineFromCells
