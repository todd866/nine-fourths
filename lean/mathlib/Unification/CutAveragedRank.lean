import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.OmegaBridge
import Unification.TripodElectrical
import Unification.TripodRecord

/-!
# Cut-averaged matrix rank on a line and tripod price bookkeeping

**THESIS:** Prices are cut-averaged ranks: the cost of shared structure is how much
information crosses a cut, averaged over cuts. The branching saving in the tripod formula
is absent in flat geometry.

## Main results

1. **Wire cut rank (`Matrix.rank` on `Fin 2`):** the diagonal wire `e₀⊗e₀ + e₁⊗e₁` has
   rank `2`; every pure basis product has rank `1`.
2. **One-dimensional cut integral:** for sites `x < y`, Lebesgue measure of thresholds
   `c` with `x ≤ c < y` is `y − x`, and the cut integral of `log₂` rank equals `y − x`
   for the separating wire.
3. **Shared label on a finite set `S ⊂ ℝ`:** splitting thresholds have measure
   `max S − min S` (the one-dimensional mean width).
4. **Triangle bookkeeping:** three edge wires of total length `a + b + c` versus one
   flat shared-bit at half perimeter `(a + b + c)/2` gives ratio `2`.
5. **Tripod formula:** cites `TripodElectrical` / `TripodRecord` for
   `D_*(a) = ∑ a_i − (∑ a_i⁻¹)⁻¹`, unit value `8/3`, ratio `9/4`, and strict parallel-sum
   saving `D_* < a₁ + a₂ + a₃`.
-/

namespace Unification.CutAveragedRank

open Finset Matrix MeasureTheory Real Set
open scoped BigOperators Interval

noncomputable section

/-! ## 1. Wire rank across a cut (binary `Fin 2`) -/

section WireMatrixRank

/-- Coefficient matrix for the wire state `e₀⊗e₀ + e₁⊗e₁` on a `Fin 2` bipartition. -/
def wirePairMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 1]

/-- Coefficient matrix for a pure product basis ket `eᵢ ⊗ eⱼ`. -/
def pureBasisProduct (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

private theorem fin_two_diag_ne_zero (i : Fin 2) : ![1, 1] i ≠ 0 := by
  fin_cases i <;> norm_num

/-- The wire diagonal state has matrix rank `2`. -/
theorem wirePairMatrix_rank : wirePairMatrix.rank = 2 := by
  unfold wirePairMatrix
  rw [Matrix.rank_diagonal]
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight fun i => fin_two_diag_ne_zero i

/-- Every pure basis product on `Fin 2` has matrix rank `1`. -/
theorem pureBasisProduct_rank (i j : Fin 2) : (pureBasisProduct i j).rank = 1 := by
  set u : Fin 2 → ℝ := Pi.single i 1
  set v : Fin 2 → ℝ := Pi.single j 1
  have hEq : pureBasisProduct i j = Matrix.vecMulVec u v := by
    ext r c
    simp [pureBasisProduct, Matrix.vecMulVec, u, v, Pi.single]
    split_ifs with hrc <;> aesop
  rw [hEq]
  have hle : (Matrix.vecMulVec u v).rank ≤ 1 := Matrix.rank_vecMulVec_le u v
  have hpos : 0 < (Matrix.vecMulVec u v).rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ?_
    refine ⟨⟨v j • u, ?_⟩, fun hz => ?_⟩
    · apply Submodule.subset_span
      refine ⟨j, ?_⟩
      ext r
      simp [Matrix.vecMulVec, Pi.single, u, v, smul_eq_mul, mul_comm]
    · have : v j * u i = (1 : ℝ) := by simp [u, v, Pi.single]
      have : u i • v j ≠ 0 := by simpa [this] using one_ne_zero
      exact this (congrArg Subtype.val hz)
  omega

end WireMatrixRank

/-! ## 2. One-dimensional cut integral for a binary wire -/

section WireCutIntegral

/-- Bipartite cut rank of a length-`(y−x)` wire with endpoints `x < y` at threshold `c`. -/
def wireCutRank (x y c : ℝ) : ℕ :=
  if _ : x ≤ c ∧ c < y then 2 else 1

/-- `log₂` of the cut rank at threshold `c` (rank is always `1` or `2`). -/
noncomputable def wireCutLogRank (x y c : ℝ) : ℝ :=
  Real.logb 2 (wireCutRank x y c : ℝ)

theorem wireCutRank_eq_two_iff {x y c : ℝ} :
    wireCutRank x y c = 2 ↔ x ≤ c ∧ c < y := by
  unfold wireCutRank
  split_ifs with h <;> simp_all

theorem wireCutLogRank_eq_one {x y c : ℝ} (h : x ≤ c ∧ c < y) :
    wireCutLogRank x y c = 1 := by
  unfold wireCutLogRank
  rw [show wireCutRank x y c = 2 from (wireCutRank_eq_two_iff.mpr h),
    Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]

theorem wireCutLogRank_eq_zero {x y c : ℝ} (h : ¬ (x ≤ c ∧ c < y)) :
    wireCutLogRank x y c = 0 := by
  unfold wireCutLogRank wireCutRank
  have hrank : wireCutRank x y c = 1 := by
    unfold wireCutRank
    split_ifs with hif <;> simp_all
  rw [hrank, Nat.cast_one, Real.logb_one]

/-- Lebesgue measure of thresholds `c` with `x ≤ c < y` equals `y − x`. -/
theorem wireThreshold_volume {x y : ℝ} (hxy : x < y) :
    volume.real (Set.Ioc x y) = y - x := by
  rw [measureReal_def, Real.volume_Ioc, sub_zero]

/-- On `[x, y]`, the cut integral of `log₂` rank equals the wire length `y − x`. -/
theorem wireCutLogRank_interval_integral {x y : ℝ} (hxy : x < y) :
    ∫ c in x..y, wireCutLogRank x y c = y - x := by
  have hconst : ∀ c ∈ Set.Icc x y, wireCutLogRank x y c = 1 := by
    intro c ⟨hx, hy⟩
    exact wireCutLogRank_eq_one ⟨hx, hy⟩
  rw [intervalIntegral.integral_const hxy.le]
  simp [hconst, sub_eq_add_neg]

end WireCutIntegral

/-! ## 3. Shared label: splitting thresholds and mean width -/

section FiniteSiteWidth

/-- Thresholds `c` that split a finite site set (some site strictly left, some at or right). -/
def splitThresholds (S : Finset ℝ) : Set ℝ :=
  {c | ∃ s ∈ S, ∃ t ∈ S, s < c ∧ c ≤ t}

/-- The open interval between the smallest and largest site. -/
def siteWidthInterval (S : Finset ℝ) (hne : S.Nonempty) : Set ℝ :=
  Set.Ioc (S.inf' hne id) (S.sup' hne id)

theorem splitThresholds_eq_widthInterval {S : Finset ℝ} (hne : S.Nonempty)
    (hw : S.inf' hne id < S.sup' hne id) :
    splitThresholds S = siteWidthInterval S hne := by
  ext c
  constructor
  · rintro ⟨s, hs, t, ht, hslt, hle⟩
    have h1 : S.inf' hne id ≤ s := Finset.inf'_le id hs
    have h2 : t ≤ S.sup' hne id := Finset.le_sup' id ht
    exact ⟨lt_of_le_of_lt h1 hslt, le_trans hle h2⟩
  · intro hc
    have hc' : S.inf' hne id < c ∧ c ≤ S.sup' hne id := hc
    obtain ⟨s, hs, hse⟩ := Finset.exists_mem_eq_inf' hne id
    obtain ⟨t, ht, hte⟩ := Finset.exists_mem_eq_sup' hne id
    exact ⟨s, hs, t, ht, lt_of_eq_of_lt hse.symm hc'.1, le_of_le_of_eq hc'.2 hte⟩

/-- Lebesgue measure of splitting thresholds equals the site width `max S − min S`. -/
theorem splitThreshold_volume_eq_width {S : Finset ℝ} (hne : S.Nonempty)
    (hw : S.inf' hne id < S.sup' hne id) :
    volume.real (splitThresholds S) = S.sup' hne id - S.inf' hne id := by
  rw [splitThresholds_eq_widthInterval hne hw, siteWidthInterval, wireThreshold_volume hw]

/-- One-dimensional mean width of the site convex hull equals `max S − min S`. -/
def meanWidth1D (S : Finset ℝ) (hne : S.Nonempty) : ℝ :=
  S.sup' hne id - S.inf' hne id

theorem meanWidth1D_eq_splitMeasure {S : Finset ℝ} (hne : S.Nonempty)
    (hw : S.inf' hne id < S.sup' hne id) :
    meanWidth1D S hne = volume.real (splitThresholds S) :=
  (splitThreshold_volume_eq_width hne hw).symm

end FiniteSiteWidth

/-! ## 4. Triangle edge wires versus flat shared-bit price -/

section TriangleBookkeeping

/-- Total wire price of three independent edge wires with lengths `a, b, c`. -/
def triangleWirePrice (a b c : ℝ) : ℝ :=
  a + b + c

/-- Flat Euclidean shared-bit price at half perimeter for the same triangle. -/
def flatSharedHalfPerimeter (a b c : ℝ) : ℝ :=
  (a + b + c) / 2

/-- Edge-wire product price is exactly twice the flat shared-bit half-perimeter price. -/
theorem triangle_wire_flat_ratio (a b c : ℝ) (hper : 0 < a + b + c) :
    triangleWirePrice a b c / flatSharedHalfPerimeter a b c = 2 := by
  unfold triangleWirePrice flatSharedHalfPerimeter
  field_simp [ne_of_gt hper]

end TriangleBookkeeping

/-! ## 5. Tripod parallel-sum saving (from existing electrical / record modules) -/

section TripodParallelSum

open Unification.TripodElectrical
open Unification.TripodRecord

/-- Explicit harmonic form of `D_*` (from `TripodRecord.dStar_eq_sub_inv_sum_inv`). -/
theorem tripod_dStar_formula {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    Unification.OmegaBridge.dStar a₁ a₂ a₃ = (a₁ + a₂ + a₃) - (a₁⁻¹ + a₂⁻¹ + a₃⁻¹)⁻¹ :=
  TripodRecord.dStar_eq_sub_inv_sum_inv h₁ h₂ h₃

/-- Unit-arm tripod: `D_*(1,1,1) = 8/3` (`TripodElectrical.unitTripod_dStar`). -/
theorem unit_tripod_dStar_eight_thirds : unitTripod.dStar = (8 : ℝ) / 3 :=
  unitTripod_dStar

/-- Unit tripod perimeter `6` over `D_* = 8/3` gives ratio `9/4`
(`TripodRecord.unit_tripod_cost_ratio_eq_nine_fourths`). -/
theorem unit_tripod_perimeter_over_dStar :
    let g := tripodGeometry 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    g.perimeter / g.sharedRate = (9 : ℝ) / 4 := by
  dsimp only
  rcases unit_tripod_cost_ratio_eq_nine_fourths with ⟨_, _, hratio, _⟩
  exact hratio

/-- Strict parallel-sum saving: `D_* < a₁ + a₂ + a₃` for positive arms
(`TripodRecord.tripod_dStar_lt_half_perimeter`). -/
theorem tripod_dStar_lt_arm_sum {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).sharedRate < a₁ + a₂ + a₃ := by
  have h := tripod_dStar_lt_half_perimeter h₁ h₂ h₃
  rw [tripodGeometry_sharedRate, tripodGeometry_perimeter] at h
  rw [tripodGeometry_sharedRate]
  linarith

end TripodParallelSum

end
end Unification.CutAveragedRank