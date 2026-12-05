import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Order.Field
import Unification.Cosmology

/-!
# Equal-volume cube and sphere record budgets

The three-dimensional Euclidean record uses the usual cube and ball volume formulas.
The area budget is a model for the capacity of the boundary record in bits at fixed scale ℓ.

**Reading.** Flat boxes give record-friendly coordinates and carry more boundary area per
volume than a sphere at equal volume. Whether this comparison bears on the T³ no-go is open.
-/

namespace Unification.BoxVsSphereBudget

open Filter Topology
open Unification.Cosmology (deSitterVolume)

noncomputable section

/-- The area-proportional budget in bits at scale ℓ. Its use for these boundaries is a
model assumption. -/
def areaRecordBudget (ℓ A : ℝ) : ℝ :=
  A / (4 * ℓ ^ 2 * Real.log 2)

private theorem sphere_factor_cube :
    ((36 * Real.pi) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 36 * Real.pi := by
  rw [← Real.rpow_mul_natCast (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    Real.rpow_one]

private theorem sphere_factor_lt_six : (36 * Real.pi) ^ (1 / 3 : ℝ) < 6 := by
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  rw [sphere_factor_cube]
  linarith [Real.pi_lt_four]

private theorem sphere_area_eq {s R : ℝ} (hvolume : s ^ 3 = deSitterVolume R) :
    4 * Real.pi * R ^ 2 = (36 * Real.pi) ^ (1 / 3 : ℝ) * s ^ 2 := by
  unfold deSitterVolume at hvolume
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow ((36 * Real.pi) ^ (1 / 3 : ℝ)), sphere_factor_cube]
  calc
    (4 * Real.pi * R ^ 2) ^ 3 =
        36 * Real.pi * (((4 / 3 : ℝ) * Real.pi * R ^ 3) ^ 2) := by ring
    _ = 36 * Real.pi * (s ^ 2) ^ 3 := by rw [← hvolume]; ring

/-- At equal volume a cube of positive side length has strictly greater boundary area
than the sphere. -/
theorem cube_vs_sphere_area {s R : ℝ} (hs : 0 < s)
    (hvolume : s ^ 3 = deSitterVolume R) :
    4 * Real.pi * R ^ 2 < 6 * s ^ 2 := by
  rw [sphere_area_eq hvolume]
  exact mul_lt_mul_of_pos_right sphere_factor_lt_six (by positivity)

/-- At a common positive record scale, the equal-volume cube pays a fixed factor
above one in the area budget. -/
theorem budget_ratio {ℓ s R : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s)
    (hvolume : s ^ 3 = deSitterVolume R) :
    areaRecordBudget ℓ (6 * s ^ 2) / areaRecordBudget ℓ (4 * Real.pi * R ^ 2) =
        6 / (36 * Real.pi) ^ (1 / 3 : ℝ) ∧
      1 < 6 / (36 * Real.pi) ^ (1 / 3 : ℝ) := by
  constructor
  · unfold areaRecordBudget
    rw [div_div_div_cancel_right₀
      (show 4 * ℓ ^ 2 * Real.log 2 ≠ 0 by positivity),
      sphere_area_eq hvolume, mul_div_mul_right _ _ (pow_ne_zero 2 hs.ne')]
  · exact (lt_div_iff₀ (by positivity)).2 (by simpa using sphere_factor_lt_six)

/-- The cube's record budget per unit volume is proportional to the reciprocal side length. -/
theorem cube_budget_per_volume {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : s ≠ 0) :
    areaRecordBudget ℓ (6 * s ^ 2) / s ^ 3 = (6 / (4 * ℓ ^ 2 * Real.log 2)) / s := by
  unfold areaRecordBudget
  field_simp [hℓ.ne', hs, (Real.log_pos one_lt_two).ne']

/-- The sphere's record budget per unit volume is proportional to the reciprocal radius. -/
theorem sphere_budget_per_volume {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : R ≠ 0) :
    areaRecordBudget ℓ (4 * Real.pi * R ^ 2) / deSitterVolume R =
      (3 / (4 * ℓ ^ 2 * Real.log 2)) / R := by
  unfold areaRecordBudget deSitterVolume
  field_simp [hℓ.ne', hR, (Real.log_pos one_lt_two).ne', Real.pi_pos.ne']

/-- At fixed positive record scale, each budget per unit volume tends to zero as its
linear size grows. -/
theorem budget_per_volume_falls {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun s : ℝ => areaRecordBudget ℓ (6 * s ^ 2) / s ^ 3) atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ => areaRecordBudget ℓ (4 * Real.pi * R ^ 2) / deSitterVolume R)
        atTop (𝓝 0) := by
  have reciprocal (c : ℝ) : Tendsto (fun x : ℝ => c / x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).const_mul c
  have eventually_pos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  constructor
  · refine (reciprocal (6 / (4 * ℓ ^ 2 * Real.log 2))).congr' ?_
    filter_upwards [eventually_pos] with s hs
    exact (cube_budget_per_volume hℓ hs.ne').symm
  · refine (reciprocal (3 / (4 * ℓ ^ 2 * Real.log 2))).congr' ?_
    filter_upwards [eventually_pos] with R hR
    exact (sphere_budget_per_volume hℓ hR.ne').symm

#print axioms cube_vs_sphere_area
#print axioms budget_ratio
#print axioms cube_budget_per_volume
#print axioms sphere_budget_per_volume
#print axioms budget_per_volume_falls

end

end Unification.BoxVsSphereBudget
