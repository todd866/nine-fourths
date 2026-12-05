import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The SU(2) Kirillov floor

The orbit of a vector under determinant-one linear isometries of Euclidean
three-space is a sphere. The proof uses Mathlib's `Submodule.reflection_sub`
and `Submodule.det_reflection`. Separately, the model defines the shifted
radius as `(j + 1/2)ħ` and its volume as `4πR`. These formulas give
`2j + 1` after division by `2πħ`, with the least modeled volume attained
at spin zero. See A. A. Kirillov, *Unitary representations of nilpotent Lie
groups* (1962), §8, and *Lectures on the Orbit Method* (AMS, 2004), Chapter 5.
-/

namespace Unification.KirillovFloor

open scoped EuclideanSpace
open Module Submodule

private theorem det_hyperplane_reflection {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    LinearMap.det ((ℝ ∙ u)ᗮ.reflection.toLinearMap) = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hu,
    pow_one]

/-- Two vectors of equal norm are related by a determinant-one linear isometry. -/
theorem exists_rotation_of_norm_eq {v w : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ = ‖w‖) :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      LinearMap.det R.toLinearMap = 1 ∧ R v = w := by
  by_cases hvw : v = w
  · subst w
    exact ⟨LinearIsometryEquiv.refl ℝ _, LinearMap.det_id, rfl⟩
  have hw : w ≠ 0 := by
    intro hw
    subst w
    exact hvw (norm_eq_zero.mp (by simpa using h))
  have hdim : finrank ℝ (ℝ ∙ w)ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton hw
  have hperp : (ℝ ∙ w)ᗮ ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by rw [hdim]; decide)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  have hwu : w ∈ (ℝ ∙ u)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu)
  -- The first reflection sends `v` to `w`. The second fixes `w` and restores orientation.
  let first := (ℝ ∙ (v - w))ᗮ.reflection
  let second := (ℝ ∙ u)ᗮ.reflection
  refine ⟨first.trans second, ?_, ?_⟩
  · change LinearMap.det (second.toLinearMap.comp first.toLinearMap) = 1
    rw [LinearMap.det_comp, det_hyperplane_reflection hu0,
      det_hyperplane_reflection (sub_ne_zero.mpr hvw), neg_mul_neg, mul_one]
  · exact (congrArg second (Submodule.reflection_sub h)).trans
      (Submodule.reflection_mem_subspace_eq_self hwu)

/-- The rotation orbit is the sphere centred at zero with radius `‖v‖`.
Norm preservation is the `LinearIsometryEquiv.norm_map` direction. -/
theorem rotation_orbit_eq_sphere (v : EuclideanSpace ℝ (Fin 3)) :
    {w | ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      LinearMap.det R.toLinearMap = 1 ∧ R v = w} = Metric.sphere 0 ‖v‖ := by
  ext w
  rw [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨R, _, rfl⟩
    exact R.norm_map v
  · intro h
    exact exists_rotation_of_norm_eq h.symm

/-- Euclidean surface area of the sphere at radius `r`. -/
noncomputable def orbit_area (r : ℝ) : ℝ := 4 * Real.pi * r ^ 2

/-- Symplectic volume at radius `R` in the normalisation `ω = R dΩ`. -/
noncomputable def symplecticVolume (R : ℝ) : ℝ := 4 * Real.pi * R

/-- The radius `(j + 1/2)ħ` of the shifted leaf at spin `j = twiceSpin / 2`. -/
noncomputable def spinRadius (ħ : ℝ) (twiceSpin : ℕ) : ℝ :=
  ((twiceSpin : ℝ) / 2 + 1 / 2) * ħ

/-- The shifted volume in units of `2πħ` is `2j + 1`. -/
theorem kirillov_count (ħ : ℝ) (hħ : 0 < ħ) (twiceSpin : ℕ) :
    symplecticVolume (spinRadius ħ twiceSpin) / (2 * Real.pi * ħ) = (twiceSpin : ℝ) + 1 := by
  have hquantum : 2 * Real.pi * ħ ≠ 0 := by positivity
  apply (div_eq_iff hquantum).2
  unfold symplecticVolume spinRadius
  ring

/-- The function `j ↦ 2 * j + 1` on nonnegative real inputs has minimum `1` at `0`. -/
theorem smallest_kirillov_count : IsLeast ((fun j : ℝ => 2 * j + 1) '' Set.Ici 0) 1 := by
  refine ⟨⟨0, by simp, by norm_num⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  change 0 ≤ j at hj
  linarith

/-- The least shifted radius is `ħ / 2`, attained by spin zero. -/
theorem smallest_spin_radius (ħ : ℝ) (hħ : 0 < ħ) :
    IsLeast (Set.range (spinRadius ħ)) (ħ / 2) := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · unfold spinRadius
    rw [Nat.cast_zero]
    ring
  · rintro _ ⟨n, rfl⟩
    unfold spinRadius
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hħ.le]

/-- The defined shifted-leaf volumes have least value `2πħ`, attained at spin zero. -/
theorem smallest_nonzero_cell (ħ : ℝ) (hħ : 0 < ħ) :
    IsLeast (Set.range fun n => symplecticVolume (spinRadius ħ n)) (2 * Real.pi * ħ) := by
  have hvolume : symplecticVolume (ħ / 2) = 2 * Real.pi * ħ := by
    unfold symplecticVolume
    ring
  obtain ⟨⟨n, hn⟩, hlower⟩ := smallest_spin_radius ħ hħ
  refine ⟨⟨n, (congrArg symplecticVolume hn).trans hvolume⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [← hvolume]
  exact mul_le_mul_of_nonneg_left (hlower ⟨k, rfl⟩) (by positivity : 0 ≤ 4 * Real.pi)

end Unification.KirillovFloor

#print axioms Unification.KirillovFloor.exists_rotation_of_norm_eq
#print axioms Unification.KirillovFloor.rotation_orbit_eq_sphere
#print axioms Unification.KirillovFloor.kirillov_count
#print axioms Unification.KirillovFloor.smallest_kirillov_count
#print axioms Unification.KirillovFloor.smallest_spin_radius
#print axioms Unification.KirillovFloor.smallest_nonzero_cell
