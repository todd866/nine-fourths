import Unification.RegistrationHeat.BoundaryRecord

/-!
# The area of one exchange link

Suppose a horizon gains one exchange link per bit it registers, and pays `T ln 2` for each bit. Its
area then grows by `a δQ/(T ln 2)`, `a` the area of one link. This file finds the `a` that agrees
with the standard first law of a horizon.

* `first_law_links`: the area gained, given those two inputs.
* `standard_first_law_area` (COMPARISON): `dM = (κ/8πG) dA` and `T = ħκ/2π` give `dA = 4Għ dM/T`.
* `area_per_link_iff`: the two agree for every `δQ` exactly when `a = 4 ln 2 · ħG`.
  `area_per_link_sigma`: that is `1/σ` when `G = 1/(4ħσ ln 2)`.
-/

namespace Unification.RegistrationCore.LinkArea

open HorizonPencil Jacobson BoundaryRecord GrowingRecord

noncomputable section

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*}

/-! ## A null vector -/

/-- **THEOREM**. For `d ≥ 3` there is a null vector. -/
theorem exists_null (hd : 3 ≤ d) : ∃ k : Fin d → ℝ, IsNull k :=
  ⟨_, isNull_time_add_space hd ⟨1, by omega⟩ (by simp) 1 (by norm_num)⟩

/-! ## The first law of one horizon -/

/-- **THEOREM** (the first law of one horizon, from link counts). If the links gained are the
bits registered and the heat is `T ln 2` per bit, the link area gained is `a δQ / (T ln 2)`. -/
theorem first_law_links {a T δQ bits gain : ℝ} (hT : 0 < T) (hg : gain = bits)
    (hQ : δQ = T * Real.log 2 * bits) : a * gain = a * δQ / (T * Real.log 2) := by
  have hl := Real.log_pos one_lt_two
  rw [hg, hQ]; field_simp

/-- **THEOREM** (COMPARISON, standard first law). `dM = (κ / 8πG) dA` and `T = ħ κ / 2π` give
`dA = 4 G ħ dM / T`. -/
theorem standard_first_law_area {G ħ κ T dM dA : ℝ} (hG : 0 < G) (hħ : 0 < ħ) (hκ : 0 < κ)
    (hT : T = ħ * κ / (2 * Real.pi)) (h : dM = κ / (8 * Real.pi * G) * dA) :
    dA = 4 * G * ħ * dM / T := by
  have hpi := Real.pi_pos
  subst hT; rw [h]; field_simp; ring

/-- **THEOREM** (the area per link the standard first law requires). With `T > 0`, the link first
law `δA = a δQ / (T ln 2)` agrees with `δA = 4 G ħ δQ / T` for every `δQ` exactly when
`a = 4 ln 2 · ħ G`: four `ln 2` Planck areas. -/
theorem area_per_link_iff {a G ħ T : ℝ} (hT : 0 < T) :
    (∀ δQ : ℝ, a * δQ / (T * Real.log 2) = 4 * G * ħ * δQ / T) ↔
      a = 4 * Real.log 2 * (ħ * G) := by
  have hl := Real.log_pos one_lt_two
  constructor
  · intro h
    have h1 := h 1
    field_simp at h1
    linarith
  · intro h δQ; rw [h]; field_simp

/-- **THEOREM** (the same area from `σ`). If `G = 1/(4 ħ σ ln 2)` (`newtonG ħ (σ ln 2)`, the
coupling of `ArrivalBalance.einstein_of_links` at `σ = 1/a`), the area per link `1/σ` is
`4 ln 2 · ħ G`. -/
theorem area_per_link_sigma {σ ħ : ℝ} (hσ : 0 < σ) (hħ : 0 < ħ) :
    1 / σ = 4 * Real.log 2 * (ħ * newtonG ħ (σ * Real.log 2)) := by
  have hl := Real.log_pos one_lt_two
  unfold newtonG; field_simp

end

end Unification.RegistrationCore.LinkArea

#print axioms Unification.RegistrationCore.LinkArea.first_law_links
#print axioms Unification.RegistrationCore.LinkArea.standard_first_law_area
#print axioms Unification.RegistrationCore.LinkArea.area_per_link_iff
#print axioms Unification.RegistrationCore.LinkArea.area_per_link_sigma
#print axioms Unification.RegistrationCore.LinkArea.exists_null
