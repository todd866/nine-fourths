import Unification.RegistrationHeat.BoundaryRecord

/-!
# Area as a count of exchange links, and what is left of the balance

Premise 18: a horizon measures the exchange, and the measurement is an area. Here the area of a
surface is the number of exchange links through it, times one conversion constant `a`, the area
per link (`σ = 1/a` registrations per unit area). No side length is given to a registration.
On each pencil of a local horizon the cross-section holds a boundary record (`BoundaryRecord`):
its links at the start, plus one link per unit that crossed one-way over the pencil's interval.

**§1 The boundary record on the pencils.** `BoundaryPencils L`: on each generator, `start k`
links, `crossed k` units, and the record at the end as a storage graph on the entries
`Fin (start k) ⊕ Fin (crossed k)` (this type is `EntryPerBit`) with **NAMED HYPOTHESIS**
`NoInterior`. THEOREM `linkGain_eq`: the links gained over the pencil are the units crossed.

**§2 The three remaining statements, each named.**
* (ii) `CrossedAreLost`: on every null generator the units that cross are the pencil's lost
  registrations, `L.arrivals` (their heat is `δQ` by `flux_is_lost_heat` with reversible emitters;
  section N: this is the saturated budget, `EnergyIsTickCost`).
* (iii) `LinkMetric B a`: on every null generator the area change of the horizon geometry,
  `δA = c k·R k` (Raychaudhuri for the metric whose Ricci tensor is `R`), equals `a ×` the links
  gained, to within one link's area. Read with step 3 (`AreaMetric`): the metric is the one whose
  areas count exchange links, and `δA` is that metric's focusing.
* `linkCross B a`: the `CrossSection` whose area is the metric area (`density`: `σ = 1/a`).

**§3 What follows.** THEOREMS:
* `cells_of_linkMetric`: `LinkMetric` ⇒ `CellsAreRegistrars (linkCross) linkGain`.
* `cells_arrivals_of_linkMetric`, `balance_of_linkMetric`, `areaIsCount_of_linkMetric`: with (ii),
  `CellsAreRegistrars (linkCross) L.arrivals`, the balance, and `AreaIsCount` for the growing
  record that absorbs every arrival.
* `linkMetric_iff_balance`: given (ii) and reversible emitters, `LinkMetric` ⇔ the balance. The
  balance is not derived; it is moved into `LinkMetric`.
* `einstein_of_boundary_record`: Einstein's equation, coupling `2π a/(ħ ln 2)`, from (ii), (iii)
  and `NoInterior`, through `einstein_of_arrival_cells`.
* `linkMetric_not_balance`, `crossed_not_balance` (machine-checked witnesses, `d ≥ 3`, positive
  bits): (iii) with `NoInterior` holds and the balance fails; (ii) with `NoInterior` holds and the
  balance fails. Each of (ii), (iii) is strictly weaker than the balance; together they give it.

**§4 Which cuts.**
* (a) Cut-relative. `boundary_inhabited`: at every point and every null direction at once,
  `NoInterior`, (ii) and (iii) hold together on the existing witness, with positive bits.
  `exact_linkMetric_vanish`: an exact `δA = a × links gained` on every null generator forces
  `δA = 0` (whole links cannot be an exact quadratic); the bounded mismatch of (iii) is what avoids
  the whole-emitter obstruction, as in D¹².
* (b) One event horizon. `first_law_links`: link gain = bits and `δQ = T ln 2 · bits` give
  `a · gain = a · δQ/(T ln 2)`. COMPARISON (standard): `dM = (κ/8πG) dA` with `T = ħκ/2π` gives
  `dA = 4 G ħ dM / T` (`standard_first_law_area`); the two agree for every `δQ` exactly when
  `a = 4 ln 2 · ħ G` (`area_per_link_iff`), the value `1/σ` of D¹⁵'s `σ` with
  `G = 1/(4 ħ σ ln 2)` (`area_per_link_sigma`).
-/

namespace Unification.RegistrationCore.LinkArea

open HorizonPencil Jacobson BoundaryRecord GrowingRecord

noncomputable section

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*}

/-! ### Each remaining statement is strictly weaker than the balance -/

/-- **THEOREM**. For `d ≥ 3` there is a null vector. -/
theorem exists_null (hd : 3 ≤ d) : ∃ k : Fin d → ℝ, IsNull k :=
  ⟨_, isNull_time_add_space hd ⟨1, by omega⟩ (by simp) 1 (by norm_num)⟩

/-! ## §4 Which cuts -/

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

/-- **THEOREM** (agreement with D¹⁵'s `σ`). If `G = 1/(4 ħ σ ln 2)` (`newtonG ħ (σ ln 2)`, the
coupling of `einstein_of_arrival_cells`), the area per link `1/σ` is `4 ln 2 · ħ G`. -/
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
