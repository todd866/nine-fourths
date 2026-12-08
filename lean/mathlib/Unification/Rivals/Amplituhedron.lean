import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 8: Amplituhedron and Positive Geometry (1D Interval Base Case & `m`-Cube Interface)

Formalises the 1-dimensional positive-interval base case and an abstract `m`-dimensional
positive-interior interface inspired by:

- **Nima Arkani-Hamed and Jaroslav Trnka (2014)**, *"The Amplituhedron"*,
  *Journal of High Energy Physics* 10 (2014) 030.
- **Nima Arkani-Hamed, Yuntao Bai, and Thomas Lam (2017)**, *"Positive Geometries and
  Canonical Forms"*, *Journal of High Energy Physics* 11 (2017) 039.

**Scope note:** This module proves exact algebraic and limit properties of the 1D canonical
rational function `Ω([a, b])(x) = (b - a) / ((x - a) * (b - x))` and the `m`-dimensional
positive unit cube `(0, 1)^m`. Full Grassmannian `G_+(k, n)` amplituhedra and planar
`N = 4` super-Yang–Mills scattering amplitudes are NOT formalised here.

## Summary of proved results
- **1D canonical form theorems:**
  - `intervalCanonicalForm_pos_on_interior`: strict positivity `0 < Ω([a, b])(x)` on `(a, b)`.
  - `intervalCanonicalForm_partial_fractions`: `Ω([a, b])(x) = 1 / (x - a) + 1 / (b - x)`
    for `x ≠ a`, `x ≠ b`.
  - `intervalCanonicalForm_triangulation_invariant`: for any `a, b, c, x : ℝ` with
    `x ∉ {a, b, c}` (in particular any subdivision `a < b < c`),
    `Ω([a, b])(x) + Ω([b, c])(x) = Ω([a, c])(x)` (spurious pole at `b` cancels identically).
  - `intervalCanonicalForm_left_residue` & `intervalCanonicalForm_right_residue`: genuine
    punctured-neighborhood limits at the boundary poles:
    `lim_{x → a, x ≠ a} (x - a) * Ω([a, b])(x) = +1` and
    `lim_{x → b, x ≠ b} (x - b) * Ω([a, b])(x) = -1` (for `a ≠ b`).
- **Dimension non-pinning:**
  - `positive_geometry_admits_all_kinematic_dims`: for every `m : ℕ`, the `m`-dimensional
    positive open unit cube `(0, 1)^m` with product canonical form
    `Z ↦ ∏ i, intervalCanonicalForm 0 1 (Z i)` inhabits `PositiveGeometryModel m`.
-/

namespace Unification.Rivals.Amplituhedron

open Filter Topology
open Unification

noncomputable section

/-- A 1-dimensional positive geometry (positive interval `[a, b]` with `a < b`, the base
building block of recursive positive geometries in Arkani-Hamed, Bai & Lam 2017). -/
structure PositiveInterval where
  /-- Left boundary facet `a`. -/
  a : ℝ
  /-- Right boundary facet `b`. -/
  b : ℝ
  /-- Strict positivity of interval width (`a < b`). -/
  hab : a < b

/-- Canonical rational function `Ω([a, b])(x) = (b - a) / ((x - a) * (b - x))` of the 1D
positive geometry `[a, b]` (coefficient of `dx` in the canonical logarithmic 1-form
`d log((x - a) / (b - x))`). -/
def intervalCanonicalForm (a b x : ℝ) : ℝ :=
  (b - a) / ((x - a) * (b - x))

/-- Abstract positive-geometry scattering model on `m`-dimensional external kinematic space
(Arkani-Hamed & Trnka 2014; Arkani-Hamed, Bai & Lam 2017). -/
structure PositiveGeometryModel (m : ℕ) where
  /-- External kinematic / momentum-twistor amplitude function `Ω : (Fin m → ℝ) → ℝ`. -/
  amplitude : (Fin m → ℝ) → ℝ
  /-- Positive interior region on which `amplitude` is strictly positive. -/
  interior : Set (Fin m → ℝ)
  /-- Nonemptiness of the positive interior. -/
  interior_nonempty : interior.Nonempty
  /-- Positivity of the canonical form on the interior. -/
  positive_on_interior : ∀ Z ∈ interior, 0 < amplitude Z

/-! ## Section 1: What Positive Geometry Derives (Steelman) -/

/-- **Partial-fraction decomposition:** for `x ≠ a` and `x ≠ b`,
`Ω([a, b])(x) = 1 / (x - a) + 1 / (b - x)` (exhibiting simple poles strictly at the
boundary facets `a` and `b`). -/
theorem intervalCanonicalForm_partial_fractions {a b x : ℝ} (hxa : x ≠ a) (hxb : x ≠ b) :
    intervalCanonicalForm a b x = 1 / (x - a) + 1 / (b - x) := by
  unfold intervalCanonicalForm
  have h1 : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have h2 : b - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxb)
  field_simp [h1, h2]
  ring

/-- **Strict positivity on the interior:** for `a < x < b`, `0 < Ω([a, b])(x)`. -/
theorem intervalCanonicalForm_pos_on_interior (I : PositiveInterval) {x : ℝ}
    (hax : I.a < x) (hxb : x < I.b) :
    0 < intervalCanonicalForm I.a I.b x := by
  unfold intervalCanonicalForm
  have hnum : 0 < I.b - I.a := sub_pos.mpr I.hab
  have h1 : 0 < x - I.a := sub_pos.mpr hax
  have h2 : 0 < I.b - x := sub_pos.mpr hxb
  exact div_pos hnum (mul_pos h1 h2)

/-- **BCFW triangulation independence / spurious-pole cancellation
(`intervalCanonicalForm_triangulation_invariant`):**
Subdividing `[a, c]` at any interior point `b` satisfies
`Ω([a, b])(x) + Ω([b, c])(x) = Ω([a, c])(x)` for all `x ∉ {a, b, c}`. The spurious pole
introduced at the internal boundary `b` cancels identically between the two cells, leaving
only the physical boundary poles at `a` and `c`. -/
theorem intervalCanonicalForm_triangulation_invariant {a b c x : ℝ}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    intervalCanonicalForm a b x + intervalCanonicalForm b c x =
      intervalCanonicalForm a c x := by
  rw [intervalCanonicalForm_partial_fractions hxa hxb,
      intervalCanonicalForm_partial_fractions hxb hxc,
      intervalCanonicalForm_partial_fractions hxa hxc]
  have h1 : b - x = -(x - b) := by ring
  rw [h1, div_neg]
  ring

/-- **Left boundary residue (`intervalCanonicalForm_left_residue`):**
For `a ≠ b`, the residue of `Ω([a, b])(x)` at the left boundary pole `x = a` is `+1`:
`lim_{x → a, x ≠ a} (x - a) * intervalCanonicalForm a b x = 1`. -/
theorem intervalCanonicalForm_left_residue {a b : ℝ} (hab : a ≠ b) :
    Tendsto (fun x : ℝ => (x - a) * intervalCanonicalForm a b x)
      (nhdsWithin a ({a}ᶜ)) (nhds (1 : ℝ)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hcont : Tendsto (fun x : ℝ => (b - a) / (b - x)) (nhds a) (nhds ((b - a) / (b - a))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) hba
  rw [div_self hba] at hcont
  have hcont' : Tendsto (fun x : ℝ => (b - a) / (b - x)) (nhdsWithin a ({a}ᶜ)) (nhds (1 : ℝ)) :=
    hcont.mono_left nhdsWithin_le_nhds
  refine hcont'.congr' ?_
  have hne_b : {x : ℝ | x ≠ b} ∈ nhds a := isOpen_ne.mem_nhds hab
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_b] with x hxa hxb
  unfold intervalCanonicalForm
  have h1 : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have h2 : b - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxb)
  field_simp [h1, h2]

/-- **Right boundary residue (`intervalCanonicalForm_right_residue`):**
For `a ≠ b`, the residue of `Ω([a, b])(x)` at the right boundary pole `x = b` is `-1`:
`lim_{x → b, x ≠ b} (x - b) * intervalCanonicalForm a b x = -1`. -/
theorem intervalCanonicalForm_right_residue {a b : ℝ} (hab : a ≠ b) :
    Tendsto (fun x : ℝ => (x - b) * intervalCanonicalForm a b x)
      (nhdsWithin b ({b}ᶜ)) (nhds (-1 : ℝ)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hcont : Tendsto (fun x : ℝ => -((b - a) / (x - a))) (nhds b) (nhds (-((b - a) / (b - a)))) :=
    (tendsto_const_nhds.div (tendsto_id.sub tendsto_const_nhds) hba).neg
  rw [div_self hba] at hcont
  have hcont' : Tendsto (fun x : ℝ => -((b - a) / (x - a))) (nhdsWithin b ({b}ᶜ)) (nhds (-1 : ℝ)) :=
    hcont.mono_left nhdsWithin_le_nhds
  refine hcont'.congr' ?_
  have hne_a : {x : ℝ | x ≠ a} ∈ nhds b := isOpen_ne.mem_nhds (Ne.symm hab)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_a] with x hxb hxa
  unfold intervalCanonicalForm
  have h1 : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have h2 : b - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxb)
  field_simp [h1, h2]
  ring

/-! ## Section 2: Dimension Non-Pinning (`m`-Cube Positive Geometry) -/

/-- **Separating Theorem (External kinematic dimension `m` is unconstrained):**
For every natural number `m`, the open unit `m`-cube `(0, 1)^m` with product canonical form
`Z ↦ ∏ i : Fin m, intervalCanonicalForm 0 1 (Z i)` inhabits `PositiveGeometryModel m`. -/
theorem positive_geometry_admits_all_kinematic_dims (m : ℕ) :
    Nonempty (PositiveGeometryModel m) :=
  ⟨{
    amplitude := fun Z => ∏ i : Fin m, intervalCanonicalForm 0 1 (Z i)
    interior := {Z | ∀ i : Fin m, 0 < Z i ∧ Z i < 1}
    interior_nonempty := ⟨fun _ => (1 / 2 : ℝ), fun _ => by norm_num⟩
    positive_on_interior := fun Z hZ => by
      apply Finset.prod_pos
      intro i _
      exact intervalCanonicalForm_pos_on_interior ⟨0, 1, zero_lt_one⟩ (hZ i).1 (hZ i).2
  }⟩

/-- Instantiated ontology profile for Amplituhedron / Positive Geometry. -/
def profile : OntologyProfile where
  name := "Amplituhedron / Positive Geometry"
  citation := "Arkani-Hamed & Trnka (2014); Arkani-Hamed, Bai & Lam (2017)"
  arena := .positiveGeometry
  upstreamOfSpacetime := true
  dynamics := .timelessBoundaryForm
  spacetimeOrigin := .timelessKinematicBoundary
  derivesTimeArrowFromRecords := false
  recordMechanism := .asymptoticSMatrixNoRecord
  derivesLandauerRecordCost := false
  pins := [.scatteringLocalityUnitarity]

end

end Unification.Rivals.Amplituhedron
