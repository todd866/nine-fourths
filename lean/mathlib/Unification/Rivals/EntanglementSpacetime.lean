import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 4: Spacetime from Entanglement (Van Raamsdonk & ER = EPR)

Formalises the holographic "spacetime from entanglement" programme in its strongest
published form:

- **Shinsei Ryu and Tadashi Takayanagi (2006)**, *"Holographic Derivation of Entanglement
  Entropy from the anti-de Sitter Space/Conformal Field Theory Correspondence"*,
  *Physical Review Letters* 96, 181602.
- **Mark Van Raamsdonk (2010)**, *"Building up spacetime with quantum entanglement"*,
  *General Relativity and Gravitation* 42, 2323–2329.
- **Juan Maldacena and Leonard Susskind (2013)**, *"Cool horizons for entangled black holes"*,
  *Fortschritte der Physik* 61, 781–811 (ER = EPR).

## Core commitments (entered as structure fields, never global postulates)
1. **Arena (`HolographicBipartiteModel`):** A bipartite boundary quantum system `A × B`
   in a pure state `M : Matrix A B ℂ` (`IsPureState M`), dual to a bulk gravitational
   spacetime with Newton constant `G_N > 0` and Planck scale `ħ > 0`.
2. **Ryu–Takayanagi area law (`rt_law`):** The minimal bulk surface `γ_A` separating the
   regions dual to `A` and `B` has area proportional to the boundary entanglement entropy:
   `S_vN(ρ_A) = Area(γ_A) / (4 G_N ħ)` (in `c = 1` units).
3. **ER = EPR connectivity (`throatArea`):** Two entangled black holes share an
   Einstein–Rosen throat whose cross-sectional area equals `4 G_N ħ S_vN(ρ_A)`.

## Summary of proved results
- **Derived strengths:**
  - `rt_area_nonneg`: minimal bulk area is always nonnegative.
  - `vanRaamsdonk_pinch_off`: `Area(γ_A) = 0 ↔ IsProductState M` (disentangling the
    boundary regions pinches the bulk throat off to zero area; Van Raamsdonk 2010).
  - `er_epr_bridge_pos_of_entangled`: `2 ≤ sharedDim M ↔ 0 < Area(γ_A)` (genuine quantum
    entanglement forces a strictly positive Einstein–Rosen bridge area; Maldacena &
    Susskind 2013).
- **Bridge to Nine-Fourths:**
  - `bridge_rt_matches_jacobson_eta`: identifying the Bekenstein–Hawking / RT entropy
    density `η = 1 / (4 ħ G_N)` recovers `Jacobson.newtonG ħ η = G_N` identically.
- **Separating theorems:**
  - `registration_pinch_destroys_entanglement`: projective measurement/registration
    (`pinch Prod.fst`) collapses ANY pure bipartite state to a separable mixture
    (`EntanglementSharedStructure.pinch_fst_isSeparable`), showing that RT measures
    *unregistered* shared structure rather than the paid classical records that sustain
    macroscopic spacetime in Nine-Fourths.
  - `bipartite_rt_cuts_trapped_at_flat_ratio_two`: additive bipartition cut weights
    obey flat ratio `2` and cannot reach Nine-Fourths' branching ratio `9/4`.
  - `holographic_model_admits_arbitrary_boundary_dim`: valid bipartite RT models exist
    for every `a, b ≥ 1`, presupposing a boundary CFT spacetime and external boundary
    time parameter without pinning `d = 3` or deriving time order from record-making.
-/

namespace Unification.Rivals.EntanglementSpacetime

open Matrix
open Unification
open Unification.MeasurementAsErasure
open Unification.EntanglementSharedStructure
open Unification.TripodRecord

noncomputable section

/-- Ryu–Takayanagi / Van Raamsdonk / ER=EPR holographic bipartite model:
a finite bipartite boundary pure state `M` coupled to a bulk minimal surface of area
`bulkArea` obeying `S_vN(ρ_A) = bulkArea / (4 G_N ħ)` (`c = 1` units). -/
structure HolographicBipartiteModel (A B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] where
  /-- Bulk Newton gravitational constant `G_N > 0`. -/
  G_N : ℝ
  /-- Positivity of Newton's constant. -/
  hG : 0 < G_N
  /-- Reduced Planck constant `ħ > 0`. -/
  ħ : ℝ
  /-- Positivity of Planck's constant. -/
  hħ : 0 < ħ
  /-- Boundary bipartite pure state coefficient matrix `M`. -/
  M : Matrix A B ℂ
  /-- Normalization `Tr(M Mᴴ) = 1`. -/
  hPure : IsPureState M
  /-- Minimal bulk surface (or ER throat) area separating `A` from `B`. -/
  bulkArea : ℝ
  /-- Ryu–Takayanagi (2006) area–entropy proportionality: `S_vN(ρ_A) = Area / (4 G_N ħ)`. -/
  rt_law : vonNeumannEntropy (reducedLeft M hPure) = bulkArea / (4 * G_N * ħ)

/-- Boundary entanglement entropy `S_vN(ρ_A)` of a holographic bipartite model. -/
def HolographicBipartiteModel.entanglementEntropy {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (H : HolographicBipartiteModel A B) : ℝ :=
  vonNeumannEntropy (reducedLeft H.M H.hPure)

/-- Explicit area formula `Area = 4 G_N ħ S_vN(ρ_A)` from the Ryu–Takayanagi law. -/
theorem rt_area_eq {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (H : HolographicBipartiteModel A B) :
    H.bulkArea = 4 * H.G_N * H.ħ * H.entanglementEntropy := by
  have hGne : H.G_N ≠ 0 := H.hG.ne'
  have hħne : H.ħ ≠ 0 := H.hħ.ne'
  unfold HolographicBipartiteModel.entanglementEntropy
  rw [H.rt_law]
  field_simp [hGne, hħne]

/-! ## Section 1: What Spacetime-from-Entanglement Derives (Steelman) -/

/-- **Area nonnegativity:** the Ryu–Takayanagi minimal bulk surface area is always nonnegative. -/
theorem rt_area_nonneg {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (H : HolographicBipartiteModel A B) :
    0 ≤ H.bulkArea := by
  rw [rt_area_eq]
  have hS : 0 ≤ H.entanglementEntropy := vonNeumannEntropy_nonneg (reducedLeft H.M H.hPure)
  have h4 : 0 < 4 * H.G_N * H.ħ := by positivity [H.hG, H.hħ]
  exact mul_nonneg h4.le hS

/-- **Van Raamsdonk (2010) throat pinch-off theorem:**
The minimal bulk surface area separating `A` and `B` vanishes if and only if the boundary
state is a product (unentangled) state (`Area(γ_A) = 0 ↔ IsProductState M`). -/
theorem vanRaamsdonk_pinch_off {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (H : HolographicBipartiteModel A B) :
    H.bulkArea = 0 ↔ IsProductState H.M := by
  rw [rt_area_eq]
  have h4 : (4 * H.G_N * H.ħ) ≠ 0 := by positivity [H.hG, H.hħ]
  constructor
  · intro h0
    have hS0 : H.entanglementEntropy = 0 := (mul_eq_zero.mp h0).resolve_left h4
    have hrank1 : sharedDim H.M = 1 :=
      (vonNeumannEntropy_reducedLeft_eq_zero_iff H.M H.hPure).mp hS0
    exact (isProductState_iff_sharedDim_eq_one H.hPure).mpr hrank1
  · intro hprod
    have hrank1 : sharedDim H.M = 1 :=
      (isProductState_iff_sharedDim_eq_one H.hPure).mp hprod
    have hS0 : H.entanglementEntropy = 0 :=
      (vonNeumannEntropy_reducedLeft_eq_zero_iff H.M H.hPure).mpr hrank1
    rw [hS0, mul_zero]

/-- **ER = EPR (Maldacena & Susskind 2013) positive bridge theorem:**
A bipartite pure state has strictly positive Einstein–Rosen throat area (`0 < bulkArea`)
if and only if it is genuinely entangled (`2 ≤ sharedDim M`). -/
theorem er_epr_bridge_pos_iff_entangled {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (H : HolographicBipartiteModel A B) :
    0 < H.bulkArea ↔ 2 ≤ sharedDim H.M := by
  have hnn := rt_area_nonneg H
  have h1 : 1 ≤ sharedDim H.M := one_le_sharedDim H.hPure
  constructor
  · intro hpos
    have hne : H.bulkArea ≠ 0 := hpos.ne'
    have hnotprod : ¬ IsProductState H.M := mt (vanRaamsdonk_pinch_off H).mpr hne
    have hne1 : sharedDim H.M ≠ 1 := mt (isProductState_iff_sharedDim_eq_one H.hPure).mpr hnotprod
    omega
  · intro h2
    have hne1 : sharedDim H.M ≠ 1 := by omega
    have hnotprod : ¬ IsProductState H.M :=
      mt (isProductState_iff_sharedDim_eq_one H.hPure).mp hne1
    have hne0 : H.bulkArea ≠ 0 := mt (vanRaamsdonk_pinch_off H).mp hnotprod
    exact lt_of_le_of_ne hnn hne0.symm

/-! ## Section 2: Bridge to Nine-Fourths -/

/-- **Bridge (`bridge_rt_matches_jacobson_eta`):**
Setting the horizon entropy density `η = 1 / (4 ħ G_N)` in `Unification.Jacobson.newtonG`
recovers `G_N` identically, matching Ryu–Takayanagi's `S = Area / (4 G_N ħ)` proportionality
to Nine-Fourths' Jacobson gravitational coupling `8π G_N = 2π / (ħ η)`. -/
theorem bridge_rt_matches_jacobson_eta {G_N ħ : ℝ} (hG : 0 < G_N) (hħ : 0 < ħ) :
    Jacobson.newtonG ħ (1 / (4 * ħ * G_N)) = G_N ∧
    Jacobson.couplingConstant ħ (1 / (4 * ħ * G_N)) = 8 * Real.pi * G_N := by
  have hGne : G_N ≠ 0 := hG.ne'
  have hħne : ħ ≠ 0 := hħ.ne'
  have h1 : Jacobson.newtonG ħ (1 / (4 * ħ * G_N)) = G_N := by
    unfold Jacobson.newtonG
    field_simp [hGne, hħne]
  refine ⟨h1, ?_⟩
  rw [Jacobson.couplingConstant_eq_eight_pi_newtonG, h1]

/-! ## Section 3: Separating Theorems -/

/-- **Separating Theorem 1 (Registration destroys the entanglement gluing bulk space):**
Applying a projective registration pinch `pinch Prod.fst` to the boundary pure density
matrix `pureDensity H.M H.hPure` immediately produces a separable state
(`EntanglementSharedStructure.pinch_fst_isSeparable`). Thus RT entanglement tracks
*unregistered* shared structure, whereas Nine-Fourths distinguishes unregistered whole
correlations from paid registered classical records. -/
theorem registration_pinch_destroys_entanglement {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty B] (H : HolographicBipartiteModel A B) :
    IsSeparable (pinch (Prod.fst : A × B → A) (pureDensity H.M H.hPure).mat) :=
  pinch_fst_isSeparable (pureDensity H.M H.hPure)

/-- **Separating Theorem 2 (Additive bipartition cut areas are trapped at flat ratio `2`):**
Any additive three-region bipartition cut-pricing (`ClassicalCutPrice`) obeys Euclidean
flat ratio `2` and strictly exceeds Nine-Fourths' branching tripod rate `dStar`, failing
to reach the `9/4` ratio without genuine tripartite branching structure. -/
theorem bipartite_rt_cuts_trapped_at_flat_ratio_two (c : ClassicalCutPrice)
    (h₁ : 0 < c.w₁) (h₂ : 0 < c.w₂) (h₃ : 0 < c.w₃) :
    c.toGeometry.costRatio = 2 ∧
    OmegaBridge.dStar c.w₁ c.w₂ c.w₃ < c.toGeometry.sharedRate :=
  ⟨(classicalCutPrice_isEuclideanFlat c).2,
   (classicalCutPrice_cannot_branch c h₁ h₂ h₃).2⟩

/-- **Separating Theorem 3 (Boundary CFT dimension is an input, not pinned to `d = 3`):**
For every `a, b ≥ 1`, there exists a valid `HolographicBipartiteModel (Fin a) (Fin b)`
(realized on a product state with `bulkArea = 0`), showing that the RT area-entropy law
alone presupposes the boundary Hilbert factorisation and external boundary time without
pinning spatial dimension `d = 3` or deriving time order from record-making. -/
theorem holographic_model_admits_arbitrary_boundary_dim {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nonempty (HolographicBipartiteModel (Fin a) (Fin b)) := by
  let i0 : Fin a := ⟨0, by omega⟩
  let j0 : Fin b := ⟨0, by omega⟩
  let M0 : Matrix (Fin a) (Fin b) ℂ := Matrix.of fun i j => if i = i0 ∧ j = j0 then 1 else 0
  have hPure : IsPureState M0 := by
    rw [isPureState_iff_sum_norm_sq]
    have hinner : ∀ i : Fin a, (∑ j : Fin b, ‖M0 i j‖ ^ 2) = if i = i0 then 1 else 0 := by
      intro i
      by_cases hi : i = i0
      · subst hi
        have hterm : ∀ j : Fin b, ‖M0 i0 j‖ ^ 2 = if j = j0 then (1 : ℝ) else 0 := by
          intro j
          by_cases hj : j = j0 <;> simp [M0, hj]
        simp [hterm]
      · simp [M0, hi]
    simp_rw [hinner]
    simp
  have hProd : IsProductState M0 := by
    refine ⟨fun i => if i = i0 then 1 else 0, fun j => if j = j0 then 1 else 0, ?_⟩
    ext i j
    by_cases hi : i = i0 <;> by_cases hj : j = j0 <;>
      simp [M0, Matrix.vecMulVec_apply, hi, hj]
  have hS0 : vonNeumannEntropy (reducedLeft M0 hPure) = 0 :=
    (vonNeumannEntropy_reducedLeft_eq_zero_iff M0 hPure).mpr
      ((isProductState_iff_sharedDim_eq_one hPure).mp hProd)
  exact ⟨{
    G_N := 1
    hG := one_pos
    ħ := 1
    hħ := one_pos
    M := M0
    hPure := hPure
    bulkArea := 0
    rt_law := by rw [hS0, zero_div]
  }⟩

/-- Instantiated ontology profile for Spacetime from Entanglement (Van Raamsdonk / ER=EPR). -/
def profile : OntologyProfile where
  name := "Spacetime from Entanglement (Van Raamsdonk / ER=EPR)"
  citation := "Ryu & Takayanagi (2006); Van Raamsdonk (2010); Maldacena & Susskind (2013)"
  arena := .holographicBoundary
  upstreamOfSpacetime := true
  dynamics := .holographicUnitary
  spacetimeOrigin := .bulkFromBoundaryEntanglement
  derivesTimeArrowFromRecords := false
  recordMechanism := .boundaryReadoutNoArrow
  derivesLandauerRecordCost := false
  pins := [.bulkAreaLaw]

end

end Unification.Rivals.EntanglementSpacetime
