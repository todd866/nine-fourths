import Unification.RegistrationHeat.CutEquilibrium
import Unification.Geometry.SymmetricCentre

/-!
# The area deficit of a small ball, proved for constant-curvature slices (section AE)

Section AE of `docs/REGISTRATION_HEAT.md`. Section Z's route to Einstein's equation with no
registration (`CutEquilibrium.ExchangeBall.einstein_within_links`) takes the fixed-volume area
deficit of a small ball as the NAMED HYPOTHESIS `LinkDeficit τ`. Here the geometric half of it is a
theorem for the slices of constant curvature (`Geometry/SmallBall.lean`: `area_deficit_bound`,
`area_deficit_relative`), and what remains is a statement about the link count alone.

**The link statement** (`SpheresCounted K K' τ`, NAMED HYPOTHESIS). In every rest frame the
links the varied ball's boundary cuts, times the area per link `a`, are within `τ` of the area of a
geodesic sphere of the slice of curvature `K` whose ball has the flat volume of radius `ℓ`; and the
reference ball's link area is within `τ` of the corresponding sphere of the slice of curvature `K'`.
With `τ = a`: the links crossing each sphere number its area over `a`, to within one.

**THEOREMS.**
* `linkDeficit_of_spheres`: for a centre at which `G_ab = −3K η_ab` and the reference has
  `λ = 3K'`, `SpheresCounted K K' τ` gives `LinkDeficit (2τ + (6π/5)(K² + K'²) ℓ⁶)` once
  `16|K|ℓ², 16|K'|ℓ² ≤ 1`.
* `einstein_symmetric`: the capstone. At the centre of a conformally flat metric with the maximally
  symmetric 2-jet of curvature `K` (`Geometry/SymmetricCentre.lean`, so `G_ab = −3K η_ab` is
  computed, not assumed), from `SpheresCounted`, `BallModularEnergy` and `Equilibrium` (with the
  fields of `ExchangeBall` as in section Z, and `16|K|ℓ², 16|K'|ℓ² ≤ 1`):
  `G_ab + Λ g_ab = 8πG T_ab` with `|Λ − (3K' + 8πG X)| ≤ (2τ + (6π/5)(K² + K'²) ℓ⁶)/(4π ℓ⁴/15)`,
  `G = a/(4ħE)`; and `8πG T_ab = (Λ − 3K) η_ab`: the family carries vacuum energy only
  (`einstein_symmetric_vacuum`), as `exact_link_deficit_stress` predicts for any family whose
  deficit is a multiple of the metric in every frame.
* `frame_equation`, `time_time_within_links`: one rest frame at a time. If only the static frame's
  ball is a constant-curvature ball (`−dt² + h_K`, whose `G₀₀ = 3K` is COMPARISON here), the
  link statement in that frame, `BallModularEnergy` and `Equilibrium` in that frame give
  `|3K − 3K' − 8πG (T₀₀ + X)| ≤ (2τ + (6π/5)(K² + K'²) ℓ⁶)/(4π ℓ⁴/15)`: Einstein's time-time
  equation to within the link granularity.
-/

namespace Unification.RegistrationCore.CutEquilibrium

open Matrix
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix minkowskiForm basisVec)
open Unification.RegistrationCore.CutEntropy
open Unification.Geometry.SmallBall
open Unification.Geometry.SymmetricCentre

variable {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

namespace ExchangeBall

variable (B : ExchangeBall 4 V L S ι)

/-- **NAMED HYPOTHESIS** (the link count of a geodesic sphere, rest frame `u`). The links the
varied ball's boundary cuts, times `a`, are within `τ` of the area of a geodesic sphere of the
slice of curvature `K` whose ball has the volume of the flat ball of radius `ℓ`. -/
def SphereCountedIn (K τ : ℝ) (u : Fin 4 → ℝ) : Prop :=
  ∃ r, 0 ≤ r ∧ ballVolume K r = ballVolume 0 B.ℓ ∧
    |(B.graph u).area (B.ball u) B.a - sphereArea K r| ≤ τ

/-- **NAMED HYPOTHESIS** (the reference's link count). The reference ball's link area is within `τ`
of the area of a geodesic sphere of the slice of curvature `K'` with the flat volume. -/
def ReferenceCounted (K' τ : ℝ) : Prop :=
  ∃ r', 0 ≤ r' ∧ ballVolume K' r' = ballVolume 0 B.ℓ ∧
    |B.graph₀.area B.ball₀ B.a - sphereArea K' r'| ≤ τ

/-- **NAMED HYPOTHESIS** (`SpheresCounted K K' τ`). The link statement in every rest frame and
for the reference. With `τ = a`: each sphere's crossing links number its area over `a`, to within
one. -/
def SpheresCounted (K K' τ : ℝ) : Prop :=
  (∀ u, IsRestFrame u → B.SphereCountedIn K τ u) ∧ B.ReferenceCounted K' τ

/-- The total tolerance: two link statements and the geometric remainder. -/
noncomputable def tol (K K' τ ℓ : ℝ) : ℝ := 2 * τ + 6 * Real.pi / 5 * ((K ^ 2 + K' ^ 2) * ℓ ^ 6)

/-- **THEOREM** (the deficit in one rest frame). If the link statement holds in frame `u` and for
the reference, then `|δA(u) + coef · (3K − 3K')| ≤ tol`. -/
theorem deficit_in_frame {K K' τ : ℝ} (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ} (hu : B.SphereCountedIn K τ u)
    (h0 : B.ReferenceCounted K' τ) :
    |B.deltaA u + areaDeficitCoefficient 4 B.ℓ * (3 * K - 3 * K')| ≤ tol K K' τ B.ℓ := by
  obtain ⟨r, hr, hV, hA⟩ := hu
  obtain ⟨r', hr', hV', hA'⟩ := h0
  have hg := area_deficit_relative B.ℓ_pos hK hK' hr hV hr' hV'
  rw [B.deltaA_eq_area]
  have e : (B.graph u).area (B.ball u) B.a - B.graph₀.area B.ball₀ B.a +
      areaDeficitCoefficient 4 B.ℓ * (3 * K - 3 * K') =
      ((B.graph u).area (B.ball u) B.a - sphereArea K r) -
        (B.graph₀.area B.ball₀ B.a - sphereArea K' r') +
      ((sphereArea K r - sphereArea K' r') + areaDeficitCoefficient 4 B.ℓ * (3 * K - 3 * K')) := by
    ring
  rw [e, tol]
  calc _ ≤ |((B.graph u).area (B.ball u) B.a - sphereArea K r) -
          (B.graph₀.area B.ball₀ B.a - sphereArea K' r')| +
        |(sphereArea K r - sphereArea K' r') + areaDeficitCoefficient 4 B.ℓ * (3 * K - 3 * K')| :=
        abs_add_le _ _
    _ ≤ (τ + τ) + 6 * Real.pi / 5 * ((K ^ 2 + K' ^ 2) * B.ℓ ^ 6) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add hA hA')
    _ = _ := by ring

/-- `curvQuad` when `G_ab = −3K η_ab` and `λ = 3K'`: `3K − 3K'` in every rest frame. -/
theorem curvQuad_symmetric {K K' : ℝ} (hG : B.einstein = (-(3 * K)) • minkowskiMatrix 4)
    (hlam : B.referenceCurvature = 3 * K') {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    B.curvQuad u = 3 * K - 3 * K' := by
  have h1 : minkowskiForm u u = -1 := hu.1
  rw [minkowskiForm] at h1
  rw [ExchangeBall.curvQuad, hG, hlam, ← add_smul, Matrix.smul_mulVec, dotProduct_smul, h1,
    smul_eq_mul]
  ring

/-- **THEOREM** (`LinkDeficit` from the link statement, constant-curvature family). At a centre
with `G_ab = −3K η_ab` and reference `λ = 3K'`, `SpheresCounted K K' τ` gives
`LinkDeficit (2τ + (6π/5)(K² + K'²) ℓ⁶)`. -/
theorem linkDeficit_of_spheres {K K' τ : ℝ} (hG : B.einstein = (-(3 * K)) • minkowskiMatrix 4)
    (hlam : B.referenceCurvature = 3 * K') (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hS : B.SpheresCounted K K' τ) :
    B.LinkDeficit (tol K K' τ B.ℓ) := by
  intro u hu
  rw [B.curvQuad_symmetric hG hlam hu]
  exact B.deficit_in_frame hK hK' (hS.1 u hu) hS.2

/-- **THEOREM** (the capstone for the maximally symmetric family). At the centre `p` of a conformally
flat metric `e^{2φ} η` with the maximally symmetric 2-jet of curvature `K` (`SymmetricJet φ p K`;
the ball's Einstein tensor is that metric's, `hG`), reference `λ = 3K'`, and
`16|K|ℓ², 16|K'|ℓ² ≤ 1`: from `SpheresCounted`, `BallModularEnergy` and `Equilibrium` (and the
fields of `ExchangeBall`), `G_ab + Λ g_ab = 8πG T_ab` exactly, with
`|Λ − (3K' + 8πG X)| ≤ tol / (4πℓ⁴/15)`, `G = a/(4ħE)`. -/
theorem einstein_symmetric {φ : Geometry.Scalar 4} {p : Geometry.Vec 4} {K K' τ : ℝ}
    (hJ : SymmetricJet φ p K) (hG : B.einstein = einsteinTensor (centreRicci φ p))
    (hlam : B.referenceCurvature = 3 * K') (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hS : B.SpheresCounted K K' τ)
    (hM : B.BallModularEnergy) (hEq : B.Equilibrium) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix 4 =
        (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress ∧
      |Λ - (3 * K' + 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.X)| ≤
        tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hG' : B.einstein = (-(3 * K)) • minkowskiMatrix 4 := by
    rw [hG, einstein_at_symmetric_jet hJ]
  obtain ⟨Λ, hE, hΛ⟩ := B.einstein_within_links (by norm_num)
    (B.linkDeficit_of_spheres hG' hlam hK hK' hS) hM hEq
  refine ⟨Λ, hE, ?_⟩
  rw [hlam, areaDeficitCoefficient_four] at hΛ
  exact hΛ

/-- **THEOREM** (what the family carries). Under the hypotheses of `einstein_symmetric`,
`8πG T_ab = (Λ − 3K) η_ab`: vacuum energy only. -/
theorem einstein_symmetric_vacuum {φ : Geometry.Scalar 4} {p : Geometry.Vec 4} {K K' τ : ℝ}
    (hJ : SymmetricJet φ p K) (hG : B.einstein = einsteinTensor (centreRicci φ p))
    (hlam : B.referenceCurvature = 3 * K') (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hS : B.SpheresCounted K K' τ)
    (hM : B.BallModularEnergy) (hEq : B.Equilibrium) :
    ∃ Λ : ℝ, (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress =
        (Λ - 3 * K) • minkowskiMatrix 4 ∧
      |Λ - (3 * K' + 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.X)| ≤
        tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  obtain ⟨Λ, hE, hΛ⟩ := B.einstein_symmetric hJ hG hlam hK hK' hS hM hEq
  refine ⟨Λ, ?_, hΛ⟩
  rw [← hE, hG, einstein_at_symmetric_jet hJ, ← add_smul]
  congr 1; ring

/-- **THEOREM** (one rest frame). If in frame `u` the deficit holds to within `τ`, and
`BallModularEnergy` and `Equilibrium` hold in that frame, then
`|(G_ab + λ g_ab) u^a u^b − 8πG (T_ab u^a u^b + X)| ≤ τ / coef`. -/
theorem frame_equation {u : Fin 4 → ℝ} {τ : ℝ}
    (hD : |B.deltaA u + areaDeficitCoefficient 4 B.ℓ * B.curvQuad u| ≤ τ)
    (hM : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤ τ / areaDeficitCoefficient 4 B.ℓ := by
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η with hαdef
  set coef := areaDeficitCoefficient 4 B.ℓ with hcoefdef
  have hcoef : 0 < coef := areaDeficitCoefficient_pos (by norm_num) B.ℓ_pos
  have hαη : α * B.η = 2 * Real.pi / B.ħ := by
    rw [hαdef, Unification.Jacobson.newtonG]
    field_simp [B.η_pos.ne', B.ħ_pos.ne']
    ring
  have hs := hEq
  rw [B.deltaS_area_eq, B.deltaS_matter_eq, hM] at hs
  have hA : B.deltaA u = -(α * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
    have hη := B.η_pos
    have : B.η * (B.deltaA u + α * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) = 0 := by
      have e : B.η * (α * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) =
          2 * Real.pi / B.ħ * (coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
        rw [← hαη]; ring
      rw [mul_add, e]; linarith
    have := (mul_eq_zero.mp this).resolve_left hη.ne'
    linarith
  rw [hA] at hD
  rw [le_div_iff₀ hcoef]
  have e : (B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) * coef =
      -(α * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) + coef * B.curvQuad u := by ring
  have h2 : |B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| * coef =
      |(B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) * coef| := by
    rw [abs_mul, abs_of_pos hcoef]
  rw [h2, e]
  exact hD

/-- **THEOREM** (Einstein's time-time equation to within the link granularity). In the standard
rest frame `e₀`: if `G₀₀ = 3K` at the centre (`hG00`; for `−dt² + h_K` a COMPARISON), `λ = 3K'`,
the link statement holds in that frame and for the reference, and `BallModularEnergy` and
`Equilibrium` hold in that frame, then
`|3K − 3K' − 8πG (T₀₀ + X)| ≤ tol / (4πℓ⁴/15)`. -/
theorem time_time_within_links {K K' τ : ℝ}
    (hG00 : basisVec (0 : Fin 4) ⬝ᵥ (B.einstein *ᵥ basisVec (0 : Fin 4)) = 3 * K)
    (hlam : B.referenceCurvature = 3 * K') (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hu : B.SphereCountedIn K τ (basisVec (0 : Fin 4)))
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    |3 * K - 3 * K' - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X)| ≤
      tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have he0 : IsRestFrame (basisVec (0 : Fin 4)) := isRestFrame_time (d := 4) (by norm_num)
  have hq : B.curvQuad (basisVec 0) = 3 * K - 3 * K' := by
    have h1 : minkowskiForm (basisVec (0 : Fin 4)) (basisVec 0) = -1 := he0.1
    rw [minkowskiForm] at h1
    rw [ExchangeBall.curvQuad, Matrix.add_mulVec, dotProduct_add, hG00, Matrix.smul_mulVec,
      dotProduct_smul, h1, hlam, smul_eq_mul]
    ring
  have hD := B.deficit_in_frame hK hK' hu h0
  rw [← hq] at hD
  have := B.frame_equation hD hM hEq
  rw [hq, areaDeficitCoefficient_four] at this
  exact this

end ExchangeBall

end Unification.RegistrationCore.CutEquilibrium

#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.deficit_in_frame
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.curvQuad_symmetric
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.linkDeficit_of_spheres
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.einstein_symmetric
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.einstein_symmetric_vacuum
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.frame_equation
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.time_time_within_links
