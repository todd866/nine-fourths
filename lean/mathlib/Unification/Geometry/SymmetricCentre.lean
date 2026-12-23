import Unification.Geometry.ConformallyFlat
import Unification.Geometry.SmallBall

/-!
# The Einstein tensor at the centre of a maximally symmetric conformal metric

Section AE of `docs/archive/REGISTRATION_HEAT_LOG.md` (at the tag
`before-slimming-2-2026-12-23`), step 3. The four-dimensional spacetime of
constant curvature `κ` (de Sitter `κ > 0`, Minkowski, anti-de Sitter `κ < 0`) is `g = e^{2φ} η` with
`φ = −ln(1 + κ η(x,x)/4)` on the region where `1 + κ η(x,x)/4 > 0`. Its `t = 0` slice is
`h_K = (1 + K|x|²/4)^{−2} δ` with `K = κ`, the slice of constant curvature `K` of
`Geometry/SmallBall.lean`, and `∂_t φ = 0` there (the slice has no extrinsic curvature). Those two
statements are COMPARISON (standard), not proved here.

The library's smooth scalars are smooth on all of `ℝᵈ`, so that `φ` is not one of them. What is
proved instead covers it: **for every conformally flat metric `e^{2φ} η` whose conformal factor has,
at a point `p`, value `0`, first derivatives `0` and second derivatives `−(κ/2) η_ab`** (the 2-jet
of `−ln(1 + κ η(x,x)/4)` at the origin), the metric at `p` is `η` (`metric_at_jet`: the
coordinates are orthonormal there), and for `d = 4` the Ricci tensor at `p` is `3κ η_ab`
(`ricci_at_symmetric_jet`) and the Einstein tensor at `p` is `−3κ η_ab`
(`einstein_at_symmetric_jet`), so `G_ab u^a u^b = 3κ` in **every** rest frame `u`
(`einstein_restFrame`). A smooth witness of the jet: `φ = −(κ/4) η(x,x)` (`jetWitness`).

Rung: the curvature at the centre from the 2-jet; the Ricci tensor is computed from
`Geometry.ricci` through `ConformallyFlat.gamma_eq`, not assumed.
-/

namespace Unification.Geometry.SymmetricCentre

open Matrix Jacobson
open Unification.Geometry.ConformalFRW (δ eta η_apply δ_self δ_ne eta_sq ev_C)
open Unification.Geometry.ConformalCongruence (coord ev_coord D_coord)
open Unification.Geometry.ConformallyFlat (metric gamma_eq eφ ev_eφ)
open Unification.EntanglementEquilibrium (IsRestFrame IsUnitTimelike)

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} [NeZero d]

/-- The 2-jet hypothesis at `p`: `φ(p) = 0`, `∂φ(p) = 0`, `∂_a∂_b φ(p) = −(κ/2) η_ab`. -/
structure SymmetricJet (φ : Scalar d) (p : Vec d) (κ : ℝ) : Prop where
  value : ev p φ = 0
  first : ∀ i, ev p (D i φ) = 0
  second : ∀ i j, ev p (D i (D j φ)) = -(κ / 2) * minkowskiMatrix d i j

variable {φ : Scalar d} {p : Vec d} {κ : ℝ}

/-- **THEOREM**. At `p` the metric is `η`: the coordinates are orthonormal at the centre. -/
theorem metric_at_jet (hJ : SymmetricJet φ p κ) (a b : Fin d) :
    ev p ((metric φ).g a b) = minkowskiMatrix d a b := by
  change ev p (eφ φ 2 * C (minkowskiMatrix d a b)) = _
  rw [map_mul, ev_eφ, ev_C, hJ.value]; simp

theorem gamma_at_jet (hJ : SymmetricJet φ p κ) (a b c : Fin d) :
    ev p (gamma (metric φ) a b c) = 0 := by
  rw [gamma_eq]
  simp only [map_add, map_sub, map_mul, ev_C, hJ.first]
  ring

theorem D_gamma_at_jet (hJ : SymmetricJet φ p κ) (i a b c : Fin d) :
    ev p (D i (gamma (metric φ) a b c)) =
      δ a b * (-(κ / 2) * minkowskiMatrix d i c) + δ a c * (-(κ / 2) * minkowskiMatrix d i b) -
        minkowskiMatrix d b c * eta a * (-(κ / 2) * minkowskiMatrix d i a) := by
  rw [gamma_eq]
  simp only [map_add, map_sub, D_mul, D_const, zero_mul, zero_add, ev_C, map_mul, hJ.second]

/-- **THEOREM** (the Ricci tensor at the centre, `d = 4`). `R_bt(p) = 3κ η_bt`. -/
theorem ricci_at_symmetric_jet {φ : Scalar 4} {p : Vec 4} {κ : ℝ} (hJ : SymmetricJet φ p κ)
    (b t : Fin 4) : ev p (ricci (metric φ) b t) = 3 * κ * minkowskiMatrix 4 b t := by
  simp only [ricci, riemann, map_sum, map_add, map_sub, map_mul, gamma_at_jet hJ, mul_zero,
    sub_self, Finset.sum_const_zero, add_zero, D_gamma_at_jet hJ]
  simp only [Fin.sum_univ_four, η_apply, δ, eta]
  fin_cases b <;> fin_cases t <;> norm_num <;> ring

/-- The Ricci tensor at `p` as a real matrix (coordinates orthonormal at `p`, `metric_at_jet`). -/
def centreRicci (φ : Scalar 4) (p : Vec 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun b t => ev p (ricci (metric φ) b t)

/-- **THEOREM** (the Einstein tensor at the centre). `G_ab(p) = −3κ η_ab`. -/
theorem einstein_at_symmetric_jet {φ : Scalar 4} {p : Vec 4} {κ : ℝ} (hJ : SymmetricJet φ p κ) :
    Unification.EntanglementEquilibrium.einsteinTensor (centreRicci φ p) = (-(3 * κ)) • minkowskiMatrix 4 := by
  have hR : centreRicci φ p = (3 * κ) • minkowskiMatrix 4 := by
    ext b t; simp [centreRicci, ricci_at_symmetric_jet hJ]
  have htr : minkowskiTrace ((3 * κ) • minkowskiMatrix 4) = 4 * (3 * κ) := by
    rw [minkowskiTrace, Matrix.mul_smul, minkowskiMatrix_mul_self, Matrix.trace_smul,
      Matrix.trace_one]
    simp; ring
  rw [Unification.EntanglementEquilibrium.einsteinTensor, hR, htr, ← sub_smul]
  congr 1; ring

/-- **THEOREM**. In **every** rest frame `u` at the centre, `G_ab u^a u^b = 3κ`. -/
theorem einstein_restFrame {φ : Scalar 4} {p : Vec 4} {κ : ℝ} (hJ : SymmetricJet φ p κ)
    {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    u ⬝ᵥ (Unification.EntanglementEquilibrium.einsteinTensor (centreRicci φ p) *ᵥ u) = 3 * κ := by
  have h1 : minkowskiForm u u = -1 := hu.1
  rw [minkowskiForm] at h1
  rw [einstein_at_symmetric_jet hJ, Matrix.smul_mulVec, dotProduct_smul, h1, smul_eq_mul]
  ring

/-- A smooth conformal factor with the maximally symmetric 2-jet at the origin:
`φ = −(κ/4) η(x, x)`. -/
def jetWitness (κ : ℝ) : Scalar d :=
  ∑ a, C (-(κ / 4) * eta a) * (coord a * coord a)

/-- **THEOREM**. `jetWitness κ` has the maximally symmetric 2-jet at the origin. -/
theorem jetWitness_jet (κ : ℝ) : SymmetricJet (jetWitness (d := d) κ) 0 κ where
  value := by simp [jetWitness, map_sum, ev_coord]
  first i := by
    simp [jetWitness, map_sum, D_mul, D_coord, ev_coord]
  second i j := by
    simp only [jetWitness, map_sum, D_mul, D_const, D_coord, zero_mul, zero_add, map_add, map_mul,
      ev_C, ev_coord, η_apply]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp [δ]; ring
      · simp [δ, h]
    · intro a _ ha; simp [δ, ha]
    · simp

end

end Unification.Geometry.SymmetricCentre

#print axioms Unification.Geometry.SymmetricCentre.metric_at_jet
#print axioms Unification.Geometry.SymmetricCentre.gamma_at_jet
#print axioms Unification.Geometry.SymmetricCentre.D_gamma_at_jet
#print axioms Unification.Geometry.SymmetricCentre.ricci_at_symmetric_jet
#print axioms Unification.Geometry.SymmetricCentre.einstein_at_symmetric_jet
#print axioms Unification.Geometry.SymmetricCentre.einstein_restFrame
#print axioms Unification.Geometry.SymmetricCentre.jetWitness_jet
