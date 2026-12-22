import Unification.HilbertHydrodynamics.PhaseGeometry
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# A local gravitational test for phase attraction

Use the same linear probe for displacement and acceleration. The measured
response is then a sum of signed squares. A restoring family cannot stretch
a radial separation as a positive Newtonian point mass would. The three
principal responses can be fitted locally by adding an opposed phase.
No inverse-square force or gravitational field equation is derived here.
-/

noncomputable section
namespace HilbertSpine.TidalProbe

open PhaseGeometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relative acceleration along a probe, with the sign of the force derivative. -/
def response (K : ℝ) (d x y : E) :=
  inner ℝ (deriv (fun s : ℝ => force K d (x + s • y)) 0) y

theorem response_eq (K : ℝ) (d x y : E) :
    response K d x y = -tidal K (inner ℝ d x) * (inner ℝ d y)^2 := by
  rw [response, (force_response K d x y).deriv, real_inner_smul_left]
  ring

/-- Convergence is required for the sum of responses. No exchange of an
infinite sum and a derivative is implicit. -/
theorem restoring {ι : Type} {K : ι → ℝ} {d : ι → E} {x y : E} {a : ℝ}
    (h : ∀ i, 0 ≤ tidal (K i) (inner ℝ (d i) x))
    (hs : HasSum (fun i => response (K i) (d i) x y) a) :
    a ≤ 0 := by
  apply hs.nonpos
  intro i
  rw [response_eq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h i)) (sq_nonneg _)

/-- Radial derivative of the acceleration at radius r, with μ = GM. -/
theorem radial (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => -μ / (r + s)^2) (2 * (μ / r^3)) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_add r).pow 2
  convert (hasDerivAt_const (0 : ℝ) (-μ)).fun_div h (by simp [hr.ne']) using 1
  simp
  field_simp

/-- Transverse derivative, keeping the radial coordinate fixed. -/
theorem tangential (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => -μ * s / (√(r^2 + s^2))^3) (-(μ / r^3)) 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_add (r^2)).sqrt
    (by simp [hr.ne'])).pow 3
  convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-μ)).fun_div h
    (by simp [Real.sqrt_sq hr.le, hr.ne']) using 1
  simp [Real.sqrt_sq hr.le]
  field_simp

/-- Even with infinitely many modes the radial error is at least 2 GM/r³.
The conclusion is conditional on identifying this probe with a unit radial
displacement in physical units. -/
theorem radial_gap {ι : Type} {K : ι → ℝ} {d : ι → E} {x y : E} {a μ r : ℝ}
    (hμ : 0 < μ) (hr : 0 < r) (h : ∀ i, 0 ≤ tidal (K i) (inner ℝ (d i) x))
    (hs : HasSum (fun i => response (K i) (d i) x y) a) :
    0 < 2 * (μ / r^3) ∧ 2 * (μ / r^3) ≤ |deriv (fun s : ℝ => -μ / (r + s)^2) 0 - a| := by
  rw [(radial μ hr).deriv]
  exact ⟨by positivity, ((le_sub_self_iff _).mpr (restoring h hs)).trans (le_abs_self _)⟩

/-- Assign the first axis to opposition and the two others to alignment.
This matches the three principal slopes at one radius, with the radial
direction and scale g = GM/r³ supplied externally. -/
theorem mixed_axes (g : ℝ) :
    (-tidal (2*g) Real.pi, -tidal g 0, -tidal g 0) = (2*g, -g, -g) ∧
    -tidal (2*g) Real.pi - tidal g 0 - tidal g 0 = 0 := by
  simp [transverse]
  ring

end HilbertSpine.TidalProbe

#print axioms HilbertSpine.TidalProbe.response_eq
#print axioms HilbertSpine.TidalProbe.restoring
#print axioms HilbertSpine.TidalProbe.radial
#print axioms HilbertSpine.TidalProbe.tangential
#print axioms HilbertSpine.TidalProbe.radial_gap
#print axioms HilbertSpine.TidalProbe.mixed_axes
