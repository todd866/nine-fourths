import Unification.HilbertHydrodynamics.ShearTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A passive probe on a diagonal rail

In the YZ plane the fluid velocity is (V, 0). Assume a fixed 45° rail,
isotropic linear drag, negligible inertia and no feedback on the flow.
The allowed velocity (w, w) minimizes squared slip at w = V/2.
The rail supplies a normal reaction with zero power. A free tracer
instead stays at its initial Z and sees a constant transported value.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Real

/-- Squared slip along the rail, completed about its unique minimizer. -/
theorem rail_projection (v w : ℝ) :
    (v - w)^2 + (0 - w)^2 = v^2 / 2 + 2 * (w - v / 2)^2 := by
  ring

/-- The residual slip is orthogonal to the slider velocity. -/
theorem rail_drag_power (v : ℝ) :
    (v - v / 2) * (v / 2) + (0 - v / 2) * (v / 2) = 0 := by
  ring

def railZ (b t : ℝ) := arctan (exp (-2 * b * t))

def railY (b t : ℝ) := -π / 2 + (railZ b t - π / 4)

theorem railZ_zero (b : ℝ) : railZ b 0 = π / 4 := by
  simp [railZ, arctan_one]

theorem railY_zero (b : ℝ) : railY b 0 = -π / 2 := by
  simp [railY, railZ_zero]

theorem railZ_deriv (b t : ℝ) :
    HasDerivAt (railZ b) (drift b (railZ b t) / 2) t := by
  have h (u : ℝ) : sin (2 * arctan u) = 2 * (u / (1 + u^2)) := by
    rw [sin_two_mul, sin_arctan, cos_arctan, mul_assoc, div_mul_div_comm,
      mul_one, ← sq, Real.sq_sqrt (by positivity)]
  convert ((hasDerivAt_id' t).const_mul (-2 * b)).exp.arctan using 1
  · rfl
  unfold drift railZ
  rw [h]
  ring

theorem railY_deriv (b t : ℝ) :
    HasDerivAt (railY b) (drift b (railZ b t) / 2) t := by
  exact ((railZ_deriv b t).sub_const (π / 4)).const_add (-π / 2)

/-- A free tracer follows (V, 0) in YZ and samples its initial value forever. -/
theorem tracer_readout (L : ℕ) (b a t y z : ℝ) :
    carried L b a t (y + t * drift b z) z = profile L a y z := by
  simp [carried]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.rail_projection
#print axioms HilbertSpine.ShearSector.rail_drag_power
#print axioms HilbertSpine.ShearSector.railZ_zero
#print axioms HilbertSpine.ShearSector.railY_zero
#print axioms HilbertSpine.ShearSector.railZ_deriv
#print axioms HilbertSpine.ShearSector.railY_deriv
#print axioms HilbertSpine.ShearSector.tracer_readout
