import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Geometry of an attractive pair

An Eisenhart lift of the conservative relative angle δ. Coordinates
are (δ,u,v). The potential is an input. We check the metric derivative,
Koszul identity on constant vectors, null geodesic equations and the
transverse curvature component in these coordinates. No spacetime field
equation, equivalence principle or preferred time direction is assumed.
-/

noncomputable section
namespace HilbertSpine.PhaseGeometry

abbrev Vec := Fin 3 → ℝ

def potential (K q : ℝ) := K * (1 - Real.cos q)

def metric (K q : ℝ) (x y : Vec) :=
  x 0*y 0 + x 1*y 2 + x 2*y 1 - 2 * potential K q * x 1 * y 1

/-- In the frame with the cross term shifted away there are two positive
directions and one negative direction, independently of K and q. -/
def frame (K q : ℝ) (x : Vec) : Vec :=
  ![x 0, x 1 + x 2, (x 1 - x 2)/2 + potential K q * (x 1 + x 2)]

theorem signature (K q : ℝ) (x : Vec) :
    metric K q (frame K q x) (frame K q x) = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 := by
  simp [metric, frame]
  ring

theorem nondegenerate {K q : ℝ} {x : Vec}
    (h : ∀ y, metric K q x y = 0) : x = 0 := by
  have a := h ![1,0,0]
  have b := h ![0,1,0]
  have c := h ![0,0,1]
  simp [metric] at a b c
  simp [c] at b
  funext i
  fin_cases i <;> simp_all

def gamma (K q : ℝ) (x y : Vec) : Vec :=
  ![K * Real.sin q * x 1 * y 1, 0,
    -(K * Real.sin q) * (x 0 * y 1 + x 1 * y 0)]

def dg (K q : ℝ) (x y z : Vec) :=
  -2 * K * Real.sin q * x 0 * y 1 * z 1

theorem metric_derivative (K q : ℝ) (x y z : Vec) :
    HasDerivAt (fun h => metric K (q + h*x 0) y z) (dg K q x y z) 0 := by
  have hh := ((hasDerivAt_id' (0 : ℝ)).mul_const (x 0)).const_add q
  unfold metric potential dg
  convert (((((hh.cos.const_sub 1).const_mul K).const_mul 2).mul_const
    (y 1)).mul_const (z 1)).const_sub (y 0*z 0 + y 1*z 2 + y 2*z 1) using 1
  simp only [zero_mul, add_zero, one_mul]
  ring

/-- Coordinate Koszul formula for constant vector fields. -/
theorem koszul (K q : ℝ) (x y z : Vec) :
    2 * metric K q (gamma K q x y) z =
      dg K q x y z + dg K q y x z - dg K q z x y := by
  simp [metric, gamma, dg]
  ring

/-- Tangent and acceleration with u as the affine parameter. -/
def tangent (K q p : ℝ) : Vec := ![p, 1, potential K q - p^2 / 2]
def acceleration (K q p a : ℝ) : Vec := ![a, 0, K * Real.sin q * p - p * a]

theorem lift (K q p a : ℝ) :
    metric K q (tangent K q p) (tangent K q p) = 0 ∧
    (acceleration K q p a + gamma K q (tangent K q p) (tangent K q p) = 0 ↔
      a = -K * Real.sin q) := by
  constructor
  · simp [metric, tangent]
    ring
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [tangent, acceleration, gamma] at h0
    linarith
  · rintro rfl
    funext i
    fin_cases i <;> simp [tangent, acceleration, gamma]
    ring

/-- Convention R(x,y)z = ∇x∇y z - ∇y∇x z for constant vector fields. -/
def curvature (K q : ℝ) (x y z : Vec) (i : Fin 3) : ℝ :=
  deriv (fun h => gamma K (q + h*x 0) y z i) 0 -
  deriv (fun h => gamma K (q + h*y 0) x z i) 0 +
  gamma K q x (gamma K q y z) i - gamma K q y (gamma K q x z) i

def tidal (K q : ℝ) := curvature K q ![1,0,0] ![0,1,0] ![0,1,0] 0

theorem transverse (K q : ℝ) : tidal K q = K * Real.cos q := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).const_add q).sin).const_mul K).deriv
  simpa [tidal, curvature, gamma] using h

/-- The acceleration vanishes at both equilibria. Their tidal responses
have opposite signs. A nonzero globally attractive response is impossible. -/
theorem sign_change (K : ℝ) :
    tidal K 0 = K ∧ tidal K Real.pi = -K ∧
    ((∀ q, 0 ≤ tidal K q) ↔ K = 0) := by
  refine ⟨by simp [transverse], by simp [transverse], ?_⟩
  constructor
  · intro h
    have p := h 0
    have n := h Real.pi
    rw [transverse, Real.cos_zero] at p
    rw [transverse, Real.cos_pi] at n
    linarith
  · rintro rfl
    simp [transverse]

section Hilbert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Choose one phase direction in a real inner product space of arbitrary
dimension. This force is the negative gradient of the pulled-back potential. -/
def force (K : ℝ) (d x : E) := (-K * Real.sin (inner ℝ d x)) • d

theorem potential_gradient (K : ℝ) (d x y : E) :
    HasDerivAt (fun s : ℝ => potential K (inner ℝ d (x + s • y)))
      (-inner ℝ (force K d x) y) 0 := by
  have hh := ((hasDerivAt_id' (0 : ℝ)).mul_const (inner ℝ d y)).const_add (inner ℝ d x)
  simp only [inner_add_right, inner_smul_right, potential, force, real_inner_smul_left]
  convert (hh.cos.const_sub 1).const_mul K using 1
  simp only [zero_mul, add_zero, one_mul]
  ring

/-- The derivative is minus the transverse curvature of the lifted
one-angle system on the chosen direction, and zero on its orthogonal
complement. This allows infinitely many inactive directions. -/
theorem force_response (K : ℝ) (d x y : E) :
    HasDerivAt (fun s : ℝ => force K d (x + s • y))
      ((-tidal K (inner ℝ d x) * inner ℝ d y) • d) 0 := by
  have hh := ((hasDerivAt_id' (0 : ℝ)).mul_const (inner ℝ d y)).const_add (inner ℝ d x)
  simp only [force, inner_add_right, inner_smul_right, transverse]
  convert ((hh.sin.const_mul (-K)).smul_const d) using 1
  simp only [zero_mul, add_zero, one_mul]
  module

/-- A unit direction gives exactly the acceleration from the null lift. -/
theorem projected_lift (K : ℝ) (d x w : E) (hd : ‖d‖ = 1) :
    let q := inner ℝ d x
    let p := inner ℝ d w
    acceleration K q p (inner ℝ d (force K d x)) +
      gamma K q (tangent K q p) (tangent K q p) = 0 := by
  apply (lift K _ _ _).2.mpr
  simp [force, inner_smul_right, hd]

end Hilbert

end HilbertSpine.PhaseGeometry

#print axioms HilbertSpine.PhaseGeometry.signature
#print axioms HilbertSpine.PhaseGeometry.nondegenerate
#print axioms HilbertSpine.PhaseGeometry.metric_derivative
#print axioms HilbertSpine.PhaseGeometry.koszul
#print axioms HilbertSpine.PhaseGeometry.lift
#print axioms HilbertSpine.PhaseGeometry.transverse
#print axioms HilbertSpine.PhaseGeometry.sign_change
#print axioms HilbertSpine.PhaseGeometry.potential_gradient
#print axioms HilbertSpine.PhaseGeometry.force_response
#print axioms HilbertSpine.PhaseGeometry.projected_lift
