import Unification.RegistrationSpine.LoopModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local reversible phase response

The differential is with respect to the strength of a pair of controls.
No time parameter or position enters. Only four read channels are used.
The same protocol at different phase preparations can have different
signatures, including a vanishing response.
-/
namespace Unification.RegistrationSpine.SmallSignal
open RecordCone Loop LoopModel Orientation Real Filter
open scoped Topology
noncomputable section

def reading (u : Axis) (q x y : V) (h : ℝ) : ℝ :=
  (run displace (readout (sensor u)) (h • x) (h • y) (q,0)).2

def tangent (q x y : V) : ℝ := ∑ i, y i * (-sin (q i) * x i)

def diagonal (q x : V) : ℝ := tangent q x x

theorem finite (u : Axis) (q x y : V) (h : ℝ) :
    reading u q x y h = ∑ i, h * y i * (cos (q i + h * x i) - cos (q i)) := by
  simp only [reading,difference,zero_add,dotProduct,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,measured,Pi.add_apply]

theorem one_limit (a b c : ℝ) :
    Tendsto (fun h : ℝ => h * c * (cos (a + h*b) - cos a) / h^2)
      (𝓝[≠] 0) (𝓝 (c * (-sin a * b))) := by
  have d : HasDerivAt (fun h : ℝ => cos (a + h*b)) (-sin a * b) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).cos)
  have t := (hasDerivAt_iff_tendsto_slope_zero.mp d).const_mul c
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with h hn
  have ne : h ≠ 0 := hn
  simp only [smul_eq_mul,zero_add,zero_mul,add_zero]
  field_simp

/-- The limit is derived from the measured loop, with both legs scaled. -/
theorem limit (u : Axis) (q x y : V) :
    Tendsto (fun h => reading u q x y h / h^2) (𝓝[≠] 0) (𝓝 (tangent q x y)) := by
  have split (f : Fin 4 → ℝ) (b : ℝ) : (∑ i, f i) / b = ∑ i, f i / b := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  simp only [finite,split,tangent]
  exact tendsto_finsetSum _ fun i _ => one_limit (q i) (x i) (y i)

theorem continuous (q : V) : Continuous (diagonal q) := by
  unfold diagonal tangent
  fun_prop

theorem pairwise (q : V) : Composition.Pairwise (diagonal q) := by
  intro x y z
  simp only [diagonal,tangent,Fin.sum_univ_four,Pi.add_apply]
  ring

theorem scale (q x : V) (r : ℝ) : diagonal q (r • x) = r^2 * diagonal q x := by
  simp only [diagonal,tangent,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gain (q : V) : diagonal q (balanced 1) = -sin (q 0) := by
  simp [diagonal,tangent,Fin.sum_univ_four,balanced]

/-- Quadrature gives unit local gain, although the exact finite response
is oscillatory and even vanishes at strength π. -/
theorem quadrature (u : Axis) (q : V) (hq : q 0 = -(π/2)) (h : ℝ) :
    reading u q (balanced 1) (balanced 1) h = h * sin h := by
  simp [finite,Fin.sum_univ_four,balanced,hq,cos_add]

theorem finite_alias (u : Axis) (q : V) (hq : q 0 = -(π/2)) :
    diagonal q (balanced 1) = 1 ∧ reading u q (balanced 1) (balanced 1) π = 0 := by
  rw [gain,quadrature u q hq,hq]
  simp

end
end Unification.RegistrationSpine.SmallSignal
#print axioms Unification.RegistrationSpine.SmallSignal.finite
#print axioms Unification.RegistrationSpine.SmallSignal.one_limit
#print axioms Unification.RegistrationSpine.SmallSignal.limit
#print axioms Unification.RegistrationSpine.SmallSignal.continuous
#print axioms Unification.RegistrationSpine.SmallSignal.pairwise
#print axioms Unification.RegistrationSpine.SmallSignal.scale
#print axioms Unification.RegistrationSpine.SmallSignal.gain
#print axioms Unification.RegistrationSpine.SmallSignal.quadrature
#print axioms Unification.RegistrationSpine.SmallSignal.finite_alias
