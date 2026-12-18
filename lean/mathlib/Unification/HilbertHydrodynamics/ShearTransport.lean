import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# What a stationary sensor can learn by waiting

For a velocity of the form (U(t,Y,Z), V(Z), 0), independent of the first
coordinate, divergence is zero. With constant pressure the only nontrivial
Euler equation is U_t + V U_Y = 0. Here it has an explicit smooth solution.
For viscosity we compute the spatial operator at the initial instant only.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Real

def drift (b z : ℝ) := -2 * b * sin (2 * z)

def profile (L : ℕ) (a y z : ℝ) :=
  2 * cos (y + 2 * z) + 2 * a * (cos (y + 4 * z) - cos (y + (4 + 2 * L) * z))

def carried (L : ℕ) (b a t y z : ℝ) := profile L a (y - t * drift b z) z

theorem shifted_derivative (f : ℝ → ℝ) (hf : Differentiable ℝ f) (v y t : ℝ) :
    deriv (fun s => f (y - s * v)) t +
      v * deriv (fun w => f (w - t * v)) y = 0 := by
  have ht : HasDerivAt (fun s => f (y - s * v)) (deriv f (y - t * v) * (0 - 1 * v)) t :=
    (hf (y - t * v)).hasDerivAt.comp t
      ((hasDerivAt_const t y).sub ((hasDerivAt_id' t).mul_const v))
  have hy : HasDerivAt (fun w => f (w - t * v)) (deriv f (y - t * v) * 1) y :=
    (hf (y - t * v)).hasDerivAt.comp y ((hasDerivAt_id' y).sub_const (t * v))
  rw [ht.deriv, hy.deriv]
  ring

theorem euler_transport (L : ℕ) (b a t y z : ℝ) :
    deriv (fun s => carried L b a s y z) t +
      drift b z * deriv (fun w => carried L b a t w z) y = 0 := by
  exact shifted_derivative (fun w => profile L a w z) (by unfold profile; fun_prop)
    (drift b z) y t

/-- Along every plane in a uniform grid, the complete Euler observation
history is independent of the hidden coefficient, even at negative times. -/
theorem all_times (L : ℕ) (b a c t y z : ℝ) (j : ℤ)
    (hz : 2 * (L : ℝ) * z = (j : ℝ) * (2 * π)) :
    carried L b a t y z = carried L b c t y z := by
  have he (q : ℝ) : cos (q + (4 + 2 * L) * z) = cos (q + 4 * z) := by
    rw [show q + (4 + 2 * L) * z = (q + 4 * z) + (j : ℝ) * (2 * π) by rw [← hz]; ring,
      Real.cos_add_int_mul_two_pi]
  simp [carried, profile, he]

/-- A displaced readout at time t. The measuring site follows the
known common drift in Y, offset by half a grid spacing in Z. -/
theorem displaced (L : ℕ) (h : 0 < L) (b t : ℝ) :
    let z := π / (2 * L)
    let y := -4 * z + t * drift b z
    carried L b 1 t y z - carried L b (-1) t y z = 8 := by
  have hn : (L : ℝ) ≠ 0 := by positivity
  let z := π / (2 * L)
  have h₁ : -4 * z + 4 * z = 0 := by ring
  have h₂ : -4 * z + (4 + 2 * L) * z = π := by
    unfold z
    field_simp
    ring
  change carried L b 1 t (-4 * z + t * drift b z) z -
    carried L b (-1) t (-4 * z + t * drift b z) z = 8
  simp only [carried, profile, add_sub_cancel_right, h₁, h₂, cos_zero, cos_pi]
  ring

def laplaceOrigin (f : ℝ → ℝ → ℝ) :=
  deriv (deriv (fun y => f y 0)) 0 + deriv (deriv (fun z => f 0 z)) 0

theorem line_second (L : ℕ) (a d e : ℝ) :
    deriv (deriv (fun s => profile L a (d*s) (e*s))) 0 =
      -2 * (d+2*e)^2 + 2*a*((d+(4+2*L)*e)^2 - (d+4*e)^2) := by
  let f := fun (k s : ℝ) => cos (d*s + k*(e*s))
  let g := fun (k s : ℝ) => -sin (d*s + k*(e*s)) * (d+k*e)
  have h (k s : ℝ) : HasDerivAt (f k) (g k s) s := by
    simpa [f, g] using (((hasDerivAt_id' s).const_mul d).add
      (((hasDerivAt_id' s).const_mul e).const_mul k)).cos
  have h' (k : ℝ) : HasDerivAt (g k) (-(d+k*e)^2) 0 := by
    rw [show -(d + k * e)^2 = (-(k * e) + -d) * (d + k * e) by ring]
    simpa [g] using (((((hasDerivAt_id' (0:ℝ)).const_mul d).add
      (((hasDerivAt_id' (0:ℝ)).const_mul e).const_mul k)).sin).neg.mul_const (d+k*e))
  have hd : deriv (fun s => profile L a (d*s) (e*s)) =
      fun s => 2 * g 2 s + 2*a * (g 4 s - g (4+2*L) s) := by
    funext s
    exact (((h 2 s).const_mul 2).add (((h 4 s).sub (h (4+2*L) s)).const_mul (2*a))).deriv
  rw [hd]
  refine Eq.trans (((h' 2).const_mul 2).add (((h' 4).sub (h' (4+2*L))).const_mul (2*a))).deriv ?_
  ring

theorem laplace_value (L : ℕ) (a : ℝ) :
    laplaceOrigin (profile L a) = -10 + 2*a*((4+2*L)^2 - 16) := by
  have hy := line_second L a 1 0
  have hz := line_second L a 0 1
  simp only [one_mul, zero_mul] at hy hz
  unfold laplaceOrigin
  rw [hy, hz]
  ring

/-- At the origin the shared advecting velocity is zero. For a classical
viscous solution with these initial data this is its first-component RHS. -/
def initialRate (L : ℕ) (b a ν : ℝ) :=
  -drift b 0 * deriv (fun y => profile L a y 0) 0 + ν * laplaceOrigin (profile L a)

theorem viscous_gap (L : ℕ) (b ν : ℝ) :
    initialRate L b 1 ν - initialRate L b (-1) ν = 4*ν*((4+2*L)^2 - 16) := by
  simp only [initialRate, laplace_value, drift, mul_zero, sin_zero, neg_zero, zero_mul, zero_add]
  ring

open Filter Set
open scoped Topology

/-- A uniform spatial Lipschitz bound would cap the hidden contrast.
The fixed gap of eight requires gradients growing with grid resolution. -/
theorem spatial_cost {L : ℕ} (h : 0 < L) (b t B : ℝ)
    (bound : ∀ a y z : ℝ, |a| = 1 →
      |carried L b a t y z - carried L b a t y 0| ≤ B * |z|) :
    8 * L ≤ B * π := by
  let z := π / (2 * L)
  let y := -4 * z + t * drift b z
  have hz : 0 < z := by unfold z; positivity
  have h₁ := bound 1 y z (by simp)
  have h₂ := bound (-1) y z (by simp)
  have h₀ := all_times L b 1 (-1) t y 0 0 (by simp)
  have he : carried L b 1 t y z - carried L b (-1) t y z = 8 := displaced L h b t
  rw [abs_of_pos hz, abs_le] at h₁ h₂
  have hi : 8 ≤ 2 * B * z := by linarith
  unfold z at hi
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hi
  linarith

/-- If two time traces agree at zero and satisfy the viscous rates
of the prescribed initial data, waiting separates them immediately.
This is conditional on the indicated derivatives, with no viscous
existence or uniform time bound postulated. -/
theorem waiting {L : ℕ} (h : 0 < L) (b : ℝ) {ν : ℝ} (hν : 0 < ν)
    {f g : ℝ → ℝ} (h0 : f 0 = g 0)
    (hf : HasDerivAt f (initialRate L b 1 ν) 0)
    (hg : HasDerivAt g (initialRate L b (-1) ν) 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < f t := by
  have hd := hf.sub hg
  rw [viscous_gap] at hd
  have hn : (0 : ℝ) < L := by positivity
  have hp : 0 < 4 * ν * ((4 + 2 * L) ^ 2 - 16) := by
    apply mul_pos (by positivity)
    nlinarith
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [ht.eventually (Ioi_mem_nhds hp), self_mem_nhdsWithin] with t ht ha
  change 0 < _root_.slope (f - g) 0 t at ht
  rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, h0, sub_self, sub_zero, sub_zero] at ht
  exact sub_pos.mp ((div_pos_iff_of_pos_right ha).mp ht)

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.shifted_derivative
#print axioms HilbertSpine.ShearSector.euler_transport
#print axioms HilbertSpine.ShearSector.all_times
#print axioms HilbertSpine.ShearSector.displaced
#print axioms HilbertSpine.ShearSector.line_second
#print axioms HilbertSpine.ShearSector.laplace_value
#print axioms HilbertSpine.ShearSector.viscous_gap
#print axioms HilbertSpine.ShearSector.spatial_cost
#print axioms HilbertSpine.ShearSector.waiting
