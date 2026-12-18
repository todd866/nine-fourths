import Unification.HilbertHydrodynamics.ShearRail

/-!
# Initial diffusion at the rail origin

At the starting point of the diagonal rail both hidden cosines vanish.
Every second derivative along an affine line there is independent of the
hidden amplitude. This concerns the initial profile only.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Real

/-- The curvature of the initial profile along any constant-velocity line
through the rail origin comes entirely from the visible mode. -/
theorem rail_second (m : ℕ) (a : ℝ) {y z : ℝ → ℝ} {d e t : ℝ}
    (hy : ∀ s, HasDerivAt y d s) (hz : ∀ s, HasDerivAt z e s)
    (hyt : y t = -π / 2) (hzt : z t = π / 4) :
    deriv (deriv (fun s => profile (4*m) a (y s) (z s))) t = -2 * (d + 2*e)^2 := by
  let kₘ : ℝ := 4 + 2 * (↑(4*m : ℕ) : ℝ)
  let f := fun (k s : ℝ) => cos (y s + k * z s)
  let g := fun (k s : ℝ) => -sin (y s + k * z s) * (d + k*e)
  have h (k s : ℝ) : HasDerivAt (f k) (g k s) s :=
    ((hy s).add ((hz s).const_mul k)).cos
  have h' (k : ℝ) : HasDerivAt (g k)
      (-(cos (y t + k * z t) * (d + k*e)) * (d + k*e)) t :=
    (((hy t).add ((hz t).const_mul k)).sin).neg.mul_const (d + k*e)
  have hd : deriv (fun s => profile (4*m) a (y s) (z s)) =
      fun s => 2 * g 2 s + 2*a * (g 4 s - g kₘ s) := by
    funext s
    exact (((h 2 s).const_mul 2).add (((h 4 s).sub (h kₘ s)).const_mul (2*a))).deriv
  have h₂ : y t + 2 * z t = 0 := by rw [hyt, hzt]; ring
  have h₄ : y t + 4 * z t = π / 2 := by rw [hyt, hzt]; ring
  have hm : cos (y t + kₘ * z t) = 0 := by
    rw [show y t + kₘ * z t = π / 2 + (m : ℝ) * (2 * π) by
      rw [hyt, hzt]; unfold kₘ; push_cast; ring]
    rw [Real.cos_add_nat_mul_two_pi, cos_pi_div_two]
  rw [hd]
  refine Eq.trans (((h' 2).const_mul 2).add (((h' 4).sub (h' kₘ)).const_mul (2*a))).deriv ?_
  rw [h₂, h₄, hm, cos_zero, cos_pi_div_two]
  ring

theorem rail_yy (m : ℕ) (a : ℝ) :
    deriv (deriv (fun y => profile (4*m) a y (π/4))) (-π/2) = -2 := by
  exact (rail_second m a (fun s => hasDerivAt_id' s)
    (fun s => hasDerivAt_const s (π/4)) (t := -π/2) rfl rfl).trans (by norm_num)

theorem rail_zz (m : ℕ) (a : ℝ) :
    deriv (deriv (fun z => profile (4*m) a (-π/2) z)) (π/4) = -8 := by
  exact (rail_second m a (fun s => hasDerivAt_const s (-π/2))
    (fun s => hasDerivAt_id' s) (t := π/4) rfl rfl).trans (by norm_num)

/-- At the rail origin the initial Laplacian is the same for both signs. -/
theorem rail_diffusion (m : ℕ) (a : ℝ) :
    deriv (deriv (fun y => profile (4*m) a y (π/4))) (-π/2) +
      deriv (deriv (fun z => profile (4*m) a (-π/2) z)) (π/4) = -10 := by
  rw [rail_yy, rail_zz]
  norm_num

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.rail_second
#print axioms HilbertSpine.ShearSector.rail_yy
#print axioms HilbertSpine.ShearSector.rail_zz
#print axioms HilbertSpine.ShearSector.rail_diffusion
