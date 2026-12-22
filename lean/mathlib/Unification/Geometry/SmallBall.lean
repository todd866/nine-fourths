import Unification.EntanglementEquilibrium
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Jacobson's coefficient in four dimensions: `Ω₂ ℓ⁴/(4² - 1) = 4πℓ⁴/15` -/

namespace Unification.Geometry.SmallBall

open Real
open Unification.EntanglementEquilibrium (unitSphereArea areaDeficitCoefficient)

/-- **THEOREM**. `Ω₂ = unitSphereArea 3 = 4π`. -/
theorem unitSphereArea_three : unitSphereArea 3 = 4 * π := by
  have hG : Real.Gamma ((3 : ℕ) / 2 : ℝ) = √π / 2 := by
    rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hp : π ^ ((3 : ℕ) / 2 : ℝ) = π * √π := by
    rw [show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  rw [unitSphereArea, hG, hp]
  field_simp
  norm_num

/-- **THEOREM**. Jacobson's coefficient at `d = 4`: `Ω₂ ℓ⁴/(4² − 1) = 4π ℓ⁴/15`. -/
theorem areaDeficitCoefficient_four (ℓ : ℝ) : areaDeficitCoefficient 4 ℓ = 4 * π * ℓ ^ 4 / 15 := by
  rw [areaDeficitCoefficient, show (4 : ℕ) - 1 = 3 from rfl, unitSphereArea_three]
  norm_num

end Unification.Geometry.SmallBall
