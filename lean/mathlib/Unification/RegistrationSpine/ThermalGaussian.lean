import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Integral

/-!
# Normalization of a coupled two-mode Gaussian

The first complex variable may be translated by a continuous function
of the second. Both integrability and the value of the full product
integral are checked before using Fubini.
-/
namespace Unification.RegistrationSpine.ThermalGaussian
open MeasureTheory Real
noncomputable section

def bell (a : ℝ) (z : ℂ) := exp (-a * Complex.normSq z)

theorem split (a : ℝ) (z : ℂ) :
    bell a z = exp (-a * z.re^2) * exp (-a * z.im^2) := by
  rw [bell,← exp_add,Complex.normSq_apply]
  congr 1
  ring

theorem integrable_bell {a : ℝ} (ha : 0 < a) : Integrable (bell a) := by
  have t := integrable_exp_neg_mul_sq ha
  have k := Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable
    (t.mul_prod t)
  have eq : bell a = (fun x : ℝ × ℝ => exp (-a*x.1^2) * exp (-a*x.2^2)) ∘
      Complex.measurableEquivRealProd := by
    funext z
    exact split a z
  rw [eq]
  exact k

theorem mass_bell {a : ℝ} (ha : 0 < a) : (∫ z : ℂ, bell a z) = π/a := by
  let g := fun x : ℝ => exp (-a*x^2)
  have t := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun x : ℝ × ℝ => g x.1 * g x.2)
  simp only [Complex.measurableEquivRealProd_apply] at t
  simp only [split]
  refine t.trans ?_
  refine (integral_prod_mul (μ := volume) (ν := volume) g g).trans ?_
  unfold g
  rw [integral_gaussian,← sq,sq_sqrt (by positivity)]

def coupled (a b : ℝ) (k : ℂ) (x : ℂ × ℂ) := bell a (x.1+k*x.2) * bell b x.2

theorem section_mass {a : ℝ} (ha : 0 < a) (b : ℝ) (k w : ℂ) :
    (∫ z : ℂ, coupled a b k (z,w)) = π/a * bell b w := by
  simp only [coupled]
  rw [integral_mul_const,integral_add_right_eq_self,mass_bell ha]

theorem integrable_coupled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℂ) :
    Integrable (coupled a b k) := by
  have c : Continuous (coupled a b k) := by
    unfold coupled bell
    fun_prop
  apply (integrable_prod_iff' c.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun w =>
      ((integrable_bell ha).comp_add_right (k*w)).mul_const (bell b w)
  have nn (z w : ℂ) : ‖coupled a b k (z,w)‖ = coupled a b k (z,w) := by
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold coupled bell
    positivity
  simp only [nn,section_mass ha]
  exact (integrable_bell hb).const_mul _

theorem integral_coupled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℂ) :
    (∫ x : ℂ × ℂ, coupled a b k x) = (π/a)*(π/b) := by
  refine (integral_prod_symm _ (integrable_coupled ha hb k)).trans ?_
  simp only [section_mass ha]
  rw [integral_const_mul,mass_bell hb]

end
end Unification.RegistrationSpine.ThermalGaussian
#print axioms Unification.RegistrationSpine.ThermalGaussian.split
#print axioms Unification.RegistrationSpine.ThermalGaussian.integrable_bell
#print axioms Unification.RegistrationSpine.ThermalGaussian.mass_bell
#print axioms Unification.RegistrationSpine.ThermalGaussian.section_mass
#print axioms Unification.RegistrationSpine.ThermalGaussian.integrable_coupled
#print axioms Unification.RegistrationSpine.ThermalGaussian.integral_coupled
