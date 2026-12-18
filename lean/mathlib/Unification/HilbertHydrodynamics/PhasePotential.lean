import Unification.HilbertHydrodynamics.TidalProbe
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A gravitational potential represented by a continuum of phases

At fixed scale s the phase is 2 s r x, with Gaussian weight in x.
A second Gaussian weight over s gives the Plummer potential. Here r is
an assigned spatial distance, never a time. The scale distribution,
Euclidean dimension, sign and source strength are inputs. This representation
does not turn independent prime clocks into a gravitational field.
-/

noncomputable section
namespace HilbertSpine.PhasePotential

open Real Filter MeasureTheory
open scoped Topology

def wave (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * x) * Complex.exp (-(1 : ℂ) * x^2)

def coherence (s r : ℝ) := (wave (2*s*r) / wave 0).re

theorem wave_value (t : ℝ) :
    wave t = (π : ℂ) ^ (1/2 : ℂ) * Complex.exp (-((t : ℂ)^2)/4) := by
  simpa only [wave, div_one, mul_one] using
    fourierIntegral_gaussian (b := 1) (by simp) (t : ℂ)

theorem coherence_eq (s r : ℝ) :
    coherence s r = Real.exp (-(r^2)*s^2) := by
  have hπ : (π : ℂ) ^ (1/2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  unfold coherence
  rw [wave_value, wave_value]
  simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, Complex.exp_zero, mul_one, mul_div_cancel_left₀ _ hπ]
  have e : -((↑(2*s*r) : ℂ)^2)/4 = ↑(-(r^2)*s^2) := by push_cast; ring
  rw [e, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Three independent copies in the assigned Cartesian coordinates give
the same radial kernel, regardless of the direction of displacement. -/
theorem isotropic (s x y z : ℝ) :
    coherence s x * coherence s y * coherence s z = coherence s (√(x^2+y^2+z^2)) := by
  simp only [coherence_eq]
  rw [Real.sq_sqrt (by positivity), ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- This is an iterated integral. No formal exchange of limits or derivatives
with either integral is required. -/
def kernel (a r : ℝ) :=
  (∫ s : ℝ, Real.exp (-(a^2)*s^2) * coherence s r) / √π

def radius (a r : ℝ) := √(a^2+r^2)

theorem kernel_integrable {a r : ℝ} (h : 0 < a^2+r^2) :
    Integrable (fun s : ℝ => Real.exp (-(a^2)*s^2) * coherence s r) := by
  have he (s : ℝ) : Real.exp (-(a^2)*s^2) * coherence s r =
      Real.exp (-(a^2+r^2)*s^2) := by
    rw [coherence_eq, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact integrable_exp_neg_mul_sq h

/-- At (0,0) both expressions use Lean's totalized conventions. Only
the integrable cases above have the interpretation of an overlap. -/
theorem kernel_eq (a r : ℝ) :
    kernel a r = 1 / radius a r := by
  have h (s : ℝ) : Real.exp (-(a^2)*s^2) * coherence s r =
      Real.exp (-(a^2+r^2)*s^2) := by
    rw [coherence_eq, ← Real.exp_add]
    congr 1
    ring
  unfold kernel radius
  simp_rw [h]
  rw [integral_gaussian, Real.sqrt_div Real.pi_pos.le]
  rw [div_right_comm, div_self (Real.sqrt_pos.2 Real.pi_pos).ne']

def potential (μ a r : ℝ) := -μ * kernel a r

def field (μ a r : ℝ) := -μ*r / (radius a r)^3

theorem radius_deriv {a r : ℝ} (h : 0 < a^2+r^2) :
    HasDerivAt (radius a) (r / radius a r) r := by
  convert ((((hasDerivAt_id' r).pow 2).const_add (a^2)).sqrt h.ne') using 1
  · rfl
  simp [radius]
  field_simp

theorem attraction (μ : ℝ) {a r : ℝ} (h : 0 < a^2+r^2) :
    HasDerivAt (potential μ a) (-field μ a r) r := by
  have hD : 0 < radius a r := Real.sqrt_pos.mpr h
  have he : potential μ a = fun t => -μ / radius a t := by
    funext t
    rw [potential, kernel_eq, ← mul_div_assoc, mul_one]
  rw [he]
  convert (hasDerivAt_const r (-μ)).fun_div (radius_deriv h) hD.ne' using 1
  unfold field
  field_simp
  ring

/-- Radial slope of the acceleration. Positive means stretching. -/
theorem tide (μ : ℝ) {a r : ℝ} (h : 0 < a^2+r^2) :
    HasDerivAt (field μ a) (μ*(2*r^2-a^2)/(radius a r)^5) r := by
  have hD : 0 < radius a r := Real.sqrt_pos.mpr h
  have hsq : radius a r ^ 2 = a^2+r^2 := Real.sq_sqrt h.le
  convert ((hasDerivAt_id' r).const_mul (-μ)).fun_div ((radius_deriv h).pow 3)
    (pow_ne_zero 3 hD.ne') using 1
  · rfl
  simp [Pi.pow_apply]
  field_simp
  nlinarith only [congrArg (fun t => μ*t) hsq]

/-- The three-dimensional radial divergence equation for the acceleration.
In gravitational units μ = G M, the right side is -4 π G times the
Plummer density. Only the radial identity away from zero is asserted. -/
theorem radial_poisson (μ a : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (field μ a) r + 2 * field μ a r / r = -3 * μ * a^2 / (radius a r)^5 := by
  have h : 0 < a^2+r^2 := by positivity
  have hD : 0 < radius a r := Real.sqrt_pos.mpr h
  have hsq : radius a r ^ 2 = a^2+r^2 := Real.sq_sqrt h.le
  rw [(tide μ h).deriv, field]
  field_simp
  nlinarith only [congrArg (fun t => μ*t) hsq]

/-- Overall feature weight is finite at positive core width and becomes
unbounded as the core shrinks. The spatial overlap is not normalized. -/
theorem core {a : ℝ} (ha : 0 < a) : kernel a 0 = 1 / a := by
  simp [kernel_eq, radius, Real.sqrt_sq ha.le]

/-- Beyond the zero of the radial tide, even the softened source requires
some non-restoring response in any such expansion. -/
theorem needs_stretch {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ι → ℝ} {d : ι → E} {x y : E} {μ a r : ℝ} (hμ : 0 < μ)
    (hr : 0 < r) (hs : a^2 < 2*r^2)
    (hm : HasSum (fun i => TidalProbe.response (K i) (d i) x y) (deriv (field μ a) r)) :
    ∃ i, PhaseGeometry.tidal (K i) (inner ℝ (d i) x) < 0 := by
  by_contra! h
  have hneg := TidalProbe.restoring h hm
  have hp : 0 < a^2+r^2 := by positivity
  rw [(tide μ hp).deriv] at hneg
  exact (not_lt_of_ge hneg) (div_pos (mul_pos hμ (sub_pos.mpr hs))
    (pow_pos (Real.sqrt_pos.mpr hp) 5))

/-- At fixed nonzero spatial radius, take the core width down to zero. -/
theorem point_limit (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => field μ a r) (𝓝[>] 0) (𝓝 (-μ / r^2)) := by
  have hc : ContinuousAt (fun a => field μ a r) 0 := by
    have hd : Continuous (fun a : ℝ => radius a r ^ 3) := by
      unfold radius
      fun_prop
    have hn : 0 < radius 0 r := Real.sqrt_pos.mpr (by positivity)
    have hzero : radius 0 r ^ 3 ≠ 0 := pow_ne_zero _ hn.ne'
    exact (show ContinuousAt (fun _ : ℝ => -μ*r) (0 : ℝ) from continuousAt_const).div
      hd.continuousAt hzero
  have he : field μ 0 r = -μ / r^2 := by
    simp only [field, radius, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq hr.le]
    field_simp
  rw [← he]
  exact hc.continuousWithinAt

end HilbertSpine.PhasePotential

#print axioms HilbertSpine.PhasePotential.wave_value
#print axioms HilbertSpine.PhasePotential.coherence_eq
#print axioms HilbertSpine.PhasePotential.kernel_integrable
#print axioms HilbertSpine.PhasePotential.kernel_eq
#print axioms HilbertSpine.PhasePotential.radius_deriv
#print axioms HilbertSpine.PhasePotential.attraction
#print axioms HilbertSpine.PhasePotential.tide
#print axioms HilbertSpine.PhasePotential.radial_poisson
#print axioms HilbertSpine.PhasePotential.isotropic
#print axioms HilbertSpine.PhasePotential.core
#print axioms HilbertSpine.PhasePotential.needs_stretch
#print axioms HilbertSpine.PhasePotential.point_limit
