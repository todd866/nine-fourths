import Unification.HilbertHydrodynamics.GateResponse
import Unification.HilbertHydrodynamics.UniformReadout

/-!
# Lossless scattering controlled by a complex reading

The detector value z controls a two-port interaction. Both ports have
the same bare frequency. The last result explains that restriction.
-/

noncomputable section
namespace HilbertSpine.Scattering
open Unification.Primes Unification.PrimePhaseCycles
open scoped ComplexConjugate

def scale (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

theorem scale_pos (z : ℂ) : 0 < scale z := by unfold scale; positivity

theorem scale_sq (z : ℂ) : scale z ^ 2 = 1 + ‖z‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

def mix (z : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((v.1 - conj z * v.2) / scale z, (z * v.1 + v.2) / scale z)

theorem undo (z : ℂ) (v : ℂ × ℂ) : mix (-z) (mix z v) = v := by
  have sn : scale (-z) = scale z := by simp [scale]
  have nz := Complex.ofReal_ne_zero.mpr (scale_pos z).ne'
  have sq : (scale z : ℂ) ^ 2 = 1 + z * conj z := by
    rw [← Complex.ofReal_pow, scale_sq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  apply Prod.ext <;> simp only [mix, sn, map_neg] <;> field_simp <;> rw [sq] <;> ring

theorem balance (z : ℂ) (v : ℂ × ℂ) :
    ‖(mix z v).1‖ ^ 2 + ‖(mix z v).2‖ ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  simp only [mix, norm_div, Complex.norm_real, Real.norm_of_nonneg (scale_pos z).le,
    div_pow, scale_sq, ← add_div]
  rw [div_eq_iff (by positivity)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- With no incoming signal the outgoing amplitude equals z times
the retained amplitude. This relation and balance fix the energy split. -/
theorem fresh (z x : ℂ) :
    (mix z (x, 0)).2 = z * (mix z (x, 0)).1 ∧
    ‖(mix z (x, 0)).1‖ ^ 2 = ‖x‖ ^ 2 / (1 + ‖z‖ ^ 2) ∧
    ‖(mix z (x, 0)).2‖ ^ 2 = ‖z‖ ^ 2 * ‖x‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
  simp only [mix, mul_zero, sub_zero, add_zero, mul_div_assoc, norm_div,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (scale_pos z).le, div_pow,
    mul_pow, scale_sq, and_self]

theorem energy_fraction (z x : ℂ) :
    ‖(mix z (x, 0)).2‖ ^ 2 = fraction z * ‖x‖ ^ 2 := by
  rw [(fresh z x).2.2, fraction, div_mul_eq_mul_div]

/-- A statewise obstruction, independent of the proposed mixer.
Conserving both populations in total and bare energy between two distinct
prime frequencies rules out any net population transfer. -/
theorem distinct_frequencies {p q : Nat.Primes} (hpq : p ≠ q) {x y u v : ℂ}
    (mass : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2)
    (energy : modeEnergy p * ‖u‖ ^ 2 + modeEnergy q * ‖v‖ ^ 2 =
      modeEnergy p * ‖x‖ ^ 2 + modeEnergy q * ‖y‖ ^ 2) :
    ‖u‖ ^ 2 = ‖x‖ ^ 2 ∧ ‖v‖ ^ 2 = ‖y‖ ^ 2 := by
  have ne := sub_ne_zero.mpr (modeEnergy_linearIndependent.injective.ne hpq)
  have h : (modeEnergy p - modeEnergy q) * (‖u‖ ^ 2 - ‖x‖ ^ 2) = 0 := by
    linear_combination energy - modeEnergy q * mass
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ne)
  exact ⟨hu, by linarith⟩

end HilbertSpine.Scattering

#print axioms HilbertSpine.Scattering.scale_pos
#print axioms HilbertSpine.Scattering.scale_sq
#print axioms HilbertSpine.Scattering.undo
#print axioms HilbertSpine.Scattering.balance
#print axioms HilbertSpine.Scattering.fresh
#print axioms HilbertSpine.Scattering.energy_fraction
#print axioms HilbertSpine.Scattering.distinct_frequencies
