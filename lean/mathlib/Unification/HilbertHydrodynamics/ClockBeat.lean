import Unification.HilbertHydrodynamics.ClockPreparation
import Unification.HilbertHydrodynamics.ShearBandStencil

/-!
# Relative phase at the physical shear sites

The vertical index of R n is 2n. Removing the common phase of R 1
therefore leaves the logarithmic rotation at n. The reference is a unit
phase supplied by the preparation, independent of the site's amplitude.
The formula specifies initial data only. The later coupled fluid and
detector obey their own equations.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.PrimeOrbitStates PrimeFlow
open scoped ComplexConjugate

theorem clock_site_rate (n : ℕ) : rate (R n) = Real.log (2 * (n : ℝ)) := by
  have h : R n 2 = (↑(2 * n : ℕ) : ℤ) := by simp [R]
  have hn : (-(↑(2 * n : ℕ) : ℤ)).toNat = 0 := by omega
  unfold rate
  rw [h, hn, Int.toNat_natCast, Nat.cast_zero, Real.log_zero, sub_zero]
  push_cast
  rfl

theorem clock_relative_rate (n : ℕ) (hn : 1 ≤ n) :
    rate (R n) - rate (R 1) = Real.log n := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have href : rate (R 1) = Real.log 2 := by simpa using clock_site_rate 1
  rw [clock_site_rate n, href, Real.log_mul (by norm_num) h]
  ring

theorem clock_site_phase (s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    phase rate s (R n) = phase rate s (R 1) * rotation s n := by
  unfold phase rotation
  rw [← Complex.exp_add, ← clock_relative_rate n hn]
  congr 1
  push_cast
  ring

theorem clock_relative_phase (s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    phase rate s (R n) * conj (phase rate s (R 1)) = rotation s n := by
  rw [clock_site_phase s n hn, mul_right_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, phase_norm]
  simp

theorem primeBand_beat (σ : ℝ) (h : 1 < σ) (s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    primeBand σ h s n =
      -(phase rate s (R n) * conj (phase rate s (R 1)) * prepared σ h n).im := by
  rw [clock_relative_phase s n hn, primeBand, sineChannel, channel_at]
  rfl

/-- The actual transverse velocity coefficient is the prepared real quadrature. -/
theorem clock_beat_velocity (b σ : ℝ) (h : 1 < σ) (s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    W b (primeBand σ h s) (R n) 0 =
      ((-(phase rate s (R n) * conj (phase rate s (R 1)) * prepared σ h n).im : ℝ) : ℂ) := by
  rw [band_velocity, ← primeBand_beat σ h s n hn]
  rfl

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.clock_site_rate
#print axioms HilbertSpine.ShearSector.clock_relative_rate
#print axioms HilbertSpine.ShearSector.clock_site_phase
#print axioms HilbertSpine.ShearSector.clock_relative_phase
#print axioms HilbertSpine.ShearSector.primeBand_beat
#print axioms HilbertSpine.ShearSector.clock_beat_velocity
