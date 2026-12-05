import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Distinguishing third-turn shifts in a two-harmonic clock

The observable is a complex amplitude, including both quadratures. A third-turn
shift fixes the cubic contribution exactly. Two samples with a calibrated delay
also recover an initial phase in the presence of any nonzero fundamental.
-/

namespace Unification.ClockAliasReadout

def signal (a b z : ℂ) : ℂ := a * z + b * z ^ 3

theorem third_shift_difference (a b z η : ℂ) (hη : η ^ 3 = 1) :
    signal a b (η * z) - signal a b z = a * z * (η - 1) := by
  simp only [signal, mul_pow, hη, one_mul]
  ring

theorem third_shift_distance (a b z η : ℂ) (hz : ‖z‖ = 1) (hη : η ^ 3 = 1) :
    ‖signal a b (η * z) - signal a b z‖ = ‖a‖ * ‖η - 1‖ := by
  rw [third_shift_difference a b z η hη, norm_mul, norm_mul, hz, mul_one]

theorem third_shift_invisible_iff (a b z η : ℂ) (hz : z ≠ 0) (hη : η ^ 3 = 1)
    (hne : η ≠ 1) : signal a b (η * z) = signal a b z ↔ a = 0 := by
  rw [← sub_eq_zero, third_shift_difference a b z η hη]
  simp [hz, sub_ne_zero.mpr hne]

/-- Eliminating the cubic contribution uses the same two recorded amplitudes
at every input phase. -/
theorem delayed_difference (a b z r : ℂ) :
    r ^ 3 * signal a b z - signal a b (r * z) = ((r ^ 3 - r) * a) * z := by
  unfold signal
  ring

theorem two_samples_injective (a b r : ℂ) (ha : a ≠ 0) (hr : r ^ 3 ≠ r) :
    Function.Injective (fun z : ℂ ↦ (signal a b z, signal a b (r * z))) := by
  intro z w h
  have h₀ : signal a b z = signal a b w := congrArg Prod.fst h
  have h₁ : signal a b (r * z) = signal a b (r * w) := congrArg Prod.snd h
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hr) ha)
  rw [← delayed_difference, ← delayed_difference, h₀, h₁]

#print axioms third_shift_difference
#print axioms third_shift_distance
#print axioms third_shift_invisible_iff
#print axioms two_samples_injective

end Unification.ClockAliasReadout
