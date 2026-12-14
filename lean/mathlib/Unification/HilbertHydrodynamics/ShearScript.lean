import Unification.HilbertHydrodynamics.ShearRail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A constant-speed control for the rail

The imposed path is Y = -π/2 - t and Z = π/4 - t. A clock set from the
grid size chooses a single sample. Neither path nor threshold depends on
the drift parameter or the hidden sign. The control assumes a prescribed
flow and a local U readout. An actuator may have to supply work.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Real

/-- The two high phases differ by a whole number of turns minus 1/10. -/
theorem script_signal (L m : ℕ) (hL : L = 4 * m) (b a t : ℝ)
    (ht : (L : ℝ) * t = 1 / 20) :
    let v := drift b (π / 4 - t)
    carried L b a t (-π / 2 - t) (π / 4 - t) =
      2 * cos (-3 * t - t * v) - 4 * a * cos (-5 * t - t * v - 1 / 20) * sin (1 / 20) := by
  let v := drift b (π / 4 - t)
  let x := -π / 2 - t - t * v
  let z := π / 4 - t
  have hl : (L : ℝ) = 4 * (m : ℝ) := by exact_mod_cast hL
  have phase : 2 * (L : ℝ) * z = m * (2 * π) - 1 / 10 := by
    unfold z
    linear_combination π / 2 * hl - 2 * ht
  have shift : x + (4 + 2 * L) * z = x + 4 * z - 1 / 10 + m * (2 * π) := by
    linear_combination phase
  change 2 * cos (x + 2 * z) + 2 * a * (cos (x + 4 * z) - cos (x + (4 + 2 * L) * z)) = _
  rw [shift, cos_add_nat_mul_two_pi, cos_sub_cos]
  rw [show x + 2 * z = -3 * t - t * v by unfold x z; ring,
      show (x + 4 * z + (x + 4 * z - 1 / 10)) / 2 =
        (-5 * t - t * v - 1 / 20) + π / 2 by unfold x z; ring,
      sin_add_pi_div_two, show (x + 4 * z - (x + 4 * z - 1 / 10)) / 2 = 1 / 20 by ring]
  unfold v
  ring

/-- Uniform separation of the two readouts about the threshold 2. -/
theorem script_margin (d e a : ℝ) (hd : |d| ≤ 7 / 80) (he : |e| ≤ 13 / 80)
    (ha : a = 1 ∨ a = -1) :
    189 / 1000 ≤ a * (2 - (2 * cos d - 4 * a * cos e * sin (1 / 20))) := by
  have lower (x r : ℝ) (h : |x| ≤ r) : 1 - r^2 / 2 ≤ cos x := by
    have hx : x^2 ≤ r^2 := sq_le_sq.mpr (h.trans (le_abs_self r))
    linarith only [hx, one_sub_sq_div_two_le_cos (x := x)]
  have hs : (1 : ℝ) / 20 - (1 / 20)^3 / 6 ≤ sin (1 / 20) := by
    have h := le_of_abs_le (abs_sub_sin_le (1 / 20))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)] at h
    linarith only [h]
  have hc := lower e _ he
  have hp := mul_le_mul hc hs (by norm_num) (by linarith only [hc])
  rcases ha with rfl | rfl <;> linarith only [hp, lower d _ hd, cos_le_one d]

/-- One fixed-speed sample recovers the sign for every allowed drift,
including zero and reversed drift. Only the sampling time uses L. -/
theorem script_threshold (L m : ℕ) (hL : L = 4 * m) (h : 0 < L)
    (b a : ℝ) (hb : |b| ≤ 2) (ha : a = 1 ∨ a = -1) :
    let t := 1 / (20 * (L : ℝ))
    189 / 1000 ≤ a * (2 - carried L b a t (-π / 2 - t) (π / 4 - t)) := by
  let t := 1 / (20 * (L : ℝ))
  have hl : (4 : ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
  have ht : (L : ℝ) * t = 1 / 20 := by
    have hn : (L : ℝ) ≠ 0 := by positivity
    unfold t
    field_simp
  have hp : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1 / 80 := by
    unfold t
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hl])
  let v := drift b (π / 4 - t)
  have hv : |v| ≤ 4 := by
    unfold v drift
    rw [abs_mul, abs_mul]
    have hs := abs_sin_le_one (2 * (π / 4 - t))
    have h₁ := mul_le_mul hb hs (abs_nonneg _) (by norm_num)
    norm_num
    linarith only [h₁]
  have htv := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hp
  have hvt := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hp
  change 189 / 1000 ≤ a * (2 - carried L b a t (-π / 2 - t) (π / 4 - t))
  rw [script_signal L m hL b a t ht]
  apply script_margin _ _ a _ _ ha
  · change |-3 * t - t * v| ≤ 7 / 80
    exact abs_le.mpr (by constructor <;> linarith only [htv, hvt, hp, hu])
  · change |-5 * t - t * v - 1 / 20| ≤ 13 / 80
    exact abs_le.mpr (by constructor <;> linarith only [htv, hvt, hp, hu])

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.script_signal
#print axioms HilbertSpine.ShearSector.script_margin
#print axioms HilbertSpine.ShearSector.script_threshold
