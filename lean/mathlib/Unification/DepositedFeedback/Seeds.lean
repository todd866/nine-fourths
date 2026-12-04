import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform independent, zero-mean signs on equally weighted coordinates.
Dividing the raw dot product by N gives the inner product of the two unit
sign profiles (each coordinate has magnitude 1/√N). -/
namespace Unification.DepositedFeedback.RandomSeeds

/-- Fix any founder sign at each coordinate. At each independent fair draw the
next contribution to the raw dot product is either this sign or its negative. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def signMean (f : ℝ → ℝ) : List Bool → ℝ → ℝ
  | [], z => f z
  | b :: bs, z =>
      (signMean f bs (z + sign b) + signMean f bs (z - sign b)) / 2

theorem signMean_mono {f g : ℝ → ℝ} (h : ∀ z, f z ≤ g z)
    (bs : List Bool) (z : ℝ) : signMean f bs z ≤ signMean g bs z := by
  induction bs generalizing z with
  | nil => exact h z
  | cons b bs ih =>
    simp only [signMean]
    linarith [ih (z + sign b), ih (z - sign b)]

theorem signMean_const_mul (c : ℝ) (f : ℝ → ℝ) (bs : List Bool) (z : ℝ) :
    signMean (fun v => c * f v) bs z = c * signMean f bs z := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih => simp only [signMean, ih]; ring

/-- The fair choice cancels every cross term. This holds conditional on any founder. -/
theorem raw_overlap_second_moment (bs : List Bool) (z : ℝ) :
    signMean (fun s => s^2) bs z = z^2 + (bs.length : ℝ) := by
  induction bs generalizing z with
  | nil => simp [signMean]
  | cons b bs ih =>
    cases b <;> simp [signMean, ih, sign, Nat.cast_add] <;> ring

theorem unit_overlap_second_moment {bs : List Bool} (hN : 0 < bs.length) :
    signMean (fun s => (s / (bs.length : ℝ))^2) bs 0 = 1 / (bs.length : ℝ) := by
  have h : (bs.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hfun : (fun s : ℝ => (s / (bs.length : ℝ))^2) =
      (fun s : ℝ => ((bs.length : ℝ)^2)⁻¹ * s^2) := by
    funext s; ring
  rw [hfun, signMean_const_mul, raw_overlap_second_moment]
  field_simp; ring

/-- Uniform fraction of neutral starts satisfying an absolute-overlap test. -/
noncomputable def largeOverlap (bs : List Bool) : ℝ :=
  signMean (fun s => if (3/4 : ℝ) ≤ |s/(bs.length : ℝ)| then 1 else 0) bs 0

/-- An upper bound on a specified sufficient alignment route. It makes no bound
on trajectories that could form a receiver by a different route. -/
theorem large_overlap_fraction {bs : List Bool} (hN : 0 < bs.length) :
    largeOverlap bs ≤ 16 / (9 * (bs.length : ℝ)) := by
  let indicator (z : ℝ) : ℝ := if (3/4 : ℝ) ≤ |z/(bs.length : ℝ)| then 1 else 0
  have point (z : ℝ) :
      (9/16 : ℝ) * indicator z ≤ (z/(bs.length : ℝ))^2 := by
    dsimp [indicator]
    split_ifs with hz
    · have h := sq_nonneg (|z / (bs.length : ℝ)| - 3/4)
      nlinarith [sq_abs (z/(bs.length : ℝ))]
    · nlinarith [sq_nonneg (z/(bs.length : ℝ))]
  have h := signMean_mono point bs 0
  rw [signMean_const_mul, unit_overlap_second_moment hN] at h
  change (9/16 : ℝ) * largeOverlap bs ≤ _ at h
  calc
    largeOverlap bs ≤ (16/9 : ℝ) * (1 / (bs.length : ℝ)) := by linarith
    _ = _ := by ring

end Unification.DepositedFeedback.RandomSeeds
