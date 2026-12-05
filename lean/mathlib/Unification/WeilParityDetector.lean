import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Origin value and first derivative of a planar oscillator shell

The analytic inputs are the normalized one-dimensional Hermite origin
identities. The squared value at even index 2i is cᵢ / √π, the squared first
derivative at odd index 2i+1 is 2(2i+1)cᵢ / √π, and the opposite parities
vanish. Here cᵢ = choose(2i,i)/4ᶦ. The two Cartesian modes have energy
j+k+1. Starting with these coefficients, we prove the shell sums for every
energy. We use π times the intensity in one chosen derivative direction.
-/

namespace Unification.WeilParityDetector

open Finset

noncomputable def coeff (i : ℕ) : ℝ := i.centralBinom / (4 : ℝ)^i

private theorem coeff_step (i : ℕ) :
    2 * ((i : ℝ) + 1) * coeff (i + 1) = (2 * i + 1) * coeff i := by
  have h : ((i : ℝ) + 1) * ((i+1).centralBinom : ℝ) =
      2 * (2 * i + 1) * (i.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ i
  unfold coeff
  rw [pow_succ]
  field_simp
  nlinarith

private noncomputable def weight (p : ℕ × ℕ) : ℝ := coeff p.1 * coeff p.2

/-- π times the total point intensity in shell 2m+1. -/
noncomputable def pointShell (m : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal m, weight p

private noncomputable def moment (m : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal m, (p.1 : ℝ) * weight p

private theorem twice_moment (m : ℕ) : 2 * moment m = (m : ℝ) * pointShell m := by
  have swap : ∑ p ∈ antidiagonal m, (p.2 : ℝ) * weight p = moment m := by
    simpa [moment, weight, mul_comm] using
      (Finset.Nat.sum_antidiagonal_swap (n := m)
        (f := fun p : ℕ × ℕ => (p.1 : ℝ) * weight p))
  calc
    2 * moment m = moment m + ∑ p ∈ antidiagonal m, (p.2 : ℝ) * weight p := by
      rw [swap, two_mul]
    _ = (m : ℝ) * pointShell m := by
      simp only [moment, pointShell, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro p hp
      have h : (p.1 : ℝ) + p.2 = m := by exact_mod_cast mem_antidiagonal.mp hp
      rw [← add_mul, h]

private theorem moment_step (m : ℕ) :
    2 * moment (m + 1) = 2 * moment m + pointShell m := by
  simp only [moment, pointShell, Finset.Nat.sum_antidiagonal_succ (n := m),
    Nat.cast_zero, zero_mul, zero_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have h := congrArg (fun z : ℝ => z * coeff p.2) (coeff_step p.1)
  dsimp [weight] at *
  push_cast
  linarith only [h]

/-- The convolution of normalized central binomial coefficients is exactly
one at every m. No heat-kernel limit or generating function is assumed. -/
theorem point_convolution (m : ℕ) : pointShell m = 1 := by
  induction m with
  | zero => norm_num [pointShell, weight, coeff, Nat.centralBinom]
  | succ m ih =>
    have h := moment_step m
    rw [twice_moment, twice_moment, ih] at h
    push_cast at h
    have pos : (m : ℝ) + 1 > 0 := by positivity
    nlinarith

/-- π times the x-derivative intensity in shell 2m+2. The x occupation
is odd, and the y occupation is even. -/
noncomputable def derivativeShell (m : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal m, 2 * (2 * (p.1 : ℝ) + 1) * weight p

theorem derivative_convolution (m : ℕ) : derivativeShell m = 2 * (m : ℝ) + 2 := by
  calc
    derivativeShell m = 2 * (2 * moment m + pointShell m) := by
      simp only [derivativeShell, moment, pointShell, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [twice_moment, point_convolution]; ring

noncomputable def pointWeight (n : ℕ) : ℝ :=
  if n % 2 = 1 then pointShell (n / 2) else 0

noncomputable def derivativeWeight (n : ℕ) : ℝ :=
  if n % 2 = 0 ∧ 0 < n then derivativeShell ((n - 1) / 2) else 0

theorem weights_odd (j : ℕ) :
    pointWeight (2*j+1) = 1 ∧ derivativeWeight (2*j+1) = 0 := by
  have ho : (2*j+1) % 2 = 1 := by omega
  simp [pointWeight, derivativeWeight, ho, point_convolution]

theorem weights_even (j : ℕ) :
    pointWeight (2*j+2) = 0 ∧ derivativeWeight (2*j+2) = (2*j+2 : ℕ) := by
  have he : (2*j+2) % 2 = 0 := by omega
  have hd : (2*j+1)/2 = j := by omega
  simp [pointWeight, derivativeWeight, he, hd, derivative_convolution]

/-- On a positive even shell, obtaining unit intensity determines the gain
of the derivative intensity uniquely. -/
theorem unique_even_gain (j : ℕ) (gain : ℝ) :
    pointWeight (2*j+2) + gain * derivativeWeight (2*j+2) = 1 ↔
      gain = (((2*j+2 : ℕ) : ℝ))⁻¹ := by
  obtain ⟨hp, hd⟩ := weights_even j
  rw [hp, hd, zero_add]
  have hn : ((2*j+2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Within the intensity gains n^t, flat response on all the derivative
shells is equivalent to t = -1. The shell n=2 already forces this value. -/
theorem unique_power_gain (t : ℝ) :
    (∀ j : ℕ, pointWeight (2*j+2) + (((2*j+2 : ℕ) : ℝ)^t) *
      derivativeWeight (2*j+2) = 1) ↔ t = -1 := by
  constructor
  · intro h
    have atTwo := (unique_even_gain 0 _).mp (h 0)
    have eq : (2 : ℝ)^t = (2 : ℝ)^(-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      exact atTwo
    exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp eq
  · rintro rfl j
    exact (unique_even_gain j _).2 (Real.rpow_neg_one _)

noncomputable def combinedWeight (n : ℕ) : ℝ :=
  pointWeight n + (n : ℝ)⁻¹ * derivativeWeight n

theorem combined_flat (n : ℕ) (hn : 0 < n) : combinedWeight n = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, n = 2*j+1 ∨ n = 2*j+2 := ⟨(n-1)/2, by omega⟩
  rcases hj with rfl | rfl
  · obtain ⟨hp, hd⟩ := weights_odd j
    simp [combinedWeight, hp, hd]
  · exact (unique_even_gain j _).2 rfl

/-- The cutoff thermal readout is the ordinary geometric ladder. This
identity holds for arbitrary real q, including q=1. -/
theorem thermal_cutoff (q : ℝ) (N : ℕ) :
    (∑ j ∈ range N, combinedWeight (j+1) * q^(j+1)) * (1-q) = q * (1-q^N) := by
  simp only [combined_flat _ (Nat.succ_pos _), one_mul, pow_succ, ← sum_mul]
  have h := geom_sum_mul_neg q N
  linear_combination q * h

end Unification.WeilParityDetector
