/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SpineBridge.MinkowskiInstance

/-!
# Quartic (`4`-volume) growth of lattice causal intervals

In the `3 + 1`-dimensional integer Minkowski lattice (`minkowski_is_instance`), the discrete
causal volume `volume 0 (timePoint T)` of the Alexandrov interval from `0` to `(T, 0, 0, 0)`
grows quartically in the Physlib proper time `τ = SpaceTime.properTime 0 (timePoint T) = T`:
`(1 / 1296) * τ^4 ≤ volume 0 (timePoint T) ≤ 16 * τ^4` for all `T ≥ 1` (and
`τ^4 / 1296 ≤ volume 0 (timePoint T) ≤ (τ + 1)^4` for all `T : ℕ`).

## i. Overview

In `3 + 1`-dimensional continuum Minkowski spacetime, the 4-volume of a causal diamond
between `(0, 0, 0, 0)` and `(T, 0, 0, 0)` is `(π / 24) * T⁴`, scaling as the fourth power
of the proper time `τ = T`. We prove matching two-sided quartic bounds for the discrete
counting volume `RecordSystem.volume` on `minkowski_is_instance`:

- **Upper bound (`lattice_volume_upper_bound`):** every lattice event `(t, x₁, x₂, x₃)`
  between `0` and `(T, 0, 0, 0)` satisfies `0 ≤ t ≤ T` and `|xᵢ| ≤ T / 2`, placing the
  causal interval inside a box of cardinality `(T + 1) * (2 * (T / 2) + 1)^3 ≤ (T + 1)^4`.
- **Lower bound (`lattice_volume_lower_bound`):** for `m = T / 6`, the inscribed hypercube
  `[2m, 4m] × [-m, m]^3` of cardinality `(2m + 1)^4` lies entirely inside the causal
  diamond, because `x₁² + x₂² + x₃² ≤ 3 m² ≤ (2m)² ≤ min(t, T - t)²`.
- **Combined 4-volume scaling (`lattice_volume_grows_as_four_volume`):** expressing `T`
  as Physlib's `SpaceTime.properTime`, the discrete count satisfies exact Θ(τ⁴) bounds.

## ii. Key results

- `timePoint` : the lattice event `(T, 0, ..., 0)` at proper time `T`.
- `properTime_zero_timePoint` : `SpaceTime.properTime 0 (latticeToSpaceTime (timePoint T)) = T`.
- `lattice_volume_upper_bound` : `minkowski_is_instance.volume 0 (timePoint T) ≤ (T + 1) ^ 4`.
- `lattice_volume_lower_bound` : `(2 * (T / 6) + 1) ^ 4 ≤ minkowski_is_instance.volume 0 (timePoint T)`.
- `lattice_volume_grows_as_four_volume` : two-sided Θ(τ⁴) bounds in terms of `SpaceTime.properTime`.

## iii. Table of contents

- A. Pure-time lattice events and Physlib proper time
- B. Upper and lower box bounds on lattice causal volume
- C. Quartic (`4`-volume) growth in proper time

## iv. References

- L. Bombelli, J. Lee, D. Meyer, and R. D. Sorkin, *Space-time as a causal set*,
  Phys. Rev. Lett. 59 (1987), 521–524.
- Physlib: `Physlib.Relativity.Special.ProperTime`.
-/

@[expose] public section

namespace SpineBridge

open Lorentz Vector

/-!

## A. Pure-time lattice events and Physlib proper time

-/

/-- The lattice event `(T, 0, ..., 0)` lying on the future time axis at integer time `T`. -/
def timePoint {d : ℕ} (T : ℕ) : MinkowskiLattice d :=
  fun μ =>
    match μ with
    | Sum.inl _ => (T : ℤ)
    | Sum.inr _ => 0

/-- The Physlib proper time from the origin `0` to `timePoint T` is `T`. -/
lemma properTime_zero_timePoint {d : ℕ} (T : ℕ) :
    SpaceTime.properTime (0 : SpaceTime d) (latticeToSpaceTime (timePoint (d := d) T)) =
      (T : ℝ) := by
  rw [SpaceTime.properTime, sub_zero, minkowskiProduct_toCoord]
  simp only [latticeToSpaceTime_apply, timePoint, Int.cast_natCast, Int.cast_zero,
    MulZeroClass.mul_zero, Finset.sum_const_zero, sub_zero]
  rw [← sq, Real.sqrt_sq (Nat.cast_nonneg T)]

/-!

## B. Upper and lower box bounds on lattice causal volume

-/

/-- Upper bound: every lattice event in the causal interval `[0, (T, 0, 0, 0)]` lies in
`[0, T] × [-(T/2), T/2]³`, so the discrete volume is at most `(T + 1)⁴`. -/
lemma lattice_volume_upper_bound (T : ℕ) :
    minkowski_is_instance.volume 0 (timePoint T) ≤ (T + 1) ^ 4 := by
  let half : ℤ := (T / 2 : ℕ)
  let upperBox : Finset (MinkowskiLattice 3) :=
    Fintype.piFinset fun μ =>
      match μ with
      | Sum.inl _ => Finset.Icc (0 : ℤ) (T : ℤ)
      | Sum.inr _ => Finset.Icc (-half) half
  have hsub : minkowski_is_instance.causalIntervalFinset 0 (timePoint T) ⊆ upperBox := by
    intro c hc
    rw [RecordSystem.mem_causalIntervalFinset, minkowski_is_instance_causal_iff,
      minkowski_is_instance_causal_iff] at hc
    obtain ⟨h0c, hcT⟩ := hc
    have ht0 : (0 : ℝ) ≤ (c (Sum.inl 0) : ℝ) - 0 := by
      simpa [latticeToSpaceTime_zero, timeComponent] using
        ((causallyFollows_iff_norm_sq_and_time _ _).mp h0c).2
    have htT : (0 : ℝ) ≤ (T : ℝ) - (c (Sum.inl 0) : ℝ) := by
      simpa [timePoint, timeComponent] using
        ((causallyFollows_iff_norm_sq_and_time _ _).mp hcT).2
    have hc_ge0 : (0 : ℤ) ≤ c (Sum.inl 0) := by exact_mod_cast (by linarith : (0 : ℝ) ≤ c (Sum.inl 0))
    have hc_leT : c (Sum.inl 0) ≤ (T : ℤ) := by exact_mod_cast (by linarith : (c (Sum.inl 0) : ℝ) ≤ T)
    rw [Fintype.mem_piFinset]
    intro μ
    rcases μ with j | i
    · fin_cases j
      exact Finset.mem_Icc.mpr ⟨hc_ge0, hc_leT⟩
    · have hsp1 : |(c (Sum.inr i) : ℝ)| ≤ (c (Sum.inl 0) : ℝ) := by
        simpa [latticeToSpaceTime_zero, timeComponent] using
          abs_spatial_le_timeComponent_of_causallyFollows h0c i
      have hsp2 : |(c (Sum.inr i) : ℝ)| ≤ (T : ℝ) - (c (Sum.inl 0) : ℝ) := by
        have h := abs_spatial_le_timeComponent_of_causallyFollows hcT i
        simpa [timePoint, timeComponent, abs_neg] using h
      have hsp1' := abs_le.mp hsp1
      have hsp2' := abs_le.mp hsp2
      have h2hi_r : (2 * c (Sum.inr i) : ℝ) ≤ (T : ℝ) := by linarith [hsp1'.2, hsp2'.2]
      have h2lo_r : -(T : ℝ) ≤ (2 * c (Sum.inr i) : ℝ) := by linarith [hsp1'.1, hsp2'.1]
      have h2hi : 2 * c (Sum.inr i) ≤ (T : ℤ) := by exact_mod_cast h2hi_r
      have h2lo : -(T : ℤ) ≤ 2 * c (Sum.inr i) := by exact_mod_cast h2lo_r
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> omega
  have hcard : upperBox.card = (T + 1) * (2 * (T / 2) + 1) ^ 3 := by
    simp only [upperBox, Fintype.card_piFinset, Fintype.prod_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.prod_const, Finset.card_singleton, pow_one, Finset.card_univ,
      Fintype.card_fin, Int.card_Icc, half]
    have h1 : ((T : ℤ) + 1 - 0).toNat = T + 1 := by omega
    have h2 : (((T / 2 : ℕ) : ℤ) + 1 - -((T / 2 : ℕ) : ℤ)).toNat = 2 * (T / 2) + 1 := by omega
    rw [h1, h2]
  have hstep : 2 * (T / 2) + 1 ≤ T + 1 := by omega
  calc minkowski_is_instance.volume 0 (timePoint T)
      ≤ upperBox.card := Finset.card_le_card hsub
    _ = (T + 1) * (2 * (T / 2) + 1) ^ 3 := hcard
    _ ≤ (T + 1) * (T + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hstep 3)
    _ = (T + 1) ^ 4 := by ring

/-- Lower bound: for `m = T / 6`, the inscribed hypercube `[2m, 4m] × [-m, m]³` of
cardinality `(2m + 1)⁴` lies completely inside the causal interval `[0, (T, 0, 0, 0)]`. -/
lemma lattice_volume_lower_bound (T : ℕ) :
    (2 * (T / 6) + 1) ^ 4 ≤ minkowski_is_instance.volume 0 (timePoint T) := by
  let m : ℕ := T / 6
  let lowerBox : Finset (MinkowskiLattice 3) :=
    Fintype.piFinset fun μ =>
      match μ with
      | Sum.inl _ => Finset.Icc (2 * (m : ℤ)) (4 * (m : ℤ))
      | Sum.inr _ => Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hsub : lowerBox ⊆ minkowski_is_instance.causalIntervalFinset 0 (timePoint T) := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    have ht_mem : 2 * (m : ℤ) ≤ c (Sum.inl 0) ∧ c (Sum.inl 0) ≤ 4 * (m : ℤ) :=
      Finset.mem_Icc.mp (hc (Sum.inl 0))
    have hsp_mem : ∀ i : Fin 3, -(m : ℤ) ≤ c (Sum.inr i) ∧ c (Sum.inr i) ≤ (m : ℤ) :=
      fun i => Finset.mem_Icc.mp (hc (Sum.inr i))
    have hm6 : 6 * m ≤ T := Nat.mul_div_le T 6
    have ht_lo : (2 * (m : ℝ)) ≤ (c (Sum.inl 0) : ℝ) := by exact_mod_cast ht_mem.1
    have ht_hi : (c (Sum.inl 0) : ℝ) ≤ (4 * (m : ℝ)) := by exact_mod_cast ht_mem.2
    have hT_ge : (6 * (m : ℝ)) ≤ (T : ℝ) := by exact_mod_cast hm6
    have hsp_sq : ∀ i : Fin 3, (c (Sum.inr i) : ℝ) * (c (Sum.inr i) : ℝ) ≤ (m : ℝ) ^ 2 := by
      intro i
      have h1 : -((m : ℝ)) ≤ (c (Sum.inr i) : ℝ) := by exact_mod_cast (hsp_mem i).1
      have h2 : (c (Sum.inr i) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hsp_mem i).2
      nlinarith
    have hsum_sp : ∑ i : Fin 3, (c (Sum.inr i) : ℝ) * (c (Sum.inr i) : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by
      rw [Fin.sum_univ_three]
      linarith [hsp_sq 0, hsp_sq 1, hsp_sq 2]
    rw [RecordSystem.mem_causalIntervalFinset, minkowski_is_instance_causal_iff,
      minkowski_is_instance_causal_iff, causallyFollows_iff_norm_sq_and_time,
      causallyFollows_iff_norm_sq_and_time]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [minkowskiProduct_toCoord]
      simp only [latticeToSpaceTime_apply, latticeToSpaceTime_zero, sub_zero]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    · simp only [timeComponent, latticeToSpaceTime_apply, latticeToSpaceTime_zero, sub_zero]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · rw [minkowskiProduct_toCoord]
      simp only [apply_sub, latticeToSpaceTime_apply, timePoint, Int.cast_natCast, Int.cast_zero,
        zero_sub, neg_mul_neg]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    · simp only [timeComponent, apply_sub, latticeToSpaceTime_apply, timePoint, Int.cast_natCast]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
  have hcard : lowerBox.card = (2 * m + 1) ^ 4 := by
    simp only [lowerBox, Fintype.card_piFinset, Fintype.prod_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.prod_const, Finset.card_singleton, pow_one, Finset.card_univ,
      Fintype.card_fin, Int.card_Icc]
    have h1 : (4 * (m : ℤ) + 1 - 2 * (m : ℤ)).toNat = 2 * m + 1 := by omega
    have h2 : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [h1, h2]
    ring
  calc (2 * (T / 6) + 1) ^ 4
      = lowerBox.card := hcard.symm
    _ ≤ minkowski_is_instance.volume 0 (timePoint T) := Finset.card_le_card hsub

/-!

## C. Quartic (`4`-volume) growth in proper time

-/

/-- Unconditional two-sided quartic growth of the discrete causal volume in `d = 3`:
for every `T : ℕ`, with proper time `τ = SpaceTime.properTime 0 (timePoint T)`,
`τ⁴ / 1296 ≤ volume 0 (timePoint T) ≤ (τ + 1)⁴`. -/
lemma lattice_volume_quartic_bounds (T : ℕ) :
    let τ := SpaceTime.properTime (0 : SpaceTime 3) (latticeToSpaceTime (timePoint (d := 3) T))
    τ ^ 4 / 1296 ≤ (minkowski_is_instance.volume 0 (timePoint T) : ℝ) ∧
      (minkowski_is_instance.volume 0 (timePoint T) : ℝ) ≤ (τ + 1) ^ 4 := by
  intro τ
  have hτ : τ = (T : ℝ) := properTime_zero_timePoint T
  rw [hτ]
  constructor
  · have hnat : T ≤ 6 * (2 * (T / 6) + 1) := by omega
    have hreal : (T : ℝ) ≤ 6 * ((2 * (T / 6) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hpow : (T : ℝ) ^ 4 ≤ (6 * ((2 * (T / 6) + 1 : ℕ) : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg T) hreal 4
    have hlo : (((2 * (T / 6) + 1) ^ 4 : ℕ) : ℝ) ≤
        (minkowski_is_instance.volume 0 (timePoint T) : ℝ) := by
      exact_mod_cast lattice_volume_lower_bound T
    push_cast at hpow hlo
    linarith [show (6 * (2 * ((T / 6 : ℕ) : ℝ) + 1)) ^ 4 =
      1296 * (2 * ((T / 6 : ℕ) : ℝ) + 1) ^ 4 by ring]
  · have hhi : (minkowski_is_instance.volume 0 (timePoint T) : ℝ) ≤ (((T + 1) ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast lattice_volume_upper_bound T
    push_cast at hhi
    exact hhi

/-- Exact Θ(τ⁴) growth of the lattice causal interval count: for all `T ≥ 1`, the discrete
causal volume `minkowski_is_instance.volume 0 (timePoint T)` is bounded above and below by
positive constants times the fourth power of Physlib's proper time (matching the continuum
`4`-volume `(π / 24) * τ⁴`). -/
lemma lattice_volume_grows_as_four_volume (T : ℕ) (hT : 1 ≤ T) :
    let τ := SpaceTime.properTime (0 : SpaceTime 3) (latticeToSpaceTime (timePoint (d := 3) T))
    (1 / 1296 : ℝ) * τ ^ 4 ≤ (minkowski_is_instance.volume 0 (timePoint T) : ℝ) ∧
      (minkowski_is_instance.volume 0 (timePoint T) : ℝ) ≤ 16 * τ ^ 4 := by
  intro τ
  have hq := lattice_volume_quartic_bounds T
  have hτ : τ = (T : ℝ) := properTime_zero_timePoint T
  refine ⟨by linarith [hq.1], ?_⟩
  have h1 : (1 : ℝ) ≤ τ := by
    rw [hτ]
    exact_mod_cast hT
  have hle : τ + 1 ≤ 2 * τ := by linarith
  have hpow : (τ + 1) ^ 4 ≤ (2 * τ) ^ 4 := pow_le_pow_left₀ (by linarith) hle 4
  linarith [hq.2, show (2 * τ) ^ 4 = 16 * τ ^ 4 by ring]

end SpineBridge
