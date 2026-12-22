import Chapters.S10_QuantumHorizonBridge

/-!
# Domain Bridge: Finite-Time Thermodynamics and Speed-Limit Overhead

Extends the quasistatic Goldilocks translator floor `S3.totalBridgeFloor` with a finite-duration
speed-limit dissipation term `(c₀ + c₁ k) / τ` (`∝ τ⁻¹`, matching finite-time Landauer scaling):

1. **`finite_time_strictly_above_quasistatic`:** for any finite protocol duration `τ > 0` with
   `c₀ > 0` and `c₁ ≥ 0`, total dissipation strictly exceeds the quasistatic floor.
2. **`finite_time_strictly_decreases_with_duration`:** slowing the protocol (`0 < τ₁ < τ₂`)
   strictly lowers total dissipation at fixed mediator width `k`.
3. **`finite_time_goldilocks_preserved`:** absorbing `c₁ / (τ k_B T ln 2)` into the effective
   upkeep fraction `α_eff = α + c₁ / (τ k_B T ln 2)` preserves `k = m` as the **unique** global
   minimum whenever `0 < α_eff < 1`.
4. **`finite_time_approaches_quasistatic`:** for every tolerance `ε > 0`, sufficiently slow
   protocols (`τ ≥ τ₀`) come within `ε` of the quasistatic floor.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Domains.FiniteTimeThermo

open DimensionalUnification.S3

/-- Total bridge dissipation floor including finite-time speed-limit overhead `(c₀ + c₁ k) / τ`. -/
noncomputable def finiteTimeBridgeFloor
    (bath : ThermalBath) (m : ℕ) (α c₀ c₁ τ : ℝ) (k : ℕ) : ℝ :=
  totalBridgeFloor bath m α k + (c₀ + c₁ * (k : ℝ)) / τ

/-- Effective per-bit upkeep fraction after absorbing the `k`-dependent finite-time term. -/
noncomputable def effectiveAlpha (bath : ThermalBath) (α c₁ τ : ℝ) : ℝ :=
  α + c₁ / (τ * (bath.kT * Real.log 2))

/-- **Finite-time overhead is strictly positive:** any protocol executed in finite time `τ > 0`
with `c₀ > 0` and `c₁ ≥ 0` dissipates strictly more heat than the quasistatic floor. -/
theorem finite_time_strictly_above_quasistatic
    {bath : ThermalBath} {m k : ℕ} {α c₀ c₁ τ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hτ : 0 < τ) :
    totalBridgeFloor bath m α k < finiteTimeBridgeFloor bath m α c₀ c₁ τ k := by
  unfold finiteTimeBridgeFloor
  have hnum : 0 < c₀ + c₁ * (k : ℝ) := by
    have : 0 ≤ c₁ * (k : ℝ) := mul_nonneg hc₁ (Nat.cast_nonneg k)
    linarith
  have hterm : 0 < (c₀ + c₁ * (k : ℝ)) / τ := div_pos hnum hτ
  linarith

/-- **Slower protocols dissipate strictly less:** increasing protocol duration `0 < τ₁ < τ₂`
strictly lowers the finite-time bridge floor for every mediator dimension `k`. -/
theorem finite_time_strictly_decreases_with_duration
    {bath : ThermalBath} {m k : ℕ} {α c₀ c₁ τ₁ τ₂ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hτ₁ : 0 < τ₁) (hτ12 : τ₁ < τ₂) :
    finiteTimeBridgeFloor bath m α c₀ c₁ τ₂ k <
      finiteTimeBridgeFloor bath m α c₀ c₁ τ₁ k := by
  unfold finiteTimeBridgeFloor
  have hnum : 0 < c₀ + c₁ * (k : ℝ) := by
    have : 0 ≤ c₁ * (k : ℝ) := mul_nonneg hc₁ (Nat.cast_nonneg k)
    linarith
  have hdiv : (c₀ + c₁ * (k : ℝ)) / τ₂ < (c₀ + c₁ * (k : ℝ)) / τ₁ :=
    div_lt_div_of_pos_left hnum hτ₁ hτ12
  linarith

/-- **Finite-time Goldilocks invariance:** rewriting the speed-limit term through
`α_eff = α + c₁ / (τ k_B T ln 2)` yields the exact identity
`finiteTimeBridgeFloor = totalBridgeFloor α_eff + c₀ / τ`, so `k = m` remains the **unique**
global minimum whenever `b < m`, `0 < α_eff < 1`, and `0 < τ`. -/
theorem finite_time_goldilocks_preserved
    {bath : ThermalBath} {b m : ℕ} {α c₀ c₁ τ : ℝ}
    (hbm : b < m) (hτ : 0 < τ)
    (hα0 : 0 < effectiveAlpha bath α c₁ τ)
    (hα1 : effectiveAlpha bath α c₁ τ < 1) :
    (∀ k : ℕ, finiteTimeBridgeFloor bath m α c₀ c₁ τ k =
      totalBridgeFloor bath m (effectiveAlpha bath α c₁ τ) k + c₀ / τ) ∧
    (∀ k : ℕ, k ≠ m →
      finiteTimeBridgeFloor bath m α c₀ c₁ τ m <
        finiteTimeBridgeFloor bath m α c₀ c₁ τ k) := by
  have hkT : 0 < bath.kT := bath.hkT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hid : ∀ k : ℕ, finiteTimeBridgeFloor bath m α c₀ c₁ τ k =
      totalBridgeFloor bath m (effectiveAlpha bath α c₁ τ) k + c₀ / τ := by
    intro k
    unfold finiteTimeBridgeFloor totalBridgeFloor effectiveAlpha
    field_simp [hτ.ne', hkT.ne', hlog2.ne']
    ring
  have hgold := goldilocks_translator_dimension (bath := bath) (b := b) (m := m)
    (α := effectiveAlpha bath α c₁ τ) hbm hα0 hα1
  refine ⟨hid, fun k hne => ?_⟩
  rw [hid m, hid k]
  linarith [hgold.2.1.2.2.2 k hne]

/-- **Quasistatic limit:** for every `ε > 0`, there is a finite threshold `τ₀ > 0` past which
the finite-time dissipation excess falls strictly below `ε`. -/
theorem finite_time_approaches_quasistatic
    {bath : ThermalBath} {m k : ℕ} {α c₀ c₁ ε : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, τ₀ ≤ τ →
      finiteTimeBridgeFloor bath m α c₀ c₁ τ k - totalBridgeFloor bath m α k < ε := by
  have hnum_nn : 0 ≤ c₀ + c₁ * (k : ℝ) := by
    have : 0 ≤ c₁ * (k : ℝ) := mul_nonneg hc₁ (Nat.cast_nonneg k)
    linarith
  let τ₀ : ℝ := (c₀ + c₁ * (k : ℝ)) / ε + 1
  have hτ₀_pos : 0 < τ₀ := by
    have : 0 ≤ (c₀ + c₁ * (k : ℝ)) / ε := div_nonneg hnum_nn hε.le
    linarith
  refine ⟨τ₀, hτ₀_pos, fun τ hτ => ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ₀_pos hτ
  unfold finiteTimeBridgeFloor
  have hgt : c₀ + c₁ * (k : ℝ) < τ * ε := by
    have h1 : (c₀ + c₁ * (k : ℝ)) / ε < τ := by linarith
    exact (div_lt_iff₀ hε).mp h1
  have hlt : (c₀ + c₁ * (k : ℝ)) / τ < ε :=
    (div_lt_iff₀ hτ_pos).mpr (by linarith)
  linarith

end Domains.FiniteTimeThermo
