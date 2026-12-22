import Chapters.S9_LivingIngress

/-!
# Domain Bridge: Quantum Chemistry and Unimodal Transport

Connects unimodal transport / dissipation turnover (such as environment-assisted transport or
dissipation-balanced reaction coordinates) to the spine's Goldilocks translator optimum:
- `goldilocks_unimodal_turnover`: `totalBridgeFloor bath m α k` decreases strictly for `k ≤ m`,
  increases strictly for `k ≥ m`, and attains its unique global minimum at `k = m`;
- `reversible_coherence_zero_erasure`: coherent unitary transport preserves Shannon entropy
  identically (`ΔH = 0`).
-/

namespace Domains.QuantumChemistry

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S9

/-- **Unimodal turnover of `totalBridgeFloor`:** strictly decreasing up to `k = m`, strictly
increasing above `k = m`, and uniquely minimized at `k = m`. -/
theorem goldilocks_unimodal_turnover
    {bath : ThermalBath} {m : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ m →
      totalBridgeFloor bath m α k₂ < totalBridgeFloor bath m α k₁) ∧
    (∀ k₁ k₂ : ℕ, m ≤ k₁ → k₁ < k₂ →
      totalBridgeFloor bath m α k₁ < totalBridgeFloor bath m α k₂) ∧
    (∀ k : ℕ, k ≠ m →
      totalBridgeFloor bath m α m < totalBridgeFloor bath m α k) := by
  have hu : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT (Real.log_pos (by norm_num))
  have hαu : 0 < α * (bath.kT * Real.log 2) := mul_pos hα0 hu
  refine ⟨fun k₁ k₂ h12 h2m => (living_dimensional_ingress h12 h2m hα0 hα1).2.2.2.2.1, ?_, ?_⟩
  · intro k₁ k₂ hm1 h12
    have hm2 : m ≤ k₂ := le_trans hm1 h12.le
    unfold totalBridgeFloor bridgeErasureFloor
    rw [Nat.sub_eq_zero_of_le hm1, Nat.sub_eq_zero_of_le hm2]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hlt : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr h12
    linarith [mul_lt_mul_of_pos_right hlt hαu]
  · intro k hne
    rcases lt_or_gt_of_ne hne with hkm | hmk
    · exact (living_dimensional_ingress hkm le_rfl hα0 hα1).2.2.2.2.1
    · unfold totalBridgeFloor bridgeErasureFloor
      rw [Nat.sub_self, Nat.sub_eq_zero_of_le hmk.le]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      have hlt : (m : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hmk
      linarith [mul_lt_mul_of_pos_right hlt hαu]

/-- Purely coherent reversible transport along any bijection `U : Ω ≃ Ω` produces zero entropy
change (`ΔH = 0`). -/
theorem reversible_coherence_zero_erasure {Ω : Type*} [Fintype Ω]
    (U : Ω ≃ Ω) (p : ProbDist Ω) :
    shannonEntropy (p.mapEquiv U) = shannonEntropy p :=
  reversible_bijection_zero_entropy_change U p

end Domains.QuantumChemistry
