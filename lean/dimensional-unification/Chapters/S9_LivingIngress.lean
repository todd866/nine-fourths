import Chapters.S8_EnsemblePredictions

/-!
# Chapter 9: Thermodynamic Ingress of Living Systems

Formalizes why living systems expend sustained metabolic effort to lift their active internal
dimensionality inward from the low-dimensional equilibrium crust toward the infinite-dimensional
reversible interior — and why that ingress stays strictly finite under any bounded power budget:

1. **Equilibrium collapse (`zero_effort_trapped_at_crust`):** at zero active upkeep effort
   (`upkeepEffort ≤ 0`), active mediator dimensionality collapses to `k = 0`.
2. **Living dimensional ingress (`living_dimensional_ingress`):** lifting from `k₁` to `k₂`
   (`k₁ < k₂ ≤ m`) costs linear metabolic effort `α (k₂ - k₁) k_B T ln 2`, multiplies
   distinguishable reversible states **exponentially** by `2^(k₂ - k₁)`, and achieves
   thermodynamic leverage strictly greater than `1`: the involuntary erasure avoided strictly
   exceeds the voluntary metabolic upkeep spent, yielding net profit
   `(1 - α) (k₂ - k₁) k_B T ln 2 > 0`.
3. **Finite metabolic ceiling (`metabolic_budget_bounds_depth`):** any finite sustained power
   budget `P` caps active depth at `k ≤ P / (α k_B T ln 2)` and is strictly exceeded by higher
   depths (explaining why living systems climb finite rungs without reaching `∞`).
4. **Evolutionary ingress ladder (`evolutionary_ingress_ladder`):** along any strictly increasing
   sequence of active dimensions `d : ℕ → ℕ`, each evolutionary step strictly raises metabolic
   effort, at least doubles distinguishable state capacity, and exceeds any finite budget `P_max`
   at a sufficiently high rung.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S9

open DimensionalUnification.S0 DimensionalUnification.S2 DimensionalUnification.S3
open DimensionalUnification.S4 DimensionalUnification.S5 DimensionalUnification.S6
open DimensionalUnification.S7 DimensionalUnification.S8
open scoped BigOperators

/-- Minimum sustained thermodynamic effort (metabolic upkeep) per cycle to hold an active
`k`-bit local bubble above equilibrium in `bath` at per-bit upkeep fraction `α`. -/
noncomputable def upkeepEffort (bath : ThermalBath) (α : ℝ) (k : ℕ) : ℝ :=
  α * (k : ℝ) * (bath.kT * Real.log 2)

/-- **Zero effort traps a system at the crust (`k = 0`):** with positive per-bit upkeep `0 < α`,
zero active thermodynamic effort cannot sustain any positive mediator dimension. -/
theorem zero_effort_trapped_at_crust
    {bath : ThermalBath} {α : ℝ} {k : ℕ} (hα0 : 0 < α)
    (heff : upkeepEffort bath α k ≤ 0) :
    k = 0 := by
  by_contra hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hu : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT (Real.log_pos (by norm_num))
  have hpos : 0 < upkeepEffort bath α k := mul_pos (mul_pos hα0 hk_pos) hu
  linarith

/-- **Living dimensional ingress:** lifting active dimension from `k₁` to `k₂` (`k₁ < k₂ ≤ m`)
costs linear metabolic effort `α (k₂ - k₁) k_B T ln 2`, multiplies reversible state capacity
exponentially by `2^(k₂ - k₁)`, avoids strictly more involuntary erasure heat than it spends
(thermodynamic leverage `> 1`), and strictly lowers total dissipation floor by
`(1 - α) (k₂ - k₁) k_B T ln 2`. -/
theorem living_dimensional_ingress
    {bath : ThermalBath} {k₁ k₂ m : ℕ} {α : ℝ}
    (h12 : k₁ < k₂) (h2m : k₂ ≤ m) (hα0 : 0 < α) (hα1 : α < 1) :
    upkeepEffort bath α k₁ < upkeepEffort bath α k₂ ∧
    upkeepEffort bath α k₂ - upkeepEffort bath α k₁ =
      α * ((k₂ - k₁ : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
    Fintype.card (Fin k₂ → Bool) = 2 ^ (k₂ - k₁) * Fintype.card (Fin k₁ → Bool) ∧
    upkeepEffort bath α k₂ - upkeepEffort bath α k₁ <
      bridgeErasureFloor bath m k₁ - bridgeErasureFloor bath m k₂ ∧
    totalBridgeFloor bath m α k₂ < totalBridgeFloor bath m α k₁ ∧
    totalBridgeFloor bath m α k₁ - totalBridgeFloor bath m α k₂ =
      (1 - α) * ((k₂ - k₁ : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
  have hu : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT (Real.log_pos (by norm_num))
  have h1m : k₁ ≤ m := le_trans h12.le h2m
  have hck : ((k₂ - k₁ : ℕ) : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub h12.le
  have hcm1 : ((m - k₁ : ℕ) : ℝ) = (m : ℝ) - (k₁ : ℝ) := Nat.cast_sub h1m
  have hcm2 : ((m - k₂ : ℕ) : ℝ) = (m : ℝ) - (k₂ : ℝ) := Nat.cast_sub h2m
  have hdk_pos : (0 : ℝ) < ((k₂ - k₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h12)
  have heff_diff : upkeepEffort bath α k₂ - upkeepEffort bath α k₁ =
      α * ((k₂ - k₁ : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
    unfold upkeepEffort
    rw [hck]
    ring
  have heff_lt : upkeepEffort bath α k₁ < upkeepEffort bath α k₂ := by
    have hpos : 0 < α * ((k₂ - k₁ : ℕ) : ℝ) * (bath.kT * Real.log 2) :=
      mul_pos (mul_pos hα0 hdk_pos) hu
    linarith
  have hcard : Fintype.card (Fin k₂ → Bool) = 2 ^ (k₂ - k₁) * Fintype.card (Fin k₁ → Bool) := by
    simp [← pow_add, Nat.sub_add_cancel h12.le]
  have herase_diff : bridgeErasureFloor bath m k₁ - bridgeErasureFloor bath m k₂ =
      ((k₂ - k₁ : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
    unfold bridgeErasureFloor
    rw [hcm1, hcm2, hck]
    ring
  have hnet_diff : totalBridgeFloor bath m α k₁ - totalBridgeFloor bath m α k₂ =
      (1 - α) * ((k₂ - k₁ : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
    unfold totalBridgeFloor
    have : bridgeErasureFloor bath m k₁ - bridgeErasureFloor bath m k₂ =
        ((k₂ - k₁ : ℕ) : ℝ) * (bath.kT * Real.log 2) := herase_diff
    rw [hck] at this ⊢
    linarith
  have hnet_pos : 0 < (1 - α) * ((k₂ - k₁ : ℕ) : ℝ) * (bath.kT * Real.log 2) :=
    mul_pos (mul_pos (by linarith) hdk_pos) hu
  have hlev : upkeepEffort bath α k₂ - upkeepEffort bath α k₁ <
      bridgeErasureFloor bath m k₁ - bridgeErasureFloor bath m k₂ := by
    rw [heff_diff, herase_diff]
    linarith
  have htot_lt : totalBridgeFloor bath m α k₂ < totalBridgeFloor bath m α k₁ := by
    linarith
  exact ⟨heff_lt, heff_diff, hcard, hlev, htot_lt, hnet_diff⟩

/-- **Finite metabolic budget bounds ingress depth:** under any finite sustained power budget `P`,
active bubble dimensionality is capped linearly by `P / (α k_B T ln 2)`, and higher dimensions
strictly exceed `P`. -/
theorem metabolic_budget_bounds_depth
    {bath : ThermalBath} {α P : ℝ} (hα0 : 0 < α) :
    (∀ k : ℕ, upkeepEffort bath α k ≤ P → (k : ℝ) ≤ P / (α * (bath.kT * Real.log 2))) ∧
    (∃ k_over : ℕ, P < upkeepEffort bath α k_over) := by
  have hu : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT (Real.log_pos (by norm_num))
  have hαu : 0 < α * (bath.kT * Real.log 2) := mul_pos hα0 hu
  refine ⟨fun k hk => ?_, ?_⟩
  · refine (le_div_iff₀ hαu).mpr ?_
    unfold upkeepEffort at hk
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_gt (P / (α * (bath.kT * Real.log 2)))
    refine ⟨k, ?_⟩
    have hmul : P < (k : ℝ) * (α * (bath.kT * Real.log 2)) := (div_lt_iff₀ hαu).mp hk
    unfold upkeepEffort
    linarith

/-- **Evolutionary ingress ladder:** along any strictly increasing sequence of active dimensions
`d : ℕ → ℕ`, every rung requires strictly higher metabolic effort, at least doubles
distinguishable reversible state capacity, and surpasses any finite power budget `P_max` at a
sufficiently high rung. -/
theorem evolutionary_ingress_ladder
    {bath : ThermalBath} {α : ℝ} (hα0 : 0 < α) (d : ℕ → ℕ) (hd : StrictMono d) :
    (∀ n : ℕ, upkeepEffort bath α (d n) < upkeepEffort bath α (d (n + 1))) ∧
    (∀ n : ℕ, 2 * Fintype.card (Fin (d n) → Bool) ≤ Fintype.card (Fin (d (n + 1)) → Bool)) ∧
    (∀ P_max : ℝ, ∃ n : ℕ, P_max < upkeepEffort bath α (d n)) := by
  have hu : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT (Real.log_pos (by norm_num))
  have hαu : 0 < α * (bath.kT * Real.log 2) := mul_pos hα0 hu
  refine ⟨fun n => ?_, fun n => ?_, fun P_max => ?_⟩
  · have hlt : (d n : ℝ) < (d (n + 1) : ℝ) := Nat.cast_lt.mpr (hd (Nat.lt_succ_self n))
    unfold upkeepEffort
    linarith [mul_lt_mul_of_pos_right hlt hαu]
  · have hstep : d n + 1 ≤ d (n + 1) := hd (Nat.lt_succ_self n)
    simp only [fold_state_count]
    calc
      2 * 2 ^ d n = 2 ^ (d n + 1) := by rw [pow_succ']
      _ ≤ 2 ^ d (n + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hstep
  · obtain ⟨N, hN⟩ := exists_nat_gt (P_max / (α * (bath.kT * Real.log 2)))
    refine ⟨N, ?_⟩
    have hmul : P_max < (N : ℝ) * (α * (bath.kT * Real.log 2)) := (div_lt_iff₀ hαu).mp hN
    have hle : (N : ℝ) ≤ (d N : ℝ) := Nat.cast_le.mpr (hd.id_le N)
    have hmon : (N : ℝ) * (α * (bath.kT * Real.log 2)) ≤
        (d N : ℝ) * (α * (bath.kT * Real.log 2)) :=
      mul_le_mul_of_nonneg_right hle hαu.le
    unfold upkeepEffort
    linarith

end DimensionalUnification.S9
