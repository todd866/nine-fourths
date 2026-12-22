import Chapters.S9_LivingIngress

/-!
# Domain Bridge: Neurophysiology and Excitable Membranes

Maps excitable-membrane hysteresis and cortical dimensionality onto the core spine:
- `sodium_channel_not_memoryless`: a two-threshold latch (`θ_lo = -70 mV`, `θ_hi = -55 mV`)
  matches no memoryless function of instantaneous membrane voltage;
- `neural_bank_exponential_states`: `n` independent hysteretic channels require `≥ 2^n` internal
  states in every equivalent finite-state realization;
- `subthreshold_hold_zero_spikes` and `action_potential_cycle_ticks_and_heat`: subthreshold holds
  (`-62 mV`) emit `0` ticks, while a depolarize/repolarize cycle (`-50 → -62 → -75 → -62 mV`)
  emits `2` ticks, and pays `≥ 2 k_B T ln 2` when neither switch can predict the bit it overwrites;
- `cortical_ingress_gain`: instantiates `S9.living_dimensional_ingress` for lifting active neural
  dimensionality `k₁ < k₂ ≤ m`.
-/

namespace Domains.Neurophysiology

open DimensionalUnification.S0 DimensionalUnification.S2 DimensionalUnification.S3
open DimensionalUnification.S4 DimensionalUnification.S9

/-- A two-threshold excitable channel (`θ_lo = -70`, `θ_hi = -55`) cannot be reproduced by any
memoryless function of instantaneous voltage. -/
theorem sodium_channel_not_memoryless (b₀ : Bool) :
    ¬ (latchProg (-70 : ℝ) (-55 : ℝ) b₀).IsMemorylessEquation :=
  latchProg_not_memoryless (by norm_num) b₀

/-- An ensemble of `n` two-threshold channels forces `≥ 2^n` internal states in any equivalent
finite-state realization. -/
theorem neural_bank_exponential_states {τ : Type*} [Fintype τ] (n : ℕ) (b₀ : Fin n → Bool)
    (Q : HysteresisProg τ (Fin n → ℝ) (Fin n → Bool))
    (heq : ∀ xs, Q.run xs = (bankProg (-70 : ℝ) (-55 : ℝ) n b₀).run xs) :
    2 ^ n ≤ Fintype.card τ :=
  bankProg_state_lower_bound (by norm_num) n b₀ Q heq

/-- Holding at a subthreshold voltage (`-62 mV ∈ (-70, -55)`) preserves channel state and records
`0` ticks regardless of hold duration. -/
theorem subthreshold_hold_zero_spikes (b₀ : Bool) (n : ℕ) :
    let xs := List.replicate n (-62 : ℝ)
    (latchProg (-70 : ℝ) (-55 : ℝ) b₀).stateAfter xs = b₀ ∧
    regTicks (-70 : ℝ) (-55 : ℝ) xs = 0 := by
  have hhold : AllHold (-70 : ℝ) (-55 : ℝ) (List.replicate n (-62 : ℝ)) := by
    intro u hu
    rw [List.mem_replicate] at hu
    rw [hu.2]
    norm_num
  have h := closed_hold_zero_ticks_preserves_state hhold b₀
  exact ⟨h.1, h.2.2⟩

/-- A full depolarize/hold/repolarize/hold spike cycle (`-50, -62, -75, -62 mV`) emits `2` ticks.
When neither switch can predict the bit it overwrites (`uniformBits 1`), the two pay at least
`2 k_B T ln 2`. -/
theorem action_potential_cycle_ticks_and_heat (b₀ : Bool) {bath : ThermalBath}
    (setProc resetProc : ThermodynamicProcess (Fin 1 → Bool) bath)
    (hset_init : setProc.initial = uniformBits 1)
    (hset_final : setProc.final = ProbDist.pointMass (fun _ => true))
    (hreset_init : resetProc.initial = uniformBits 1)
    (hreset_final : resetProc.final = ProbDist.pointMass (fun _ => false)) :
    let xs : List ℝ := [-50, -62, -75, -62]
    regTicks (-70 : ℝ) (-55 : ℝ) xs = 2 ∧
    2 * (bath.kT * Real.log 2) ≤ setProc.heat + resetProc.heat := by
  have hH : AllHold (-70 : ℝ) (-55 : ℝ) [(-62 : ℝ)] := by
    intro u hu
    simp only [List.mem_singleton] at hu
    rw [hu]
    norm_num
  have h := open_hysteresis_cycle_ticks_and_heat (θ_lo := -70) (θ_hi := -55)
    (u_hi := -50) (u_lo := -75) (by norm_num) (by norm_num) (by norm_num)
    hH hH b₀ setProc resetProc hset_init hset_final hreset_init hreset_final
  exact ⟨h.1, h.2.2.2⟩

/-- Lifting active cortical dimensionality `k₁ < k₂ ≤ m` multiplies reversible state space by
`2^(k₂ - k₁)` at linear metabolic upkeep and net positive Landauer savings. -/
theorem cortical_ingress_gain {bath : ThermalBath} {k₁ k₂ m : ℕ} {α : ℝ}
    (h12 : k₁ < k₂) (h2m : k₂ ≤ m) (hα0 : 0 < α) (hα1 : α < 1) :
    Fintype.card (Fin k₂ → Bool) = 2 ^ (k₂ - k₁) * Fintype.card (Fin k₁ → Bool) ∧
    upkeepEffort bath α k₂ - upkeepEffort bath α k₁ <
      bridgeErasureFloor bath m k₁ - bridgeErasureFloor bath m k₂ ∧
    totalBridgeFloor bath m α k₂ < totalBridgeFloor bath m α k₁ := by
  have h := living_dimensional_ingress (bath := bath) h12 h2m hα0 hα1
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end Domains.Neurophysiology
