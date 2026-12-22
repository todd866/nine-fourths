import Chapters.S10_QuantumHorizonBridge

/-!
# Domain Bridge: Dual-Bubble Adversarial Interaction and Probe-Response Heat

Formalizes the information-thermodynamic bounds on two interacting high-dimensional bubbles
communicating only across a low-dimensional crust channel:

1. **`silent_mutual_equilibrium_zero_heat`:** when both agents execute deadband-protected silent
   holds (`AllHold`), both retain their internal states and record `0` ticks (`0` mandatory heat).
2. **`adversarial_strategy_resolution_heat_floor`:** distinguishing `n` independent binary strategy
   bits (`2^n` internal opponent configurations via `S4.bankProg_state_lower_bound`) forces any
   equivalent finite-state model to hold `≥ 2^n` states, and resetting an `n`-bit probe register
   costs at least `n · k_B T ln 2` irreversible heat (`> 0` for `1 ≤ n`).
3. **`dual_bubble_bidirectional_coupling`:** witnesses two coupled bubbles whose joint transition
   leaves neither observable autonomous (`S4.bidirectional_entanglement_witness`).

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Domains.AdversarialGameTheory

open DimensionalUnification.S0 DimensionalUnification.S2 DimensionalUnification.S3
open DimensionalUnification.S4

/-- **Silent mutual equilibrium pays zero registration heat:** when both bubbles remain inside
their hysteresis deadbands (`AllHold`), neither updates its committed record and both emit `0`
registration ticks. -/
theorem silent_mutual_equilibrium_zero_heat
    {θ_lo₁ θ_hi₁ θ_lo₂ θ_hi₂ : ℝ} {xs₁ xs₂ : List ℝ}
    (h₁ : AllHold θ_lo₁ θ_hi₁ xs₁) (h₂ : AllHold θ_lo₂ θ_hi₂ xs₂) (b₁ b₂ : Bool) :
    (latchProg θ_lo₁ θ_hi₁ b₁).stateAfter xs₁ = b₁ ∧
    regTicks θ_lo₁ θ_hi₁ xs₁ = 0 ∧
    (latchProg θ_lo₂ θ_hi₂ b₂).stateAfter xs₂ = b₂ ∧
    regTicks θ_lo₂ θ_hi₂ xs₂ = 0 := by
  have r₁ := closed_hold_zero_ticks_preserves_state h₁ b₁
  have r₂ := closed_hold_zero_ticks_preserves_state h₂ b₂
  exact ⟨r₁.1, r₁.2.2, r₂.1, r₂.2.2⟩

/-- **Adversarial strategy-interrogation heat floor:** any finite-state realization reproducing an
`n`-bit hysteretic opponent strategy bank must hold at least `2^n` internal states, and resetting
an `n`-bit probe register from uniform priors dissipates at least `n · k_B T ln 2` heat
(strictly positive whenever `1 ≤ n`). -/
theorem adversarial_strategy_resolution_heat_floor
    {τ : Type*} [Fintype τ] {bath : ThermalBath} {θ_lo θ_hi : ℝ}
    (hlt : θ_lo < θ_hi) {n : ℕ} (hn : 1 ≤ n) (b₀ : Fin n → Bool)
    (Q : HysteresisProg τ (Fin n → ℝ) (Fin n → Bool))
    (heq : ∀ xs, Q.run xs = (bankProg θ_lo θ_hi n b₀).run xs)
    (target : Fin n → Bool)
    (probeProc : ThermodynamicProcess (Fin n → Bool) bath)
    (hinit : probeProc.initial = uniformBits n)
    (hfinal : probeProc.final = ProbDist.pointMass target) :
    2 ^ n ≤ Fintype.card τ ∧
    (n : ℝ) * (bath.kT * Real.log 2) ≤ probeProc.heat ∧
    0 < (n : ℝ) * (bath.kT * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨bankProg_state_lower_bound hlt n b₀ Q heq,
          landauer_m_bit_erasure n target probeProc hinit hfinal,
          mul_pos (Nat.cast_pos.mpr hn) (mul_pos bath.hkT hlog2)⟩

/-- **Bidirectional bubble coupling:** there exists a coupled machine in which neither player's
next observable state is determined solely by its own previous state. -/
theorem dual_bubble_bidirectional_coupling :
    ∃ M : EntangledAnchorMachine Bool Bool Bool,
      (¬ ∃ F : Bool → Bool, ∀ a w : Bool, (M.jointStep (a, w)).1 = F a) ∧
      (¬ ∃ G : Bool → Bool, ∀ a w : Bool, (M.jointStep (a, w)).2 = G w) :=
  bidirectional_entanglement_witness

end Domains.AdversarialGameTheory
