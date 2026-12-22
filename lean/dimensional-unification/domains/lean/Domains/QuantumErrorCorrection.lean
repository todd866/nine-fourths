import Chapters.S10_QuantumHorizonBridge

/-!
# Domain Bridge: Quantum Error Correction (`[[n, k]]` Stabilizer Codes)

Connects active syndrome extraction and reversible logical gates on an `[[n, k]]` stabilizer code
(`k < n`, syndrome width `s = n - k ≥ 1`) to the core spine:

1. **`qec_syndrome_heat_floor`:** resetting `s = n - k` syndrome ancilla bits per correction cycle
   from uniform priors dissipates at least `(n - k) · k_B T ln 2 > 0` heat (`S3.landauer_m_bit_erasure`).
2. **`qec_syndrome_horizon_area_floor`:** combining syndrome heat dissipation with Jacobson's
   Clausius relation `δQ = k_B T η δA` cancels bath temperature identically and yields a strictly
   positive horizon area floor `4 ln 2 · ħ G_N · (n - k) ≤ δA` (`S10.bekenstein_jacobson_area_per_bit`).
3. **`qec_logical_gate_zero_erasure`:** any reversible bijective logical gate on the code space
   (`Equiv α α`) leaves Shannon entropy unchanged (`ΔH = 0`, `S3.reversible_bijection_zero_entropy_change`).
4. **`qec_active_ingress_beats_crust`:** expanding active protected logical dimensionality from `k₁`
   to `k₂` (`k₁ < k₂ ≤ m`) under `0 < α < 1` multiplies reversible logical states by `2^(k₂ - k₁)`
   with strict net dissipation savings (`S9.living_dimensional_ingress`).

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Domains.QuantumErrorCorrection

open DimensionalUnification.S0 DimensionalUnification.S2 DimensionalUnification.S3
open DimensionalUnification.S9 DimensionalUnification.S10

/-- Syndrome width `s = n - k` of an `[[n, k]]` stabilizer code. -/
def syndromeWidth (n k : ℕ) : ℕ := n - k

/-- **Syndrome-reset Landauer floor:** resetting `n - k` syndrome ancilla bits of an `[[n, k]]`
code (`k < n`) dissipates at least `(n - k) · k_B T ln 2 > 0` heat per correction cycle. -/
theorem qec_syndrome_heat_floor {bath : ThermalBath} {n k : ℕ} (hkn : k < n)
    (target : Fin (syndromeWidth n k) → Bool)
    (proc : ThermodynamicProcess (Fin (syndromeWidth n k) → Bool) bath)
    (hinit : proc.initial = uniformBits (syndromeWidth n k))
    (hfinal : proc.final = ProbDist.pointMass target) :
    ((n - k : ℕ) : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat ∧
    0 < ((n - k : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
  have hs_pos : 0 < syndromeWidth n k := Nat.sub_pos_of_lt hkn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hland := landauer_m_bit_erasure (syndromeWidth n k) target proc hinit hfinal
  have hpos : 0 < ((n - k : ℕ) : ℝ) * (bath.kT * Real.log 2) :=
    mul_pos (Nat.cast_pos.mpr hs_pos) (mul_pos bath.hkT hlog2)
  exact ⟨by simpa [syndromeWidth] using hland, hpos⟩

/-- **Temperature-independent horizon area floor per QEC cycle:** coupling the `(n - k)`-bit
syndrome erasure floor to Jacobson's Clausius relation `δQ = k_B T η δA` cancels `k_B T` and
forces `4 ln 2 · ħ G_N · (n - k) ≤ δA` with `G_N = 1/(4ħη)`. -/
theorem qec_syndrome_horizon_area_floor {bath : ThermalBath} {n k : ℕ} {ħ η δQ δA : ℝ}
    (hkn : k < n) (hħ : 0 < ħ) (hη : 0 < η)
    (hlandauer : ((n - k : ℕ) : ℝ) * (bath.kT * Real.log 2) ≤ δQ)
    (hclausius : δQ = bath.kT * η * δA) :
    let G_N : ℝ := 1 / (4 * ħ * η)
    (4 * Real.log 2) * (ħ * G_N) * ((n - k : ℕ) : ℝ) ≤ δA ∧
    0 < (4 * Real.log 2) * (ħ * G_N) * ((n - k : ℕ) : ℝ) :=
  bekenstein_jacobson_area_per_bit (bath := bath) (b := n - k) hħ hη (Nat.sub_pos_of_lt hkn)
    hlandauer hclausius

/-- **Logical gates are erasure-free:** any reversible bijective logical operation `U : α ≃ α`
on a finite code space preserves Shannon entropy identically (`ΔH = 0`). -/
theorem qec_logical_gate_zero_erasure {α : Type*} [Fintype α]
    (U : α ≃ α) (p : ProbDist α) :
    shannonEntropy (p.mapEquiv U) = shannonEntropy p :=
  reversible_bijection_zero_entropy_change U p

/-- **Active logical ingress beats fixed low-D encoding:** expanding protected code dimension from
`k₁` to `k₂` (`k₁ < k₂ ≤ m`) under `0 < α < 1` multiplies reversible logical states by `2^(k₂ - k₁)`,
spends strictly less upkeep than the erasure avoided, and lowers total dissipation floor. -/
theorem qec_active_ingress_beats_crust {bath : ThermalBath} {k₁ k₂ m : ℕ} {α : ℝ}
    (h12 : k₁ < k₂) (h2m : k₂ ≤ m) (hα0 : 0 < α) (hα1 : α < 1) :
    Fintype.card (Fin k₂ → Bool) = 2 ^ (k₂ - k₁) * Fintype.card (Fin k₁ → Bool) ∧
    upkeepEffort bath α k₂ - upkeepEffort bath α k₁ <
      bridgeErasureFloor bath m k₁ - bridgeErasureFloor bath m k₂ ∧
    totalBridgeFloor bath m α k₂ < totalBridgeFloor bath m α k₁ := by
  have h := living_dimensional_ingress (bath := bath) h12 h2m hα0 hα1
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end Domains.QuantumErrorCorrection
