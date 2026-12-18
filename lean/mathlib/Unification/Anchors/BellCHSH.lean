import Unification.RecordRank
import Unification.TsirelsonBridge

/-!
# CHSH comparisons using reported interval endpoints

Each interval lies above every finite separable record’s CHSH value and below the specified
Bell-state value.

* The 2015 NV-centre experiment reports `2.42 ± 0.20`, giving endpoints `2.22` and `2.62`
  (doi `10.1038/nature15759`).
* The 2023 superconducting-circuit experiment reports `2.0747 ± 0.0033`, giving endpoints
  `2.0714` and `2.0780` (doi `10.1038/s41586-023-05885-0`).

Only `nv_interval` and `circuit_interval` require both endpoints. The other lemmas use either
`2.0714 ≤ S` for comparison with separable records and classical mixtures, or `S ≤ 2.62`
for comparison with the Bell-state and box values. A normalized finite-dimensional pure
bipartite state has Schmidt rank greater than one if two local ±1 observables per side
give CHSH expectation exactly `S` with `S ≥ 2.0714`.
The statistical interpretation of the reported uncertainties lies outside the formalization.
-/

namespace Unification.Anchors.BellCHSH

open Unification.RecordRank
open scoped TensorProduct

/-- Lower endpoint of the NV-centre 2015 interval: `2.42 − 0.20`. -/
def nvLo : ℚ := 2.22

/-- Upper endpoint of the NV-centre 2015 interval: `2.42 + 0.20`. -/
def nvHi : ℚ := 2.62

/-- Lower endpoint of the superconducting-circuit 2023 interval: `2.0747 − 0.0033`. -/
def circuitLo : ℚ := 2.0714

/-- Upper endpoint of the superconducting-circuit 2023 interval: `2.0747 + 0.0033`. -/
def circuitHi : ℚ := 2.078

section Generic

variable {S : ℝ}

/-- Every finite separable record has CHSH value strictly below any real `S ≥ 2.0714`. -/
theorem exceeds_every_record (hlo : (circuitLo : ℝ) ≤ S)
    {P : JointLaw} (hP : IsSeparable P) :
    chsh (correlation P) < S := by
  have h2 : |chsh (correlation P)| ≤ 2 := chsh_record_bound hP
  have hS : (2 : ℝ) < S := lt_of_lt_of_le (by norm_num [circuitLo]) hlo
  calc chsh (correlation P) ≤ |chsh (correlation P)| := le_abs_self _
    _ ≤ 2 := h2
    _ < S := hS

/-- Any real `S ≤ 2.62` lies strictly below the CHSH value of the specified Bell state
and settings. -/
theorem below_quantum_value (hhi : S ≤ (nvHi : ℝ)) :
    S < chsh (quantumCorrelation (pureDensity bellState) bellAlice bellBob) := by
  rw [bell_chsh_value]
  have hsqrt : (1.31 : ℝ) < Real.sqrt 2 := by
    rw [show (2 : ℝ) = 1.31 ^ 2 + 0.2839 by norm_num]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.31 ^ 2 + 0.2839),
      Real.sqrt_nonneg (1.31 ^ 2 + 0.2839)]
  have : (nvHi : ℝ) < 2 * Real.sqrt 2 := by
    have : (nvHi : ℝ) = 2.62 := by norm_num [nvHi]
    linarith
  linarith

/-- If two local ±1 observables per side give CHSH expectation exactly `S ≥ 2.0714`
in a normalized finite-dimensional pure bipartite state, its Schmidt rank exceeds one. -/
theorem certifies_schmidt_rank_gt_one
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ψ : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) (hψ : (pureDensity ψ).trace = 1)
    (A : Fin 2 → BinaryObservable ι) (B : Fin 2 → BinaryObservable κ)
    (hlo : (circuitLo : ℝ) ≤ S)
    (hrepro : chsh (quantumCorrelation (pureDensity ψ) A B) = S) :
    1 < Unification.Quantum.schmidtRank ψ := by
  refine schmidt_rank_gt_one_of_chsh_violation ψ hψ A B ?_
  rw [hrepro]
  have hS : (2 : ℝ) < S := lt_of_lt_of_le (by norm_num [circuitLo]) hlo
  calc (2 : ℝ) < S := hS
    _ ≤ |S| := le_abs_self S

end Generic

section Instantiations

variable {S : ℝ}

/-- For every real `S` in `[2.22, 2.62]`, every finite separable record has CHSH value
strictly below `S`, and `S` is strictly below the specified Bell-state value. -/
theorem nv_interval (hlo : (nvLo : ℝ) ≤ S) (hhi : S ≤ (nvHi : ℝ)) :
    (∀ {P : JointLaw}, IsSeparable P → chsh (correlation P) < S) ∧
      S < chsh (quantumCorrelation (pureDensity bellState) bellAlice bellBob) := by
  have hlo' : (circuitLo : ℝ) ≤ S := by
    have : (circuitLo : ℝ) ≤ (nvLo : ℝ) := by norm_num [circuitLo, nvLo]
    linarith
  exact ⟨fun hP => exceeds_every_record hlo' hP, below_quantum_value hhi⟩

/-- For every real `S` in `[2.0714, 2.0780]`, every finite separable record has CHSH value
strictly below `S`, and `S` is strictly below the specified Bell-state value. -/
theorem circuit_interval (hlo : (circuitLo : ℝ) ≤ S) (hhi : S ≤ (circuitHi : ℝ)) :
    (∀ {P : JointLaw}, IsSeparable P → chsh (correlation P) < S) ∧
      S < chsh (quantumCorrelation (pureDensity bellState) bellAlice bellBob) := by
  have hhi' : S ≤ (nvHi : ℝ) := by
    have : (circuitHi : ℝ) ≤ (nvHi : ℝ) := by norm_num [circuitHi, nvHi]
    linarith
  exact ⟨fun hP => exceeds_every_record hlo hP, below_quantum_value hhi'⟩

end Instantiations

section TsirelsonBridge

/-! ### The same intervals against `Unification.TsirelsonBridge` -/

variable {S : ℝ}

/-- The weighted mean CHSH value of any finite probability mixture of deterministic local
±1 assignments is strictly below any real `S ≥ 2.0714`. -/
theorem exceeds_every_classical_mixture (hlo : (circuitLo : ℝ) ≤ S)
    {ι : Type*} [Fintype ι] (w a0 a1 b0 b1 : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ha0 : ∀ i, a0 i = -1 ∨ a0 i = 1) (ha1 : ∀ i, a1 i = -1 ∨ a1 i = 1)
    (hb0 : ∀ i, b0 i = -1 ∨ b0 i = 1) (hb1 : ∀ i, b1 i = -1 ∨ b1 i = 1) :
    ∑ i, w i * Unification.TsirelsonBridge.chsh (a0 i * b0 i) (a0 i * b1 i)
        (a1 i * b0 i) (a1 i * b1 i) < S := by
  have h2 := Unification.TsirelsonBridge.classical_chsh_average_le w a0 a1 b0 b1 hw hsum
    ha0 ha1 hb0 hb1
  have hS : (2 : ℝ) < S := lt_of_lt_of_le (by norm_num [circuitLo]) hlo
  calc ∑ i, w i * Unification.TsirelsonBridge.chsh (a0 i * b0 i) (a0 i * b1 i)
        (a1 i * b0 i) (a1 i * b1 i)
      ≤ |∑ i, w i * Unification.TsirelsonBridge.chsh (a0 i * b0 i) (a0 i * b1 i)
        (a1 i * b0 i) (a1 i * b1 i)| := le_abs_self _
    _ ≤ 2 := h2
    _ < S := hS

/-- Any real `S ≤ 2.62` lies strictly below the Bell vector’s CHSH expectation for the
standard Pauli settings. -/
theorem below_exact_quantum_attainment (hhi : S ≤ (nvHi : ℝ)) :
    S < (Unification.TsirelsonBridge.bellExpectation
      Unification.TsirelsonBridge.bellObservables.operator).re := by
  rw [Unification.TsirelsonBridge.bell_chsh_eq, Complex.ofReal_re]
  have hsqrt : (1.31 : ℝ) < Real.sqrt 2 := by
    rw [show (2 : ℝ) = 1.31 ^ 2 + 0.2839 by norm_num]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.31 ^ 2 + 0.2839),
      Real.sqrt_nonneg (1.31 ^ 2 + 0.2839)]
  have : (nvHi : ℝ) = 2.62 := by norm_num [nvHi]
  linarith

/-- Any real `S ≤ 2.62` lies strictly below the CHSH value `4` of `boxCorrelation`. -/
theorem below_box_value (hhi : S ≤ (nvHi : ℝ)) :
    S < Unification.TsirelsonBridge.chsh (Unification.TsirelsonBridge.boxCorrelation 0 0)
      (Unification.TsirelsonBridge.boxCorrelation 0 1)
      (Unification.TsirelsonBridge.boxCorrelation 1 0)
      (Unification.TsirelsonBridge.boxCorrelation 1 1) := by
  rw [Unification.TsirelsonBridge.box_chsh_eq_four]
  have : (nvHi : ℝ) = 2.62 := by norm_num [nvHi]
  linarith

end TsirelsonBridge

end Unification.Anchors.BellCHSH

#print axioms Unification.Anchors.BellCHSH.exceeds_every_record
#print axioms Unification.Anchors.BellCHSH.below_quantum_value
#print axioms Unification.Anchors.BellCHSH.certifies_schmidt_rank_gt_one
#print axioms Unification.Anchors.BellCHSH.nv_interval
#print axioms Unification.Anchors.BellCHSH.circuit_interval
#print axioms Unification.Anchors.BellCHSH.exceeds_every_classical_mixture
#print axioms Unification.Anchors.BellCHSH.below_exact_quantum_attainment
#print axioms Unification.Anchors.BellCHSH.below_box_value
