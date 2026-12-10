import Unification.RecordRank
import Unification.TsirelsonBridge

/-!
# Loophole-free CHSH measurements against the proved bounds

Two published loophole-free Bell-test values enter as explicit rational intervals,
as hypotheses. Data are never asserted as theorems.

* B. Hensen, H. Bernien, A. E. Dréau et al., *Loophole-free Bell inequality
  violation using electron spins separated by 1.3 kilometres*, Nature **526**,
  682–686 (2015), doi `10.1038/nature15759` (Crossref: title, authors, volume
  and pages as quoted). The publisher abstract reports 245 trials between
  NV-centre electron spins 1.3 km apart with `S = 2.42 ± 0.20`. It enters here
  as the rational interval `[2.22, 2.62]`.
* S. Storz, J. Schär, A. Kulikov et al., *Loophole-free Bell inequality
  violation with superconducting circuits*, Nature **617**, 265–270 (2023), doi
  `10.1038/s41586-023-05885-0` (Crossref: title, authors, volume and pages as
  quoted). The publisher abstract reports more than one million trials between
  superconducting qubits 30 m apart with `S = 2.0747 ± 0.0033`. It enters here as
  the rational interval `[2.0714, 2.0780]`.

Each theorem below takes a measured value in one of these intervals as a
hypothesis. One of them is a BRIDGE: in `certifies_schmidt_rank_gt_one` the
measured lower bound and the reproduction premise discharge the violation
hypothesis of the hub theorem `schmidt_rank_gt_one_of_chsh_violation`. Every
other theorem is CONDITIONAL. Its hub statement is an unconditional bound or an
identity, the datum is not one of its hypotheses, and the datum enters only in
the arithmetic that compares the hub's conclusion with `S`. Nothing here is a
test of any ontology, and no statement fixes a number that standard physics
leaves free: standard quantum mechanics predicts the same bounds.

**From `Unification.RecordRank`.** For a measured `S` in either interval:

1. `exceeds_every_record` (CONDITIONAL): `S` strictly exceeds the CHSH value of
   every finite separable record (`chsh_record_bound`, on every finite convex
   mixture of local response laws). The hub theorem takes only the separability
   of the record.
2. `below_quantum_value` (CONDITIONAL): `S` lies strictly below the quantum
   value `2√2` attained by the Bell state with the standard settings
   (`bell_chsh_value`, an identity).
3. `certifies_schmidt_rank_gt_one` (BRIDGE, conditional on the reproduction
   hypothesis): if a normalized pure bipartite state with binary observables
   reproduces `S`, its Schmidt rank exceeds one
   (`schmidt_rank_gt_one_of_chsh_violation`).

**From `Unification.TsirelsonBridge`.** The same intervals against that module's
bounds, all CONDITIONAL. There is one source of truth for each bound; this file
proves none of them again.

4. `exceeds_every_classical_mixture`: `S` strictly exceeds every finite
   probability mixture of deterministic local assignments
   (`classical_chsh_average_le`, which takes only the mixture).
5. `below_exact_quantum_attainment`: `S` lies strictly below the exact
   C⋆-algebraic attainment `2√2` of the Bell vector on the standard Pauli
   settings (`bell_chsh_eq`, an identity).
6. `below_box_value`: `S` lies strictly below the CHSH value `4` of the
   no-signalling box (`box_chsh_eq_four`, an identity).

`nv_interval` and `circuit_interval` (CONDITIONAL) pair item 1 with item 2 for
one interval each.

**What this anchor does not show.** It does not show that a measured correlation
is a record of any particular kind, or that the state in the laboratory is the
Bell state. It shows only that two measured intervals are consistent with proved
bounds, and that, under the reproduction premise, they meet the hypothesis of
one hub theorem.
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

/-- CONDITIONAL. A measured CHSH value at least `2.0714`, the lower end of the
narrower measured interval, strictly exceeds the CHSH value of every finite
separable record. Hub theorem: `chsh_record_bound`, which takes only the
separability of the record. The datum is not its hypothesis; it enters in the
comparison of the hub's bound `2` with `S`. -/
theorem exceeds_every_record (hlo : (circuitLo : ℝ) ≤ S)
    {P : JointLaw} (hP : IsSeparable P) :
    chsh (correlation P) < S := by
  have h2 : |chsh (correlation P)| ≤ 2 := chsh_record_bound hP
  have hS : (2 : ℝ) < S := lt_of_lt_of_le (by norm_num [circuitLo]) hlo
  calc chsh (correlation P) ≤ |chsh (correlation P)| := le_abs_self _
    _ ≤ 2 := h2
    _ < S := hS

/-- CONDITIONAL. A measured CHSH value at most `2.62`, the upper end of the wider
measured interval, lies strictly below the quantum value `2√2` attained by the
Bell state. Hub theorem: `bell_chsh_value`, an identity that takes no datum.
The datum enters only in the comparison with `2√2`. -/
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

/-- BRIDGE, conditional on the reproduction hypothesis. A normalized pure
bipartite state whose CHSH correlations for binary observables reproduce a
measured value of at least `2.0714` has Schmidt rank greater than one. Hub
theorem: `schmidt_rank_gt_one_of_chsh_violation`. Its violation hypothesis is
discharged by the measured lower bound, through `hrepro`. -/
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

/-- CONDITIONAL. The NV-centre 2015 interval `[2.22, 2.62]`: a measured value
in it excludes every finite separable record and lies strictly below the
Bell-state value `2√2`. Both conjuncts are CONDITIONAL theorems of this file. -/
theorem nv_interval (hlo : (nvLo : ℝ) ≤ S) (hhi : S ≤ (nvHi : ℝ)) :
    (∀ {P : JointLaw}, IsSeparable P → chsh (correlation P) < S) ∧
      S < chsh (quantumCorrelation (pureDensity bellState) bellAlice bellBob) := by
  have hlo' : (circuitLo : ℝ) ≤ S := by
    have : (circuitLo : ℝ) ≤ (nvLo : ℝ) := by norm_num [circuitLo, nvLo]
    linarith
  exact ⟨fun hP => exceeds_every_record hlo' hP, below_quantum_value hhi⟩

/-- CONDITIONAL. The superconducting-circuit 2023 interval `[2.0714, 2.0780]`: a
measured value in it excludes every finite separable record and lies strictly
below the Bell-state value `2√2`. Both conjuncts are CONDITIONAL theorems of
this file. -/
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

/-- CONDITIONAL. A measured CHSH value at least `2.0714` strictly exceeds every
finite probability mixture of deterministic local assignments. Hub theorem:
`classical_chsh_average_le`, which takes only the mixture. The datum is not its
hypothesis; it enters in the comparison of the hub's bound `2` with `S`. -/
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

/-- CONDITIONAL. A measured CHSH value at most `2.62` lies strictly below the
exact C⋆-algebraic attainment `2√2` of the Bell vector on the standard Pauli
settings. Hub theorem: `bell_chsh_eq`, an identity that takes no datum. The
datum enters only in the comparison with `2√2`. -/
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

/-- CONDITIONAL. A measured CHSH value at most `2.62` lies strictly below the
CHSH value of the no-signalling box. Hub theorem: `box_chsh_eq_four`, an
identity that takes no datum. The datum enters only in the comparison with
`4`. -/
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
