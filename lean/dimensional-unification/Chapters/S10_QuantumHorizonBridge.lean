import Chapters.S9_LivingIngress

/-!
# Chapter 10: Quantum Pinching, Stinespring Decoherence, and the Bekenstein–Jacobson Area Quantum

Connects exact finite-dimensional quantum measurement directly to Jacobson's horizon heat law:

1. **Quantum pinching and coherence loss (`pinch_trace_and_idempotent`,
   `pinching_coherence_loss_identity`, `pinching_strictly_reduces_purity_iff`):**
   diagonal pinching preserves trace, is idempotent, and splits Hilbert–Schmidt purity exactly into
   diagonal purity plus lost off-diagonal coherence; purity drops strictly iff any coherence is
   nonzero.
2. **Global unitary preservation (`hsPurity_eq_re_trace`, `unitary_preserves_trace_and_purity`):**
   any unitary evolution `U * ρ * Uᴴ` leaves both trace and Hilbert–Schmidt purity strictly
   invariant.
3. **Exact 4×4 Stinespring CNOT dephasing (`cnot4_unitary`, `qubit_stinespring_cnot_dephasing`):**
   evolving a qubit state `|ψ⟩⊗|0⟩` under the globally reversible 4×4 unitary `CNOT` and tracing out
   the environment reproduces diagonal pinching `pinch (qubitRho a b)` identically, preserves
   global purity, and strictly reduces local purity on every superposition (`a ≠ 0 ∧ b ≠ 0`).
4. **Temperature-independent Bekenstein–Hawking–Jacobson area quantum
   (`bekenstein_jacobson_area_per_bit`, `differential_local_horizon_area_shift`):**
   combining Landauer's bound `b k_B T ln 2 ≤ δQ` with Jacobson's Clausius balance
   `δQ = k_B T η δA` and `G_N = 1/(4ħη)` cancels Unruh temperature identically, yielding the
   universal lower bound `4 ln 2 · ħ G_N · b ≤ δA` per registered tick.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S10

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S4 DimensionalUnification.S5
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

/-! ## Section 1: Diagonal Pinching and Unitary Purity Invariance -/

/-- Diagonal pinching (complete dephasing) on a finite `d`-dimensional complex matrix. -/
def pinch {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i => ρ i i)

/-- Hilbert–Schmidt purity `∑ i j, |ρ i j|²` (equals `Re(Tr(ρᴴ * ρ))`). -/
def hsPurity {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (ρ i j)

/-- Diagonal pinching preserves trace identically and is idempotent. -/
theorem pinch_trace_and_idempotent {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (pinch ρ).trace = ρ.trace ∧ pinch (pinch ρ) = pinch ρ := by
  constructor
  · simp [pinch, Matrix.trace, Matrix.diag, Matrix.diagonal]
  · ext i j
    by_cases h : i = j
    · subst h; simp [pinch, Matrix.diagonal]
    · simp [pinch, Matrix.diagonal, h]

/-- Exact coherence-loss identity: total purity splits into pinched purity plus squared moduli of
removed off-diagonal coherences. -/
theorem pinching_coherence_loss_identity {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    hsPurity ρ = hsPurity (pinch ρ) +
      ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else Complex.normSq (ρ i j) := by
  unfold hsPurity pinch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, h]

/-- Pinching strictly reduces Hilbert–Schmidt purity iff at least one off-diagonal coherence is
nonzero. -/
theorem pinching_strictly_reduces_purity_iff {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    hsPurity (pinch ρ) < hsPurity ρ ↔ ∃ i j : Fin d, i ≠ j ∧ ρ i j ≠ 0 := by
  have hsplit := pinching_coherence_loss_identity ρ
  have hnonneg : ∀ i j : Fin d, 0 ≤ if i = j then (0 : ℝ) else Complex.normSq (ρ i j) := by
    intro i j
    split_ifs
    · exact le_rfl
    · exact Complex.normSq_nonneg _
  constructor
  · intro hlt
    have hsum_pos : 0 < ∑ i : Fin d, ∑ j : Fin d,
        if i = j then (0 : ℝ) else Complex.normSq (ρ i j) := by linarith [hsplit]
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i : Fin d, ∑ j : Fin d,
        (if i = j then (0 : ℝ) else Complex.normSq (ρ i j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h : i = j
      · simp [h]
      · simp [h, hnone i j h]
    linarith
  · rintro ⟨i₀, j₀, hne, hnz⟩
    have hpos_term : 0 < if i₀ = j₀ then (0 : ℝ) else Complex.normSq (ρ i₀ j₀) := by
      simp [hne, Complex.normSq_pos.mpr hnz]
    have hinner : 0 < ∑ j : Fin d, if i₀ = j then (0 : ℝ) else Complex.normSq (ρ i₀ j) :=
      lt_of_lt_of_le hpos_term
        (Finset.single_le_sum (fun j _ => hnonneg i₀ j) (Finset.mem_univ j₀))
    have houter : 0 < ∑ i : Fin d, ∑ j : Fin d,
        if i = j then (0 : ℝ) else Complex.normSq (ρ i j) :=
      lt_of_lt_of_le hinner
        (Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j)
          (Finset.mem_univ i₀))
    linarith [hsplit]

/-- Hilbert–Schmidt purity equals `Re(Tr(ρᴴ * ρ))`. -/
theorem hsPurity_eq_re_trace {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    hsPurity ρ = (ρᴴ * ρ).trace.re := by
  unfold hsPurity
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- Any unitary matrix `U` preserves both trace and Hilbert–Schmidt purity identically. -/
theorem unitary_preserves_trace_and_purity {d : ℕ}
    (U ρ : Matrix (Fin d) (Fin d) ℂ)
    (_h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) :
    (U * ρ * Uᴴ).trace = ρ.trace ∧ hsPurity (U * ρ * Uᴴ) = hsPurity ρ := by
  constructor
  · rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  · rw [hsPurity_eq_re_trace, hsPurity_eq_re_trace]
    congr 1
    have hprod : (U * ρ * Uᴴ)ᴴ * (U * ρ * Uᴴ) = U * (ρᴴ * ρ) * Uᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        U * (ρᴴ * Uᴴ) * (U * ρ * Uᴴ)
            = U * (ρᴴ * (Uᴴ * U) * ρ) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (ρᴴ * 1 * ρ) * Uᴴ := by rw [h2]
        _ = U * (ρᴴ * ρ) * Uᴴ := by simp only [Matrix.mul_one]
    rw [hprod, Matrix.trace_mul_cycle, h2, Matrix.one_mul]

/-! ## Section 2: Exact 4×4 Stinespring CNOT Dephasing -/

/-- Exact 4×4 CNOT unitary flipping the environment qubit iff the system qubit is `1`
(basis ordering `(s, e) ↦ 2 * s + e`). -/
def cnot4 : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) ∨
       (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 1 else 0

/-- Single-qubit state matrix `|ψ⟩⟨ψ|` for amplitudes `(a, b)`. -/
def qubitRho (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (if i = 0 then a else b) * star (if j = 0 then a else b)

/-- Initial system–environment product matrix `(|ψ⟩⊗|0⟩)(⟨ψ|⊗⟨0|)`. -/
def qubitProdRho (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    (if i = 0 then a else if i = 2 then b else 0) *
      star (if j = 0 then a else if j = 2 then b else 0)

/-- Partial trace over the 2-state environment qubit. -/
def partialTraceEnv (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    M ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
      M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩

/-- The 4×4 CNOT gate is exactly unitary (`U * Uᴴ = I` and `Uᴴ * U = I`). -/
theorem cnot4_unitary : cnot4 * cnot4ᴴ = 1 ∧ cnot4ᴴ * cnot4 = 1 := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [cnot4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four])

/-- **Exact Stinespring CNOT dephasing:** global reversible 4×4 CNOT interaction followed by
environment partial trace reproduces diagonal pinching `pinch (qubitRho a b)` identically,
preserves global purity, and strictly reduces local purity on every superposition (`a ≠ 0 ∧ b ≠ 0`). -/
theorem qubit_stinespring_cnot_dephasing (a b : ℂ) :
    partialTraceEnv (cnot4 * qubitProdRho a b * cnot4ᴴ) = pinch (qubitRho a b) ∧
    hsPurity (cnot4 * qubitProdRho a b * cnot4ᴴ) = hsPurity (qubitProdRho a b) ∧
    (a ≠ 0 → b ≠ 0 →
      hsPurity (partialTraceEnv (cnot4 * qubitProdRho a b * cnot4ᴴ)) <
        hsPurity (qubitRho a b)) := by
  have hdeph : partialTraceEnv (cnot4 * qubitProdRho a b * cnot4ᴴ) = pinch (qubitRho a b) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [partialTraceEnv, cnot4, qubitProdRho, pinch, qubitRho,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal, Fin.sum_univ_four]
  have hpure := (unitary_preserves_trace_and_purity cnot4 (qubitProdRho a b)
    cnot4_unitary.1 cnot4_unitary.2).2
  refine ⟨hdeph, hpure, fun ha hb => ?_⟩
  rw [hdeph, pinching_strictly_reduces_purity_iff]
  refine ⟨0, 1, by decide, ?_⟩
  simp [qubitRho, ha, hb]

/-! ## Section 3: Bekenstein–Hawking–Jacobson Area Quantum Per Registered Bit -/

/-- **Temperature-independent horizon area bound per registered bit:**
combining Landauer's floor `b k_B T ln 2 ≤ δQ` with Jacobson's Clausius law `δQ = k_B T η δA`
and `G_N = 1/(4ħη)` cancels Unruh temperature `k_B T` identically, yielding the universal bound
`4 ln 2 · ħ G_N · b ≤ δA` (strictly positive for `1 ≤ b`). -/
theorem bekenstein_jacobson_area_per_bit
    {bath : ThermalBath} {ħ η δQ δA : ℝ} {b : ℕ}
    (hħ : 0 < ħ) (hη : 0 < η) (hb : 1 ≤ b)
    (hlandauer : (b : ℝ) * (bath.kT * Real.log 2) ≤ δQ)
    (hclausius : δQ = bath.kT * η * δA) :
    let G_N : ℝ := 1 / (4 * ħ * η)
    (4 * Real.log 2) * (ħ * G_N) * (b : ℝ) ≤ δA ∧
    0 < (4 * Real.log 2) * (ħ * G_N) * (b : ℝ) := by
  have hkT : 0 < bath.kT := bath.hkT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hcoeff : (4 * Real.log 2) * (ħ * (1 / (4 * ħ * η))) = Real.log 2 / η := by
    field_simp [hħ.ne', hη.ne']
  have hbound : (4 * Real.log 2) * (ħ * (1 / (4 * ħ * η))) * (b : ℝ) ≤ δA := by
    rw [hcoeff]
    have hmul : (b : ℝ) * Real.log 2 ≤ η * δA := by
      have h1 : bath.kT * ((b : ℝ) * Real.log 2) ≤ bath.kT * (η * δA) := by
        linarith
      exact le_of_mul_le_mul_left h1 hkT
    have hdiv : Real.log 2 / η * (b : ℝ) ≤ δA := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hη).mpr (by linarith)
    exact hdiv
  have hpos : 0 < (4 * Real.log 2) * (ħ * (1 / (4 * ħ * η))) * (b : ℝ) := by
    rw [hcoeff]
    exact mul_pos (div_pos hlog2 hη) hb_pos
  exact ⟨hbound, hpos⟩

/-- **Differential local horizon area shifts from `LocalAnchorNetwork`:**
at the same metatime step `t = 1`, the silent site registers `0` minimum area shift while the
ticking site requires a strictly positive horizon area increase `≥ 4 ln 2 · ħ G_N · b`. -/
theorem differential_local_horizon_area_shift
    {bath : ThermalBath} {ħ η δQ_tick δA_tick : ℝ} {b : ℕ}
    (hħ : 0 < ħ) (hη : 0 < η) (hb : 1 ≤ b)
    (hclausius : δQ_tick = bath.kT * η * δA_tick) :
    let G_N : ℝ := 1 / (4 * ħ * η)
    let A : Bool → Type := fun _ => Bool
    let W : Bool → Type := fun p => if p then Fin 5 else Fin 3
    let N : LocalAnchorNetwork Bool A W W :=
      { machine := fun p => by
          cases p
          · exact programmableDelayMachine 0
          · exact programmableDelayMachine 2 }
    let cfg : LocalAnchorNetwork.Config A W :=
      fun p => by
        cases p
        · exact (false, (0 : Fin 3))
        · exact (false, (0 : Fin 5))
    (N.localHeatFloor bath b cfg false 1 ≤ δQ_tick →
      (4 * Real.log 2) * (ħ * G_N) * (b : ℝ) ≤ δA_tick) ∧
    N.localHeatFloor bath b cfg true 1 = 0 ∧
    0 < (4 * Real.log 2) * (ħ * G_N) * (b : ℝ) := by
  let A : Bool → Type := fun _ => Bool
  let W : Bool → Type := fun p => if p then Fin 5 else Fin 3
  let N : LocalAnchorNetwork Bool A W W :=
    { machine := fun p => by
        cases p
        · exact programmableDelayMachine 0
        · exact programmableDelayMachine 2 }
  let cfg : LocalAnchorNetwork.Config A W :=
    fun p => by
      cases p
      · exact (false, (0 : Fin 3))
      · exact (false, (0 : Fin 5))
  have ht0 : N.localTickCount cfg false 1 = 1 :=
    (programmable_metatime_decoupling 0).2.2.1
  have ht1 : N.localTickCount cfg true 1 = 0 :=
    ((programmable_metatime_decoupling 2).1 1 (by omega)).2
  have hzero_heat : N.localHeatFloor bath b cfg true 1 = 0 := by
    unfold LocalAnchorNetwork.localHeatFloor
    rw [ht1]
    simp
  have htick_pos := (bekenstein_jacobson_area_per_bit (bath := bath)
    (δQ := (b : ℝ) * (bath.kT * Real.log 2))
    (δA := (b : ℝ) * Real.log 2 / η)
    hħ hη hb le_rfl (by field_simp [hη.ne'])).2
  refine ⟨fun hge => ?_, hzero_heat, htick_pos⟩
  have hland : (b : ℝ) * (bath.kT * Real.log 2) ≤ δQ_tick := by
    unfold LocalAnchorNetwork.localHeatFloor at hge
    rw [ht0] at hge
    simpa only [Nat.cast_one, one_mul] using hge
  exact (bekenstein_jacobson_area_per_bit hħ hη hb hland hclausius).1

end

end DimensionalUnification.S10
