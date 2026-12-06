import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Unification.EchoRecord
import Unification.MeasurementAsErasure
import Unification.RecordRequiresErasure
import Unification.TimeFromReversibleWhole
import Unification.TripodRecord

/-!
# MRI Spin Echoes, Irreversible `T₂` Records, and Multiple-Quantum Coherence Tensor Order (`Unification.MRIEcho`)

Extends `Unification.EchoRecord` with concrete NMR/MRI measurement-machine physics for a
multi-rung 3.0 T clinical MRI experimental ladder, strictly under the **whole → record** framing:

- **Self-contained Bloch/echo interface:** This module defines a minimal, self-contained interface
  (`Bloch`, `Echo`, `CPMG`, `MQC`) and builds directly on `Unification.EchoRecord`,
  `Unification.MeasurementAsErasure`, `Unification.RecordRequiresErasure`, and
  `Unification.TripodRecord` without duplicating `EchoRecord`'s general theorems.

## Main Results (all proved without proof shortcuts; standard foundations only)

1. **Section 1 — Reversible Unitary Bloch Dephasing (`T₂*`) and Exact Refocusing Echo:**
   - Single-spin `z`-precession `rzUnitary φ` and `180°` refocusing pulse `piPulse`: proved unitary
     (`rzUnitary_isUnitary`, `piPulse_isUnitary`) with exact Hahn conjugation identity
     `piPulse * rzUnitary φ * piPulse = rzUnitary (-φ)` (`piPulse_mul_rz_mul_piPulse`).
   - Exact single-spin and finite-ensemble refocusing for **arbitrary** static inhomogeneity
     `ω : Fin N → ℝ` and echo half-time `τ : ℝ`:
     - `hahnEchoUnitary_eq_piPulse`: `rzUnitary (ω * τ) * piPulse * rzUnitary (ω * τ) = piPulse`;
     - `cpmgCycleUnitary_eq_one` & `cpmgTrainUnitary_eq_one`: every `n`-echo CPMG train evaluates
       to the identity `1` on every spin regardless of `ω j`;
     - `cpmg_restores_every_spin_density` & `cpmg_restores_ensemble_transverse`: restores every
       spin's density matrix with zero entropy increase and full ensemble magnetization;
     - `fid_cancels_to_zero_while_cpmg_recovers`: explicit 2-spin ensemble witness whose Free
       Induction Decay (`T₂*` dephasing) cancels identically to `0` at `τ = π / (2 ω₀)` while
       Hahn/CPMG refocusing recovers full amplitude `1 / 2` (fidelity `1`). Static `T₂*` dephasing
       is therefore coherent evolution in the reversible whole, **not** a record.

2. **Section 2 — Irreversible `T₂` / Environment-Coupled Decay as a Record (No Refocusing Pulse Restores It):**
   - **Stochastic dynamic phase model (`StochasticPhasePerturbation`):** independent random phase
     increments `δ₁, δ₂` across `[0, τ]` and `[τ, 2τ]` leave Hahn echo residual `δ₂ - δ₁`, whose
     ensemble factor equals `‖charFn ν δ‖² ≤ 1` (`stochasticEchoFactor_eq_normSq_charFn`) and is
     strictly `< 1` whenever at least two positive-probability outcomes carry distinct phases mod
     `2π` (`stochastic_t2_echo_strictly_lt_one`).
   - **Quantum dephasing channel (`dephaseDensity γ hγ ρ`):** convex mixture of `I` and `σ_z`
     conjugation scaling transverse coherence by `γ ∈ [-1, 1]`. Connects identically to
     `EchoRecord.partialRecordEcho θ` at `γ = cos(2θ)` (`dephaseDensity_plusState_eq_partialRecordEcho`).
   - **Universal Refocusing Impossibility & Fidelity Ceiling:**
     - `no_unitary_refocusing_restores_t2_dephased`: once `|γ| < 1`, **no** unitary refocusing
       pulse `V ∈ U(2)` whatsoever can restore `plusState` (proved via unitary invariance of
       purity, since `purity = (1 + γ²) / 2 < 1`);
     - `universal_refocusing_fidelity_ceiling`: for **every** `γ ∈ [0, 1]` and **every** unitary
       refocusing pulse `V ∈ U(2)`,
       `EchoRecord.echoOverlap plusState (unitaryConjDensity hV₂ (dephaseDensity γ hγ plusState)) ≤ (1 + γ) / 2`.
   - **CPMG Echo-Spacing Recoverability Curve (`cpmgSignal`):**
     At fixed total echo time `T > 0` with diffusivity `D > 0` and gradient `G > 0`,
     `cpmgSignal T T₂ D γ_g G τ = exp (-T / T₂ - (1/12) D γ_g² G² T τ²)` is strictly decreasing in
     echo spacing `τ ≥ 0` (`cpmgSignal_strictAnti_in_spacing`), bounded above by the irreversible
     `T₂` record ceiling `exp (-T / T₂)` (`cpmgSignal_le_t2_ceiling`), and approaches that ceiling
     as `τ → 0` (`cpmgSignal_tendsto_t2_ceiling`).

3. **Section 3 — Multiple-Quantum Coherence (MQC) Order as Tensor Order of the Density Operator:**
   - For `N` spin-1/2 particles (`SpinConfig N := Fin N → Bool`), defines `spinUpCount`,
     `coherenceOrder r c := (spinUpCount r : ℤ) - (spinUpCount c : ℤ)`, tensor correlation order
     `flippedSpinCount r c` (number of active spin operators differing between `r` and `c`), and
     collective phase-encoding rotation `collectiveRz N φ`.
   - Proves exact phase-encoding transformation
     `(collectiveRz N φ * ρ * (collectiveRz N φ)ᴴ) r c = exp (-i φ · coherenceOrder r c) * ρ r c`
     (`collectiveRz_conj_entry`).
   - Proves the **tensor-order lower bound** `(coherenceOrder r c).natAbs ≤ flippedSpinCount r c ≤ N`
     (`natAbs_coherenceOrder_le_flippedSpinCount`, `mqc_order_requires_tensor_order`): any nonzero
     `p`-quantum coherence requires at least `p` correlated spins; in particular, `|p| = 3` (iTQC)
     requires at least 3 correlated spins (`tqc_requires_three_correlated_spins`).
   - Proves independent-bath vs. collective-bath MQC decoherence separation:
     - Independent single-spin dephasing scales as `γ ^ (flippedSpinCount r c) ≤ γ ^ |p|`
       (`mqc_independent_dephasing_le_order_pow`);
     - Collective correlated Gaussian phase dephasing `exp (-p² σ² / 2)` decays strictly faster
       than independent `exp (-|p| σ² / 2)` for every coherence order `|p| ≥ 2`
       (`mqc_collective_faster_than_independent_of_ge_two`).
   - Proves `pinch_annihilates_nonzero_mqc`: full spin-basis registration (`MeasurementAsErasure.pinch id`)
     annihilates every `p ≠ 0` MQC coherence.

4. **Section 4 — Spine Integration & Honest Epistemic Status (`CONJECTURE`):**
   - `mri_t2_record_universal_tradeoff`: unites the universal `U(2)` refocusing ceiling
     `(1 + cos(2θ))/2 = cos²(θ)` with `EchoRecord.partialRecord_echo_and_heat_monotone_tradeoff`'s
     Landauer heat floor `k_B T ln 2 · h₂(sin² θ)`.
   - `tqc_tensor_order_and_tripod_three`: records the exact algebraic match between the minimum
     3-spin correlation order of `|p| = 3` MQC (`3 ≤ flippedSpinCount r c`) and the unique `k = 3`
     tensor order of `TripodRecord.computation_singles_out_three` (`2 k² / (k² - 1) = 9/4 ↔ k = 3`).
   - **CONJECTURE (Physical Identification — NOT proved in Lean):** identifying `T₂*` dephasing
     with the unregistered reversible whole, `T₂` dephasing with a Landauer-paid record at a cut,
     or 3-spin CRAZED iTQC (`|p| = 3`) with the trilinear `k = 3` tripod of `9/4` is an empirical
     physics hypothesis to be probed experimentally.
-/

namespace Unification.MRIEcho

open Matrix Finset Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section

/-! ## Section 1: Reversible Unitary Bloch Dephasing (`T₂*`) and Exact Refocusing Echo -/

section BlochUnitaryEcho

/-- Single-spin `z`-axis free precession unitary `R_z(φ) = diag(e^{-i φ / 2}, e^{i φ / 2})`
on `Fin 2`. -/
def rzUnitary (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i =>
    if i = 0 then Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ))
    else Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))

/-- Ideal `180°` refocusing `π`-pulse unitary `σ_x = [[0, 1], [1, 0]]` on `Fin 2`
(up to a global phase `-i` which cancels identically in conjugation `U ρ Uᴴ`). -/
def piPulse : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

private lemma exp_neg_I_mul_conj (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma exp_I_mul_conj (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma exp_I_mul_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h : Complex.I * (x : ℂ) + -Complex.I * (x : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

private lemma exp_neg_I_mul_exp_I (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [mul_comm, exp_I_mul_exp_neg_I]

/-- `rzUnitary φ` is unitary (`U * Uᴴ = 1` and `Uᴴ * U = 1`). -/
theorem rzUnitary_isUnitary (φ : ℝ) :
    rzUnitary φ * (rzUnitary φ)ᴴ = 1 ∧ (rzUnitary φ)ᴴ * rzUnitary φ = 1 := by
  have hconj : (rzUnitary φ)ᴴ = rzUnitary (-φ) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, rzUnitary, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j
    · simp only [↓reduceIte]
      have h := exp_neg_I_mul_conj (φ / 2)
      simpa [neg_div, mul_neg] using h
    · simp
    · simp
    · simp only [↓reduceIte]
      have h := exp_I_mul_conj (φ / 2)
      simpa [neg_div, mul_neg] using h
  rw [hconj]
  constructor
  · ext i j
    simp only [rzUnitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j
    · simp only [↓reduceIte]
      have h := exp_neg_I_mul_exp_I (φ / 2)
      simpa [neg_div, mul_neg] using h
    · simp
    · simp
    · simp only [↓reduceIte]
      have h := exp_I_mul_exp_neg_I (φ / 2)
      simpa [neg_div, mul_neg] using h
  · ext i j
    simp only [rzUnitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j
    · simp only [↓reduceIte]
      have h := exp_I_mul_exp_neg_I (φ / 2)
      simpa [neg_div, mul_neg] using h
    · simp
    · simp
    · simp only [↓reduceIte]
      have h := exp_neg_I_mul_exp_I (φ / 2)
      simpa [neg_div, mul_neg] using h

/-- Group law of free precession: `R_z(φ₁) R_z(φ₂) = R_z(φ₁ + φ₂)`. -/
theorem rzUnitary_mul (φ₁ φ₂ : ℝ) :
    rzUnitary φ₁ * rzUnitary φ₂ = rzUnitary (φ₁ + φ₂) := by
  ext i j
  simp only [rzUnitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j
  · change Complex.exp (-Complex.I * ((φ₁ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((φ₂ / 2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (((φ₁ + φ₂) / 2 : ℝ) : ℂ))
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · simp
  · simp
  · change Complex.exp (Complex.I * ((φ₁ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((φ₂ / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((φ₁ + φ₂) / 2 : ℝ) : ℂ))
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

/-- Zero-angle precession is the identity matrix. -/
theorem rzUnitary_zero : rzUnitary 0 = 1 := by
  ext i j
  simp only [rzUnitary, Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `piPulse` is Hermitian (`Pᴴ = P`), involutive (`P * P = 1`), and unitary. -/
theorem piPulse_conjTranspose : piPulseᴴ = piPulse := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [piPulse, Matrix.conjTranspose_apply]

theorem piPulse_mul_self : piPulse * piPulse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piPulse, Matrix.mul_apply, Fin.sum_univ_two]

theorem piPulse_isUnitary : piPulse * piPulseᴴ = 1 ∧ piPulseᴴ * piPulse = 1 := by
  rw [piPulse_conjTranspose]
  exact ⟨piPulse_mul_self, piPulse_mul_self⟩

/-- **Fundamental Hahn Conjugation Identity:**
a `180°` refocusing pulse inverts the sign of `z`-axis phase accumulation:
`piPulse * R_z(φ) * piPulse = R_z(-φ)`. -/
theorem piPulse_mul_rz_mul_piPulse (φ : ℝ) :
    piPulse * rzUnitary φ * piPulse = rzUnitary (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piPulse, rzUnitary, Matrix.mul_apply, Fin.sum_univ_two, neg_div, mul_neg]

/-- Single-spin **Hahn spin-echo unitary** for static frequency offset `ω` and half-echo time `τ`:
free precession `τ`, `180°` refocusing pulse, free precession `τ`. -/
def hahnEchoUnitary (ω τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rzUnitary (ω * τ) * piPulse * rzUnitary (ω * τ)

/-- **Exact Hahn Spin-Echo Refocusing Theorem:**
for **every** static frequency offset `ω : ℝ` and **every** half-echo delay `τ : ℝ`, the
accumulated `T₂*` dephasing cancels identically:
`R_z(ω τ) · π · R_z(ω τ) = π`. -/
theorem hahnEchoUnitary_eq_piPulse (ω τ : ℝ) :
    hahnEchoUnitary ω τ = piPulse := by
  unfold hahnEchoUnitary
  calc
    rzUnitary (ω * τ) * piPulse * rzUnitary (ω * τ)
        = rzUnitary (ω * τ) * (piPulse * rzUnitary (ω * τ) * piPulse) * piPulse := by
          simp only [Matrix.mul_assoc, piPulse_mul_self, Matrix.mul_one]
    _ = rzUnitary (ω * τ) * rzUnitary (-(ω * τ)) * piPulse := by
          rw [piPulse_mul_rz_mul_piPulse]
    _ = rzUnitary (ω * τ + -(ω * τ)) * piPulse := by
          rw [rzUnitary_mul]
    _ = piPulse := by
          rw [add_neg_cancel, rzUnitary_zero, Matrix.one_mul]

/-- One full two-echo **CPMG refocusing cycle** (`τ - π - 2τ - π - τ`), which equals the
identity operator for every static frequency offset `ω` and spacing `τ`. -/
def cpmgCycleUnitary (ω τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hahnEchoUnitary ω τ * hahnEchoUnitary ω τ

/-- **Exact CPMG Cycle Theorem:** every static offset `ω` refocuses identically to `1`. -/
theorem cpmgCycleUnitary_eq_one (ω τ : ℝ) :
    cpmgCycleUnitary ω τ = 1 := by
  unfold cpmgCycleUnitary
  rw [hahnEchoUnitary_eq_piPulse, piPulse_mul_self]

/-- An `n`-cycle **CPMG echo train** unitary `(cpmgCycleUnitary ω τ)^n`. -/
def cpmgTrainUnitary (ω τ : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (cpmgCycleUnitary ω τ) ^ n

/-- **Exact `n`-Echo CPMG Train Theorem:** for every static offset `ω`, spacing `τ`, and echo
count `n`, the `n`-cycle CPMG train equals `1`. -/
theorem cpmgTrainUnitary_eq_one (ω τ : ℝ) (n : ℕ) :
    cpmgTrainUnitary ω τ n = 1 := by
  unfold cpmgTrainUnitary
  rw [cpmgCycleUnitary_eq_one, one_pow]

/-- Unitarity of `cpmgTrainUnitary ω τ n`. -/
theorem cpmgTrainUnitary_isUnitary (ω τ : ℝ) (n : ℕ) :
    cpmgTrainUnitary ω τ n * (cpmgTrainUnitary ω τ n)ᴴ = 1 ∧
    (cpmgTrainUnitary ω τ n)ᴴ * cpmgTrainUnitary ω τ n = 1 := by
  rw [cpmgTrainUnitary_eq_one]
  simp

/-- A finite ensemble of `N` non-interacting spins experiencing static `B₀` inhomogeneity
`ω : Fin N → ℝ` (static `T₂*` frequency dispersion) and initial single-spin density matrices
`ρ₀ : Fin N → DensityMatrix (Fin 2)`. -/
structure StaticSpinEnsemble (N : ℕ) where
  /-- Static local frequency offset `ω j = γ ΔB₀(j)` of spin `j`. -/
  freq : Fin N → ℝ
  /-- Initial density matrix of spin `j`. -/
  init : Fin N → MeasurementAsErasure.DensityMatrix (Fin 2)

/-- Transverse single-spin complex coherence `ρ₀₁ = ⟨0|ρ|1⟩` (proportional to `M_x - i M_y`). -/
def transverseCoherence (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ρ 0 1

/-- Free induction decay (`FID`) state of spin `j` at time `t` under static offset `ω j`. -/
def fidSpinState {N : ℕ} (E : StaticSpinEnsemble N) (j : Fin N) (t : ℝ) :
    MeasurementAsErasure.DensityMatrix (Fin 2) :=
  MeasurementAsErasure.unitaryConjDensity (rzUnitary_isUnitary (E.freq j * t)).2 (E.init j)

/-- Exact phase precession of transverse coherence during FID:
`(R_z(φ) ρ R_z(φ)ᴴ)_{01} = e^{-i φ} ρ_{01}`. -/
theorem rzUnitary_conj_transverse (φ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    transverseCoherence (MeasurementAsErasure.unitaryConj (rzUnitary φ) ρ) =
      Complex.exp (-Complex.I * (φ : ℂ)) * transverseCoherence ρ := by
  unfold transverseCoherence MeasurementAsErasure.unitaryConj
  simp only [rzUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq, star_zero, zero_mul, mul_zero, add_zero, zero_add]
  rw [exp_I_mul_conj, mul_assoc, mul_comm (ρ 0 1), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Ensemble-averaged transverse signal `(1 / N) ∑_j (ρ_j)_{01}` during Free Induction Decay (`FID`). -/
def fidEnsembleSignal {N : ℕ} (E : StaticSpinEnsemble N) (t : ℝ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j : Fin N, transverseCoherence (fidSpinState E j t).mat

/-- CPMG-refocused state of spin `j` after `n` CPMG cycles of half-spacing `τ`. -/
def cpmgSpinState {N : ℕ} (E : StaticSpinEnsemble N) (j : Fin N) (τ : ℝ) (n : ℕ) :
    MeasurementAsErasure.DensityMatrix (Fin 2) :=
  MeasurementAsErasure.unitaryConjDensity (cpmgTrainUnitary_isUnitary (E.freq j) τ n).2 (E.init j)

/-- Ensemble-averaged transverse signal after `n` CPMG cycles. -/
def cpmgEnsembleSignal {N : ℕ} (E : StaticSpinEnsemble N) (τ : ℝ) (n : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j : Fin N, transverseCoherence (cpmgSpinState E j τ n).mat

/-- **Static `T₂*` Dephasing Is Not a Record (Exact Ensemble CPMG Restoration):**
for every finite spin ensemble `E` with arbitrary static inhomogeneity `E.freq`, every echo
half-spacing `τ`, and every cycle count `n`:
1. every individual spin density matrix is restored identically (`cpmgSpinState = init`),
2. every spin's von Neumann entropy is unchanged (zero erasure, zero Landauer heat), and
3. the ensemble transverse signal equals the exact `t = 0` signal identically. -/
theorem cpmg_restores_every_spin_density {N : ℕ} (E : StaticSpinEnsemble N) (τ : ℝ) (n : ℕ) :
    (∀ j : Fin N, cpmgSpinState E j τ n = E.init j) ∧
    (∀ j : Fin N, MeasurementAsErasure.vonNeumannEntropy (cpmgSpinState E j τ n) =
      MeasurementAsErasure.vonNeumannEntropy (E.init j)) ∧
    cpmgEnsembleSignal E τ n = fidEnsembleSignal E 0 := by
  have hspin : ∀ j : Fin N, cpmgSpinState E j τ n = E.init j := by
    intro j
    ext r c
    change MeasurementAsErasure.unitaryConj (cpmgTrainUnitary (E.freq j) τ n) (E.init j).mat r c =
      (E.init j).mat r c
    rw [cpmgTrainUnitary_eq_one, MeasurementAsErasure.unitaryConj]
    simp
  refine ⟨hspin, fun j => by rw [hspin j], ?_⟩
  unfold cpmgEnsembleSignal fidEnsembleSignal
  apply congrArg ((1 / (N : ℂ)) * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hspin j]
  change transverseCoherence (E.init j).mat =
    transverseCoherence (MeasurementAsErasure.unitaryConj (rzUnitary (E.freq j * 0)) (E.init j).mat)
  rw [mul_zero, rzUnitary_zero, MeasurementAsErasure.unitaryConj, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- **Apparent `T₂*` FID Collapse vs. Exact Echo Recovery (Explicit 2-Spin Witness):**
For two initially coherent `|+⟩⟨+|` spins with opposite static offsets `ω = ![ω₀, -ω₀]` (`ω₀ ≠ 0`),
at `τ = π / (2 ω₀)`:
- the Free Induction Decay signal vanishes **identically** (`fidEnsembleSignal = 0`), while
- every `n`-cycle CPMG echo recovers the exact initial signal `1 / 2` and every spin's exact
  density matrix `|+⟩⟨+|` with zero entropy change. -/
theorem fid_cancels_to_zero_while_cpmg_recovers {ω₀ : ℝ} (hω : ω₀ ≠ 0) (n : ℕ) :
    let E : StaticSpinEnsemble 2 :=
      { freq := fun j => if j = 0 then ω₀ else -ω₀
        init := fun _ => EchoRecord.plusState }
    let τ : ℝ := Real.pi / (2 * ω₀)
    fidEnsembleSignal E τ = 0 ∧
    cpmgEnsembleSignal E τ n = (1 / 2 : ℂ) ∧
    (∀ j : Fin 2, cpmgSpinState E j τ n = EchoRecord.plusState) := by
  dsimp only
  set E : StaticSpinEnsemble 2 :=
    { freq := fun j => if j = 0 then ω₀ else -ω₀
      init := fun _ => EchoRecord.plusState }
  set τ : ℝ := Real.pi / (2 * ω₀)
  have hωτ : ω₀ * τ = Real.pi / 2 := by
    simp only [τ]
    field_simp [hω]
  have hfid0 : fidEnsembleSignal E τ = 0 := by
    unfold fidEnsembleSignal fidSpinState
    rw [Fin.sum_univ_two]
    change (1 / (2 : ℂ)) *
      (transverseCoherence (MeasurementAsErasure.unitaryConj (rzUnitary (ω₀ * τ)) EchoRecord.plusState.mat) +
       transverseCoherence (MeasurementAsErasure.unitaryConj (rzUnitary (-ω₀ * τ)) EchoRecord.plusState.mat)) = 0
    rw [rzUnitary_conj_transverse, rzUnitary_conj_transverse]
    have hplus : transverseCoherence EchoRecord.plusState.mat = (1 / 2 : ℂ) := rfl
    have hneg : -ω₀ * τ = -(Real.pi / 2) := by linarith
    rw [hplus, hωτ, hneg]
    have h1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      have heq : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have h2 : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
      have heq : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.exp_pi_div_two_mul_I]
    rw [h1, h2]
    ring
  have hrest := cpmg_restores_every_spin_density E τ n
  have hcpmg : cpmgEnsembleSignal E τ n = (1 / 2 : ℂ) := by
    rw [hrest.2.2]
    unfold fidEnsembleSignal fidSpinState
    rw [Fin.sum_univ_two]
    change (1 / (2 : ℂ)) *
      (transverseCoherence (MeasurementAsErasure.unitaryConj (rzUnitary (ω₀ * 0)) EchoRecord.plusState.mat) +
       transverseCoherence (MeasurementAsErasure.unitaryConj (rzUnitary (-ω₀ * 0)) EchoRecord.plusState.mat)) =
      (1 / 2 : ℂ)
    have hplus : transverseCoherence EchoRecord.plusState.mat = (1 / 2 : ℂ) := rfl
    rw [mul_zero, mul_zero, rzUnitary_zero, MeasurementAsErasure.unitaryConj,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hplus]
    norm_num
  exact ⟨hfid0, hcpmg, hrest.1⟩

end BlochUnitaryEcho

/-! ## Section 2: Irreversible `T₂` / Stochastic Environment-Coupled Decay as a Record -/

section IrreversibleT2Record

/-! ### Part 2A: Stochastic Dynamic Phase Fluctuations Across Half-Echo Intervals -/

/-- Characteristic function `E[e^{i δ}] = ∑_ω p(ω) e^{i δ(ω)}` of a finite phase distribution. -/
def phaseCharFn {Ω : Type*} [Fintype Ω] (ν : Landauer.ProbDist Ω) (δ : Ω → ℝ) : ℂ :=
  ∑ ω : Ω, (ν.prob ω : ℂ) * Complex.exp (Complex.I * (δ ω : ℂ))

/-- Ensemble Hahn echo attenuation factor for two independent dynamic phase draws `δ₁, δ₂`
across `[0, τ]` and `[τ, 2τ]` (residual echo phase `δ₂ - δ₁`). -/
def stochasticEchoFactor {Ω : Type*} [Fintype Ω] (ν : Landauer.ProbDist Ω) (δ : Ω → ℝ) : ℂ :=
  ∑ ω₁ : Ω, ∑ ω₂ : Ω,
    ((ν.prob ω₁ * ν.prob ω₂ : ℝ) : ℂ) * Complex.exp (Complex.I * ((δ ω₂ - δ ω₁ : ℝ) : ℂ))

/-- Exact factorization: the stochastic Hahn echo factor equals `‖E[e^{i δ}]‖²` (real nonnegative). -/
theorem stochasticEchoFactor_eq_normSq_charFn {Ω : Type*} [Fintype Ω]
    (ν : Landauer.ProbDist Ω) (δ : Ω → ℝ) :
    stochasticEchoFactor ν δ = ((‖phaseCharFn ν δ‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : phaseCharFn ν δ * star (phaseCharFn ν δ) = ((‖phaseCharFn ν δ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hmul]
  unfold stochasticEchoFactor phaseCharFn
  rw [star_sum, Finset.sum_mul]
  conv_rhs =>
    arg 2
    ext ω₂
    rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, exp_I_mul_conj]
  push_cast
  have hexp : Complex.exp (Complex.I * ((δ ω₂ : ℂ) - (δ ω₁ : ℂ))) =
      Complex.exp (Complex.I * (δ ω₂ : ℂ)) * Complex.exp (-Complex.I * (δ ω₁ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- **Strict `T₂` Echo Attenuation Under Non-Degenerate Stochastic Phase Coupling:**
whenever the bath imparts at least two distinct phases mod `2π` with positive probability across
the independent half-echo intervals `[0, τ]` and `[τ, 2τ]`, the Hahn echo factor is strictly
less than `1` (`‖stochasticEchoFactor ν δ‖ < 1`). -/
theorem stochastic_t2_echo_strictly_lt_one {Ω : Type*} [Fintype Ω]
    (ν : Landauer.ProbDist Ω) (δ : Ω → ℝ)
    (ω₁ ω₂ : Ω) (h1 : 0 < ν.prob ω₁) (h2 : 0 < ν.prob ω₂)
    (hne : Complex.exp (Complex.I * (δ ω₁ : ℂ)) ≠ Complex.exp (Complex.I * (δ ω₂ : ℂ))) :
    ‖stochasticEchoFactor ν δ‖ < 1 := by
  rw [stochasticEchoFactor_eq_normSq_charFn, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  -- Prove `‖phaseCharFn ν δ‖ < 1` via exact algebraic identity on `1 - ‖∑ p_ω z_ω‖²`.
  set z : Ω → ℂ := fun ω => Complex.exp (Complex.I * (δ ω : ℂ))
  have hznorm : ∀ ω : Ω, ‖z ω‖ = 1 := fun ω => by
    simp only [z, mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I (δ ω)
  have hznormSq : ∀ ω : Ω, (z ω * star (z ω)).re = 1 := fun ω => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      hznorm ω, one_pow]
  -- Expand `1 - ‖∑ p_ω z_ω‖² = (1/2) ∑_a ∑_b p_a p_b ‖z_a - z_b‖² > 0`.
  have hdiff_id :
      1 - ‖phaseCharFn ν δ‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b * ‖z a - z b‖ ^ 2 := by
    have hnorm_sub : ∀ a b : Ω,
        ‖z a - z b‖ ^ 2 = 2 - 2 * (z a * star (z b)).re := by
      intro a b
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (z a - z b)),
        ← Complex.mul_conj, ← Complex.star_def]
      have hexp : (z a - z b) * star (z a - z b) =
          z a * star (z a) + z b * star (z b) - z a * star (z b) - z b * star (z a) := by
        rw [star_sub]; ring
      rw [hexp, Complex.sub_re, Complex.sub_re, Complex.add_re, hznormSq a, hznormSq b]
      have hsym : (z b * star (z a)).re = (z a * star (z b)).re := by
        have h := Complex.conj_re (z a * star (z b))
        rw [← Complex.star_def, star_mul', star_star, mul_comm] at h
        exact h
      linarith
    have hsum_re : ‖phaseCharFn ν δ‖ ^ 2 =
        ∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b * (z a * star (z b)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (phaseCharFn ν δ)),
        ← Complex.mul_conj, ← Complex.star_def]
      unfold phaseCharFn
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      change ((ν.prob a : ℂ) * z a * ((ν.prob b : ℂ) * star (z b))).re = _
      have hcomm : (ν.prob a : ℂ) * z a * ((ν.prob b : ℂ) * star (z b)) =
          ((ν.prob a * ν.prob b : ℝ) : ℂ) * (z a * star (z b)) := by push_cast; ring
      rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hprob_sum : ∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b = 1 := by
      simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one]
      exact ν.sum_eq_one
    simp_rw [hnorm_sub, mul_sub, Finset.sum_sub_distrib]
    have h2sum : ∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b * 2 = 2 := by
      have : ∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b * 2 =
          (∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b) * 2 := by
        simp_rw [← Finset.sum_mul]
      rw [this, hprob_sum, one_mul]
    have h2re : ∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b * (2 * (z a * star (z b)).re) =
        2 * ‖phaseCharFn ν δ‖ ^ 2 := by
      rw [hsum_re, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [h2sum, h2re]
    ring
  have hterm_pos : 0 < ν.prob ω₁ * ν.prob ω₂ * ‖z ω₁ - z ω₂‖ ^ 2 := by
    have hd : 0 < ‖z ω₁ - z ω₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hsum_ge : ν.prob ω₁ * ν.prob ω₂ * ‖z ω₁ - z ω₂‖ ^ 2 ≤
      ∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b * ‖z a - z b‖ ^ 2 := by
    have hinner : ν.prob ω₁ * ν.prob ω₂ * ‖z ω₁ - z ω₂‖ ^ 2 ≤
        ∑ b : Ω, ν.prob ω₁ * ν.prob b * ‖z ω₁ - z b‖ ^ 2 :=
      Finset.single_le_sum (f := fun b : Ω => ν.prob ω₁ * ν.prob b * ‖z ω₁ - z b‖ ^ 2)
        (fun b _ => by have := ν.nonneg ω₁; have := ν.nonneg b; positivity)
        (Finset.mem_univ ω₂)
    have houter : (∑ b : Ω, ν.prob ω₁ * ν.prob b * ‖z ω₁ - z b‖ ^ 2) ≤
        ∑ a : Ω, ∑ b : Ω, ν.prob a * ν.prob b * ‖z a - z b‖ ^ 2 :=
      Finset.single_le_sum (f := fun a : Ω => ∑ b : Ω, ν.prob a * ν.prob b * ‖z a - z b‖ ^ 2)
        (fun a _ => Finset.sum_nonneg fun b _ => by
          have := ν.nonneg a; have := ν.nonneg b; positivity) (Finset.mem_univ ω₁)
    exact hinner.trans houter
  linarith

/-! ### Part 2B: Quantum Environment-Coupled `T₂` Dephasing Channel & Universal Refocusing Ceiling -/

/-- Single-qubit `T₂` transverse dephasing channel with coherence survival factor `γ ∈ [-1, 1]`:
leaves diagonal populations unchanged and multiplies off-diagonal coherences by `γ`. -/
def dephaseMat (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then ρ i j else (γ : ℂ) * ρ i j

/-- Kraus / Pauli-`Z` mixture decomposition of `dephaseMat γ ρ`:
`dephaseMat γ ρ = ((1 + γ)/2) ρ + ((1 - γ)/2) (σ_z ρ σ_z)`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (1 : ℂ) else (-1 : ℂ)

theorem sigmaZ_conjTranspose : sigmaZᴴ = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ, Matrix.conjTranspose_apply]

theorem dephaseMat_eq_pauliZ_mixture (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephaseMat γ ρ =
      (((1 + γ) / 2 : ℝ) : ℂ) • ρ + (((1 - γ) / 2 : ℝ) : ℂ) • (sigmaZ * ρ * sigmaZᴴ) := by
  ext i j
  rw [sigmaZ_conjTranspose]
  fin_cases i <;> fin_cases j <;>
    simp only [dephaseMat, sigmaZ, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
      smul_eq_mul] <;>
    push_cast <;> ring

theorem dephaseMat_posSemidef {γ : ℝ} (hγ : -1 ≤ γ ∧ γ ≤ 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (dephaseMat γ ρ).PosSemidef := by
  rw [dephaseMat_eq_pauliZ_mixture]
  have h1 : 0 ≤ (1 + γ) / 2 := by linarith
  have h2 : 0 ≤ (1 - γ) / 2 := by linarith
  have hconj : (sigmaZ * ρ * sigmaZᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same sigmaZ
  have hs1 : ((((1 + γ) / 2 : ℝ) : ℂ) • ρ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hρ.isHermitian.eq]
    · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 x
      rw [Complex.nonneg_iff] at hx ⊢
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      exact ⟨mul_nonneg h1 hx.1, by rw [← hx.2, mul_zero]⟩
  have hs2 : ((((1 - γ) / 2 : ℝ) : ℂ) • (sigmaZ * ρ * sigmaZᴴ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hconj.isHermitian.eq]
    · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hconj).2 x
      rw [Complex.nonneg_iff] at hx ⊢
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      exact ⟨mul_nonneg h2 hx.1, by rw [← hx.2, mul_zero]⟩
  exact hs1.add hs2

theorem dephaseMat_trace (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (dephaseMat γ ρ).trace = ρ.trace := by
  simp [dephaseMat, Matrix.trace, Matrix.diag]

/-- Single-qubit `T₂` dephasing channel returning a valid `DensityMatrix (Fin 2)`. -/
def dephaseDensity (γ : ℝ) (hγ : -1 ≤ γ ∧ γ ≤ 1)
    (ρ : MeasurementAsErasure.DensityMatrix (Fin 2)) :
    MeasurementAsErasure.DensityMatrix (Fin 2) where
  mat := dephaseMat γ ρ.mat
  posSemidef := dephaseMat_posSemidef hγ ρ.posSemidef
  trace_eq_one := by rw [dephaseMat_trace, ρ.trace_eq_one]

/-- **Exact bridge to `Unification.EchoRecord`:**
dephasing `|+⟩⟨+|` by `γ = cos(2θ)` reproduces `EchoRecord.partialRecordEcho θ` identically. -/
theorem dephaseDensity_plusState_eq_partialRecordEcho (θ : ℝ) :
    dephaseDensity (Real.cos (2 * θ)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      EchoRecord.plusState = EchoRecord.partialRecordEcho θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dephaseDensity, dephaseMat, EchoRecord.plusState, EchoRecord.plusMat,
      EchoRecord.partialRecordEcho, EchoRecord.partialRecordEchoMat, div_eq_mul_inv]

/-- Exact purity of the `T₂`-dephased coherent state `|+⟩⟨+|`:
`purity (dephaseDensity γ hγ plusState) = (1 + γ²) / 2`. -/
theorem purity_dephase_plusState {γ : ℝ} (hγ : -1 ≤ γ ∧ γ ≤ 1) :
    MeasurementAsErasure.purity (dephaseDensity γ hγ EchoRecord.plusState).mat =
      (1 + γ ^ 2) / 2 := by
  unfold MeasurementAsErasure.purity dephaseDensity dephaseMat EchoRecord.plusState
    EchoRecord.plusMat
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
    ↓reduceIte, Fin.reduceEq]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  ring

/-- **Universal Refocusing Impossibility Theorem (Irreversible `T₂` Record):**
Once environment-coupled `T₂` dephasing reduces transverse coherence strictly (`|γ| < 1`),
**no single-spin unitary refocusing pulse `V ∈ U(2)` whatsoever** (neither Hahn, nor CPMG, nor any
composite pulse sequence) can restore `|+⟩⟨+|`. -/
theorem no_unitary_refocusing_restores_t2_dephased {γ : ℝ} (hγ : -1 < γ ∧ γ < 1)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (_hV₁ : V * Vᴴ = 1) (hV₂ : Vᴴ * V = 1) :
    MeasurementAsErasure.unitaryConjDensity hV₂
      (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState) ≠ EchoRecord.plusState := by
  intro heq
  have hp := congrArg (fun ρ : MeasurementAsErasure.DensityMatrix (Fin 2) =>
    MeasurementAsErasure.purity ρ.mat) heq
  have hinv : MeasurementAsErasure.purity
      (MeasurementAsErasure.unitaryConjDensity hV₂
        (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState)).mat =
      MeasurementAsErasure.purity (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat := by
    unfold MeasurementAsErasure.purity MeasurementAsErasure.unitaryConjDensity
      MeasurementAsErasure.unitaryConj
    have hsq : V * (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat * Vᴴ *
        (V * (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat * Vᴴ) =
        V * ((dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat *
          (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat) * Vᴴ := by
      calc
        V * (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat * Vᴴ *
            (V * (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat * Vᴴ)
            = V * (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat *
              (Vᴴ * V) * (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat * Vᴴ := by
              simp only [Matrix.mul_assoc]
        _ = V * ((dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat *
              (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState).mat) * Vᴴ := by
              rw [hV₂, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hsq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hV₂, Matrix.one_mul]
  rw [hinv, purity_dephase_plusState, EchoRecord.plusState_pure] at hp
  have hsq_lt : γ ^ 2 < 1 := by nlinarith
  linarith

/-- Decomposition of `dephaseMat γ plusMat` into the maximally mixed identity and `plusMat`:
`dephaseMat γ plusMat = ((1 - γ)/2) I + γ plusMat`. -/
theorem dephaseMat_plusMat_decomp (γ : ℝ) :
    dephaseMat γ EchoRecord.plusMat =
      (((1 - γ) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (γ : ℂ) • EchoRecord.plusMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dephaseMat, EchoRecord.plusMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] <;>
    push_cast <;> ring

/-- **Universal Unitary Refocusing Fidelity Ceiling:**
For any `T₂` coherence survival factor `γ ∈ [0, 1]` and **every** single-spin unitary refocusing
pulse `V ∈ U(2)`, the recovered echo overlap with `|+⟩⟨+|` is bounded above by `(1 + γ) / 2`.
In particular, no unitary pulse sequence can beat `(1 + γ) / 2 < 1` once `γ < 1`. -/
theorem universal_refocusing_fidelity_ceiling {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV₁ : V * Vᴴ = 1) (hV₂ : Vᴴ * V = 1) :
    EchoRecord.echoOverlap EchoRecord.plusState
      (MeasurementAsErasure.unitaryConjDensity hV₂
        (dephaseDensity γ ⟨by linarith, hγ1⟩ EchoRecord.plusState)) ≤ (1 + γ) / 2 := by
  -- Step 1: Decompose `V · dephase(γ, |+⟩⟨+|) · Vᴴ = ((1 - γ)/2) I + γ (V |+⟩⟨+| Vᴴ)`.
  have hVdecomp :
      (MeasurementAsErasure.unitaryConjDensity hV₂
        (dephaseDensity γ ⟨by linarith, hγ1⟩ EchoRecord.plusState)).mat =
      (((1 - γ) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (γ : ℂ) • MeasurementAsErasure.unitaryConj V EchoRecord.plusMat := by
    change V * dephaseMat γ EchoRecord.plusMat * Vᴴ = _
    rw [dephaseMat_plusMat_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV₁]
    rfl
  -- Step 2: `Tr(|+⟩⟨+| · (V |+⟩⟨+| Vᴴ)) ≤ 1` (since `|+⟩⟨+|` and `V |+⟩⟨+| Vᴴ` are rank-1 PSD
  -- with trace 1, or directly from `Tr((A - B)ᴴ (A - B)) ≥ 0` ⇒ `Re Tr(A B) ≤ (Tr A² + Tr B²)/2`).
  set A : Matrix (Fin 2) (Fin 2) ℂ := EchoRecord.plusMat
  set B : Matrix (Fin 2) (Fin 2) ℂ := MeasurementAsErasure.unitaryConj V EchoRecord.plusMat
  have hAB_le_one : (A * B).trace.re ≤ 1 := by
    have hA_H : A.IsHermitian := EchoRecord.plusState.posSemidef.isHermitian
    have hB_H : B.IsHermitian :=
      (MeasurementAsErasure.unitaryConjDensity hV₂ EchoRecord.plusState).posSemidef.isHermitian
    have hdiff_nn : 0 ≤ ((A - B)ᴴ * (A - B)).trace.re := by
      have hpsd : ((A - B)ᴴ * (A - B)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (A - B)
      have hre : 0 ≤ ((A - B)ᴴ * (A - B)).trace := hpsd.trace_nonneg
      exact (Complex.nonneg_iff.mp hre).1
    have htrA : (A * A).trace.re = 1 := EchoRecord.plusState_pure
    have htrB : (B * B).trace.re = 1 := by
      have hsq : B * B = V * (A * A) * Vᴴ := by
        unfold B MeasurementAsErasure.unitaryConj
        calc
          V * A * Vᴴ * (V * A * Vᴴ) = V * A * (Vᴴ * V) * A * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (A * A) * Vᴴ := by rw [hV₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      change (B * B).trace.re = 1
      rw [hsq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hV₂, Matrix.one_mul]
      exact htrA
    have hexpand : (A - B)ᴴ * (A - B) = A * A + B * B - A * B - B * A := by
      rw [Matrix.conjTranspose_sub, hA_H.eq, hB_H.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub]
      abel
    rw [hexpand, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm B A,
      Complex.sub_re, Complex.sub_re, Complex.add_re, htrA, htrB] at hdiff_nn
    linarith
  -- Step 3: Evaluate `echoOverlap` using the decomposition.
  unfold EchoRecord.echoOverlap
  rw [hVdecomp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  change ((((1 - γ) / 2 : ℝ) : ℂ) * A.trace + (γ : ℂ) * (A * B).trace).re ≤ (1 + γ) / 2
  rw [show A.trace = 1 from EchoRecord.plusMat_trace, mul_one, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith

/-! ### Part 2C: Carr–Purcell–Meiboom–Gill (CPMG) Echo-Spacing Recoverability Curve -/

/-- Carr–Purcell diffusive attenuation in a CPMG train at fixed total echo time `T = 2 n τ`
as a function of half-echo spacing `τ`:
`E(T; τ) = exp (-T / T₂ - (1 / 12) D γ_g² G² T τ²)`.
Shortening `τ` recovers reversible spatial-gradient/diffusive dephasing, but can never beat the
irreversible `T₂` record ceiling `exp (-T / T₂)`. -/
def cpmgSignal (T T₂ D γ_g G τ : ℝ) : ℝ :=
  Real.exp (-T / T₂ - (1 / 12 : ℝ) * D * γ_g ^ 2 * G ^ 2 * T * τ ^ 2)

/-- At fixed total time `T > 0` with `D, γ_g, G > 0`, the CPMG echo amplitude is **strictly
decreasing** in echo spacing `τ ≥ 0` (shorter spacing recovers more coherence). -/
theorem cpmgSignal_strictAnti_in_spacing {T T₂ D γ_g G : ℝ}
    (hT : 0 < T) (hD : 0 < D) (hγ : 0 < γ_g) (hG : 0 < G) :
    StrictAntiOn (cpmgSignal T T₂ D γ_g G) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  unfold cpmgSignal
  apply Real.exp_lt_exp.mpr
  have hc : 0 < (1 / 12 : ℝ) * D * γ_g ^ 2 * G ^ 2 * T := by positivity
  have hsq : τ₁ ^ 2 < τ₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hτ₁, Set.mem_Ici.mp hτ₂]
  nlinarith

/-- **Irreversible `T₂` Ceiling for CPMG:** for all nonnegative `T, D` and any spacing `τ`,
`cpmgSignal T T₂ D γ_g G τ ≤ exp (-T / T₂)`. -/
theorem cpmgSignal_le_t2_ceiling {T T₂ D γ_g G τ : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D) :
    cpmgSignal T T₂ D γ_g G τ ≤ Real.exp (-T / T₂) := by
  unfold cpmgSignal
  apply Real.exp_le_exp.mpr
  have hnn : 0 ≤ (1 / 12 : ℝ) * D * γ_g ^ 2 * G ^ 2 * T * τ ^ 2 := by positivity
  linarith

/-- As echo spacing `τ → 0`, the CPMG amplitude converges to the intrinsic irreversible `T₂`
ceiling `exp (-T / T₂)`. -/
theorem cpmgSignal_tendsto_t2_ceiling (T T₂ D γ_g G : ℝ) :
    Tendsto (cpmgSignal T T₂ D γ_g G) (𝓝 0) (𝓝 (Real.exp (-T / T₂))) := by
  have hcont : Continuous (cpmgSignal T T₂ D γ_g G) := by
    unfold cpmgSignal
    fun_prop
  have h0 : cpmgSignal T T₂ D γ_g G 0 = Real.exp (-T / T₂) := by
    unfold cpmgSignal
    simp
  rw [← h0]
  exact hcont.continuousAt.tendsto

end IrreversibleT2Record

/-! ## Section 3: Multiple-Quantum Coherence (MQC) Order as Tensor Order of the Density Operator -/

section MultipleQuantumCoherence

/-- Computational `z`-basis state of an `N`-spin-1/2 ensemble: `true` = spin up (`+1/2`),
`false` = spin down (`-1/2`). -/
abbrev SpinConfig (N : ℕ) := Fin N → Bool

/-- Number of spin-up (`+1/2`) spins in configuration `s`. -/
def spinUpCount {N : ℕ} (s : SpinConfig N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => s i = true).card

/-- **Multiple-Quantum Coherence (MQC) order** `p = M_z(r) - M_z(c)` of density-matrix entry
`|r⟩⟨c|`. Since `M_z(s) = spinUpCount s - N / 2`, the `N / 2` offset cancels identically. -/
def coherenceOrder {N : ℕ} (r c : SpinConfig N) : ℤ :=
  (spinUpCount r : ℤ) - (spinUpCount c : ℤ)

/-- **Tensor correlation order** (number of active spin-flip operators `I_±` required to connect
bra `c` and ket `r`): the Hamming weight `#{i : Fin N | r i ≠ c i}`. -/
def flippedSpinCount {N : ℕ} (r c : SpinConfig N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => r i ≠ c i).card

/-- Collective `z`-rotation phase-encoding unitary `U_z(φ) = exp(-i φ ∑_k I_{z,k})`
(up to the global phase `exp(i φ N / 2)` which cancels identically in `U ρ Uᴴ`). -/
def collectiveRz (N : ℕ) (φ : ℝ) : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  Matrix.diagonal fun s => Complex.exp (-Complex.I * (φ : ℂ) * (spinUpCount s : ℂ))

/-- `collectiveRz N φ` is unitary on the `2^N`-dimensional `N`-spin Hilbert space. -/
theorem collectiveRz_isUnitary (N : ℕ) (φ : ℝ) :
    collectiveRz N φ * (collectiveRz N φ)ᴴ = 1 ∧
    (collectiveRz N φ)ᴴ * collectiveRz N φ = 1 := by
  have hconj : (collectiveRz N φ)ᴴ = collectiveRz N (-φ) := by
    ext r c
    simp only [Matrix.conjTranspose_apply, collectiveRz, Matrix.diagonal_apply]
    by_cases h : r = c
    · subst h
      simp only [↓reduceIte]
      have harg : -Complex.I * (φ : ℂ) * (spinUpCount r : ℂ) =
          -Complex.I * ((φ * (spinUpCount r : ℝ) : ℝ) : ℂ) := by push_cast; ring
      have harg' : -Complex.I * ((-φ : ℝ) : ℂ) * (spinUpCount r : ℂ) =
          Complex.I * ((φ * (spinUpCount r : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, harg', exp_neg_I_mul_conj]
    · have h' : c ≠ r := Ne.symm h
      simp [h, h']
  rw [hconj]
  constructor
  · ext r c
    simp only [collectiveRz, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : r = c
    · subst h
      simp only [↓reduceIte, ← Complex.exp_add]
      have hz : -Complex.I * (φ : ℂ) * (spinUpCount r : ℂ) +
          -Complex.I * ((-φ : ℝ) : ℂ) * (spinUpCount r : ℂ) = 0 := by push_cast; ring
      rw [hz, Complex.exp_zero]
    · simp [h]
  · ext r c
    simp only [collectiveRz, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : r = c
    · subst h
      simp only [↓reduceIte, ← Complex.exp_add]
      have hz : -Complex.I * ((-φ : ℝ) : ℂ) * (spinUpCount r : ℂ) +
          -Complex.I * (φ : ℂ) * (spinUpCount r : ℂ) = 0 := by push_cast; ring
      rw [hz, Complex.exp_zero]
    · simp [h]

/-- **Fundamental MQC Phase-Encoding Theorem:**
under collective phase rotation `collectiveRz N φ`, density-matrix entry `(r, c)` acquires phase
`exp (-i φ · coherenceOrder r c)`, directly reading out MQC order `p = coherenceOrder r c`. -/
theorem collectiveRz_conj_entry {N : ℕ} (φ : ℝ)
    (ρ : Matrix (SpinConfig N) (SpinConfig N) ℂ) (r c : SpinConfig N) :
    (MeasurementAsErasure.unitaryConj (collectiveRz N φ) ρ) r c =
      Complex.exp (-Complex.I * (φ : ℂ) * (coherenceOrder r c : ℂ)) * ρ r c := by
  unfold MeasurementAsErasure.unitaryConj
  have hconj : (collectiveRz N φ)ᴴ = collectiveRz N (-φ) := by
    ext x y
    simp only [Matrix.conjTranspose_apply, collectiveRz, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h
      simp only [↓reduceIte]
      have harg : -Complex.I * (φ : ℂ) * (spinUpCount x : ℂ) =
          -Complex.I * ((φ * (spinUpCount x : ℝ) : ℝ) : ℂ) := by push_cast; ring
      have harg' : -Complex.I * ((-φ : ℝ) : ℂ) * (spinUpCount x : ℂ) =
          Complex.I * ((φ * (spinUpCount x : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, harg', exp_neg_I_mul_conj]
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']
  rw [hconj]
  simp only [collectiveRz, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm (Complex.exp _ * ρ r c), ← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold coherenceOrder
  push_cast
  ring

/-- **Tensor-Order Lower Bound on MQC Coherence Order:**
for any two `N`-spin basis configurations `r, c`, the absolute coherence order `|p|` cannot exceed
the number of active flipped spins (`flippedSpinCount r c`), which in turn is at most `N`:
`|coherenceOrder r c| ≤ flippedSpinCount r c ≤ N`. -/
theorem natAbs_coherenceOrder_le_flippedSpinCount {N : ℕ} (r c : SpinConfig N) :
    (coherenceOrder r c).natAbs ≤ flippedSpinCount r c ∧ flippedSpinCount r c ≤ N := by
  -- Express `coherenceOrder r c` as a sum over `i : Fin N` of `d(i) ∈ {-1, 0, +1}`, where
  -- `d(i) = 0` whenever `r i = c i`.
  set A : Finset (Fin N) := Finset.univ.filter fun i => r i = true ∧ c i = false
  set B : Finset (Fin N) := Finset.univ.filter fun i => r i = false ∧ c i = true
  set C : Finset (Fin N) := Finset.univ.filter fun i => r i = true ∧ c i = true
  have hdisjAC : Disjoint A C := by
    rw [Finset.disjoint_filter]
    intro i _ hA hC
    rw [hA.2] at hC
    exact Bool.false_ne_true hC.2
  have hdisjBC : Disjoint B C := by
    rw [Finset.disjoint_filter]
    intro i _ hB hC
    rw [hB.1] at hC
    exact Bool.false_ne_true hC.1
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro i _ hA hB
    rw [hA.1] at hB
    exact Bool.false_ne_true hB.1.symm
  have hr_eq : (Finset.univ.filter fun i : Fin N => r i = true) = A ∪ C := by
    ext i
    simp only [A, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hc : c i <;> simp
  have hc_eq : (Finset.univ.filter fun i : Fin N => c i = true) = B ∪ C := by
    ext i
    simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hr : r i <;> simp
  have hflip_eq : (Finset.univ.filter fun i : Fin N => r i ≠ c i) = A ∪ B := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hr : r i <;> cases hc : c i <;> simp
  have hcoh : coherenceOrder r c = (A.card : ℤ) - (B.card : ℤ) := by
    unfold coherenceOrder spinUpCount
    rw [hr_eq, hc_eq, Finset.card_union_of_disjoint hdisjAC, Finset.card_union_of_disjoint hdisjBC]
    push_cast
    ring
  have hflip : flippedSpinCount r c = A.card + B.card := by
    unfold flippedSpinCount
    rw [hflip_eq, Finset.card_union_of_disjoint hdisjAB]
  constructor
  · rw [hcoh, hflip]
    omega
  · unfold flippedSpinCount
    calc
      (Finset.univ.filter fun i : Fin N => r i ≠ c i).card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_filter_le _ _
      _ = N := by simp

/-- **MQC Order Requires Tensor Correlation Order:**
any nonzero density-matrix element of MQC order `|p| = k` requires at least `k` correlated spins
(`k ≤ flippedSpinCount r c ≤ N`). -/
theorem mqc_order_requires_tensor_order {N k : ℕ}
    (ρ : Matrix (SpinConfig N) (SpinConfig N) ℂ) (r c : SpinConfig N)
    (_hnonzero : ρ r c ≠ 0) (hord : (coherenceOrder r c).natAbs = k) :
    k ≤ flippedSpinCount r c ∧ flippedSpinCount r c ≤ N := by
  have h := natAbs_coherenceOrder_le_flippedSpinCount r c
  rw [hord] at h
  exact h

/-- **Triple-Quantum Coherence (`|p| = 3`) Requires At Least 3 Correlated Spins:**
in an ensemble of spin-1/2 nuclei, observing a nonzero `|p| = 3` coherence directly certifies
tensor correlation order `≥ 3` (`3 ≤ flippedSpinCount r c ≤ N`). -/
theorem tqc_requires_three_correlated_spins {N : ℕ}
    (ρ : Matrix (SpinConfig N) (SpinConfig N) ℂ) (r c : SpinConfig N)
    (hnonzero : ρ r c ≠ 0) (htqc : (coherenceOrder r c).natAbs = 3) :
    3 ≤ flippedSpinCount r c ∧ 3 ≤ N := by
  have h := mqc_order_requires_tensor_order ρ r c hnonzero htqc
  exact ⟨h.1, h.1.trans h.2⟩

/-- **Independent-Bath MQC Dephasing Bound:**
under independent single-spin phase recording with per-spin survival factor `γ ∈ [0, 1]`,
entry `(r, c)` decays by `γ ^ (flippedSpinCount r c) ≤ γ ^ |coherenceOrder r c|`. -/
theorem mqc_independent_dephasing_le_order_pow {N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r c : SpinConfig N) :
    γ ^ (flippedSpinCount r c) ≤ γ ^ (coherenceOrder r c).natAbs :=
  pow_le_pow_of_le_one hγ0 hγ1 (natAbs_coherenceOrder_le_flippedSpinCount r c).1

/-- **Collective vs. Independent Bath Discriminant Across MQC Orders:**
under a collective (globally correlated) Gaussian phase bath of variance `σ² > 0`, MQC order `p`
decays as `exp (-p² σ² / 2)`, whereas independent single-spin baths at matched single-spin rate
decay as `exp (-|p| σ² / 2)`. For every `|p| ≥ 2`, collective dephasing decays **strictly faster**
than independent dephasing, separating correlated-whole fluctuations from local spin baths. -/
theorem mqc_collective_faster_than_independent_of_ge_two {p : ℕ} (hp : 2 ≤ p)
    {σsq : ℝ} (hσ : 0 < σsq) :
    Real.exp (-((p : ℝ) ^ 2) * σsq / 2) < Real.exp (-(p : ℝ) * σsq / 2) := by
  apply Real.exp_lt_exp.mpr
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_sq : (p : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- **Full Spin-Basis Registration Annihilates All Nonzero MQC Orders:**
pinching the `N`-spin density operator onto the computational spin basis (`pinch id`) sets every
entry with `coherenceOrder r c ≠ 0` to `0`. -/
theorem pinch_annihilates_nonzero_mqc {N : ℕ}
    (ρ : Matrix (SpinConfig N) (SpinConfig N) ℂ) (r c : SpinConfig N)
    (hord : coherenceOrder r c ≠ 0) :
    MeasurementAsErasure.pinch id ρ r c = 0 := by
  have hne : r ≠ c := by
    intro h
    subst h
    apply hord
    simp [coherenceOrder]
  exact MeasurementAsErasure.pinch_kills_offBlock id ρ hne

end MultipleQuantumCoherence

/-! ## Section 4: Spine Integration (`EchoRecord` + `TripodRecord`) & Epistemic Boundary -/

section SpineBridge

/-- **MRI `T₂` Echo–Record–Heat Interlock (Uniting `MRIEcho` with `EchoRecord`):**
For any recording coupling `θ ∈ [0, π / 4]` of a spin coherence `|+⟩⟨+|` to an environment/pointer
bath (`γ = cos(2θ)`), simultaneously:
1. **No single-spin unitary refocusing pulse `V ∈ U(2)`** can lift the echo fidelity above
   `cos²(θ) = (1 + cos(2θ)) / 2`, which drops strictly from `1` (`θ = 0`) to `1 / 2` (`θ = π / 4`);
2. Any Landauer reset of the environment pointer dissipates at least
   `k_B T ln 2 · h₂(sin² θ)` of heat, strictly rising from `0` to `k_B T ln 2`.
By contrast, static `T₂*` dephasing (`cpmg_restores_every_spin_density`) has zero entropy increase
and recovers fidelity `1` identically. -/
theorem mri_t2_record_universal_tradeoff (bath : Landauer.ThermalBath)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 4) :
    (∀ (V : Matrix (Fin 2) (Fin 2) ℂ) (_hV₁ : V * Vᴴ = 1) (hV₂ : Vᴴ * V = 1),
      EchoRecord.echoOverlap EchoRecord.plusState
        (MeasurementAsErasure.unitaryConjDensity hV₂
          (dephaseDensity (Real.cos (2 * θ)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
            EchoRecord.plusState)) ≤ (Real.cos θ) ^ 2) ∧
    (∀ (blank : Bool) (reset : Landauer.ThermodynamicProcess (Ω := Bool) bath),
      reset.initial = EchoRecord.partialRecordDist θ →
      reset.final = Landauer.ProbDist.pointMass blank →
      bath.kT * Real.log 2 *
        MeasurementAsErasure.shannonEntropyBits (EchoRecord.partialRecordDist θ) ≤ reset.heat) := by
  have hcos_nn : 0 ≤ Real.cos (2 * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_id : (1 + Real.cos (2 * θ)) / 2 = (Real.cos θ) ^ 2 := by
    have h := Real.cos_two_mul θ
    linarith
  refine ⟨fun V hV₁ hV₂ => ?_, (EchoRecord.partialRecord_echo_and_heat_monotone_tradeoff bath).2.2 θ⟩
  have hceil := universal_refocusing_fidelity_ceiling hcos_nn (Real.cos_le_one _) hV₁ hV₂
  rwa [hcos_id] at hceil

/-- **Tensor Order `3` Bridge (`MRIEcho` ↔ `TripodRecord`) — Algebraic Match Only (`CONJECTURE`):**
Pairs the proved spin-operator lower bound (`|p| = 3` MQC certifies `3 ≤ flippedSpinCount r c ≤ N`)
with the proved uniqueness of `k = 3` in `TripodRecord.computation_singles_out_three`
(`2 k² / (k² - 1) = 9/4 ↔ k = 3`). Identifying 3-spin MQC tensor order physically with the trilinear
matrix-multiplication tripod is a **CONJECTURE**, not a theorem. -/
theorem tqc_tensor_order_and_tripod_three {N : ℕ}
    (ρ : Matrix (SpinConfig N) (SpinConfig N) ℂ) (r c : SpinConfig N)
    (hnonzero : ρ r c ≠ 0) (htqc : (coherenceOrder r c).natAbs = 3) :
    3 ≤ flippedSpinCount r c ∧ 3 ≤ N ∧
    (∀ k : ℕ, 2 ≤ k → (2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) = 9 / 4 ↔ k = 3)) := by
  refine ⟨(tqc_requires_three_correlated_spins ρ r c hnonzero htqc).1,
    (tqc_requires_three_correlated_spins ρ r c hnonzero htqc).2, fun k hk => ?_⟩
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk2 : (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hratio : OmegaBridge.kCycleRatio (k : ℝ) = 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
    unfold OmegaBridge.kCycleRatio OmegaBridge.kStarDStar
    field_simp [hk0, hk2]
  rw [← hratio]
  exact (TripodRecord.computation_singles_out_three hk).1

end SpineBridge

end

end Unification.MRIEcho
