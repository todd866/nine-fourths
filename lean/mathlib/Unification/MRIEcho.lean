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
# Static-offset spin echoes, single-qubit dephasing, and multiple-quantum coherence order

This module studies ideal static-offset refocusing, finite random phases, a qubit dephasing
channel, and coherence order in a spin basis.

## Main results

* **Static offsets.** For every offset and spacing, a single echo block equals `piPulse`
  (`hahnEchoUnitary_eq_piPulse`). Every train of `n` two-echo cycles equals the identity
  (`cpmgTrainUnitary_eq_one`). Each spin returns to its initial density matrix and entropy,
  and the ensemble recovers its initial transverse signal (`cpmg_restores_every_spin_density`).
  For two plus states with opposite nonzero offsets, the free signal is zero at
  `τ = π/(2ω₀)` and the signal after any number of cycles is `1/2`.
* **Finite random phases.** For independent draws from the same finite phase distribution,
  `stochasticEchoFactor_eq_normSq_charFn` identifies the echo factor with the squared norm
  of the characteristic function. Its norm is at most one and is strictly below one if two
  positive-probability outcomes have distinct phase factors.
* **Single-qubit dephasing.** At `γ = cos(2θ)`, dephasing the plus state gives
  `EchoRecord.partialRecordEcho θ`. For `-1 < γ < 1`, its purity is `(1 + γ²)/2 < 1`.
  No subsequent single-spin unitary can restore the initial plus state. For `0 ≤ γ ≤ 1`,
  the plus-state overlap after any such unitary is at most `(1 + γ)/2`.
  At `0 ≤ θ ≤ π/4` this bound equals `cos² θ`. Any modeled reset from
  `partialRecordDist θ` to a point mass has heat at least `bath.kT * log 2` times
  the initial Shannon entropy in bits (`mri_t2_record_universal_tradeoff`).
* **Echo spacing.** For `T,D,γ_g,G > 0`, the defined signal `cpmgSignal` strictly decreases
  with `τ ≥ 0`. For `T,D ≥ 0`, it is bounded above by `exp(-T/T₂)`. Its limit as `τ → 0`
  equals that value.
* **Multiple-quantum coherence.** Under collective rotation, entry `(r,c)` acquires the
  factor `exp(-i φ · coherenceOrder r c)`. The absolute order is at most the number of
  differing sites, which is at most the spin count. For `0 ≤ γ ≤ 1`, this bounds
  `γ ^ flippedSpinCount r c` from above by `γ ^ (coherenceOrder r c).natAbs`.
  For natural order magnitude `p ≥ 2` and `s > 0`, `exp(-p²s/2) < exp(-ps/2)`.
  The right-hand side is the independent factor for entries with exactly `p` differing sites.
  For `d` differing sites the comparison with `exp(-ds/2)` holds exactly when `d < p²`
  (`exp_neg_order_sq_lt_exp_neg_sites_iff`). Pinching in the spin basis sends every entry of
  nonzero order to zero.
-/

namespace Unification.MRIEcho

open Matrix Finset Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section

/-! ## Static offsets and exact refocusing -/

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

/-- `piPulse` is Hermitian. -/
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

/-- Conjugation by the refocusing pulse reverses the precession angle. -/
theorem piPulse_mul_rz_mul_piPulse (φ : ℝ) :
    piPulse * rzUnitary φ * piPulse = rzUnitary (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piPulse, rzUnitary, Matrix.mul_apply, Fin.sum_univ_two, neg_div, mul_neg]

/-- A single echo block consists of a refocusing pulse between two equal precession intervals. -/
def hahnEchoUnitary (ω τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rzUnitary (ω * τ) * piPulse * rzUnitary (ω * τ)

/-- For every static offset and interval length, the echo block equals the refocusing pulse. -/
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

/-- For every static offset and spacing, a train of `n` two-echo cycles equals the identity. -/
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

/-- After any number of two-echo cycles, each spin returns to its initial density matrix
and entropy, and the ensemble recovers its initial transverse signal. -/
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

/-- For two plus states with opposite nonzero offsets, the free signal is zero at
`τ = π/(2ω₀)`. Any number of two-echo cycles restores the plus states and their signal `1/2`. -/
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

/-! ## Random phases and qubit dephasing -/

section IrreversibleT2Record

/-! ### Independent draws from a finite phase distribution -/

/-- Characteristic function `E[e^{i δ}] = ∑_ω p(ω) e^{i δ(ω)}` of a finite phase distribution. -/
def phaseCharFn {Ω : Type*} [Fintype Ω] (ν : Landauer.ProbDist Ω) (δ : Ω → ℝ) : ℂ :=
  ∑ ω : Ω, (ν.prob ω : ℂ) * Complex.exp (Complex.I * (δ ω : ℂ))

/-- Expected phase factor for the difference of two independent draws with the same law
`ν` and phase map `δ`. -/
def stochasticEchoFactor {Ω : Type*} [Fintype Ω] (ν : Landauer.ProbDist Ω) (δ : Ω → ℝ) : ℂ :=
  ∑ ω₁ : Ω, ∑ ω₂ : Ω,
    ((ν.prob ω₁ * ν.prob ω₂ : ℝ) : ℂ) * Complex.exp (Complex.I * ((δ ω₂ - δ ω₁ : ℝ) : ℂ))

/-- The finite phase difference gives an echo factor equal to `‖E[e^{i δ}]‖²` (real nonnegative). -/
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

/-- The echo factor has norm at most one for every finite phase distribution. -/
theorem norm_stochasticEchoFactor_le_one {Ω : Type*} [Fintype Ω]
    (ν : Landauer.ProbDist Ω) (δ : Ω → ℝ) : ‖stochasticEchoFactor ν δ‖ ≤ 1 := by
  have hchar : ‖phaseCharFn ν δ‖ ≤ 1 := calc
    ‖phaseCharFn ν δ‖ ≤ ∑ ω : Ω, ‖(ν.prob ω : ℂ) * Complex.exp (Complex.I * (δ ω : ℂ))‖ :=
      norm_sum_le _ _
    _ = ∑ ω : Ω, ν.prob ω := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (ν.nonneg ω)]
    _ = 1 := ν.sum_eq_one
  rw [stochasticEchoFactor_eq_normSq_charFn, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  simpa using pow_le_pow_left₀ (norm_nonneg _) hchar 2

/-- The echo factor has norm strictly below one if two positive-probability outcomes
have distinct phase factors. -/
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

/-! ### Qubit dephasing and subsequent unitary conjugation -/

/-- Single-qubit `T₂` transverse dephasing channel with coherence survival factor `γ ∈ [-1, 1]`:
leaves diagonal populations unchanged and multiplies off-diagonal coherences by `γ`. -/
def dephaseMat (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then ρ i j else (γ : ℂ) * ρ i j

/-- The diagonal matrix `diag(1,-1)`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (1 : ℂ) else (-1 : ℂ)

theorem sigmaZ_conjTranspose : sigmaZᴴ = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ, Matrix.conjTranspose_apply]

/-- For `-1 ≤ γ ≤ 1`, the dephasing map is a mixture of the identity and conjugation by
`sigmaZ`, with weights `(1 + γ)/2` and `(1 - γ)/2`. The matrix identity holds for every `γ`. -/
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

/-- For `-1 < γ < 1`, applying any single-spin unitary after `dephaseDensity γ` cannot
restore the initial plus state. -/
theorem unitary_after_dephase_plusState_ne_plusState {γ : ℝ} (hγ : -1 < γ ∧ γ < 1)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV₂ : Vᴴ * V = 1) :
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

private theorem dephase_plusState_ne_legacy {γ : ℝ} (hγ : -1 < γ ∧ γ < 1)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (_hV₁ : V * Vᴴ = 1) (hV₂ : Vᴴ * V = 1) :
    MeasurementAsErasure.unitaryConjDensity hV₂
      (dephaseDensity γ ⟨hγ.1.le, hγ.2.le⟩ EchoRecord.plusState) ≠ EchoRecord.plusState :=
  unitary_after_dephase_plusState_ne_plusState hγ hV₂

@[deprecated unitary_after_dephase_plusState_ne_plusState (since := "2026-12-11")]
alias no_unitary_refocusing_restores_t2_dephased := dephase_plusState_ne_legacy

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

/-- For `0 ≤ γ ≤ 1`, the plus-state overlap after dephasing the plus state and applying
any subsequent single-spin unitary is at most `(1 + γ)/2`. -/
theorem plusState_overlap_le_of_unitary_after_dephasing {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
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

/-! ### Dependence of the signal formula on echo spacing -/

@[deprecated plusState_overlap_le_of_unitary_after_dephasing (since := "2026-12-11")]
alias universal_refocusing_fidelity_ceiling := plusState_overlap_le_of_unitary_after_dephasing

/-- The signal formula `exp(-T/T₂ - D γ_g² G² T τ²/12)` as a function of spacing `τ`
at fixed total time `T`. -/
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

/-- For nonnegative `T, D` and any spacing, the signal is at most `exp(-T/T₂)`. -/
theorem cpmgSignal_le_t2_ceiling {T T₂ D γ_g G τ : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D) :
    cpmgSignal T T₂ D γ_g G τ ≤ Real.exp (-T / T₂) := by
  unfold cpmgSignal
  apply Real.exp_le_exp.mpr
  have hnn : 0 ≤ (1 / 12 : ℝ) * D * γ_g ^ 2 * G ^ 2 * T * τ ^ 2 := by positivity
  linarith

/-- As spacing tends to zero, the signal tends to `exp(-T/T₂)`. -/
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

/-! ## Multiple-quantum coherence order and differing basis sites -/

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

/-- The Hamming distance between spin configurations `r` and `c`, counting differing sites. -/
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

/-- Under conjugation by `collectiveRz N φ`, entry `(r,c)` acquires the factor
`exp(-i φ · coherenceOrder r c)`. -/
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

/-- The absolute coherence order is at most the number of differing sites, which is at most `N`. -/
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

/-- Configurations of absolute coherence order `k` differ at `k` or more sites. -/
theorem mqc_order_le_differing_sites {N k : ℕ} (r c : SpinConfig N)
    (hord : (coherenceOrder r c).natAbs = k) :
    k ≤ flippedSpinCount r c ∧ flippedSpinCount r c ≤ N := by
  simpa only [← hord] using natAbs_coherenceOrder_le_flippedSpinCount r c

/-- If two basis configurations have absolute coherence order three, they differ at three
or more sites and `3 ≤ N`. -/
theorem tqc_requires_three_differing_spins {N : ℕ} (r c : SpinConfig N)
    (htqc : (coherenceOrder r c).natAbs = 3) :
    3 ≤ flippedSpinCount r c ∧ 3 ≤ N := by
  obtain ⟨hsites, hN⟩ := mqc_order_le_differing_sites r c htqc
  exact ⟨hsites, hsites.trans hN⟩

/-- For `0 ≤ γ ≤ 1`, the factor `γ ^ flippedSpinCount r c` is at most
`γ ^ (coherenceOrder r c).natAbs`. -/
theorem pow_flippedSpinCount_le_pow_absOrder {N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r c : SpinConfig N) :
    γ ^ (flippedSpinCount r c) ≤ γ ^ (coherenceOrder r c).natAbs :=
  pow_le_pow_of_le_one hγ0 hγ1 (natAbs_coherenceOrder_le_flippedSpinCount r c).1

/-- At positive variance, the square-order factor is smaller than the site-count factor
exactly when the number of differing sites is less than the squared order. -/
theorem exp_neg_order_sq_lt_exp_neg_sites_iff (p d : ℕ) {s : ℝ} (hs : 0 < s) :
    Real.exp (-((p : ℝ) ^ 2) * s / 2) < Real.exp (-(d : ℝ) * s / 2) ↔ d < p ^ 2 := by
  rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    mul_lt_mul_iff_left₀ hs, neg_lt_neg_iff]
  norm_cast

/-- For natural order magnitude `p ≥ 2` and variance `s > 0`, `exp(-p²s/2) < exp(-ps/2)`.
The right-hand side is the independent factor for entries with exactly `p` differing sites. -/
theorem exp_neg_order_sq_lt_exp_neg_order_of_ge_two {p : ℕ} (hp : 2 ≤ p)
    {σsq : ℝ} (hσ : 0 < σsq) :
    Real.exp (-((p : ℝ) ^ 2) * σsq / 2) < Real.exp (-(p : ℝ) * σsq / 2) := by
  apply (exp_neg_order_sq_lt_exp_neg_sites_iff p p hσ).2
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

/-! ## Consequences involving `EchoRecord` and `TripodRecord` -/

section SpineBridge

/-- For `0 ≤ θ ≤ π/4` and `γ = cos(2θ)`, every subsequent single-spin unitary gives
plus-state overlap at most `cos² θ`. Any modeled reset from `partialRecordDist θ` to a point
mass has heat at least `bath.kT * log 2` times the initial Shannon entropy in bits. -/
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
  have hceil := plusState_overlap_le_of_unitary_after_dephasing hcos_nn (Real.cos_le_one _) hV₁ hV₂
  rwa [hcos_id] at hceil

/-- Absolute coherence order three implies at least three differing sites. Independently,
among natural `k ≥ 2`, the displayed ratio equals `9/4` exactly when `k = 3`. -/
theorem tqc_differing_sites_and_ratio_eq_nine_fourths {N : ℕ}
    (r c : SpinConfig N) (htqc : (coherenceOrder r c).natAbs = 3) :
    3 ≤ flippedSpinCount r c ∧ 3 ≤ N ∧
    (∀ k : ℕ, 2 ≤ k → (2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) = 9 / 4 ↔ k = 3)) := by
  obtain ⟨hsites, hN⟩ := tqc_requires_three_differing_spins r c htqc
  refine ⟨hsites, hN, fun k hk => ?_⟩
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk2 : (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hratio : OmegaBridge.kCycleRatio (k : ℝ) = 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
    unfold OmegaBridge.kCycleRatio OmegaBridge.kStarDStar
    field_simp [hk0, hk2]
  rw [← hratio]
  exact (TripodRecord.computation_singles_out_three hk).1

private theorem mqc_order_le_differing_sitesOfEntry {N k : ℕ}
    (ρ : Matrix (SpinConfig N) (SpinConfig N) ℂ) (r c : SpinConfig N)
    (_hnonzero : ρ r c ≠ 0) (hord : (coherenceOrder r c).natAbs = k) :
    k ≤ flippedSpinCount r c ∧ flippedSpinCount r c ≤ N :=
  mqc_order_le_differing_sites r c hord

@[deprecated mqc_order_le_differing_sites (since := "2026-12-11")]
alias mqc_order_requires_tensor_order := mqc_order_le_differing_sitesOfEntry

private theorem tqc_requires_three_differing_spinsOfEntry {N : ℕ}
    (ρ : Matrix (SpinConfig N) (SpinConfig N) ℂ) (r c : SpinConfig N)
    (hnonzero : ρ r c ≠ 0) (htqc : (coherenceOrder r c).natAbs = 3) :
    3 ≤ flippedSpinCount r c ∧ 3 ≤ N := by
  clear hnonzero
  exact tqc_requires_three_differing_spins r c htqc

@[deprecated tqc_requires_three_differing_spins (since := "2026-12-11")]
alias tqc_requires_three_correlated_spins := tqc_requires_three_differing_spinsOfEntry

@[deprecated pow_flippedSpinCount_le_pow_absOrder (since := "2026-12-11")]
alias mqc_independent_dephasing_le_order_pow := pow_flippedSpinCount_le_pow_absOrder

@[deprecated exp_neg_order_sq_lt_exp_neg_order_of_ge_two (since := "2026-12-11")]
alias mqc_collective_faster_than_independent_of_ge_two := exp_neg_order_sq_lt_exp_neg_order_of_ge_two

private theorem tqc_differing_sites_and_ratio_eq_nine_fourthsOfEntry {N : ℕ}
    (ρ : Matrix (SpinConfig N) (SpinConfig N) ℂ) (r c : SpinConfig N)
    (hnonzero : ρ r c ≠ 0) (htqc : (coherenceOrder r c).natAbs = 3) :
    3 ≤ flippedSpinCount r c ∧ 3 ≤ N ∧
    (∀ k : ℕ, 2 ≤ k → (2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) = 9 / 4 ↔ k = 3)) := by
  clear hnonzero
  exact tqc_differing_sites_and_ratio_eq_nine_fourths r c htqc

@[deprecated tqc_differing_sites_and_ratio_eq_nine_fourths (since := "2026-12-11")]
alias tqc_tensor_order_and_tripod_three := tqc_differing_sites_and_ratio_eq_nine_fourthsOfEntry

end SpineBridge

end

end Unification.MRIEcho
