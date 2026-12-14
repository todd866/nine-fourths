import Unification.DephasingChannel
import Unification.DephasingGenerator
import Unification.Physlib.ChoiKraus
import Unification.Physlib.ReversibleUnitary
import Unification.Quantum.PartialTrace
import Unification.Quantum.States
import Unification.Registration
import Unification.Restoring
import Unification.ThresholdRecord
import Whole.RecordRank
import Unification.QuantumClassical

/-!
# Shared Whole–Record Ontology for NeuroImaging

This module establishes the whole–record ontology used across `NeuroImaging`, reusing the
repository's existing formalizations of quantum states (`Unification.Quantum.States`,
`Unification.Physlib.QuantumInfo`), CPTP channels and qubit dephasing
(`Unification.DephasingChannel`, `Unification.DephasingGenerator`,
`Unification.Physlib.ChoiKraus`, `Unification.Physlib.ReversibleUnitary`), finite registration
and Landauer heat floors (`Unification.Registration`), and finite-record channel rank
(`Whole.RecordRank`, `Unification.QuantumClassical`).

## Organising principle

* **Whole (upstream):** coherent, high-dimensional, unitary-evolvable, able to interfere and
  be run back. For a spin-1/2 ensemble, transverse magnetisation `(M_x, M_y)` is the off-diagonal
  coherence `ρ_{01}` of the ensemble density matrix (`blochDensity_offDiag`).
* **Reversible re-labelling (still whole, not a record):** unitary phase rotation
  `phaseRotationUnitary φ` rotates transverse coherence while preserving purity and having an
  explicit two-sided CPTP inverse (`phaseRotationUnitary_reversible`). Static off-resonance
  dephasing belongs here and is undone by a spin echo.
* **Record formation (cut / block-diagonalisation):** `T₂` relaxation acts as the qubit
  dephasing channel `Unification.DephasingChannel.channel` with coherence factor `exp (-t / T₂)`
  (`t2DephasingChannel`), solves the GKSL Lindblad flow (`t2Dephasing_solves_gksl`), strictly
  reduces purity on any transversely coherent state (`t2Dephasing_purity_lt`), and has no
  two-sided CPTP recovery inverse for `t > 0` (`t2Dephasing_irreversible`). Complete dephasing
  block-diagonalises `blochDensity` onto the diagonal longitudinal state (`completeDephasing_blochDensity`).
* **Finite imaging record:** an image, k-space dataset, time series, tractogram, or perfusion
  map is a finite record (`ImageRecord`, aliasing `Unification.Registration.Record`) whose
  registration pays the Landauer heat floor (`imageRecord_landauer_floor`) and requires at least
  as many separated channels as independent voxels (`finite_voxel_channel_lower`).

Physical identifications that go beyond the proved mathematical theorems are explicitly
labelled `CONJECTURE`.

## Standard references

* M. H. Levitt, *Spin Dynamics: Basics of Nuclear Magnetic Resonance*, 2nd ed., Wiley (2008),
  ISBN 978-0-470-51117-6 (density operator and coherence order).
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN 978-0-471-72085-0.
-/

namespace NeuroImaging.Ontology

open Matrix
open Unification
open scoped ComplexOrder MatrixOrder BigOperators

/-! ## 1. Spin-1/2 Pauli operators and the Bloch–density correspondence -/

/-- Pauli `σ_x` on `Fin 2`. -/
def pauliX : DephasingChannel.QubitMatrix := !![0, 1; 1, 0]

/-- Pauli `σ_y` on `Fin 2`. -/
def pauliY : DephasingChannel.QubitMatrix := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `σ_z` on `Fin 2`, reusing `Unification.DephasingChannel.pauliZ`. -/
abbrev pauliZ : DephasingChannel.QubitMatrix := DephasingChannel.pauliZ

/-- Ensemble spin-1/2 density matrix parametrised by normalised Bloch vector `(mx, my, mz)`:
`ρ = (1/2) (I + mx σ_x + my σ_y + mz σ_z)`. -/
noncomputable def blochDensity (mx my mz : ℝ) : DephasingChannel.QubitMatrix :=
  !![(((1 + mz : ℝ) / 2 : ℝ) : ℂ), ((mx : ℂ) - Complex.I * (my : ℂ)) / 2;
     ((mx : ℂ) + Complex.I * (my : ℂ)) / 2, (((1 - mz : ℝ) / 2 : ℝ) : ℂ)]

/-- `blochDensity` equals the standard Pauli expansion `(1/2)(I + mx σ_x + my σ_y + mz σ_z)`. -/
theorem blochDensity_eq_pauli (mx my mz : ℝ) :
    blochDensity mx my mz =
      (1 / 2 : ℂ) • ((1 : DephasingChannel.QubitMatrix) + (mx : ℂ) • pauliX +
        (my : ℂ) • pauliY + (mz : ℂ) • pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochDensity, pauliX, pauliY, pauliZ, DephasingChannel.pauliZ] <;> ring

/-- The off-diagonal entry `ρ_{01}` encodes transverse magnetisation `(mx - i my) / 2`. -/
theorem blochDensity_offDiag (mx my mz : ℝ) :
    blochDensity mx my mz 0 1 = ((mx : ℂ) - Complex.I * (my : ℂ)) / 2 := rfl

/-- The conjugate off-diagonal entry `ρ_{10}` encodes `(mx + i my) / 2`. -/
theorem blochDensity_offDiag_conj (mx my mz : ℝ) :
    blochDensity mx my mz 1 0 = ((mx : ℂ) + Complex.I * (my : ℂ)) / 2 := rfl

/-- `blochDensity` has unit trace. -/
theorem blochDensity_trace (mx my mz : ℝ) : (blochDensity mx my mz).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, blochDensity, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- `blochDensity` is Hermitian for every real Bloch vector. -/
theorem blochDensity_isHermitian (mx my mz : ℝ) : (blochDensity mx my mz).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochDensity, Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- `blochDensity` is positive semidefinite whenever the Bloch vector lies in the closed unit ball
`mx² + my² + mz² ≤ 1`. -/
theorem blochDensity_posSemidef {mx my mz : ℝ} (hball : mx ^ 2 + my ^ 2 + mz ^ 2 ≤ 1) :
    (blochDensity mx my mz).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (blochDensity_isHermitian mx my mz) ?_
  intro v
  set a : ℂ := v 0
  set b : ℂ := v 1
  set r0 : ℝ := a.re ^ 2 + a.im ^ 2
  set r1 : ℝ := b.re ^ 2 + b.im ^ 2
  set u : ℝ := a.re * b.re + a.im * b.im
  set w : ℝ := a.re * b.im - a.im * b.re
  have hval :
      star v ⬝ᵥ (blochDensity mx my mz *ᵥ v) =
        ((((1 + mz) * r0 + (1 - mz) * r1 + 2 * (mx * u + my * w)) / 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, blochDensity,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext
    · simp [a, b, r0, r1, u, w, sq]
      ring
    · simp
      ring
  rw [hval, Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  have hmz_lo : -1 ≤ mz := by nlinarith [sq_nonneg mx, sq_nonneg my, sq_nonneg (mz + 1)]
  have hmz_hi : mz ≤ 1 := by nlinarith [sq_nonneg mx, sq_nonneg my, sq_nonneg (mz - 1)]
  have hr0 : 0 ≤ r0 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr1 : 0 ≤ r1 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA : 0 ≤ (1 + mz) * r0 + (1 - mz) * r1 := by nlinarith
  have hbrahma : r0 * r1 = u ^ 2 + w ^ 2 := by
    dsimp only [r0, r1, u, w]
    ring
  have hdiff :
      ((1 + mz) * r0 + (1 - mz) * r1) ^ 2 - (2 * (mx * u + my * w)) ^ 2 =
        ((1 + mz) * r0 - (1 - mz) * r1) ^ 2 +
          4 * (1 - mx ^ 2 - my ^ 2 - mz ^ 2) * (u ^ 2 + w ^ 2) +
          4 * (mx * w - my * u) ^ 2 := by
    nlinarith [hbrahma]
  have hsq_ge : (2 * (mx * u + my * w)) ^ 2 ≤ ((1 + mz) * r0 + (1 - mz) * r1) ^ 2 := by
    have h1 : 0 ≤ ((1 + mz) * r0 - (1 - mz) * r1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * (1 - mx ^ 2 - my ^ 2 - mz ^ 2) * (u ^ 2 + w ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h3 : 0 ≤ 4 * (mx * w - my * u) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  have hnonneg : 0 ≤ (1 + mz) * r0 + (1 - mz) * r1 + 2 * (mx * u + my * w) := by
    nlinarith [sq_nonneg ((1 + mz) * r0 + (1 - mz) * r1 + 2 * (mx * u + my * w))]
  simpa using (show 0 ≤ ((1 + mz) * r0 + (1 - mz) * r1 + 2 * (mx * u + my * w)) / 2 by linarith)

/-- Package a valid Bloch vector as a mixed quantum state `Unification.Physlib.MState (Fin 2)`. -/
noncomputable def blochMState {mx my mz : ℝ} (hball : mx ^ 2 + my ^ 2 + mz ^ 2 ≤ 1) :
    Physlib.MState (Fin 2) where
  M := ⟨blochDensity mx my mz, blochDensity_isHermitian mx my mz⟩
  nonneg := Physlib.HermitianMat.zero_le_iff.mpr (blochDensity_posSemidef hball)
  tr := by
    change ((blochDensity mx my mz).trace).re = 1
    rw [blochDensity_trace, Complex.one_re]

/-- Every valid Bloch density matrix defines an algebraic record functional in
`Unification.Quantum.RecordFunctional (Fin 2)`. -/
theorem blochDensity_defines_record {mx my mz : ℝ} (hball : mx ^ 2 + my ^ 2 + mz ^ 2 ≤ 1) :
    ∃ ω : Quantum.RecordFunctional (Fin 2),
      ∀ A, ω.expectation A = (blochDensity mx my mz * A).trace :=
  Quantum.density_defines_record (blochDensity_posSemidef hball) (blochDensity_trace mx my mz)

/-- Purity `γ(ρ) = Re Tr(ρᴴ ρ)` of a density matrix (equal to `Re Tr(ρ²)` for Hermitian
matrices): 1 for a pure state, lower for a mixed one. -/
def densityPurity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : ℝ :=
  delta% Quantum.purity ρ

/-- `NeuroImaging.Ontology.densityPurity` coincides definitionally with `Quantum.purity`. -/
theorem densityPurity_eq_quantum {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) :
    densityPurity ρ = Quantum.purity ρ := rfl

/-- Every unitary CPTP channel preserves `densityPurity`. -/
theorem densityPurity_unitary_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Physlib.CPTPMap n n} (hΦ : Φ.IsUnitary) (ρ : Matrix n n ℂ) :
    densityPurity (Φ.map ρ) = densityPurity ρ := by
  rcases hΦ with ⟨U, rfl⟩
  exact Quantum.purity_unitary_conj_of_left_inv (Matrix.mem_unitaryGroup_iff'.mp U.property) ρ

/-- Any CPTP channel that strictly reduces `densityPurity` on some state admits no two-sided
CPTP recovery inverse. -/
theorem no_reversible_cptp_of_densityPurity_lt {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Physlib.CPTPMap n n) {ρ : Matrix n n ℂ}
    (hpur : densityPurity (Φ.map ρ) < densityPurity ρ) :
    ¬ ∃ Ψ : Physlib.CPTPMap n n, (∀ X, Ψ.map (Φ.map X) = X) ∧ (∀ Y, Φ.map (Ψ.map Y) = Y) := by
  intro hrev
  have hU : Φ.IsUnitary := (Physlib.isUnitary_iff_reversible_cptp Φ).mpr hrev
  rw [densityPurity_unitary_eq hU ρ] at hpur
  exact lt_irrefl _ hpur

/-- Purity `Re tr(ρ²) = (1 + mx² + my² + mz²) / 2` of a Bloch density matrix. -/
theorem blochDensity_purity (mx my mz : ℝ) :
    densityPurity (blochDensity mx my mz) =
      (1 + mx ^ 2 + my ^ 2 + mz ^ 2) / 2 := by
  rw [densityPurity_eq_quantum, Quantum.purity_of_isHermitian (blochDensity_isHermitian mx my mz)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, blochDensity,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.div_ofNat_im, Complex.sub_im]
  ring

/-- Computable rational purity `(1 + mx² + my² + mz²) / 2` for golden-vector verification. -/
def blochPurityQ (mx my mz : ℚ) : ℚ :=
  (1 + mx ^ 2 + my ^ 2 + mz ^ 2) / 2

/-- Computable rational transverse norm squared `mx² + my²`. -/
def transverseNormSqQ (mx my : ℚ) : ℚ :=
  mx ^ 2 + my ^ 2

/-! ## 2. Reversible phase rotation (whole) vs. T₂ dephasing (record formation) -/

/-- The unitary `z`-axis phase-rotation matrix `diag(exp(i φ / 2), exp(-i φ / 2))` generating
clockwise precession `M_+(t) = M_+(0) exp(-i φ)` under `H = -(ħ ω / 2) σ_z`. -/
noncomputable def phaseRotationMat (φ : ℝ) : DephasingChannel.QubitMatrix :=
  Matrix.diagonal ![Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)),
                    Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ))]

/-- `phaseRotationMat φ` lies in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem phaseRotationMat_mem_unitary (φ : ℝ) :
    phaseRotationMat φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change phaseRotationMat φ * (phaseRotationMat φ)ᴴ = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseRotationMat, Matrix.diagonal_conjTranspose, ← Complex.exp_conj,
      ← Complex.exp_add, map_ofNat]

/-- Bundled unitary element for `z`-axis spin phase rotation. -/
noncomputable def phaseRotationUnitary (φ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨phaseRotationMat φ, phaseRotationMat_mem_unitary φ⟩

/-- Unitary `z`-axis phase conjugation rotates the transverse Bloch vector `(mx, my)` by angle
`φ` (clockwise in the `xy`-plane, matching `dM/dt = γ M × B₀ ẑ`) and leaves `mz` invariant. -/
theorem phaseRotation_blochDensity (φ mx my mz : ℝ) :
    (Physlib.CPTPMap.ofUnitary (phaseRotationUnitary φ)).map (blochDensity mx my mz) =
      blochDensity (mx * Real.cos φ + my * Real.sin φ)
        (-mx * Real.sin φ + my * Real.cos φ) mz := by
  change phaseRotationMat φ * blochDensity mx my mz * (phaseRotationMat φ)ᴴ = _
  have hexp_pos :
      Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        star (Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ))) =
        Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hexp_neg :
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))) =
        Complex.exp (-(φ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hexp_id1 :
      Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have hexp_id2 :
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        star (Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [phaseRotationMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, blochDensity, Matrix.of_apply, Pi.star_apply]
  · calc
      Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * (((1 + mz) / 2 : ℝ) : ℂ) *
          star (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)))
        = (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
            star (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)))) *
            (((1 + mz) / 2 : ℝ) : ℂ) := by ring
      _ = (((1 + mz) / 2 : ℝ) : ℂ) := by rw [hexp_id1, one_mul]
  · calc
      Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * (((mx : ℂ) - Complex.I * (my : ℂ)) / 2) *
          star (Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)))
        = (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
            star (Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)))) *
            (((mx : ℂ) - Complex.I * (my : ℂ)) / 2) := by ring
      _ = Complex.exp ((φ : ℂ) * Complex.I) * (((mx : ℂ) - Complex.I * (my : ℂ)) / 2) := by
            rw [hexp_pos]
      _ = ((Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I) *
            ((mx : ℂ) - Complex.I * (my : ℂ))) / 2 := by
            rw [Complex.exp_mul_I]; ring
      _ = (((mx * Real.cos φ + my * Real.sin φ : ℝ) : ℂ) -
            Complex.I * ((-mx * Real.sin φ + my * Real.cos φ : ℝ) : ℂ)) / 2 := by
            rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
            push_cast
            ring_nf
            rw [Complex.I_sq]
            ring
  · calc
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) * (((mx : ℂ) + Complex.I * (my : ℂ)) / 2) *
          star (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)))
        = (Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
            star (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)))) *
            (((mx : ℂ) + Complex.I * (my : ℂ)) / 2) := by ring
      _ = Complex.exp (-(φ : ℂ) * Complex.I) * (((mx : ℂ) + Complex.I * (my : ℂ)) / 2) := by
            rw [hexp_neg]
      _ = ((Complex.cos (φ : ℂ) - Complex.sin (φ : ℂ) * Complex.I) *
            ((mx : ℂ) + Complex.I * (my : ℂ))) / 2 := by
            rw [show -(φ : ℂ) * Complex.I = (-(φ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
              Complex.cos_neg, Complex.sin_neg]
            ring
      _ = (((mx * Real.cos φ + my * Real.sin φ : ℝ) : ℂ) +
            Complex.I * ((-mx * Real.sin φ + my * Real.cos φ : ℝ) : ℂ)) / 2 := by
            rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
            push_cast
            ring_nf
            rw [Complex.I_sq]
            ring
  · calc
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) * (((1 - mz) / 2 : ℝ) : ℂ) *
          star (Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)))
        = (Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
            star (Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)))) *
            (((1 - mz) / 2 : ℝ) : ℂ) := by ring
      _ = (((1 - mz) / 2 : ℝ) : ℂ) := by rw [hexp_id2, one_mul]

/-- Unitary phase rotation is reversible: it has a two-sided CPTP inverse and preserves purity.
In the whole–record ontology, static phase accumulation is a reversible re-labelling of the whole,
not record formation. -/
theorem phaseRotationUnitary_reversible (φ : ℝ) :
    (∃ Ψ : Physlib.CPTPMap (Fin 2) (Fin 2),
      (∀ X, Ψ.map ((Physlib.CPTPMap.ofUnitary (phaseRotationUnitary φ)).map X) = X) ∧
      (∀ Y, (Physlib.CPTPMap.ofUnitary (phaseRotationUnitary φ)).map (Ψ.map Y) = Y)) ∧
    (∀ ρ : DephasingChannel.QubitMatrix,
      densityPurity
        ((Physlib.CPTPMap.ofUnitary (phaseRotationUnitary φ)).map ρ) =
      densityPurity ρ) := by
  have hU : (Physlib.CPTPMap.ofUnitary (phaseRotationUnitary φ)).IsUnitary :=
    ⟨phaseRotationUnitary φ, rfl⟩
  exact ⟨(Physlib.isUnitary_iff_reversible_cptp _).mp hU, densityPurity_unitary_eq hU⟩

/-- The `T₂` transverse relaxation factor `exp (-t / T₂)` lies in `[0, 1]` for `T₂ > 0`, `t ≥ 0`. -/
theorem t2Factor_mem_Icc {T2 t : ℝ} (hT2 : 0 < T2) (ht : 0 ≤ t) :
    Real.exp (-t / T2) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hT2.le

/-- The `T₂` transverse dephasing CPTP channel at time `t ≥ 0` with relaxation time `T₂ > 0`,
constructed directly from `Unification.DephasingChannel.channel`. -/
noncomputable def t2DephasingChannel (T2 t : ℝ) (hT2 : 0 < T2) (ht : 0 ≤ t) :
    Physlib.CPTPMap (Fin 2) (Fin 2) :=
  DephasingChannel.channel (t2Factor_mem_Icc hT2 ht)

/-- `t2DephasingChannel` scales the transverse Bloch components `(mx, my)` by `exp (-t / T₂)`
while leaving longitudinal magnetisation `mz` unchanged. -/
theorem t2Dephasing_blochDensity (T2 t : ℝ) (hT2 : 0 < T2) (ht : 0 ≤ t) (mx my mz : ℝ) :
    (t2DephasingChannel T2 t hT2 ht).map (blochDensity mx my mz) =
      blochDensity (Real.exp (-t / T2) * mx) (Real.exp (-t / T2) * my) mz := by
  ext i j
  change DephasingChannel.dephase (Real.exp (-t / T2)) (blochDensity mx my mz) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [DephasingChannel.dephase_apply, blochDensity] <;> ring

/-- `t2DephasingChannel` coincides entrywise with the GKSL exponential dephasing flow
`Unification.DephasingGenerator.flow` at jump rate `γ = 1 / (2 T₂)`. -/
theorem t2Dephasing_eq_generator_flow (T2 t : ℝ) (hT2 : 0 < T2) (ht : 0 ≤ t)
    (ρ : DephasingChannel.QubitMatrix) :
    (t2DephasingChannel T2 t hT2 ht).map ρ =
      DephasingGenerator.flow (1 / (2 * T2)) ρ t := by
  ext i j
  have hexp : -2 * (1 / (2 * T2)) * t = -t / T2 := by
    field_simp [hT2.ne']
  rw [DephasingGenerator.flow_entries, hexp]
  rfl

/-- Every entry of the `T₂` dephasing flow satisfies the GKSL Lindblad master equation with
jump operator `√(1 / (2 T₂)) σ_z`. -/
theorem t2Dephasing_solves_gksl (T2 : ℝ) (ρ₀ : DephasingChannel.QubitMatrix)
    (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => DephasingGenerator.flow (1 / (2 * T2)) ρ₀ s i j)
      (DephasingGenerator.generator (1 / (2 * T2))
        (DephasingGenerator.flow (1 / (2 * T2)) ρ₀ t) i j) t :=
  DephasingGenerator.flow_solves (1 / (2 * T2)) ρ₀ t i j

/-- Whenever `t > 0` and transverse coherence is nonzero (`mx² + my² > 0`), `T₂` dephasing
strictly reduces purity. -/
theorem t2Dephasing_purity_lt {T2 t mx my mz : ℝ} (hT2 : 0 < T2) (ht : 0 < t)
    (hcoh : 0 < mx ^ 2 + my ^ 2) :
    densityPurity
        ((t2DephasingChannel T2 t hT2 ht.le).map (blochDensity mx my mz)) <
      densityPurity (blochDensity mx my mz) := by
  rw [t2Dephasing_blochDensity, blochDensity_purity, blochDensity_purity]
  have he_pos : 0 < Real.exp (-t / T2) := Real.exp_pos _
  have he_lt : Real.exp (-t / T2) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hT2
  have he2_lt : Real.exp (-t / T2) ^ 2 < 1 := by nlinarith
  have hmul :
      (Real.exp (-t / T2) * mx) ^ 2 + (Real.exp (-t / T2) * my) ^ 2 =
        Real.exp (-t / T2) ^ 2 * (mx ^ 2 + my ^ 2) := by ring
  nlinarith

/-- **Irreversibility of `T₂` relaxation:** for any `T₂ > 0` and `t > 0`, `t2DephasingChannel` has
no two-sided CPTP recovery inverse (via `no_reversible_cptp_of_densityPurity_lt`).
In the whole–record ontology, irreversible `T₂` decay is genuine record formation, not a
reversible re-labelling of the whole. -/
theorem t2Dephasing_irreversible {T2 t : ℝ} (hT2 : 0 < T2) (ht : 0 < t) :
    ¬ ∃ Ψ : Physlib.CPTPMap (Fin 2) (Fin 2),
      (∀ X, Ψ.map ((t2DephasingChannel T2 t hT2 ht.le).map X) = X) ∧
      (∀ Y, (t2DephasingChannel T2 t hT2 ht.le).map (Ψ.map Y) = Y) := by
  have hpur := t2Dephasing_purity_lt (mx := 1) (my := 0) (mz := 0) hT2 ht (by norm_num)
  exact no_reversible_cptp_of_densityPurity_lt (t2DephasingChannel T2 t hT2 ht.le) hpur

/-- Complete dephasing (`factor = 0`) equals `Unification.Physlib.qubitDephasing`, kills all
off-diagonal transverse coherence, leaves a pointer-diagonal density matrix (`IsDiag`), and
requires Choi–Kraus rank `2` (so it cannot be realised by a single unitary). -/
theorem completeDephasing_blockDiagonalises (mx my mz : ℝ) :
    DephasingChannel.dephase 0 (blochDensity mx my mz) =
      Physlib.qubitDephasing (blochDensity mx my mz) ∧
    Physlib.qubitDephasing (blochDensity mx my mz) = blochDensity 0 0 mz ∧
    (Physlib.qubitDephasing (blochDensity mx my mz)).IsDiag ∧
    (Physlib.choiMatrix Physlib.qubitDephasing).rank = 2 ∧
    ¬ Physlib.HasKrausRep Physlib.qubitDephasing 1 := by
  refine ⟨DephasingChannel.zero_is_pinching _, ?_, ?_,
    Physlib.choiMatrix_qubitDephasing_rank.1, Physlib.choiMatrix_qubitDephasing_rank.2⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Physlib.qubitDephasing, blochDensity]
  · intro i j hij
    simp [Physlib.qubitDephasing, hij]

/-! ## 3. Finite imaging records, channel rank, and Landauer heat floor -/

/-- A finite neuroimaging record (k-space samples, voxel array, time series, or parametric map),
reusing `Unification.Registration.Record`. -/
abbrev ImageRecord (Voxel : Type*) := Registration.Record Voxel

/-- A registration map from upstream physical states to a finite imaging record, reusing
`Unification.Registration.RecordMap`. -/
abbrev ImageRegistration (WholeState Voxel : Type*) := Registration.RecordMap WholeState Voxel

/-- Carry-forward (injective, non-restoring) upstream dynamics, reusing
`Unification.Restoring.IsCarryForward`. -/
abbrev CarryForward {S : Type*} (step : S → S) : Prop := Restoring.IsCarryForward step

/-- A restoring cut onto a tolerance-partition representative, reusing
`Unification.Restoring.IsRestoring`. -/
abbrev RestoringCut {S C : Type*} (P : Restoring.TolerancePartition S C) (step : S → S) : Prop :=
  Restoring.IsRestoring P step

/-- A Boolean threshold cut at level `θ`, reusing `Unification.ThresholdRecord.threshold`. -/
noncomputable abbrev ThresholdCut (θ : ℝ) : ℝ → Bool := ThresholdRecord.threshold θ

/-- Applying `ThresholdCut θ` and mapping to its class representative is a restoring cut. -/
theorem thresholdCut_is_restoring (θ : ℝ) :
    RestoringCut (ThresholdRecord.thresholdPartition θ)
      ((ThresholdRecord.thresholdPartition θ).representative ∘ ThresholdCut θ) :=
  ThresholdRecord.threshold_restores θ

/-- **Landauer floor for finite imaging records:** writing an imaging record `R` of `R.card`
registered cells in a thermal registrar at `kT > 0` dissipates at least `R.card * kT * log 2`
of heat (direct consequence of `Unification.Registration.Registrar.recordHeat_ge_card_mul_landauer`). -/
theorem imageRecord_landauer_floor {Voxel : Type*} (reg : Registration.Registrar Voxel)
    (R : ImageRecord Voxel) :
    (R.card : ℝ) * (reg.kT * Real.log 2) ≤ reg.recordHeat R :=
  reg.recordHeat_ge_card_mul_landauer R

/-- Any nonempty imaging record dissipates strictly positive heat. -/
theorem imageRecord_irreversible_heat {Voxel : Type*} (reg : Registration.Registrar Voxel)
    {R : ImageRecord Voxel} (hR : R.Nonempty) :
    0 < reg.recordHeat R :=
  reg.recordHeat_pos_of_nonempty hR

/-- **Finite channel lower bound:** faithfully separating `N` independent voxel channels through
a diagonal `d`-channel record requires `N ≤ d` (direct reuse of `Whole.diagonal_record_lower`). -/
theorem finite_voxel_channel_lower {N d : ℕ}
    (h : Whole.RecordRestriction (Whole.channelProduct (Fin N)) (Whole.channelProduct (Fin d))) :
    N ≤ d :=
  Whole.diagonal_record_lower h

/-- A diagonal voxelwise multiplication law on `Fin N` is `PartByPart` (a flat cut, carrying no
non-separable whole excess in the sense of `Unification.QuantumClassical.PartByPart`). -/
theorem voxel_diagonal_is_partByPart (N : ℕ) :
    QuantumClassical.PartByPart (Whole.diagLaw (Fin N) ℝ) :=
  QuantumClassical.diagLaw_partByPart N

/-! ## 4. Physical identifications beyond proved theorems (CONJECTURE) -/

/-- **CONJECTURE (ensemble coherence as upstream whole):**
In vivo macroscopic nuclear spin ensembles sustain a coherent transverse whole whose reversible
phase evolution (Larmor precession, static susceptibility dispersion, gradient phase wraps) stays
upstream of record formation until irreversible spin–spin interaction or receiver detection
block-diagonalises the density operator. The mathematical channel separation is proved in
`phaseRotationUnitary_reversible` and `t2Dephasing_irreversible`; identifying the biological
tissue ensemble with this exact qubit-channel boundary is a physical conjecture. -/
structure Conjecture_TransverseCoherenceIsWhole : Prop where
  claim : True

/-- **CONJECTURE (biological cuts pay Landauer cost):**
In neural tissue, membranes, axons, and branching dendritic arbours act as physical registration
boundaries where cuts on the upstream biophysical dynamics are written and thermodynamically paid
for in metabolic heat above the Landauer floor (`imageRecord_landauer_floor`). -/
structure Conjecture_BiologicalCutsPayLandauer : Prop where
  claim : True

/-- **CONJECTURE (BOLD fMRI as a filtered record):**
Blood-oxygenation-level-dependent (BOLD) fMRI registers a slow haemodynamic and astrocytic
upstream whole through a low-pass, voxel-averaged susceptibility record that discards fine
phase and cellular distinctions. -/
structure Conjecture_BOLDFilteredRecord : Prop where
  claim : True

end NeuroImaging.Ontology

#print axioms NeuroImaging.Ontology.blochDensity_eq_pauli
#print axioms NeuroImaging.Ontology.blochDensity_offDiag
#print axioms NeuroImaging.Ontology.blochDensity_trace
#print axioms NeuroImaging.Ontology.blochDensity_isHermitian
#print axioms NeuroImaging.Ontology.blochDensity_posSemidef
#print axioms NeuroImaging.Ontology.blochDensity_defines_record
#print axioms NeuroImaging.Ontology.densityPurity_eq_quantum
#print axioms NeuroImaging.Ontology.densityPurity_unitary_eq
#print axioms NeuroImaging.Ontology.no_reversible_cptp_of_densityPurity_lt
#print axioms NeuroImaging.Ontology.blochDensity_purity
#print axioms NeuroImaging.Ontology.phaseRotationMat_mem_unitary
#print axioms NeuroImaging.Ontology.phaseRotation_blochDensity
#print axioms NeuroImaging.Ontology.phaseRotationUnitary_reversible
#print axioms NeuroImaging.Ontology.t2Factor_mem_Icc
#print axioms NeuroImaging.Ontology.t2Dephasing_blochDensity
#print axioms NeuroImaging.Ontology.t2Dephasing_eq_generator_flow
#print axioms NeuroImaging.Ontology.t2Dephasing_solves_gksl
#print axioms NeuroImaging.Ontology.t2Dephasing_purity_lt
#print axioms NeuroImaging.Ontology.t2Dephasing_irreversible
#print axioms NeuroImaging.Ontology.completeDephasing_blockDiagonalises
#print axioms NeuroImaging.Ontology.thresholdCut_is_restoring
#print axioms NeuroImaging.Ontology.imageRecord_landauer_floor
#print axioms NeuroImaging.Ontology.imageRecord_irreversible_heat
#print axioms NeuroImaging.Ontology.finite_voxel_channel_lower
#print axioms NeuroImaging.Ontology.voxel_diagonal_is_partByPart
