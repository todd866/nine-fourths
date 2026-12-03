import Unification.Correspondence
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Order finding in the clock-and-shift algebra

This module formalises order finding as an operation on the clock-and-shift algebra, together
with its cost. A single N-level system, including the ideal matrix fluid of
`Unification.Correspondence.fluid_is_quantum`, needs N ≥ M to carry the orbit of a modulo M
in a register that assigns a distinct orthonormal state to every residue. The required number
of levels is exponential in the input bit length ⌈log₂ M⌉. Encoding just one orbit requires
N ≥ orderOf a. Nothing here bears on the security of any cryptosystem.

For readout we use the finite-dimensional spectral form of trace distance. It is half the sum
of the absolute eigenvalues of the Hermitian difference of the two density matrices.
-/

namespace Unification.OrderFinding

open Matrix
open scoped Matrix ComplexOrder
noncomputable section

section ModularMultiplication

variable {M : ℕ} [NeZero M]

/-- The permutation matrix sending the basis ket at `x` to the ket at `a * x`.
Mathlib's permutation matrix acts on functions by pullback, so we use the inverse permutation. -/
def modularMultiplication : (ZMod M)ˣ →* Matrix (ZMod M) (ZMod M) ℂ :=
  (Matrix.permMatrixHom (R := ℂ)).comp
    { toFun := Units.mulLeft
      map_one' := by ext x; simp [Units.mulLeft]
      map_mul' := by intro a b; ext x; simp [Units.mulLeft, mul_assoc] }

theorem modularMultiplication_ket (a : (ZMod M)ˣ) (x : ZMod M) :
    modularMultiplication a *ᵥ Pi.single x (1 : ℂ) =
      Pi.single ((a : ZMod M) * x) 1 := by
  change (a.mulLeft⁻¹).permMatrix ℂ *ᵥ Pi.single x 1 = _
  rw [Matrix.permMatrix_mulVec]
  ext y
  simp only [Function.comp_apply, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
    Units.mulLeft_apply]

theorem modularMultiplication_adjoint (a : (ZMod M)ˣ) :
    (modularMultiplication a)ᴴ = modularMultiplication a⁻¹ := by
  change ((a.mulLeft⁻¹).permMatrix ℂ)ᴴ = (a⁻¹.mulLeft⁻¹).permMatrix ℂ
  rw [Matrix.conjTranspose_permMatrix, inv_inv, Equiv.Perm.inv_def, Units.mulLeft_symm, inv_inv]

theorem modularMultiplication_unitary (a : (ZMod M)ˣ) :
    modularMultiplication a ∈ unitary (Matrix (ZMod M) (ZMod M) ℂ) := by
  rw [Unitary.mem_iff]
  change (modularMultiplication a)ᴴ * modularMultiplication a = 1 ∧
    modularMultiplication a * (modularMultiplication a)ᴴ = 1
  simp [modularMultiplication_adjoint, ← map_mul]

/-- The clock acts first and the positive shift acts second, as in `clockShiftMode`.
The inverse scales the clock frequency, while the unit scales the shift. -/
theorem modularMultiplication_conj_clockShiftMode (a : (ZMod M)ˣ) (p q : ZMod M) :
    modularMultiplication a * Quantum.clockShiftMode M p q * (modularMultiplication a)ᴴ =
      Quantum.clockShiftMode M ((↑a⁻¹ : ZMod M) * p) ((a : ZMod M) * q) := by
  rw [modularMultiplication_adjoint]
  change (a.mulLeft⁻¹).permMatrix ℂ * _ * (a⁻¹.mulLeft⁻¹).permMatrix ℂ = _
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  have hs : (a.mulLeft⁻¹) i = (a.mulLeft⁻¹) j + q ↔ i = j + (a : ZMod M) * q := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    change i = (a : ZMod M) * (↑a⁻¹ * j + q) ↔ _
    rw [mul_add, Units.mul_inv_cancel_left]
  have hp : p * ((a.mulLeft⁻¹) j) = (↑a⁻¹ : ZMod M) * p * j := by
    change p * ((↑a⁻¹ : ZMod M) * j) = _
    ring
  have hinv : (a⁻¹.mulLeft⁻¹).symm = a.mulLeft⁻¹ := by
    exact (Units.mulLeft_symm a).symm
  simp only [Matrix.submatrix_apply, id_eq, Quantum.clockShiftMode, Matrix.of_apply, hinv, hp, hs]

/-- For a symmetrised Weyl mode the phase is the ratio of the two chosen lift phases. -/
theorem modularMultiplication_conj_weylMode (a : (ZMod M)ˣ) (m m' : ℤ × ℤ)
    (hp : (m'.1 : ZMod M) = (↑a⁻¹ : ZMod M) * (m.1 : ZMod M))
    (hq : (m'.2 : ZMod M) = (a : ZMod M) * (m.2 : ZMod M)) :
    modularMultiplication a * Quantum.weylMode M m * (modularMultiplication a)ᴴ =
      Complex.exp (Real.pi * Complex.I * m.1 * m.2 / M -
        Real.pi * Complex.I * m'.1 * m'.2 / M) • Quantum.weylMode M m' := by
  simp only [Quantum.weylMode, mul_smul_comm, smul_mul_assoc,
    modularMultiplication_conj_clockShiftMode, ← hp, ← hq, smul_smul, ← Complex.exp_add,
    sub_add_cancel]

/-- The period identity holds on the whole residue register, hence on the orbit span. -/
theorem modularMultiplication_pow_orderOf (a : (ZMod M)ˣ) :
    modularMultiplication a ^ orderOf a = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

end ModularMultiplication

section Orbit

variable {M : ℕ}

/-- The first `orderOf a` powers enumerate the orbit of the residue `1`. -/
def orbitResidue (a : (ZMod M)ˣ) (k : Fin (orderOf a)) : ZMod M :=
  ((a ^ (k : ℕ) : (ZMod M)ˣ) : ZMod M)

theorem orbitResidue_injective (a : (ZMod M)ˣ) : Function.Injective (orbitResidue a) := by
  intro j k hjk
  exact Fin.ext (pow_injOn_Iio_orderOf j.isLt k.isLt (Units.ext hjk))

/-- The positive primitive root used for the orbit Fourier transform. -/
def orbitRoot (a : (ZMod M)ˣ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (orderOf a : ℂ))

theorem orbitRoot_primitive [NeZero M] (a : (ZMod M)ˣ) :
    IsPrimitiveRoot (orbitRoot a) (orderOf a) :=
  Complex.isPrimitiveRoot_exp _ (orderOf_pos a).ne'

/-- The Fourier mode with coefficient `ω⁻ˢᵏ` at the residue `a^k`. -/
def orbitFourierVector (a : (ZMod M)ˣ) (s : Fin (orderOf a)) : ZMod M → ℂ :=
  ∑ k : Fin (orderOf a), ((orbitRoot a ^ (s : ℕ))⁻¹ ^ (k : ℕ)) •
    Pi.single (orbitResidue a k) 1

theorem orbitFourierVector_ne_zero (a : (ZMod M)ˣ) (s : Fin (orderOf a)) :
    orbitFourierVector a s ≠ 0 := by
  let k₀ : Fin (orderOf a) := ⟨0, Nat.zero_le _ |>.trans_lt s.isLt⟩
  intro hz
  have h := congrFun hz (orbitResidue a k₀)
  simp only [orbitFourierVector, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
  rw [Finset.sum_eq_single k₀] at h
  · simp [k₀] at h
  · intro k _ hk
    simp [(orbitResidue_injective a).ne hk.symm]
  · simp

variable [NeZero M]

/-- Positive cyclic translation gives eigenvalue `ω^s` for the negative Fourier phase. -/
theorem orbitFourierVector_eigen (a : (ZMod M)ˣ) (s : Fin (orderOf a)) :
    modularMultiplication a *ᵥ orbitFourierVector a s =
      (orbitRoot a ^ (s : ℕ)) • orbitFourierVector a s := by
  let r := orderOf a
  let : NeZero r := ⟨(orderOf_pos a).ne'⟩
  let rotation := finRotate r
  let z := orbitRoot a ^ (s : ℕ)
  have hz : z ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hz_period : z⁻¹ ^ r = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, (orbitRoot_primitive a).pow_eq_one, one_pow,
      inv_one]
  have hrot (k : Fin r) : (rotation k : ℕ) = ((k : ℕ) + 1) % r := by
    dsimp [rotation]
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hstep (k : Fin r) : (a : ZMod M) * orbitResidue a k = orbitResidue a (rotation k) := by
    change (a : ZMod M) * ↑(a ^ (k : ℕ)) = ↑(a ^ (rotation k : ℕ))
    rw [hrot]
    change (a : ZMod M) * ↑(a ^ (k : ℕ)) =
      ((a ^ (((k : ℕ) + 1) % orderOf a) : (ZMod M)ˣ) : ZMod M)
    rw [pow_mod_orderOf, pow_succ', Units.val_mul]
  have hweight (k : Fin r) : z * z⁻¹ ^ (rotation k : ℕ) = z⁻¹ ^ (k : ℕ) := by
    have hp (n : ℕ) : z⁻¹ ^ (n % r) = z⁻¹ ^ n := by
      conv_rhs => rw [← Nat.mod_add_div n r, pow_add, pow_mul, hz_period, one_pow, mul_one]
    rw [hrot, hp, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  simp only [orbitFourierVector, Matrix.mulVec_sum, Matrix.mulVec_smul,
    modularMultiplication_ket, Finset.smul_sum]
  let term (k : Fin r) : ZMod M → ℂ :=
    z • (z⁻¹ ^ (k : ℕ) • Pi.single (orbitResidue a k) 1)
  change (∑ k : Fin r, z⁻¹ ^ (k : ℕ) •
    (Pi.single ((a : ZMod M) * orbitResidue a k) 1 : ZMod M → ℂ)) = ∑ k, term k
  calc
    _ = ∑ k, term (rotation k) := by
      simp only [term, hstep, smul_smul, hweight]
    _ = ∑ k, term k := Equiv.sum_comp rotation term

/-- The distinct Fourier modes exhaust the span of the orbit kets. -/
theorem orbitFourierVector_span (a : (ZMod M)ˣ) :
    Submodule.span ℂ (Set.range (orbitFourierVector a)) =
      Submodule.span ℂ (Set.range fun k => (Pi.single (orbitResidue a k) 1 : ZMod M → ℂ)) := by
  let ket (k : Fin (orderOf a)) : ZMod M → ℂ := Pi.single (orbitResidue a k) 1
  have hket : LinearIndependent ℂ ket := by
    simpa only [ket, Function.comp_def, Pi.basisFun_apply] using
      (Pi.basisFun ℂ (ZMod M)).linearIndependent.comp _ (orbitResidue_injective a)
  have hfourier : LinearIndependent ℂ (orbitFourierVector a) := by
    apply Module.End.eigenvectors_linearIndependent' (modularMultiplication a).mulVecLin
      (fun s : Fin (orderOf a) => orbitRoot a ^ (s : ℕ))
    · intro j k h
      exact Fin.ext ((orbitRoot_primitive a).pow_inj j.isLt k.isLt h)
    · intro s
      exact ⟨Module.End.mem_eigenspace_iff.mpr (orbitFourierVector_eigen a s),
        orbitFourierVector_ne_zero a s⟩
  apply Submodule.eq_of_le_of_finrank_le
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun s => ?_)
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  · change Module.finrank ℂ (Submodule.span ℂ (Set.range ket)) ≤ _
    rw [finrank_span_eq_card hket, finrank_span_eq_card hfourier]

end Orbit

section Readout

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Half the trace norm of a Hermitian difference, expressed using its real eigenvalues. -/
def spectralTraceDistance {D : Matrix ι ι ℂ} (hD : D.IsHermitian) : ℝ :=
  (∑ i, |hD.eigenvalues i|) / 2

/-- For density matrices the unit-trace conditions cancel the identity component of any effect.
The centered effect has diagonal entries in `[-1/2, 1/2]` in the eigenbasis of the difference. -/
theorem readout_stable {ρ σ E : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1)
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) {ε : ℝ}
    (hε : spectralTraceDistance (hρ.isHermitian.sub hσ.isHermitian) ≤ ε) :
    |(ρ * E).trace.re - (σ * E).trace.re| ≤ ε := by
  let D := ρ - σ
  have hD : D.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let U : Matrix ι ι ℂ := hD.eigenvectorUnitary
  let F := Uᴴ * E * U
  have hU : Uᴴ * U = 1 := (Unitary.mem_iff.mp hD.eigenvectorUnitary.property).1
  have hF : F.PosSemidef := hE.conjTranspose_mul_mul_same U
  have hFc : (1 - F).PosSemidef := by
    simpa only [mul_sub, mul_one, sub_mul, hU, F] using hEc.conjTranspose_mul_mul_same U
  have hlo (i : ι) : 0 ≤ (F i i).re := (Complex.nonneg_iff.mp hF.diag_nonneg).1
  have hhi (i : ι) : (F i i).re ≤ 1 := by
    have hi : 0 ≤ ((1 - F) i i).re := (Complex.nonneg_iff.mp hFc.diag_nonneg).1
    simpa [Matrix.sub_apply, sub_nonneg] using hi
  have hsum : ∑ i, hD.eigenvalues i = 0 := by
    have ht : D.trace = 0 := by simp [D, Matrix.trace_sub, htρ, htσ]
    rw [hD.trace_eq_sum_eigenvalues] at ht
    simpa using congrArg Complex.re ht
  have hdiag : D = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
    change D = U * Matrix.diagonal (Complex.ofReal ∘ hD.eigenvalues) * star U
    exact hD.spectral_theorem
  have htrace : (D * E).trace.re = ∑ i, hD.eigenvalues i * (F i i).re := by
    have hcycle : (D * E).trace =
        (Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * F).trace := by
      conv_lhs => rw [hdiag, Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm]
      simp only [F, Matrix.mul_assoc]
    rw [hcycle]
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum, Complex.mul_re]
  have hcenter : (D * E).trace.re = ∑ i, hD.eigenvalues i * ((F i i).re - 1 / 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero,
      htrace]
  have hbound (i : ι) : |(F i i).re - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hlo i], by linarith [hhi i]⟩
  have hdiff : (D * E).trace.re = (ρ * E).trace.re - (σ * E).trace.re := by
    simp [D, sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [← hdiff, hcenter]
  calc
    _ ≤ ∑ i, |hD.eigenvalues i * ((F i i).re - 1 / 2)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, |hD.eigenvalues i| * (1 / 2) := by
      exact Finset.sum_le_sum fun i _ =>
        (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _))
    _ ≤ ε := by
      simpa [spectralTraceDistance, ← Finset.sum_mul, div_eq_mul_inv, hD] using hε

end Readout

section Dimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {M : ℕ}

/-- A faithful orthonormal encoding of every residue requires at least `M` levels.
Orthonormality of the indexed family already implies distinct vectors. -/
theorem modulus_le_dimension [NeZero M] (encode : ZMod M → H) (h : Orthonormal ℂ encode) :
    M ≤ Module.finrank ℂ H := by
  simpa using h.linearIndependent.fintype_card_le_finrank

/-- A faithful orthonormal encoding of the single orbit of `1` requires at least its period. -/
theorem orderOf_le_dimension (a : (ZMod M)ˣ)
    (encode : Set.range (orbitResidue a) → H) (h : Orthonormal ℂ encode) :
    orderOf a ≤ Module.finrank ℂ H := by
  let e := Equiv.ofInjective (orbitResidue a) (orbitResidue_injective a)
  simpa using (h.comp e e.injective).linearIndependent.fintype_card_le_finrank

/-- In the ideal fluid's Hilbert space from `fluid_is_quantum`, the number of levels is the
matrix index cardinality. For the full register it is at least the modulus and strictly
greater than `2^(n - 1)` for `n = ⌈log₂ M⌉` and `M > 1`. -/
theorem fluid_full_register_bound [NeZero M] {ι : Type*} [Fintype ι]
    (encode : ZMod M → EuclideanSpace ℂ ι) (h : Orthonormal ℂ encode) :
    M ≤ Fintype.card ι ∧ (1 < M → 2 ^ (Nat.clog 2 M - 1) < Fintype.card ι) := by
  have hd : M ≤ Fintype.card ι := by simpa using modulus_le_dimension encode h
  exact ⟨hd, fun hM => (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hM).trans_le hd⟩

end Dimension

end
end Unification.OrderFinding

#print axioms Unification.OrderFinding.modularMultiplication_ket
#print axioms Unification.OrderFinding.modularMultiplication_adjoint
#print axioms Unification.OrderFinding.modularMultiplication_unitary
#print axioms Unification.OrderFinding.modularMultiplication_conj_clockShiftMode
#print axioms Unification.OrderFinding.modularMultiplication_conj_weylMode
#print axioms Unification.OrderFinding.modularMultiplication_pow_orderOf
#print axioms Unification.OrderFinding.orbitResidue_injective
#print axioms Unification.OrderFinding.orbitRoot_primitive
#print axioms Unification.OrderFinding.orbitFourierVector_ne_zero
#print axioms Unification.OrderFinding.orbitFourierVector_eigen
#print axioms Unification.OrderFinding.orbitFourierVector_span
#print axioms Unification.OrderFinding.readout_stable
#print axioms Unification.OrderFinding.modulus_le_dimension
#print axioms Unification.OrderFinding.orderOf_le_dimension
#print axioms Unification.OrderFinding.fluid_full_register_bound
