import Unification.GlobalMarkov.OrderedNorm
import Unification.GlobalMarkov.Spectral

/-!
# The strip function `f(z) = Tr(ω_B^{z-1} ω_AB^{1-z} σ^z ω_BC^{1-z})`

For a consistent pair of full-rank states `ω_AB`, `ω_BC` (common marginal `ω_B`) and the
Gibbs state `σ = e^{-βH}/Z`, Kim (eq. 11) sets
`ℓ_z(X) = Tr(ω_B^{z-1} ω_AB^{1-z} X ω_BC^{1-z})` and `f(z) = ℓ_z(σ^z)`.

Proved here:
* `stripFun_zero`: `f(0) = 1`;
* `norm_stripFun_half_le_one`: `|f(1/2 + it)| ≤ 1` (eq. 14);
* `norm_ell_I_mul_le`: `|ℓ_{it}(L R)| ≤ ‖L‖ ‖R‖` on ordered products (eq. 13), hence
  `norm_stripFun_I_mul_le`: `|f(it)| ≤ ‖e^{-iβtH}‖_{A:C|B}` (eq. 12, second half).
-/

namespace Unification.GlobalMarkov

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The sandwich identity behind every computation with `ℓ_z`:
`Tr((1⊗Y⊗1)(P⊗1)(L⊗1)(1⊗R)(1⊗Q)) = Tr_B(Y · Tr_A(P L) · Tr_C(R Q))`. -/
theorem trace_sandwich (Y : Matrix B B ℂ) (P L : Matrix (A × B) (A × B) ℂ)
    (R Q : Matrix (B × C) (B × C) ℂ) :
    (liftB A C Y * liftAB C P * (liftAB C L * liftBC A R) * liftBC A Q).trace =
      (Y * ptrA (P * L) * ptrC (R * Q)).trace := by
  rw [liftB_mul_liftAB, ← Matrix.mul_assoc, liftAB_mul, Matrix.mul_assoc, liftBC_mul,
    trace_liftAB_mul_liftBC, Matrix.mul_assoc (onAB A Y), ptrA_onAB_mul]

/-- A consistent pair of full-rank (positive definite) states on `AB` and `BC`:
`Tr_A ω_AB = Tr_C ω_BC`. -/
structure ConsistentPair (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] where
  /-- The state on `AB`. -/
  ωAB : Matrix (A × B) (A × B) ℂ
  /-- The state on `BC`. -/
  ωBC : Matrix (B × C) (B × C) ℂ
  posAB : ωAB.PosDef
  posBC : ωBC.PosDef
  trace_AB : ωAB.trace = 1
  consistent : ptrA ωAB = ptrC ωBC

namespace ConsistentPair

variable [Nonempty A] [Nonempty C] (ω : ConsistentPair A B C)

/-- The common marginal `ω_B`. -/
def ωB : Matrix B B ℂ := ptrA ω.ωAB

theorem posB : ω.ωB.PosDef := ptrA_posDef ω.posAB

theorem ωB_eq_ptrC : ω.ωB = ptrC ω.ωBC := ω.consistent

theorem trace_B : ω.ωB.trace = 1 := by rw [ωB, trace_ptrA, ω.trace_AB]

theorem trace_BC : ω.ωBC.trace = 1 := by rw [← trace_ptrC, ← ω.ωB_eq_ptrC, ω.trace_B]

/-- `ω_AB^z`. -/
def pAB (z : ℂ) : Matrix (A × B) (A × B) ℂ := mpow ω.posAB.isHermitian z
/-- `ω_BC^z`. -/
def pBC (z : ℂ) : Matrix (B × C) (B × C) ℂ := mpow ω.posBC.isHermitian z
/-- `ω_B^z`. -/
def pB (z : ℂ) : Matrix B B ℂ := mpow ω.posB.isHermitian z

theorem pAB_one : ω.pAB 1 = ω.ωAB := mpow_one _ ω.posAB.eigenvalues_pos
theorem pBC_one : ω.pBC 1 = ω.ωBC := mpow_one _ ω.posBC.eigenvalues_pos
theorem pB_one : ω.pB 1 = ω.ωB := mpow_one _ ω.posB.eigenvalues_pos
theorem pAB_zero : ω.pAB 0 = 1 := mpow_zero _
theorem pBC_zero : ω.pBC 0 = 1 := mpow_zero _
theorem pB_zero : ω.pB 0 = 1 := mpow_zero _
theorem pAB_mul (a b : ℂ) : ω.pAB a * ω.pAB b = ω.pAB (a + b) := mpow_mul_mpow _ a b
theorem pBC_mul (a b : ℂ) : ω.pBC a * ω.pBC b = ω.pBC (a + b) := mpow_mul_mpow _ a b
theorem pB_mul (a b : ℂ) : ω.pB a * ω.pB b = ω.pB (a + b) := mpow_mul_mpow _ a b
theorem pAB_conjTranspose (z : ℂ) : (ω.pAB z)ᴴ = ω.pAB (starRingEnd ℂ z) :=
  mpow_conjTranspose _ z
theorem pBC_conjTranspose (z : ℂ) : (ω.pBC z)ᴴ = ω.pBC (starRingEnd ℂ z) :=
  mpow_conjTranspose _ z
theorem pB_conjTranspose (z : ℂ) : (ω.pB z)ᴴ = ω.pB (starRingEnd ℂ z) :=
  mpow_conjTranspose _ z
theorem pAB_real (r : ℝ) : (ω.pAB r)ᴴ = ω.pAB r := by rw [pAB_conjTranspose, Complex.conj_ofReal]
theorem pBC_real (r : ℝ) : (ω.pBC r)ᴴ = ω.pBC r := by rw [pBC_conjTranspose, Complex.conj_ofReal]
theorem pB_real (r : ℝ) : (ω.pB r)ᴴ = ω.pB r := by rw [pB_conjTranspose, Complex.conj_ofReal]

theorem pB_half_sandwich : ω.pB (-1/2) * (ω.ωB * ω.pB (-1/2)) = 1 := by
  rw [← ω.pB_one, pB_mul, pB_mul, show (-1/2 : ℂ) + (1 + -1/2) = 0 by norm_num, pB_zero]

theorem pB_neg_one_mul : ω.pB (-1) * ω.ωB = 1 := by
  rw [← ω.pB_one, pB_mul, neg_add_cancel, pB_zero]

theorem mul_pB_neg_one : ω.ωB * ω.pB (-1) = 1 := by
  rw [← ω.pB_one, pB_mul, add_neg_cancel, pB_zero]

/-- `ℓ_z(X) = Tr(ω_B^{z-1} ω_AB^{1-z} X ω_BC^{1-z})`. -/
def ell (z : ℂ) : Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] ℂ where
  toFun X := (liftB A C (ω.pB (z - 1)) * liftAB C (ω.pAB (1 - z)) * X *
    liftBC A (ω.pBC (1 - z))).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul]; rfl

theorem ell_apply (z : ℂ) (X : Matrix (A × B × C) (A × B × C) ℂ) :
    ω.ell z X = (liftB A C (ω.pB (z - 1)) * liftAB C (ω.pAB (1 - z)) * X *
      liftBC A (ω.pBC (1 - z))).trace := rfl

/-- `ℓ_z` on an ordered product. -/
theorem ell_mul (z : ℂ) (L : Matrix (A × B) (A × B) ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    ω.ell z (liftAB C L * liftBC A R) =
      (ω.pB (z - 1) * ptrA (ω.pAB (1 - z) * L) * ptrC (R * ω.pBC (1 - z))).trace :=
  trace_sandwich _ _ _ _ _

theorem ell_one_zero : ω.ell 0 1 = 1 := by
  have h := ω.ell_mul 0 1 1
  rw [liftAB_one, liftBC_one, Matrix.one_mul] at h
  rw [h, sub_zero, zero_sub, Matrix.mul_one, Matrix.one_mul, ω.pAB_one, ω.pBC_one,
    ← ω.ωB_eq_ptrC]
  change (ω.pB (-1) * ω.ωB * ω.ωB).trace = 1
  rw [ω.pB_neg_one_mul, Matrix.one_mul, ω.trace_B]

/-! ### The contraction behind eq. (13) -/

/-- `D ↦ ω_B^{-1/2} Tr_A(ω_AB^{1/2} D)` is a Hilbert–Schmidt contraction. -/
theorem hsNorm_contraction_A (D : Matrix (A × B) (A × B) ℂ) :
    hsNorm (ω.pB (-1/2) * ptrA (ω.pAB (1/2) * D)) ≤ hsNorm D := by
  set P := ω.pB (-1/2) * ptrA (ω.pAB (1/2) * D) with hP
  set W := ω.pAB (1/2) * onAB A (ω.pB (-1/2) * P) with hW
  have hBh : (ω.pB (-1/2))ᴴ = ω.pB (-1/2) := by
    have := ω.pB_real (-1/2); push_cast at this; exact this
  have hABh : (ω.pAB (1/2))ᴴ = ω.pAB (1/2) := by
    have := ω.pAB_real (1/2); push_cast at this; exact this
  have hWh : Wᴴ = onAB A (Pᴴ * ω.pB (-1/2)) * ω.pAB (1/2) := by
    rw [hW, conjTranspose_mul, onAB_conjTranspose, conjTranspose_mul, hBh, hABh]
  -- `‖P‖₂² = Tr(Wᴴ D)`.
  have h1 : (Pᴴ * P).trace = (Wᴴ * D).trace := by
    rw [hWh, Matrix.mul_assoc, ← trace_ptrA, ptrA_onAB_mul]
    conv_lhs => rw [hP]
    rw [← Matrix.mul_assoc]
  -- `‖W‖₂² = ‖P‖₂²`.
  have h2 : (Wᴴ * W).trace = (Pᴴ * P).trace := by
    rw [hWh, hW]
    have e : onAB A (Pᴴ * ω.pB (-1/2)) * ω.pAB (1/2) * (ω.pAB (1/2) * onAB A (ω.pB (-1/2) * P)) =
        onAB A (Pᴴ * ω.pB (-1/2)) * ω.ωAB * onAB A (ω.pB (-1/2) * P) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ω.pAB (1/2)), pAB_mul,
        show (1/2 : ℂ) + 1/2 = 1 by norm_num, pAB_one, ← Matrix.mul_assoc]
    rw [e, trace_mul_comm, ← Matrix.mul_assoc, onAB_mul, trace_onAB_mul]
    change (ω.pB (-1/2) * P * (Pᴴ * ω.pB (-1/2)) * ω.ωB).trace = _
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (ω.pB (-1/2))]
    simp only [Matrix.mul_assoc]
    rw [ω.pB_half_sandwich, Matrix.mul_one, trace_mul_comm]
  have hPP : hsSq P = ‖(Wᴴ * D).trace‖ := by
    rw [← h1, trace_conjTranspose_mul_self, Complex.norm_real, Real.norm_of_nonneg (hsSq_nonneg _)]
  have hWW : hsNorm W = hsNorm P := by
    rw [hsNorm, hsNorm]
    congr 1
    have := h2
    rw [trace_conjTranspose_mul_self, trace_conjTranspose_mul_self] at this
    exact_mod_cast this
  have hle : hsNorm P ^ 2 ≤ hsNorm P * hsNorm D := by
    rw [hsNorm_sq, hPP, ← hWW, ← hsNorm_conjTranspose W]
    exact norm_trace_mul_le _ _
  rcases eq_or_lt_of_le (hsNorm_nonneg P) with h0 | hpos
  · rw [← h0]; exact hsNorm_nonneg D
  · nlinarith

/-- `D ↦ ω_B^{-1/2} Tr_C(ω_BC^{1/2} D)` is a Hilbert–Schmidt contraction. -/
theorem hsNorm_contraction_C (D : Matrix (B × C) (B × C) ℂ) :
    hsNorm (ω.pB (-1/2) * ptrC (ω.pBC (1/2) * D)) ≤ hsNorm D := by
  set P := ω.pB (-1/2) * ptrC (ω.pBC (1/2) * D) with hP
  set W := ω.pBC (1/2) * onBC C (ω.pB (-1/2) * P) with hW
  have hBh : (ω.pB (-1/2))ᴴ = ω.pB (-1/2) := by
    have := ω.pB_real (-1/2); push_cast at this; exact this
  have hBCh : (ω.pBC (1/2))ᴴ = ω.pBC (1/2) := by
    have := ω.pBC_real (1/2); push_cast at this; exact this
  have hWh : Wᴴ = onBC C (Pᴴ * ω.pB (-1/2)) * ω.pBC (1/2) := by
    rw [hW, conjTranspose_mul, onBC_conjTranspose, conjTranspose_mul, hBh, hBCh]
  have h1 : (Pᴴ * P).trace = (Wᴴ * D).trace := by
    rw [hWh, Matrix.mul_assoc, ← trace_ptrC, ptrC_onBC_mul]
    conv_lhs => rw [hP]
    rw [← Matrix.mul_assoc]
  have h2 : (Wᴴ * W).trace = (Pᴴ * P).trace := by
    rw [hWh, hW]
    have e : onBC C (Pᴴ * ω.pB (-1/2)) * ω.pBC (1/2) * (ω.pBC (1/2) * onBC C (ω.pB (-1/2) * P)) =
        onBC C (Pᴴ * ω.pB (-1/2)) * ω.ωBC * onBC C (ω.pB (-1/2) * P) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ω.pBC (1/2)), pBC_mul,
        show (1/2 : ℂ) + 1/2 = 1 by norm_num, pBC_one, ← Matrix.mul_assoc]
    rw [e, trace_mul_comm, ← Matrix.mul_assoc, onBC_mul, trace_onBC_mul, ← ω.ωB_eq_ptrC]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (ω.pB (-1/2))]
    simp only [Matrix.mul_assoc]
    rw [ω.pB_half_sandwich, Matrix.mul_one, trace_mul_comm]
  have hPP : hsSq P = ‖(Wᴴ * D).trace‖ := by
    rw [← h1, trace_conjTranspose_mul_self, Complex.norm_real, Real.norm_of_nonneg (hsSq_nonneg _)]
  have hWW : hsNorm W = hsNorm P := by
    rw [hsNorm, hsNorm]
    congr 1
    have := h2
    rw [trace_conjTranspose_mul_self, trace_conjTranspose_mul_self] at this
    exact_mod_cast this
  have hle : hsNorm P ^ 2 ≤ hsNorm P * hsNorm D := by
    rw [hsNorm_sq, hPP, ← hWW, ← hsNorm_conjTranspose W]
    exact norm_trace_mul_le _ _
  rcases eq_or_lt_of_le (hsNorm_nonneg P) with h0 | hpos
  · rw [← h0]; exact hsNorm_nonneg D
  · nlinarith

theorem conj_half_sub (t : ℝ) : starRingEnd ℂ (1/2 - I * t) + (1/2 - I * t) = 1 := by
  apply Complex.ext <;> norm_num

theorem hsNorm_pAB_half (t : ℝ) : hsNorm (ω.pAB (1/2 - I * t)) = 1 := by
  rw [hsNorm]
  have h := trace_conjTranspose_mul_self (ω.pAB (1/2 - I * t))
  rw [pAB_conjTranspose, pAB_mul, conj_half_sub, pAB_one, ω.trace_AB] at h
  have : hsSq (ω.pAB (1/2 - I * t)) = 1 := by exact_mod_cast h.symm
  rw [this, Real.sqrt_one]

theorem hsNorm_pBC_half (t : ℝ) : hsNorm (ω.pBC (1/2 - I * t)) = 1 := by
  rw [hsNorm]
  have h := trace_conjTranspose_mul_self (ω.pBC (1/2 - I * t))
  rw [pBC_conjTranspose, pBC_mul, conj_half_sub, pBC_one, ω.trace_BC] at h
  have : hsSq (ω.pBC (1/2 - I * t)) = 1 := by exact_mod_cast h.symm
  rw [this, Real.sqrt_one]

/-- **Eq. (13).** `|ℓ_{it}(L R)| ≤ ‖L‖ ‖R‖` on ordered products. -/
theorem norm_ell_I_mul_le (t : ℝ) (L : Matrix (A × B) (A × B) ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    ‖ω.ell (I * t) (liftAB C L * liftBC A R)‖ ≤ ‖L‖ * ‖R‖ := by
  rw [ell_mul]
  set D1 := ω.pAB (1/2 - I * t) * L
  set D2 := R * ω.pBC (1/2 - I * t)
  have hA : ω.pAB (1 - I * t) * L = ω.pAB (1/2) * D1 := by
    rw [← Matrix.mul_assoc, pAB_mul]; congr 2; ring
  have hC : R * ω.pBC (1 - I * t) = D2 * ω.pBC (1/2) := by
    rw [Matrix.mul_assoc, pBC_mul]; congr 2; ring
  have hB : ω.pB (I * t - 1) = ω.pB (-1/2) * ω.pB (I * t) * ω.pB (-1/2) := by
    rw [pB_mul, pB_mul]; congr 1; ring
  set P := ω.pB (-1/2) * ptrA (ω.pAB (1/2) * D1)
  set Q := ptrC (D2 * ω.pBC (1/2)) * ω.pB (-1/2)
  have hBh : (ω.pB (-1/2))ᴴ = ω.pB (-1/2) := by
    have := ω.pB_real (-1/2); push_cast at this; exact this
  have hBCh : (ω.pBC (1/2))ᴴ = ω.pBC (1/2) := by
    have := ω.pBC_real (1/2); push_cast at this; exact this
  have hQ : Qᴴ = ω.pB (-1/2) * ptrC (ω.pBC (1/2) * D2ᴴ) := by
    simp only [Q, conjTranspose_mul, ← ptrC_conjTranspose, hBh, hBCh]
  have key : (ω.pB (I * t - 1) * ptrA (ω.pAB (1 - I * t) * L) * ptrC (R * ω.pBC (1 - I * t))).trace
      = (ω.pB (I * t) * P * Q).trace := by
    rw [hA, hC, hB]
    simp only [P, Q, Matrix.mul_assoc]
    rw [trace_mul_comm (ω.pB (-1/2))]
    simp only [Matrix.mul_assoc]
  rw [key]
  have hU : (ω.pB (I * t))ᴴ * ω.pB (I * t) = 1 := by
    rw [pB_conjTranspose, pB_mul, ← ω.pB_zero]; congr 1; simp
  refine (norm_trace_mul_le _ _).trans ?_
  have hP : hsNorm (ω.pB (I * t) * P) ≤ ‖L‖ := by
    rw [hsNorm, hsSq_isometry_mul hU, ← hsNorm]
    refine (ω.hsNorm_contraction_A D1).trans ?_
    refine (hsNorm_mul_le_right _ _).trans ?_
    rw [hsNorm_pAB_half, one_mul]
  have hQ' : hsNorm Q ≤ ‖R‖ := by
    rw [← hsNorm_conjTranspose, hQ]
    refine (ω.hsNorm_contraction_C D2ᴴ).trans ?_
    rw [hsNorm_conjTranspose]
    refine (hsNorm_mul_le_left _ _).trans ?_
    rw [hsNorm_pBC_half, mul_one]
  exact mul_le_mul hP hQ' (hsNorm_nonneg _) (norm_nonneg _)

/-- `‖ℓ_{it}‖*_{A:C|B} ≤ 1`: `|ℓ_{it}(X)| ≤ ‖X‖_{A:C|B}`. -/
theorem norm_ell_I_mul_le_orderedNorm (t : ℝ) (X : Matrix (A × B × C) (A × B × C) ℂ) :
    ‖ω.ell (I * t) X‖ ≤ orderedNorm X := by
  have h := (dual_bound_iff (ω.ell (I * t)) zero_le_one).mpr
    (fun L R => by rw [one_mul]; exact ω.norm_ell_I_mul_le t L R) X
  rwa [one_mul] at h

end ConsistentPair

/-! ### The Gibbs family `σ^z` -/

section Gibbs

variable {H : Matrix (A × B × C) (A × B × C) ℂ} (hH : H.IsHermitian) (β : ℝ)

/-- `Z_β = Tr e^{-βH} = ∑ᵢ e^{-β λᵢ}`. -/
def partition : ℝ := ∑ i, Real.exp (-(β * hH.eigenvalues i))

theorem partition_pos [Nonempty A] [Nonempty B] [Nonempty C] : 0 < partition hH β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- `log σ = -βH - log Z` on eigenvalues. -/
def gibbsExp : ℝ → ℝ := fun h => -(β * h) - Real.log (partition hH β)

/-- `σ^z = exp(z log σ)` for `σ = e^{-βH}/Z`. -/
def sigmaPow (z : ℂ) : Matrix (A × B × C) (A × B × C) ℂ := epow hH (gibbsExp hH β) z

/-- `e^{-iβtH}`. -/
def evol (t : ℝ) : Matrix (A × B × C) (A × B × C) ℂ := epow hH (fun h => -(β * h)) (I * t)

theorem sigmaPow_zero : sigmaPow hH β 0 = 1 := epow_zero _ _

theorem sigmaPow_mul (a b : ℂ) : sigmaPow hH β a * sigmaPow hH β b = sigmaPow hH β (a + b) :=
  epow_mul_epow _ _ a b

theorem sigmaPow_conjTranspose (z : ℂ) :
    (sigmaPow hH β z)ᴴ = sigmaPow hH β (starRingEnd ℂ z) := epow_conjTranspose _ _ z

theorem trace_sigmaPow_one [Nonempty A] [Nonempty B] [Nonempty C] :
    (sigmaPow hH β 1).trace = 1 := by
  rw [sigmaPow, trace_epow]
  have hZ := partition_pos hH β
  have : ∀ i, cexp (1 * (gibbsExp hH β (hH.eigenvalues i) : ℂ)) =
      ((Real.exp (-(β * hH.eigenvalues i)) / partition hH β : ℝ) : ℂ) := by
    intro i
    rw [one_mul, ← Complex.ofReal_exp, gibbsExp, Real.exp_sub, Real.exp_log hZ]
  simp only [this]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, ← partition, div_self hZ.ne', Complex.ofReal_one]

/-- `σ^{it} = Z^{-it} e^{-iβtH}`. -/
theorem sigmaPow_I_mul (t : ℝ) :
    sigmaPow hH β (I * t) = cexp (-(I * t) * Real.log (partition hH β)) • evol hH β t := by
  unfold sigmaPow evol epow
  rw [← hfun_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, gibbsExp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem evol_unitary (t : ℝ) : (evol hH β t)ᴴ * evol hH β t = 1 :=
  star_epow_I_mul hH _ t

theorem evol_unitary' (t : ℝ) : evol hH β t * (evol hH β t)ᴴ = 1 :=
  epow_I_mul_star hH _ t

end Gibbs

namespace ConsistentPair

variable [Nonempty A] [Nonempty C] (ω : ConsistentPair A B C)
variable {H : Matrix (A × B × C) (A × B × C) ℂ} (hH : H.IsHermitian) (β : ℝ)

/-- **The strip function** `f(z) = ℓ_z(σ^z) = Tr(ω_B^{z-1} ω_AB^{1-z} σ^z ω_BC^{1-z})`
(Kim, eq. 11). -/
def stripFun (z : ℂ) : ℂ := ω.ell z (sigmaPow hH β z)

theorem stripFun_apply (z : ℂ) : ω.stripFun hH β z =
    (liftB A C (ω.pB (z - 1)) * liftAB C (ω.pAB (1 - z)) * sigmaPow hH β z *
      liftBC A (ω.pBC (1 - z))).trace := rfl

/-- `f(0) = 1`. -/
theorem stripFun_zero : ω.stripFun hH β 0 = 1 := by
  rw [stripFun, sigmaPow_zero, ell_one_zero]

/-- **Eq. (12), inequality.** `|f(it)| ≤ ‖e^{-iβtH}‖_{A:C|B}`. -/
theorem norm_stripFun_I_mul_le (t : ℝ) :
    ‖ω.stripFun hH β (I * t)‖ ≤ orderedNorm (evol hH β t) := by
  rw [stripFun, sigmaPow_I_mul, map_smul, smul_eq_mul, norm_mul]
  have : ‖cexp (-(I * t) * Real.log (partition hH β))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [this, one_mul]
  exact ω.norm_ell_I_mul_le_orderedNorm t _

/-- **Eq. (14).** `|f(1/2 + it)| ≤ 1`. -/
theorem norm_stripFun_half_le_one [Nonempty B] (t : ℝ) :
    ‖ω.stripFun hH β (1/2 + I * t)‖ ≤ 1 := by
  set z : ℂ := 1/2 + I * t with hz
  have hzz : starRingEnd ℂ z + z = 1 := by
    rw [hz]; apply Complex.ext <;> norm_num
  set PB := liftB A C (ω.pB (z - 1))
  set PAB := liftAB C (ω.pAB (1 - z))
  set PBC := liftBC A (ω.pBC (1 - z))
  set S := sigmaPow hH β z
  set M := PBC * PB * PAB
  have hf : ω.stripFun hH β z = (M * S).trace := by
    rw [stripFun_apply, trace_mul_comm]
    simp only [M, Matrix.mul_assoc]
    rfl
  -- `‖σ^z‖₂ = 1`.
  have hS : hsNorm S = 1 := by
    have h := trace_conjTranspose_mul_self S
    rw [sigmaPow_conjTranspose, sigmaPow_mul, hzz, trace_sigmaPow_one] at h
    rw [hsNorm, show hsSq S = 1 by exact_mod_cast h.symm, Real.sqrt_one]
  -- `‖ω_BC^{1-z} ω_B^{z-1} ω_AB^{1-z}‖₂ = 1`.
  have hM : hsNorm M = 1 := by
    have h := trace_conjTranspose_mul_self M
    have hu : starRingEnd ℂ (1 - z) + (1 - z) = 1 := by
      rw [map_sub, map_one]; linear_combination (-1 : ℂ) * hzz
    have hu' : (1 - z) + starRingEnd ℂ (1 - z) = 1 := by rw [add_comm, hu]
    have hv : (1 : ℂ) + (starRingEnd ℂ (z - 1) + 1 + (z - 1)) = 1 := by
      rw [map_sub, map_one]; linear_combination hzz
    have e : (Mᴴ * M).trace = 1 := by
      simp only [M, PB, PAB, PBC, conjTranspose_mul, liftAB_conjTranspose, liftB_conjTranspose,
        liftBC_conjTranspose, pAB_conjTranspose, pB_conjTranspose, pBC_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (liftBC A _) (liftBC A _), liftBC_mul, pBC_mul, hu, pBC_one,
        trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [liftAB_mul, pAB_mul, hu', pAB_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        liftB_mul_liftBC, liftBC_mul_liftB, trace_liftBC_mul_liftAB]
      change (ω.ωB * ptrC (onBC C (ω.pB (starRingEnd ℂ (z - 1))) * ω.ωBC *
        onBC C (ω.pB (z - 1)))).trace = 1
      rw [ptrC_mul_onBC, ptrC_onBC_mul, ← ω.ωB_eq_ptrC, ← ω.pB_one, pB_mul, pB_mul, pB_mul,
        hv, pB_one, ω.trace_B]
    rw [e] at h
    rw [hsNorm, show hsSq M = 1 by exact_mod_cast h.symm, Real.sqrt_one]
  rw [hf]
  refine (norm_trace_mul_le M S).trans ?_
  rw [hS, hM, one_mul]

end ConsistentPair

end

end Unification.GlobalMarkov
