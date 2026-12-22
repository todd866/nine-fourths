import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Unification.GlobalMarkov.StripFunction

/-!
# `f'(0) = F⋆ − F_{A:C|B}(ω_AB, ω_BC)` (Kim, eq. 12)

With `H = H_L ⊗ 1_C + 1_A ⊗ H_R`, the MED free energy of a consistent pair is
`F_{A:C|B} = β(Tr ω_AB H_L + Tr ω_BC H_R) − (S(ω_AB) + S(ω_BC) − S(ω_B))`
and `F⋆ = −log Z_β`. `hasDerivAt_stripFun_zero` proves that the strip function has
derivative `F⋆ − F_{A:C|B}` at `0`; `differentiable_stripFun` that it is entire.
-/

namespace Unification.GlobalMarkov

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Von Neumann entropy `S(ρ) = ∑ᵢ −λᵢ log λᵢ` of a Hermitian matrix, in nats. -/
def entropy {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hρ.eigenvalues i)

theorem trace_mlog_mul_eq_neg_entropy {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) : (mlog hρ * ρ).trace = -(entropy hρ : ℂ) := by
  rw [trace_mlog_mul_self, entropy, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.negMulLog]; push_cast; ring

/-- The trace of a product of two Hermitian matrices is real. -/
theorem trace_mul_ofReal_re {n : Type*} [Fintype n] {X Y : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : (X * Y).trace = ((X * Y).trace.re : ℂ) := by
  have h : star (X * Y).trace = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hX.eq, hY.eq, trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp h).symm

/-! ### Continuous linear versions of the lifts -/

/-- `L ↦ L ⊗ 1_C` as a continuous linear map. -/
def liftABL : Matrix (A × B) (A × B) ℂ →L[ℂ] Matrix (A × B × C) (A × B × C) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := liftAB C, map_add' := liftAB_add, map_smul' := liftAB_smul }

/-- `R ↦ 1_A ⊗ R` as a continuous linear map. -/
def liftBCL : Matrix (B × C) (B × C) ℂ →L[ℂ] Matrix (A × B × C) (A × B × C) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := liftBC A, map_add' := liftBC_add, map_smul' := liftBC_smul }

theorem liftB_add (Y Y' : Matrix B B ℂ) : liftB A C (Y + Y') = liftB A C Y + liftB A C Y' := by
  ext x y
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.2 = y.2.2 <;> simp [liftB, h1, h2]

theorem liftB_smul (c : ℂ) (Y : Matrix B B ℂ) : liftB A C (c • Y) = c • liftB A C Y := by
  ext x y
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.2 = y.2.2 <;> simp [liftB, h1, h2]

/-- `Y ↦ 1_A ⊗ Y ⊗ 1_C` as a continuous linear map. -/
def liftBL : Matrix B B ℂ →L[ℂ] Matrix (A × B × C) (A × B × C) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := liftB A C, map_add' := liftB_add, map_smul' := liftB_smul }

/-- The trace as a continuous linear map. -/
def traceL {n : Type*} [Fintype n] [DecidableEq n] : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)

namespace ConsistentPair

variable [Nonempty A] [Nonempty C] (ω : ConsistentPair A B C)
variable {H : Matrix (A × B × C) (A × B × C) ℂ} (hH : H.IsHermitian) (β : ℝ)

theorem hasDerivAt_liftB_pB (z₀ : ℂ) :
    HasDerivAt (fun z => liftB A C (ω.pB (z - 1)))
      (liftB A C (mlog ω.posB.isHermitian * ω.pB (z₀ - 1))) z₀ := by
  have h := hasDerivAt_epow_affine ω.posB.isHermitian Real.log (-1) 1 z₀
  have e : (fun z => ω.pB (z - 1)) = fun z => epow ω.posB.isHermitian Real.log (-1 + 1 * z) := by
    funext z; rw [pB, mpow]; congr 1; ring
  have e' : ω.pB (z₀ - 1) = epow ω.posB.isHermitian Real.log (-1 + 1 * z₀) := by
    rw [pB, mpow]; congr 1; ring
  have hB : HasDerivAt (fun z => ω.pB (z - 1)) (mlog ω.posB.isHermitian * ω.pB (z₀ - 1)) z₀ := by
    rw [e, e']; simpa using h
  exact (liftBL (A := A) (C := C)).hasFDerivAt.comp_hasDerivAt z₀ hB

theorem hasDerivAt_liftAB_pAB (z₀ : ℂ) :
    HasDerivAt (fun z => liftAB C (ω.pAB (1 - z)))
      (liftAB C ((-1 : ℂ) • (mlog ω.posAB.isHermitian * ω.pAB (1 - z₀)))) z₀ := by
  have h := hasDerivAt_epow_affine ω.posAB.isHermitian Real.log 1 (-1) z₀
  have e : (fun z => ω.pAB (1 - z)) = fun z => epow ω.posAB.isHermitian Real.log (1 + -1 * z) := by
    funext z; rw [pAB, mpow]; congr 1; ring
  have e' : ω.pAB (1 - z₀) = epow ω.posAB.isHermitian Real.log (1 + -1 * z₀) := by
    rw [pAB, mpow]; congr 1; ring
  have hB : HasDerivAt (fun z => ω.pAB (1 - z))
      ((-1 : ℂ) • (mlog ω.posAB.isHermitian * ω.pAB (1 - z₀))) z₀ := by
    rw [e, e']; exact h
  exact (liftABL (C := C)).hasFDerivAt.comp_hasDerivAt z₀ hB

theorem hasDerivAt_liftBC_pBC (z₀ : ℂ) :
    HasDerivAt (fun z => liftBC A (ω.pBC (1 - z)))
      (liftBC A ((-1 : ℂ) • (mlog ω.posBC.isHermitian * ω.pBC (1 - z₀)))) z₀ := by
  have h := hasDerivAt_epow_affine ω.posBC.isHermitian Real.log 1 (-1) z₀
  have e : (fun z => ω.pBC (1 - z)) = fun z => epow ω.posBC.isHermitian Real.log (1 + -1 * z) := by
    funext z; rw [pBC, mpow]; congr 1; ring
  have e' : ω.pBC (1 - z₀) = epow ω.posBC.isHermitian Real.log (1 + -1 * z₀) := by
    rw [pBC, mpow]; congr 1; ring
  have hB : HasDerivAt (fun z => ω.pBC (1 - z))
      ((-1 : ℂ) • (mlog ω.posBC.isHermitian * ω.pBC (1 - z₀))) z₀ := by
    rw [e, e']; exact h
  exact (liftBCL (A := A)).hasFDerivAt.comp_hasDerivAt z₀ hB

theorem hasDerivAt_sigmaPow (z₀ : ℂ) :
    HasDerivAt (fun z => sigmaPow hH β z)
      (egen hH (gibbsExp hH β) * sigmaPow hH β z₀) z₀ := by
  have h := hasDerivAt_epow_affine hH (gibbsExp hH β) 0 1 z₀
  simp only [zero_add, one_mul, one_smul] at h
  exact h

/-- The derivative of the strip function at any point, as a sum of four traces. -/
theorem hasDerivAt_stripFun (z₀ : ℂ) :
    HasDerivAt (ω.stripFun hH β)
      ((liftB A C (mlog ω.posB.isHermitian * ω.pB (z₀ - 1)) * liftAB C (ω.pAB (1 - z₀)) *
          sigmaPow hH β z₀ * liftBC A (ω.pBC (1 - z₀))).trace +
        (liftB A C (ω.pB (z₀ - 1)) *
          liftAB C ((-1 : ℂ) • (mlog ω.posAB.isHermitian * ω.pAB (1 - z₀))) *
          sigmaPow hH β z₀ * liftBC A (ω.pBC (1 - z₀))).trace +
        (liftB A C (ω.pB (z₀ - 1)) * liftAB C (ω.pAB (1 - z₀)) *
          (egen hH (gibbsExp hH β) * sigmaPow hH β z₀) * liftBC A (ω.pBC (1 - z₀))).trace +
        (liftB A C (ω.pB (z₀ - 1)) * liftAB C (ω.pAB (1 - z₀)) * sigmaPow hH β z₀ *
          liftBC A ((-1 : ℂ) • (mlog ω.posBC.isHermitian * ω.pBC (1 - z₀)))).trace) z₀ := by
  have hp := (((ω.hasDerivAt_liftB_pB z₀).mul (ω.hasDerivAt_liftAB_pAB z₀)).mul
    (hasDerivAt_sigmaPow hH β z₀)).mul (ω.hasDerivAt_liftBC_pBC z₀)
  have ht := (traceL (n := A × B × C)).hasFDerivAt.comp_hasDerivAt z₀ hp
  convert ht using 1
  all_goals first
    | (funext z; rfl)
    | simp only [traceL, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
        Pi.mul_apply, Matrix.add_mul, Matrix.trace_add]

theorem differentiable_stripFun : Differentiable ℂ (ω.stripFun hH β) :=
  fun z => (ω.hasDerivAt_stripFun hH β z).differentiableAt

/-- `Tr((1⊗Y⊗1)(P⊗1)(1⊗Q)) = Tr_B(Y · Tr_A P · Tr_C Q)`. -/
theorem trace_sandwich_one (Y : Matrix B B ℂ) (P : Matrix (A × B) (A × B) ℂ)
    (Q : Matrix (B × C) (B × C) ℂ) :
    (liftB A C Y * liftAB C P * liftBC A Q).trace = (Y * ptrA P * ptrC Q).trace := by
  have h := trace_sandwich Y P 1 1 Q
  rwa [liftAB_one, liftBC_one, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at h

/-- The Markov-entropy-decomposition free energy (Kim, eq. 4):
`F_{A:C|B} = β(Tr ω_AB H_L + Tr ω_BC H_R) − (S(ω_AB) + S(ω_BC) − S(ω_B))`. -/
def medFreeEnergy (HL : Matrix (A × B) (A × B) ℂ) (HR : Matrix (B × C) (B × C) ℂ) (β : ℝ) : ℝ :=
  β * ((ω.ωAB * HL).trace.re + (HR * ω.ωBC).trace.re) -
    (entropy ω.posAB.isHermitian + entropy ω.posBC.isHermitian - entropy ω.posB.isHermitian)

/-- **Eq. (12), equality.** For `H = H_L ⊗ 1 + 1 ⊗ H_R`,
`f'(0) = F⋆ − F_{A:C|B}(ω_AB, ω_BC)` with `F⋆ = −log Z_β`. -/
theorem hasDerivAt_stripFun_zero {HL : Matrix (A × B) (A × B) ℂ} {HR : Matrix (B × C) (B × C) ℂ}
    (hHL : HL.IsHermitian) (hHR : HR.IsHermitian) (hsum : H = liftAB C HL + liftBC A HR) :
    HasDerivAt (ω.stripFun hH β)
      ((-Real.log (partition hH β) - ω.medFreeEnergy HL HR β : ℝ) : ℂ) 0 := by
  convert ω.hasDerivAt_stripFun hH β 0 using 1
  simp only [sub_zero, zero_sub, sigmaPow_zero, Matrix.mul_one, pAB_one, pBC_one]
  have hB1 : ptrA ω.ωAB = ω.ωB := rfl
  have hB2 : ptrC ω.ωBC = ω.ωB := ω.ωB_eq_ptrC.symm
  -- the four terms
  have t1 : (liftB A C (mlog ω.posB.isHermitian * ω.pB (-1)) * liftAB C ω.ωAB *
      liftBC A ω.ωBC).trace = -(entropy ω.posB.isHermitian : ℂ) := by
    rw [trace_sandwich_one, hB1, hB2, Matrix.mul_assoc (mlog _), ω.pB_neg_one_mul,
      Matrix.mul_one]
    exact trace_mlog_mul_eq_neg_entropy _
  have t2 : (liftB A C (ω.pB (-1)) * liftAB C ((-1 : ℂ) • (mlog ω.posAB.isHermitian * ω.ωAB)) *
      liftBC A ω.ωBC).trace = (entropy ω.posAB.isHermitian : ℂ) := by
    rw [liftAB_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_sandwich_one, hB2,
      trace_mul_comm, ← Matrix.mul_assoc, ω.mul_pB_neg_one, Matrix.one_mul, trace_ptrA,
      trace_mlog_mul_eq_neg_entropy]
    simp
  have t4 : (liftB A C (ω.pB (-1)) * liftAB C ω.ωAB *
      liftBC A ((-1 : ℂ) • (mlog ω.posBC.isHermitian * ω.ωBC))).trace =
      (entropy ω.posBC.isHermitian : ℂ) := by
    rw [liftBC_smul, Matrix.mul_smul, trace_smul, trace_sandwich_one, hB1, ω.pB_neg_one_mul,
      Matrix.one_mul, trace_ptrC, trace_mlog_mul_eq_neg_entropy]
    simp
  have hgen : egen hH (gibbsExp hH β) =
      ((-β : ℝ) : ℂ) • H + ((-Real.log (partition hH β) : ℝ) : ℂ) • 1 := by
    rw [← egen_affine hH]
    congr 1
    funext h
    simp only [gibbsExp]; ring
  have t3 : (liftB A C (ω.pB (-1)) * liftAB C ω.ωAB * egen hH (gibbsExp hH β) *
      liftBC A ω.ωBC).trace = ((-β : ℝ) : ℂ) * ((ω.ωAB * HL).trace + (HR * ω.ωBC).trace) +
        ((-Real.log (partition hH β) : ℝ) : ℂ) := by
    have eH : (liftB A C (ω.pB (-1)) * liftAB C ω.ωAB * H * liftBC A ω.ωBC).trace =
        (ω.ωAB * HL).trace + (HR * ω.ωBC).trace := by
      have h1 : (liftB A C (ω.pB (-1)) * liftAB C ω.ωAB * liftAB C HL * liftBC A ω.ωBC).trace =
          (ω.ωAB * HL).trace := by
        rw [Matrix.mul_assoc (liftB A C _), liftAB_mul, trace_sandwich_one, hB2,
          Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ω.mul_pB_neg_one, Matrix.mul_one,
          trace_ptrA]
      have h2 : (liftB A C (ω.pB (-1)) * liftAB C ω.ωAB * liftBC A HR * liftBC A ω.ωBC).trace =
          (HR * ω.ωBC).trace := by
        rw [Matrix.mul_assoc _ (liftBC A HR), liftBC_mul, trace_sandwich_one, hB1,
          ω.pB_neg_one_mul, Matrix.one_mul, trace_ptrC]
      rw [hsum, Matrix.mul_add, Matrix.add_mul, trace_add, h1, h2]
    have e1 : (liftB A C (ω.pB (-1)) * liftAB C ω.ωAB * liftBC A ω.ωBC).trace = 1 := by
      rw [trace_sandwich_one, hB1, hB2, ω.pB_neg_one_mul, Matrix.one_mul, ω.trace_B]
    rw [hgen, Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, eH, e1,
      smul_eq_mul, smul_eq_mul, mul_one]
  rw [t1, t2, t3, t4, trace_mul_ofReal_re ω.posAB.isHermitian hHL,
    trace_mul_ofReal_re hHR ω.posBC.isHermitian, medFreeEnergy]
  push_cast
  ring

end ConsistentPair

end

end Unification.GlobalMarkov
