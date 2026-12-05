import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Low-pass energy on a finite cyclic grid

The discrete Fourier transform uses counting measure and negative exponents.
The squared norm on grid fields is the sum of their squared amplitudes.
Mathlib's `ZMod.dft` and `ZMod.invDFT_apply` supply the cyclic transform
and its inverse. This module gives the finite-grid Parseval identity, the
self-adjoint cutoff projection, and the retained energy and its derivative.
-/

namespace Unification.LowPassEnergy

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

variable {N : ℕ} [NeZero N]

private theorem conj_stdAddChar_neg (j : ZMod N) :
    conj (ZMod.stdAddChar (-j)) = ZMod.stdAddChar j := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv, inv_inv]

private theorem dft_inner_sum (f g : ZMod N → ℂ) :
    (∑ k, conj (ZMod.dft f k) * ZMod.dft g k) = (N : ℂ) * ∑ x, conj (f x) * g x := by
  have invert (x : ZMod N) :
      (∑ k, ZMod.stdAddChar (x * k) * ZMod.dft g k) = (N : ℂ) * g x := by
    have h := ZMod.invDFT_apply (ZMod.dft g) x
    rw [LinearEquiv.symm_apply_apply, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (NeZero.ne (N : ℂ)), one_mul]
    simp only [smul_eq_mul, mul_comm x]
  calc
    (∑ k, conj (ZMod.dft f k) * ZMod.dft g k) =
        ∑ k, ∑ x, conj (f x) * (ZMod.stdAddChar (x * k) * ZMod.dft g k) := by
          simp only [ZMod.dft_apply f, smul_eq_mul, map_sum, map_mul, conj_stdAddChar_neg,
            sum_mul]
          exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ac_rfl
    _ = ∑ x, conj (f x) * ((N : ℂ) * g x) := by
      rw [sum_comm]
      simp only [← mul_sum, invert]
    _ = (N : ℂ) * ∑ x, conj (f x) * g x := by
      simp only [mul_sum, mul_left_comm]

/-- Parseval for the unnormalized DFT on a nonempty cyclic grid. -/
theorem parseval (f : ZMod N → ℂ) :
    (∑ x, ‖f x‖ ^ 2) = (N : ℝ)⁻¹ * ∑ k, ‖ZMod.dft f k‖ ^ 2 := by
  have h := congrArg Complex.re (dft_inner_sum f f)
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (NeZero.ne (N : ℝ)), one_mul]

/-- Complex fields on the cyclic grid, with the counting-measure Euclidean norm. -/
abbrev Grid (N : ℕ) [NeZero N] := EuclideanSpace ℂ (ZMod N)

/-- The unsigned cyclic frequency, equal to `min k.val (N - k.val)` by
`ZMod.valMinAbs_natAbs_eq_min`. -/
def wavenumber (k : ZMod N) : ℕ := k.valMinAbs.natAbs

private noncomputable def gridFourier : Grid N ≃ₗ[ℂ] (ZMod N → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (ZMod N → ℂ)).trans ZMod.dft

private noncomputable def modeMask (K : ℕ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) :=
  LinearMap.pi fun k => if wavenumber k ≤ K then LinearMap.proj k else 0

/-- Transform to Fourier coordinates, retain modes through `K`, and transform back. -/
noncomputable def lowPass (K : ℕ) : Grid N →L[ℂ] Grid N :=
  (gridFourier.symm.toLinearMap.comp ((modeMask K).comp
    gridFourier.toLinearMap)).toContinuousLinearMap

/-- The low-pass projection keeps exactly the coefficients through the cutoff. -/
theorem dft_lowPass (K : ℕ) (f : Grid N) (k : ZMod N) :
    ZMod.dft (lowPass K f).ofLp k =
      if wavenumber k ≤ K then ZMod.dft f.ofLp k else 0 := by
  change gridFourier (gridFourier.symm (modeMask K (gridFourier f))) k = _
  rw [LinearEquiv.apply_symm_apply]
  simp only [modeMask, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- A second application of the low-pass projection leaves the retained field unchanged. -/
theorem lowPass_idempotent (K : ℕ) (f : Grid N) : lowPass K (lowPass K f) = lowPass K f := by
  apply gridFourier.injective
  funext k
  change ZMod.dft (lowPass K (lowPass K f)).ofLp k = ZMod.dft (lowPass K f).ofLp k
  simp only [dft_lowPass]
  split_ifs <;> rfl

private theorem lowPass_inner (K : ℕ) (f g : Grid N) :
    ⟪lowPass K f, g⟫_ℂ = ⟪f, lowPass K g⟫_ℂ := by
  apply mul_left_cancel₀ (NeZero.ne (N : ℂ))
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  simp_rw [mul_comm _ (conj _)]
  rw [← dft_inner_sum, ← dft_inner_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [dft_lowPass]
  split_ifs <;> simp

/-- The low-pass projection is self-adjoint for the counting-measure inner product. -/
theorem lowPass_selfAdjoint (K : ℕ) : IsSelfAdjoint (lowPass (N := N) K) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (lowPass_inner K)

/-- The cumulative energy through the cutoff, in counting-measure normalization. -/
noncomputable def energy (K : ℕ) (f : Grid N) : ℝ := ‖lowPass K f‖ ^ 2

/-- The cumulative energy is the Parseval sum over the retained Fourier coefficients. -/
theorem energy_eq_sum (K : ℕ) (f : Grid N) :
    energy K f = (N : ℝ)⁻¹ * ∑ k ∈ univ.filter (fun k : ZMod N => wavenumber k ≤ K),
      ‖ZMod.dft f.ofLp k‖ ^ 2 := by
  unfold energy
  rw [EuclideanSpace.norm_sq_eq, parseval]
  simp only [sum_filter]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  change ‖ZMod.dft (lowPass K f).ofLp k‖ ^ 2 = _
  rw [dft_lowPass]
  split_ifs <;> simp

/-- Raising the cutoff can only increase the energy retained. -/
theorem energy_monotone (f : Grid N) : Monotone (fun K => energy K f) := by
  intro K L hKL
  change energy K f ≤ energy L f
  rw [energy_eq_sum, energy_eq_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ =>
    sq_nonneg ‖ZMod.dft f.ofLp k‖) (by positivity)
  intro k hk
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact hk.trans hKL

/-- At or above the largest cyclic wavenumber, all of the grid energy is retained. -/
theorem energy_eq_total {K : ℕ} (hK : N / 2 ≤ K) (f : Grid N) :
    energy K f = ‖f‖ ^ 2 := by
  have h : lowPass K f = f := by
    apply gridFourier.injective
    funext k
    change ZMod.dft (lowPass K f).ofLp k = ZMod.dft f.ofLp k
    have hk : wavenumber k ≤ K := (ZMod.natAbs_valMinAbs_le k).trans hK
    simp [dft_lowPass, hk]
  simp [energy, h]

/-- Define outward flux through the cutoff as the negative time derivative of the retained
energy. -/
noncomputable def flux (K : ℕ) (f : ℝ → Grid N) (t : ℝ) : ℝ :=
  -deriv (fun s => energy K (f s)) t

/-- Along a differentiable field, the rate of change of the retained energy pairs the projected
field with the full time derivative. -/
theorem flux_is_energy_change (K : ℕ) {f : ℝ → Grid N} {f' : Grid N} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => energy K (f s)) (2 * (⟪lowPass K (f t), f'⟫_ℂ).re) t := by
  have hProjected : HasDerivAt (fun s => lowPass K (f s)) (lowPass K f') t := by
    have h := ((lowPass (N := N) K).restrictScalars ℝ).hasFDerivAt (x := f t)
    simpa only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def] using
      h.comp_hasDerivAt t hf
  let := InnerProductSpace.rclikeToReal ℂ (Grid N)
  simpa only [energy, real_inner_eq_re_inner ℂ, RCLike.re_eq_complex_re,
    ← lowPass_inner K (lowPass K (f t)) f', lowPass_idempotent] using hProjected.norm_sq

/-- Positive outward flux corresponds to a decrease of the retained energy. -/
theorem flux_eq_neg_two_re_inner (K : ℕ) {f : ℝ → Grid N} {f' : Grid N} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    flux K f t = -(2 * (⟪lowPass K (f t), f'⟫_ℂ).re) := by
  rw [flux, (flux_is_energy_change K hf).deriv]

end Unification.LowPassEnergy

#print axioms Unification.LowPassEnergy.parseval
#print axioms Unification.LowPassEnergy.dft_lowPass
#print axioms Unification.LowPassEnergy.lowPass_idempotent
#print axioms Unification.LowPassEnergy.lowPass_selfAdjoint
#print axioms Unification.LowPassEnergy.energy_eq_sum
#print axioms Unification.LowPassEnergy.energy_monotone
#print axioms Unification.LowPassEnergy.energy_eq_total
#print axioms Unification.LowPassEnergy.flux_is_energy_change
#print axioms Unification.LowPassEnergy.flux_eq_neg_two_re_inner
