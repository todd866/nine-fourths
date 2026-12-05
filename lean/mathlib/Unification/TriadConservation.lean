import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Energy transfers on a finite cyclic grid

The centred difference is skew-adjoint for counting measure. In the Burgers energy
balance, it makes the pairing of `u²` with `D u` cancel the pairing of `u` with `D (u²)`.

Mathlib's `ZMod.dft_dft` gives the counting-measure Parseval identity used here.
The split nonlinearity has zero total mode transfer. At times when the field satisfies
the split Burgers equation, the derivative of energy in a band equals incoming flux
minus outgoing flux. Both the zero cutoff and cutoffs retaining all modes have zero flux.
-/

namespace Unification.TriadConservation

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

variable {N : ℕ} [NeZero N]

/-- Real fields on the periodic grid, with the counting-measure inner product. -/
abbrev Grid (N : ℕ) [NeZero N] := EuclideanSpace ℝ (ZMod N)

/-- The centred difference with periodic indexing and unit grid spacing. -/
noncomputable def D (u : Grid N) : Grid N :=
  WithLp.toLp 2 fun x => (u (x + 1) - u (x - 1)) / 2

/-- The split form of the Burgers advective nonlinearity. -/
noncomputable def nonlinear (u : Grid N) : Grid N :=
  WithLp.toLp 2 fun x => (1 / 3) * (u x * D u x + D (WithLp.toLp 2 fun y => u y ^ 2) x)

private theorem shift_pairing (u v : Grid N) (a : ZMod N) :
    (∑ x, u x * v (x + a)) = ∑ x, u (x - a) * v x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => by simp

/-- The centred difference is skew-adjoint for the real grid inner product. -/
theorem D_skew (u v : Grid N) : ⟪u, D v⟫_ℝ = -⟪D u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  change (∑ x, u x * ((v (x + 1) - v (x - 1)) / 2)) =
    -(∑ x, ((u (x + 1) - u (x - 1)) / 2) * v x)
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, mul_sub, sub_mul]
  rw [← sum_div, ← sum_div, sum_sub_distrib, sum_sub_distrib,
    shift_pairing u v 1]
  have h := shift_pairing u v (-1)
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h
  rw [h]
  ring

/-- The two advective terms cancel in the total energy pairing. -/
theorem nonlinear_conserves_energy (u : Grid N) : ⟪u, nonlinear u⟫_ℝ = 0 := by
  let squared : Grid N := WithLp.toLp 2 fun x => u x ^ 2
  have h := D_skew u squared
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial] at h
  calc
    ⟪u, nonlinear u⟫_ℝ =
        (1 / 3) * ((∑ x, D u x * squared x) + ∑ x, u x * D squared x) := by
      rw [← sum_add_distrib, mul_sum]
      simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, nonlinear]
      refine sum_congr rfl fun x _ => ?_
      change u x * ((1 / 3) * (u x * D u x + D squared x)) =
        (1 / 3) * (D u x * u x ^ 2 + u x * D squared x)
      ring
    _ = 0 := by rw [h, add_neg_cancel, mul_zero]

/-- The split advective term has zero spatial sum. -/
theorem sum_nonlinear_eq_zero (u : Grid N) : ∑ x, nonlinear u x = 0 := by
  let constant : Grid N := WithLp.toLp 2 fun _ => 1
  let squared : Grid N := WithLp.toLp 2 fun x => u x ^ 2
  have hConstant : D constant = 0 := by
    ext x
    change ((1 : ℝ) - 1) / 2 = 0
    simp
  have hSquare : ⟪constant, D squared⟫_ℝ = 0 := by
    rw [D_skew, hConstant, inner_zero_left, neg_zero]
  have hSelf := D_skew u u
  rw [real_inner_comm u (D u)] at hSelf
  have hAdvect : ⟪u, D u⟫_ℝ = 0 := by linarith
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial] at hSquare hAdvect
  change (∑ x, (1 : ℝ) * D squared x) = 0 at hSquare
  simp only [one_mul] at hSquare
  change (∑ x, (1 / 3 : ℝ) * (u x * D u x + D squared x)) = 0
  rw [← mul_sum, sum_add_distrib, hAdvect, hSquare]
  simp

private noncomputable def complexify : Grid N →ₗ[ℝ] (ZMod N → ℂ) :=
  LinearMap.pi fun x =>
    Complex.ofRealCLM.toLinearMap.comp (PiLp.projₗ 2 (fun _ : ZMod N => ℝ) x)

/-- The unnormalized Fourier coefficient of a real field at mode `k`. -/
noncomputable def fourier (k : ZMod N) : Grid N →L[ℝ] ℂ :=
  ((LinearMap.proj k).comp ((ZMod.dft.toLinearMap.restrictScalars ℝ).comp
    complexify)).toContinuousLinearMap

private theorem fourier_apply (k : ZMod N) (u : Grid N) :
    fourier k u = ZMod.dft (fun x : ZMod N => (u x : ℂ)) k := rfl

private theorem fourier_inner (u v : Grid N) :
    (∑ k, ⟪fourier k u, fourier k v⟫_ℝ) = (N : ℝ) * ⟪u, v⟫_ℝ := by
  have hConj (k : ZMod N) :
      conj (fourier k u) = ∑ x, (u x : ℂ) * ZMod.stdAddChar (x * k) := by
    rw [fourier_apply, ZMod.dft_apply, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, map_mul, Complex.conj_ofReal, mul_comm]
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
      AddChar.map_neg_eq_inv, inv_inv]
  have hInverse (x : ZMod N) :
      (∑ k, ZMod.stdAddChar (x * k) * fourier k v) = (N : ℂ) * (v x : ℂ) := by
    have h := congrFun (ZMod.dft_dft (fun y : ZMod N => (v y : ℂ))) (-x)
    simpa only [ZMod.dft_apply (ZMod.dft _), mul_neg, neg_neg, smul_eq_mul,
      mul_comm _ x, fourier_apply] using h
  have hComplex :
      (∑ k, conj (fourier k u) * fourier k v) = (N : ℂ) * ∑ x, (u x : ℂ) * (v x : ℂ) := by
    calc
      (∑ k, conj (fourier k u) * fourier k v) =
          ∑ k, ∑ x, (u x : ℂ) * (ZMod.stdAddChar (x * k) * fourier k v) := by
        simp only [hConj, sum_mul, mul_assoc]
      _ = ∑ x, (u x : ℂ) * ((N : ℂ) * (v x : ℂ)) := by
        rw [sum_comm]
        simp only [← mul_sum, hInverse]
      _ = (N : ℂ) * ∑ x, (u x : ℂ) * (v x : ℂ) := by
        simp only [mul_sum, mul_left_comm]
  simpa only [Complex.re_sum, Complex.natCast_re, Complex.natCast_im, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.mul_re (N : ℂ), zero_mul, sub_zero, Complex.inner, mul_comm,
    PiLp.inner_apply, RCLike.inner_apply', conj_trivial] using congrArg Complex.re hComplex

/-- The unsigned frequency on the cyclic grid, measured from the zero mode. -/
def wavenumber (k : ZMod N) : ℕ := k.valMinAbs.natAbs

/-- The modes retained by the sharp cutoff at wavenumber `K`. -/
def modesThrough (N : ℕ) [NeZero N] (K : ℕ) : Finset (ZMod N) :=
  univ.filter fun k => wavenumber k ≤ K

private theorem modesThrough_eq_univ {K : ℕ} (hK : N / 2 ≤ K) : modesThrough N K = univ :=
  filter_true_of_mem fun k _ => (ZMod.natAbs_valMinAbs_le k).trans hK

/-- Energy in one Fourier mode with the counting-measure normalization. -/
noncomputable def modeEnergy (k : ZMod N) (u : Grid N) : ℝ :=
  (N : ℝ)⁻¹ * ‖fourier k u‖ ^ 2

/-- The sum of mode energies retained by the sharp wavenumber cutoff. -/
noncomputable def energy (K : ℕ) (u : Grid N) : ℝ :=
  ∑ k ∈ modesThrough N K, modeEnergy k u

/-- A cutoff at or above the maximal wavenumber retains all of the grid energy. -/
theorem energy_eq_total {K : ℕ} (hK : N / 2 ≤ K) (u : Grid N) :
    energy K u = ‖u‖ ^ 2 := by
  unfold energy modeEnergy
  rw [modesThrough_eq_univ hK, ← mul_sum]
  simp_rw [← real_inner_self_eq_norm_sq, fourier_inner, ← mul_assoc,
    inv_mul_cancel₀ (NeZero.ne (N : ℝ)), one_mul]

/-- The outward flux is the negative derivative of the retained energy. -/
noncomputable def flux (K : ℕ) (u : ℝ → Grid N) (t : ℝ) : ℝ :=
  -deriv (fun s => energy K (u s)) t

/-- The contribution of Burgers advection to the energy rate of a single mode. -/
noncomputable def transfer (k : ZMod N) (u : Grid N) : ℝ :=
  (N : ℝ)⁻¹ * (2 * ⟪fourier k u, fourier k (-nonlinear u)⟫_ℝ)

/-- The time derivative of the grid field at `t` obeys the split Burgers equation. -/
def IsBurgersAt (u : ℝ → Grid N) (t : ℝ) : Prop :=
  HasDerivAt u (-nonlinear (u t)) t

private theorem hasDerivAt_energy (K : ℕ) {u : ℝ → Grid N} {t : ℝ}
    (hu : IsBurgersAt u t) :
    HasDerivAt (fun s => energy K (u s)) (∑ k ∈ modesThrough N K, transfer k (u t)) t := by
  apply HasDerivAt.fun_sum
  intro k _
  have hk := (fourier k).hasFDerivAt (x := u t)
  have hMode := hk.comp_hasDerivAt t (show HasDerivAt u (-nonlinear (u t)) t from hu)
  exact hMode.norm_sq.const_mul (N : ℝ)⁻¹

/-- Outward flux is the negative of the transfers into the retained modes. -/
theorem flux_eq_neg_sum_transfer (K : ℕ) {u : ℝ → Grid N} {t : ℝ} (hu : IsBurgersAt u t) :
    flux K u t = -(∑ k ∈ modesThrough N K, transfer k (u t)) := by
  rw [flux, (hasDerivAt_energy K hu).deriv]

/-- Summing the transfers over all modes gives zero for every grid field. -/
theorem sum_transfers_zero (u : Grid N) : ∑ k, transfer k u = 0 := by
  simp only [transfer, ← mul_sum, fourier_inner, inner_neg_right,
    nonlinear_conserves_energy, neg_zero, mul_zero]

/-- The full retained energy has zero outward flux under Burgers advection. -/
theorem total_flux_zero {K : ℕ} (hK : N / 2 ≤ K) {u : ℝ → Grid N} {t : ℝ}
    (hu : IsBurgersAt u t) : flux K u t = 0 := by
  rw [flux_eq_neg_sum_transfer K hu, modesThrough_eq_univ hK, sum_transfers_zero, neg_zero]

/-- The constant mode receives zero energy transfer because advection preserves the mean. -/
theorem transfer_zero_mode (u : Grid N) : transfer 0 u = 0 := by
  have h : fourier 0 (nonlinear u) = 0 := by
    rw [fourier_apply, ZMod.dft_apply_zero, ← Complex.ofReal_sum, sum_nonlinear_eq_zero]
    simp
  rw [transfer, map_neg, h, neg_zero, inner_zero_right, mul_zero, mul_zero]

/-- The cutoff at zero retains just the constant mode, so its outward flux vanishes. -/
theorem flux_zero_at_zero {u : ℝ → Grid N} {t : ℝ} (hu : IsBurgersAt u t) :
    flux 0 u t = 0 := by
  have hZero : modesThrough N 0 = {0} := by
    ext k
    simp [modesThrough, wavenumber, ZMod.valMinAbs_eq_zero]
  rw [flux_eq_neg_sum_transfer 0 hu, hZero, sum_singleton, transfer_zero_mode, neg_zero]

/-- Energy in the band of wavenumbers strictly above `K₁` and at most `K₂`. -/
noncomputable def bandEnergy (K₁ K₂ : ℕ) (u : Grid N) : ℝ :=
  ∑ k ∈ univ.filter (fun k => K₁ < wavenumber k ∧ wavenumber k ≤ K₂), modeEnergy k u

private theorem bandEnergy_eq_sub {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (u : Grid N) :
    bandEnergy K₁ K₂ u = energy K₂ u - energy K₁ u := by
  have hLow : (modesThrough N K₂).filter (fun k => wavenumber k ≤ K₁) = modesThrough N K₁ := by
    ext k
    simp only [modesThrough, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hk => ⟨hk.trans hK, hk⟩⟩
  have hBand : (modesThrough N K₂).filter (fun k => ¬ wavenumber k ≤ K₁) =
      univ.filter (fun k => K₁ < wavenumber k ∧ wavenumber k ≤ K₂) := by
    ext k
    simp [modesThrough, and_comm]
  have hSplit := sum_filter_add_sum_filter_not (modesThrough N K₂)
    (fun k => wavenumber k ≤ K₁) (fun k => modeEnergy k u)
  rw [hLow, hBand] at hSplit
  exact eq_sub_of_add_eq' hSplit

/-- The instantaneous band energy change equals incoming flux minus outgoing flux. -/
theorem flux_telescopes {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {u : ℝ → Grid N} {t : ℝ}
    (hu : IsBurgersAt u t) :
    HasDerivAt (fun s => bandEnergy K₁ K₂ (u s)) (flux K₁ u t - flux K₂ u t) t := by
  have hRate (K : ℕ) : HasDerivAt (fun s => energy K (u s)) (-flux K u t) t := by
    have h := hasDerivAt_energy K hu
    simpa only [flux, neg_neg, h.deriv] using h
  simpa only [bandEnergy_eq_sub hK, neg_sub_neg] using (hRate K₂).fun_sub (hRate K₁)

end Unification.TriadConservation

#print axioms Unification.TriadConservation.D_skew
#print axioms Unification.TriadConservation.nonlinear_conserves_energy
#print axioms Unification.TriadConservation.sum_nonlinear_eq_zero
#print axioms Unification.TriadConservation.energy_eq_total
#print axioms Unification.TriadConservation.flux_eq_neg_sum_transfer
#print axioms Unification.TriadConservation.sum_transfers_zero
#print axioms Unification.TriadConservation.total_flux_zero
#print axioms Unification.TriadConservation.transfer_zero_mode
#print axioms Unification.TriadConservation.flux_zero_at_zero
#print axioms Unification.TriadConservation.flux_telescopes
