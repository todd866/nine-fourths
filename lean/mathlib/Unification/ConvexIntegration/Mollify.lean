import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Mollification on Euclidean space

Bridges:
* Constantin, E and Titi, *Onsager's conjecture on the energy conservation for solutions of
  Euler's equation*, Comm. Math. Phys. 165 (1994). The commutator estimate is theirs.
* De Lellis and Székelyhidi, *Dissipative continuous Euler flows*, Invent. Math. 193 (2013),
  doi 10.1007/s00222-012-0429-9. Mollification at scale `ℓ` is the first step of their scheme.
* Isett, arXiv:1608.08301, and Buckmaster–De Lellis–Székelyhidi–Vicol, arXiv:1701.08678, use the
  same estimate above the Onsager exponent. Bruè–De Lellis, arXiv:2207.06301, use it for the
  forced Navier–Stokes problem.

On `EuclideanSpace ℝ (Fin d)` with Lebesgue measure, a standard mollifier is a nonnegative
continuous compactly supported kernel of integral one. Smoothness is not used. For `0 < ℓ` the
rescaled kernel is `φ_ℓ(x) = ℓ^{-d} φ(x / ℓ)`. If `0 < α` and `f` is `α`-Hölder, then

* `‖(φ_ℓ ⋆ f)(x) − f(x)‖ ≤ (∫ φ(y) ‖y‖^α dy) ℓ^α [f]_α`,
* `‖(φ_ℓ ⋆ (fg))(x) − (φ_ℓ ⋆ f)(x) (φ_ℓ ⋆ g)(x)‖ ≤ (M_{2α} + M_α^2) ℓ^{2α} [f]_α [g]_α`,

where `M_β = ∫ φ(y) ‖y‖^β dy` and `[f]_α` is Mathlib's `nnHolderNorm`. Both bounds are uniform
in `x`, so they are `L^∞` estimates. The exponent restriction `0 < α` is the one extra
hypothesis: Hölder continuity of exponent zero does not give a continuous representative, and
the convolution identity needs one. Convolution is Mathlib's `MeasureTheory.convolution`.
-/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric
open scoped Convolution NNReal

namespace Unification.ConvexIntegration.Mollify

/-- Euclidean `ℝ^d`, with the Euclidean norm and Lebesgue measure. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A standard mollifier kernel on `ℝ^d`.

This is the kernel of Constantin–E–Titi (Comm. Math. Phys. 165, 1994) and of
De Lellis–Székelyhidi (Invent. Math. 193, 2013, §2): nonnegative, integral one, and supported
in a fixed ball. Continuity and compact support are enough for the two Hölder estimates;
smoothness is not required. -/
structure StandardMollifier (d : ℕ) where
  toFun : Rd d → ℝ
  cont : Continuous toFun
  compact : HasCompactSupport toFun
  nonneg : ∀ x, 0 ≤ toFun x
  integral_one : ∫ x, toFun x = 1

instance (d : ℕ) : CoeFun (StandardMollifier d) (fun _ => Rd d → ℝ) where
  coe φ := φ.toFun

variable {d : ℕ}

/-- The rescaled kernel `φ_ℓ(x) = ℓ^{-d} φ(ℓ⁻¹ • x)`. -/
def mollifierScale (ℓ : ℝ) (φ : Rd d → ℝ) : Rd d → ℝ :=
  fun x => ℓ⁻¹ ^ d * φ (ℓ⁻¹ • x)

/-- The moment `∫ φ(x) ‖x‖^α`, the constant in the mollification estimates. -/
def holderMoment (φ : Rd d → ℝ) (α : ℝ≥0) : ℝ :=
  ∫ x, φ x * ‖x‖ ^ (α : ℝ)

lemma continuous_mollifierScale {φ : Rd d → ℝ} (hφ : Continuous φ) (ℓ : ℝ) :
    Continuous (mollifierScale ℓ φ) := by
  unfold mollifierScale
  exact continuous_const.mul (hφ.comp (continuous_const_smul _))

lemma hasCompactSupport_mollifierScale {φ : Rd d → ℝ} (hφ : HasCompactSupport φ) {ℓ : ℝ}
    (hℓ : ℓ ≠ 0) : HasCompactSupport (mollifierScale ℓ φ) := by
  have hsc : HasCompactSupport fun x => φ (ℓ⁻¹ • x) := hφ.comp_smul (inv_ne_zero hℓ)
  have hprod : mollifierScale ℓ φ = (fun _ : Rd d => ℓ⁻¹ ^ d) * fun x => φ (ℓ⁻¹ • x) := by
    ext x; rfl
  rw [hprod]
  exact hsc.mul_left

lemma mollifierScale_nonneg {φ : Rd d → ℝ} (hφ : ∀ x, 0 ≤ φ x) {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Rd d) :
    0 ≤ mollifierScale ℓ φ x := by
  unfold mollifierScale
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hℓ.le) _) (hφ _)

lemma integral_mollifierScale (φ : Rd d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x, mollifierScale ℓ φ x = ∫ x, φ x := by
  unfold mollifierScale
  rw [integral_const_mul]
  have hcv :=
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Rd d)) φ hℓ.le
  rw [finrank_euclideanSpace_fin] at hcv
  rw [hcv, smul_eq_mul, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hℓ.ne'), one_mul]

lemma integral_mollifierScale_norm_rpow (φ : Rd d → ℝ) (α : ℝ≥0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x, mollifierScale ℓ φ x * ‖x‖ ^ (α : ℝ) =
      ℓ ^ (α : ℝ) * ∫ x, φ x * ‖x‖ ^ (α : ℝ) := by
  unfold mollifierScale
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  let g : Rd d → ℝ := fun x => φ (ℓ⁻¹ • x) * ‖x‖ ^ (α : ℝ)
  have hsmul :=
    Measure.integral_comp_smul_of_nonneg (volume : Measure (Rd d)) g ℓ (hR := hℓ.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
  have hmul : ∫ x, g x = ℓ ^ d * ∫ s, g (ℓ • s) := by
    have key := congrArg (fun t : ℝ => ℓ ^ d * t) hsmul
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hℓ.ne'), one_mul] at key
    exact key.symm
  rw [hmul]
  have hgnorm : ∀ s, g (ℓ • s) = φ s * (ℓ ^ (α : ℝ) * ‖s‖ ^ (α : ℝ)) := by
    intro s
    simp only [g, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
    rw [norm_smul_of_nonneg hℓ.le, Real.mul_rpow hℓ.le (norm_nonneg _)]
  simp_rw [hgnorm]
  have hcomm : ∀ s, φ s * (ℓ ^ (α : ℝ) * ‖s‖ ^ (α : ℝ)) =
      ℓ ^ (α : ℝ) * (φ s * ‖s‖ ^ (α : ℝ)) := fun s => by ring
  simp_rw [hcomm, integral_const_mul]
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero d hℓ.ne'), one_mul]

/-- Mollification `(φ_ℓ ⋆ f)(x) = ∫ φ_ℓ(t) • f(x − t) dt`, Mathlib's `convolution`. -/
def mollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : StandardMollifier d) (ℓ : ℝ) (f : Rd d → F) : Rd d → F :=
  convolution (mollifierScale ℓ (⇑φ)) f (lsmul ℝ ℝ)

private lemma integrable_psi_mul {ψ u : Rd d → ℝ} (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hu : Continuous u) : Integrable (ψ * u) :=
  (hψc.mul hu).integrable_of_hasCompactSupport hψs.mul_right

private lemma integrable_psi_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : Rd d → ℝ} {u : Rd d → F} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hu : Continuous u) : Integrable (ψ • u) :=
  (hψc.smul hu).integrable_of_hasCompactSupport hψs.smul_right

private lemma holder_increment_norm {F : Type*} [NormedAddCommGroup F] {α C : ℝ≥0}
    {f : Rd d → F} (hf : HolderWith C α f) (x t : Rd d) :
    ‖f (x - t) - f x‖ ≤ (C : ℝ) * ‖t‖ ^ (α : ℝ) := by
  rw [← dist_eq_norm]
  have hsub : (x - t) - x = -t := by abel
  have hdist : dist (x - t) x = ‖t‖ := by rw [dist_eq_norm, hsub, norm_neg]
  simpa [hdist] using hf.dist_le (x - t) x

private lemma norm_rpow_two {α : ℝ≥0} (hα : 0 < α) (t : Rd d) :
    ‖t‖ ^ (α : ℝ) * ‖t‖ ^ (α : ℝ) = ‖t‖ ^ ((2 * α : ℝ≥0) : ℝ) := by
  have hsum : (α : ℝ) + (α : ℝ) = ((2 * α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_two, two_mul]
  rcases eq_or_ne ‖t‖ 0 with ht | ht
  · rw [ht, ← hsum]
    have hαr : 0 < (α : ℝ) := by exact_mod_cast hα
    simp [Real.zero_rpow hαr.ne', Real.zero_rpow (add_pos hαr hαr).ne']
  · have hpos : 0 < ‖t‖ := lt_of_le_of_ne (norm_nonneg _) ht.symm
    rw [← hsum, Real.rpow_add hpos]

private lemma scale_moment (φ : Rd d → ℝ) (α : ℝ≥0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    holderMoment (mollifierScale ℓ φ) α = ℓ ^ (α : ℝ) * holderMoment φ α := by
  simpa [holderMoment] using integral_mollifierScale_norm_rpow φ α hℓ

private lemma scale_commutator_constant (φ : Rd d → ℝ) (α : ℝ≥0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    holderMoment (mollifierScale ℓ φ) (2 * α) + holderMoment (mollifierScale ℓ φ) α ^ 2 =
      ℓ ^ ((2 * α : ℝ≥0) : ℝ) * (holderMoment φ (2 * α) + holderMoment φ α ^ 2) := by
  have h2 := scale_moment φ (2 * α) hℓ
  have h1 := scale_moment φ α hℓ
  have hsq : (ℓ ^ (α : ℝ)) ^ 2 = ℓ ^ ((2 * α : ℝ≥0) : ℝ) := by
    rw [pow_two, ← Real.rpow_add hℓ]
    congr 1
    rw [NNReal.coe_mul, NNReal.coe_two, two_mul]
  rw [h2, h1]
  calc
    ℓ ^ ((2 * α : ℝ≥0) : ℝ) * holderMoment φ (2 * α) + (ℓ ^ (α : ℝ) * holderMoment φ α) ^ 2
      = ℓ ^ ((2 * α : ℝ≥0) : ℝ) * holderMoment φ (2 * α) +
          (ℓ ^ (α : ℝ)) ^ 2 * holderMoment φ α ^ 2 := by ring
    _ = ℓ ^ ((2 * α : ℝ≥0) : ℝ) * holderMoment φ (2 * α) +
          ℓ ^ ((2 * α : ℝ≥0) : ℝ) * holderMoment φ α ^ 2 := by rw [hsq]
    _ = ℓ ^ ((2 * α : ℝ≥0) : ℝ) * (holderMoment φ (2 * α) + holderMoment φ α ^ 2) := by ring

private lemma kernel_holder_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ψ : Rd d → ℝ} {α C : ℝ≥0} {f : Rd d → F}
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψ1 : ∫ x, ψ x = 1) (hα : 0 < α) (hf : HolderWith C α f) (x : Rd d) :
    ‖(convolution ψ f (lsmul ℝ ℝ)) x - f x‖ ≤ holderMoment ψ α * (C : ℝ) := by
  have hf_cont : Continuous f := hf.continuous hα
  have h_shift : Continuous fun t => f (x - t) :=
    hf_cont.comp (continuous_const.sub continuous_id)
  have hint_f : Integrable fun t => ψ t • f (x - t) :=
    integrable_psi_smul hψc hψs h_shift
  have hint_const : Integrable fun t => ψ t • f x :=
    integrable_psi_smul hψc hψs continuous_const
  have hint_dom : Integrable fun t => ψ t * ((C : ℝ) * ‖t‖ ^ (α : ℝ)) := by
    have hw : Continuous fun t : Rd d => ‖t‖ ^ (α : ℝ) :=
      continuous_norm.rpow_const fun _ => Or.inr (NNReal.coe_nonneg α)
    exact integrable_psi_mul hψc hψs (continuous_const.mul hw)
  have hpoint : ∀ t, ‖ψ t • (f (x - t) - f x)‖ ≤ ψ t * ((C : ℝ) * ‖t‖ ^ (α : ℝ)) := by
    intro t
    rw [norm_smul, Real.norm_of_nonneg (hψ0 t)]
    exact mul_le_mul_of_nonneg_left (holder_increment_norm hf x t) (hψ0 t)
  have hident : (convolution ψ f (lsmul ℝ ℝ)) x - f x =
      ∫ t, ψ t • (f (x - t) - f x) := by
    unfold convolution
    simp_rw [lsmul_apply]
    calc
      (∫ t, ψ t • f (x - t)) - f x
        = (∫ t, ψ t • f (x - t)) - ∫ t, ψ t • f x := by
          rw [integral_smul_const, hψ1, one_smul]
      _ = ∫ t, ψ t • f (x - t) - ψ t • f x := (integral_sub hint_f hint_const).symm
      _ = ∫ t, ψ t • (f (x - t) - f x) := by simp_rw [smul_sub]
  rw [hident]
  refine (norm_integral_le_of_norm_le hint_dom (ae_of_all _ hpoint)).trans (le_of_eq ?_)
  simp_rw [show ∀ t, ψ t * ((C : ℝ) * ‖t‖ ^ (α : ℝ)) =
    (C : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ)) by intro t; ring]
  rw [integral_const_mul, mul_comm, holderMoment]

private lemma kernel_commutator_le {ψ : Rd d → ℝ} {α C D : ℝ≥0} {f g : Rd d → ℝ}
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψ1 : ∫ x, ψ x = 1) (hα : 0 < α) (hf : HolderWith C α f) (hg : HolderWith D α g)
    (x : Rd d) :
    ‖(convolution ψ (f * g) (lsmul ℝ ℝ)) x -
        (convolution ψ f (lsmul ℝ ℝ)) x * (convolution ψ g (lsmul ℝ ℝ)) x‖ ≤
      (holderMoment ψ (2 * α) + holderMoment ψ α ^ 2) * (C : ℝ) * (D : ℝ) := by
  let a : Rd d → ℝ := fun t => f (x - t) - f x
  let b : Rd d → ℝ := fun t => g (x - t) - g x
  have hf_cont : Continuous f := hf.continuous hα
  have hg_cont : Continuous g := hg.continuous hα
  have ha_cont : Continuous a :=
    (hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hb_cont : Continuous b :=
    (hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hconv (u : Rd d → ℝ) : (convolution ψ u (lsmul ℝ ℝ)) x = ∫ t, ψ t * u (x - t) := by
    unfold convolution
    simp [lsmul_apply, smul_eq_mul]
  have h_f : (convolution ψ f (lsmul ℝ ℝ)) x = f x + ∫ t, ψ t * a t := by
    rw [hconv]
    have hfun : (fun t => ψ t * f (x - t)) = (fun t => ψ t * f x) + fun t => ψ t * a t := by
      ext t
      simp only [a, Pi.add_apply]
      ring
    have hpi : (fun t => ψ t * f x) + (fun t => ψ t * a t) =
        (ψ * fun _ => f x) + (ψ * a) := by
      ext t
      simp [Pi.add_apply, Pi.mul_apply]
    rw [hfun, hpi]
    conv_lhs =>
      arg 2
      ext t
      rw [Pi.add_apply]
    rw [integral_add (integrable_psi_mul hψc hψs continuous_const)
      (integrable_psi_mul hψc hψs ha_cont)]
    simp_rw [Pi.mul_apply]
    rw [integral_mul_const, hψ1, one_mul]
  have h_g : (convolution ψ g (lsmul ℝ ℝ)) x = g x + ∫ t, ψ t * b t := by
    rw [hconv]
    have hfun : (fun t => ψ t * g (x - t)) = (fun t => ψ t * g x) + fun t => ψ t * b t := by
      ext t
      simp only [b, Pi.add_apply]
      ring
    have hpi : (fun t => ψ t * g x) + (fun t => ψ t * b t) =
        (ψ * fun _ => g x) + (ψ * b) := by
      ext t
      simp [Pi.add_apply, Pi.mul_apply]
    rw [hfun, hpi]
    conv_lhs =>
      arg 2
      ext t
      rw [Pi.add_apply]
    rw [integral_add (integrable_psi_mul hψc hψs continuous_const)
      (integrable_psi_mul hψc hψs hb_cont)]
    simp_rw [Pi.mul_apply]
    rw [integral_mul_const, hψ1, one_mul]
  set Ia := ∫ t, ψ t * a t with hIa
  set Ib := ∫ t, ψ t * b t with hIb
  set Iab := ∫ t, ψ t * a t * b t with hIab
  have i1 : Integrable (ψ * fun _ => f x * g x) :=
    integrable_psi_mul hψc hψs continuous_const
  have i2 : Integrable (ψ * fun t => f x * b t) :=
    integrable_psi_mul hψc hψs (continuous_const.mul hb_cont)
  have i3 : Integrable (ψ * fun t => g x * a t) :=
    integrable_psi_mul hψc hψs (continuous_const.mul ha_cont)
  have i4 : Integrable (ψ * fun t => a t * b t) :=
    integrable_psi_mul hψc hψs (ha_cont.mul hb_cont)
  have h_fg : (convolution ψ (f * g) (lsmul ℝ ℝ)) x =
      f x * g x + f x * Ib + g x * Ia + Iab := by
    rw [hconv, hIa, hIb, hIab]
    let u1 : Rd d → ℝ := ψ * fun _ => f x * g x
    let u2 : Rd d → ℝ := ψ * fun t => f x * b t
    let u3 : Rd d → ℝ := ψ * fun t => g x * a t
    let u4 : Rd d → ℝ := ψ * fun t => a t * b t
    have hfun : (fun t => ψ t * (f * g) (x - t)) = u1 + u2 + u3 + u4 := by
      ext t
      simp only [a, b, u1, u2, u3, u4, Pi.add_apply, Pi.mul_apply]
      ring
    rw [hfun]
    dsimp only [u1, u2, u3, u4]
    conv_lhs =>
      arg 2
      ext t
      rw [Pi.add_apply]
    rw [integral_add ((i1.add i2).add i3) i4]
    conv_lhs =>
      arg 1
      arg 2
      ext t
      rw [Pi.add_apply]
    rw [integral_add (i1.add i2) i3]
    conv_lhs =>
      arg 1
      arg 1
      arg 2
      ext t
      rw [Pi.add_apply]
    rw [integral_add i1 i2]
    simp_rw [Pi.mul_apply]
    have e1 : ∫ t, ψ t * (f x * g x) = f x * g x := by
      rw [integral_mul_const, hψ1, one_mul]
    have e2 : ∫ t, ψ t * (f x * b t) = f x * ∫ t, ψ t * b t := by
      have : ∀ t, ψ t * (f x * b t) = f x * (ψ t * b t) := by intro t; ring
      simp_rw [this, integral_const_mul]
    have e3 : ∫ t, ψ t * (g x * a t) = g x * ∫ t, ψ t * a t := by
      have : ∀ t, ψ t * (g x * a t) = g x * (ψ t * a t) := by intro t; ring
      simp_rw [this, integral_const_mul]
    have e4 : ∫ t, ψ t * (a t * b t) = ∫ t, ψ t * a t * b t := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      ring
    rw [e1, e2, e3, e4]
  have hR : (convolution ψ (f * g) (lsmul ℝ ℝ)) x -
      (convolution ψ f (lsmul ℝ ℝ)) x * (convolution ψ g (lsmul ℝ ℝ)) x =
      Iab - Ia * Ib := by
    rw [h_fg, h_f, h_g]
    ring
  have ha_le : ∀ t, ‖a t‖ ≤ (C : ℝ) * ‖t‖ ^ (α : ℝ) := fun t => holder_increment_norm hf x t
  have hb_le : ∀ t, ‖b t‖ ≤ (D : ℝ) * ‖t‖ ^ (α : ℝ) := fun t => holder_increment_norm hg x t
  have hab_norm : ∀ t, ‖ψ t * a t * b t‖ = ψ t * ‖a t‖ * ‖b t‖ := by
    intro t
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hψ0 t), mul_assoc]
  have ha_norm : ∀ t, ‖ψ t * a t‖ = ψ t * ‖a t‖ := by
    intro t
    rw [norm_mul, Real.norm_of_nonneg (hψ0 t)]
  have hb_norm : ∀ t, ‖ψ t * b t‖ = ψ t * ‖b t‖ := by
    intro t
    rw [norm_mul, Real.norm_of_nonneg (hψ0 t)]
  have hint_ab : Integrable fun t => ψ t * ‖a t‖ * ‖b t‖ := by
    have hfun : (fun t => ψ t * ‖a t‖ * ‖b t‖) = ψ * fun t => ‖a t‖ * ‖b t‖ := by
      ext t
      simp [Pi.mul_apply, mul_assoc]
    rw [hfun]
    exact integrable_psi_mul hψc hψs ((ha_cont.norm).mul hb_cont.norm)
  have hint_a : Integrable fun t => ψ t * ‖a t‖ :=
    integrable_psi_mul hψc hψs ha_cont.norm
  have hint_b : Integrable fun t => ψ t * ‖b t‖ :=
    integrable_psi_mul hψc hψs hb_cont.norm
  rw [hR]
  have hsplit : ‖Iab - Ia * Ib‖ ≤ ‖Iab‖ + ‖Ia‖ * ‖Ib‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
  refine hsplit.trans ?_
  have h_int_ab : ‖Iab‖ ≤ ∫ t, ψ t * ‖a t‖ * ‖b t‖ := by
    rw [hIab]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [hab_norm]
    exact le_rfl
  have h_int_a : ‖Ia‖ ≤ ∫ t, ψ t * ‖a t‖ := by
    rw [hIa]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [ha_norm]
    exact le_rfl
  have h_int_b : ‖Ib‖ ≤ ∫ t, ψ t * ‖b t‖ := by
    rw [hIb]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [hb_norm]
    exact le_rfl
  have hsum : ‖Iab‖ + ‖Ia‖ * ‖Ib‖ ≤
      (∫ t, ψ t * ‖a t‖ * ‖b t‖) + (∫ t, ψ t * ‖a t‖) * (∫ t, ψ t * ‖b t‖) := by
    refine add_le_add h_int_ab ?_
    exact mul_le_mul h_int_a h_int_b (norm_nonneg _) (integral_nonneg fun t =>
      mul_nonneg (hψ0 t) (norm_nonneg _))
  refine hsum.trans ?_
  have hw (β : ℝ≥0) : Continuous fun t : Rd d => ‖t‖ ^ (β : ℝ) :=
    continuous_norm.rpow_const fun _ => Or.inr (NNReal.coe_nonneg β)
  have h_ab_le : ∫ t, ψ t * ‖a t‖ * ‖b t‖ ≤
      (C : ℝ) * (D : ℝ) * holderMoment ψ (2 * α) := by
    have hint_dom : Integrable fun t =>
        (C : ℝ) * (D : ℝ) * (ψ t * ‖t‖ ^ ((2 * α : ℝ≥0) : ℝ)) := by
      have : (fun t => (C : ℝ) * (D : ℝ) * (ψ t * ‖t‖ ^ ((2 * α : ℝ≥0) : ℝ))) =
          ψ * fun t => (C : ℝ) * (D : ℝ) * ‖t‖ ^ ((2 * α : ℝ≥0) : ℝ) := by
        ext t
        simp only [Pi.mul_apply]
        ring
      rw [this]
      exact integrable_psi_mul hψc hψs (continuous_const.mul (hw _))
    have hpt : ∀ t, ψ t * ‖a t‖ * ‖b t‖ ≤
        (C : ℝ) * (D : ℝ) * (ψ t * ‖t‖ ^ ((2 * α : ℝ≥0) : ℝ)) := by
      intro t
      have hstep : ψ t * ‖a t‖ * ‖b t‖ ≤
          ψ t * ((C : ℝ) * ‖t‖ ^ (α : ℝ)) * ((D : ℝ) * ‖t‖ ^ (α : ℝ)) := by
        refine mul_le_mul ?_ (hb_le t) (norm_nonneg _) ?_
        · exact mul_le_mul_of_nonneg_left (ha_le t) (hψ0 t)
        · exact mul_nonneg (hψ0 t) (mul_nonneg C.coe_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
      calc
        ψ t * ‖a t‖ * ‖b t‖
          ≤ ψ t * ((C : ℝ) * ‖t‖ ^ (α : ℝ)) * ((D : ℝ) * ‖t‖ ^ (α : ℝ)) := hstep
        _ = (C : ℝ) * (D : ℝ) * (ψ t * (‖t‖ ^ (α : ℝ) * ‖t‖ ^ (α : ℝ))) := by ring
        _ = (C : ℝ) * (D : ℝ) * (ψ t * ‖t‖ ^ ((2 * α : ℝ≥0) : ℝ)) := by
          rw [norm_rpow_two hα t]
    refine (integral_mono hint_ab hint_dom hpt).trans_eq ?_
    rw [integral_const_mul, holderMoment]
  have h_a_le : ∫ t, ψ t * ‖a t‖ ≤ (C : ℝ) * holderMoment ψ α := by
    have hint_dom : Integrable fun t => (C : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ)) := by
      have : (fun t => (C : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ))) =
          ψ * fun t => (C : ℝ) * ‖t‖ ^ (α : ℝ) := by
        ext t
        simp only [Pi.mul_apply]
        ring
      rw [this]
      exact integrable_psi_mul hψc hψs (continuous_const.mul (hw α))
    have hpt : ∀ t, ψ t * ‖a t‖ ≤ (C : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ)) := by
      intro t
      calc
        ψ t * ‖a t‖ ≤ ψ t * ((C : ℝ) * ‖t‖ ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (ha_le t) (hψ0 t)
        _ = (C : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ)) := by ring
    refine (integral_mono hint_a hint_dom hpt).trans_eq ?_
    rw [integral_const_mul, holderMoment]
  have h_b_le : ∫ t, ψ t * ‖b t‖ ≤ (D : ℝ) * holderMoment ψ α := by
    have hint_dom : Integrable fun t => (D : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ)) := by
      have : (fun t => (D : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ))) =
          ψ * fun t => (D : ℝ) * ‖t‖ ^ (α : ℝ) := by
        ext t
        simp only [Pi.mul_apply]
        ring
      rw [this]
      exact integrable_psi_mul hψc hψs (continuous_const.mul (hw α))
    have hpt : ∀ t, ψ t * ‖b t‖ ≤ (D : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ)) := by
      intro t
      calc
        ψ t * ‖b t‖ ≤ ψ t * ((D : ℝ) * ‖t‖ ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (hb_le t) (hψ0 t)
        _ = (D : ℝ) * (ψ t * ‖t‖ ^ (α : ℝ)) := by ring
    refine (integral_mono hint_b hint_dom hpt).trans_eq ?_
    rw [integral_const_mul, holderMoment]
  have hM : 0 ≤ holderMoment ψ α := by
    rw [holderMoment]
    exact integral_nonneg fun t => mul_nonneg (hψ0 t) (Real.rpow_nonneg (norm_nonneg _) _)
  have hprod_le : (∫ t, ψ t * ‖a t‖) * (∫ t, ψ t * ‖b t‖) ≤
      (C : ℝ) * (D : ℝ) * holderMoment ψ α ^ 2 := by
    calc
      (∫ t, ψ t * ‖a t‖) * (∫ t, ψ t * ‖b t‖)
        ≤ ((C : ℝ) * holderMoment ψ α) * ((D : ℝ) * holderMoment ψ α) :=
          mul_le_mul h_a_le h_b_le
            (integral_nonneg fun t => mul_nonneg (hψ0 t) (norm_nonneg _))
            (mul_nonneg C.coe_nonneg hM)
      _ = (C : ℝ) * (D : ℝ) * holderMoment ψ α ^ 2 := by ring
  calc
    (∫ t, ψ t * ‖a t‖ * ‖b t‖) + (∫ t, ψ t * ‖a t‖) * (∫ t, ψ t * ‖b t‖)
      ≤ (C : ℝ) * (D : ℝ) * holderMoment ψ (2 * α) +
          (C : ℝ) * (D : ℝ) * holderMoment ψ α ^ 2 := add_le_add h_ab_le hprod_le
    _ = (holderMoment ψ (2 * α) + holderMoment ψ α ^ 2) * (C : ℝ) * (D : ℝ) := by ring

/-- Uniform bound `‖f − f ∗ φ_ℓ‖_∞ ≤ M_α ℓ^α [f]_α`.

`[f]_α` is `nnHolderNorm α f`. The constant `M_α` is `holderMoment φ α`. -/
theorem mollify_holder_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : StandardMollifier d) {α : ℝ≥0} {ℓ : ℝ} {f : Rd d → F}
    (hℓ : 0 < ℓ) (hα : 0 < α) (hf : MemHolder α f) (x : Rd d) :
    ‖mollify φ ℓ f x - f x‖ ≤
      holderMoment (⇑φ) α * ℓ ^ (α : ℝ) * (nnHolderNorm α f : ℝ) := by
  have hψ1 : ∫ x, mollifierScale ℓ (⇑φ) x = 1 := by
    rw [integral_mollifierScale _ hℓ, φ.integral_one]
  have hker := kernel_holder_le (continuous_mollifierScale φ.cont ℓ)
    (hasCompactSupport_mollifierScale φ.compact hℓ.ne') (mollifierScale_nonneg φ.nonneg hℓ) hψ1 hα
    hf.holderWith x
  simp only [mollify] at hker ⊢
  rw [scale_moment (⇑φ) α hℓ] at hker
  refine hker.trans (le_of_eq ?_)
  ring

/-- The same bound as a supremum over `x`, the `L^∞` norm. -/
theorem mollify_holder_sup_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : StandardMollifier d) {α : ℝ≥0} {ℓ : ℝ} {f : Rd d → F}
    (hℓ : 0 < ℓ) (hα : 0 < α) (hf : MemHolder α f) :
    ⨆ x, ‖mollify φ ℓ f x - f x‖ ≤
      holderMoment (⇑φ) α * ℓ ^ (α : ℝ) * (nnHolderNorm α f : ℝ) := by
  have : Nonempty (Rd d) := ⟨0⟩
  exact ciSup_le fun x => mollify_holder_le φ hℓ hα hf x

/-- Uniform Constantin–E–Titi commutator bound.

`‖(fg) ∗ φ_ℓ − (f ∗ φ_ℓ)(g ∗ φ_ℓ)‖_∞ ≤ (M_{2α} + M_α²) ℓ^{2α} [f]_α [g]_α`. -/
theorem mollify_commutator_le (φ : StandardMollifier d) {α : ℝ≥0} {ℓ : ℝ} {f g : Rd d → ℝ}
    (hℓ : 0 < ℓ) (hα : 0 < α) (hf : MemHolder α f) (hg : MemHolder α g) (x : Rd d) :
    ‖mollify φ ℓ (f * g) x - mollify φ ℓ f x * mollify φ ℓ g x‖ ≤
      (holderMoment (⇑φ) (2 * α) + holderMoment (⇑φ) α ^ 2) * ℓ ^ ((2 * α : ℝ≥0) : ℝ) *
        (nnHolderNorm α f : ℝ) * (nnHolderNorm α g : ℝ) := by
  have hψ1 : ∫ x, mollifierScale ℓ (⇑φ) x = 1 := by
    rw [integral_mollifierScale _ hℓ, φ.integral_one]
  have hker := kernel_commutator_le (continuous_mollifierScale φ.cont ℓ)
    (hasCompactSupport_mollifierScale φ.compact hℓ.ne') (mollifierScale_nonneg φ.nonneg hℓ) hψ1 hα
    hf.holderWith hg.holderWith x
  simp only [mollify] at hker ⊢
  rw [scale_commutator_constant (⇑φ) α hℓ] at hker
  refine hker.trans (le_of_eq ?_)
  ring

/-- The commutator bound as a supremum over `x`. -/
theorem mollify_commutator_sup_le (φ : StandardMollifier d) {α : ℝ≥0} {ℓ : ℝ} {f g : Rd d → ℝ}
    (hℓ : 0 < ℓ) (hα : 0 < α) (hf : MemHolder α f) (hg : MemHolder α g) :
    ⨆ x, ‖mollify φ ℓ (f * g) x - mollify φ ℓ f x * mollify φ ℓ g x‖ ≤
      (holderMoment (⇑φ) (2 * α) + holderMoment (⇑φ) α ^ 2) * ℓ ^ ((2 * α : ℝ≥0) : ℝ) *
        (nnHolderNorm α f : ℝ) * (nnHolderNorm α g : ℝ) := by
  have : Nonempty (Rd d) := ⟨0⟩
  exact ciSup_le fun x => mollify_commutator_le φ hℓ hα hf hg x

#print axioms mollify_holder_le
#print axioms mollify_holder_sup_le
#print axioms mollify_commutator_le
#print axioms mollify_commutator_sup_le

end Unification.ConvexIntegration.Mollify

end
