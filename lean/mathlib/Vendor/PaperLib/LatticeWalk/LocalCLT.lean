/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Google DeepMind `formal-papers` (`PaperLib`):
`PaperLib/Probability/RandomWalk/LatticeWalk/LocalCLT.lean`.
Modifications: removed Lean 4 `module`/`public` syntax, decoupled from `TauCeti` onto
`Vendor.PaperLib.ProbabilityTheory.latticeWalkProb`, and prefixed namespaces under
`Vendor.PaperLib`.
-/
import Vendor.PaperLib.LatticeWalk.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Discrete-Time Local Central Limit Theorem on `ℤᵈ`

We prove Lawler's discrete-time local central limit theorem for the `d`-dimensional simple
symmetric random walk `latticeWalk d` on `Fin d → ℤ` for all dimensions `d ≥ 1` (`[NeZero d]`):
bipartite parity vanishing, uniform `O(n ^ (-d / 2 - 1))` Gaussian approximation with exact
constant `latticeLocalCLTConst d = 2 * (d / (2 * π)) ^ (d / 2)`, refutation of replacing the
squared Euclidean norm `latticeNormSq` by `(intL1Dist x y) ^ 2` for `2 ≤ d`, refutation of dropping
the parity hypothesis, and a planar diagonal witness.

## Main declarations

- `ProbabilityTheory.latticeLocalCLTConst`, `ProbabilityTheory.latticeLocalCLTConst_def`,
  `ProbabilityTheory.latticeLocalCLTConst_pos`, `ProbabilityTheory.latticeLocalCLTConst_two`:
  normalization constant `2 * (d / (2 * π)) ^ (d / 2)`, positivity, and planar value `2 / π`.
- `ProbabilityTheory.latticeWalk_pow_apply_singleton_eq_zero_of_not_even`,
  `ProbabilityTheory.latticeWalkProb_def_eq_zero_of_not_even`: parity vanishing when
  `n + intL1Dist x y` is not even.
- `ProbabilityTheory.exists_latticeWalk_local_clt_bound`,
  `ProbabilityTheory.exists_pos_latticeWalk_local_clt`: exact-constant and existential `(A, B, C)`
  forms of the discrete-time local central limit theorem on `ℤᵈ`.
- `ProbabilityTheory.not_exists_latticeWalk_local_clt_intL1Dist`,
  `ProbabilityTheory.not_exists_latticeWalk_local_clt_without_even`,
  `ProbabilityTheory.latticeWalk_two_local_clt_diag_witness`: Euclidean anisotropy refutation for
  `2 ≤ d`, parity sharpness, and planar diagonal witness.
-/

noncomputable section

open MeasureTheory Filter Set Vendor.PaperLib.Combinatorics.Grid
open scoped ENNReal Finset Nat Real

namespace Vendor.PaperLib.ProbabilityTheory

section ConstAndParity

/-- Normalization constant `2 * (d / (2 * π)) ^ (d / 2)` of the `d`-dimensional discrete-time
local central limit theorem on `ℤᵈ` (factor of `2` from bipartite periodicity). -/
def latticeLocalCLTConst (d : ℕ) : ℝ := 2 * ((d : ℝ) / (2 * Real.pi)) ^ ((d : ℝ) / 2)

/-- Definitional expansion of `latticeLocalCLTConst`. -/
theorem latticeLocalCLTConst_def (d : ℕ) :
    latticeLocalCLTConst d = 2 * ((d : ℝ) / (2 * Real.pi)) ^ ((d : ℝ) / 2) := (rfl)

/-- Strict positivity of `latticeLocalCLTConst d` for every positive dimension `d ≥ 1`. -/
theorem latticeLocalCLTConst_pos (d : ℕ) [NeZero d] : 0 < latticeLocalCLTConst d := by
  rw [latticeLocalCLTConst_def]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hbase : 0 < (d : ℝ) / (2 * Real.pi) := div_pos hd Real.two_pi_pos; positivity

private lemma two_dvd_natAbs_sub_self (a : ℤ) : (2 : ℤ) ∣ (a.natAbs : ℤ) - a := by
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
  · simp
  · exact ⟨(m : ℤ), by simp only [Int.natAbs_neg, Int.natAbs_natCast]; ring⟩

private lemma two_dvd_intL1Norm_sub_sum {d : ℕ} (z : Fin d → ℤ) :
    (2 : ℤ) ∣ (intL1Norm z : ℤ) - ∑ j : Fin d, z j := by
  rw [intL1Norm_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j _ ↦ two_dvd_natAbs_sub_self (z j)

private lemma even_add_sum_of_even_add_intL1Norm {d : ℕ} {n : ℕ} {z : Fin d → ℤ}
    (h : Even (n + intL1Norm z)) : Even ((n : ℤ) + ∑ j : Fin d, z j) := by
  rw [even_iff_two_dvd] at h ⊢
  have h1 : (2 : ℤ) ∣ (n : ℤ) + (intL1Norm z : ℤ) := by exact_mod_cast h
  have hsub := dvd_sub h1 (two_dvd_intL1Norm_sub_sum z)
  rwa [show (n : ℤ) + (intL1Norm z : ℤ) -
    ((intL1Norm z : ℤ) - ∑ j : Fin d, z j) = (n : ℤ) + ∑ j, z j by ring] at hsub

/-- Real-valued bipartite parity vanishing for `latticeWalkProb d`: if `n + intL1Dist x y` is not
even, then `latticeWalkProb d n x y = 0`. -/
theorem latticeWalkProb_eq_zero_of_not_even (d : ℕ) [NeZero d] (n : ℕ)
    (x y : Fin d → ℤ) (h : ¬ Even (n + intL1Dist x y)) :
    latticeWalkProb d n x y = 0 := by
  rw [latticeWalkProb_def]
  have hempty : ({w : Fin n → Fin d × Bool |
      x + ∑ t : Fin n, latticeSignedBasis d (w t) = y} : Finset _) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro w _ hw; apply h
    have hdiff : ∑ t : Fin n, latticeSignedBasis d (w t) = y - x := eq_sub_of_add_eq' hw
    have hsum_z : ∑ j : Fin d, (y - x) j = ∑ t : Fin n, if (w t).2 then (1 : ℤ) else -1 := by
      rw [← hdiff]; simp_rw [Finset.sum_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ sum_latticeSignedBasis d (w t)
    have hdvd_sum : (2 : ℤ) ∣ (n : ℤ) + ∑ j : Fin d, (y - x) j := by
      rw [hsum_z, show (n : ℤ) = ∑ _t : Fin n, (1 : ℤ) by simp, ← Finset.sum_add_distrib]
      exact Finset.dvd_sum fun t _ ↦ by cases (w t).2 <;> simp
    have hdvd_l1 := dvd_add hdvd_sum (two_dvd_intL1Norm_sub_sum (y - x))
    rw [show (n : ℤ) + ∑ j : Fin d, (y - x) j +
        ((intL1Norm (y - x) : ℤ) - ∑ j : Fin d, (y - x) j) =
      ((n + intL1Dist x y : ℕ) : ℤ) by
        rw [intL1Dist_comm, intL1Dist_def, Nat.cast_add]
        ring] at hdvd_l1
    exact even_iff_two_dvd.mpr (Int.natCast_dvd_natCast.mp hdvd_l1)
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

end ConstAndParity

section FourierRepresentation

private def torusInterval : Set ℝ := Set.Icc (-Real.pi / 2) (3 * Real.pi / 2)

private def fullCube (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ torusInterval

private def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1

private def piCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (Real.pi - 1) (Real.pi + 1)

private def walkCharFun (d : ℕ) (θ : Fin d → ℝ) : ℝ :=
  ((d : ℝ))⁻¹ * ∑ j : Fin d, Real.cos (θ j)

private lemma setIntegral_torusInterval_cexp_intCast (k : ℤ) :
    ∫ t in torusInterval, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  dsimp only [torusInterval]; rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hk
  · subst hk; simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]; push_cast; ring
  · have hk_ne : (Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi / 2) (3 * Real.pi / 2),
        HasDerivAt F (Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (k : ℂ)) (Complex.I * (k : ℂ)) t :=
        by simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (k : ℂ)
      simpa [F, mul_div_cancel_right₀ _ hk_ne] using hlin.cexp.div_const (Complex.I * (k : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : F (3 * Real.pi / 2) = F (-Real.pi / 2) := by
      dsimp only [F]; congr 1; rw [show Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) * (k : ℂ) =
        Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private lemma sum_cexp_signedBasis_eq_walkCharFun (d : ℕ) [NeZero d] (θ : Fin d → ℝ) :
    ((2 * (d : ℝ) : ℂ))⁻¹ * ∑ p : Fin d × Bool,
        Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (latticeSignedBasis d p j : ℂ)) =
      (walkCharFun d θ : ℂ) := by
  rw [Fintype.sum_prod_type]
  have hinner (i : Fin d) : ∑ b : Bool,
      Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (latticeSignedBasis d (i, b) j : ℂ)) =
      2 * (Real.cos (θ i) : ℂ) := by
    rw [Fintype.sum_bool]
    have ht : ∑ j : Fin d, (θ j : ℂ) * (latticeSignedBasis d (i, true) j : ℂ) = (θ i : ℂ) := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp
    have hf : ∑ j : Fin d, (θ j : ℂ) * (latticeSignedBasis d (i, false) j : ℂ) = -(θ i : ℂ) := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp
    rw [ht, hf, show Complex.I * (θ i : ℂ) = (θ i : ℂ) * Complex.I by ring,
      show Complex.I * -(θ i : ℂ) = -(θ i : ℂ) * Complex.I by ring, ← Complex.two_cos,
      Complex.ofReal_cos]
  simp_rw [hinner, ← Finset.mul_sum]; dsimp only [walkCharFun]; push_cast
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d); field_simp

private lemma setIntegral_fullCube_cexp_intVec {d : ℕ} (v : Fin d → ℤ) :
    ∫ θ in fullCube d, Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (v j : ℂ)) =
      if v = 0 then (2 * Real.pi : ℂ) ^ d else 0 := by
  simp_rw [show ∀ θ : Fin d → ℝ, Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (v j : ℂ)) =
      ∏ j : Fin d, Complex.exp (Complex.I * (θ j : ℂ) * (v j : ℂ)) from fun θ ↦ by
    rw [← Complex.exp_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [show (volume : Measure (Fin d → ℝ)).restrict (fullCube d) =
      Measure.pi (fun _ : Fin d ↦ volume.restrict torusInterval) by
        rw [MeasureTheory.volume_pi, fullCube, Measure.restrict_pi_pi],
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun j (t : ℝ) ↦ Complex.exp (Complex.I * (t : ℂ) * (v j : ℂ)))]
  simp_rw [setIntegral_torusInterval_cexp_intCast]
  by_cases hv : v = 0
  · subst hv; simp
  · simp only [hv, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j : Fin d, v j ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma latticeWalk_pow_real_zero_eq_setIntegral_fullCube (d : ℕ) [NeZero d] (n : ℕ)
    (z : Fin d → ℤ) : latticeWalkProb d n 0 z = (2 * Real.pi)⁻¹ ^ d *
      ∫ θ in fullCube d, walkCharFun d θ ^ n * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j) := by
  let g : (Fin d → ℝ) → Fin d × Bool → ℂ := fun θ p ↦
    Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (latticeSignedBasis d p j : ℂ))
  have hpow (θ : Fin d → ℝ) : ((walkCharFun d θ ^ n : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ∑ j : Fin d, (z j : ℂ) * (θ j : ℂ)) =
      (((2 * (d : ℝ) : ℂ))⁻¹ ^ n) * ∑ w : Fin n → Fin d × Bool,
        Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) *
          (((∑ t : Fin n, latticeSignedBasis d (w t) j) - z j : ℤ) : ℂ)) := by
    rw [Complex.ofReal_pow, ← sum_cexp_signedBasis_eq_walkCharFun d θ, mul_pow, mul_assoc]; congr 1
    rw [show (∑ p : Fin d × Bool, g θ p) ^ n = ∏ _t : Fin n, ∑ p : Fin d × Bool, g θ p by simp,
      Fintype.prod_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [g]; rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    simp_rw [Finset.mul_sum, Int.cast_sub, Int.cast_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hm_full : MeasurableSet (fullCube d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcomp_full : IsCompact (fullCube d) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint_lhs : IntegrableOn (fun θ : Fin d → ℝ ↦ ((walkCharFun d θ ^ n : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ∑ j : Fin d, (z j : ℂ) * (θ j : ℂ))) (fullCube d) :=
    (Continuous.continuousOn (by dsimp only [walkCharFun]; fun_prop)).integrableOn_compact
      hcomp_full
  have hc_eq : (latticeWalkProb d n 0 z : ℂ) =
      (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) * ∫ θ in fullCube d, ((walkCharFun d θ ^ n : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ∑ j : Fin d, (z j : ℂ) * (θ j : ℂ)) := by
    rw [setIntegral_congr_fun hm_full (fun θ _ ↦ hpow θ), integral_const_mul,
      integral_finsetSum Finset.univ (fun w _ ↦
        (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcomp_full)]
    have hterm (w : Fin n → Fin d × Bool) : (∫ θ in fullCube d,
        Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) *
          (((∑ t : Fin n, latticeSignedBasis d (w t) j) - z j : ℤ) : ℂ))) =
        if (0 : Fin d → ℤ) + ∑ t : Fin n, latticeSignedBasis d (w t) = z then
          (2 * Real.pi : ℂ) ^ d else 0 := by
      simpa only [show (fun j : Fin d ↦ (∑ t : Fin n, latticeSignedBasis d (w t) j) - z j) = 0 ↔
          (0 : Fin d → ℤ) + ∑ t : Fin n, latticeSignedBasis d (w t) = z by
        simp only [zero_add, funext_iff, Pi.zero_apply, Finset.sum_apply, sub_eq_zero]]
        using setIntegral_fullCube_cexp_intVec
          (fun j : Fin d ↦ (∑ t : Fin n, latticeSignedBasis d (w t) j) - z j)
    simp_rw [hterm]; classical
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      latticeWalkProb_def, inv_pow, inv_pow]
    have h2pi : (2 * (Real.pi : ℂ)) ^ d ≠ 0 :=
      pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have h2d : (2 * (d : ℂ)) ^ n ≠ 0 :=
      pow_ne_zero n (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)))
    push_cast; field_simp
  have hre := congrArg Complex.re hc_eq
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_lhs] at hre
  rw [hre]; congr 1; refine setIntegral_congr_fun hm_full fun θ _ ↦ ?_
  rw [Complex.reCLM_apply, show -Complex.I * ∑ j : Fin d, (z j : ℂ) * (θ j : ℂ) =
      ((-(∑ j : Fin d, (z j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_neg]; ring

end FourierRepresentation

section SubcubesAndSpectralGap

private lemma unitCube_subset_fullCube (d : ℕ) : unitCube d ⊆ fullCube d :=
  Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc
    (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

private lemma piCube_subset_fullCube (d : ℕ) : piCube d ⊆ fullCube d :=
  Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc
    (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

private lemma disjoint_unitCube_piCube (d : ℕ) [NeZero d] : Disjoint (unitCube d) (piCube d) := by
  rw [Set.disjoint_left]; intro θ h0 hpi
  linarith [(h0 0 trivial).2, (hpi 0 trivial).1, Real.pi_gt_three]

private lemma exp_neg_mul_nat_le_div_rpow (d : ℕ) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-a * (n : ℝ)) ≤ (((d + 2)! : ℝ) / a ^ (d + 2)) / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrpow : (n : ℝ) ^ (-((d + 2 : ℕ) : ℝ)) ≤ ((n : ℝ) ^ ((d : ℝ) / 2 + 1))⁻¹ := by
    rw [← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by push_cast; linarith)
  exact (exp_neg_mul_rpow_le ha (d + 2) hn_pos).trans
    ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (div_eq_mul_inv _ _).symm)

private lemma abs_setIntegral_le_integral {d : ℕ} {s : Set (Fin d → ℝ)} (hs : MeasurableSet s)
    {f dom : (Fin d → ℝ) → ℝ} (hf : IntegrableOn f s) (hdom : Integrable dom)
    (hnn : ∀ θ, 0 ≤ dom θ) (hpt : ∀ θ ∈ s, |f θ| ≤ dom θ) :
    |∫ θ in s, f θ| ≤ ∫ θ : Fin d → ℝ, dom θ := by
  have h1 : |∫ θ in s, f θ| ≤ ∫ θ in s, |f θ| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  exact h1.trans ((setIntegral_mono_on hf.abs hdom.integrableOn hs hpt).trans
    (setIntegral_le_integral hdom (ae_of_all _ hnn)))

private lemma setIntegral_piCube_eq_unitCube (d : ℕ) {n : ℕ} {z : Fin d → ℤ}
    (heven : Even (n + intL1Norm z)) :
    ∫ θ in piCube d, walkCharFun d θ ^ n * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j) =
      ∫ θ in unitCube d, walkCharFun d θ ^ n * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin d)
  let f : (Fin d → ℝ) → ℝ := fun θ ↦ walkCharFun d θ ^ n * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)
  let v : Fin d → ℝ := fun _ ↦ Real.pi
  have hshift_mem (θ : Fin d → ℝ) : θ + v ∈ piCube d ↔ θ ∈ unitCube d := by
    simp only [piCube, unitCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      Pi.add_apply, v]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hf_shift (θ : Fin d → ℝ) : f (θ + v) = f θ := by
    obtain ⟨k, hk⟩ := even_add_sum_of_even_add_intL1Norm heven
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (∑ j : Fin d, z j) = 1 := by
      rw [← zpow_natCast (-1 : ℝ) n, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hk, ← two_mul,
        zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    dsimp only [f]
    rw [show walkCharFun d (θ + v) = -walkCharFun d θ by
        simp only [walkCharFun, Pi.add_apply, v, Real.cos_add_pi, Finset.sum_neg_distrib, mul_neg],
      neg_pow, show ∑ j : Fin d, (z j : ℝ) * (θ + v) j =
        (∑ j : Fin d, (z j : ℝ) * θ j) + ((∑ j : Fin d, z j : ℤ) : ℝ) * Real.pi by
        simp only [Pi.add_apply, v, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Int.cast_sum], Real.cos_add_int_mul_pi]
    calc ((-1 : ℝ) ^ n * walkCharFun d θ ^ n) *
          ((-1 : ℝ) ^ (∑ j : Fin d, z j) * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (∑ j : Fin d, z j)) * f θ := by dsimp [f]; ring
      _ = f θ := by rw [hsign, one_mul]
  have hm0 : MeasurableSet (unitCube d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmpi : MeasurableSet (piCube d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← integral_indicator hmpi, ← integral_indicator hm0,
    ← integral_add_right_eq_self (fun θ ↦ (piCube d).indicator f θ) v]
  congr 1; ext θ; by_cases hθ : θ ∈ unitCube d
  · rw [Set.indicator_of_mem ((hshift_mem θ).mpr hθ), Set.indicator_of_mem hθ, hf_shift]
  · rw [Set.indicator_of_notMem (mt (hshift_mem θ).mp hθ), Set.indicator_of_notMem hθ]

private lemma cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

private lemma cos_one_lt_one : Real.cos 1 < 1 := by
  nth_rw 2 [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ zero_lt_one

private lemma cos_mem_Icc_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.cos t ∈ Set.Icc (Real.cos 1) 1 := by
  refine ⟨?_, Real.cos_le_one t⟩; rw [← Real.cos_abs t]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg t, by linarith [abs_le.mpr ht, Real.pi_gt_three]⟩
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (abs_le.mpr ht)

private lemma cos_mem_Icc_of_mem_pi_Icc {t : ℝ} (ht : t ∈ Set.Icc (Real.pi - 1) (Real.pi + 1)) :
    Real.cos t ∈ Set.Icc (-1 : ℝ) (-Real.cos 1) := by
  have hcos := cos_mem_Icc_of_mem_Icc (t := t - Real.pi) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq : Real.cos t = -Real.cos (t - Real.pi) := by
    conv_lhs => rw [show t = (t - Real.pi) + Real.pi by ring]
    exact Real.cos_add_pi _
  rw [heq]; exact ⟨by linarith [hcos.2], by linarith [hcos.1]⟩

private lemma abs_cos_le_cos_one_of_off_subcubes {t : ℝ} (ht : t ∈ torusInterval)
    (h0 : t ∉ Set.Icc (-1 : ℝ) 1) (hpi : t ∉ Set.Icc (Real.pi - 1) (Real.pi + 1)) :
    |Real.cos t| ≤ Real.cos 1 := by
  have hhalf : ∀ s : ℝ, -Real.pi / 2 ≤ s → s ≤ Real.pi / 2 → s ∉ Set.Icc (-1 : ℝ) 1 →
      |Real.cos s| ≤ Real.cos 1 := fun s hs1 hs2 hs0 ↦ by
    have habs_gt : 1 < |s| := not_le.mp fun hle ↦ hs0 (abs_le.mp hle)
    have habs_le : |s| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith, hs2⟩
    have hnn : 0 ≤ Real.cos |s| := by
      rw [← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg s, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs_le
    rw [← Real.cos_abs s, abs_of_nonneg hnn]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨abs_nonneg s, by linarith [Real.pi_pos]⟩ habs_gt.le
  rcases le_or_gt t (Real.pi / 2) with hle | hgt
  · exact hhalf t ht.1 hle h0
  · have h := hhalf (t - Real.pi) (by linarith [hgt]) (by linarith [ht.2])
      (fun hs ↦ hpi ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have heq : Real.cos t = -Real.cos (t - Real.pi) := by
      conv_lhs => rw [show t = (t - Real.pi) + Real.pi by ring]
      exact Real.cos_add_pi _
    rwa [heq, abs_neg]

private lemma abs_walkCharFun_le_spectralGap (d : ℕ) [NeZero d] {θ : Fin d → ℝ}
    (hfull : θ ∈ fullCube d) (h0 : θ ∉ unitCube d) (hpi : θ ∉ piCube d) :
    |walkCharFun d θ| ≤ 1 - (1 - Real.cos 1) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_ge1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [walkCharFun, abs_mul, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_le_iff₀ hd_pos,
    show (d : ℝ) * (1 - (1 - Real.cos 1) / (d : ℝ)) = (d : ℝ) - 1 + Real.cos 1 by field_simp; ring]
  by_cases hall : ∀ i : Fin d,
      θ i ∈ Set.Icc (-1 : ℝ) 1 ∨ θ i ∈ Set.Icc (Real.pi - 1) (Real.pi + 1)
  · obtain ⟨k, hk0⟩ : ∃ k : Fin d, θ k ∉ Set.Icc (-1 : ℝ) 1 := by
      by_contra h; push Not at h; exact h0 fun i _ ↦ h i
    obtain ⟨j, hjpi⟩ : ∃ j : Fin d, θ j ∉ Set.Icc (Real.pi - 1) (Real.pi + 1) := by
      by_contra h; push Not at h; exact hpi fun i _ ↦ h i
    have hkpi := (hall k).resolve_left hk0; have hj0 := (hall j).resolve_right hjpi
    have hcj := cos_mem_Icc_of_mem_Icc hj0; have hck := cos_mem_Icc_of_mem_pi_Icc hkpi
    have hpair : |Real.cos (θ j) + Real.cos (θ k)| ≤ 1 - Real.cos 1 :=
      abs_le.mpr ⟨by linarith [hcj.1, hck.1], by linarith [hcj.2, hck.2]⟩
    classical
    have hk_mem : k ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨fun h : k = j ↦ hjpi (h ▸ hkpi), Finset.mem_univ k⟩
    have hd2 : 2 ≤ d := by
      have hc := Finset.card_erase_lt_of_mem hk_mem
      have hc1 := Finset.card_erase_of_mem (Finset.mem_univ j)
      rw [Finset.card_univ, Fintype.card_fin] at hc1; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hk_mem, ← add_assoc]
    have hrest : |∑ i ∈ (Finset.univ.erase j).erase k, Real.cos (θ i)| ≤ ((d - 2 : ℕ) : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        Real.abs_cos_le_one (θ i)).trans_eq (by
          rw [Finset.sum_const, Finset.card_erase_of_mem hk_mem,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            nsmul_one, show d - 1 - 1 = d - 2 by omega]))
    linarith [(abs_add_le (Real.cos (θ j) + Real.cos (θ k))
      (∑ i ∈ (Finset.univ.erase j).erase k, Real.cos (θ i))).trans (add_le_add hpair hrest),
      cos_one_pos, show ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 by rw [Nat.cast_sub hd2, Nat.cast_ofNat]]
  · push Not at hall; obtain ⟨j₀, hj0, hjpi⟩ := hall
    have hcj₀ := abs_cos_le_cos_one_of_off_subcubes (hfull j₀ trivial) hj0 hjpi
    classical
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : |∑ i ∈ Finset.univ.erase j₀, Real.cos (θ i)| ≤ ((d - 1 : ℕ) : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        Real.abs_cos_le_one (θ i)).trans_eq (by rw [Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
          nsmul_one]))
    linarith [(abs_add_le (Real.cos (θ j₀))
      (∑ i ∈ Finset.univ.erase j₀, Real.cos (θ i))).trans (add_le_add hcj₀ hrest),
      show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub hd_ge1, Nat.cast_one]]

private lemma spectralGap_remainder_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ z : Fin d → ℤ,
      |(2 * Real.pi)⁻¹ ^ d * ∫ θ in fullCube d \ (unitCube d ∪ piCube d),
          walkCharFun d θ ^ n * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)| ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  set α : ℝ := (1 - Real.cos 1) / (d : ℝ)
  have hα_pos : 0 < α := div_pos (sub_pos.mpr cos_one_lt_one) hd_pos
  have hα_lt1 : α < 1 := (div_lt_one hd_pos).mpr (by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    linarith [cos_one_pos])
  set ρ : ℝ := 1 - α; have hρ_nonneg : 0 ≤ ρ := sub_nonneg.mpr hα_lt1.le
  refine ⟨((d + 2)! : ℝ) / α ^ (d + 2), by positivity, fun {n} hn z ↦ ?_⟩
  set rem : Set (Fin d → ℝ) := fullCube d \ (unitCube d ∪ piCube d)
  let f : (Fin d → ℝ) → ℝ := fun θ ↦ walkCharFun d θ ^ n * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)
  have hm_rem : MeasurableSet rem := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).diff
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).union
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
  have hint : IntegrableOn f rem :=
    ((Continuous.continuousOn (by dsimp only [f, walkCharFun]; fun_prop)).integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set Set.sdiff_subset
  have hvol_full : volume (fullCube d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    rw [fullCube, MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [torusInterval, Real.volume_Icc,
      show (3 * Real.pi / 2 : ℝ) - (-Real.pi / 2) = 2 * Real.pi by ring, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow Real.two_pi_pos.le]
  have hvol_rem_lt : volume rem < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) (hvol_full ▸ ENNReal.ofReal_lt_top)
  have hvol_real_le : volume.real rem ≤ (2 * Real.pi) ^ d := ENNReal.toReal_le_of_le_ofReal
    (by positivity) ((measure_mono Set.sdiff_subset).trans_eq hvol_full)
  have hint_le : |∫ θ in rem, f θ| ≤ ρ ^ n * (2 * Real.pi) ^ d := by
    have h1 : |∫ θ in rem, f θ| ≤ ∫ θ in rem, |f θ| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    have h2 : ∫ θ in rem, |f θ| ≤ ∫ _θ in rem, ρ ^ n :=
      setIntegral_mono_on hint.abs (integrableOn_const hvol_rem_lt.ne) hm_rem fun θ hθ ↦ by
        dsimp only [f]; rw [abs_mul, abs_pow]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
          (pow_le_pow_left₀ (abs_nonneg _) (abs_walkCharFun_le_spectralGap d hθ.1
            (fun h ↦ hθ.2 (Or.inl h)) (fun h ↦ hθ.2 (Or.inr h))) n)
    refine (h1.trans h2).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm (ρ ^ n)]
    exact mul_le_mul_of_nonneg_right hvol_real_le (by positivity)
  have hρ_le : ρ ≤ Real.exp (-α) := by dsimp only [ρ]; linarith [Real.add_one_le_exp (-α)]
  have hρ_exp : ρ ^ n ≤ Real.exp (-α * (n : ℝ)) :=
    (pow_le_pow_left₀ hρ_nonneg hρ_le n).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr Real.two_pi_pos) d)]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans ?_
  rw [inv_pow, mul_comm (ρ ^ n), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d Real.two_pi_pos.ne'), one_mul]
  exact hρ_exp.trans (exp_neg_mul_nat_le_div_rpow d hα_pos hn)

end SubcubesAndSpectralGap

section GaussianComparison

private lemma integrable_prod_gaussian (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun θ : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * (θ i) ^ 2)) := by
  rw [MeasureTheory.volume_pi]
  exact Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-b * t ^ 2))
    fun _ ↦ integrable_exp_neg_mul_sq hb

private lemma integral_prod_gaussian (d : ℕ) (b : ℝ) :
    ∫ θ : Fin d → ℝ, ∏ i : Fin d, Real.exp (-b * (θ i) ^ 2) = (Real.sqrt (Real.pi / b)) ^ d := by
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-b * t ^ 2)), Fintype.card_fin,
    integral_gaussian b]

private lemma integrable_gaussian_cos (d : ℕ) {b : ℝ} (hb : 0 < b) (z : Fin d → ℤ) :
    Integrable (fun θ : Fin d → ℝ ↦
      Real.exp (-b * ∑ j : Fin d, (θ j) ^ 2) * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)) := by
  refine (integrable_prod_gaussian d hb).mono' (by fun_prop) (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans_eq
    (by rw [← Real.exp_sum, Finset.mul_sum])

private lemma abs_pow_sub_pow_le {a b M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b)
    (hbM : b ≤ M) (n : ℕ) : |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b| * M ^ (n - 1) := by
  have hM : 0 ≤ M := ha0.trans haM
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | k
    · simp
    · rw [pow_succ' a (k + 1), pow_succ' b (k + 1), show a * a ^ (k + 1) - b * b ^ (k + 1) =
        (a - b) * a ^ (k + 1) + b * (a ^ (k + 1) - b ^ (k + 1)) by ring, Nat.add_sub_cancel]
      have h1 : |(a - b) * a ^ (k + 1)| ≤ |a - b| * M ^ (k + 1) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg ha0 _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 haM _) (abs_nonneg _)
      have h2 : |b * (a ^ (k + 1) - b ^ (k + 1))| ≤ ((k + 1 : ℕ) : ℝ) * |a - b| * M ^ (k + 1) := by
        rw [abs_mul, abs_of_nonneg hb0]; refine (mul_le_mul hbM ih (abs_nonneg _) hM).trans_eq ?_
        rw [Nat.add_sub_cancel, show M * (((k + 1 : ℕ) : ℝ) * |a - b| * M ^ k) =
          ((k + 1 : ℕ) : ℝ) * |a - b| * (M * M ^ k) by ring, ← pow_succ']
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

private lemma walkCharFun_unitCube_bounds (d : ℕ) [NeZero d] {θ : Fin d → ℝ}
    (hθ : θ ∈ unitCube d) :
    let S := ∑ j : Fin d, (θ j) ^ 2
    0 ≤ walkCharFun d θ ∧ walkCharFun d θ ≤ Real.exp (-S / (4 * (d : ℝ))) ∧
      |walkCharFun d θ - Real.exp (-S / (2 * (d : ℝ)))| ≤ ∑ j : Fin d, (θ j) ^ 4 := by
  intro S; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hj_abs (j : Fin d) : |θ j| ≤ 1 := abs_le.mpr (hθ j trivial)
  have hj_sq (j : Fin d) : (θ j) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hj_abs j)
  have hj_cos_bound (j : Fin d) : |Real.cos (θ j) - (1 - (θ j) ^ 2 / 2)| ≤ (θ j) ^ 4 * (5 / 96) :=
    by simpa only [show |θ j| ^ 4 = (θ j) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]]
      using Real.cos_bound (hj_abs j)
  have hφ_nonneg : 0 ≤ walkCharFun d θ := mul_nonneg (inv_nonneg.mpr hd_pos.le)
    (Finset.sum_nonneg fun j _ ↦ (cos_mem_Icc_of_mem_Icc (hθ j trivial)).1.trans' cos_one_pos.le)
  have hφ_upper : walkCharFun d θ ≤ Real.exp (-S / (4 * (d : ℝ))) := by
    have hcos_le (j : Fin d) : Real.cos (θ j) ≤ 1 - (θ j) ^ 2 / 4 := by
      have h1 := (abs_sub_le_iff.mp (hj_cos_bound j)).1
      nlinarith [show (θ j) ^ 4 ≤ (θ j) ^ 2 by nlinarith [hj_sq j, sq_nonneg (θ j)]]
    have hsum_le : walkCharFun d θ ≤ 1 - S / (4 * (d : ℝ)) := by
      rw [walkCharFun]; refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcos_le j)
        (by positivity)).trans_eq ?_
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_one, ← Finset.sum_div, S]; field_simp
    linarith [Real.add_one_le_exp (-S / (4 * (d : ℝ))),
      show -S / (4 * (d : ℝ)) + 1 = 1 - S / (4 * (d : ℝ)) by ring]
  refine ⟨hφ_nonneg, hφ_upper, ?_⟩
  have h4nn : 0 ≤ ∑ j : Fin d, (θ j) ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpart1 : |walkCharFun d θ - (1 - S / (2 * (d : ℝ)))| ≤ (1 / 2) * ∑ j : Fin d, (θ j) ^ 4 := by
    have heq : walkCharFun d θ - (1 - S / (2 * (d : ℝ))) =
        ((d : ℝ))⁻¹ * ∑ j : Fin d, (Real.cos (θ j) - (1 - (θ j) ^ 2 / 2)) := by
      rw [walkCharFun]; simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_one, ← Finset.sum_div, S]; field_simp
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
    have hsum_abs : |∑ j : Fin d, (Real.cos (θ j) - (1 - (θ j) ^ 2 / 2))| ≤
        (5 / 96) * ∑ j : Fin d, (θ j) ^ 4 := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hj_cos_bound j).trans_eq (by rw [← Finset.sum_mul]; ring))
    nlinarith [mul_le_mul (inv_le_one_of_one_le₀ hd_ge1) hsum_abs (abs_nonneg _) zero_le_one]
  have hpart2 : |(1 - S / (2 * (d : ℝ))) - Real.exp (-S / (2 * (d : ℝ)))| ≤
      (1 / 2) * ∑ j : Fin d, (θ j) ^ 4 := by
    set u : ℝ := S / (2 * (d : ℝ)); have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hS_le : S ≤ (d : ℝ) := (Finset.sum_le_sum fun j _ ↦ hj_sq j).trans_eq (by simp)
    have hu_nn : 0 ≤ u := div_nonneg hS_nn (by positivity)
    have hu_le1 : |-u| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg hu_nn]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hexp := Real.exp_bound hu_le1 (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hexp
    norm_num [Nat.factorial] at hexp
    have hexp' : |(1 - u) - Real.exp (-u)| ≤ (3 / 4) * u ^ 2 := by
      rw [abs_sub_comm, show 1 - u = 1 + -u by ring]; linarith
    have hcs : S ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, (θ j) ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
        (fun j : Fin d ↦ (θ j) ^ 2)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_one, ← pow_mul, S] using h
    have hu2 : u ^ 2 ≤ (1 / 4) * ∑ j : Fin d, (θ j) ^ 4 := by
      have hdiv : u ^ 2 ≤ (∑ j : Fin d, (θ j) ^ 4) / (4 * (d : ℝ)) := by
        dsimp only [u]; rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hd_pos]
      refine hdiv.trans ?_; rw [div_eq_mul_inv, mul_inv]
      have : (4 : ℝ)⁻¹ * ((d : ℝ))⁻¹ ≤ 1 / 4 := by nlinarith [inv_le_one_of_one_le₀ hd_ge1]
      exact (mul_le_mul_of_nonneg_left this h4nn).trans_eq (mul_comm _ _)
    rw [show -S / (2 * (d : ℝ)) = -u by dsimp [u]; ring]; linarith
  exact (abs_sub_le (walkCharFun d θ) (1 - S / (2 * (d : ℝ)))
    (Real.exp (-S / (2 * (d : ℝ))))).trans (by linarith)

private lemma pow4_mul_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    t ^ 4 * Real.exp (-c * t ^ 2) ≤ (8 / c ^ 2) * Real.exp (-(c / 2) * t ^ 2) := by
  set u : ℝ := c * t ^ 2 / 2; have hu : 0 ≤ u := by dsimp [u]; positivity
  have hsum : u ^ 2 / 2 ≤ Real.exp u := by
    have h := (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by decide : 2 < 3))).trans (Real.sum_le_exp_of_nonneg hu 3)
    norm_num [Nat.factorial] at h; exact h
  have ht4 : t ^ 4 ≤ (8 / c ^ 2) * Real.exp u := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < c ^ 2)]
    linarith [show c ^ 2 * t ^ 4 / 8 = u ^ 2 / 2 by dsimp [u]; ring]
  exact (mul_le_mul_of_nonneg_right ht4 (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; dsimp [u]; congr 2; ring)

private lemma gaussian_comparison_unitCube_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ z : Fin d → ℤ,
      |2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ in unitCube d,
          (walkCharFun d θ ^ n - Real.exp (-(n : ℝ) * (∑ j, (θ j) ^ 2) / (2 * (d : ℝ)))) *
            Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)| ≤ C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  set K : ℝ := 2 * (2 * Real.pi)⁻¹ ^ d *
    (512 * (d : ℝ) ^ 3 * (Real.sqrt (16 * (d : ℝ) * Real.pi)) ^ d)
  refine ⟨K, by dsimp [K]; positivity, fun {n} hn z ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set c : ℝ := (n : ℝ) / (8 * (d : ℝ))
  have hc_pos : 0 < c := div_pos hn_pos (by positivity)
  let dom : (Fin d → ℝ) → ℝ :=
    fun θ ↦ ((n : ℝ) * (8 * (d : ℝ) / c ^ 2)) * ∏ i : Fin d, Real.exp (-(c / 2) * (θ i) ^ 2)
  have hdom_int : Integrable dom := (integrable_prod_gaussian d (half_pos hc_pos)).const_mul _
  let diff : (Fin d → ℝ) → ℝ := fun θ ↦
    (walkCharFun d θ ^ n - Real.exp (-(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ)))) *
      Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)
  have hdiff_int : IntegrableOn diff (unitCube d) :=
    (Continuous.continuousOn (by dsimp only [diff, walkCharFun]; fun_prop)).integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hpt (θ : Fin d → ℝ) (hθ : θ ∈ unitCube d) : |diff θ| ≤ dom θ := by
    set S : ℝ := ∑ j : Fin d, (θ j) ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨hφ0, hφM, hφ_err⟩ := walkCharFun_unitCube_bounds d hθ
    have hexpM : Real.exp (-S / (2 * (d : ℝ))) ≤ Real.exp (-S / (4 * (d : ℝ))) :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ S / (d : ℝ) := div_nonneg hS_nn hd_pos.le
        linarith [show -S / (2 * (d : ℝ)) = -(1 / 2) * (S / (d : ℝ)) by ring,
          show -S / (4 * (d : ℝ)) = -(1 / 4) * (S / (d : ℝ)) by ring])
    have hpow := abs_pow_sub_pow_le hφ0 hφM (Real.exp_pos _).le hexpM n
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul,
      show (n : ℝ) * (-S / (2 * (d : ℝ))) = -(n : ℝ) * S / (2 * (d : ℝ)) by ring] at hpow
    have hn_sub : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
    have hMpow : Real.exp (((n - 1 : ℕ) : ℝ) * (-S / (4 * (d : ℝ)))) ≤ Real.exp (-c * S) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right hn_sub
          (div_nonneg hS_nn (by positivity : (0 : ℝ) ≤ 4 * d))
        dsimp [c]; linarith [show ((n - 1 : ℕ) : ℝ) * (-S / (4 * (d : ℝ))) =
          -(((n - 1 : ℕ) : ℝ) * (S / (4 * (d : ℝ)))) by ring,
          show (n : ℝ) / 2 * (S / (4 * (d : ℝ))) = (n : ℝ) / (8 * (d : ℝ)) * S by ring])
    have hstep1 : |diff θ| ≤ (n : ℝ) * ((∑ j : Fin d, (θ j) ^ 4) * Real.exp (-c * S)) := by
      dsimp only [diff]; rw [abs_mul, ← mul_assoc]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (hpow.trans (mul_le_mul (mul_le_mul_of_nonneg_left hφ_err hn_pos.le) hMpow
          (Real.exp_pos _).le (by positivity)))
    have hstep2 : (∑ j : Fin d, (θ j) ^ 4) * Real.exp (-c * S) ≤
        (8 * (d : ℝ) / c ^ 2) * ∏ i : Fin d, Real.exp (-(c / 2) * (θ i) ^ 2) := by
      have hterm (j : Fin d) : (θ j) ^ 4 * Real.exp (-c * S) ≤
          (8 / c ^ 2) * ∏ i : Fin d, Real.exp (-(c / 2) * (θ i) ^ 2) := by
        rw [show Real.exp (-c * S) = ∏ i : Fin d, Real.exp (-c * (θ i) ^ 2) by
            dsimp [S]; rw [← Real.exp_sum, Finset.mul_sum],
          ← Finset.mul_prod_erase Finset.univ
            (fun i ↦ Real.exp (-c * (θ i) ^ 2)) (Finset.mem_univ j), ← mul_assoc]
        have hrest : ∏ i ∈ Finset.univ.erase j, Real.exp (-c * (θ i) ^ 2) ≤
            ∏ i ∈ Finset.univ.erase j, Real.exp (-(c / 2) * (θ i) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (θ i), hc_pos])
        refine (mul_le_mul (pow4_mul_exp_neg_sq_le hc_pos (θ j)) hrest
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by positivity)).trans_eq ?_
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ
          (fun i ↦ Real.exp (-(c / 2) * (θ i) ^ 2)) (Finset.mem_univ j)]
      rw [Finset.sum_mul]; exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hstep1.trans
      ((mul_le_mul_of_nonneg_left hstep2 hn_pos.le).trans_eq (by dsimp [dom]; ring))
  have hint_bound := abs_setIntegral_le_integral
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hdiff_int hdom_int
    (fun _ ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)) hpt
  have hdom_eval : ∫ θ : Fin d → ℝ, dom θ = 512 * (d : ℝ) ^ 3 *
      (Real.sqrt (16 * (d : ℝ) * Real.pi)) ^ d / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
    dsimp only [dom]; rw [integral_const_mul, integral_prod_gaussian d (c / 2)]
    rw [show (n : ℝ) * (8 * (d : ℝ) / c ^ 2) = 512 * (d : ℝ) ^ 3 / (n : ℝ) by
        dsimp only [c]; field_simp; ring,
      show (Real.sqrt (Real.pi / (c / 2))) ^ d =
        (Real.sqrt (16 * (d : ℝ) * Real.pi)) ^ d / (n : ℝ) ^ ((d : ℝ) / 2) by
        rw [show Real.pi / (c / 2) = (16 * (d : ℝ) * Real.pi) / (n : ℝ) by
            dsimp only [c]; field_simp; ring, Real.sqrt_div (by positivity), div_pow,
          Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          show (1 : ℝ) / 2 * (d : ℕ) = (d : ℝ) / 2 by ring],
      div_mul_div_comm]
    congr 1; nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos, add_comm]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 * Real.pi)⁻¹ ^ d)]
  exact (mul_le_mul_of_nonneg_left (hint_bound.trans_eq hdom_eval) (by positivity)).trans_eq
    (by dsimp [K]; ring)

private lemma gaussian_tail_compl_unitCube_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ z : Fin d → ℤ,
      |2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ in (unitCube d)ᶜ,
          Real.exp (-(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ))) *
            Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)| ≤ C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  set a : ℝ := 1 / (4 * (d : ℝ))
  have ha_pos : 0 < a := by dsimp [a]; positivity
  set K : ℝ := 2 * (2 * Real.pi)⁻¹ ^ d *
    (((d + 2)! : ℝ) / a ^ (d + 2) * (Real.sqrt (Real.pi / a)) ^ d)
  refine ⟨K, by dsimp [K]; positivity, fun {n} hn z ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set b : ℝ := (n : ℝ) / (4 * (d : ℝ))
  have hb_pos : 0 < b := div_pos hn_pos (by positivity)
  have ha_le_b : a ≤ b := div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hn) (by positivity)
  let g : (Fin d → ℝ) → ℝ := fun θ ↦
    Real.exp (-(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ))) *
      Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)
  let dom : (Fin d → ℝ) → ℝ := fun θ ↦ Real.exp (-b) * ∏ i : Fin d, Real.exp (-b * (θ i) ^ 2)
  have hdom_int : Integrable dom := (integrable_prod_gaussian d hb_pos).const_mul _
  have hg_int : Integrable g := (integrable_gaussian_cos d (by positivity : 0 < 2 * b) z).congr
    (ae_of_all _ fun θ ↦ by dsimp [g, b]; congr 2; ring)
  have hpt (θ : Fin d → ℝ) (hθ : θ ∈ (unitCube d)ᶜ) : |g θ| ≤ dom θ := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, θ j₀ ∉ Set.Icc (-1 : ℝ) 1 := by
      by_contra h; push Not at h; exact hθ fun j _ ↦ h j
    have hj₀_abs : 1 < |θ j₀| := not_le.mp fun hle ↦ hj₀ (abs_le.mp hle)
    have hS_ge1 : 1 ≤ ∑ j : Fin d, (θ j) ^ 2 :=
      (show (1 : ℝ) ≤ (θ j₀) ^ 2 by rw [← sq_abs]; nlinarith).trans
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ i)) (Finset.mem_univ j₀))
    dsimp only [g, dom]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul_b := mul_le_mul_of_nonneg_left hS_ge1 hb_pos.le
    linarith [show -(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ)) =
      -2 * (b * ∑ j : Fin d, (θ j) ^ 2) by dsimp [b]; ring]
  have hint_le : |∫ θ in (unitCube d)ᶜ, g θ| ≤
      Real.exp (-a * (n : ℝ)) * (Real.sqrt (Real.pi / a)) ^ d := by
    refine (abs_setIntegral_le_integral
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).compl hg_int.integrableOn hdom_int
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      hpt).trans ?_
    dsimp only [dom]; rw [integral_const_mul, integral_prod_gaussian d b,
      show -b = -a * (n : ℝ) by dsimp [a, b]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le ha_pos ha_le_b)) d)
      (Real.exp_pos _).le
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 * Real.pi)⁻¹ ^ d)]
  exact (mul_le_mul_of_nonneg_left
    (hint_le.trans (mul_le_mul_of_nonneg_right (exp_neg_mul_nat_le_div_rpow d ha_pos hn)
      (by positivity))) (by positivity)).trans_eq (by dsimp [K]; ring)

private lemma integral_gaussian_cos_nd (d : ℕ) [NeZero d] {n : ℕ} (hn : 1 ≤ n) (z : Fin d → ℤ) :
    2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ : Fin d → ℝ,
        Real.exp (-(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ))) *
          Real.cos (∑ j : Fin d, (z j : ℝ) * θ j) =
      latticeLocalCLTConst d / (n : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (-(d : ℝ) * latticeNormSq z / (2 * (n : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set s : ℝ := (n : ℝ) / (d : ℝ)
  have hs_pos : 0 < s := div_pos hn_pos hd_pos
  let F : Fin d → ℝ → ℂ := fun j t ↦
    ((Real.exp (-s * t ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (z j : ℂ) * (t : ℂ))
  have hF_int (j : Fin d) : Integrable (F j) :=
    (integrable_exp_neg_mul_sq (half_pos hs_pos)).mono' (by dsimp [F]; fun_prop)
      (ae_of_all _ fun t ↦ by
        dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), show Complex.I * (z j : ℂ) * (t : ℂ) =
            (((z j : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_of_eq (by congr 1; ring))
  have hprod_int : Integrable (fun θ : Fin d → ℝ ↦ ∏ j : Fin d, F j (θ j)) := by
    rw [MeasureTheory.volume_pi]; exact Integrable.fintype_prod_dep hF_int
  have hF_eval (j : Fin d) : ∫ t : ℝ, F j t =
      (((2 * Real.pi / s) ^ ((1 : ℝ) / 2) * Real.exp (-(z j : ℝ) ^ 2 / (2 * s)) : ℝ) : ℂ) := by
    have hb : (0 : ℝ) < ((s / 2 : ℝ) : ℂ).re := by simpa using half_pos hs_pos
    rw [integral_congr_ae (ae_of_all _ fun t ↦ show F j t =
        Complex.exp (Complex.I * ((z j : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((s / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) by
        dsimp [F]; rw [Complex.ofReal_exp, mul_comm]; congr 2; push_cast; ring),
      fourierIntegral_gaussian hb ((z j : ℝ) : ℂ),
      show ((Real.pi : ℂ) / ((s / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        (((2 * Real.pi / s) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) by
        rw [show (Real.pi : ℂ) / ((s / 2 : ℝ) : ℂ) = ((2 * Real.pi / s : ℝ) : ℂ) by
            push_cast; field_simp, Complex.ofReal_cpow (by positivity)]; push_cast; rfl,
      show Complex.exp (-((z j : ℝ) : ℂ) ^ 2 / (4 * ((s / 2 : ℝ) : ℂ))) =
        ((Real.exp (-(z j : ℝ) ^ 2 / (2 * s)) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp; ring, ← Complex.ofReal_mul]
  have hre_lhs : (∫ θ : Fin d → ℝ, ∏ j : Fin d, F j (θ j)).re = ∫ θ : Fin d → ℝ,
      Real.exp (-(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ))) *
        Real.cos (∑ j : Fin d, (z j : ℝ) * θ j) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hprod_int]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    have hprod_pt : ∏ j : Fin d, F j (θ j) =
        ((Real.exp (-(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ))) : ℝ) : ℂ) *
          Complex.exp (((∑ j : Fin d, (z j : ℝ) * θ j : ℝ) : ℂ) * Complex.I) := by
      dsimp only [F]
      rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Complex.exp_sum]
      congr 1
      · congr 2; simp only [← Finset.sum_div, ← Finset.mul_sum, s]; field_simp
      · congr 1; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only; rw [Complex.reCLM_apply, hprod_pt, Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hc_rhs : ∫ θ : Fin d → ℝ, ∏ j : Fin d, F j (θ j) =
      ((((2 * Real.pi / s) ^ ((1 : ℝ) / 2)) ^ d *
        Real.exp (-(d : ℝ) * latticeNormSq z / (2 * (n : ℝ))) : ℝ) : ℂ) := by
    rw [integral_fintype_prod_volume_eq_prod F]; simp_rw [hF_eval]
    rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum]; congr 3
    rw [latticeNormSq_def, show ∑ j : Fin d, -(z j : ℝ) ^ 2 / (2 * s) =
      -(∑ j : Fin d, (z j : ℝ) ^ 2) / (2 * s) by
        simp_rw [neg_div]; rw [Finset.sum_neg_distrib, ← Finset.sum_div]]
    dsimp only [s]; field_simp
  rw [show (∫ θ : Fin d → ℝ, Real.exp (-(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ))) *
        Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)) = ((2 * Real.pi / s) ^ ((1 : ℝ) / 2)) ^ d *
        Real.exp (-(d : ℝ) * latticeNormSq z / (2 * (n : ℝ))) by
      rw [← hre_lhs, hc_rhs, Complex.ofReal_re], ← mul_assoc]
  congr 1; have h2pi := Real.two_pi_pos
  have hpow1 : ((2 * Real.pi / s) ^ ((1 : ℝ) / 2)) ^ d =
      (2 * Real.pi) ^ ((d : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 : ℝ) / 2 * (d : ℕ) = (d : ℝ) / 2 by ring,
      show 2 * Real.pi / s = (2 * Real.pi * (d : ℝ)) / (n : ℝ) by dsimp [s]; field_simp,
      Real.div_rpow (by positivity) hn_pos.le, Real.mul_rpow h2pi.le hd_pos.le]
  have hpow2 : (2 * Real.pi)⁻¹ ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2) =
      ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ := by
    rw [inv_pow, ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_neg h2pi.le,
      ← Real.rpow_add h2pi, show -(d : ℝ) + (d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.rpow_neg h2pi.le]
  rw [hpow1, latticeLocalCLTConst_def, Real.div_rpow hd_pos.le h2pi.le]
  calc 2 * (2 * Real.pi)⁻¹ ^ d *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ ((d : ℝ) / 2))
      = 2 * ((2 * Real.pi)⁻¹ ^ d * (2 * Real.pi) ^ ((d : ℝ) / 2)) *
          (d : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ ((d : ℝ) / 2) := by ring
    _ = 2 * ((d : ℝ) ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ ((d : ℝ) / 2)) /
          (n : ℝ) ^ ((d : ℝ) / 2) := by rw [hpow2, div_eq_mul_inv]; ring

end GaussianComparison

section MainTheorems

/-- **Lawler's discrete-time local central limit theorem on `ℤᵈ`**: for every dimension `d ≥ 1`
(`[NeZero d]`), there exists `C > 0` such that for all `1 ≤ n` and all `x, y : Fin d → ℤ`
satisfying the bipartite parity condition `Even (n + intL1Dist x y)`, the `n`-step transition
probability `latticeWalkProb d n x y` differs from
`latticeLocalCLTConst d / n ^ (d / 2) * exp (-d * latticeNormSq (y - x) / (2 * n))`
by at most `C / n ^ (d / 2 + 1)`. -/
theorem exists_latticeWalk_local_clt_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x y : Fin d → ℤ,
      Even (n + intL1Dist x y) →
      |latticeWalkProb d n x y -
          latticeLocalCLTConst d / (n : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-(d : ℝ) * (latticeNormSq (y - x) : ℝ) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  obtain ⟨C₁, hC₁, hrem⟩ := spectralGap_remainder_bound d
  obtain ⟨C₂, hC₂, hcomp⟩ := gaussian_comparison_unitCube_bound d
  obtain ⟨C₃, hC₃, htail⟩ := gaussian_tail_compl_unitCube_bound d
  have hconst_pos := latticeLocalCLTConst_pos d
  set C : ℝ := max (1 + latticeLocalCLTConst d) (C₁ + C₂ + C₃)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {n} hn x y heven ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, Real.one_rpow, Real.one_rpow, div_one, div_one]
    have hp_le1 : latticeWalkProb d 1 x y ≤ 1 := latticeWalkProb_le_one d 1 x y
    have hg_nonneg : 0 ≤ latticeLocalCLTConst d *
        Real.exp (-(d : ℝ) * latticeNormSq (y - x) / (2 * 1)) := by positivity
    have hg_le : latticeLocalCLTConst d *
        Real.exp (-(d : ℝ) * latticeNormSq (y - x) / (2 * 1)) ≤ latticeLocalCLTConst d :=
      mul_le_of_le_one_right hconst_pos.le (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [latticeNormSq_nonneg (y - x), Nat.cast_nonneg (α := ℝ) d]) (by norm_num)))
    refine ((abs_sub _ _).trans ?_).trans (le_max_left _ _)
    rw [abs_of_nonneg (latticeWalkProb_nonneg d 1 x y), abs_of_nonneg hg_nonneg]; exact add_le_add hp_le1 hg_le
  · set z : Fin d → ℤ := y - x
    have htrans : latticeWalkProb d n x y = latticeWalkProb d n 0 z := by
      rw [← latticeWalkProb_add_right d n 0 z x, zero_add, sub_add_cancel]
    have heven_z : Even (n + intL1Norm z) := by
      rwa [intL1Dist_comm, intL1Dist_def] at heven
    let f : (Fin d → ℝ) → ℝ := fun θ ↦ walkCharFun d θ ^ n * Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)
    let g : (Fin d → ℝ) → ℝ := fun θ ↦
      Real.exp (-(n : ℝ) * (∑ j : Fin d, (θ j) ^ 2) / (2 * (d : ℝ))) *
        Real.cos (∑ j : Fin d, (z j : ℝ) * θ j)
    have hm_full : MeasurableSet (fullCube d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hm0 : MeasurableSet (unitCube d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hmpi : MeasurableSet (piCube d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hf_int : IntegrableOn f (fullCube d) :=
      (Continuous.continuousOn (by dsimp only [f, walkCharFun]; fun_prop)).integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hg_int : Integrable g := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      exact (integrable_gaussian_cos d (by positivity : 0 < (n : ℝ) / (2 * (d : ℝ))) z).congr
        (ae_of_all _ fun θ ↦ by dsimp [g]; congr 2; ring)
    have hsub_union : unitCube d ∪ piCube d ⊆ fullCube d :=
      Set.union_subset (unitCube_subset_fullCube d) (piCube_subset_fullCube d)
    have hsplit_full : ∫ θ in fullCube d, f θ =
        2 * (∫ θ in unitCube d, f θ) + ∫ θ in fullCube d \ (unitCube d ∪ piCube d), f θ := by
      have hu : (unitCube d ∪ piCube d) ∪ (fullCube d \ (unitCube d ∪ piCube d)) = fullCube d :=
        Set.union_sdiff_cancel hsub_union
      conv_lhs => rw [← hu]
      rw [setIntegral_union disjoint_sdiff_self_right (hm_full.diff (hm0.union hmpi))
          (hf_int.mono_set hsub_union) (hf_int.mono_set Set.sdiff_subset),
        setIntegral_union (disjoint_unitCube_piCube d) hmpi
          (hf_int.mono_set (unitCube_subset_fullCube d))
          (hf_int.mono_set (piCube_subset_fullCube d)),
        setIntegral_piCube_eq_unitCube d heven_z, two_mul]
    have hdecomp : latticeWalkProb d n x y - latticeLocalCLTConst d /
          (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(d : ℝ) * latticeNormSq z / (2 * (n : ℝ))) =
        ((2 * Real.pi)⁻¹ ^ d * ∫ θ in fullCube d \ (unitCube d ∪ piCube d), f θ) +
          (2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ in unitCube d, (f θ - g θ)) -
          (2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ in (unitCube d)ᶜ, g θ) := by
      rw [htrans, latticeWalk_pow_real_zero_eq_setIntegral_fullCube d n z,
        ← integral_gaussian_cos_nd d hn z]
      change (2 * Real.pi)⁻¹ ^ d * (∫ θ in fullCube d, f θ) -
        2 * (2 * Real.pi)⁻¹ ^ d * (∫ θ : Fin d → ℝ, g θ) = _
      rw [hsplit_full, (integral_add_compl hm0 hg_int).symm,
        integral_sub (hf_int.mono_set (unitCube_subset_fullCube d)) hg_int.integrableOn]; ring
    have hb2 : |2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ in unitCube d, (f θ - g θ)| ≤
        C₂ / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
      simpa only [f, g, sub_mul] using hcomp (Nat.succ_le_of_lt hn2) z
    rw [hdecomp]
    have htri1 := abs_sub
      (((2 * Real.pi)⁻¹ ^ d * ∫ θ in fullCube d \ (unitCube d ∪ piCube d), f θ) +
        (2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ in unitCube d, (f θ - g θ)))
      (2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ in (unitCube d)ᶜ, g θ)
    have htri2 := abs_add_le
      ((2 * Real.pi)⁻¹ ^ d * ∫ θ in fullCube d \ (unitCube d ∪ piCube d), f θ)
      (2 * (2 * Real.pi)⁻¹ ^ d * ∫ θ in unitCube d, (f θ - g θ))
    refine (?_ : _ ≤ (C₁ + C₂ + C₃) / (n : ℝ) ^ ((d : ℝ) / 2 + 1)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    linarith [hrem hn z, hb2, htail hn z, show (C₁ + C₂ + C₃) / (n : ℝ) ^ ((d : ℝ) / 2 + 1) =
      C₁ / (n : ℝ) ^ ((d : ℝ) / 2 + 1) + C₂ / (n : ℝ) ^ ((d : ℝ) / 2 + 1) +
        C₃ / (n : ℝ) ^ ((d : ℝ) / 2 + 1) by ring]

/-- Existential positive-constants `(A, B, C)` form of the `d`-dimensional discrete-time local
central limit theorem for `latticeWalk d`. -/
theorem exists_pos_latticeWalk_local_clt (d : ℕ) [NeZero d] :
    ∃ A > 0, ∃ B > 0, ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x y : Fin d → ℤ,
      Even (n + intL1Dist x y) →
      |latticeWalkProb d n x y - A / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-B * (latticeNormSq (y - x) : ℝ) / (n : ℝ))| ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_latticeWalk_local_clt_bound d
  refine ⟨latticeLocalCLTConst d, latticeLocalCLTConst_pos d, (d : ℝ) / 2,
    half_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))), C, hC_pos,
    fun {n} hn x y heven ↦ ?_⟩
  rw [show -((d : ℝ) / 2) * latticeNormSq (y - x) / (n : ℝ) =
    -(d : ℝ) * latticeNormSq (y - x) / (2 * (n : ℝ)) by ring]; exact hbound hn x y heven

private lemma eq_of_abs_sub_le_div_two_mul_sq {u v K : ℝ} (hK : 0 < K)
    (h : ∀ m : ℕ, 1 ≤ m → |u - v| ≤ K / (2 * (m : ℝ) ^ 2)) : u = v := by
  by_contra huv; have hpos : 0 < |u - v| := abs_sub_pos.mpr huv; let m : ℕ := ⌈K / |u - v|⌉₊ + 1
  have hm_gt : K / |u - v| < (m : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil (K / |u - v|)]
  have hm_sq : (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hlt : K / (2 * (m : ℝ) ^ 2) < |u - v| := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hpos).mp (hm_gt.trans_le hm_sq), mul_comm (2 * (m : ℝ) ^ 2) |u - v|]
  exact not_le_of_gt hlt (h m (by omega))

private lemma sum_two_intAxisPoint {d : ℕ} {α : Type*} [AddCommMonoid α] {i₀ i₁ : Fin d}
    (hne : i₀ ≠ i₁) (a b : ℤ) (g : ℤ → α) (hg0 : g 0 = 0) :
    ∑ j : Fin d, g ((intAxisPoint d i₀ a +
      intAxisPoint d i₁ b) j) = g a + g b := by
  classical
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem]
  have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁,
      g ((intAxisPoint d i₀ a + intAxisPoint d i₁ b) j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1, hg0]
  rw [hrest, add_zero]; simp [hne, hne.symm]

/-- **Anisotropy refutation of replacing the Euclidean norm by `intL1Dist` (`2 ≤ d`)**:
in dimensions `d ≥ 2`, there do not exist positive constants `A, B, C > 0` satisfying a local
central limit theorem with `(intL1Dist x y) ^ 2` in place of the squared
Euclidean norm `latticeNormSq (y - x)`. -/
theorem not_exists_latticeWalk_local_clt_intL1Dist {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ A > 0, ∃ B > 0, ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x y : Fin d → ℤ,
      Even (n + intL1Dist x y) →
      |latticeWalkProb d n x y - A / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-B * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ))| ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  rintro ⟨A, -, B, -, C, hC_pos, hL1⟩; have : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, hC₀_pos, hL2⟩ := exists_latticeWalk_local_clt_bound d
  set A₀ : ℝ := latticeLocalCLTConst d; have hA₀_pos : 0 < A₀ := latticeLocalCLTConst_pos d
  set B₀ : ℝ := (d : ℝ) / 2; have hB₀_pos : 0 < B₀ := half_pos (Nat.cast_pos.mpr (by omega))
  have hcmp : ∀ (m : ℕ), 1 ≤ m → ∀ (y : Fin d → ℤ), Even (intL1Norm y) →
      |A * Real.exp (-B * (intL1Norm y : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2)) -
          A₀ * Real.exp (-B₀ * latticeNormSq y / (2 * (m : ℝ) ^ 2))| ≤
        (C + C₀) / (2 * (m : ℝ) ^ 2) := fun m hm y hy ↦ by
    set n : ℕ := 2 * m ^ 2; have hn1 : 1 ≤ n := by dsimp [n]; nlinarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
    have heven : Even (n + intL1Dist 0 y) := by
      rw [intL1Dist_zero_left]; exact (even_two_mul (m ^ 2)).add hy
    have b1 := hL1 hn1 0 y heven; have b2 := hL2 hn1 0 y heven
    rw [intL1Dist_zero_left, abs_sub_comm] at b1
    rw [sub_zero, show -(d : ℝ) * latticeNormSq y / (2 * (n : ℝ)) =
      -B₀ * latticeNormSq y / (n : ℝ) by dsimp [B₀]; ring] at b2
    have htri : |A / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-B * (intL1Norm y : ℝ) ^ 2 / (n : ℝ)) -
        A₀ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-B₀ * latticeNormSq y / (n : ℝ))| ≤
        (C + C₀) / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
      linarith [abs_sub_le (A / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-B * (intL1Norm y : ℝ) ^ 2 / (n : ℝ)))
        (latticeWalkProb d n 0 y)
        (A₀ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-B₀ * latticeNormSq y / (n : ℝ))),
        show (C + C₀) / (n : ℝ) ^ ((d : ℝ) / 2 + 1) =
          C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) + C₀ / (n : ℝ) ^ ((d : ℝ) / 2 + 1) by ring]
    have hrpow_pos : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hmul := mul_le_mul_of_nonneg_left htri hrpow_pos.le
    have hlhs : (n : ℝ) ^ ((d : ℝ) / 2) * |A / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-B * (intL1Norm y : ℝ) ^ 2 / (n : ℝ)) -
        A₀ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-B₀ * latticeNormSq y / (n : ℝ))| =
        |A * Real.exp (-B * (intL1Norm y : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2)) -
          A₀ * Real.exp (-B₀ * latticeNormSq y / (2 * (m : ℝ) ^ 2))| := by
      rw [show A * Real.exp (-B * (intL1Norm y : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2)) -
            A₀ * Real.exp (-B₀ * latticeNormSq y / (2 * (m : ℝ) ^ 2)) =
          (n : ℝ) ^ ((d : ℝ) / 2) * (A / (n : ℝ) ^ ((d : ℝ) / 2) *
              Real.exp (-B * (intL1Norm y : ℝ) ^ 2 / (n : ℝ)) -
            A₀ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-B₀ * latticeNormSq y / (n : ℝ))) by
          rw [← hn_cast]; field_simp [hrpow_pos.ne'], abs_mul, abs_of_pos hrpow_pos]
    have hrhs : (n : ℝ) ^ ((d : ℝ) / 2) * ((C + C₀) / (n : ℝ) ^ ((d : ℝ) / 2 + 1)) =
        (C + C₀) / (2 * (m : ℝ) ^ 2) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one, hn_cast]; field_simp [hrpow_pos.ne']
    rwa [hlhs, hrhs] at hmul
  have hA : A = A₀ := eq_of_abs_sub_le_div_two_mul_sq (add_pos hC_pos hC₀_pos) fun m hm ↦ by
    simpa using hcmp m hm 0 (by simp)
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hB : B = B₀ := by
    have hexp_eq : A₀ * Real.exp (-2 * B) = A₀ * Real.exp (-2 * B₀) :=
      eq_of_abs_sub_le_div_two_mul_sq (add_pos hC_pos hC₀_pos) fun m hm ↦ by
        let y := intAxisPoint d i₀ (2 * (m : ℤ))
        have hl1 : intL1Norm y = 2 * m := by
          dsimp [y]; rw [intL1Norm_intAxisPoint]; omega
        have hsq : latticeNormSq y = 4 * (m : ℝ) ^ 2 := by
          rw [latticeNormSq_def, Finset.sum_eq_single i₀ (fun j _ hj ↦ by dsimp [y]; simp [hj])
            (fun hi ↦ False.elim (hi (Finset.mem_univ i₀)))]; dsimp [y]; simp; ring
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc := hcmp m hm y (by rw [hl1]; exact even_two_mul m)
        rwa [hA, hl1, hsq, Nat.cast_mul, Nat.cast_ofNat,
          show -B * (2 * (m : ℝ)) ^ 2 / (2 * (m : ℝ) ^ 2) = -2 * B by field_simp,
          show -B₀ * (4 * (m : ℝ) ^ 2) / (2 * (m : ℝ) ^ 2) = -2 * B₀ by field_simp; ring] at hc
    linarith [Real.exp_injective (mul_left_cancel₀ hA₀_pos.ne' hexp_eq)]
  have hexp_diag : A₀ * Real.exp (-2 * B₀) = A₀ * Real.exp (-B₀) :=
    eq_of_abs_sub_le_div_two_mul_sq (add_pos hC_pos hC₀_pos) fun m hm ↦ by
      let y := intAxisPoint d i₀ (m : ℤ) +
        intAxisPoint d i₁ (m : ℤ)
      have hl1 : intL1Norm y = 2 * m := by
        rw [intL1Norm_def,
          sum_two_intAxisPoint hi₀₁ (m : ℤ) (m : ℤ) Int.natAbs rfl, Int.natAbs_natCast]; omega
      have hsq : latticeNormSq y = 2 * (m : ℝ) ^ 2 := by
        rw [latticeNormSq_def, sum_two_intAxisPoint hi₀₁ (m : ℤ) (m : ℤ)
          (fun k : ℤ ↦ (k : ℝ) ^ 2) (by simp)]; push_cast; ring
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc := hcmp m hm y (by rw [hl1]; exact even_two_mul m)
      rwa [hA, hB, hl1, hsq, Nat.cast_mul, Nat.cast_ofNat,
        show -B₀ * (2 * (m : ℝ)) ^ 2 / (2 * (m : ℝ) ^ 2) = -2 * B₀ by field_simp,
        show -B₀ * (2 * (m : ℝ) ^ 2) / (2 * (m : ℝ) ^ 2) = -B₀ by field_simp] at hc
  linarith [Real.exp_injective (mul_left_cancel₀ hA₀_pos.ne' hexp_diag)]

/-- **Sharpness of the bipartite parity hypothesis**: in every dimension `d ≥ 1` (`[NeZero d]`),
dropping `Even (n + intL1Dist x y)` from `exists_latticeWalk_local_clt_bound` makes the theorem
false because odd-step return probabilities vanish identically while the Gaussian main term has
order `n ^ (-d / 2)`. -/
theorem not_exists_latticeWalk_local_clt_without_even (d : ℕ) [NeZero d] :
    ¬ ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x y : Fin d → ℤ,
      |latticeWalkProb d n x y - latticeLocalCLTConst d / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-(d : ℝ) * (latticeNormSq (y - x) : ℝ) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  rintro ⟨C, hC_pos, hbound⟩; have hA := latticeLocalCLTConst_pos d
  let m : ℕ := ⌈C / latticeLocalCLTConst d⌉₊ + 1; set n : ℕ := 2 * m + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hb := hbound (by omega : 1 ≤ n) 0 0
  have hodd : latticeWalkProb d n 0 0 = 0 := latticeWalkProb_odd_self d m 0
  have hrpow : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  rw [hodd, sub_self, latticeNormSq_zero, mul_zero, zero_div, Real.exp_zero, mul_one, zero_sub,
    abs_neg, abs_of_pos (div_pos hA hrpow)] at hb
  have hmul := mul_le_mul_of_nonneg_left hb hrpow.le
  rw [mul_div_cancel₀ _ hrpow.ne', Real.rpow_add hn_pos, Real.rpow_one,
    show (n : ℝ) ^ ((d : ℝ) / 2) * (C / ((n : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ))) = C / (n : ℝ) by
      field_simp [hrpow.ne']] at hmul
  have hn_gt : C / latticeLocalCLTConst d < (n : ℝ) := by
    dsimp [n, m]; push_cast; linarith [Nat.le_ceil (C / latticeLocalCLTConst d)]
  linarith [(div_lt_iff₀ hA).mp hn_gt, (le_div_iff₀ hn_pos).mp hmul,
    mul_comm (n : ℝ) (latticeLocalCLTConst d)]

/-- Planar evaluation of the local central limit theorem constant: `latticeLocalCLTConst 2 = 2 / π`.
-/
@[simp]
theorem latticeLocalCLTConst_two : latticeLocalCLTConst 2 = 2 / Real.pi := by
  rw [latticeLocalCLTConst_def, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  field_simp [Real.pi_ne_zero]

/-- Concrete planar diagonal non-vacuity witness at `d = 2`, `n = 2`, `x = 0`, and
`y = e₀ + e₁ = (1, 1) ∈ ℤ²`, jointly satisfying `1 ≤ 2` and `Even (2 + intL1Dist 0 y)` while
exhibiting strictly positive transition probability `1 / 8` and strict separation between
`latticeNormSq (y - 0) = 2` and `(intL1Dist 0 y : ℝ) ^ 2 = 4`. -/
theorem latticeWalk_two_local_clt_diag_witness :
    let y : Fin 2 → ℤ :=
      intAxisPoint 2 0 1 + intAxisPoint 2 1 1
    (1 ≤ (2 : ℕ)) ∧ Even (2 + intL1Dist 0 y) ∧
      latticeWalkProb 2 2 0 y = 1 / 8 ∧ latticeNormSq (y - 0) = 2 ∧
      (intL1Dist 0 y : ℝ) ^ 2 = 4 := by
  intro y
  have hl1 : intL1Dist 0 y = 2 := by
    rw [intL1Dist_zero_left, intL1Norm_def, Fin.sum_univ_two]
    dsimp [y]; decide
  have hsq : latticeNormSq (y - 0) = 2 := by
    rw [sub_zero, latticeNormSq_def, Fin.sum_univ_two]; dsimp [y]; norm_num
  have hprob : latticeWalkProb 2 2 0 y = 1 / 8 := by
    rw [latticeWalkProb_def]
    have hcard : #{w : Fin 2 → Fin 2 × Bool |
        (0 : Fin 2 → ℤ) + ∑ t : Fin 2, latticeSignedBasis 2 (w t) = y} = 2 := by
      let w₀ : Fin 2 → Fin 2 × Bool := ![((0 : Fin 2), true), ((1 : Fin 2), true)]
      let w₁ : Fin 2 → Fin 2 × Bool := ![((1 : Fin 2), true), ((0 : Fin 2), true)]
      have hset : ({w : Fin 2 → Fin 2 × Bool |
          (0 : Fin 2 → ℤ) + ∑ t : Fin 2, latticeSignedBasis 2 (w t) = y} : Finset _) = {w₀, w₁} :=
        by ext w
           simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add, Fin.sum_univ_two,
             Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_two]
           rcases h0 : w 0 with ⟨i0, b0⟩; rcases h1 : w 1 with ⟨i1, b1⟩
           fin_cases i0 <;> fin_cases i1 <;> cases b0 <;> cases b1 <;> simp [y, w₀, w₁]
      rw [hset, Finset.card_pair]; intro h; have := congrFun h 0; simp [w₀, w₁] at this
    rw [hcard]; norm_num
  exact ⟨by omega, by rw [hl1]; decide, hprob, hsq, by rw [hl1]; norm_num⟩

end MainTheorems

end Vendor.PaperLib.ProbabilityTheory
