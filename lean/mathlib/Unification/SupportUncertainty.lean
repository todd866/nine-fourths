import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.ZMod

/-!
# Discrete support uncertainty

For a nonzero function on `ZMod N`, the product of the position and Fourier support
sizes is at least `N`. See D. L. Donoho and P. B. Stark, *Uncertainty Principles and
Signal Recovery*, SIAM J. Appl. Math. 49 (1989), 906–931, doi:10.1137/0149053.

**Reading.** A finite record that pins position sharply must spread in frequency,
and vice versa. Sharpness in either code costs sharpness in the other.
-/

namespace Unification.SupportUncertainty

open Finset ZMod
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

private noncomputable def supportFinset (f : ZMod N → ℂ) : Finset (ZMod N) :=
  (Set.toFinite (Function.support f)).toFinset

@[simp] private theorem mem_supportFinset (f : ZMod N → ℂ) (x : ZMod N) :
    x ∈ supportFinset f ↔ f x ≠ 0 :=
  Set.Finite.mem_toFinset _

private theorem card_supportFinset (f : ZMod N → ℂ) :
    (supportFinset f).card = (Function.support f).ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

private theorem sum_on_support (f : ZMod N → ℂ) (g : ℂ → ℝ) (hg : g 0 = 0) :
    ∑ x ∈ supportFinset f, g (f x) = ∑ x, g (f x) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rwa [show f x = 0 from not_ne_iff.mp (fun h => hx ((mem_supportFinset f x).2 h))]

private theorem norm_stdAddChar (x : ZMod N) : ‖stdAddChar x‖ = 1 := by
  rw [stdAddChar_apply, Circle.norm_coe]

private theorem conj_stdAddChar_neg (x : ZMod N) : conj (stdAddChar (-x)) = stdAddChar x := by
  simp only [stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

/-- Parseval's identity for the counting-measure normalization of `ZMod.dft`.
The inner sum after exchanging the two sums is the inversion formula at `-j`. -/
private theorem dft_sum_norm_sq (f : ZMod N → ℂ) :
    ∑ k, ‖dft f k‖ ^ 2 = (N : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  have hinv (j : ZMod N) : ∑ k, stdAddChar (j * k) * dft f k = (N : ℂ) * f j := by
    simpa only [dft_apply (dft f) (-j), mul_neg, neg_neg, smul_eq_mul,
      mul_comm _ j] using congr_fun (dft_dft f) (-j)
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.conj_mul']
  calc
    ∑ k, conj (dft f k) * dft f k =
        ∑ k, ∑ j, conj (f j) * (stdAddChar (j * k) * dft f k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [dft_apply f k, smul_eq_mul, map_sum, Finset.sum_mul, map_mul,
            conj_stdAddChar_neg]
          exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, conj (f j) * ∑ k, stdAddChar (j * k) * dft f k := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = (N : ℂ) * ∑ j, conj (f j) * f j := by
          simp only [hinv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring

/-- The Donoho–Stark product bound for a nonzero record on a finite cyclic group. -/
theorem support_uncertainty (f : ZMod N → ℂ) (hf : f ≠ 0) :
    N ≤ (Function.support f).ncard * (Function.support (dft f)).ncard := by
  classical
  let energy : ℝ := ∑ x, ‖f x‖ ^ 2
  have henergy : 0 < energy := by
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (funext h)
    change 0 < ∑ x, ‖f x‖ ^ 2
    exact Finset.sum_pos' (fun x _ => sq_nonneg ‖f x‖)
      ⟨x, Finset.mem_univ x, pow_pos (norm_pos_iff.mpr hx) 2⟩
  have hpoint (k : ZMod N) : ‖dft f k‖ ≤ ∑ x ∈ supportFinset f, ‖f x‖ := by
    rw [sum_on_support f norm norm_zero, dft_apply]
    simpa only [smul_eq_mul, norm_mul, norm_stdAddChar, one_mul] using
      (norm_sum_le Finset.univ fun x : ZMod N => stdAddChar (-(x * k)) * f x)
  have hcs : (∑ x ∈ supportFinset f, ‖f x‖) ^ 2 ≤ (supportFinset f).card * energy := by
    calc
      _ ≤ (supportFinset f).card * ∑ x ∈ supportFinset f, ‖f x‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [sum_on_support f (fun z => ‖z‖ ^ 2) (by simp)]
  have hbound (k : ZMod N) : ‖dft f k‖ ^ 2 ≤ (supportFinset f).card * energy :=
    (pow_le_pow_left₀ (norm_nonneg _) (hpoint k) 2).trans hcs
  have hproduct : (N : ℝ) * energy ≤
      ((supportFinset f).card : ℝ) * (supportFinset (dft f)).card * energy := by
    calc
      (N : ℝ) * energy = ∑ k, ‖dft f k‖ ^ 2 := (dft_sum_norm_sq f).symm
      _ = ∑ k ∈ supportFinset (dft f), ‖dft f k‖ ^ 2 :=
        (sum_on_support (dft f) (fun z => ‖z‖ ^ 2) (by simp)).symm
      _ ≤ ∑ _k ∈ supportFinset (dft f), (supportFinset f).card * energy :=
        Finset.sum_le_sum fun k _ => hbound k
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [← card_supportFinset, ← card_supportFinset]
  exact_mod_cast (le_of_mul_le_mul_right hproduct henergy)

/-- A unit delta at any position attains equality. Its Fourier support is all of `ZMod N`. -/
theorem delta_extremal (a : ZMod N) :
    (Function.support (Pi.single a (1 : ℂ))).ncard = 1 ∧
      (Function.support (dft (Pi.single a (1 : ℂ)))).ncard = N := by
  have hpos : Function.support (Pi.single a (1 : ℂ)) = {a} :=
    Pi.support_single_of_ne one_ne_zero
  have hfourier (k : ZMod N) : dft (Pi.single a (1 : ℂ)) k = stdAddChar (-(a * k)) := by
    rw [dft_apply, Fintype.sum_eq_single a]
    · simp [smul_eq_mul]
    · intro x hx
      simp [Pi.single_eq_of_ne hx]
  have hfreq : Function.support (dft (Pi.single a (1 : ℂ))) = Set.univ := by
    refine Set.eq_univ_of_forall fun k => ?_
    rw [Function.mem_support, hfourier, ← norm_ne_zero_iff, norm_stdAddChar]
    exact one_ne_zero
  simp [hpos, hfreq, Nat.card_eq_fintype_card, ZMod.card]

/-- Arithmetic–geometric mean turns the support product bound into a real lower bound
on the sum of the two support sizes. -/
theorem support_sum_bound (f : ZMod N → ℂ) (hf : f ≠ 0) :
    2 * Real.sqrt (N : ℝ) ≤
      ((Function.support f).ncard : ℝ) + ((Function.support (dft f)).ncard : ℝ) := by
  let a : ℝ := (Function.support f).ncard
  let b : ℝ := (Function.support (dft f)).ncard
  change 2 * Real.sqrt (N : ℝ) ≤ a + b
  have hproduct : (N : ℝ) ≤ a * b := by
    dsimp only [a, b]
    exact_mod_cast support_uncertainty f hf
  have hamgm : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    rw [Real.sqrt_le_left (by dsimp [a, b]; positivity)]
    nlinarith only [four_mul_le_sq_add a b]
  linarith only [Real.sqrt_le_sqrt hproduct |>.trans hamgm]

end Unification.SupportUncertainty

#print axioms Unification.SupportUncertainty.support_uncertainty
#print axioms Unification.SupportUncertainty.delta_extremal
#print axioms Unification.SupportUncertainty.support_sum_bound
