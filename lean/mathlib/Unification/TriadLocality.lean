import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Ring

/-!
# Triad locality on a periodic grid

Mathlib's `ZMod.dft_apply` and `ZMod.invDFT_apply` give the counting-measure
transform and the inverse factor `1 / N`. Here the transform of a pointwise
product is a normalized cyclic convolution. For the quadratic term `u · Du`,
the coefficient at mode `k` draws on pairs `(p, q)` with `p + q = k` in
`ZMod N`. If the input spectrum vanishes off `S`, this coefficient vanishes
outside the cyclic sumset `S + S`.
-/

namespace Unification.TriadLocality

open scoped BigOperators ComplexConjugate Pointwise ZMod

variable {N : ℕ} [NeZero N]

/-- The transform of a pointwise product is the normalized convolution. For
fixed `k`, the pairs with `p + q = k` are enumerated by `(p, k - p)`. -/
theorem dft_mul (u v : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (u * v) k = (N : ℂ)⁻¹ * ∑ p : ZMod N, 𝓕 u p * 𝓕 v (k - p) := by
  have invert (x : ZMod N) :
      u x = (N : ℂ)⁻¹ * ∑ p : ZMod N, ZMod.stdAddChar (p * x) * 𝓕 u p := by
    simpa only [ZMod.invDFT_apply, smul_eq_mul] using
      (congrFun (ZMod.dft.symm_apply_apply u) x).symm
  calc
    _ = (N : ℂ)⁻¹ * ∑ x : ZMod N, ∑ p : ZMod N,
        𝓕 u p * (ZMod.stdAddChar (-(x * (k - p))) * v x) := by
      rw [ZMod.dft_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_eq_mul, Pi.mul_apply, invert x]
      calc
        _ = (N : ℂ)⁻¹ * ((ZMod.stdAddChar (-(x * k)) * v x) *
            ∑ p : ZMod N, ZMod.stdAddChar (p * x) * 𝓕 u p) := by ring
        _ = _ := by
          rw [Finset.mul_sum]
          refine congrArg (fun z : ℂ => (N : ℂ)⁻¹ * z) ?_
          refine Finset.sum_congr rfl fun p _ => ?_
          have hchar : ZMod.stdAddChar (-(x * k)) * ZMod.stdAddChar (p * x) =
              ZMod.stdAddChar (-(x * (k - p))) := by
            rw [← AddChar.map_add_eq_mul]
            apply congrArg (fun j : ZMod N => ZMod.stdAddChar j)
            ring
          calc
            _ = 𝓕 u p * ((ZMod.stdAddChar (-(x * k)) * ZMod.stdAddChar (p * x)) *
                v x) := by ring
            _ = _ := by rw [hchar]
    _ = _ := by
      rw [Finset.sum_comm]
      refine congrArg (fun z : ℂ => (N : ℂ)⁻¹ * z) ?_
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, ZMod.dft_apply v]
      simp only [smul_eq_mul]

/-- The centred difference on the cyclic grid with unit spacing. -/
noncomputable def centredDifference (u : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (2 : ℂ)⁻¹ * (u (x + 1) - u (x - 1))

/-- The quadratic term `u · Du`. -/
noncomputable def nonlinearity (u : ZMod N → ℂ) : ZMod N → ℂ :=
  u * centredDifference u

/-- The Fourier multiplier of the centred difference. -/
noncomputable def centredDifferenceSymbol (q : ZMod N) : ℂ :=
  (2 : ℂ)⁻¹ * (ZMod.stdAddChar q - ZMod.stdAddChar (-q))

private theorem dft_translate (u : ZMod N → ℂ) (a k : ZMod N) :
    𝓕 (fun x ↦ u (x + a)) k = ZMod.stdAddChar (a * k) * 𝓕 u k := by
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  change _ = ZMod.stdAddChar (a * k) * (ZMod.stdAddChar (-((x + a) * k)) • u (x + a))
  simp only [smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
  have h : a * k + -((x + a) * k) = -(x * k) := by ring
  rw [h]

/-- At mode `q`, the transform of the centred difference is the transform of the
field multiplied by `centredDifferenceSymbol q`. -/
theorem dft_centredDifference (u : ZMod N → ℂ) (q : ZMod N) :
    𝓕 (centredDifference u) q = centredDifferenceSymbol q * 𝓕 u q := by
  change 𝓕 ((2 : ℂ)⁻¹ • ((fun x ↦ u (x + 1)) - (fun x ↦ u (x - 1)))) q = _
  have hminus := dft_translate u (-1) q
  simp only [← sub_eq_add_neg, neg_one_mul] at hminus
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_sub, Pi.sub_apply, dft_translate, hminus,
    one_mul, centredDifferenceSymbol]
  rw [← sub_mul, mul_assoc]

/-- The transfer into `k` is a sum of contributions from the triads
`(p, k - p, k)`, with the centred-difference multiplier on the second input. -/
theorem transfer_triads (u : ZMod N → ℂ) (k : ZMod N) :
    (conj (𝓕 u k) * 𝓕 (nonlinearity u) k).re =
      ∑ p : ZMod N, ((conj (𝓕 u k) * (N : ℂ)⁻¹) *
        (𝓕 u p * (centredDifferenceSymbol (k - p) * 𝓕 u (k - p)))).re := by
  rw [nonlinearity, dft_mul, ← mul_assoc, Finset.mul_sum, Complex.re_sum]
  simp only [dft_centredDifference]

/-- A mode outside the cyclic sumset `S + S` has zero quadratic coefficient
when the input spectrum vanishes off `S`. -/
theorem no_transfer_without_triad (u : ZMod N → ℂ) (S : Set (ZMod N)) (k : ZMod N)
    (hu : ∀ q ∉ S, 𝓕 u q = 0) (hk : k ∉ S + S) :
    𝓕 (nonlinearity u) k = 0 := by
  rw [nonlinearity, dft_mul]
  suffices h : (∑ p : ZMod N, 𝓕 u p * 𝓕 (centredDifference u) (k - p)) = 0 by
    rw [h, mul_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p ∈ S
  · have hq : k - p ∉ S := by
      intro hq
      exact hk (Set.mem_add.mpr ⟨p, hp, k - p, hq, by ring⟩)
    simp only [dft_centredDifference, hu _ hq, mul_zero]
  · rw [hu _ hp, zero_mul]

#print axioms dft_mul
#print axioms transfer_triads
#print axioms no_transfer_without_triad

end Unification.TriadLocality
