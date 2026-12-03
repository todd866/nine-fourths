import Unification.InfiniteWhole
import Unification.QuantumClassical

/-!
The minimal-triad response passes the separating test, which excludes a two-channel room,
but it has no excess over its largest cut. The separating test certifies border rank above
the slice side `c`. This certifies excess over the largest cut whenever that cut has rank
at most `c`, as it does when all three legs have dimension `c`.
-/

namespace Unification.Triads

open InfiniteWhole
open QuantumClassical (rankOneLaw)
open scoped BigOperators

/-- The three outputs are `-2(p+q)`, `-2p`, and `p+q-s`, where `p = a₀b₀`, `q = a₁b₁`,
and `s = (a₀+a₁)(b₀+b₁)`. The third-leg coordinates `z` pair with these outputs. -/
theorem nsSliceTripleLaw_apply (T : Truncation) (hsub : witnessK ⊆ T.K)
    (z : Fin 3 → ℝ) (a b : Fin 2 → ℝ) :
    let p := a 0 * b 0
    let q := a 1 * b 1
    let s := (a 0 + a 1) * (b 0 + b 1)
    sliceTripleLaw (nsSlicesR T) z a b = z 0 * (-2 * (p + q)) + z 1 * (-2 * p) +
      z 2 * (p + q - s) := by
  change ∑ i : Fin 3, ∑ j : Fin 2, ∑ k : Fin 2, z i * a j * b k * nsSlicesR T i j k = _
  simp [Fin.sum_univ_three, Fin.sum_univ_two, nsSlicesR_zero T hsub,
    nsSlicesR_one T hsub, nsSlicesR_two T hsub]
  ring

/-- The Navier–Stokes response is a sum of three separated products. -/
theorem nsSliceTripleLaw_rank_le_three (T : Truncation) (hsub : witnessK ⊆ T.K) :
    HasRankLe 3 (sliceTripleLaw (nsSlicesR T)) := by
  let a₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let a₁ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let z₀ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let z₁ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let z₂ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  refine ⟨![-2 • z₀ - 2 • z₁ + z₂, -2 • z₀ + z₂, -z₂],
    ![a₀, a₁, a₀ + a₁], ![a₀, a₁, a₀ + a₁], fun z a b => ?_⟩
  rw [nsSliceTripleLaw_apply T hsub]
  simp [Fin.sum_univ_three, a₀, a₁, z₀, z₁, z₂]
  ring

/-- The three slices are independent: the entries `(0, 1)`, `(1, 1)`, and `(0, 0)`
successively recover their coefficients. -/
private theorem nsSliceTripleLaw_injective (T : Truncation) (hsub : witnessK ⊆ T.K) :
    Function.Injective (sliceTripleLaw (nsSlicesR T)) := by
  intro z w h
  have h₀₁ := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ =>
    f ![1, 0] ![0, 1]) h
  have h₁₁ := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ =>
    f ![0, 1] ![0, 1]) h
  have h₀₀ := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ =>
    f ![1, 0] ![1, 0]) h
  norm_num [nsSliceTripleLaw_apply T hsub] at h₀₁ h₁₁ h₀₀
  have h₁ : z 1 = w 1 := by linarith only [h₁₁, h₀₀]
  funext i
  fin_cases i
  · exact h₁₁
  · exact h₁
  · exact h₀₁

/-- The third-leg flattening has rank three. It is the largest cut, since the other
two legs have dimension two. `sliceTripleLaw` takes the third-leg weights first. -/
theorem nsSliceTripleLaw_third_flattening_rank (T : Truncation) (hsub : witnessK ⊆ T.K) :
    Module.finrank ℝ (LinearMap.range (sliceTripleLaw (nsSlicesR T))) = 3 := by
  simpa using LinearMap.finrank_range_of_inj (nsSliceTripleLaw_injective T hsub)

/-- The separating test gives the matching lower bound for border rank and hence exact rank. -/
theorem nsSliceTripleLaw_borderRank (T : Truncation) (hsub : witnessK ⊆ T.K) :
    borderRank (sliceTripleLaw (nsSlicesR T)) = 3 := by
  apply le_antisymm
  · exact borderRank_le_of_hasBorderRankLe
      (HasBorderRankLe.of_rankLe (nsSliceTripleLaw_rank_le_three T hsub))
  · have h := (borderRank_ge_card_succ_of_separatingTest_ne_zero
      (galerkin_separatingTest_ne_zero T hsub) (IsRestriction.refl _)).2
    simpa using h

private def paddedSliceFactors : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2, -2, 1; -2, 0, 1; 0, 0, -1]

private def paddedInputFactors : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 1, 1, 0]

/-- The witness in the equal-index format of `QuantumClassical.BilinearLaw`, with a zero
coordinate added to each two-dimensional leg and the slice weights in the first slot. -/
def nsPaddedLaw : QuantumClassical.BilinearLaw (Fin 3) :=
  ∑ i : Fin 3, rankOneLaw (paddedSliceFactors i) (paddedInputFactors i) (paddedInputFactors i)

/-- Restricting both padded inputs to their first two coordinates recovers the original law. -/
theorem nsPaddedLaw_agrees (T : Truncation) (hsub : witnessK ⊆ T.K) (z a b : Fin 3 → ℝ) :
    QuantumClassical.trilinearForm nsPaddedLaw z a b =
      sliceTripleLaw (nsSlicesR T) z ![a 0, a 1] ![b 0, b 1] := by
  rw [nsSliceTripleLaw_apply T hsub]
  simp [QuantumClassical.trilinearForm, nsPaddedLaw, rankOneLaw, paddedSliceFactors,
    paddedInputFactors, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

/-- The padded presentation has the same largest cut of rank three. -/
theorem nsPaddedLaw_cutSize : QuantumClassical.cutSize nsPaddedLaw = 3 := by
  have hinj : Function.Injective nsPaddedLaw := by
    intro z w h
    apply nsSliceTripleLaw_injective witnessTrunc (Finset.Subset.refl _)
    refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    have heq := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) =>
      dotProduct ![b 0, b 1, 0] (f ![a 0, a 1, 0])) h
    change QuantumClassical.trilinearForm nsPaddedLaw z ![a 0, a 1, 0] ![b 0, b 1, 0] =
      QuantumClassical.trilinearForm nsPaddedLaw w ![a 0, a 1, 0] ![b 0, b 1, 0] at heq
    rw [nsPaddedLaw_agrees witnessTrunc (Finset.Subset.refl _),
      nsPaddedLaw_agrees witnessTrunc (Finset.Subset.refl _)] at heq
    simpa [nsSliceTripleLaw_apply witnessTrunc (Finset.Subset.refl _)] using heq
  have h₁ : QuantumClassical.cutSize₁ nsPaddedLaw = 3 := by
    change Module.finrank ℝ (LinearMap.range nsPaddedLaw) = 3
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  apply le_antisymm
  · simpa using QuantumClassical.cutSize_le_card nsPaddedLaw
  · calc
      3 = QuantumClassical.cutSize₁ nsPaddedLaw := h₁.symm
      _ ≤ QuantumClassical.cutSize nsPaddedLaw := QuantumClassical.cutSize₁_le_cutSize _

/-- The minimal-triad response has no rank excess over its largest cut. -/
theorem nsPaddedLaw_not_carriesWhole : ¬ QuantumClassical.CarriesWhole nsPaddedLaw := by
  have hex : QuantumClassical.HasExactRankLe nsPaddedLaw 3 := by
    refine ⟨paddedSliceFactors, paddedInputFactors, paddedInputFactors.transpose, ?_⟩
    intro z
    ext a b
    rw [QuantumClassical.mul_diagonal_mul_apply]
    simp [QuantumClassical.sliceMat, nsPaddedLaw, rankOneLaw, Matrix.mulVec, dotProduct,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_left_comm, mul_comm]
  exact fun h => h (QuantumClassical.partByPart_of_exactRank_le_cutSize hex nsPaddedLaw_cutSize.ge)

end Unification.Triads

#print axioms Unification.Triads.nsSliceTripleLaw_apply
#print axioms Unification.Triads.nsSliceTripleLaw_rank_le_three
#print axioms Unification.Triads.nsSliceTripleLaw_injective
#print axioms Unification.Triads.nsSliceTripleLaw_third_flattening_rank
#print axioms Unification.Triads.nsSliceTripleLaw_borderRank
#print axioms Unification.Triads.nsPaddedLaw_agrees
#print axioms Unification.Triads.nsPaddedLaw_cutSize
#print axioms Unification.Triads.nsPaddedLaw_not_carriesWhole
