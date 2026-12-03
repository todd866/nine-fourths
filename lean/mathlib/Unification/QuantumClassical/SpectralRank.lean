import Unification.QuantumClassical.GeometricBorderRank
import Unification.TriadRank
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Spectral certificates for bilinear laws

The local matrix factorization gives the same exact rank as the coefficient
tensor. Real entrywise limits give geometric rank bounds by evaluating the
defining polynomials over ℂ. This yields a sufficient spectral test for
`CarriesWhole` whenever a rank functional has a value strictly above the cut.
-/

namespace Unification.QuantumClassical

open Filter Matrix Spectral
open scoped BigOperators NNReal Topology

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entries of the law in standard bases, with the output index last. -/
def coefficientTensor (μ : BilinearLaw ι) : Tensor ℝ ι ι ι :=
  fun i j k => μ (Pi.single i 1) (Pi.single j 1) k

private def factorTensor {r : ℕ} (P Q : Matrix (Fin r) ι ℝ) (R : Matrix ι (Fin r) ℝ) :
    Tensor ℝ ι ι ι :=
  fun i j k => ∑ t, Tensor.rankOne (P t) (Q t) (fun k => R k t) i j k

private theorem factorTensor_apply {r : ℕ} (P Q : Matrix (Fin r) ι ℝ)
    (R : Matrix ι (Fin r) ℝ) (i j k : ι) :
    factorTensor P Q R i j k = (R * diagonal (P.mulVec (Pi.single i 1)) * Q) k j := by
  rw [mul_diagonal_mul_apply]
  simp [factorTensor, Tensor.rankOne, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm,
    mul_left_comm]

theorem rankAtMost_coefficientTensor_iff (μ : BilinearLaw ι) (r : ℕ) :
    (coefficientTensor μ).RankAtMost r ↔ HasExactRankLe μ r := by
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨Matrix.of a, Matrix.of b, Matrix.of (fun k t => c t k), fun x => ?_⟩
    ext k j
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have he (i : ι) : μ (Pi.single i 1) (Pi.single j 1) k = ∑ t, a t i * b t j * c t k :=
      congrFun (congrFun (congrFun h i) j) k
    conv_lhs => rw [show sliceMat μ x k j = μ x (Pi.single j 1) k from rfl, hx]
    rw [mul_diagonal_mul_apply]
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, he, Matrix.of_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rintro ⟨P, Q, R, h⟩
    refine ⟨P, Q, fun t k => R k t, ?_⟩
    funext i j k
    change sliceMat μ (Pi.single i 1) k j = factorTensor P Q R i j k
    rw [h, factorTensor_apply]

private theorem map_tensorEval {F K X Y Z : Type*} [Field F] [Field K] (f : F →+* K)
    (T : Tensor F X Y Z) (p : MvPolynomial (X × Y × Z) F) :
    f (tensorEval T p) =
      tensorEval (fun i j k => f (T i j k)) (MvPolynomial.map f p) := by
  change f (MvPolynomial.eval _ p) = MvPolynomial.eval _ (MvPolynomial.map f p)
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp f _ _

/-- Each polynomial vanishing on the complex rank locus vanishes on a real
entrywise limit of the same rank. The algebra equivalence transports this test
to the algebraic closure used by geometric border rank. -/
theorem geometricBorderRankAtMost_of_hasBorderRankLe {μ : BilinearLaw ι} {r : ℕ}
    (h : HasBorderRankLe μ r) : GeometricBorderRankAtMost (coefficientTensor μ) r := by
  rcases h with ⟨P, Q, R, hlim⟩
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ := IsAlgClosure.equiv ℝ _ _
  let S (n : ℕ) : Tensor ℂ ι ι ι :=
    fun i j k => Complex.ofRealHom (factorTensor (P n) (Q n) (R n) i j k)
  let T : Tensor ℂ ι ι ι := fun i j k => (coefficientTensor μ i j k : ℂ)
  intro p hp
  let q := MvPolynomial.map e.toRingHom p
  have hzero (n : ℕ) : tensorEval (S n) q = 0 := by
    have hrank : (S n).RankAtMost r :=
      Tensor.RankAtMost.map Complex.ofRealHom
        (show (factorTensor (P n) (Q n) (R n)).RankAtMost r from ⟨_, _, _, rfl⟩)
    let U : Tensor (AlgebraicClosure ℝ) ι ι ι := fun i j k => e.symm (S n i j k)
    have hU : U.RankAtMost r := hrank.map e.symm.toRingHom
    have he : (fun i j k => e (U i j k)) = S n := by
      funext i j k
      exact e.apply_symm_apply _
    have hm := map_tensorEval e.toRingHom U p
    change e (tensorEval U p) = tensorEval (fun i j k => e (U i j k)) q at hm
    rw [hp U hU, map_zero, he] at hm
    exact hm.symm
  have hcoords : Tendsto (fun (n : ℕ) (a : ι × ι × ι) => S n a.1 a.2.1 a.2.2) atTop
      (𝓝 fun a : ι × ι × ι => T a.1 a.2.1 a.2.2) := by
    apply tendsto_pi_nhds.mpr
    rintro ⟨i, j, k⟩
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    change Tendsto (fun n => factorTensor (P n) (Q n) (R n) i j k) atTop
      (𝓝 (sliceMat μ (Pi.single i 1) k j))
    simpa only [factorTensor_apply] using hlim (Pi.single i 1) k j
  have hval : Tendsto (fun n => tensorEval (S n) q) atTop (𝓝 (tensorEval T q)) :=
    ((MvPolynomial.continuous_eval (p := q)).tendsto _).comp hcoords
  have hT : tensorEval T q = 0 :=
    tendsto_nhds_unique hval (by simpa only [hzero] using tendsto_const_nhds (x := (0 : ℂ)))
  have hoff : (fun i j k => e (toAlgebraicClosure (coefficientTensor μ) i j k)) = T := by
    funext i j k
    exact e.commutes _
  apply e.injective
  rw [map_zero]
  calc
    e (tensorEval (toAlgebraicClosure (coefficientTensor μ)) p) = tensorEval T q := by
      have hm := map_tensorEval e.toRingHom (toAlgebraicClosure (coefficientTensor μ)) p
      change e (tensorEval (toAlgebraicClosure (coefficientTensor μ)) p) =
        tensorEval (fun i j k => e (toAlgebraicClosure (coefficientTensor μ) i j k)) q at hm
      rwa [hoff] at hm
    _ = 0 := hT

theorem geometricBorderRank_le_of_hasBorderRankLe {μ : BilinearLaw ι} {r : ℕ}
    (h : HasBorderRankLe μ r) : geometricBorderRank (coefficientTensor μ) ≤ r :=
  geometricBorderRank_le_of_atMost (geometricBorderRankAtMost_of_hasBorderRankLe h)

theorem spectralValue_le_of_hasBorderRankLe (φ : RankFunctional ℝ) {μ : BilinearLaw ι} {r : ℕ}
    (h : HasBorderRankLe μ r) : φ.value (coefficientTensor μ) ≤ (r : ℝ≥0) := by
  have hgeom := geometricBorderRank_le_of_hasBorderRankLe h
  exact_mod_cast (φ.le_asymptoticRank _).trans
    ((asymptoticRank_le_geometricBorderRank _).trans (Nat.cast_le.mpr hgeom))

/-- A spectral value greater than every cut rank certifies real border rank excess. -/
theorem carriesWhole_of_spectralValue (φ : RankFunctional ℝ) {μ : BilinearLaw ι}
    (h : (cutSize μ : ℝ≥0) < φ.value (coefficientTensor μ)) : CarriesWhole μ :=
  fun hpart => h.not_ge (spectralValue_le_of_hasBorderRankLe φ hpart)

/-- The coefficient tensor of the diagonal law has its normalized spectral value. -/
theorem spectralValue_diagLaw (φ : RankFunctional ℝ) (r : ℕ) :
    φ.value (coefficientTensor (Whole.diagLaw (Fin r) ℝ)) = (r : ℝ≥0) := by
  have hd : coefficientTensor (Whole.diagLaw (Fin r) ℝ) = Tensor.diagonal (K := ℝ) (Fin r) := by
    funext i j k
    change (Pi.single i 1 : Fin r → ℝ) k * (Pi.single j 1 : Fin r → ℝ) k = _
    by_cases hki : k = i
    · subst k
      simp [Tensor.diagonal, Pi.single_apply]
    · simp [Tensor.diagonal, Pi.single_apply, hki, Ne.symm hki]
  rw [hd, φ.diagonal]

end

end Unification.QuantumClassical

namespace Unification.Triads

open QuantumClassical QuantumClassical.Spectral
open scoped NNReal

/-- No normalized rank functional exceeds the cut of the padded triad control. -/
theorem nsPaddedLaw_spectralValue_le_three (φ : RankFunctional ℝ) :
    φ.value (coefficientTensor nsPaddedLaw) ≤ (3 : ℝ≥0) := by
  rw [← show (QuantumClassical.cutSize nsPaddedLaw : ℝ≥0) = 3 by
    simp [nsPaddedLaw_cutSize]]
  exact le_of_not_gt fun h => nsPaddedLaw_not_carriesWhole (carriesWhole_of_spectralValue φ h)

end Unification.Triads
