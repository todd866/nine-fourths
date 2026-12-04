import Unification.S3Model.Harmonic
import Unification.S3Model.Quaternions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Frame derivatives and the two degree counts

Stage 2 of `turbulence-ninefourths/docs/S3_MODEL_PLAN.md`.

`frameComponent a i` is the `i`-th coordinate of right multiplication by `imagUnit a`.
`frameDeriv a` differentiates along that linear field. Each Jacobian is skew, so the
derivative commutes with `Δ` and preserves `H n`. On a harmonic of degree `n`,
`∑_a E_a² = r² Δ − θ² − 2 θ` collapses to the scalar `−n(n+2)`.

`ambientW k`, for `k ≥ 1`, is the submodule of maps `ℝ⁴ → ℝ⁴` with components in `H k`,
vanishing divergence, and vanishing radial pairing `∑ X i * P i`. The scaled sections
show that `ambientDivH` and `radialH` are surjective, and rank-nullity gives
`finrank = 2 k (k + 2)`.

`degree_reassemble` is not stated. The up and down types it names are built in stage 4.
-/

noncomputable section

namespace Unification.S3Model

open Classical Finset MvPolynomial Module Quaternion
open scoped BigOperators

/-! ### Coordinates of the quaternion frame -/

/-- `i`-th coordinate of right multiplication by `imagUnit a`. -/
def frameComponent : Fin 3 → Fin 4 → Poly
  | 0, 0 => -X 1
  | 0, 1 => X 0
  | 0, 2 => X 3
  | 0, 3 => -X 2
  | 1, 0 => -X 2
  | 1, 1 => -X 3
  | 1, 2 => X 0
  | 1, 3 => X 1
  | 2, 0 => -X 3
  | 2, 1 => X 2
  | 2, 2 => -X 1
  | 2, 3 => X 0

lemma frameComponent_isHomogeneous (a : Fin 3) (i : Fin 4) :
    (frameComponent a i).IsHomogeneous 1 := by
  fin_cases a <;> fin_cases i <;> simp only [frameComponent] <;>
    first
    | exact (isHomogeneous_X (σ := Fin 4) ℝ _).neg
    | exact isHomogeneous_X (σ := Fin 4) ℝ _

lemma repr_components (q : ℍ) :
    quatBasis.repr q 0 = q.re ∧ quatBasis.repr q 1 = q.imI ∧
      quatBasis.repr q 2 = q.imJ ∧ quatBasis.repr q 3 = q.imK := by
  simp [repr_apply]

/-- Evaluating the coordinate polynomials recovers `E a`. -/
theorem frameComponent_eval_E (a : Fin 3) (q : ℍ) (i : Fin 4) :
    eval (fun j => quatBasis.repr q j) (frameComponent a i) = quatBasis.repr (E a q) i := by
  have hq := repr_components q
  have hE := repr_components (E a q)
  fin_cases a <;> fin_cases i <;>
    simp [frameComponent, E, imagUnit, I, J, K, hq, hE, eval_X, map_neg, re_mul, imI_mul,
      imJ_mul, imK_mul]

/-! ### Directional derivative -/

def along (L : Fin 4 → Poly) : Poly →ₗ[ℝ] Poly :=
  ∑ i : Fin 4, (LinearMap.mulLeft ℝ (L i)).comp (pderiv i).toLinearMap

@[simp] lemma along_apply (L : Fin 4 → Poly) (f : Poly) :
    along L f = ∑ i, L i * pderiv i f := by
  simp [along, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

def frameDeriv (a : Fin 3) : Poly →ₗ[ℝ] Poly :=
  along (frameComponent a)

@[simp] lemma frameDeriv_apply (a : Fin 3) (f : Poly) :
    frameDeriv a f = ∑ i, frameComponent a i * pderiv i f := by
  simp [frameDeriv]

lemma pderiv_comm (i j : Fin 4) (f : Poly) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  have hindex : m + Finsupp.single i 1 + Finsupp.single j 1 =
      m + Finsupp.single j 1 + Finsupp.single i 1 := by
    ext k
    simp only [Finsupp.add_apply]
    abel
  rw [hindex]
  by_cases hij : i = j
  · subst hij
    rw [show ((m + Finsupp.single i 1 : Fin 4 →₀ ℕ) i) = m i + 1 by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]]
  · have hji : ((m + Finsupp.single i 1 : Fin 4 →₀ ℕ) j) = m j := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    have hij' : ((m + Finsupp.single j 1 : Fin 4 →₀ ℕ) i) = m i := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero]
    rw [hji, hij']
    ring

lemma laplacian_pderiv (i : Fin 4) (f : Poly) :
    laplacianPoly (pderiv i f) = pderiv i (laplacianPoly f) := by
  rw [laplacianPoly_apply, laplacianPoly_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [congrArg (pderiv j) (pderiv_comm j i f), pderiv_comm j i]

lemma pderiv_of_degree_one {p : Poly} (hp : p.IsHomogeneous 1) (t : Fin 4) :
    pderiv t (pderiv t p) = 0 :=
  pderiv_of_homogeneous_zero hp.pderiv t

lemma frame_jac_skew (a : Fin 3) (q s : Fin 4) :
    pderiv q (frameComponent a s) = -pderiv s (frameComponent a q) := by
  fin_cases a <;> fin_cases q <;> fin_cases s <;>
    simp [frameComponent, pderiv_X, map_neg, Pi.single_eq_same, Pi.single_eq_of_ne]

lemma pderiv_along (s : Fin 4) (L : Fin 4 → Poly) (f : Poly) :
    pderiv s (along L f) = along L (pderiv s f) + ∑ q, pderiv s (L q) * pderiv q f := by
  rw [along_apply, map_sum]
  have hmul (q : Fin 4) :
      pderiv s (L q * pderiv q f) =
        pderiv s (L q) * pderiv q f + L q * pderiv q (pderiv s f) := by
    rw [pderiv_mul, pderiv_comm]
  simp_rw [hmul, sum_add_distrib, along_apply, add_comm]

lemma pderiv_sq_along (s : Fin 4) (L : Fin 4 → Poly)
    (h2 : ∀ q, pderiv s (pderiv s (L q)) = 0) (f : Poly) :
    pderiv s (pderiv s (along L f)) =
      along L (pderiv s (pderiv s f)) +
        (2 : ℝ) • ∑ q, pderiv s (L q) * pderiv q (pderiv s f) := by
  rw [pderiv_along, map_add, pderiv_along]
  have hrest : pderiv s (∑ q, pderiv s (L q) * pderiv q f) =
      ∑ q, pderiv s (L q) * pderiv q (pderiv s f) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv_mul, h2 q, zero_mul, zero_add, pderiv_comm]
  rw [hrest, two_smul, add_assoc]

lemma sum_skew_hessian {L : Fin 4 → Poly}
    (hskew : ∀ q s, pderiv q (L s) = -pderiv s (L q)) (f : Poly) :
    ∑ q : Fin 4, ∑ s : Fin 4, pderiv s (L q) * pderiv q (pderiv s f) = 0 := by
  have hpair (q s : Fin 4) :
      pderiv s (L q) * pderiv q (pderiv s f) +
          pderiv q (L s) * pderiv s (pderiv q f) = 0 := by
    rw [hskew s q, neg_mul, pderiv_comm]
    abel
  have hsum :
      ∑ q : Fin 4, ∑ s : Fin 4,
          (pderiv s (L q) * pderiv q (pderiv s f) +
            pderiv q (L s) * pderiv s (pderiv q f)) = 0 :=
    Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun s _ => hpair q s
  simp_rw [Finset.sum_add_distrib] at hsum
  have hsame :
      ∑ q, ∑ s, pderiv q (L s) * pderiv s (pderiv q f) =
        ∑ q, ∑ s, pderiv s (L q) * pderiv q (pderiv s f) := by
    rw [Finset.sum_comm]
  rw [hsame, ← two_smul ℝ] at hsum
  have hback :
      (∑ q, ∑ s, pderiv s (L q) * pderiv q (pderiv s f)) =
        (2 : ℝ)⁻¹ • ((2 : ℝ) •
          ∑ q, ∑ s, pderiv s (L q) * pderiv q (pderiv s f)) := by
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [hsum, smul_zero] at hback
  exact hback

lemma laplacian_along {L : Fin 4 → Poly}
    (h2 : ∀ q s, pderiv s (pderiv s (L q)) = 0)
    (hskew : ∀ q s, pderiv q (L s) = -pderiv s (L q)) (f : Poly) :
    laplacianPoly (along L f) = along L (laplacianPoly f) := by
  simp_rw [laplacianPoly_apply]
  have hsq (s : Fin 4) := pderiv_sq_along s L (fun q => h2 q s) f
  simp_rw [hsq, sum_add_distrib]
  have hkill :
      ∑ s : Fin 4, (2 : ℝ) • ∑ q, pderiv s (L q) * pderiv q (pderiv s f) = 0 := by
    rw [← Finset.smul_sum, Finset.sum_comm, sum_skew_hessian hskew, smul_zero]
  rw [hkill, add_zero]
  simp_rw [along_apply, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma laplacian_frame (a : Fin 3) (f : Poly) :
    laplacianPoly (frameDeriv a f) = frameDeriv a (laplacianPoly f) := by
  simpa [frameDeriv] using
    laplacian_along (fun q s => pderiv_of_degree_one (frameComponent_isHomogeneous a q) s)
      (frame_jac_skew a) f

lemma frameDeriv_of_degree_zero {f : Poly} (hf : f.IsHomogeneous 0) (a : Fin 3) :
    frameDeriv a f = 0 := by
  simp [frameDeriv_apply, pderiv_of_homogeneous_zero hf, Finset.sum_const_zero]

lemma frameDeriv_isHomogeneous {n : ℕ} {f : Poly} (hf : f.IsHomogeneous n) (a : Fin 3) :
    (frameDeriv a f).IsHomogeneous n := by
  by_cases hn : n = 0
  · rw [hn] at hf
    rw [frameDeriv_of_degree_zero hf]
    exact isHomogeneous_zero (σ := Fin 4) ℝ n
  · rw [frameDeriv_apply]
    refine IsHomogeneous.sum univ _ n fun i _ => ?_
    have hp := hf.pderiv (i := i)
    have hmul := (frameComponent_isHomogeneous a i).mul hp
    have hdeg : 1 + (n - 1) = n := by omega
    rwa [hdeg] at hmul

def polyOf {k : ℕ} : H k →ₗ[ℝ] Poly :=
  (R k).subtype.comp (H k).subtype

lemma polyOf_harmonic {k : ℕ} (f : H k) : laplacianPoly (polyOf f) = 0 := by
  simpa [polyOf, LinearMap.comp_apply, Submodule.subtype_apply] using
    (mem_H k (f : R k)).1 f.2

lemma polyOf_isHomogeneous {k : ℕ} (f : H k) : (polyOf f).IsHomogeneous k := by
  rw [← mem_homogeneousSubmodule, polyOf, LinearMap.comp_apply, Submodule.subtype_apply]
  exact (f : R k).2

/-- Each frame derivative preserves harmonic homogeneous polynomials. -/
def E_preserves_harmonic (n : ℕ) (a : Fin 3) : H n →ₗ[ℝ] H n :=
  LinearMap.codRestrict (H n)
    (LinearMap.codRestrict (R n) ((frameDeriv a).comp polyOf) fun g => by
      simpa [LinearMap.comp_apply, mem_homogeneousSubmodule] using
        frameDeriv_isHomogeneous (polyOf_isHomogeneous g) a)
    fun g => by
      rw [mem_H, LinearMap.codRestrict_apply, LinearMap.comp_apply, laplacian_frame,
        polyOf_harmonic, map_zero]

@[simp] lemma E_preserves_harmonic_coe (n : ℕ) (a : Fin 3) (f : H n) :
    polyOf (E_preserves_harmonic n a f) = frameDeriv a (polyOf f) := by
  simp [E_preserves_harmonic, polyOf, LinearMap.codRestrict_apply, LinearMap.comp_apply]

/-! ### Spherical divergence -/

def sphereDiv (n : ℕ) : (Fin 3 → H n) →ₗ[ℝ] H n :=
  ∑ a : Fin 3, (E_preserves_harmonic n a).comp (LinearMap.proj a)

lemma sphereDiv_apply (n : ℕ) (f : Fin 3 → H n) :
    sphereDiv n f = ∑ a, E_preserves_harmonic n a (f a) := by
  simp [sphereDiv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- Ambient divergence of `∑ f a • E a` equals `∑ E a (f a)`. The trace term vanishes. -/
theorem sphereDiv_eq_ambientDiv (f : Fin 3 → Poly) :
    ∑ j : Fin 4, pderiv j (∑ a : Fin 3, f a * frameComponent a j) =
      ∑ a : Fin 3, frameDeriv a (f a) := by
  have htrace (a : Fin 3) : ∑ j : Fin 4, pderiv j (frameComponent a j) = 0 := by
    fin_cases a <;> rw [Fin.sum_univ_four] <;>
      simp +decide [frameComponent, pderiv_X, map_neg]
  simp_rw [map_sum, pderiv_mul, sum_add_distrib]
  rw [Finset.sum_comm]
  have htrace' : ∑ a, ∑ j, f a * pderiv j (frameComponent a j) = 0 := by
    simp_rw [← Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [htrace, mul_zero]
  have hfirst : ∑ a, ∑ j, pderiv j (f a) * frameComponent a j = ∑ a, frameDeriv a (f a) := by
    simp_rw [mul_comm, frameDeriv_apply]
  rw [hfirst, Finset.sum_comm, htrace', add_zero]

lemma X_finMk (n : ℕ) (h : n < 4) :
    (X (⟨n, h⟩ : Fin 4) : Poly) = X (Fin.ofNat 4 n) := by
  have hval : (⟨n, h⟩ : Fin 4) = Fin.ofNat 4 n := by
    apply Fin.ext
    rw [Fin.val_mk]
    change n = n % 4
    exact (Nat.mod_eq_of_lt h).symm
  rw [hval]

lemma ofNat_fin4_0 : Fin.ofNat 4 0 = 0 := rfl

lemma ofNat_fin4_1 : Fin.ofNat 4 1 = 1 := rfl

lemma ofNat_fin4_2 : Fin.ofNat 4 2 = 2 := rfl

lemma ofNat_fin4_3 : Fin.ofNat 4 3 = 3 := rfl

lemma frame_quad (p q : Fin 4) :
    ∑ a : Fin 3, frameComponent a p * frameComponent a q =
      (if p = q then r2 else 0) - X p * X q := by
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.sum_univ_three, r2, Fin.sum_univ_four, frameComponent, pow_two, mul_neg,
      neg_mul, neg_neg, X_finMk, ofNat_fin4_0, ofNat_fin4_1, ofNat_fin4_2, ofNat_fin4_3,
      Fin.ext_iff, Fin.val_mk, if_true,
      if_neg (by decide : (0 : ℕ) ≠ 1), if_neg (by decide : (0 : ℕ) ≠ 2),
      if_neg (by decide : (0 : ℕ) ≠ 3), if_neg (by decide : (1 : ℕ) ≠ 0),
      if_neg (by decide : (1 : ℕ) ≠ 2), if_neg (by decide : (1 : ℕ) ≠ 3),
      if_neg (by decide : (2 : ℕ) ≠ 0), if_neg (by decide : (2 : ℕ) ≠ 1),
      if_neg (by decide : (2 : ℕ) ≠ 3), if_neg (by decide : (3 : ℕ) ≠ 0),
      if_neg (by decide : (3 : ℕ) ≠ 1), if_neg (by decide : (3 : ℕ) ≠ 2),
      if_pos (rfl : (0 : Fin 4) = 0), if_pos (rfl : (1 : Fin 4) = 1),
      if_pos (rfl : (2 : Fin 4) = 2), if_pos (rfl : (3 : Fin 4) = 3), mul_comm,
      add_zero, zero_add] <;>
    ring

lemma sum_three_neg (p : Poly) : (-p + -p) + -p = (-3 : ℝ) • p := by
  rw [show -p = (-1 : ℝ) • p by rw [neg_one_smul]]
  rw [← add_smul, ← add_smul]
  norm_num

lemma frameDeriv_component (a : Fin 3) (p : Fin 4) :
    frameDeriv a (frameComponent a p) = -X p := by
  rw [frameDeriv_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases p <;>
    simp only [frameComponent, map_neg, pderiv_X, Pi.single_apply, X_finMk, ofNat_fin4_0,
      ofNat_fin4_1, ofNat_fin4_2, ofNat_fin4_3,
      if_neg (by decide : (0 : Fin 4) ≠ 1), if_neg (by decide : (0 : Fin 4) ≠ 2),
      if_neg (by decide : (0 : Fin 4) ≠ 3), if_neg (by decide : (1 : Fin 4) ≠ 0),
      if_neg (by decide : (1 : Fin 4) ≠ 2), if_neg (by decide : (1 : Fin 4) ≠ 3),
      if_neg (by decide : (2 : Fin 4) ≠ 0), if_neg (by decide : (2 : Fin 4) ≠ 1),
      if_neg (by decide : (2 : Fin 4) ≠ 3), if_neg (by decide : (3 : Fin 4) ≠ 0),
      if_neg (by decide : (3 : Fin 4) ≠ 1), if_neg (by decide : (3 : Fin 4) ≠ 2),
      if_pos (rfl : (0 : Fin 4) = 0), if_pos (rfl : (1 : Fin 4) = 1),
      if_pos (rfl : (2 : Fin 4) = 2), if_pos (rfl : (3 : Fin 4) = 3), if_true, neg_zero,
      mul_zero, mul_one, mul_neg, neg_mul, neg_neg, zero_add, add_zero, one_mul]

lemma sum_frame_on_component (p : Fin 4) :
    ∑ a : Fin 3, frameDeriv a (frameComponent a p) = (-3 : ℝ) • X p := by
  simp_rw [frameDeriv_component, Fin.sum_univ_three]
  exact sum_three_neg _

def euler : Poly →ₗ[ℝ] Poly := along X

lemma euler_apply (f : Poly) : euler f = ∑ i, X i * pderiv i f := by
  simp [euler]

lemma euler_homogeneous {n : ℕ} {p : Poly} (hp : p.IsHomogeneous n) :
    euler p = (n : ℝ) • p := by
  rw [euler_apply, hp.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ]

lemma euler_euler (f : Poly) :
    euler (euler f) = euler f + ∑ p : Fin 4, ∑ q : Fin 4, X p * X q * pderiv p (pderiv q f) := by
  rw [euler_apply]
  simp_rw [euler_apply]
  have h (p : Fin 4) :
      X p * pderiv p (∑ q, X q * pderiv q f) =
        X p * pderiv p f + ∑ q, X p * X q * pderiv p (pderiv q f) := by
    simp_rw [map_sum, Finset.mul_sum]
    have hmul (q : Fin 4) :
        X p * pderiv p (X q * pderiv q f) =
          (if p = q then X p * pderiv p f else 0) + X p * X q * pderiv p (pderiv q f) := by
      rw [pderiv_mul, mul_add, mul_assoc]
      by_cases hpq : p = q
      · subst hpq
        rw [pderiv_X_self, one_mul, if_pos rfl]
      · rw [pderiv_X_of_ne (Ne.symm hpq), zero_mul, mul_zero, zero_add, if_neg hpq, zero_add]
    simp_rw [hmul, sum_add_distrib, Finset.sum_ite_eq, if_pos (mem_univ p)]
  simp_rw [h, sum_add_distrib]

lemma frameDeriv_sq (a : Fin 3) (f : Poly) :
    frameDeriv a (frameDeriv a f) =
      ∑ p, (∑ q, frameComponent a q * pderiv q (frameComponent a p)) * pderiv p f +
        ∑ q, ∑ p, frameComponent a q * frameComponent a p * pderiv q (pderiv p f) := by
  rw [frameDeriv_apply]
  simp_rw [frameDeriv_apply, map_sum, Finset.mul_sum]
  have hmul (q p : Fin 4) :
      frameComponent a q * pderiv q (frameComponent a p * pderiv p f) =
        frameComponent a q * pderiv q (frameComponent a p) * pderiv p f +
          frameComponent a q * frameComponent a p * pderiv q (pderiv p f) := by
    rw [pderiv_mul, mul_add, mul_assoc, mul_assoc]
  simp_rw [hmul, sum_add_distrib]
  refine congrArg₂ HAdd.hAdd ?_ rfl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul]

lemma sum_frame_first (f : Poly) :
    ∑ a, ∑ p, (∑ q, frameComponent a q * pderiv q (frameComponent a p)) * pderiv p f =
      (-3 : ℝ) • euler f := by
  have hterm (a : Fin 3) (p : Fin 4) :
      (∑ q, frameComponent a q * pderiv q (frameComponent a p)) * pderiv p f =
        -(X p * pderiv p f) := by
    rw [← neg_mul]
    congr 1
    rw [← frameDeriv_apply, frameDeriv_component]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => hterm a p) ?_
  simp_rw [Finset.sum_neg_distrib, ← euler_apply, Fin.sum_univ_three, neg_add]
  exact sum_three_neg _

lemma sum_frame_second (f : Poly) :
    ∑ a, ∑ q, ∑ p, frameComponent a q * frameComponent a p * pderiv q (pderiv p f) =
      r2 * laplacianPoly f - (euler (euler f) - euler f) := by
  have hreorder :
      ∑ a, ∑ q, ∑ p, frameComponent a q * frameComponent a p * pderiv q (pderiv p f) =
        ∑ q, ∑ p, (∑ a, frameComponent a q * frameComponent a p) *
          pderiv q (pderiv p f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul]
  rw [hreorder]
  simp_rw [frame_quad, sub_mul, Finset.sum_sub_distrib]
  refine congrArg₂ HSub.hSub ?_ ?_
  · simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, if_pos (mem_univ _)]
    rw [laplacianPoly_apply, ← Finset.mul_sum]
  · have hswap :
        ∑ q, ∑ p, X q * X p * pderiv q (pderiv p f) =
          ∑ p, ∑ q, X p * X q * pderiv p (pderiv q f) := by
      rw [Finset.sum_comm]
    rw [hswap]
    have he := euler_euler f
    rw [he, add_sub_cancel_left]

lemma sub_sub_add (a b c : Poly) : a - (b - c) = a - b + c := by
  abel

lemma sum_frame_sq (f : Poly) :
    ∑ a : Fin 3, frameDeriv a (frameDeriv a f) =
      r2 * laplacianPoly f - euler (euler f) - (2 : ℝ) • euler f := by
  simp_rw [frameDeriv_sq, sum_add_distrib, sum_frame_first, sum_frame_second]
  have hsm : (-3 : ℝ) • euler f + euler f = (-2 : ℝ) • euler f := by
    nth_rw 2 [← one_smul ℝ (euler f)]
    rw [← add_smul]
    norm_num
  rw [sub_sub_add]
  have hre :
      (-3 : ℝ) • euler f + (r2 * laplacianPoly f - euler (euler f) + euler f) =
        r2 * laplacianPoly f - euler (euler f) + ((-3 : ℝ) • euler f + euler f) := by
    abel
  rw [hre, hsm, neg_smul, ← sub_eq_add_neg]

theorem sphereLaplacian_eigen (n : ℕ) (f : H n) :
    ∑ a : Fin 3, frameDeriv a (frameDeriv a (polyOf f)) =
      -((n * (n + 2) : ℕ) : ℝ) • polyOf f := by
  rw [sum_frame_sq, polyOf_harmonic, mul_zero, zero_sub,
    euler_homogeneous (polyOf_isHomogeneous f), map_smul,
    euler_homogeneous (polyOf_isHomogeneous f), smul_smul, smul_smul]
  rw [sub_eq_add_neg, ← neg_add, ← add_smul, ← neg_smul]
  congr 1
  push_cast
  ring

def gradSection (n : ℕ) : H n →ₗ[ℝ] (Fin 3 → H n) :=
  LinearMap.pi fun a => E_preserves_harmonic n a

theorem gradSection_sphereDiv (n : ℕ) (f : H n) :
    sphereDiv n (gradSection n f) = -((n * (n + 2) : ℕ) : ℝ) • f := by
  apply Subtype.ext
  apply Subtype.ext
  rw [sphereDiv_apply]
  simp only [gradSection, LinearMap.pi_apply, E_preserves_harmonic_coe, polyOf,
    LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_sum, Submodule.coe_smul]
  exact sphereLaplacian_eigen n f

/-- Coefficient-degree divergence-free fields: the kernel of `∑ E a (f a)`. -/
def divFree (n : ℕ) : Submodule ℝ (Fin 3 → H n) :=
  LinearMap.ker (sphereDiv n)

lemma surjective_of_section {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {c : ℝ} (hc : c ≠ 0) (s : N →ₗ[ℝ] M) (f : M →ₗ[ℝ] N)
    (h : ∀ y, f (s y) = c • y) : Function.Surjective f := by
  intro y
  refine ⟨s (c⁻¹ • y), ?_⟩
  rw [h, smul_smul, mul_inv_cancel₀ hc, one_smul]

lemma eigen_ne_zero {n : ℕ} (hn : 1 ≤ n) : -((n * (n + 2) : ℕ) : ℝ) ≠ 0 := by
  rw [neg_ne_zero]
  exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)

lemma finrank_triple (n : ℕ) : finrank ℝ (Fin 3 → H n) = 3 * (n + 1) ^ 2 := by
  haveI : Module.Free ℝ (H n) := Module.Free.of_divisionRing ℝ (H n)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_harmonic, nsmul_eq_mul]
  norm_cast

lemma sphereDiv_comp_grad (n : ℕ) :
    (sphereDiv n).comp (gradSection n) = -((n * (n + 2) : ℕ) : ℝ) • LinearMap.id := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, gradSection_sphereDiv]

lemma E_zero (a : Fin 3) : E_preserves_harmonic 0 a = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  have hfold (g : H 0) : (↑↑g : Poly) = polyOf g := by
    simp [polyOf, LinearMap.comp_apply, Submodule.subtype_apply]
  rw [LinearMap.zero_apply, hfold, hfold, E_preserves_harmonic_coe, map_zero]
  exact frameDeriv_of_degree_zero (polyOf_isHomogeneous f) a

lemma sphereDiv_zero : sphereDiv 0 = 0 := by
  apply LinearMap.ext
  intro f
  rw [sphereDiv_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [E_zero, LinearMap.zero_apply]

theorem finrank_divFree_zero : finrank ℝ (divFree 0) = 3 := by
  rw [divFree, sphereDiv_zero, LinearMap.ker_zero, finrank_top, finrank_triple]
  norm_num

theorem finrank_divFree {n : ℕ} (hn : 1 ≤ n) :
    finrank ℝ (divFree n) = 2 * (n + 1) ^ 2 := by
  have hsurj : Function.Surjective (sphereDiv n) :=
    @surjective_of_section (Fin 3 → H n) (H n) _ _ _ _ _
      (eigen_ne_zero hn) (gradSection n) (sphereDiv n) (gradSection_sphereDiv n)
  rw [divFree]
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (K := ℝ) (V := Fin 3 → H n) (V₂ := H n) (sphereDiv n)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_harmonic, finrank_triple] at hrank
  set a := (n + 1) ^ 2
  have h3 : a + 2 * a = 3 * a := by
    zify
    ring
  rw [← h3] at hrank
  exact Nat.add_left_cancel hrank

/-! ### Ambient maps -/

abbrev Vec (k : ℕ) := Fin 4 → H k

def ambientDivPoly (k : ℕ) : Vec k →ₗ[ℝ] Poly :=
  ∑ i : Fin 4, (pderiv i).toLinearMap.comp (polyOf.comp (LinearMap.proj i))

lemma ambientDivPoly_apply (k : ℕ) (P : Vec k) :
    ambientDivPoly k P = ∑ i, pderiv i (polyOf (P i)) := by
  simp [ambientDivPoly, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

def radialPoly (k : ℕ) : Vec k →ₗ[ℝ] Poly :=
  ∑ i : Fin 4, (LinearMap.mulLeft ℝ (X i)).comp (polyOf.comp (LinearMap.proj i))

lemma radialPoly_apply (k : ℕ) (P : Vec k) :
    radialPoly k P = ∑ i, X i * polyOf (P i) := by
  simp [radialPoly, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.proj_apply]

lemma ambientDiv_isHomogeneous (m : ℕ) (P : Vec (m + 1)) :
    (ambientDivPoly (m + 1) P).IsHomogeneous m := by
  rw [ambientDivPoly_apply]
  refine IsHomogeneous.sum univ _ m fun i _ => ?_
  have h := (polyOf_isHomogeneous (P i)).pderiv (i := i)
  have : (m + 1) - 1 = m := by omega
  rwa [this] at h

lemma ambientDiv_laplacian (k : ℕ) (P : Vec k) : laplacianPoly (ambientDivPoly k P) = 0 := by
  rw [ambientDivPoly_apply, map_sum]
  simp_rw [laplacian_pderiv, polyOf_harmonic, map_zero, Finset.sum_const_zero]

def ambientDivH (m : ℕ) : Vec (m + 1) →ₗ[ℝ] H m :=
  LinearMap.codRestrict (H m)
    (LinearMap.codRestrict (R m) (ambientDivPoly (m + 1)) fun P => by
      simpa [mem_homogeneousSubmodule] using ambientDiv_isHomogeneous m P)
    fun P => by
      rw [mem_H, LinearMap.codRestrict_apply, ambientDiv_laplacian]

lemma radial_isHomogeneous (k : ℕ) (P : Vec k) :
    (radialPoly k P).IsHomogeneous (k + 1) := by
  rw [radialPoly_apply]
  refine IsHomogeneous.sum univ _ (k + 1) fun i _ => ?_
  have hmul := (isHomogeneous_X (σ := Fin 4) ℝ i).mul (polyOf_isHomogeneous (P i))
  rw [Nat.add_comm] at hmul
  exact hmul

lemma laplacian_X_mul {f : Poly} (hΔ : laplacianPoly f = 0) (i : Fin 4) :
    laplacianPoly (X i * f) = (2 : ℝ) • pderiv i f := by
  rw [laplacianPoly_apply]
  have h (j : Fin 4) :
      pderiv j (pderiv j (X i * f)) =
        (if i = j then (2 : ℝ) • pderiv i f else 0) + X i * pderiv j (pderiv j f) := by
    by_cases hj : j = i
    · subst hj
      rw [pderiv_mul, pderiv_X_self, one_mul, map_add, pderiv_mul, pderiv_X_self, one_mul,
        two_smul, if_pos rfl]
      abel
    · rw [pderiv_mul, pderiv_X_of_ne (Ne.symm hj), zero_mul, zero_add, pderiv_mul,
        pderiv_X_of_ne (Ne.symm hj), zero_mul, zero_add, if_neg (Ne.symm hj), zero_add]
  simp_rw [h]
  rw [sum_add_distrib, ← Finset.mul_sum, ← laplacianPoly_apply, hΔ, mul_zero, add_zero,
    Finset.sum_ite_eq, if_pos (mem_univ i)]

lemma laplacian_radial (k : ℕ) (P : Vec k) :
    laplacianPoly (radialPoly k P) = (2 : ℝ) • ambientDivPoly k P := by
  rw [radialPoly_apply, ambientDivPoly_apply, map_sum]
  simp_rw [laplacian_X_mul (polyOf_harmonic _)]
  rw [← Finset.smul_sum]

lemma pderiv_X_mul (i : Fin 4) (f : Poly) :
    pderiv i (X i * f) = f + X i * pderiv i f := by
  rw [pderiv_mul, pderiv_X_self, one_mul]

lemma sum_pderiv_X_mul {m : ℕ} {f : Poly} (hf : f.IsHomogeneous m) :
    ∑ i : Fin 4, pderiv i (X i * f) = ((4 : ℝ) + m) • f := by
  simp_rw [pderiv_X_mul, sum_add_distrib, hf.sum_X_mul_pderiv]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]
  norm_num

lemma sum_pderiv_r2_pderiv {m : ℕ} {f : Poly} (hf : f.IsHomogeneous m)
    (hΔ : laplacianPoly f = 0) :
    ∑ i : Fin 4, pderiv i (r2 * pderiv i f) = (2 * (m : ℝ)) • f := by
  have h (i : Fin 4) :
      pderiv i (r2 * pderiv i f) =
        (2 : ℝ) • (X i * pderiv i f) + r2 * pderiv i (pderiv i f) := by
    rw [pderiv_mul, pderiv_r2, ← smul_mul_assoc]
  simp_rw [h, sum_add_distrib]
  have hrest : ∑ i, r2 * pderiv i (pderiv i f) = r2 * laplacianPoly f := by
    rw [laplacianPoly_apply, ← Finset.mul_sum]
  rw [hrest, hΔ, mul_zero, add_zero, ← Finset.smul_sum, hf.sum_X_mul_pderiv,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- Cleared-denominator divergence section, `2 k • (X i * f) − r² ∂i f`, with `k = m + 1`. -/
def divSectionPoly (m : ℕ) (i : Fin 4) : H m →ₗ[ℝ] Poly :=
  (2 * ((m + 1 : ℕ) : ℝ)) • (LinearMap.mulLeft ℝ (X i)).comp polyOf -
    (LinearMap.mulLeft ℝ r2).comp ((pderiv i).toLinearMap.comp polyOf)

lemma divSectionPoly_apply (m : ℕ) (i : Fin 4) (f : H m) :
    divSectionPoly m i f =
      (2 * ((m + 1 : ℕ) : ℝ)) • (X i * polyOf f) - r2 * pderiv i (polyOf f) := by
  simp [divSectionPoly, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]

lemma divScale_mul (m : ℕ) :
    (2 * ((m + 1 : ℕ) : ℝ)) * ((4 : ℝ) + m) - 2 * (m : ℝ) = 2 * ((m + 2 : ℕ) : ℝ) ^ 2 := by
  push_cast
  ring

lemma divSection_div (m : ℕ) (f : H m) :
    ∑ i : Fin 4, pderiv i (divSectionPoly m i f) =
      (2 * ((m + 2 : ℕ) : ℝ) ^ 2) • polyOf f := by
  have h (i : Fin 4) :
      pderiv i (divSectionPoly m i f) =
        (2 * ((m + 1 : ℕ) : ℝ)) • pderiv i (X i * polyOf f) -
          pderiv i (r2 * pderiv i (polyOf f)) := by
    rw [divSectionPoly_apply, map_sub]
    have hsm :
        pderiv i ((2 * ((m + 1 : ℕ) : ℝ)) • (X i * polyOf f)) =
          (2 * ((m + 1 : ℕ) : ℝ)) • pderiv i (X i * polyOf f) := by
      change (pderiv i).toLinearMap _ = (2 * ((m + 1 : ℕ) : ℝ)) • (pderiv i).toLinearMap _
      exact LinearMap.map_smul _ _ _
    rw [hsm]
  simp_rw [h, sum_sub_distrib, ← Finset.smul_sum]
  rw [sum_pderiv_X_mul (polyOf_isHomogeneous f),
    sum_pderiv_r2_pderiv (polyOf_isHomogeneous f) (polyOf_harmonic f), smul_smul, ← sub_smul,
    divScale_mul]

lemma laplacian_r2_pderiv {m : ℕ} {f : Poly} (hf : f.IsHomogeneous m) (hΔ : laplacianPoly f = 0)
    (i : Fin 4) :
    laplacianPoly (r2 * pderiv i f) = (4 * ((m : ℝ) + 1)) • pderiv i f := by
  by_cases hm : m = 0
  · subst hm
    simp [pderiv_of_homogeneous_zero hf, mul_zero, map_zero, zero_smul]
  · have hu : (pderiv i f).IsHomogeneous (m - 1) := hf.pderiv
    have hΔu : laplacianPoly (pderiv i f) = 0 := by
      rw [laplacian_pderiv, hΔ, map_zero]
    rw [laplacian_mul_r2 hu, hΔu, mul_zero, zero_add]
    have hdeg : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
      have hm1 : 1 ≤ m := by omega
      rw [Nat.cast_sub hm1]
      ring
    rw [hdeg]

lemma laplacian_divSection (m : ℕ) (i : Fin 4) (f : H m) :
    laplacianPoly (divSectionPoly m i f) = 0 := by
  rw [divSectionPoly_apply, map_sub, map_smul, laplacian_X_mul (polyOf_harmonic f),
    laplacian_r2_pderiv (polyOf_isHomogeneous f) (polyOf_harmonic f), smul_smul]
  have hcoef : (2 * ((m + 1 : ℕ) : ℝ)) * 2 - 4 * ((m : ℝ) + 1) = 0 := by
    push_cast
    ring
  rw [← sub_smul, hcoef, zero_smul]

lemma divSection_isHomogeneous (m : ℕ) (i : Fin 4) (f : H m) :
    (divSectionPoly m i f).IsHomogeneous (m + 1) := by
  rw [divSectionPoly_apply, smul_eq_C_mul]
  have hX := (isHomogeneous_X (σ := Fin 4) ℝ i).mul (polyOf_isHomogeneous f)
  have hdegX : 1 + m = m + 1 := by omega
  rw [hdegX] at hX
  by_cases hm : m = 0
  · subst hm
    rw [pderiv_of_homogeneous_zero (polyOf_isHomogeneous f), mul_zero, sub_zero]
    exact hX.C_mul _
  · have hp := (polyOf_isHomogeneous f).pderiv (i := i)
    have hr := isHomogeneous_r2.mul hp
    have hdeg : 2 + (m - 1) = m + 1 := by omega
    rw [hdeg] at hr
    exact (hX.C_mul _).sub hr

def divSection (m : ℕ) : H m →ₗ[ℝ] Vec (m + 1) :=
  LinearMap.pi fun i =>
    LinearMap.codRestrict (H (m + 1))
      (LinearMap.codRestrict (R (m + 1)) (divSectionPoly m i) fun f => by
        simpa [mem_homogeneousSubmodule] using divSection_isHomogeneous m i f)
      fun f => by
        rw [mem_H, LinearMap.codRestrict_apply, laplacian_divSection]

lemma ambientDiv_divSection (m : ℕ) :
    (ambientDivH m).comp (divSection m) = (2 * ((m + 2 : ℕ) : ℝ) ^ 2) • LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul,
    Submodule.coe_smul]
  simp only [ambientDivH, divSection, LinearMap.codRestrict_apply, LinearMap.pi_apply,
    ambientDivPoly_apply, polyOf, LinearMap.comp_apply, Submodule.subtype_apply]
  exact divSection_div m f

lemma divNorm_ne_zero (m : ℕ) : (2 * ((m + 2 : ℕ) : ℝ) ^ 2) ≠ 0 := by
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast (by omega : m + 2 ≠ 0)))

def tangencyPoly (m : ℕ) (i : Fin 4) : H (m + 2) →ₗ[ℝ] Poly :=
  (pderiv i).toLinearMap.comp polyOf

lemma tangency_isHomogeneous (m : ℕ) (i : Fin 4) (h : H (m + 2)) :
    (tangencyPoly m i h).IsHomogeneous (m + 1) := by
  have hp := (polyOf_isHomogeneous h).pderiv (i := i)
  have : (m + 2) - 1 = m + 1 := by omega
  simpa [tangencyPoly, LinearMap.comp_apply, this] using hp

lemma tangency_harmonic (m : ℕ) (i : Fin 4) (h : H (m + 2)) :
    laplacianPoly (tangencyPoly m i h) = 0 := by
  simp [tangencyPoly, LinearMap.comp_apply, laplacian_pderiv, polyOf_harmonic]

def tangencyVec (m : ℕ) : H (m + 2) →ₗ[ℝ] Vec (m + 1) :=
  LinearMap.pi fun i =>
    LinearMap.codRestrict (H (m + 1))
      (LinearMap.codRestrict (R (m + 1)) (tangencyPoly m i) fun h => by
        simpa [mem_homogeneousSubmodule] using tangency_isHomogeneous m i h)
      fun h => by
        rw [mem_H, LinearMap.codRestrict_apply, tangency_harmonic]

lemma tangency_component (m : ℕ) (i : Fin 4) (h : H (m + 2)) :
    polyOf (tangencyVec m h i) = pderiv i (polyOf h) := by
  simp only [polyOf, tangencyVec, LinearMap.pi_apply, LinearMap.comp_apply,
    Submodule.subtype_apply]
  erw [LinearMap.codRestrict_apply]
  simp [tangencyPoly, polyOf, LinearMap.comp_apply, Submodule.subtype_apply]

lemma tangency_div (m : ℕ) (h : H (m + 2)) :
    ambientDivPoly (m + 1) (tangencyVec m h) = 0 := by
  rw [ambientDivPoly_apply]
  simp_rw [tangency_component]
  rw [← laplacianPoly_apply, polyOf_harmonic]

lemma tangency_radial (m : ℕ) (h : H (m + 2)) :
    radialPoly (m + 1) (tangencyVec m h) = ((m + 2 : ℕ) : ℝ) • polyOf h := by
  rw [radialPoly_apply]
  simp_rw [tangency_component, ← euler_apply]
  exact euler_homogeneous (polyOf_isHomogeneous h)

def tangency (m : ℕ) : H (m + 2) →ₗ[ℝ] LinearMap.ker (ambientDivH m) :=
  LinearMap.codRestrict (LinearMap.ker (ambientDivH m)) (tangencyVec m) fun h => by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    apply Subtype.ext
    simp only [ambientDivH, LinearMap.codRestrict_apply, polyOf, LinearMap.comp_apply,
      Submodule.subtype_apply]
    exact tangency_div m h

def radialOnKer (m : ℕ) : LinearMap.ker (ambientDivH m) →ₗ[ℝ] Poly :=
  (radialPoly (m + 1)).comp (LinearMap.ker (ambientDivH m)).subtype

lemma radialOnKer_harmonic (m : ℕ) (w : LinearMap.ker (ambientDivH m)) :
    laplacianPoly (radialOnKer m w) = 0 := by
  have hdiv : ambientDivPoly (m + 1) w.1 = 0 := by
    have hw : ambientDivH m w.1 = 0 := w.2
    apply_fun (fun z : H m => (z : R m).1) at hw
    simpa [ambientDivH, LinearMap.codRestrict_apply, polyOf, LinearMap.comp_apply,
      Submodule.subtype_apply] using hw
  rw [radialOnKer, LinearMap.comp_apply, Submodule.subtype_apply, laplacian_radial, hdiv,
    smul_zero]

def radialH (m : ℕ) : LinearMap.ker (ambientDivH m) →ₗ[ℝ] H (m + 2) :=
  LinearMap.codRestrict (H (m + 2))
    (LinearMap.codRestrict (R (m + 2)) (radialOnKer m) fun w => by
      simpa [radialOnKer, LinearMap.comp_apply, mem_homogeneousSubmodule] using
        radial_isHomogeneous (m + 1) w.1)
    fun w => by
      rw [mem_H, LinearMap.codRestrict_apply, radialOnKer_harmonic]

lemma radial_tangency (m : ℕ) :
    (radialH m).comp (tangency m) = ((m + 2 : ℕ) : ℝ) • LinearMap.id := by
  apply LinearMap.ext
  intro h
  apply Subtype.ext
  apply Subtype.ext
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul,
    Submodule.coe_smul]
  simp only [radialH, tangency, radialOnKer, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, polyOf]
  exact tangency_radial m h

lemma tangencyScale_ne_zero (m : ℕ) : ((m + 2 : ℕ) : ℝ) ≠ 0 := by
  exact_mod_cast (by omega : m + 2 ≠ 0)

lemma finrank_Vec (k : ℕ) : finrank ℝ (Vec k) = 4 * (k + 1) ^ 2 := by
  haveI : Module.Free ℝ (H k) := Module.Free.of_divisionRing ℝ (H k)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_harmonic, nsmul_eq_mul]
  norm_cast

lemma finrank_ker_div (m : ℕ) :
    finrank ℝ (LinearMap.ker (ambientDivH m)) = 4 * (m + 2) ^ 2 - (m + 1) ^ 2 := by
  have hsurj : Function.Surjective (ambientDivH m) :=
    @surjective_of_section (Vec (m + 1)) (H m) _ _ _ _ _
      (divNorm_ne_zero m) (divSection m) (ambientDivH m) fun y => by
        simpa [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
          DFunLike.congr_fun (ambientDiv_divSection m) y
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (K := ℝ) (V := Vec (m + 1)) (V₂ := H m) (ambientDivH m)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_harmonic, finrank_Vec] at hrank
  rw [← hrank, Nat.add_sub_cancel_left]

private lemma radialH_surjective (m : ℕ) : Function.Surjective (radialH m) := by
  intro y
  let c : ℝ := (m + 2 : ℕ)
  refine ⟨tangency m (c⁻¹ • y), ?_⟩
  have happly : radialH m (tangency m y) = c • y := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      DFunLike.congr_fun (radial_tangency m) y
  have hc : c ≠ 0 := tangencyScale_ne_zero m
  rw [map_smul, map_smul, happly, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma submodule_rank_nullity {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] (S : Submodule ℝ V)
    (f : S →ₗ[ℝ] W) :
    finrank ℝ (LinearMap.range f) + finrank ℝ (LinearMap.ker f) = finrank ℝ S :=
  LinearMap.finrank_range_add_finrank_ker f

set_option maxHeartbeats 800000 in
lemma finrank_ker_radial (m : ℕ) :
    finrank ℝ (LinearMap.ker (radialH m)) = 2 * (m + 1) * (m + 3) := by
  have hrank := submodule_rank_nullity
    (V := Vec (m + 1)) (W := H (m + 2)) (LinearMap.ker (ambientDivH m)) (radialH m)
  rw [LinearMap.range_eq_top.2 (radialH_surjective m), finrank_top, finrank_harmonic,
    finrank_ker_div] at hrank
  have hcount :
      4 * (m + 2) ^ 2 - (m + 1) ^ 2 - (m + 3) ^ 2 = 2 * (m + 1) * (m + 3) := by
    have hsum : (m + 1) ^ 2 + (m + 3) ^ 2 + 2 * (m + 1) * (m + 3) = 4 * (m + 2) ^ 2 := by
      zify
      ring
    rw [Nat.sub_sub, ← hsum, Nat.add_sub_cancel_left]
  rw [← hcount, ← hrank, Nat.add_sub_cancel_left]

/-- Maps `ℝ⁴ → ℝ⁴` with components in `H k`, divergence zero, and `∑ X i * P i = 0`. -/
def ambientW (k : ℕ) : Submodule ℝ (Vec k) :=
  (ambientDivPoly k).ker ⊓ (radialPoly k).ker

lemma ambientW_succ_eq (m : ℕ) :
    ambientW (m + 1) =
      (LinearMap.ker (radialH m)).map (LinearMap.ker (ambientDivH m)).subtype := by
  have hdiv : LinearMap.ker (ambientDivH m) = LinearMap.ker (ambientDivPoly (m + 1)) := by
    simp [ambientDivH, LinearMap.ker_codRestrict]
  have hrad : LinearMap.ker (radialH m) = LinearMap.ker (radialOnKer m) := by
    simp [radialH, LinearMap.ker_codRestrict]
  have hcomp : LinearMap.ker (radialOnKer m) =
      (LinearMap.ker (radialPoly (m + 1))).comap (LinearMap.ker (ambientDivH m)).subtype := by
    simp [radialOnKer, LinearMap.ker_comp]
  rw [ambientW, ← hdiv, hrad, hcomp, Submodule.map_comap_subtype]

theorem finrank_ambientW {k : ℕ} (hk : 1 ≤ k) :
    finrank ℝ (ambientW k) = 2 * k * (k + 2) := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    rw [ambientW_succ_eq, Submodule.finrank_map_subtype_eq, finrank_ker_radial]

theorem finrank_ambientW_one : finrank ℝ (ambientW 1) = 6 := by
  have h := finrank_ambientW (k := 1) (by decide)
  norm_num at h
  exact h

theorem finrank_ambientW_fifteen : finrank ℝ (ambientW 15) = 510 := by
  have h := finrank_ambientW (k := 15) (by decide)
  norm_num at h
  exact h

#print axioms sphereLaplacian_eigen
#print axioms sphereDiv_eq_ambientDiv
#print axioms finrank_divFree
#print axioms finrank_divFree_zero
#print axioms finrank_ambientW
#print axioms finrank_ambientW_one
#print axioms finrank_ambientW_fifteen

end Unification.S3Model
