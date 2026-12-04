import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Homogeneous harmonics on `ℝ⁴`

Stage 1 of `turbulence-ninefourths/docs/S3_MODEL_PLAN.md`. No group, and no import of
`Quaternions.lean`.

`R k` is the homogeneous component of degree `k`, with the monomial basis.
`laplacianPoly` is `∑ ∂ᵢ²`. The product rule and Euler's identity give

`Δ(r² u) = r² Δu + 4 (d + 2) • u`

for `u` homogeneous of degree `d`. The operator
`T q = 4 (m + 2) • q + r² Δq` on degree `m` is that identity read on `Δ(r² q)`.
Its leading scalar is positive. The Fischer product, with weights `α!`, makes `T`
positive definite, hence bijective on each finite-dimensional component. Every
homogeneous polynomial is therefore uniquely `h + r² q` with `h` harmonic, and

`finrank (H k) = (k + 1) ^ 2`.

The plan's wording is an induction on that scalar. The scalar is the same one;
bijectivity of `T` is the induction step, with the factorial weights supplying the
sign that a bare induction on `ker T` does not see.
-/

noncomputable section

namespace Unification.S3Model

open Finset Finsupp Module MvPolynomial
open scoped BigOperators

abbrev Poly := MvPolynomial (Fin 4) ℝ

instance : Infinite ℝ :=
  Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective

/-- Sum of squares of the four coordinates. -/
def r2 : Poly := ∑ i : Fin 4, X i ^ 2

/-- Homogeneous polynomials of degree `k`. -/
abbrev R (k : ℕ) : Submodule ℝ Poly := homogeneousSubmodule (Fin 4) ℝ k

instance (k : ℕ) : FiniteDimensional ℝ (R k) :=
  (Submodule.fg_iff_finiteDimensional (R k)).mp (homogeneousSubmodule_fg (Fin 4) ℝ k)

lemma isHomogeneous_r2 : r2.IsHomogeneous 2 := by
  refine IsHomogeneous.sum Finset.univ (fun i => X i ^ 2) 2 fun i _ => ?_
  simpa using isHomogeneous_X_pow (R := ℝ) i 2

/-- Multi-indices of weighted degree `k` in four variables. -/
def monomialSet (k : ℕ) : Set (Fin 4 →₀ ℕ) := {d | degree d = k}

lemma mem_monomialSet (k : ℕ) (d : Fin 4 →₀ ℕ) : d ∈ monomialSet k ↔ degree d = k := by
  simp [monomialSet]

lemma mem_antidiag_degree (k : ℕ) (d : Fin 4 →₀ ℕ) :
    d ∈ (univ : Finset (Fin 4)).finsuppAntidiag k ↔ d ∈ monomialSet k := by
  rw [mem_finsuppAntidiag, mem_monomialSet]
  constructor
  · rintro ⟨hsum, _⟩
    simpa [degree_eq_sum] using hsum
  · intro h
    exact ⟨by simpa [degree_eq_sum] using h, subset_univ _⟩

instance monomialSet.instFintype (k : ℕ) : Fintype (monomialSet k) :=
  Fintype.ofFinset ((univ : Finset (Fin 4)).finsuppAntidiag k) (mem_antidiag_degree k)

lemma card_monomialSet (k : ℕ) : Fintype.card (monomialSet k) = (k + 3).choose 3 := by
  rw [Fintype.card_of_finset' ((univ : Finset (Fin 4)).finsuppAntidiag k) (mem_antidiag_degree k)]
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  have hk : 4 + k - 1 = k + 3 := by omega
  rw [hk, ← Nat.choose_symm (show k ≤ k + 3 by omega)]
  rw [show (k + 3) - k = 3 by omega]

lemma R_eq_restrict (k : ℕ) : R k = restrictSupport ℝ (monomialSet k) := by
  simpa [R, restrictSupport, monomialSet] using
    homogeneousSubmodule_eq_finsupp_supported (Fin 4) ℝ k

/-- The monomials of degree `k`. -/
def monomialBasis (k : ℕ) : Basis (monomialSet k) ℝ (R k) :=
  (basisRestrictSupport ℝ (monomialSet k)).map
    (LinearEquiv.ofEq (restrictSupport ℝ (monomialSet k)) (R k) (R_eq_restrict k).symm)

theorem finrank_R (k : ℕ) : finrank ℝ (R k) = (k + 3).choose 3 := by
  rw [finrank_eq_card_basis (monomialBasis k), card_monomialSet]

/-! ### Laplacian -/

def laplacianPoly : Poly →ₗ[ℝ] Poly :=
  ∑ i : Fin 4, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

lemma laplacianPoly_apply (p : Poly) :
    laplacianPoly p = ∑ i : Fin 4, pderiv i (pderiv i p) := by
  unfold laplacianPoly
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply]
  rfl

lemma pderiv_of_homogeneous_zero {p : Poly} (hp : p.IsHomogeneous 0) (i : Fin 4) :
    pderiv i p = 0 := by
  have hdeg : p.totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous (σ := Fin 4) (p := p)).2 hp
  rw [(totalDegree_eq_zero_iff_eq_C (p := p)).1 hdeg]
  simp [pderiv_C]

lemma second_pderiv_homogeneous (k : ℕ) {p : Poly} (hp : p.IsHomogeneous k) (i : Fin 4) :
    (pderiv i (pderiv i p)).IsHomogeneous (k - 2) := by
  have h2 := (hp.pderiv (i := i)).pderiv (i := i)
  have : (k - 1) - 1 = k - 2 := by omega
  rwa [this] at h2

lemma laplacian_homogeneous (k : ℕ) {p : Poly} (hp : p.IsHomogeneous k) :
    (laplacianPoly p).IsHomogeneous (k - 2) := by
  rw [laplacianPoly_apply]
  exact IsHomogeneous.sum univ _ (k - 2) fun i _ => second_pderiv_homogeneous k hp i

lemma laplacian_low {k : ℕ} (hk : k < 2) (p : R k) : laplacianPoly (p : Poly) = 0 := by
  rw [laplacianPoly_apply]
  refine sum_eq_zero fun i _ => ?_
  have h1 : (pderiv i (p : Poly)).IsHomogeneous 0 := by
    have h := p.2.pderiv (i := i)
    have : k - 1 = 0 := by omega
    rwa [this] at h
  exact pderiv_of_homogeneous_zero h1 i

lemma pderiv_X_sq (i j : Fin 4) :
    pderiv i ((X j : Poly) ^ 2) = if i = j then (2 : ℝ) • (X i : Poly) else 0 := by
  classical
  rw [pow_two, pderiv_mul]
  by_cases hij : i = j
  · subst hij
    simp only [pderiv_X_self, one_mul, mul_one, ite_true]
    rw [two_smul ℝ (X i : Poly)]
  · simp [hij, pderiv_X_of_ne (Ne.symm hij)]

lemma pderiv_r2 (i : Fin 4) : pderiv i r2 = (2 : ℝ) • X i := by
  classical
  unfold r2
  rw [map_sum]
  simp_rw [pderiv_X_sq]
  simp [Finset.sum_ite_eq, mem_univ]

lemma pderiv_two_mul_r2 (i : Fin 4) (u : Poly) :
    pderiv i (pderiv i (r2 * u)) =
      (2 : ℝ) • u + (4 : ℝ) • (X i * pderiv i u) + r2 * pderiv i (pderiv i u) := by
  have h1 : pderiv i (r2 * u) = (2 : ℝ) • (X i * u) + r2 * pderiv i u := by
    rw [pderiv_mul, pderiv_r2, ← smul_mul_assoc]
  rw [h1, map_add]
  have h2 : pderiv i ((2 : ℝ) • (X i * u)) =
      (2 : ℝ) • u + (2 : ℝ) • (X i * pderiv i u) := by
    rw [(pderiv i).map_smul, pderiv_mul, pderiv_X_self, one_mul, smul_add]
  have h3 : pderiv i (r2 * pderiv i u) =
      (2 : ℝ) • (X i * pderiv i u) + r2 * pderiv i (pderiv i u) := by
    rw [pderiv_mul, pderiv_r2, ← smul_mul_assoc]
  rw [h2, h3]
  set v : Poly := X i * pderiv i u
  have h22 : (2 : ℝ) • v + (2 : ℝ) • v = (4 : ℝ) • v := by
    rw [← add_smul]
    norm_num
  calc
    (2 : ℝ) • u + (2 : ℝ) • v + ((2 : ℝ) • v + r2 * pderiv i (pderiv i u)) =
        (2 : ℝ) • u + ((2 : ℝ) • v + (2 : ℝ) • v) + r2 * pderiv i (pderiv i u) := by abel
    _ = (2 : ℝ) • u + (4 : ℝ) • v + r2 * pderiv i (pderiv i u) := by rw [h22]

/-- `Δ(r² u) = r² Δu + 4 (d + 2) • u` for `u` homogeneous of degree `d`. -/
theorem laplacian_mul_r2 {d : ℕ} {u : Poly} (hu : u.IsHomogeneous d) :
    laplacianPoly (r2 * u) =
      r2 * laplacianPoly u + (4 * ((d : ℝ) + 2)) • u := by
  rw [laplacianPoly_apply, laplacianPoly_apply]
  simp_rw [pderiv_two_mul_r2]
  rw [sum_add_distrib, sum_add_distrib]
  have hconst : ∑ _ : Fin 4, ((2 : ℝ) • u) = (8 : ℝ) • u := by
    rw [Fin.sum_univ_four]
    have h2 : (2 : ℝ) • u + (2 : ℝ) • u = (4 : ℝ) • u := by
      rw [← add_smul]; norm_num
    calc
      (2 : ℝ) • u + (2 : ℝ) • u + (2 : ℝ) • u + (2 : ℝ) • u =
          ((2 : ℝ) • u + (2 : ℝ) • u) + ((2 : ℝ) • u + (2 : ℝ) • u) := by abel
      _ = (4 : ℝ) • u + (4 : ℝ) • u := by rw [h2]
      _ = (8 : ℝ) • u := by rw [← add_smul]; norm_num
  have hcross : ∑ i : Fin 4, ((4 : ℝ) • (X i * pderiv i u)) =
      (4 * (d : ℝ)) • u := by
    rw [← Finset.smul_sum, hu.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_smul]
  have hrest : ∑ i : Fin 4, r2 * pderiv i (pderiv i u) = r2 * laplacianPoly u := by
    rw [laplacianPoly_apply, ← Finset.mul_sum]
  rw [hconst, hcross, hrest]
  have hscalar : (8 : ℝ) + 4 * (d : ℝ) = 4 * ((d : ℝ) + 2) := by ring
  calc
    (8 : ℝ) • u + (4 * (d : ℝ)) • u + r2 * laplacianPoly u =
        ((8 : ℝ) + 4 * (d : ℝ)) • u + r2 * laplacianPoly u := by
      rw [← add_smul]
    _ = (4 * ((d : ℝ) + 2)) • u + r2 * laplacianPoly u := by rw [hscalar]
    _ = r2 * laplacianPoly u + (4 * ((d : ℝ) + 2)) • u := by abel

theorem laplacian_r2 {d : ℕ} {u : Poly} (hu : u.IsHomogeneous d) (hΔ : laplacianPoly u = 0) :
    laplacianPoly (r2 * u) = (4 * ((d : ℝ) + 2)) • u := by
  rw [laplacian_mul_r2 hu, hΔ, mul_zero, zero_add]

/-! ### Fischer product on one degree

`monoFact m = ∏ (m j)!`. Multiplication by `Xᵢ²` is adjoint to `∂ᵢ²` for this
weighting, so multiplication by `r²` is adjoint to `Δ`. The weights are positive,
so the form is positive definite on each `R k`.
-/

def monomialFinset (k : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  (univ : Finset (Fin 4)).finsuppAntidiag k

lemma mem_monomialFinset (k : ℕ) (m : Fin 4 →₀ ℕ) :
    m ∈ monomialFinset k ↔ degree m = k := by
  rw [monomialFinset, mem_finsuppAntidiag, degree_eq_sum]
  constructor
  · rintro ⟨hsum, _⟩
    exact hsum
  · intro h
    exact ⟨h, subset_univ _⟩

def monoFact (m : Fin 4 →₀ ℕ) : ℝ := ∏ j : Fin 4, ((m j).factorial : ℝ)

lemma monoFact_pos (m : Fin 4 →₀ ℕ) : 0 < monoFact m := by
  unfold monoFact
  exact prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos (m j)

def fischer (k : ℕ) (f g : Poly) : ℝ :=
  ∑ m ∈ monomialFinset k, f.coeff m * g.coeff m * monoFact m

lemma fischer_add_left (k : ℕ) (f₁ f₂ g : Poly) :
    fischer k (f₁ + f₂) g = fischer k f₁ g + fischer k f₂ g := by
  unfold fischer
  have hsum : ∑ m ∈ monomialFinset k, (f₁ + f₂).coeff m * g.coeff m * monoFact m =
      ∑ m ∈ monomialFinset k, (f₁.coeff m * g.coeff m * monoFact m +
        f₂.coeff m * g.coeff m * monoFact m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_add, add_mul, add_mul]
  rw [hsum, Finset.sum_add_distrib]

lemma fischer_smul_left (k : ℕ) (c : ℝ) (f g : Poly) :
    fischer k (c • f) g = c * fischer k f g := by
  unfold fischer
  simp_rw [coeff_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma fischer_zero_left (k : ℕ) (g : Poly) : fischer k 0 g = 0 := by
  simp [fischer]

lemma fischer_self_nonneg (k : ℕ) (f : Poly) : 0 ≤ fischer k f f := by
  unfold fischer
  refine sum_nonneg fun m _ => ?_
  exact mul_nonneg (mul_self_nonneg _) (le_of_lt (monoFact_pos m))

lemma fischer_self_eq_zero {k : ℕ} {f : Poly} (hf : f.IsHomogeneous k) :
    fischer k f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext m
    by_cases hm : m ∈ monomialFinset k
    · have hnn : ∀ n ∈ monomialFinset k, 0 ≤ f.coeff n * f.coeff n * monoFact n :=
        fun n _ => mul_nonneg (mul_self_nonneg _) (le_of_lt (monoFact_pos n))
      have hzero := (sum_eq_zero_iff_of_nonneg hnn).1 h m hm
      rcases mul_eq_zero.mp hzero with hcoeff | hfact
      · exact mul_self_eq_zero.mp hcoeff
      · exact absurd hfact (monoFact_pos m).ne'
    · exact hf.coeff_eq_zero ((mem_monomialFinset k m).not.mp hm)
  · rintro rfl
    simp [fischer]

lemma coeff_X_sq_mul (i : Fin 4) (f : Poly) (m : Fin 4 →₀ ℕ) :
    (X i ^ 2 * f).coeff m =
      if single i 2 ≤ m then f.coeff (m - single i 2) else 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  simp

lemma monoFact_add_two (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    monoFact (m + single i 2) =
      monoFact m * ((m i + 1 : ℕ) : ℝ) * ((m i + 2 : ℕ) : ℝ) := by
  classical
  unfold monoFact
  have hterm (j : Fin 4) :
      (((m + single i 2 : Fin 4 →₀ ℕ) j).factorial : ℝ) =
        ((m j).factorial : ℝ) *
          if j = i then ((m i + 1 : ℕ) : ℝ) * ((m i + 2 : ℕ) : ℝ) else 1 := by
    by_cases hj : j = i
    · rw [hj]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, ite_true]
      have hfac : (m i + 2).factorial =
          (m i).factorial * ((m i + 1) * (m i + 2)) := by
        rw [Nat.factorial_succ (m i + 1), Nat.factorial_succ (m i),
          Nat.mul_comm (m i + 2) ((m i + 1) * (m i).factorial),
          Nat.mul_comm (m i + 1) (m i).factorial, ← Nat.mul_assoc]
      exact_mod_cast hfac
    · simp [hj, Finsupp.add_apply, single_eq_of_ne hj]
  simp_rw [hterm, prod_mul_distrib]
  have hprod : (∏ j : Fin 4,
      if j = i then ((m i + 1 : ℕ) : ℝ) * ((m i + 2 : ℕ) : ℝ) else 1) =
      ((m i + 1 : ℕ) : ℝ) * ((m i + 2 : ℕ) : ℝ) := by
    classical
    rw [Finset.prod_ite]
    have hsingleton : (Finset.univ.filter (fun j : Fin 4 => j = i)) = {i} := by
      ext j
      simp
    rw [hsingleton, Finset.prod_singleton]
    simp
  rw [hprod]
  ring

lemma coeff_second_pderiv (i : Fin 4) (g : Poly) (m : Fin 4 →₀ ℕ) :
    (pderiv i (pderiv i g)).coeff m =
      g.coeff (m + single i 2) * ((m i + 1 : ℕ) : ℝ) * ((m i + 2 : ℕ) : ℝ) := by
  rw [coeff_pderiv, coeff_pderiv]
  have hadd : m + single i 1 + single i 1 = m + single i 2 := by
    ext j
    by_cases hj : j = i
    · simp [hj, Finsupp.add_apply, single_eq_same]
    · simp [hj, Finsupp.add_apply, single_eq_of_ne hj]
  rw [hadd]
  have hidx0 : ((m + single i 1 : Fin 4 →₀ ℕ) i) = m i + 1 := by
    simp [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [hidx0]
  push_cast
  ring

lemma fischer_X_sq (k : ℕ) (i : Fin 4) (f g : Poly) :
    fischer (k + 2) (X i ^ 2 * f) g = fischer k f (pderiv i (pderiv i g)) := by
  classical
  unfold fischer
  let s := monomialFinset k
  let t := (monomialFinset (k + 2)).filter fun m' => single i 2 ≤ m'
  have hsplit (m' : Fin 4 →₀ ℕ) :
      (X i ^ 2 * f).coeff m' * g.coeff m' * monoFact m' =
        if single i 2 ≤ m' then
          f.coeff (m' - single i 2) * g.coeff m' * monoFact m'
        else 0 := by
    rw [coeff_X_sq_mul]
    split_ifs <;> simp
  simp_rw [hsplit, ← sum_filter]
  have hbij :
      ∑ m ∈ s, f.coeff m * g.coeff (m + single i 2) * monoFact (m + single i 2) =
        ∑ m' ∈ t, f.coeff (m' - single i 2) * g.coeff m' * monoFact m' := by
    refine sum_nbij' (fun m => m + single i 2) (fun m' => m' - single i 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [mem_monomialFinset] at hm
      rw [mem_filter, mem_monomialFinset, map_add, degree_single, hm]
      refine ⟨by omega, ?_⟩
      rw [single_le_iff]
      simp [Finsupp.add_apply, Finsupp.single_eq_same]
    · intro m' hm'
      rw [mem_filter, mem_monomialFinset] at hm'
      rw [mem_monomialFinset]
      have hcancel : (m' - single i 2) + single i 2 = m' := by
        ext j
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        refine Nat.sub_add_cancel ?_
        by_cases hj : j = i
        · subst hj
          simpa [single_eq_same] using (single_le_iff.mp hm'.2)
        · simp [hj, single_eq_of_ne hj]
      have hdeg : degree (m' - single i 2) + 2 = degree m' := by
        conv_rhs => rw [← hcancel]
        rw [map_add, degree_single]
      omega
    · intro m hm
      ext j
      rw [Finsupp.tsub_apply, Finsupp.add_apply]
      by_cases hj : j = i
      · simp [hj, Nat.add_sub_cancel]
      · simp [hj, single_eq_of_ne hj]
    · intro m' hm'
      rw [mem_filter] at hm'
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply]
      refine Nat.sub_add_cancel ?_
      by_cases hj : j = i
      · subst hj
        simpa [single_eq_same] using (single_le_iff.mp hm'.2)
      · simp [hj, single_eq_of_ne hj]
    · intro m hm
      have hsub : (m + single i 2) - single i 2 = m := by
        ext j
        rw [Finsupp.tsub_apply, Finsupp.add_apply]
        by_cases hj : j = i
        · simp [hj, Nat.add_sub_cancel]
        · simp [hj, single_eq_of_ne hj]
      rw [hsub]
  rw [← hbij]
  refine sum_congr rfl fun m _ => ?_
  rw [monoFact_add_two, coeff_second_pderiv]
  ring

lemma fischer_sum_left {ι : Type*} (k : ℕ) (s : Finset ι) (F : ι → Poly) (g : Poly) :
    fischer k (∑ i ∈ s, F i) g = ∑ i ∈ s, fischer k (F i) g := by
  unfold fischer
  have hsum : ∑ m ∈ monomialFinset k, (∑ i ∈ s, F i).coeff m * g.coeff m * monoFact m =
      ∑ m ∈ monomialFinset k, ∑ i ∈ s, (F i).coeff m * g.coeff m * monoFact m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hsum, Finset.sum_comm]

lemma fischer_sum_right {ι : Type*} (k : ℕ) (s : Finset ι) (f : Poly) (G : ι → Poly) :
    fischer k f (∑ i ∈ s, G i) = ∑ i ∈ s, fischer k f (G i) := by
  unfold fischer
  have hsum : ∑ m ∈ monomialFinset k, f.coeff m * (∑ i ∈ s, G i).coeff m * monoFact m =
      ∑ m ∈ monomialFinset k, ∑ i ∈ s, f.coeff m * (G i).coeff m * monoFact m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hsum, Finset.sum_comm]

lemma fischer_r2 (k : ℕ) (f g : Poly) :
    fischer (k + 2) (r2 * f) g = fischer k f (laplacianPoly g) := by
  have hmul : r2 * f = ∑ i : Fin 4, X i ^ 2 * f := by
    unfold r2
    rw [Finset.sum_mul]
  rw [hmul, fischer_sum_left]
  simp_rw [fischer_X_sq]
  rw [← fischer_sum_right, ← laplacianPoly_apply]

/-! ### The correction operator -/

/-- Multiplication by `r²`, raising degree by 2. -/
def mulByR2 (k : ℕ) : R k →ₗ[ℝ] R (k + 2) :=
  LinearMap.codRestrict (R (k + 2)) ((LinearMap.mulLeft ℝ r2).comp (R k).subtype) fun p => by
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
      mem_homogeneousSubmodule]
    have h := isHomogeneous_r2.mul p.2
    rwa [Nat.add_comm] at h

@[simp] lemma mulByR2_coe (k : ℕ) (p : R k) : ((mulByR2 k p : R (k + 2)) : Poly) = r2 * (p : Poly) := by
  simp [mulByR2]

/-- `Δ` on degree `m + 2`, landing in degree `m`. -/
def laplacianDown (m : ℕ) : R (m + 2) →ₗ[ℝ] R m :=
  LinearMap.codRestrict (R m) (laplacianPoly.comp (R (m + 2)).subtype) fun p => by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, mem_homogeneousSubmodule]
    have h := laplacian_homogeneous (m + 2) p.2
    have : (m + 2) - 2 = m := by omega
    rwa [this] at h

@[simp] lemma laplacianDown_coe (m : ℕ) (p : R (m + 2)) :
    ((laplacianDown m p : R m) : Poly) = laplacianPoly (p : Poly) := by
  simp [laplacianDown]

/-- `q ↦ r² Δq` on degree `m`, which is `0` for `m < 2`. -/
def r2AfterLap (m : ℕ) : R m →ₗ[ℝ] R m :=
  if hm : 2 ≤ m then
    LinearMap.codRestrict (R m)
      ((LinearMap.mulLeft ℝ r2).comp (laplacianPoly.comp (R m).subtype)) fun p => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
          mem_homogeneousSubmodule]
        have hlap := laplacian_homogeneous m p.2
        have hmul := isHomogeneous_r2.mul hlap
        have hdeg : 2 + (m - 2) = m := by omega
        rwa [hdeg] at hmul
  else 0

lemma r2AfterLap_coe (m : ℕ) (p : R m) :
    ((r2AfterLap m p : R m) : Poly) =
      if 2 ≤ m then r2 * laplacianPoly (p : Poly) else 0 := by
  classical
  unfold r2AfterLap
  by_cases hm : 2 ≤ m
  · simp [hm, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Submodule.subtype_apply]
  · simp [hm]

/-- `T q = 4 (m + 2) • q + r² Δq`. This is `Δ(r² q)` as an endomorphism of `R m`. -/
def T (m : ℕ) : R m →ₗ[ℝ] R m :=
  (4 * ((m : ℝ) + 2)) • LinearMap.id + r2AfterLap m

lemma T_coe (m : ℕ) (p : R m) :
    ((T m p : R m) : Poly) =
      (4 * ((m : ℝ) + 2)) • (p : Poly) +
        if 2 ≤ m then r2 * laplacianPoly (p : Poly) else 0 := by
  simp [T, r2AfterLap_coe, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Submodule.coe_smul]

lemma T_coe_lap (m : ℕ) (p : R m) :
    ((T m p : R m) : Poly) = laplacianPoly (r2 * (p : Poly)) := by
  rw [laplacian_mul_r2 p.2, T_coe]
  by_cases hm : 2 ≤ m
  · simp [hm, add_comm]
  · have hlap : laplacianPoly (p : Poly) = 0 := laplacian_low (by omega) p
    simp [hm, hlap, add_comm]

lemma scalar_pos (m : ℕ) : 0 < 4 * ((m : ℝ) + 2) := by
  positivity

lemma T_eq_zero {m : ℕ} {p : R m} (hp : T m p = 0) : p = 0 := by
  have hpoly := congrArg (fun q : R m => (q : Poly)) hp
  rw [T_coe] at hpoly
  simp only [AddSubmonoid.coe_zero, ZeroMemClass.coe_zero] at hpoly
  by_cases hm : 2 ≤ m
  · simp only [hm, if_true] at hpoly
    have hf := congrArg (fischer m · (p : Poly)) hpoly
    simp only [fischer_zero_left, fischer_add_left, fischer_smul_left] at hf
    have hidx : (m - 2) + 2 = m := Nat.sub_add_cancel hm
    have hadj := fischer_r2 (m - 2) (laplacianPoly (p : Poly)) (p : Poly)
    rw [hidx] at hadj
    rw [hadj] at hf
    have h1 : 0 ≤ fischer m (p : Poly) (p : Poly) := fischer_self_nonneg _ _
    have h2 : 0 ≤ fischer (m - 2) (laplacianPoly (p : Poly)) (laplacianPoly (p : Poly)) :=
      fischer_self_nonneg _ _
    have hc : 0 < 4 * ((m : ℝ) + 2) := scalar_pos m
    have hpair := hf
    have ha : 0 ≤ 4 * ((m : ℝ) + 2) * fischer m (p : Poly) (p : Poly) := mul_nonneg hc.le h1
    have hsplit : 4 * ((m : ℝ) + 2) * fischer m (p : Poly) (p : Poly) = 0 ∧
        fischer (m - 2) (laplacianPoly (p : Poly)) (laplacianPoly (p : Poly)) = 0 := by
      constructor <;> linarith
    have hself : fischer m (p : Poly) (p : Poly) = 0 := by
      have := hsplit.1
      exact (mul_eq_zero.mp this).resolve_left hc.ne'
    have hp0 : (p : Poly) = 0 := (fischer_self_eq_zero p.2).1 hself
    exact Subtype.ext hp0
  · simp only [hm, if_false, add_zero] at hpoly
    have hc : 4 * ((m : ℝ) + 2) ≠ 0 := (scalar_pos m).ne'
    have hp0 : (p : Poly) = 0 := (smul_eq_zero.mp hpoly).resolve_left hc
    exact Subtype.ext hp0

lemma T_injective (m : ℕ) : Function.Injective (T m) := by
  intro p q hpq
  rw [← sub_eq_zero]
  exact T_eq_zero (by rw [map_sub, hpq, sub_self])

/-! ### Harmonic projection -/

/-- Homogeneous harmonics of degree `k`: the kernel of `Δ` on `R k`. -/
def H (k : ℕ) : Submodule ℝ (R k) :=
  (laplacianPoly.comp (R k).subtype).ker

lemma mem_H (k : ℕ) (p : R k) : p ∈ H k ↔ laplacianPoly (p : Poly) = 0 := by
  simp [H, LinearMap.mem_ker]

lemma H_top_of_low {k : ℕ} (hk : k < 2) : H k = ⊤ := by
  ext p
  simp [mem_H, laplacian_low hk, Submodule.mem_top]

def quotientPart (m : ℕ) : R (m + 2) →ₗ[ℝ] R m :=
  (LinearEquiv.ofInjectiveEndo (T m) (T_injective m)).symm.toLinearMap.comp (laplacianDown m)

lemma T_quotientPart (m : ℕ) (p : R (m + 2)) :
    T m (quotientPart m p) = laplacianDown m p := by
  have h := (LinearEquiv.ofInjectiveEndo (T m) (T_injective m)).apply_symm_apply
    (laplacianDown m p)
  rw [LinearEquiv.coe_ofInjectiveEndo] at h
  simpa [quotientPart, LinearMap.comp_apply] using h

def remainder (m : ℕ) : R (m + 2) →ₗ[ℝ] R (m + 2) :=
  (LinearMap.id : R (m + 2) →ₗ[ℝ] R (m + 2)) - (mulByR2 m).comp (quotientPart m)

lemma remainder_coe (m : ℕ) (p : R (m + 2)) :
    ((remainder m p : R (m + 2)) : Poly) =
      (p : Poly) - r2 * ((quotientPart m p : R m) : Poly) := by
  simp [remainder, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, mulByR2_coe]

lemma remainder_harmonic (m : ℕ) (p : R (m + 2)) :
    laplacianPoly ((remainder m p : R (m + 2)) : Poly) = 0 := by
  rw [remainder_coe, map_sub, ← T_coe_lap, T_quotientPart, laplacianDown_coe, sub_self]

def harmonicPart (m : ℕ) : R (m + 2) →ₗ[ℝ] H (m + 2) :=
  LinearMap.codRestrict (H (m + 2)) (remainder m) fun p => by
    rw [mem_H]
    exact remainder_harmonic m p

def sectionMap (m : ℕ) : R (m + 2) →ₗ[ℝ] H (m + 2) × R m :=
  LinearMap.prod (harmonicPart m) (quotientPart m)

def decompMap (m : ℕ) : (H (m + 2) × R m) →ₗ[ℝ] R (m + 2) :=
  (H (m + 2)).subtype.comp (LinearMap.fst ℝ (H (m + 2)) (R m)) +
    (mulByR2 m).comp (LinearMap.snd ℝ (H (m + 2)) (R m))

lemma decomp_section (m : ℕ) : (decompMap m).comp (sectionMap m) = LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [LinearMap.comp_apply, LinearMap.id_apply, decompMap, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    sectionMap, LinearMap.prod_apply, Submodule.coe_add, Submodule.subtype_apply, mulByR2_coe]
  simp only [Function.prod, LinearMap.codRestrict_apply, remainder_coe]
  rw [harmonicPart, LinearMap.codRestrict_apply, remainder_coe]
  ring

lemma section_decomp (m : ℕ) : (sectionMap m).comp (decompMap m) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rcases x with ⟨h, q⟩
  have hlap : laplacianPoly ((h : R (m + 2)) : Poly) = 0 := (mem_H _ _).1 h.2
  have hdown : laplacianDown m (decompMap m (h, q)) = T m q := by
    apply Subtype.ext
    rw [laplacianDown_coe, decompMap, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, Submodule.coe_add,
      Submodule.subtype_apply, mulByR2_coe, map_add, hlap, zero_add]
    exact (T_coe_lap m q).symm
  have hq : quotientPart m (decompMap m (h, q)) = q := by
    have hT := T_quotientPart m (decompMap m (h, q))
    rw [hdown] at hT
    exact T_injective m hT
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.id_apply, sectionMap, LinearMap.prod_apply, Function.prod]
    change (harmonicPart m (decompMap m (h, q)) : Poly) = (h : Poly)
    rw [harmonicPart, LinearMap.codRestrict_apply, remainder_coe, hq, decompMap,
      LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Submodule.coe_add, Submodule.subtype_apply, mulByR2_coe]
    ring
  · rw [LinearMap.comp_apply, LinearMap.id_apply, sectionMap, LinearMap.prod_apply,
      Function.prod, hq]

def decompLinearEquiv (m : ℕ) : (H (m + 2) × R m) ≃ₗ[ℝ] R (m + 2) :=
  LinearEquiv.ofLinearMap (decompMap m) (sectionMap m) (decomp_section m) (section_decomp m)

lemma finrank_H_succ (m : ℕ) :
    finrank ℝ (H (m + 2)) + finrank ℝ (R m) = finrank ℝ (R (m + 2)) := by
  haveI : Module.Free ℝ (H (m + 2)) := Module.Free.of_divisionRing ℝ (H (m + 2))
  haveI : Module.Free ℝ (R m) := Module.Free.of_divisionRing ℝ (R m)
  rw [← (decompLinearEquiv m).finrank_eq, Module.finrank_prod]

lemma choose_three_mul (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  have h2 := Nat.choose_succ_right_eq n 1
  have h3 := Nat.choose_succ_right_eq n 2
  simp only [Nat.choose_one_right] at h2
  calc
    n.choose 3 * 6 = n.choose 3 * 3 * 2 := by
      rw [Nat.mul_assoc, show (3 * 2 : ℕ) = 6 by rfl]
    _ = n.choose 2 * (n - 2) * 2 := by rw [h3]
    _ = n.choose 2 * 2 * (n - 2) := by
      rw [Nat.mul_assoc, Nat.mul_comm (n - 2) 2, ← Nat.mul_assoc]
    _ = n * (n - 1) * (n - 2) := by rw [h2]

lemma choose_two_mul (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  simpa [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1

lemma choose_sub_sq (k : ℕ) :
    (k + 3).choose 3 = (k + 1).choose 3 + (k + 1) ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hkey : (k + 3).choose 2 + (k + 1) ^ 2 = (k + 1).choose 2 + (k + 2) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      have hpoly : (k + 3) * (k + 2) + 2 * (k + 1) ^ 2 =
          (k + 1) * k + 2 * (k + 2) ^ 2 := by
        zify
        ring
      have hA : (k + 3).choose 2 * 2 = (k + 3) * (k + 2) := by
        simpa [show k + 3 - 1 = k + 2 by omega] using choose_two_mul (k + 3)
      have hB : (k + 1).choose 2 * 2 = (k + 1) * k := by
        simpa [show k + 1 - 1 = k by omega] using choose_two_mul (k + 1)
      calc
        2 * ((k + 3).choose 2 + (k + 1) ^ 2) =
            (k + 3).choose 2 * 2 + 2 * (k + 1) ^ 2 := by rw [Nat.mul_add, Nat.mul_comm]
        _ = (k + 3) * (k + 2) + 2 * (k + 1) ^ 2 := by rw [hA]
        _ = (k + 1) * k + 2 * (k + 2) ^ 2 := hpoly
        _ = (k + 1).choose 2 * 2 + 2 * (k + 2) ^ 2 := by rw [← hB]
        _ = 2 * ((k + 1).choose 2 + (k + 2) ^ 2) := by
          rw [Nat.mul_comm 2 ((k + 2) ^ 2), ← Nat.add_mul, Nat.mul_comm]
    rw [Nat.choose_succ_succ' (k + 3) 2, ih, Nat.choose_succ_succ' (k + 1) 2,
      add_left_comm ((k + 3).choose 2) ((k + 1).choose 3) ((k + 1) ^ 2), hkey]
    ac_rfl

theorem finrank_harmonic (k : ℕ) : finrank ℝ (H k) = (k + 1) ^ 2 := by
  by_cases hk : 2 ≤ k
  · have hdim := finrank_H_succ (k - 2)
    have hm : (k - 2) + 2 = k := Nat.sub_add_cancel hk
    rw [hm] at hdim
    rw [finrank_R, finrank_R] at hdim
    have hshift : (k - 2) + 3 = k + 1 := by omega
    rw [hshift] at hdim
    have hbin := choose_sub_sq k
    omega
  · rw [H_top_of_low (by omega), finrank_top, finrank_R]
    have hk' : k < 2 := by omega
    interval_cases k <;> norm_num

lemma split_unique {k : ℕ} {h₁ q₁ h₂ q₂ : Poly}
    (hh₁ : h₁.IsHomogeneous k) (hh₂ : h₂.IsHomogeneous k)
    (hq₁ : q₁.IsHomogeneous (k - 2)) (hq₂ : q₂.IsHomogeneous (k - 2))
    (hΔ₁ : laplacianPoly h₁ = 0) (hΔ₂ : laplacianPoly h₂ = 0)
    (hk : 2 ≤ k) (heq : h₁ + r2 * q₁ = h₂ + r2 * q₂) :
    h₁ = h₂ ∧ q₁ = q₂ := by
  have hdiff : h₁ - h₂ = r2 * (q₂ - q₁) := by
    calc
      h₁ - h₂ = (h₁ + r2 * q₁) - r2 * q₁ - h₂ := by ring
      _ = (h₂ + r2 * q₂) - r2 * q₁ - h₂ := by rw [heq]
      _ = r2 * (q₂ - q₁) := by ring
  let qE : R (k - 2) := ⟨q₂ - q₁, Submodule.sub_mem _ hq₂ hq₁⟩
  have hT : T (k - 2) qE = 0 := by
    apply Subtype.ext
    rw [T_coe_lap]
    change laplacianPoly (r2 * (q₂ - q₁)) = (0 : Poly)
    rw [← hdiff, map_sub, hΔ₁, hΔ₂, sub_self]
  have hq0 : q₂ - q₁ = 0 := by
    have h0 := T_eq_zero hT
    have : (qE : Poly) = 0 := by rw [h0]; rfl
    simpa [qE] using this
  have hsub : h₁ - h₂ = 0 := by rw [hdiff, hq0, mul_zero]
  exact ⟨sub_eq_zero.mp hsub, (sub_eq_zero.mp hq0).symm⟩

theorem harmonicDecomp (k : ℕ) (p : Poly) (hp : p.IsHomogeneous k) :
    ∃ h q : Poly,
      p = h + r2 * q ∧ h.IsHomogeneous k ∧ laplacianPoly h = 0 ∧
        q.IsHomogeneous (k - 2) ∧ (k < 2 → q = 0) ∧
        ∀ h' q' : Poly, h'.IsHomogeneous k → laplacianPoly h' = 0 →
          q'.IsHomogeneous (k - 2) → (k < 2 → q' = 0) →
          p = h' + r2 * q' → h' = h ∧ q' = q := by
  by_cases hk : 2 ≤ k
  · let m := k - 2
    have hm : m + 2 = k := Nat.sub_add_cancel hk
    let pR : R (m + 2) := ⟨p, by rwa [hm]⟩
    let hH : H (m + 2) := harmonicPart m pR
    let qR : R m := quotientPart m pR
    let hP : Poly := (hH : R (m + 2)).1
    let qP : Poly := (qR : Poly)
    have hsplit : p = hP + r2 * qP := by
      have hid : decompMap m (sectionMap m pR) = pR := by
        rw [← LinearMap.comp_apply, decomp_section, LinearMap.id_apply]
      have hsec : sectionMap m pR = (hH, qR) := rfl
      rw [hsec] at hid
      have hcoe := congrArg (fun r : R (m + 2) => (r : Poly)) hid
      simp only [decompMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, mulByR2_coe, hP, qP] at hcoe
      exact hcoe.symm
    have hh : hP.IsHomogeneous k := by
      have : hP.IsHomogeneous (m + 2) := (hH : R (m + 2)).2
      rwa [hm] at this
    have hΔ : laplacianPoly hP = 0 := (mem_H _ _).1 hH.2
    have hq : qP.IsHomogeneous (k - 2) := qR.2
    refine ⟨hP, qP, hsplit, hh, hΔ, hq, fun hlt => absurd hlt (not_lt.mpr hk), ?_⟩
    intro h' q' hh' hΔ' hq' _ heq
    exact split_unique hh' hh hq' hq hΔ' hΔ hk (by rw [← hsplit, heq.symm])
  · have hk' : k < 2 := by omega
    refine ⟨p, 0, by simp, hp, laplacian_low hk' ⟨p, hp⟩,
      isHomogeneous_zero (σ := Fin 4) ℝ _, fun _ => rfl, ?_⟩
    intro h' q' _ _ _ hlow heq
    have hq0 : q' = 0 := hlow hk'
    subst hq0
    simp only [mul_zero, add_zero] at heq
    exact ⟨heq.symm, rfl⟩

/-! ### Vanishing on the sphere -/

lemma eval_smul_homogeneous {n : ℕ} {p : Poly} (hp : p.IsHomogeneous n) (c : ℝ)
    (x : Fin 4 → ℝ) :
    eval (fun i => c * x i) p = c ^ n * eval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp_rw [eval_sum, Finset.mul_sum, eval_monomial]
  refine sum_congr rfl fun m hm => ?_
  have hdeg := hp.degree_eq_sum_deg_support hm
  rw [Finsupp.prod, Finsupp.prod]
  simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [← hdeg]
  ring

lemma homogeneous_vanish_sphere {n : ℕ} {p : Poly} (hp : p.IsHomogeneous n)
    (h : ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → eval x p = 0) : p = 0 := by
  apply MvPolynomial.funext
  intro x
  by_cases hx : x = 0
  · subst hx
    cases n with
    | zero =>
      let north : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0
      have hnorth : ∑ i, north i ^ 2 = 1 := by
        rw [Fin.sum_univ_four]
        simp [north]
      have heval : eval (0 : Fin 4 → ℝ) p = eval north p := by
        calc
          eval (0 : Fin 4 → ℝ) p = eval (fun i => (0 : ℝ) * north i) p := by
            have hfun : (fun i => (0 : ℝ) * north i) = (0 : Fin 4 → ℝ) := by
              ext i
              simp
            rw [hfun]
          _ = (0 : ℝ) ^ 0 * eval north p := eval_smul_homogeneous hp 0 north
          _ = eval north p := by rw [pow_zero, one_mul]
      rw [heval, h north hnorth, map_zero]
    | succ n =>
      rw [eval_zero, constantCoeff_eq]
      apply hp.coeff_eq_zero
      rw [map_zero]
      omega
  · have hex : ∃ i, x i ≠ 0 := by
      contrapose! hx
      ext i
      exact hx i
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 0 < ∑ i, x i ^ 2 := by
      have hle : x i₀ ^ 2 ≤ ∑ i, x i ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i₀)
      have hsq : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      linarith
    let r : ℝ := Real.sqrt (∑ i, x i ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 hpos
    let y : Fin 4 → ℝ := fun i => x i / r
    have hy : ∑ i, y i ^ 2 = 1 := by
      simp only [y]
      simp_rw [div_pow, div_eq_mul_inv]
      rw [← Finset.sum_mul, Real.sq_sqrt (le_of_lt hpos), mul_inv_cancel₀ (ne_of_gt hpos)]
    have hxy : x = fun i => r * y i := by
      ext i
      simp [y, mul_div_cancel₀ _ hr.ne']
    rw [hxy, eval_smul_homogeneous hp r y, h y hy, mul_zero, map_zero]

lemma isHomogeneous_r2_pow (e : ℕ) : (r2 ^ e).IsHomogeneous (2 * e) := by
  simpa [nsmul_eq_mul] using isHomogeneous_r2.pow e

lemma tower_sum_homogeneous {d m : ℕ} (c : ℕ → Poly)
    (hc : ∀ t, t ≤ m → (c t).IsHomogeneous (d + 2 * t)) :
    (∑ t ∈ range (m + 1), c t * r2 ^ (m - t)).IsHomogeneous (d + 2 * m) := by
  refine IsHomogeneous.sum (range (m + 1)) _ _ fun t ht => ?_
  have ht' : t ≤ m := by rw [mem_range] at ht; omega
  have hmul := (hc t ht').mul (isHomogeneous_r2_pow (m - t))
  rwa [show (d + 2 * t) + 2 * (m - t) = d + 2 * m by omega] at hmul

lemma tower_sum_succ (m : ℕ) (c : ℕ → Poly) :
    ∑ t ∈ range (m + 2), c t * r2 ^ ((m + 1) - t) =
      c (m + 1) + r2 * ∑ t ∈ range (m + 1), c t * r2 ^ (m - t) := by
  rw [sum_range_succ]
  have htop : c (m + 1) * r2 ^ ((m + 1) - (m + 1)) = c (m + 1) := by simp
  have hrest : ∑ t ∈ range (m + 1), c t * r2 ^ ((m + 1) - t) =
      r2 * ∑ t ∈ range (m + 1), c t * r2 ^ (m - t) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t ≤ m := by rw [mem_range] at ht; omega
    have hpow : (m + 1) - t = (m - t) + 1 := by omega
    rw [hpow, pow_succ, ← mul_assoc, mul_comm (c t * r2 ^ (m - t)) r2]
  rw [htop, hrest, add_comm]

lemma harmonic_tower_zero {d m : ℕ} (c : ℕ → Poly)
    (hc : ∀ t, t ≤ m → (c t).IsHomogeneous (d + 2 * t) ∧ laplacianPoly (c t) = 0)
    (hsum : ∑ t ∈ range (m + 1), c t * r2 ^ (m - t) = 0) :
    ∀ t, t ≤ m → c t = 0 := by
  induction m with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using hsum
  | succ m ih =>
    rw [tower_sum_succ] at hsum
    let Q : Poly := ∑ t ∈ range (m + 1), c t * r2 ^ (m - t)
    have hQ : Q.IsHomogeneous (d + 2 * m) :=
      tower_sum_homogeneous c fun t ht => (hc t (by omega)).1
    have hcTop := hc (m + 1) (le_rfl : m + 1 ≤ m + 1)
    have hk : 2 ≤ d + 2 * (m + 1) := by omega
    have hdegQ : (d + 2 * (m + 1)) - 2 = d + 2 * m := by omega
    have hun := split_unique (k := d + 2 * (m + 1)) hcTop.1
      (isHomogeneous_zero (σ := Fin 4) ℝ (d + 2 * (m + 1)))
      (by rwa [hdegQ])
      (by simpa [hdegQ] using isHomogeneous_zero (σ := Fin 4) ℝ (d + 2 * m))
      hcTop.2 (map_zero _) hk (by
        have hzero : (0 : Poly) + r2 * 0 = 0 := by simp
        rw [← hzero]
        simpa [Q] using hsum)
    have hQ0 : Q = 0 := hun.2
    intro t ht
    by_cases ht' : t = m + 1
    · exact ht' ▸ hun.1
    · exact ih (fun t htle => hc t (by omega)) hQ0 t (by omega)

lemma sum_even (n : ℕ) (c : ℕ → Poly) :
    ∑ j ∈ range (n + 1), (if Even j then c j else 0) =
      ∑ t ∈ range (n / 2 + 1), c (2 * t) := by
  classical
  rw [← sum_filter]
  refine sum_nbij' (fun j => j / 2) (fun t => 2 * t) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_filter, mem_range] at hj
    rw [mem_range]
    have hdiv : j / 2 ≤ n / 2 := Nat.div_le_div_right (by omega)
    omega
  · intro t ht
    rw [mem_range] at ht
    rw [mem_filter, mem_range]
    exact ⟨by omega, ⟨t, two_mul t⟩⟩
  · intro j hj
    rw [mem_filter] at hj
    exact Nat.mul_div_cancel' hj.2.two_dvd
  · intro t _
    exact Nat.mul_div_cancel_left t (by decide : 0 < 2)
  · intro j hj
    rw [mem_filter] at hj
    rw [Nat.mul_div_cancel' hj.2.two_dvd]

lemma two_mul_succ_div_two (t : ℕ) : (2 * t + 1) / 2 = t := by
  have hdiv := Nat.div_add_mod (2 * t + 1) 2
  have hmod : (2 * t + 1) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_eq_of_lt (by decide : 1 < 2)]
  have hmul : 2 * t = 2 * ((2 * t + 1) / 2) := by omega
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul.symm

lemma sum_odd (n : ℕ) (c : ℕ → Poly) :
    ∑ j ∈ range (n + 1), (if Odd j then c j else 0) =
      ∑ t ∈ range ((n + 1) / 2), c (2 * t + 1) := by
  classical
  rw [← sum_filter]
  refine sum_nbij' (fun j => j / 2) (fun t => 2 * t + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_filter, mem_range] at hj
    rw [mem_range]
    obtain ⟨t, rfl⟩ := hj.2
    rw [two_mul_succ_div_two]
    omega
  · intro t ht
    rw [mem_range] at ht
    rw [mem_filter, mem_range]
    refine ⟨?_, ⟨t, rfl⟩⟩
    have ht' : t + 1 ≤ (n + 1) / 2 := by omega
    have hmul := Nat.mul_le_mul_left 2 ht'
    have hdiv : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
    omega
  · intro j hj
    rw [mem_filter] at hj
    obtain ⟨t, rfl⟩ := hj.2
    rw [two_mul_succ_div_two]
  · intro t _
    exact two_mul_succ_div_two t
  · intro j hj
    rw [mem_filter] at hj
    obtain ⟨t, rfl⟩ := hj.2
    rw [two_mul_succ_div_two]

lemma eval_r2_apply (x : Fin 4 → ℝ) : eval x r2 = ∑ i, x i ^ 2 := by
  simp [r2, eval_sum, eval_pow, eval_X]

/-- A finite sum of harmonic homogeneous polynomials that vanishes on `S³` is zero.
Multiplying each term of a parity sum by a suitable power of `r2` makes the whole sum
homogeneous while preserving its sphere values. Each resulting polynomial is zero.
Repeated use of `split_unique` separates the leading harmonic from the lower-degree quotient. -/
theorem harmonic_vanish_sphere {n : ℕ} (c : ℕ → Poly)
    (hc : ∀ j, j ≤ n → (c j).IsHomogeneous j ∧ laplacianPoly (c j) = 0)
    (hvan : ∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 →
      eval x (∑ j ∈ range (n + 1), c j) = 0) :
    ∀ j, j ≤ n → c j = 0 := by
  have hneg (x : Fin 4 → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
      eval (fun i => -x i) (∑ j ∈ range (n + 1), c j) = 0 := by
    apply hvan
    simpa [neg_sq] using hx
  have heven (x : Fin 4 → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
      eval x (∑ j ∈ range (n + 1), if Even j then c j else 0) = 0 := by
    have hS := hvan x hx
    have hN := hneg x hx
    have hsum : eval x (∑ j ∈ range (n + 1), c j) +
        eval (fun i => -x i) (∑ j ∈ range (n + 1), c j) =
        2 * eval x (∑ j ∈ range (n + 1), if Even j then c j else 0) := by
      simp_rw [eval_sum]
      rw [← sum_add_distrib, Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := by rw [mem_range] at hj; omega
      have hfun : (fun i => -x i) = fun i => (-1 : ℝ) * x i := by
        ext i; ring
      rw [hfun, eval_smul_homogeneous (hc j hj').1 (-1) x]
      by_cases he : Even j
      · rw [he.neg_one_pow, if_pos he, two_mul]
        ring
      · have ho : Odd j := Nat.not_even_iff_odd.mp he
        rw [ho.neg_one_pow, if_neg he, map_zero, mul_zero]
        ring
    have : (2 : ℝ) * eval x (∑ j ∈ range (n + 1), if Even j then c j else 0) = 0 := by
      rw [← hsum, hS, hN, add_zero]
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hodd (x : Fin 4 → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
      eval x (∑ j ∈ range (n + 1), if Odd j then c j else 0) = 0 := by
    have hS := hvan x hx
    have hN := hneg x hx
    have hdiff : eval x (∑ j ∈ range (n + 1), c j) -
        eval (fun i => -x i) (∑ j ∈ range (n + 1), c j) =
        2 * eval x (∑ j ∈ range (n + 1), if Odd j then c j else 0) := by
      simp_rw [eval_sum]
      rw [← sum_sub_distrib, Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := by rw [mem_range] at hj; omega
      have hfun : (fun i => -x i) = fun i => (-1 : ℝ) * x i := by
        ext i; ring
      rw [hfun, eval_smul_homogeneous (hc j hj').1 (-1) x]
      by_cases he : Even j
      · rw [he.neg_one_pow, if_neg (Nat.not_odd_iff_even.mpr he), map_zero, mul_zero, one_mul,
          sub_self]
      · have ho : Odd j := Nat.not_even_iff_odd.mp he
        rw [ho.neg_one_pow, if_pos ho, two_mul]
        ring
    have : (2 : ℝ) * eval x (∑ j ∈ range (n + 1), if Odd j then c j else 0) = 0 := by
      rw [← hdiff, hS, hN, sub_zero]
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hevenPoly : ∑ t ∈ range (n / 2 + 1), c (2 * t) * r2 ^ (n / 2 - t) = 0 := by
    apply homogeneous_vanish_sphere
    · exact tower_sum_homogeneous (d := 0) (m := n / 2) (fun t => c (2 * t)) fun t ht => by
        rw [zero_add]
        exact (hc (2 * t) (by omega)).1
    · intro x hx
      rw [eval_sum]
      simp_rw [eval_mul, eval_pow, eval_r2_apply, hx, one_pow, mul_one]
      have he := heven x hx
      rw [sum_even, eval_sum] at he
      exact he
  have hevenZero : ∀ t, t ≤ n / 2 → c (2 * t) = 0 :=
    harmonic_tower_zero (d := 0) (m := n / 2) (fun t => c (2 * t))
      (fun t ht => by
        have h := hc (2 * t) (by omega)
        refine ⟨?_, h.2⟩
        rw [zero_add]
        exact h.1)
      hevenPoly
  have hoddZero : ∀ t, t < (n + 1) / 2 → c (2 * t + 1) = 0 := by
    by_cases hn : n = 0
    · intro t ht
      omega
    · have hm : (n + 1) / 2 = ((n + 1) / 2 - 1) + 1 := by omega
      have hpoly : ∑ t ∈ range ((n + 1) / 2),
          c (2 * t + 1) * r2 ^ (((n + 1) / 2 - 1) - t) = 0 := by
        apply homogeneous_vanish_sphere
        · rw [hm]
          exact tower_sum_homogeneous (d := 1) (m := (n + 1) / 2 - 1)
            (fun t => c (2 * t + 1)) fun t ht => by
              have h := (hc (2 * t + 1) (by omega)).1
              rw [← Nat.add_comm (2 * t) 1]
              exact h
        · intro x hx
          rw [eval_sum]
          simp_rw [eval_mul, eval_pow, eval_r2_apply, hx, one_pow, mul_one]
          have ho := hodd x hx
          rw [sum_odd, eval_sum] at ho
          exact ho
      have htower := harmonic_tower_zero (d := 1) (m := (n + 1) / 2 - 1)
        (fun t => c (2 * t + 1)) (fun t ht => by
          have h := hc (2 * t + 1) (by omega)
          refine ⟨?_, h.2⟩
          rw [← Nat.add_comm (2 * t) 1]
          exact h.1)
        (by rw [← hm]; exact hpoly)
      intro t ht
      exact htower t (by omega)
  intro j hj
  by_cases he : Even j
  · have hdiv : j / 2 ≤ n / 2 := Nat.div_le_div_right hj
    rw [← Nat.mul_div_cancel' he.two_dvd]
    exact hevenZero (j / 2) hdiv
  · have ho : Odd j := Nat.not_even_iff_odd.mp he
    obtain ⟨t, rfl⟩ := ho
    exact hoddZero t (by omega)

#print axioms finrank_R
#print axioms laplacian_mul_r2
#print axioms laplacian_r2
#print axioms finrank_harmonic
#print axioms harmonicDecomp
#print axioms harmonic_vanish_sphere
