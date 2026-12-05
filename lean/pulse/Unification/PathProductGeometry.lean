import Unification.PulseCycle
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Geometry of realizable path products

The ambient `PathTensor K m n p` has independently variable entries. The tensors
produced by `pathProducts A B` form a smaller, generally nonlinear set: every
fixed-shared-index slice is an outer product, possibly zero. This file identifies
that set by its two-by-two minors, restricts contraction to it, and distinguishes
factorization gauge from collisions between distinct path tensors.

The ambient rank-nullity theorem remains valid. It does not give a dimension of
the nonlinear fibres below. No physical or computational exponent hypothesis is
used by the declarations in this file.
-/

namespace Unification.PathProductGeometry

open PulseCycle DimensionalPulse
open scoped BigOperators

variable {K : Type*} [Field K] {m n p : ℕ}

/-- A matrix is an outer product; zero matrices are included. -/
def IsOuterProduct {I J : Type*} (M : Matrix I J K) : Prop :=
  ∃ (a : I → K) (b : J → K), ∀ i k, M i k = a i * b k

/-- The two-by-two minor equations, written without choosing orders on the indices. -/
def MinorsVanish {I J : Type*} (M : Matrix I J K) : Prop :=
  ∀ i i' k k', M i k * M i' k' = M i k' * M i' k

theorem IsOuterProduct.minorsVanish {I J : Type*} {M : Matrix I J K}
    (h : IsOuterProduct M) : MinorsVanish M := by
  obtain ⟨a, b, h⟩ := h
  intro i i' k k'
  simp only [h]
  ring

/-- Over a field the minor equations characterize outer products, including the
zero matrix and empty row or column types. A nonzero entry supplies a pivot. -/
theorem isOuterProduct_iff_minorsVanish {I J : Type*} (M : Matrix I J K) :
    IsOuterProduct M ↔ MinorsVanish M := by
  constructor
  · exact IsOuterProduct.minorsVanish
  · intro h
    classical
    by_cases hzero : ∀ i k, M i k = 0
    · exact ⟨fun _ => 0, fun _ => 0, by simpa using hzero⟩
    · push Not at hzero
      obtain ⟨i₀, k₀, hpivot⟩ := hzero
      refine ⟨fun i => M i k₀, fun k => M i₀ k / M i₀ k₀, ?_⟩
      intro i k
      rw [← mul_div_assoc]
      exact (eq_div_iff hpivot).mpr (h i i₀ k k₀)

theorem IsOuterProduct.rank_le_one {I J : Type*} [Fintype J]
    {M : Matrix I J K} (h : IsOuterProduct M) : M.rank ≤ 1 := by
  obtain ⟨a, b, h⟩ := h
  have hM : M = Matrix.vecMulVec a b := by
    ext i k
    exact h i k
  rw [hM]
  exact Matrix.rank_vecMulVec_le a b

/-- A realizable tensor is an actual output of path multiplication. -/
def IsRealizable (T : PathTensor K m n p) : Prop :=
  ∃ (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K),
    pathProducts A B = T

/-- All fixed-shared-index slices have rank at most one, in factorized form. -/
def RankOneSlices (T : PathTensor K m n p) : Prop :=
  ∀ j, IsOuterProduct (fun i k => T i j k)

/-- Realizability is exactly the independent outer-product condition on each slice. -/
theorem isRealizable_iff_rankOneSlices (T : PathTensor K m n p) :
    IsRealizable T ↔ RankOneSlices T := by
  constructor
  · rintro ⟨A, B, rfl⟩ j
    exact ⟨fun i => A i j, B j, fun _ _ => rfl⟩
  · intro h
    classical
    choose a b hab using h
    refine ⟨fun i j => a j i, fun j k => b j k, ?_⟩
    funext i j k
    exact (hab j i k).symm

/-- A polynomial-equation presentation of the actual image of `pathProducts`. -/
theorem isRealizable_iff_slice_minors (T : PathTensor K m n p) :
    IsRealizable T ↔ ∀ j i i' k k',
      T i j k * T i' j k' = T i j k' * T i' j k := by
  rw [isRealizable_iff_rankOneSlices]
  exact forall_congr' fun j => isOuterProduct_iff_minorsVanish (fun i k => T i j k)

theorem realizable_slice_rank_le_one {T : PathTensor K m n p}
    (h : IsRealizable T) (j : Fin n) : Matrix.rank (fun i k => T i j k) ≤ 1 :=
  (isRealizable_iff_rankOneSlices T |>.mp h j).rank_le_one

theorem pathProducts_isRealizable (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) : IsRealizable (pathProducts A B) :=
  ⟨A, B, rfl⟩

theorem zero_isRealizable : IsRealizable (0 : PathTensor K m n p) := by
  refine ⟨0, 0, ?_⟩
  funext i j k
  simp [pathProducts]

/-- The constrained carrier. It is a subtype, not a vector subspace. -/
abbrev RealizableTensor (K : Type*) [Field K] (m n p : ℕ) :=
  {T : PathTensor K m n p // IsRealizable T}

/-- Readout on actual path products. -/
def realizedContract (T : RealizableTensor K m n p) : Matrix (Fin m) (Fin p) K :=
  contract T.val

/-- This pulse uses the actual nonlinear carrier. -/
def realizedPulse : Pulse (RealizableTensor K m n p) (RealizableTensor K m n p)
    (Matrix (Fin m) (Fin p) K) :=
  Pulse.ofCollapse realizedContract

/-- The attainable records are precisely the matrices that factor through the shared index. -/
theorem mem_range_realizedContract_iff (M : Matrix (Fin m) (Fin p) K) :
    M ∈ Set.range (realizedContract (K := K) (m := m) (n := n) (p := p)) ↔
      ∃ (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K), A * B = M := by
  constructor
  · rintro ⟨⟨T, A, B, hT⟩, hM⟩
    refine ⟨A, B, ?_⟩
    rw [← contract_pathProducts, hT]
    exact hM
  · rintro ⟨A, B, hM⟩
    exact ⟨⟨pathProducts A B, pathProducts_isRealizable A B⟩,
      (contract_pathProducts A B).trans hM⟩

/-- Every attainable matrix record has rank bounded by the inner width. -/
theorem rank_realizedContract_le (T : RealizableTensor K m n p) :
    (realizedContract T).rank ≤ n := by
  obtain ⟨A, B, hT⟩ := T.property
  change (contract T.val).rank ≤ n
  rw [← hT, contract_pathProducts]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

/-- A matrix factors through `Kⁿ` exactly when its rank is at most `n`.
The construction embeds its column space in `Kⁿ` and chooses a linear retraction. -/
theorem matrix_factorization_iff_rank_le (M : Matrix (Fin m) (Fin p) K) :
    (∃ (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K), A * B = M) ↔
      M.rank ≤ n := by
  constructor
  · rintro ⟨A, B, rfl⟩
    exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  · intro h
    let L := M.mulVecLin
    let W := LinearMap.range L
    have hd : Module.finrank K W ≤ Module.finrank K (Fin n → K) := by
      simpa [W, L, Matrix.rank] using h
    obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hd
    obtain ⟨g, hgf⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    let a : (Fin n → K) →ₗ[K] (Fin m → K) := W.subtype.comp g
    let b : (Fin p → K) →ₗ[K] (Fin n → K) := f.comp L.rangeRestrict
    have hab : a.comp b = L := by
      apply LinearMap.ext
      intro x
      funext i
      have hx := LinearMap.congr_fun hgf (L.rangeRestrict x)
      exact congrArg (fun w : W => w.val i) hx
    refine ⟨LinearMap.toMatrix' a, LinearMap.toMatrix' b, ?_⟩
    rw [← LinearMap.toMatrix'_comp, hab]
    exact LinearMap.toMatrix'_toLin' M

/-- The constrained record space is the determinantal set of rank at most `n`.
Unlike the ambient surjectivity result, this statement includes the inner-width obstruction. -/
theorem mem_range_realizedContract_iff_rank (M : Matrix (Fin m) (Fin p) K) :
    M ∈ Set.range (realizedContract (K := K) (m := m) (n := n) (p := p)) ↔
      M.rank ≤ n :=
  (mem_range_realizedContract_iff M).trans (matrix_factorization_iff_rank_le M)

/-- Restricting to actual path tensors restores the correct surjectivity threshold. -/
theorem realizedContract_surjective_iff :
    Function.Surjective (realizedContract (K := K) (m := m) (n := n) (p := p)) ↔
      min m p ≤ n := by
  constructor
  · intro hs
    by_contra hdim
    have hm : n + 1 ≤ m := by omega
    have hp : n + 1 ≤ p := by omega
    let M : Matrix (Fin m) (Fin p) K := fun i k => if i.val = k.val then 1 else 0
    have hsub : M.submatrix (Fin.castLE hm) (Fin.castLE hp) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
      ext i k
      simp [M, Matrix.submatrix, Matrix.one_apply, Fin.ext_iff]
    have hlower : n + 1 ≤ M.rank := by
      have hr := Matrix.rank_submatrix_le M (Fin.castLE hm) (Fin.castLE hp)
      simpa [hsub, Matrix.rank_one] using hr
    obtain ⟨T, hT⟩ := hs M
    have hupper := rank_realizedContract_le T
    rw [hT] at hupper
    omega
  · intro h M
    apply (mem_range_realizedContract_iff_rank M).mpr
    exact (le_min (Matrix.rank_le_height M) (Matrix.rank_le_width M)).trans h

theorem isOuterProduct_iff_rank_le_one (M : Matrix (Fin m) (Fin p) K) :
    IsOuterProduct M ↔ M.rank ≤ 1 := by
  constructor
  · exact IsOuterProduct.rank_le_one
  · intro h
    obtain ⟨A, B, hM⟩ := (matrix_factorization_iff_rank_le (n := 1) M).mpr h
    refine ⟨fun i => A i 0, fun k => B 0 k, ?_⟩
    intro i k
    rw [← hM, Matrix.mul_apply]
    simp

theorem isRealizable_iff_slice_rank (T : PathTensor K m n p) :
    IsRealizable T ↔ ∀ j, Matrix.rank (fun i k => T i j k) ≤ 1 := by
  rw [isRealizable_iff_rankOneSlices]
  exact forall_congr' fun j => isOuterProduct_iff_rank_le_one (fun i k => T i j k)

/-- Collision equivalence still tests an ambient kernel difference. It does not
assert that an arbitrary kernel translate remains realizable. -/
theorem realized_code_iff (T U : RealizableTensor K m n p) :
    realizedPulse.code T U ↔ T.val - U.val ∈ LinearMap.ker contract := by
  change contract T.val = contract U.val ↔ T.val - U.val ∈ LinearMap.ker contract
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- The constrained collision quotient is the set of attained records. -/
noncomputable def realized_code_equiv_range :
    Quotient (realizedPulse (K := K) (m := m) (n := n) (p := p)).code ≃
      Set.range (realizedContract (K := K) (m := m) (n := n) (p := p)) :=
  realizedPulse.code_of_collapse

/-- The actual collision quotient consists of matrices of rank at most `n`. -/
noncomputable def realized_code_equiv_rank :
    Quotient (realizedPulse (K := K) (m := m) (n := n) (p := p)).code ≃
      {M : Matrix (Fin m) (Fin p) K // M.rank ≤ n} :=
  realized_code_equiv_range.trans
    { toFun := fun M => ⟨M.val, (mem_range_realizedContract_iff_rank M.val).mp M.property⟩
      invFun := fun M => ⟨M.val, (mem_range_realizedContract_iff_rank M.val).mpr M.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Rescaling a column and its corresponding row inversely leaves the path tensor
itself unchanged. This is factorization redundancy, not contraction loss. -/
theorem pathProducts_scale_gauge (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) (s : Fin n → K) (hs : ∀ j, s j ≠ 0) :
    pathProducts (fun i j => A i j * s j) (fun j k => (s j)⁻¹ * B j k) =
      pathProducts A B := by
  funext i j k
  change (A i j * s j) * ((s j)⁻¹ * B j k) = A i j * B j k
  rw [mul_assoc, ← mul_assoc (s j), mul_inv_cancel₀ (hs j), one_mul]

/-- A nonzero outer product has unique factors up to one nonzero scalar. Zero
slices are deliberately excluded: their factorization redundancy is larger. -/
theorem outerProduct_factors_unique_scale {I J : Type*}
    (a a' : I → K) (b b' : J → K)
    (h : ∀ i k, a i * b k = a' i * b' k)
    (hne : ∃ i k, a i * b k ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ (∀ i, a' i = a i * s) ∧ (∀ k, b' k = s⁻¹ * b k) := by
  obtain ⟨i₀, k₀, h₀⟩ := hne
  have ha₀ : a i₀ ≠ 0 := left_ne_zero_of_mul h₀
  have hb₀ : b k₀ ≠ 0 := right_ne_zero_of_mul h₀
  have hb'₀ : b' k₀ ≠ 0 := right_ne_zero_of_mul ((h i₀ k₀) ▸ h₀)
  let s := b k₀ / b' k₀
  have hs : s ≠ 0 := div_ne_zero hb₀ hb'₀
  have ha (i : I) : a' i = a i * s := by
    dsimp [s]
    rw [← mul_div_assoc]
    exact (eq_div_iff hb'₀).mpr (h i k₀).symm
  refine ⟨s, hs, ha, ?_⟩
  intro k
  have hb : b k = s * b' k :=
    (mul_left_cancel₀ ha₀) (by simpa [ha i₀, mul_assoc] using h i₀ k)
  rw [hb, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- On the stratum with every slice nonzero, equality of actual path tensors is
exactly the independent nonzero-scalar gauge on the shared index. -/
theorem pathProducts_eq_iff_scale_gauge (A C : Matrix (Fin m) (Fin n) K)
    (B D : Matrix (Fin n) (Fin p) K)
    (hne : ∀ j, ∃ i k, A i j * B j k ≠ 0) :
    pathProducts A B = pathProducts C D ↔
      ∃ s : Fin n → K, (∀ j, s j ≠ 0) ∧
        (∀ i j, C i j = A i j * s j) ∧ (∀ j k, D j k = (s j)⁻¹ * B j k) := by
  constructor
  · intro h
    have hj (j : Fin n) : ∃ s : K, s ≠ 0 ∧
        (∀ i, C i j = A i j * s) ∧ (∀ k, D j k = s⁻¹ * B j k) :=
      outerProduct_factors_unique_scale (fun i => A i j) (fun i => C i j) (B j) (D j)
        (fun i k => congrArg (fun T : PathTensor K m n p => T i j k) h) (hne j)
    choose s hs hC hD using hj
    exact ⟨s, hs, fun i j => hC j i, hD⟩
  · rintro ⟨s, hs, hC, hD⟩
    have hC' : C = fun i j => A i j * s j := by ext i j; exact hC i j
    have hD' : D = fun j k => (s j)⁻¹ * B j k := by ext j k; exact hD j k
    rw [hC', hD', pathProducts_scale_gauge A B s hs]

/-- General changes of the shared basis preserve the matrix record, although they
need not preserve the individual path-product slices. -/
theorem matrix_product_change_basis (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) (G H : Matrix (Fin n) (Fin n) K)
    (hGH : G * H = 1) : (A * G) * (H * B) = A * B := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc G H B, hGH, Matrix.one_mul]

/-- A realizable tensor with two cancelling slices. -/
def cancellationTensor (j₀ j₁ : Fin n) : PathTensor K m n p :=
  pathProducts (fun _ _ => 1)
    (fun j _ => (if j = j₀ then 1 else 0) - (if j = j₁ then 1 else 0))

theorem cancellationTensor_isRealizable (j₀ j₁ : Fin n) :
    IsRealizable (cancellationTensor (K := K) (m := m) (p := p) j₀ j₁) :=
  pathProducts_isRealizable _ _

theorem contract_cancellationTensor (j₀ j₁ : Fin n) :
    contract (cancellationTensor (K := K) (m := m) (p := p) j₀ j₁) = 0 := by
  ext i k
  simp [contract, cancellationTensor, pathProducts, Finset.sum_sub_distrib]

theorem cancellationTensor_ne_zero (hm : 0 < m) (hp : 0 < p)
    (j₀ j₁ : Fin n) (hj : j₀ ≠ j₁) :
    cancellationTensor (K := K) (m := m) (p := p) j₀ j₁ ≠ 0 := by
  intro h
  have he := congrArg (fun T : PathTensor K m n p => T ⟨0, hm⟩ j₀ ⟨0, hp⟩) h
  simp [cancellationTensor, pathProducts, hj] at he

/-- For inner width at least two, contraction loses distinctions even between
different actual path tensors, not just between different factorizations. -/
theorem realizedContract_not_injective (hm : 0 < m) (hn : 2 ≤ n) (hp : 0 < p) :
    ¬ Function.Injective (realizedContract (K := K) (m := m) (n := n) (p := p)) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj : j₀ ≠ j₁ := by
    intro h
    have := congrArg Fin.val h
    simp [j₀, j₁] at this
  let T : RealizableTensor K m n p :=
    ⟨cancellationTensor j₀ j₁, cancellationTensor_isRealizable j₀ j₁⟩
  let U : RealizableTensor K m n p := ⟨0, zero_isRealizable⟩
  intro h
  have heq : realizedContract T = realizedContract U := by
    change contract (cancellationTensor j₀ j₁) = contract 0
    rw [contract_cancellationTensor, map_zero]
  have hval := congrArg Subtype.val (h heq)
  exact cancellationTensor_ne_zero hm hp j₀ j₁ hj hval

/-- For one shared path, contraction is injective even on the full ambient space. -/
theorem contract_inner_one_injective :
    Function.Injective (contract (K := K) (m := m) (n := 1) (p := p)) := by
  intro T U h
  funext i j k
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  have he := congrArg (fun M : Matrix (Fin m) (Fin p) K => M i k) h
  simpa [contract] using he

theorem realizedContract_inner_one_injective :
    Function.Injective (realizedContract (K := K) (m := m) (n := 1) (p := p)) := by
  intro T U h
  exact Subtype.ext (contract_inner_one_injective h)

/-- The ambient contraction with one shared index is onto, but the constrained
contraction cannot even reach the two-by-two identity matrix. -/
theorem identity_two_not_realized_inner_one :
    (1 : Matrix (Fin 2) (Fin 2) K) ∉
      Set.range (realizedContract (K := K) (m := 2) (n := 1) (p := 2)) := by
  rintro ⟨T, hT⟩
  have hr := rank_realizedContract_le T
  rw [hT, Matrix.rank_one, Fintype.card_fin] at hr
  omega

/-- In general the realizable carrier is not closed under addition, so it cannot
inherit the ambient vector-space structure. -/
theorem realizable_not_add_closed :
    ∃ T U : PathTensor K 2 1 2, IsRealizable T ∧ IsRealizable U ∧
      ¬ IsRealizable (T + U) := by
  let T : PathTensor K 2 1 2 := pathProducts
    (fun i _ => if i = 0 then 1 else 0) (fun _ k => if k = 0 then 1 else 0)
  let U : PathTensor K 2 1 2 := pathProducts
    (fun i _ => if i = 1 then 1 else 0) (fun _ k => if k = 1 then 1 else 0)
  refine ⟨T, U, pathProducts_isRealizable _ _, pathProducts_isRealizable _ _, ?_⟩
  intro h
  have hminor := (isRealizable_iff_slice_minors (T + U)).mp h 0 0 1 0 1
  simp [T, U, pathProducts] at hminor

#print axioms isOuterProduct_iff_minorsVanish
#print axioms isRealizable_iff_slice_minors
#print axioms rank_realizedContract_le
#print axioms matrix_factorization_iff_rank_le
#print axioms mem_range_realizedContract_iff_rank
#print axioms realizedContract_surjective_iff
#print axioms isRealizable_iff_slice_rank
#print axioms realized_code_iff
#print axioms realized_code_equiv_rank
#print axioms pathProducts_scale_gauge
#print axioms outerProduct_factors_unique_scale
#print axioms pathProducts_eq_iff_scale_gauge
#print axioms matrix_product_change_basis
#print axioms realizedContract_not_injective
#print axioms realizedContract_inner_one_injective
#print axioms identity_two_not_realized_inner_one
#print axioms realizable_not_add_closed

end Unification.PathProductGeometry
