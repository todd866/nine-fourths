import Unification.PathProductDynamics
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The sharp worst-case observation horizon for actual path tensors

Distinct known slice weights make the first `n` records determine a path tensor.
The rank-one slice constraint does not shorten this horizon on the entire
realizable carrier: for every `k < n`, two actual tensors can agree at all times
before `k` and disagree at time `k`. The examples use only scalar multiples of
one fixed rank-one matrix, so their entries are not independent variables.

The proof solves a scalar Vandermonde system with a prescribed moment vector,
then embeds its coefficients as realizable slices. For positive outer
dimensions, the first `k` records are injective on actual tensors exactly when
`n ≤ k`. This worst-case statement includes rank-deficient initial records;
the two-record recovery theorem on the full-inner-rank locus remains valid.
-/

namespace Unification.PathObservationHorizon

open PulseCycle PathProductGeometry PathProductDynamics
open scoped BigOperators

variable {K : Type*} [Field K] {m n p : ℕ}

/-- The first `n` scalar moments of the slice coefficients. -/
def scalarMomentMap (w : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun c t := ∑ j, w j ^ t.val * c j
  map_add' c d := by
    ext t
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext t
    simp [Finset.mul_sum, mul_left_comm]

/-- Distinct weights make the scalar moment system injective. -/
theorem scalarMomentMap_injective (w : Fin n → K) (hw : Function.Injective w) :
    Function.Injective (scalarMomentMap w) := by
  intro c d h
  have hz : (fun j => c j - d j) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hw
    intro t
    have he := congrFun h t
    change (∑ j, w j ^ t.val * c j) = ∑ j, w j ^ t.val * d j at he
    simp only [sub_mul, Finset.sum_sub_distrib]
    simpa only [mul_comm] using sub_eq_zero.mpr he
  funext j
  exact sub_eq_zero.mp (congrFun hz j)

/-- Every prescribed vector of `n` moments has scalar slice coefficients. -/
theorem scalarMomentMap_surjective (w : Fin n → K) (hw : Function.Injective w) :
    Function.Surjective (scalarMomentMap w) :=
  LinearMap.surjective_of_injective (scalarMomentMap_injective w hw)

/-- Embed a scalar coefficient vector as multiples of the all-one outer product.
Every slice is rank at most one, including zero coefficients. -/
def scalarSlices (c : Fin n → K) : PathTensor K m n p :=
  pathProducts (fun _ j => c j) (fun _ _ => 1)

@[simp] theorem scalarSlices_apply (c : Fin n → K)
    (i : Fin m) (j : Fin n) (l : Fin p) : scalarSlices c i j l = c j := by
  simp [scalarSlices, pathProducts]

theorem scalarSlices_isRealizable (c : Fin n → K) :
    IsRealizable (scalarSlices (m := m) (p := p) c) :=
  pathProducts_isRealizable _ _

@[simp] theorem momentRecord_zero_tensor (w : Fin n → K) (t : ℕ) :
    momentRecord w t (0 : PathTensor K m n p) = 0 := by
  ext i l
  simp [momentRecord]

/-- Arbitrary first `n` scalar moments are realized by actual tensors, with
each scalar moment multiplying the same all-one rank-one matrix. -/
theorem exists_realizable_prescribed_moments (w : Fin n → K)
    (hw : Function.Injective w) (v : Fin n → K) :
    ∃ T : PathTensor K m n p, IsRealizable T ∧
      ∀ t : Fin n, momentRecord w t.val T = Matrix.of (fun _ _ => v t) := by
  obtain ⟨c, hc⟩ := scalarMomentMap_surjective w hw v
  refine ⟨scalarSlices c, scalarSlices_isRealizable c, ?_⟩
  intro t
  ext i l
  simpa [momentRecord, scalarMomentMap] using congrFun hc t

/-- A realizable tensor can have its first nonzero record at any `k < n`.
The formula itself permits empty outer indices; nonempty indices make the
displayed all-one record nonzero. -/
theorem exists_realizable_delayed_record (w : Fin n → K)
    (hw : Function.Injective w) (k : ℕ) (hk : k < n) :
    ∃ T : PathTensor K m n p, IsRealizable T ∧
      (∀ t < k, momentRecord w t T = 0) ∧
      momentRecord w k T = Matrix.of (fun _ _ => 1) := by
  classical
  obtain ⟨T, hT, hmom⟩ := exists_realizable_prescribed_moments
    (m := m) (p := p) w hw (fun t => if t.val = k then 1 else 0)
  refine ⟨T, hT, ?_, ?_⟩
  · intro t ht
    rw [hmom ⟨t, ht.trans hk⟩]
    ext i l
    simp [Nat.ne_of_lt ht]
  · simpa using hmom ⟨k, hk⟩

/-- For every shorter observation prefix, two actual tensors agree on the
whole prefix but disagree at the very next record. The second tensor is zero. -/
theorem exists_realizable_first_difference (hm : 0 < m) (hp : 0 < p)
    (w : Fin n → K) (hw : Function.Injective w) (k : ℕ) (hk : k < n) :
    ∃ T U : PathTensor K m n p, IsRealizable T ∧ IsRealizable U ∧
      (∀ t < k, momentRecord w t T = momentRecord w t U) ∧
      momentRecord w k T ≠ momentRecord w k U := by
  obtain ⟨T, hT, hbefore, hat⟩ := exists_realizable_delayed_record
    (m := m) (p := p) w hw k hk
  refine ⟨T, 0, hT, zero_isRealizable, ?_, ?_⟩
  · intro t ht
    rw [hbefore t ht, momentRecord_zero_tensor]
  · rw [hat, momentRecord_zero_tensor]
    intro h
    have he := congrArg (fun M : Matrix (Fin m) (Fin p) K =>
      M ⟨0, hm⟩ ⟨0, hp⟩) h
    exact one_ne_zero he

/-- Fewer than `n` records fail to distinguish all actual tensors, despite the
rank-one constraint on every slice. -/
theorem first_k_records_not_injective (hm : 0 < m) (hp : 0 < p)
    (w : Fin n → K) (hw : Function.Injective w) (k : ℕ) (hk : k < n) :
    ¬ Function.Injective (fun T : RealizableTensor K m n p =>
      fun t : Fin k => momentRecord w t.val T.val) := by
  obtain ⟨T, U, hT, hU, hbefore, hat⟩ :=
    exists_realizable_first_difference hm hp w hw k hk
  intro hinj
  have he : (⟨T, hT⟩ : RealizableTensor K m n p) = ⟨U, hU⟩ :=
    hinj (funext fun t => hbefore t.val t.isLt)
  exact hat (congrArg (momentRecord w k) (congrArg Subtype.val he))

/-- The exact worst-case prefix length on the full realizable carrier.
This includes `n = 0` and arbitrary fields admitting the distinct weights. -/
theorem first_k_records_injective_iff (hm : 0 < m) (hp : 0 < p)
    (w : Fin n → K) (hw : Function.Injective w) (k : ℕ) :
    Function.Injective (fun T : RealizableTensor K m n p =>
      fun t : Fin k => momentRecord w t.val T.val) ↔ n ≤ k := by
  constructor
  · intro hinj
    by_contra h
    exact first_k_records_not_injective hm hp w hw k (Nat.lt_of_not_ge h) hinj
  · intro hnk T U h
    apply Subtype.ext
    apply first_n_records_injective w hw
    funext t
    exact congrFun h ⟨t.val, t.isLt.trans_le hnk⟩

#print axioms scalarMomentMap_injective
#print axioms scalarMomentMap_surjective
#print axioms scalarSlices_isRealizable
#print axioms exists_realizable_prescribed_moments
#print axioms exists_realizable_delayed_record
#print axioms exists_realizable_first_difference
#print axioms first_k_records_not_injective
#print axioms first_k_records_injective_iff

end Unification.PathObservationHorizon
