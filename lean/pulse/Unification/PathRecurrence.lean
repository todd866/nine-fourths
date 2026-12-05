import Unification.PathProductDynamics
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.Polynomial.Roots

/-!
# Finite prediction and repeated weights in path dynamics

Equal-weight slices evolve together. Their sums are exactly the distinctions
visible in the complete record history, and the number of distinct weights
bounds the length of an exact predictive record window. An aggregate slice
need not have rank one: grouping actual slices changes the geometric carrier.

Every record also satisfies an explicit linear recurrence with characteristic
polynomial equal to the product of `X - C a` over the distinct attained weights.
Its order is minimal among linear recurrences that hold for every actual path
tensor, provided both outer dimensions are positive.

The records here are exact field-valued matrices. A finite number of such
records is not a bound on the number of bits needed to store them. No physical
scaling, precision guarantee, or H1 hypothesis is used.
-/

namespace Unification.PathRecurrence

open PulseCycle PathProductGeometry PathProductDynamics
open scoped BigOperators

variable {K : Type*} [Field K] {m n p d : ℕ}

/-- Sum the slices with a common block label. The resulting block slices need
not be rank one, even when the original tensor is realizable. -/
def aggregate (g : Fin n → Fin d) (T : PathTensor K m n p) :
    PathTensor K m d p :=
  fun i a k => ∑ j, if g j = a then T i j k else 0

/-- A scalar evolution shared within each block commutes with aggregation. -/
theorem aggregate_weightedStep (g : Fin n → Fin d) (v : Fin d → K)
    (T : PathTensor K m n p) :
    aggregate g (weightedStep (v ∘ g) T) = weightedStep v (aggregate g T) := by
  funext i a k
  simp only [aggregate, weightedStep, Function.comp_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : g j = a <;> simp [h]

/-- The grouped tensor has exactly the same record sequence. -/
theorem momentRecord_aggregate (g : Fin n → Fin d) (v : Fin d → K)
    (t : ℕ) (T : PathTensor K m n p) :
    momentRecord v t (aggregate g T) = momentRecord (v ∘ g) t T := by
  ext i k
  simp only [momentRecord, Matrix.of_apply, aggregate, Function.comp_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite]

/-- With distinct block weights, a window of `d` records identifies precisely
the block sums. No rank-one condition is imposed on those sums. -/
theorem first_d_records_eq_iff_aggregate_eq (g : Fin n → Fin d) (v : Fin d → K)
    (hv : Function.Injective v) (T U : PathTensor K m n p) :
    (∀ t : Fin d, momentRecord (v ∘ g) t.val T = momentRecord (v ∘ g) t.val U) ↔
      aggregate g T = aggregate g U := by
  constructor
  · intro h
    apply first_n_records_injective v hv
    funext t
    simpa only [momentRecord_aggregate] using h t
  · intro h t
    rw [← momentRecord_aggregate, ← momentRecord_aggregate, h]

/-- Complete histories distinguish exactly the equal-weight block sums. -/
theorem histories_eq_iff_aggregate_eq (g : Fin n → Fin d) (v : Fin d → K)
    (hv : Function.Injective v) (T U : PathTensor K m n p) :
    (∀ t : ℕ, momentRecord (v ∘ g) t T = momentRecord (v ∘ g) t U) ↔
      aggregate g T = aggregate g U := by
  constructor
  · intro h
    exact (first_d_records_eq_iff_aggregate_eq g v hv T U).mp (fun t => h t.val)
  · intro h t
    rw [← momentRecord_aggregate, ← momentRecord_aggregate, h]

/-- The block-count window determines all later records, including when the
unobserved slices within a block remain distinct forever. -/
theorem first_d_records_eq_iff_histories_eq (g : Fin n → Fin d) (v : Fin d → K)
    (hv : Function.Injective v) (T U : PathTensor K m n p) :
    (∀ t : Fin d, momentRecord (v ∘ g) t.val T = momentRecord (v ∘ g) t.val U) ↔
      ∀ t : ℕ, momentRecord (v ∘ g) t T = momentRecord (v ∘ g) t U :=
  (first_d_records_eq_iff_aggregate_eq g v hv T U).trans
    (histories_eq_iff_aggregate_eq g v hv T U).symm

/-- The number of distinct scalar evolution factors. -/
noncomputable def distinctWeightCount (w : Fin n → K) : ℕ := by
  classical
  exact Fintype.card (Set.range w)

omit [Field K] in
theorem distinctWeightCount_le (w : Fin n → K) : distinctWeightCount w ≤ n := by
  classical
  simpa [distinctWeightCount] using Fintype.card_range_le w

omit [Field K] in
theorem distinctWeightCount_eq_of_injective (w : Fin n → K) (hw : Function.Injective w) :
    distinctWeightCount w = n := by
  classical
  simpa [distinctWeightCount] using Set.card_range_of_injective hw

/-- Choose labels for the attained weight values. -/
noncomputable def weightEquiv (w : Fin n → K) :
    Set.range w ≃ Fin (distinctWeightCount w) := by
  classical
  exact Fintype.equivFin (Set.range w)

/-- The equal-weight class of a hidden slice. -/
noncomputable def weightClass (w : Fin n → K) (j : Fin n) :
    Fin (distinctWeightCount w) :=
  weightEquiv w ⟨w j, ⟨j, rfl⟩⟩

/-- The distinct scalar value attached to a weight class. -/
noncomputable def weightValue (w : Fin n → K) (a : Fin (distinctWeightCount w)) : K :=
  ((weightEquiv w).symm a).val

omit [Field K] in
theorem weightValue_injective (w : Fin n → K) : Function.Injective (weightValue w) :=
  Subtype.val_injective.comp (weightEquiv w).symm.injective

omit [Field K] in
@[simp] theorem weightValue_class (w : Fin n → K) (j : Fin n) :
    weightValue w (weightClass w j) = w j := by
  simp [weightValue, weightClass]

omit [Field K] in
@[simp] theorem weightFactorization (w : Fin n → K) :
    weightValue w ∘ weightClass w = w := by
  funext j
  exact weightValue_class w j

/-- The canonical observable blocks, one for each attained weight value. -/
noncomputable def aggregateByWeight (w : Fin n → K) (T : PathTensor K m n p) :
    PathTensor K m (distinctWeightCount w) p :=
  aggregate (weightClass w) T

/-- No distinctness assumption is needed: one record per distinct weight
identifies all observable blocks. -/
theorem first_distinct_records_eq_iff_aggregate_eq (w : Fin n → K)
    (T U : PathTensor K m n p) :
    (∀ t : Fin (distinctWeightCount w), momentRecord w t.val T = momentRecord w t.val U) ↔
      aggregateByWeight w T = aggregateByWeight w U := by
  simpa only [weightFactorization, aggregateByWeight] using
    first_d_records_eq_iff_aggregate_eq (weightClass w) (weightValue w)
      (weightValue_injective w) T U

/-- The entire future exposes exactly the equal-weight block sums. -/
theorem histories_eq_iff_aggregateByWeight_eq (w : Fin n → K)
    (T U : PathTensor K m n p) :
    (∀ t : ℕ, momentRecord w t T = momentRecord w t U) ↔
      aggregateByWeight w T = aggregateByWeight w U := by
  simpa only [weightFactorization, aggregateByWeight] using
    histories_eq_iff_aggregate_eq (weightClass w) (weightValue w)
      (weightValue_injective w) T U

/-- Arbitrary fixed weights have a sufficient exact predictive window whose
length is their number of distinct values. -/
theorem first_distinct_records_eq_iff_histories_eq (w : Fin n → K)
    (T U : PathTensor K m n p) :
    (∀ t : Fin (distinctWeightCount w), momentRecord w t.val T = momentRecord w t.val U) ↔
      ∀ t : ℕ, momentRecord w t T = momentRecord w t U :=
  (first_distinct_records_eq_iff_aggregate_eq w T U).trans
    (histories_eq_iff_aggregateByWeight_eq w T U).symm

/-- The grouped description classifies histories on the actual nonlinear
carrier, using the actual realized evolution and contraction. -/
theorem realized_history_eq_iff_aggregateByWeight_eq (w : Fin n → K)
    (T U : RealizableTensor K m n p) :
    PulseDynamics.history (realizedStep w) realizedContract T =
      PulseDynamics.history (realizedStep w) realizedContract U ↔
      aggregateByWeight w T.val = aggregateByWeight w U.val := by
  rw [funext_iff]
  simp only [realized_history_eq_momentRecord]
  exact histories_eq_iff_aggregateByWeight_eq w T.val U.val

/-- The recurrence whose coefficients are the negatives of the lower
coefficients of a polynomial. For a monic polynomial its characteristic
polynomial is exactly the original polynomial. -/
noncomputable def recurrenceOfPolynomial (P : Polynomial K) : LinearRecurrence K where
  order := P.natDegree
  coeffs i := -P.coeff i.val

theorem recurrenceOfPolynomial_charPoly (P : Polynomial K) (hP : P.Monic) :
    (recurrenceOfPolynomial P).charPoly = P := by
  change Polynomial.monomial P.natDegree 1 -
    ∑ i : Fin P.natDegree, Polynomial.monomial i.val (-P.coeff i.val) = P
  conv_rhs => rw [hP.as_sum]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul,
    map_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) P.natDegree

/-- The monic polynomial with each attained weight as a simple root. Repeated
hidden weights add no factor and do not increase its degree. -/
noncomputable def weightPolynomial (w : Fin n → K) : Polynomial K :=
  ∏ a : Fin (distinctWeightCount w), (Polynomial.X - Polynomial.C (weightValue w a))

theorem weightPolynomial_monic (w : Fin n → K) : (weightPolynomial w).Monic := by
  exact Polynomial.monic_prod_X_sub_C (weightValue w) Finset.univ

@[simp] theorem weightPolynomial_natDegree (w : Fin n → K) :
    (weightPolynomial w).natDegree = distinctWeightCount w := by
  classical
  rw [weightPolynomial, Polynomial.natDegree_prod_of_monic
    (h := fun a _ => Polynomial.monic_X_sub_C (weightValue w a))]
  simp

theorem weightPolynomial_isRoot (w : Fin n → K) (j : Fin n) :
    (weightPolynomial w).IsRoot (w j) := by
  classical
  rw [Polynomial.IsRoot.def, weightPolynomial, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (weightClass w j))
  simp

/-- The fixed linear recurrence for all records of the weighted system. -/
noncomputable def weightRecurrence (w : Fin n → K) : LinearRecurrence K :=
  recurrenceOfPolynomial (weightPolynomial w)

@[simp] theorem weightRecurrence_order (w : Fin n → K) :
    (weightRecurrence w).order = distinctWeightCount w :=
  weightPolynomial_natDegree w

theorem weightRecurrence_charPoly (w : Fin n → K) :
    (weightRecurrence w).charPoly = weightPolynomial w :=
  recurrenceOfPolynomial_charPoly _ (weightPolynomial_monic w)

/-- Any recurrence that contains all slice weights as characteristic roots is
satisfied by every entry of every matrix record. -/
theorem momentRecord_isSolution_of_roots (E : LinearRecurrence K) (w : Fin n → K)
    (hroots : ∀ j, E.charPoly.IsRoot (w j)) (T : PathTensor K m n p)
    (i : Fin m) (k : Fin p) :
    E.IsSolution (fun t => momentRecord w t T i k) := by
  intro t
  change (∑ j, w j ^ (t + E.order) * T i j k) =
    ∑ r, E.coeffs r * (∑ j, w j ^ (t + r.val) * T i j k)
  calc
    (∑ j, w j ^ (t + E.order) * T i j k) =
        ∑ j, (∑ r, E.coeffs r * w j ^ (t + r.val)) * T i j k := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z : K => z * T i j k)
        (((E.geom_sol_iff_root_charPoly (w j)).mpr (hroots j)) t)
    _ = ∑ r, E.coeffs r * (∑ j, w j ^ (t + r.val) * T i j k) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Each entry of every record sequence satisfies the explicit recurrence of
order equal to the number of distinct weights. -/
theorem momentRecord_isSolution (w : Fin n → K) (T : PathTensor K m n p)
    (i : Fin m) (k : Fin p) :
    (weightRecurrence w).IsSolution (fun t => momentRecord w t T i k) := by
  apply momentRecord_isSolution_of_roots
  intro j
  rw [weightRecurrence_charPoly]
  exact weightPolynomial_isRoot w j

/-- An explicit matrix recurrence: its coefficients depend only on the fixed
weights, and it predicts the next record from the preceding distinct-weight
window. It remains valid for repeated or zero weights. -/
theorem momentRecord_recurrence (w : Fin n → K) (T : PathTensor K m n p) (t : ℕ) :
    momentRecord w (t + distinctWeightCount w) T =
      ∑ r : Fin (distinctWeightCount w),
        (-(weightPolynomial w).coeff r.val) • momentRecord w (t + r.val) T := by
  ext i k
  have h := momentRecord_isSolution w T i k t
  change momentRecord w (t + (weightPolynomial w).natDegree) T i k =
    ∑ r : Fin (weightPolynomial w).natDegree,
      (-(weightPolynomial w).coeff r.val) * momentRecord w (t + r.val) T i k at h
  rw [weightPolynomial_natDegree] at h
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h

/-- Distinct weights are necessary as well as sufficient for all actual
hidden slices to be determined by the complete history. -/
theorem realized_history_injective_iff (hm : 0 < m) (hp : 0 < p) (w : Fin n → K) :
    Function.Injective (PulseDynamics.history (realizedStep w)
      (realizedContract (K := K) (m := m) (n := n) (p := p))) ↔
      Function.Injective w := by
  constructor
  · intro h a b hab
    by_contra hne
    let T : RealizableTensor K m n p :=
      ⟨cancellationTensor a b, cancellationTensor_isRealizable a b⟩
    let U : RealizableTensor K m n p := ⟨0, zero_isRealizable⟩
    have hh : PulseDynamics.history (realizedStep w) realizedContract T =
        PulseDynamics.history (realizedStep w) realizedContract U := by
      funext t
      rw [realized_history_eq_momentRecord, realized_history_eq_momentRecord]
      ext i k
      simp [T, U, momentRecord, cancellationTensor, pathProducts, mul_sub,
        Finset.sum_sub_distrib, mul_ite, hab]
    exact cancellationTensor_ne_zero hm hp a b hne (congrArg Subtype.val (h hh))
  · exact realized_history_injective w

/-- Every scalar recurrence that works uniformly for all actual tensors must
have order at least the number of distinct weights. This is minimality among
universal linear recurrences, not a lower bound on reconstruction for every
state stratum. -/
theorem distinctWeightCount_le_universal_recurrence_order
    (hm : 0 < m) (hp : 0 < p) (w : Fin n → K) (E : LinearRecurrence K)
    (hE : ∀ T : PathTensor K m n p, IsRealizable T → ∀ (i : Fin m) (k : Fin p),
      E.IsSolution (fun t => momentRecord w t T i k)) :
    distinctWeightCount w ≤ E.order := by
  classical
  have hroots (j : Fin n) : E.charPoly.IsRoot (w j) := by
    let A : Matrix (Fin m) (Fin n) K := fun _ l => if l = j then 1 else 0
    let B : Matrix (Fin n) (Fin p) K := fun _ _ => 1
    have hsol := hE (pathProducts A B) (pathProducts_isRealizable A B) ⟨0, hm⟩ ⟨0, hp⟩
    apply (E.geom_sol_iff_root_charPoly (w j)).mp
    simpa [momentRecord, pathProducts, A, B, mul_ite] using hsol
  have hvalues (a : Fin (distinctWeightCount w)) :
      E.charPoly.eval (weightValue w a) = 0 := by
    obtain ⟨j, hj⟩ := ((weightEquiv w).symm a).property
    change E.charPoly.eval ((weightEquiv w).symm a).val = 0
    rw [← hj]
    exact (hroots j).eq_zero
  by_contra hle
  have hdegree : E.charPoly.natDegree = E.order :=
    Polynomial.natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  have hlt : E.charPoly.natDegree < Fintype.card (Fin (distinctWeightCount w)) := by
    rw [hdegree, Fintype.card_fin]
    exact lt_of_not_ge hle
  exact E.charPoly_monic.ne_zero
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero E.charPoly
      (weightValue_injective w) hvalues hlt)

#print axioms aggregate_weightedStep
#print axioms momentRecord_aggregate
#print axioms first_d_records_eq_iff_aggregate_eq
#print axioms histories_eq_iff_aggregate_eq
#print axioms first_distinct_records_eq_iff_histories_eq
#print axioms realized_history_eq_iff_aggregateByWeight_eq
#print axioms recurrenceOfPolynomial_charPoly
#print axioms weightRecurrence_order
#print axioms weightRecurrence_charPoly
#print axioms momentRecord_isSolution
#print axioms momentRecord_recurrence
#print axioms realized_history_injective_iff
#print axioms distinctWeightCount_le_universal_recurrence_order

end Unification.PathRecurrence
