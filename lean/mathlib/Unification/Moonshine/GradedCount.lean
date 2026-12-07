import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Int
import Mathlib.RingTheory.TensorProduct.Finite

/-! A whole indexed by grade and the dimensions of its finite-dimensional cuts.
The bosonic cuts use the occupation-number basis of the weighted polynomial algebra. -/

namespace Unification.Moonshine

open scoped TensorProduct PowerSeries.WithPiTopology
open Finset PowerSeries

/-- A graded whole over `K`, presented by its finite-dimensional homogeneous pieces. -/
structure GradedWhole (K : Type u) [Field K] where
  cut : ℕ → Type v
  [addGroup : ∀ n, AddCommGroup (cut n)]
  [module : ∀ n, Module K (cut n)]
  [finite : ∀ n, Module.Finite K (cut n)]

attribute [instance] GradedWhole.addGroup GradedWhole.module GradedWhole.finite

variable {K : Type u} [Field K]

/-- The integer generating series of the dimensions of the cuts. -/
noncomputable def GradedWhole.series (V : GradedWhole K) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Module.finrank K (V.cut n) : ℤ)

theorem GradedWhole.coeff_series (V : GradedWhole K) (n : ℕ) :
    V.series.coeff n = (Module.finrank K (V.cut n) : ℤ) :=
  coeff_mk _ _

/-- The binary direct sum, realised by the product at each grade. -/
def GradedWhole.sum (V : GradedWhole.{u,v} K) (W : GradedWhole.{u,w} K) :
    GradedWhole K where
  cut n := V.cut n × W.cut n

/-- The tensor grading uses the finite sum over all pairs with total degree `n`. -/
def GradedWhole.tensor (V : GradedWhole.{u,v} K) (W : GradedWhole.{u,w} K) :
    GradedWhole K where
  cut n := (i : antidiagonal n) → V.cut i.val.1 ⊗[K] W.cut i.val.2

theorem GradedWhole.series_sum (V : GradedWhole K) (W : GradedWhole K) :
    (V.sum W).series = V.series + W.series := by
  ext n
  rw [map_add, GradedWhole.coeff_series, GradedWhole.coeff_series, GradedWhole.coeff_series]
  change (Module.finrank K (V.cut n × W.cut n) : ℤ) = _
  rw [Module.finrank_prod, Nat.cast_add]

theorem GradedWhole.series_tensor (V : GradedWhole K) (W : GradedWhole K) :
    (V.tensor W).series = V.series * W.series := by
  ext n
  rw [GradedWhole.coeff_series, PowerSeries.coeff_mul]
  change (Module.finrank K ((i : antidiagonal n) → V.cut i.val.1 ⊗[K] W.cut i.val.2) : ℤ) = _
  simp only [Module.finrank_pi_fintype, Module.finrank_tensorProduct, Nat.cast_sum, Nat.cast_mul,
    GradedWhole.coeff_series]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun i : ℕ × ℕ ↦
    (Module.finrank K (V.cut i.1) : ℤ) * (Module.finrank K (W.cut i.2) : ℤ))

/-- A coloured partition splits its energy among the colours, with an ordinary partition
in each colour. This is a monomial in free commuting oscillators indexed by positive degree
and colour. -/
def ColouredPartition : ℕ → ℕ → Type
  | 0, n => Fin (if n = 0 then 1 else 0)
  | k + 1, n => Σ i : antidiagonal n, Nat.Partition i.val.1 × ColouredPartition k i.val.2

noncomputable instance (k n : ℕ) : Fintype (ColouredPartition k n) := by
  induction k generalizing n with
  | zero => unfold ColouredPartition; infer_instance
  | succ k ih => unfold ColouredPartition; infer_instance

/-- The dual coordinate presentation of the monomial basis, finite in each energy. -/
noncomputable def oscillatorWhole (K : Type u) [Field K] (k : ℕ) : GradedWhole K where
  cut n := ColouredPartition k n → K

theorem finrank_oscillatorCut (k n : ℕ) :
    Module.finrank K ((oscillatorWhole K k).cut n) = Fintype.card (ColouredPartition k n) :=
  Module.finrank_pi K

/-- One colour of oscillator occupations, with its usual partition count in degree `n`. -/
noncomputable def partitionSeries : PowerSeries ℤ :=
  Nat.Partition.genFun fun _ _ ↦ 1

theorem coeff_partitionSeries (n : ℕ) :
    partitionSeries.coeff n = (Fintype.card (Nat.Partition n) : ℤ) := by
  simp [partitionSeries, Finsupp.prod]

theorem oscillator_series (k : ℕ) :
    (oscillatorWhole K k).series = partitionSeries ^ k := by
  induction k with
  | zero =>
    ext n
    rw [pow_zero, GradedWhole.coeff_series, finrank_oscillatorCut, PowerSeries.coeff_one]
    change (Fintype.card (Fin (if n = 0 then 1 else 0)) : ℤ) = _
    rw [Fintype.card_fin]
    split <;> simp
  | succ k ih =>
    ext n
    rw [pow_succ', ← ih, PowerSeries.coeff_mul, GradedWhole.coeff_series, finrank_oscillatorCut]
    change (Fintype.card (Σ i : antidiagonal n, Nat.Partition i.val.1 ×
      ColouredPartition k i.val.2) : ℤ) = _
    simp only [Fintype.card_sigma, Fintype.card_prod, Nat.cast_sum,
      Nat.cast_mul, coeff_partitionSeries, GradedWhole.coeff_series, finrank_oscillatorCut]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach _ (fun i : ℕ × ℕ ↦
      (Fintype.card (Nat.Partition i.1) : ℤ) * (Fintype.card (ColouredPartition k i.2) : ℤ))

/-- The formal geometric factor for a positive oscillator degree. -/
def oscillatorFactor (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if w ∣ n then 1 else 0

private theorem oscillatorFactor_eq_genFun_term (i : ℕ) :
    oscillatorFactor (i + 1) =
      1 + ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)) := by
  ext n
  rw [oscillatorFactor, coeff_mk, map_add,
    show coeff n (∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
      ∑' j : ℕ, coeff n ((1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) from
      (Nat.Partition.summable_genFun_term (fun _ _ ↦ (1 : ℤ)) i).map_tsum (coeff n)
        (WithPiTopology.continuous_coeff _ _)]
  simp only [coeff_one, one_smul, coeff_X_pow]
  by_cases hz : n = 0
  · subst n
    have hn (j : ℕ) : 0 ≠ (i + 1) * (j + 1) := by positivity
    simp [hn]
  · by_cases hd : i + 1 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : m ≠ 0 := by rintro rfl; simp at hz
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [tsum_eq_single m]
      · simp [hz]
      · intro j hj
        simp [Nat.mul_left_cancel_iff (Nat.succ_pos i), Ne.symm hj]
    · have hn (j : ℕ) : n ≠ (i + 1) * (j + 1) := fun h ↦ hd ⟨j + 1, h⟩
      simp [hz, hd, hn]

theorem oscillatorFactor_inverse (w : ℕ) (hw : 0 < w) :
    (1 - (X : PowerSeries ℤ) ^ w) * oscillatorFactor w = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [oscillatorFactor, coeff_mk]
  by_cases hn : w ≤ n
  · rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
    simp [Nat.dvd_add_right (dvd_refl w), hw.ne']
  · have hd : w ∣ n ↔ n = 0 :=
      ⟨fun h ↦ by by_contra h0; exact hn (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h),
        fun h ↦ h ▸ dvd_zero w⟩
    simp [hn, hd]

/-- The product `∏_{w ≥ 1} (1 - X^w)^(-k)` in the coefficient topology. -/
theorem oscillator_hasProd (k : ℕ) :
    HasProd (fun i : ℕ ↦ oscillatorFactor (i + 1) ^ k) (oscillatorWhole K k).series := by
  rw [oscillator_series]
  simp only [oscillatorFactor_eq_genFun_term, partitionSeries]
  exact (Nat.Partition.hasProd_genFun (fun _ _ ↦ (1 : ℤ))).pow k

/-- The coefficient of the oscillator product counts the coloured partitions of the grade. -/
theorem coeff_oscillator_product (k n : ℕ) :
    (∏' i : ℕ, oscillatorFactor (i + 1) ^ k).coeff n =
      (Fintype.card (ColouredPartition k n) : ℤ) := by
  rw [(oscillator_hasProd (K := ℚ) k).tprod_eq, GradedWhole.coeff_series, finrank_oscillatorCut]

/-- The unshifted formal discriminant product, with the leading `X` removed. -/
noncomputable def discriminantUnit : PowerSeries ℤ :=
  ∏' i : ℕ, (1 - (X : PowerSeries ℤ) ^ (i + 1)) ^ 24

/-- The Leech oscillator factor is the reciprocal of the unshifted discriminant. -/
theorem leech_oscillator_inverse :
    discriminantUnit * (oscillatorWhole K 24).series = 1 := by
  have hp := ((WithPiTopology.multipliable_one_sub_X_pow ℤ).hasProd.pow 24)
  have hq := oscillator_hasProd (K := K) 24
  have h (i : ℕ) :
      (1 - (X : PowerSeries ℤ) ^ (i + 1)) ^ 24 * oscillatorFactor (i + 1) ^ 24 = 1 := by
    rw [← mul_pow, oscillatorFactor_inverse _ (Nat.succ_pos i), one_pow]
  have hr := hp.mul hq
  simp only [h] at hr
  rw [← hr.unique (hasProd_one (β := ℕ))]
  congr 1
  exact ((WithPiTopology.multipliable_one_sub_X_pow ℤ).hasProd.pow 24).tprod_eq

#print axioms GradedWhole.coeff_series
#print axioms GradedWhole.series_sum
#print axioms GradedWhole.series_tensor
#print axioms finrank_oscillatorCut
#print axioms coeff_partitionSeries
#print axioms oscillator_series
#print axioms oscillatorFactor_eq_genFun_term
#print axioms oscillatorFactor_inverse
#print axioms oscillator_hasProd
#print axioms coeff_oscillator_product
#print axioms leech_oscillator_inverse

end Unification.Moonshine
