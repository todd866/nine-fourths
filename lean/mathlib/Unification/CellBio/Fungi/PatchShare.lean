import Unification.Anthro.Price
/-!
# Pooling across fungal patches

Weights describe initial patch sizes. The output of a patch per initial
founder is B − c x. The focal lineage receives its proportional share plus
k x (1 − x). For biological use, shares must lie in [0,1], weights must be
nonnegative and both lineage outputs must be nonnegative in each patch.
The comparison itself only needs normalisation and positive pooled output.
-/

noncomputable section
namespace CellBio.Fungi.PatchShare
variable {ι : Type*}

open Unification.Anthro.Price

def poolTotal (s : Finset ι) (w x : ι → ℝ) (B c : ℝ) : ℝ := ∑ i ∈ s, w i * (B - c * x i)
def focalTotal (s : Finset ι) (w x : ι → ℝ) (B c k : ℝ) : ℝ :=
  ∑ i ∈ s, w i * (x i * (B - c * x i) + k * x i * (1 - x i))

lemma poolTotal_eq (s : Finset ι) (w x : ι → ℝ) (B c : ℝ) (hw1 : ∑ i ∈ s, w i = 1) :
    poolTotal s w x B c = B - c * wMean s w x := by
  unfold poolTotal
  have h1 : ∑ i ∈ s, w i * (B - c * x i) = ∑ i ∈ s, (B * w i - c * (w i * x i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1]
  change B * 1 - c * wMean s w x = _; ring

lemma focalTotal_eq (s : Finset ι) (w x : ι → ℝ) (B c k : ℝ) :
    focalTotal s w x B c k = (B + k) * wMean s w x - (c + k) * ∑ i ∈ s, w i * x i ^ 2 := by
  unfold focalTotal
  have h1 : ∑ i ∈ s, w i * (x i * (B - c * x i) + k * x i * (1 - x i)) =
      ∑ i ∈ s, ((B + k) * (w i * x i) - (c + k) * (w i * x i ^ 2)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

theorem pooled_focal_fraction_gt_mean_iff (s : Finset ι) (w x : ι → ℝ) (B c k : ℝ)
    (hw1 : ∑ i ∈ s, w i = 1) (hT : 0 < poolTotal s w x B c) :
    focalTotal s w x B c k / poolTotal s w x B c > wMean s w x ↔
      k * wMean s w x * (1 - wMean s w x) > (k + c) * wVar s w x := by
  have hdiff : focalTotal s w x B c k - wMean s w x * poolTotal s w x B c =
      k * wMean s w x * (1 - wMean s w x) - (k + c) * wVar s w x := by
    rw [focalTotal_eq, poolTotal_eq s w x B c hw1, wVar, wCov_eq_mean_mul_sub hw1]
    simp only [wMean, pow_two]
    ring
  rw [gt_iff_lt, lt_div_iff₀ hT]
  constructor <;> intro h <;> linarith only [hdiff, h]

#print axioms poolTotal_eq
#print axioms focalTotal_eq
#print axioms pooled_focal_fraction_gt_mean_iff
end CellBio.Fungi.PatchShare
