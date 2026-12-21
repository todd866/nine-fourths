import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Unification.Anthro.Price

/-!
# Who pairs with whom, and what counts as one individual

Pooling across patches, communication groups and paired founders, the same output law
acting on a source group or on a sampled nuclear pair, and complementary tip activity.

Was 4 modules (PatchShare, Assortment, ReproductiveUnit, TipCoordination); each keeps its namespace, so no theorem name changed.
-/

/-! ## Pooling across fungal patches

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

/-! ## Communication groups and paired founders

Draw a first founder at random. With probability p draw the second
independently from the first founder's communication group, otherwise
from the whole population. Within each group the focal fraction is x.
Group weights sum to one. The sampling rule is an assumption. Observed
communication frequencies alone do not specify it. Interpret weights as
nonnegative and p and group fractions as values in the unit interval.
The gain comparison inherits the linear patch yield assumption.
-/

noncomputable section
namespace CellBio.Fungi.Assortment
open Unification.Anthro.Price CellBio.Fungi.PatchShare
variable {ι : Type*} {s : Finset ι} {w : ι → ℝ}

/-- Probability of two focal founders under the two sampling routes. -/
def both (s : Finset ι) (w x : ι → ℝ) (p : ℝ) :=
  p * wMean s w (fun i => x i * x i) + (1-p) * (wMean s w x)^2

theorem excess_pairs (hw : ∑ i ∈ s, w i = 1) (x : ι → ℝ) (p : ℝ) :
    both s w x p - (wMean s w x)^2 = p * wVar s w x := by
  rw [both, wVar, wCov_eq_mean_mul_sub hw]
  ring

/-- The index counts focal founders. Both positions have marginal m,
and t is the joint probability that both are focal. -/
def mass (m t : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 1-2*m+t else if i = 1 then 2*(m-t) else t

def fraction (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 1/2 else 1

theorem normalized (m t : ℝ) : ∑ i, mass m t i = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [mass]
  <;> ring

theorem marginal (m t : ℝ) : wMean Finset.univ (mass m t) fraction = m := by
  rw [wMean, Fin.sum_univ_three]
  norm_num [mass, fraction]
  <;> ring

theorem pair_variance (m t : ℝ) :
    wVar Finset.univ (mass m t) fraction = (m+t)/2 - m^2 := by
  rw [wVar, wCov_eq_mean_mul_sub (normalized m t), marginal, wMean, Fin.sum_univ_three]
  norm_num [mass, fraction]
  <;> ring

/-- The focal lineage's increase depends on group structure through
p times between-group variance. A preference has no effect when all
groups have the same composition. -/
theorem gain_iff (hw : ∑ i ∈ s, w i = 1) (x : ι → ℝ) (p B c k : ℝ)
    (hT : 0 < B - c * wMean s w x) :
    let q := mass (wMean s w x) (both s w x p)
    focalTotal Finset.univ q fraction B c k / poolTotal Finset.univ q fraction B c >
      wMean s w x ↔
    (k-c) * wMean s w x * (1-wMean s w x) > (k+c) * p * wVar s w x := by
  let m := wMean s w x
  let t := both s w x p
  have ht : 0 < poolTotal Finset.univ (mass m t) fraction B c := by
    rw [poolTotal_eq _ _ _ _ _ (normalized m t), marginal]
    exact hT
  have h := pooled_focal_fraction_gt_mean_iff _ _ _ _ _ k (normalized m t) ht
  rw [marginal, pair_variance] at h
  have he : t = m^2 + p * wVar s w x := by
    exact (sub_eq_iff_eq_add.mp (excess_pairs hw x p)).trans (add_comm _ _)
  exact h.trans (by
    change k*m*(1-m) > (k+c)*((m+t)/2-m^2) ↔ (k-c)*m*(1-m) > (k+c)*p*wVar s w x
    rw [he]
    constructor <;> intro h₁ <;> linarith only [h₁])

#print axioms excess_pairs
#print axioms normalized
#print axioms marginal
#print axioms pair_variance
#print axioms gain_iff
end CellBio.Fungi.Assortment

/-! ## Where the same composition law acts

A source group is sampled with weight w, then two nuclei independently
with its focal fraction x. Compare applying the PatchShare output law
to source groups with applying it to the resulting pairs. These are
alternative models, with the same sampling and the same coefficients.
Only the unit receiving the nonlinear law changes. Population readings
require nonnegative normalised weights, fractions in the unit interval
and nonnegative lineage outputs.
-/

noncomputable section
namespace CellBio.Fungi.ReproductiveUnit

open Unification.Anthro.Price CellBio.Fungi.PatchShare CellBio.Fungi.Assortment

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ}

/-- Under independent sampling within each group, the deficit in the
probability of unlike nuclei is twice the between-group variance. -/
theorem diversity_deficit (hw : ∑ i ∈ s, w i = 1) (x : ι → ℝ) :
    let m := wMean s w x
    2*m*(1-m) - mass m (both s w x 1) 1 = 2*wVar s w x := by
  have h := excess_pairs hw x 1
  dsimp only
  norm_num [mass]
  linarith only [h]

/-- Total output is identical across the two candidate units. -/
theorem same_total (hw : ∑ i ∈ s, w i = 1) (x : ι → ℝ) (B c : ℝ) :
    poolTotal s w x B c =
      poolTotal Finset.univ (mass (wMean s w x) (both s w x 1)) fraction B c := by
  rw [poolTotal_eq _ _ _ _ _ hw, poolTotal_eq _ _ _ _ _ (normalized _ _), marginal]

/-- The extra variance from drawing pairs changes focal output by
one quarter of the unlike-pair probability times the combined coefficient. -/
theorem unit_gap (s : Finset ι) (w x : ι → ℝ) (B c k : ℝ) :
    let q := mass (wMean s w x) (both s w x 1)
    focalTotal s w x B c k - focalTotal Finset.univ q fraction B c k =
      (c+k) * q 1 / 4 := by
  dsimp only
  rw [focalTotal_eq, focalTotal_eq, marginal]
  have he (m t : ℝ) : (∑ i, mass m t i * fraction i ^ 2) = (m+t)/2 := by
    rw [Fin.sum_univ_three]
    norm_num [mass, fraction]
    <;> ring
  rw [he]
  simp only [both, one_mul, sub_self, zero_mul, add_zero, wMean, ← pow_two]
  norm_num [mass]
  <;> ring

/-- One common distribution of source fractions (0, 1/2, 1), with
weights (1/4, 1/2, 1/4). Both shares are measured against the same total. -/
theorem opposite_changes :
    let w := mass (1/2) (1/4)
    let m := wMean Finset.univ w fraction
    let q := mass m (both Finset.univ w fraction 1)
    let total := poolTotal Finset.univ w fraction 4 1
    m = 1/2 ∧ q 1 = 1/4 ∧ total = 7/2 ∧
    focalTotal Finset.univ w fraction 4 1 2 / total = 15/28 ∧
    focalTotal Finset.univ q fraction 4 1 2 / total = 27/56 := by
  norm_num [wMean, both, poolTotal, focalTotal, Fin.sum_univ_three, mass, fraction]

#print axioms diversity_deficit
#print axioms same_total
#print axioms unit_gap
#print axioms opposite_changes

end CellBio.Fungi.ReproductiveUnit

/-! ## Joint tip activity from paired observations

A and B are ticks with a signal at the respective tips. Their symmetric
difference counts ticks with exactly one active tip. This statistic measures
complementarity. It does not determine the order of switches.
-/

open scoped symmDiff
namespace CellBio.Fungi
variable {α : Type*} [DecidableEq α]

theorem complementary_ticks (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h2
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  omega

theorem complementary_bounds {U A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ U) :
    (A ∆ B).card ≤ A.card + B.card ∧
    (A ∆ B).card ≤ (U \ A).card + (U \ B).card := by
  have h := complementary_ticks A B
  have h1 := Finset.card_sdiff_add_card_eq_card hA
  have h2 := Finset.card_sdiff_add_card_eq_card hB
  have h3 := Finset.card_union_add_card_inter A B
  have h4 := Finset.card_le_card (Finset.union_subset hA hB)
  omega

/-- Same counts for each tip, opposite joint records, both upper bounds attained. -/
theorem same_counts_opposite_records :
    let U : Finset ℕ := {0, 1, 2, 3}
    let A : Finset ℕ := {0, 2}
    let B : Finset ℕ := {1, 3}
    A ⊆ U ∧ B ⊆ U ∧ A.card = 2 ∧ B.card = 2 ∧
    (A ∆ A).card = 0 ∧ (A ∆ B).card = 4 := by decide

#print axioms complementary_ticks
#print axioms complementary_bounds
#print axioms same_counts_opposite_records
end CellBio.Fungi
