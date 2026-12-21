import Unification.CellBio.Fungi.PatchShare

/-!
# Communication groups and paired founders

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
