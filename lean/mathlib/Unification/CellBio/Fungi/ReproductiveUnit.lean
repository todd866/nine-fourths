import Unification.CellBio.Fungi.Assortment

/-!
# Where the same composition law acts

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
