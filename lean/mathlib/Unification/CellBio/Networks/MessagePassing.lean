import Unification.CellBio.Networks.AggregateRecord
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Iterative inference of edge scores

On a finite edge set each edge receives fixed evidence and messages from
edges, possibly including itself. If every absolute row sum is bounded by the same number below one,
the update has a unique fixed point and every initial estimate converges to
it. Two successive iterates bound the remaining error. The bound concerns
numerical convergence. It gives no guarantee of biological accuracy.

**THESIS.** A converged network is a record computed from the chosen evidence
and interactions. Equal input means remain indistinguishable to this update.
-/

noncomputable section
namespace Unification.CellBio.Networks

open Filter Topology
open scoped NNReal

variable {E : Type*} [Fintype E]

def messageStep (a : E → E → ℝ) (b x : E → ℝ) (i : E) : ℝ :=
  b i + ∑ j, a i j * x j

theorem row_contraction (a : E → E → ℝ) (b : E → ℝ) {k : ℝ≥0} (hk : k < 1)
    (rows : ∀ i, ∑ j, |a i j| ≤ (k : ℝ)) : ContractingWith k (messageStep a b) := by
  refine ⟨hk, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg k.coe_nonneg dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, messageStep, messageStep, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |a i j * x j - a i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |a i j| * dist x y := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)
    _ ≤ (k : ℝ) * dist x y := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (rows i) dist_nonneg

theorem message_limit (a : E → E → ℝ) (b : E → ℝ) {k : ℝ≥0} (hk : k < 1)
    (rows : ∀ i, ∑ j, |a i j| ≤ (k : ℝ)) :
    ∃ z, messageStep a b z = z ∧
      (∀ y, messageStep a b y = y → y = z) ∧
      (∀ x, Tendsto (fun n : ℕ => (messageStep a b)^[n] x) atTop (𝓝 z)) ∧
      ∀ x, dist x z ≤ dist x (messageStep a b x) / (1 - (k : ℝ)) := by
  have hc := row_contraction a b hk rows
  exact ⟨_, hc.fixedPoint_isFixedPt, fun _ hy => hc.fixedPoint_unique hy,
    hc.tendsto_iterate_fixedPoint, hc.dist_fixedPoint_le⟩

theorem equal_evidence_iterates {N : ℕ} (h : 0 < N) (a : E → E → ℝ)
    (w v : Fin N → E → ℝ) (hs : ∑ i, w i = ∑ i, v i) (x : E → ℝ) (n : ℕ) :
    (messageStep a (agg w))^[n] x = (messageStep a (agg v))^[n] x := by
  rw [(same_mean h w v).mpr hs]

end Unification.CellBio.Networks
end
