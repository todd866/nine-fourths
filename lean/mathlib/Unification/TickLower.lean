import Unification.MeanDimension
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Lower bound for the mean dimension of an iterate

Control the first k iterates as a single continuous map into a finite
product. A cover that stays small at the sampled times then stays within
the prescribed tolerance throughout each intervening block.
-/

namespace Unification.ChannelBound

open MeanDimension
open scoped ENNReal

/-- A single sampling tolerance works at all horizons. -/
theorem tick_lower_order {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
    (hT : Continuous T) {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, dynOrd T (n * k) δ ≤ dynOrd (T^[k]) n η := by
  let F (x : X) (r : Fin k) := T^[r.val] x
  have hF : Continuous F := continuous_pi fun r => hT.iterate r.val
  obtain ⟨η, hη, hmesh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) (δ / 2) (half_pos hδ)
  refine ⟨η, hη, fun n => ?_⟩
  obtain ⟨U, hcov, hadm, hord⟩ := exists_dynOrd_eq (hT.iterate k) n hη
  refine le_trans (dynOrd_le_coverOrd hcov ?_) hord.le
  intro s hs j hj
  have hq := (Nat.div_lt_iff_lt_mul hk).mpr hj
  have hiter : T^[j] = T^[j % k] ∘ (T^[k])^[j / k] := by
    rw [← Function.iterate_mul, ← Function.iterate_add, Nat.mod_add_div]
  rw [hiter, Set.image_comp]
  refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (half_pos hδ).le ?_)
    (half_lt_self hδ)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hbd := isCompact_univ.isBounded.subset (Set.subset_univ ((T^[k])^[j / k] '' s))
  have hxy := (Metric.dist_le_diam_of_mem hbd hx hy).trans_lt (hadm s hs _ hq)
  exact (dist_le_pi_dist (F x) (F y) ⟨j % k, Nat.mod_lt j hk⟩).trans (hmesh hxy).le

/-- Sampling every k steps increases the rate per observed step by at least k. -/
theorem tick_lower {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
    (hT : Continuous T) {k : ℕ} (hk : 0 < k) :
    (k : ℝ≥0∞) * mdim T ≤ mdim (T^[k]) := by
  rw [mdim, ENNReal.mul_iSup]
  refine iSup_le fun δ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hδ => ?_
  obtain ⟨η, hη, horder⟩ := tick_lower_order hT hk hδ
  refine le_trans ?_ (mdimAt_le_mdim (T^[k]) hη)
  refine le_iInf₂ fun n hn => ?_
  have hnk : 1 ≤ n * k := Nat.mul_pos hn hk
  have hn' : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hnk' : ((n * k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnk)
  apply (ENNReal.le_div_iff_mul_le (.inl hn') (.inl (ENNReal.natCast_ne_top n))).mpr
  rw [mul_comm (k : ℝ≥0∞), mul_assoc, mul_comm (k : ℝ≥0∞), ← Nat.cast_mul]
  exact ((ENNReal.le_div_iff_mul_le (.inl hnk') (.inl (ENNReal.natCast_ne_top _))).mp
    (mdimAt_le_div T δ hnk)).trans (Nat.cast_le.mpr (horder n))

end Unification.ChannelBound

#print axioms Unification.ChannelBound.tick_lower_order
#print axioms Unification.ChannelBound.tick_lower
