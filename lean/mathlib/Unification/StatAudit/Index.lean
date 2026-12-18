import Unification.StatAudit.Basic
import Unification.StatAudit.Parity
import Unification.StatAudit.GroupMean
import Unification.StatAudit.Snapshot
import Unification.StatAudit.LinearFit
import Unification.StatAudit.StoppingRule
import Unification.StatAudit.RankOneSample

/-!
# Index of machine-checked statistical blind spots

A structured catalogue inside Lean naming each blind spot proved in `Unification.StatAudit`:
its identifier, the statistic evaluated, the property that statistic cannot decide, the fully
qualified Lean theorem name, and a one-sentence description of the separating witness pair.
-/

namespace Unification.StatAudit

/-- Metadata record describing one machine-checked statistical blind spot. -/
structure BlindSpotEntry where
  /-- Stable identifier matching `audit/statistics/registry.json`. -/
  id : String
  /-- Summary statistic or observable evaluated on the system. -/
  statistic : String
  /-- Property of interest that the statistic provably cannot decide. -/
  cannotDecide : String
  /-- Fully qualified Lean declaration name proving `BlindSpot`. -/
  theoremName : String
  /-- One-sentence summary of the explicit witness pair. -/
  witness : String
deriving Repr, DecidableEq

/-- Complete list of blind spots currently formalized in `Unification.StatAudit`. -/
def blindSpotIndex : List BlindSpotEntry :=
  [ { id := "proper_marginals"
      statistic := "All proper-subset marginals of n fair bits (order below n)"
      cannotDecide := "Joint independence of all n coordinates"
      theoremName := "Unification.StatAudit.parity_blindSpot"
      witness := "For n >= 2, uniform n-bit strings and uniform even-parity strings share every proper-subset marginal, while any n - 1 bits determine the last in the even-parity law." }
  , { id := "group_mean"
      statistic := "Population mean of a real outcome"
      cannotDecide := "Every individual outcome is positive (or all individuals respond in the same direction)"
      theoremName := "Unification.StatAudit.groupMean_blindSpot"
      witness := "For N >= 2, all-ones (+1, ..., +1) and (-1, +3, +1, ..., +1) share population mean +1 while the second includes opposite-signed individual outcomes." }
  , { id := "stationary_snapshot_zero_current"
      statistic := "Stationary state distribution (cross-sectional snapshot) on a finite state space"
      cannotDecide := "Zero stationary probability current around a cycle"
      theoremName := "Unification.StatAudit.snapshot_zeroCurrent_blindSpot"
      witness := "A symmetric 3-state ring (zero current) and a driven 3-state cycle with clockwise rate 2 and counterclockwise rate 1 (cycle current 1) share uniform stationary occupancy (1/3, 1/3, 1/3)." }
  , { id := "stationary_snapshot_direction"
      statistic := "Stationary state distribution (cross-sectional snapshot) on a finite state space"
      cannotDecide := "Direction (sign) of a nonzero stationary cycle current"
      theoremName := "Unification.StatAudit.snapshot_direction_blindSpot"
      witness := "A driven 3-state clockwise cycle (cycle current +1) and its time reversal (cycle current -1) share uniform stationary occupancy (1/3, 1/3, 1/3)." }
  , { id := "linear_correlation"
      statistic := "Product-moment (linear) correlation of two real variables"
      cannotDecide := "Statistical independence of the two variables"
      theoremName := "Unification.StatAudit.linearFit_blindSpot"
      witness := "For X uniform on {-1, 0, 1}, the independent product law and the deterministic parabola Y = X^2 share identical marginals, positive variances, and zero product-moment correlation." }
  , { id := "stopping_rule_pvalue"
      statistic := "Observed success/failure counts and pairwise likelihood ratios (likelihood up to proportionality)"
      cannotDecide := "Whether the frequentist one-sided upper-tail p-value lies below 0.05"
      theoremName := "Unification.StatAudit.stoppingRule_blindSpot"
      witness := "Observing 5 successes and 1 failure under a fair-coin null (1/2) gives proportional likelihoods under fixed-sample (n = 6) and stop-at-first-failure designs, yet p = 7/64 (> 0.05) versus p = 1/32 (< 0.05)." }
  , { id := "rank_one_sample_covariance"
      statistic := "Family of per-sample covariance estimates combining a single-sample outer product with a leave-one-out cohort covariance"
      cannotDecide := "Whether two samples have different underlying covariance matrices"
      theoremName := "Unification.StatAudit.rankOneSample_blindSpot"
      witness := "For N >= 3 samples on {-1, +1}^2, a shared uncorrelated law (off-diagonal covariance 0) and a heterogeneous law where sample 0 has off-diagonal covariance 1/2 both assign positive probability to the exact same realized dataset and therefore yield identical per-sample estimates for every weight." }
  ]

theorem blindSpotIndex_length : blindSpotIndex.length = 7 := rfl

end Unification.StatAudit
