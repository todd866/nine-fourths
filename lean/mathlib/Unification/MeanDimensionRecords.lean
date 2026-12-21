import Unification.PrimeMeanDimension
import Unification.CubeRecord
import Unification.FibrePartition
import Unification.TickUpper
import Unification.TickLower

/-!
# Dimension and the rate of a continuous record

This entry gathers the countable-fibre obstruction, comparison under
a factor map, the finite-resolution window test, and the fixed prime
orbit. Grouping k ticks into a single step rescales the dimension per
step. No comparison with continuous-time suspension is assumed.
-/

namespace Unification.ChannelBound

open MeanDimension
open scoped ENNReal

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}

theorem tick_rate (hT : Continuous T) {k : ℕ} (hk : 0 < k) :
    mdim (T^[k]) = (k : ℝ≥0∞) * mdim T :=
  le_antisymm (tick_upper hT hk) (tick_lower hT hk)

/-- With d channels sampled every k original ticks, the rate obstruction
uses d per block of k ticks. No bound on the size of a countable fibre
is required, and no existence claim is made at equality. -/
theorem sampled_record_bound {d k : ℕ} (hT : Continuous T) (hk : 0 < k)
    {R : ℤ → X → Fin d → ℝ} (hR : ∀ j, Continuous (R j))
    (he : ∀ j x, R j (T^[k] x) = R (j+1) x)
    (hc : ∀ x, {y | ∀ j, R j x = R j y}.Countable) :
    (k : ℝ≥0∞) * mdim T ≤ d := by
  rw [← tick_rate hT hk]
  exact countable_record_bound (hT.iterate k) hR he hc

theorem sampled_uncountable {d k : ℕ} (hT : Continuous T) (hk : 0 < k)
    {R : ℤ → X → Fin d → ℝ} (hR : ∀ j, Continuous (R j))
    (he : ∀ j x, R j (T^[k] x) = R (j+1) x) (hl : (d : ℝ≥0∞) < k * mdim T) :
    ∃ x, ¬ {y | ∀ j, R j x = R j y}.Countable := by
  by_contra! hc
  exact hl.not_ge (sampled_record_bound hT hk hR he hc)

end Unification.ChannelBound

#print axioms Unification.ChannelBound.tick_rate
#print axioms Unification.ChannelBound.sampled_record_bound
#print axioms Unification.ChannelBound.sampled_uncountable
