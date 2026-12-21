import Whole.RecordMatch
import OmegaBridge.Discharge

/-!
# Matrix sides in the resolved three-dimensional vertex

In the companion toolchain the rank definitions agree by reduction.
The log-exponent theorem uses real linear maps of arbitrary support.
It assumes a K41 cutoff and gives no rule for selecting physical encoders.
-/

namespace OmegaBridge
open Filter Topology

theorem record_rank_agrees (n : ℕ) :
    Whole.recordMatrixRank n = Discharge.recordMatrixRank n := rfl

/-- A logarithmic exponent, with no additional hypothesis on matrix rank. -/
theorem resolved_side_exponent (c : ℝ) (hc : 0 < c) :
    Tendsto (fun R => Real.log (Whole.maximalRecordSide (Whole.k41Cutoff c R)) / Real.log R)
      atTop (𝓝 1) := by
  apply Whole.record_side_nine_fourths c hc
  simpa only [record_rank_agrees] using Discharge.tendsto_log_recordMatrixRank_div_log

end OmegaBridge

#print axioms OmegaBridge.record_rank_agrees
#print axioms OmegaBridge.resolved_side_exponent
