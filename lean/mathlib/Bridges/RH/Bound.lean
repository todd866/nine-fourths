import Main
import SchoenfeldRH.Main
import Unification.ShearPrimeRecord

/-! # The prime-record resolution bound from the proved Riemann hypothesis

This entry point combines the Lean 4.35 editions of the RH proof and Schoenfeld's
theorem with the shared resolution calculation in the nine-fourths library.
-/

namespace Unification.PrimeRecordResolution.Verified

open Filter
open scoped Topology

/-- Schoenfeld's sharp explicit error estimate, with RH supplied by the closed theorem. -/
theorem schoenfeld : SchoenfeldBound :=
  SchoenfeldRH.schoenfeldBoundStrict_iff_riemannHypothesis.mpr riemannHypothesis

/-- At every scale satisfying the envelope test, the prime record attains the requested
relative accuracy. The only inputs are the scale, tolerance, and numerical comparisons. -/
theorem resolution {x δ : ℝ} (hx : 73.2 ≤ x) (hδ : 0 < δ)
    (hscale : Real.log x ^ 4 / (8 * Real.pi * δ) ^ 2 ≤ x) :
    |(Chebyshev.psi x - x) / x| < δ :=
  relative_error_lt_of_scale schoenfeld hx hδ hscale

/-- The same bound for the observable extracted from the finite shear multiplicities. -/
theorem shear_resolution {K : ℕ} {x δ : ℝ} (hband : ⌊x⌋₊ ≤ K) (hx : 73.2 ≤ x)
    (hδ : 0 < δ) (hscale : Real.log x ^ 4 / (8 * Real.pi * δ) ^ 2 ≤ x) :
    |(ShearPrimeRecord.record K x - x) / x| < δ :=
  ShearPrimeRecord.relative_error_lt_of_scale schoenfeld hband hx hδ hscale

/-- The relative deviation of the weighted prime-power count tends to zero. -/
theorem relative_error_tendsto :
    Tendsto (fun x : ℝ => (Chebyshev.psi x - x) / x) atTop (𝓝 0) :=
  relative_error_tendsto_zero schoenfeld

end Unification.PrimeRecordResolution.Verified

/-- info: 'Unification.PrimeRecordResolution.Verified.schoenfeld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Unification.PrimeRecordResolution.Verified.schoenfeld
/-- info: 'Unification.PrimeRecordResolution.Verified.resolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Unification.PrimeRecordResolution.Verified.resolution
/-- info: 'Unification.PrimeRecordResolution.Verified.relative_error_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Unification.PrimeRecordResolution.Verified.relative_error_tendsto
/-- info: 'Unification.PrimeRecordResolution.Verified.shear_resolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Unification.PrimeRecordResolution.Verified.shear_resolution
