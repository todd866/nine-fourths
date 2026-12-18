import Unification.PrimeCarrier
import Unification.CubeCover
import Unification.EquicontinuousRate

/-!
# Reversible phase transport with a prescribed positive rate

Send the normalised phase at the next site through the log-prime
rotation at the receiving site. The gauge turns this rule into a
bilateral shift. Both the transport and the space of independent
initial phases are explicit assumptions of the example.
-/

noncomputable section
namespace Unification.PrimeTransport

open PrimeOrbitStates ChannelBound MeanDimension
open scoped ENNReal

variable (σ : ℝ) (h : 1 < σ) (a : ℝ)

/-- A continuous bijection with continuous inverse on the compact carrier. -/
def step (d : ℕ) [NeZero d] : ↥(carrier σ h a d) ≃ₜ ↥(carrier σ h a d) :=
  ((chart σ h a d).symm.trans (cubeHomeomorph d)).trans (chart σ h a d)

variable {d : ℕ} [NeZero d]

theorem step_chart (x : CubeRecord d) :
    step σ h a d (chart σ h a d x) = chart σ h a d (cubeShift d x) := by
  simp only [step, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, cubeHomeomorph_apply]

theorem step_iterate (x : CubeRecord d) (k : ℕ) :
    (step σ h a d)^[k] (chart σ h a d x) = chart σ h a d ((cubeShift d)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_chart, Function.iterate_succ_apply']

def normal (z : State) (j : ℤ) (i : Fin d) : ℂ :=
  z (slots d (j,i)).val / prepared σ h (slots d (j,i)).val

theorem normal_chart (x : CubeRecord d) (j : ℤ) (i : Fin d) :
    normal σ h (chart σ h a d x).val j i = gauge a j i * turn (x j i) := by
  rw [normal, chart_apply, encode_entry, mul_div_cancel_left₀ _ (prepared_prime_ne_zero σ h _)]

/-- The actual update in the prime coordinates, before undoing the gauge. -/
theorem transport_rule (z : ↥(carrier σ h a d)) (j : ℤ) (i : Fin d) :
    normal σ h (step σ h a d z).val j i =
      rotation a (slots d (j,i)).val * normal σ h z.val (j+1) i := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  rw [step_chart, normal_chart, normal_chart, gauge_step a j i, mul_assoc]
  rfl

theorem fixed_magnitude (z : ↥(carrier σ h a d)) (n : ℕ) :
    ‖z.val n‖ = ‖prepared σ h n‖ := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  exact encode_magnitude σ h a x n

theorem step_magnitude (z : ↥(carrier σ h a d)) (n : ℕ) :
    ‖(step σ h a d z).val n‖ = ‖z.val n‖ :=
  (fixed_magnitude σ h a _ n).trans (fixed_magnitude σ h a z n).symm

theorem step_norm (z : ↥(carrier σ h a d)) : ‖(step σ h a d z).val‖ = ‖z.val‖ :=
  sphere_norm _ _ (step_magnitude σ h a z)

/-- The detector at the origin uses one real quadrature per channel. -/
def detector (z : ↥(carrier σ h a d)) (i : Fin d) : ℝ :=
  (normal σ h z.val 0 i).re

theorem detector_chart (x : CubeRecord d) (i : Fin d) :
    detector σ h a (chart σ h a d x) i = (x 0 i).val := by
  rw [detector, normal_chart, gauge_origin, one_mul, turn_re]

theorem step_rate (d : ℕ) [NeZero d] :
    mdim (step σ h a d : ↥(carrier σ h a d) → ↥(carrier σ h a d)) = (d : ℝ≥0∞) := by
  let _ : MetricSpace (CubeRecord d) := cubeMetric d
  let _ : CompactSpace ↥(carrier σ h a d) := isCompact_iff_compactSpace.mp (carrier_compact σ h a d)
  exact (conjugate_rate (cubeHomeomorph d) (chart σ h a d)).trans (cube_mdim_eq d)

/-- No isometric ambient evolution can implement this step on the carrier. -/
theorem no_isometric_extension (d : ℕ) [NeZero d] (F : State → State) (hF : Isometry F) :
    ¬ ∀ z : ↥(carrier σ h a d), F z.val = (step σ h a d z).val := by
  intro he
  let _ : CompactSpace ↥(carrier σ h a d) := isCompact_iff_compactSpace.mp (carrier_compact σ h a d)
  have hi : Isometry (step σ h a d) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [Subtype.dist_eq, ← he, ← he]
    exact hF.dist_eq _ _
  have h0 := isometry_zero hi
  rw [step_rate] at h0
  exact (Nat.cast_ne_zero.mpr (NeZero.ne d)) h0

end Unification.PrimeTransport

#print axioms Unification.PrimeTransport.step_chart
#print axioms Unification.PrimeTransport.step_iterate
#print axioms Unification.PrimeTransport.normal_chart
#print axioms Unification.PrimeTransport.transport_rule
#print axioms Unification.PrimeTransport.fixed_magnitude
#print axioms Unification.PrimeTransport.step_magnitude
#print axioms Unification.PrimeTransport.step_norm
#print axioms Unification.PrimeTransport.detector_chart
#print axioms Unification.PrimeTransport.step_rate
#print axioms Unification.PrimeTransport.no_isometric_extension
