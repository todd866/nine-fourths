import Unification.HilbertHydrodynamics.BoundedEvolution
import Unification.HilbertHydrodynamics.RadialControl

/-!
# A complete flow for the unmodified quadratic equation

The bounded auxiliary solution stays on its initial sphere, so a single
constant change of time recovers the original equation on the whole line.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts
open scoped RealInnerProductSpace

theorem global_transfer (u : l2) : ∃ x : ℝ → l2, x 0 = u ∧ Evolves x := by
  obtain ⟨y, h0, hy⟩ := bounded_evolution slowField 8 2 slow_lipschitz
    (fun z => by simpa using slow_norm z) u
  have hn (s : ℝ) : ‖y s‖ = ‖u‖ := by
    rw [tangent_norm (f := slowField) _ hy s, h0]
    intro z
    rw [slow_factor, real_inner_smul_right, velocity_tangent, mul_zero]
  let c := (1 + ‖u‖) ^ 2
  refine ⟨fun t => y (c * t), by simpa using h0, ?_⟩
  intro t
  have ht : HasDerivAt (fun r : ℝ => c * r) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  refine ((hy (c*t)).scomp t ht).congr_deriv ?_
  have hp : 0 < 1 + ‖u‖ := by positivity
  rw [slow_factor, hn, smul_smul, inv_pow, show c = (1 + ‖u‖) ^ 2 from rfl,
    mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), one_smul]

def stream (u : l2) : ℝ → l2 := (global_transfer u).choose

theorem stream_zero (u : l2) : stream u 0 = u := (global_transfer u).choose_spec.1

theorem stream_evolves (u : l2) : Evolves (stream u) := (global_transfer u).choose_spec.2

theorem stream_norm (u : l2) (t : ℝ) : ‖stream u t‖ = ‖u‖ := by
  rw [evolution_norm (stream_evolves u) t, stream_zero]

theorem stream_add (u : l2) (s t : ℝ) : stream (stream u s) t = stream u (s+t) := by
  have shifted : Evolves (fun r => stream u (s+r)) := by
    intro r
    have d : HasDerivAt (fun w => s+w) 1 r := (hasDerivAt_id' r).const_add s
    simpa only [Function.comp_def, one_smul] using ((stream_evolves u) (s+r)).scomp r d
  exact congrFun (evolution_unique (stream_evolves (stream u s)) shifted
    (by simp only [stream_zero, add_zero])) t

def simultaneous (t : ℝ) : l2 ≃ l2 where
  toFun u := stream u t
  invFun u := stream u (-t)
  left_inv u := by simp only [stream_add, add_neg_cancel, stream_zero]
  right_inv u := by simp only [stream_add, neg_add_cancel, stream_zero]

theorem stream_scale (u : l2) (c t : ℝ) : stream (c • u) t = c • stream u (c*t) := by
  have scaled : Evolves (fun r => c • stream u (c*r)) := by
    intro r
    have d : HasDerivAt (fun w => c*w) c r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul c
    refine ((((stream_evolves u) (c*r)).scomp r d).const_smul c).congr_deriv ?_
    rw [velocity_scale, sq, smul_smul]
  exact congrFun (evolution_unique (stream_evolves (c • u)) scaled
    (by simp only [stream_zero, mul_zero])) t

theorem stream_mirror (u : l2) (t : ℝ) : stream (-u) t = -stream u (-t) := by
  simpa using stream_scale u (-1) t

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.global_transfer
#print axioms HilbertSpine.Harmonic.stream_zero
#print axioms HilbertSpine.Harmonic.stream_evolves
#print axioms HilbertSpine.Harmonic.stream_norm
#print axioms HilbertSpine.Harmonic.stream_add
#print axioms HilbertSpine.Harmonic.stream_scale
#print axioms HilbertSpine.Harmonic.stream_mirror
