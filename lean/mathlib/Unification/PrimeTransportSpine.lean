import Unification.PrimeSamplingRate
import Unification.PrimeForecast
import Unification.EquicontinuousFactor

/-!
# The same Hilbert amplitudes with two different phase laws

A continuous autonomous observation of a fixed compact free orbit cannot
realise the transport system. Its positive rate comes with a loss of
uniform predictive accuracy from the detector history, even though the
complete state determines the full trajectory in both time directions.
-/

noncomputable section
namespace Unification.PrimeTransport

open PrimeOrbitStates ChannelBound MeanDimension
open scoped ENNReal

variable (σ : ℝ) (h : 1 < σ) (a : ℝ) {d : ℕ} [NeZero d]

/-- No continuous observation onto the carrier makes free rotation on a
fixed prime orbit evolve by this transport law. No bound on fibres is used. -/
theorem no_free_factor (x : State) (b : ℝ)
    (f : ↥(orbitHull x) → ↥(carrier σ h a d)) (hf : Continuous f)
    (hs : Function.Surjective f) : ¬ Function.Semiconj f (tick x b) (step σ h a d) := by
  intro he
  let _ : CompactSpace ↥(orbitHull x) := isCompact_iff_compactSpace.mp (orbit_compact x)
  let _ : CompactSpace ↥(carrier σ h a d) := isCompact_iff_compactSpace.mp (carrier_compact σ h a d)
  have ht : UniformEquicontinuous (fun n : ℕ => (tick x b)^[n]) := by
    rw [Metric.uniformEquicontinuous_iff]
    refine fun ε hε => ⟨ε, hε, fun y z hyz n => ?_⟩
    induction n with
    | zero => exact hyz
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (tick_isometry x b).dist_eq]
      exact ih
  have hz := equicontinuous_factor_zero ht hf hs he
  rw [step_rate] at hz
  exact (Nat.cast_ne_zero.mpr (NeZero.ne d)) hz

/-- Any proposed future trace, even one selected using the entire observed
past through N, misses by at least one half somewhere on a compatible state. -/
theorem forecast_error (z : ↥(carrier σ h a d)) (i : Fin d) (N : ℕ) (prediction : ℕ → ℝ) :
    ∃ w : ↥(carrier σ h a d), (∀ t : ℤ, t ≤ (N : ℤ) →
      history σ h a w t = history σ h a z t) ∧
      ∃ t : ℕ, N < t ∧ 1/2 ≤ |prediction t - detector σ h a ((step σ h a d)^[t] w) i| := by
  obtain ⟨u,v,hpast,_,t,ht,h0,h1⟩ := prime_late_flip σ h a z i 1 zero_lt_one N
  by_cases hhigh : 1/2 ≤ prediction t
  · refine ⟨u, fun j hj => (hpast j hj).1, t, ht, ?_⟩
    rw [h0, sub_zero]
    exact hhigh.trans (le_abs_self _)
  · refine ⟨v, fun j hj => (hpast j hj).2, t, ht, ?_⟩
    rw [h1]
    exact le_trans (by linarith : 1/2 ≤ -(prediction t - 1)) (neg_le_abs _)

/-- Norm and individual bin magnitudes can stay fixed at any prescribed
positive integer mean dimension. In contrast, the free orbit has zero rate. -/
theorem same_magnitudes_different_rates (d : ℕ) [NeZero d] :
    mdim (tick (prepared σ h) a) = 0 ∧
    mdim (step σ h a d : ↥(carrier σ h a d) → ↥(carrier σ h a d)) = (d : ℝ≥0∞) ∧
    (∀ z : ↥(carrier σ h a d), ∀ n, ‖z.val n‖ = ‖prepared σ h n‖) ∧
    (∀ z : ↥(carrier σ h a d), ‖(step σ h a d z).val‖ = ‖z.val‖) :=
  ⟨prepared_mdim_zero σ h a, step_rate σ h a d, fixed_magnitude σ h a, step_norm σ h a⟩

end Unification.PrimeTransport

#print axioms Unification.PrimeTransport.no_free_factor
#print axioms Unification.PrimeTransport.forecast_error
#print axioms Unification.PrimeTransport.same_magnitudes_different_rates
