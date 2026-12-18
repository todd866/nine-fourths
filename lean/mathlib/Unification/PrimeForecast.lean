import Unification.PrimeTransport
import Unification.CubeForecast

/-!
# Forecast ambiguity for the prime transport detector

On the prescribed transport carrier, the chart gives exactly the
two-sided history of the detector. For every reference state, a pair
can match that past and remain close in Hilbert norm through a chosen
horizon, yet yield opposite endpoint readings at a later tick. Each
member of the pair follows its own deterministic reversible trajectory.
-/

noncomputable section
namespace Unification.PrimeTransport

open ChannelBound

variable (σ : ℝ) (h : 1 < σ) (a : ℝ) {d : ℕ} [NeZero d]

/-- Real channel readings indexed by all integer times. -/
def history (z : ↥(carrier σ h a d)) (j : ℤ) (i : Fin d) : ℝ :=
  ((chart σ h a d).symm z j i).val

theorem history_chart (x : CubeRecord d) (j : ℤ) :
    history σ h a (chart σ h a d x) j = fun i => (x j i).val := by
  funext i
  simp only [history, Homeomorph.symm_apply_apply]

theorem history_zero (z : ↥(carrier σ h a d)) :
    history σ h a z 0 = detector σ h a z := by
  obtain ⟨x, rfl⟩ := (chart σ h a d).surjective z
  rw [history_chart]
  exact funext fun i => (detector_chart σ h a x i).symm

theorem history_step (j : ℤ) (z : ↥(carrier σ h a d)) :
    history σ h a (step σ h a d z) j = history σ h a z (j + 1) := by
  obtain ⟨x, rfl⟩ := (chart σ h a d).surjective z
  rw [step_chart, history_chart, history_chart]
  rfl

theorem detector_iterate (z : ↥(carrier σ h a d)) (n : ℕ) :
    detector σ h a ((step σ h a d)^[n] z) = history σ h a z (n : ℤ) := by
  simpa only [zero_add, history_zero] using
    reading_iterate (R := fun j w => history σ h a w j) (T := step σ h a d)
      (history_step σ h a) 0 n z

/-- Negative times are the actual readings along the inverse dynamics. -/
theorem detector_inverse_iterate (z : ↥(carrier σ h a d)) (n : ℕ) :
    detector σ h a (((step σ h a d).symm)^[n] z) = history σ h a z (-(n : ℤ)) := by
  have hi : Function.LeftInverse (step σ h a d) (step σ h a d).symm :=
    (step σ h a d).apply_symm_apply
  have he := reading_iterate (R := fun j w => history σ h a w j) (T := step σ h a d)
    (history_step σ h a) (-(n : ℤ)) n (((step σ h a d).symm)^[n] z)
  rw [hi.iterate n z, neg_add_cancel, history_zero] at he
  exact he.symm

/-- Exact agreement on all past channels and arbitrarily close carrier
states through N are compatible with a unit detector gap later. -/
theorem prime_late_flip (z : ↥(carrier σ h a d)) (i : Fin d) (δ : ℝ)
    (hδ : 0 < δ) (N : ℕ) :
    ∃ u v : ↥(carrier σ h a d),
      (∀ t : ℤ, t ≤ (N : ℤ) → history σ h a u t = history σ h a z t ∧
        history σ h a v t = history σ h a z t) ∧
      (∀ j ≤ N, dist ((step σ h a d)^[j] u) ((step σ h a d)^[j] v) < δ) ∧
      ∃ t : ℕ, N < t ∧ detector σ h a ((step σ h a d)^[t] u) i = 0 ∧
        detector σ h a ((step σ h a d)^[t] v) i = 1 := by
  let _ : MetricSpace (CubeRecord d) := cubeMetric d
  let _ : UniformSpace (CubeRecord d) := (cubeMetric d).toUniformSpace
  obtain ⟨x, rfl⟩ := (chart σ h a d).surjective z
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (chart σ h a d).continuous) δ hδ
  obtain ⟨y, w, hpast, hnear, t, ht, hy, hw⟩ := cube_late_flip i x η hη N
  refine ⟨chart σ h a d y, chart σ h a d w, ?_, ?_, t, ht, ?_⟩
  · intro s hs
    obtain ⟨he, hf⟩ := hpast s hs
    simp only [history_chart, he, hf, and_self]
  · intro j hj
    rw [step_iterate, step_iterate]
    exact hu (hnear j hj)
  · rw [detector_iterate, detector_iterate, history_chart, history_chart]
    exact ⟨hy, hw⟩

end Unification.PrimeTransport

#print axioms Unification.PrimeTransport.history_chart
#print axioms Unification.PrimeTransport.history_zero
#print axioms Unification.PrimeTransport.history_step
#print axioms Unification.PrimeTransport.detector_iterate
#print axioms Unification.PrimeTransport.detector_inverse_iterate
#print axioms Unification.PrimeTransport.prime_late_flip
