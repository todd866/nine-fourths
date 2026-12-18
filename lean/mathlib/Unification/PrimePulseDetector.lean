import Unification.PrimePulseCycle
import Unification.PrimeExchangeReadout

/-!
# A sensor inside one exchange cycle

The first matching fixes the origin. Halfway through the second matching
the origin has received an action proportional to the difference of two
lifted angles. Together with the current detector reading this determines
the next one. Only the action measurement is allowed to have error here.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real

variable {d : ℕ} [NeZero d] (σ : ℝ) (h : 1 < σ) (a : ℝ)

def calibration (i : Fin d) : ℝ :=
  stiffness σ (slots d (0,i)).val (slots d (-1,i)).val

theorem calibration_pos (i : Fin d) : 0 < calibration σ i :=
  stiffness_pos σ 0 (-1) i

def baseline (i : Fin d) : ℝ := weight σ (slots d (0,i)).val

def observation (z : ↥(carrier σ h a d)) (i : Fin d) : ℝ :=
  ‖cycle σ h a ((chart σ h a d).symm z) (π + π/2) (slots d (0,i)).val‖ ^ 2

def readNext (i : Fin d) (current m : ℝ) : ℝ :=
  decode (baseline σ i) (calibration σ i) (arccos current) m

theorem observation_chart (x : CubeRecord d) (i : Fin d) :
    observation σ h a (chart σ h a d x) i =
      action (baseline σ i) (calibration σ i) (arccos (x 0 i).val) (arccos (x 1 i).val) (π/2) := by
  rw [observation, Homeomorph.symm_apply_apply, cycle,
    ite_eq_right (by linarith [pi_pos] : ¬π + π/2 ≤ π), add_sub_cancel_left,
    pulse_mass, mass, partner_slot, lift_slot, lift_slot]
  simp only [firstPair, secondPair, neg_zero, zero_sub, neg_neg, reindex, baseline, calibration]

theorem next_chart (x : CubeRecord d) (i : Fin d) :
    detector σ h a (sampled σ h a (chart σ h a d x)) i = (x 1 i).val := by
  rw [sampled_eq, step_chart, detector_chart, cubeShift, zero_add]

theorem next_exact (z : ↥(carrier σ h a d)) (i : Fin d) :
    readNext σ i (detector σ h a z i) (observation σ h a z i) =
      detector σ h a (sampled σ h a z) i := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  rw [readNext, observation_chart, detector_chart, next_chart,
    decode_exact _ _ _ _ (calibration_pos σ i),
    cos_arccos (by linarith [(x 1 i).property.1]) (x 1 i).property.2]

theorem next_error (z : ↥(carrier σ h a d)) (i : Fin d) {m ε : ℝ}
    (hm : |m - observation σ h a z i| ≤ ε) :
    |readNext σ i (detector σ h a z i) m - detector σ h a (sampled σ h a z) i| ≤
      ε / calibration σ i := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  rw [observation_chart] at hm
  rw [readNext, detector_chart, next_chart]
  have he := decode_error _ _ _ _ (calibration_pos σ i) hm
  rwa [cos_arccos (by linarith [(x 1 i).property.1]) (x 1 i).property.2] at he

/-- The two neighbouring prepared actions set the noise scale. -/
theorem calibration_threshold (i : Fin d) :
    calibration σ i * π / 4 = min (baseline σ i) (weight σ (slots d (-1,i)).val) / 4 := by
  unfold calibration stiffness baseline
  rw [div_mul_cancel₀ _ pi_pos.ne']

/-- The entire past through time zero can be fixed while prescribing
any one value of the following tick at a specified channel. -/
theorem extend_past (z : ↥(carrier σ h a d)) (i : Fin d) (v : Set.Icc (0 : ℝ) 1) :
    ∃ w : ↥(carrier σ h a d),
      (∀ t : ℤ, t ≤ 0 → history σ h a w t = history σ h a z t) ∧
      detector σ h a (sampled σ h a w) i = v.val ∧
      observation σ h a w i = action (baseline σ i) (calibration σ i)
        (arccos (detector σ h a z i)) (arccos v.val) (π/2) := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  obtain ⟨y,hp,hf⟩ := cube_future_freedom x 0 (fun _ _ => v)
  have hy : y 1 = fun _ => v := by simpa only [zero_add] using hf 1 one_pos
  refine ⟨chart σ h a d y, ?_, ?_, ?_⟩
  · intro t ht
    rw [history_chart, history_chart, hp t ht]
  · rw [next_chart, hy]
  · rw [observation_chart, detector_chart, hp 0 le_rfl, hy]

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.calibration_pos
#print axioms Unification.PrimeTransport.Exchange.observation_chart
#print axioms Unification.PrimeTransport.Exchange.next_chart
#print axioms Unification.PrimeTransport.Exchange.next_exact
#print axioms Unification.PrimeTransport.Exchange.next_error
#print axioms Unification.PrimeTransport.Exchange.calibration_threshold
#print axioms Unification.PrimeTransport.Exchange.extend_past
