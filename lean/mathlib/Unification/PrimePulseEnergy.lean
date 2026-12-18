import Unification.PrimePulseDetector

/-!
# A varying detector reading has an exact bare-energy signature

Look at the two prime slots active at the origin during the second pulse.
Their actions sum to a constant. With the original logarithmic frequency
weights their bare energy departs from baseline at alignment exactly
when the next reading differs from the present one. This calculation
concerns the two ports. It leaves the controller's energy unspecified.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real Primes PrimePhaseCycles

variable {d : ℕ} [NeZero d] (σ : ℝ) (h : 1 < σ) (a : ℝ)

def portEnergy (i : Fin d) (z : State) : ℝ :=
  modeEnergy (slots d (0,i)) * ‖z (slots d (0,i)).val‖ ^ 2 +
  modeEnergy (slots d (-1,i)) * ‖z (slots d (-1,i)).val‖ ^ 2

def gap (i : Fin d) : ℝ :=
  modeEnergy (slots d (0,i)) - modeEnergy (slots d (-1,i))

theorem gap_ne (i : Fin d) : gap i ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have he' := (slots d).injective (modeEnergy_linearIndependent.injective he)
  have : (0 : ℤ) = -1 := congrArg Prod.fst he'
  omega

theorem port_energy_initial (x : CubeRecord d) (i : Fin d) :
    portEnergy i (encode σ h a x) =
      modeEnergy (slots d (0,i)) * weight σ (slots d (0,i)).val +
        modeEnergy (slots d (-1,i)) * weight σ (slots d (-1,i)).val := by
  rw [← pulse_zero σ h a firstPair x, portEnergy, pulse_mass, pulse_mass,
    mass, mass, action_zero, action_zero]

theorem port_energy_during (x : CubeRecord d) (i : Fin d) (s : ℝ) (hs : 0 < s) :
    portEnergy i (cycle σ h a x (π+s)) - portEnergy i (encode σ h a x) =
      gap i * impulse (calibration σ i) (arccos (x 0 i).val) (arccos (x 1 i).val) s := by
  rw [cycle, ite_eq_right (by linarith : ¬π+s ≤ π), add_sub_cancel_left,
    port_energy_initial, portEnergy, pulse_mass, pulse_mass, mass, mass,
    partner_slot, partner_slot, lift_slot, lift_slot, lift_slot, lift_slot]
  have hs₁ : secondPair (-1) = 0 := by norm_num [secondPair]
  have hs₂ : secondPair 0 = -1 := by norm_num [secondPair]
  rw [hs₁, hs₂, stiffness_comm σ (slots d (-1,i)).val (slots d (0,i)).val]
  simp only [reindex, firstPair, neg_neg, neg_zero]
  exact weighted_change _ _ _ _ _ _ _ _

theorem port_energy_reset (x : CubeRecord d) (i : Fin d) :
    portEnergy i (cycle σ h a x (2*π)) = portEnergy i (encode σ h a x) := by
  rw [cycle_end, port_energy_initial, port_energy_initial]

/-- Compare a reading at fixed phase convention with a simultaneous
two-port action measurement, with the two bare frequencies kept distinct. -/
theorem energy_iff_next (z : ↥(carrier σ h a d)) (i : Fin d) :
    portEnergy i (cycle σ h a ((chart σ h a d).symm z) (π+π/2)) = portEnergy i z.val ↔
      detector σ h a z i = detector σ h a (sampled σ h a z) i := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  rw [Homeomorph.symm_apply_apply, detector_chart, next_chart, chart_apply,
    ← sub_eq_zero, port_energy_during σ h a x i (π/2) (by positivity),
    mul_eq_zero, or_iff_right (gap_ne i), impulse, sin_pi_div_two, mul_one,
    mul_eq_zero, or_iff_right (neg_ne_zero.mpr (calibration_pos σ i).ne'), sub_eq_zero]
  exact arccos_inj (by linarith [(x 0 i).property.1]) (x 0 i).property.2
    (by linarith [(x 1 i).property.1]) (x 1 i).property.2

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.gap_ne
#print axioms Unification.PrimeTransport.Exchange.port_energy_initial
#print axioms Unification.PrimeTransport.Exchange.port_energy_during
#print axioms Unification.PrimeTransport.Exchange.port_energy_reset
#print axioms Unification.PrimeTransport.Exchange.energy_iff_next
