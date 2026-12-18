import Unification.PrimePulseAction

/-!
# Simultaneous exchange in the original Hilbert space

A section of the trajectory is specified by its incoming record and
the time since switching on one matching. Continuity holds jointly
in that record and time, for the strong Hilbert norm. During a pulse,
the state may leave the compact set used for completed ticks.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real

variable {d : ℕ} [NeZero d] (σ : ℝ) (h : 1 < σ) (a : ℝ) (f : ℤ → ℤ)

def component (x : CubeRecord d) (t : ℝ) (n : ℕ) : ℂ :=
  (√(mass σ f x t n) : ℂ) * (frame d a n *
    Complex.exp ((angle (liftPhase x n) (liftPhase x (partner d f n)) t : ℂ) * Complex.I))

theorem component_mass (x : CubeRecord d) (t : ℝ) (n : ℕ) :
    ‖component σ a f x t n‖ ^ 2 = mass σ f x t n := by
  rw [component, norm_mul, norm_mul, frame_unit, Complex.norm_exp_ofReal_mul_I, one_mul,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (mass_nonneg σ f x t n)]

def pulse (x : CubeRecord d) (t : ℝ) : State :=
  ⟨component σ a f x t, by
    apply memℓp_gen
    have hs : Summable (fun n => ‖component σ a f x t n‖ ^ 2) := by
      simp_rw [component_mass]
      exact mass_summable σ f x t h
    simpa using hs⟩

theorem pulse_mass (x : CubeRecord d) (t : ℝ) (n : ℕ) :
    ‖pulse σ h a f x t n‖ ^ 2 = mass σ f x t n :=
  component_mass σ a f x t n

theorem pulse_norm (hf : Function.Involutive f) (x : CubeRecord d) (t : ℝ) :
    ‖pulse σ h a f x t‖ ^ 2 = ∑' n, weight σ n := by
  have hs : HasSum (fun n => ‖pulse σ h a f x t n‖ ^ 2) (‖pulse σ h a f x t‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (pulse σ h a f x t)
  simp_rw [pulse_mass] at hs
  exact hs.tsum_eq.symm.trans (total_mass σ f x t h hf)

theorem pulse_zero (x : CubeRecord d) :
    pulse σ h a f x 0 = encode σ h a x := by
  apply Subtype.ext
  funext n
  change component σ a f x 0 n = (√(weight σ n) : ℂ) * phase a x n
  rw [component, mass, action_zero, angle_zero, exp_lift]

theorem pulse_pi (x : CubeRecord d) :
    pulse σ h a f x π = encode σ h a (reindex f x) := by
  apply Subtype.ext
  funext n
  change component σ a f x π n = (√(weight σ n) : ℂ) * phase a (reindex f x) n
  rw [component, mass, action_pi, angle_pi, ← lift_reindex, exp_lift]

theorem component_continuous (d : ℕ) [NeZero d] (n : ℕ) :
    Continuous (fun y : CubeRecord d × ℝ => component σ a f y.1 y.2 n) := by
  have h₁ : Continuous (fun y : CubeRecord d × ℝ => liftPhase y.1 n) :=
    (lift_continuous d n).comp continuous_fst
  have h₂ : Continuous (fun y : CubeRecord d × ℝ => liftPhase y.1 (partner d f n)) :=
    (lift_continuous d _).comp continuous_fst
  have hm : Continuous (fun y : CubeRecord d × ℝ => mass σ f y.1 y.2 n) :=
    continuous_const.add ((continuous_const.mul (h₁.sub h₂)).mul (Real.continuous_sin.comp continuous_snd))
  have ha : Continuous (fun y : CubeRecord d × ℝ =>
      angle (liftPhase y.1 n) (liftPhase y.1 (partner d f n)) y.2) :=
    ((h₁.add h₂).div_const 2).add (((h₁.sub h₂).mul (Real.continuous_cos.comp continuous_snd)).div_const 2)
  exact (Complex.continuous_ofReal.comp hm.sqrt).mul
    (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ha).mul continuous_const)))

theorem pulse_continuous (d : ℕ) [NeZero d] :
    Continuous (fun y : CubeRecord d × ℝ => pulse σ h a f y.1 y.2) := by
  let P := fun y : CubeRecord d × ℝ => pulse σ h a f y.1 y.2
  have hsq (z : State) : HasSum (fun n => ‖z n‖ ^ 2) (‖z‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) z
  have hbound (y : CubeRecord d × ℝ) (n : ℕ) : ‖P y n‖ ^ 2 ≤ 2 * weight σ n := by
    unfold P
    rw [pulse_mass]
    exact (mass_bounds σ f y.1 y.2 n).2
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have hdist : Continuous (fun y => ‖P y - P w‖ ^ 2) := by
    have heq (y : CubeRecord d × ℝ) : ‖P y - P w‖ ^ 2 = ∑' n, ‖P y n - P w n‖ ^ 2 :=
      (hsq (P y - P w)).tsum_eq.symm
    simp_rw [heq]
    refine continuous_tsum (f := fun n y => ‖P y n - P w n‖ ^ 2)
      (fun n => ((component_continuous σ a f d n).sub continuous_const).norm.pow 2)
      (((weight_summable_iff σ).mpr h).mul_left 8) ?_
    intro n y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (‖P y n‖ + ‖P w n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
      _ ≤ 8 * weight σ n := by
        nlinarith [hbound y n, hbound w n, sq_nonneg (‖P y n‖ - ‖P w n‖)]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), Real.sqrt_zero] using
    hdist.sqrt.continuousAt (x := w) |>.tendsto

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.component_mass
#print axioms Unification.PrimeTransport.Exchange.pulse_mass
#print axioms Unification.PrimeTransport.Exchange.pulse_norm
#print axioms Unification.PrimeTransport.Exchange.pulse_zero
#print axioms Unification.PrimeTransport.Exchange.pulse_pi
#print axioms Unification.PrimeTransport.Exchange.component_continuous
#print axioms Unification.PrimeTransport.Exchange.pulse_continuous
