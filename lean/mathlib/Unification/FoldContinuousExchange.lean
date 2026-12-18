import Unification.FoldOpenOscillator
import Unification.FoldExchange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Synchronising an open common motion by exporting disagreement

Two positions are q+d and q-d. The midpoint q follows the autonomous
oscillator. The difference mode d exchanges amplitude with an incoming
and an outgoing wave. Time reversal exchanges the wave directions.
-/

namespace FoldContinuousExchange
noncomputable section
open Real Filter Topology FoldOpenOscillator

/-- The incoming and outgoing amplitudes refer to the same contact. -/
def Channel (b : ℝ) (d i o : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt d (b*i t - b^2/2*d t) t ∧ o t = b*d t - i t

variable {b : ℝ} {d i o : ℝ → ℝ}

/-- Reversing an entire trajectory interchanges the two ports. -/
theorem reverse (h : Channel b d i o) :
    Channel b (fun t => d (-t)) (fun t => o (-t)) (fun t => i (-t)) := by
  intro t
  obtain ⟨a,c⟩ := h (-t)
  have ht : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  dsimp only
  constructor
  · rw [c, show b*(b*d (-t)-i (-t))-b^2/2*d (-t) =
        (b*i (-t)-b^2/2*d (-t)) * (-1) by ring]
    exact a.comp t ht
  · rw [c]
    ring

theorem flux (h : Channel b d i o) (t : ℝ) :
    HasDerivAt (fun s => d s ^ 2) (i t ^ 2 - o t ^ 2) t := by
  obtain ⟨a,c⟩ := h t
  rw [c]
  convert a.pow 2 using 1
  norm_num
  ring

/-- All lost squared amplitude is accounted for in the waves. -/
theorem balance (h : Channel b d i o) (hi : Continuous i) (s t : ℝ) :
    d t ^ 2 + (∫ r in s..t, o r ^ 2) = d s ^ 2 + ∫ r in s..t, i r ^ 2 := by
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun r => (h r).1.continuousAt
  have ho : Continuous o := by
    rw [show o = fun r => b*d r - i r from funext fun r => (h r).2]
    fun_prop
  have hf : Continuous (fun r => i r ^ 2 - o r ^ 2) := (hi.pow 2).sub (ho.pow 2)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => flux h r) (hf.intervalIntegrable s t)
  have h1 : Continuous (fun r => i r ^ 2) := by fun_prop
  have h2 : Continuous (fun r => o r ^ 2) := by fun_prop
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable s t)
    (h2.intervalIntegrable s t)] at e
  linarith

/-- Silence on the incoming side is a boundary condition. -/
theorem quiet (h : Channel b d 0 o) (t : ℝ) :
    d t = d 0 * Real.exp (-(b^2/2)*t) := by
  let f := fun r => d r * Real.exp (b^2/2*r)
  have hf (r : ℝ) : HasDerivAt f 0 r := by
    have e := (((hasDerivAt_id' r).const_mul (b^2/2)).exp)
    have p := (h r).1.mul e
    simp only [Pi.zero_apply, mul_one] at p
    convert p using 1
    ring
  have eq := is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt)
    (fun r => (hf r).deriv) t 0
  simp only [f, mul_zero, Real.exp_zero, mul_one] at eq
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact eq

theorem release (h : Channel b d 0 o) (t : ℝ) :
    (∫ r in (0:ℝ)..t, o r ^ 2) = d 0 ^ 2 - d t ^ 2 := by
  have e := balance h continuous_zero 0 t
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, add_zero] at e
  linarith

theorem aligns (h : Channel b d 0 o) (hb : b ≠ 0) (x : ℝ → ℝ) :
    Tendsto (fun t => (x t + d t) - (x t - d t)) atTop (𝓝 0) := by
  have rate : 0 < b^2/2 := by positivity
  have lim : Tendsto (fun t : ℝ => Real.exp (-(b^2/2)*t)) atTop (𝓝 0) := by
    simp_rw [neg_mul]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop rate))
  have e (t : ℝ) : x t + d t - (x t - d t) = (2*d 0) * Real.exp (-(b^2/2)*t) := by
    rw [quiet h t]
    ring
  simp_rw [e]
  simpa using lim.const_mul (2*d 0)

/-- Sampling a quiet channel gives exactly the earlier scalar exchange.
The second exchange parameter can be any completing rotation coefficient. -/
theorem sampled (h : Channel b d 0 o) (Δ : ℝ) (n : ℕ) (s : ℝ) :
    d (n*Δ) =
      ((FoldExchange.step (Real.exp (-(b^2/2)*Δ)) s)^[n]
        (FoldExchange.zeroIncoming (d 0))).visible := by
  rw [FoldExchange.zeroIncoming_iterate, quiet h (n*Δ),
    show -(b^2/2)*(n*Δ) = n*(-(b^2/2)*Δ) by ring, Real.exp_nat_mul, mul_comm]

theorem solution (b a : ℝ) :
    Channel b (fun t => a * Real.exp (-(b^2/2)*t)) 0
      (fun t => b * (a * Real.exp (-(b^2/2)*t))) := by
  intro t
  constructor
  · have e := ((((hasDerivAt_id' t).const_mul (-(b^2/2))).exp).const_mul a)
    convert e using 1
    simp only [Pi.zero_apply]
    ring
  · simp

/-- A constant drive can sustain a nonzero mismatch. -/
theorem sustained (b a : ℝ) :
    Channel b (fun _ => a) (fun _ => b*a/2) (fun _ => b*a/2) := by
  intro t
  constructor
  · rw [show b*(b*a/2)-b^2/2*a = 0 by ring]
    exact hasDerivAt_const t a
  · ring

/-- A continuum of permitted onset times shares one mismatch trajectory
and a single bound on the total exported squared amplitude. -/
theorem open_alignment {b : ℝ} (hb : b ≠ 0) (a : ℝ) :
    ∃ d o, Channel b d 0 o ∧ d 0 = a ∧
      (∀ t, (∫ r in (0:ℝ)..t, o r^2) ≤ a^2) ∧
      ∀ τ : ℝ, Motion (fun t => pulse (t-τ)) (fun t => pulseSpeed (t-τ)) ∧
        Tendsto (fun t => (pulse (t-τ) + d t) - (pulse (t-τ) - d t)) atTop (𝓝 0) := by
  let d := fun t => a * Real.exp (-(b^2/2)*t)
  let o := fun t => b * d t
  have chan : Channel b d 0 o := solution b a
  have ha : d 0 = a := by simp [d]
  refine ⟨d, o, chan, ha, fun t => ?_, fun τ => ⟨FoldOpenOscillator.wait τ, aligns chan hb (fun t => pulse (t-τ))⟩⟩
  rw [release chan, ha]
  exact sub_le_self _ (sq_nonneg _)

end
end FoldContinuousExchange
