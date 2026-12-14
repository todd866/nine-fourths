import Unification.HilbertHydrodynamics.ContinuousEscape
import Unification.HilbertHydrodynamics.ContinuousEvolution
import Unification.HilbertHydrodynamics.LadderFlow

/-!
# A difference between finite ticks and continuous time

A positive fundamental immediately feeds every higher mode of a
nonnegative state. The exact two-layer gate has finite propagation.
Thus even on a single unit pulse it cannot agree with the simultaneous
solution at any positive time.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Set Unification.BitFromIt.FiniteLifts

def amplifier (x : ℝ → l2) (i : ℕ) (t : ℝ) :=
  Real.exp (∫ s in (0:ℝ)..t, x s (i+1))

theorem amplified_deriv {x : ℝ → l2} (hx : Evolves x) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => amplifier x i s * x s i)
      (amplifier x i t * incoming (x t) (x t) i) t := by
  have c : Continuous (fun s => x s (i+1)) :=
    continuous_iff_continuousAt.mpr fun s => (entry_deriv hx (i+1) s).continuousAt
  have d : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, x s (i+1)) (x t (i+1)) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  refine (d.exp.mul (entry_deriv hx i t)).congr_deriv ?_
  unfold amplifier
  ring

theorem instant_transfer {x : ℝ → l2} (hx : Evolves x)
    (ha : ∀ i, 0 ≤ x 0 i) (h0 : 0 < x 0 0) (i : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < x t i := by
  have hp (j : ℕ) (s : ℝ) : 0 < amplifier x j s := Real.exp_pos _
  induction i generalizing t with
  | zero =>
    have d (s : ℝ) : HasDerivAt (fun r => amplifier x 0 r * x r 0) 0 s := by
      simpa only [incoming, mul_zero] using amplified_deriv hx 0 s
    have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    exact pos_of_mul_pos_right (eq.symm ▸ mul_pos (hp 0 0) h0) (hp 0 t).le
  | succ j ih =>
    have hm : StrictMonoOn (fun s => amplifier x (j+1) s * x s (j+1)) (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun s _ => (amplified_deriv hx _ s).continuousAt.continuousWithinAt
      intro s hs
      rw [interior_Ici, mem_Ioi] at hs
      rw [(amplified_deriv hx _ s).deriv, incoming]
      exact mul_pos (hp _ _) (mul_pos (ih hs) (ih hs))
    have rise := hm self_mem_Ici (mem_Ici.mpr ht.le) ht
    exact pos_of_mul_pos_right
      ((mul_nonneg (hp (j+1) 0).le (ha _)).trans_lt rise) (hp _ t).le

theorem tick_third : hilbertCycle (stdBasis 0) 3 = 0 := by
  have h := congrArg Prod.snd (congrFun (cycle_pairs (stdBasis 0)) 1)
  change hilbertCycle (stdBasis 0) 3 = lower (upper (stdBasis 0 2) (stdBasis 0 3))
    (lower (stdBasis 0 4) (stdBasis 0 5)) at h
  simpa [lower, upper] using h

theorem tick_ne_stream {t : ℝ} (ht : 0 < t) :
    hilbertCycle (stdBasis 0) ≠ stream (stdBasis 0) t := by
  intro he
  have hp := instant_transfer (stream_evolves (stdBasis 0))
    (by rw [stream_zero]; intro i; simp only [stdBasis_apply]; split <;> norm_num)
    (by simp [stream_zero]) 3 ht
  rw [← he, tick_third] at hp
  exact lt_irrefl _ hp

/-- Negate the higher harmonics while keeping the fundamental fixed. -/
def reversePhase (u : l2) : l2 := (2 * u 0) • stdBasis 0 - u

theorem reverse_zero (u : l2) : reversePhase u 0 = u 0 := by
  simp only [reversePhase, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, stdBasis_apply_self]
  ring

theorem reverse_higher (u : l2) (j : ℕ) : reversePhase u (j+1) = -u (j+1) := by
  simp only [reversePhase, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, stdBasis_apply, Nat.succ_ne_zero, ite_false, mul_zero, zero_sub]

theorem reverse_velocity (u : l2) : velocity (reversePhase u) = -reversePhase (velocity u) := by
  apply lp.ext
  funext i
  cases i with
  | zero =>
    rw [lp.coeFn_neg, Pi.neg_apply, reverse_zero, velocity, exchange_apply,
      reverse_zero, reverse_higher, velocity, exchange_apply, incoming, incoming]
    ring
  | succ j =>
    rw [lp.coeFn_neg, Pi.neg_apply, reverse_higher, neg_neg, velocity, exchange_apply,
      reverse_higher, reverse_higher, velocity, exchange_apply, incoming, incoming]
    cases j with
    | zero => rw [reverse_zero]; ring
    | succ j => rw [reverse_higher]; ring

theorem reverse_stream (u : l2) (t : ℝ) :
    stream (reversePhase u) t = reversePhase (stream u (-t)) := by
  have rev : Evolves (fun s => reversePhase (stream u (-s))) := by
    intro r
    have hd : HasDerivAt (fun s => reversePhase (stream u s))
        (reversePhase (velocity (stream u (-r)))) (-r) := by
      have d := (stream_evolves u) (-r)
      have p := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0).hasFDerivAt.comp_hasDerivAt (-r) d
      exact ((p.const_mul 2).smul_const (stdBasis 0)).sub d
    rw [reverse_velocity]
    simpa only [Function.comp_def, neg_smul, one_smul] using
      hd.scomp r (hasDerivAt_id' r).neg
  exact congrFun (evolution_unique (stream_evolves (reversePhase u)) rev
    (by simp only [neg_zero, stream_zero])) t

theorem pulse_symmetry (m : ℕ) (t : ℝ) :
    modeCut m (stream (stdBasis 0) (-t)) = modeCut m (stream (stdBasis 0) t) := by
  have he : reversePhase (stdBasis 0) = stdBasis 0 := by
    rw [reversePhase, stdBasis_apply_self, mul_one, two_smul, add_sub_cancel_right]
  have hr := reverse_stream (stdBasis 0) (-t)
  rw [he, neg_neg] at hr
  rw [hr, modeCut, modeCut]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | zero => rw [reverse_zero]
  | succ i => rw [reverse_higher, neg_sq]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.amplified_deriv
#print axioms HilbertSpine.Harmonic.instant_transfer
#print axioms HilbertSpine.Harmonic.tick_third
#print axioms HilbertSpine.Harmonic.tick_ne_stream
#print axioms HilbertSpine.Harmonic.reverse_zero
#print axioms HilbertSpine.Harmonic.reverse_higher
#print axioms HilbertSpine.Harmonic.reverse_velocity
#print axioms HilbertSpine.Harmonic.reverse_stream
#print axioms HilbertSpine.Harmonic.pulse_symmetry
