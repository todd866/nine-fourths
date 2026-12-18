import Unification.HilbertHydrodynamics.RadialControl

noncomputable section
namespace HilbertSpine.Harmonic

open Unification.BitFromIt.FiniteLifts
open Set
open scoped RealInnerProductSpace

/-- A second-order Taylor remainder bound for the continuous quadratic flow.

The estimate is stated on an arbitrary nonnegative increment.  Conservation
of the radius gives the uniform bound needed for both the first displacement
and the Lipschitz variation of the velocity.
-/
theorem flow_estimate {x : ℝ → l2} (hx : Evolves x) {R : ℝ}
    (hR : ‖x 0‖ ≤ R) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ‖x (t+h) - x t - h • velocity (x t)‖ ≤ 8 * h ^ 2 * R ^ 3 := by
  have hn (s : ℝ) : ‖x s‖ ≤ R :=
    (evolution_norm hx s).le.trans hR
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  have hdisp (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      ‖x s - x t‖ ≤ 2 * R ^ 2 * (s-t) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (a := t) (b := t+h) (C := 2 * R ^ 2)
      (f := x) (f' := fun r => velocity (x r)) ?_ ?_ s hs
    · intro r hr
      exact (hx r).hasDerivWithinAt
    · intro r hr
      have hv := exchange_bound (x r) (x r)
      rw [evolution_norm hx r] at hv
      have hsq : ‖x 0‖ * ‖x 0‖ ≤ R ^ 2 := by
        nlinarith [hn 0, norm_nonneg (x 0)]
      calc
        ‖exchange (x r) (x r)‖ ≤ 2 * (‖x 0‖ * ‖x 0‖) := hv
        _ ≤ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 2 * R ^ 2 := rfl
  let g : ℝ → l2 := fun s => x s - x t - (s-t) • velocity (x t)
  have hg (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      HasDerivWithinAt g (velocity (x s) - velocity (x t))
        (Icc t (t+h)) s := by
    have hd : HasDerivAt (fun r : ℝ => (r-t) • velocity (x t))
        (velocity (x t)) s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).sub_const t).smul_const (velocity (x t))
    change HasDerivWithinAt ((fun r => x r - x t) -
      (fun r : ℝ => (r-t) • velocity (x t)))
      (velocity (x s) - velocity (x t)) (Icc t (t+h)) s
    exact (((hx s).sub_const (x t)).sub hd).hasDerivWithinAt
  have hbound (s : ℝ) (hs : s ∈ Ico t (t+h)) :
      ‖velocity (x s) - velocity (x t)‖ ≤ 8 * R ^ 3 * h := by
    have hv := velocity_bound (x s) (x t)
    have hd := hdisp s (Ico_subset_Icc_self hs)
    rw [evolution_norm hx s, evolution_norm hx t] at hv
    have hsum : ‖x 0‖ + ‖x 0‖ ≤ 2*R := by nlinarith [hn 0]
    calc
      ‖velocity (x s) - velocity (x t)‖
          ≤ 2 * (‖x 0‖ + ‖x 0‖) * ‖x s - x t‖ := hv
      _ ≤ 2 * (2*R) * (2*R^2*(s-t)) := by
        gcongr
      _ = 8 * R^3 * (s-t) := by ring
      _ ≤ 8 * R^3 * h := by
        gcongr
        linarith [hs.2]
  have hg' := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := t) (b := t+h) hg hbound
  have hq : ‖x (t+h) - x t - h • velocity (x t)‖ ≤
      8 * R ^ 3 * h * h := by
    simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, smul_eq_mul] using
      hg' (t+h) ⟨le_add_of_nonneg_right hh, by linarith [hh]⟩
  exact hq.trans_eq (by ring)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.flow_estimate
