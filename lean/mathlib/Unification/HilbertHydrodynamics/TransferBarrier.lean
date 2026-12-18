import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two scalar tests for continuous energy transfer
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Set

theorem remains_nonneg (y z f : ℝ → ℝ) (hz : Continuous z) (hf : ∀ t, 0 ≤ f t)
    (hy : ∀ t, HasDerivAt y (f t - y t * z t) t) (h0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ y t := by
  let a := fun t : ℝ => ∫ s in (0:ℝ)..t, z s
  have ha (u : ℝ) : HasDerivAt a (z u) u :=
    intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable _ _)
      hz.aestronglyMeasurable.stronglyMeasurableAtFilter hz.continuousAt
  have d (u : ℝ) : HasDerivAt (fun w => Real.exp (a w) * y w) (Real.exp (a u) * f u) u :=
    ((ha u).exp.mul (hy u)).congr_deriv (by ring)
  have hmono := monotone_of_hasDerivAt_nonneg d (fun u => mul_nonneg (Real.exp_pos _).le (hf u))
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos (a 0)).le h0).trans (hmono ht)) (Real.exp_pos _)

theorem bounded_growth_impossible (w : ℝ → ℝ) (M c T : ℝ) (hc : 0 < c)
    (hb : ∀ t, 0 ≤ t → w t ≤ M)
    (hd : ∀ t, T ≤ t → ∃ d, HasDerivAt w d t ∧ c ≤ d) : False := by
  let p := fun t => w t - c * t
  have h (t : ℝ) (ht : T ≤ t) : ∃ d, HasDerivAt p d t ∧ 0 ≤ d := by
    obtain ⟨d,hd',hl⟩ := hd t ht
    exact ⟨d - c * 1, hd'.sub ((hasDerivAt_id' t).const_mul c), by linarith⟩
  have hm : MonotoneOn p (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · exact fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,hd',hl⟩ := h t (interior_subset ht)
      rwa [hd'.deriv]
  let a := max T 0
  have h0 : 0 ≤ a := le_max_right _ _
  have ht : T ≤ a := le_max_left _ _
  let b := a + (M - w a) / c + 1
  have hab : a ≤ b := by
    have := div_nonneg (sub_nonneg.mpr (hb _ h0)) hc.le
    unfold b
    linarith
  have hw := hm ht (ht.trans hab) hab
  have he : c * b = c * a + (M - w a) + c := by
    rw [show b = a + (M - w a) / c + 1 from rfl, mul_add, mul_add, mul_div_cancel₀ _ hc.ne',
      mul_one]
  dsimp only [p] at hw
  linarith only [hw, he, hb _ (h0.trans hab), hc]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.remains_nonneg
#print axioms HilbertSpine.Harmonic.bounded_growth_impossible
