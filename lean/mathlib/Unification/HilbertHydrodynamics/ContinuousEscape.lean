import Unification.HilbertHydrodynamics.ContinuousFlux

/-!
# No persistent lower mode on the nonnegative sector

If a mode retained squared amplitude at least c, the bounded observable
c times the next amplitude minus the initial norm times the energy through
the current mode would grow at rate at least c². Applying this test one
cut at a time proves escape.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology Unification.BitFromIt.FiniteLifts

theorem entry_bound {x : ℝ → l2} (hx : Evolves x) (i : ℕ) (t : ℝ) :
    x t i ≤ ‖x 0‖ := by
  rw [← evolution_norm hx t]
  exact (le_abs_self _).trans (entry_le _ _)

theorem no_mode_floor {x : ℝ → l2} (hx : Evolves x) (ha : ∀ i, 0 ≤ x 0 i)
    (i : ℕ) {c : ℝ} (hc : 0 < c) (h : ∀ᶠ t in atTop, c ≤ x t i ^ 2) : False := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 0))
  let M := ‖x 0‖
  have hm : 0 ≤ M := norm_nonneg _
  let w := fun t => c * x t (i+1) - M * modeCut (i+1) (x t)
  apply bounded_growth_impossible w (c * M) (c ^ 2) T (pow_pos hc _)
  · intro t _
    exact (sub_le_self _ (mul_nonneg hm (modeCut_nonneg _ _))).trans
      (mul_le_mul_of_nonneg_left (entry_bound hx _ _) hc.le)
  · intro t ht
    obtain ⟨hl,h0⟩ := hT t ht
    have hy := forward_nonneg hx ha h0 (i+1)
    have hz : x t (i+2) ≤ M := entry_bound hx _ _
    have a : c * x t (i+2) ≤ 2 * M * x t i ^ 2 := by
      calc
        _ ≤ c * M := mul_le_mul_of_nonneg_left hz hc.le
        _ ≤ x t i ^ 2 * M := mul_le_mul_of_nonneg_right hl hm
        _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (x t i)) hm]
    refine ⟨_, ((next_deriv hx i t).const_mul c).sub ((cut_flux hx i t).const_mul M), ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hl hc.le, mul_le_mul_of_nonneg_right a hy]

theorem continuous_cut_escape {x : ℝ → l2} (hx : Evolves x)
    (ha : ∀ i, 0 ≤ x 0 i) (m : ℕ) :
    Tendsto (fun t => modeCut m (x t)) atTop (𝓝 0) := by
  induction m with
  | zero => simp only [modeCut_zero]; exact tendsto_const_nhds
  | succ i ih =>
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun t => hb.trans_le (modeCut_nonneg _ _)
    · intro b hb
      have small : ∃ T : ℝ, 0 ≤ T ∧ modeCut (i+1) (x T) < b := by
        by_contra! bad
        apply no_mode_floor hx ha i (half_pos hb)
        filter_upwards [ih.eventually_lt_const (half_pos hb), eventually_ge_atTop 0] with t ht h0
        have he := bad t h0
        rw [modeCut_succ] at he
        linarith only [ht, he]
      obtain ⟨T,hT,hb'⟩ := small
      filter_upwards [eventually_ge_atTop T] with t ht
      exact (cut_decreases hx ha i hT (hT.trans ht) ht).trans_lt hb'

theorem continuous_resolution (u : l2) :
    Tendsto (fun m => modeCut m u) atTop (𝓝 (‖u‖ ^ 2)) :=
  (series_energy u).tendsto_sum_nat

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.entry_bound
#print axioms HilbertSpine.Harmonic.no_mode_floor
#print axioms HilbertSpine.Harmonic.continuous_cut_escape
#print axioms HilbertSpine.Harmonic.continuous_resolution
