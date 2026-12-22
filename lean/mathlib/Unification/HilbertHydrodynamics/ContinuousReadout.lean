import Unification.HilbertHydrodynamics.LadderProjection
import Unification.HilbertHydrodynamics.ContinuousEscape
import Unification.HilbertHydrodynamics.ContinuousEvolution

/-!
# Two ways of passing from individual modes to the Hilbert space

A bounded family with vanishing finite projections converges weakly to
zero. If a family instead converges coordinatewise to a vector of the
same norm, convergence holds in norm. These apply to different limits.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology Unification.BitFromIt.FiniteLifts
open scoped RealInnerProductSpace

theorem test_limit {ι : Type} {l : Filter ι} {x : ι → l2} {C : ℝ} (hb : ∀ t, ‖x t‖ ≤ C)
    (hp : ∀ m, Tendsto (fun t => ‖finiteTrunc m (x t)‖ ^ 2) l (𝓝 0)) (v : l2) :
    Tendsto (fun t => ⟪v, x t⟫) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have tail : Tendsto (fun m => ‖v - finiteTrunc m v‖ * C) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v)).sub (tendsto_finiteTrunc v)).norm.mul_const C
  obtain ⟨m, hm⟩ := (tail.eventually_lt_const (half_pos hε)).exists
  have small : Tendsto (fun t => ‖finiteTrunc m (x t)‖) l (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (hp m).sqrt
  have front : Tendsto (fun t => ‖finiteTrunc m v‖ * ‖finiteTrunc m (x t)‖)
      l (𝓝 0) := by simpa using small.const_mul ‖finiteTrunc m v‖
  filter_upwards [front.eventually_lt_const (half_pos hε)] with t ht
  rw [dist_zero_right]
  calc
    _ = ‖⟪v - finiteTrunc m v, x t⟫ + ⟪finiteTrunc m v, x t⟫‖ := by
      rw [inner_sub_left, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by
      rw [trunc_test (x t) v m]
      have h₁ := (norm_inner_le_norm (𝕜 := ℝ) (v - finiteTrunc m v) (x t)).trans
        (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _))
      have h₂ := norm_inner_le_norm (𝕜 := ℝ) (finiteTrunc m v) (finiteTrunc m (x t))
      linarith only [h₁,h₂,ht,hm]

theorem strong_of_same_norm {x : ℕ → l2} {v : l2} (hn : ∀ n, ‖x n‖ = ‖v‖)
    (h : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (v i))) : Tendsto x atTop (𝓝 v) := by
  have hb (n : ℕ) : ‖x n - v‖ ≤ ‖v‖ + ‖v‖ :=
    (norm_sub_le _ _).trans (by rw [hn])
  have hp (m : ℕ) : Tendsto (fun n => ‖finiteTrunc m (x n - v)‖ ^ 2) atTop (𝓝 0) := by
    simp only [trunc_energy, lp.coeFn_sub, Pi.sub_apply]
    have ht (i : ℕ) (_ : i ∈ Finset.range m) :
        Tendsto (fun n => (x n i - v i) ^ 2) atTop (𝓝 ((v i - v i) ^ 2)) :=
      ((h i).sub_const _).pow 2
    simpa using tendsto_finsetSum _ ht
  have weak := test_limit (x := fun n => x n - v) hb hp v
  have sqdist : Tendsto (fun n => ‖x n - v‖ ^ 2) atTop (𝓝 0) := by
    have he (n : ℕ) : ‖x n - v‖ ^ 2 = -2 * ⟪v, x n - v⟫ := by
      rw [norm_sub_sq_real, hn, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm (x n) v]
      ring
    simp only [he]
    simpa using weak.const_mul (-2)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using sqdist.sqrt

theorem stream_projection {u : l2} (ha : ∀ i, 0 ≤ u i) (m : ℕ) :
    Tendsto (fun t => ‖finiteTrunc m (stream u t)‖ ^ 2) atTop (𝓝 0) := by
  simp only [trunc_energy]
  exact continuous_cut_escape (stream_evolves u) (by rwa [stream_zero]) m

theorem stream_weak {u : l2} (ha : ∀ i, 0 ≤ u i) (v : l2) :
    Tendsto (fun t => ⟪v, stream u t⟫) atTop (𝓝 0) :=
  test_limit (x := stream u) (fun t => (stream_norm u t).le) (stream_projection ha) v

theorem stream_gap {u : l2} (ha : ∀ i, 0 ≤ u i) :
    Tendsto (fun t => dist u (stream u t) ^ 2) atTop (𝓝 (2 * ‖u‖ ^ 2)) := by
  simp only [dist_eq_norm, norm_sub_sq_real, stream_norm]
  have h := ((tendsto_const_nhds (x := ‖u‖ ^ 2)).sub
    ((stream_weak ha u).const_mul 2)).add_const (‖u‖ ^ 2)
  simpa only [mul_zero, sub_zero, two_mul] using h

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.test_limit
#print axioms HilbertSpine.Harmonic.strong_of_same_norm
#print axioms HilbertSpine.Harmonic.stream_projection
#print axioms HilbertSpine.Harmonic.stream_weak
#print axioms HilbertSpine.Harmonic.stream_gap
