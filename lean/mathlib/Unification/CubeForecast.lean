import Unification.CubeRecord

/-!
# Forecast ambiguity on the full two-sided cube shift

A complete past can be continued by any prescribed future. More strongly,
changing a single sufficiently distant entry leaves any finite prefix of
the shifted states arbitrarily close in the compatible product metric.
The two states remain distinct and evolve deterministically.
-/

namespace Unification.ChannelBound

open Filter Topology

/-- Every past through N allows any specified sequence of later symbols. -/
theorem cube_future_freedom {d : ℕ} (x : CubeRecord d) (N : ℤ) (z : CubeRecord d) :
    ∃ y : CubeRecord d, (∀ t : ℤ, t ≤ N → y t = x t) ∧
      (∀ t : ℤ, 0 < t → y (N+t) = z t) := by
  refine ⟨fun s => if s ≤ N then x s else z (s - N), fun t ht => ite_eq_left ht, ?_⟩
  intro t ht
  simp only [ite_eq_right (show ¬N + t ≤ N by omega), add_sub_cancel_left]

/-- For every reference past, two continuations can agree with that past
and remain close throughout a finite horizon, then differ by one at a
chosen channel. The time of the edited entry may depend on the tolerance. -/
theorem cube_late_flip {d : ℕ} (i : Fin d) (x : CubeRecord d) (δ : ℝ)
    (hδ : 0 < δ) (N : ℕ) :
    ∃ y z : CubeRecord d,
      (∀ t : ℤ, t ≤ (N : ℤ) → y t = x t ∧ z t = x t) ∧
      (∀ j ≤ N, @dist _ (cubeMetric d).toDist ((cubeShift d)^[j] y)
        ((cubeShift d)^[j] z) < δ) ∧
      ∃ t : ℕ, N < t ∧ (y t i : ℝ) = 0 ∧ (z t i : ℝ) = 1 := by
  let _ : MetricSpace (CubeRecord d) := cubeMetric d
  let edit (v : Set.Icc (0 : ℝ) 1) (t : ℕ) : CubeRecord d :=
    fun s j => if s = (t : ℤ) ∧ j = i then v else x s j
  have lim (v : Set.Icc (0 : ℝ) 1) : Tendsto (edit v) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun s => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop s.toNat] with t ht
    funext j
    simp [edit, show s ≠ (t : ℤ) by omega]
  let lo : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let hi : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have close : ∀ᶠ t : ℕ in atTop, ∀ j : Fin (N + 1),
      dist ((cubeShift d)^[j.val] (edit lo t)) ((cubeShift d)^[j.val] (edit hi t)) < δ := by
    refine eventually_all.mpr fun j => ?_
    have h := ((cubeShift_continuous d).iterate j.val).continuousAt (x := x) |>.tendsto
    exact ((h.comp (lim lo)).dist (h.comp (lim hi))).eventually_lt_const
      (by simpa using hδ)
  obtain ⟨t, ht, hc⟩ := ((eventually_gt_atTop N).and close).exists
  refine ⟨edit lo t, edit hi t, ?_, fun j hj => hc ⟨j, Nat.lt_succ_of_le hj⟩,
    t, ht, ?_, ?_⟩
  · intro s hs
    have hne : s ≠ (t : ℤ) := by omega
    simp [edit, hne]
  · simp [edit, lo]
  · simp [edit, hi]

end Unification.ChannelBound

#print axioms Unification.ChannelBound.cube_future_freedom
#print axioms Unification.ChannelBound.cube_late_flip
