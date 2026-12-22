import Unification.MeanDimension

/-!
# Observing every k-th tick

For an original horizon n, use the least m with n ≤ k m. The m sampled
ticks all fall inside the original horizon. The cover order can only
decrease, while each sampled tick accounts for at most k original ticks.
-/

namespace Unification.ChannelBound

open Unification.MeanDimension
open scoped ENNReal

theorem tick_upper {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
    (hT : Continuous T) {k : ℕ} (hk : 0 < k) :
    mdim (T^[k]) ≤ (k : ℝ≥0∞) * mdim T := by
  refine iSup₂_le fun δ hδ => ?_
  rw [← ENNReal.div_le_iff' (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)]
  refine le_trans ?_ (mdimAt_le_mdim T hδ)
  refine le_iInf₂ fun n hn => ?_
  have hex : ∃ m : ℕ, n ≤ k * m := ⟨n, Nat.le_mul_of_pos_left n hk⟩
  let m := Nat.find hex
  have hnm : n ≤ k * m := Nat.find_spec hex
  have hm : 1 ≤ m := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz), Nat.mul_zero] at hnm
    exact (Nat.not_lt_of_ge hnm) hn
  obtain ⟨U, ho, ha, he⟩ := exists_dynOrd_eq hT n hδ
  have hs : IsDynAdmissible (T^[k]) m δ U := by
    intro s hw j hj
    rw [← Function.iterate_mul]
    exact ha s hw (k * j) (lt_of_not_ge (Nat.find_min hex hj))
  have hbound : dynOrd (T^[k]) m δ ≤ dynOrd T n δ :=
    (dynOrd_le_coverOrd ho hs).trans_eq he
  calc
    mdimAt (T^[k]) δ / k ≤ ((dynOrd (T^[k]) m δ : ℝ≥0∞) / m) / k :=
      ENNReal.div_le_div_right (mdimAt_le_div _ _ hm) _
    _ = (dynOrd (T^[k]) m δ : ℝ≥0∞) / ((m : ℝ≥0∞) * k) := by
      simp only [div_eq_mul_inv, mul_assoc,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top k)) (Or.inl (ENNReal.natCast_ne_top m))]
    _ ≤ (dynOrd T n δ : ℝ≥0∞) / n := by
      apply ENNReal.div_le_div (Nat.cast_le.mpr hbound)
      rw [mul_comm, ← Nat.cast_mul]
      exact Nat.cast_le.mpr hnm

end Unification.ChannelBound

#print axioms Unification.ChannelBound.tick_upper
