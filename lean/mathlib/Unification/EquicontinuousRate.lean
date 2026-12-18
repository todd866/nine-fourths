import Unification.RateBound
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Separation forced by nonzero mean dimension

Uniform control of all future distances by initial distance gives a
single admissible cover at each scale, independent of the time horizon.
Conversely, a continuous system of nonzero mean dimension admits pairs
that stay arbitrarily close throughout a prescribed finite prefix and
later separate at a fixed scale. The pair can depend on the prefix and
the tolerance. This is a necessary condition for nonzero mean dimension.
-/

namespace Unification.ChannelBound

open MeanDimension
open scoped ENNReal

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}

/-- At every positive scale one finite open cover controls the whole forward orbit. -/
theorem equicontinuous_cover (he : UniformEquicontinuous (fun n : ℕ => T^[n]))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ U : Finset (Set X), IsFiniteOpenCover U ∧ ∀ n : ℕ, IsDynAdmissible T n δ U := by
  obtain ⟨η, hη, hmesh⟩ :=
    Metric.uniformEquicontinuous_iff.mp he (δ / 2) (half_pos hd)
  obtain ⟨U, ho, hu⟩ := exists_dynAdmissible_cover
    (continuous_id : Continuous (id : X → X)) 1 hη
  refine ⟨U, ho, fun n s hs j _ => ?_⟩
  have hdia : Metric.diam s < η := by simpa using hu s hs 0 Nat.zero_lt_one
  refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (half_pos hd).le ?_)
    (half_lt_self hd)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hb := isCompact_univ.isBounded.subset (Set.subset_univ s)
  exact (hmesh x y ((Metric.dist_le_diam_of_mem hb hx hy).trans_lt hdia) j).le

/-- Uniform equicontinuity of the iterates forces zero mean dimension. -/
theorem equicontinuous_zero (he : UniformEquicontinuous (fun n : ℕ => T^[n])) :
    mdim T = 0 := by
  suffices h : mdim T ≤ ((0 : ℕ) : ℝ≥0∞) by
    rw [Nat.cast_zero] at h
    exact le_antisymm h bot_le
  apply rate_le
  intro δ hd
  obtain ⟨U, ho, hu⟩ := equicontinuous_cover he hd
  refine ⟨coverOrd U, fun n => ?_⟩
  rw [Nat.mul_zero, zero_add]
  exact dynOrd_le_coverOrd ho (hu n)

/-- Arbitrarily close initial states can separate at one fixed positive scale. -/
theorem rate_separation (hp : mdim T ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x y : X, dist x y < δ ∧
      ∃ n : ℕ, ε < dist (T^[n] x) (T^[n] y) := by
  have hn : ¬ UniformEquicontinuous (fun n : ℕ => T^[n]) :=
    fun he => hp (equicontinuous_zero he)
  rw [Metric.uniformEquicontinuous_iff] at hn
  push Not at hn
  obtain ⟨ε, hε, h⟩ := hn
  refine ⟨ε / 2, half_pos hε, fun δ hδ => ?_⟩
  obtain ⟨x, y, hxy, n, hn⟩ := h δ hδ
  exact ⟨x, y, hxy, n, (half_lt_self hε).trans_le hn⟩

/-- Even an arbitrarily long finite prefix of close states can precede separation. -/
theorem rate_late_separation (hT : Continuous T) (hp : mdim T ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ x y : X,
      (∀ j ≤ N, dist (T^[j] x) (T^[j] y) < δ) ∧
      ∃ n > N, ε < dist (T^[n] x) (T^[n] y) := by
  obtain ⟨ε, hε, h⟩ := rate_separation hp
  refine ⟨ε, hε, fun δ hδ N => ?_⟩
  let F (x : X) (j : Fin (N + 1)) := T^[j.val] x
  have hF : Continuous F := continuous_pi fun j => hT.iterate j.val
  obtain ⟨η, hη, hmesh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) (min δ ε) (lt_min hδ hε)
  obtain ⟨x, y, hxy, n, hn⟩ := h η hη
  have close (j : ℕ) (hj : j ≤ N) : dist (T^[j] x) (T^[j] y) < min δ ε :=
    (dist_le_pi_dist (F x) (F y) ⟨j, Nat.lt_succ_of_le hj⟩).trans_lt (hmesh hxy)
  refine ⟨x, y, fun j hj => (close j hj).trans_le (min_le_left _ _), n, ?_, hn⟩
  exact lt_of_not_ge fun hle => hn.not_ge ((close n hle).le.trans (min_le_right _ _))

/-- Compact forward-invariant parts of a nonexpansive system have zero rate. -/
theorem compact_nonexpansive_zero {Y : Type} [MetricSpace Y] {S : Y → Y}
    (hs : ∀ x y, dist (S x) (S y) ≤ dist x y) {K : Set Y}
    (hK : IsCompact K) (hi : Set.MapsTo S K K) :
    mdim (hi.restrict S K K) = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply equicontinuous_zero
  rw [Metric.uniformEquicontinuous_iff]
  refine fun ε hε => ⟨ε, hε, fun x y hxy n => ?_⟩
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lt_of_le_of_lt (hs _ _) ih

/-- The ambient isometry can act on a noncompact space such as a Hilbert space. -/
theorem compact_isometry_zero {Y : Type} [MetricSpace Y] {S : Y → Y}
    (hs : Isometry S) {K : Set Y} (hK : IsCompact K) (hi : Set.MapsTo S K K) :
    mdim (hi.restrict S K K) = 0 :=
  compact_nonexpansive_zero (fun x y => (hs.dist_eq x y).le) hK hi

end Unification.ChannelBound

#print axioms Unification.ChannelBound.equicontinuous_cover
#print axioms Unification.ChannelBound.equicontinuous_zero
#print axioms Unification.ChannelBound.rate_separation
#print axioms Unification.ChannelBound.rate_late_separation
#print axioms Unification.ChannelBound.compact_nonexpansive_zero
#print axioms Unification.ChannelBound.compact_isometry_zero
