import Unification.CubeRecord

/-!
# Reversible shifts and changes of coordinates

The cubical shift has a continuous inverse. When at least one real
channel is present, distinct constant sequences can remain arbitrarily
close at every integer time. Thus this homeomorphism fails expansivity.
-/

noncomputable section
namespace Unification.ChannelBound

open MeanDimension

/-- Shift a two-sided record one tick to the left. -/
def cubeHomeomorph (d : ℕ) : CubeRecord d ≃ₜ CubeRecord d where
  toFun := cubeShift d
  invFun x j := x (j - 1)
  left_inv x := by funext j; simp [cubeShift]
  right_inv x := by funext j; simp [cubeShift]
  continuous_toFun := cubeShift_continuous d
  continuous_invFun := continuous_pi fun j => continuous_apply (j - 1)

theorem cubeHomeomorph_apply (d : ℕ) (x : CubeRecord d) :
    cubeHomeomorph d x = cubeShift d x := rfl

/-- Transporting a homeomorphism to a new compact metric space by a
change of coordinates preserves its mean dimension. -/
theorem conjugate_rate {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] (T : X ≃ₜ X) (e : X ≃ₜ Y) :
    mdim ((e.symm.trans T).trans e : Y → Y) = mdim (T : X → X) := by
  apply mdim_eq_of_homeomorph ((e.symm.trans T).trans e).continuous T.continuous e.symm
  funext y
  simp only [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

/-- No positive distance separates every distinct pair of records at
some integer iterate. For zero channels the record space is a singleton. -/
theorem cube_not_expansive {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    let _ : MetricSpace (CubeRecord d) := cubeMetric d
    ∃ x y : CubeRecord d, x ≠ y ∧ ∀ j : ℤ,
      dist ((cubeHomeomorph d ^ j) x) ((cubeHomeomorph d ^ j) y) < ε := by
  let _ : MetricSpace (CubeRecord d) := cubeMetric d
  let C : Set.Icc (0 : ℝ) 1 → CubeRecord d := fun u _ _ => u
  have hc : Continuous C := continuous_pi fun _ => continuous_pi fun _ => continuous_id
  have hpow (u : Set.Icc (0 : ℝ) 1) (n : ℕ) : (cubeHomeomorph d ^ n) (C u) = C u := by
    induction n with
    | zero => rw [pow_zero, Homeomorph.one_apply]
    | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih]; rfl
  have hz (u : Set.Icc (0 : ℝ) 1) (j : ℤ) : (cubeHomeomorph d ^ j) (C u) = C u := by
    cases j with
    | ofNat n => exact (zpow_natCast (cubeHomeomorph d) n) ▸ hpow u n
    | negSucc n =>
      rw [zpow_negSucc, Homeomorph.inv_apply]
      exact (cubeHomeomorph d ^ (n + 1)).symm_apply_eq.mpr (hpow u (n + 1)).symm
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := z)) ε hε
  let t := min (δ / 2) 1
  have ht : 0 < t := lt_min (half_pos hδ) zero_lt_one
  let u : Set.Icc (0 : ℝ) 1 := ⟨t, ht.le, min_le_right _ _⟩
  refine ⟨C u, C z, ?_, ?_⟩
  · intro he
    have hu : u = z := congrFun (congrFun he 0) ⟨0, hd⟩
    exact ht.ne' (congrArg Subtype.val hu)
  · intro j
    rw [hz, hz]
    apply hclose
    change dist t (0 : ℝ) < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)

end Unification.ChannelBound

#print axioms Unification.ChannelBound.cubeHomeomorph_apply
#print axioms Unification.ChannelBound.conjugate_rate
#print axioms Unification.ChannelBound.cube_not_expansive
