import Unification.HilbertHydrodynamics.LadderFlow

/-!
# What vanishes on the same Hilbert orbit

Every fixed finite projection and every inner product against a fixed
test vector vanish along an aligned orbit. The norm stays constant.
The projection size and the elapsed time have different limiting roles.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology Unification.BitFromIt.FiniteLifts
open scoped RealInnerProductSpace

theorem trunc_energy (u : l2) (m : ℕ) :
    ‖finiteTrunc m u‖ ^ 2 = ∑ i ∈ Finset.range m, u i ^ 2 := by
  have h : HasSum (fun i => (finiteTrunc m u i) ^ 2) (‖finiteTrunc m u‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.hasSum_norm (p := 2) (by norm_num) (finiteTrunc m u)
  rw [← h.tsum_eq]
  refine (tsum_eq_sum (s := Finset.range m) ?_).trans ?_
  · intro i hi
    simp [finiteTrunc_apply, show ¬i < m from mt Finset.mem_range.mpr hi]
  · exact Finset.sum_congr rfl (fun i hi => by
      rw [finiteTrunc_apply, ite_eq_left (Finset.mem_range.mp hi)])

theorem paired_trunc (u : l2) (j : ℕ) :
    ‖finiteTrunc (2*j) u‖ ^ 2 = before (pairModes u) j := by
  rw [trunc_energy]
  induction j with
  | zero => simp [before]
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, before_succ]
    rfl

theorem odd_trunc (u : l2) (j : ℕ) :
    ‖finiteTrunc (2*j+1) u‖ ^ 2 = middle (pairModes u) j := by
  rw [trunc_energy, Finset.sum_range_succ, ← trunc_energy, paired_trunc]
  rfl

theorem projection_decay {u : l2} (ha : Aligned (pairModes u)) (m : ℕ) :
    Tendsto (fun n => ‖finiteTrunc m (hilbertCycle^[n] u)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, m = 2*j ∨ m = 2*j+1 := ⟨m/2, by omega⟩
  · simp only [paired_trunc, orbit_pairs]
    exact before_limit (pair_energy u) ha j
  · simp only [odd_trunc, orbit_pairs]
    exact middle_limit (pair_energy u) ha j

theorem recover_energy (u : l2) (n : ℕ) :
    Tendsto (fun m => ‖finiteTrunc m (hilbertCycle^[n] u)‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
  simpa only [orbit_norm] using (tendsto_finiteTrunc (hilbertCycle^[n] u)).norm.pow 2

theorem trunc_test (u v : l2) (m : ℕ) :
    ⟪finiteTrunc m v, u⟫ = ⟪finiteTrunc m v, finiteTrunc m u⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  by_cases h : i < m <;> simp [finiteTrunc_apply, h]

theorem weak_escape {u : l2} (ha : Aligned (pairModes u)) (v : l2) :
    Tendsto (fun n => ⟪v, hilbertCycle^[n] u⟫) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have tail : Tendsto (fun m => ‖v - finiteTrunc m v‖ * ‖u‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v)).sub (tendsto_finiteTrunc v)).norm.mul_const ‖u‖
  obtain ⟨m,hm⟩ := (tail.eventually_lt_const (half_pos hε)).exists
  have small : Tendsto (fun n => ‖finiteTrunc m (hilbertCycle^[n] u)‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (projection_decay ha m).sqrt
  have front : Tendsto (fun n => ‖finiteTrunc m v‖ * ‖finiteTrunc m (hilbertCycle^[n] u)‖)
      atTop (𝓝 0) := by simpa using small.const_mul ‖finiteTrunc m v‖
  filter_upwards [front.eventually_lt_const (half_pos hε)] with n hn
  rw [dist_zero_right]
  calc
    _ = ‖⟪v - finiteTrunc m v, hilbertCycle^[n] u⟫ +
          ⟪finiteTrunc m v, hilbertCycle^[n] u⟫‖ := by rw [inner_sub_left, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by
      rw [trunc_test (hilbertCycle^[n] u) v m]
      have ht := norm_inner_le_norm (𝕜 := ℝ) (v - finiteTrunc m v) (hilbertCycle^[n] u)
      rw [orbit_norm] at ht
      have hf := norm_inner_le_norm (𝕜 := ℝ) (finiteTrunc m v)
        (finiteTrunc m (hilbertCycle^[n] u))
      linarith only [ht,hf,hm,hn]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.trunc_energy
#print axioms HilbertSpine.Harmonic.paired_trunc
#print axioms HilbertSpine.Harmonic.odd_trunc
#print axioms HilbertSpine.Harmonic.projection_decay
#print axioms HilbertSpine.Harmonic.recover_energy
#print axioms HilbertSpine.Harmonic.trunc_test
#print axioms HilbertSpine.Harmonic.weak_escape
