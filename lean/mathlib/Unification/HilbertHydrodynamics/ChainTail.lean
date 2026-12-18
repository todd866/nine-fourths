import Unification.HilbertHydrodynamics.ChainStep

/-!
# Vanishing weighted mass

Local escape and a uniform bound on total mass suffice for every
nonnegative weight that tends to zero. The tail estimate is uniform in
time, even when no single summable sequence dominates all profiles.
-/

noncomputable section
namespace HilbertSpine.Chain
open Filter Topology

theorem weighted_escape {f : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {M : ℝ}
    (hf : ∀ t j, 0 ≤ f t j) (hs : ∀ t, Summable (f t)) (hm : ∀ t, ∑' j, f t j ≤ M)
    (hl : ∀ j, Tendsto (fun t => f t j) atTop (𝓝 0)) (hw : ∀ j, 0 ≤ w j)
    (hv : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun t => ∑' j, w j * f t j) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hM : 0 ≤ M := (tsum_nonneg (hf 0)).trans (hm 0)
  let δ := (ε / 2) / (M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have budget : δ * M ≤ ε / 2 := by
    calc
      _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity : M + 1 ≠ 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually_lt_const hδ)
  have head : Tendsto (fun t => ∑ j ∈ Finset.range N, w j * f t j)
      atTop (𝓝 (∑ j ∈ Finset.range N, w j * 0)) := by
    exact tendsto_finsetSum _ fun j _ => (hl j).const_mul (w j)
  simp only [mul_zero, Finset.sum_const_zero] at head
  filter_upwards [head.eventually_lt_const (half_pos hε)] with t ht
  have tail : Summable (fun j => f t (j+N)) := (summable_nat_add_iff N).mpr (hs t)
  have bound : ∑' j, f t (j+N) ≤ M := by
    have h := hm t
    rw [← (hs t).sum_add_tsum_nat_add N] at h
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hf t j)).trans h
  have point (j : ℕ) : w (j+N) * f t (j+N) ≤ δ * f t (j+N) :=
    mul_le_mul_of_nonneg_right (hN _ (Nat.le_add_left N j)).le (hf t _)
  have weighted : Summable (fun j => w (j+N) * f t (j+N)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (hw _) (hf t _)) point (tail.mul_left δ)
  have full : Summable (fun j => w j * f t j) := (summable_nat_add_iff N).mp weighted
  have small := weighted.tsum_le_tsum point (tail.mul_left δ)
  rw [tsum_mul_left] at small
  have rest := small.trans ((mul_le_mul_of_nonneg_left bound hδ.le).trans budget)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j => mul_nonneg (hw j) (hf t j)),
    ← full.sum_add_tsum_nat_add N]
  exact (add_lt_add_of_lt_of_le ht rest).trans_eq (add_halves ε)

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.weighted_escape
