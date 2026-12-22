import Unification.HilbertHydrodynamics.ShearCut
import Mathlib.Analysis.ODE.Gronwall

/-!
# Strong convergence of the cut dynamics on finite time intervals

For a fixed exact trajectory the velocities visited over a compact interval
form a compact set. Approximating just those velocities suffices for the
Grönwall estimate. No operator-norm convergence of the cuts is required.
-/

namespace HilbertSpine.ShearSector

open Filter Set
open scoped Topology

/-- The state error is controlled by the initial error and the part of the
exact velocity discarded by the cut. The two tolerances may differ. -/
theorem cut_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A P : E →L[ℝ] E) (hc : ∀ x, ‖P x‖ ≤ ‖x‖)
    {z v : ℝ → E} (hz : ∀ t, HasDerivAt z (A (z t)) t)
    (hv : ∀ t, HasDerivAt v (P (A (v t))) t) {T δ η : ℝ}
    (h0 : ‖v 0 - z 0‖ ≤ δ) (hres : ∀ t ∈ Icc 0 T, ‖P (A (z t)) - A (z t)‖ ≤ η) :
    ∀ t ∈ Icc 0 T, ‖v t - z t‖ ≤ gronwallBound δ ‖A‖ η t := by
  have hd (t : ℝ) : HasDerivAt (fun r => v r - z r) (P (A (v t)) - A (z t)) t :=
    (hv t).sub (hz t)
  have hb (t : ℝ) (ht : t ∈ Ico 0 T) :
      ‖P (A (v t)) - A (z t)‖ ≤ ‖A‖ * ‖v t - z t‖ + η := by
    calc
      _ = ‖P (A (v t - z t)) + (P (A (z t)) - A (z t))‖ := by
        rw [map_sub, map_sub, sub_add_sub_cancel]
      _ ≤ ‖P (A (v t - z t))‖ + ‖P (A (z t)) - A (z t)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ((hc _).trans (A.le_opNorm _)) (hres t (Ico_subset_Icc_self ht))
  intro t ht
  simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun r => v r - z r) (f' := fun r => P (A (v r)) - A (z r))
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).hasDerivWithinAt) h0 hb t ht

/-- Strong convergence of contractive cuts implies uniform convergence of
the trajectories for each fixed initial state and finite time horizon. -/
theorem cut_convergence (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (P : ℕ → E →L[ℝ] E) (hc : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hp : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    {z : ℝ → E} {v : ℕ → ℝ → E} (hz : ∀ t, HasDerivAt z (A (z t)) t)
    (hv : ∀ n t, HasDerivAt (v n) (P n (A (v n t))) t)
    (h0 : ∀ n, v n 0 = P n (z 0)) (T : ℝ) (hT : 0 ≤ T) :
    TendstoUniformlyOn v z atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hg : Continuous (fun δ : ℝ => gronwallBound δ ‖A‖ δ T) := by
    by_cases ha : ‖A‖ = 0
    · simp only [ha, gronwallBound_K0]
      fun_prop
    · simp only [gronwallBound_of_K_ne_0 ha]
      fun_prop
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), gronwallBound δ ‖A‖ δ T < ε :=
    hg.continuousAt.eventually (gt_mem_nhds (by simpa only [gronwallBound_ε0_δ0] using hε))
  have hf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ gronwallBound δ ‖A‖ δ T < ε := by
    filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with δ hδ hs
    exact ⟨hδ, hs⟩
  obtain ⟨δ, hδ, hbound⟩ := hf.exists
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hK : IsCompact (z '' Icc 0 T) := isCompact_Icc.image hzc
  filter_upwards [contract_compact P hc hp _ (hK.union (hK.image A.continuous)) hδ] with n hn
  have hi : ‖v n 0 - z 0‖ ≤ δ := by
    rw [h0]
    exact (hn _ (Or.inl ⟨0, ⟨le_rfl, hT⟩, rfl⟩)).le
  have hr : ∀ r ∈ Icc 0 T, ‖P n (A (z r)) - A (z r)‖ ≤ δ :=
    fun r hr => (hn _ (Or.inr ⟨z r, ⟨r, hr, rfl⟩, rfl⟩)).le
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact (cut_error A (P n) (hc n) hz (hv n) hi hr t ht).trans_lt
    ((gronwallBound_mono hδ.le hδ.le (norm_nonneg A) ht.2).trans_lt hbound)

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.cut_error
#print axioms HilbertSpine.ShearSector.cut_convergence
