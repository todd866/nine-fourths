import Unification.HilbertHydrodynamics.ClockJetAux
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Reading the initial jet from an open interval

The observation need not include the initial instant. On the open interval
all derivatives agree locally. Continuity of the relevant generator rows
then transfers their equality to time zero.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Filter Set
open scoped Topology

theorem early_jet (b g ω γ : ℝ) (z w : BandState) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (he : ∀ t ∈ Set.Ioo 0 T, (approximation b g ω γ z n t).2.1 =
      (approximation b g ω γ w n t).2.1) (k : ℕ) (hk : k ≤ n + 1) :
    clockRow b g ω γ k z = clockRow b g ω γ k w := by
  let read := fun (u : BandState) (t : ℝ) => (approximation b g ω γ u n t).2.1
  have hc (u : BandState) : Continuous (iteratedDeriv k (read u)) := by
    rw [show iteratedDeriv k (read u) = (fun t =>
      clockRow b g ω γ k (approximation b g ω γ u n t)) from
        funext (approximation_jet_path b g ω γ u n k hk)]
    exact (clockRow b g ω γ k).continuous.comp (continuous_iff_continuousAt.mpr
      fun t => (approximation_deriv b g ω γ u n t).continuousAt)
  have hd : EqOn (iteratedDeriv k (read z)) (iteratedDeriv k (read w)) (Ioo 0 T) := by
    intro t ht
    have hr : read z =ᶠ[𝓝 t] read w := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with a ha
      exact he a ha
    exact (hr.iteratedDeriv k).self_of_nhds
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo hT.ne]
    exact ⟨le_rfl, hT.le⟩
  rw [← approximation_clockRow b g ω γ z n k hk, ← approximation_clockRow b g ω γ w n k hk]
  exact hd.closure (hc z) (hc w) h0

theorem clockRow_iff (b g ω γ : ℝ) (hb : b ≠ 0) (hg : g ≠ 0) (u v : Band)
    (hu : ∀ j : ℤ, j ≤ 0 → u j = 0) (hv : ∀ j : ℤ, j ≤ 0 → v j = 0) (m : ℕ) :
    (∀ k : ℕ, k ≤ m + 1 → clockRow b g ω γ k (u, 0, 0) = clockRow b g ω γ k (v, 0, 0)) ↔
      ∀ j : ℤ, 1 ≤ j → j ≤ (m : ℤ) → u j = v j := by
  obtain ⟨x, q, p, hx, hq, hp, he⟩ := band_exists b g ω γ u 0 0
  obtain ⟨y, r, s, hy, hr, hs, hf⟩ := band_exists b g ω γ v 0 0
  subst u v
  simpa only [clockRow_deriv he, clockRow_deriv hf, hq, hp, hr, hs, eq_self, true_and]
    using jet_iff he hf hb hg hu hv m

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.early_jet
#print axioms HilbertSpine.ShearSector.clockRow_iff
