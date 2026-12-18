import Unification.ChannelBound
import Unification.CountableFactor
import Unification.HilbertHydrodynamics.PrimeOrbitWidth
import Unification.ObservationWindow

/-!
# Mean dimension of the fixed prime orbit

The ambient space can have infinitely many independent modes. For a
single fixed preparation, the evolution on the norm-closed hull is an
isometry on a compact space. The order of one open cover therefore
controls every time horizon at its scale. This argument is independent
of any generic embedding theorem.
-/

noncomputable section
namespace Unification.ChannelBound

open Set MeanDimension PrimeOrbitStates
open scoped ENNReal

theorem isometry_zero {X : Type} [MetricSpace X] [CompactSpace X]
    {T : X → X} (ht : Isometry T) : mdim T = 0 := by
  suffices h : mdim T ≤ ((0 : ℕ) : ℝ≥0∞) by
    rw [Nat.cast_zero] at h
    exact le_antisymm h bot_le
  apply rate_le
  intro δ hd
  obtain ⟨V,ho,hc,hv⟩ := fixed_orbit_cover isCompact_univ ht hd
  refine ⟨coverOrd V,fun n => ?_⟩
  rw [Nat.mul_zero, zero_add]
  refine dynOrd_le_coverOrd ⟨ho,Set.eq_univ_of_univ_subset hc⟩ ?_
  intro W hw j _
  simpa only [Set.inter_univ] using hv W hw j

def tick (x : State) (a : ℝ) : ↥(orbitHull x) → ↥(orbitHull x) :=
  fun u => ⟨evolve a u, evolve_in_hull x a u.property⟩

theorem tick_isometry (x : State) (a : ℝ) : Isometry (tick x a) := by
  apply isometry_iff_dist_eq.mpr
  intro u v
  exact (evolve_preserves_dist a).dist_eq u.val v.val

theorem prime_mdim_zero (x : State) (a : ℝ) : mdim (tick x a) = 0 := by
  have : CompactSpace ↥(orbitHull x) := isCompact_iff_compactSpace.mp (orbit_compact x)
  exact isometry_zero (tick_isometry x a)

theorem prepared_mdim_zero (σ : ℝ) (h : 1 < σ) (a : ℝ) :
    mdim (tick (prepared σ h) a) = 0 :=
  prime_mdim_zero _ _

/-- On the same compact orbit, one can use a task-specific multiplicity
bound whenever it has been established for the actual instrument. -/
theorem prime_task_window (x : State) {Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    {R : ℤ → ↥(orbitHull x) → Y} {Q : ↥(orbitHull x) → Z} (M : ℕ)
    (hR : ∀ j, Continuous (R j)) (hQ : Continuous Q) :
    ObservationWindow.AtMost M R Q ↔ ObservationWindow.Resolved M R Q := by
  have : CompactSpace ↥(orbitHull x) := isCompact_iff_compactSpace.mp (orbit_compact x)
  exact ObservationWindow.atMost_iff_resolved M hR hQ

end Unification.ChannelBound

#print axioms Unification.ChannelBound.isometry_zero
#print axioms Unification.ChannelBound.tick_isometry
#print axioms Unification.ChannelBound.prime_mdim_zero
#print axioms Unification.ChannelBound.prepared_mdim_zero
#print axioms Unification.ChannelBound.prime_task_window
