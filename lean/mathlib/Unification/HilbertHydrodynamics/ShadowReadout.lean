import Unification.HilbertHydrodynamics.OscillatorSpine
import Unification.Hinge

/-!
# A fixed continuous linear shadow of the same orbit

No heat premise or evolution equation for the flow in Hinge is supplied.
The conclusion applies to its code field when evaluated on this orbit.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology Unification.BitFromIt.FiniteLifts
open scoped RealInnerProductSpace

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem scalar_escape {u : l2} (ha : Aligned (pairModes u)) (f : l2 →L[ℝ] ℝ) :
    Tendsto (fun n : ℕ => f (hilbertCycle^[n] u)) atTop (𝓝 0) := by
  simpa only [InnerProductSpace.toDual_symm_apply] using
    weak_escape ha ((InnerProductSpace.toDual ℝ l2).symm f)

theorem shadow_escape {u : l2} (ha : Aligned (pairModes u)) (f : l2 →L[ℝ] S) :
    Tendsto (fun n : ℕ => f (hilbertCycle^[n] u)) atTop (𝓝 0) := by
  let e := (Module.finBasis ℝ S).equivFun.toContinuousLinearEquiv
  have h : Tendsto (fun n : ℕ => e (f (hilbertCycle^[n] u))) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact scalar_escape ha ((ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp f))
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, map_zero] using
    (e.symm.continuous.tendsto 0).comp h

theorem shadow_error {u : l2} (ha : Aligned (pairModes u)) (f : l2 →L[ℝ] S)
    (D : S → l2) (hd : ContinuousAt D 0) :
    Tendsto (fun n : ℕ => dist (D (f (hilbertCycle^[n] u))) (hilbertCycle^[n] u) ^ 2)
      atTop (𝓝 (‖D 0‖ ^ 2 + ‖u‖ ^ 2)) := by
  have fixed : Tendsto (fun n : ℕ => dist (D 0) (hilbertCycle^[n] u) ^ 2)
      atTop (𝓝 (‖D 0‖ ^ 2 + ‖u‖ ^ 2)) := by
    simp only [dist_eq_norm, norm_sub_sq_real, orbit_norm]
    simpa only [mul_zero, sub_zero] using ((tendsto_const_nhds (x := ‖D 0‖ ^ 2)).sub
      ((weak_escape ha (D 0)).const_mul 2)).add_const (‖u‖ ^ 2)
  have base : Tendsto (fun n : ℕ => dist (D 0) (hilbertCycle^[n] u)) atTop
      (𝓝 (Real.sqrt (‖D 0‖ ^ 2 + ‖u‖ ^ 2))) := by
    simpa only [Real.sqrt_sq dist_nonneg] using fixed.sqrt
  have err : Tendsto (fun n : ℕ => dist (D 0) (D (f (hilbertCycle^[n] u)))) atTop (𝓝 0) := by
    simpa only [dist_self, Function.comp_def] using
      (tendsto_const_nhds (x := D 0)).dist (hd.tendsto.comp (shadow_escape ha f))
  have lim : Tendsto (fun n : ℕ => dist (D (f (hilbertCycle^[n] u))) (hilbertCycle^[n] u))
      atTop (𝓝 (Real.sqrt (‖D 0‖ ^ 2 + ‖u‖ ^ 2))) := by
    apply base.congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) err
    rw [Real.dist_eq]
    exact abs_dist_sub_le _ _ _
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ ‖D 0‖ ^ 2 + ‖u‖ ^ 2)] using lim.pow 2

theorem hinge_shadow_error {Cell : Type} (system : Unification.Hinge.IntelligentSystem Cell l2 S)
    (hc : Continuous system.code) {u : l2} (ha : Aligned (pairModes u))
    (D : S → l2) (hd : ContinuousAt D 0) :
    Tendsto (fun n : ℕ => dist (D (system.code (hilbertCycle^[n] u))) (hilbertCycle^[n] u) ^ 2)
      atTop (𝓝 (‖D 0‖ ^ 2 + ‖u‖ ^ 2)) :=
  shadow_error ha ⟨system.code, hc⟩ D hd

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.scalar_escape
#print axioms HilbertSpine.Harmonic.shadow_escape
#print axioms HilbertSpine.Harmonic.shadow_error
#print axioms HilbertSpine.Harmonic.hinge_shadow_error
