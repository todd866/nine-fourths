import Unification.Triads
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local solutions of the finite Galerkin equation

The real solenoidal subspace is finite dimensional. The quadratic and
viscous terms act on that subspace, so a local integral curve there
satisfies the physical constraints on a neighbourhood of the initial time.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification.Triads Filter Set
open scoped Topology

theorem local_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b : E →ₗ[ℝ] E →ₗ[ℝ] E) (l : E →ₗ[ℝ] E) (x : E) :
    ∃ w : ℝ → E, w 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt w (-b (w t) (w t) + l (w t)) t := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap
  let d : (E →ₗ[ℝ] (E →L[ℝ] E)) ≃ₗ[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E →L[ℝ] E)
  let B := d (c.toLinearMap.comp b)
  let L := c l
  let F : E → E := fun y => -(B y y) + L y
  have hf : ContDiffAt ℝ 1 F x :=
    (B.contDiff.contDiffAt.clm_apply contDiffAt_id).neg.add L.contDiff.contDiffAt
  obtain ⟨w, hw, ε, hε, hd⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨w, hw, ?_⟩
  filter_upwards [Ioo_mem_nhds (sub_lt_self (0 : ℝ) hε) (lt_add_of_pos_right 0 hε)] with t ht
  exact hd t ht

theorem local_solution (T : Truncation) (ν : ℝ) (u : ModeField T)
    (hi : IsIncomp T u) (hr : IsReal T u) :
    ∃ v : ℝ → ModeField T, v 0 = u ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      IsIncomp T (v t) ∧ IsReal T (v t) ∧
      HasDerivAt v (-navierQuad T (v t) (v t) + viscousTerm T ν (v t)) t := by
  let E := ↥(SolenoidalRealSpace T)
  let x : E := ⟨u, hi, hr⟩
  obtain ⟨w, hw, hd⟩ := local_bilinear (navierSolenoidalBilin T) (viscLin T ν) x
  let incl := (SolenoidalRealSpace T).subtypeL
  refine ⟨fun t => incl (w t), congrArg incl hw, ?_⟩
  filter_upwards [hd] with t ht
  exact ⟨(w t).2.1, (w t).2.2, incl.hasFDerivAt.comp_hasDerivAt t ht⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.local_bilinear
#print axioms HilbertSpine.ShearSector.local_solution
