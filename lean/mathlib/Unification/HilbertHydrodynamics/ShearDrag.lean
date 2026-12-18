import Unification.HilbertHydrodynamics.ShearRail
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# A slider with inertia and a restoring spring

The diagonal rail fixes Y - Z. The slider starts at rest at the spring's
equilibrium. Its acceleration comes from the tangential component of
linear fluid drag and the restoring force. The fluid is prescribed.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Real Filter Set
open scoped Topology

def DragSolution (b γ ω : ℝ) (Z v : ℝ → ℝ) : Prop :=
  Z 0 = π / 4 ∧ v 0 = 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
    HasDerivAt Z (v t) t ∧
    HasDerivAt v (γ * (drift b (Z t) / 2 - v t) - ω^2 * (Z t - π / 4)) t

theorem drag_exists (b γ ω : ℝ) : ∃ Z v, DragSolution b γ ω Z v := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.2, γ * (drift b p.1 / 2 - p.2) - ω^2 * (p.1 - π / 4))
  have hf : ContDiffAt ℝ 1 F (π / 4, 0) := by
    unfold F drift
    fun_prop
  obtain ⟨w, hw, ε, hε, hd⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨fun t => (w t).1, fun t => (w t).2, congrArg Prod.fst hw, congrArg Prod.snd hw, ?_⟩
  filter_upwards [Ioo_mem_nhds (sub_lt_self (0 : ℝ) hε) (lt_add_of_pos_right 0 hε)] with t ht
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)⟩

theorem drag_start {b γ ω : ℝ} {Z v : ℝ → ℝ} (h : DragSolution b γ ω Z v) :
    HasDerivAt Z 0 0 ∧ HasDerivAt v (-γ * b) 0 := by
  obtain ⟨hz, hv⟩ := h.2.2.self_of_nhds
  rw [h.2.1] at hz
  rw [h.1, h.2.1, drift, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two] at hv
  refine ⟨hz, ?_⟩
  convert hv using 1
  ring

/-- Per unit mass the squared speed along the diagonal is 2v².
The drag supplies work from the prescribed flow and dissipates 2γv². -/
theorem drag_energy {b γ ω : ℝ} {Z v : ℝ → ℝ} (h : DragSolution b γ ω Z v) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => (v s)^2 + ω^2 * (Z s - π / 4)^2)
        (γ * (drift b (Z t) * v t - 2 * (v t)^2)) t := by
  filter_upwards [h.2.2] with t ht
  convert (ht.2.pow 2).add (((ht.1.sub_const (π / 4)).pow 2).const_mul (ω^2)) using 1
  ring

/-- Upper bound on the instantaneous power supplied to the slider. -/
theorem drag_power_bound (γ V w : ℝ) (hγ : 0 ≤ γ) :
    γ * (V * w - 2 * w^2) ≤ γ * (V^2 / 8) := by
  apply mul_le_mul_of_nonneg_left _ hγ
  nlinarith [sq_nonneg (V - 4 * w)]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.drag_exists
#print axioms HilbertSpine.ShearSector.drag_start
#print axioms HilbertSpine.ShearSector.drag_energy
#print axioms HilbertSpine.ShearSector.drag_power_bound
