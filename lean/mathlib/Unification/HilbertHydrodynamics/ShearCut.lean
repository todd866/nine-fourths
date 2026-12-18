import Unification.HilbertHydrodynamics.ShearBilateral
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith

/-!
# Strong convergence of symmetric band truncations

Keep all sites from −n to n and both oscillator coordinates. The projections
are contractive, so their pointwise convergence is uniform on compact sets,
in particular on continuous trajectories restricted to compact time windows.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Filter
open scoped Topology

def bandCut (n : ℕ) : Band →L[ℝ] Band :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
    (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 j).comp (bandRead j)

theorem bandCut_sum (n : ℕ) (x : Band) :
    bandCut n x = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, lp.single 2 j (x j) := by
  simp only [bandCut, sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, bandRead_apply]

theorem bandCut_apply (n : ℕ) (x : Band) (j : ℤ) :
    bandCut n x j = if |j| ≤ (n : ℤ) then x j else 0 := by
  rw [bandCut_sum]
  simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
    Finset.sum_pi_single, Finset.mem_Icc, abs_le]

theorem bandCut_contract (n : ℕ) (x : Band) : ‖bandCut n x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro j
  rw [bandCut_apply]
  split <;> simp

theorem bandCut_tendsto (x : Band) : Tendsto (fun n => bandCut n x) atTop (𝓝 x) := by
  have hc : Tendsto (fun n : ℕ => Finset.Icc (-(n : ℤ)) (n : ℤ)) atTop atTop := by
    apply Monotone.tendsto_atTop_finset
    · intro a b hab j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j
      refine ⟨j.natAbs, ?_⟩
      rw [Finset.mem_Icc]
      omega
  have hs := lp.hasSum_single (by norm_num) x
  rw [HasSum] at hs
  simp_rw [bandCut_sum]
  exact hs.comp hc

def stateCut (n : ℕ) : (Band × ℝ × ℝ) →L[ℝ] Band × ℝ × ℝ :=
  (bandCut n).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))

theorem stateCut_apply (n : ℕ) (x : Band) (q p : ℝ) :
    stateCut n (x, q, p) = (bandCut n x, q, p) := rfl

theorem stateCut_contract (n : ℕ) (v : Band × ℝ × ℝ) : ‖stateCut n v‖ ≤ ‖v‖ := by
  rw [Prod.norm_def, Prod.norm_def v]
  exact max_le_max (bandCut_contract n v.1) le_rfl

theorem stateCut_tendsto (v : Band × ℝ × ℝ) :
    Tendsto (fun n => stateCut n v) atTop (𝓝 v) :=
  (bandCut_tendsto v.1).prodMk_nhds (tendsto_const_nhds (x := v.2))

theorem contract_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → E →L[ℝ] E) (hc : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (ht : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (K : Set E) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖P n x - x‖ < ε := by
  have hδ : 0 < ε / 3 := by linarith
  obtain ⟨C, _, hC, cover⟩ := hK.finite_cover_balls hδ
  have net : ∀ᶠ n in atTop, ∀ y ∈ C, dist (P n y) y < ε / 3 :=
    (eventually_all_finite hC).mpr fun y _ => (Metric.tendsto_nhds.mp (ht y)) _ hδ
  filter_upwards [net] with n hn
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (cover hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have hy' := hn y hy
  rw [dist_eq_norm] at hy'
  have hP := hc n (x - y)
  rw [map_sub] at hP
  have ha := norm_sub_le_norm_sub_add_norm_sub (P n x) (P n y) x
  have hb := norm_sub_le_norm_sub_add_norm_sub (P n y) y x
  rw [norm_sub_rev y x] at hb
  linarith

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.bandCut_sum
#print axioms HilbertSpine.ShearSector.bandCut_apply
#print axioms HilbertSpine.ShearSector.bandCut_contract
#print axioms HilbertSpine.ShearSector.bandCut_tendsto
#print axioms HilbertSpine.ShearSector.stateCut_apply
#print axioms HilbertSpine.ShearSector.stateCut_contract
#print axioms HilbertSpine.ShearSector.stateCut_tendsto
#print axioms HilbertSpine.ShearSector.contract_compact
