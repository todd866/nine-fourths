import Unification.HilbertHydrodynamics.ShearApproximation
import Unification.HilbertHydrodynamics.ShearBandEnergy
import Unification.HilbertHydrodynamics.ShearConvergence

/-!
# Strong Galerkin limit for the reciprocal shear sector

For each fixed initial state, the exact cubic trajectories converge
uniformly on bounded forward intervals. The physical error includes
every wave in the lattice. We keep the shear amplitude fixed and use
zero fluid viscosity. The statement makes no regularity claim for
general three-dimensional Euler or Navier–Stokes data.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PhaseCascade Unification.OnsagerFlux
open Unification.PrimeOrbitStates Filter Set
open scoped Topology

variable {b g ω γ : ℝ} {x : ℝ → Band} {q p : ℝ → ℝ}

theorem galerkin_limit (h : BandSolves b g ω γ x q p) (T : ℝ) (hT : 0 ≤ T) :
    TendstoUniformlyOn (approximation b g ω γ (x 0, q 0, p 0))
      (fun t => (x t, q t, p t)) atTop (Icc 0 T) :=
  cut_convergence BandState (bandGenerator b g ω γ) stateCut stateCut_contract
    stateCut_tendsto (z := fun t => (x t, q t, p t))
    (v := approximation b g ω γ (x 0, q 0, p 0))
    (band_hasDerivAt h) (approximation_deriv b g ω γ _) (approximation_zero b g ω γ _) T hT

/-- Every approximant with a retained pickup solves the projected
fluid equations. The same approximants converge in the product norm. -/
theorem galerkin_family (h : BandSolves b g ω γ x q p) (T : ℝ) (hT : 0 ≤ T) :
    let v := approximation b g ω γ (x 0, q 0, p 0)
    (∀ n : ℕ, 1 ≤ n → GlobalGalerkin (triCube (2*n)) g ω γ
      (fun t => bandField (triCube (2*n)) b (v n t).1)
      (fun t => (v n t).2.1) (fun t => (v n t).2.2)) ∧
    TendstoUniformlyOn v (fun t => (x t, q t, p t)) atTop (Icc 0 T) :=
  ⟨approximation_galerkin b g ω γ _, galerkin_limit h T hT⟩

theorem kinetic_limit (h : BandSolves b g ω γ x q p) {t : ℝ} (ht : 0 ≤ t) :
    let v := approximation b g ω γ (x 0, q 0, p 0)
    Tendsto (fun n => flowEnergy (triCube (2*n))
      (bandField (triCube (2*n)) b (v n t).1)) atTop (𝓝 (b^2 + ‖x t‖^2)) := by
  have hx := continuous_fst.continuousAt.tendsto.comp ((galerkin_limit h t ht).tendsto_at (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩))
  apply ((tendsto_const_nhds (x := b^2)).add (hx.norm.pow 2)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (band_energy _ (cube_carrier hn) b _
    (fun j => approximation_support b g ω γ _ n hn j t)).symm

/-- Uniform control of the sum of squared physical errors, including
the unretained waves, without interchanging a limit and an infinite sum. -/
theorem lattice_limit (h : BandSolves b g ω γ x q p) (T : ℝ) (hT : 0 ≤ T) :
    let v := approximation b g ω γ (x 0, q 0, p 0)
    TendstoUniformlyOn (fun n t => ∑' k : Wave,
      (1 / 2 : ℝ) * modeNormSq (W b (v n t).1 k - W b (x t) k))
      (fun _ => 0) atTop (Icc 0 T) := by
  have hu := galerkin_limit h T hT
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)] with n hn
  intro t ht
  have d := hn t ht
  rw [dist_comm, dist_eq_norm] at d
  have hlt := lt_of_le_of_lt (norm_fst_le _) d
  rw [dist_comm, (band_distance _ _ _).tsum_eq, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
  exact (Real.lt_sqrt (norm_nonneg _)).mp hlt

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.galerkin_limit
#print axioms HilbertSpine.ShearSector.galerkin_family
#print axioms HilbertSpine.ShearSector.kinetic_limit
#print axioms HilbertSpine.ShearSector.lattice_limit
