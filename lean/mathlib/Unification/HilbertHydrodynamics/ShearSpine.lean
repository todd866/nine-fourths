import Unification.HilbertHydrodynamics.ShearLimit
import Unification.HilbertHydrodynamics.ShearAdaptive

/-!
# A poorly observed unit band persists along real cubic solutions

The same initial band witnesses weak signals in the infinite evolution
and in every sufficiently large Galerkin cube. The cutoff needed here
can depend on the band and the time window. There is no uniform lower
bound on signal size as the number of retained modes increases.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PhaseCascade Unification.OnsagerFlux
open Filter Set
open scoped Topology

theorem readout_limit {b g ω γ : ℝ} {x : ℝ → Band} {q p : ℝ → ℝ}
    (h : BandSolves b g ω γ x q p) (hq : q 0 = 0) (hp : p 0 = 0)
    (T : ℝ) (hT : 0 ≤ T) :
    TendstoUniformlyOn
      (fun n t => bandOutput (approximation b g ω γ (x 0, 0, 0) n t))
      (fun t => bandObservation b g ω γ t (x 0)) atTop (Icc 0 T) := by
  have hu := bandOutput.uniformContinuous.comp_tendstoUniformlyOn (galerkin_limit h T hT)
  rw [hq, hp] at hu
  simp only [bandObservation_apply h hq hp]
  exact hu

/-- At any desired sensitivity there is a fixed unit band whose cut
solutions eventually have initial band norm above any prescribed ρ < 1,
yet all three output coordinates stay below the sensitivity. -/
theorem weak_cubic_signals (b g ω γ : ℝ) {T ε ρ : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hρ : ρ < 1) (S : Finset ℝ) :
    ∃ u : Band, ‖u‖ = 1 ∧ (∀ t ∈ S, bandObservation b g ω γ t u = 0) ∧
      (∀ t ∈ Icc 0 T, ‖bandObservation b g ω γ t u‖ < ε / 2) ∧
      ∀ᶠ n in atTop, let v := approximation b g ω γ (u, 0, 0) n
        ρ < ‖(v 0).1‖ ∧ GlobalGalerkin (triCube (2*n)) g ω γ
          (fun t => bandField (triCube (2*n)) b (v t).1)
          (fun t => (v t).2.1) (fun t => (v t).2.2) ∧
        ∀ t ∈ Icc 0 T, ‖bandOutput (v t)‖ < ε := by
  obtain ⟨u,hu,hzero,hsmall⟩ := compact_blind band_infinite _
    (bandObservation_continuous b g ω γ) (Icc 0 T) isCompact_Icc S (half_pos hε)
  obtain ⟨x,q,p,hx,hq,hp,h⟩ := band_exists b g ω γ u 0 0
  subst u
  have hu' := (bandCut_tendsto (x 0)).norm.eventually (lt_mem_nhds (hu.symm ▸ hρ : ρ < ‖x 0‖))
  have hout := readout_limit h hq hp T hT
  rw [Metric.tendstoUniformlyOn_iff] at hout
  refine ⟨x 0, hu, hzero, hsmall, ?_⟩
  filter_upwards [hu', eventually_ge_atTop 1, hout (ε / 2) (half_pos hε)] with n hn h1 hd
  refine ⟨?_, approximation_galerkin b g ω γ _ n h1, ?_⟩
  · rw [approximation_zero]
    exact hn
  intro t ht
  have he := hd t ht
  rw [dist_comm, dist_eq_norm] at he
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ _) ((add_lt_add he (hsmall t ht)).trans_eq
    (add_halves ε))

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.readout_limit
#print axioms HilbertSpine.ShearSector.weak_cubic_signals
