import Unification.HilbertHydrodynamics.ShearPrediction
import Unification.HilbertHydrodynamics.ShearExistence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Two local Galerkin solutions with a common initial observation

The conclusion holds on each finite Fourier cube with radius at least
four. The right neighborhood may depend on the cube and the viscosity.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PhaseCascade Unification.OnsagerFlux
open OrbitSector Filter Set
open scoped Topology

def Solves (T : Truncation) (ν : ℝ) (u : ℝ → ModeField T) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), IsIncomp T (u t) ∧ IsReal T (u t) ∧ HasDerivAt u (rhs T ν (u t)) t

def kinetic {T : Truncation} (k : T.K) (u : ModeField T) := modeNormSq (u k) / 2

theorem rises {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  filter_upwards [h.eventually (Ioi_mem_nhds hd), self_mem_nhdsWithin] with t ht hp
  change 0 < _root_.slope f 0 t at ht
  rw [slope_def_field, sub_zero] at ht
  exact sub_pos.mp ((div_pos_iff_of_pos_right hp).mp ht)

/-- At every nonnegative viscosity one can choose a shear stronger than
the low-mode damping. The two solutions share the low complex field and
every modal intensity at time zero. For all sufficiently small positive
times the low mode gains energy in one and loses it in the other. -/
theorem diverging_futures (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) {ν b : ℝ} (hn : 0 ≤ ν) (hb : 5 * ν < b) :
    ∃ u v : ℝ → ModeField T, Solves T ν u ∧ Solves T ν v ∧
      u 0 = field T b (packet (-1)) ∧ v 0 = field T b (packet 1) ∧
      record T (u 0) = record T (v 0) ∧
      cue T hc hl hh (u 0) < cue T hc hl hh (v 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        kinetic ⟨ray 2, hl⟩ (v t) < kinetic ⟨ray 2, hl⟩ (v 0) ∧
        kinetic ⟨ray 2, hl⟩ (u 0) < kinetic ⟨ray 2, hl⟩ (u t) := by
  obtain ⟨u, hu, eu⟩ := local_solution T ν (field T b (packet (-1)))
    (solenoidal _ _ _) (real_field _ _ _)
  obtain ⟨v, hv, ev⟩ := local_solution T ν (field T b (packet 1))
    (solenoidal _ _ _) (real_field _ _ _)
  refine ⟨u, v, eu, ev, hu, hv, ?_, ?_, ?_⟩
  · rw [hu, hv, same_record]
  · rw [hu, hv, cue_value, cue_value]
    nlinarith
  · have a := slope_derivative T ν ⟨ray 2, hl⟩ eu.self_of_nhds.2.2
    have c := slope_derivative T ν ⟨ray 2, hl⟩ ev.self_of_nhds.2.2
    obtain ⟨hpos, hneg⟩ := opposite T hc hl hh hn hb
    rw [hu] at a
    rw [hv] at c
    filter_upwards [rises a hpos, rises c.neg (neg_pos.mpr hneg)] with t h₁ h₂
    exact ⟨neg_lt_neg_iff.mp h₂, h₁⟩

theorem cube_contains {N : ℕ} (h : 4 ≤ N) :
    carrier ∈ (triCube N).K ∧ ray 2 ∈ (triCube N).K ∧ ray 4 ∈ (triCube N).K := by
  change carrier ∈ cubeFinset 3 N ∧ ray 2 ∈ cubeFinset 3 N ∧ ray 4 ∈ cubeFinset 3 N
  simp only [mem_cubeFinset]
  refine ⟨?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;> simp [carrier, ray] <;> omega

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.rises
#print axioms HilbertSpine.ShearSector.diverging_futures
#print axioms HilbertSpine.ShearSector.cube_contains
