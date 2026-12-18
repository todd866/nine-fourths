import Unification.HilbertHydrodynamics.ShearGlobal
import Unification.HilbertHydrodynamics.ShearMirror
import Unification.HilbertHydrodynamics.ShearResolution

/-!
# Finite observation windows for the reciprocal shear

Start the sensor at rest. The three readouts are the sensor position,
sensor velocity and one adjacent band coefficient. A unit initial band
can be invisible at any prescribed finite sample and uniformly below any
positive tolerance on a compact time window. The initial band may depend
on both the sample and the tolerance.
-/

noncomputable section
namespace HilbertSpine.ShearSector

theorem band_infinite : ¬ FiniteDimensional ℝ Band := by
  intro h
  exact @not_finite ℕ _ blind_independent.finite

def bandOutput : (Band × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  let X := ContinuousLinearMap.fst ℝ Band (ℝ × ℝ)
  let Y := ContinuousLinearMap.snd ℝ Band (ℝ × ℝ)
  let Q := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp Y
  let P := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Y
  Q.prod (P.prod ((bandRead 2).comp X))

def bandObservation (b g ω γ t : ℝ) : Band →L[ℝ] ℝ × ℝ × ℝ :=
  bandOutput.comp ((NormedSpace.exp (t • bandGenerator b g ω γ)).comp
    (ContinuousLinearMap.inl ℝ Band (ℝ × ℝ)))

theorem bandObservation_continuous (b g ω γ : ℝ) :
    Continuous (bandObservation b g ω γ) := by
  have he : Continuous (fun t : ℝ => NormedSpace.exp (t • bandGenerator b g ω γ)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_exp_smul_const' (bandGenerator b g ω γ) t).continuousAt
  exact continuous_const.clm_comp (he.clm_comp continuous_const)

/-- For a sensor starting at rest the operator gives the three actual
readouts of any solution with that initial band. -/
theorem bandObservation_apply {b g ω γ : ℝ} {x : ℝ → Band} {q p : ℝ → ℝ}
    (h : BandSolves b g ω γ x q p) (hq : q 0 = 0) (hp : p 0 = 0) (t : ℝ) :
    bandObservation b g ω γ t (x 0) = (q t, p t, x t 2) := by
  let E := Band × ℝ × ℝ
  let A := bandGenerator b g ω γ
  let w0 : E := (x 0, 0, 0)
  let w : ℝ → E := fun r => NormedSpace.exp (r • A) w0
  have hd (r : ℝ) : HasDerivAt w (A (w r)) r :=
    (ContinuousLinearMap.apply ℝ E w0).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_exp_smul_const' A r)
  have hw : w = fun r => (x r, q r, p r) :=
    ODE_solution_unique_univ (t₀ := 0) (v := fun _ => ⇑A)
      (s := fun _ => Set.univ) (fun _ => A.lipschitzWith.lipschitzOnWith)
      (fun r => ⟨hd r, Set.mem_univ _⟩)
      (fun r => ⟨band_hasDerivAt h r, Set.mem_univ _⟩)
      (by simp [w, w0, hq, hp, NormedSpace.exp_zero])
  exact congrArg bandOutput (congrFun hw t)

/-- The unit sphere admits arbitrarily small full-window readings, with
exact zeros at the chosen samples even when some lie outside the window. -/
theorem band_noise (b g ω γ : ℝ) (K : Set ℝ) (hK : IsCompact K) (S : Finset ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x q p, BandSolves b g ω γ x q p ∧ ‖x 0‖ = 1 ∧ q 0 = 0 ∧ p 0 = 0 ∧
      (∀ t ∈ S, q t = 0 ∧ p t = 0 ∧ x t 2 = 0) ∧
      (∀ t ∈ K, |q t| < ε ∧ |p t| < ε ∧ |x t 2| < ε) := by
  obtain ⟨v, hv, hz, hl⟩ := compact_blind band_infinite (bandObservation b g ω γ)
    (bandObservation_continuous b g ω γ) K hK S hε
  obtain ⟨x, q, p, hx, hq, hp, h⟩ := band_exists b g ω γ v 0 0
  subst v
  refine ⟨x, q, p, h, hv, hq, hp, ?_, ?_⟩
  · intro t ht
    simpa only [bandObservation_apply h hq hp, Prod.mk_eq_zero] using hz t ht
  · intro t ht
    simpa only [bandObservation_apply h hq hp, Prod.norm_def, max_lt_iff,
      Real.norm_eq_abs] using hl t ht

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.band_infinite
#print axioms HilbertSpine.ShearSector.bandObservation_continuous
#print axioms HilbertSpine.ShearSector.bandObservation_apply
#print axioms HilbertSpine.ShearSector.band_noise
