import Unification.SpineWitness

/-!
# A witness for the spine premises in a world with matter (`Unification.SpineWitnessMatter`)

`Unification.SpineWitness.spineWitness` shows that the premises of
`Unification.Spine.emergent_spacetime` can hold together, but its model is as empty as it can
be: no matter in the expansion history, a feedback loop that extracts nothing, a reversible
erasure, one cycle repeated at every shell. This module builds a second term
`matterWitness ω : SpinePremises` in which those parts carry something. As before, the lower
bound `omegaLower` on the matrix-multiplication rank is the single argument `ω`.

## Field groups: what carries content here, and what does not

* **Expansion history: non-trivial.** Expansion rate `H t = 1 + exp (-t)`, positive, with density
  `ρ = 3 H² / (8π G)` and the pressure the continuity equation then requires. The density is
  positive at every time and the heat crossing the apparent horizon is positive at every time,
  so the horizon balance holds with both sides nonzero (`matterExpansion_density_pos`,
  `matterExpansion_heatFlux_pos`).
* **Bounding horizon: non-trivial** (as it already was). Curvature and stress are nonzero
  multiples of the identity and the heat crossing along the chosen null direction is positive
  (`mHorizon_heat_pos`).
* **Feedback loop: non-trivial.** After an error-free reading of the region, each outcome relaxes
  back to the region's equilibrium law while drawing heat `0.031 kT` from the bath. The mean
  extracted work is exactly `0.031 kT`: positive, and strictly below the `0.062 kT` ceiling
  (`workingFeedback_meanWork`).
* **Erasure: non-trivial.** A one-bit reset that releases `kT ln 2 + kT / 50`, strictly above the
  reversible value (`lossyErasure_above`) and at most the `0.74 kT` ceiling
  (`lossyErasure_ceiling`).
* **Cascade: partly non-trivial.** Every shell runs a dissipative cycle, releasing one unit of
  heat above the reversible price, and even and odd shells reset to opposite blank states, so
  the shells are not all the same cycle. The premise `selfSimilar` itself requires every shell
  to have the same dimensionless write and reset excess as the template, so shells with
  different dissipation are excluded by the premise and not by a gap in the library.
* **Cosmic web: discrete, four points.** A quarter of the mass on each of the identity tensor,
  its negative, the tensor `diag(1, 1, -1)` and its negative. The library has no measure on
  symmetric tensors with a density; using one would need the statement that the set of tensors
  with zero determinant has measure zero under a density, which is not proved here.
* **Measured numbers.** The force profile is off the inverse-square law by a quarter, inside a
  tolerance of one half (`off_law_fit`); the other numbers stay at interval end points, since
  the premises only ask that each lies in its interval.
* **Spacetime region and measurer field: non-trivial on one chart.** A `Geometry.Region` is a
  family of charts indexed by its points. The region here has two points. One carries the flat
  chart. The other carries the metric `exp (-(x₀² + x₁²))` times the flat one, whose Ricci tensor
  at the chart centre is `diag(2, 2, 0, 0)` with zero trace and zero first derivatives of the
  scalar curvature there (`curved_ricci`, `curved_trace`, `curved_dscalar`,
  `matterWitness_curved_chart`). The stress is `η / (2π)` times the Ricci tensor, which is
  the field equation with no cosmological term; on the curved chart the energy density is
  positive, and the heat crossing and the area change along the null direction `e₀ + e₁` are
  both positive, so that ledger balances with both sides nonzero (`matter_density_pos`,
  `matter_heat_pos`, `matter_area_pos`). The null generators on the curved chart are the fields
  `exp (x₀² + x₁²) u`, which are null, affinely geodesic, and have vanishing gradient at the
  centre (`curvedGenerator`). The two charts are not glued into one manifold: the divergence and
  differential of the region are differences from the flat chart, as in the library's flat
  region, and the conservation law holds because both charts have traceless stress.
* **Weak field: unchanged in kind.** The radial line lies in the flat chart and carries the
  inverse-distance potential of a unit point source. The premises `exterior_static_vacuum` and
  `linearised_ricci00_eq_laplacian`, with the potential vanishing at infinity, require zero
  stress and zero `R₀₀` along the radial line, so the curved chart cannot carry it.
* **Flow recorder, marginal cut, curve-topology premise: unchanged.** These are the terms of
  `Unification.SpineWitness`, at this cascade's cutoff. The marginal cut is the copy of one
  register into another and already discards as many bits as there are flow channels, so it is
  not empty. The flow recorder is a chosen one, known only to exist, and the curve-topology
  premise is taken on the real line with all continuous curves; neither has matter content to
  add.

## What this shows, and what it does not

It shows that the premises other than `omegaLower` are jointly consistent in a model whose
local region has a chart with curvature and stress, whose expansion history contains matter,
whose feedback loop extracts work, and whose erasure and cascade dissipate.
`matterWitness_nontrivial` lists the nonzero quantities and `emergent_spacetime_matter` is the
seven-clause conclusion at this witness.

It is not a claim that this witness is the physical world. The fluid is chosen so that the
equations close, the local region is two unglued charts of which one is flat and empty, and the
lower bound on the rank remains an input.
-/

namespace Unification.SpineWitnessMatter

open Filter Topology Set Matrix
open scoped BigOperators ENNReal Matrix
open Unification.Spine Unification.SpineWitness

noncomputable section

/-- Clear denominators and finish with ring normalisation when something is left. -/
local macro "field_close" : tactic => `(tactic| first | (field_simp; ring) | field_simp)

/-! ## Expansion history with matter -/

/-- Expansion rate `1 + exp (-t)`: positive, decreasing towards `1`. -/
def matterH (t : ℝ) : ℝ := 1 + Real.exp (-t)

/-- Its derivative `-exp (-t)`. -/
def matterH' (t : ℝ) : ℝ := -Real.exp (-t)

theorem matterH_pos (t : ℝ) : 0 < matterH t := by
  unfold matterH
  positivity

theorem matterH_hasDerivAt (t : ℝ) : HasDerivAt matterH (matterH' t) t := by
  have h := ((hasDerivAt_id' t).neg.exp).const_add 1
  have e : Real.exp (-t) * -1 = matterH' t := by
    unfold matterH'
    ring
  exact h.congr_deriv e

/-- Density `3 H² / (8π G)`. -/
def matterRho (G t : ℝ) : ℝ := 3 * matterH t ^ 2 / (8 * Real.pi * G)

/-- Its derivative. -/
def matterRho' (G t : ℝ) : ℝ := 3 * (2 * matterH t * matterH' t) / (8 * Real.pi * G)

theorem matterRho_hasDerivAt (G t : ℝ) : HasDerivAt (matterRho G) (matterRho' G t) t := by
  have h := (((matterH_hasDerivAt t).pow 2).const_mul 3).div_const (8 * Real.pi * G)
  refine h.congr_deriv ?_
  unfold matterRho'
  norm_num

/-- Pressure fixed by the continuity equation: `ρ + p / c² = -H' / (4π G)`. -/
def matterP (G c t : ℝ) : ℝ := c ^ 2 * (-matterH' t / (4 * Real.pi * G) - matterRho G t)

theorem matterFluid_sum (G : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    matterRho G t + matterP G c t / c ^ 2 = -matterH' t / (4 * Real.pi * G) := by
  unfold matterP
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  ring

/-- An expansion history with positive density at every time. -/
def matterExpansion (pc : BlackHole.PhysicalConstants) : Cosmology.ConservedFLRW pc where
  H := matterH
  hH_pos := matterH_pos
  H' := matterH'
  hH_deriv := matterH_hasDerivAt
  ρ := matterRho pc.G
  p := matterP pc.G pc.c
  ρ' := matterRho' pc.G
  hρ_deriv := matterRho_hasDerivAt pc.G
  continuity := fun t => by
    show matterRho' pc.G t +
      3 * matterH t * (matterRho pc.G t + matterP pc.G pc.c t / pc.c ^ 2) = 0
    rw [matterFluid_sum pc.G pc.hc.ne' t]
    unfold matterRho'
    have hG := pc.hG.ne'
    have hπ := Real.pi_ne_zero
    field_close

theorem matterExpansion_balance (pc : BlackHole.PhysicalConstants) (t : ℝ) :
    Cosmology.apparentHeatFlux (matterExpansion pc).toFLRWHistory t =
      (canonicalBathRegistrar
        (Cosmology.apparentBath (matterExpansion pc).toFLRWHistory t)).minHeat
        (deriv (Cosmology.apparentBits (matterExpansion pc).toFLRWHistory) t) := by
  refine (Cosmology.apparent_registration_iff_friedmann_raychaudhuri
    (matterExpansion pc).toFLRWHistory t
    (canonicalBathRegistrar (Cosmology.apparentBath (matterExpansion pc).toFLRWHistory t))
    rfl).mpr ?_
  show matterH' t =
    -4 * Real.pi * pc.G * (matterRho pc.G t + matterP pc.G pc.c t / pc.c ^ 2)
  rw [matterFluid_sum pc.G pc.hc.ne' t]
  have hG := pc.hG.ne'
  have hπ := Real.pi_ne_zero
  field_close

/-- The density of the matter history is positive at every time. -/
theorem matterExpansion_density_pos (pc : BlackHole.PhysicalConstants) (t : ℝ) :
    0 < (matterExpansion pc).ρ t := by
  show 0 < 3 * matterH t ^ 2 / (8 * Real.pi * pc.G)
  have hH := matterH_pos t
  have hG := pc.hG
  positivity

/-- The heat crossing the apparent horizon of the matter history is positive at every time. -/
theorem matterExpansion_heatFlux_pos (pc : BlackHole.PhysicalConstants) (t : ℝ) :
    0 < Cosmology.apparentHeatFlux (matterExpansion pc).toFLRWHistory t := by
  rw [Cosmology.apparentHeatFlux_eq]
  show 0 < 4 * Real.pi * pc.c ^ 5 * (matterRho pc.G t + matterP pc.G pc.c t / pc.c ^ 2) /
    matterH t ^ 2
  rw [matterFluid_sum pc.G pc.hc.ne' t]
  unfold matterH'
  rw [neg_neg]
  have hH := matterH_pos t
  have hG := pc.hG
  have hc := pc.hc
  positivity

/-! ## An erasure above the reversible value -/

/-- A one-bit reset that releases `kT / 50` more than the reversible heat. -/
def lossyErasure (bath : Landauer.ThermalBath) :
    Landauer.ThermodynamicProcess (Ω := Bool) bath :=
  BitPriceUniform.excessBitReset bath false (bath.kT / 50) (div_nonneg bath.kT_pos.le (by norm_num))

theorem lossyErasure_heat (bath : Landauer.ThermalBath) :
    (lossyErasure bath).heat = bath.kT * Real.log 2 + bath.kT / 50 := rfl

/-- The reset releases strictly more than the reversible heat `kT ln 2`. -/
theorem lossyErasure_above (bath : Landauer.ThermalBath) :
    bath.kT * Real.log 2 < (lossyErasure bath).heat := by
  rw [lossyErasure_heat]
  have hk := bath.kT_pos
  linarith

theorem lossyErasure_ceiling (bath : Landauer.ThermalBath) :
    (lossyErasure bath).heat ≤ (Anchors.LandauerErasure.erasureHi : ℝ) * bath.kT := by
  have hhi : (Anchors.LandauerErasure.erasureHi : ℝ) = 0.74 := by
    norm_num [Anchors.LandauerErasure.erasureHi]
  have hlog : Real.log 2 < 0.72 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hprod : 0 < bath.kT * (0.72 - Real.log 2) := mul_pos bath.kT_pos (by linarith)
  rw [lossyErasure_heat, hhi]
  nlinarith

/-! ## A feedback loop that extracts work -/

/-- Error-free reading of the region. -/
abbrev regionJoint : Landauer.ProbDist (Bool × Bool) :=
  FeedbackBound.codeReadoutJoint Anchors.SzilardEngine.regionLaw id

/-- After an error-free reading, the state conditioned on the outcome is that outcome. -/
theorem condDist_region (m : Bool) :
    FeedbackBound.condDist regionJoint m = Landauer.ProbDist.pointMass m := by
  ext x
  have hpos := regionLaw_pos m
  have hm : (FeedbackBound.sndMarginal regionJoint).prob m =
      Anchors.SzilardEngine.regionLaw.prob m := by
    rw [show FeedbackBound.sndMarginal regionJoint = Anchors.SzilardEngine.regionLaw from
      Anchors.SzilardEngine.sndMarginal_regionReadout]
  show (if (FeedbackBound.sndMarginal regionJoint).prob m = 0 then
      (FeedbackBound.fstMarginal regionJoint).prob x
    else regionJoint.prob (x, m) / (FeedbackBound.sndMarginal regionJoint).prob m) =
      if x = m then 1 else 0
  rw [hm, if_neg hpos.ne']
  show Anchors.SzilardEngine.regionLaw.prob x * (if m = x then (1 : ℝ) else 0) /
      Anchors.SzilardEngine.regionLaw.prob m = if x = m then 1 else 0
  by_cases h : x = m
  · subst h
    simp [hpos.ne']
  · have h' : ¬ m = x := fun e => h e.symm
    simp [h, h']

/-- The entropy of the region's law exceeds the printed excess `0.062`. -/
theorem region_entropy_gt :
    (62 : ℝ) / 1000 < Landauer.shannonEntropy Anchors.SzilardEngine.regionLaw := by
  have h := Anchors.SzilardEngine.excess_lt_binaryEntropy
  rw [← Anchors.SzilardEngine.regionEntropy_eq_binary] at h
  have hex : (Anchors.SzilardEngine.excess : ℝ) = 62 / 1000 := by
    norm_num [Anchors.SzilardEngine.excess]
  rwa [hex] at h

/-- Heat drawn from the bath per cycle of the feedback loop: `0.031 kT`. -/
def workHeat (bath : Landauer.ThermalBath) : ℝ := bath.kT * (31 / 1000)

theorem workHeat_pos (bath : Landauer.ThermalBath) : 0 < workHeat bath :=
  mul_pos bath.kT_pos (by norm_num)

/-- Relaxing from a known state to the region's law while drawing `0.031 kT` of heat does not
lower total entropy. -/
theorem relax_second_law (bath : Landauer.ThermalBath) (m : Bool) :
    Landauer.gibbsEntropy bath.k Anchors.SzilardEngine.regionLaw -
        Landauer.gibbsEntropy bath.k (FeedbackBound.condDist regionJoint m) +
        bath.entropyChange (-workHeat bath) ≥ 0 := by
  rw [condDist_region, Landauer.gibbsEntropy_pointMass]
  unfold Landauer.gibbsEntropy Landauer.ThermalBath.entropyChange workHeat
    Landauer.ThermalBath.kT
  have hS := region_entropy_gt
  have hk := bath.hk
  have hT := bath.hT.ne'
  have e : -(bath.k * bath.T * (31 / 1000)) / bath.T = -(bath.k * (31 / 1000)) := by
    field_close
  rw [e]
  have hprod : 0 < bath.k *
      (Landauer.shannonEntropy Anchors.SzilardEngine.regionLaw - 31 / 1000) :=
    mul_pos hk (by linarith)
  nlinarith

/-- A feedback loop that reads the region without error and then lets each outcome relax back to
the region's law, drawing `0.031 kT` of heat from the bath and delivering it as work. -/
def workingFeedback (bath : Landauer.ThermalBath) :
    FeedbackBound.FeedbackProcess (X := Bool) (M := Bool) bath where
  E₀ := regionEnergy bath
  E₁ := regionEnergy bath
  joint := regionJoint
  initial_gibbs := by
    rw [show WriteFluctuation.gibbs bath (regionEnergy bath) = Anchors.SzilardEngine.regionLaw
      from gibbs_neg_log bath _ regionLaw_pos]
    exact FeedbackBound.fstMarginal_channelJoint _ _
  drive := fun m =>
    { initial := FeedbackBound.condDist regionJoint m
      final := Anchors.SzilardEngine.regionLaw
      heat := -workHeat bath
      second_law := relax_second_law bath m }
  drive_initial := fun _ => rfl
  workExt := fun m =>
    workHeat bath +
      (FeedbackBound.meanEnergy (FeedbackBound.condDist regionJoint m) (regionEnergy bath) -
        FeedbackBound.meanEnergy Anchors.SzilardEngine.regionLaw (regionEnergy bath))
  first_law := fun m => by
    show workHeat bath +
        (FeedbackBound.meanEnergy (FeedbackBound.condDist regionJoint m) (regionEnergy bath) -
          FeedbackBound.meanEnergy Anchors.SzilardEngine.regionLaw (regionEnergy bath)) +
        -workHeat bath =
      FeedbackBound.meanEnergy (FeedbackBound.condDist regionJoint m) (regionEnergy bath) -
        FeedbackBound.meanEnergy Anchors.SzilardEngine.regionLaw (regionEnergy bath)
    ring

/-- The mean work extracted by the feedback loop is exactly the heat drawn, `0.031 kT`. -/
theorem workingFeedback_meanWork (bath : Landauer.ThermalBath) :
    (workingFeedback bath).meanWorkExt = workHeat bath := by
  unfold FeedbackBound.FeedbackProcess.meanWorkExt
  show ∑ m : Bool, (FeedbackBound.sndMarginal regionJoint).prob m *
      (workHeat bath +
        (FeedbackBound.meanEnergy (FeedbackBound.condDist regionJoint m) (regionEnergy bath) -
          FeedbackBound.meanEnergy Anchors.SzilardEngine.regionLaw (regionEnergy bath))) =
    workHeat bath
  rw [show FeedbackBound.sndMarginal regionJoint = Anchors.SzilardEngine.regionLaw from
    Anchors.SzilardEngine.sndMarginal_regionReadout]
  have hE : ∀ m : Bool,
      FeedbackBound.meanEnergy (FeedbackBound.condDist regionJoint m) (regionEnergy bath) =
        regionEnergy bath m := by
    intro m
    rw [condDist_region]
    show ∑ i : Bool, (if i = m then (1 : ℝ) else 0) * regionEnergy bath i = regionEnergy bath m
    simp
  have hM : FeedbackBound.meanEnergy Anchors.SzilardEngine.regionLaw (regionEnergy bath) =
      Anchors.SzilardEngine.regionLaw.prob true * regionEnergy bath true +
        Anchors.SzilardEngine.regionLaw.prob false * regionEnergy bath false := by
    show ∑ i : Bool, Anchors.SzilardEngine.regionLaw.prob i * regionEnergy bath i = _
    rw [Fintype.sum_bool]
  have h1 : Anchors.SzilardEngine.regionLaw.prob true +
      Anchors.SzilardEngine.regionLaw.prob false = 1 := by
    have h := Anchors.SzilardEngine.regionLaw.sum_eq_one
    rwa [Fintype.sum_bool] at h
  rw [Fintype.sum_bool, hE true, hE false, hM]
  linear_combination
    (workHeat bath -
      (Anchors.SzilardEngine.regionLaw.prob true * regionEnergy bath true +
        Anchors.SzilardEngine.regionLaw.prob false * regionEnergy bath false)) * h1

theorem workingFeedback_deltaF (bath : Landauer.ThermalBath) :
    (workingFeedback bath).deltaF = 0 := by
  unfold FeedbackBound.FeedbackProcess.deltaF
  exact sub_self _

/-- The extracted work plus the free-energy change is strictly below the `0.062 kT` ceiling. -/
theorem workingFeedback_below_ceiling (bath : Landauer.ThermalBath) :
    (workingFeedback bath).meanWorkExt + (workingFeedback bath).deltaF <
      (Anchors.SzilardEngine.excess : ℝ) * bath.kT := by
  rw [workingFeedback_meanWork, workingFeedback_deltaF, add_zero]
  have hk := bath.kT_pos
  have hex : (Anchors.SzilardEngine.excess : ℝ) = 62 / 1000 := by
    norm_num [Anchors.SzilardEngine.excess]
  rw [hex]
  unfold workHeat
  linarith

/-! ## A four-point cosmic-web measure -/

/-- The tensor `diag(1, 1, -1)`: two positive principal values and one negative. -/
def webSaddle : CosmicWebAlphabet.Sym3 :=
  ⟨Matrix.diagonal ![1, 1, -1], Matrix.isSymm_diagonal _⟩

/-- Half a unit of mass on a tensor and half on its negative. -/
def pairMeasure (X : CosmicWebAlphabet.Sym3) : MeasureTheory.Measure CosmicWebAlphabet.Sym3 :=
  (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac X +
    (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (-X)

theorem pairMeasure_univ (X : CosmicWebAlphabet.Sym3) : pairMeasure X Set.univ = 1 := by
  simp [pairMeasure, ENNReal.inv_two_add_inv_two]

theorem pairMeasure_neg (X : CosmicWebAlphabet.Sym3) :
    MeasureTheory.Measure.map (Neg.neg : CosmicWebAlphabet.Sym3 → CosmicWebAlphabet.Sym3)
      (pairMeasure X) = pairMeasure X := by
  unfold pairMeasure
  rw [MeasureTheory.Measure.map_add _ _ CosmicWebAlphabet.measurable_neg_sym3,
    MeasureTheory.Measure.map_smul _ CosmicWebAlphabet.measurable_neg_sym3.aemeasurable,
    MeasureTheory.Measure.map_smul _ CosmicWebAlphabet.measurable_neg_sym3.aemeasurable,
    MeasureTheory.Measure.map_dirac' CosmicWebAlphabet.measurable_neg_sym3,
    MeasureTheory.Measure.map_dirac' CosmicWebAlphabet.measurable_neg_sym3,
    CosmicWebAlphabet.neg_neg_sym3]
  exact add_comm _ _

theorem pairMeasure_singular (X : CosmicWebAlphabet.Sym3) (hX : X.1.det ≠ 0) :
    pairMeasure X CosmicWebAlphabet.singularSet = 0 := by
  have hm : MeasurableSet CosmicWebAlphabet.singularSet :=
    (isClosed_eq (continuous_subtype_val.matrix_det) continuous_const).measurableSet
  have h1 : X ∉ CosmicWebAlphabet.singularSet := hX
  have h2 : (-X) ∉ CosmicWebAlphabet.singularSet := by
    show ¬ ((-X.1).det = 0)
    rw [Matrix.det_neg, Fintype.card_fin]
    exact mul_ne_zero (by norm_num) hX
  simp [pairMeasure, MeasureTheory.Measure.dirac_apply' _ hm, h1, h2]

theorem webOne_det : webOne.1.det ≠ 0 := by
  show (1 : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0
  rw [Matrix.det_one]
  exact one_ne_zero

theorem webSaddle_det : webSaddle.1.det ≠ 0 := by
  show (Matrix.diagonal ![1, 1, -1] : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0
  simp [Matrix.det_diagonal, Fin.prod_univ_three]

/-- A quarter of the mass on each of the identity tensor, its negative, `diag(1, 1, -1)` and its
negative. -/
def mixedWeb : MeasureTheory.Measure CosmicWebAlphabet.Sym3 :=
  (2⁻¹ : ℝ≥0∞) • pairMeasure webOne + (2⁻¹ : ℝ≥0∞) • pairMeasure webSaddle

instance mixedWeb_isProbability : MeasureTheory.IsProbabilityMeasure mixedWeb :=
  ⟨by simp [mixedWeb, pairMeasure_univ, ENNReal.inv_two_add_inv_two]⟩

theorem mixedWeb_neg :
    MeasureTheory.Measure.map (Neg.neg : CosmicWebAlphabet.Sym3 → CosmicWebAlphabet.Sym3)
      mixedWeb = mixedWeb := by
  unfold mixedWeb
  rw [MeasureTheory.Measure.map_add _ _ CosmicWebAlphabet.measurable_neg_sym3,
    MeasureTheory.Measure.map_smul _ CosmicWebAlphabet.measurable_neg_sym3.aemeasurable,
    MeasureTheory.Measure.map_smul _ CosmicWebAlphabet.measurable_neg_sym3.aemeasurable,
    pairMeasure_neg, pairMeasure_neg]

theorem mixedWeb_singular : mixedWeb CosmicWebAlphabet.singularSet = 0 := by
  simp [mixedWeb, pairMeasure_singular _ webOne_det, pairMeasure_singular _ webSaddle_det]

/-- The measure gives positive mass to `diag(1, 1, -1)`, a tensor that is neither the identity
nor its negative. -/
theorem mixedWeb_saddle_pos : 0 < mixedWeb {webSaddle} := by
  have hd : MeasureTheory.Measure.dirac webSaddle ({webSaddle} : Set CosmicWebAlphabet.Sym3) = 1 :=
    MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton _)
  rw [pos_iff_ne_zero]
  intro h0
  simp [mixedWeb, pairMeasure, hd] at h0

/-- The tensor `diag(1, 1, -1)` differs from the identity tensor and from its negative. -/
theorem webSaddle_ne : webSaddle ≠ webOne ∧ webSaddle ≠ -webOne := by
  constructor
  · intro h
    have h22 := congrFun (congrFun (congrArg Subtype.val h) 2) 2
    simp [webSaddle, webOne] at h22
    norm_num at h22
  · intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp [webSaddle, webOne] at h00
    norm_num at h00

/-! ## A dissipative cascade with two alternating cycles -/

/-- A one-bit write-and-reset cycle with blank state `b` whose reset releases `q` more than the
reversible heat. -/
def markedCycle (bath : Landauer.ThermalBath) (b : Bool) (q : ℝ) (hq : 0 ≤ q) :
    Landauer.BitRegistrationCycle bath where
  blank := b
  write := RecordPrice.idealBitCopy bath Landauer.ProbDist.uniformBit b
  write_init := rfl
  write_final := rfl
  reset := BitPriceUniform.excessBitReset bath b q hq
  reset_init := rfl
  reset_final := rfl

theorem markedCycle_totalHeat (bath : Landauer.ThermalBath) (b : Bool) (q : ℝ) (hq : 0 ≤ q) :
    (markedCycle bath b q hq).totalHeat = BitPriceUniform.landauerBitPrice bath + q := by
  show (0 : ℝ) + (BitPriceUniform.landauerBitPrice bath + q) = _
  rw [zero_add]

/-- The reversible copy produces no entropy, whatever the blank state. -/
theorem copy_production (bath : Landauer.ThermalBath) (b : Bool) :
    BitPriceUniform.entropyProduction
      (RecordPrice.idealBitCopy bath Landauer.ProbDist.uniformBit b) = 0 := by
  show bath.k * Landauer.shannonEntropy (Landauer.ProbDist.copyDist Landauer.ProbDist.uniformBit) -
      bath.k * Landauer.shannonEntropy
        (Landauer.ProbDist.uniformBit.prod (Landauer.ProbDist.pointMass b)) +
      bath.entropyChange 0 = 0
  rw [Landauer.shannonEntropy_copyDist, Landauer.shannonEntropy_prod_pointMass]
  unfold Landauer.ThermalBath.entropyChange
  simp

/-- The reset with excess heat `q` produces entropy `q / T`, whatever the blank state. -/
theorem reset_production (bath : Landauer.ThermalBath) (b : Bool) (q : ℝ) (hq : 0 ≤ q) :
    BitPriceUniform.entropyProduction (BitPriceUniform.excessBitReset bath b q hq) =
      q / bath.T := by
  show bath.k * Landauer.shannonEntropy (Landauer.ProbDist.pointMass b) -
      bath.k * Landauer.shannonEntropy Landauer.ProbDist.uniformBit +
      (bath.k * bath.T * Real.log 2 + q) / bath.T = q / bath.T
  rw [Landauer.shannonEntropy_pointMass, Landauer.shannonEntropy_uniformBit]
  have hT : bath.T ≠ 0 := bath.hT.ne'
  field_simp [hT]
  ring

theorem markedCycle_write_shape (bath : Landauer.ThermalBath) (b : Bool) (q : ℝ) (hq : 0 ≤ q) :
    OneInterface.dimlessWriteExcess (markedCycle bath b q hq) =
      OneInterface.dimlessWriteExcess (markedCycle bath false q hq) := by
  show BitPriceUniform.entropyProduction
        (RecordPrice.idealBitCopy bath Landauer.ProbDist.uniformBit b) / _ =
      BitPriceUniform.entropyProduction
        (RecordPrice.idealBitCopy bath Landauer.ProbDist.uniformBit false) / _
  rw [copy_production, copy_production]

theorem markedCycle_reset_shape (bath : Landauer.ThermalBath) (b : Bool) (q : ℝ) (hq : 0 ≤ q) :
    OneInterface.dimlessResetExcess (markedCycle bath b q hq) =
      OneInterface.dimlessResetExcess (markedCycle bath false q hq) := by
  show BitPriceUniform.entropyProduction (BitPriceUniform.excessBitReset bath b q hq) / _ =
      BitPriceUniform.entropyProduction (BitPriceUniform.excessBitReset bath false q hq) / _
  rw [reset_production, reset_production]

theorem lossyHeat_pos (bath : Landauer.ThermalBath) {q : ℝ} (hq : 0 ≤ q) :
    0 < (BitPriceUniform.landauerBitPrice bath + q) * 1 := by
  have h := BitPriceUniform.landauerBitPrice_pos bath
  linarith

/-- Velocity amplitude at wavenumber `k` for unit record flux and heat `kT ln 2 + q` per bit. -/
def lossySpeed (bath : Landauer.ThermalBath) (q k : ℝ) : ℝ :=
  ((BitPriceUniform.landauerBitPrice bath + q) * 1 / k) ^ ((1 : ℝ) / 3)

theorem lossySpeed_pos (bath : Landauer.ThermalBath) {q : ℝ} (hq : 0 ≤ q) {k : ℝ} (hk : 0 < k) :
    0 < lossySpeed bath q k :=
  Real.rpow_pos_of_pos (div_pos (lossyHeat_pos bath hq) hk) _

theorem lossySpeed_flux (bath : Landauer.ThermalBath) {q : ℝ} (hq : 0 ≤ q) {k : ℝ}
    (hk : 0 < k) :
    lossySpeed bath q k ^ 2 / (1 / (k * lossySpeed bath q k)) =
      (BitPriceUniform.landauerBitPrice bath + q) * 1 :=
  cube_flux (lossyHeat_pos bath hq) hk rfl

/-- Shell cascade in which even shells reset to `false` and odd shells to `true`, every reset
releasing `q` above the reversible heat. -/
def lossyShells (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) (κ : ℝ) (hκ : 0 < κ) :
    BitPriceUniform.SingleBathCascade bath where
  cascade := unitShells
  ledger := unitLedger
  shellCycle := fun n => markedCycle bath n.bodd q hq
  u := fun n => lossySpeed bath q (unitShells.k n)
  hu := fun n => lossySpeed_pos bath hq (unitShells.k_pos n)
  tau := fun n => 1 / (unitShells.k n * lossySpeed bath q (unitShells.k n))
  htau := fun n =>
    div_pos one_pos (mul_pos (unitShells.k_pos n) (lossySpeed_pos bath hq (unitShells.k_pos n)))
  quadratic_tau := fun _ => rfl
  flux_eq := fun n =>
    (lossySpeed_flux bath hq (unitShells.k_pos n)).trans
      (congrArg (fun h : ℝ => h * 1) (markedCycle_totalHeat bath n.bodd q hq).symm)
  nu := lossySpeed bath q κ / κ
  hnu := div_pos (lossySpeed_pos bath hq hκ) hκ

/-- The cascade closed at cutoff wavenumber `κ`. -/
def lossyCascade (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) (κ : ℝ) (hκ : 0 < κ) :
    BitPriceUniform.SingleBathCutoffCascade bath where
  toSingleBathCascade := lossyShells bath q hq κ hκ
  k_d := κ
  hk_d := hκ
  u_d := lossySpeed bath q κ
  hu_d := lossySpeed_pos bath hq hκ
  tau_d := 1 / (κ * lossySpeed bath q κ)
  htau_d := div_pos one_pos (mul_pos hκ (lossySpeed_pos bath hq hκ))
  cutoffCycle := markedCycle bath false q hq
  cutoff_quadratic_tau := rfl
  cutoff_flux_eq :=
    (lossySpeed_flux bath hq hκ).trans
      (congrArg (fun h : ℝ => h * 1) (markedCycle_totalHeat bath false q hq).symm)
  cutoff_reset_balance := by
    show lossySpeed bath q κ / κ * κ ^ 2 = 1 / (1 / (κ * lossySpeed bath q κ))
    rw [one_div_one_div, pow_two, ← mul_assoc, div_mul_cancel₀ _ hκ.ne']
    exact mul_comm _ _

/-- Every shell and the cutoff have the dimensionless shape of the `false`-blank cycle. -/
def lossyInterface (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) (κ : ℝ) (hκ : 0 < κ) :
    OneInterface.SelfSimilarCutoffInterface (lossyCascade bath q hq κ hκ) where
  interface :=
    { template := markedCycle bath false q hq
      tauRef := 1
      htauRef := one_pos
      energyRef := 1
      henergyRef := one_pos
      timeExp := -((2 : ℝ) / 3)
      energyExp := -((2 : ℝ) / 3) }
  write_shape_eq := fun n => markedCycle_write_shape bath n.bodd q hq
  reset_shape_eq := fun n => markedCycle_reset_shape bath n.bodd q hq
  cutoff_write_shape_eq := rfl
  cutoff_reset_shape_eq := rfl

theorem lossyCascade_cutoffRatio (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) (κ : ℝ)
    (hκ : 0 < κ) : (lossyCascade bath q hq κ hκ).cutoffRatio = κ := by
  show κ * (1 / 1) = κ
  rw [div_one, mul_one]

/-- With cutoff ratio `T + 1`, the flow number of the dissipative cascade exceeds `T`. -/
theorem lossyCascade_reynolds_gt (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) {T : ℝ}
    (hT : 0 < T) (hκ : 0 < T + 1) : T < (lossyCascade bath q hq (T + 1) hκ).reynolds := by
  have hratio :
      (lossyCascade bath q hq (T + 1) hκ).cutoffRatio =
        (lossyCascade bath q hq (T + 1) hκ).reynolds ^ ((3 : ℝ) / 4) :=
    OneInterface.selfSimilarCutoff_ratio_eq (lossyInterface bath q hq (T + 1) hκ)
  rw [lossyCascade_cutoffRatio] at hratio
  have hRe : 0 < (lossyCascade bath q hq (T + 1) hκ).reynolds :=
    (lossyCascade bath q hq (T + 1) hκ).toSingleBathCascade.reynolds_pos
  by_contra hcon
  have hle : (lossyCascade bath q hq (T + 1) hκ).reynolds ≤ T := not_lt.mp hcon
  have h1 : (lossyCascade bath q hq (T + 1) hκ).reynolds ^ ((3 : ℝ) / 4) ≤ T ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hRe.le hle (by norm_num)
  have h2 : T ^ ((3 : ℝ) / 4) < (T + 1) ^ ((3 : ℝ) / 4) :=
    Real.rpow_lt_rpow hT.le (by linarith) (by norm_num)
  have h3 : (T + 1) ^ ((3 : ℝ) / 4) ≤ (T + 1) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_one] at h3
  rw [← hratio] at h1
  linarith

/-! ## A force profile off the inverse-square law -/

/-- The profile `5 / (4 r²)` lies within one half of the inverse-square profile `1 / r²`. -/
theorem off_law_fit (r : ℝ) : |5 / 4 * (1 / r ^ 2) - 1 / r ^ 2| ≤ 1 / 2 * (1 / r ^ 2) := by
  have hy : 0 ≤ 1 / r ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-! ## A curved chart carrying stress

The metric is `exp (-a (x₀² + x₁²))` times the flat one. At the chart centre it is the flat
metric with vanishing first derivatives, its Ricci tensor is `diag(2a, 2a, 0, 0)`, and its
scalar curvature and the first derivatives of its scalar curvature vanish there. -/

section CurvedChart

open Unification.Geometry Unification.Jacobson
open scoped ContDiff

theorem ev_C (p : Vec 4) (r : ℝ) : ev p (C r : Scalar 4) = r := rfl

theorem val_two4 : ((2 : Fin 4) : ℕ) = 2 := rfl

theorem val_three4 : ((3 : Fin 4) : ℕ) = 3 := rfl

/-- A coordinate as a smooth function. -/
def coordS (j : Fin 4) : Scalar 4 :=
  ⟨fun p => p j, (show ContDiff ℝ ∞ (fun p : Vec 4 => p j) from
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).contDiff)⟩

theorem ev_coordS (p : Vec 4) (j : Fin 4) : ev p (coordS j) = p j := rfl

theorem D_coordS (i j : Fin 4) : D i (coordS j) = C (if j = i then 1 else 0) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun p : Vec 4 => p j) x (Pi.single i 1) = if j = i then 1 else 0
  rw [(hasFDerivAt_apply j x).fderiv]
  simp [Pi.single_apply]

/-- The exponential of a smooth function. -/
def expS (f : Scalar 4) : Scalar 4 :=
  ⟨fun p => Real.exp (f.val p), Real.contDiff_exp.comp (show ContDiff ℝ ∞ f.val from f.property)⟩

theorem D_expS (i : Fin 4) (f : Scalar 4) : D i (expS f) = expS f * D i f := by
  apply Subtype.ext
  funext x
  have hf : DifferentiableAt ℝ f.val x :=
    (show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) x
  change fderiv ℝ (fun y => Real.exp (f.val y)) x (Pi.single i 1) =
    Real.exp (f.val x) * fderiv ℝ f.val x (Pi.single i 1)
  rw [fderiv_exp hf]
  rfl

theorem expS_mul_neg (f : Scalar 4) : expS f * expS (-f) = 1 := by
  apply Subtype.ext
  funext x
  change Real.exp (f.val x) * Real.exp (-(f.val x)) = 1
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The exponent `-a (x₀² + x₁²)`. -/
def quadS (a : ℝ) : Scalar 4 := C (-a) * (coordS 0 * coordS 0 + coordS 1 * coordS 1)

/-- Its gradient. -/
def gradS (a : ℝ) (i : Fin 4) : Scalar 4 :=
  C (-2 * a * (if (0 : Fin 4) = i then 1 else 0)) * coordS 0 +
    C (-2 * a * (if (1 : Fin 4) = i then 1 else 0)) * coordS 1

/-- Its constant matrix of second derivatives. -/
def hessR (a : ℝ) (i j : Fin 4) : ℝ :=
  -2 * a * (if (0 : Fin 4) = i then 1 else 0) * (if (0 : Fin 4) = j then 1 else 0) +
    -2 * a * (if (1 : Fin 4) = i then 1 else 0) * (if (1 : Fin 4) = j then 1 else 0)

theorem D_quadS (a : ℝ) (i : Fin 4) : D i (quadS a) = gradS a i := by
  simp only [quadS, D_mul, D_const, D_coordS, zero_mul, zero_add, map_add]
  apply Subtype.ext
  funext x
  change (-a) * ((if (0 : Fin 4) = i then (1 : ℝ) else 0) * x 0 +
        x 0 * (if (0 : Fin 4) = i then (1 : ℝ) else 0) +
        ((if (1 : Fin 4) = i then (1 : ℝ) else 0) * x 1 +
          x 1 * (if (1 : Fin 4) = i then (1 : ℝ) else 0))) =
      (-2 * a * (if (0 : Fin 4) = i then 1 else 0)) * x 0 +
        (-2 * a * (if (1 : Fin 4) = i then 1 else 0)) * x 1
  ring

theorem D_gradS (a : ℝ) (i j : Fin 4) : D j (gradS a i) = C (hessR a i j) := by
  simp only [gradS, D_mul, D_const, D_coordS, zero_mul, zero_add, map_add]
  rfl

theorem ev_gradS_zero (a : ℝ) (i : Fin 4) : ev 0 (gradS a i) = 0 := by
  show (-2 * a * (if (0 : Fin 4) = i then 1 else 0)) * (0 : ℝ) +
    (-2 * a * (if (1 : Fin 4) = i then 1 else 0)) * (0 : ℝ) = 0
  ring

/-- The conformal factor. -/
def confW (a : ℝ) : Scalar 4 := expS (quadS a)

/-- Its reciprocal. -/
def confV (a : ℝ) : Scalar 4 := expS (-quadS a)

theorem confW_mul_confV (a : ℝ) : confW a * confV a = 1 := expS_mul_neg (quadS a)

theorem ev_confW_mul_confV (a : ℝ) (p : Vec 4) : ev p (confW a) * ev p (confV a) = 1 := by
  rw [← map_mul, confW_mul_confV, map_one]

theorem D_confW (a : ℝ) (i : Fin 4) : D i (confW a) = confW a * gradS a i := by
  unfold confW
  rw [D_expS, D_quadS]

theorem D_confV (a : ℝ) (i : Fin 4) : D i (confV a) = confV a * -gradS a i := by
  unfold confV
  rw [D_expS, map_neg, D_quadS]

theorem ev_confW_zero (a : ℝ) : ev 0 (confW a) = 1 := by
  show Real.exp ((-a) * ((0 : ℝ) * 0 + 0 * 0)) = 1
  rw [show (-a) * ((0 : ℝ) * 0 + 0 * 0) = 0 by ring, Real.exp_zero]

theorem ev_confV_zero (a : ℝ) : ev 0 (confV a) = 1 := by
  have h := ev_confW_mul_confV a 0
  rw [ev_confW_zero, one_mul] at h
  exact h

/-- The metric `exp (-a (x₀² + x₁²))` times the flat metric. -/
def curvedMetric (a : ℝ) : Metric 4 where
  g i j := confW a * C (minkowskiMatrix 4 i j)
  inv i j := confV a * C (minkowskiMatrix 4 i j)
  symm i j := congrArg (fun r => confW a * C r) ((minkowskiMatrix_isSymm 4).apply j i)
  invSymm i j := congrArg (fun r => confV a * C r) ((minkowskiMatrix_isSymm 4).apply j i)
  inverse := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    funext p
    let G : Tensor 4 := fun i j => confW a * C (minkowskiMatrix 4 i j)
    let H : Tensor 4 := fun i j => confV a * C (minkowskiMatrix 4 i j)
    change ev p ((G * H) i j) = ev p ((1 : Tensor 4) i j)
    rw [Matrix.mul_apply, map_sum]
    have hterm : ∀ e : Fin 4,
        ev p (G i e * H e j) = minkowskiMatrix 4 i e * minkowskiMatrix 4 e j := by
      intro e
      show ev p (confW a * C (minkowskiMatrix 4 i e) * (confV a * C (minkowskiMatrix 4 e j))) = _
      simp only [map_mul, ev_C]
      linear_combination
        (minkowskiMatrix 4 i e * minkowskiMatrix 4 e j) * ev_confW_mul_confV a p
    rw [Finset.sum_congr rfl fun e _ => hterm e]
    change (minkowskiMatrix 4 * minkowskiMatrix 4) i j = ev p ((1 : Tensor 4) i j)
    rw [minkowskiMatrix_mul_self]
    by_cases hab : i = j <;> simp [Matrix.one_apply, hab]

theorem curved_normal (a : ℝ) : NormalAt (curvedMetric a) 0 where
  metric_at i e := by
    show ev 0 (confW a * C (minkowskiMatrix 4 i e)) = _
    rw [map_mul, ev_confW_zero, one_mul]
    change minkowskiMatrix 4 i e = _
    by_cases h : i = e <;> simp [minkowskiMatrix, sign, h]
  dg_zero i b c := by
    show ev 0 (D i (confW a * C (minkowskiMatrix 4 b c))) = 0
    rw [D_mul, D_const, mul_zero, add_zero, D_confW, map_mul, map_mul, ev_gradS_zero]
    ring

/-- Second derivatives of the metric components at the chart centre. -/
theorem g_d2 (a : ℝ) (i j b c : Fin 4) :
    ev 0 (D i (D j ((curvedMetric a).g b c))) = hessR a j i * minkowskiMatrix 4 b c := by
  show ev 0 (D i (D j (confW a * C (minkowskiMatrix 4 b c)))) = _
  simp only [D_mul, D_const, D_confW, D_gradS, mul_zero, add_zero, zero_mul, map_mul, map_add,
    ev_confW_zero, ev_gradS_zero, ev_C] <;> ring

/-- Third derivatives of the metric components vanish at the chart centre. -/
theorem g_d3 (a : ℝ) (i j k b c : Fin 4) :
    ev 0 (D i (D j (D k ((curvedMetric a).g b c)))) = 0 := by
  show ev 0 (D i (D j (D k (confW a * C (minkowskiMatrix 4 b c))))) = 0
  simp only [D_mul, D_const, D_confW, D_gradS, mul_zero, add_zero, zero_mul, map_mul, map_add,
    ev_confW_zero, ev_gradS_zero, ev_C] <;> ring

/-- First derivatives of the connection coefficients at a normal point. -/
theorem gamma_partial_normal {m : Metric 4} {p : Vec 4} (n : NormalAt m p) (i a b c : Fin 4) :
    ev p (D i (gamma m a b c)) = sign a * ev p (D i (firstKind m a b c)) := by
  simp [gamma, n.inverse_at, inverse_partial_zero n, firstKind_zero n, ite_mul]

/-- The Ricci tensor at a normal point, in second derivatives of the metric. -/
theorem ricci_normal {m : Metric 4} {p : Vec 4} (n : NormalAt m p) (b t : Fin 4) :
    ev p (ricci m b t) =
      ∑ r, sign r * (ev p (D r (firstKind m r t b)) - ev p (D t (firstKind m r r b))) := by
  simp [ricci, riemann, gamma_zero n, gamma_partial_normal n, mul_sub]

theorem fk_d1 (a : ℝ) (i e b c : Fin 4) :
    ev 0 (D i (firstKind (curvedMetric a) e b c)) =
      1 / 2 * (hessR a b i * minkowskiMatrix 4 e c + hessR a c i * minkowskiMatrix 4 e b -
        hessR a e i * minkowskiMatrix 4 b c) := by
  simp only [firstKind, D_mul, D_const, zero_mul, zero_add, map_mul, map_add, map_sub, ev_C,
    g_d2] <;> ring

/-- The Ricci tensor of the curved chart at its centre. -/
theorem curved_ricci (a : ℝ) :
    atPoint 0 (ricci (curvedMetric a)) = Matrix.diagonal ![2 * a, 2 * a, 0, 0] := by
  ext b t
  show ev 0 (ricci (curvedMetric a) b t) = _
  rw [ricci_normal (curved_normal a)]
  simp only [fk_d1, Fin.sum_univ_four]
  fin_cases b <;> fin_cases t <;>
    simp [hessR, sign, minkowskiMatrix, Matrix.diagonal_apply, val_two4, val_three4] <;> ring

/-- The first derivatives of the scalar curvature vanish at the chart centre. -/
theorem curved_dscalar (a : ℝ) (b : Fin 4) :
    ev 0 (D b (scalarCurvature (curvedMetric a))) = 0 := by
  rw [scalar_partial_normal (curved_normal a)]
  simp only [ricci_partial_normal (curved_normal a), ricciJetTerm]
  simp [firstKind, g_d3, ev_C]

theorem curved_trace (a : ℝ) : minkowskiTrace (atPoint 0 (ricci (curvedMetric a))) = 0 := by
  rw [curved_ricci]
  simp [minkowskiTrace, minkowskiMatrix, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_four, val_two4, val_three4] <;> ring

/-- For a null direction `u`, the field `exp (a (x₀² + x₁²)) u` is null in the curved chart. -/
theorem curved_null (a : ℝ) (u : Vec 4) (hu : IsNull u) (x : Vec 4) :
    ev x (tangentSquare (curvedMetric a) (fun c => confV a * C (u c))) = 0 := by
  show ev x (∑ i, ∑ j, confW a * C (minkowskiMatrix 4 i j) * (confV a * C (u i)) *
    (confV a * C (u j))) = 0
  have hN : ∑ i, ∑ j, u i * (minkowskiMatrix 4 i j * u j) = 0 := by
    have h := hu.1
    simpa only [minkowskiForm, dotProduct, Matrix.mulVec, Finset.mul_sum] using h
  have hterm : ∀ i : Fin 4,
      ev x (∑ j, confW a * C (minkowskiMatrix 4 i j) * (confV a * C (u i)) *
        (confV a * C (u j))) =
      (ev x (confW a) * ev x (confV a) * ev x (confV a)) *
        ∑ j, u i * (minkowskiMatrix 4 i j * u j) := by
    intro i
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, ev_C]
    ring
  rw [map_sum, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, hN, mul_zero]

/-- That field is affinely geodesic in the curved chart. -/
theorem curved_geodesic (a : ℝ) (u : Vec 4) (hu : IsNull u) (c : Fin 4) :
    acceleration (curvedMetric a) (fun c => confV a * C (u c)) c = 0 := by
  apply Subtype.ext
  funext x
  change ev x (acceleration (curvedMetric a) (fun c => confV a * C (u c)) c) = 0
  have hwv := ev_confW_mul_confV a x
  have hN : -(u 0 * u 0) + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 = 0 := by
    have h := hu.1
    simp [minkowskiForm, dotProduct, Matrix.mulVec, Fin.sum_univ_four, minkowskiMatrix,
      Matrix.diagonal_apply, val_two4, val_three4] at h
    linarith
  simp only [acceleration, deformation, gamma, firstKind, curvedMetric, map_sum, map_mul,
    map_add, map_sub, map_neg, ev_C, D_mul, D_const, D_confW, D_confV, mul_zero, add_zero,
    zero_mul, zero_add, Fin.sum_univ_four]
  generalize ev x (confW a) = w at hwv ⊢
  generalize ev x (confV a) = v at hwv ⊢
  generalize ev x (gradS a 0) = l0
  generalize ev x (gradS a 1) = l1
  generalize ev x (gradS a 2) = l2
  generalize ev x (gradS a 3) = l3
  fin_cases c <;> simp [minkowskiMatrix, Matrix.diagonal_apply, val_two4, val_three4]
  · linear_combination
      (v ^ 2 * u 0 * (u 0 * l0 + u 1 * l1 + u 2 * l2 + u 3 * l3)) * hwv +
        (1 / 2 * v ^ 3 * w * l0) * hN
  · linear_combination
      (v ^ 2 * u 1 * (u 0 * l0 + u 1 * l1 + u 2 * l2 + u 3 * l3)) * hwv -
        (1 / 2 * v ^ 3 * w * l1) * hN
  · linear_combination
      (v ^ 2 * u 2 * (u 0 * l0 + u 1 * l1 + u 2 * l2 + u 3 * l3)) * hwv -
        (1 / 2 * v ^ 3 * w * l2) * hN
  · linear_combination
      (v ^ 2 * u 3 * (u 0 * l0 + u 1 * l1 + u 2 * l2 + u 3 * l3)) * hwv -
        (1 / 2 * v ^ 3 * w * l3) * hN

/-- Its covariant gradient vanishes at the chart centre. -/
theorem curved_deformation_zero (a : ℝ) (u : Vec 4) :
    atPoint 0 (deformation (curvedMetric a) (fun c => confV a * C (u c))) = 0 := by
  ext c i
  show ev 0 (D i (confV a * C (u c)) +
    ∑ b, gamma (curvedMetric a) c i b * (confV a * C (u b))) = 0
  simp [gamma_zero (curved_normal a), D_confV, ev_gradS_zero]

/-- A null generator of the curved chart through each null direction at the centre. -/
def curvedGenerator (a : ℝ) (u : Vec 4) (hu : IsNull u) : Equilibrium (curvedMetric a) 0 u where
  k c := confV a * C (u c)
  tangent := by
    funext c
    show ev 0 (confV a * C (u c)) = u c
    rw [map_mul, ev_confV_zero, one_mul]
    rfl
  nonzero := hu.2
  null_near := Filter.Eventually.of_forall fun x => curved_null a u hu x
  geodesic c := by
    rw [curved_geodesic a u hu c]
    exact Filter.Eventually.of_forall fun _ => rfl
  screen_zero v _ := ⟨0, by rw [curved_deformation_zero a u, Matrix.zero_mulVec, zero_smul]⟩

end CurvedChart

/-! ## A region with one flat chart and one curved chart -/

section MatterRegion

open Unification.Geometry Unification.Jacobson

/-- Two charts: `false` is the flat chart, `true` is the curved chart with parameter `a`. -/
def mixedFrames (a : ℝ) : Frames Bool 4 where
  metric b := cond b (curvedMetric a) (flatMetric 4)
  origin _ := 0
  normal b := by
    cases b
    · exact flat_normal 0
    · exact curved_normal a

theorem mixedFrames_metric_false (a : ℝ) : (mixedFrames a).metric false = flatMetric 4 := rfl

theorem mixedFrames_metric_true (a : ℝ) : (mixedFrames a).metric true = curvedMetric a := rfl

theorem mixedFrames_origin (a : ℝ) (x : Bool) : (mixedFrames a).origin x = 0 := rfl

theorem mixedFrames_R_false (a : ℝ) : (mixedFrames a).R false = 0 := by
  show atPoint 0 (ricci (flatMetric 4)) = 0
  ext i j
  simp [atPoint]

theorem mixedFrames_R_true (a : ℝ) :
    (mixedFrames a).R true = Matrix.diagonal ![2 * a, 2 * a, 0, 0] :=
  curved_ricci a

theorem mixedFrames_trace (a : ℝ) (x : Bool) : minkowskiTrace ((mixedFrames a).R x) = 0 := by
  cases x
  · rw [mixedFrames_R_false]
    simp [minkowskiTrace]
  · exact curved_trace a

theorem minkowskiTrace_add (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    minkowskiTrace (A + B) = minkowskiTrace A + minkowskiTrace B := by
  unfold minkowskiTrace
  rw [Matrix.mul_add, Matrix.trace_add]

theorem minkowskiTrace_smul (τ : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    minkowskiTrace (τ • A) = τ * minkowskiTrace A := by
  unfold minkowskiTrace
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- In each chart the divergence of the Ricci tensor vanishes at the centre. -/
theorem mixed_div_zero (a : ℝ) (x : Bool) (b : Fin 4) :
    ev ((mixedFrames a).origin x)
      (divTensor ((mixedFrames a).metric x) (ricci ((mixedFrames a).metric x)) b) = 0 := by
  rw [mixedFrames_origin]
  cases x
  · rw [mixedFrames_metric_false]
    simp [divTensor]
  · rw [mixedFrames_metric_true, contracted_bianchi_normal (curved_normal a), curved_dscalar,
      mul_zero]

/-- In each chart the first derivatives of the scalar curvature vanish at the centre. -/
theorem mixed_dscalar_zero (a : ℝ) (x : Bool) (b : Fin 4) :
    ev ((mixedFrames a).origin x) (D b (scalarCurvature ((mixedFrames a).metric x))) = 0 := by
  rw [mixedFrames_origin]
  cases x
  · rw [mixedFrames_metric_false]
    simp [scalarCurvature]
  · rw [mixedFrames_metric_true, curved_dscalar]

theorem scalarMetric_trace (f : Bool → ℝ) (x : Bool) :
    minkowskiTrace (scalarMetricField 4 f x) / 4 = f x := by
  change minkowskiTrace (f x • minkowskiMatrix 4) / 4 = f x
  rw [minkowskiTrace_smul, minkowskiTrace_minkowskiMatrix]
  push_cast
  ring

/-- Difference from the value at the flat chart. -/
def baseDifference : (Bool → ℝ) →ₗ[ℝ] (Bool → Vec 4) where
  toFun f x _ := f x - f false
  map_add' f g := by
    funext x b
    change (f x + g x) - (f false + g false) = (f x - f false) + (g x - g false)
    ring
  map_smul' r f := by
    funext x b
    change r * f x - r * f false = r * (f x - f false)
    ring

/-- Difference of the normalised traces from the flat chart. -/
def traceDiv : (Bool → Matrix (Fin 4) (Fin 4) ℝ) →ₗ[ℝ] (Bool → Vec 4) where
  toFun A x _ := minkowskiTrace (A x) / 4 - minkowskiTrace (A false) / 4
  map_add' A B := by
    funext x b
    change minkowskiTrace (A x + B x) / 4 - minkowskiTrace (A false + B false) / 4 =
      (minkowskiTrace (A x) / 4 - minkowskiTrace (A false) / 4) +
        (minkowskiTrace (B x) / 4 - minkowskiTrace (B false) / 4)
    rw [minkowskiTrace_add, minkowskiTrace_add]
    ring
  map_smul' r A := by
    funext x b
    change minkowskiTrace (r • A x) / 4 - minkowskiTrace (r • A false) / 4 =
      r * (minkowskiTrace (A x) / 4 - minkowskiTrace (A false) / 4)
    rw [minkowskiTrace_smul, minkowskiTrace_smul]
    ring

theorem traceDiv_apply (A : Bool → Matrix (Fin 4) (Fin 4) ℝ) (x : Bool) (b : Fin 4) :
    traceDiv A x b = minkowskiTrace (A x) / 4 - minkowskiTrace (A false) / 4 := rfl

theorem baseDifference_apply (f : Bool → ℝ) (x : Bool) (b : Fin 4) :
    baseDifference f x b = f x - f false := rfl

theorem region_div_in_frame (a : ℝ) (x : Bool) (b : Fin 4) :
    traceDiv (mixedFrames a).R x b =
      ev ((mixedFrames a).origin x)
        (divTensor ((mixedFrames a).metric x) (ricci ((mixedFrames a).metric x)) b) := by
  rw [mixed_div_zero, traceDiv_apply, mixedFrames_trace, mixedFrames_trace, sub_self]

theorem region_dtrace_in_frame (a : ℝ) (x : Bool) (b : Fin 4) :
    baseDifference (fun y => minkowskiTrace ((mixedFrames a).R y)) x b =
      ev ((mixedFrames a).origin x) (D b (scalarCurvature ((mixedFrames a).metric x))) := by
  rw [mixed_dscalar_zero, baseDifference_apply, mixedFrames_trace, mixedFrames_trace, sub_self]

theorem region_conserved (a τ : ℝ) : traceDiv (fun x => τ • (mixedFrames a).R x) = 0 := by
  funext x b
  show traceDiv (fun x => τ • (mixedFrames a).R x) x b = 0
  rw [traceDiv_apply, minkowskiTrace_smul, minkowskiTrace_smul, mixedFrames_trace,
    mixedFrames_trace, sub_self]

theorem region_div_scalar_metric (f : Bool → ℝ) :
    traceDiv (scalarMetricField 4 f) = baseDifference f := by
  funext x b
  rw [traceDiv_apply, scalarMetric_trace, scalarMetric_trace, baseDifference_apply]

theorem region_connected_const (f : Bool → ℝ) (hf : baseDifference f = 0) :
    ∃ c : ℝ, ∀ x, f x = c := by
  refine ⟨f false, fun x => sub_eq_zero.mp ?_⟩
  have h := congrFun (congrFun hf x) (0 : Fin 4)
  rw [baseDifference_apply] at h
  exact h

/-- The two-chart region. Its stress is `τ` times the Ricci tensor of each chart: zero on the
flat chart and `τ diag(2a, 2a, 0, 0)` on the curved chart. -/
def matterRegion (a τ : ℝ) : Region Bool 4 :=
  Region.mk (toFrames := mixedFrames a) (T := fun x => τ • (mixedFrames a).R x)
    (div := traceDiv) (extDeriv := baseDifference)
    (div_in_frame := region_div_in_frame a)
    (dtrace_in_frame := region_dtrace_in_frame a)
    (conserved := region_conserved a τ)
    (div_scalar_metric := region_div_scalar_metric)
    (connected_const := region_connected_const)

end MatterRegion

section MatterField

open Unification.Geometry Unification.Jacobson

/-- Stress per unit Ricci curvature for which the horizon ledgers balance: `η / (2π)`. -/
def stressScale (η : ℝ) : ℝ := η / (2 * Real.pi)

/-- Measurer field on the two-chart region: unit resolution and constants, heat flux equal to
the stress contracted twice with the generator. -/
def matterMeasurerField (a η : ℝ) (hη : 0 < η) :
    MeasuredSpacetime.MeasurerField (matterRegion a (stressScale η)) where
  ℓ := fun _ => 1
  ℓ_pos := fun _ => one_pos
  c := 1
  c_pos := one_pos
  η := η
  η_pos := hη
  ħ := 1
  ħ_pos := one_pos
  pencil := 1
  pencil_pos := one_pos
  deltaQ := fun x u => ((1 : ℝ) / 1 * 1) * (u ⬝ᵥ ((matterRegion a (stressScale η)).T x *ᵥ u))
  T_symm := fun x =>
    (ricci_at_symmetric ((mixedFrames a).metric x) ((mixedFrames a).origin x)).smul _
  generators := fun x u hu => by
    cases x
    · exact flatEquilibrium 0 u hu
    · exact curvedGenerator a u hu
  heat_flux := fun _ _ _ => rfl

theorem matter_registrar_kT (a η : ℝ) (hη : 0 < η) (x : Bool) :
    (Chain.horizonRegistrar (matterMeasurerField a η hη).toPencils x).kT =
      ((matterMeasurerField a η hη).measurer x).temperature := by
  rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT,
    (matterMeasurerField a η hη).measurer_temperature_eq_TU x]

/-- Every horizon ledger of the two-chart region balances. On the curved chart both sides are
`(η / 2π)` times the Ricci tensor contracted twice with the generator. -/
theorem matter_ledgersBalance (a η : ℝ) (hη : 0 < η) (x : Bool) :
    MeasuredSpacetime.registrationLedger ((matterMeasurerField a η hη).measurer x)
      (Chain.horizonRegistrar (matterMeasurerField a η hη).toPencils x) := by
  rw [MeasuredSpacetime.registrationLedger_iff_ledger _ _ (matter_registrar_kT a η hη x)]
  intro k hk
  rw [((matterMeasurerField a η hη).measurer x).raychaudhuri_area k hk,
    MeasuredSpacetime.measurer_temperature]
  show ((1 : ℝ) / 1 * 1) * (k ⬝ᵥ ((stressScale η • (mixedFrames a).R x) *ᵥ k)) =
    (1 : ℝ) * 1 / (2 * Real.pi * 1) * η * (1 * (k ⬝ᵥ ((mixedFrames a).R x *ᵥ k)))
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  unfold stressScale
  ring

/-- Weak-field limit on the two-chart region: the radial line lies in the flat chart and carries
the inverse-distance potential of a unit point source. -/
def matterWeakField (a η : ℝ) (hη : 0 < η) :
    LedgerOrbit.WeakFieldLimit 3 (matterRegion a (stressScale η)) (matterMeasurerField a η hη) where
  unitSphereArea := 4 * Real.pi
  unitSphereArea_pos := by positivity
  sourceMass := 1
  sourceMass_pos := one_pos
  radialPoint := fun _ => false
  potential := pointPotential η
  potential_differentiable := fun r hr =>
    (differentiableAt_inv hr.ne').const_mul (-(pointCoupling η))
  lambda_zero := fun Λ h => by
    have h0 := congrFun (congrFun (h false) 0) 0
    have hR : (matterRegion a (stressScale η)).R false = 0 := mixedFrames_R_false a
    have hT : (matterRegion a (stressScale η)).T false = 0 := by
      show stressScale η • (mixedFrames a).R false = 0
      rw [mixedFrames_R_false, smul_zero]
    rw [hR, hT] at h0
    simpa [Jacobson.minkowskiTrace, Jacobson.minkowskiMatrix] using h0
  exterior_static_vacuum := fun r _ i => by
    show (stressScale η • (mixedFrames a).R false) i i = 0
    rw [mixedFrames_R_false, smul_zero]
    rfl
  linearised_ricci00_eq_laplacian := fun r hr => by
    have hR : (matterRegion a (stressScale η)).R false = 0 := mixedFrames_R_false a
    rw [hR]
    have hconst :
        (fun x : ℝ => LedgerOrbit.sphereArea 3 (4 * Real.pi) x * deriv (pointPotential η) x)
          =ᶠ[𝓝 r] fun _ => 4 * Real.pi * pointCoupling η * 1 := by
      filter_upwards [lt_mem_nhds hr] with x hx using pointPotential_flux η hx
    have h := (hasDerivAt_const r (4 * Real.pi * pointCoupling η * 1)).congr_of_eventuallyEq
      hconst
    simpa using h
  inner_gauss_flux := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx using (pointPotential_flux η hx).symm
  potential_tendsto_zero := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-(pointCoupling η))
    rw [mul_zero] at h
    exact h

theorem matter_maintainsOrbit (pc : BlackHole.PhysicalConstants) (a η : ℝ) (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (LedgerOrbit.effectivePotential 1 (matterWeakField a η hη).potential) r₀ = 0 ∧
      BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat
        (BlackHole.hawkingBath pc 1 one_pos) (PolyaReturns.srwReturnProb 3) 1 r₀
        (deriv (deriv (LedgerOrbit.effectivePotential 1 (matterWeakField a η hη).potential)) r₀)
        1 1 1 1 1)) :=
  (PolyaReturns.ledger_maintenance_bounded_iff_d3_srw (d := 3) (by norm_num)
    (BlackHole.hawkingBath pc 1 one_pos)
    (canonicalCleanOverwrite (BlackHole.hawkingBath pc 1 one_pos))
    one_pos one_pos one_pos one_pos one_pos one_pos
    (matterRegion a (stressScale η)) (matterMeasurerField a η hη)
    (Chain.horizonRegistrar (matterMeasurerField a η hη).toPencils)
    (matter_registrar_kT a η hη) (matter_ledgersBalance a η hη) (matterWeakField a η hη)).mpr rfl

/-- The Ricci tensor of the curved chart contracted twice with the null direction `e₀ + e₁`. -/
theorem curved_null_contraction (a : ℝ) :
    nullVec4 ⬝ᵥ ((mixedFrames a).R true *ᵥ nullVec4) = 4 * a := by
  rw [mixedFrames_R_true]
  simp [nullVec4, Jacobson.basisVec, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Matrix.diagonal_apply, Pi.single_apply] <;> ring

/-- On the curved chart the heat crossing along `e₀ + e₁` is positive. -/
theorem matter_heat_pos {a : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    0 < (matterMeasurerField a η hη).deltaQ true nullVec4 := by
  show 0 < ((1 : ℝ) / 1 * 1) * (nullVec4 ⬝ᵥ ((stressScale η • (mixedFrames a).R true) *ᵥ nullVec4))
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, curved_null_contraction]
  unfold stressScale
  have hπ := Real.pi_pos
  positivity

/-- On the curved chart the area change along `e₀ + e₁` is positive. -/
theorem matter_area_pos {a : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    0 < ((matterMeasurerField a η hη).measurer true).deltaA nullVec4 := by
  rw [((matterMeasurerField a η hη).measurer true).raychaudhuri_area nullVec4 nullVec4_isNull]
  show 0 < (1 : ℝ) * (nullVec4 ⬝ᵥ ((mixedFrames a).R true *ᵥ nullVec4))
  rw [curved_null_contraction]
  positivity

/-- On the curved chart the energy density is positive. -/
theorem matter_density_pos {a : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    0 < (matterRegion a (stressScale η)).T true 0 0 := by
  show 0 < (stressScale η • (mixedFrames a).R true) 0 0
  have h00 : (Matrix.diagonal ![2 * a, 2 * a, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 0 = 2 * a := by
    simp
  rw [mixedFrames_R_true, Matrix.smul_apply, h00, smul_eq_mul]
  unfold stressScale
  have hπ := Real.pi_pos
  positivity

end MatterField

/-! ## Assembling the witness -/

/-- The witness cascade: unit bath, unit excess heat per reset, cutoff ratio one above the
horizon threshold. -/
def mCascade : BitPriceUniform.SingleBathCutoffCascade unitBath :=
  lossyCascade unitBath 1 zero_le_one (wThreshold + 1) wCutoff_pos

/-- Integer cutoff of the witness cascade. -/
def mK : ℕ := ⌊mCascade.cutoffRatio⌋₊

/-- Channel count of the witness flow recorder. -/
def mM : ℕ := 6 * (3 * mK + 1) ^ 3

/-- Heat of `mM` reversible one-bit resets at the bounding horizon's temperature. -/
def mHeat : ℝ := (cycleRun (horizonMeasurer wEta wEta_pos 0).bath mM).totalHeat

/-- The bounding horizon of the witness. -/
def mHorizon : MeasuredSpacetime.Measurer 4 :=
  horizonMeasurer wEta wEta_pos (horizonScale wEta mHeat)

theorem mHorizon_export :
    (cycleRun mHorizon.bath mM).totalHeat ≤ mHorizon.deltaQ nullVec4 :=
  horizonMeasurer_export wEta wEta_pos mHeat

/-- The heat crossing the bounding horizon along the chosen null direction is positive. -/
theorem mHorizon_heat_pos : 0 < mHorizon.deltaQ nullVec4 := by
  have h := RecordPrice.FiniteRegistrarRun.totalHeat_ge_erasedBits (cycleRun mHorizon.bath mM)
  rw [cycleRun_erasedBits] at h
  have hM : (0 : ℝ) < (mM : ℝ) := by
    unfold mM
    positivity
  have hk := mHorizon.bath.kT_pos
  have hlog := Real.log_pos one_lt_two
  have hprod : 0 < (mM : ℝ) * (mHorizon.bath.kT * Real.log 2) := by positivity
  linarith [mHorizon_export]

set_option maxHeartbeats 1600000 in
/-- **The witness with matter.** Every field of `SpinePremises` except `omegaLower` is built
explicitly; `omegaLower` is the argument `ω`. The spacetime region is the two-chart region with
curvature parameter `1`; the measurer field, weak field, expansion history, feedback loop,
erasure, cascade, cosmic-web measure and force profile are the ones built in this module. -/
def matterWitness (ω : RootNineFourths.ExternalOmegaNineFourths) : SpinePremises where
  pc := BlackHole.naturalUnits
  M_bh := 1
  hM_bh := one_pos
  spatialDim := 3
  hSpatialDim := by norm_num
  Spacetime := Bool
  spacetimeRegion := matterRegion 1 (stressScale wEta)
  measurerField := matterMeasurerField 1 wEta wEta_pos
  ledgersBalance := matter_ledgersBalance 1 wEta wEta_pos
  weakField := matterWeakField 1 wEta wEta_pos
  orbL := 1
  hOrbL := one_pos
  orbMass := 1
  hOrbMass := one_pos
  orbDelta0 := 1
  hOrbDelta0 := one_pos
  orbDeltaV := 1
  hOrbDeltaV := one_pos
  orbEps := 1
  hOrbEps := one_pos
  orbDt := 1
  hOrbDt := one_pos
  maintainsOrbit := matter_maintainsOrbit BlackHole.naturalUnits 1 wEta wEta_pos
  cascadeBath := unitBath
  cascade := mCascade
  selfSimilar := lossyInterface unitBath 1 zero_le_one (wThreshold + 1) wCutoff_pos
  hRe_gt := lossyCascade_reynolds_gt unitBath 1 zero_le_one wThreshold_pos wCutoff_pos
  flowChannels := mM
  flowRec := flowRecorder mK
  MargA := Fin (2 ^ mM)
  instFintypeMargA := inferInstance
  MargB := Fin (2 ^ mM)
  instFintypeMargB := inferInstance
  HorCell := Unit
  instDecEqHorCell := inferInstance
  instFintypeHorCell := inferInstance
  marginalStep := shear (Fin (2 ^ mM))
  pA := Landauer.ProbDist.uniform
  pB := Landauer.ProbDist.pointMass 0
  hDiscard := (copy_coarseEntropyIncreaseBits mM).ge
  horDim := 4
  horMeasurer := mHorizon
  horBalanced := horizonMeasurer_balanced wEta wEta_pos (horizonScale wEta mHeat)
  horNull := nullVec4
  hHorNull := nullVec4_isNull
  hHorEta := rfl
  stepRun := cycleRun mHorizon.bath mM
  hErase := (copy_mutualInfoBits mM).le.trans (cycleRun_erasedBits mHorizon.bath mM).ge
  hExport := mHorizon_export
  flrw := matterExpansion BlackHole.naturalUnits
  flrwBalance := matterExpansion_balance BlackHole.naturalUnits
  cosmicWebMeasure := mixedWeb
  instCosmicWebProb := mixedWeb_isProbability
  cosmicWebNeg := mixedWeb_neg
  cosmicWebSing := mixedWeb_singular
  gwM1 := (Anchors.AreaTheoremGW150914.m1Lo : ℝ)
  hGwM1Lo := le_rfl
  hGwM1Hi := by norm_num [Anchors.AreaTheoremGW150914.m1Lo, Anchors.AreaTheoremGW150914.m1Hi]
  gwM2 := (Anchors.AreaTheoremGW150914.m2Lo : ℝ)
  hGwM2Lo := le_rfl
  hGwM2Hi := by norm_num [Anchors.AreaTheoremGW150914.m2Lo, Anchors.AreaTheoremGW150914.m2Hi]
  gwMf := (Anchors.AreaTheoremGW150914.mfLo : ℝ)
  hGwMfLo := le_rfl
  gwChi1 := 0
  hGwChi1Lo := le_rfl
  hGwChi1Hi := zero_le_one
  gwChi2 := 0
  hGwChi2Lo := le_rfl
  hGwChi2Hi := zero_le_one
  gwChif := (Anchors.AreaTheoremGW150914.chiFLo : ℝ)
  hGwChifLo := le_rfl
  hGwChifHi := by
    norm_num [Anchors.AreaTheoremGW150914.chiFLo, Anchors.AreaTheoremGW150914.chiFHi]
  gw250114M := 30.9
  hGw250114M := le_rfl
  bellS := (Anchors.BellCHSH.circuitLo : ℝ)
  hBellS := le_rfl
  opticalClockV := 1
  hOpticalClockV := ⟨by norm_num, by norm_num⟩
  torsionK3 := 1
  hTorsionK3 := one_pos
  torsionEps := 1 / 2
  hTorsionEps := by
    norm_num [Anchors.InverseSquareLaw.deviationFloor, Anchors.InverseSquareLaw.rMaxMicron,
      Anchors.InverseSquareLaw.rMinMicron]
  torsionF := fun r => 5 / 4 * (1 / r ^ 2)
  hTorsionFitLo := off_law_fit _
  hTorsionFitHi := off_law_fit _
  landauerBath := unitBath
  landauerProc := lossyErasure unitBath
  landauerBlank := false
  hLandauerInit := rfl
  hLandauerFinal := rfl
  hLandauerCeil := lossyErasure_ceiling unitBath
  szilardBath := unitBath
  szilardProc := workingFeedback unitBath
  hSzilardJoint := rfl
  hSzilardCeil := (workingFeedback_below_ceiling unitBath).le
  MalamentM₁ := ℝ
  instTopM₁ := inferInstance
  MalamentM₂ := ℝ
  instTopM₂ := inferInstance
  malament := lineCurvePremise
  hMalamentDist := trivial
  omegaLower := ω

/-! ## What is nonzero in this witness, and what is not -/

set_option maxHeartbeats 1600000 in
/-- **Nonzero quantities of the witness with matter.**

1. The density of the expansion history is positive at every time.
2. The heat crossing the apparent horizon is positive at every time.
3. The heat crossing the bounding horizon along its null direction is positive.
4. The feedback loop extracts positive mean work.
5. That work plus the free-energy change is strictly below the measured ceiling.
6. The erasure releases strictly more than the reversible heat.
7. The cosmic-web measure gives positive mass to `diag(1, 1, -1)`.
8. Every shell of the cascade releases strictly more than the reversible heat per bit.
9. Shells `0` and `1` of the cascade reset to different blank states.
10. The allowed deviation from the inverse-square law is positive, and the force profile at
    unit distance differs from the inverse-square value.
11. On the curved chart of the spacetime region the energy density is positive.
12. On the curved chart the heat crossing the local horizon along `e₀ + e₁` is positive.
13. On the curved chart the area change along `e₀ + e₁` is positive, so the balanced ledger
    there has both sides nonzero. -/
theorem matterWitness_nontrivial (ω : RootNineFourths.ExternalOmegaNineFourths) :
    (∀ t : ℝ, 0 < (matterWitness ω).flrw.ρ t) ∧
    (∀ t : ℝ, 0 < Cosmology.apparentHeatFlux (matterWitness ω).flrw.toFLRWHistory t) ∧
    0 < (matterWitness ω).horMeasurer.deltaQ (matterWitness ω).horNull ∧
    0 < (matterWitness ω).szilardProc.meanWorkExt ∧
    (matterWitness ω).szilardProc.meanWorkExt + (matterWitness ω).szilardProc.deltaF <
      (Anchors.SzilardEngine.excess : ℝ) * (matterWitness ω).szilardBath.kT ∧
    (matterWitness ω).landauerBath.kT * Real.log 2 < (matterWitness ω).landauerProc.heat ∧
    0 < (matterWitness ω).cosmicWebMeasure {webSaddle} ∧
    (∀ n : ℕ, BitPriceUniform.landauerBitPrice (matterWitness ω).cascadeBath <
      ((matterWitness ω).cascade.shellCycle n).totalHeat) ∧
    ((matterWitness ω).cascade.shellCycle 0).blank ≠
      ((matterWitness ω).cascade.shellCycle 1).blank ∧
    0 < (matterWitness ω).torsionEps ∧
    (matterWitness ω).torsionF 1 ≠ (matterWitness ω).torsionK3 / 1 ^ 2 ∧
    0 < (matterWitness ω).spacetimeRegion.T true 0 0 ∧
    0 < (matterWitness ω).measurerField.deltaQ true nullVec4 ∧
    0 < ((matterWitness ω).measurerField.measurer true).deltaA nullVec4 := by
  refine ⟨fun t => matterExpansion_density_pos BlackHole.naturalUnits t,
    fun t => matterExpansion_heatFlux_pos BlackHole.naturalUnits t,
    mHorizon_heat_pos, ?_, workingFeedback_below_ceiling unitBath, lossyErasure_above unitBath,
    mixedWeb_saddle_pos, fun n => ?_, ?_, ?_, ?_, matter_density_pos one_pos wEta_pos,
    matter_heat_pos one_pos wEta_pos, matter_area_pos one_pos wEta_pos⟩
  · show 0 < (workingFeedback unitBath).meanWorkExt
    rw [workingFeedback_meanWork]
    exact workHeat_pos unitBath
  · show BitPriceUniform.landauerBitPrice unitBath <
      (markedCycle unitBath n.bodd 1 zero_le_one).totalHeat
    rw [markedCycle_totalHeat]
    linarith
  · show Nat.bodd 0 ≠ Nat.bodd 1
    decide
  · show (0 : ℝ) < 1 / 2
    norm_num
  · show (5 : ℝ) / 4 * (1 / 1 ^ 2) ≠ 1 / 1 ^ 2
    norm_num

/-- The flat chart of the spacetime region, which carries the weak-field radial line, has zero
curvature; the curvature and stress sit on the other chart. -/
theorem matterWitness_flat_chart (ω : RootNineFourths.ExternalOmegaNineFourths) :
    (matterWitness ω).spacetimeRegion.R false = 0 :=
  mixedFrames_R_false 1

/-- The curved chart of the spacetime region has Ricci tensor `diag(2, 2, 0, 0)` at its
centre. -/
theorem matterWitness_curved_chart (ω : RootNineFourths.ExternalOmegaNineFourths) :
    (matterWitness ω).spacetimeRegion.R true = Matrix.diagonal ![2, 2, 0, 0] :=
  (mixedFrames_R_true 1).trans (by rw [mul_one])

/-- The witness with matter lives in three spatial dimensions. -/
theorem matterWitness_spatialDim (ω : RootNineFourths.ExternalOmegaNineFourths) :
    (matterWitness ω).spatialDim = 3 := rfl

/-- The seven-clause conclusion of the entry theorem at the witness with matter. -/
theorem emergent_spacetime_matter (ω : RootNineFourths.ExternalOmegaNineFourths) :
    BulkClause (matterWitness ω) ∧
    FixedSectorClause ∧
    MobileSectorClause ∧
    RecordsClause ∧
    EmergentSpacetimeClause (matterWitness ω) ∧
    ObservationMatchClause (matterWitness ω) ∧
    PerPulseLawsClause :=
  emergent_spacetime (matterWitness ω)

end

end Unification.SpineWitnessMatter
