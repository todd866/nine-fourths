import NavierStokes.R3ActualCandidate

/-!
# The blowup rate of OpenAI's flow at the origin

`R3CompactCandidate.selected_compact_candidate` only states that the speed of OpenAI's compact
whole-space flow is unbounded as `t → 1⁻`. The construction gives more. Near `t = 1` the flow
agrees at the origin with its slow base, and the library computes that base on the axis
exactly (`FinalSlowBase.origin`). Chaining the existing lemmas gives the velocity at the origin
in closed form.

**THEOREM.** `selected_compact_candidate_origin`: OpenAI's flow `u` (the same extraction from
`ActualCandidateAssembly.selected_witness` as `selected_compact_candidate`) satisfies, for all
`t` in some `[t₀, 1)`,

    u (t, 0) = j (1 − t)^{-(1/2 + h)} e₃,

with `0 < j` and `0 < h ≤ 1/1000`. So `‖u (t, 0)‖ = j (1 − t)^{-(1/2+h)}`, which is faster than
Leray's rate `(1 − t)^{-1/2}`. `j` and `h` come from a `Classical.choice` of profile, so they are
not explicit numbers.

The steps are:
1. `TimeLocalization.activatedVelocity_eq_late`: the time switch is `1` for `t ≥ 3/4`.
2. `MixedPeriodicAssembly.cutVelocity_eventuallyEq` at `SpatialLocalization.zero_mem_plateau`:
   the spatial cutoff is `1` near the origin.
3. `GermCandidateAssembly.origin_eventually_base`: the diagonal sum equals the slow base at the
   origin for `t` near `1`.
4. `FinalSlowBase.origin`: the closed form of the slow base on the axis.
-/

noncomputable section

namespace OpenAIBridge.Rate

open Set Filter
open NavierStokes NavierStokes.ProblemStatement NavierStokes.ActualCandidateAssembly
open NavierStokes.CorrectionInitialization.ActualPrimary
open scoped Topology

/-- **THEOREM**. OpenAI's compact whole-space flow has the closed form
`u (t, 0) = j (1 − t)^{-(1/2 + h)} e₃` at the origin for all `t` near `1`, with `0 < j` and
`0 < h ≤ 1/1000`. -/
theorem selected_compact_candidate_origin :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField,
      R3CompactCandidate.Properties u p f ∧
      ∃ j : ℝ, 0 < j ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧
        ∀ᶠ t in 𝓝[<] (1 : ℝ),
          u (t, 0) = ((1 - t) ^ (-(1 / 2 + η)) * j) • coordinateVector 2 := by
  obtain ⟨a, ⟨-, -, -, -, hat, -⟩, ea, eb, ep, forcing, hc, -⟩ := selected_witness
  refine ⟨_, _, _, R3CompactCandidate.of_localized_fields hc, nominal.axis.j,
    nominal.axis.small.j_pos, h, nominal.axis.small.h_pos, nominal.axis.small.h_le, ?_⟩
  have E1 := GermCandidateAssembly.origin_eventually_base certificate modulation upper
    ActualCandidateConstruction.selectedBudget
    (ActualCandidateConstruction.qbig_pos ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold)
    (initialPotential ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold)
    (positivePotential ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry)
    (directData ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry)
    (initialPotential_axisZeroOn ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold)
    (positivePotential_axisZeroOn ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry)
    hat
  filter_upwards [E1, Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with t h1 h2
  have hcut := (MixedPeriodicAssembly.cutVelocity_eventuallyEq
    (SolenoidalDiagonal.potentialSum (fun j => (a j : ℝ)) (PhysicalWaveSum.physicalQ h)
      (potentialStages ActualCandidateConstruction.selectedBudget
        ActualCandidateConstruction.selectedThreshold
        ActualCandidateConstruction.selectedThreshold_geometry))
    (SolenoidalDiagonal.potentialSum (fun j => (a j : ℝ)) (PhysicalWaveSum.physicalQ h)
      (directStages ActualCandidateConstruction.selectedBudget
        ActualCandidateConstruction.selectedThreshold
        ActualCandidateConstruction.selectedThreshold_geometry))
    (z := (t, 0)) SpatialLocalization.zero_mem_plateau).self_of_nhds
  rw [R3CompactCandidate.velocity, TimeLocalization.activatedVelocity_eq_late _ h2.1.le]
  refine (hcut.trans h1).trans ?_
  rw [FinalSlowBase.origin certificate modulation upper _ h2.2]
  rfl

/-- **THEOREM**. OpenAI's compact whole-space flow obeys a power lower bound on its speed at the
origin faster than Leray's: there are `c > 0`, `t₀ ∈ [0, 1)` and `β > 1/2` with
`c (1 − t)^{-β} ≤ ‖u (t, 0)‖` on `[t₀, 1)`. -/
theorem selected_compact_candidate_rate :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField,
      R3CompactCandidate.Properties u p f ∧
      ∃ c : ℝ, 0 < c ∧ ∃ β : ℝ, 1 / 2 < β ∧ ∃ t₀ ∈ Ico (0 : ℝ) 1,
        ∀ t ∈ Ico t₀ 1, c * (1 - t) ^ (-β) ≤ ‖u (t, 0)‖ := by
  obtain ⟨u, p, f, hp, j, hj, η, hη, -, hev⟩ := selected_compact_candidate_origin
  obtain ⟨t₁, ht₁, hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 hev
  refine ⟨u, p, f, hp, j, hj, 1 / 2 + η, by linarith, max t₁ 0,
    ⟨le_max_right _ _, max_lt ht₁ (by norm_num)⟩, fun t ht => ?_⟩
  have ht' : t ∈ Ico t₁ 1 := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have heq : u (t, 0) = ((1 - t) ^ (-(1 / 2 + η)) * j) • coordinateVector 2 := hsub ht'
  have hgap : 0 < 1 - t := sub_pos.mpr ht.2
  rw [heq, norm_smul, coordinateVector, PiLp.norm_single, norm_one, mul_one,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hgap.le _) hj.le), mul_comm]

end OpenAIBridge.Rate

#print axioms OpenAIBridge.Rate.selected_compact_candidate_origin
#print axioms OpenAIBridge.Rate.selected_compact_candidate_rate
