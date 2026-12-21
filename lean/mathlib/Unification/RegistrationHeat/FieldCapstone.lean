import Unification.RegistrationHeat.WitnessCovariant
import Unification.Geometry.FieldRegion

/-!
# The horizon capstones over a region of admissible fields

`balance_iff_einstein`, `einstein_of_horizonSaturated_mergeFree` and their weighted forms are
stated over `SpacetimeHorizonField`, whose `div` and `extDeriv` act on all functions. Here the
same statements are proved over `FieldHorizonField` (`Geometry/FieldRegion.lean`), whose operators
act only on admissible (smooth) fields, so that a continuum region with real derivatives can carry
them (`Geometry/SmoothRegion.lean`, `Geometry/ConformalFRW.lean`). The pointwise hypotheses
(matter counts, cross-sections, horizon records) are unchanged; only the field-level step is
replaced, by `field_clausius_iff_einstein`.

**THEOREMS.**
* `FieldHorizonField.withEta`: the region with entropy density `η` at every point.
* `field_balance_iff_einstein`: the balance at every point ⇔ Einstein's equation with some `Λ`.
* `field_einstein_iff_deficit_eq_merged`, `field_einstein_of_horizonSaturated_mergeFree`: the
  horizon-record capstones.
* `field_weighted_balance_iff_einstein`, `field_weighted_einstein_iff_deficit_eq_merged`,
  `field_weighted_einstein_of_horizonSaturated_mergeFree`: the same with weighted matter counts.
* `field_region_capstone_whole`, `field_region_capstone_covariant`: on any region of admissible
  fields whose points carry `WitnessPoint`s with one `σ`, every hypothesis of the capstones holds,
  with positive bits and Einstein's equation from the capstone.
* `balance_iff_einstein_of_field`, `einstein_of_horizonSaturated_mergeFree_of_field`,
  `weighted_einstein_of_horizonSaturated_mergeFree_of_field`: the all-functions statements are
  the field ones at `SpacetimeHorizonField.toField` (corollaries).
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real Jacobson Matrix

noncomputable section

variable {d : ℕ} {M : Type*} {ι : Type*}

/-- The region with its entropy density replaced by `η` at every point. -/
def _root_.Unification.Jacobson.FieldHorizonField.withEta (F : FieldHorizonField M d) (η : ℝ) (hη : 0 < η) :
    FieldHorizonField M d where
  toFieldDiffGeom := F.toFieldDiffGeom
  η := η
  η_pos := hη
  ħ := F.ħ
  ħ_pos := F.ħ_pos
  c := F.c
  c_pos := F.c_pos
  horizon x := geometryWithEta (F.horizon x) η hη
  horizon_T x := F.horizon_T x
  horizon_R x := F.horizon_R x
  horizon_η _ := rfl
  horizon_ħ x := F.horizon_ħ x
  horizon_c x := F.horizon_c x

/-- **THEOREM** (Einstein's equation ⇔ the balance, over a region of admissible fields). As
`balance_iff_einstein`, with the field-level step on admissible fields. -/
theorem field_balance_iff_einstein (hd : 3 ≤ d) (F : FieldHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible) :
    (∀ x, RegistrationBalance (L x) (C x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have key := field_clausius_iff_einstein hd (F.withEta (σ * Real.log 2) (densityEta_pos hσ))
  refine Iff.trans ?_ key
  refine forall_congr' fun x => ?_
  rw [balance_iff_clausius (L x) (C x) (hR x), hCσ x]
  rfl

/-- **THEOREM** (capstone over admissible fields). As `einstein_iff_deficit_eq_merged`. -/
theorem field_einstein_iff_deficit_eq_merged (hd : 3 ≤ d) (F : FieldHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x))
    (hs : ∀ x k, IsNull k → (Hc x).SaturatedStart k) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (Hc x).deficitStop k = (Hc x).merged k :=
  (field_balance_iff_einstein hd F L C hσ hCσ hR).symm.trans
    (forall_congr' fun x => (Hc x).balance_iff (hs x))

/-- **THEOREM** (capstone in the named hypotheses, over admissible fields). As
`einstein_of_horizonSaturated_mergeFree`. -/
theorem field_einstein_of_horizonSaturated_mergeFree (hd : 3 ≤ d) (F : FieldHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x)) (hS : ∀ x, (Hc x).HorizonSaturated)
    (hM : ∀ x, (Hc x).HorizonMergeFree) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  (field_balance_iff_einstein hd F L C hσ hCσ hR).1 fun x =>
    (Hc x).balance_of_saturated_mergeFree fun k hk => ⟨(hS x k hk).1, (hS x k hk).2, hM x k hk⟩

/-- **THEOREM** (the weighted balance over admissible fields). As `weighted_balance_iff_einstein`. -/
theorem field_weighted_balance_iff_einstein (hd : 3 ≤ d) (F : FieldHorizonField M d)
    (L : ∀ x, WeightedLostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible) :
    (∀ x, WeightedBalance (L x) (C x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have key := field_clausius_iff_einstein hd (F.withEta (σ * Real.log 2) (densityEta_pos hσ))
  refine Iff.trans ?_ key
  refine forall_congr' fun x => ?_
  rw [weighted_balance_iff_clausius (L x) (C x) (hR x), hCσ x]
  rfl

/-- **THEOREM** (weighted capstone over admissible fields). As
`weighted_einstein_iff_deficit_eq_merged`. -/
theorem field_weighted_einstein_iff_deficit_eq_merged (hd : 3 ≤ d) (F : FieldHorizonField M d)
    (L : ∀ x, WeightedLostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, WeightedHorizonCut (L x) (C x))
    (hs : ∀ x k, IsNull k → (Hc x).SaturatedStart k) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (Hc x).deficitStop k = (Hc x).merged k :=
  (field_weighted_balance_iff_einstein hd F L C hσ hCσ hR).symm.trans
    (forall_congr' fun x => (Hc x).balance_iff (hs x))

/-- **THEOREM** (weighted capstone in the named hypotheses, over admissible fields). As
`weighted_einstein_of_horizonSaturated_mergeFree`. -/
theorem field_weighted_einstein_of_horizonSaturated_mergeFree (hd : 3 ≤ d)
    (F : FieldHorizonField M d)
    (L : ∀ x, WeightedLostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (hS : ∀ x, (Hc x).HorizonSaturated)
    (hM : ∀ x, (Hc x).HorizonMergeFree) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  (field_weighted_balance_iff_einstein hd F L C hσ hCσ hR).1 fun x =>
    (Hc x).balance_of_saturated_mergeFree fun k hk => ⟨(hS x k hk).1, (hS x k hk).2, hM x k hk⟩

/-! ## Witness points over a region of admissible fields -/

/-- **THEOREM** (whole emitters on any region of admissible fields whose points are witness
points). As `region_capstone_whole`. -/
theorem field_region_capstone_whole (hd : 3 ≤ d) (F : FieldHorizonField M d)
    (P : ∀ x, WitnessPoint (F.horizon x)) {σ : ℝ} (hσ : 0 < σ) (hPσ : ∀ x, (P x).σ = σ) :
    (∀ x, (P x).wholeLost.Reversible) ∧ (∀ x, (P x).wholeCut.HorizonSaturated) ∧
      (∀ x, (P x).wholeCut.HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (P x).wholeLost (P x).crossSection) ∧
      (∀ x k, IsNull k → 0 < (P x).wholeLost.bits k) ∧
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  ⟨fun x => (P x).wholeLost_reversible, fun x => (P x).wholeCut_saturated,
    fun x => (P x).wholeCut_mergeFree, fun x => (P x).wholeBalance,
    fun x _ hk => (P x).wholeLost_bits_pos hk,
    field_einstein_of_horizonSaturated_mergeFree hd F (fun x => (P x).wholeLost)
      (fun x => (P x).crossSection) hσ hPσ (fun x => (P x).wholeLost_reversible)
      (fun x => (P x).wholeCut) (fun x => (P x).wholeCut_saturated)
      (fun x => (P x).wholeCut_mergeFree)⟩

/-- **THEOREM** (covariant clocks on any region of admissible fields whose points are witness
points). As `region_capstone_covariant`. -/
theorem field_region_capstone_covariant (hd : 3 ≤ d) [NeZero d] (F : FieldHorizonField M d)
    (P : ∀ x, WitnessPoint (F.horizon x)) {σ : ℝ} (hσ : 0 < σ) (hPσ : ∀ x, (P x).σ = σ) :
    (∀ x, (P x).covLost.Reversible) ∧ (∀ x, (P x).covCut.HorizonSaturated) ∧
      (∀ x, (P x).covCut.HorizonMergeFree) ∧
      (∀ x, WeightedBalance (P x).covLost (P x).crossSection) ∧
      (∀ x k, IsNull k → 0 < (P x).covLost.bits k) ∧
      (∀ x, (P x).covLost.CovariantClocks (covTicks (F.horizon x))) ∧
      (∀ x, (P x).covLost.AtHorizonTick) ∧
      (∀ x k, IsNull k → ∀ t : ℝ, t ≠ 0 →
        ((P x).covLost.family (t • k)).totalWeight = |t| * ((P x).covLost.family k).totalWeight) ∧
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  ⟨fun x => (P x).covLost_reversible, fun x => (P x).covCut_saturated,
    fun x => (P x).covCut_mergeFree, fun x => (P x).covBalance,
    fun x _ hk => (P x).covLost_bits_pos hk, fun x => (P x).covLost_covariantClocks,
    fun x => (P x).covLost_atHorizonTick, fun x _ hk _ ht => (P x).covWeight_smul hk ht,
    field_weighted_einstein_of_horizonSaturated_mergeFree hd F (fun x => (P x).covLost)
      (fun x => (P x).crossSection) hσ hPσ (fun x => (P x).covLost_reversible)
      (fun x => (P x).covCut) (fun x => (P x).covCut_saturated)
      (fun x => (P x).covCut_mergeFree)⟩

/-! ## The all-functions capstones are corollaries -/

/-- **THEOREM** (corollary). `balance_iff_einstein` at `SpacetimeHorizonField.toField`. -/
theorem balance_iff_einstein_of_field (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible) :
    (∀ x, RegistrationBalance (L x) (C x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  field_balance_iff_einstein hd F.toField L C hσ hCσ hR

/-- **THEOREM** (corollary). `einstein_of_horizonSaturated_mergeFree` at
`SpacetimeHorizonField.toField`. -/
theorem einstein_of_horizonSaturated_mergeFree_of_field (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x)) (hS : ∀ x, (Hc x).HorizonSaturated)
    (hM : ∀ x, (Hc x).HorizonMergeFree) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  field_einstein_of_horizonSaturated_mergeFree hd F.toField L C hσ hCσ hR Hc hS hM

/-- **THEOREM** (corollary). `weighted_einstein_of_horizonSaturated_mergeFree` at
`SpacetimeHorizonField.toField`. -/
theorem weighted_einstein_of_horizonSaturated_mergeFree_of_field (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, WeightedLostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (hS : ∀ x, (Hc x).HorizonSaturated)
    (hM : ∀ x, (Hc x).HorizonMergeFree) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  field_weighted_einstein_of_horizonSaturated_mergeFree hd F.toField L C hσ hCσ hR Hc hS hM

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.field_balance_iff_einstein
#print axioms Unification.RegistrationCore.HorizonPencil.field_einstein_iff_deficit_eq_merged
#print axioms Unification.RegistrationCore.HorizonPencil.field_einstein_of_horizonSaturated_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.field_weighted_balance_iff_einstein
#print axioms Unification.RegistrationCore.HorizonPencil.field_weighted_einstein_iff_deficit_eq_merged
#print axioms Unification.RegistrationCore.HorizonPencil.field_weighted_einstein_of_horizonSaturated_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.field_region_capstone_whole
#print axioms Unification.RegistrationCore.HorizonPencil.field_region_capstone_covariant
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_einstein_of_field
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_of_horizonSaturated_mergeFree_of_field
#print axioms Unification.RegistrationCore.HorizonPencil.weighted_einstein_of_horizonSaturated_mergeFree_of_field
