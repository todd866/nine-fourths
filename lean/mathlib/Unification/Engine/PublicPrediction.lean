/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Public prediction under individual reaction

Grunberg and Modigliani (1954), "The Predictability of Social Events,"
*Journal of Political Economy* **62**(6), 465–478 (DOI `10.1086/257604`),
and Herbert A. Simon (1954), "Bandwagon and Underdog Effects and the
Possibility of Election Predictions," *Public Opinion Quarterly* **18**(3),
245 (DOI `10.1086/266513`).

When a prediction `p` about an aggregate outcome (a market price, a vote
share, an enrollment count) is published, individuals observe `p` and adjust
their own actions; their combined response yields an aggregate outcome
`react p`. A naive objection says publication makes accurate prediction
impossible because reaction falsifies the forecast. Grunberg and Modigliani
show that under continuity on a bounded interval `[a, b]` mapped into itself,
there is always a *public* prediction `p* ∈ [a, b]` such that `react p* = p*`
(1-D Brouwer fixed point via the intermediate value theorem).

Simon classifies the two monotone reaction shapes:

* **Underdog effect** (`AntitoneOn react [a, b]`): a higher published forecast
  reduces the realized aggregate outcome. The self-fulfilling public prediction
  is **unique**, and it is bracketed between the private (unannounced) outcome
  `privateOutcome` and the naive post-publication response
  `react privateOutcome`.
* **Bandwagon effect** (`MonotoneOn react [a, b]`): a higher published
  forecast raises the realized aggregate outcome. Existence still holds, but
  uniqueness fails in general: we construct an explicit smooth bandwagon
  reaction on `[0, 1]` with three distinct self-fulfilling predictions
  (`0`, `1/2`, and `1`).

We also record the counterexample showing that continuity is necessary (a
threshold-switching reaction on `[0, 1]` with no self-fulfilling prediction),
and the weak-reaction (contraction) regime in which uniqueness holds
regardless of sign, specializing at reaction gain `0` to the camera limit
where publication does not move the outcome at all.
-/

namespace Unification.Engine.PublicPrediction

open Set

/-- An aggregate reaction model on a bounded outcome interval `[a, b]`.
`privateOutcome` is the outcome realized when no prediction is published;
`react p` is the outcome realized after individuals observe the public
prediction `p` and react to it. -/
structure ReactionModel where
  a : ℝ
  b : ℝ
  hab : a ≤ b
  privateOutcome : ℝ
  private_mem : privateOutcome ∈ Icc a b
  react : ℝ → ℝ
  maps_into : ∀ p ∈ Icc a b, react p ∈ Icc a b
  continuous_react : ContinuousOn react (Icc a b)

namespace ReactionModel

/-- A public prediction `p` is self-fulfilling (remains correct after
individuals react) if `p ∈ [a, b]` and `react p = p`. -/
def IsSelfFulfilling (M : ReactionModel) (p : ℝ) : Prop :=
  p ∈ Icc M.a M.b ∧ M.react p = p

/-- A reaction model exhibits a **bandwagon effect** (Simon 1954) if higher
public predictions weakly raise the realized aggregate outcome. -/
def IsBandwagon (M : ReactionModel) : Prop :=
  MonotoneOn M.react (Icc M.a M.b)

/-- A reaction model exhibits an **underdog effect** (Simon 1954) if higher
public predictions weakly lower the realized aggregate outcome. -/
def IsUnderdog (M : ReactionModel) : Prop :=
  AntitoneOn M.react (Icc M.a M.b)

/-- A reaction model is a **camera** if individuals' aggregate outcome is
unaffected by the published prediction and always equals `privateOutcome`. -/
def IsCamera (M : ReactionModel) : Prop :=
  ∀ p ∈ Icc M.a M.b, M.react p = M.privateOutcome

/-- **Grunberg–Modigliani (1954) existence theorem (1-D Brouwer via IVT).**
Every continuous reaction function mapping `[a, b]` into `[a, b]` admits at
least one public prediction that remains correct after individuals react. -/
theorem exists_correct_public_prediction (M : ReactionModel) :
    ∃ p, M.IsSelfFulfilling p := by
  let g : ℝ → ℝ := fun p => M.react p - p
  have hg_cont : ContinuousOn g (Icc M.a M.b) :=
    M.continuous_react.sub continuousOn_id
  have ha_mem : M.a ∈ Icc M.a M.b := ⟨le_rfl, M.hab⟩
  have hb_mem : M.b ∈ Icc M.a M.b := ⟨M.hab, le_rfl⟩
  have hga : 0 ≤ g M.a := sub_nonneg.mpr (M.maps_into M.a ha_mem).1
  have hgb : g M.b ≤ 0 := sub_nonpos.mpr (M.maps_into M.b hb_mem).2
  have h0_mem : (0 : ℝ) ∈ Icc (g M.b) (g M.a) := ⟨hgb, hga⟩
  obtain ⟨p, hp_mem, hgp⟩ := intermediate_value_Icc' M.hab hg_cont h0_mem
  exact ⟨p, hp_mem, sub_eq_zero.mp hgp⟩

/-- When publishing the private outcome would falsify itself
(`react privateOutcome ≠ privateOutcome`), any correct public prediction must
differ from the private outcome: accuracy under reaction forces the forecast
away from the unannounced baseline. -/
theorem correct_public_ne_private (M : ReactionModel)
    (hshift : M.react M.privateOutcome ≠ M.privateOutcome)
    {p : ℝ} (hp : M.IsSelfFulfilling p) :
    p ≠ M.privateOutcome := by
  intro heq
  apply hshift
  rw [← heq]
  exact hp.2

/-- **Camera limit.** If publication does not move the realized outcome,
the unique self-fulfilling public prediction is `privateOutcome`. -/
theorem camera_unique_prediction (M : ReactionModel) (hcam : M.IsCamera) :
    ∃! p, M.IsSelfFulfilling p := by
  refine ⟨M.privateOutcome, ⟨M.private_mem, hcam M.privateOutcome M.private_mem⟩, ?_⟩
  intro p hp
  rw [← hp.2, hcam p hp.1]

/-- **Simon (1954), underdog uniqueness.** Under an antitone (underdog)
reaction, there is a unique self-fulfilling public prediction. -/
theorem underdog_unique_prediction (M : ReactionModel) (hund : M.IsUnderdog) :
    ∃! p, M.IsSelfFulfilling p := by
  obtain ⟨p, hp⟩ := M.exists_correct_public_prediction
  refine ⟨p, hp, ?_⟩
  intro q hq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : M.react p ≤ M.react q := hund hq.1 hp.1 (le_of_lt hlt)
    rw [hp.2, hq.2] at hanti
    linarith
  · have hanti : M.react q ≤ M.react p := hund hp.1 hq.1 (le_of_lt hgt)
    rw [hp.2, hq.2] at hanti
    linarith

/-- **Underdog bracketing (overshoot dampening).** If publishing the private
outcome triggers an underdog swing downward (`react privateOutcome < privateOutcome`),
the unique self-fulfilling public prediction `p` satisfies
`react privateOutcome ≤ p < privateOutcome`. -/
theorem underdog_bracket_down (M : ReactionModel) (hund : M.IsUnderdog)
    (hdown : M.react M.privateOutcome < M.privateOutcome)
    {p : ℝ} (hp : M.IsSelfFulfilling p) :
    M.react M.privateOutcome ≤ p ∧ p < M.privateOutcome := by
  have hlt : p < M.privateOutcome := by
    by_contra hge
    have hge : M.privateOutcome ≤ p := le_of_not_gt hge
    have hanti : M.react p ≤ M.react M.privateOutcome :=
      hund M.private_mem hp.1 hge
    rw [hp.2] at hanti
    linarith
  have hle : M.react M.privateOutcome ≤ p := by
    have hanti : M.react M.privateOutcome ≤ M.react p :=
      hund hp.1 M.private_mem (le_of_lt hlt)
    rwa [hp.2] at hanti
  exact ⟨hle, hlt⟩

/-- **Underdog bracketing (upward counterpart).** If publishing the private
outcome triggers an underdog swing upward (`privateOutcome < react privateOutcome`),
the unique self-fulfilling public prediction `p` satisfies
`privateOutcome < p ≤ react privateOutcome`. -/
theorem underdog_bracket_up (M : ReactionModel) (hund : M.IsUnderdog)
    (hup : M.privateOutcome < M.react M.privateOutcome)
    {p : ℝ} (hp : M.IsSelfFulfilling p) :
    M.privateOutcome < p ∧ p ≤ M.react M.privateOutcome := by
  have hgt : M.privateOutcome < p := by
    by_contra hle
    have hle : p ≤ M.privateOutcome := le_of_not_gt hle
    have hanti : M.react M.privateOutcome ≤ M.react p :=
      hund hp.1 M.private_mem hle
    rw [hp.2] at hanti
    linarith
  have hle : p ≤ M.react M.privateOutcome := by
    have hanti : M.react p ≤ M.react M.privateOutcome :=
      hund M.private_mem hp.1 (le_of_lt hgt)
    rwa [hp.2] at hanti
  exact ⟨hgt, hle⟩

/-- **Weak-reaction uniqueness (contraction regime).** Whether the reaction is
bandwagon, underdog, or non-monotone, if sensitivity to the public prediction
is strictly less than `1` (`|react p - react q| ≤ K * |p - q|` with `K < 1`),
the self-fulfilling prediction is unique. -/
theorem contraction_unique_prediction (M : ReactionModel) {K : ℝ} (hK : K < 1)
    (hlip : ∀ p ∈ Icc M.a M.b, ∀ q ∈ Icc M.a M.b,
      |M.react p - M.react q| ≤ K * |p - q|) :
    ∃! p, M.IsSelfFulfilling p := by
  obtain ⟨p, hp⟩ := M.exists_correct_public_prediction
  refine ⟨p, hp, ?_⟩
  intro q hq
  by_contra hne
  have hpos : 0 < |q - p| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hbound := hlip q hq.1 p hp.1
  rw [hq.2, hp.2] at hbound
  nlinarith

end ReactionModel

/-!
## Bandwagon multiplicity: explicit smooth example

For `react p = 3 p^2 - 2 p^3` on `[0, 1]`, the reaction is continuous and
monotone (a bandwagon effect), yet `0`, `1/2`, and `1` are all self-fulfilling
public predictions. Under strong bandwagon reaction, predictability does not
pin down a single outcome: which correct outcome occurs depends on which
forecast is published.
-/

/-- The smoothstep cubic reaction `3 p^2 - 2 p^3` on `[0, 1]`. -/
def bandwagonCubic (p : ℝ) : ℝ := 3 * p ^ 2 - 2 * p ^ 3

lemma bandwagonCubic_mono : MonotoneOn bandwagonCubic (Icc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  unfold bandwagonCubic
  have hfactor :
      (3 * q ^ 2 - 2 * q ^ 3) - (3 * p ^ 2 - 2 * p ^ 3) =
        (q - p) * (2 * p * (1 - p) + 2 * q * (1 - q) + p * (1 - q) + q * (1 - p)) := by
    ring
  have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
  have hinner :
      0 ≤ 2 * p * (1 - p) + 2 * q * (1 - q) + p * (1 - q) + q * (1 - p) := by
    have h1 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have h2 : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
    have h3 : 0 ≤ p * (1 - q) := mul_nonneg hp.1 (sub_nonneg.mpr hq.2)
    have h4 : 0 ≤ q * (1 - p) := mul_nonneg hq.1 (sub_nonneg.mpr hp.2)
    linarith
  have hdiff : 0 ≤ (3 * q ^ 2 - 2 * q ^ 3) - (3 * p ^ 2 - 2 * p ^ 3) := by
    rw [hfactor]
    exact mul_nonneg hqp hinner
  linarith

/-- Explicit bandwagon `ReactionModel` on `[0, 1]` with `privateOutcome = 1/2`. -/
noncomputable def bandwagonModel : ReactionModel where
  a := 0
  b := 1
  hab := by norm_num
  privateOutcome := 1 / 2
  private_mem := by constructor <;> norm_num
  react := bandwagonCubic
  maps_into := by
    intro p hp
    have h0 : bandwagonCubic 0 = 0 := by unfold bandwagonCubic; norm_num
    have h1 : bandwagonCubic 1 = 1 := by unfold bandwagonCubic; norm_num
    constructor
    · rw [← h0]
      exact bandwagonCubic_mono ⟨le_rfl, by norm_num⟩ hp hp.1
    · rw [← h1]
      exact bandwagonCubic_mono hp ⟨by norm_num, le_rfl⟩ hp.2
  continuous_react := by
    unfold bandwagonCubic
    fun_prop

theorem bandwagonModel_isBandwagon : bandwagonModel.IsBandwagon :=
  bandwagonCubic_mono

/-- **Simon (1954), bandwagon multiplicity.** Under a continuous bandwagon
reaction, multiple distinct self-fulfilling public predictions can coexist:
here `0`, `1/2`, and `1` are all self-fulfilling. -/
theorem bandwagon_multiple_predictions :
    bandwagonModel.IsBandwagon ∧
    bandwagonModel.IsSelfFulfilling 0 ∧
    bandwagonModel.IsSelfFulfilling (1 / 2) ∧
    bandwagonModel.IsSelfFulfilling 1 := by
  refine ⟨bandwagonModel_isBandwagon, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [bandwagonModel, bandwagonCubic]
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [bandwagonModel]
    · simp [bandwagonModel]; norm_num
    · simp [bandwagonModel, bandwagonCubic]; norm_num
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [bandwagonModel]
    · simp [bandwagonModel]
    · simp [bandwagonModel, bandwagonCubic]; norm_num

/-!
## Counterexample: continuity is necessary

If individuals switch discontinuously across a threshold (an extreme underdog
flip: whenever `p < 1/2` they rush to `1`, whenever `p ≥ 1/2` they abandon to
`0`), no public prediction in `[0, 1]` can remain correct after reaction.
-/

/-- A discontinuous threshold-flip reaction mapping `[0, 1]` into `[0, 1]`. -/
noncomputable def thresholdFlip (p : ℝ) : ℝ :=
  if p < 1 / 2 then 1 else 0

lemma thresholdFlip_maps_into : ∀ p ∈ Icc (0 : ℝ) 1, thresholdFlip p ∈ Icc (0 : ℝ) 1 := by
  intro p _
  unfold thresholdFlip
  split_ifs <;> constructor <;> norm_num

/-- **Counterexample to Grunberg–Modigliani without continuity.** The
discontinuous antitone reaction `thresholdFlip` maps `[0, 1]` into `[0, 1]`,
yet admits no self-fulfilling public prediction. -/
theorem thresholdFlip_no_self_fulfilling :
    ∀ p ∈ Icc (0 : ℝ) 1, thresholdFlip p ≠ p := by
  intro p _ hfix
  unfold thresholdFlip at hfix
  split_ifs at hfix with hlt
  · linarith
  · linarith

#print axioms Unification.Engine.PublicPrediction.ReactionModel.exists_correct_public_prediction
#print axioms Unification.Engine.PublicPrediction.ReactionModel.underdog_unique_prediction
#print axioms Unification.Engine.PublicPrediction.ReactionModel.contraction_unique_prediction
#print axioms Unification.Engine.PublicPrediction.bandwagon_multiple_predictions
#print axioms Unification.Engine.PublicPrediction.thresholdFlip_no_self_fulfilling

end Unification.Engine.PublicPrediction
