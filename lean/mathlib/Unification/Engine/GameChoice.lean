/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Choice of game, exit-bounded extraction, enclosure, and seasonal switching

Motivated by the author's thesis on game-choice and by David Wengrow and David Graeber (2015),
"Farewell to the 'childhood of man': ritual, seasonality, and the origins of
inequality," *Journal of the Royal Anthropological Institute* **21**(3),
597–619 (DOI `10.1111/1467-9655.12247`), and David Graeber and David Wengrow
(2021), *The Dawn of Everything: A New History of Humanity* (Farrar, Straus
and Giroux; critical reviews in *Cliodynamics* by Walter Scheidel 2022,
DOI `10.21237/c7clio0057266`, Gary Feinman 2022, DOI `10.21237/c7clio0057267`,
and Michael E. Smith 2022, DOI `10.21237/c7clio0057262`).

On exit-bounded extraction and circumscription: Sandra L. Vehrencamp (1983),
"A model for the evolution of despotic versus egalitarian societies," *Animal
Behaviour* **31**(3), 667–682 (DOI `10.1016/s0003-3472(83)80222-x`); Robert L.
Carneiro (1970), "A Theory of the Origin of the State," *Science* **169**(3947),
733–738 (DOI `10.1126/science.169.3947.733`); Eric Alden Smith and Brian F.
Codding (2021), "Ecological variation and institutionalized inequality in
hunter-gatherer societies," *PNAS* **118**(13) (DOI `10.1073/pnas.2016134118`);
Cedric Perret and Thomas E. Currie (2023), "Modelling the role of environmental
circumscription in the evolution of inequality," *Phil. Trans. R. Soc. B*
**378**(1883) (DOI `10.1098/rstb.2022.0291`).

Players throughout are **individuals** (`i : ι`), never states, firms, or
groups treated as unitary agents. A "leader" is a named role `leader : ι` held
by a single individual.

**Epistemic hygiene.** The theorems proved below are strictly mathematical
results about exit constraints, enclosure shifts, seasonal switching payoffs,
and single-season observation maps. Graeber and Wengrow's historical and
archaeological claims about the prevalence and intentionality of prehistoric
political switching are **contested**; they are recorded at the end of this
file as hypotheses with `EpistemicStatus.underdetermined`, never as theorems.

## Main results

1. **(a) Exit caps extraction (`exit_caps_leader_take`,
   `exit_cap_is_sharp`).** In a participation game where every non-leader
   individual `i ≠ leader` can unilaterally exit for outside option
   `outside i`, staying is a Nash equilibrium iff `∀ i ≠ leader, outside i ≤ payoff i`.
   Under surplus budget `∑ i, payoff i ≤ S`, the individual holding the leader
   role receives at most `S - ∑ i ∈ univ.erase leader, outside i`, and this
   cap is exactly attainable.
2. **(b) Enclosure raises attainable extraction by exactly the lost outside
   value (`enclosure_raises_extraction_exact`,
   `complete_enclosure_captures_full_surplus`).** Lowering non-leaders' outside
   options from `outside` to `outside'` increases the leader's attainable take
   by `∑ i ∈ univ.erase leader, (outside i - outside' i)`.
3. **(c) Seasonal switching between games can dominate committing to either
   one (`switching_dominates_fixed_rule`, `switching_dominates_with_cost_iff`,
   `seasonalHunt_switching_dominates`).** When payoffs vary across seasons
   (e.g. aggregation vs. dispersal), switching between a hierarchical rule set
   and an egalitarian rule set strictly Pareto-dominates committing to either
   rule permanently for every individual, provided the transition cost lies
   below the seasonal payoff gain; we also give the counterexample where high
   switching cost breaks dominance.
4. **(d) Single-season records underdetermine the set of available games
   (`single_season_record_underdetermines_menu`,
   `two_season_switch_identifies_multiplicity`,
   `constant_play_does_not_exclude_unused_game`).** Observing a single season's
   active game and payoffs cannot distinguish a single-game world from a
   seasonal-switching world. Observing two distinct active rules across seasons
   certifies `2 ≤ menu.card` (the observable signature of switching), while
   observing a single constant rule across all seasons still leaves unused
   games in the menu undetectable.
-/

namespace Unification.Engine.GameChoice

open scoped BigOperators

/-! ## (a) Exit caps extraction -/

section ExitCap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Payoff of individual `i` in a participation game where every individual
chooses `stay : Bool` (`true` = remain under the collective allocation `payoff`,
`false` = exit and take `outside i`). -/
def participationPayoff (payoff outside : ι → ℝ) (i : ι) (stay : Bool) : ℝ :=
  if stay then payoff i else outside i

omit [Fintype ι] [DecidableEq ι] in
/-- Every non-leader individual choosing to stay (`true`) is individually
best-responding against their exit option (`false`) iff no non-leader is left
below their outside option `outside i`. -/
theorem stay_equilibrium_iff_ir (leader : ι) (payoff outside : ι → ℝ) :
    (∀ i, i ≠ leader →
      participationPayoff payoff outside i false ≤
      participationPayoff payoff outside i true) ↔
    (∀ i, i ≠ leader → outside i ≤ payoff i) := by
  simp [participationPayoff]

/-- The maximum take attainable by the individual holding `leader` when total
surplus is `S` and each other individual `i ≠ leader` has outside option
`outside i`. -/
def attainableExtraction (leader : ι) (S : ℝ) (outside : ι → ℝ) : ℝ :=
  S - ∑ i ∈ Finset.univ.erase leader, outside i

/-- **(a) Exit caps extraction.** If total distributed payoffs do not exceed
surplus `S`, and no non-leader individual is left below their outside option
`outside i`, then the individual holding the `leader` role takes at most
`S - ∑_{i ≠ leader} outside i`. -/
theorem exit_caps_leader_take (leader : ι) (S : ℝ) (payoff outside : ι → ℝ)
    (hbudget : ∑ i : ι, payoff i ≤ S)
    (hir : ∀ i, i ≠ leader → outside i ≤ payoff i) :
    payoff leader ≤ attainableExtraction leader S outside := by
  unfold attainableExtraction
  have hsplit : ∑ i : ι, payoff i = payoff leader + ∑ i ∈ Finset.univ.erase leader, payoff i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ leader)]
  have hsum_ge :
      ∑ i ∈ Finset.univ.erase leader, outside i ≤
      ∑ i ∈ Finset.univ.erase leader, payoff i := by
    apply Finset.sum_le_sum
    intro i hi
    exact hir i (Finset.mem_erase.mp hi).1
  linarith

/-- Uniform outside-option specialization: if every non-leader individual has
outside option `u₀`, the leader's take is bounded by
`S - (card (univ.erase leader)) * u₀`. -/
theorem exit_caps_leader_take_uniform (leader : ι) (S u₀ : ℝ) (payoff : ι → ℝ)
    (hbudget : ∑ i : ι, payoff i ≤ S)
    (hir : ∀ i, i ≠ leader → u₀ ≤ payoff i) :
    payoff leader ≤ S - ((Finset.univ.erase leader).card : ℝ) * u₀ := by
  have h := exit_caps_leader_take leader S payoff (fun _ => u₀) hbudget hir
  unfold attainableExtraction at h
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- Allocation that gives every non-leader individual their outside option
`outside i` and assigns the residual surplus to the individual holding `leader`. -/
def maxTakeAllocation (leader : ι) (S : ℝ) (outside : ι → ℝ) (i : ι) : ℝ :=
  if i = leader then attainableExtraction leader S outside else outside i

/-- **Sharpness of the exit cap.** `maxTakeAllocation` exhausts the budget `S`,
keeps every non-leader weakly above their outside option, and gives the
individual holding `leader` exactly `attainableExtraction leader S outside`. -/
theorem exit_cap_is_sharp (leader : ι) (S : ℝ) (outside : ι → ℝ) :
    (∑ i : ι, maxTakeAllocation leader S outside i = S) ∧
    (∀ i, i ≠ leader → outside i ≤ maxTakeAllocation leader S outside i) ∧
    (maxTakeAllocation leader S outside leader = attainableExtraction leader S outside) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ leader)]
    have hrest :
        ∑ i ∈ Finset.univ.erase leader, maxTakeAllocation leader S outside i =
        ∑ i ∈ Finset.univ.erase leader, outside i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [maxTakeAllocation, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp [maxTakeAllocation, attainableExtraction]
  · intro i hi
    simp [maxTakeAllocation, hi]
  · simp [maxTakeAllocation]

/-! ## (b) Enclosure raises attainable extraction by exactly the lost outside value -/

/-- Total outside-option value lost by non-leader individuals when enclosure
lowers outside options from `outside` to `outside'`. -/
def lostOutsideValue (leader : ι) (outside outside' : ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase leader, (outside i - outside' i)

/-- **(b) Enclosure identity.** Changing non-leaders' outside options from
`outside` to `outside'` changes the leader's attainable extraction by
**exactly** `lostOutsideValue leader outside outside'`. -/
theorem enclosure_raises_extraction_exact (leader : ι) (S : ℝ)
    (outside outside' : ι → ℝ) :
    attainableExtraction leader S outside' - attainableExtraction leader S outside =
      lostOutsideValue leader outside outside' := by
  unfold attainableExtraction lostOutsideValue
  rw [Finset.sum_sub_distrib]
  ring

/-- If enclosure weakens no non-leader's outside option upward (`outside' ≤ outside`)
and strictly reduces at least one non-leader's outside option, attainable
extraction strictly rises. -/
theorem enclosure_strictly_raises_extraction (leader : ι) (S : ℝ)
    (outside outside' : ι → ℝ)
    (hle : ∀ i, i ≠ leader → outside' i ≤ outside i)
    (hlt : ∃ i₀, i₀ ≠ leader ∧ outside' i₀ < outside i₀) :
    attainableExtraction leader S outside < attainableExtraction leader S outside' := by
  have hid := enclosure_raises_extraction_exact leader S outside outside'
  obtain ⟨i₀, hi₀_ne, hi₀_lt⟩ := hlt
  have hpos : 0 < lostOutsideValue leader outside outside' := by
    unfold lostOutsideValue
    have hzero : (0 : ℝ) = ∑ _i ∈ Finset.univ.erase leader, (0 : ℝ) := by simp
    rw [hzero]
    apply Finset.sum_lt_sum
    · intro i hi
      exact sub_nonneg.mpr (hle i (Finset.mem_erase.mp hi).1)
    · refine ⟨i₀, Finset.mem_erase.mpr ⟨hi₀_ne, Finset.mem_univ i₀⟩, ?_⟩
      linarith
  linarith

/-- Complete enclosure (driving every non-leader's outside option to `0`)
raises attainable extraction to the entire surplus `S`. -/
theorem complete_enclosure_captures_full_surplus (leader : ι) (S : ℝ)
    (outside : ι → ℝ) :
    attainableExtraction leader S (fun _ => 0) = S ∧
    attainableExtraction leader S (fun _ => 0) - attainableExtraction leader S outside =
      ∑ i ∈ Finset.univ.erase leader, outside i := by
  constructor
  · simp [attainableExtraction]
  · simp [attainableExtraction]

end ExitCap

/-! ## (c) Seasonal switching between games -/

/-- Two canonical seasons in a seasonal-switching model (e.g. dispersed foraging
vs. concentrated collective harvest / winter aggregation). -/
inductive Season where
  | dispersal
  | aggregation
  deriving DecidableEq, Repr

instance : Fintype Season where
  elems := {.dispersal, .aggregation}
  complete s := by cases s <;> simp

/-- Two canonical institutional rule sets available to individuals. -/
inductive RuleSet where
  | egalitarian
  | hierarchical
  deriving DecidableEq, Repr

instance : Fintype RuleSet where
  elems := {.egalitarian, .hierarchical}
  complete r := by cases r <;> simp

/-- Season- and rule-dependent equilibrium payoffs for each individual `i : ι`. -/
structure SeasonalGameFamily (ι : Type*) where
  payoff : ι → Season → RuleSet → ℝ

namespace SeasonalGameFamily

variable {ι : Type*}

/-- Annual payoff of individual `i` under a seasonal policy `π : Season → RuleSet`
when switching between distinct rule sets across the two seasons incurs a
per-individual transition cost `switchCost`. -/
def annualPayoff (F : SeasonalGameFamily ι) (switchCost : ℝ) (i : ι)
    (π : Season → RuleSet) : ℝ :=
  F.payoff i .dispersal (π .dispersal) + F.payoff i .aggregation (π .aggregation) -
    (if π .dispersal = π .aggregation then 0 else switchCost)

/-- Permanent egalitarian policy (same rule in both seasons). -/
def alwaysEgalitarian : Season → RuleSet := fun _ => .egalitarian

/-- Permanent hierarchical policy (same rule in both seasons). -/
def alwaysHierarchical : Season → RuleSet := fun _ => .hierarchical

/-- Seasonal switching policy: egalitarian during dispersal, hierarchical
during aggregation. -/
def seasonalSwitch : Season → RuleSet
  | .dispersal => .egalitarian
  | .aggregation => .hierarchical

/-- **(c) Seasonal switching dominates committing to either fixed rule
(zero switching cost).** If every individual strictly prefers egalitarian rules
in the dispersal season and hierarchical rules in the aggregation season, then
seasonal switching strictly Pareto-dominates both permanent egalitarianism and
permanent hierarchy for every individual. -/
theorem switching_dominates_fixed_rule (F : SeasonalGameFamily ι)
    (hdisp : ∀ i, F.payoff i .dispersal .hierarchical < F.payoff i .dispersal .egalitarian)
    (hagg : ∀ i, F.payoff i .aggregation .egalitarian < F.payoff i .aggregation .hierarchical) :
    (∀ i, F.annualPayoff 0 i alwaysEgalitarian < F.annualPayoff 0 i seasonalSwitch) ∧
    (∀ i, F.annualPayoff 0 i alwaysHierarchical < F.annualPayoff 0 i seasonalSwitch) := by
  constructor
  · intro i
    simp only [annualPayoff, alwaysEgalitarian, seasonalSwitch, ite_true]
    have hne : RuleSet.egalitarian ≠ RuleSet.hierarchical := by decide
    simp only [hne, ite_false, sub_zero]
    linarith [hagg i]
  · intro i
    simp only [annualPayoff, alwaysHierarchical, seasonalSwitch, ite_true]
    have hne : RuleSet.egalitarian ≠ RuleSet.hierarchical := by decide
    simp only [hne, ite_false, sub_zero]
    linarith [hdisp i]

/-- **Exact switching-cost threshold.** With transition cost `c`, seasonal
switching beats permanent egalitarianism for individual `i` iff `c` is strictly
less than the aggregation-season gain of hierarchy, and beats permanent
hierarchy iff `c` is strictly less than the dispersal-season gain of
egalitarianism. -/
theorem switching_dominates_with_cost_iff (F : SeasonalGameFamily ι) (c : ℝ) (i : ι) :
    (F.annualPayoff c i alwaysEgalitarian < F.annualPayoff c i seasonalSwitch ↔
      c < F.payoff i .aggregation .hierarchical - F.payoff i .aggregation .egalitarian) ∧
    (F.annualPayoff c i alwaysHierarchical < F.annualPayoff c i seasonalSwitch ↔
      c < F.payoff i .dispersal .egalitarian - F.payoff i .dispersal .hierarchical) := by
  have hne : RuleSet.egalitarian ≠ RuleSet.hierarchical := by decide
  constructor <;>
  · simp only [annualPayoff, alwaysEgalitarian, alwaysHierarchical, seasonalSwitch,
      ite_true, hne, ite_false, sub_zero]
    constructor <;> intro h <;> linarith

end SeasonalGameFamily

/-- Concrete two-season payoff model for `n` individuals: egalitarian rules
yield `4` in dispersal and `2` in aggregation; hierarchical rules yield `2` in
dispersal and `5` in aggregation. -/
def seasonalHuntFamily (n : ℕ) : SeasonalGameFamily (Fin n) where
  payoff _ s r :=
    match s, r with
    | .dispersal, .egalitarian => 4
    | .dispersal, .hierarchical => 2
    | .aggregation, .egalitarian => 2
    | .aggregation, .hierarchical => 5

/-- Unconditional instantiation of (c): with zero switching cost, seasonal
switching (`9`) strictly dominates permanent egalitarianism (`6`) and permanent
hierarchy (`7`) for every individual. -/
theorem seasonalHunt_switching_dominates (n : ℕ) :
    (∀ i : Fin n,
      (seasonalHuntFamily n).annualPayoff 0 i SeasonalGameFamily.alwaysEgalitarian <
      (seasonalHuntFamily n).annualPayoff 0 i SeasonalGameFamily.seasonalSwitch) ∧
    (∀ i : Fin n,
      (seasonalHuntFamily n).annualPayoff 0 i SeasonalGameFamily.alwaysHierarchical <
      (seasonalHuntFamily n).annualPayoff 0 i SeasonalGameFamily.seasonalSwitch) := by
  apply SeasonalGameFamily.switching_dominates_fixed_rule
  · intro i; simp [seasonalHuntFamily]; norm_num
  · intro i; simp [seasonalHuntFamily]; norm_num

/-- **Counterexample to switching dominance when transition cost is high.**
In `seasonalHuntFamily`, if dismantling/rebuilding the rule set costs `c = 4`
per individual, permanent hierarchy (`7`) strictly beats seasonal switching
(`9 - 4 = 5`): lock-in costs can prevent switching even when both seasons favor
opposite rules. -/
theorem seasonalHunt_high_cost_blocks_switch (n : ℕ) (i : Fin n) :
    (seasonalHuntFamily n).annualPayoff 4 i SeasonalGameFamily.seasonalSwitch <
    (seasonalHuntFamily n).annualPayoff 4 i SeasonalGameFamily.alwaysHierarchical := by
  have hne : RuleSet.egalitarian ≠ RuleSet.hierarchical := by decide
  simp only [SeasonalGameFamily.annualPayoff, SeasonalGameFamily.seasonalSwitch,
    SeasonalGameFamily.alwaysHierarchical, seasonalHuntFamily, ite_true, hne, ite_false]
  norm_num

/-! ## (d) Single-season records underdetermine the set of available games -/

/-- A society's institutional regime consists of the finite menu of rule sets
available to its individuals (`menu`) and the rule set they actually play in
each season (`policy`), constrained to lie in `menu`. -/
structure InstitutionalRegime where
  menu : Finset RuleSet
  policy : Season → RuleSet
  policy_mem : ∀ s, policy s ∈ menu

/-- What an observer sees in a single season `s₀`: the active rule set `policy s₀`
and every individual's realized payoff in season `s₀`. -/
def observeSeason {ι : Type*} (F : SeasonalGameFamily ι) (s₀ : Season)
    (R : InstitutionalRegime) : RuleSet × (ι → ℝ) :=
  (R.policy s₀, fun i => F.payoff i s₀ (R.policy s₀))

/-- A single-game hierarchical world: only `.hierarchical` is in the menu. -/
def fixedHierarchicalRegime : InstitutionalRegime where
  menu := {.hierarchical}
  policy := SeasonalGameFamily.alwaysHierarchical
  policy_mem _ := by simp [SeasonalGameFamily.alwaysHierarchical]

/-- A single-game egalitarian world: only `.egalitarian` is in the menu. -/
def fixedEgalitarianRegime : InstitutionalRegime where
  menu := {.egalitarian}
  policy := SeasonalGameFamily.alwaysEgalitarian
  policy_mem _ := by simp [SeasonalGameFamily.alwaysEgalitarian]

/-- A seasonal-switching world: both rule sets are in the menu, and individuals
switch between them across seasons. -/
def switchingRegime : InstitutionalRegime where
  menu := {.egalitarian, .hierarchical}
  policy := SeasonalGameFamily.seasonalSwitch
  policy_mem s := by cases s <;> simp [SeasonalGameFamily.seasonalSwitch]

/-- A latent-option world: both rule sets are available in the menu, but
individuals play `.hierarchical` in both seasons (e.g. because of high
switching cost or enclosure). -/
def latentOptionRegime : InstitutionalRegime where
  menu := {.egalitarian, .hierarchical}
  policy := SeasonalGameFamily.alwaysHierarchical
  policy_mem _ := by simp [SeasonalGameFamily.alwaysHierarchical]

/-- **(d.1) Single-season underdetermination.** A record of the aggregation
season alone (both the active rule set and every individual's payoffs) is
identical in `fixedHierarchicalRegime` and `switchingRegime`, even though the
two worlds have different sets of available games (`menu`) and different
policies. Symmetrically, the dispersal season alone cannot distinguish
`fixedEgalitarianRegime` from `switchingRegime`. -/
theorem single_season_record_underdetermines_menu {ι : Type*}
    (F : SeasonalGameFamily ι) :
    (fixedHierarchicalRegime.menu ≠ switchingRegime.menu ∧
      observeSeason F .aggregation fixedHierarchicalRegime =
      observeSeason F .aggregation switchingRegime) ∧
    (fixedEgalitarianRegime.menu ≠ switchingRegime.menu ∧
      observeSeason F .dispersal fixedEgalitarianRegime =
      observeSeason F .dispersal switchingRegime) := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro h
      have hmem : RuleSet.egalitarian ∈ fixedHierarchicalRegime.menu := by
        rw [h]; simp [switchingRegime]
      simp [fixedHierarchicalRegime] at hmem
    · simp [observeSeason, fixedHierarchicalRegime, switchingRegime,
        SeasonalGameFamily.alwaysHierarchical, SeasonalGameFamily.seasonalSwitch]
  · refine ⟨?_, ?_⟩
    · intro h
      have hmem : RuleSet.hierarchical ∈ fixedEgalitarianRegime.menu := by
        rw [h]; simp [switchingRegime]
      simp [fixedEgalitarianRegime] at hmem
    · simp [observeSeason, fixedEgalitarianRegime, switchingRegime,
        SeasonalGameFamily.alwaysEgalitarian, SeasonalGameFamily.seasonalSwitch]

/-- **(d.2) Observable signature of switching.** If an observer records two
seasons `s₁, s₂` and observes two distinct active rule sets
`R.policy s₁ ≠ R.policy s₂`, then the menu of available games strictly contains
at least two games (`2 ≤ R.menu.card`). -/
theorem two_season_switch_identifies_multiplicity (R : InstitutionalRegime)
    {s₁ s₂ : Season} (hswitch : R.policy s₁ ≠ R.policy s₂) :
    2 ≤ R.menu.card := by
  have hsub : ({R.policy s₁, R.policy s₂} : Finset RuleSet) ⊆ R.menu := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact R.policy_mem s₁
    · exact R.policy_mem s₂
  have hcard : ({R.policy s₁, R.policy s₂} : Finset RuleSet).card = 2 :=
    Finset.card_pair hswitch
  calc 2 = ({R.policy s₁, R.policy s₂} : Finset RuleSet).card := hcard.symm
    _ ≤ R.menu.card := Finset.card_le_card hsub

/-- **(d.3) Absence of switching does not certify a single-game world.**
Even observing *every* season's active rule and payoffs cannot distinguish
`fixedHierarchicalRegime` (only one game exists) from `latentOptionRegime`
(an alternative egalitarian game exists in the menu but is not triggered in the
observed window). -/
theorem constant_play_does_not_exclude_unused_game {ι : Type*}
    (F : SeasonalGameFamily ι) :
    fixedHierarchicalRegime.menu ≠ latentOptionRegime.menu ∧
    (∀ s : Season,
      observeSeason F s fixedHierarchicalRegime =
      observeSeason F s latentOptionRegime) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hmem : RuleSet.egalitarian ∈ fixedHierarchicalRegime.menu := by
      rw [h]; simp [latentOptionRegime]
    simp [fixedHierarchicalRegime] at hmem
  · intro s
    simp [observeSeason, fixedHierarchicalRegime, latentOptionRegime,
      SeasonalGameFamily.alwaysHierarchical]

/-!
## Epistemic status of Graeber–Wengrow empirical claims

Graeber and Wengrow's historical synthesis (Wengrow & Graeber 2015; Graeber &
Wengrow 2021) argues that seasonal institutional oscillation and deliberate
political choice were widespread in pre-agricultural human societies. That
empirical claim is actively contested in archaeology and quantitative history
(e.g. Scheidel 2022, Feinman 2022, Smith 2022; compare Singh & Glowacki 2022
and Smith & Codding 2021).

In accordance with the library's epistemic discipline, these empirical claims
are recorded here as **hypotheses with status `underdetermined`**, never as
proved theorems. The theorems above establish only the conditional game-theoretic
mechanics (what happens *if* exit is available, *if* enclosure lowers exit,
*if* seasonal payoffs invert, and *why* single-season traces underdetermine
the menu).
-/

/-- Epistemic status tag separating proved mathematics from contested
historical hypotheses. -/
inductive EpistemicStatus where
  | provedConditional
  | underdetermined
  deriving DecidableEq, Repr

/-- Structured record of an empirical/historical hypothesis whose mathematical
mechanism is formalized above but whose empirical prevalence remains
underdetermined by the surviving record. -/
structure EmpiricalHypothesis where
  label : String
  claim : String
  epistemicStatus : EpistemicStatus
  contestationNote : String

/-- Graeber & Wengrow's seasonal political oscillation claim, recorded strictly
as an underdetermined empirical hypothesis rather than a theorem. -/
def graeberWengrowSeasonalHypothesis : EmpiricalHypothesis where
  label := "Graeber–Wengrow seasonal oscillation"
  claim :=
    "Pre-agricultural societies routinely alternated deliberately between " ++
    "hierarchical and egalitarian rule sets across seasons."
  epistemicStatus := .underdetermined
  contestationNote :=
    "Wengrow & Graeber (2015, JRAI 21(3):597–619) and Graeber & Wengrow (2021) " ++
    "document ethnographic cases; generalization to deep prehistory is contested " ++
    "(Scheidel 2022, Feinman 2022, Smith 2022 in Cliodynamics) and underdetermined " ++
    "by preservation-filtered single-season archaeological traces."

/-- Graeber & Wengrow's conscious institutional refusal claim, recorded strictly
as an underdetermined empirical hypothesis rather than a theorem. -/
def graeberWengrowInstitutionalChoiceHypothesis : EmpiricalHypothesis where
  label := "Graeber–Wengrow institutional refusal"
  claim :=
    "Observed egalitarianism in the archaeological/ethnographic record often " ++
    "reflects deliberate rejection of known hierarchical alternatives rather " ++
    "than absence of capacity for hierarchy."
  epistemicStatus := .underdetermined
  contestationNote :=
    "By constant_play_does_not_exclude_unused_game, an unexercised alternative " ++
    "in the menu leaves the same trace as its absence; distinguishing deliberate " ++
    "refusal from ecological constraint (Smith & Codding 2021, PNAS 118(13)) " ++
    "requires independent evidence beyond the realized institutional trace."

#print axioms Unification.Engine.GameChoice.stay_equilibrium_iff_ir
#print axioms Unification.Engine.GameChoice.exit_caps_leader_take
#print axioms Unification.Engine.GameChoice.exit_cap_is_sharp
#print axioms Unification.Engine.GameChoice.enclosure_raises_extraction_exact
#print axioms Unification.Engine.GameChoice.enclosure_strictly_raises_extraction
#print axioms Unification.Engine.GameChoice.SeasonalGameFamily.switching_dominates_fixed_rule
#print axioms Unification.Engine.GameChoice.SeasonalGameFamily.switching_dominates_with_cost_iff
#print axioms Unification.Engine.GameChoice.seasonalHunt_switching_dominates
#print axioms Unification.Engine.GameChoice.seasonalHunt_high_cost_blocks_switch
#print axioms Unification.Engine.GameChoice.single_season_record_underdetermines_menu
#print axioms Unification.Engine.GameChoice.two_season_switch_identifies_multiplicity
#print axioms Unification.Engine.GameChoice.constant_play_does_not_exclude_unused_game

end Unification.Engine.GameChoice
