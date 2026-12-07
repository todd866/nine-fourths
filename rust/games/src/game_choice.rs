//! Exit-bounded extraction, enclosure gains, seasonal switching with switching cost, and
//! single-season institutional observation matching `Unification/Engine/GameChoice.lean`.
//!
//! Players throughout are individuals (`0..n`); a leader is a named individual index `leader`.
//! Historical and archaeological claims about prehistoric political switching are contested
//! (`EpistemicStatus.underdetermined` in Lean) and are **CONJECTURE** beyond the conditional
//! mathematics implemented here.

use crate::{Error, Rational, Result};

/// Individual participation payoff: `payoff` if staying (`true`), `outside` if exiting (`false`).
///
/// Mirrors `Unification.Engine.GameChoice.participationPayoff`.
#[must_use]
pub const fn participation_payoff(payoff: Rational, outside: Rational, stay: bool) -> Rational {
    if stay { payoff } else { outside }
}

/// Check whether every non-leader individual `i ≠ leader` weakly prefers staying to exiting
/// (`∀ i ≠ leader, outside[i] ≤ payoffs[i]`).
///
/// Mirrors `Unification.Engine.GameChoice.stay_equilibrium_iff_ir`.
pub fn is_stay_equilibrium(
    leader: usize,
    payoffs: &[Rational],
    outside: &[Rational],
) -> Result<bool> {
    if payoffs.is_empty() || payoffs.len() != outside.len() {
        return Err(Error::InvalidInput(
            "payoffs and outside options must be nonempty and of equal length".into(),
        ));
    }
    if leader >= payoffs.len() {
        return Err(Error::InvalidInput(format!(
            "leader index {leader} out of bounds for {} individuals",
            payoffs.len()
        )));
    }
    for i in 0..payoffs.len() {
        if i != leader && outside[i] > payoffs[i] {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Maximum take attainable by the individual holding `leader`:
/// `S - ∑_{i ≠ leader} outside[i]`.
///
/// Mirrors `Unification.Engine.GameChoice.attainableExtraction` and `exit_caps_leader_take`.
pub fn attainable_extraction(
    leader: usize,
    surplus: Rational,
    outside: &[Rational],
) -> Result<Rational> {
    if outside.is_empty() {
        return Err(Error::InvalidInput(
            "outside options slice must be nonempty".into(),
        ));
    }
    if leader >= outside.len() {
        return Err(Error::InvalidInput(format!(
            "leader index {leader} out of bounds for {} individuals",
            outside.len()
        )));
    }
    let mut sum_other = Rational::ZERO;
    for (i, &u) in outside.iter().enumerate() {
        if i != leader {
            sum_other = sum_other.checked_add(u)?;
        }
    }
    surplus.checked_sub(sum_other)
}

/// Uniform outside-option specialization: `S - (n - 1) * u0`.
///
/// Mirrors `Unification.Engine.GameChoice.exit_caps_leader_take_uniform`.
pub fn attainable_extraction_uniform(
    num_individuals: usize,
    surplus: Rational,
    u0: Rational,
) -> Result<Rational> {
    if num_individuals == 0 {
        return Err(Error::InvalidInput(
            "num_individuals must be at least 1".into(),
        ));
    }
    let others = i128::try_from(num_individuals - 1)
        .map_err(|_| Error::ArithmeticOverflow("attainable_extraction_uniform"))?;
    let total_outside = Rational::from_int(others).checked_mul(u0)?;
    surplus.checked_sub(total_outside)
}

/// Sharp allocation attaining the exit cap: each non-leader individual `i ≠ leader` receives
/// `outside[i]`, and `leader` receives `attainable_extraction(leader, surplus, outside)`.
///
/// Mirrors `Unification.Engine.GameChoice.maxTakeAllocation` and `exit_cap_is_sharp`.
pub fn max_take_allocation(
    leader: usize,
    surplus: Rational,
    outside: &[Rational],
) -> Result<Vec<Rational>> {
    let leader_take = attainable_extraction(leader, surplus, outside)?;
    let mut alloc = outside.to_vec();
    alloc[leader] = leader_take;
    Ok(alloc)
}

/// Total outside-option value lost by non-leader individuals under enclosure:
/// `∑_{i ≠ leader} (outside_before[i] - outside_after[i])`.
///
/// Mirrors `Unification.Engine.GameChoice.lostOutsideValue`.
pub fn lost_outside_value(
    leader: usize,
    outside_before: &[Rational],
    outside_after: &[Rational],
) -> Result<Rational> {
    if outside_before.is_empty() || outside_before.len() != outside_after.len() {
        return Err(Error::InvalidInput(
            "outside_before and outside_after must be nonempty and of equal length".into(),
        ));
    }
    if leader >= outside_before.len() {
        return Err(Error::InvalidInput(format!(
            "leader index {leader} out of bounds for {} individuals",
            outside_before.len()
        )));
    }
    let mut total = Rational::ZERO;
    for i in 0..outside_before.len() {
        if i != leader {
            let delta = outside_before[i].checked_sub(outside_after[i])?;
            total = total.checked_add(delta)?;
        }
    }
    Ok(total)
}

/// Exact comparison of attainable extraction before and after an enclosure shift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnclosureAnalysis {
    /// Leader's attainable extraction before enclosure.
    pub extraction_before: Rational,
    /// Leader's attainable extraction after enclosure.
    pub extraction_after: Rational,
    /// Exact gain `extraction_after - extraction_before == lost_outside_value`.
    pub enclosure_gain: Rational,
    /// `true` iff no non-leader's outside option rose and at least one strictly fell.
    pub strictly_raised_by_weakening: bool,
    /// Attainable extraction under complete enclosure (`outside = 0` everywhere), equal to `S`.
    pub complete_enclosure_extraction: Rational,
    /// Additional take from `outside_before` to complete enclosure (`∑_{i ≠ leader} outside_before[i]`).
    pub complete_enclosure_gain: Rational,
}

/// Analyze an enclosure shift from `outside_before` to `outside_after` under surplus `S`.
///
/// Mirrors `enclosure_raises_extraction_exact`, `enclosure_strictly_raises_extraction`, and
/// `complete_enclosure_captures_full_surplus`.
pub fn analyze_enclosure(
    leader: usize,
    surplus: Rational,
    outside_before: &[Rational],
    outside_after: &[Rational],
) -> Result<EnclosureAnalysis> {
    let extraction_before = attainable_extraction(leader, surplus, outside_before)?;
    let extraction_after = attainable_extraction(leader, surplus, outside_after)?;
    let enclosure_gain = lost_outside_value(leader, outside_before, outside_after)?;
    let mut all_le = true;
    let mut any_lt = false;
    for i in 0..outside_before.len() {
        if i != leader {
            if outside_after[i] > outside_before[i] {
                all_le = false;
            }
            if outside_after[i] < outside_before[i] {
                any_lt = true;
            }
        }
    }
    let zeros = vec![Rational::ZERO; outside_before.len()];
    let complete_enclosure_extraction = attainable_extraction(leader, surplus, &zeros)?;
    let complete_enclosure_gain = complete_enclosure_extraction.checked_sub(extraction_before)?;
    Ok(EnclosureAnalysis {
        extraction_before,
        extraction_after,
        enclosure_gain,
        strictly_raised_by_weakening: all_le && any_lt,
        complete_enclosure_extraction,
        complete_enclosure_gain,
    })
}

/// Two canonical seasons in the seasonal-switching model (`Unification.Engine.GameChoice.Season`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Season {
    /// Dispersed foraging / low-density season.
    Dispersal,
    /// Concentrated collective harvest / aggregation season.
    Aggregation,
}

impl Season {
    /// Canonical lowercase label.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Dispersal => "dispersal",
            Self::Aggregation => "aggregation",
        }
    }
}

/// Two canonical institutional rule sets (`Unification.Engine.GameChoice.RuleSet`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuleSet {
    /// Egalitarian rule set.
    Egalitarian,
    /// Hierarchical rule set.
    Hierarchical,
}

impl RuleSet {
    /// Canonical lowercase label.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Egalitarian => "egalitarian",
            Self::Hierarchical => "hierarchical",
        }
    }
}

/// A two-season institutional policy mapping each [`Season`] to a [`RuleSet`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeasonalPolicy {
    /// Rule set played during dispersal.
    pub dispersal: RuleSet,
    /// Rule set played during aggregation.
    pub aggregation: RuleSet,
}

impl SeasonalPolicy {
    /// Permanent egalitarian policy (`alwaysEgalitarian`).
    pub const ALWAYS_EGALITARIAN: Self = Self {
        dispersal: RuleSet::Egalitarian,
        aggregation: RuleSet::Egalitarian,
    };

    /// Permanent hierarchical policy (`alwaysHierarchical`).
    pub const ALWAYS_HIERARCHICAL: Self = Self {
        dispersal: RuleSet::Hierarchical,
        aggregation: RuleSet::Hierarchical,
    };

    /// Seasonal switching policy (`seasonalSwitch`): egalitarian in dispersal, hierarchical in
    /// aggregation.
    pub const SEASONAL_SWITCH: Self = Self {
        dispersal: RuleSet::Egalitarian,
        aggregation: RuleSet::Hierarchical,
    };

    /// Rule set active in `season`.
    #[must_use]
    pub const fn rule_in(self, season: Season) -> RuleSet {
        match season {
            Season::Dispersal => self.dispersal,
            Season::Aggregation => self.aggregation,
        }
    }
}

/// Season- and rule-dependent payoffs for one individual.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IndividualSeasonalPayoffs {
    /// Payoff in dispersal under egalitarian rules.
    pub disp_egal: Rational,
    /// Payoff in dispersal under hierarchical rules.
    pub disp_hier: Rational,
    /// Payoff in aggregation under egalitarian rules.
    pub agg_egal: Rational,
    /// Payoff in aggregation under hierarchical rules.
    pub agg_hier: Rational,
}

impl IndividualSeasonalPayoffs {
    /// Look up the individual's payoff in `(season, rule)`.
    #[must_use]
    pub const fn payoff(self, season: Season, rule: RuleSet) -> Rational {
        match (season, rule) {
            (Season::Dispersal, RuleSet::Egalitarian) => self.disp_egal,
            (Season::Dispersal, RuleSet::Hierarchical) => self.disp_hier,
            (Season::Aggregation, RuleSet::Egalitarian) => self.agg_egal,
            (Season::Aggregation, RuleSet::Hierarchical) => self.agg_hier,
        }
    }

    /// Annual payoff under `policy` with per-individual transition cost `switch_cost`.
    ///
    /// Mirrors `SeasonalGameFamily.annualPayoff`.
    pub fn annual_payoff(self, switch_cost: Rational, policy: SeasonalPolicy) -> Result<Rational> {
        let base = self
            .payoff(Season::Dispersal, policy.dispersal)
            .checked_add(self.payoff(Season::Aggregation, policy.aggregation))?;
        if policy.dispersal == policy.aggregation {
            Ok(base)
        } else {
            base.checked_sub(switch_cost)
        }
    }
}

/// Exact comparison of seasonal switching against both fixed rules for one individual.
///
/// Mirrors `switching_dominates_fixed_rule` and `switching_dominates_with_cost_iff`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeasonalComparison {
    /// Annual payoff under permanent egalitarianism.
    pub always_egalitarian: Rational,
    /// Annual payoff under permanent hierarchy.
    pub always_hierarchical: Rational,
    /// Annual payoff under seasonal switching after subtracting `switch_cost`.
    pub seasonal_switch: Rational,
    /// Aggregation-season gain of hierarchy: `u(agg, hier) - u(agg, egal)`.
    pub agg_hierarchy_gain: Rational,
    /// Dispersal-season gain of egalitarianism: `u(disp, egal) - u(disp, hier)`.
    pub disp_egalitarian_gain: Rational,
    /// `true` iff `seasonal_switch > always_egalitarian` (iff `switch_cost < agg_hierarchy_gain`).
    pub switch_beats_egalitarian: bool,
    /// `true` iff `seasonal_switch > always_hierarchical` (iff `switch_cost < disp_egalitarian_gain`).
    pub switch_beats_hierarchical: bool,
    /// `true` iff seasonal switching strictly dominates both fixed rules.
    pub switch_dominates_both: bool,
}

/// Compare seasonal switching with transition cost `switch_cost` against permanent egalitarianism
/// and permanent hierarchy for an individual.
pub fn compare_seasonal_switching(
    payoffs: IndividualSeasonalPayoffs,
    switch_cost: Rational,
) -> Result<SeasonalComparison> {
    let always_egalitarian =
        payoffs.annual_payoff(switch_cost, SeasonalPolicy::ALWAYS_EGALITARIAN)?;
    let always_hierarchical =
        payoffs.annual_payoff(switch_cost, SeasonalPolicy::ALWAYS_HIERARCHICAL)?;
    let seasonal_switch = payoffs.annual_payoff(switch_cost, SeasonalPolicy::SEASONAL_SWITCH)?;
    let agg_hierarchy_gain = payoffs.agg_hier.checked_sub(payoffs.agg_egal)?;
    let disp_egalitarian_gain = payoffs.disp_egal.checked_sub(payoffs.disp_hier)?;
    let switch_beats_egalitarian = seasonal_switch > always_egalitarian;
    let switch_beats_hierarchical = seasonal_switch > always_hierarchical;
    Ok(SeasonalComparison {
        always_egalitarian,
        always_hierarchical,
        seasonal_switch,
        agg_hierarchy_gain,
        disp_egalitarian_gain,
        switch_beats_egalitarian,
        switch_beats_hierarchical,
        switch_dominates_both: switch_beats_egalitarian && switch_beats_hierarchical,
    })
}

/// Concrete two-season payoff family `seasonalHuntFamily n` from `GameChoice.lean`:
/// `(disp_egal=4, disp_hier=2, agg_egal=2, agg_hier=5)` for each of `n` individuals.
#[must_use]
pub fn seasonal_hunt_family(n: usize) -> Vec<IndividualSeasonalPayoffs> {
    let row = IndividualSeasonalPayoffs {
        disp_egal: Rational::from_int(4),
        disp_hier: Rational::from_int(2),
        agg_egal: Rational::from_int(2),
        agg_hier: Rational::from_int(5),
    };
    vec![row; n]
}

/// Institutional regime consisting of the available `menu` of rule sets and active `policy`.
///
/// Mirrors `Unification.Engine.GameChoice.InstitutionalRegime`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstitutionalRegime {
    menu: Vec<RuleSet>,
    policy: SeasonalPolicy,
}

impl InstitutionalRegime {
    /// Construct an institutional regime after verifying both seasonal choices lie in `menu`.
    pub fn new(mut menu: Vec<RuleSet>, policy: SeasonalPolicy) -> Result<Self> {
        menu.sort();
        menu.dedup();
        if !menu.contains(&policy.dispersal) || !menu.contains(&policy.aggregation) {
            return Err(Error::InvalidInput(
                "institutional policy must only choose rules present in menu".into(),
            ));
        }
        Ok(Self { menu, policy })
    }

    /// Deduplicated menu of available rule sets.
    #[must_use]
    pub fn menu(&self) -> &[RuleSet] {
        &self.menu
    }

    /// Active seasonal policy.
    #[must_use]
    pub const fn policy(&self) -> SeasonalPolicy {
        self.policy
    }

    /// Observe the active rule set and realized per-individual payoffs in `season`.
    ///
    /// Mirrors `Unification.Engine.GameChoice.observeSeason`.
    #[must_use]
    pub fn observe_season(
        &self,
        family: &[IndividualSeasonalPayoffs],
        season: Season,
    ) -> (RuleSet, Vec<Rational>) {
        let active = self.policy.rule_in(season);
        let realized = family.iter().map(|p| p.payoff(season, active)).collect();
        (active, realized)
    }

    /// Observable multiplicity certificate: returns `true` iff two distinct rules are played
    /// across the two seasons (which implies `menu.len() >= 2` by
    /// `two_season_switch_identifies_multiplicity`).
    #[must_use]
    pub const fn observes_switch(&self) -> bool {
        self.policy.dispersal as u8 != self.policy.aggregation as u8
    }
}
