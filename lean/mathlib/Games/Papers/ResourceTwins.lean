/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pooled-Income Screening, Access Rationing, and Franchise Asymmetry

Formal core of pooled-income bid screening, access rationing, and franchise-asymmetry policy choice.

## Players (individuals, never reified "the market" or "the government")
The actors are **individual households/applicants** (e.g., a single-income family vs `k` working
adults pooling income into one dwelling), an **individual landlord or letting agent** scoring
applications at a posted rent, and an **individual vote-maximizing legislator** choosing among
housing policy levers whose costs fall on franchised property owners versus non-voting migrants.

## What is proved vs derived vs epistemic
* **Incentive structure & equilibrium (PROVED):**
  1. **The Half-Fact Arithmetic Identity (`pooled_bid_identity`)**:
     when `k ≥ 2` earners each with income `y > 0` occupy one dwelling instead of `1` earner
     (so dwellings-per-person drops by `1 / k < 1`), household income per dwelling rises to `k y`.
     Consequently, for any affordability ratio `τ > 0`, the pooled household's maximum affordable
     rent `k (τ y)` strictly exceeds the single-earner ceiling `τ y`, and at any common rent
     `r > 0`, the pooled household presents a strictly lower rent-to-income ratio (`r / (k y) < r / y`)
     — making it simultaneously the higher maximum bid AND the safer tenant covenant.
  2. **Screening hides exclusion from price indices (`screening_hides_exclusion_from_price_index`)**:
     when a letting agent rations a dwelling posted at `r₀` by accepting the applicant with the
     lowest rent-to-income ratio (safest covenant) rather than raising `r₀`, the recorded market
     rent change is identically `0` while the single-earner household's access drops to `0`.
  3. **Franchise-asymmetry policy equilibrium (`unfranchised_policy_dominates_for_legislator`,
     `electoral_threat_flips_incumbent_vote`)**:
     an individual legislator maximizing `votes - assetLoss` strictly prefers a policy lever whose
     cost falls entirely outside the franchise (`voterCost = 0`) over any lever imposing positive
     costs on voting property owners (`voterCost > 0`) — even when the franchised lever delivers
     strictly larger affordability relief — EXCEPT when electoral seat-loss risk from unaddressed
     voter anger exceeds the legislator's private asset loss (`assetLoss < seatLossRisk`), at
     which point voting against one's own asset book becomes individually optimal.
* **Operational diagnostic signature (DERIVED PREDICATE):**
  `RationedAccessSignature`: flat recorded rent (`r_post = r_pre`), strictly lower rent-to-income
  ratio of the winning pooled household, and zero access for the screened-out single-earner
  household — together with a positive pooled-bid premium `(k * roomRent) / wholeRent > 1`.
* **Literature verdict (DOC ONLY — NOT A THEOREM):**
  The pooled-bid mechanism is documented in
  severe-crowding tail data, while its magnitude in the body of the rental
  distribution (e.g. 4 working adults in a 3-bedroom house) remains unmeasured and awaits
  dedicated empirical instruments (such as a room-vs-dwelling pooled-bid premium and an
  access-denominated rental index).
-/

namespace Games.Papers.ResourceTwins

noncomputable section

/-! ### Section 1: The half-fact arithmetic identity and screening exclusion -/

/-- Dwellings per person when `k` working adults share one dwelling: `1 / k`. -/
def dwellingsPerPerson (k : ℕ) : ℝ := 1 / (k : ℝ)

/-- Household rent-to-income ratio at rent `r` for `k` earners with per-earner income `y`. -/
def rentToIncome (r y : ℝ) (k : ℕ) : ℝ := r / ((k : ℝ) * y)

/-- Maximum affordable rent at affordability threshold `τ` (e.g., `τ = 0.30`) for `k` earners. -/
def maxAffordableRent (τ y : ℝ) (k : ℕ) : ℝ := τ * ((k : ℝ) * y)

/-- **The Half-Fact Arithmetic Identity:**
For `k ≥ 2` working adults sharing a single dwelling (each earning `y > 0`), three facts are
jointly forced by one arithmetic identity:
1. Dwellings per person is strictly lower (`1 / k < 1` — the "sympathetic" reading);
2. Maximum affordable rent at any affordability threshold `τ > 0` is strictly higher
   (`maxAffordableRent τ y 1 < maxAffordableRent τ y k` — the "pooled bid" reading);
3. At any positive rent `r > 0`, the pooled household presents a strictly lower rent-to-income
   burden (`rentToIncome r y k < rentToIncome r y 1` — safer covenant on the letting agent's
   scoring sheet). -/
theorem pooled_bid_identity {k : ℕ} (hk : 2 ≤ k) {y τ r : ℝ}
    (hy : 0 < y) (hτ : 0 < τ) (hr : 0 < r) :
    dwellingsPerPerson k < dwellingsPerPerson 1 ∧
    maxAffordableRent τ y 1 < maxAffordableRent τ y k ∧
    rentToIncome r y k < rentToIncome r y 1 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold dwellingsPerPerson
    simp only [Nat.cast_one, div_one]
    exact (div_lt_one hkPos).mpr (by linarith)
  · unfold maxAffordableRent
    simp only [Nat.cast_one, one_mul]
    nlinarith [mul_pos hτ hy]
  · unfold rentToIncome
    simp only [Nat.cast_one, one_mul]
    exact div_lt_div_of_pos_left hr hy (by nlinarith)

/-- Screening decision of an individual letting agent facing two applicants at posted rent `r₀`:
an incumbent household with income `Y_inc` and a pooled household with income `Y_pool > Y_inc`.
Under covenant screening (lowest rent-to-income ratio wins at the posted rent `r₀`), the letting
agent selects the pooled household while recording transaction rent `r₀`. -/
structure ScreeningOutcome where
  postedRent : ℝ
  incumbentIncome : ℝ
  pooledIncome : ℝ
  hrent : 0 < postedRent
  hinc : 0 < incumbentIncome
  hpool_gt : incumbentIncome < pooledIncome

namespace ScreeningOutcome

/-- Transaction rent recorded by a price index when the agent screens at the posted rent `r₀`. -/
def recordedRent (S : ScreeningOutcome) : ℝ := S.postedRent

/-- Rent-to-income ratio of the incumbent household. -/
def incumbentRatio (S : ScreeningOutcome) : ℝ := S.postedRent / S.incumbentIncome

/-- Rent-to-income ratio of the pooled household. -/
def pooledRatio (S : ScreeningOutcome) : ℝ := S.postedRent / S.pooledIncome

/-- Indicator that the incumbent household wins the screening contest (`0` when strictly dominated
on covenant ratio). -/
def incumbentAccess (S : ScreeningOutcome) : ℝ :=
  if S.incumbentRatio ≤ S.pooledRatio then 1 else 0

/-- **Screening hides exclusion from dollar price indices:**
When `Y_inc < Y_pool`, the pooled household strictly dominates on rent-to-income covenant, the
incumbent's access collapses to `0`, and yet the recorded rent index registers `Δr = 0`. -/
theorem screening_hides_exclusion_from_price_index (S : ScreeningOutcome) :
    S.pooledRatio < S.incumbentRatio ∧
    S.recordedRent - S.postedRent = 0 ∧
    S.incumbentAccess = 0 := by
  have hrat : S.pooledRatio < S.incumbentRatio := by
    unfold pooledRatio incumbentRatio
    exact div_lt_div_of_pos_left S.hrent S.hinc S.hpool_gt
  refine ⟨hrat, sub_self _, ?_⟩
  unfold incumbentAccess
  exact ite_eq_right (not_le.mpr hrat)

/-- **Operational diagnostic signature (`RationedAccessSignature`):**
A rationed market clearing by exclusion exhibits zero recorded rent change alongside strictly
superior pooled covenant ratio and zero incumbent access. -/
def RationedAccessSignature (S : ScreeningOutcome) : Prop :=
  S.recordedRent = S.postedRent ∧ S.pooledRatio < S.incumbentRatio ∧ S.incumbentAccess = 0

theorem screening_exhibits_rationed_access_signature (S : ScreeningOutcome) :
    S.RationedAccessSignature := by
  have h := S.screening_hides_exclusion_from_price_index
  exact ⟨rfl, h.1, h.2.2⟩

end ScreeningOutcome

/-! ### Section 2: Franchise-asymmetry political economy and the electoral tipping point -/

/-- A housing policy lever evaluated by an individual vote-seeking legislator.
`voterCost` is the cost imposed on franchised voting property owners; `nonVoterCost` is the cost
imposed on non-voting migrants; `affordabilityGain` is the actual relief to renters. -/
structure PolicyLever where
  voterCost : ℝ
  nonVoterCost : ℝ
  affordabilityGain : ℝ
  hvoter_nonneg : 0 ≤ voterCost
  hnonvoter_nonneg : 0 ≤ nonVoterCost

/-- Payoff of an individual office-seeking legislator under status-quo voting alignment
(where non-voters have weight `0` in the franchise and voting owners penalize `voterCost`). -/
def legislatorPayoff (baseVotes : ℝ) (L : PolicyLever) : ℝ :=
  baseVotes - L.voterCost

/-- **Franchise-asymmetry equilibrium:**
For any individual vote-maximizing legislator, a policy whose costs fall entirely outside the
franchise (`voterCost = 0`) strictly dominates any policy imposing positive costs on voting
owners (`voterCost > 0`), regardless of how much larger the latter's `affordabilityGain` is. -/
theorem unfranchised_policy_dominates_for_legislator (baseVotes : ℝ)
    (L_unfranchised L_tax : PolicyLever)
    (hzero : L_unfranchised.voterCost = 0) (hpos : 0 < L_tax.voterCost) :
    legislatorPayoff baseVotes L_tax < legislatorPayoff baseVotes L_unfranchised := by
  unfold legislatorPayoff
  linarith

/-- **Electoral tipping point (capture breaks when seat-loss risk exceeds asset attachment):**
When an individual property-owning legislator faces electoral defeat cost `seatLossRisk` if they
keep the tax concession versus private property-book loss `assetLoss` if they abolish it,
abolishing the concession against their own asset book strictly dominates keeping it iff
`assetLoss < seatLossRisk`. -/
theorem electoral_threat_flips_incumbent_vote {assetLoss seatLossRisk : ℝ} :
    (-seatLossRisk < -assetLoss) ↔ assetLoss < seatLossRisk := by
  constructor <;> intro h <;> linarith

end

end Games.Papers.ResourceTwins

#print axioms Games.Papers.ResourceTwins.pooled_bid_identity
#print axioms Games.Papers.ResourceTwins.ScreeningOutcome.screening_hides_exclusion_from_price_index
#print axioms Games.Papers.ResourceTwins.ScreeningOutcome.screening_exhibits_rationed_access_signature
#print axioms Games.Papers.ResourceTwins.unfranchised_policy_dominates_for_legislator
#print axioms Games.Papers.ResourceTwins.electoral_threat_flips_incumbent_vote
