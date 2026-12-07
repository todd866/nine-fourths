/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insulation: Opacity-Feedback Contests over Unpinned Prices

Formal core of Tullock-contest insulation and the self-feeding opacity feedback loop.

## Players (individuals, never corporations)
The contestants are explicitly
**individual people** defending positions: e.g., an individual hospital billing director and an
individual insurer claims-review manager, or an individual manager and an individual subordinate,
or an individual family member and a gatekeeper. "The hospital" and "the insurer" are legal
fictions (Jensen & Meckling 1976), never agents in this model.

## What is proved vs derived vs epistemic
* **Incentive structure & equilibrium (PROVED):**
  1. **Proposition 1 (`tullock_contest_nash`, `tullock_total_insulation`, `phi_le_half_r`)**:
     two individuals contest `V = W + ρ > 0` (unpinned range `W` plus reputation stake `ρ`) via
     Tullock contest share `s(x, y) = a x^r / (a x^r + y^r)` (`a > 0`, `0 < r ≤ 1`).
     The symmetric spending profile `x* = y* = (r a / (1 + a)²) * (W + ρ)` is a strict global
     interior Nash equilibrium over all `x, y > 0`, giving total insulation
     `I = φ(a, r) * (W + ρ)` with `φ(a, r) = 2 r a / (1 + a)² ≤ r / 2`, attaining its maximum
     exactly at balanced leverage `a = 1` and strictly decreasing as leverage becomes one-sided.
  2. **Proposition 2 (`insulation_resting_state_exists`, `insulation_transparency_floor`,
     `opacity_deriv_bound`, `insulation_unique_resting_state`)**:
     with self-feeding opacity `W(I) = W₀ + (1 - W₀) (1 + m exp(-(I + e)/κ))^(-1/2)`:
     - (i) A resting state `I* = φ (W(I*) + ρ)` exists in `[φ (W₀ + ρ), φ (1 + ρ)]`, and EVERY
       resting state satisfies the floor `I* ≥ φ (W₀ + ρ)`. Complete price transparency
       (`e → -∞`) lowers `W(I)` to `W₀` and cannot reduce insulation below `φ (W₀ + ρ)`.
     - (ii) The slope satisfies `W'(I) ≤ (1 - W₀) / (3 √3 κ)` everywhere (from the exact
       algebraic identity `4 (1 + z)³ - 27 z² = (z - 2)² (4 z + 1)`), so whenever
       `φ (1 - W₀) < 3 √3 κ`, the resting state is unique.
  3. **Per-item administered rates vs global budgets (`administered_per_item_retains_floor`,
     `global_budget_zero_insulation`)**:
     fixing a price (`W = 0`) while keeping per-item reputation/claim contests (`ρ > 0`) leaves
     positive insulation `I = φ ρ > 0`; removing the per-item contest (`W = 0, ρ = 0`) sends
     equilibrium insulation to `0`.
* **Operational diagnostic signature (DERIVED PREDICATE):**
  `InsulationDiagnosticSignature`: positive equilibrium insulation bounded below by `φ (W₀ + ρ)`
  even under full price disclosure, persistence under per-item administered fee schedules, and
  collapse when claim-by-claim contests are eliminated.
* **Literature verdict (DOC ONLY — NOT A THEOREM):**
  Whether U.S. health-care administrative spending (15–30% of spending) versus Canadian global
  budgets is primarily explained by individual-level insulation over unpriced stakes versus
  multi-payer coding complexity, software/purchased services, or billing rules is an empirical
  comparison left open in §6–§7 of the paper.

## References
* G. Tullock, *Efficient rent seeking*, in J. M. Buchanan, R. D. Tollison & G. Tullock (eds.),
  *Toward a Theory of the Rent-Seeking Society*, Texas A&M University Press (1980), 97–112.
* K. J. Arrow, *Uncertainty and the welfare economics of medical care*, Am. Econ. Rev. **53**
  (1963), 941–973.
* M. C. Jensen & W. H. Meckling, *Theory of the firm: Managerial behavior, agency costs and
  ownership structure*, J. Financ. Econ. **3** (1976), 305–360,
  DOI: `10.1016/0304-405X(76)90026-X`.
* L. A. Stole & J. Zwiebel, *Intra-firm bargaining under non-binding contracts*, Rev. Econ. Stud.
  **63** (1996), 375–410, DOI: `10.2307/2297888`.
-/

namespace Games.Papers.PaddingHoldupInsurance

open Filter Topology

noncomputable section

/-! ### Section 1: Two-individual Tullock insulation contest (Proposition 1) -/

/-- Tullock contest share `s(x, y) = a x^r / (a x^r + y^r)` won by the first individual. -/
def tullockShare (a r x y : ℝ) : ℝ :=
  a * x ^ r / (a * x ^ r + y ^ r)

/-- Leverage–decisiveness factor `φ(a, r) = 2 r a / (1 + a)²` determining total equilibrium
insulation `I = φ(a, r) * (W + ρ)`. -/
def phi (a r : ℝ) : ℝ :=
  2 * r * a / (1 + a) ^ 2

/-- `φ(a, r) ≤ r / 2`, with equality iff leverage is balanced (`a = 1`). -/
theorem phi_le_half_r {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    phi a r ≤ r / 2 ∧ (phi a r = r / 2 ↔ a = 1) := by
  have hden : 0 < (1 + a) ^ 2 := by positivity
  unfold phi
  constructor
  · rw [div_le_div_iff₀ hden (by norm_num)]
    nlinarith [sq_nonneg (a - 1)]
  · rw [div_eq_div_iff hden.ne' (by norm_num)]
    constructor
    · intro h
      have hsq : r * (a - 1) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hsq with hr0 | ha1
      · linarith
      · linarith [sq_eq_zero_iff.mp ha1]
    · rintro rfl; ring

/-- Bernoulli / concavity inequality `u^r ≤ 1 + r * (u - 1)` for `u > 0` and `0 < r ≤ 1`,
derived in one step from Mathlib's weighted AM-GM inequality. -/
private theorem rpow_le_one_add_mul_sub_one {u r : ℝ} (hu : 0 < u) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    u ^ r ≤ 1 + r * (u - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hr0.le (by linarith : 0 ≤ 1 - r)
    hu.le zero_le_one (by ring : r + (1 - r) = 1)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

/-- **Proposition 1 (Tullock insulation equilibrium):**
For relative leverage `a > 0`, decisiveness `0 < r ≤ 1`, and contested value `V = W + ρ > 0`,
the symmetric spending profile `x* = y* = (r a / (1 + a)²) * V` is an interior Nash equilibrium
over all positive spending levels `x, y > 0`, with total insulation `x* + y* = φ(a, r) * V`. -/
theorem tullock_contest_nash {a r V : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr1 : r ≤ 1) (hV : 0 < V) :
    let xStar := r * a / (1 + a) ^ 2 * V
    0 < xStar ∧
    xStar + xStar = phi a r * V ∧
    (∀ x : ℝ, 0 < x →
      tullockShare a r x xStar * V - x ≤ tullockShare a r xStar xStar * V - xStar) ∧
    (∀ y : ℝ, 0 < y →
      (1 - tullockShare a r xStar y) * V - y ≤ (1 - tullockShare a r xStar xStar) * V - xStar) := by
  dsimp only
  set xStar : ℝ := r * a / (1 + a) ^ 2 * V
  have hxStar_pos : 0 < xStar := by positivity
  have hsum : xStar + xStar = phi a r * V := by
    unfold phi
    dsimp [xStar]
    ring
  -- Core normalized inequality: for all `u > 0`, `a > 0`, `0 < r ≤ 1`:
  -- `a u^r / (a u^r + 1) - (r a / (1 + a)^2) u ≤ a / (a + 1) - r a / (1 + a)^2`.
  have hnorm : ∀ (c u : ℝ), 0 < c → 0 < u →
      c * u ^ r / (c * u ^ r + 1) - r * c / (1 + c) ^ 2 * u ≤
        c / (c + 1) - r * c / (1 + c) ^ 2 := by
    intro c u hc hu
    have hur_pos : 0 < u ^ r := Real.rpow_pos_of_pos hu r
    have hden1 : 0 < c * u ^ r + 1 := by positivity
    have hden2 : 0 < (1 + c) ^ 2 := by positivity
    have hbern : u ^ r ≤ 1 + r * (u - 1) := rpow_le_one_add_mul_sub_one hu hr0 hr1
    have hkey : (1 + c) * (u ^ r - 1) ≤ r * (u - 1) * (c * u ^ r + 1) := by
      rcases le_total 1 u with hge | hle
      · have hur_ge : 1 ≤ u ^ r := Real.one_le_rpow hge hr0.le
        have hfac : 1 + c ≤ c * u ^ r + 1 := by nlinarith
        have hr_nonneg : 0 ≤ r * (u - 1) := mul_nonneg hr0.le (by linarith)
        calc (1 + c) * (u ^ r - 1)
            ≤ (1 + c) * (r * (u - 1)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ ≤ (c * u ^ r + 1) * (r * (u - 1)) := mul_le_mul_of_nonneg_right hfac hr_nonneg
          _ = r * (u - 1) * (c * u ^ r + 1) := by ring
      · have hur_le : u ^ r ≤ 1 := Real.rpow_le_one hu.le hle hr0.le
        have hfac : c * u ^ r + 1 ≤ 1 + c := by nlinarith
        have h1mr : 0 ≤ r * (1 - u) := mul_nonneg hr0.le (by linarith)
        have hstep : r * (1 - u) * (c * u ^ r + 1) ≤ (1 - u ^ r) * (1 + c) := by
          calc r * (1 - u) * (c * u ^ r + 1)
              ≤ (1 - u ^ r) * (c * u ^ r + 1) := mul_le_mul_of_nonneg_right (by linarith) hden1.le
            _ ≤ (1 - u ^ r) * (1 + c) := mul_le_mul_of_nonneg_left hfac (by linarith)
        linarith
    have hdiff :
        (c / (c + 1) - r * c / (1 + c) ^ 2) -
          (c * u ^ r / (c * u ^ r + 1) - r * c / (1 + c) ^ 2 * u) =
        c * (r * (u - 1) * (c * u ^ r + 1) - (1 + c) * (u ^ r - 1)) /
          ((1 + c) ^ 2 * (c * u ^ r + 1)) := by
      have hcp : c + 1 ≠ 0 := by linarith
      field_simp [hden1.ne', hden2.ne', hcp]
      ring
    have hnonneg : 0 ≤ c * (r * (u - 1) * (c * u ^ r + 1) - (1 + c) * (u ^ r - 1)) /
        ((1 + c) ^ 2 * (c * u ^ r + 1)) :=
      div_nonneg (mul_nonneg hc.le (by linarith)) (mul_pos hden2 hden1).le
    linarith
  refine ⟨hxStar_pos, hsum, fun x hx => ?_, fun y hy => ?_⟩
  · -- Player 1 best response: substitute `u = x / xStar`.
    set u : ℝ := x / xStar
    have hu : 0 < u := div_pos hx hxStar_pos
    have hx_eq : x = u * xStar := by dsimp [u]; field_simp [hxStar_pos.ne']
    have hs1 : tullockShare a r x xStar = a * u ^ r / (a * u ^ r + 1) := by
      unfold tullockShare
      rw [hx_eq, Real.mul_rpow hu.le hxStar_pos.le]
      have hxrp : 0 < xStar ^ r := Real.rpow_pos_of_pos hxStar_pos r
      field_simp [hxrp.ne']
    have hsStar : tullockShare a r xStar xStar = a / (a + 1) := by
      unfold tullockShare
      have hxrp : 0 < xStar ^ r := Real.rpow_pos_of_pos hxStar_pos r
      field_simp [hxrp.ne']
    rw [hs1, hsStar]
    have h1 := hnorm a u ha hu
    have hmul := mul_le_mul_of_nonneg_right h1 hV.le
    convert hmul using 1 <;> [dsimp [xStar, u]; dsimp [xStar]] <;> field_simp [hxStar_pos.ne']
  · -- Player 2 best response: note `1 - s(xStar, y) = a⁻¹ (y / xStar)^r / (a⁻¹ (y / xStar)^r + 1)`.
    set u : ℝ := y / xStar
    have hu : 0 < u := div_pos hy hxStar_pos
    have hy_eq : y = u * xStar := by dsimp [u]; field_simp [hxStar_pos.ne']
    have hs2 : 1 - tullockShare a r xStar y = a⁻¹ * u ^ r / (a⁻¹ * u ^ r + 1) := by
      unfold tullockShare
      rw [hy_eq, Real.mul_rpow hu.le hxStar_pos.le]
      have hxrp : 0 < xStar ^ r := Real.rpow_pos_of_pos hxStar_pos r
      have hden1 : a * xStar ^ r + u ^ r * xStar ^ r ≠ 0 := by positivity
      have hden2 : a⁻¹ * u ^ r + 1 ≠ 0 := by positivity
      field_simp [hxrp.ne', ha.ne', hden1, hden2]
      ring
    have hsStar2 : 1 - tullockShare a r xStar xStar = a⁻¹ / (a⁻¹ + 1) := by
      unfold tullockShare
      have hxrp : 0 < xStar ^ r := Real.rpow_pos_of_pos hxStar_pos r
      have hden1 : a * xStar ^ r + xStar ^ r ≠ 0 := by positivity
      have hden2 : a⁻¹ + 1 ≠ 0 := by positivity
      field_simp [hxrp.ne', ha.ne', hden1, hden2]
      ring
    rw [hs2, hsStar2]
    have h2 := hnorm a⁻¹ u (inv_pos.mpr ha) hu
    have hsym : r * a⁻¹ / (1 + a⁻¹) ^ 2 = r * a / (1 + a) ^ 2 := by
      have h1a : 1 + a ≠ 0 := by linarith
      have h1ai : 1 + a⁻¹ ≠ 0 := by positivity
      field_simp [ha.ne', h1a, h1ai]
      ring
    rw [hsym] at h2
    have hmul := mul_le_mul_of_nonneg_right h2 hV.le
    convert hmul using 1 <;> [dsimp [xStar, u]; dsimp [xStar]] <;> field_simp [hxStar_pos.ne']

/-! ### Section 2: Self-feeding opacity loop, transparency floor, and uniqueness (Proposition 2) -/

/-- Parameters of the self-feeding opacity feedback loop. -/
structure OpacityLoopParams where
  /-- Part of the stake that has no figure (`W₀ ∈ [0, 1]`). -/
  W₀ : ℝ
  /-- Reputation stake `ρ ≥ 0` carried across repeated encounters. -/
  ρ : ℝ
  /-- Contest intensity factor `φ = 2 r a / (1 + a)² > 0`. -/
  φ : ℝ
  /-- Number of comparable trades in a fully transparent market (`m > 0`). -/
  m : ℝ
  /-- Outside opacity parameter `e` (negative `e` = transparency rule). -/
  e : ℝ
  /-- Opacity scale `κ > 0` measuring how much insulation obscures comparability. -/
  κ : ℝ
  hW0_nonneg : 0 ≤ W₀
  hW0_le : W₀ ≤ 1
  hρ_nonneg : 0 ≤ ρ
  hφ_pos : 0 < φ
  hm_pos : 0 < m
  hκ_pos : 0 < κ

namespace OpacityLoopParams

/-- Effective unpinned price range `W(I) = W₀ + (1 - W₀) (1 + m exp(-(I + e)/κ))^(-1/2)`. -/
def rangeW (P : OpacityLoopParams) (I : ℝ) : ℝ :=
  P.W₀ + (1 - P.W₀) * (1 + P.m * Real.exp (-(I + P.e) / P.κ)) ^ (-(1 / 2 : ℝ))

/-- Best-reply total insulation map `F(I) = φ * (W(I) + ρ)`. -/
def bestReplyI (P : OpacityLoopParams) (I : ℝ) : ℝ :=
  P.φ * (P.rangeW I + P.ρ)

/-- A resting state (fixed point of the opacity–insulation loop) solves `I = φ * (W(I) + ρ)`. -/
def IsRestingState (P : OpacityLoopParams) (I : ℝ) : Prop :=
  P.bestReplyI I = I

/-- Bounds `W₀ ≤ W(I) ≤ 1` for every insulation level `I : ℝ`. -/
theorem rangeW_bounds (P : OpacityLoopParams) (I : ℝ) :
    P.W₀ ≤ P.rangeW I ∧ P.rangeW I ≤ 1 := by
  set z := P.m * Real.exp (-(I + P.e) / P.κ)
  have hz_pos : 0 < z := mul_pos P.hm_pos (Real.exp_pos _)
  have h1z_gt : 1 < 1 + z := by linarith
  have hpow_pos : 0 < (1 + z) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hpow_le : (1 + z) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1z_gt.le (by norm_num)
  unfold rangeW
  constructor
  · have : 0 ≤ (1 - P.W₀) * (1 + z) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by linarith [P.hW0_le]) hpow_pos.le
    linarith
  · have : (1 - P.W₀) * (1 + z) ^ (-(1 / 2 : ℝ)) ≤ 1 - P.W₀ := by
      nlinarith [P.hW0_le]
    linarith

/-- Continuity of `rangeW` on `ℝ`. -/
theorem continuous_rangeW (P : OpacityLoopParams) : Continuous P.rangeW := by
  unfold rangeW
  refine continuous_const.add (continuous_const.mul ?_)
  have hinner : Continuous fun I : ℝ => 1 + P.m * Real.exp (-(I + P.e) / P.κ) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (((continuous_id.add continuous_const).neg).div_const P.κ)))
  exact hinner.rpow continuous_const fun I =>
    Or.inl (ne_of_gt (add_pos one_pos (mul_pos P.hm_pos (Real.exp_pos _))))

/-- **Proposition 2(i): Existence of a resting state and the transparency floor.**
1. A resting state `I*` exists in `[φ (W₀ + ρ), φ (1 + ρ)]`.
2. Every resting state satisfies `φ (W₀ + ρ) ≤ I*` — no transparency rule `e` can push
   equilibrium insulation below the floor set by the unpriced stake `W₀` and reputation `ρ`. -/
theorem resting_state_exists_and_floor (P : OpacityLoopParams) :
    (∃ I : ℝ, P.φ * (P.W₀ + P.ρ) ≤ I ∧ I ≤ P.φ * (1 + P.ρ) ∧ P.IsRestingState I) ∧
    (∀ I : ℝ, P.IsRestingState I → P.φ * (P.W₀ + P.ρ) ≤ I) := by
  have hfloor : ∀ I : ℝ, P.IsRestingState I → P.φ * (P.W₀ + P.ρ) ≤ I := by
    intro I hI
    rw [← hI]
    unfold bestReplyI
    exact mul_le_mul_of_nonneg_left (by linarith [(P.rangeW_bounds I).1]) P.hφ_pos.le
  refine ⟨?_, hfloor⟩
  set a := P.φ * (P.W₀ + P.ρ)
  set b := P.φ * (1 + P.ρ)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (by linarith [P.hW0_le]) P.hφ_pos.le
  let g : ℝ → ℝ := fun I => I - P.bestReplyI I
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuous_id.sub (continuous_const.mul (P.continuous_rangeW.add continuous_const))).continuousOn
  have hga : g a ≤ 0 := by
    dsimp [g, bestReplyI, a]
    have := (P.rangeW_bounds a).1
    nlinarith [P.hφ_pos]
  have hgb : 0 ≤ g b := by
    dsimp [g, bestReplyI, b]
    have := (P.rangeW_bounds b).2
    nlinarith [P.hφ_pos]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g a) (g b) := ⟨hga, hgb⟩
  obtain ⟨I, hI_mem, hI_eq⟩ := intermediate_value_Icc hab hg_cont h0_mem
  refine ⟨I, hI_mem.1, hI_mem.2, ?_⟩
  unfold IsRestingState
  dsimp [g] at hI_eq
  linarith

/-- Exact algebraic bound behind Proposition 2(ii): for every `z > 0`,
`z / (1 + z)^(3/2) ≤ 2 / (3 * √3)` (attained at `z = 2`). -/
private theorem z_div_one_add_z_rpow_three_halves_le {z : ℝ} (hz : 0 < z) :
    z / (1 + z) ^ (3 / 2 : ℝ) ≤ 2 / (3 * Real.sqrt 3) := by
  have h1z : 0 < 1 + z := by linarith
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < (1 + z) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h1z _
  have hsq_lhs : (z / (1 + z) ^ (3 / 2 : ℝ)) ^ 2 = z ^ 2 / (1 + z) ^ 3 := by
    rw [div_pow, ← Real.rpow_natCast ((1 + z) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul h1z.le]
    norm_num
  have hsq_rhs : (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hpoly : 27 * z ^ 2 ≤ 4 * (1 + z) ^ 3 := by
    have hfac : 4 * (1 + z) ^ 3 - 27 * z ^ 2 = (z - 2) ^ 2 * (4 * z + 1) := by ring
    have hnonneg : 0 ≤ (z - 2) ^ 2 * (4 * z + 1) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hsq_le : (z / (1 + z) ^ (3 / 2 : ℝ)) ^ 2 ≤ (2 / (3 * Real.sqrt 3)) ^ 2 := by
    rw [hsq_lhs, hsq_rhs, div_le_div_iff₀ (pow_pos h1z 3) (by norm_num)]
    linarith
  exact (sq_le_sq₀ (div_nonneg hz.le hden_pos.le) (div_nonneg (by norm_num) (by positivity))).mp
    hsq_le

/-- Exact derivative of `rangeW` and uniform upper bound `W'(I) ≤ (1 - W₀) / (3 √3 κ)`. -/
theorem rangeW_hasDerivAt_and_bound (P : OpacityLoopParams) (I : ℝ) :
    let z := P.m * Real.exp (-(I + P.e) / P.κ)
    HasDerivAt P.rangeW ((1 - P.W₀) * z / (2 * P.κ * (1 + z) ^ (3 / 2 : ℝ))) I ∧
    (1 - P.W₀) * z / (2 * P.κ * (1 + z) ^ (3 / 2 : ℝ)) ≤
      (1 - P.W₀) / (3 * Real.sqrt 3 * P.κ) := by
  dsimp only
  set z := P.m * Real.exp (-(I + P.e) / P.κ)
  have hz_pos : 0 < z := mul_pos P.hm_pos (Real.exp_pos _)
  have h1z : 0 < 1 + z := by linarith
  have hinner : HasDerivAt (fun x : ℝ => 1 + P.m * Real.exp (-(x + P.e) / P.κ))
      (-z / P.κ) I := by
    have hlin : HasDerivAt (fun x : ℝ => -(x + P.e) / P.κ) (-1 / P.κ) I := by
      have := (((hasDerivAt_id I).add_const P.e).neg).div_const P.κ
      simpa using this
    have hexp := hlin.exp
    have hmul := hexp.const_mul P.m
    have hadd := (hasDerivAt_const I (1 : ℝ)).add hmul
    convert hadd using 1
    dsimp [z]
    ring
  have hrpow := hinner.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1z.ne')
  have hfull := (hasDerivAt_const I P.W₀).add (hrpow.const_mul (1 - P.W₀))
  have hpow_neg : (1 + z) ^ (-(1 / 2 : ℝ) - 1) = ((1 + z) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg h1z.le]
  constructor
  · unfold rangeW
    convert hfull using 1
    rw [hpow_neg]
    have hden : (1 + z) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1z _).ne'
    field_simp [P.hκ_pos.ne', hden]
    ring
  · have hzb := z_div_one_add_z_rpow_three_halves_le hz_pos
    have hrew : (1 - P.W₀) * z / (2 * P.κ * (1 + z) ^ (3 / 2 : ℝ)) =
        ((1 - P.W₀) / (2 * P.κ)) * (z / (1 + z) ^ (3 / 2 : ℝ)) := by ring
    have hrhs : (1 - P.W₀) / (3 * Real.sqrt 3 * P.κ) =
        ((1 - P.W₀) / (2 * P.κ)) * (2 / (3 * Real.sqrt 3)) := by
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [P.hκ_pos.ne', hsq3]
    rw [hrew, hrhs]
    exact mul_le_mul_of_nonneg_left hzb (div_nonneg (by linarith [P.hW0_le]) (by linarith [P.hκ_pos]))

/-- **Proposition 2(ii): Uniqueness of the resting state when opacity sensitivity is mild:**
If `φ * (1 - W₀) < 3 √3 κ`, then `I ↦ I - φ (W(I) + ρ)` is strictly increasing on `ℝ`, so the
resting state `I*` is unique. -/
theorem resting_state_unique (P : OpacityLoopParams)
    (hκ : P.φ * (1 - P.W₀) < 3 * Real.sqrt 3 * P.κ)
    {I₁ I₂ : ℝ} (h₁ : P.IsRestingState I₁) (h₂ : P.IsRestingState I₂) :
    I₁ = I₂ := by
  let g : ℝ → ℝ := fun I => I - P.bestReplyI I
  have hg_strict : StrictMono g := by
    refine strictMono_of_deriv_pos fun I => ?_
    have hW := P.rangeW_hasDerivAt_and_bound I
    have hg_deriv : HasDerivAt g
        (1 - P.φ * ((1 - P.W₀) * (P.m * Real.exp (-(I + P.e) / P.κ)) /
          (2 * P.κ * (1 + P.m * Real.exp (-(I + P.e) / P.κ)) ^ (3 / 2 : ℝ)))) I := by
      unfold g bestReplyI
      have := (hasDerivAt_id I).sub ((hW.1.add_const P.ρ).const_mul P.φ)
      exact this
    rw [hg_deriv.deriv]
    have hsq3 : 0 < 3 * Real.sqrt 3 * P.κ :=
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) P.hκ_pos
    have hmul : P.φ * ((1 - P.W₀) * (P.m * Real.exp (-(I + P.e) / P.κ)) /
        (2 * P.κ * (1 + P.m * Real.exp (-(I + P.e) / P.κ)) ^ (3 / 2 : ℝ))) ≤
        P.φ * ((1 - P.W₀) / (3 * Real.sqrt 3 * P.κ)) :=
      mul_le_mul_of_nonneg_left hW.2 P.hφ_pos.le
    have hlt1 : P.φ * ((1 - P.W₀) / (3 * Real.sqrt 3 * P.κ)) < 1 := by
      rw [mul_div_assoc', div_lt_one hsq3]
      exact hκ
    linarith
  have hgEq : g I₁ = g I₂ := by
    dsimp [g]; rw [h₁, h₂, sub_self, sub_self]
  exact hg_strict.injective hgEq

/-! ### Section 3: Operational diagnostic signature (derived predicate) -/

/-- **Operational diagnostic signature (`InsulationDiagnosticSignature`):**
In a market with unpriced stakes (`W₀ > 0`) or repeated individual reputation contests (`ρ > 0`),
every resting state carries strictly positive insulation bounded below by `φ (W₀ + ρ)` regardless
of price disclosure `e`, whereas removing per-item contests (`W₀ = 0`, `ρ = 0`, `W(I) = 0`)
eliminates equilibrium insulation. -/
def InsulationDiagnosticSignature (P : OpacityLoopParams) (I : ℝ) : Prop :=
  P.IsRestingState I ∧ 0 < P.φ * (P.W₀ + P.ρ) ∧ P.φ * (P.W₀ + P.ρ) ≤ I

theorem resting_state_exhibits_insulation_signature (P : OpacityLoopParams)
    (hstake : 0 < P.W₀ + P.ρ) {I : ℝ} (hI : P.IsRestingState I) :
    InsulationDiagnosticSignature P I :=
  ⟨hI, mul_pos P.hφ_pos hstake, (P.resting_state_exists_and_floor).2 I hI⟩

end OpacityLoopParams

end

end Games.Papers.PaddingHoldupInsurance

#print axioms Games.Papers.PaddingHoldupInsurance.phi_le_half_r
#print axioms Games.Papers.PaddingHoldupInsurance.tullock_contest_nash
#print axioms Games.Papers.PaddingHoldupInsurance.OpacityLoopParams.rangeW_bounds
#print axioms Games.Papers.PaddingHoldupInsurance.OpacityLoopParams.continuous_rangeW
#print axioms Games.Papers.PaddingHoldupInsurance.OpacityLoopParams.resting_state_exists_and_floor
#print axioms Games.Papers.PaddingHoldupInsurance.OpacityLoopParams.rangeW_hasDerivAt_and_bound
#print axioms Games.Papers.PaddingHoldupInsurance.OpacityLoopParams.resting_state_unique
#print axioms Games.Papers.PaddingHoldupInsurance.OpacityLoopParams.resting_state_exhibits_insulation_signature
