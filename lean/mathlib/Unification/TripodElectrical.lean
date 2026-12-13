/-
Upstream attribution (Apache-2.0):
The tripod shared-label lower bound `D_*(a) = ∑ a_i - (∑ a_i⁻¹)⁻¹`, defect `Δ = D - D_*`,
auxiliary contact variables `h`, `b_i`, `u_i`, `β_{ik}^*`, Proposition `prop:tripod`
(Tripod principle), Corollary `cor:extremal-price`, and the propagation-of-equality framework
studied and compared against electrical network theory here originate from:
  OpenAI (24 Nov 2026), *The matrix multiplication exponent is nine fourths*,
  Apache-2.0 (`github.com/openai/math`, unrefereed preprint; not imported as a Lean dependency).
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Electrical-Network Analysis of the Tripod Shared-Label Bound `D_*`

This module formalizes the electrical-network theory of finite weighted star networks `S_k`
(with hub `O`, `k` grounded tips, and arm resistances `a_i > 0`) and tests how much of
the tripod proof (*The matrix multiplication exponent is nine fourths*, 24 Nov 2026,
Apache-2.0; §§`sec:boundary`, `sec:profiles`, `sec:energy`, `sec:contact`) is captured by
classical electrical network principles (Thomson 1848; Kirchhoff 1847; Rayleigh 1871;
Doyle–Snell 1984; Lyons–Peres 2016) — and proves explicit counterexamples showing that
the listed metric, convexity, homogeneity, and transport axioms (`TripodPriceAxioms`), even
together with selected contact assumptions, are insufficient to force `D ≥ D_*` or contact
propagation.

## Summary of Formalized Results

1. **Section 1 — Finite Star Electrical Networks (`StarNetwork k`):**
   - Arm resistances `a_i > 0`, conductances `c_i = a_i⁻¹`, total weight `W(S) = ∑ a_i`,
     hub-to-tips parallel effective resistance `R_eff(S) = (∑ a_i⁻¹)⁻¹`, harmonic-subtracted
     tripod rate `D_*^{(k)}(S) = W(S) - R_eff(S)` (shown equal to
     `a₀ + a₁ + a₂ - a₀ a₁ a₂ / (a₀ a₁ + a₁ a₂ + a₂ a₀)` at `k = 3`), unit flows
     `∑ θ_i = 1`, Thomson energy `ℰ_a(θ) = ∑ a_i θ_i²`, Kirchhoff/Ohm current
     `θ_i^*(a) = R_eff(a) / a_i`, and Dirichlet co-energy / boundary energy functionals.
2. **Section 2 — Thomson's Principle, Strict Convexity, Uniqueness, and Dirichlet Duality
   (nonempty stars `k ≥ 1`):**
   - `thomson_pythagorean`: for `k ≥ 1`, exact orthogonal decomposition
     `ℰ_a(θ) = R_eff(a) + ℰ_a(θ - θ^*(a))` for every unit flow `θ`.
   - `thomson_principle` & `thomson_unique_minimizer`: for `k ≥ 1`, `R_eff(a) ≤ ℰ_a(θ)` with
     equality iff `θ = θ^*(a)`.
   - `thomsonEnergy_parallelogram` & `thomsonEnergy_strictlyConvex`: exact parallelogram law
     and strict convexity of `θ ↦ ℰ_a(θ)`.
   - `dirichlet_principle`: for `k ≥ 1`, dual characterization `2φ - φ² ∑ a_i⁻¹ ≤ R_eff(a)`, with
     unique maximizer `φ = R_eff(a)` (at `k = 0`, co-energy `2φ` is unbounded).
   - `dirichlet_boundary_min` & `harmonicHubPotential_kirchhoff`: for `k ≥ 1` and arbitrary tip
     potentials `u_i`, the Dirichlet energy `∑ a_i⁻¹ (φ - u_i)²` is uniquely minimized at the
     conductance-weighted mean `φ^* = ∑ θ_i^* u_i`, matching the subharmonic star comparison
     in `motion.tex` eq. `eq:motion-star`.
3. **Section 3 — Variational `D_*`, Contact Variables, Convexity, and Extremal Rigidity:**
   - `dStar_eq_max_unitFlow` & `dStar_eq_min_potential`: for `k ≥ 1`,
     `D_*^{(k)}(a) = max_{∑ θ_i = 1} ∑ a_i (1 - θ_i²) = min_{φ ∈ ℝ} (W(a) - 2φ + φ² ∑ a_i⁻¹)`,
     each with unique optimizer (`θ^*(a)` and `R_eff(a)` respectively).
   - `thomson_uniform_test_flow`: testing the uniform flow `θ_i = 1/k` (`k ≥ 1`) gives AM–HM
     `((k² - 1)/k²) W(a) ≤ D_*^{(k)}(a)` with equality iff all arms are equal, directly
     yielding Corollary `cor:extremal-price` (`tripod_extremal_arms_of_contact`:
     unit-scale `D_* = 1` and `∑ a_i = 9/8` pin `a_i = 3/8` and wire lengths `3/4`).
   - `contact_divider_identities`: exact electrical dictionary for `contact.tex`
     §`sec:profiles` variables (`h = R_eff`, `u_i = 1 - θ_i^* = b_i / a_i`,
     `β_{ik}^* = a_k / (a_j + a_k)`), proving `u_j + u_i β_{ik}^* = 1` and
     `u_j d_i + u_i d_j = D_*(a)` directly from Kirchhoff's laws.
   - `effResistance_concave_combo`, `dStar_convex_combo`, and `dStar_supporting_hyperplane`:
     for `k ≥ 1`, `R_eff` is concave and `D_*` is convex in `a`, and the specified supporting
     linear functional `flowRateObjective · (kirchhoffFlow S₀)` has contact set precisely equal to
     the positive radial ray `{c · S₀ | c > 0}`.
4. **Section 4 — Rayleigh Monotonicity on Finite Stars:**
   - `rayleigh_exact_increment`: `R_eff(a + δ e_i) - R_eff(a) = δ * θ_i^*(a) * θ_i^*(a + δ e_i)`.
   - `rayleigh_monotonicity_one_arm`, `rayleigh_monotonicity_coordwise`, and
     `rayleigh_sensitivity_bracket`: strict monotonicity and two-sided Thomson bracket
     `δ (θ_i^*(a'))² ≤ R_eff(a') - R_eff(a) ≤ δ (θ_i^*(a))²`.
   - `dStar_one_arm_mono_and_lip`: for `k ≥ 2` and `δ > 0`,
     `0 < D_*(a + δ e_i) - D_*(a) < δ`, so `D_* - W = -R_eff` strictly decreases in `a_i`.
   - `dStar_three_ge_two_arm_cut`: proves the strict finite algebraic two-arm comparison
     `a_0 + a_1 + a_2 - (a_1 a_2)/(a_1 + a_2) < D_*(a)` (`boundary.tex` eq. (52)–(53); interpreted
     electrically as opening arm `0`, without formalizing an `a_0 → ∞` limit).
5. **Section 5 — Sharp Obstructions (Insufficiency of `TripodPriceAxioms`):**
   - Formalizes `TripodPriceAxioms` (1-homogeneity, joint convexity, coordinatewise
     monotonicity + 1-Lipschitz transport, diameter floor, spanning-tree ceiling) and proves:
     1. `diameter_price_obstruction`: satisfies `TripodPriceAxioms` yet fails `D ≥ D_*`
        (`2 < 8/3` at `(1, 1, 1)`); hence `TripodPriceAxioms` alone cannot prove `D ≥ D_*`.
     2. `flat_price_not_resistance`: the chosen flat candidate functional `D = W` satisfies
        `TripodPriceAxioms` and `D_* < W` with `W - D_* = R_eff` everywhere.
     3. `interior_contact_propagation_obstruction`: satisfies `TripodPriceAxioms`, `D ≥ D_*`,
        and exact contact at `(1, 1, 1)`, yet breaks contact at `(2, 2, 1)` (`Δ = 1/6 > 0`).
     4. `infinity_contact_propagation_obstruction`: the chosen formula
        `max(D_*(a), (9/10) ∑ a_i)` (which is permutation-symmetric by inspection, though symmetry
        is not part of the theorem statement) satisfies `TripodPriceAxioms`, `D ≥ D_*`, and exact
        contact on the tail `{(1, 1, b) | b ≥ 3}`, yet fails contact at `(1, 1, 1)` (`Δ = 1/30 > 0`).
        These counterexamples establish insufficiency of `TripodPriceAxioms` (even together with
        these contact assumptions), without claiming completeness of the axioms or necessity of
        polynomial multiplication among all possible proofs.

All theorems are kernel-checked and depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Unification.TripodElectrical

open Finset
open scoped BigOperators

noncomputable section

/-! ## Section 1: Finite Star Electrical Networks -/

section StarElectricalBasics

/-- A finite `k`-arm star electrical network `S_k` with one central hub `O` and `k` tips
connected to `O` by positive arm resistances `arm i > 0` (matching
`WholeHyperbolic.WeightedStar k`). -/
structure StarNetwork (k : ℕ) where
  /-- Positive resistance (arm length) of arm `i`. -/
  arm : Fin k → ℝ
  /-- Strict positivity of every arm resistance. -/
  arm_pos : ∀ i, 0 < arm i

namespace StarNetwork

/-- Total arm resistance (Steiner tree weight): `W(S) = ∑_i a_i`. -/
def totalWeight {k : ℕ} (S : StarNetwork k) : ℝ :=
  ∑ i : Fin k, S.arm i

/-- Pairwise metric-tree distance between tips `i` and `j`: `0` if `i = j`, else `a_i + a_j`. -/
def leafDist {k : ℕ} (S : StarNetwork k) (i j : Fin k) : ℝ :=
  if i = j then 0 else S.arm i + S.arm j

/-- Conductance of arm `i`: `c_i = a_i⁻¹`. -/
def conductance {k : ℕ} (S : StarNetwork k) (i : Fin k) : ℝ :=
  (S.arm i)⁻¹

/-- Total hub-to-tips parallel conductance: `C_eff(S) = ∑_i a_i⁻¹`. -/
def totalConductance {k : ℕ} (S : StarNetwork k) : ℝ :=
  ∑ i : Fin k, S.conductance i

/-- Hub-to-tips parallel effective resistance: `R_eff(S) = (∑_i a_i⁻¹)⁻¹`. -/
def effResistance {k : ℕ} (S : StarNetwork k) : ℝ :=
  (S.totalConductance)⁻¹

/-- Harmonic-subtracted tripod / star rate:
`D_*^{(k)}(S) = W(S) - R_eff(S) = ∑_i a_i - (∑_i a_i⁻¹)⁻¹`. -/
def dStar {k : ℕ} (S : StarNetwork k) : ℝ :=
  S.totalWeight - S.effResistance

/-- The uniform `k`-arm star with every arm equal to `w > 0`. -/
def uniform (k : ℕ) (w : ℝ) (hw : 0 < w) : StarNetwork k where
  arm := fun _ => w
  arm_pos := fun _ => hw

/-- Every arm conductance is strictly positive. -/
theorem conductance_pos {k : ℕ} (S : StarNetwork k) (i : Fin k) : 0 < S.conductance i :=
  inv_pos.mpr (S.arm_pos i)

/-- Total conductance is strictly positive for `k ≥ 1`. -/
theorem totalConductance_pos {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) :
    0 < S.totalConductance := by
  unfold totalConductance
  let i₀ : Fin k := ⟨0, by omega⟩
  have hle : S.conductance i₀ ≤ ∑ i : Fin k, S.conductance i :=
    Finset.single_le_sum (fun i _ => (S.conductance_pos i).le) (Finset.mem_univ i₀)
  linarith [S.conductance_pos i₀]

/-- Effective resistance is strictly positive for `k ≥ 1`. -/
theorem effResistance_pos {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) : 0 < S.effResistance :=
  inv_pos.mpr (S.totalConductance_pos hk)

/-- `S.effResistance * S.totalConductance = 1` for `k ≥ 1`. -/
theorem effResistance_mul_totalConductance {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) :
    S.effResistance * S.totalConductance = 1 :=
  inv_mul_cancel₀ (S.totalConductance_pos hk).ne'

/-- On a 3-arm star, `S.dStar` coincides identically with OpenAI's closed-form formula
`a₀ + a₁ + a₂ - (a₀ a₁ a₂) / (a₀ a₁ + a₁ a₂ + a₂ a₀)`. -/
theorem dStar_three_eq_explicit (S : StarNetwork 3) :
    S.dStar = S.arm 0 + S.arm 1 + S.arm 2 -
      S.arm 0 * S.arm 1 * S.arm 2 /
        (S.arm 0 * S.arm 1 + S.arm 1 * S.arm 2 + S.arm 2 * S.arm 0) := by
  unfold dStar totalWeight effResistance totalConductance conductance
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 : 0 < S.arm 0 := S.arm_pos 0
  have h1 : 0 < S.arm 1 := S.arm_pos 1
  have h2 : 0 < S.arm 2 := S.arm_pos 2
  have hden : 0 < S.arm 0 * S.arm 1 + S.arm 1 * S.arm 2 + S.arm 2 * S.arm 0 := by positivity
  have hinv : ((S.arm 0)⁻¹ + (S.arm 1)⁻¹ + (S.arm 2)⁻¹)⁻¹ =
      S.arm 0 * S.arm 1 * S.arm 2 /
        (S.arm 0 * S.arm 1 + S.arm 1 * S.arm 2 + S.arm 2 * S.arm 0) := by
    rw [inv_eq_one_div]
    field_simp [h0.ne', h1.ne', h2.ne', hden.ne']
    ring
  rw [hinv]

end StarNetwork

/-- A vector `θ : Fin k → ℝ` is a unit flow from the hub `O` to the boundary tips `∂S_k`
iff `∑_i θ_i = 1`. -/
def IsUnitFlow {k : ℕ} (θ : Fin k → ℝ) : Prop :=
  (∑ i : Fin k, θ i) = 1

/-- Thomson (dissipated) energy of a flow `θ` on the star network `S`:
`ℰ_a(θ) = ∑_i a_i θ_i²`. -/
def thomsonEnergy {k : ℕ} (S : StarNetwork k) (θ : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, S.arm i * (θ i) ^ 2

/-- The Kirchhoff / Ohm current flow from hub `O` to grounded tips `∂S_k`:
`θ_i^*(a) = R_eff(a) / a_i = a_i⁻¹ / (∑_j a_j⁻¹)` (for `k ≥ 1`, this is the unique minimizing unit
flow; at `k = 0`, no unit flow exists). -/
def kirchhoffFlow {k : ℕ} (S : StarNetwork k) (i : Fin k) : ℝ :=
  S.effResistance / S.arm i

/-- Dual Dirichlet co-energy for a hub potential `φ ∈ ℝ` with tips grounded at `0` and
unit current injection at `O`: `𝒞_a(φ) = 2 φ - φ² ∑_i a_i⁻¹`. -/
def dirichletCoEnergy {k : ℕ} (S : StarNetwork k) (φ : ℝ) : ℝ :=
  2 * φ - φ ^ 2 * S.totalConductance

/-- Dirichlet energy of a hub potential `φ ∈ ℝ` against prescribed boundary potentials
`u : Fin k → ℝ`: `𝒟_a(φ; u) = ∑_i a_i⁻¹ (φ - u_i)²`. -/
def dirichletBoundaryEnergy {k : ℕ} (S : StarNetwork k) (u : Fin k → ℝ) (φ : ℝ) : ℝ :=
  ∑ i : Fin k, S.conductance i * (φ - u i) ^ 2

/-- Conductance-weighted (harmonic) hub potential for boundary potentials `u : Fin k → ℝ`:
`φ^*(u) = ∑_i θ_i^*(a) u_i`. -/
def harmonicHubPotential {k : ℕ} (S : StarNetwork k) (u : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, kirchhoffFlow S i * u i

/-- Ohm's law on every arm: `a_i * θ_i^*(a) = R_eff(a)`. -/
theorem kirchhoffFlow_ohms_law {k : ℕ} (S : StarNetwork k) (i : Fin k) :
    S.arm i * kirchhoffFlow S i = S.effResistance := by
  unfold kirchhoffFlow
  exact mul_div_cancel₀ _ (S.arm_pos i).ne'

/-- The Kirchhoff current is a unit flow (`∑_i θ_i^*(a) = 1`) for `k ≥ 1`. -/
theorem kirchhoffFlow_isUnitFlow {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) :
    IsUnitFlow (kirchhoffFlow S) := by
  unfold IsUnitFlow kirchhoffFlow
  have hdiv : (∑ i : Fin k, S.effResistance / S.arm i) =
      S.effResistance * S.totalConductance := by
    unfold StarNetwork.totalConductance StarNetwork.conductance
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _
  rw [hdiv]
  exact S.effResistance_mul_totalConductance hk

/-- Every arm carries strictly positive Kirchhoff current for `k ≥ 1`. -/
theorem kirchhoffFlow_pos {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) (i : Fin k) :
    0 < kirchhoffFlow S i :=
  div_pos (S.effResistance_pos hk) (S.arm_pos i)

/-- For `k ≥ 2`, every arm carries strictly less than unit Kirchhoff current (`θ_i^* < 1`). -/
theorem kirchhoffFlow_lt_one {k : ℕ} (hk : 2 ≤ k) (S : StarNetwork k) (i : Fin k) :
    kirchhoffFlow S i < 1 := by
  have hj : ∃ j : Fin k, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨j, hji⟩ := hj
  have hunit : ∑ l : Fin k, kirchhoffFlow S l = 1 := kirchhoffFlow_isUnitFlow (by omega) S
  have hpair : kirchhoffFlow S i + kirchhoffFlow S j ≤ ∑ l : Fin k, kirchhoffFlow S l := by
    have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
      (kirchhoffFlow_pos (by omega) S l).le
    rw [Finset.sum_pair hji.symm] at hle
    exact hle
  linarith [kirchhoffFlow_pos (by omega) S j]

/-- Thomson energy is always nonnegative. -/
theorem thomsonEnergy_nonneg {k : ℕ} (S : StarNetwork k) (θ : Fin k → ℝ) :
    0 ≤ thomsonEnergy S θ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (S.arm_pos i).le (sq_nonneg _)

/-- Thomson energy vanishes iff the flow is identically zero. -/
theorem thomsonEnergy_eq_zero_iff {k : ℕ} (S : StarNetwork k) (θ : Fin k → ℝ) :
    thomsonEnergy S θ = 0 ↔ ∀ i : Fin k, θ i = 0 := by
  constructor
  · intro h i
    have hterm : S.arm i * (θ i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (S.arm_pos j).le (sq_nonneg _)).mp h i (Finset.mem_univ i)
    have hsq : (θ i) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left (S.arm_pos i).ne'
    exact sq_eq_zero_iff.mp hsq
  · intro h
    unfold thomsonEnergy
    exact Finset.sum_eq_zero fun i _ => by simp [h i]

/-- The Kirchhoff current has Thomson energy identically equal to `R_eff(S)`. -/
theorem thomsonEnergy_kirchhoffFlow {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) :
    thomsonEnergy S (kirchhoffFlow S) = S.effResistance := by
  unfold thomsonEnergy
  have hterm : ∀ i : Fin k, S.arm i * (kirchhoffFlow S i) ^ 2 =
      S.effResistance * kirchhoffFlow S i := fun i => by
    have hohm := kirchhoffFlow_ohms_law S i
    calc
      S.arm i * (kirchhoffFlow S i) ^ 2
          = (S.arm i * kirchhoffFlow S i) * kirchhoffFlow S i := by ring
      _ = S.effResistance * kirchhoffFlow S i := by rw [hohm]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [kirchhoffFlow_isUnitFlow hk S, mul_one]

end StarElectricalBasics

/-! ## Section 2: Thomson's Principle, Strict Convexity, Uniqueness, and Dirichlet Duality -/

section ThomsonAndDirichlet

/-- **Thomson's Pythagorean decomposition on a finite star:**
for every unit flow `θ` (`∑ θ_i = 1`),
`ℰ_a(θ) = R_eff(a) + ℰ_a(θ - θ^*(a))`. -/
theorem thomson_pythagorean {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    {θ : Fin k → ℝ} (hθ : IsUnitFlow θ) :
    thomsonEnergy S θ =
      S.effResistance + thomsonEnergy S (fun i => θ i - kirchhoffFlow S i) := by
  have hexp : thomsonEnergy S (fun i => θ i - kirchhoffFlow S i) =
      thomsonEnergy S θ - 2 * S.effResistance + S.effResistance := by
    unfold thomsonEnergy
    have hterm : ∀ i : Fin k,
        S.arm i * (θ i - kirchhoffFlow S i) ^ 2 =
          S.arm i * (θ i) ^ 2 - 2 * S.effResistance * θ i +
            S.arm i * (kirchhoffFlow S i) ^ 2 := fun i => by
      have hohm := kirchhoffFlow_ohms_law S i
      calc
        S.arm i * (θ i - kirchhoffFlow S i) ^ 2
            = S.arm i * (θ i) ^ 2 - 2 * (S.arm i * kirchhoffFlow S i) * θ i +
                S.arm i * (kirchhoffFlow S i) ^ 2 := by ring
        _ = S.arm i * (θ i) ^ 2 - 2 * S.effResistance * θ i +
              S.arm i * (kirchhoffFlow S i) ^ 2 := by rw [hohm]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hθ, mul_one]
    have hke : ∑ i : Fin k, S.arm i * (kirchhoffFlow S i) ^ 2 = S.effResistance :=
      thomsonEnergy_kirchhoffFlow hk S
    rw [hke]
  linarith

/-- **Thomson's Principle (Thomson 1848; Doyle–Snell 1984; Lyons–Peres 2016):**
every unit flow `θ` has Thomson energy at least `R_eff(S)`, with equality **if and only if**
`θ = kirchhoffFlow S`. -/
theorem thomson_principle {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    {θ : Fin k → ℝ} (hθ : IsUnitFlow θ) :
    S.effResistance ≤ thomsonEnergy S θ ∧
    (thomsonEnergy S θ = S.effResistance ↔ θ = kirchhoffFlow S) := by
  have hpyth := thomson_pythagorean hk S hθ
  have hnn := thomsonEnergy_nonneg S (fun i => θ i - kirchhoffFlow S i)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hzero : thomsonEnergy S (fun i => θ i - kirchhoffFlow S i) = 0 := by linarith
    have hall := (thomsonEnergy_eq_zero_iff S _).mp hzero
    funext i
    linarith [hall i]
  · intro heq
    subst heq
    exact thomsonEnergy_kirchhoffFlow hk S

/-- **Uniqueness of the Thomson minimizing current flow:** any unit flow with energy
`≤ R_eff(S)` equals `kirchhoffFlow S`. -/
theorem thomson_unique_minimizer {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    {θ : Fin k → ℝ} (hθ : IsUnitFlow θ) (hle : thomsonEnergy S θ ≤ S.effResistance) :
    θ = kirchhoffFlow S := by
  have h := thomson_principle hk S hθ
  exact h.2.mp (le_antisymm hle h.1)

/-- **Exact quadratic parallelogram identity for Thomson energy:**
`ℰ_a((1 - t) θ + t φ) = (1 - t) ℰ_a(θ) + t ℰ_a(φ) - t (1 - t) ℰ_a(θ - φ)`. -/
theorem thomsonEnergy_parallelogram {k : ℕ} (S : StarNetwork k)
    (θ φ : Fin k → ℝ) (t : ℝ) :
    thomsonEnergy S (fun i => (1 - t) * θ i + t * φ i) =
      (1 - t) * thomsonEnergy S θ + t * thomsonEnergy S φ -
        t * (1 - t) * thomsonEnergy S (fun i => θ i - φ i) := by
  unfold thomsonEnergy
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Strict convexity of Thomson energy** on `Fin k → ℝ`: for distinct flows `θ ≠ φ` and
`0 < t < 1`, `ℰ_a((1 - t) θ + t φ) < (1 - t) ℰ_a(θ) + t ℰ_a(φ)`. -/
theorem thomsonEnergy_strictlyConvex {k : ℕ} (S : StarNetwork k)
    {θ φ : Fin k → ℝ} (hne : θ ≠ φ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    thomsonEnergy S (fun i => (1 - t) * θ i + t * φ i) <
      (1 - t) * thomsonEnergy S θ + t * thomsonEnergy S φ := by
  rw [thomsonEnergy_parallelogram]
  have hdiff_ne : ∃ i : Fin k, θ i - φ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i => sub_eq_zero.mp (hall i))
  have hdiff_pos : 0 < thomsonEnergy S (fun i => θ i - φ i) := by
    rcases lt_or_eq_of_le (thomsonEnergy_nonneg S (fun i => θ i - φ i)) with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨i, hi⟩ := hdiff_ne
      exact hi ((thomsonEnergy_eq_zero_iff S _).mp heq.symm i)
  have ht_pos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
  nlinarith

/-- **Dirichlet co-energy exact square completion (`k ≥ 1`):**
`2 φ - φ² ∑ a_i⁻¹ = R_eff(a) - (∑ a_i⁻¹) (φ - R_eff(a))²`
(at `k = 0`, `totalConductance = 0` and `dirichletCoEnergy S φ = 2 φ` is unbounded). -/
theorem dirichlet_coEnergy_identity {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) (φ : ℝ) :
    dirichletCoEnergy S φ =
      S.effResistance - S.totalConductance * (φ - S.effResistance) ^ 2 := by
  unfold dirichletCoEnergy
  have hrc := S.effResistance_mul_totalConductance hk
  have hsq : S.totalConductance * (φ - S.effResistance) ^ 2 =
      φ ^ 2 * S.totalConductance - 2 * φ * (S.effResistance * S.totalConductance) +
        S.effResistance * (S.effResistance * S.totalConductance) := by ring
  rw [hsq, hrc]
  ring

/-- **Dirichlet's Principle (dual over hub potential `φ`, for `k ≥ 1`):**
`dirichletCoEnergy S φ ≤ R_eff(S)` for every `φ ∈ ℝ`, with equality **iff** `φ = R_eff(S)`. -/
theorem dirichlet_principle {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) (φ : ℝ) :
    dirichletCoEnergy S φ ≤ S.effResistance ∧
    (dirichletCoEnergy S φ = S.effResistance ↔ φ = S.effResistance) := by
  rw [dirichlet_coEnergy_identity hk S φ]
  have hc_pos : 0 < S.totalConductance := S.totalConductance_pos hk
  have hnn : 0 ≤ S.totalConductance * (φ - S.effResistance) ^ 2 :=
    mul_nonneg hc_pos.le (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hzero : S.totalConductance * (φ - S.effResistance) ^ 2 = 0 := by linarith
    have hsq : (φ - S.effResistance) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hc_pos.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  · intro heq; subst heq; ring

/-- **Kirchhoff's harmonic mean-value identity on a star:**
`∑_i (u_i - φ^*(u)) / a_i = 0`, where `φ^*(u) = ∑_i θ_i^*(a) u_i`.
(This is the discrete potential-theory equality counterpart of OpenAI's star submean
inequality `motion.tex` eq. `eq:motion-star`.) -/
theorem harmonicHubPotential_kirchhoff {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    (u : Fin k → ℝ) :
    ∑ i : Fin k, S.conductance i * (u i - harmonicHubPotential S u) = 0 := by
  have hrew : ∀ i : Fin k, S.conductance i * (u i - harmonicHubPotential S u) =
      S.conductance i * u i - S.conductance i * harmonicHubPotential S u := fun i => by ring
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ i : Fin k, S.conductance i * u i) -
      S.totalConductance * harmonicHubPotential S u = 0
  have hprod : S.totalConductance * harmonicHubPotential S u =
      ∑ i : Fin k, S.conductance i * u i := by
    unfold harmonicHubPotential kirchhoffFlow StarNetwork.conductance
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrc := S.effResistance_mul_totalConductance hk
    calc
      S.totalConductance * (S.effResistance / S.arm i * u i)
          = (S.effResistance * S.totalConductance) * ((S.arm i)⁻¹ * u i) := by
            rw [div_eq_mul_inv]; ring
      _ = (S.arm i)⁻¹ * u i := by rw [hrc, one_mul]
  linarith

/-- **Dirichlet's Principle with prescribed boundary potentials `u_1, …, u_k` (`k ≥ 1`):**
for a nonempty star (`k ≥ 1`), the boundary Dirichlet energy `∑_i a_i⁻¹ (φ - u_i)²` splits
orthogonally around the harmonic hub potential `φ^*(u)` and attains its unique minimum there
(at `k = 0`, the energy is identically `0` for all `φ`). -/
theorem dirichlet_boundary_min {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    (u : Fin k → ℝ) (φ : ℝ) :
    dirichletBoundaryEnergy S u φ =
      dirichletBoundaryEnergy S u (harmonicHubPotential S u) +
        S.totalConductance * (φ - harmonicHubPotential S u) ^ 2 ∧
    dirichletBoundaryEnergy S u (harmonicHubPotential S u) ≤ dirichletBoundaryEnergy S u φ ∧
    (dirichletBoundaryEnergy S u φ = dirichletBoundaryEnergy S u (harmonicHubPotential S u) ↔
      φ = harmonicHubPotential S u) := by
  set φ₀ := harmonicHubPotential S u
  have hsplit : dirichletBoundaryEnergy S u φ =
      dirichletBoundaryEnergy S u φ₀ + S.totalConductance * (φ - φ₀) ^ 2 := by
    unfold dirichletBoundaryEnergy StarNetwork.totalConductance
    have hterm : ∀ i : Fin k,
        S.conductance i * (φ - u i) ^ 2 =
          S.conductance i * (φ₀ - u i) ^ 2 -
            2 * (φ - φ₀) * (S.conductance i * (u i - φ₀)) +
            S.conductance i * (φ - φ₀) ^ 2 := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [harmonicHubPotential_kirchhoff hk S u]
    ring
  have hc_pos : 0 < S.totalConductance := S.totalConductance_pos hk
  have hnn : 0 ≤ S.totalConductance * (φ - φ₀) ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
  refine ⟨hsplit, by linarith, ?_⟩
  rw [hsplit]
  constructor
  · intro heq
    have hzero : S.totalConductance * (φ - φ₀) ^ 2 = 0 := by linarith
    have hsq : (φ - φ₀) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hc_pos.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  · intro heq; subst heq; ring

end ThomsonAndDirichlet

/-! ## Section 3: Variational `D_*`, Contact Variables, Convexity, and Extremal Rigidity -/

section VariationalDStar

/-- Flow-side variational objective for `D_*^{(k)}(a)`:
`F_a(θ) = ∑_i a_i (1 - θ_i²) = W(a) - ℰ_a(θ)`. -/
def flowRateObjective {k : ℕ} (S : StarNetwork k) (θ : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, S.arm i * (1 - (θ i) ^ 2)

/-- Potential-side variational objective for `D_*^{(k)}(a)`:
`Ψ_a(φ) = W(a) - (2 φ - φ² ∑_i a_i⁻¹)`. -/
def potentialRateObjective {k : ℕ} (S : StarNetwork k) (φ : ℝ) : ℝ :=
  S.totalWeight - dirichletCoEnergy S φ

/-- `flowRateObjective S θ = S.totalWeight - thomsonEnergy S θ`. -/
theorem flowRateObjective_eq_sub {k : ℕ} (S : StarNetwork k) (θ : Fin k → ℝ) :
    flowRateObjective S θ = S.totalWeight - thomsonEnergy S θ := by
  unfold flowRateObjective StarNetwork.totalWeight thomsonEnergy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Exact variational gap for `D_*^{(k)}(a)` on unit flows:**
`D_*^{(k)}(a) - ∑_i a_i (1 - θ_i²) = ∑_i a_i (θ_i - θ_i^*(a))²`. -/
theorem dStar_variational_flow_identity {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    {θ : Fin k → ℝ} (hθ : IsUnitFlow θ) :
    S.dStar - flowRateObjective S θ =
      thomsonEnergy S (fun i => θ i - kirchhoffFlow S i) := by
  rw [flowRateObjective_eq_sub, StarNetwork.dStar, thomson_pythagorean hk S hθ]
  ring

/-- **Variational characterization of `D_*` as a strict maximum over unit flows:**
for every unit flow `θ`, `∑_i a_i (1 - θ_i²) ≤ D_*^{(k)}(a)`, with equality **iff**
`θ = kirchhoffFlow S`. -/
theorem dStar_eq_max_unitFlow {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    {θ : Fin k → ℝ} (hθ : IsUnitFlow θ) :
    flowRateObjective S θ ≤ S.dStar ∧
    (flowRateObjective S θ = S.dStar ↔ θ = kirchhoffFlow S) := by
  have hth := thomson_principle hk S hθ
  rw [flowRateObjective_eq_sub, StarNetwork.dStar]
  refine ⟨by linarith [hth.1], ?_⟩
  constructor
  · intro heq; exact hth.2.mp (by linarith)
  · intro heq; rw [hth.2.mpr heq]

/-- **Dual variational characterization of `D_*` as a strict minimum over hub potentials:**
for every `φ ∈ ℝ`, `D_*^{(k)}(a) ≤ W(a) - 2 φ + φ² ∑_i a_i⁻¹`, with equality **iff**
`φ = R_eff(S)`. -/
theorem dStar_eq_min_potential {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) (φ : ℝ) :
    S.dStar ≤ potentialRateObjective S φ ∧
    (potentialRateObjective S φ = S.dStar ↔ φ = S.effResistance) := by
  have hdir := dirichlet_principle hk S φ
  unfold potentialRateObjective StarNetwork.dStar
  refine ⟨by linarith [hdir.1], ?_⟩
  constructor
  · intro heq; exact hdir.2.mp (by linarith)
  · intro heq; rw [hdir.2.mpr heq]

/-- **AM–HM and equal-arm rigidity directly from Thomson's principle via the uniform test flow
`θ_i = 1/k`:** for `k ≥ 1`, `((k² - 1)/k²) W(S) ≤ D_*^{(k)}(S)`, with equality **iff** all
arms are equal (`∀ i j, S.arm i = S.arm j`). -/
theorem thomson_uniform_test_flow {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) :
    ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight ≤ S.dStar ∧
    (S.dStar = ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight ↔
      ∀ i j : Fin k, S.arm i = S.arm j) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let θu : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  have hθu : IsUnitFlow θu := by
    unfold IsUnitFlow
    simp [θu, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have hobj : flowRateObjective S θu = ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight := by
    unfold flowRateObjective StarNetwork.totalWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [θu]
    field_simp [hk_pos.ne']
  have hmax := dStar_eq_max_unitFlow hk S hθu
  rw [hobj] at hmax
  refine ⟨hmax.1, ?_⟩
  rw [eq_comm, hmax.2]
  constructor
  · intro heq i j
    have hi : (k : ℝ)⁻¹ = S.effResistance / S.arm i := congrFun heq i
    have hj : (k : ℝ)⁻¹ = S.effResistance / S.arm j := congrFun heq j
    have hai : S.arm i ≠ 0 := (S.arm_pos i).ne'
    have haj : S.arm j ≠ 0 := (S.arm_pos j).ne'
    have h1 : S.arm i = (k : ℝ) * S.effResistance := by
      have : S.effResistance / S.arm i = 1 / (k : ℝ) := by rw [← hi, one_div]
      rw [div_eq_div_iff hai hk_pos.ne'] at this
      linarith
    have h2 : S.arm j = (k : ℝ) * S.effResistance := by
      have : S.effResistance / S.arm j = 1 / (k : ℝ) := by rw [← hj, one_div]
      rw [div_eq_div_iff haj hk_pos.ne'] at this
      linarith
    linarith
  · intro hall
    let i₀ : Fin k := ⟨0, by omega⟩
    have hconst : ∀ i : Fin k, S.arm i = S.arm i₀ := fun i => hall i i₀
    have hR : S.effResistance = S.arm i₀ / (k : ℝ) := by
      unfold StarNetwork.effResistance StarNetwork.totalConductance StarNetwork.conductance
      have hsum : (∑ i : Fin k, (S.arm i)⁻¹) = (k : ℝ) * (S.arm i₀)⁻¹ := by
        calc
          (∑ i : Fin k, (S.arm i)⁻¹) = ∑ _i : Fin k, (S.arm i₀)⁻¹ :=
            Finset.sum_congr rfl fun i _ => by rw [hconst i]
          _ = (k : ℝ) * (S.arm i₀)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum, mul_inv, inv_inv, div_eq_inv_mul]
    funext i
    dsimp only [θu, kirchhoffFlow]
    rw [hconst i, hR]
    field_simp [(S.arm_pos i₀).ne', hk_pos.ne']

/-- **OpenAI Corollary `cor:extremal-price` via Thomson's uniform test flow:**
on a 3-arm star at unit scale `D_*(S) = 1` with total arm length `W(S) = 9/8` (the extremal
`T_n` price with `ω = 9/4`), every arm equals `3/8` and every pairwise wire length equals `3/4`. -/
theorem tripod_extremal_arms_of_contact (S : StarNetwork 3)
    (hD : S.dStar = 1) (hW : S.totalWeight = 9 / 8) :
    (∀ i : Fin 3, S.arm i = 3 / 8) ∧
    (∀ i j : Fin 3, i ≠ j → S.leafDist i j = 3 / 4) := by
  have hunif := thomson_uniform_test_flow (by omega : 1 ≤ 3) S
  have heq_rate : S.dStar = ((3 : ℝ) ^ 2 - 1) / (3 : ℝ) ^ 2 * S.totalWeight := by
    rw [hD, hW]; norm_num
  have hall := hunif.2.mp heq_rate
  have harm_eq : ∀ i : Fin 3, S.arm i = 3 / 8 := by
    intro i
    have hsum : S.totalWeight = 3 * S.arm i := by
      unfold StarNetwork.totalWeight
      rw [Fin.sum_univ_three, hall 0 i, hall 1 i, hall 2 i]
      ring
    linarith
  refine ⟨harm_eq, fun i j hij => ?_⟩
  simp [StarNetwork.leafDist, hij, harm_eq i, harm_eq j]
  norm_num

/-! ### Exact Electrical Dictionary for OpenAI's `contact.tex` §`sec:profiles` Variables -/

/-- Residual arm length `b_i = a_i - h = a_i - R_eff(a)` (`contact.tex` line 169). -/
def resArm {k : ℕ} (S : StarNetwork k) (i : Fin k) : ℝ :=
  S.arm i - S.effResistance

/-- Complementary flow fraction `u_i = 1 - θ_i^*(a)` (`contact.tex` line 169). -/
def compFlow {k : ℕ} (S : StarNetwork k) (i : Fin k) : ℝ :=
  1 - kirchhoffFlow S i

/-- Two-arm voltage/current divider on the segment `[j, l]`:
`β_{il}^* = a_l / (a_j + a_l)` (`contact.tex` line 170). -/
def twoArmDivider (S : StarNetwork 3) (j l : Fin 3) : ℝ :=
  S.arm l / (S.arm j + S.arm l)

/-- OpenAI's `u_i = b_i / a_i` is identically the complementary Kirchhoff flow `1 - θ_i^*`. -/
theorem compFlow_eq_resArm_div {k : ℕ} (S : StarNetwork k) (i : Fin k) :
    compFlow S i = resArm S i / S.arm i := by
  unfold compFlow resArm kirchhoffFlow
  have hi : S.arm i ≠ 0 := (S.arm_pos i).ne'
  field_simp [hi]

/-- Sum of complementary flows for `k ≥ 1`: `∑_i u_i = k - 1` (`= 2` on a tripod; at `k = 0`, the
empty sum is `0`, not `-1`). -/
theorem sum_compFlow_eq {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k) :
    ∑ i : Fin k, compFlow S i = (k : ℝ) - 1 := by
  unfold compFlow
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, kirchhoffFlow_isUnitFlow hk S]

/-- **Kirchhoff proof of OpenAI's contact-point identities (`contact.tex` line 202):**
for any permutation `(i, j, l)` of `Fin 3`,
1. `β_{il}^* + β_{ij}^* = 1` (two-arm voltage divider sums to `1`);
2. `u_j + u_i β_{il}^* = 1`;
3. `u_j (a_j + a_l) + u_i (a_i + a_l) = D_*(a)`. -/
theorem contact_divider_identities (S : StarNetwork 3)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    twoArmDivider S j l + twoArmDivider S l j = 1 ∧
    compFlow S j + compFlow S i * twoArmDivider S j l = 1 ∧
    compFlow S j * (S.arm j + S.arm l) + compFlow S i * (S.arm i + S.arm l) = S.dStar := by
  have hni : i ∉ ({j, l} : Finset (Fin 3)) := by simp [hij, hil]
  have hnj : j ∉ ({l} : Finset (Fin 3)) := by simp [hjl]
  have huniv : ({i, j, l} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem hni, Finset.card_insert_of_notMem hnj, Finset.card_singleton]
    rfl
  have hsum_arm : S.totalWeight = S.arm i + S.arm j + S.arm l := by
    unfold StarNetwork.totalWeight
    rw [← huniv, Finset.sum_insert hni, Finset.sum_insert hnj, Finset.sum_singleton]
    ring
  have hsum_flow : kirchhoffFlow S i + kirchhoffFlow S j + kirchhoffFlow S l = 1 := by
    have h1 := kirchhoffFlow_isUnitFlow (by omega : 1 ≤ 3) S
    unfold IsUnitFlow at h1
    rw [← huniv, Finset.sum_insert hni, Finset.sum_insert hnj, Finset.sum_singleton] at h1
    linarith
  have hj_pos := S.arm_pos j
  have hl_pos := S.arm_pos l
  have hjl_pos : 0 < S.arm j + S.arm l := by linarith
  have hohm_i := kirchhoffFlow_ohms_law S i
  have hohm_j := kirchhoffFlow_ohms_law S j
  have hohm_l := kirchhoffFlow_ohms_law S l
  refine ⟨?_, ?_, ?_⟩
  · unfold twoArmDivider
    field_simp [hjl_pos.ne']
    ring
  · unfold compFlow twoArmDivider
    have hnum : (1 - kirchhoffFlow S j) * (S.arm j + S.arm l) +
        (1 - kirchhoffFlow S i) * S.arm l = S.arm j + S.arm l := by
      have h1 : kirchhoffFlow S j * S.arm j = S.effResistance := by linarith [hohm_j]
      have h2 : kirchhoffFlow S l * S.arm l = S.effResistance := by linarith [hohm_l]
      have h3 : (kirchhoffFlow S i + kirchhoffFlow S j) * S.arm l =
          (1 - kirchhoffFlow S l) * S.arm l := by
        rw [show kirchhoffFlow S i + kirchhoffFlow S j = 1 - kirchhoffFlow S l by linarith]
      nlinarith
    have heq : (1 - kirchhoffFlow S j) + (1 - kirchhoffFlow S i) * (S.arm l / (S.arm j + S.arm l)) =
        ((1 - kirchhoffFlow S j) * (S.arm j + S.arm l) + (1 - kirchhoffFlow S i) * S.arm l) /
          (S.arm j + S.arm l) := by
      field_simp [hjl_pos.ne']
    rw [heq, hnum, div_self hjl_pos.ne']
  · unfold compFlow StarNetwork.dStar
    rw [hsum_arm]
    have h1 : kirchhoffFlow S i * S.arm i = S.effResistance := by linarith [hohm_i]
    have h2 : kirchhoffFlow S j * S.arm j = S.effResistance := by linarith [hohm_j]
    have h3 : kirchhoffFlow S l * S.arm l = S.effResistance := by linarith [hohm_l]
    have h4 : (kirchhoffFlow S i + kirchhoffFlow S j) * S.arm l =
        (1 - kirchhoffFlow S l) * S.arm l := by
      rw [show kirchhoffFlow S i + kirchhoffFlow S j = 1 - kirchhoffFlow S l by linarith]
    nlinarith

/-! ### Concavity of `R_eff`, Convexity of `D_*`, and Supporting Hyperplanes in `a` -/

/-- Scale all arms of a star network by `c > 0`. -/
def scaleStar {k : ℕ} (S : StarNetwork k) (c : ℝ) (hc : 0 < c) : StarNetwork k where
  arm := fun i => c * S.arm i
  arm_pos := fun i => mul_pos hc (S.arm_pos i)

/-- Convex combination `(1 - t) S₁ + t S₂` of two star networks (`t ∈ [0, 1]`). -/
def convexComboStar {k : ℕ} (S₁ S₂ : StarNetwork k) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StarNetwork k where
  arm := fun i => (1 - t) * S₁.arm i + t * S₂.arm i
  arm_pos := fun i => by
    have h1 := S₁.arm_pos i
    have h2 := S₂.arm_pos i
    by_cases ht : t = 0
    · subst ht; simpa using h1
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith

/-- Positive `1`-homogeneity of `totalWeight`, `effResistance`, and `dStar`. -/
theorem scaleStar_homog {k : ℕ} (S : StarNetwork k) {c : ℝ} (hc : 0 < c) :
    (scaleStar S c hc).totalWeight = c * S.totalWeight ∧
    (scaleStar S c hc).effResistance = c * S.effResistance ∧
    (scaleStar S c hc).dStar = c * S.dStar := by
  have hW : (scaleStar S c hc).totalWeight = c * S.totalWeight := by
    unfold StarNetwork.totalWeight scaleStar
    rw [Finset.mul_sum]
  have hR : (scaleStar S c hc).effResistance = c * S.effResistance := by
    unfold StarNetwork.effResistance StarNetwork.totalConductance StarNetwork.conductance scaleStar
    have hsum : (∑ i : Fin k, (c * S.arm i)⁻¹) = c⁻¹ * ∑ i : Fin k, (S.arm i)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_inv]
    rw [hsum, mul_inv, inv_inv]
  have hH : (scaleStar S c hc).dStar = c * S.dStar := by
    unfold StarNetwork.dStar
    rw [hW, hR]; ring
  exact ⟨hW, hR, hH⟩

/-- **Concavity of effective resistance in arm resistances** (direct corollary of Thomson's
principle `R_eff(a) = min_θ ∑ a_i θ_i²` as a pointwise minimum of linear functions). -/
theorem effResistance_concave_combo {k : ℕ} (hk : 1 ≤ k) (S₁ S₂ : StarNetwork k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * S₁.effResistance + t * S₂.effResistance ≤
      (convexComboStar S₁ S₂ t ht0 ht1).effResistance := by
  set S := convexComboStar S₁ S₂ t ht0 ht1
  set θ := kirchhoffFlow S
  have hθ : IsUnitFlow θ := kirchhoffFlow_isUnitFlow hk S
  have h1 : S₁.effResistance ≤ thomsonEnergy S₁ θ := (thomson_principle hk S₁ hθ).1
  have h2 : S₂.effResistance ≤ thomsonEnergy S₂ θ := (thomson_principle hk S₂ hθ).1
  have hlin : thomsonEnergy S θ =
      (1 - t) * thomsonEnergy S₁ θ + t * thomsonEnergy S₂ θ := by
    unfold thomsonEnergy S convexComboStar
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [← thomsonEnergy_kirchhoffFlow hk S, hlin]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  nlinarith

/-- **Convexity of `D_*^{(k)}(a)` in arm resistances `a`:**
`D_*((1 - t) a + t b) ≤ (1 - t) D_*(a) + t D_*(b)`. -/
theorem dStar_convex_combo {k : ℕ} (hk : 1 ≤ k) (S₁ S₂ : StarNetwork k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexComboStar S₁ S₂ t ht0 ht1).dStar ≤
      (1 - t) * S₁.dStar + t * S₂.dStar := by
  have hW : (convexComboStar S₁ S₂ t ht0 ht1).totalWeight =
      (1 - t) * S₁.totalWeight + t * S₂.totalWeight := by
    unfold StarNetwork.totalWeight convexComboStar
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hR := effResistance_concave_combo hk S₁ S₂ ht0 ht1
  unfold StarNetwork.dStar
  linarith

/-- **Supporting hyperplane of `D_*` at `S₀` (`k ≥ 1`):**
the specified linear functional `L_{S₀}(S) = ∑_i S.arm i * (1 - (θ_i^*(S₀))²)` bounds `S.dStar`
from below everywhere, and its contact set (`L_{S₀}(S) = S.dStar`) is precisely the positive radial
ray of `S₀` (`∃ c > 0, ∀ i, S.arm i = c * S₀.arm i`). (This characterizes contact for this
specified functional rather than uniqueness among all supporting hyperplanes.) -/
theorem dStar_supporting_hyperplane {k : ℕ} (hk : 1 ≤ k) (S₀ S : StarNetwork k) :
    flowRateObjective S (kirchhoffFlow S₀) ≤ S.dStar ∧
    (flowRateObjective S (kirchhoffFlow S₀) = S.dStar ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i : Fin k, S.arm i = c * S₀.arm i) := by
  have hθ₀ : IsUnitFlow (kirchhoffFlow S₀) := kirchhoffFlow_isUnitFlow hk S₀
  have hmax := dStar_eq_max_unitFlow hk S hθ₀
  refine ⟨hmax.1, ?_⟩
  rw [hmax.2]
  constructor
  · intro heq
    refine ⟨S.effResistance / S₀.effResistance,
      div_pos (S.effResistance_pos hk) (S₀.effResistance_pos hk), fun i => ?_⟩
    have hi : S₀.effResistance / S₀.arm i = S.effResistance / S.arm i := congrFun heq i
    have hR₀ : S₀.effResistance ≠ 0 := (S₀.effResistance_pos hk).ne'
    have ha₀ : S₀.arm i ≠ 0 := (S₀.arm_pos i).ne'
    have ha : S.arm i ≠ 0 := (S.arm_pos i).ne'
    rw [div_eq_div_iff ha₀ ha] at hi
    field_simp [hR₀]
    linarith
  · rintro ⟨c, hc, hscale⟩
    have hR : S.effResistance = c * S₀.effResistance := by
      have heqS : S = scaleStar S₀ c hc := by
        cases S; congr; funext i; exact hscale i
      rw [heqS]
      exact (scaleStar_homog S₀ hc).2.1
    funext i
    unfold kirchhoffFlow
    rw [hscale i, hR]
    field_simp [hc.ne', (S₀.arm_pos i).ne']

end VariationalDStar

/-! ## Section 4: Rayleigh Monotonicity on Finite Stars -/

section RayleighMonotonicity

/-- Increase the resistance of arm `i₀` by `δ ≥ 0`, keeping all other arms unchanged. -/
def bumpArm {k : ℕ} (S : StarNetwork k) (i₀ : Fin k) (δ : ℝ) (hδ : 0 ≤ δ) :
    StarNetwork k where
  arm := fun i => if i = i₀ then S.arm i + δ else S.arm i
  arm_pos := fun i => by
    split_ifs
    · linarith [S.arm_pos i]
    · exact S.arm_pos i

/-- Total weight after bumping arm `i₀` by `δ ≥ 0` increases by exactly `δ`. -/
theorem bumpArm_totalWeight {k : ℕ} (S : StarNetwork k) (i₀ : Fin k) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bumpArm S i₀ δ hδ).totalWeight = S.totalWeight + δ := by
  unfold StarNetwork.totalWeight bumpArm
  have hsplit : ∀ i : Fin k,
      (if i = i₀ then S.arm i + δ else S.arm i) =
        S.arm i + (if i = i₀ then δ else 0) := fun i => by split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

/-- **Exact finite-difference Rayleigh identity on a finite star:**
increasing arm `i₀` by `δ ≥ 0` changes `R_eff` by the exact product
`R_eff(a + δ e_{i₀}) - R_eff(a) = δ * θ_{i₀}^*(a) * θ_{i₀}^*(a + δ e_{i₀})`. -/
theorem rayleigh_exact_increment {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    (i₀ : Fin k) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bumpArm S i₀ δ hδ).effResistance - S.effResistance =
      δ * kirchhoffFlow S i₀ * kirchhoffFlow (bumpArm S i₀ δ hδ) i₀ := by
  set S' := bumpArm S i₀ δ hδ
  have hS'_arm : S'.arm i₀ = S.arm i₀ + δ := by simp [S', bumpArm]
  have hC_diff : S.totalConductance - S'.totalConductance =
      δ / (S.arm i₀ * S'.arm i₀) := by
    unfold StarNetwork.totalConductance StarNetwork.conductance
    rw [← Finset.sum_sub_distrib]
    have hsingle :
        (∑ i : Fin k, ((S.arm i)⁻¹ - (S'.arm i)⁻¹)) =
          (S.arm i₀)⁻¹ - (S'.arm i₀)⁻¹ := by
      rw [Finset.sum_eq_single i₀]
      · intro i _ hi
        have hEq : S'.arm i = S.arm i := by simp [S', bumpArm, hi]
        rw [hEq, sub_self]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsingle, hS'_arm]
    have ha : S.arm i₀ ≠ 0 := (S.arm_pos i₀).ne'
    have ha' : S.arm i₀ + δ ≠ 0 := by linarith [S.arm_pos i₀]
    field_simp [ha, ha']
    ring
  have hRC := S.effResistance_mul_totalConductance hk
  have hRC' := S'.effResistance_mul_totalConductance hk
  have hR_diff : S'.effResistance - S.effResistance =
      S.effResistance * S'.effResistance * (S.totalConductance - S'.totalConductance) := by
    calc
      S'.effResistance - S.effResistance
          = S'.effResistance * (S.effResistance * S.totalConductance) -
              S.effResistance * (S'.effResistance * S'.totalConductance) := by
            rw [hRC, hRC']; ring
      _ = S.effResistance * S'.effResistance * (S.totalConductance - S'.totalConductance) := by
            ring
  rw [hR_diff, hC_diff]
  unfold kirchhoffFlow
  have ha : S.arm i₀ ≠ 0 := (S.arm_pos i₀).ne'
  have ha' : S'.arm i₀ ≠ 0 := (S'.arm_pos i₀).ne'
  field_simp [ha, ha']

/-- **Rayleigh's Monotonicity Law in one arm** (Rayleigh 1871; Doyle–Snell 1984; Lyons–Peres 2016):
increasing arm `i₀` by `δ ≥ 0` never decreases `R_eff`, and strictly increases `R_eff`
whenever `δ > 0`. -/
theorem rayleigh_monotonicity_one_arm {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    (i₀ : Fin k) {δ : ℝ} (hδ : 0 ≤ δ) :
    S.effResistance ≤ (bumpArm S i₀ δ hδ).effResistance ∧
    (0 < δ → S.effResistance < (bumpArm S i₀ δ hδ).effResistance) := by
  have hinc := rayleigh_exact_increment hk S i₀ hδ
  have hf1 := kirchhoffFlow_pos hk S i₀
  have hf2 := kirchhoffFlow_pos hk (bumpArm S i₀ δ hδ) i₀
  refine ⟨by nlinarith [mul_pos hf1 hf2], fun hpos => ?_⟩
  have hprod : 0 < δ * kirchhoffFlow S i₀ * kirchhoffFlow (bumpArm S i₀ δ hδ) i₀ := by positivity
  linarith

/-- **Rayleigh's Monotonicity Law (coordinatewise, via Thomson's principle):**
if `S₁.arm i ≤ S₂.arm i` for all `i`, then `S₁.effResistance ≤ S₂.effResistance`, with strict
inequality whenever some arm strictly increases. -/
theorem rayleigh_monotonicity_coordwise {k : ℕ} (hk : 1 ≤ k) (S₁ S₂ : StarNetwork k)
    (hle : ∀ i : Fin k, S₁.arm i ≤ S₂.arm i) :
    S₁.effResistance ≤ S₂.effResistance ∧
    ((∃ i : Fin k, S₁.arm i < S₂.arm i) → S₁.effResistance < S₂.effResistance) := by
  set θ₂ := kirchhoffFlow S₂
  have hθ₂ : IsUnitFlow θ₂ := kirchhoffFlow_isUnitFlow hk S₂
  have hth1 : S₁.effResistance ≤ thomsonEnergy S₁ θ₂ := (thomson_principle hk S₁ hθ₂).1
  have hth2 : thomsonEnergy S₂ θ₂ = S₂.effResistance := thomsonEnergy_kirchhoffFlow hk S₂
  have henergy_le : thomsonEnergy S₁ θ₂ ≤ thomsonEnergy S₂ θ₂ :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  rintro ⟨i₀, hlt⟩
  have hterm_lt : S₁.arm i₀ * (θ₂ i₀) ^ 2 < S₂.arm i₀ * (θ₂ i₀) ^ 2 :=
    mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (kirchhoffFlow_pos hk S₂ i₀))
  have henergy_lt : thomsonEnergy S₁ θ₂ < thomsonEnergy S₂ θ₂ :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
  linarith

/-- **Two-sided Thomson sensitivity bracket for a one-arm increment:**
`δ (θ_{i₀}^*(a'))² ≤ R_eff(a') - R_eff(a) ≤ δ (θ_{i₀}^*(a))²`. -/
theorem rayleigh_sensitivity_bracket {k : ℕ} (hk : 1 ≤ k) (S : StarNetwork k)
    (i₀ : Fin k) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ * (kirchhoffFlow (bumpArm S i₀ δ hδ) i₀) ^ 2 ≤
      (bumpArm S i₀ δ hδ).effResistance - S.effResistance ∧
    (bumpArm S i₀ δ hδ).effResistance - S.effResistance ≤
      δ * (kirchhoffFlow S i₀) ^ 2 := by
  set S' := bumpArm S i₀ δ hδ
  have hdiff_energy : ∀ θ : Fin k → ℝ,
      thomsonEnergy S' θ - thomsonEnergy S θ = δ * (θ i₀) ^ 2 := fun θ => by
    unfold thomsonEnergy S' bumpArm
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · simp; ring
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  constructor
  · have h1 := (thomson_principle hk S (kirchhoffFlow_isUnitFlow hk S')).1
    have h2 := thomsonEnergy_kirchhoffFlow hk S'
    have hd := hdiff_energy (kirchhoffFlow S')
    linarith
  · have h1 := (thomson_principle hk S' (kirchhoffFlow_isUnitFlow hk S)).1
    have h2 := thomsonEnergy_kirchhoffFlow hk S
    have hd := hdiff_energy (kirchhoffFlow S)
    linarith

/-- **One-arm monotonicity and `1`-Lipschitz behavior of `D_*^{(k)}(a)` (for `k ≥ 2`):**
increasing arm `i₀` by `δ ≥ 0` satisfies
1. `0 ≤ D_*(a + δ e_{i₀}) - D_*(a) ≤ δ` (strictly `<` on both sides when `δ > 0`);
2. `D_*(a + δ e_{i₀}) - W(a + δ e_{i₀}) < D_*(a) - W(a)` when `δ > 0`. -/
theorem dStar_one_arm_mono_and_lip {k : ℕ} (hk : 2 ≤ k) (S : StarNetwork k)
    (i₀ : Fin k) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ (bumpArm S i₀ δ hδ).dStar - S.dStar ∧
    (bumpArm S i₀ δ hδ).dStar - S.dStar ≤ δ ∧
    (0 < δ → 0 < (bumpArm S i₀ δ hδ).dStar - S.dStar ∧
      (bumpArm S i₀ δ hδ).dStar - S.dStar < δ ∧
      (bumpArm S i₀ δ hδ).dStar - (bumpArm S i₀ δ hδ).totalWeight <
        S.dStar - S.totalWeight) := by
  set S' := bumpArm S i₀ δ hδ
  have hW : S'.totalWeight = S.totalWeight + δ := bumpArm_totalWeight S i₀ hδ
  have hinc := rayleigh_exact_increment (by omega) S i₀ hδ
  have hf1_pos := kirchhoffFlow_pos (by omega) S i₀
  have hf2_pos := kirchhoffFlow_pos (by omega) S' i₀
  have hf1_lt := kirchhoffFlow_lt_one hk S i₀
  have hf2_lt := kirchhoffFlow_lt_one hk S' i₀
  have hprod_pos : 0 < kirchhoffFlow S i₀ * kirchhoffFlow S' i₀ := mul_pos hf1_pos hf2_pos
  have hprod_lt : kirchhoffFlow S i₀ * kirchhoffFlow S' i₀ < 1 := by nlinarith
  have hdStar_diff : S'.dStar - S.dStar =
      δ * (1 - kirchhoffFlow S i₀ * kirchhoffFlow S' i₀) := by
    unfold StarNetwork.dStar
    linarith
  refine ⟨by rw [hdStar_diff]; nlinarith, by rw [hdStar_diff]; nlinarith, fun hpos => ?_⟩
  refine ⟨by rw [hdStar_diff]; nlinarith, by rw [hdStar_diff]; nlinarith, ?_⟩
  unfold StarNetwork.dStar
  have hR_lt := (rayleigh_monotonicity_one_arm (by omega) S i₀ hδ).2 hpos
  linarith

/-- **Two-arm rectangular comparison (`boundary.tex` eq. (52)–(53)):**
proves the strict finite algebraic inequality
`a_0 + a_1 + a_2 - (a_1 a_2) / (a_1 + a_2) < D_*(a_0, a_1, a_2)` by comparing the three-arm
parallel resistance with the two-arm resistance `(a_1⁻¹ + a_2⁻¹)⁻¹ = a_1 a_2 / (a_1 + a_2)`
(interpreted electrically as opening arm `0`; no `a_0 → ∞` limit is formalized here). -/
theorem dStar_three_ge_two_arm_cut (S : StarNetwork 3) :
    S.arm 0 + S.arm 1 + S.arm 2 - S.arm 1 * S.arm 2 / (S.arm 1 + S.arm 2) <
      S.dStar := by
  have ha0 := S.arm_pos 0
  have ha1 := S.arm_pos 1
  have ha2 := S.arm_pos 2
  have h12 : 0 < S.arm 1 + S.arm 2 := by linarith
  have hsum2 : 0 < (S.arm 1)⁻¹ + (S.arm 2)⁻¹ := by positivity
  have hlt_inv : ((S.arm 0)⁻¹ + (S.arm 1)⁻¹ + (S.arm 2)⁻¹)⁻¹ <
      ((S.arm 1)⁻¹ + (S.arm 2)⁻¹)⁻¹ :=
    inv_strictAnti₀ hsum2 (by linarith [inv_pos.mpr ha0])
  have htwo : ((S.arm 1)⁻¹ + (S.arm 2)⁻¹)⁻¹ = S.arm 1 * S.arm 2 / (S.arm 1 + S.arm 2) := by
    rw [inv_eq_one_div]
    field_simp [ha1.ne', ha2.ne', h12.ne']
    ring
  unfold StarNetwork.dStar StarNetwork.totalWeight StarNetwork.effResistance
    StarNetwork.totalConductance StarNetwork.conductance
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  linarith

end RayleighMonotonicity

/-! ## Section 5: Sharp Obstructions — Insufficiency of `TripodPriceAxioms`

We isolate a list of metric, convexity, homogeneity, and transport axioms (`TripodPriceAxioms`) on
a candidate functional `D : StarNetwork 3 → ℝ`, and prove four explicit counterexamples showing
that these axioms (including with selected contact assumptions) are insufficient:
1. `D ≥ D_*` does NOT follow from `TripodPriceAxioms`;
2. Even when `D ≥ D_*`, `W - D` need not equal a star effective resistance (the chosen flat
   candidate `D = W` satisfies `TripodPriceAxioms` with `W - D_* = R_eff`);
3. Interior contact `D(1,1,1) = D_*(1,1,1)` does NOT propagate to other arm triples;
4. Contact along the tail `{(1,1,b) | b ≥ 3}` does NOT propagate to `(1,1,1)` (even for a
   permutation-symmetric formula).
(These counterexamples show insufficiency of `TripodPriceAxioms`, without establishing completeness
of the listed axioms or necessity of polynomial multiplication among all possible proofs.)
-/

section ElectricalObstructions

/-- Metric, convexity, positive `1`-homogeneity, and `1`-Lipschitz transport axioms for a
common-label rate `D : StarNetwork 3 → ℝ` on a homogeneous metric tripod. -/
structure TripodPriceAxioms (D : StarNetwork 3 → ℝ) : Prop where
  /-- Positive `1`-homogeneity under radial dilation. -/
  homog : ∀ (S : StarNetwork 3) (c : ℝ) (hc : 0 < c), D (scaleStar S c hc) = c * D S
  /-- Joint convexity in the arm lengths. -/
  convex : ∀ (S₁ S₂ : StarNetwork 3) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    D (convexComboStar S₁ S₂ t ht0 ht1) ≤ (1 - t) * D S₁ + t * D S₂
  /-- Coordinatewise nondecreasing and `1`-Lipschitz (`0 ≤ D(a + δ e_i) - D(a) ≤ δ`). -/
  transport : ∀ (S : StarNetwork 3) (i : Fin 3) (δ : ℝ) (hδ : 0 ≤ δ),
    0 ≤ D (bumpArm S i δ hδ) - D S ∧ D (bumpArm S i δ hδ) - D S ≤ δ
  /-- Diameter lower bound (wire restriction on every pair of distinct tips). -/
  ge_diameter : ∀ (S : StarNetwork 3) (i j : Fin 3), i ≠ j → S.arm i + S.arm j ≤ D S
  /-- Spanning-tree upper bound through the hub `O`. -/
  le_totalWeight : ∀ (S : StarNetwork 3), D S ≤ S.totalWeight

/-- Helper: `D_*` itself satisfies `TripodPriceAxioms`. -/
theorem dStar_satisfies_tripodPriceAxioms :
    TripodPriceAxioms (fun S : StarNetwork 3 => S.dStar) where
  homog S c hc := (scaleStar_homog S hc).2.2
  convex S₁ S₂ t ht0 ht1 := dStar_convex_combo (by omega) S₁ S₂ ht0 ht1
  transport S i δ hδ := by
    have h := dStar_one_arm_mono_and_lip (by omega) S i hδ
    exact ⟨h.1, h.2.1⟩
  ge_diameter S i j hij := by
    have hle : ∀ l : Fin 3, S.effResistance ≤ S.arm l := fun l => by
      have hl : (S.arm l)⁻¹ ≤ ∑ m : Fin 3, (S.arm m)⁻¹ :=
        Finset.single_le_sum (fun m _ => inv_nonneg.mpr (S.arm_pos m).le) (Finset.mem_univ l)
      have hpos : 0 < (S.arm l)⁻¹ := inv_pos.mpr (S.arm_pos l)
      have hinv := inv_anti₀ hpos hl
      simpa [StarNetwork.effResistance, StarNetwork.totalConductance,
        StarNetwork.conductance] using hinv
    unfold StarNetwork.dStar StarNetwork.totalWeight
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp_all
    · linarith [hle 2]
    · linarith [hle 1]
    · linarith [hle 2]
    · linarith [hle 0]
    · linarith [hle 1]
    · linarith [hle 0]
  le_totalWeight S := by
    unfold StarNetwork.dStar
    linarith [S.effResistance_pos (by omega)]

/-- Helper: taking the pointwise maximum of a `TripodPriceAxioms` rate with any linear
functional `∑ c_i a_i` (`0 ≤ c_i ≤ 1`) preserves `TripodPriceAxioms`. -/
private theorem max_linear_tripodPriceAxioms {D : StarNetwork 3 → ℝ}
    (hD : TripodPriceAxioms D) (c : Fin 3 → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) :
    TripodPriceAxioms (fun S => max (D S) (∑ i : Fin 3, c i * S.arm i)) where
  homog S r hr := by
    have hlin : (∑ i : Fin 3, c i * (scaleStar S r hr).arm i) =
        r * ∑ i : Fin 3, c i * S.arm i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp [scaleStar]; ring
    rw [hD.homog S r hr, hlin, mul_max_of_nonneg _ _ hr.le]
  convex S₁ S₂ t ht0 ht1 := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hlin : (∑ i : Fin 3, c i * (convexComboStar S₁ S₂ t ht0 ht1).arm i) =
        (1 - t) * (∑ i : Fin 3, c i * S₁.arm i) + t * (∑ i : Fin 3, c i * S₂.arm i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp [convexComboStar]; ring
    apply max_le
    · calc
        D (convexComboStar S₁ S₂ t ht0 ht1)
            ≤ (1 - t) * D S₁ + t * D S₂ := hD.convex S₁ S₂ t ht0 ht1
        _ ≤ (1 - t) * max (D S₁) (∑ i, c i * S₁.arm i) +
              t * max (D S₂) (∑ i, c i * S₂.arm i) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_left _ _
    · rw [hlin]
      gcongr
      · exact le_max_right _ _
      · exact le_max_right _ _
  transport S i₀ δ hδ := by
    have hlin : (∑ i : Fin 3, c i * (bumpArm S i₀ δ hδ).arm i) =
        (∑ i : Fin 3, c i * S.arm i) + c i₀ * δ := by
      have hterm : ∀ i : Fin 3,
          c i * (bumpArm S i₀ δ hδ).arm i =
            c i * S.arm i + (if i = i₀ then c i₀ * δ else 0) := fun i => by
        dsimp [bumpArm]; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    have hDtr := hD.transport S i₀ δ hδ
    have hc_lo : 0 ≤ c i₀ * δ := mul_nonneg (hc0 i₀) hδ
    have hc_hi : c i₀ * δ ≤ δ := by nlinarith [hc1 i₀]
    rw [hlin]
    constructor
    · have hle : max (D S) (∑ i, c i * S.arm i) ≤
          max (D (bumpArm S i₀ δ hδ)) ((∑ i, c i * S.arm i) + c i₀ * δ) :=
        max_le_max (by linarith [hDtr.1]) (by linarith)
      linarith
    · have hle : max (D (bumpArm S i₀ δ hδ)) ((∑ i, c i * S.arm i) + c i₀ * δ) ≤
          max (D S) (∑ i, c i * S.arm i) + δ := by
        apply max_le
        · linarith [hDtr.2, le_max_left (D S) (∑ i, c i * S.arm i)]
        · linarith [le_max_right (D S) (∑ i, c i * S.arm i)]
      linarith
  ge_diameter S i j hij := le_trans (hD.ge_diameter S i j hij) (le_max_left _ _)
  le_totalWeight S := by
    apply max_le (hD.le_totalWeight S)
    unfold StarNetwork.totalWeight
    exact Finset.sum_le_sum fun i _ => by nlinarith [hc1 i, S.arm_pos i]

/-- The unit 3-arm tripod `(1, 1, 1)`. -/
def unitTripod : StarNetwork 3 :=
  StarNetwork.uniform 3 1 one_pos

/-- Exact evaluation `unitTripod.dStar = 8/3`. -/
theorem unitTripod_dStar : unitTripod.dStar = 8 / 3 := by
  rw [unitTripod.dStar_three_eq_explicit]
  simp [unitTripod, StarNetwork.uniform]
  norm_num

/-- **Obstruction 1 (Why electrical/metric laws cannot prove `D ≥ D_*`):**
the diameter functional `D_diam(a) = max_{i ≠ j} (a_i + a_j)` satisfies every law in
`TripodPriceAxioms`, yet `D_diam(1, 1, 1) = 2 < 8/3 = D_*(1, 1, 1)`. -/
def diameterPrice (S : StarNetwork 3) : ℝ :=
  max (S.arm 0 + S.arm 1) (max (S.arm 1 + S.arm 2) (S.arm 2 + S.arm 0))

theorem diameter_price_obstruction :
    TripodPriceAxioms diameterPrice ∧
    diameterPrice unitTripod = 2 ∧
    diameterPrice unitTripod < unitTripod.dStar := by
  have hax : TripodPriceAxioms diameterPrice :=
    { homog := fun S c hc => by
        unfold diameterPrice scaleStar
        dsimp only
        rw [← mul_add, ← mul_add, ← mul_add, mul_max_of_nonneg _ _ hc.le,
          mul_max_of_nonneg _ _ hc.le]
      convex := fun S₁ S₂ t ht0 ht1 => by
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        unfold diameterPrice convexComboStar
        dsimp only
        have hle1 : (1 - t) * S₁.arm 0 + t * S₂.arm 0 + ((1 - t) * S₁.arm 1 + t * S₂.arm 1) ≤
            (1 - t) * max (S₁.arm 0 + S₁.arm 1)
                (max (S₁.arm 1 + S₁.arm 2) (S₁.arm 2 + S₁.arm 0)) +
              t * max (S₂.arm 0 + S₂.arm 1)
                (max (S₂.arm 1 + S₂.arm 2) (S₂.arm 2 + S₂.arm 0)) := by
          have a1 := le_max_left (S₁.arm 0 + S₁.arm 1)
            (max (S₁.arm 1 + S₁.arm 2) (S₁.arm 2 + S₁.arm 0))
          have a2 := le_max_left (S₂.arm 0 + S₂.arm 1)
            (max (S₂.arm 1 + S₂.arm 2) (S₂.arm 2 + S₂.arm 0))
          nlinarith
        have hle2 : (1 - t) * S₁.arm 1 + t * S₂.arm 1 + ((1 - t) * S₁.arm 2 + t * S₂.arm 2) ≤
            (1 - t) * max (S₁.arm 0 + S₁.arm 1)
                (max (S₁.arm 1 + S₁.arm 2) (S₁.arm 2 + S₁.arm 0)) +
              t * max (S₂.arm 0 + S₂.arm 1)
                (max (S₂.arm 1 + S₂.arm 2) (S₂.arm 2 + S₂.arm 0)) := by
          have a1 : S₁.arm 1 + S₁.arm 2 ≤ max (S₁.arm 0 + S₁.arm 1)
              (max (S₁.arm 1 + S₁.arm 2) (S₁.arm 2 + S₁.arm 0)) :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have a2 : S₂.arm 1 + S₂.arm 2 ≤ max (S₂.arm 0 + S₂.arm 1)
              (max (S₂.arm 1 + S₂.arm 2) (S₂.arm 2 + S₂.arm 0)) :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          nlinarith
        have hle3 : (1 - t) * S₁.arm 2 + t * S₂.arm 2 + ((1 - t) * S₁.arm 0 + t * S₂.arm 0) ≤
            (1 - t) * max (S₁.arm 0 + S₁.arm 1)
                (max (S₁.arm 1 + S₁.arm 2) (S₁.arm 2 + S₁.arm 0)) +
              t * max (S₂.arm 0 + S₂.arm 1)
                (max (S₂.arm 1 + S₂.arm 2) (S₂.arm 2 + S₂.arm 0)) := by
          have a1 : S₁.arm 2 + S₁.arm 0 ≤ max (S₁.arm 0 + S₁.arm 1)
              (max (S₁.arm 1 + S₁.arm 2) (S₁.arm 2 + S₁.arm 0)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have a2 : S₂.arm 2 + S₂.arm 0 ≤ max (S₂.arm 0 + S₂.arm 1)
              (max (S₂.arm 1 + S₂.arm 2) (S₂.arm 2 + S₂.arm 0)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          nlinarith
        exact max_le hle1 (max_le hle2 hle3)
      transport := fun S i δ hδ => by
        have hpair : ∀ j l : Fin 3, j ≠ l →
            S.arm j + S.arm l ≤ (bumpArm S i δ hδ).arm j + (bumpArm S i δ hδ).arm l ∧
            (bumpArm S i δ hδ).arm j + (bumpArm S i δ hδ).arm l ≤ S.arm j + S.arm l + δ := by
          intro j l hjl
          dsimp [bumpArm]
          split_ifs with hj hl hl
          · exact absurd (hj.trans hl.symm) hjl
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
        have h01 := hpair 0 1 (by decide)
        have h12 := hpair 1 2 (by decide)
        have h20 := hpair 2 0 (by decide)
        unfold diameterPrice
        constructor
        · have := max_le_max h01.1 (max_le_max h12.1 h20.1); linarith
        · have hle : max ((bumpArm S i δ hδ).arm 0 + (bumpArm S i δ hδ).arm 1)
              (max ((bumpArm S i δ hδ).arm 1 + (bumpArm S i δ hδ).arm 2)
                ((bumpArm S i δ hδ).arm 2 + (bumpArm S i δ hδ).arm 0)) ≤
              max (S.arm 0 + S.arm 1) (max (S.arm 1 + S.arm 2) (S.arm 2 + S.arm 0)) + δ := by
            refine max_le ?_ (max_le ?_ ?_)
            · linarith [le_max_left (S.arm 0 + S.arm 1)
                (max (S.arm 1 + S.arm 2) (S.arm 2 + S.arm 0))]
            · have := le_trans (le_max_left (S.arm 1 + S.arm 2) (S.arm 2 + S.arm 0))
                (le_max_right (S.arm 0 + S.arm 1) _)
              linarith
            · have := le_trans (le_max_right (S.arm 1 + S.arm 2) (S.arm 2 + S.arm 0))
                (le_max_right (S.arm 0 + S.arm 1) _)
              linarith
          linarith
      ge_diameter := fun S i j hij => by
        unfold diameterPrice
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact le_max_left _ _
        · rw [add_comm]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        · rw [add_comm]; exact le_max_left _ _
        · exact absurd rfl hij
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
        · rw [add_comm]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact absurd rfl hij
      le_totalWeight := fun S => by
        unfold diameterPrice StarNetwork.totalWeight
        rw [Fin.sum_univ_three]
        exact max_le (by linarith [S.arm_pos 2])
          (max_le (by linarith [S.arm_pos 0]) (by linarith [S.arm_pos 1])) }
  have hval : diameterPrice unitTripod = 2 := by
    unfold diameterPrice unitTripod StarNetwork.uniform
    norm_num
  refine ⟨hax, hval, ?_⟩
  rw [hval, unitTripod_dStar]
  norm_num

/-- **Obstruction 2 (Chosen flat pricing candidate `D = W`):**
checks the candidate functional `D_flat(a) = W(a) = ∑ a_i` (modeled as flat pricing, not derived
from a Euclidean spectral model): it satisfies `TripodPriceAxioms` and `D_* < W` with
`W(a) - D_*(a) = R_eff(a)` everywhere. -/
theorem flat_price_not_resistance :
    TripodPriceAxioms (fun S : StarNetwork 3 => S.totalWeight) ∧
    (∀ S : StarNetwork 3, S.dStar < S.totalWeight ∧
      S.totalWeight - S.dStar = S.effResistance) := by
  have hax : TripodPriceAxioms (fun S : StarNetwork 3 => S.totalWeight) :=
    { homog := fun S c hc => (scaleStar_homog S hc).1
      convex := fun S₁ S₂ t ht0 ht1 => by
        unfold StarNetwork.totalWeight convexComboStar
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      transport := fun S i δ hδ => by
        rw [bumpArm_totalWeight S i hδ]
        exact ⟨by linarith, by linarith⟩
      ge_diameter := fun S i j hij => by
        unfold StarNetwork.totalWeight
        rw [Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp_all <;>
          linarith [S.arm_pos 0, S.arm_pos 1, S.arm_pos 2]
      le_totalWeight := fun _ => le_rfl }
  refine ⟨hax, fun S => ?_⟩
  unfold StarNetwork.dStar
  exact ⟨by linarith [S.effResistance_pos (by omega)], by ring⟩

/-- Weight vector `(1, 1, 2/3)` for Obstruction 3. -/
private def interiorCoeff : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2 / 3

/-- **Obstruction 3 (Interior contact at `(1, 1, 1)` does NOT propagate from `TripodPriceAxioms` + `D ≥ D_*`):**
`D_int(a) = max(D_*(a), a_0 + a_1 + (2/3) a_2)` satisfies `TripodPriceAxioms`, `D_* ≤ D_int`,
and exact interior contact at `(1, 1, 1)`, yet breaks contact at `(2, 2, 1)` with defect `1/6 > 0`. -/
def interiorContactObstruction (S : StarNetwork 3) : ℝ :=
  max S.dStar (∑ i : Fin 3, interiorCoeff i * S.arm i)

/-- The asymmetric star `(2, 2, 1)`. -/
def star221 : StarNetwork 3 where
  arm
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
  arm_pos := fun i => by fin_cases i <;> norm_num

theorem interior_contact_propagation_obstruction :
    TripodPriceAxioms interiorContactObstruction ∧
    (∀ S : StarNetwork 3, S.dStar ≤ interiorContactObstruction S) ∧
    interiorContactObstruction unitTripod = unitTripod.dStar ∧
    interiorContactObstruction star221 - star221.dStar = 1 / 6 := by
  have hc0 : ∀ i : Fin 3, 0 ≤ interiorCoeff i := fun i => by fin_cases i <;> norm_num [interiorCoeff]
  have hc1 : ∀ i : Fin 3, interiorCoeff i ≤ 1 := fun i => by fin_cases i <;> norm_num [interiorCoeff]
  have hax := max_linear_tripodPriceAxioms dStar_satisfies_tripodPriceAxioms _ hc0 hc1
  have hunit_lin : (∑ i : Fin 3, interiorCoeff i * unitTripod.arm i) = 8 / 3 := by
    rw [Fin.sum_univ_three]
    simp [interiorCoeff, unitTripod, StarNetwork.uniform]
    norm_num
  have h221_dStar : star221.dStar = 9 / 2 := by
    rw [star221.dStar_three_eq_explicit]
    simp [star221]
    norm_num
  have h221_lin : (∑ i : Fin 3, interiorCoeff i * star221.arm i) = 14 / 3 := by
    rw [Fin.sum_univ_three]
    simp [interiorCoeff, star221]
    norm_num
  refine ⟨hax, fun S => le_max_left _ _, ?_, ?_⟩
  · unfold interiorContactObstruction
    rw [hunit_lin, unitTripod_dStar, max_self]
  · unfold interiorContactObstruction
    rw [h221_dStar, h221_lin]
    norm_num

/-- **Obstruction 4 (Tail contact on `{(1, 1, b) | b ≥ 3}` does NOT propagate to `(1, 1, 1)`):**
the chosen formula `D_inf(a) = max(D_*(a), (9/10) (a_0 + a_1 + a_2))` is permutation-symmetric by
inspection (a property of the chosen definition, not asserted in the theorem statement below);
`infinity_contact_propagation_obstruction` proves that it satisfies `TripodPriceAxioms`,
`D_* ≤ D_inf`, and exact contact on the tail `{(1, 1, b) | b ≥ 3}`, yet has gap `1/30` at the
unit tripod `(1, 1, 1)`. -/
def infinityContactObstruction (S : StarNetwork 3) : ℝ :=
  max S.dStar (∑ i : Fin 3, (9 / 10 : ℝ) * S.arm i)

/-- The ray star `(1, 1, b)` for `b > 0` (OpenAI `boundary.tex` line 200). -/
def star11b (b : ℝ) (hb : 0 < b) : StarNetwork 3 where
  arm
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => b
  arm_pos
    | ⟨0, _⟩ => by norm_num
    | ⟨1, _⟩ => by norm_num
    | ⟨2, _⟩ => hb

theorem infinity_contact_propagation_obstruction :
    TripodPriceAxioms infinityContactObstruction ∧
    (∀ S : StarNetwork 3, S.dStar ≤ infinityContactObstruction S) ∧
    (∀ (b : ℝ) (hb3 : 3 ≤ b),
      infinityContactObstruction (star11b b (by linarith)) =
        (star11b b (by linarith)).dStar) ∧
    infinityContactObstruction unitTripod - unitTripod.dStar = 1 / 30 := by
  have hc0 : ∀ _i : Fin 3, (0 : ℝ) ≤ 9 / 10 := fun _ => by norm_num
  have hc1 : ∀ _i : Fin 3, (9 / 10 : ℝ) ≤ 1 := fun _ => by norm_num
  have hax := max_linear_tripodPriceAxioms dStar_satisfies_tripodPriceAxioms
    (fun _ => 9 / 10) hc0 hc1
  refine ⟨hax, fun S => le_max_left _ _, ?_, ?_⟩
  · intro b hb3
    have hb : 0 < b := by linarith
    have h2b1 : 0 < 2 * b + 1 := by linarith
    have hdStar : (star11b b hb).dStar = b + 3 / 2 + 1 / (4 * b + 2) := by
      rw [(star11b b hb).dStar_three_eq_explicit]
      change 1 + 1 + b - 1 * 1 * b / (1 * 1 + 1 * b + b * 1) = b + 3 / 2 + 1 / (4 * b + 2)
      have h4b2 : 4 * b + 2 ≠ 0 := by linarith
      field_simp [h2b1.ne', h4b2]
      ring
    have hlin : (∑ i : Fin 3, (9 / 10 : ℝ) * (star11b b hb).arm i) = 9 / 10 * (2 + b) := by
      rw [Fin.sum_univ_three]
      change (9 / 10 : ℝ) * 1 + (9 / 10 : ℝ) * 1 + (9 / 10 : ℝ) * b = 9 / 10 * (2 + b)
      ring
    unfold infinityContactObstruction
    rw [hdStar, hlin]
    apply max_eq_left
    have hpos : 0 < 1 / (4 * b + 2) := by positivity
    linarith
  · have hunit_lin : (∑ i : Fin 3, (9 / 10 : ℝ) * unitTripod.arm i) = 27 / 10 := by
      rw [Fin.sum_univ_three]
      simp [unitTripod, StarNetwork.uniform]
      norm_num
    unfold infinityContactObstruction
    rw [hunit_lin, unitTripod_dStar]
    norm_num

end ElectricalObstructions

end
end Unification.TripodElectrical
