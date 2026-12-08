import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 9: Standard Downstream Unifications (Kaluza–Klein & String Compactification)

Formalises the baseline "few extra dimensions embedded in spacetime" unification paradigm
in its strongest published forms:

- **Theodor Kaluza (1921)**, *"Zum Unitätsproblem der Physik"*, *Sitzungsberichte der
  Preußischen Akademie der Wissenschaften*, 966–972.
- **Oskar Klein (1926)**, *"Quantentheorie und fünfdimensionale Relativitätstheorie"*,
  *Zeitschrift für Physik* 37, 895–906.
- **Philip Candelas, Gary T. Horowitz, Andrew Strominger, and Edward Witten (1985)**,
  *"Vacuum configurations for superstrings"*, *Nuclear Physics B* 258, 46–74.

## Core commitments (entered as structure fields, never global postulates)
1. **Arena (`CompactifiedSpacetime`):** A higher-dimensional Lorentzian spacetime manifold
   `M_{macroDim} × K_{compactDim}` of finite total dimension `D = macroDim + compactDim`
   (`4 + 1 = 5` in Kaluza–Klein on `S¹`; `4 + 6 = 10` in superstring theory on a
   Calabi–Yau 3-fold `K₆`) with compactification radius `R_c > 0`.
2. **Low-energy decoupling (`kkMass`):** Quantised internal momentum yields a Kaluza–Klein
   mass tower `m_n = n / R_c` (`n : ℕ`), decoupling excited modes at energies `E < 1 / R_c`.
3. **Parameter formulas (`kkCharge`, `chiralGenerations`):** Algebraic parameter formulas
   `(n : ℝ) * q₀` and `Int.natAbs C.eulerChar / 2`, named after the published `U(1)` KK charge
   and Calabi–Yau generation formulas (Klein 1926; Candelas et al. 1985); no compact `S¹`,
   gauge bundle, or Calabi–Yau manifold geometry is formalised here.

## Summary of proved results
- **Algebraic KK tower decoupling:**
  - `kk_mass_gap_and_decoupling`: under the algebraic mass-tower definition `m_n = n / R_c`,
    `m_0 = 0`, `1 / R_c ≤ m_n` for all `n ≥ 1`, and probe energy `E < 1 / R_c` implies
    `E < m_n`.
- **Illustrative parameter records (DEFINITION / ILLUSTRATION, not derived physics):**
  - `kaluzaKlein5D` (`4 + 1 = 5`), `superstringCY10D` (`4 + 6 = 10`, `eulerChar = -6`),
    `kkCharge`, and `chiralGenerations` (`|eulerChar| / 2`) are parameter records and formulas;
    no compact Riemannian circle `S¹`, gauge bundle, or Calabi–Yau manifold geometry is
    formalised here.
- **Bridge to Nine-Fourths:**
  - `bridge_4d_gravity_meets_jacobson`: for any `CompactifiedSpacetime` with `3 ≤ C.macroDim`
    (in particular `macroDim = 4`), a `Jacobson.SpacetimeHorizonField M C.macroDim` satisfies
    `Jacobson.clausius_iff_einstein_standard`.
- **Separating theorems:**
  - `downstream_finite_dim_vs_infinite_whole`: every `CompactifiedSpacetime` has finite
    `C.totalDim : ℕ`, strictly less than `InfiniteWhole.borderRank InfiniteWhole.infMatMulLaw = ⊤`.
  - `compactification_landscape_multiplicity`: for every `g : ℕ` and `R > 0`, there is a
    `CompactifiedSpacetime` record with `macroDim = 4`, `compactDim = 6`, `totalDim = 10`,
    and `chiralGenerations = g` (an arithmetic multiplicity of the integer `eulerChar` field,
    not a construction of Calabi–Yau 3-folds).
-/

namespace Unification.Rivals.DownstreamUnifications

open Unification
open Unification.Landauer
open Unification.TripodRecord

noncomputable section

/-- DEFINITION (parameter record): dimension, radius, and integer Euler-characteristic fields
for a downstream extra-dimensional model (named after Kaluza 1921; Klein 1926; Candelas,
Horowitz, Strominger & Witten 1985). No Lorentzian or Riemannian manifold geometry is
formalised here. -/
structure CompactifiedSpacetime where
  /-- Number of macroscopic dimensions (e.g. `4`). -/
  macroDim : ℕ
  /-- Number of extra compactified dimensions (e.g. `1` or `6`). -/
  compactDim : ℕ
  /-- Positive radius parameter `R_c > 0`. -/
  radius : ℝ
  /-- Positivity of the radius parameter. -/
  hRadius : 0 < radius
  /-- Integer parameter `eulerChar` (used in `chiralGenerations`). -/
  eulerChar : ℤ

/-- DEFINITION: total dimension parameter `D = macroDim + compactDim`. -/
def CompactifiedSpacetime.totalDim (C : CompactifiedSpacetime) : ℕ :=
  C.macroDim + C.compactDim

/-- DEFINITION (parameter formula): `m_n = n / R_c` (named after the Kaluza–Klein mass tower,
Klein 1926). -/
def CompactifiedSpacetime.kkMass (C : CompactifiedSpacetime) (n : ℕ) : ℝ :=
  (n : ℝ) / C.radius

/-- DEFINITION (parameter formula): integer-multiple formula `(n : ℝ) * q₀`, named after the
`U(1)` charge quantization formula of Klein (1926). No compact circle `S¹` or gauge bundle is
formalised here. -/
def kkCharge (q₀ : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) * q₀

/-- DEFINITION (parameter formula): integer arithmetic formula `Int.natAbs C.eulerChar / 2`,
named after the `|χ(K₆)| / 2` formula of Candelas, Horowitz, Strominger & Witten (1985). No
Calabi–Yau manifold geometry is formalised here. -/
def CompactifiedSpacetime.chiralGenerations (C : CompactifiedSpacetime) : ℕ :=
  Int.natAbs C.eulerChar / 2

/-- ILLUSTRATION (parameter record): `CompactifiedSpacetime` with `macroDim = 4`,
`compactDim = 1`, `eulerChar = 0`. -/
def kaluzaKlein5D (R : ℝ) (hR : 0 < R) : CompactifiedSpacetime where
  macroDim := 4
  compactDim := 1
  radius := R
  hRadius := hR
  eulerChar := 0

/-- ILLUSTRATION (parameter record): `CompactifiedSpacetime` with `macroDim = 4`,
`compactDim = 6`, `eulerChar = -6` (so `chiralGenerations = 3` by arithmetic). -/
def superstringCY10D (R : ℝ) (hR : 0 < R) : CompactifiedSpacetime where
  macroDim := 4
  compactDim := 6
  radius := R
  hRadius := hR
  eulerChar := -6

/-! ## Section 1: What Downstream Unifications Derive (Steelman) -/

/-- **Kaluza–Klein mass gap and low-energy 4D decoupling (`kk_mass_gap_and_decoupling`):**
The zero mode is massless (`m_0 = 0`), every excited mode `n ≥ 1` has mass at least
`1 / R_c > 0`, and at any probe energy `E < 1 / R_c` every excited mode `n ≥ 1` is
kinematically inaccessible (`E < m_n`). -/
theorem kk_mass_gap_and_decoupling (C : CompactifiedSpacetime) :
    C.kkMass 0 = 0 ∧
    0 < 1 / C.radius ∧
    (∀ n : ℕ, 1 ≤ n → 1 / C.radius ≤ C.kkMass n) ∧
    (∀ E : ℝ, E < 1 / C.radius → ∀ n : ℕ, 1 ≤ n → E < C.kkMass n) := by
  have h1pos : 0 < 1 / C.radius := one_div_pos.mpr C.hRadius
  have hgap : ∀ n : ℕ, 1 ≤ n → 1 / C.radius ≤ C.kkMass n := by
    intro n hn
    unfold CompactifiedSpacetime.kkMass
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right hn1 C.hRadius.le
  refine ⟨by simp [CompactifiedSpacetime.kkMass], h1pos, hgap, ?_⟩
  intro E hE n hn
  exact lt_of_lt_of_le hE (hgap n hn)

/-! ## Section 2: Bridge to Nine-Fourths -/

/-- **Bridge (`bridge_4d_gravity_meets_jacobson`):**
For any `CompactifiedSpacetime C` with `3 ≤ C.macroDim` (in particular `macroDim = 4`) and
any `Jacobson.SpacetimeHorizonField M C.macroDim`, local null-horizon Clausius balance is
equivalent to Einstein's field equation with `G_N = 1 / (4 ħ η)` via
`Jacobson.clausius_iff_einstein_standard`. -/
theorem bridge_4d_gravity_meets_jacobson (C : CompactifiedSpacetime) (hd : 3 ≤ C.macroDim)
    {M : Type} (F : Jacobson.SpacetimeHorizonField M C.macroDim) :
    (∀ x : M, ∀ k : Fin C.macroDim → ℝ, Jacobson.IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) ↔
      (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * Jacobson.minkowskiTrace (F.R x)) •
            Jacobson.minkowskiMatrix C.macroDim +
          Λ • Jacobson.minkowskiMatrix C.macroDim =
          (8 * Real.pi * Jacobson.newtonG F.ħ F.η) • F.T x) :=
  Jacobson.clausius_iff_einstein_standard hd F

/-! ## Section 3: Separating Theorems -/

/-- **Separating Theorem 1 (Finite total dimension vs. infinite separated border rank):**
Every `CompactifiedSpacetime` has finite total dimension `C.totalDim : ℕ`, strictly less
than `InfiniteWhole.borderRank InfiniteWhole.infMatMulLaw = ⊤` in `ℕ∞`. -/
theorem downstream_finite_dim_vs_infinite_whole (C : CompactifiedSpacetime) :
    (C.totalDim : ℕ∞) < InfiniteWhole.borderRank InfiniteWhole.infMatMulLaw := by
  rw [InfiniteWhole.infMatMulLaw_borderRank_eq_top]
  exact WithTop.coe_lt_top C.totalDim

/-- **Separating Theorem 2 (Arithmetic multiplicity of `chiralGenerations` in `CompactifiedSpacetime`):**
For every `g : ℕ` and every radius `R > 0`, choosing `eulerChar := -(2 * g)` produces a
`CompactifiedSpacetime` record with `macroDim = 4`, `compactDim = 6`, `totalDim = 10`,
and `chiralGenerations = g`. (This is an arithmetic property of the integer `eulerChar`
field; no Calabi–Yau 3-fold geometry is formalised here.) -/
theorem compactification_landscape_multiplicity (g : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ C : CompactifiedSpacetime,
      C.macroDim = 4 ∧ C.compactDim = 6 ∧ C.totalDim = 10 ∧
      C.radius = R ∧ C.chiralGenerations = g := by
  refine ⟨{
    macroDim := 4
    compactDim := 6
    radius := R
    hRadius := hR
    eulerChar := -(2 * (g : ℤ))
  }, rfl, rfl, rfl, rfl, ?_⟩
  unfold CompactifiedSpacetime.chiralGenerations
  have h1 : Int.natAbs (-(2 * (g : ℤ))) = 2 * g := by
    rw [Int.natAbs_neg, Int.natAbs_mul]
    simp
  rw [h1]
  omega

/-- Instantiated ontology profile for Standard Downstream Unifications (Kaluza–Klein & String
Compactification). -/
def profile : OntologyProfile where
  name := "Downstream Unifications (Kaluza–Klein & String Compactification)"
  citation := "Kaluza (1921); Klein (1926); Candelas, Horowitz, Strominger & Witten (1985)"
  arena := .spacetimeEmbedded
  upstreamOfSpacetime := false
  dynamics := .classicalFieldPDE
  spacetimeOrigin := .primitiveBackgroundSpacetime
  derivesTimeArrowFromRecords := false
  recordMechanism := .classicalFieldsNoMeasurement
  derivesLandauerRecordCost := false
  pins := [.gaugeGroupsAndCharges]

end

end Unification.Rivals.DownstreamUnifications
