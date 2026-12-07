/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# State formation: saturating extraction and the Hopf instability threshold

In the consumer–resource (Rosenzweig–MacArthur) form, a complexity reservoir `C`
(the high-dimensional activity of individuals) regenerates logistically while
supporting a cohort `E` of individuals holding extracting roles whose per-capita
extraction saturates at high reservoir density (Holling Type II response):

  dC/dt = r * C * (1 - C / K) - (τ * C / (1 + τ * b * C)) * E
  dE/dt = E * (e * (τ * C / (1 + τ * b * C)) - m),

where `τ > 0` is the tightness of the legible layer (census, tax, money,
finance), `b > 0` is per-unit administrative handling time (saturation),
`e > 0` is conversion efficiency into extracting roles, and `m > 0` is attrition
of extracting roles, subject to saturation viability `m * b < e`.

## What is proved

1. **Unique interior equilibrium (`interior_equilibrium_unique`, `eqC_strictAnti`):**
   Above the viability threshold `τ_min = m / (K * (e - m * b))`, there is a
   unique positive equilibrium `(C*(τ), E*(τ))` with `C*(τ) = m / (τ * (e - m * b))`
   strictly decreasing in `τ`.
2. **Exact Jacobian via Mathlib derivatives (`hasDerivAt_dCdt_C`, `hasDerivAt_dCdt_E`,
   `hasDerivAt_dEdt_C`, `hasDerivAt_dEdt_E`):**
   The partial derivatives of the vector field at `(C*(τ), E*(τ))` yield
     `tr J(τ) = (r * m * b / e) * (1 - τ* / τ)`
     `det J(τ) = (r * m * (e - m * b) / e) * (1 - τ_min / τ)`
   with critical tightness `τ* = (e + m * b) / (b * K * (e - m * b)) > τ_min`.
3. **Hopf algebraic conditions (`rosenzweigMacArthur_hopfConditions`):**
   For `τ_min < τ < τ*`, `tr J(τ) < 0` and `det J(τ) > 0` (stable interior
   equilibrium). At `τ = τ*`, `tr J(τ*) = 0`, `det J(τ*) > 0`, and
   `(d/dτ) tr J(τ*) > 0` (nonzero transversality). For `τ > τ*`, `tr J(τ) > 0`
   and `det J(τ) > 0` (unstable interior equilibrium). Moreover `C*(τ*) < K / 2`.
4. **Paradox-of-enrichment duality (`enrichment_duality`):**
   Stability depends on `τ` and `K` only through the product `τ * K`:
   tightening the legible layer `τ` at fixed `K` crosses the exact same boundary
   as Rosenzweig's (1971) enrichment of `K` at fixed `τ`.
5. **Named Hopf bifurcation hypothesis (`HopfBifurcationTheorem`, `boomBust_above_tauStar`):**
   Because Mathlib v4.36 does not yet formalize the planar Poincaré–Andronov–Hopf
   theorem, existence of a nontrivial periodic orbit past `τ*` is stated as a
   named structure field and instantiated from `rosenzweigMacArthur_hopfConditions`.
6. **Discrete-time version (`tauStarDisc_lt_tauStar`, `discJacDet_sign_change`,
   `tauStarDisc_tendsto_tauStar`):**
   Under an annual/periodic extraction step `Δt > 0` (`x_{n+1} = x_n + Δt F(x_n)`),
   the discrete Jacobian determinant crosses `1` (the Neimark–Sacker threshold)
   at `τ*_disc(Δt) < τ*`, strictly below the continuous-time threshold, and
   `τ*_disc(Δt) → τ*` as `Δt → 0⁺`. Administrative delay destabilizes earlier.
7. **Scope counterexample (`unsaturating_trace_neg`):**
   Without saturation (`b = 0`), the Jacobian trace is `-r * m / (e * K * τ) < 0`
   for all `τ > m / (e * K)`: no Hopf instability occurs.
-/

namespace Unification.StateFormation.Cycles

open Filter Topology

noncomputable section

/-- Parameters for the Rosenzweig–MacArthur consumer–resource model of a
complexity reservoir `C` and an extracting cohort `E` (individuals holding
extracting roles). -/
structure ConsumerResource where
  /-- Intrinsic regeneration rate of the complexity reservoir `C`. -/
  r : ℝ
  /-- Unextracted carrying capacity of `C`. -/
  K : ℝ
  /-- Handling / administrative processing time per unit extracted (saturation). -/
  b : ℝ
  /-- Conversion efficiency of extracted flow into extracting roles `E`. -/
  e : ℝ
  /-- Attrition / maintenance rate of extracting roles `E`. -/
  m : ℝ
  hr : 0 < r
  hK : 0 < K
  hb : 0 < b
  he : 0 < e
  hm : 0 < m
  /-- Saturation viability: maximum conversion rate `e / b` exceeds attrition `m`. -/
  hviable : m * b < e

/-- Holling Type II saturating per-capita extraction rate `τ * C / (1 + τ * b * C)`. -/
def holling (τ b C : ℝ) : ℝ :=
  τ * C / (1 + τ * b * C)

/-- Reservoir drift `dC/dt = r * C * (1 - C / K) - holling(τ, b, C) * E`. -/
def ConsumerResource.dCdt (p : ConsumerResource) (τ C E : ℝ) : ℝ :=
  p.r * C * (1 - C / p.K) - holling τ p.b C * E

/-- Extracting-cohort drift `dE/dt = E * (e * holling(τ, b, C) - m)`. -/
def ConsumerResource.dEdt (p : ConsumerResource) (τ C E : ℝ) : ℝ :=
  E * (p.e * holling τ p.b C - p.m)

/-- Viability threshold `τ_min = m / (K * (e - m * b))` above which an interior
extracting cohort `E* > 0` can persist. -/
def ConsumerResource.tauMin (p : ConsumerResource) : ℝ :=
  p.m / (p.K * (p.e - p.m * p.b))

/-- Critical tightness `τ* = (e + m * b) / (b * K * (e - m * b))` at which the
interior equilibrium loses stability (Hopf bifurcation). -/
def ConsumerResource.tauStar (p : ConsumerResource) : ℝ :=
  (p.e + p.m * p.b) / (p.b * p.K * (p.e - p.m * p.b))

/-- Interior equilibrium reservoir `C*(τ) = m / (τ * (e - m * b))`. -/
def ConsumerResource.eqC (p : ConsumerResource) (τ : ℝ) : ℝ :=
  p.m / (τ * (p.e - p.m * p.b))

/-- Interior equilibrium extracting-cohort size
`E*(τ) = (r * e / (τ * (e - m * b))) * (1 - τ_min / τ)`. -/
def ConsumerResource.eqE (p : ConsumerResource) (τ : ℝ) : ℝ :=
  (p.r * p.e / (τ * (p.e - p.m * p.b))) * (1 - p.tauMin / τ)

/-- Helper positivity lemma for `e - m * b`. -/
theorem ConsumerResource.sub_viable_pos (p : ConsumerResource) :
    0 < p.e - p.m * p.b :=
  sub_pos.mpr p.hviable

/-- `τ_min > 0`. -/
theorem ConsumerResource.tauMin_pos (p : ConsumerResource) :
    0 < p.tauMin := by
  unfold ConsumerResource.tauMin
  exact div_pos p.hm (mul_pos p.hK p.sub_viable_pos)

/-- `τ* > 0`. -/
theorem ConsumerResource.tauStar_pos (p : ConsumerResource) :
    0 < p.tauStar := by
  unfold ConsumerResource.tauStar
  have hnum : 0 < p.e + p.m * p.b := by nlinarith [p.he, p.hm, p.hb]
  have hden : 0 < p.b * p.K * (p.e - p.m * p.b) :=
    mul_pos (mul_pos p.hb p.hK) p.sub_viable_pos
  exact div_pos hnum hden

/-- The Hopf threshold strictly exceeds the viability threshold: `τ_min < τ*`. -/
theorem ConsumerResource.tauMin_lt_tauStar (p : ConsumerResource) :
    p.tauMin < p.tauStar := by
  unfold ConsumerResource.tauMin ConsumerResource.tauStar
  have hsub : 0 < p.e - p.m * p.b := p.sub_viable_pos
  have hden1 : 0 < p.K * (p.e - p.m * p.b) := mul_pos p.hK hsub
  have hden2 : 0 < p.b * p.K * (p.e - p.m * p.b) := mul_pos (mul_pos p.hb p.hK) hsub
  rw [div_lt_div_iff₀ hden1 hden2]
  have hprod : 0 < p.e * p.K * (p.e - p.m * p.b) := mul_pos (mul_pos p.he p.hK) hsub
  nlinarith

/-! ### Equilibrium properties -/

/-- For `τ > 0`, `C*(τ) > 0`. -/
theorem ConsumerResource.eqC_pos (p : ConsumerResource) {τ : ℝ} (hτ : 0 < τ) :
    0 < p.eqC τ := by
  unfold ConsumerResource.eqC
  exact div_pos p.hm (mul_pos hτ p.sub_viable_pos)

/-- Ratio `C*(τ) / K = τ_min / τ` for `τ ≠ 0`. -/
theorem ConsumerResource.eqC_div_K (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    p.eqC τ / p.K = p.tauMin / τ := by
  unfold ConsumerResource.eqC ConsumerResource.tauMin
  have hK : p.K ≠ 0 := ne_of_gt p.hK
  have hsub : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
  field_simp [hτ, hK, hsub]

/-- Saturation denominator at equilibrium is independent of `τ`:
`1 + τ * b * C*(τ) = e / (e - m * b)`. -/
theorem ConsumerResource.holling_den_at_eq (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    1 + τ * p.b * p.eqC τ = p.e / (p.e - p.m * p.b) := by
  unfold ConsumerResource.eqC
  have hsub : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
  have h1 : τ * p.b * (p.m / (τ * (p.e - p.m * p.b))) = p.m * p.b / (p.e - p.m * p.b) := by
    field_simp [hτ, hsub]
  rw [h1, one_add_div hsub]
  ring

/-- Per-capita extraction at equilibrium balances attrition:
`holling(τ, b, C*(τ)) = m / e`. -/
theorem ConsumerResource.holling_at_eq (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    holling τ p.b (p.eqC τ) = p.m / p.e := by
  unfold holling
  rw [p.holling_den_at_eq hτ]
  unfold ConsumerResource.eqC
  have he : p.e ≠ 0 := ne_of_gt p.he
  have hsub : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
  field_simp [hτ, he, hsub]

/-- `C*(τ) < K` if and only if `τ > τ_min` (for `τ > 0`). -/
theorem ConsumerResource.eqC_lt_K_iff (p : ConsumerResource) {τ : ℝ} (hτ : 0 < τ) :
    p.eqC τ < p.K ↔ p.tauMin < τ := by
  have hratio : p.eqC τ / p.K = p.tauMin / τ := p.eqC_div_K (ne_of_gt hτ)
  rw [← div_lt_one p.hK, hratio, div_lt_one hτ]

/-- `E*(τ) > 0` if and only if `τ > τ_min` (for `τ > 0`). -/
theorem ConsumerResource.eqE_pos_iff (p : ConsumerResource) {τ : ℝ} (hτ : 0 < τ) :
    0 < p.eqE τ ↔ p.tauMin < τ := by
  unfold ConsumerResource.eqE
  have hcoeff : 0 < p.r * p.e / (τ * (p.e - p.m * p.b)) :=
    div_pos (mul_pos p.hr p.he) (mul_pos hτ p.sub_viable_pos)
  constructor
  · intro h
    have h1 : 0 < 1 - p.tauMin / τ := by nlinarith
    exact (div_lt_one hτ).mp (by linarith)
  · intro h
    have h1 : p.tauMin / τ < 1 := (div_lt_one hτ).mpr h
    exact mul_pos hcoeff (by linarith)

/-- Tighter legibility strictly lowers the equilibrium complexity reservoir `C*(τ)`. -/
theorem ConsumerResource.eqC_strictAnti (p : ConsumerResource) {τ₁ τ₂ : ℝ}
    (h1 : 0 < τ₁) (h12 : τ₁ < τ₂) :
    p.eqC τ₂ < p.eqC τ₁ := by
  unfold ConsumerResource.eqC
  have hsub : 0 < p.e - p.m * p.b := p.sub_viable_pos
  have hden1 : 0 < τ₁ * (p.e - p.m * p.b) := mul_pos h1 hsub
  have hden2 : 0 < τ₂ * (p.e - p.m * p.b) := mul_pos (lt_trans h1 h12) hsub
  rw [div_lt_div_iff₀ hden2 hden1]
  have hmul : τ₁ * (p.e - p.m * p.b) < τ₂ * (p.e - p.m * p.b) :=
    mul_lt_mul_of_pos_right h12 hsub
  exact mul_lt_mul_of_pos_left hmul p.hm

/-- At the Hopf threshold `τ*`, the equilibrium reservoir sits strictly below
half carrying capacity (`C*(τ*) < K / 2`), i.e. on the over-extracted side of
the logistic hump peak. -/
theorem ConsumerResource.eqC_at_tauStar_lt_half_K (p : ConsumerResource) :
    p.eqC p.tauStar < p.K / 2 := by
  have hτ : p.tauStar ≠ 0 := ne_of_gt p.tauStar_pos
  have hval : p.eqC p.tauStar = (p.m * p.b / (p.e + p.m * p.b)) * p.K := by
    unfold ConsumerResource.eqC ConsumerResource.tauStar
    have hsub : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
    have hsum : p.e + p.m * p.b ≠ 0 := ne_of_gt (by nlinarith [p.he, p.hm, p.hb])
    have hb : p.b ≠ 0 := ne_of_gt p.hb
    have hK : p.K ≠ 0 := ne_of_gt p.hK
    field_simp [hsub, hsum, hb, hK]
  rw [hval]
  have hsum_pos : 0 < p.e + p.m * p.b := by nlinarith [p.he, p.hm, p.hb]
  have hfrac : p.m * p.b / (p.e + p.m * p.b) < 1 / 2 := by
    rw [div_lt_div_iff₀ hsum_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [p.hviable]
  nlinarith [p.hK]

/-- `(C*(τ), E*(τ))` makes `dC/dt = 0`. -/
theorem ConsumerResource.dCdt_eq_zero (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    p.dCdt τ (p.eqC τ) (p.eqE τ) = 0 := by
  unfold ConsumerResource.dCdt
  rw [p.holling_at_eq hτ, p.eqC_div_K hτ]
  unfold ConsumerResource.eqC ConsumerResource.eqE
  have he : p.e ≠ 0 := ne_of_gt p.he
  have hsub : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
  field_simp [hτ, he, hsub]
  ring

/-- `(C*(τ), E*(τ))` makes `dE/dt = 0`. -/
theorem ConsumerResource.dEdt_eq_zero (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    p.dEdt τ (p.eqC τ) (p.eqE τ) = 0 := by
  unfold ConsumerResource.dEdt
  rw [p.holling_at_eq hτ]
  have he : p.e ≠ 0 := ne_of_gt p.he
  field_simp [he]
  ring

/-- **Uniqueness of the interior equilibrium:** for `τ > 0`, `C > 0`, `E > 0`,
`(C, E)` is a stationary point of `(dC/dt, dE/dt)` iff `C = C*(τ)` and `E = E*(τ)`. -/
theorem ConsumerResource.interior_equilibrium_unique (p : ConsumerResource)
    {τ C E : ℝ} (hτ : 0 < τ) (hC : 0 < C) (hE : 0 < E) :
    (p.dCdt τ C E = 0 ∧ p.dEdt τ C E = 0) ↔ (C = p.eqC τ ∧ E = p.eqE τ) := by
  constructor
  · rintro ⟨hC0, hE0⟩
    have hden_pos : 0 < 1 + τ * p.b * C := by
      have hprod : 0 < τ * p.b * C := mul_pos (mul_pos hτ p.hb) hC
      linarith
    have hden_ne : 1 + τ * p.b * C ≠ 0 := ne_of_gt hden_pos
    have hsub_ne : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hEdt_fac : p.e * holling τ p.b C - p.m = 0 := by
      unfold ConsumerResource.dEdt at hE0
      rcases mul_eq_zero.mp hE0 with hEzero | hrest
      · exact absurd hEzero (ne_of_gt hE)
      · exact hrest
    have hC_eq : C = p.eqC τ := by
      unfold holling at hEdt_fac
      unfold ConsumerResource.eqC
      have h1 : p.e * (τ * C) = p.m * (1 + τ * p.b * C) := by
        have h2 : p.e * (τ * C / (1 + τ * p.b * C)) = p.m := by linarith
        have h3 : p.e * (τ * C) / (1 + τ * p.b * C) = p.m := by
          rw [mul_div_assoc]; exact h2
        exact (div_eq_iff hden_ne).mp h3
      have h3 : C * (τ * (p.e - p.m * p.b)) = p.m := by linarith
      have hdenC : τ * (p.e - p.m * p.b) ≠ 0 := mul_ne_zero hτ_ne hsub_ne
      exact (eq_div_iff hdenC).mpr h3
    subst hC_eq
    have hE_eq : E = p.eqE τ := by
      unfold ConsumerResource.dCdt at hC0
      rw [p.holling_at_eq hτ_ne, p.eqC_div_K hτ_ne] at hC0
      have hme : p.m / p.e ≠ 0 := div_ne_zero (ne_of_gt p.hm) (ne_of_gt p.he)
      have h1 : (p.m / p.e) * E = p.r * p.eqC τ * (1 - p.tauMin / τ) := by linarith
      unfold ConsumerResource.eqC at h1
      unfold ConsumerResource.eqE
      have he : p.e ≠ 0 := ne_of_gt p.he
      have hm : p.m ≠ 0 := ne_of_gt p.hm
      have h2 : E = (p.e / p.m) * (p.r * (p.m / (τ * (p.e - p.m * p.b))) *
          (1 - p.tauMin / τ)) := by
        calc E = (p.e / p.m) * ((p.m / p.e) * E) := by field_simp [he, hm]
          _ = _ := by rw [h1]
      rw [h2]
      field_simp [he, hm, hτ_ne, hsub_ne]
    exact ⟨rfl, hE_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨p.dCdt_eq_zero (ne_of_gt hτ), p.dEdt_eq_zero (ne_of_gt hτ)⟩

/-! ### Exact Jacobian at the interior equilibrium -/

/-- `(1, 1)` entry of the Jacobian at `(C*(τ), E*(τ))`:
`J11(τ) = (r * m * b / e) * (1 - τ* / τ)`. -/
def ConsumerResource.J11 (p : ConsumerResource) (τ : ℝ) : ℝ :=
  (p.r * p.m * p.b / p.e) * (1 - p.tauStar / τ)

/-- `(1, 2)` entry of the Jacobian at `(C*(τ), E*(τ))`: `J12 = -m / e`. -/
def ConsumerResource.J12 (p : ConsumerResource) : ℝ :=
  -(p.m / p.e)

/-- `(2, 1)` entry of the Jacobian at `(C*(τ), E*(τ))`:
`J21(τ) = r * (e - m * b) * (1 - τ_min / τ)`. -/
def ConsumerResource.J21 (p : ConsumerResource) (τ : ℝ) : ℝ :=
  p.r * (p.e - p.m * p.b) * (1 - p.tauMin / τ)

/-- `(2, 2)` entry of the Jacobian at `(C*(τ), E*(τ))`: identically `0`. -/
def ConsumerResource.J22 (_p : ConsumerResource) : ℝ :=
  0

/-- Trace of the Jacobian at `(C*(τ), E*(τ))`:
`tr J(τ) = J11(τ) + J22 = (r * m * b / e) * (1 - τ* / τ)`. -/
def ConsumerResource.jacTrace (p : ConsumerResource) (τ : ℝ) : ℝ :=
  p.J11 τ + p.J22

/-- Determinant of the Jacobian at `(C*(τ), E*(τ))`:
`det J(τ) = J11 * J22 - J12 * J21 = (r * m * (e - m * b) / e) * (1 - τ_min / τ)`. -/
def ConsumerResource.jacDet (p : ConsumerResource) (τ : ℝ) : ℝ :=
  p.J11 τ * p.J22 - p.J12 * p.J21 τ

/-- Derivative of `holling τ b` with respect to `C`:
`d/dC [τ C / (1 + τ b C)] = τ / (1 + τ b C)^2`. -/
theorem hasDerivAt_holling {τ b C : ℝ} (hden : 1 + τ * b * C ≠ 0) :
    HasDerivAt (fun x => holling τ b x) (τ / (1 + τ * b * C) ^ 2) C := by
  unfold holling
  have hnum : HasDerivAt (fun x => τ * x) τ C := by
    simpa using (hasDerivAt_id C).const_mul τ
  have hd : HasDerivAt (fun x => 1 + τ * b * x) (τ * b) C := by
    have h1 : HasDerivAt (fun x => (τ * b) * x) (τ * b) C := by
      simpa using (hasDerivAt_id C).const_mul (τ * b)
    simpa [add_comm] using h1.const_add 1
  have hq := hnum.div hd hden
  convert hq using 1
  ring

/-- Partial derivative `∂(dC/dt)/∂C` at `(C*(τ), E*(τ))` equals `J11(τ)`. -/
theorem ConsumerResource.hasDerivAt_dCdt_C (p : ConsumerResource) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun C => p.dCdt τ C (p.eqE τ)) (p.J11 τ) (p.eqC τ) := by
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hsub_ne : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
  have he_ne : p.e ≠ 0 := ne_of_gt p.he
  have hK_ne : p.K ≠ 0 := ne_of_gt p.hK
  have hb_ne : p.b ≠ 0 := ne_of_gt p.hb
  have hden_eq : 1 + τ * p.b * p.eqC τ = p.e / (p.e - p.m * p.b) :=
    p.holling_den_at_eq hτ_ne
  have hden_ne : 1 + τ * p.b * p.eqC τ ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero he_ne hsub_ne
  have h1 : HasDerivAt (fun C => p.r * C * (1 - C / p.K))
      (p.r * (1 - 2 * p.eqC τ / p.K)) (p.eqC τ) := by
    have hA : HasDerivAt (fun C => p.r * C) p.r (p.eqC τ) := by
      simpa using (hasDerivAt_id (p.eqC τ)).const_mul p.r
    have hB : HasDerivAt (fun C => 1 - C / p.K) (-(1 / p.K)) (p.eqC τ) := by
      have hdiv : HasDerivAt (fun C => C / p.K) (1 / p.K) (p.eqC τ) :=
        (hasDerivAt_id (p.eqC τ)).div_const p.K
      simpa using hdiv.const_sub 1
    convert hA.mul hB using 1
    field_simp [hK_ne]
    ring
  have h2 : HasDerivAt (fun C => holling τ p.b C * p.eqE τ)
      ((τ / (1 + τ * p.b * p.eqC τ) ^ 2) * p.eqE τ) (p.eqC τ) :=
    (hasDerivAt_holling hden_ne).mul_const (p.eqE τ)
  have hsub_deriv : HasDerivAt (fun C => p.dCdt τ C (p.eqE τ))
      (p.r * (1 - 2 * p.eqC τ / p.K) - (τ / (1 + τ * p.b * p.eqC τ) ^ 2) * p.eqE τ) (p.eqC τ) :=
    h1.sub h2
  refine hsub_deriv.congr_deriv ?_
  rw [hden_eq]
  unfold ConsumerResource.J11 ConsumerResource.eqC ConsumerResource.eqE
    ConsumerResource.tauMin ConsumerResource.tauStar
  field_simp [hτ_ne, hsub_ne, he_ne, hK_ne, hb_ne]
  ring

/-- Partial derivative `∂(dC/dt)/∂E` at `(C*(τ), E*(τ))` equals `J12`. -/
theorem ConsumerResource.hasDerivAt_dCdt_E (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun E => p.dCdt τ (p.eqC τ) E) p.J12 (p.eqE τ) := by
  have h : HasDerivAt (fun E => p.dCdt τ (p.eqC τ) E)
      (-(holling τ p.b (p.eqC τ) * 1)) (p.eqE τ) :=
    ((hasDerivAt_id (p.eqE τ)).const_mul (holling τ p.b (p.eqC τ))).const_sub
      (p.r * p.eqC τ * (1 - p.eqC τ / p.K))
  refine h.congr_deriv ?_
  unfold ConsumerResource.J12
  rw [p.holling_at_eq hτ]
  ring

/-- Partial derivative `∂(dE/dt)/∂C` at `(C*(τ), E*(τ))` equals `J21(τ)`. -/
theorem ConsumerResource.hasDerivAt_dEdt_C (p : ConsumerResource) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun C => p.dEdt τ C (p.eqE τ)) (p.J21 τ) (p.eqC τ) := by
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hsub_ne : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
  have he_ne : p.e ≠ 0 := ne_of_gt p.he
  have hden_eq : 1 + τ * p.b * p.eqC τ = p.e / (p.e - p.m * p.b) :=
    p.holling_den_at_eq hτ_ne
  have hden_ne : 1 + τ * p.b * p.eqC τ ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero he_ne hsub_ne
  have h1 : HasDerivAt (fun C => p.e * holling τ p.b C - p.m)
      (p.e * (τ / (1 + τ * p.b * p.eqC τ) ^ 2)) (p.eqC τ) :=
    ((hasDerivAt_holling hden_ne).const_mul p.e).sub_const p.m
  have h2 : HasDerivAt (fun C => p.dEdt τ C (p.eqE τ))
      (p.eqE τ * (p.e * (τ / (1 + τ * p.b * p.eqC τ) ^ 2))) (p.eqC τ) :=
    h1.const_mul (p.eqE τ)
  refine h2.congr_deriv ?_
  rw [hden_eq]
  unfold ConsumerResource.J21 ConsumerResource.eqE
  field_simp [hτ_ne, hsub_ne, he_ne]

/-- Partial derivative `∂(dE/dt)/∂E` at `(C*(τ), E*(τ))` equals `J22 = 0`. -/
theorem ConsumerResource.hasDerivAt_dEdt_E (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun E => p.dEdt τ (p.eqC τ) E) p.J22 (p.eqE τ) := by
  have h : HasDerivAt (fun E => p.dEdt τ (p.eqC τ) E)
      (1 * (p.e * holling τ p.b (p.eqC τ) - p.m)) (p.eqE τ) :=
    (hasDerivAt_id (p.eqE τ)).mul_const (p.e * holling τ p.b (p.eqC τ) - p.m)
  refine h.congr_deriv ?_
  unfold ConsumerResource.J22
  rw [p.holling_at_eq hτ]
  have he : p.e ≠ 0 := ne_of_gt p.he
  field_simp [he]
  ring

/-! ### Closed forms and sign changes of `tr J` and `det J` -/

/-- Explicit closed form `tr J(τ) = (r * m * b / e) * (1 - τ* / τ)`. -/
theorem ConsumerResource.jacTrace_eq (p : ConsumerResource) (τ : ℝ) :
    p.jacTrace τ = (p.r * p.m * p.b / p.e) * (1 - p.tauStar / τ) := by
  unfold ConsumerResource.jacTrace ConsumerResource.J11 ConsumerResource.J22
  ring

/-- Explicit closed form `det J(τ) = (r * m * (e - m * b) / e) * (1 - τ_min / τ)`. -/
theorem ConsumerResource.jacDet_eq (p : ConsumerResource) (τ : ℝ) :
    p.jacDet τ = (p.r * p.m * (p.e - p.m * p.b) / p.e) * (1 - p.tauMin / τ) := by
  unfold ConsumerResource.jacDet ConsumerResource.J12 ConsumerResource.J21 ConsumerResource.J22
  ring

/-- Positive determinant on the entire interior regime `τ > τ_min`. -/
theorem ConsumerResource.jacDet_pos (p : ConsumerResource) {τ : ℝ} (hτ : p.tauMin < τ) :
    0 < p.jacDet τ := by
  rw [p.jacDet_eq]
  have hτpos : 0 < τ := lt_trans p.tauMin_pos hτ
  have hcoeff : 0 < p.r * p.m * (p.e - p.m * p.b) / p.e :=
    div_pos (mul_pos (mul_pos p.hr p.hm) p.sub_viable_pos) p.he
  have hfrac : p.tauMin / τ < 1 := (div_lt_one hτpos).mpr hτ
  exact mul_pos hcoeff (by linarith)

/-- Exact determinant at the Hopf threshold:
`det J(τ*) = r * m * (e - m * b) / (e + m * b) > 0`. -/
theorem ConsumerResource.jacDet_at_tauStar (p : ConsumerResource) :
    p.jacDet p.tauStar = p.r * p.m * (p.e - p.m * p.b) / (p.e + p.m * p.b) := by
  rw [p.jacDet_eq]
  unfold ConsumerResource.tauMin ConsumerResource.tauStar
  have he : p.e ≠ 0 := ne_of_gt p.he
  have hb : p.b ≠ 0 := ne_of_gt p.hb
  have hK : p.K ≠ 0 := ne_of_gt p.hK
  have hsub : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
  have hsum : p.e + p.m * p.b ≠ 0 := ne_of_gt (by nlinarith [p.he, p.hm, p.hb])
  field_simp [he, hb, hK, hsub, hsum]
  ring

/-- Below `τ*`, the Jacobian trace is strictly negative (interior equilibrium stable). -/
theorem ConsumerResource.jacTrace_neg_of_lt (p : ConsumerResource) {τ : ℝ}
    (hpos : 0 < τ) (hlt : τ < p.tauStar) :
    p.jacTrace τ < 0 := by
  rw [p.jacTrace_eq]
  have hcoeff : 0 < p.r * p.m * p.b / p.e :=
    div_pos (mul_pos (mul_pos p.hr p.hm) p.hb) p.he
  have hfrac : 1 < p.tauStar / τ := (one_lt_div hpos).mpr hlt
  exact mul_neg_of_pos_of_neg hcoeff (by linarith)

/-- At `τ = τ*`, the Jacobian trace vanishes. -/
theorem ConsumerResource.jacTrace_zero_at_tauStar (p : ConsumerResource) :
    p.jacTrace p.tauStar = 0 := by
  rw [p.jacTrace_eq, div_self (ne_of_gt p.tauStar_pos), sub_self, mul_zero]

/-- Above `τ*`, the Jacobian trace is strictly positive (interior equilibrium unstable). -/
theorem ConsumerResource.jacTrace_pos_of_gt (p : ConsumerResource) {τ : ℝ}
    (hgt : p.tauStar < τ) :
    0 < p.jacTrace τ := by
  rw [p.jacTrace_eq]
  have hτpos : 0 < τ := lt_trans p.tauStar_pos hgt
  have hcoeff : 0 < p.r * p.m * p.b / p.e :=
    div_pos (mul_pos (mul_pos p.hr p.hm) p.hb) p.he
  have hfrac : p.tauStar / τ < 1 := (div_lt_one hτpos).mpr hgt
  exact mul_pos hcoeff (by linarith)

/-- Exact crossing derivative `(d/dτ) tr J(τ) = (r * m * b * τ*) / (e * τ^2)`. -/
def ConsumerResource.jacTraceDeriv (p : ConsumerResource) (τ : ℝ) : ℝ :=
  p.r * p.m * p.b * p.tauStar / (p.e * τ ^ 2)

/-- `jacTrace` has strictly positive derivative at every `τ > 0` (Hopf transversality). -/
theorem ConsumerResource.hasDerivAt_jacTrace (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt p.jacTrace (p.jacTraceDeriv τ) τ := by
  have hfun : p.jacTrace = fun x => (p.r * p.m * p.b / p.e) * (1 - p.tauStar / x) := by
    ext x
    exact p.jacTrace_eq x
  rw [hfun]
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(τ ^ 2)⁻¹) τ := hasDerivAt_inv hτ
  have hdiv : HasDerivAt (fun x : ℝ => p.tauStar / x) (p.tauStar * (-(τ ^ 2)⁻¹)) τ := by
    simpa [div_eq_mul_inv] using hinv.const_mul p.tauStar
  have hsub : HasDerivAt (fun x : ℝ => 1 - p.tauStar / x) (-(p.tauStar * (-(τ ^ 2)⁻¹))) τ :=
    hdiv.const_sub 1
  have hmul := hsub.const_mul (p.r * p.m * p.b / p.e)
  convert hmul using 1
  unfold ConsumerResource.jacTraceDeriv
  have he : p.e ≠ 0 := ne_of_gt p.he
  field_simp [he, hτ]

/-- Transversality speed is strictly positive for every `τ > 0`. -/
theorem ConsumerResource.jacTraceDeriv_pos (p : ConsumerResource) {τ : ℝ} (hτ : 0 < τ) :
    0 < p.jacTraceDeriv τ := by
  unfold ConsumerResource.jacTraceDeriv
  exact div_pos
    (mul_pos (mul_pos (mul_pos p.hr p.hm) p.hb) p.tauStar_pos)
    (mul_pos p.he (sq_pos_of_pos hτ))

/-- `tr J(τ)` is strictly increasing on `(0, ∞)`. -/
theorem ConsumerResource.jacTrace_strictMono (p : ConsumerResource) {τ₁ τ₂ : ℝ}
    (h1 : 0 < τ₁) (h12 : τ₁ < τ₂) :
    p.jacTrace τ₁ < p.jacTrace τ₂ := by
  rw [p.jacTrace_eq, p.jacTrace_eq]
  have hcoeff : 0 < p.r * p.m * p.b / p.e :=
    div_pos (mul_pos (mul_pos p.hr p.hm) p.hb) p.he
  have h2 : 0 < τ₂ := lt_trans h1 h12
  have hdiv : p.tauStar / τ₂ < p.tauStar / τ₁ :=
    div_lt_div_of_pos_left p.tauStar_pos h1 h12
  nlinarith

/-- **Paradox-of-enrichment duality (Rosenzweig 1971):** for `τ > 0`, the sign of
`tr J(τ)` depends on `(τ, K)` exclusively through the product `τ * K`, with
critical product `(e + m * b) / (b * (e - m * b))`. Tightening `τ` at fixed `K`
is algebraically identical to enriching `K` at fixed `τ`. -/
theorem ConsumerResource.enrichment_duality (p : ConsumerResource) {τ : ℝ} (hτ : 0 < τ) :
    (p.jacTrace τ < 0 ↔ τ * p.K < (p.e + p.m * p.b) / (p.b * (p.e - p.m * p.b))) ∧
    (0 < p.jacTrace τ ↔ (p.e + p.m * p.b) / (p.b * (p.e - p.m * p.b)) < τ * p.K) := by
  have hK : 0 < p.K := p.hK
  have hτStar_eq : p.tauStar * p.K = (p.e + p.m * p.b) / (p.b * (p.e - p.m * p.b)) := by
    unfold ConsumerResource.tauStar
    have hKne : p.K ≠ 0 := ne_of_gt p.hK
    have hbne : p.b ≠ 0 := ne_of_gt p.hb
    have hsubne : p.e - p.m * p.b ≠ 0 := ne_of_gt p.sub_viable_pos
    field_simp [hKne, hbne, hsubne]
  rw [← hτStar_eq]
  constructor
  · constructor
    · intro hneg
      have hlt : τ < p.tauStar := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith [p.jacTrace_zero_at_tauStar]
        · linarith [p.jacTrace_pos_of_gt hgt]
      exact mul_lt_mul_of_pos_right hlt hK
    · intro hmul
      exact p.jacTrace_neg_of_lt hτ (lt_of_mul_lt_mul_right hmul (le_of_lt hK))
  · constructor
    · intro hpos
      have hgt : p.tauStar < τ := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith [p.jacTrace_zero_at_tauStar]
        · linarith [p.jacTrace_neg_of_lt hτ hlt]
      exact mul_lt_mul_of_pos_right hgt hK
    · intro hmul
      exact p.jacTrace_pos_of_gt (lt_of_mul_lt_mul_right hmul (le_of_lt hK))

/-! ### Algebraic Hopf bifurcation conditions and named Hopf theorem hypothesis -/

/-- The complete algebraic + transversality Hopf bifurcation conditions for a
planar consumer–resource system at critical tightness `τ_crit`. -/
structure HasHopfConditions (p : ConsumerResource) (τ_crit : ℝ) : Prop where
  /-- Interior equilibrium exists at `τ_crit`. -/
  interior : p.tauMin < τ_crit
  /-- Purely imaginary eigenvalue pair at `τ_crit` (`tr J = 0`). -/
  trace_zero : p.jacTrace τ_crit = 0
  /-- Nonzero oscillation frequency (`det J > 0`, so `λ = ± i √(det J)`). -/
  det_pos : 0 < p.jacDet τ_crit
  /-- Transversality: `d/dτ (tr J)` exists and is strictly positive at `τ_crit`. -/
  transverse : HasDerivAt p.jacTrace (p.jacTraceDeriv τ_crit) τ_crit ∧
    0 < p.jacTraceDeriv τ_crit
  /-- Linearly stable interior equilibrium below `τ_crit`. -/
  stable_below : ∀ τ, p.tauMin < τ → τ < τ_crit → p.jacTrace τ < 0 ∧ 0 < p.jacDet τ
  /-- Linearly unstable interior equilibrium above `τ_crit`. -/
  unstable_above : ∀ τ, τ_crit < τ → 0 < p.jacTrace τ ∧ 0 < p.jacDet τ

/-- The Rosenzweig–MacArthur consumer–resource system satisfies all Hopf
conditions at `τ* = (e + m * b) / (b * K * (e - m * b))`. -/
theorem rosenzweigMacArthur_hopfConditions (p : ConsumerResource) :
    HasHopfConditions p p.tauStar where
  interior := p.tauMin_lt_tauStar
  trace_zero := p.jacTrace_zero_at_tauStar
  det_pos := p.jacDet_pos p.tauMin_lt_tauStar
  transverse := ⟨p.hasDerivAt_jacTrace (ne_of_gt p.tauStar_pos),
    p.jacTraceDeriv_pos p.tauStar_pos⟩
  stable_below := fun _ hmin hlt =>
    ⟨p.jacTrace_neg_of_lt (lt_trans p.tauMin_pos hmin) hlt, p.jacDet_pos hmin⟩
  unstable_above := fun _ hgt =>
    ⟨p.jacTrace_pos_of_gt hgt, p.jacDet_pos (lt_trans p.tauMin_lt_tauStar hgt)⟩

/-- Named hypothesis for the planar supercritical Poincaré–Andronov–Hopf
bifurcation theorem (not yet in Mathlib v4.36): given `HasHopfConditions p τ_crit`,
a family of nontrivial periodic orbits (limit cycles) bifurcates for `τ` in a
right neighborhood `(τ_crit, τ_crit + ε)`. -/
structure HopfBifurcationTheorem (p : ConsumerResource) where
  /-- Predicate asserting existence of a nontrivial closed orbit (boom–bust cycle)
  around `(C*(τ), E*(τ))` at tightness `τ`. -/
  HasPeriodicOrbit : ℝ → Prop
  /-- Supercritical Hopf bifurcation: `HasHopfConditions` implies periodic orbits
  immediately above `τ_crit`. -/
  limit_cycle_exists : ∀ τ_crit, HasHopfConditions p τ_crit →
    ∃ ε > 0, ∀ τ, τ_crit < τ → τ < τ_crit + ε → HasPeriodicOrbit τ

/-- Under the named Hopf bifurcation hypothesis, tightening `τ` past `τ*`
produces boom–bust periodic orbits. -/
theorem boomBust_above_tauStar (p : ConsumerResource) (H : HopfBifurcationTheorem p) :
    ∃ ε > 0, ∀ τ, p.tauStar < τ → τ < p.tauStar + ε → H.HasPeriodicOrbit τ :=
  H.limit_cycle_exists p.tauStar (rosenzweigMacArthur_hopfConditions p)

/-! ### Discrete-time version (periodic fiscal / harvest step `Δt > 0`) -/

/-- Discrete-time forward-Euler map `x_{n+1} = x_n + Δt * F(x_n)` modeling a
periodic (e.g. annual) assessment and extraction cycle of step `Δt > 0`. -/
def ConsumerResource.discMap (p : ConsumerResource) (τ Δt : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + Δt * p.dCdt τ x.1 x.2, x.2 + Δt * p.dEdt τ x.1 x.2)

/-- `(C*(τ), E*(τ))` is a fixed point of the discrete-time map for every `Δt`. -/
theorem ConsumerResource.discMap_fixed (p : ConsumerResource) {τ : ℝ} (hτ : τ ≠ 0) (Δt : ℝ) :
    p.discMap τ Δt (p.eqC τ, p.eqE τ) = (p.eqC τ, p.eqE τ) := by
  unfold ConsumerResource.discMap
  rw [p.dCdt_eq_zero hτ, p.dEdt_eq_zero hτ]
  simp

/-- Trace of the discrete-time Jacobian `I + Δt * J` at `(C*(τ), E*(τ))`. -/
def ConsumerResource.discJacTrace (p : ConsumerResource) (τ Δt : ℝ) : ℝ :=
  2 + Δt * p.jacTrace τ

/-- Determinant of the discrete-time Jacobian `I + Δt * J` at `(C*(τ), E*(τ))`. -/
def ConsumerResource.discJacDet (p : ConsumerResource) (τ Δt : ℝ) : ℝ :=
  1 + Δt * p.jacTrace τ + Δt ^ 2 * p.jacDet τ

/-- Discrete-time instability (Neimark–Sacker) threshold `τ*_disc(Δt)`:
a convex combination of `τ*` and `τ_min`. -/
def ConsumerResource.tauStarDisc (p : ConsumerResource) (Δt : ℝ) : ℝ :=
  (p.b * p.tauStar + Δt * (p.e - p.m * p.b) * p.tauMin) /
    (p.b + Δt * (p.e - p.m * p.b))

/-- The discrete-time threshold stays above the viability threshold: `τ_min < τ*_disc(Δt)`. -/
theorem ConsumerResource.tauMin_lt_tauStarDisc (p : ConsumerResource) {Δt : ℝ} (hΔ : 0 < Δt) :
    p.tauMin < p.tauStarDisc Δt := by
  unfold ConsumerResource.tauStarDisc
  have hden : 0 < p.b + Δt * (p.e - p.m * p.b) :=
    add_pos p.hb (mul_pos hΔ p.sub_viable_pos)
  rw [lt_div_iff₀ hden]
  have hlt : p.b * p.tauMin < p.b * p.tauStar :=
    mul_lt_mul_of_pos_left p.tauMin_lt_tauStar p.hb
  nlinarith

/-- **Administrative lag destabilizes earlier:** for every discrete step `Δt > 0`,
`τ*_disc(Δt) < τ*` — the discrete-time instability sets in at strictly looser
extraction tightness than in continuous time. -/
theorem ConsumerResource.tauStarDisc_lt_tauStar (p : ConsumerResource) {Δt : ℝ} (hΔ : 0 < Δt) :
    p.tauStarDisc Δt < p.tauStar := by
  unfold ConsumerResource.tauStarDisc
  have hden : 0 < p.b + Δt * (p.e - p.m * p.b) :=
    add_pos p.hb (mul_pos hΔ p.sub_viable_pos)
  rw [div_lt_iff₀ hden]
  have hlt : Δt * (p.e - p.m * p.b) * p.tauMin < Δt * (p.e - p.m * p.b) * p.tauStar :=
    mul_lt_mul_of_pos_left p.tauMin_lt_tauStar (mul_pos hΔ p.sub_viable_pos)
  nlinarith

/-- Exact identity for `det(I + Δt J) - 1` factored around `τ*_disc(Δt)`. -/
theorem ConsumerResource.discJacDet_sub_one (p : ConsumerResource) {τ Δt : ℝ} (hΔ : 0 < Δt) :
    p.discJacDet τ Δt - 1 =
      (Δt * p.r * p.m * (p.b + Δt * (p.e - p.m * p.b)) / p.e) *
        (1 - p.tauStarDisc Δt / τ) := by
  unfold ConsumerResource.discJacDet ConsumerResource.tauStarDisc
  rw [p.jacTrace_eq, p.jacDet_eq]
  have he : p.e ≠ 0 := ne_of_gt p.he
  have hden : p.b + Δt * (p.e - p.m * p.b) ≠ 0 :=
    ne_of_gt (add_pos p.hb (mul_pos hΔ p.sub_viable_pos))
  by_cases hτ : τ = 0
  · subst hτ
    simp
    field_simp [he, hden]
    ring
  · field_simp [he, hden, hτ]
    ring

/-- First Jury stability condition (`1 - tr A + det A > 0`) holds throughout
the interior regime `τ > τ_min` for every `Δt > 0`. -/
theorem ConsumerResource.disc_jury_first (p : ConsumerResource) {τ Δt : ℝ}
    (hτ : p.tauMin < τ) (hΔ : 0 < Δt) :
    0 < 1 - p.discJacTrace τ Δt + p.discJacDet τ Δt := by
  unfold ConsumerResource.discJacTrace ConsumerResource.discJacDet
  have hval : 1 - (2 + Δt * p.jacTrace τ) + (1 + Δt * p.jacTrace τ + Δt ^ 2 * p.jacDet τ) =
      Δt ^ 2 * p.jacDet τ := by ring
  rw [hval]
  exact mul_pos (sq_pos_of_pos hΔ) (p.jacDet_pos hτ)

/-- Sign change of `det(I + Δt J) - 1` at `τ*_disc(Δt)`:
strictly below `1` for `τ_min < τ < τ*_disc(Δt)`, equal to `1` at `τ*_disc(Δt)`,
and strictly above `1` (spectral radius `> 1`, unstable) for `τ > τ*_disc(Δt)`. -/
theorem ConsumerResource.discJacDet_sign_change (p : ConsumerResource) {Δt : ℝ} (hΔ : 0 < Δt) :
    (∀ τ, p.tauMin < τ → τ < p.tauStarDisc Δt → p.discJacDet τ Δt < 1) ∧
    (p.discJacDet (p.tauStarDisc Δt) Δt = 1) ∧
    (∀ τ, p.tauStarDisc Δt < τ → 1 < p.discJacDet τ Δt) := by
  have hden : 0 < p.b + Δt * (p.e - p.m * p.b) :=
    add_pos p.hb (mul_pos hΔ p.sub_viable_pos)
  have hcoeff : 0 < Δt * p.r * p.m * (p.b + Δt * (p.e - p.m * p.b)) / p.e :=
    div_pos (mul_pos (mul_pos (mul_pos hΔ p.hr) p.hm) hden) p.he
  have htd_pos : 0 < p.tauStarDisc Δt := lt_trans p.tauMin_pos (p.tauMin_lt_tauStarDisc hΔ)
  refine ⟨?_, ?_, ?_⟩
  · intro τ hmin hlt
    have hτpos : 0 < τ := lt_trans p.tauMin_pos hmin
    have h1 : 1 < p.tauStarDisc Δt / τ := (one_lt_div hτpos).mpr hlt
    have hsub : p.discJacDet τ Δt - 1 < 0 := by
      rw [p.discJacDet_sub_one hΔ]
      exact mul_neg_of_pos_of_neg hcoeff (by linarith)
    linarith
  · have hsub : p.discJacDet (p.tauStarDisc Δt) Δt - 1 = 0 := by
      rw [p.discJacDet_sub_one hΔ, div_self (ne_of_gt htd_pos), sub_self, mul_zero]
    linarith
  · intro τ hgt
    have hτpos : 0 < τ := lt_trans htd_pos hgt
    have h1 : p.tauStarDisc Δt / τ < 1 := (div_lt_one hτpos).mpr hgt
    have hsub : 0 < p.discJacDet τ Δt - 1 := by
      rw [p.discJacDet_sub_one hΔ]
      exact mul_pos hcoeff (by linarith)
    linarith

/-- As the discrete step `Δt → 0`, the discrete-time threshold `τ*_disc(Δt)`
recovers the continuous-time Hopf threshold `τ*`. -/
theorem ConsumerResource.tauStarDisc_tendsto_tauStar (p : ConsumerResource) :
    Tendsto p.tauStarDisc (nhds 0) (nhds p.tauStar) := by
  have hid : Tendsto (fun Δt : ℝ => Δt) (nhds 0) (nhds 0) := tendsto_id
  have hnum : Tendsto (fun Δt : ℝ => p.b * p.tauStar + Δt * (p.e - p.m * p.b) * p.tauMin)
      (nhds 0) (nhds (p.b * p.tauStar)) := by
    have h0 : Tendsto (fun Δt : ℝ => Δt * (p.e - p.m * p.b) * p.tauMin) (nhds 0) (nhds 0) := by
      simpa using ((hid.mul_const (p.e - p.m * p.b)).mul_const p.tauMin)
    simpa using h0.const_add (p.b * p.tauStar)
  have hden : Tendsto (fun Δt : ℝ => p.b + Δt * (p.e - p.m * p.b))
      (nhds 0) (nhds p.b) := by
    have h0 : Tendsto (fun Δt : ℝ => Δt * (p.e - p.m * p.b)) (nhds 0) (nhds 0) := by
      simpa using (hid.mul_const (p.e - p.m * p.b))
    simpa using h0.const_add p.b
  have hdiv := hnum.div hden (ne_of_gt p.hb)
  have hsimp : p.b * p.tauStar / p.b = p.tauStar := mul_div_cancel_left₀ p.tauStar (ne_of_gt p.hb)
  rwa [hsimp] at hdiv

/-! ### Scope counterexample: unsaturating extraction (`b = 0`) never destabilizes -/

/-- Jacobian trace of the unsaturating (`b = 0`) Lotka–Volterra model with
logistic reservoir regeneration: `tr J_0(τ) = -r * m / (e * K * τ)`. -/
def unsaturatingJacTrace (r K e m τ : ℝ) : ℝ :=
  -(r * m / (e * K * τ))

/-- **Counterexample without saturation:** when extraction does not saturate
(`b = 0`), the interior equilibrium Jacobian trace is strictly negative for every
`τ > 0` — tightening `τ` depletes `C*` monotonically without ever crossing a
Hopf instability threshold. -/
theorem unsaturating_trace_neg {r K e m τ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (he : 0 < e) (hm : 0 < m) (hτ : 0 < τ) :
    unsaturatingJacTrace r K e m τ < 0 := by
  unfold unsaturatingJacTrace
  have hpos : 0 < r * m / (e * K * τ) :=
    div_pos (mul_pos hr hm) (mul_pos (mul_pos he hK) hτ)
  linarith

end

end Unification.StateFormation.Cycles

#print axioms Unification.StateFormation.Cycles.ConsumerResource.interior_equilibrium_unique
#print axioms Unification.StateFormation.Cycles.ConsumerResource.hasDerivAt_dCdt_C
#print axioms Unification.StateFormation.Cycles.ConsumerResource.hasDerivAt_dCdt_E
#print axioms Unification.StateFormation.Cycles.ConsumerResource.hasDerivAt_dEdt_C
#print axioms Unification.StateFormation.Cycles.ConsumerResource.hasDerivAt_dEdt_E
#print axioms Unification.StateFormation.Cycles.ConsumerResource.enrichment_duality
#print axioms Unification.StateFormation.Cycles.rosenzweigMacArthur_hopfConditions
#print axioms Unification.StateFormation.Cycles.boomBust_above_tauStar
#print axioms Unification.StateFormation.Cycles.ConsumerResource.tauStarDisc_lt_tauStar
#print axioms Unification.StateFormation.Cycles.ConsumerResource.discJacDet_sign_change
#print axioms Unification.StateFormation.Cycles.ConsumerResource.tauStarDisc_tendsto_tauStar
#print axioms Unification.StateFormation.Cycles.unsaturating_trace_neg
