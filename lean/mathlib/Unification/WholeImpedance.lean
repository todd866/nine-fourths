/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Dequantization
import Unification.MeasurementAsErasure
import Unification.OmegaBridge
import Unification.ResistanceWhole
import Unification.TripodElectrical
import Unification.TripodRecord
import Unification.WholeHyperbolic

/-!
# Lossless Whole Impedance vs. Dissipative Effective Resistance on Finite Trees

## Mandatory Framing: Whole → Record

This module addresses the objection that electrical resistance is dissipative (a record-side,
paid, classical quantity) whereas the upstream whole does not dissipate
(extending `Unification.ResistanceWhole` and `Unification.TripodElectrical`):

1. **Section 1 — Purely Reactive (LC) Star Networks, Foster/Cauer Forms, Brune Positive-Real
   Theorem, and Lossless Hamiltonian Conservation:**
   - Replace resistors `a_i > 0` by lossless inductors `L_i = a_i` coupled to a hub capacitor
     `C_O > 0` (`ReactiveStar k`), with effective inductance `L_eff = (∑ a_i⁻¹)⁻¹ = R_eff(O, ∂S)`
     and resonant frequency `Ω_LC = (C_O L_eff)⁻¹/²` (equal to `ResistanceWhole.walkFreq` at
     `C_O = 1`).
   - Proves the exact **Cauer continued-fraction form** `Z_LC(s) = (s C_O + (s L_eff)⁻¹)⁻¹`
     (`lcImpedance_eq_cauer`), **Foster partial-fraction form** with conjugate imaginary poles
     `± i Ω_LC` and positive residues `1 / (2 C_O)` (`lcImpedance_eq_foster_partialFraction`),
     **Brune (1931) positive-real property** (`lcImpedance_positiveReal`), **Foster (1924)
     reactance theorem** (`Re Z_LC(i ω) = 0`, oddness, strict positive slope `X'_LC(ω) > 0`;
     `lcImpedance_lossless_foster`), and **DC slope identity** `X'_LC(0) = Z'_LC(0) = L_eff = R_eff`
     while `Z_LC(0) = 0` (`lcImpedance_dc_slope_eq_effResistance`).
   - Also formalizes a general multi-resonant series-LC star `FosterLCStar k` with strict positive
     susceptance slope `B'(ω) > 0` and high-frequency inductive limit `R_eff⁻¹`
     (`fosterLCStar_susceptance_slope_and_hf_limit`).
   - Solves the lossless Kirchhoff–Faraday Hamiltonian ODEs `C_O V'_O = -∑ I_i`, `L_i I'_i = V_O`
     explicitly, proving exact electromagnetic energy conservation `E(t) = E(0)` and stationary
     zero-frequency persistent circulating dark loop currents `∑ I_dark = 0`
     (`lc_star_hamiltonian_conservation`).

2. **Section 2 — Coherent Quantum-Walk Resolvent, Unitary Conservation, Period-Averaged Shadow,
   and Emergence of Resistance Only After the Cut:**
   - Explicit resolvent `G(z) = (z I - H_A)⁻¹` of `ResistanceWhole.starWalkHam S`
     (`starWalkResolvent_spec`), proving exact equality `i · G_OO(i s) = Z_LC(s)` (at `C_O = 1`),
     DC resolvent slope `-G'_OO(0) = R_eff`, and hub-to-leaf Green's weights `θ*_i = R_eff / a_i`.
   - Proves unitary conservation (constant unit purity and constant `⟨ψ(t)|H_A²|ψ(t)⟩ = R_eff⁻¹`)
     and exact period-averaged exit probabilities `(1/T) ∫_0^T |⟨i|U(t)|O⟩|² dt = (1/2) θ*_i`
     whose conditional arm-weighted quadratic sum is `R_eff`
     (`starWalk_unitary_conservation_and_period_average`).
   - Adds resistive cut damping `γ ≥ 0` (`dampedLCImpedance R γ s`): at `γ = 0`, dissipation vanishes
     identically (`Re Z_0(i ω) = 0`, `Z_0(0) = 0`); for every `γ > 0`, `Re Z_γ(i ω) > 0`,
     `Z_γ(0) = γ R_eff > 0`, and `lim_{γ → 0⁺} Z_γ(0) / γ = R_eff = Z'_0(0)`
     (`damped_vs_lossless_emergence`).

3. **Section 3 — The `k`-Fold Interfering Whole vs. Record Collapse & Exact Status of `λ = 1`:**
   - Proves the dark/circulating subspace has exact complex dimension `k - 1`
     (`darkSubspace_finrank_eq`) and vanishes identically over any `ZeroSumFree` record carrier
     (`zeroSumFree_no_dark_mode`).
   - For any partition cut `f : Fin k → B`, proves the exact pinched arm-weighted purity formula
     `Re Tr(A (pinch_f ρ_b)²) = λ(S, f) · R_eff` with `1 ≤ λ(S, f) ≤ k`,
     `λ(S, f) = 1 ↔ Function.Injective f` (complete arm-resolving classical cut),
     `λ(S, f) = k ↔ ∀ i j, f i = f j` (no cut), and `Re Tr(A (P_i ρ_b P_i)) = R_eff` per arm
     (`partition_pinch_weighted_purity`), plus an explicit partial-cut countermodel `λ = 5/3` on
     the uniform tripod (`partial_cut_countermodel`).
   - For `D_λ(a) = W(a) - λ R_eff(a)` on `TripodElectrical.StarNetwork 3`, proves the sharp
     characterization `TripodPriceAxioms (dLambda λ) ↔ 0 ≤ λ ∧ λ ≤ 1`
     (`dLambda_satisfies_tripodPriceAxioms_iff`): subtracting the unpinched coherent `k R_eff`
     (`λ = 3`) or any `λ > 1` breaks both monotonicity and the diameter lower bound
     (`unpinched_k_copies_violates_axioms`); every `λ ∈ [0, 1)` is an explicit off-contact
     countermodel (`subExtremal_lambda_countermodel`); and the unique intersection `[0, 1] ∩ [1, 3]`
     is `{1}` (`lambda_one_unique_intersection`).

4. **Section 4 — Consistency with `TripodElectrical` and Predictions Off Contact:**
   - Dynamic Laplace inductance `L_dyn(a; σ) = Z_LC(σ)/σ = R_eff / (1 + σ² C_O R_eff)` equals
     `ResistanceWhole.starPosteriorVar` at prior variance `(σ² C_O)⁻¹`, hits contact at `σ = 0`,
     gives strictly positive defect `0 < Δ < R_eff` for `σ > 0`, tends to flat `W` as `σ → ∞`, and
     breaks `1`-homogeneity at fixed `σ > 0` (`reactive_contact_and_off_contact`,
     `reactiveFixedFreq_breaks_homogeneity`).
   - Dimensionless detuning `σ = α Ω_LC` (`α ≥ 0`) maps bijectively onto `D_{1/(1+α²)}`, satisfying
     all `TripodPriceAxioms` with contact iff `α = 0` (`reactiveDetunedRate_off_contact_family`).
   - Real-frequency dispersion `X_LC(ω)/ω` exceeds `R_eff` below resonance `0 < ω < Ω_LC` and flips
     sign above resonance `ω > Ω_LC` (`reactive_realFreq_dispersion_and_signFlip`), while remaining
     fully consistent with all four obstructions of `TripodElectrical`
     (`reactive_consistent_with_tripodElectrical_obstructions`).

5. **Section 5 — Discharge:**
   - States the pure RLC quality-factor trade-off: at fixed lossless star geometry, raising
     resistive cut damping `γ > 0` strictly lowers `Q = Ω_LC / γ` and strictly raises the DC
     resistance `Re Z_γ(0) = γ R_eff` (`rlcQualityFactor_strictAnti_damping`).
   - Conditionally discharges `WholeHyperbolic.ResistanceAdjustedTreePrice` and
     `TripodRecord.WholeBranchingSpectralBridge` from the lossless DC reactance slope
     (`ReactiveDCSlopePrice`, `reactiveDCSlope_discharges_whole_vs_record_separation`).

All theorems are kernel-checked and depend only on the standard three Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Unification.WholeImpedance

open Finset Filter Matrix Topology
open scoped BigOperators ComplexOrder MatrixOrder
open Unification.Dequantization
open Unification.MeasurementAsErasure
open Unification.OmegaBridge
open Unification.ResistanceWhole
open Unification.TripodElectrical
open Unification.TripodRecord
open Unification.WholeHyperbolic

noncomputable section

/-! ## Section 1: Purely Reactive (LC) Star Networks, Foster/Cauer Impedance & Energy Conservation -/

section ReactiveStarNetwork

/-- A purely reactive (lossless) `k`-arm LC star network: each arm `i` carries a lossless
inductance `L_i = arm i > 0` from hub `O` to grounded boundary tip `i`, and the hub `O` carries
a lossless shunt capacitance `hubCap > 0` to ground. Zero resistors, zero dissipation. -/
structure ReactiveStar (k : ℕ) extends WeightedStar k where
  /-- Lossless hub-to-ground capacitance `C_O > 0`. -/
  hubCap : ℝ
  /-- Strict positivity of hub capacitance. -/
  hhubCap : 0 < hubCap

namespace ReactiveStar

/-- Canonical unit-capacitance reactive lift of any weighted star (`C_O = 1`). -/
def ofWeightedStar {k : ℕ} (S : WeightedStar k) : ReactiveStar k where
  toWeightedStar := S
  hubCap := 1
  hhubCap := one_pos

/-- View a `ReactiveStar k` as a `TripodElectrical.StarNetwork k`. -/
def toStarNetwork {k : ℕ} (R : ReactiveStar k) : StarNetwork k where
  arm := R.arm
  arm_pos := R.harm_pos

/-- Effective parallel hub-to-boundary inductance `L_eff(R) = (∑ L_i⁻¹)⁻¹`, algebraically identical
to `R.toWeightedStar.effResistance` (`R_eff(O, ∂S)`), here carrying purely reactive (lossless)
units. -/
def effInductance {k : ℕ} (R : ReactiveStar k) : ℝ :=
  R.toWeightedStar.effResistance

theorem effInductance_eq_effResistance {k : ℕ} (R : ReactiveStar k) :
    R.effInductance = R.toWeightedStar.effResistance := rfl

theorem effInductance_eq_starNetwork {k : ℕ} (R : ReactiveStar k) :
    R.effInductance = R.toStarNetwork.effResistance := rfl

theorem effInductance_pos {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) :
    0 < R.effInductance :=
  R.toWeightedStar.effResistance_pos hk

/-- Natural lossless oscillation frequency of the LC star:
`Ω_LC(R) = (C_O · L_eff(R))⁻¹/² = (C_O · R_eff(O, ∂S))⁻¹/²`. -/
def lcFreq {k : ℕ} (R : ReactiveStar k) : ℝ :=
  Real.sqrt (R.hubCap * R.effInductance)⁻¹

theorem lcFreq_sq {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) :
    (R.lcFreq) ^ 2 = (R.hubCap * R.effInductance)⁻¹ ∧ 0 < R.lcFreq := by
  have hpos : 0 < R.hubCap * R.effInductance := mul_pos R.hhubCap (R.effInductance_pos hk)
  unfold lcFreq
  exact ⟨Real.sq_sqrt (inv_nonneg.mpr hpos.le), Real.sqrt_pos.mpr (inv_pos.mpr hpos)⟩

/-- At unit hub capacitance `C_O = 1`, the lossless LC resonant frequency equals the coherent
quantum-walk frequency `ResistanceWhole.walkFreq` identically. -/
theorem lcFreq_eq_walkFreq_of_unitCap {k : ℕ} (S : WeightedStar k) :
    (ReactiveStar.ofWeightedStar S).lcFreq = walkFreq S := by
  unfold lcFreq ofWeightedStar effInductance walkFreq
  simp

/-- Driving-point admittance of the lossless LC star in the complex Laplace frequency `s ∈ ℂ`:
`Y_LC(s) = s C_O + ∑_i (s L_i)⁻¹ = s C_O + (s L_eff)⁻¹`. -/
def lcAdmittance {k : ℕ} (R : ReactiveStar k) (s : ℂ) : ℂ :=
  s * (R.hubCap : ℂ) + (s * (R.effInductance : ℂ))⁻¹

/-- Driving-point impedance of the lossless LC star in the complex Laplace frequency `s ∈ ℂ`:
`Z_LC(s) = s L_eff / (1 + s² L_eff C_O)`. -/
def lcImpedance {k : ℕ} (R : ReactiveStar k) (s : ℂ) : ℂ :=
  (s * (R.effInductance : ℂ)) / (1 + s ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ))

/-- Real-frequency reactance function `X_LC(ω) = ω L_eff / (1 - ω² L_eff C_O)` on the imaginary
axis `s = i ω`, where `Z_LC(i ω) = i · X_LC(ω)`. -/
def lcReactance {k : ℕ} (R : ReactiveStar k) (ω : ℝ) : ℝ :=
  ω * R.effInductance / (1 - ω ^ 2 * (R.effInductance * R.hubCap))

/-- **Cauer continued-fraction / admittance-inverse identity:**
for every `s ≠ 0` away from the resonant poles (`1 + s² L_eff C_O ≠ 0`),
`Z_LC(s) = (s C_O + ∑_i (s L_i)⁻¹)⁻¹ = (s C_O + (s L_eff)⁻¹)⁻¹`. -/
theorem lcImpedance_eq_cauer {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) {s : ℂ}
    (hs : s ≠ 0) :
    R.lcImpedance s = (R.lcAdmittance s)⁻¹ ∧
    R.lcAdmittance s = s * (R.hubCap : ℂ) + ∑ i : Fin k, (s * (R.arm i : ℂ))⁻¹ := by
  have hLpos : 0 < R.effInductance := R.effInductance_pos hk
  have hLCne : (R.effInductance : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
  have hsum : (∑ i : Fin k, (s * (R.arm i : ℂ))⁻¹) = (s * (R.effInductance : ℂ))⁻¹ := by
    have hterm : ∀ i : Fin k, (s * (R.arm i : ℂ))⁻¹ = s⁻¹ * ((R.arm i)⁻¹ : ℝ) := fun i => by
      rw [mul_inv, Complex.ofReal_inv]
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have hinv : (∑ i : Fin k, (R.arm i)⁻¹) = R.effInductance⁻¹ := by
      unfold effInductance WeightedStar.effResistance
      rw [inv_inv]
    rw [hinv, Complex.ofReal_inv, mul_inv]
  constructor
  · unfold lcImpedance lcAdmittance
    have hsL : s * (R.effInductance : ℂ) ≠ 0 := mul_ne_zero hs hLCne
    have hY : s * (R.hubCap : ℂ) + (s * (R.effInductance : ℂ))⁻¹ =
        (1 + s ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ)) / (s * (R.effInductance : ℂ)) := by
      push_cast
      field_simp [hs, hLCne, hsL]
      ring
    rw [hY, inv_div]
  · unfold lcAdmittance
    rw [hsum]

/-- **Foster partial-fraction (pole-residue) decomposition:**
away from the conjugate purely imaginary poles `s = ± i Ω_LC`,
`Z_LC(s) = (1 / (2 C_O)) / (s - i Ω_LC) + (1 / (2 C_O)) / (s + i Ω_LC)`,
with strictly positive equal residues `r_± = 1 / (2 C_O) > 0`. -/
theorem lcImpedance_eq_foster_partialFraction {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) {s : ℂ}
    (hp1 : s - Complex.I * (R.lcFreq : ℂ) ≠ 0)
    (hp2 : s + Complex.I * (R.lcFreq : ℂ) ≠ 0) :
    let r : ℝ := (2 * R.hubCap)⁻¹
    0 < r ∧
    R.lcImpedance s =
      (r : ℂ) / (s - Complex.I * (R.lcFreq : ℂ)) +
      (r : ℂ) / (s + Complex.I * (R.lcFreq : ℂ)) := by
  have hLpos : 0 < R.effInductance := R.effInductance_pos hk
  have hCpos : 0 < R.hubCap := R.hhubCap
  have hLCpos : 0 < R.effInductance * R.hubCap := mul_pos hLpos hCpos
  have hfreq := R.lcFreq_sq hk
  have hCne : (R.hubCap : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCpos.ne'
  have hLne : (R.effInductance : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
  have hOm2 : (R.lcFreq : ℂ) ^ 2 = ((R.hubCap * R.effInductance)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_pow, hfreq.1, Complex.ofReal_inv, Complex.ofReal_mul]
  have hprod : (s - Complex.I * (R.lcFreq : ℂ)) * (s + Complex.I * (R.lcFreq : ℂ)) =
      s ^ 2 + (R.lcFreq : ℂ) ^ 2 := by
    calc (s - Complex.I * (R.lcFreq : ℂ)) * (s + Complex.I * (R.lcFreq : ℂ))
        = s ^ 2 - Complex.I ^ 2 * (R.lcFreq : ℂ) ^ 2 := by ring
      _ = s ^ 2 + (R.lcFreq : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hden1 : s ^ 2 + (R.lcFreq : ℂ) ^ 2 ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero hp1 hp2
  have hden2 : 1 + s ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ) ≠ 0 := by
    have hfac : 1 + s ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ) =
        ((R.effInductance * R.hubCap : ℝ) : ℂ) * (s ^ 2 + (R.lcFreq : ℂ) ^ 2) := by
      rw [hOm2]
      push_cast
      field_simp [hCne, hLne]
      ring
    rw [hfac]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hLCpos.ne') hden1
  refine ⟨by positivity, ?_⟩
  unfold lcImpedance
  push_cast at hden2 ⊢
  have hsq : ((R.lcFreq : ℂ) ^ 2) * (R.effInductance : ℂ) * (R.hubCap : ℂ) = 1 := by
    rw [hOm2]
    field_simp [hCne, hLne]
  have hLHS : ((2 * (R.hubCap : ℂ))⁻¹ / (s - Complex.I * (R.lcFreq : ℂ)) +
      (2 * (R.hubCap : ℂ))⁻¹ / (s + Complex.I * (R.lcFreq : ℂ))) =
      s / ((R.hubCap : ℂ) * (s ^ 2 + (R.lcFreq : ℂ) ^ 2)) := by
    have hprod' : (s - Complex.I * (R.lcFreq : ℂ)) * (s + Complex.I * (R.lcFreq : ℂ)) =
        s ^ 2 + (R.lcFreq : ℂ) ^ 2 := hprod
    field_simp [hCne, hp1, hp2, hden1]
    rw [← hprod']
    ring
  rw [hLHS, div_eq_div_iff hden2 (mul_ne_zero hCne hden1)]
  calc
    s * (R.effInductance : ℂ) * ((R.hubCap : ℂ) * (s ^ 2 + (R.lcFreq : ℂ) ^ 2))
        = s * (s ^ 2 * ((R.effInductance : ℂ) * (R.hubCap : ℂ)) +
            ((R.lcFreq : ℂ) ^ 2 * (R.effInductance : ℂ) * (R.hubCap : ℂ))) := by ring
    _ = s * (1 + s ^ 2 * ((R.effInductance : ℂ) * (R.hubCap : ℂ))) := by rw [hsq]; ring

/-- **Brune (1931) Positive-Real Theorem for the Lossless LC Star:**
1. Reality symmetry: `Z_LC(star s) = star (Z_LC s)` for all `s ∈ ℂ`;
2. Open right-half-plane passivity: whenever `0 < s.re`, the denominator is nonzero and
   `0 < (Z_LC s).re`. -/
theorem lcImpedance_positiveReal {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) :
    (∀ s : ℂ, R.lcImpedance (star s) = star (R.lcImpedance s)) ∧
    (∀ s : ℂ, 0 < s.re →
      1 + s ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ) ≠ 0 ∧
      0 < (R.lcImpedance s).re) := by
  have hLpos : 0 < R.effInductance := R.effInductance_pos hk
  have hCpos : 0 < R.hubCap := R.hhubCap
  constructor
  · intro s
    unfold lcImpedance
    simp
  · intro s hsre
    have hsne : s ≠ 0 := by intro h; rw [h] at hsre; simp at hsre
    have hnsq : 0 < Complex.normSq s := Complex.normSq_pos.mpr hsne
    have hYre : 0 < (R.lcAdmittance s).re := by
      unfold lcAdmittance
      have h1 : (s * (R.hubCap : ℂ)).re = s.re * R.hubCap := by simp
      have h2 : ((s * (R.effInductance : ℂ))⁻¹).re =
          s.re / (R.effInductance * Complex.normSq s) := by
        rw [mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.inv_re,
          Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hLpos.ne', hnsq.ne']
        ring
      rw [Complex.add_re, h1, h2]
      have ha : 0 < s.re * R.hubCap := mul_pos hsre hCpos
      have hb : 0 < s.re / (R.effInductance * Complex.normSq s) :=
        div_pos hsre (mul_pos hLpos hnsq)
      linarith
    have hYne : R.lcAdmittance s ≠ 0 := by
      intro h; rw [h] at hYre; simp at hYre
    have hpole : 1 + s ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ) ≠ 0 := by
      intro hp
      have hsL : s * (R.effInductance : ℂ) ≠ 0 :=
        mul_ne_zero hsne (Complex.ofReal_ne_zero.mpr hLpos.ne')
      have hY0 : R.lcAdmittance s = 0 := by
        unfold lcAdmittance
        have hY : s * (R.hubCap : ℂ) + (s * (R.effInductance : ℂ))⁻¹ =
            (1 + s ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ)) / (s * (R.effInductance : ℂ)) := by
          push_cast
          field_simp [hsne, Complex.ofReal_ne_zero.mpr hLpos.ne', hsL]
          ring
        rw [hY, hp, zero_div]
      exact hYne hY0
    have hcauer := (R.lcImpedance_eq_cauer hk hsne).1
    refine ⟨hpole, ?_⟩
    rw [hcauer, Complex.inv_re]
    exact div_pos hYre (Complex.normSq_pos.mpr hYne)

/-- **Foster (1924) Lossless Reactance Theorem for `ReactiveStar k`:**
1. Oddness (time-reversal / losslessness): `Z_LC(-s) = -Z_LC(s)`;
2. Purely imaginary on the real-frequency axis: `Z_LC(i ω) = i · X_LC(ω)` and `Re Z_LC(i ω) = 0`
   (zero dissipation at every frequency!);
3. **Foster's Reactance Slope Theorem:** at every non-resonant frequency `ω ≠ ± Ω_LC`
   (`1 - ω² L_eff C_O ≠ 0`), `X_LC` has derivative
   `X'_LC(ω) = L_eff (1 + ω² L_eff C_O) / (1 - ω² L_eff C_O)² > 0`. -/
theorem lcImpedance_lossless_foster {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) :
    (∀ s : ℂ, R.lcImpedance (-s) = -R.lcImpedance s) ∧
    (∀ ω : ℝ,
      R.lcImpedance (Complex.I * (ω : ℂ)) = Complex.I * (R.lcReactance ω : ℂ) ∧
      (R.lcImpedance (Complex.I * (ω : ℂ))).re = 0) ∧
    (∀ ω : ℝ, 1 - ω ^ 2 * (R.effInductance * R.hubCap) ≠ 0 →
      let slope := R.effInductance * (1 + ω ^ 2 * (R.effInductance * R.hubCap)) /
        (1 - ω ^ 2 * (R.effInductance * R.hubCap)) ^ 2
      HasDerivAt R.lcReactance slope ω ∧ 0 < slope) := by
  have hLpos : 0 < R.effInductance := R.effInductance_pos hk
  have hCpos : 0 < R.hubCap := R.hhubCap
  have hLCpos : 0 < R.effInductance * R.hubCap := mul_pos hLpos hCpos
  refine ⟨fun s => ?_, fun ω => ?_, fun ω hden => ?_⟩
  · unfold lcImpedance
    ring
  · have hEq : R.lcImpedance (Complex.I * (ω : ℂ)) = Complex.I * (R.lcReactance ω : ℂ) := by
      unfold lcImpedance lcReactance
      have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
        calc (Complex.I * (ω : ℂ)) ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
          _ = -((ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
      rw [hI2]
      push_cast
      ring
    refine ⟨hEq, ?_⟩
    rw [hEq]
    simp
  · dsimp only
    set c : ℝ := R.effInductance * R.hubCap
    have hnum : HasDerivAt (fun x : ℝ => x * R.effInductance) R.effInductance ω := by
      simpa using (hasDerivAt_id ω).mul_const R.effInductance
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ω) ω := by
      simpa using hasDerivAt_pow 2 ω
    have hden_d : HasDerivAt (fun x : ℝ => 1 - x ^ 2 * c) (-(2 * ω * c)) ω := by
      have h := (hsq.mul_const c).const_sub (1 : ℝ)
      simpa [zero_sub] using h
    have hq := hnum.div hden_d hden
    have hval : (R.effInductance * (1 - ω ^ 2 * c) - ω * R.effInductance * -(2 * ω * c)) /
        (1 - ω ^ 2 * c) ^ 2 =
        R.effInductance * (1 + ω ^ 2 * c) / (1 - ω ^ 2 * c) ^ 2 := by
      ring
    rw [hval] at hq
    refine ⟨hq, ?_⟩
    have hden2 : 0 < (1 - ω ^ 2 * c) ^ 2 := sq_pos_of_ne_zero hden
    have hnumpos : 0 < R.effInductance * (1 + ω ^ 2 * c) := by positivity
    exact div_pos hnumpos hden2

/-- **DC Slope Identity (`R_eff` as the Lossless Zero-Frequency Inductance):**
in the lossless whole (`γ = 0`), the DC impedance itself vanishes (`Z_LC(0) = 0`, `X_LC(0) = 0`)
and dissipation is zero (`Re Z_LC(i ω) = 0`), while the effective resistance `R_eff(O, ∂S)` is the
exact zero-frequency reactive slope `X'_LC(0) = Z'_LC(0) = lim_{ω → 0} X_LC(ω) / ω = L_eff`. -/
theorem lcImpedance_dc_slope_eq_effResistance {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) :
    R.lcImpedance 0 = 0 ∧
    R.lcReactance 0 = 0 ∧
    HasDerivAt R.lcReactance R.toWeightedStar.effResistance 0 ∧
    HasDerivAt R.lcImpedance (R.toWeightedStar.effResistance : ℂ) 0 ∧
    Tendsto (fun ω : ℝ => R.lcReactance ω / ω) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds R.toWeightedStar.effResistance) := by
  have hX0 : R.lcReactance 0 = 0 := by simp [lcReactance]
  have hZ0 : R.lcImpedance 0 = 0 := by simp [lcImpedance]
  have hXd : HasDerivAt R.lcReactance R.toWeightedStar.effResistance 0 := by
    have h := ((R.lcImpedance_lossless_foster hk).2.2 0 (by norm_num)).1
    simpa [effInductance] using h
  have hZd : HasDerivAt R.lcImpedance (R.toWeightedStar.effResistance : ℂ) 0 := by
    have hnum : HasDerivAt (fun s : ℂ => s * (R.effInductance : ℂ)) (R.effInductance : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (R.effInductance : ℂ)
    have hden : HasDerivAt
        (fun s : ℂ => 1 + s ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ)) 0 0 := by
      have hsq : HasDerivAt (fun s : ℂ => s ^ 2) (2 * (0 : ℂ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℂ)
      have h := (hsq.mul_const ((R.effInductance * R.hubCap : ℝ) : ℂ)).const_add (1 : ℂ)
      simpa using h
    have hq := hnum.fun_div hden (by norm_num)
    have hval : ((R.effInductance : ℂ) *
        (1 + (0 : ℂ) ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ)) -
        (0 : ℂ) * (R.effInductance : ℂ) * 0) /
        (1 + (0 : ℂ) ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ)) ^ 2 =
        (R.toWeightedStar.effResistance : ℂ) := by
      simp [effInductance]
    rw [hval] at hq
    exact hq
  have htend : Tendsto (fun ω : ℝ => R.lcReactance ω / ω) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds R.toWeightedStar.effResistance) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hXd
    have heq : slope R.lcReactance 0 = (fun ω : ℝ => R.lcReactance ω / ω) := by
      funext ω
      simp [slope, hX0, div_eq_inv_mul]
    rwa [heq] at hslope
  exact ⟨hZ0, hX0, hXd, hZd, htend⟩

end ReactiveStar

/-- General multi-resonant Foster series-LC star: each arm `i` carries a series inductor
`L_i = arm i > 0` and capacitor `C_i = armCap i > 0`, giving `k` arm resonant poles
`± ω_i = ± (L_i C_i)⁻¹/²` and driving-point susceptance `B(ω) = ∑ ω C_i / (1 - ω² L_i C_i)`. -/
structure FosterLCStar (k : ℕ) extends WeightedStar k where
  /-- Series arm capacitances `C_i > 0`. -/
  armCap : Fin k → ℝ
  /-- Strict positivity of every arm capacitance. -/
  harmCap : ∀ i, 0 < armCap i

/-- Driving-point susceptance `B(ω)` (`Y(i ω) = i B(ω)`) of the multi-resonant Foster LC star. -/
def FosterLCStar.susceptance {k : ℕ} (F : FosterLCStar k) (ω : ℝ) : ℝ :=
  ∑ i : Fin k, ω * F.armCap i / (1 - ω ^ 2 * (F.arm i * F.armCap i))

/-- **Foster's Multi-Mode Susceptance Slope & High-Frequency Inductive Limit:**
away from the `k` arm resonant poles `1 - ω² L_i C_i = 0`, the multi-mode susceptance `B(ω)` has
strictly positive derivative `B'(ω) > 0` (Foster's theorem across all `k` arms), and as `ω → ∞`
the inductive envelope `-ω B(ω)` converges to `∑ L_i⁻¹ = R_eff(O, ∂S)⁻¹`. -/
theorem fosterLCStar_susceptance_slope_and_hf_limit {k : ℕ} (hk : 1 ≤ k) (F : FosterLCStar k) :
    (∀ ω : ℝ, (∀ i : Fin k, 1 - ω ^ 2 * (F.arm i * F.armCap i) ≠ 0) →
      let slope := ∑ i : Fin k,
        F.armCap i * (1 + ω ^ 2 * (F.arm i * F.armCap i)) /
          (1 - ω ^ 2 * (F.arm i * F.armCap i)) ^ 2
      HasDerivAt F.susceptance slope ω ∧ 0 < slope) ∧
    Tendsto (fun ω : ℝ => -ω * F.susceptance ω) atTop (nhds F.toWeightedStar.effResistance⁻¹) := by
  constructor
  · intro ω hden
    dsimp only
    have hterm : ∀ i : Fin k,
        HasDerivAt (fun x : ℝ => x * F.armCap i / (1 - x ^ 2 * (F.arm i * F.armCap i)))
          (F.armCap i * (1 + ω ^ 2 * (F.arm i * F.armCap i)) /
            (1 - ω ^ 2 * (F.arm i * F.armCap i)) ^ 2) ω := fun i => by
      have hnum : HasDerivAt (fun x : ℝ => x * F.armCap i) (F.armCap i) ω := by
        simpa using (hasDerivAt_id ω).mul_const (F.armCap i)
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ω) ω := by
        simpa using hasDerivAt_pow 2 ω
      have hd : HasDerivAt (fun x : ℝ => 1 - x ^ 2 * (F.arm i * F.armCap i))
          (-(2 * ω * (F.arm i * F.armCap i))) ω := by
        simpa [zero_sub] using (hsq.mul_const (F.arm i * F.armCap i)).const_sub (1 : ℝ)
      have hq := hnum.div hd (hden i)
      have hval : (F.armCap i * (1 - ω ^ 2 * (F.arm i * F.armCap i)) -
          ω * F.armCap i * -(2 * ω * (F.arm i * F.armCap i))) /
          (1 - ω ^ 2 * (F.arm i * F.armCap i)) ^ 2 =
          F.armCap i * (1 + ω ^ 2 * (F.arm i * F.armCap i)) /
            (1 - ω ^ 2 * (F.arm i * F.armCap i)) ^ 2 := by ring
      rwa [hval] at hq
    have hsum : HasDerivAt F.susceptance
        (∑ i : Fin k, F.armCap i * (1 + ω ^ 2 * (F.arm i * F.armCap i)) /
          (1 - ω ^ 2 * (F.arm i * F.armCap i)) ^ 2) ω := by
      change HasDerivAt (fun y : ℝ => ∑ i : Fin k, y * F.armCap i /
        (1 - y ^ 2 * (F.arm i * F.armCap i))) _ ω
      exact HasDerivAt.fun_sum fun i _ => hterm i
    refine ⟨hsum, ?_⟩
    let i₀ : Fin k := ⟨0, by omega⟩
    have hterm_pos : ∀ i : Fin k,
        0 < F.armCap i * (1 + ω ^ 2 * (F.arm i * F.armCap i)) /
          (1 - ω ^ 2 * (F.arm i * F.armCap i)) ^ 2 := fun i => by
      have hCi := F.harmCap i
      have hLi := F.harm_pos i
      have hd2 : 0 < (1 - ω ^ 2 * (F.arm i * F.armCap i)) ^ 2 := sq_pos_of_ne_zero (hden i)
      exact div_pos (by positivity) hd2
    have hle := Finset.single_le_sum (fun i _ => (hterm_pos i).le) (Finset.mem_univ i₀)
    linarith [hterm_pos i₀]
  · have hrew : (fun ω : ℝ => -ω * F.susceptance ω) =
        fun ω : ℝ => ∑ i : Fin k, (-(ω ^ 2) * F.armCap i) /
          (1 - ω ^ 2 * (F.arm i * F.armCap i)) := by
      funext ω
      unfold FosterLCStar.susceptance
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    have htarget : F.toWeightedStar.effResistance⁻¹ = ∑ i : Fin k, (F.arm i)⁻¹ := by
      unfold WeightedStar.effResistance
      rw [inv_inv]
    rw [htarget]
    have hterm_lim : ∀ i : Fin k,
        Tendsto (fun ω : ℝ => (-(ω ^ 2) * F.armCap i) / (1 - ω ^ 2 * (F.arm i * F.armCap i)))
          atTop (nhds (F.arm i)⁻¹) := fun i => by
      have hLi : 0 < F.arm i := F.harm_pos i
      have hCi : 0 < F.armCap i := F.harmCap i
      have hinv_sq : Tendsto (fun ω : ℝ => (ω ^ 2)⁻¹) atTop (nhds (0 : ℝ)) := by
        have hsq : Tendsto (fun ω : ℝ => ω ^ 2) atTop atTop :=
          Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
        exact tendsto_inv_atTop_zero.comp hsq
      have hden_t : Tendsto (fun ω : ℝ => F.arm i * F.armCap i - (ω ^ 2)⁻¹) atTop
          (nhds (F.arm i * F.armCap i - 0)) :=
        tendsto_const_nhds.sub hinv_sq
      have hquot : Tendsto (fun ω : ℝ => F.armCap i / (F.arm i * F.armCap i - (ω ^ 2)⁻¹)) atTop
          (nhds (F.armCap i / (F.arm i * F.armCap i - 0))) :=
        tendsto_const_nhds.div hden_t (by linarith [mul_pos hLi hCi])
      have heq_target : F.armCap i / (F.arm i * F.armCap i - 0) = (F.arm i)⁻¹ := by
        rw [sub_zero]; field_simp [hLi.ne', hCi.ne']
      rw [heq_target] at hquot
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
      have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω.ne'
      by_cases h0 : 1 - ω ^ 2 * (F.arm i * F.armCap i) = 0
      · have h0' : F.arm i * F.armCap i - (ω ^ 2)⁻¹ = 0 := by
          field_simp [hω2]; linarith
        rw [h0, h0', div_zero, div_zero]
      · have h0' : F.arm i * F.armCap i - (ω ^ 2)⁻¹ ≠ 0 := by
          intro hc
          apply h0
          have := congrArg (fun x => ω ^ 2 * x) hc
          field_simp [hω2] at this
          linarith
        rw [div_eq_div_iff h0' h0]
        field_simp [hω2]
        ring
    suffices ∀ s : Finset (Fin k),
        Tendsto (fun ω : ℝ => ∑ i ∈ s, (-(ω ^ 2) * F.armCap i) /
          (1 - ω ^ 2 * (F.arm i * F.armCap i))) atTop (nhds (∑ i ∈ s, (F.arm i)⁻¹)) from
      this Finset.univ
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s' ha ih
      simp_rw [Finset.sum_insert ha]
      exact (hterm_lim a).add ih

namespace ReactiveStar

/-- Explicit lossless LC star hub voltage trajectory `V_O(t)` driven by initial hub voltage `v₀`,
bright current amplitude `j₀`, and arbitrary zero-sum circulating dark currents. -/
def lcStarVoltage {k : ℕ} (R : ReactiveStar k) (v₀ j₀ t : ℝ) : ℝ :=
  v₀ * Real.cos (R.lcFreq * t) -
    j₀ * Real.sqrt (R.effInductance / R.hubCap) * Real.sin (R.lcFreq * t)

/-- Explicit lossless LC star arm current trajectory `I_i(t)` carrying both the oscillating bright
mode (proportional to the Kirchhoff/Ohm split `θ*_i = R_eff / a_i`) and a stationary circulating
dark current `I_dark i` (`∑ I_dark = 0`). -/
def lcStarCurrent {k : ℕ} (R : ReactiveStar k) (v₀ j₀ : ℝ) (I_dark : Fin k → ℝ) (t : ℝ)
    (i : Fin k) : ℝ :=
  I_dark i + ohmSplit R.toWeightedStar i *
    (j₀ * Real.cos (R.lcFreq * t) +
      v₀ * Real.sqrt (R.hubCap / R.effInductance) * Real.sin (R.lcFreq * t))

/-- Total electromagnetic energy stored in the lossless LC star:
`E(t) = (1/2) C_O V_O(t)² + (1/2) ∑_i L_i I_i(t)²`. -/
def lcStarEnergy {k : ℕ} (R : ReactiveStar k) (v₀ j₀ : ℝ) (I_dark : Fin k → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * R.hubCap * (R.lcStarVoltage v₀ j₀ t) ^ 2 +
    (1 / 2 : ℝ) * ∑ i : Fin k, R.arm i * (R.lcStarCurrent v₀ j₀ I_dark t i) ^ 2

/-- **Lossless LC Star Hamiltonian Dynamics, Exact Energy Conservation & Trapped Dark Loops:**
for every `k ≥ 1`, initial data `(v₀, j₀)`, and circulating dark current `I_dark` (`∑ I_dark = 0`):
1. Exact Kirchhoff current law at the hub: `C_O · dV_O/dt = -∑_i I_i(t)`;
2. Exact Faraday induction law on every arm `i`: `L_i · dI_i/dt = V_O(t)`;
3. **Exact electromagnetic energy conservation (zero dissipation):**
   `E(t) = (1/2) C_O v₀² + (1/2) L_eff j₀² + (1/2) ∑_i L_i (I_dark i)² = E(0)` for all `t ∈ ℝ`;
4. **Stationary trapped dark loop modes:** when `v₀ = 0, j₀ = 0`, `V_O(t) = 0` and
   `I_i(t) = I_dark i` for all `t`, storing constant positive magnetic energy invisible to the hub. -/
theorem lc_star_hamiltonian_conservation {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k)
    (v₀ j₀ : ℝ) (I_dark : Fin k → ℝ) (hdark : (∑ i : Fin k, I_dark i) = 0) :
    (∀ t : ℝ, HasDerivAt (fun τ => R.lcStarVoltage v₀ j₀ τ)
      (-(∑ i : Fin k, R.lcStarCurrent v₀ j₀ I_dark t i) / R.hubCap) t) ∧
    (∀ (t : ℝ) (i : Fin k), HasDerivAt (fun τ => R.lcStarCurrent v₀ j₀ I_dark τ i)
      (R.lcStarVoltage v₀ j₀ t / R.arm i) t) ∧
    (∀ t : ℝ, R.lcStarEnergy v₀ j₀ I_dark t =
      (1 / 2 : ℝ) * R.hubCap * v₀ ^ 2 +
      (1 / 2 : ℝ) * R.effInductance * j₀ ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin k, R.arm i * (I_dark i) ^ 2) ∧
    (∀ t : ℝ, R.lcStarEnergy v₀ j₀ I_dark t = R.lcStarEnergy v₀ j₀ I_dark 0) ∧
    (∀ t : ℝ, R.lcStarVoltage 0 0 t = 0 ∧
      ∀ i : Fin k, R.lcStarCurrent 0 0 I_dark t i = I_dark i) := by
  have hLpos : 0 < R.effInductance := R.effInductance_pos hk
  have hCpos : 0 < R.hubCap := R.hhubCap
  have hprops := ohmSplit_props hk R.toWeightedStar
  have hfreq := R.lcFreq_sq hk
  have hsq1 : Real.sqrt (R.effInductance / R.hubCap) * R.lcFreq = R.hubCap⁻¹ := by
    unfold lcFreq
    rw [← Real.sqrt_mul (div_nonneg hLpos.le hCpos.le)]
    have hmul : (R.effInductance / R.hubCap) * (R.hubCap * R.effInductance)⁻¹ = (R.hubCap⁻¹) ^ 2 := by
      field_simp [hLpos.ne', hCpos.ne']
    rw [hmul, Real.sqrt_sq (inv_nonneg.mpr hCpos.le)]
  have hsq2 : Real.sqrt (R.hubCap / R.effInductance) * R.lcFreq = R.effInductance⁻¹ := by
    unfold lcFreq
    rw [← Real.sqrt_mul (div_nonneg hCpos.le hLpos.le)]
    have hmul : (R.hubCap / R.effInductance) * (R.hubCap * R.effInductance)⁻¹ =
        (R.effInductance⁻¹) ^ 2 := by
      field_simp [hLpos.ne', hCpos.ne']
    rw [hmul, Real.sqrt_sq (inv_nonneg.mpr hLpos.le)]
  have hsq3 : R.lcFreq * R.effInductance = Real.sqrt (R.effInductance / R.hubCap) := by
    have h1 : (R.lcFreq * R.effInductance) ^ 2 = R.effInductance / R.hubCap := by
      rw [mul_pow, hfreq.1]
      field_simp [hLpos.ne', hCpos.ne']
    rw [← h1, Real.sqrt_sq (mul_nonneg hfreq.2.le hLpos.le)]
  have hsq4 : R.lcFreq * R.hubCap = Real.sqrt (R.hubCap / R.effInductance) := by
    have h1 : (R.lcFreq * R.hubCap) ^ 2 = R.hubCap / R.effInductance := by
      rw [mul_pow, hfreq.1]
      field_simp [hLpos.ne', hCpos.ne']
    rw [← h1, Real.sqrt_sq (mul_nonneg hfreq.2.le hCpos.le)]
  have hsumI : ∀ t : ℝ, (∑ i : Fin k, R.lcStarCurrent v₀ j₀ I_dark t i) =
      j₀ * Real.cos (R.lcFreq * t) +
        v₀ * Real.sqrt (R.hubCap / R.effInductance) * Real.sin (R.lcFreq * t) := fun t => by
    unfold lcStarCurrent
    rw [Finset.sum_add_distrib, hdark, zero_add, ← Finset.sum_mul, hprops.2.1, one_mul]
  have hdV : ∀ t : ℝ, HasDerivAt (fun τ => R.lcStarVoltage v₀ j₀ τ)
      (-(∑ i : Fin k, R.lcStarCurrent v₀ j₀ I_dark t i) / R.hubCap) t := fun t => by
    have hlin : HasDerivAt (fun τ : ℝ => R.lcFreq * τ) R.lcFreq t := by
      simpa using (hasDerivAt_id t).const_mul R.lcFreq
    have hcos : HasDerivAt (fun τ : ℝ => Real.cos (R.lcFreq * τ))
        (-(Real.sin (R.lcFreq * t) * R.lcFreq)) t := by
      have h := (Real.hasDerivAt_cos (R.lcFreq * t)).comp t hlin
      rwa [neg_mul] at h
    have hsin : HasDerivAt (fun τ : ℝ => Real.sin (R.lcFreq * τ))
        (Real.cos (R.lcFreq * t) * R.lcFreq) t :=
      (Real.hasDerivAt_sin (R.lcFreq * t)).comp t hlin
    have hcomb := (hcos.const_mul v₀).sub
      (hsin.const_mul (j₀ * Real.sqrt (R.effInductance / R.hubCap)))
    have hval : v₀ * -(Real.sin (R.lcFreq * t) * R.lcFreq) -
        j₀ * Real.sqrt (R.effInductance / R.hubCap) * (Real.cos (R.lcFreq * t) * R.lcFreq) =
        -(∑ i : Fin k, R.lcStarCurrent v₀ j₀ I_dark t i) / R.hubCap := by
      rw [hsumI t]
      have h1 : Real.sqrt (R.effInductance / R.hubCap) * R.lcFreq = R.hubCap⁻¹ := hsq1
      have h2 : Real.sqrt (R.hubCap / R.effInductance) / R.hubCap = R.lcFreq := by
        rw [← hsq4]; field_simp [hCpos.ne']
      calc
        v₀ * -(Real.sin (R.lcFreq * t) * R.lcFreq) -
            j₀ * Real.sqrt (R.effInductance / R.hubCap) * (Real.cos (R.lcFreq * t) * R.lcFreq)
            = -(v₀ * Real.sin (R.lcFreq * t) * R.lcFreq) -
                j₀ * Real.cos (R.lcFreq * t) * (Real.sqrt (R.effInductance / R.hubCap) * R.lcFreq) := by ring
        _ = -(v₀ * Real.sin (R.lcFreq * t) * (Real.sqrt (R.hubCap / R.effInductance) / R.hubCap)) -
              j₀ * Real.cos (R.lcFreq * t) * R.hubCap⁻¹ := by rw [h1, h2]
        _ = -(j₀ * Real.cos (R.lcFreq * t) +
              v₀ * Real.sqrt (R.hubCap / R.effInductance) * Real.sin (R.lcFreq * t)) / R.hubCap := by
            field_simp [hCpos.ne']; ring
    have hcomb' : HasDerivAt (fun τ => R.lcStarVoltage v₀ j₀ τ)
        (v₀ * -(Real.sin (R.lcFreq * t) * R.lcFreq) -
          j₀ * Real.sqrt (R.effInductance / R.hubCap) * (Real.cos (R.lcFreq * t) * R.lcFreq)) t :=
      hcomb
    rwa [hval] at hcomb'
  have hdI : ∀ (t : ℝ) (i : Fin k), HasDerivAt (fun τ => R.lcStarCurrent v₀ j₀ I_dark τ i)
      (R.lcStarVoltage v₀ j₀ t / R.arm i) t := fun t i => by
    have hlin : HasDerivAt (fun τ : ℝ => R.lcFreq * τ) R.lcFreq t := by
      simpa using (hasDerivAt_id t).const_mul R.lcFreq
    have hcos : HasDerivAt (fun τ : ℝ => Real.cos (R.lcFreq * τ))
        (-(Real.sin (R.lcFreq * t) * R.lcFreq)) t := by
      have h := (Real.hasDerivAt_cos (R.lcFreq * t)).comp t hlin
      rwa [neg_mul] at h
    have hsin : HasDerivAt (fun τ : ℝ => Real.sin (R.lcFreq * τ))
        (Real.cos (R.lcFreq * t) * R.lcFreq) t :=
      (Real.hasDerivAt_sin (R.lcFreq * t)).comp t hlin
    have hinner := (hcos.const_mul j₀).add
      (hsin.const_mul (v₀ * Real.sqrt (R.hubCap / R.effInductance)))
    have hcomb := (hinner.const_mul (ohmSplit R.toWeightedStar i)).const_add (I_dark i)
    have hval : ohmSplit R.toWeightedStar i *
        (j₀ * -(Real.sin (R.lcFreq * t) * R.lcFreq) +
          v₀ * Real.sqrt (R.hubCap / R.effInductance) * (Real.cos (R.lcFreq * t) * R.lcFreq)) =
        R.lcStarVoltage v₀ j₀ t / R.arm i := by
      unfold lcStarVoltage ohmSplit effInductance
      have ha : R.arm i ≠ 0 := (R.harm_pos i).ne'
      have h2 : Real.sqrt (R.hubCap / R.effInductance) * R.lcFreq = R.effInductance⁻¹ := hsq2
      calc
        R.toWeightedStar.effResistance / R.arm i *
            (j₀ * -(Real.sin (R.lcFreq * t) * R.lcFreq) +
              v₀ * Real.sqrt (R.hubCap / R.effInductance) * (Real.cos (R.lcFreq * t) * R.lcFreq))
            = (v₀ * Real.cos (R.lcFreq * t) *
                  (R.effInductance * (Real.sqrt (R.hubCap / R.effInductance) * R.lcFreq)) -
                j₀ * Real.sin (R.lcFreq * t) * (R.lcFreq * R.effInductance)) / R.arm i := by
              unfold effInductance; field_simp [ha]; ring
        _ = (v₀ * Real.cos (R.lcFreq * t) * (R.effInductance * R.effInductance⁻¹) -
              j₀ * Real.sin (R.lcFreq * t) * Real.sqrt (R.effInductance / R.hubCap)) / R.arm i := by
              rw [h2, hsq3]
        _ = (v₀ * Real.cos (R.lcFreq * t) -
              j₀ * Real.sqrt (R.effInductance / R.hubCap) * Real.sin (R.lcFreq * t)) / R.arm i := by
              rw [mul_inv_cancel₀ hLpos.ne']; ring
    have hcomb' : HasDerivAt (fun τ => R.lcStarCurrent v₀ j₀ I_dark τ i)
        (ohmSplit R.toWeightedStar i *
          (j₀ * -(Real.sin (R.lcFreq * t) * R.lcFreq) +
            v₀ * Real.sqrt (R.hubCap / R.effInductance) * (Real.cos (R.lcFreq * t) * R.lcFreq))) t :=
      hcomb
    rwa [hval] at hcomb'
  have hEnergy : ∀ t : ℝ, R.lcStarEnergy v₀ j₀ I_dark t =
      (1 / 2 : ℝ) * R.hubCap * v₀ ^ 2 +
      (1 / 2 : ℝ) * R.effInductance * j₀ ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin k, R.arm i * (I_dark i) ^ 2 := fun t => by
    unfold lcStarEnergy lcStarVoltage lcStarCurrent
    set A : ℝ := j₀ * Real.cos (R.lcFreq * t) +
      v₀ * Real.sqrt (R.hubCap / R.effInductance) * Real.sin (R.lcFreq * t)
    have hmag : (∑ i : Fin k, R.arm i * (I_dark i + ohmSplit R.toWeightedStar i * A) ^ 2) =
        (∑ i : Fin k, R.arm i * (I_dark i) ^ 2) + R.effInductance * A ^ 2 := by
      have hexp : ∀ i : Fin k,
          R.arm i * (I_dark i + ohmSplit R.toWeightedStar i * A) ^ 2 =
            R.arm i * (I_dark i) ^ 2 +
            (2 * R.effInductance * A) * I_dark i +
            (R.effInductance * A ^ 2) * ohmSplit R.toWeightedStar i := fun i => by
        have hohm : R.arm i * ohmSplit R.toWeightedStar i = R.effInductance := by
          unfold ohmSplit effInductance
          exact mul_div_cancel₀ _ (R.harm_pos i).ne'
        calc
          R.arm i * (I_dark i + ohmSplit R.toWeightedStar i * A) ^ 2
              = R.arm i * (I_dark i) ^ 2 +
                  2 * (R.arm i * ohmSplit R.toWeightedStar i) * A * I_dark i +
                  (R.arm i * ohmSplit R.toWeightedStar i) * ohmSplit R.toWeightedStar i * A ^ 2 := by ring
          _ = R.arm i * (I_dark i) ^ 2 +
                (2 * R.effInductance * A) * I_dark i +
                (R.effInductance * A ^ 2) * ohmSplit R.toWeightedStar i := by rw [hohm]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hdark, hprops.2.1]
      ring
    rw [hmag]
    have hsqLC : (Real.sqrt (R.effInductance / R.hubCap)) ^ 2 = R.effInductance / R.hubCap :=
      Real.sq_sqrt (div_nonneg hLpos.le hCpos.le)
    have hsqCL : (Real.sqrt (R.hubCap / R.effInductance)) ^ 2 = R.hubCap / R.effInductance :=
      Real.sq_sqrt (div_nonneg hCpos.le hLpos.le)
    have hprod_sq : R.hubCap * Real.sqrt (R.effInductance / R.hubCap) =
        R.effInductance * Real.sqrt (R.hubCap / R.effInductance) := by
      have h1 : (R.hubCap * Real.sqrt (R.effInductance / R.hubCap)) ^ 2 =
          R.hubCap * R.effInductance := by
        rw [mul_pow, hsqLC]; field_simp [hCpos.ne']
      have h2 : (R.effInductance * Real.sqrt (R.hubCap / R.effInductance)) ^ 2 =
          R.hubCap * R.effInductance := by
        rw [mul_pow, hsqCL]; field_simp [hLpos.ne']
      have hnonneg1 : 0 ≤ R.hubCap * Real.sqrt (R.effInductance / R.hubCap) := by positivity
      have hnonneg2 : 0 ≤ R.effInductance * Real.sqrt (R.hubCap / R.effInductance) := by positivity
      nlinarith [sq_nonneg (R.hubCap * Real.sqrt (R.effInductance / R.hubCap) -
        R.effInductance * Real.sqrt (R.hubCap / R.effInductance))]
    have htrig : Real.cos (R.lcFreq * t) ^ 2 + Real.sin (R.lcFreq * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hquad : R.hubCap * (v₀ * Real.cos (R.lcFreq * t) -
          j₀ * Real.sqrt (R.effInductance / R.hubCap) * Real.sin (R.lcFreq * t)) ^ 2 +
        R.effInductance * A ^ 2 =
        R.hubCap * v₀ ^ 2 + R.effInductance * j₀ ^ 2 := by
      dsimp only [A]
      calc
        R.hubCap * (v₀ * Real.cos (R.lcFreq * t) -
              j₀ * Real.sqrt (R.effInductance / R.hubCap) * Real.sin (R.lcFreq * t)) ^ 2 +
            R.effInductance * (j₀ * Real.cos (R.lcFreq * t) +
              v₀ * Real.sqrt (R.hubCap / R.effInductance) * Real.sin (R.lcFreq * t)) ^ 2
            = R.hubCap * v₀ ^ 2 * Real.cos (R.lcFreq * t) ^ 2 +
              R.effInductance * (Real.sqrt (R.hubCap / R.effInductance)) ^ 2 * v₀ ^ 2 *
                Real.sin (R.lcFreq * t) ^ 2 +
              R.effInductance * j₀ ^ 2 * Real.cos (R.lcFreq * t) ^ 2 +
              R.hubCap * (Real.sqrt (R.effInductance / R.hubCap)) ^ 2 * j₀ ^ 2 *
                Real.sin (R.lcFreq * t) ^ 2 +
              2 * v₀ * j₀ * Real.cos (R.lcFreq * t) * Real.sin (R.lcFreq * t) *
                (R.effInductance * Real.sqrt (R.hubCap / R.effInductance) -
                 R.hubCap * Real.sqrt (R.effInductance / R.hubCap)) := by ring
        _ = R.hubCap * v₀ ^ 2 * (Real.cos (R.lcFreq * t) ^ 2 + Real.sin (R.lcFreq * t) ^ 2) +
            R.effInductance * j₀ ^ 2 * (Real.cos (R.lcFreq * t) ^ 2 + Real.sin (R.lcFreq * t) ^ 2) := by
              rw [hsqLC, hsqCL, hprod_sq]
              field_simp [hCpos.ne', hLpos.ne']
              ring
        _ = R.hubCap * v₀ ^ 2 + R.effInductance * j₀ ^ 2 := by rw [htrig]; ring
    linarith
  refine ⟨hdV, hdI, hEnergy, fun t => by rw [hEnergy t, hEnergy 0], fun t => ?_⟩
  exact ⟨by simp [lcStarVoltage], fun i => by simp [lcStarCurrent]⟩

end ReactiveStar

end ReactiveStarNetwork

/-! ## Section 2: Quantum-Walk Resolvent, Period-Averaged Shadow, and Emergence of Resistance After the Cut -/

section ResolventAndCutEmergence

/-- Exact resolvent (Green's function) `G(z) = (z I - H_A)⁻¹` of `ResistanceWhole.starWalkHam S`
on `Option (Fin k)`:
`G(z) = z⁻¹ (I - Q) + (z / (z² - Ω²)) Q + (Ω / (z² - Ω²)) X`. -/
def starWalkResolvent {k : ℕ} (S : WeightedStar k) (z : ℂ) :
    Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
  let P_O : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (@hubState k) (star (@hubState k))
  let P_b : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (brightState S) (star (brightState S))
  let Q := P_O + P_b
  let X := Matrix.vecMulVec (@hubState k) (star (brightState S)) +
    Matrix.vecMulVec (brightState S) (star (@hubState k))
  let Ω : ℂ := (walkFreq S : ℂ)
  z⁻¹ • (1 - Q) + (z / (z ^ 2 - Ω ^ 2)) • Q + (Ω / (z ^ 2 - Ω ^ 2)) • X

/-- Helper: matrix product of two rank-1 operators `(u vᴴ) * (w zᴴ) = (vᴴ · w) • (u zᴴ)`. -/
private lemma vecMulVec_mul_vecMulVec' {ι : Type*} [Fintype ι] (u v w z : ι → ℂ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Helper: `starWalkHam S = Ω • (|O⟩⟨b| + |b⟩⟨O|)`. -/
private lemma starWalkHam_eq_rankTwo' {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    starWalkHam S =
      (walkFreq S : ℂ) •
        (Matrix.vecMulVec (@hubState k) (star (brightState S)) +
         Matrix.vecMulVec (brightState S) (star (@hubState k))) := by
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hsqrt_rel : ∀ i : Fin k,
      walkFreq S * Real.sqrt (ohmSplit S i) = Real.sqrt (S.arm i)⁻¹ := fun i => by
    unfold walkFreq ohmSplit
    rw [← Real.sqrt_mul (inv_nonneg.mpr hRpos.le)]
    congr 1
    field_simp [hRpos.ne', (S.harm_pos i).ne']
  ext u v
  cases u <;> cases v
  · simp [starWalkHam, hubState, brightState, Matrix.vecMulVec_apply]
  · simp only [starWalkHam, hubState, brightState, brightVec, Matrix.of_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, one_mul, zero_mul, add_zero,
      ← Complex.ofReal_mul, hsqrt_rel]
  · simp only [starWalkHam, hubState, brightState, brightVec, Matrix.of_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_one, star_zero, smul_eq_mul, mul_one, mul_zero, zero_add,
      ← Complex.ofReal_mul, hsqrt_rel]
  · simp [starWalkHam, hubState, brightState, Matrix.vecMulVec_apply]

/-- Abstract 2D `{Q, X}` resolvent inverse helper (scalar-abstracted for instant elaboration). -/
private lemma resolvent_algebra_mul_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q X : Matrix ι ι ℂ) (hQX : Q * X = X) (hXQ : X * Q = X) (hXX : X * X = Q)
    (z Ω a b c : ℂ)
    (hza : z * a = 1) (haz : a * z = 1)
    (hq : z * b - Ω * c = 1) (hq' : b * z - c * Ω = 1)
    (hx : z * c - Ω * b = 0) (hx' : c * z - b * Ω = 0) :
    (z • (1 : Matrix ι ι ℂ) - Ω • X) * (a • (1 - Q) + b • Q + c • X) = 1 ∧
    (a • (1 - Q) + b • Q + c • X) * (z • (1 : Matrix ι ι ℂ) - Ω • X) = 1 := by
  have hX1 : X * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hXQ, sub_self]
  have h1X : (1 - Q) * X = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQX, sub_self]
  constructor
  · calc
      (z • (1 : Matrix ι ι ℂ) - Ω • X) * (a • (1 - Q) + b • Q + c • X)
          = (z * a) • (1 - Q) + (z * b) • Q + (z * c) • X -
              ((Ω * a) • (X * (1 - Q)) + (Ω * b) • (X * Q) + (Ω * c) • (X * X)) := by
            simp only [Matrix.sub_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
              Matrix.one_mul]
            ext u v
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = (z * a) • (1 - Q) + (z * b) • Q + (z * c) • X -
            (0 + (Ω * b) • X + (Ω * c) • Q) := by rw [hX1, hXQ, hXX, smul_zero]
      _ = 1 := by
            ext u v
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
              smul_eq_mul]
            calc
              z * a * ((1 : Matrix ι ι ℂ) u v - Q u v) + z * b * Q u v + z * c * X u v -
                (0 + Ω * b * X u v + Ω * c * Q u v)
                  = (z * a) * (1 : Matrix ι ι ℂ) u v + (z * b - Ω * c - z * a) * Q u v +
                    (z * c - Ω * b) * X u v := by ring
              _ = (1 : Matrix ι ι ℂ) u v := by rw [hza, hq, hx]; ring
  · calc
      (a • (1 - Q) + b • Q + c • X) * (z • (1 : Matrix ι ι ℂ) - Ω • X)
          = (a * z) • (1 - Q) + (b * z) • Q + (c * z) • X -
              ((a * Ω) • ((1 - Q) * X) + (b * Ω) • (Q * X) + (c * Ω) • (X * X)) := by
            simp only [Matrix.mul_sub, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
              Matrix.mul_one]
            ext u v
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = (a * z) • (1 - Q) + (b * z) • Q + (c * z) • X -
            (0 + (b * Ω) • X + (c * Ω) • Q) := by rw [h1X, hQX, hXX, smul_zero]
      _ = 1 := by
            ext u v
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
              smul_eq_mul]
            calc
              a * z * ((1 : Matrix ι ι ℂ) u v - Q u v) + b * z * Q u v + c * z * X u v -
                (0 + b * Ω * X u v + c * Ω * Q u v)
                  = (a * z) * (1 : Matrix ι ι ℂ) u v + (b * z - c * Ω - a * z) * Q u v +
                    (c * z - b * Ω) * X u v := by ring
              _ = (1 : Matrix ι ι ℂ) u v := by rw [haz, hq', hx']; ring

private lemma resolvent_algebra_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q X : Matrix ι ι ℂ) (hQX : Q * X = X) (hXQ : X * Q = X) (hXX : X * X = Q)
    {z Ω : ℂ} (hz : z ≠ 0) (hden : z ^ 2 - Ω ^ 2 ≠ 0) :
    (z • (1 : Matrix ι ι ℂ) - Ω • X) *
      (z⁻¹ • (1 - Q) + (z / (z ^ 2 - Ω ^ 2)) • Q + (Ω / (z ^ 2 - Ω ^ 2)) • X) = 1 ∧
    (z⁻¹ • (1 - Q) + (z / (z ^ 2 - Ω ^ 2)) • Q + (Ω / (z ^ 2 - Ω ^ 2)) • X) *
      (z • (1 : Matrix ι ι ℂ) - Ω • X) = 1 :=
  resolvent_algebra_mul_scalar Q X hQX hXQ hXX z Ω z⁻¹ (z / (z ^ 2 - Ω ^ 2)) (Ω / (z ^ 2 - Ω ^ 2))
    (mul_inv_cancel₀ hz) (inv_mul_cancel₀ hz)
    (by field_simp [hden]) (by field_simp [hden])
    (by field_simp [hden]; ring) (by field_simp [hden]; ring)

/-- **Exact Resolvent–Impedance Bridge for the Coherent Quantum Walk:**
for every `k ≥ 1` and `S : WeightedStar k`:
1. Away from the spectrum `{0, ± Ω}`, `starWalkResolvent S z` is the exact two-sided inverse of
   `z • 1 - starWalkHam S`;
2. The hub-to-hub Green's function is `G_OO(z) = z / (z² - Ω²)`;
3. **Exact LC Impedance Identity:** at unit hub capacitance `C_O = 1`, Wick-rotating `z = i s`
   recovers the lossless LC impedance identically:
   `i · G_OO(i s) = (ReactiveStar.ofWeightedStar S).lcImpedance s`;
4. **DC Resolvent Derivative:** `HasDerivAt (fun z => G_OO(z)) (-R_eff(O, ∂S)) 0`;
5. **Hub-to-leaf Green's weights:** for `z² ≠ Ω²`, `‖G_{i O}(z)‖² / ∑_j ‖G_{j O}(z)‖² = θ*_i`,
   so the Kirchhoff/Ohm split lives already inside the lossless resolvent. -/
theorem starWalkResolvent_spec {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    (∀ z : ℂ, z ≠ 0 → z ^ 2 - (walkFreq S : ℂ) ^ 2 ≠ 0 →
      (z • (1 : Matrix (Option (Fin k)) (Option (Fin k)) ℂ) - starWalkHam S) *
        starWalkResolvent S z = 1 ∧
      starWalkResolvent S z *
        (z • (1 : Matrix (Option (Fin k)) (Option (Fin k)) ℂ) - starWalkHam S) = 1) ∧
    (∀ z : ℂ, starWalkResolvent S z none none = z / (z ^ 2 - (walkFreq S : ℂ) ^ 2)) ∧
    (∀ s : ℂ, Complex.I * starWalkResolvent S (Complex.I * s) none none =
      (ReactiveStar.ofWeightedStar S).lcImpedance s) ∧
    HasDerivAt (fun z : ℂ => starWalkResolvent S z none none) (-(S.effResistance : ℂ)) 0 ∧
    (∀ (z : ℂ) (i : Fin k), z ^ 2 - (walkFreq S : ℂ) ^ 2 ≠ 0 →
      Complex.normSq (starWalkResolvent S z (some i) none) /
        (∑ j : Fin k, Complex.normSq (starWalkResolvent S z (some j) none)) =
        ohmSplit S i) := by
  have horth := hubState_brightState_orthonormal hk S
  have hfreq := walkFreq_sq hk S
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hprops := ohmSplit_props hk S
  set P_O : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (@hubState k) (star (@hubState k))
  set P_b : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (brightState S) (star (brightState S))
  set Q : Matrix (Option (Fin k)) (Option (Fin k)) ℂ := P_O + P_b
  set X : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (@hubState k) (star (brightState S)) +
    Matrix.vecMulVec (brightState S) (star (@hubState k))
  set Ω : ℂ := (walkFreq S : ℂ)
  have hQ_X : Q * X = X := by
    simp [Q, X, P_O, P_b, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec',
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2]
  have hX_Q : X * Q = X := by
    simp [Q, X, P_O, P_b, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec',
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2, add_comm]
  have hX_X : X * X = Q := by
    simp [Q, X, P_O, P_b, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec',
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2, add_comm]
  have hH : starWalkHam S = Ω • X := starWalkHam_eq_rankTwo' hk S
  have hGOO : ∀ z : ℂ, starWalkResolvent S z none none = z / (z ^ 2 - Ω ^ 2) := fun z => by
    unfold starWalkResolvent
    simp [Matrix.vecMulVec_apply, hubState, brightState, Ω]
  have hGiO : ∀ (z : ℂ) (i : Fin k), starWalkResolvent S z (some i) none =
      (Ω / (z ^ 2 - Ω ^ 2)) * (Real.sqrt (ohmSplit S i) : ℂ) := fun z i => by
    unfold starWalkResolvent
    simp [Matrix.vecMulVec_apply, hubState, brightState, brightVec, Ω]
  have hinv : ∀ z : ℂ, z ≠ 0 → z ^ 2 - Ω ^ 2 ≠ 0 →
      (z • (1 : Matrix (Option (Fin k)) (Option (Fin k)) ℂ) - starWalkHam S) *
        starWalkResolvent S z = 1 ∧
      starWalkResolvent S z *
        (z • (1 : Matrix (Option (Fin k)) (Option (Fin k)) ℂ) - starWalkHam S) = 1 := by
    intro z hz hden
    rw [hH]
    exact resolvent_algebra_mul Q X hQ_X hX_Q hX_X hz hden
  refine ⟨hinv, hGOO, fun s => ?_, ?_, fun z i hden => ?_⟩
  · rw [hGOO (Complex.I * s)]
    unfold ReactiveStar.lcImpedance ReactiveStar.ofWeightedStar ReactiveStar.effInductance
    have hOm2 : Ω ^ 2 = (S.effResistance : ℂ)⁻¹ := by
      dsimp only [Ω]; rw [← Complex.ofReal_pow, hfreq.1, Complex.ofReal_inv]
    have hRne : (S.effResistance : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    have hI2 : (Complex.I * s) ^ 2 = -(s ^ 2) := by
      calc (Complex.I * s) ^ 2 = Complex.I ^ 2 * s ^ 2 := by ring
        _ = -(s ^ 2) := by rw [Complex.I_sq]; ring
    rw [hI2, hOm2]
    have hnum : Complex.I * (Complex.I * s) = -s := by
      calc Complex.I * (Complex.I * s) = Complex.I ^ 2 * s := by ring
        _ = -s := by rw [Complex.I_sq]; ring
    rw [← mul_div_assoc, hnum]
    simp only [mul_one]
    have hfac : -s ^ 2 - (S.effResistance : ℂ)⁻¹ =
        -(1 + s ^ 2 * (S.effResistance : ℂ)) * (S.effResistance : ℂ)⁻¹ := by
      field_simp [hRne]; ring
    rw [hfac]
    by_cases h0 : 1 + s ^ 2 * (S.effResistance : ℂ) = 0
    · simp [h0]
    · field_simp [hRne, h0]
  · have hfun : (fun z : ℂ => starWalkResolvent S z none none) =
        fun z : ℂ => z / (z ^ 2 - Ω ^ 2) := funext hGOO
    rw [hfun]
    have hOm2 : Ω ^ 2 = (S.effResistance : ℂ)⁻¹ := by
      dsimp only [Ω]; rw [← Complex.ofReal_pow, hfreq.1, Complex.ofReal_inv]
    have hOm2ne : -(Ω ^ 2) ≠ 0 := by
      rw [hOm2]
      exact neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne'))
    have hden_d : HasDerivAt (fun z : ℂ => z ^ 2 - Ω ^ 2) (2 * (0 : ℂ)) 0 := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) (2 * (0 : ℂ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℂ)
      simpa using hsq.sub_const (Ω ^ 2)
    have hq := (hasDerivAt_id (0 : ℂ)).fun_div hden_d (by simpa using hOm2ne)
    have hval : (1 * ((0 : ℂ) ^ 2 - Ω ^ 2) - id (0 : ℂ) * (2 * 0)) / ((0 : ℂ) ^ 2 - Ω ^ 2) ^ 2 =
        -(S.effResistance : ℂ) := by
      rw [hOm2]
      have hRne : (S.effResistance : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
      simp only [id_eq, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_sub, one_mul, mul_zero,
        sub_zero, neg_sq]
      field_simp [hRne]
    rw [hval] at hq
    exact hq
  · rw [hGiO z i]
    have hterm : ∀ j : Fin k, Complex.normSq (starWalkResolvent S z (some j) none) =
        Complex.normSq (Ω / (z ^ 2 - Ω ^ 2)) * ohmSplit S j := fun j => by
      rw [hGiO z j, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hprops.1 j).le]
    have hsum : (∑ j : Fin k, Complex.normSq (starWalkResolvent S z (some j) none)) =
        Complex.normSq (Ω / (z ^ 2 - Ω ^ 2)) := by
      simp_rw [hterm, ← Finset.mul_sum, hprops.2.1, mul_one]
    have hc_ne : Complex.normSq (Ω / (z ^ 2 - Ω ^ 2)) ≠ 0 := by
      rw [ne_eq, Complex.normSq_eq_zero]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr hfreq.2.ne') hden
    rw [hsum, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hprops.1 i).le]
    exact mul_div_cancel_left₀ _ hc_ne

/-- **Unitary Conservation & Period-Averaged Shadow of the Coherent Quantum Walk:**
evolving `|ψ(t)⟩ = U(t)|O⟩` under the lossless CTQW on `WeightedStar k` (`k ≥ 1`):
1. The state norm and purity `Tr(ρ(t)²)` stay identically `1` for all `t ∈ ℝ` (zero decoherence);
2. Expected squared energy `⟨ψ(t)|H_A²|ψ(t)⟩ = Ω² = R_eff(O, ∂S)⁻¹` is strictly conserved;
3. Over one full oscillation period `T = 2π / Ω`, the exact time-averaged exit probabilities are
   `p̄(O → O) = 1/2` and `p̄(O → i) = (1/2) θ*_i` (`i ∈ Fin k`), so the conditional time-averaged
   leaf distribution is `θ*_i = R_eff / a_i`, and its arm-weighted quadratic sum equals `R_eff`. -/
theorem starWalk_unitary_conservation_and_period_average {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    let ψ := fun t : ℝ => starWalkEvolution S t *ᵥ (@hubState k)
    let T : ℝ := 2 * Real.pi / walkFreq S
    (∀ t : ℝ, star (ψ t) ⬝ᵥ ψ t = 1) ∧
    (∀ t : ℝ, (Matrix.vecMulVec (ψ t) (star (ψ t)) *
      Matrix.vecMulVec (ψ t) (star (ψ t))).trace = 1) ∧
    (∀ t : ℝ, star (ψ t) ⬝ᵥ (starWalkHam S *ᵥ (starWalkHam S *ᵥ ψ t)) =
      (S.effResistance⁻¹ : ℂ)) ∧
    ((1 / T) * ∫ t in (0 : ℝ)..T, Complex.normSq (ψ t none) = (1 / 2 : ℝ)) ∧
    (∀ i : Fin k, (1 / T) * ∫ t in (0 : ℝ)..T, Complex.normSq (ψ t (some i)) =
      (1 / 2 : ℝ) * ohmSplit S i) ∧
    (∑ i : Fin k, S.arm i *
      (((1 / T) * ∫ t in (0 : ℝ)..T, Complex.normSq (ψ t (some i))) / (1 / 2 : ℝ)) ^ 2 =
      S.effResistance) := by
  dsimp only
  have hdyn := star_quantum_walk_exact_dynamics hk S
  have hact := starWalkHam_action_and_dark_state hk S
  have horth := hubState_brightState_orthonormal hk S
  have hfreq := walkFreq_sq hk S
  have hprops := ohmSplit_props hk S
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  set ψ := fun t : ℝ => starWalkEvolution S t *ᵥ (@hubState k)
  set T : ℝ := 2 * Real.pi / walkFreq S
  have hTpos : 0 < T := div_pos (by positivity) hfreq.2
  have hψ : ∀ t : ℝ, ψ t = (Real.cos (walkFreq S * t) : ℂ) • (@hubState k) -
      (Complex.I * (Real.sin (walkFreq S * t) : ℂ)) • brightState S := hdyn.2.2.2.2.1
  have hnorm : ∀ t : ℝ, star (ψ t) ⬝ᵥ ψ t = 1 := fun t => by
    rw [hψ t]
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, horth.1, horth.2.1, horth.2.2.1, horth.2.2.2, smul_eq_mul,
      mul_zero, mul_one, sub_zero, zero_sub]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (Real.cos (walkFreq S * t) : ℂ) * (Real.cos (walkFreq S * t) : ℂ) -
          Complex.I * (Real.sin (walkFreq S * t) : ℂ) *
            -(-Complex.I * (Real.sin (walkFreq S * t) : ℂ))
          = (Real.cos (walkFreq S * t) : ℂ) ^ 2 -
              Complex.I ^ 2 * (Real.sin (walkFreq S * t) : ℂ) ^ 2 := by ring
      _ = ((Real.cos (walkFreq S * t) ^ 2 + Real.sin (walkFreq S * t) ^ 2 : ℝ) : ℂ) := by
            rw [hI2]; push_cast; ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq]; exact Complex.ofReal_one
  have hpurity : ∀ t : ℝ, (Matrix.vecMulVec (ψ t) (star (ψ t)) *
      Matrix.vecMulVec (ψ t) (star (ψ t))).trace = 1 := fun t => by
    rw [vecMulVec_mul_vecMulVec', hnorm t, one_smul]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]
    have hcomm : (∑ u : Option (Fin k), ψ t u * star (ψ t) u) = star (ψ t) ⬝ᵥ ψ t := by
      unfold dotProduct
      exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    rw [hcomm, hnorm t]
  have hH2 : ∀ t : ℝ, star (ψ t) ⬝ᵥ (starWalkHam S *ᵥ (starWalkHam S *ᵥ ψ t)) =
      (S.effResistance⁻¹ : ℂ) := fun t => by
    have hstep1 : starWalkHam S *ᵥ ψ t =
        (walkFreq S : ℂ) • ((Real.cos (walkFreq S * t) : ℂ) • brightState S -
          (Complex.I * (Real.sin (walkFreq S * t) : ℂ)) • (@hubState k)) := by
      rw [hψ t, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hact.1, hact.2.1]
      ext u
      simp [Pi.smul_apply, Pi.sub_apply]
      ring
    have hstep2 : starWalkHam S *ᵥ (starWalkHam S *ᵥ ψ t) =
        ((walkFreq S : ℂ) ^ 2) • ψ t := by
      rw [hstep1, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hact.1, hact.2.1, hψ t]
      ext u
      simp [Pi.smul_apply, Pi.sub_apply]
      ring
    rw [hstep2, dotProduct_smul, hnorm t, smul_eq_mul, mul_one, ← Complex.ofReal_pow, hfreq.1,
      Complex.ofReal_inv]
  have hcos_int : ∫ t in (0 : ℝ)..T, Real.cos (walkFreq S * t) ^ 2 = T / 2 := by
    let F : ℝ → ℝ := fun t => t / 2 + Real.sin (2 * walkFreq S * t) / (4 * walkFreq S)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (Real.cos (walkFreq S * t) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have hlin : HasDerivAt (fun x : ℝ => 2 * walkFreq S * x) (2 * walkFreq S) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * walkFreq S)
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * walkFreq S * x) / (4 * walkFreq S))
          (Real.cos (2 * walkFreq S * t) * (2 * walkFreq S) / (4 * walkFreq S)) t :=
        ((Real.hasDerivAt_sin (2 * walkFreq S * t)).comp t hlin).div_const (4 * walkFreq S)
      have hadd := h1.add h2
      have hval : 1 / 2 + Real.cos (2 * walkFreq S * t) * (2 * walkFreq S) / (4 * walkFreq S) =
          Real.cos (walkFreq S * t) ^ 2 := by
        have h2a : 2 * walkFreq S * t = 2 * (walkFreq S * t) := by ring
        rw [h2a, Real.cos_two_mul]
        field_simp [hfreq.2.ne']
        ring
      rwa [hval] at hadd
    have hint : IntervalIntegrable (fun t => Real.cos (walkFreq S * t) ^ 2) MeasureTheory.volume 0 T :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have harg : 2 * walkFreq S * T = 4 * Real.pi := by
      dsimp only [T]; field_simp [hfreq.2.ne']; ring
    have hsin4 : Real.sin (4 * Real.pi) = 0 := by
      have : (4 * Real.pi : ℝ) = (4 : ℤ) * Real.pi := by push_cast; ring
      rw [this]; exact Real.sin_int_mul_pi 4
    dsimp only [F]
    rw [harg, hsin4]
    simp
  have hsin_int : ∫ t in (0 : ℝ)..T, Real.sin (walkFreq S * t) ^ 2 = T / 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 T :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t => Real.cos (walkFreq S * t) ^ 2) MeasureTheory.volume 0 T :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
    have hrew : (fun t => Real.sin (walkFreq S * t) ^ 2) =
        fun t => 1 - Real.cos (walkFreq S * t) ^ 2 := by
      funext t; linarith [Real.sin_sq_add_cos_sq (walkFreq S * t)]
    rw [hrew, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_zero, hcos_int]
    ring
  have havgO : (1 / T) * ∫ t in (0 : ℝ)..T, Complex.normSq (ψ t none) = (1 / 2 : ℝ) := by
    have hpt : (fun t => Complex.normSq (ψ t none)) = fun t => Real.cos (walkFreq S * t) ^ 2 := by
      funext t
      rw [hψ t]
      simp only [Pi.sub_apply, Pi.smul_apply, hubState, brightState, smul_eq_mul, mul_one,
        mul_zero, sub_zero, Complex.normSq_ofReal]
      ring
    rw [hpt, hcos_int]
    field_simp [hTpos.ne']
  have havgi : ∀ i : Fin k, (1 / T) * ∫ t in (0 : ℝ)..T, Complex.normSq (ψ t (some i)) =
      (1 / 2 : ℝ) * ohmSplit S i := fun i => by
    have hpt : (fun t => Complex.normSq (ψ t (some i))) =
        fun t => ohmSplit S i * Real.sin (walkFreq S * t) ^ 2 := by
      funext t
      rw [hψ t]
      simp only [Pi.sub_apply, Pi.smul_apply, hubState, brightState, brightVec, smul_eq_mul,
        mul_zero, zero_sub]
      rw [Complex.normSq_neg, map_mul, map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal,
        Complex.normSq_ofReal, Real.mul_self_sqrt (hprops.1 i).le]
      ring
    rw [hpt, intervalIntegral.integral_const_mul, hsin_int]
    field_simp [hTpos.ne']
  refine ⟨hnorm, hpurity, hH2, havgO, havgi, ?_⟩
  have hterm : ∀ i : Fin k,
      S.arm i *
        (((1 / T) * ∫ t in (0 : ℝ)..T, Complex.normSq (ψ t (some i))) / (1 / 2 : ℝ)) ^ 2 =
        S.arm i * (ohmSplit S i) ^ 2 := fun i => by
    rw [havgi i]
    have hdiv : (1 / 2 : ℝ) * ohmSplit S i / (1 / 2 : ℝ) = ohmSplit S i := by ring
    rw [hdiv]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  exact ((star_thomson_principle hk S (ohmSplit S) hprops.2.1).2.2).mpr rfl

/-- Damped (cut-coupled) RLC star driving-point impedance with arm resistance `R_i = γ a_i`
(`γ ≥ 0` dissipative cut rate) in series with lossless arm inductance `L_i = a_i`, shunted by hub
capacitance `C_O`:
`Z_γ(s) = ((s + γ) L_eff) / (1 + s (s + γ) L_eff C_O)`. -/
def dampedLCImpedance {k : ℕ} (R : ReactiveStar k) (γ : ℝ) (s : ℂ) : ℂ :=
  ((s + (γ : ℂ)) * (R.effInductance : ℂ)) /
    (1 + s * (s + (γ : ℂ)) * ((R.effInductance * R.hubCap : ℝ) : ℂ))

/-- **Emergence of Effective Resistance Only After the Dissipative Cut:**
comparing the lossless whole (`γ = 0`) against the cut-coupled network (`γ > 0`):
1. At `γ = 0` (no cut), `Z_0(s) = Z_LC(s)`, dissipation vanishes (`Re Z_0(i ω) = 0`), and DC
   resistance vanishes (`Z_0(0) = 0`);
2. For every `γ > 0` (dissipative cut active), the real part on the entire real-frequency axis is
   strictly positive (`Re Z_γ(i ω) = γ R_eff / ((1 - ω² L_eff C_O)² + (γ ω L_eff C_O)²) > 0`),
   and the exact DC limit is `Z_γ(0) = γ R_eff(O, ∂S) > 0` (`= R_eff` at `γ = 1`);
3. **Vanishing-cut normalized DC limit vs. lossless DC slope:**
   `lim_{γ → 0⁺} Z_γ(0) / γ = R_eff(O, ∂S) = Z'_0(0)`, whereas `lim_{ω → 0} Z_0(i ω) = 0` —
   showing resistance appears ONLY when `γ > 0` (the dissipative cut) turns on, while its exact
   magnitude is fixed upstream by the lossless reactive slope `L_eff = Z'_0(0)`. -/
theorem damped_vs_lossless_emergence {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) :
    (∀ s : ℂ, dampedLCImpedance R 0 s = R.lcImpedance s) ∧
    (∀ ω : ℝ, (dampedLCImpedance R 0 (Complex.I * (ω : ℂ))).re = 0) ∧
    dampedLCImpedance R 0 0 = 0 ∧
    (∀ γ : ℝ, 0 < γ →
      dampedLCImpedance R γ 0 = ((γ * R.toWeightedStar.effResistance : ℝ) : ℂ) ∧
      (∀ ω : ℝ,
        (dampedLCImpedance R γ (Complex.I * (ω : ℂ))).re =
          γ * R.effInductance /
            ((1 - ω ^ 2 * (R.effInductance * R.hubCap)) ^ 2 +
              (γ * ω * (R.effInductance * R.hubCap)) ^ 2) ∧
        0 < (dampedLCImpedance R γ (Complex.I * (ω : ℂ))).re)) ∧
    dampedLCImpedance R 1 0 = (R.toWeightedStar.effResistance : ℂ) ∧
    Tendsto (fun γ : ℝ => (dampedLCImpedance R γ 0).re / γ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds R.toWeightedStar.effResistance) := by
  have hLpos : 0 < R.effInductance := R.effInductance_pos hk
  have hCpos : 0 < R.hubCap := R.hhubCap
  have h0 : ∀ s : ℂ, dampedLCImpedance R 0 s = R.lcImpedance s := fun s => by
    unfold dampedLCImpedance ReactiveStar.lcImpedance
    simp [sq]
  have hRe0 : ∀ ω : ℝ, (dampedLCImpedance R 0 (Complex.I * (ω : ℂ))).re = 0 := fun ω => by
    rw [h0]; exact ((R.lcImpedance_lossless_foster hk).2.1 ω).2
  have hDC0 : dampedLCImpedance R 0 0 = 0 := by
    rw [h0]; exact (R.lcImpedance_dc_slope_eq_effResistance hk).1
  have hpos : ∀ γ : ℝ, 0 < γ →
      dampedLCImpedance R γ 0 = ((γ * R.toWeightedStar.effResistance : ℝ) : ℂ) ∧
      (∀ ω : ℝ,
        (dampedLCImpedance R γ (Complex.I * (ω : ℂ))).re =
          γ * R.effInductance /
            ((1 - ω ^ 2 * (R.effInductance * R.hubCap)) ^ 2 +
              (γ * ω * (R.effInductance * R.hubCap)) ^ 2) ∧
        0 < (dampedLCImpedance R γ (Complex.I * (ω : ℂ))).re) := by
    intro γ hγ
    refine ⟨by simp [dampedLCImpedance, ReactiveStar.effInductance], fun ω => ?_⟩
    set c : ℝ := R.effInductance * R.hubCap
    set a : ℝ := 1 - ω ^ 2 * c
    set b : ℝ := γ * ω * c
    have hab : 0 < a ^ 2 + b ^ 2 := by
      by_cases hω : ω = 0
      · subst hω; dsimp only [a, b]; norm_num
      · have hb : 0 < b ^ 2 := by
          have : b ≠ 0 := mul_ne_zero (mul_ne_zero hγ.ne' hω) (mul_pos hLpos hCpos).ne'
          exact sq_pos_of_ne_zero this
        linarith [sq_nonneg a]
    have hnum_eq : ((Complex.I * (ω : ℂ) + (γ : ℂ)) * (R.effInductance : ℂ)) =
        ((γ * R.effInductance : ℝ) : ℂ) + Complex.I * ((ω * R.effInductance : ℝ) : ℂ) := by
      push_cast; ring
    have hden_eq : (1 + Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ) + (γ : ℂ)) * (c : ℂ)) =
        (a : ℂ) + Complex.I * (b : ℂ) := by
      dsimp only [a, b]
      calc
        1 + Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ) + (γ : ℂ)) * (c : ℂ)
            = 1 + Complex.I ^ 2 * (ω : ℂ) ^ 2 * (c : ℂ) +
                Complex.I * ((γ : ℂ) * (ω : ℂ) * (c : ℂ)) := by ring
        _ = ((1 - ω ^ 2 * c : ℝ) : ℂ) + Complex.I * ((γ * ω * c : ℝ) : ℂ) := by
              rw [Complex.I_sq]; push_cast; ring
    have hRe : (dampedLCImpedance R γ (Complex.I * (ω : ℂ))).re =
        γ * R.effInductance / (a ^ 2 + b ^ 2) := by
      unfold dampedLCImpedance
      change (((Complex.I * (ω : ℂ) + (γ : ℂ)) * (R.effInductance : ℂ)) /
        (1 + Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ) + (γ : ℂ)) * (c : ℂ))).re = _
      rw [hnum_eq, hden_eq, Complex.div_re]
      have hnsq : Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
        rw [Complex.normSq_apply]
        simp [sq]
      rw [hnsq]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
        one_mul, add_zero, zero_add]
      have hsimp : γ * R.effInductance * a + ω * R.effInductance * b = γ * R.effInductance := by
        dsimp only [a, b]; ring
      field_simp [hab.ne']
      linarith
    exact ⟨hRe, by rw [hRe]; exact div_pos (mul_pos hγ hLpos) hab⟩
  have h1 : dampedLCImpedance R 1 0 = (R.toWeightedStar.effResistance : ℂ) := by
    have := (hpos 1 one_pos).1
    simpa using this
  have hlim : Tendsto (fun γ : ℝ => (dampedLCImpedance R γ 0).re / γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds R.toWeightedStar.effResistance) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγpos : 0 < γ := hγ
    rw [(hpos γ hγpos).1, Complex.ofReal_re, mul_div_cancel_left₀ _ hγpos.ne']
  exact ⟨h0, hRe0, hDC0, hpos, h1, hlim⟩

end ResolventAndCutEmergence

/-! ## Section 3: The `k`-Fold Interfering Whole vs. Record Collapse & Exact Status of `λ = 1` -/

section KFoldAndLambdaOne

/-- Bright-coupling linear functional on `Fin k → ℂ`: `v ↦ ∑_i √(a_i⁻¹) v_i`. -/
def brightFunctional {k : ℕ} (S : WeightedStar k) : (Fin k → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun v => ∑ i : Fin k, (Real.sqrt (S.arm i)⁻¹ : ℂ) * v i
  map_add' := fun u v => by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun c v => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The complex dark (circulating-current) boundary subspace of `WeightedStar k`:
`𝒟(S) = { v : Fin k → ℂ | ∑_i √(a_i⁻¹) v_i = 0 }`, the exact kernel of the bright-mode coupling. -/
def darkSubspace {k : ℕ} (S : WeightedStar k) : Submodule ℂ (Fin k → ℂ) :=
  LinearMap.ker (brightFunctional S)

/-- **Exact Dimension of the Interfering Dark Subspace (`dim_ℂ 𝒟(S) = k - 1`):**
for every `k ≥ 1` and `S : WeightedStar k`, the lossless boundary space `ℂ^k` decomposes into the
`1`-dimensional coupled bright mode plus a `(k - 1)`-dimensional dark subspace built by complex
phase cancellation (`¬ ZeroSumFree ℂ`). -/
theorem darkSubspace_finrank_eq {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    Module.finrank ℂ (darkSubspace S) = k - 1 := by
  have hsurj : Function.Surjective (brightFunctional S) := by
    intro w
    let i₀ : Fin k := ⟨0, by omega⟩
    have hcpos : 0 < Real.sqrt (S.arm i₀)⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr (S.harm_pos i₀))
    have hcne : (Real.sqrt (S.arm i₀)⁻¹ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
    refine ⟨fun i => if i = i₀ then w / (Real.sqrt (S.arm i₀)⁻¹ : ℂ) else 0, ?_⟩
    change ∑ i : Fin k, (Real.sqrt (S.arm i)⁻¹ : ℂ) *
      (if i = i₀ then w / (Real.sqrt (S.arm i₀)⁻¹ : ℂ) else 0) = w
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]
      exact mul_div_cancel₀ _ hcne
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hrange : LinearMap.range (brightFunctional S) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (brightFunctional S)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  unfold darkSubspace
  omega

/-- **ZeroSumFree Record Obstruction (No Dark Subspace Without Cancellation):**
in any `ZeroSumFree` commutative additive monoid `M` (such as the record Boltzmann/tropical
semirings in `Unification.Dequantization`), a finite sum of terms vanishes iff every term vanishes;
hence no nonzero dark/circulating mode exists in a `ZeroSumFree` carrier. -/
theorem zeroSumFree_no_dark_mode {M : Type*} [AddCommMonoid M] (hM : ZeroSumFree M) {k : ℕ}
    (v : Fin k → M) (hsum : (∑ i : Fin k, v i) = 0) :
    ∀ i : Fin k, v i = 0 := by
  intro i
  have hsplit : v i + ∑ j ∈ Finset.univ.erase i, v j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  exact (hM _ _ hsplit).1

/-- Effective copy multiplier `λ(S, f)` of `R_eff(O, ∂S)` surviving under an arbitrary partition
block-diagonalisation cut `f : Fin k → B`:
`λ(S, f) = ∑_{i, j : f i = f j} θ*_j = ∑_b |f⁻¹(b)| · Θ(f⁻¹(b))`. -/
def partitionPinchFactor {k : ℕ} {B : Type*} [DecidableEq B]
    (S : WeightedStar k) (f : Fin k → B) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, if f i = f j then ohmSplit S j else 0

/-- **Exact Partition-Pinched Arm-Weighted Purity Theorem (`1 ≤ λ(S, f) ≤ k`):**
for every `k ≥ 1`, `S : WeightedStar k`, and partition cut `f : Fin k → B`:
1. Exact formula: `Re Tr(A (pinch_f ρ_b)²) = λ(S, f) · R_eff(O, ∂S)`;
2. Exact bounds: `1 ≤ λ(S, f) ≤ k`;
3. **Characterization of `λ = 1`:** `λ(S, f) = 1 ↔ Function.Injective f` (complete arm-resolving
   classical cut, keeping `1 × 1` diagonal blocks only);
4. **Characterization of `λ = k`:** `λ(S, f) = k ↔ ∀ i j, f i = f j` (no cut — full coherent whole);
5. **Single-arm block accounting:** each individual diagonal arm block `P_i ρ_b P_i` carries
   exactly `1 · R_eff(O, ∂S)` in `Re Tr(A ·)` (`k` arms ⇒ `k R_eff` in the coherent whole;
   complete pinching averages them with weights `θ*_i` to keep `1 · R_eff`). -/
theorem partition_pinch_weighted_purity {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (hk : 1 ≤ k) (S : WeightedStar k) (f : Fin k → B) :
    let ρ_b := brightDensity hk S
    let ρ_f := MeasurementAsErasure.pinchDensity f ρ_b
    let A : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (S.arm i : ℂ))
    ((A * (ρ_f.mat * ρ_f.mat)).trace).re = partitionPinchFactor S f * S.effResistance ∧
    1 ≤ partitionPinchFactor S f ∧
    partitionPinchFactor S f ≤ (k : ℝ) ∧
    (partitionPinchFactor S f = 1 ↔ Function.Injective f) ∧
    (partitionPinchFactor S f = (k : ℝ) ↔ ∀ i j : Fin k, f i = f j) ∧
    (∀ i : Fin k,
      let P_i : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun j => if j = i then 1 else 0)
      ((A * (P_i * ρ_b.mat * P_i)).trace).re = S.effResistance) := by
  dsimp only
  set ρ_b := brightDensity hk S
  set ρ_f := MeasurementAsErasure.pinchDensity f ρ_b
  set A : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (S.arm i : ℂ))
  have hprops := ohmSplit_props hk S
  have htr : ((A * (ρ_f.mat * ρ_f.mat)).trace).re =
      partitionPinchFactor S f * S.effResistance := by
    simp only [A, Matrix.trace, Matrix.diag, Complex.re_sum]
    simp_rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have hrow : ∀ i : Fin k,
        ((S.arm i : ℂ) * ∑ j : Fin k, ρ_f.mat i j * ρ_f.mat j i).re =
          (∑ j : Fin k, if f i = f j then ohmSplit S j else 0) * S.effResistance := fun i => by
      rw [Finset.mul_sum, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ρ_f, MeasurementAsErasure.pinchDensity_mat, MeasurementAsErasure.pinch_apply,
        ρ_b, brightDensity, Matrix.vecMulVec_apply, Pi.star_apply, brightVec]
      by_cases hfj : f i = f j
      · simp only [hfj, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        have hcalc : (S.arm i : ℂ) *
            ((Real.sqrt (ohmSplit S i) : ℂ) * (Real.sqrt (ohmSplit S j) : ℂ) *
              ((Real.sqrt (ohmSplit S j) : ℂ) * (Real.sqrt (ohmSplit S i) : ℂ))) =
            ((S.arm i * ohmSplit S i * ohmSplit S j : ℝ) : ℂ) := by
          have hi : (Real.sqrt (ohmSplit S i) : ℂ) * (Real.sqrt (ohmSplit S i) : ℂ) =
              (ohmSplit S i : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hprops.1 i).le]
          have hj : (Real.sqrt (ohmSplit S j) : ℂ) * (Real.sqrt (ohmSplit S j) : ℂ) =
              (ohmSplit S j : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hprops.1 j).le]
          calc
            (S.arm i : ℂ) *
                ((Real.sqrt (ohmSplit S i) : ℂ) * (Real.sqrt (ohmSplit S j) : ℂ) *
                  ((Real.sqrt (ohmSplit S j) : ℂ) * (Real.sqrt (ohmSplit S i) : ℂ)))
                = (S.arm i : ℂ) *
                    ((Real.sqrt (ohmSplit S i) : ℂ) * (Real.sqrt (ohmSplit S i) : ℂ)) *
                    ((Real.sqrt (ohmSplit S j) : ℂ) * (Real.sqrt (ohmSplit S j) : ℂ)) := by ring
            _ = (S.arm i : ℂ) * (ohmSplit S i : ℂ) * (ohmSplit S j : ℂ) := by rw [hi, hj]
            _ = ((S.arm i * ohmSplit S i * ohmSplit S j : ℝ) : ℂ) := by push_cast; ring
        rw [hcalc, Complex.ofReal_re]
        have hohm : S.arm i * ohmSplit S i = S.effResistance := by
          unfold ohmSplit; exact mul_div_cancel₀ _ (S.harm_pos i).ne'
        rw [hohm, mul_comm]
      · simp [hfj]
    simp_rw [hrow, ← Finset.sum_mul]
    rfl
  have hdecomp : partitionPinchFactor S f =
      1 + ∑ i : Fin k, ∑ j : Fin k, if i ≠ j ∧ f i = f j then ohmSplit S j else 0 := by
    unfold partitionPinchFactor
    have hsplit : ∀ i : Fin k,
        (∑ j : Fin k, if f i = f j then ohmSplit S j else 0) =
          ohmSplit S i + ∑ j : Fin k, if i ≠ j ∧ f i = f j then ohmSplit S j else 0 := fun i => by
      have hterm : ∀ j : Fin k,
          (if f i = f j then ohmSplit S j else 0) =
            (if i = j then ohmSplit S j else 0) +
            (if i ≠ j ∧ f i = f j then ohmSplit S j else 0) := fun j => by
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hfj : f i = f j <;> simp [hij, hfj]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    simp_rw [hsplit, Finset.sum_add_distrib, hprops.2.1]
  have hdiff_nonneg : 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      if i ≠ j ∧ f i = f j then ohmSplit S j else 0 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact (hprops.1 j).le
    · exact le_rfl
  have hge1 : 1 ≤ partitionPinchFactor S f := by linarith [hdecomp, hdiff_nonneg]
  have hleK : partitionPinchFactor S f ≤ (k : ℝ) := by
    unfold partitionPinchFactor
    have hrow_le : ∀ i : Fin k,
        (∑ j : Fin k, if f i = f j then ohmSplit S j else 0) ≤ 1 := fun i => by
      calc (∑ j : Fin k, if f i = f j then ohmSplit S j else 0)
          ≤ ∑ j : Fin k, ohmSplit S j := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · exact le_rfl
            · exact (hprops.1 j).le
        _ = 1 := hprops.2.1
    calc (∑ i : Fin k, ∑ j : Fin k, if f i = f j then ohmSplit S j else 0)
        ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => hrow_le i
      _ = (k : ℝ) := by simp
  have hiff1 : partitionPinchFactor S f = 1 ↔ Function.Injective f := by
    rw [hdecomp]
    constructor
    · intro h i j hfj
      have hzero : (∑ a : Fin k, ∑ b : Fin k, if a ≠ b ∧ f a = f b then ohmSplit S b else 0) = 0 := by
        linarith
      by_contra hij
      have hle : ohmSplit S j ≤
          ∑ a : Fin k, ∑ b : Fin k, if a ≠ b ∧ f a = f b then ohmSplit S b else 0 := by
        have hinner : ohmSplit S j ≤
            ∑ b : Fin k, if i ≠ b ∧ f i = f b then ohmSplit S b else 0 := by
          have := Finset.single_le_sum (s := Finset.univ)
            (f := fun b : Fin k => if i ≠ b ∧ f i = f b then ohmSplit S b else 0)
            (fun b _ => by split_ifs; exact (hprops.1 b).le; exact le_rfl) (Finset.mem_univ j)
          simpa [hij, hfj] using this
        have houter := Finset.single_le_sum (s := Finset.univ)
          (f := fun a : Fin k => ∑ b : Fin k, if a ≠ b ∧ f a = f b then ohmSplit S b else 0)
          (fun a _ => Finset.sum_nonneg fun b _ => by split_ifs; exact (hprops.1 b).le; exact le_rfl)
          (Finset.mem_univ i)
        linarith
      linarith [hprops.1 j]
    · intro hinj
      have hzero : (∑ a : Fin k, ∑ b : Fin k, if a ≠ b ∧ f a = f b then ohmSplit S b else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases h : a ≠ b ∧ f a = f b
        · exact absurd (hinj h.2) h.1
        · simp [h]
      linarith
  have hiffK : partitionPinchFactor S f = (k : ℝ) ↔ ∀ i j : Fin k, f i = f j := by
    have hcomp : (k : ℝ) - partitionPinchFactor S f =
        ∑ i : Fin k, ∑ j : Fin k, if f i ≠ f j then ohmSplit S j else 0 := by
      unfold partitionPinchFactor
      have hk_sum : (k : ℝ) = ∑ _i : Fin k, ∑ j : Fin k, ohmSplit S j := by
        simp [hprops.2.1]
      rw [hk_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : f i = f j <;> simp [h]
    constructor
    · intro h i j
      have hzero : (∑ a : Fin k, ∑ b : Fin k, if f a ≠ f b then ohmSplit S b else 0) = 0 := by
        linarith
      by_contra hne
      have hle : ohmSplit S j ≤
          ∑ a : Fin k, ∑ b : Fin k, if f a ≠ f b then ohmSplit S b else 0 := by
        have hinner : ohmSplit S j ≤
            ∑ b : Fin k, if f i ≠ f b then ohmSplit S b else 0 := by
          have := Finset.single_le_sum (s := Finset.univ)
            (f := fun b : Fin k => if f i ≠ f b then ohmSplit S b else 0)
            (fun b _ => by split_ifs; exact (hprops.1 b).le; exact le_rfl) (Finset.mem_univ j)
          simpa [hne] using this
        have houter := Finset.single_le_sum (s := Finset.univ)
          (f := fun a : Fin k => ∑ b : Fin k, if f a ≠ f b then ohmSplit S b else 0)
          (fun a _ => Finset.sum_nonneg fun b _ => by split_ifs; exact (hprops.1 b).le; exact le_rfl)
          (Finset.mem_univ i)
        linarith
      linarith [hprops.1 j]
    · intro hall
      have hzero : (∑ a : Fin k, ∑ b : Fin k, if f a ≠ f b then ohmSplit S b else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hall a b]
      linarith
  have hsingle : ∀ i : Fin k,
      let P_i : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun j => if j = i then 1 else 0)
      ((A * (P_i * ρ_b.mat * P_i)).trace).re = S.effResistance := fun i => by
    dsimp only
    simp only [A, ρ_b, brightDensity, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.vecMulVec_apply, Pi.star_apply, brightVec, Complex.re_sum]
    have hterm : ∀ j : Fin k,
        ((S.arm j : ℂ) * ((if j = i then (1 : ℂ) else 0) *
          ((Real.sqrt (ohmSplit S j) : ℂ) * star (Real.sqrt (ohmSplit S j) : ℂ)) *
          (if j = i then (1 : ℂ) else 0))).re = if j = i then S.effResistance else 0 := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, one_mul, mul_one, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hprops.1 j).le, Complex.ofReal_re]
        unfold ohmSplit
        exact mul_div_cancel₀ _ (S.harm_pos j).ne'
      · simp [hji]
    simp_rw [hterm]
    simp
  exact ⟨htr, hge1, hleK, hiff1, hiffK, hsingle⟩

/-- **Explicit Partial-Cut Countermodel:** on the uniform tripod `a = (1, 1, 1)`, merging arms
`{0, 1}` into one block while resolving `{2}` yields `λ(S, f) = 5/3 ∈ (1, 3)` — proving that a
coarse block-diagonal cut leaves `λ > 1` copies of `R_eff`. -/
theorem partial_cut_countermodel :
    let S : WeightedStar 3 := ⟨fun _ => 1, fun _ => one_pos⟩
    let f : Fin 3 → Bool := fun i => decide (i.val < 2)
    partitionPinchFactor S f = (5 : ℝ) / 3 ∧ 1 < partitionPinchFactor S f := by
  dsimp only
  have heq : partitionPinchFactor (⟨fun _ => 1, fun _ => one_pos⟩ : WeightedStar 3)
      (fun i => decide (i.val < 2)) = (5 : ℝ) / 3 := by
    unfold partitionPinchFactor ohmSplit WeightedStar.effResistance
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  exact ⟨heq, by linarith⟩

/-- One-parameter resistance-subtracted tripod rate family `D_lam(a) = W(a) - lam * R_eff(a)`. -/
def dLambda (lam : ℝ) (S : StarNetwork 3) : ℝ :=
  S.totalWeight - lam * S.effResistance

/-- **Sharp Characterization of Admissible `lam` (`dLambda lam` satisfies `TripodPriceAxioms` ↔
`0 ≤ lam ≤ 1`):**
- For `lam ∈ [0, 1]`, `D_lam(a) = W(a) - lam * R_eff(a)` satisfies every metric, convexity,
  homogeneity, and `1`-Lipschitz transport condition in `TripodElectrical.TripodPriceAxioms`;
- For `lam < 0`, `D_lam` violates the spanning-tree ceiling `D ≤ W`;
- For `lam > 1`, `D_lam` violates BOTH the diameter lower bound `D ≥ a_1 + a_2` AND coordinatewise
  monotonicity (`transport`) on the asymmetric star `(ε, 1, 1)`. -/
theorem dLambda_satisfies_tripodPriceAxioms_iff (lam : ℝ) :
    TripodPriceAxioms (dLambda lam) ↔ 0 ≤ lam ∧ lam ≤ 1 := by
  constructor
  · intro hax
    have h0 : 0 ≤ lam := by
      have hle := hax.le_totalWeight unitTripod
      unfold dLambda at hle
      have hRpos : 0 < unitTripod.effResistance := unitTripod.effResistance_pos (by omega)
      nlinarith
    have h1 : lam ≤ 1 := by
      by_contra hgt
      have hgt' : 1 < lam := lt_of_not_ge hgt
      set ε : ℝ := (lam - 1) / 4
      have hε : 0 < ε := by dsimp only [ε]; linarith
      let S : StarNetwork 3 :=
        { arm := fun i => if i = 0 then ε else 1
          arm_pos := fun i => by fin_cases i <;> simp [hε] }
      have hdiam := hax.ge_diameter S 1 2 (by decide)
      have hW : S.totalWeight = ε + 2 := by
        unfold StarNetwork.totalWeight
        rw [Fin.sum_univ_three]
        simp [S]
        ring
      have hR : S.effResistance = ε / (1 + 2 * ε) := by
        unfold StarNetwork.effResistance StarNetwork.totalConductance StarNetwork.conductance
        rw [Fin.sum_univ_three]
        simp only [S, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
        have hden : 0 < 1 + 2 * ε := by linarith
        rw [inv_eq_one_div]
        field_simp [hε.ne', hden.ne']
        ring
      have h12 : S.arm 1 + S.arm 2 = 2 := by simp [S]; norm_num
      unfold dLambda at hdiam
      rw [hW, hR, h12] at hdiam
      have hden : 0 < 1 + 2 * ε := by linarith
      have hstrict : lam * (ε / (1 + 2 * ε)) > ε := by
        rw [mul_div_assoc', gt_iff_lt, lt_div_iff₀ hden]
        have hlt : 1 + 2 * ε < lam := by dsimp only [ε]; linarith
        nlinarith
      linarith
    exact ⟨h0, h1⟩
  · rintro ⟨hlam0, hlam1⟩
    refine
      { homog := fun S c hc => by
          unfold dLambda
          have hsc := scaleStar_homog S hc
          rw [hsc.1, hsc.2.1]
          ring
        convex := fun S₁ S₂ t ht0 ht1 => by
          unfold dLambda
          have hW : (convexComboStar S₁ S₂ t ht0 ht1).totalWeight =
              (1 - t) * S₁.totalWeight + t * S₂.totalWeight := by
            unfold StarNetwork.totalWeight convexComboStar
            dsimp only
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          have hR := effResistance_concave_combo (by omega) S₁ S₂ ht0 ht1
          rw [hW]
          nlinarith
        transport := fun S i δ hδ => by
          unfold dLambda
          have hW : (bumpArm S i δ hδ).totalWeight = S.totalWeight + δ := by
            unfold StarNetwork.totalWeight bumpArm
            have hterm : ∀ j : Fin 3, (if j = i then S.arm j + δ else S.arm j) =
                S.arm j + (if j = i then δ else 0) := fun j => by split_ifs <;> ring
            simp_rw [hterm, Finset.sum_add_distrib]
            simp
          have hR := rayleigh_exact_increment (by omega) S i hδ
          have hθ1_pos : 0 < kirchhoffFlow S i := kirchhoffFlow_pos (by omega) S i
          have hθ2_pos : 0 < kirchhoffFlow (bumpArm S i δ hδ) i :=
            kirchhoffFlow_pos (by omega) (bumpArm S i δ hδ) i
          have hθ1_lt : kirchhoffFlow S i < 1 := kirchhoffFlow_lt_one (by omega) S i
          have hθ2_lt : kirchhoffFlow (bumpArm S i δ hδ) i < 1 :=
            kirchhoffFlow_lt_one (by omega) (bumpArm S i δ hδ) i
          have hprod_nn : 0 ≤ kirchhoffFlow S i * kirchhoffFlow (bumpArm S i δ hδ) i :=
            mul_nonneg hθ1_pos.le hθ2_pos.le
          have hprod_le : kirchhoffFlow S i * kirchhoffFlow (bumpArm S i δ hδ) i ≤ 1 := by
            nlinarith
          have hdR_nn : 0 ≤ (bumpArm S i δ hδ).effResistance - S.effResistance := by
            rw [hR]; exact mul_nonneg (mul_nonneg hδ hθ1_pos.le) hθ2_pos.le
          have hdR_le : (bumpArm S i δ hδ).effResistance - S.effResistance ≤ δ := by
            rw [hR]; nlinarith
          rw [hW]
          constructor <;> nlinarith
        ge_diameter := fun S i j hij => by
          have h1 := dStar_satisfies_tripodPriceAxioms.ge_diameter S i j hij
          unfold dLambda
          unfold StarNetwork.dStar at h1
          have hRpos := S.effResistance_pos (by omega)
          nlinarith
        le_totalWeight := fun S => by
          unfold dLambda
          have hRpos := S.effResistance_pos (by omega)
          nlinarith }

/-- **Obstruction Against Subtracting the Unpinched Coherent `k R_eff` (`lam = 3` on the Tripod):**
any `lam > 1` (including the unpinched coherent whole `lam = 3` and every coarse partial cut
`λ(f) > 1`) violates `TripodPriceAxioms` — specifically breaking both the diameter bound and
monotonicity. -/
theorem unpinched_k_copies_violates_axioms {lam : ℝ} (hlam : 1 < lam) :
    ¬ TripodPriceAxioms (dLambda lam) := by
  rw [dLambda_satisfies_tripodPriceAxioms_iff]
  rintro ⟨_, hle⟩
  linarith

/-- **Sub-Extremal Countermodel Family (`lam ∈ [0, 1)`):**
every `lam ∈ [0, 1)` satisfies ALL `TripodPriceAxioms` while staying strictly off contact
(`D_lam(a) - D_*(a) = (1 - lam) R_eff(a) > 0`), with uniform tripod perimeter-to-rate ratio
`18 / (9 - lam) ∈ [2, 9/4)`. Thus `TripodPriceAxioms` alone cannot force `lam = 1`. -/
theorem subExtremal_lambda_countermodel {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    TripodPriceAxioms (dLambda lam) ∧
    (∀ S : StarNetwork 3, dLambda lam S - S.dStar = (1 - lam) * S.effResistance ∧
      0 < dLambda lam S - S.dStar) ∧
    (2 * unitTripod.totalWeight) / dLambda lam unitTripod = 18 / (9 - lam) ∧
    2 ≤ (2 * unitTripod.totalWeight) / dLambda lam unitTripod ∧
    (2 * unitTripod.totalWeight) / dLambda lam unitTripod < (9 : ℝ) / 4 := by
  have hax : TripodPriceAxioms (dLambda lam) :=
    (dLambda_satisfies_tripodPriceAxioms_iff lam).mpr ⟨h0, h1.le⟩
  have hW : unitTripod.totalWeight = 3 := by
    unfold StarNetwork.totalWeight unitTripod StarNetwork.uniform
    rw [Fin.sum_univ_three]; norm_num
  have hR : unitTripod.effResistance = 1 / 3 := by
    unfold StarNetwork.effResistance StarNetwork.totalConductance StarNetwork.conductance
      unitTripod StarNetwork.uniform
    rw [Fin.sum_univ_three]; norm_num
  have hD : dLambda lam unitTripod = (9 - lam) / 3 := by
    unfold dLambda; rw [hW, hR]; ring
  have hratio : (2 * unitTripod.totalWeight) / dLambda lam unitTripod = 18 / (9 - lam) := by
    rw [hW, hD]
    have hden : 9 - lam ≠ 0 := by linarith
    field_simp [hden]
    ring
  refine ⟨hax, fun S => ?_, hratio, ?_, ?_⟩
  · have hdiff : dLambda lam S - S.dStar = (1 - lam) * S.effResistance := by
      unfold dLambda StarNetwork.dStar; ring
    exact ⟨hdiff, by rw [hdiff]; exact mul_pos (by linarith) (S.effResistance_pos (by omega))⟩
  · rw [hratio]
    have hden : 0 < 9 - lam := by linarith
    rw [le_div_iff₀ hden]; linarith
  · rw [hratio]
    have hden : 0 < 9 - lam := by linarith
    rw [div_lt_iff₀ hden]; linarith

/-- **Exact Intersection Theorem (`[0, 1] ∩ [1, 3] = {1}`):**
for a tripod `S : WeightedStar 3` and any partition cut `f : Fin 3 → B`, the pinched copy factor
`λ = partitionPinchFactor S f` satisfies `TripodPriceAxioms (dLambda λ)` **if and only if**
`λ = 1` **if and only if** `f` is injective (complete single-arm classical cut), in which case
`dLambda λ = StarNetwork.dStar`. -/
theorem lambda_one_unique_intersection {B : Type*} [Fintype B] [DecidableEq B]
    (S : WeightedStar 3) (f : Fin 3 → B) :
    (TripodPriceAxioms (dLambda (partitionPinchFactor S f)) ↔
      partitionPinchFactor S f = 1) ∧
    (partitionPinchFactor S f = 1 ↔ Function.Injective f) ∧
    (partitionPinchFactor S f = 1 →
      ∀ T : StarNetwork 3, dLambda (partitionPinchFactor S f) T = T.dStar) := by
  have hp := partition_pinch_weighted_purity (by omega) S f
  have hge1 : 1 ≤ partitionPinchFactor S f := hp.2.1
  refine ⟨?_, hp.2.2.2.1, fun h1 T => by rw [h1]; unfold dLambda StarNetwork.dStar; ring⟩
  rw [dLambda_satisfies_tripodPriceAxioms_iff]
  constructor
  · rintro ⟨_, hle1⟩; linarith
  · intro h1; rw [h1]; exact ⟨zero_le_one, le_rfl⟩

end KFoldAndLambdaOne

/-! ## Section 4: Consistency with `TripodElectrical` and Predictions Off Contact -/

section OffContactPredictions

/-- Dynamic effective inductance at Euclidean / Laplace frequency `σ ≥ 0`:
`L_dyn(R; σ) = L_eff / (1 + σ² L_eff C_O) = Z_LC(σ) / σ`. -/
def dynInductance {k : ℕ} (R : ReactiveStar k) (σ : ℝ) : ℝ :=
  R.effInductance / (1 + σ ^ 2 * (R.effInductance * R.hubCap))

/-- Reactive-impedance tripod rate at Laplace frequency `σ ≥ 0`:
`D_react(R; σ) = W(R) - L_dyn(R; σ)`. -/
def reactiveRate {k : ℕ} (R : ReactiveStar k) (σ : ℝ) : ℝ :=
  R.totalWeight - dynInductance R σ

/-- Contact defect of the reactive rate at Laplace frequency `σ`:
`Δ_react(R; σ) = D_react(R; σ) - D_*(R) = R_eff(R) - L_dyn(R; σ)`. -/
def reactiveDefect {k : ℕ} (R : ReactiveStar k) (σ : ℝ) : ℝ :=
  reactiveRate R σ - R.toStarNetwork.dStar

/-- **Laplace Impedance & GFF Posterior Variance Equivalence:**
for every `σ > 0`, `dynInductance R σ` equals BOTH `(lcImpedance R σ).re / σ` AND
`ResistanceWhole.starPosteriorVar R.toWeightedStar ((σ² C_O)⁻¹)`. -/
theorem dynInductance_eq_impedance_and_gff {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k)
    {σ : ℝ} (hσ : 0 < σ) :
    dynInductance R σ = (R.lcImpedance (σ : ℂ)).re / σ ∧
    dynInductance R σ = starPosteriorVar R.toWeightedStar (σ ^ 2 * R.hubCap)⁻¹ := by
  have hLpos := R.effInductance_pos hk
  have hCpos := R.hhubCap
  have hden : 0 < 1 + σ ^ 2 * (R.effInductance * R.hubCap) := by positivity
  constructor
  · unfold dynInductance ReactiveStar.lcImpedance
    have hre : ((σ : ℂ) * (R.effInductance : ℂ) /
        (1 + (σ : ℂ) ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ))).re =
        σ * R.effInductance / (1 + σ ^ 2 * (R.effInductance * R.hubCap)) := by
      have hcast : ((σ : ℂ) * (R.effInductance : ℂ)) /
          (1 + (σ : ℂ) ^ 2 * ((R.effInductance * R.hubCap : ℝ) : ℂ)) =
          ((σ * R.effInductance / (1 + σ ^ 2 * (R.effInductance * R.hubCap)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    field_simp [hσ.ne', hden.ne']
  · unfold dynInductance starPosteriorVar ReactiveStar.effInductance
    have hRpos : 0 < R.toWeightedStar.effResistance := R.toWeightedStar.effResistance_pos hk
    have hden' : 0 < 1 + σ ^ 2 * (R.toWeightedStar.effResistance * R.hubCap) := by positivity
    have hsum : 0 < σ ^ 2 * R.hubCap + R.toWeightedStar.effResistance⁻¹ := by positivity
    rw [inv_inv]
    field_simp [hRpos.ne', hden'.ne', hsum.ne']
    ring

/-- **Reactive Predictions at Contact (`σ = 0`) vs. Off Contact (`σ > 0`):**
1. At DC (`σ = 0`): exact contact (`reactiveRate R 0 = D_*(R)`, `reactiveDefect R 0 = 0`);
2. Off DC (`σ > 0`): strictly off contact (`0 < reactiveDefect R σ < R_eff`,
   `D_*(R) < reactiveRate R σ < W(R)`) with exact defect `σ² C_O R_eff² / (1 + σ² C_O R_eff)`;
3. High-frequency / UV limit (`σ → ∞`): `dynInductance R σ → 0`, so `reactiveRate R σ → W(R)`
   (Euclidean flat limit, ratio `2`). -/
theorem reactive_contact_and_off_contact {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) :
    reactiveRate R 0 = R.toStarNetwork.dStar ∧
    reactiveDefect R 0 = 0 ∧
    (∀ σ : ℝ, 0 < σ →
      reactiveDefect R σ =
        σ ^ 2 * R.hubCap * R.effInductance ^ 2 / (1 + σ ^ 2 * (R.effInductance * R.hubCap)) ∧
      0 < reactiveDefect R σ ∧
      reactiveDefect R σ < R.effInductance ∧
      R.toStarNetwork.dStar < reactiveRate R σ ∧
      reactiveRate R σ < R.totalWeight) ∧
    Tendsto (fun σ : ℝ => dynInductance R σ) atTop (nhds (0 : ℝ)) ∧
    Tendsto (fun σ : ℝ => reactiveRate R σ) atTop (nhds R.totalWeight) := by
  have hLpos := R.effInductance_pos hk
  have hCpos := R.hhubCap
  have h0 : reactiveRate R 0 = R.toStarNetwork.dStar := by
    unfold reactiveRate dynInductance StarNetwork.dStar ReactiveStar.toStarNetwork
      ReactiveStar.effInductance WeightedStar.totalWeight StarNetwork.totalWeight
      WeightedStar.effResistance StarNetwork.effResistance StarNetwork.totalConductance
      StarNetwork.conductance
    simp
  have hd0 : reactiveDefect R 0 = 0 := by unfold reactiveDefect; rw [h0, sub_self]
  have hoff : ∀ σ : ℝ, 0 < σ →
      reactiveDefect R σ =
        σ ^ 2 * R.hubCap * R.effInductance ^ 2 / (1 + σ ^ 2 * (R.effInductance * R.hubCap)) ∧
      0 < reactiveDefect R σ ∧
      reactiveDefect R σ < R.effInductance ∧
      R.toStarNetwork.dStar < reactiveRate R σ ∧
      reactiveRate R σ < R.totalWeight := by
    intro σ hσ
    have hden : 0 < 1 + σ ^ 2 * (R.effInductance * R.hubCap) := by positivity
    have hW_eq : R.totalWeight = R.toStarNetwork.totalWeight := rfl
    have hdef : reactiveDefect R σ =
        σ ^ 2 * R.hubCap * R.effInductance ^ 2 / (1 + σ ^ 2 * (R.effInductance * R.hubCap)) := by
      unfold reactiveDefect reactiveRate dynInductance StarNetwork.dStar
      rw [← hW_eq, ← R.effInductance_eq_starNetwork]
      field_simp [hden.ne']
      ring
    have hdyn_pos : 0 < dynInductance R σ := div_pos hLpos hden
    have hdef_pos : 0 < reactiveDefect R σ := by rw [hdef]; positivity
    have hdef_lt : reactiveDefect R σ < R.effInductance := by
      unfold reactiveDefect reactiveRate StarNetwork.dStar
      rw [← hW_eq, ← R.effInductance_eq_starNetwork]
      linarith
    refine ⟨hdef, hdef_pos, hdef_lt, ?_, ?_⟩
    · unfold reactiveDefect at hdef_pos; linarith
    · unfold reactiveRate; linarith
  have hlim_dyn : Tendsto (fun σ : ℝ => dynInductance R σ) atTop (nhds (0 : ℝ)) := by
    unfold dynInductance
    have hsq : Tendsto (fun σ : ℝ => σ ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have hden : Tendsto (fun σ : ℝ => 1 + σ ^ 2 * (R.effInductance * R.hubCap)) atTop atTop :=
      Filter.tendsto_atTop_add_const_left _ _
        (Filter.Tendsto.atTop_mul_const (mul_pos hLpos hCpos) hsq)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul R.effInductance
  have hlim_rate : Tendsto (fun σ : ℝ => reactiveRate R σ) atTop (nhds R.totalWeight) := by
    unfold reactiveRate
    simpa using tendsto_const_nhds.sub hlim_dyn
  exact ⟨h0, hd0, hoff, hlim_dyn, hlim_rate⟩

/-- **Scale Breaking at Fixed Physical Frequency:**
at any fixed physical frequency `σ > 0` and fixed hub capacitance `C_O > 0`, rescaling the arm
inductances `a ↦ c · a` (`c > 1`) breaks `1`-homogeneity:
`reactiveRate (scale c) σ > c · reactiveRate R σ`. Thus a fixed-frequency reactive response cannot
be a homogeneous `TripodPriceAxioms` functional. -/
theorem reactiveFixedFreq_breaks_homogeneity {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 1 < c) :
    let Rc : ReactiveStar k :=
      { arm := fun i => c * R.arm i
        harm_pos := fun i => mul_pos (by linarith) (R.harm_pos i)
        hubCap := R.hubCap
        hhubCap := R.hhubCap }
    c * reactiveRate R σ < reactiveRate Rc σ := by
  dsimp only
  have hcpos : 0 < c := by linarith
  have hLpos := R.effInductance_pos hk
  have hCpos := R.hhubCap
  set Rc : ReactiveStar k :=
    { arm := fun i => c * R.arm i
      harm_pos := fun i => mul_pos hcpos (R.harm_pos i)
      hubCap := R.hubCap
      hhubCap := R.hhubCap }
  have hWc : Rc.totalWeight = c * R.totalWeight := by
    unfold WeightedStar.totalWeight; simp only [Rc, ← Finset.mul_sum]
  have hLc : Rc.effInductance = c * R.effInductance := by
    unfold ReactiveStar.effInductance WeightedStar.effResistance
    have hsum : (∑ i : Fin k, (c * R.arm i)⁻¹) = c⁻¹ * ∑ i : Fin k, (R.arm i)⁻¹ := by
      simp_rw [mul_inv, ← Finset.mul_sum]
    change (∑ i : Fin k, (c * R.arm i)⁻¹)⁻¹ = _
    rw [hsum, mul_inv, inv_inv]
  unfold reactiveRate dynInductance
  rw [hWc, hLc]
  have hd1 : 0 < 1 + σ ^ 2 * (R.effInductance * R.hubCap) := by positivity
  have hd2 : 0 < 1 + σ ^ 2 * (c * R.effInductance * R.hubCap) := by positivity
  have hlt_den : 1 + σ ^ 2 * (R.effInductance * R.hubCap) <
      1 + σ ^ 2 * (c * R.effInductance * R.hubCap) := by
    have hterm : 0 < σ ^ 2 * (R.effInductance * R.hubCap) := by positivity
    nlinarith
  have hlt_ind : c * R.effInductance / (1 + σ ^ 2 * (c * R.effInductance * R.hubCap)) <
      c * (R.effInductance / (1 + σ ^ 2 * (R.effInductance * R.hubCap))) := by
    rw [mul_div_assoc']
    exact div_lt_div_of_pos_left (mul_pos hcpos hLpos) hd1 hlt_den
  linarith

/-- **Dimensionless Detuning (`σ = α · Ω_LC`) Reproduces the Exact Admissible Off-Contact Family:**
evaluating `reactiveRate` at dimensionless frequency detuning `σ = α · Ω_LC(R)` (`α ≥ 0`) gives
`dynInductance R (α Ω_LC) = (1 / (1 + α²)) R_eff`, so the detuned tripod rate
`D_{1/(1+α²)}(S)` satisfies ALL `TripodElectrical.TripodPriceAxioms`, achieves contact iff `α = 0`,
lies strictly in `(D_*, W)` for `α > 0`, and tends to Euclidean-flat `W` as `α → ∞`. -/
theorem reactiveDetunedRate_off_contact_family (α : ℝ) :
    (∀ (R : ReactiveStar 3),
      dynInductance R (α * R.lcFreq) = (1 + α ^ 2)⁻¹ * R.effInductance ∧
      reactiveRate R (α * R.lcFreq) = dLambda (1 + α ^ 2)⁻¹ R.toStarNetwork) ∧
    TripodPriceAxioms (dLambda (1 + α ^ 2)⁻¹) ∧
    (dLambda (1 + α ^ 2)⁻¹ unitTripod = unitTripod.dStar ↔ α = 0) := by
  have hden : 0 < 1 + α ^ 2 := by positivity
  have h0 : 0 ≤ (1 + α ^ 2)⁻¹ := inv_nonneg.mpr hden.le
  have h1 : (1 + α ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg α])
  have hax : TripodPriceAxioms (dLambda (1 + α ^ 2)⁻¹) :=
    (dLambda_satisfies_tripodPriceAxioms_iff _).mpr ⟨h0, h1⟩
  refine ⟨fun R => ?_, hax, ?_⟩
  · have hLpos := R.effInductance_pos (by omega)
    have hCpos := R.hhubCap
    have hfreq := R.lcFreq_sq (by omega)
    have hdyn : dynInductance R (α * R.lcFreq) = (1 + α ^ 2)⁻¹ * R.effInductance := by
      unfold dynInductance
      rw [mul_pow, hfreq.1]
      have hsimp : α ^ 2 * (R.hubCap * R.effInductance)⁻¹ * (R.effInductance * R.hubCap) = α ^ 2 := by
        field_simp [hLpos.ne', hCpos.ne']
      rw [hsimp, div_eq_inv_mul]
    refine ⟨hdyn, ?_⟩
    unfold reactiveRate dLambda
    rw [hdyn, R.effInductance_eq_starNetwork]
    rfl
  · unfold dLambda StarNetwork.dStar
    have hRpos := unitTripod.effResistance_pos (by omega)
    constructor
    · intro heq
      have hinv1 : (1 + α ^ 2)⁻¹ = 1 := by nlinarith
      have hsq0 : α ^ 2 = 0 := by
        have := congrArg (fun x => x * (1 + α ^ 2)) hinv1
        field_simp [hden.ne'] at this
        linarith
      exact sq_eq_zero_iff.mp hsq0
    · rintro rfl
      norm_num

/-- **Real-Frequency (`s = i ω`) Reactive Predictions Invisible to DC Resistance:**
on the lossless oscillatory axis `Z_LC(i ω) = i X_LC(ω)`:
1. Below resonance (`0 < ω < Ω_LC`), the secant reactance `X_LC(ω) / ω` strictly EXCEEDS `R_eff`;
2. Above resonance (`ω > Ω_LC`), `X_LC(ω) / ω < 0` flips sign from inductive to capacitive. -/
theorem reactive_realFreq_dispersion_and_signFlip {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k) :
    (∀ ω : ℝ, 0 < ω → ω < R.lcFreq → R.effInductance < R.lcReactance ω / ω) ∧
    (∀ ω : ℝ, R.lcFreq < ω → R.lcReactance ω / ω < 0) := by
  have hLpos := R.effInductance_pos hk
  have hCpos := R.hhubCap
  have hLCpos : 0 < R.effInductance * R.hubCap := mul_pos hLpos hCpos
  have hfreq := R.lcFreq_sq hk
  constructor
  · intro ω hω hlt
    have hω2 : ω ^ 2 < (R.lcFreq) ^ 2 := sq_lt_sq' (by linarith [hfreq.2]) hlt
    rw [hfreq.1] at hω2
    have hprod_lt : ω ^ 2 * (R.effInductance * R.hubCap) < 1 := by
      have := mul_lt_mul_of_pos_right hω2 hLCpos
      have hcancel : (R.hubCap * R.effInductance)⁻¹ * (R.effInductance * R.hubCap) = 1 := by
        field_simp [hLpos.ne', hCpos.ne']
      linarith
    have hden_pos : 0 < 1 - ω ^ 2 * (R.effInductance * R.hubCap) := by linarith
    have hden_lt1 : 1 - ω ^ 2 * (R.effInductance * R.hubCap) < 1 := by
      have : 0 < ω ^ 2 * (R.effInductance * R.hubCap) := by positivity
      linarith
    unfold ReactiveStar.lcReactance
    have hrew : ω * R.effInductance / (1 - ω ^ 2 * (R.effInductance * R.hubCap)) / ω =
        R.effInductance / (1 - ω ^ 2 * (R.effInductance * R.hubCap)) := by
      field_simp [hω.ne', hden_pos.ne']
    rw [hrew, lt_div_iff₀ hden_pos]
    nlinarith
  · intro ω hgt
    have hωpos : 0 < ω := lt_trans hfreq.2 hgt
    have hω2 : (R.lcFreq) ^ 2 < ω ^ 2 := sq_lt_sq' (by linarith [hfreq.2]) hgt
    rw [hfreq.1] at hω2
    have hprod_gt : 1 < ω ^ 2 * (R.effInductance * R.hubCap) := by
      have := mul_lt_mul_of_pos_right hω2 hLCpos
      have hcancel : (R.hubCap * R.effInductance)⁻¹ * (R.effInductance * R.hubCap) = 1 := by
        field_simp [hLpos.ne', hCpos.ne']
      linarith
    have hden_neg : 1 - ω ^ 2 * (R.effInductance * R.hubCap) < 0 := by linarith
    unfold ReactiveStar.lcReactance
    have hrew : ω * R.effInductance / (1 - ω ^ 2 * (R.effInductance * R.hubCap)) / ω =
        R.effInductance / (1 - ω ^ 2 * (R.effInductance * R.hubCap)) := by
      field_simp [hωpos.ne', hden_neg.ne]
    rw [hrew]
    exact div_neg_of_pos_of_neg hLpos hden_neg

/-- **Full Consistency with `TripodElectrical`'s Four Scope Limits:**
the lossless reactive / impedance reading does NOT overturn any obstruction proved in
`Unification.TripodElectrical`: `D ≥ D_*` still fails from `TripodPriceAxioms` alone
(`diameter_price_obstruction`), flat pricing has `W - D = 0 ≠ R_eff` (`flat_price_not_resistance`),
and neither interior nor at-infinity contact propagates electrically. -/
theorem reactive_consistent_with_tripodElectrical_obstructions :
    (TripodPriceAxioms diameterPrice ∧ diameterPrice unitTripod < unitTripod.dStar) ∧
    (TripodPriceAxioms (fun S : StarNetwork 3 => S.totalWeight) ∧
      ∀ S : StarNetwork 3, S.dStar < S.totalWeight ∧ S.totalWeight - S.dStar = S.effResistance) ∧
    (TripodPriceAxioms interiorContactObstruction ∧
      interiorContactObstruction unitTripod = unitTripod.dStar ∧
      interiorContactObstruction star221 - star221.dStar = 1 / 6) ∧
    (TripodPriceAxioms infinityContactObstruction ∧
      (∀ (b : ℝ) (hb3 : 3 ≤ b),
        infinityContactObstruction (star11b b (by linarith)) =
          (star11b b (by linarith)).dStar) ∧
      infinityContactObstruction unitTripod - unitTripod.dStar = 1 / 30) := by
  have h1 := diameter_price_obstruction
  have h2 := flat_price_not_resistance
  have h3 := interior_contact_propagation_obstruction
  have h4 := infinity_contact_propagation_obstruction
  exact ⟨⟨h1.1, h1.2.2⟩, h2, ⟨h3.1, h3.2.2.1, h3.2.2.2⟩, ⟨h4.1, h4.2.2.1, h4.2.2.2⟩⟩

end OffContactPredictions

/-! ## Section 5: Discharge -/

section Discharge

/-- Quality factor `Q = Ω_LC / γ` of the damped RLC star (`γ > 0`). -/
def rlcQualityFactor {k : ℕ} (R : ReactiveStar k) (γ : ℝ) : ℝ :=
  R.lcFreq / γ

/-- **RLC Quality-Factor / DC-Resistance Trade-Off:**
at fixed lossless star geometry `R`, raising the resistive cut damping `0 < γ₁ < γ₂`
simultaneously:
1. Strictly lowers the RLC quality factor `Q = Ω_LC / γ`;
2. Strictly raises the DC resistance `(Z_{γ₁}(0)).re < (Z_{γ₂}(0)).re`. -/
theorem rlcQualityFactor_strictAnti_damping {k : ℕ} (hk : 1 ≤ k) (R : ReactiveStar k)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hlt : γ₁ < γ₂) :
    0 < rlcQualityFactor R γ₁ ∧
    rlcQualityFactor R γ₂ < rlcQualityFactor R γ₁ ∧
    (dampedLCImpedance R γ₁ 0).re < (dampedLCImpedance R γ₂ 0).re := by
  have hfreq := (R.lcFreq_sq hk).2
  have h1 := ((damped_vs_lossless_emergence hk R).2.2.2.1 γ₁ hγ₁).1
  have h2 := ((damped_vs_lossless_emergence hk R).2.2.2.1 γ₂ hγ₂).1
  have hRpos := R.toWeightedStar.effResistance_pos hk
  refine ⟨div_pos hfreq hγ₁, div_lt_div_of_pos_left hfreq hγ₁ hlt, ?_⟩
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
  exact mul_lt_mul_of_pos_right hlt hRpos

/-- **Lossless Reactive DC-Slope Conditional Premise (`ReactiveDCSlopePrice`):**
a three-site pricing rule preserving pairwise tree distances `d_{ij} = a_i + a_j` whose shared-label
rate subtracts exactly one copy (`λ = 1`) of the lossless reactive network's DC reactance slope
`X'_LC(0) = lim_{s → 0} Z_LC(s) / s = L_eff(O, ∂S)` from `W(S)`. -/
structure ReactiveDCSlopePrice where
  toGeom : WeightedStar 3 → TripodRecord.ThreeSiteGeometry
  hd₁₂ : ∀ S, (toGeom S).d₁₂ = S.arm 0 + S.arm 1
  hd₂₃ : ∀ S, (toGeom S).d₂₃ = S.arm 1 + S.arm 2
  hd₃₁ : ∀ S, (toGeom S).d₃₁ = S.arm 2 + S.arm 0
  hSlope : ∀ S, (toGeom S).sharedRate =
    S.totalWeight - (ReactiveStar.ofWeightedStar S).effInductance
  citation : String

/-- Any `ReactiveDCSlopePrice` discharges `WholeHyperbolic.ResistanceAdjustedTreePrice`. -/
def resistancePrice_of_reactiveDCSlope (P : ReactiveDCSlopePrice) :
    WholeHyperbolic.ResistanceAdjustedTreePrice where
  toGeom := P.toGeom
  hd₁₂ := P.hd₁₂
  hd₂₃ := P.hd₂₃
  hd₃₁ := P.hd₃₁
  hRate S := P.hSlope S
  citation := P.citation

/-- Canonical finite-tree witness of `ReactiveDCSlopePrice`. -/
def canonicalReactiveDCSlopePrice : ReactiveDCSlopePrice where
  toGeom S := WholeHyperbolic.weightedStarResistancePrice.toGeom S
  hd₁₂ _ := rfl
  hd₂₃ _ := rfl
  hd₃₁ _ := rfl
  hSlope _ := rfl
  citation :=
    "Lossless LC star DC reactance slope witness: W(S) - X'_LC(0) = W(S) - L_eff(O, ∂S)."

/-- **Conditional Discharge from the Lossless Reactive Whole:**
from `ReactiveDCSlopePrice`, `TripodRecord.WholeBranchingSpectralBridge` is discharged and yields
the full whole-vs-record geometry separation (`2 < costRatio ≤ 9/4`, attained iff `a₁ = a₂ = a₃`,
against flat record ratio `2` and `ZeroSumFree` carrier vs. `¬ ZeroSumFree ℂ`). -/
theorem reactiveDCSlope_discharges_whole_vs_record_separation
    (P : ReactiveDCSlopePrice)
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    let R := resistancePrice_of_reactiveDCSlope P
    let bridge := WholeHyperbolic.wholeBranchingSpectralBridge_of_resistanceAdjusted R
    let c : TripodRecord.ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
    let gRec := c.toGeometry
    let gWhole := bridge.wholeGeom a₁ a₂ a₃ h₁ h₂ h₃
    (gRec.IsEuclideanFlat ∧ gRec.costRatio = 2) ∧
    (¬ gWhole.IsEuclideanFlat ∧
      gWhole.sharedRate < gRec.sharedRate ∧
      2 < gWhole.costRatio ∧
      gWhole.costRatio ≤ (9 : ℝ) / 4 ∧
      (gWhole.costRatio = (9 : ℝ) / 4 ↔ a₁ = a₂ ∧ a₂ = a₃)) ∧
    (¬ Dequantization.ZeroSumFree ℂ ∧
      Dequantization.ZeroSumFree (Dequantization.BoltzmannSemiring gRec.sharedRate gRec.hRatePos)) :=
  WholeHyperbolic.resistanceAdjusted_yields_whole_vs_record_separation
    (resistancePrice_of_reactiveDCSlope P) h₁ h₂ h₃

end Discharge

end

end Unification.WholeImpedance

/-! ## Axiom Verification (Standard Three Lean Axioms Only) -/

#print axioms Unification.WholeImpedance.ReactiveStar.lcFreq_eq_walkFreq_of_unitCap
#print axioms Unification.WholeImpedance.ReactiveStar.lcImpedance_eq_cauer
#print axioms Unification.WholeImpedance.ReactiveStar.lcImpedance_eq_foster_partialFraction
#print axioms Unification.WholeImpedance.ReactiveStar.lcImpedance_positiveReal
#print axioms Unification.WholeImpedance.ReactiveStar.lcImpedance_lossless_foster
#print axioms Unification.WholeImpedance.ReactiveStar.lcImpedance_dc_slope_eq_effResistance
#print axioms Unification.WholeImpedance.fosterLCStar_susceptance_slope_and_hf_limit
#print axioms Unification.WholeImpedance.ReactiveStar.lc_star_hamiltonian_conservation
#print axioms Unification.WholeImpedance.starWalkResolvent_spec
#print axioms Unification.WholeImpedance.starWalk_unitary_conservation_and_period_average
#print axioms Unification.WholeImpedance.damped_vs_lossless_emergence
#print axioms Unification.WholeImpedance.darkSubspace_finrank_eq
#print axioms Unification.WholeImpedance.zeroSumFree_no_dark_mode
#print axioms Unification.WholeImpedance.partition_pinch_weighted_purity
#print axioms Unification.WholeImpedance.partial_cut_countermodel
#print axioms Unification.WholeImpedance.dLambda_satisfies_tripodPriceAxioms_iff
#print axioms Unification.WholeImpedance.unpinched_k_copies_violates_axioms
#print axioms Unification.WholeImpedance.subExtremal_lambda_countermodel
#print axioms Unification.WholeImpedance.lambda_one_unique_intersection
#print axioms Unification.WholeImpedance.dynInductance_eq_impedance_and_gff
#print axioms Unification.WholeImpedance.reactive_contact_and_off_contact
#print axioms Unification.WholeImpedance.reactiveFixedFreq_breaks_homogeneity
#print axioms Unification.WholeImpedance.reactiveDetunedRate_off_contact_family
#print axioms Unification.WholeImpedance.reactive_realFreq_dispersion_and_signFlip
#print axioms Unification.WholeImpedance.reactive_consistent_with_tripodElectrical_obstructions
#print axioms Unification.WholeImpedance.rlcQualityFactor_strictAnti_damping
#print axioms Unification.WholeImpedance.reactiveDCSlope_discharges_whole_vs_record_separation
