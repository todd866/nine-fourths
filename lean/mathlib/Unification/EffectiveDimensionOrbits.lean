import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Unification.Anchors.InverseSquareLaw
import Unification.OrbitStability
import Unification.PolyaReturns
import Unification.RecordMaintenanceCost
import Unification.Rivals.DownstreamUnifications

/-!
# Scale-Dependent Effective Dimension and Circular-Orbit Stability

## Plain-words thesis (**THESIS**)

**THESIS.** Whether a gravitating object can hold a stable orbit depends on the effective
dimension at its scale, not on the dimension of the whole: high-dimensional wholes can host
stable 3-D objects that are large compared with the dimensions they cannot resolve.

This module separates the pure mathematical theorems (proved below from standard foundations)
from that **THESIS** reading, and composes them with the existing orbital-stability,
bounded-maintenance, compactified-spacetime, and torsion-balance anchor modules without
duplicating their core theorems.

## Structure of proved results

1. **Effective dimension at scale `r` and second-derivative stability test (Section 1):**
   For any `C²` attractive central potential `U` on `(0, ∞)` (`U'(r) > 0`, central force
   `F(r) = -U'(r)`) and effective radial potential `vEff m L U r = L² / (2 m r²) + U r`
   (`Unification.OrbitStability.vEff`), define the local effective spatial dimension
   `effectiveDim U' U'' r := 1 - r * U'' r / U' r`
   (equivalently `1 + n_eff(r)` where `n_eff(r) = -d(log |F|)/d(log r)` is the local force-decay
   exponent).
   - At any circular orbit `r₀ > 0` (`V_eff'(r₀) = 0`),
     `V_eff''(r₀) = (4 - effectiveDim U' U'' r₀) * (U'(r₀) / r₀)`
     (`secondDeriv_at_circularOrbit_eq_effectiveDim`).
   - Linear stability (`V_eff''(r₀) > 0`) holds iff `effectiveDim U' U'' r₀ < 4`, in which case
     `r₀` is a strict local minimum of `V_eff` (`strictLocalMin_at_circularOrbit_of_effectiveDim_lt_four`).
   - Whenever `effectiveDim U' U'' r₀ > 4`, `V_eff''(r₀) < 0` and `r₀` is a strict local maximum
     of `V_eff`, so it is not a local minimum (`unstable_at_circularOrbit_of_effectiveDim_gt_four`).

2. **Power-law central forces `F(r) = -k / r^n` and `d = 3` selection (Section 2):**
   For any real force exponent `n : ℝ` and positive `m, k, L`, if `HasPowerLawForce n k U`
   (meaning `U'(r) = k * r^(-n)` on `(0, ∞)`):
   - `effectiveDim` is identically `n + 1` (`effectiveDim_powerLaw`).
   - At any circular orbit `r₀ > 0`, `V_eff''(r₀) = (3 - n) * L² / (m * r₀⁴)`
     (`powerLaw_secondDeriv_at_circularOrbit`).
   - Circular-orbit stability (both `V_eff''(r₀) > 0` and strict local minimum of `V_eff`) holds
     iff `n < 3` (`powerLaw_stable_circularOrbit_iff`, `powerLaw_strictLocalMin_circularOrbit_iff`).
     At the degenerate boundary `n = 3`, `V_eff` is constant whenever a critical radius exists,
     so no strict local minimum exists.
   - Specializing `n = d - 1` (`HasPowerLawForce ((d : ℝ) - 1) k U ↔ HasGaussLaw d k U`) gives
     `d < 4`. Composing with the bounded-maintenance and Pólya-transience equivalences already
     proved in `Unification.OrbitStability`, `Unification.RecordMaintenanceCost`, and
     `Unification.PolyaReturns` recovers `d = 3` (`dimension_three_from_powerLaw_and_polya`,
     `dimension_three_from_bounded_maintenance`, `dimension_three_from_bounded_maintenance_srw`).

3. **Crossover potentials and scale separation `r* ≍ R` (Section 3):**
   - **General asymptotic crossover:** for any `C²` central potential `U` on `(0, ∞)`, if
     `U'(r) ~ c * e * r^(-(e+1))` and `U''(r) ~ -c * e * (e+1) * r^(-(e+2))` as `r → ∞` with
     `c > 0`, `0 < e < 2` (matching `V(r) ~ -c r^(-e)`), then `effectiveDim → e + 2 < 4` and all
     sufficiently large circular orbits are strictly stable (`large_circularOrbits_stable_of_asymp`).
     If the same holds as `r → 0⁺` with `e₀ > 2`, then `effectiveDim → e₀ + 2 > 4` and all
     sufficiently small circular orbits are strictly unstable (`small_circularOrbits_unstable_of_asymp`).
     When both regimes hold with continuous derivatives, `effectiveDim` crosses `4` at an
     intermediate scale `r*` (`general_crossover_orbit_dichotomy`).
   - **Explicit Yukawa-free two-regime interpolating family:** for `p > 0` extra dimensions,
     compactification scale `R > 0`, and large-scale coupling `G > 0`,
     `crossoverPotential p R G r = -G * (r⁻¹ + R^p / ((p + 1) * r^(p + 1)))`
     behaves like `-(G R^p / (p + 1)) / r^(1 + p)` as `r → 0⁺` and like `-G / r` as `r → ∞`
     (`crossoverPotential_asymp_zero`, `crossoverPotential_asymp_atTop`).
     Its effective dimension is exact and monotone:
     `effectiveDim = 3 + p / (1 + (r / R)^p)` (`crossover_effectiveDim_eq`),
     interpolating from `3 + p` at `r → 0⁺` to `3` at `r → ∞`.
   - **Exact transition scale `r* = (p - 1)^(1/p) * R` for `p > 1` (`k_extra ≥ 2`):**
     For every `p ≥ 2`, `R ≤ r* < 2 * R` (with `r* = R` at `p = 2`). Circular orbits exist at
     every radius `r > 0` (for the unique balancing `L(r)`): every circular orbit with `r > r*` is
     a strict local minimum (`V_eff''(r) > 0`), every circular orbit with `0 < r < r*` is a strict
     local maximum (`V_eff''(r) < 0`), and `r = r*` is the exact marginal point (`V_eff''(r*) = 0`,
     `effectiveDim = 4`) (`crossover_orbit_dichotomy`).
     At the boundary `p = 1` (`d_total = 4`), `effectiveDim(r) = 3 + 1 / (1 + r/R) → 4` from below
     as `r → 0⁺` (`crossover_p1_marginal_limit`): the short-distance limit hits the marginal
     Ehrenfest dimension `4` rather than strictly exceeding it.
   - **Bridge to `Rivals.DownstreamUnifications.CompactifiedSpacetime`:** any compactified
     spacetime parameter record with `compactDim ≥ 2` and scale `R = C.radius` hosts strictly
     stable 3-D circular orbits at all radii `r ≥ 2 * R` while failing at `0 < r < R`
     (`compactifiedSpacetime_hosts_stable_3d_orbits`).

4. **Observation link via `Unification.Anchors.InverseSquareLaw` (Section 4):**
   The torsion-balance anchor (`rMinMicron = 52`, `rMaxMicron = 3000`, Lee et al., Phys. Rev. Lett.
   124, 101101, 2020) enters strictly through its measured window endpoints and explicit endpoint
   fractional-deviation hypotheses.
   - **Pure higher-dimensional power law (`n ≥ 3`, `d ≥ 4`):** no single `k_n ≥ 0` tracks `k₃ / r²`
     within fractional deviation `ε < deviationFloor = 737/763` across `[52 μm, 3000 μm]`
     (`pure_higherDim_excluded_on_measuredWindow`).
   - **Crossover model with matched asymptotic coupling (`k₃ = G`):** fractional deviation at most
     `ε < 1` at `rMinMicron = 52 μm` forces `R ≤ ε^(1/p) * 52 μm < 52 μm`
     (`crossover_matchedCoupling_radius_bound`).
   - **Crossover model with arbitrary fitted coupling `k₃ > 0`:** fractional deviation at most
     `ε < (rMaxMicron - rMinMicron) / (3 * rMaxMicron + rMinMicron) = 737 / 2263` (> 0.3256)
     at both window endpoints `[52 μm, 3000 μm]` forces `R < rMinMicron = 52 μm` for every `p ≥ 1`
     (`crossover_measuredWindow_radius_bound`).
   - **Macroscopic stability consequence:** for `p ≥ 2`, that same bound forces `r* < 2 * 52 μm`,
     so every circular orbit at radius `r ≥ 2 * rMinMicron` (`104 μm`, including `3.0 mm` and all
     macroscopic scales) is strictly stable (`measuredWindow_implies_macroscopic_orbits_stable`).

## Honest scope of the anchor (**BRIDGE** / **THESIS**)

- **BRIDGE:** As documented in `Unification.Anchors.InverseSquareLaw`, the published experiment
  reports its fit quality as an exclusion contour in the Yukawa `(α, λ)` family (`λ < 38.6 μm` at
  95% CL for gravitational strength), and no Lean declaration here consumes that Yukawa contour.
  The endpoint fractional-deviation inequalities (`ε < 737/2263` or `ε < 1`) are explicit
  hypotheses of the theorems below.
- **What the anchor allows:** It rules out uncompactified `d ≥ 4` power laws on `[52 μm, 3.0 mm]`
  and forces any two-regime crossover scale `R` consistent with those endpoint bounds to lie
  strictly below `rMinMicron = 52 μm`. It does **not** exclude extra dimensions with `R < 52 μm`,
  and does not probe physics below `52 μm`.
- **THESIS:** Reading the scale-dependent crossover of `effectiveDim` as evidence that spatial
  dimensionality belongs to the resolution scale of a gravitating record rather than to an
  ambient whole is a **THESIS** reading, not a mathematical theorem.
-/

namespace Unification.EffectiveDimensionOrbits

open Filter Topology
open scoped Asymptotics
open Unification.OrbitStability
open Unification.RecordMaintenanceCost
open Unification.Anchors.InverseSquareLaw

noncomputable section

/-! ## Section 1: Second-Derivative Test and Local Effective Spatial Dimension -/

/-- Local effective spatial dimension of a twice-differentiable attractive central potential `U`
at radius `r > 0`:
`d_eff(r) = 1 - r * U''(r) / U'(r) = 1 + n_eff(r)`,
where `n_eff(r) = -d(log U')/d(log r)` is the local decay exponent of the central force
`|F(r)| = U'(r)`. For a pure `d`-dimensional Gauss-law force `U'(r) = k * r^(1 - d)`,
`effectiveDim` equals `d` identically. -/
def effectiveDim (U' U'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 - r * U'' r / U' r

/-- **Second-derivative test for a strict local minimum:**
if `f` has derivative `f'` on a neighborhood of `r₀`, `f'(r₀) = 0`, and `f'` has strictly positive
derivative `s > 0` at `r₀`, then `r₀` is a strict local minimum of `f`. -/
theorem strictLocalMin_of_deriv_zero_secondDeriv_pos {f f' : ℝ → ℝ} {r₀ s : ℝ}
    (hf : ∀ᶠ x in 𝓝 r₀, HasDerivAt f (f' x) x)
    (hcrit : f' r₀ = 0)
    (h2 : HasDerivAt f' s r₀) (hs : 0 < s) :
    ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → f r₀ < f r := by
  have hslope : Tendsto (slope f' r₀) (𝓝[≠] r₀) (𝓝 s) :=
    hasDerivAt_iff_tendsto_slope.mp h2
  have hpos_slope : ∀ᶠ x in 𝓝[≠] r₀, 0 < slope f' r₀ x :=
    hslope.eventually (Ioi_mem_nhds hs)
  rcases Metric.eventually_nhds_iff.mp hf with ⟨δ₁, hδ₁, hball₁⟩
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpos_slope) with ⟨δ₂, hδ₂, hball₂⟩
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hderiv_on : ∀ x ∈ Set.Ioo (r₀ - δ) (r₀ + δ), HasDerivAt f (f' x) x := by
    intro x hx
    apply hball₁
    rw [Real.dist_eq, abs_lt]
    have h1 : δ ≤ δ₁ := min_le_left _ _
    constructor <;> linarith [hx.1, hx.2]
  have hcont_on : ContinuousOn f (Set.Ioo (r₀ - δ) (r₀ + δ)) := fun x hx =>
    (hderiv_on x hx).continuousAt.continuousWithinAt
  have hneg_left : ∀ x ∈ Set.Ioo (r₀ - δ) r₀, deriv f x < 0 := by
    intro x hx
    have hmem : x ∈ Set.Ioo (r₀ - δ) (r₀ + δ) := ⟨hx.1, by linarith [hx.2, hδ]⟩
    rw [(hderiv_on x hmem).deriv]
    have hdist : dist x r₀ < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      have h2' : δ ≤ δ₂ := min_le_right _ _
      constructor <;> linarith [hx.1, hx.2]
    have hne : x ≠ r₀ := ne_of_lt hx.2
    have hsl : 0 < slope f' r₀ x := hball₂ hdist hne
    rw [slope_def_field, hcrit, sub_zero] at hsl
    have hsub_neg : x - r₀ < 0 := sub_neg.mpr hx.2
    have hmul : f' x = (f' x / (x - r₀)) * (x - r₀) := by
      field_simp [hsub_neg.ne]
    rw [hmul]
    exact mul_neg_of_pos_of_neg hsl hsub_neg
  have hpos_right : ∀ x ∈ Set.Ioo r₀ (r₀ + δ), 0 < deriv f x := by
    intro x hx
    have hmem : x ∈ Set.Ioo (r₀ - δ) (r₀ + δ) := ⟨by linarith [hx.1, hδ], hx.2⟩
    rw [(hderiv_on x hmem).deriv]
    have hdist : dist x r₀ < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      have h2' : δ ≤ δ₂ := min_le_right _ _
      constructor <;> linarith [hx.1, hx.2]
    have hne : x ≠ r₀ := ne_of_gt hx.1
    have hsl : 0 < slope f' r₀ x := hball₂ hdist hne
    rw [slope_def_field, hcrit, sub_zero] at hsl
    have hsub_pos : 0 < x - r₀ := sub_pos.mpr hx.1
    have hmul : f' x = (f' x / (x - r₀)) * (x - r₀) := by
      field_simp [hsub_pos.ne']
    rw [hmul]
    exact mul_pos hsl hsub_pos
  have hanti : StrictAntiOn f (Set.Ioc (r₀ - δ) r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc (r₀ - δ) r₀)
      (hcont_on.mono fun x hx => ⟨hx.1, by linarith [hx.2, hδ]⟩) ?_
    intro x hx
    rw [interior_Ioc] at hx
    exact hneg_left x hx
  have hmono : StrictMonoOn f (Set.Ico r₀ (r₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico r₀ (r₀ + δ))
      (hcont_on.mono fun x hx => ⟨by linarith [hx.1, hδ], hx.2⟩) ?_
    intro x hx
    rw [interior_Ico] at hx
    exact hpos_right x hx
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun r hr hne => ?_⟩
  rw [Real.dist_eq, abs_lt] at hr
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨by linarith [hr.1], hlt.le⟩ ⟨by linarith [hδ], le_rfl⟩ hlt
  · exact hmono ⟨le_rfl, by linarith [hδ]⟩ ⟨hgt.le, by linarith [hr.2]⟩ hgt

/-- **Second-derivative test for a strict local maximum:**
if `f` has derivative `f'` on a neighborhood of `r₀`, `f'(r₀) = 0`, and `f'` has strictly negative
derivative `s < 0` at `r₀`, then `r₀` is a strict local maximum of `f`. -/
theorem strictLocalMax_of_deriv_zero_secondDeriv_neg {f f' : ℝ → ℝ} {r₀ s : ℝ}
    (hf : ∀ᶠ x in 𝓝 r₀, HasDerivAt f (f' x) x)
    (hcrit : f' r₀ = 0)
    (h2 : HasDerivAt f' s r₀) (hs : s < 0) :
    ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → f r < f r₀ := by
  have hneg_f : ∀ᶠ x in 𝓝 r₀, HasDerivAt (fun y => -f y) (-f' x) x := by
    filter_upwards [hf] with x hx
    exact hx.neg
  have hneg_crit : (-f' r₀) = 0 := by simp [hcrit]
  have hneg_2 : HasDerivAt (fun y => -f' y) (-s) r₀ := h2.neg
  have hmin := strictLocalMin_of_deriv_zero_secondDeriv_pos hneg_f hneg_crit hneg_2 (neg_pos.mpr hs)
  filter_upwards [hmin] with r hr hne
  linarith [hr hne]

/-- A strict local maximum at `r₀` cannot be a local minimum (hence cannot be a strict local
minimum). -/
theorem not_isLocalMin_of_strictLocalMax {f : ℝ → ℝ} {r₀ : ℝ}
    (hmax : ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → f r < f r₀) :
    ¬ IsLocalMin f r₀ := by
  intro hmin
  rcases Metric.eventually_nhds_iff.mp (hmax.and hmin) with ⟨ε, hε, hball⟩
  let r₁ : ℝ := r₀ + ε / 2
  have hdist : dist r₁ r₀ < ε := by
    rw [Real.dist_eq]
    dsimp [r₁]
    rw [show r₀ + ε / 2 - r₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have hne : r₁ ≠ r₀ := by dsimp [r₁]; linarith
  have ⟨hlt, hle⟩ := hball hdist
  exact not_lt_of_ge hle (hlt hne)

/-- First derivative of `vEff m L U` for any differentiable central potential `U` on `(0, ∞)`. -/
theorem hasDerivAt_vEff_general {m L r : ℝ} {U : ℝ → ℝ} {u' : ℝ}
    (hU : HasDerivAt U u' r) (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (vEff m L U) (-(L ^ 2 / m) * r ^ (-3 : ℝ) + u') r :=
  (hasDerivAt_centrifugal hm hr).add hU

/-- Second derivative of `vEff m L U` for any `C²` central potential `U` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_vEff_general {m L r : ℝ} {U U' : ℝ → ℝ} {u'' : ℝ}
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt U (U' x) x)
    (hU' : HasDerivAt U' u'' r)
    (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (deriv (vEff m L U)) ((3 * L ^ 2 / m) * r ^ (-4 : ℝ) + u'') r := by
  have hEq : deriv (vEff m L U) =ᶠ[𝓝 r] fun x => -(L ^ 2 / m) * x ^ (-3 : ℝ) + U' x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (hasDerivAt_vEff_general (hU x hx) hm hx).deriv
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-3 : ℝ)) ((-3 : ℝ) * r ^ ((-3 : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h1' : HasDerivAt (fun x : ℝ => -(L ^ 2 / m) * x ^ (-3 : ℝ))
      ((3 * L ^ 2 / m) * r ^ (-4 : ℝ)) r := by
    convert h1.const_mul (-(L ^ 2 / m)) using 1
    rw [show (-3 : ℝ) - 1 = -4 by norm_num]
    ring
  exact (h1'.add hU').congr_of_eventuallyEq hEq

/-- Force-balance characterization of circular orbits for a general differentiable central
potential `U`: `r₀ > 0` is a circular orbit iff `L² / m = r₀³ * U'(r₀)`. -/
theorem isCircularOrbit_general_iff {m L r₀ : ℝ} {U U' : ℝ → ℝ}
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt U (U' x) x) (hm : 0 < m) :
    IsCircularOrbit m L U r₀ ↔ 0 < r₀ ∧ L ^ 2 / m = r₀ ^ 3 * U' r₀ := by
  constructor
  · rintro ⟨hr₀, hderiv⟩
    refine ⟨hr₀, ?_⟩
    rw [(hasDerivAt_vEff_general (hU r₀ hr₀) hm hr₀).deriv] at hderiv
    have hr3 : r₀ ^ (-3 : ℝ) = (r₀ ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le, Real.rpow_natCast]
    rw [hr3] at hderiv
    have hr3_ne : r₀ ^ (3 : ℕ) ≠ 0 := by positivity
    have hmul : -(L ^ 2 / m) + r₀ ^ 3 * U' r₀ = 0 := by
      have h0 : r₀ ^ 3 * (-(L ^ 2 / m) * (r₀ ^ 3)⁻¹ + U' r₀) = 0 := by
        rw [hderiv, mul_zero]
      have heq : r₀ ^ 3 * (-(L ^ 2 / m) * (r₀ ^ 3)⁻¹ + U' r₀) = -(L ^ 2 / m) + r₀ ^ 3 * U' r₀ := by
        field_simp [hr3_ne]
      linarith
    linarith
  · rintro ⟨hr₀, hbal⟩
    refine ⟨hr₀, ?_⟩
    rw [(hasDerivAt_vEff_general (hU r₀ hr₀) hm hr₀).deriv]
    have hr3 : r₀ ^ (-3 : ℝ) = (r₀ ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le, Real.rpow_natCast]
    rw [hr3, hbal]
    have hr3_ne : r₀ ^ (3 : ℕ) ≠ 0 := by positivity
    field_simp [hr3_ne]
    ring

/-- Any radius `r₀ > 0` where the central force is strictly attractive (`U'(r₀) > 0`) admits a
unique positive angular momentum `L = √(m * r₀³ * U'(r₀))` giving a circular orbit at `r₀`. -/
theorem exists_angularMomentum_for_circularOrbit {m r₀ : ℝ} {U U' : ℝ → ℝ}
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt U (U' x) x)
    (hm : 0 < m) (hr₀ : 0 < r₀) (hF : 0 < U' r₀) :
    ∃ L : ℝ, 0 < L ∧ IsCircularOrbit m L U r₀ := by
  let L : ℝ := Real.sqrt (m * r₀ ^ 3 * U' r₀)
  have hprod : 0 < m * r₀ ^ 3 * U' r₀ := by positivity
  have hL : 0 < L := Real.sqrt_pos.mpr hprod
  refine ⟨L, hL, (isCircularOrbit_general_iff hU hm).mpr ⟨hr₀, ?_⟩⟩
  have hsq : L ^ 2 = m * r₀ ^ 3 * U' r₀ := Real.sq_sqrt hprod.le
  rw [hsq]
  field_simp [hm.ne']

/-- **Master scale-stability identity:** at any circular orbit `r₀ > 0` of a `C²` attractive
central potential (`U'(r₀) > 0`), the radial curvature of `V_eff` is governed strictly by the
local effective spatial dimension at `r₀`:
`V_eff''(r₀) = (4 - effectiveDim U' U'' r₀) * (U'(r₀) / r₀)`. -/
theorem secondDeriv_at_circularOrbit_eq_effectiveDim {m L r₀ : ℝ} {U U' U'' : ℝ → ℝ}
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt U (U' x) x)
    (hU' : HasDerivAt U' (U'' r₀) r₀)
    (hm : 0 < m) (hF : 0 < U' r₀)
    (hcirc : IsCircularOrbit m L U r₀) :
    deriv (deriv (vEff m L U)) r₀ = (4 - effectiveDim U' U'' r₀) * (U' r₀ / r₀) := by
  have ⟨hr₀, hbal⟩ := (isCircularOrbit_general_iff hU hm).mp hcirc
  rw [(hasDerivAt_deriv_vEff_general hU hU' hm hr₀).deriv]
  have hr4 : r₀ ^ (-4 : ℝ) = (r₀ ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le, Real.rpow_natCast]
  rw [hr4]
  have h3 : (3 * L ^ 2 / m) * (r₀ ^ 4)⁻¹ = 3 * (L ^ 2 / m) * (r₀ ^ 4)⁻¹ := by ring
  rw [h3, hbal]
  unfold effectiveDim
  have hr_ne : r₀ ≠ 0 := hr₀.ne'
  have hF_ne : U' r₀ ≠ 0 := hF.ne'
  field_simp [hr_ne, hF_ne]
  ring

/-- At any circular orbit `r₀ > 0` where `U'(r₀) > 0`, linear stability (`V_eff''(r₀) > 0`) holds
if and only if the local effective dimension at scale `r₀` is strictly less than `4`. -/
theorem stable_at_circularOrbit_iff_effectiveDim_lt_four {m L r₀ : ℝ} {U U' U'' : ℝ → ℝ}
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt U (U' x) x)
    (hU' : HasDerivAt U' (U'' r₀) r₀)
    (hm : 0 < m) (hF : 0 < U' r₀)
    (hcirc : IsCircularOrbit m L U r₀) :
    0 < deriv (deriv (vEff m L U)) r₀ ↔ effectiveDim U' U'' r₀ < 4 := by
  rw [secondDeriv_at_circularOrbit_eq_effectiveDim hU hU' hm hF hcirc]
  have hpos : 0 < U' r₀ / r₀ := div_pos hF hcirc.1
  rw [mul_pos_iff_of_pos_right hpos, sub_pos]

/-- If `effectiveDim U' U'' r₀ < 4` at a circular orbit `r₀ > 0` (`U'(r₀) > 0`), then `r₀` is both
linearly stable (`IsStableCircularOrbit`) and a strict local minimum of `vEff m L U`. -/
theorem strictLocalMin_at_circularOrbit_of_effectiveDim_lt_four {m L r₀ : ℝ} {U U' U'' : ℝ → ℝ}
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt U (U' x) x)
    (hU' : HasDerivAt U' (U'' r₀) r₀)
    (hm : 0 < m) (hF : 0 < U' r₀)
    (hcirc : IsCircularOrbit m L U r₀)
    (hdim : effectiveDim U' U'' r₀ < 4) :
    IsStableCircularOrbit m L U r₀ ∧
      ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff m L U r₀ < vEff m L U r := by
  have h2pos : 0 < deriv (deriv (vEff m L U)) r₀ :=
    (stable_at_circularOrbit_iff_effectiveDim_lt_four hU hU' hm hF hcirc).mpr hdim
  refine ⟨⟨hcirc, h2pos⟩, ?_⟩
  have hf : ∀ᶠ x in 𝓝 r₀, HasDerivAt (vEff m L U) (deriv (vEff m L U) x) x := by
    filter_upwards [Ioi_mem_nhds hcirc.1] with x hx
    exact (hasDerivAt_vEff_general (hU x hx) hm hx).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (deriv (vEff m L U)) (deriv (deriv (vEff m L U)) r₀) r₀ := by
    have hd := hasDerivAt_deriv_vEff_general (L := L) hU hU' hm hcirc.1
    rw [hd.deriv]
    exact hd
  exact strictLocalMin_of_deriv_zero_secondDeriv_pos hf hcirc.2 h2 h2pos

/-- If `effectiveDim U' U'' r₀ > 4` at a circular orbit `r₀ > 0` (`U'(r₀) > 0`), then
`V_eff''(r₀) < 0`, `r₀` is a strict local maximum of `vEff m L U`, and `r₀` is neither linearly
stable nor a local minimum. -/
theorem unstable_at_circularOrbit_of_effectiveDim_gt_four {m L r₀ : ℝ} {U U' U'' : ℝ → ℝ}
    (hU : ∀ x : ℝ, 0 < x → HasDerivAt U (U' x) x)
    (hU' : HasDerivAt U' (U'' r₀) r₀)
    (hm : 0 < m) (hF : 0 < U' r₀)
    (hcirc : IsCircularOrbit m L U r₀)
    (hdim : 4 < effectiveDim U' U'' r₀) :
    deriv (deriv (vEff m L U)) r₀ < 0 ∧
      (∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff m L U r < vEff m L U r₀) ∧
      ¬ IsLocalMin (vEff m L U) r₀ ∧
      ¬ IsStableCircularOrbit m L U r₀ := by
  have h2neg : deriv (deriv (vEff m L U)) r₀ < 0 := by
    rw [secondDeriv_at_circularOrbit_eq_effectiveDim hU hU' hm hF hcirc]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hdim) (div_pos hF hcirc.1)
  have hf : ∀ᶠ x in 𝓝 r₀, HasDerivAt (vEff m L U) (deriv (vEff m L U) x) x := by
    filter_upwards [Ioi_mem_nhds hcirc.1] with x hx
    exact (hasDerivAt_vEff_general (hU x hx) hm hx).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (deriv (vEff m L U)) (deriv (deriv (vEff m L U)) r₀) r₀ := by
    have hd := hasDerivAt_deriv_vEff_general (L := L) hU hU' hm hcirc.1
    rw [hd.deriv]
    exact hd
  have hmax := strictLocalMax_of_deriv_zero_secondDeriv_neg hf hcirc.2 h2 h2neg
  refine ⟨h2neg, hmax, not_isLocalMin_of_strictLocalMax hmax, ?_⟩
  rintro ⟨_, hpos⟩
  linarith

/-! ## Section 2: Power-Law Central Forces `F(r) = -k / r^n` and `d = 3` Selection -/

/-- Attractive central force `F(r) = -k / r^n = -k * r^(-n)` with arbitrary real exponent `n : ℝ`
and coupling `k`: `U'(r) = k * r^(-n)` for every `r > 0`.
When `n = d - 1` for a spatial dimension `d : ℕ`, this coincides identically with
`Unification.OrbitStability.HasGaussLaw d k U`. -/
def HasPowerLawForce (n k : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → HasDerivAt U (k * r ^ (-n)) r

/-- For spatial dimension `d : ℕ`, `HasPowerLawForce ((d : ℝ) - 1) k U` is equivalent to
`Unification.OrbitStability.HasGaussLaw d k U`. -/
theorem hasPowerLawForce_iff_hasGaussLaw (d : ℕ) (k : ℝ) (U : ℝ → ℝ) :
    HasPowerLawForce ((d : ℝ) - 1) k U ↔ HasGaussLaw d k U := by
  unfold HasPowerLawForce HasGaussLaw
  have hexp : -((d : ℝ) - 1) = 1 - (d : ℝ) := by ring
  simp only [hexp]

private lemma hasDerivAt_powerLaw_force (n k : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => k * x ^ (-n)) (-(k * n) * r ^ (-n - 1)) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-n)) ((-n) * r ^ (-n - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  convert h1.const_mul k using 1
  ring

/-- For a pure power-law central force `F(r) = -k / r^n` (`k ≠ 0`), the local effective spatial
dimension is constant and equal to `n + 1` at every `r > 0`. -/
theorem effectiveDim_powerLaw {n k r : ℝ} (hk : k ≠ 0) (hr : 0 < r) :
    effectiveDim (fun x => k * x ^ (-n)) (fun x => -(k * n) * x ^ (-n - 1)) r = n + 1 := by
  unfold effectiveDim
  have hrp : r ^ (-n) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hsplit : r * r ^ (-n - 1) = r ^ (-n) := by
    calc
      r * r ^ (-n - 1) = r ^ (1 : ℝ) * r ^ (-n - 1) := by rw [Real.rpow_one]
      _ = r ^ (1 + (-n - 1)) := (Real.rpow_add hr _ _).symm
      _ = r ^ (-n) := by congr 1; ring
  have hnum : r * (-(k * n) * r ^ (-n - 1)) = -(k * n) * r ^ (-n) := by
    calc
      r * (-(k * n) * r ^ (-n - 1)) = -(k * n) * (r * r ^ (-n - 1)) := by ring
      _ = -(k * n) * r ^ (-n) := by rw [hsplit]
  rw [hnum]
  field_simp [hk, hrp]
  ring

/-- Exact radial curvature at any circular orbit `r₀ > 0` for a power-law central force
`F(r) = -k / r^n`: `V_eff''(r₀) = (3 - n) * L² / (m * r₀⁴)`. -/
theorem powerLaw_secondDeriv_at_circularOrbit {n m k L r₀ : ℝ} {U : ℝ → ℝ}
    (hU : HasPowerLawForce n k U) (hm : 0 < m) (hk : 0 < k)
    (hcirc : IsCircularOrbit m L U r₀) :
    deriv (deriv (vEff m L U)) r₀ = (3 - n) * L ^ 2 / (m * r₀ ^ 4) := by
  have hr₀ : 0 < r₀ := hcirc.1
  have hF : 0 < k * r₀ ^ (-n) := mul_pos hk (Real.rpow_pos_of_pos hr₀ _)
  have h2 := secondDeriv_at_circularOrbit_eq_effectiveDim
    (U'' := fun x => -(k * n) * x ^ (-n - 1)) hU (hasDerivAt_powerLaw_force n k hr₀)
    hm hF hcirc
  rw [effectiveDim_powerLaw hk.ne' hr₀] at h2
  have ⟨_, hbal⟩ := (isCircularOrbit_general_iff hU hm).mp hcirc
  rw [h2]
  have hr_ne : r₀ ≠ 0 := hr₀.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hU'_eq : k * r₀ ^ (-n) = L ^ 2 / (m * r₀ ^ 3) := by
    have h1 : r₀ ^ 3 * (k * r₀ ^ (-n)) = L ^ 2 / m := hbal.symm
    have hr3_ne : r₀ ^ 3 ≠ 0 := by positivity
    calc
      k * r₀ ^ (-n) = (r₀ ^ 3 * (k * r₀ ^ (-n))) / r₀ ^ 3 := by field_simp [hr3_ne]
      _ = (L ^ 2 / m) / r₀ ^ 3 := by rw [h1]
      _ = L ^ 2 / (m * r₀ ^ 3) := by field_simp [hm_ne, hr3_ne]
  rw [hU'_eq]
  field_simp [hm_ne, hr_ne]
  ring

/-- At any circular orbit `r₀ > 0` of a power-law central force `F(r) = -k / r^n` (`m, k, L > 0`),
linear stability (`V_eff''(r₀) > 0`) holds if and only if `n < 3`. -/
theorem powerLaw_stable_at_circularOrbit_iff {n m k L r₀ : ℝ} {U : ℝ → ℝ}
    (hU : HasPowerLawForce n k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L)
    (hcirc : IsCircularOrbit m L U r₀) :
    0 < deriv (deriv (vEff m L U)) r₀ ↔ n < 3 := by
  rw [powerLaw_secondDeriv_at_circularOrbit hU hm hk hcirc]
  have hr₀ : 0 < r₀ := hcirc.1
  have hpos : 0 < L ^ 2 / (m * r₀ ^ 4) := by positivity
  rw [show (3 - n) * L ^ 2 / (m * r₀ ^ 4) = (3 - n) * (L ^ 2 / (m * r₀ ^ 4)) by ring,
    mul_pos_iff_of_pos_right hpos, sub_pos]

/-- Explicit circular-orbit radius `r₀ = (L² / (m * k))^(1 / (3 - n))` for a power-law force
with exponent `n ≠ 3`. -/
def powerLawCircularRadius (n m k L : ℝ) : ℝ :=
  (L ^ 2 / (m * k)) ^ ((3 - n)⁻¹)

theorem isCircularOrbit_powerLawCircularRadius {n m k L : ℝ} {U : ℝ → ℝ}
    (hn3 : n ≠ 3) (hU : HasPowerLawForce n k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    IsCircularOrbit m L U (powerLawCircularRadius n m k L) := by
  rw [isCircularOrbit_general_iff hU hm]
  have hbase : 0 < L ^ 2 / (m * k) := by positivity
  have hr₀ : 0 < powerLawCircularRadius n m k L := Real.rpow_pos_of_pos hbase _
  refine ⟨hr₀, ?_⟩
  have h3n : (3 : ℝ) - n ≠ 0 := sub_ne_zero.mpr hn3.symm
  have hpow : powerLawCircularRadius n m k L ^ (3 - n) = L ^ 2 / (m * k) := by
    unfold powerLawCircularRadius
    rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ h3n, Real.rpow_one]
  have hcombine : powerLawCircularRadius n m k L ^ (3 : ℕ) *
      powerLawCircularRadius n m k L ^ (-n) =
      powerLawCircularRadius n m k L ^ (3 - n) := by
    rw [← Real.rpow_natCast _ 3]
    simpa [sub_eq_add_neg] using (Real.rpow_add hr₀ (3 : ℝ) (-n)).symm
  calc
    L ^ 2 / m = k * (L ^ 2 / (m * k)) := by field_simp [hm.ne', hk.ne']
    _ = k * powerLawCircularRadius n m k L ^ (3 - n) := by rw [hpow]
    _ = powerLawCircularRadius n m k L ^ (3 : ℕ) * (k * powerLawCircularRadius n m k L ^ (-n)) := by
      rw [← hcombine]; ring

/-- At the critical exponent `n = 3` (corresponding to `d = 4`), if a circular orbit exists at
`r₀ > 0` then `V_eff` is constant on `(0, ∞)` and therefore has no strict local minimum. -/
private lemma powerLaw_n3_no_strictLocalMin {m k L r₀ : ℝ} {U : ℝ → ℝ}
    (hU : HasPowerLawForce 3 k U) (hm : 0 < m)
    (hcirc : IsCircularOrbit m L U r₀) :
    ¬ (∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff m L U r₀ < vEff m L U r) := by
  intro hstrict
  have ⟨hr₀, hbal⟩ := (isCircularOrbit_general_iff hU hm).mp hcirc
  have hk_eq : L ^ 2 / m = k := by
    have hmul : r₀ ^ (3 : ℕ) * r₀ ^ (-(3 : ℝ)) = 1 := by
      rw [← Real.rpow_natCast r₀ 3, ← Real.rpow_add hr₀]
      norm_num
    calc
      L ^ 2 / m = r₀ ^ 3 * (k * r₀ ^ (-(3 : ℝ))) := hbal
      _ = k * (r₀ ^ 3 * r₀ ^ (-(3 : ℝ))) := by ring
      _ = k := by rw [hmul, mul_one]
  have hderiv0 : ∀ x : ℝ, 0 < x → HasDerivAt (vEff m L U) 0 x := by
    intro x hx
    have hd := hasDerivAt_vEff_general (L := L) (hU x hx) hm hx
    rw [hk_eq] at hd
    convert hd using 1
    ring
  rcases Metric.eventually_nhds_iff.mp (hstrict.and (Ioi_mem_nhds hr₀)) with ⟨ε, hε, hball⟩
  let r₁ : ℝ := r₀ + ε / 2
  have hr₁_gt : r₀ < r₁ := by dsimp [r₁]; linarith
  have hdist : dist r₁ r₀ < ε := by
    rw [Real.dist_eq]
    dsimp [r₁]
    rw [show r₀ + ε / 2 - r₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have ⟨hlt, _⟩ := hball hdist
  have hcont : ContinuousOn (vEff m L U) (Set.Icc r₀ r₁) := fun x hx =>
    (hderiv0 x (lt_of_lt_of_le hr₀ hx.1)).continuousAt.continuousWithinAt
  have hslope : ∀ x ∈ Set.Ioo r₀ r₁, HasDerivAt (vEff m L U) ((fun _ => (0 : ℝ)) x) x :=
    fun x hx => hderiv0 x (lt_trans hr₀ hx.1)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (vEff m L U) (fun _ => (0 : ℝ)) hr₁_gt hcont hslope
  have hne : r₁ - r₀ ≠ 0 := sub_ne_zero.mpr hr₁_gt.ne'
  have hdiff0 : vEff m L U r₁ - vEff m L U r₀ = 0 :=
    (div_eq_zero_iff.mp hc.symm).resolve_right hne
  have := hlt hr₁_gt.ne'
  linarith

/-- **Power-law circular-orbit stability (second-derivative form):**
for an attractive central force `F(r) = -k / r^n` (`m, k, L > 0`, arbitrary real exponent `n : ℝ`),
a linearly stable circular orbit (`V_eff'(r₀) = 0 ∧ V_eff''(r₀) > 0`) exists iff `n < 3`. -/
theorem powerLaw_stable_circularOrbit_iff {n m k L : ℝ} {U : ℝ → ℝ}
    (hU : HasPowerLawForce n k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    (∃ r₀ : ℝ, IsStableCircularOrbit m L U r₀) ↔ n < 3 := by
  constructor
  · rintro ⟨r₀, hcirc, h2pos⟩
    exact (powerLaw_stable_at_circularOrbit_iff hU hm hk hL hcirc).mp h2pos
  · intro hlt
    have hcirc := isCircularOrbit_powerLawCircularRadius (ne_of_lt hlt) hU hm hk hL
    exact ⟨powerLawCircularRadius n m k L, hcirc,
      (powerLaw_stable_at_circularOrbit_iff hU hm hk hL hcirc).mpr hlt⟩

/-- **Power-law circular-orbit stability (strict local minimum form):**
for an attractive central force `F(r) = -k / r^n` (`m, k, L > 0`, arbitrary real exponent `n : ℝ`),
a circular orbit at which `V_eff` has a strict local minimum exists if and only if `n < 3`. -/
theorem powerLaw_strictLocalMin_circularOrbit_iff {n m k L : ℝ} {U : ℝ → ℝ}
    (hU : HasPowerLawForce n k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    (∃ r₀ : ℝ, IsCircularOrbit m L U r₀ ∧
      ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff m L U r₀ < vEff m L U r) ↔ n < 3 := by
  constructor
  · rintro ⟨r₀, hcirc, hstrict⟩
    by_contra hge
    have hle : 3 ≤ n := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact powerLaw_n3_no_strictLocalMin hU hm hcirc hstrict
    · have hF : 0 < k * r₀ ^ (-n) := mul_pos hk (Real.rpow_pos_of_pos hcirc.1 _)
      have hdim : 4 < effectiveDim (fun x => k * x ^ (-n)) (fun x => -(k * n) * x ^ (-n - 1)) r₀ := by
        rw [effectiveDim_powerLaw hk.ne' hcirc.1]
        linarith
      have hnotmin := (unstable_at_circularOrbit_of_effectiveDim_gt_four hU
        (hasDerivAt_powerLaw_force n k hcirc.1) hm hF hcirc hdim).2.2.1
      apply hnotmin
      filter_upwards [hstrict] with r hr
      by_cases heq : r = r₀
      · subst heq; exact le_rfl
      · exact (hr heq).le
  · intro hlt
    have hcirc := isCircularOrbit_powerLawCircularRadius (ne_of_lt hlt) hU hm hk hL
    have hr₀ : 0 < powerLawCircularRadius n m k L := hcirc.1
    have hdim : effectiveDim (fun x => k * x ^ (-n))
        (fun x => -(k * n) * x ^ (-n - 1)) (powerLawCircularRadius n m k L) < 4 := by
      rw [effectiveDim_powerLaw hk.ne' hr₀]
      linarith
    have hmin := (strictLocalMin_at_circularOrbit_of_effectiveDim_lt_four hU
      (hasDerivAt_powerLaw_force n k hr₀) hm (mul_pos hk (Real.rpow_pos_of_pos hr₀ _))
      hcirc hdim).2
    exact ⟨powerLawCircularRadius n m k L, hcirc, hmin⟩

/-- Specialization to spatial dimension `d : ℕ` (`n = d - 1`): a Gauss-law central potential has
a strict-local-minimum circular orbit if and only if `d < 4`. -/
theorem gaussLaw_strictLocalMin_iff_lt_four {d : ℕ} {m k L : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    (∃ r₀ : ℝ, IsCircularOrbit m L U r₀ ∧
      ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff m L U r₀ < vEff m L U r) ↔ d < 4 := by
  have hP : HasPowerLawForce ((d : ℝ) - 1) k U := (hasPowerLawForce_iff_hasGaussLaw d k U).mpr hU
  rw [powerLaw_strictLocalMin_circularOrbit_iff hP hm hk hL]
  constructor
  · intro h
    have : (d : ℝ) < ((4 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : (d : ℝ) < 4 := by exact_mod_cast h
    linarith

/-- Combining Pólya transience (`RecordEscapes d`) with strict-local-minimum circular-orbit
stability under the canonical `d`-dimensional Gauss-law potential selects `d = 3` uniquely
(reusing `Unification.OrbitStability.stable_dimension_gaussPotential_iff_three`).

**THESIS:** Reading `RecordEscapes d` (Pólya transience) and circular-orbit stability as the
survival conditions of a gravitating record is a **THESIS** reading. -/
theorem dimension_three_from_powerLaw_and_polya (d : ℕ) {m k L : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    (RecordEscapes d ∧ 2 ≤ d ∧
      ∃ r₀ : ℝ, IsCircularOrbit m L (gaussPotential d k) r₀ ∧
        ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff m L (gaussPotential d k) r₀ < vEff m L (gaussPotential d k) r) ↔
    d = 3 := by
  rw [← stable_dimension_gaussPotential_iff_three d hm hk hL]
  refine and_congr_right fun _ => ?_
  unfold HasStableBoundOrbit
  refine and_congr_right fun hd => ?_
  rw [gaussLaw_strictLocalMin_iff_lt_four (hasGaussLaw_gaussPotential hd k) hm hk hL,
    ehrenfest_gaussPotential_iff hd hm hk hL]

/-- Reuses `Unification.RecordMaintenanceCost.record_maintenance_polya_green_bounded_iff_d3`
directly: bounded Landauer maintenance heat under Pólya returns and radial Green's potential holds
if and only if `d = 3`.

**THESIS:** Reading bounded maintenance heat as persistence of a physical record in `d` effective
spatial dimensions is a **THESIS** reading. -/
theorem dimension_three_from_bounded_maintenance {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (h : CleanOverwriteHypothesis bath)
    {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (RecordStabilityD3.vEffGreen L d) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (Polya.returnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (RecordStabilityD3.vEffGreen L d)) r₀) m δ₀ Δv ε dt))) ↔
    d = 3 :=
  record_maintenance_polya_green_bounded_iff_d3 hd bath h hL hm hδ₀ hΔv hε hdt

/-- Reuses `Unification.PolyaReturns.record_maintenance_bounded_iff_d3_srw` directly (discharged
simple random walk on `ℤ^d` with zero return-asymptotic assumption). -/
theorem dimension_three_from_bounded_maintenance_srw {d : ℕ} (hd : 1 ≤ d)
    (bath : Landauer.ThermalBath) (h : CleanOverwriteHypothesis bath)
    {L m δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (RecordStabilityD3.vEff L (d : ℝ)) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath (PolyaReturns.srwReturnProb d) h.bitsPerRewrite r₀
        (deriv (deriv (RecordStabilityD3.vEff L (d : ℝ))) r₀) m δ₀ Δv ε dt))) ↔
    d = 3 :=
  PolyaReturns.record_maintenance_bounded_iff_d3_srw hd bath h hL hm hδ₀ hΔv hε hdt

/-! ## Section 3: General Asymptotic Crossover and Explicit Two-Regime Interpolating Model -/

/-! ### 3a. General asymptotic power-law regimes (`r → ∞` and `r → 0⁺`) -/

private lemma tendsto_effectiveDim_of_asymp {l : Filter ℝ}
    (hpos : ∀ᶠ r in l, (0 : ℝ) < r)
    {U' U'' : ℝ → ℝ} {c e : ℝ} (hc : 0 < c) (he : 0 < e)
    (hU' : U' ~[l] fun r : ℝ => c * e * r ^ (-(e + 1)))
    (hU'' : U'' ~[l] fun r : ℝ => -(c * e * (e + 1)) * r ^ (-(e + 2))) :
    Tendsto (effectiveDim U' U'') l (𝓝 (e + 2)) := by
  have hrU'' : (fun r : ℝ => r * U'' r) ~[l]
      (fun r : ℝ => -(c * e * (e + 1)) * r ^ (-(e + 1))) := by
    have hmul := (Asymptotics.IsEquivalent.refl (u := fun r : ℝ => r) (l := l)).mul hU''
    have heq : (fun r : ℝ => r * (-(c * e * (e + 1)) * r ^ (-(e + 2)))) =ᶠ[l]
        (fun r : ℝ => -(c * e * (e + 1)) * r ^ (-(e + 1))) := by
      filter_upwards [hpos] with r hr
      have hpow : r * r ^ (-(e + 2)) = r ^ (-(e + 1)) := by
        calc
          r * r ^ (-(e + 2)) = r ^ (1 : ℝ) * r ^ (-(e + 2)) := by rw [Real.rpow_one]
          _ = r ^ (1 + -(e + 2)) := (Real.rpow_add hr _ _).symm
          _ = r ^ (-(e + 1)) := by congr 1; ring
      calc
        r * (-(c * e * (e + 1)) * r ^ (-(e + 2)))
          = -(c * e * (e + 1)) * (r * r ^ (-(e + 2))) := by ring
        _ = -(c * e * (e + 1)) * r ^ (-(e + 1)) := by rw [hpow]
    exact hmul.trans heq.isEquivalent
  have hratio : (fun r : ℝ => r * U'' r / U' r) ~[l] (fun _ : ℝ => -(e + 1)) := by
    have hdiv := hrU''.div hU'
    have heq : (fun r : ℝ => (-(c * e * (e + 1)) * r ^ (-(e + 1))) / (c * e * r ^ (-(e + 1)))) =ᶠ[l]
        (fun _ : ℝ => -(e + 1)) := by
      filter_upwards [hpos] with r hr
      have hrp : r ^ (-(e + 1)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      have hce : c * e ≠ 0 := (mul_pos hc he).ne'
      field_simp [hce, hrp]
    exact hdiv.trans heq.isEquivalent
  have hne : (-(e + 1) : ℝ) ≠ 0 := by linarith
  have ht_ratio : Tendsto (fun r : ℝ => r * U'' r / U' r) l (𝓝 (-(e + 1))) :=
    (Asymptotics.isEquivalent_const_iff_tendsto hne).mp hratio
  have ht : Tendsto (fun r : ℝ => 1 - r * U'' r / U' r) l (𝓝 (1 - (-(e + 1)))) :=
    tendsto_const_nhds.sub ht_ratio
  have hval : (1 : ℝ) - (-(e + 1)) = e + 2 := by ring
  rw [hval] at ht
  exact ht

private lemma eventually_pos_of_asymp {l : Filter ℝ}
    (hpos : ∀ᶠ r in l, (0 : ℝ) < r)
    {U' : ℝ → ℝ} {c e : ℝ} (hc : 0 < c) (he : 0 < e)
    (hU' : U' ~[l] fun r : ℝ => c * e * r ^ (-(e + 1))) :
    ∀ᶠ r in l, 0 < U' r := by
  have hb := hU'.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hb, hpos] with r hr hrpos
  have hg : 0 < c * e * r ^ (-(e + 1)) := mul_pos (mul_pos hc he) (Real.rpow_pos_of_pos hrpos _)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hg, abs_le] at hr
  linarith

/-- **General large-radius orbital stability:**
if a `C²` central potential `U` on `(0, ∞)` has force and curvature matching an attractive
potential `V(r) ~ -c * r^(-e)` as `r → ∞` with `c > 0` and `0 < e < 2` (so asymptotic effective
dimension `e + 2 < 4`), then `effectiveDim U' U'' → e + 2 < 4` as `r → ∞`, and there exists
`R_hi > 0` such that for every radius `r > R_hi`:
1. the force is strictly attractive (`U'(r) > 0`), so a circular orbit at radius `r` exists for
   some `L > 0` (for every mass `m > 0`); and
2. every circular orbit at radius `r` is linearly stable (`IsStableCircularOrbit`) and a strict
   local minimum of `vEff m L U`. -/
theorem large_circularOrbits_stable_of_asymp {U U' U'' : ℝ → ℝ} {c e : ℝ}
    (hU : ∀ r : ℝ, 0 < r → HasDerivAt U (U' r) r)
    (hU' : ∀ r : ℝ, 0 < r → HasDerivAt U' (U'' r) r)
    (hc : 0 < c) (he0 : 0 < e) (he2 : e < 2)
    (hU'_asymp : U' ~[atTop] fun r : ℝ => c * e * r ^ (-(e + 1)))
    (hU''_asymp : U'' ~[atTop] fun r : ℝ => -(c * e * (e + 1)) * r ^ (-(e + 2))) :
    Tendsto (effectiveDim U' U'') atTop (𝓝 (e + 2)) ∧
      ∃ R_hi : ℝ, 0 < R_hi ∧ ∀ r : ℝ, R_hi < r →
        0 < U' r ∧ effectiveDim U' U'' r < 4 ∧
        (∀ m : ℝ, 0 < m → ∃ L : ℝ, 0 < L ∧ IsStableCircularOrbit m L U r) ∧
        (∀ m L : ℝ, 0 < m → IsCircularOrbit m L U r →
          IsStableCircularOrbit m L U r ∧
            ∀ᶠ x in 𝓝 r, x ≠ r → vEff m L U r < vEff m L U x) := by
  have ht := tendsto_effectiveDim_of_asymp (eventually_gt_atTop (0 : ℝ)) hc he0 hU'_asymp hU''_asymp
  have hdim_ev : ∀ᶠ r in atTop, effectiveDim U' U'' r < 4 :=
    ht.eventually (Iio_mem_nhds (by linarith : e + 2 < 4))
  have hF_ev : ∀ᶠ r in atTop, 0 < U' r :=
    eventually_pos_of_asymp (eventually_gt_atTop (0 : ℝ)) hc he0 hU'_asymp
  rcases eventually_atTop.mp (hF_ev.and hdim_ev) with ⟨R0, hR0⟩
  let R_hi : ℝ := max R0 1
  have hR_hi_pos : 0 < R_hi := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  refine ⟨ht, R_hi, hR_hi_pos, fun r hr => ?_⟩
  have hr0 : 0 < r := lt_trans hR_hi_pos hr
  have hrR0 : R0 ≤ r := le_trans (le_max_left R0 1) hr.le
  have ⟨hF, hdim⟩ := hR0 r hrR0
  refine ⟨hF, hdim, ?_, ?_⟩
  · intro m hm
    obtain ⟨L, hL, hcirc⟩ := exists_angularMomentum_for_circularOrbit hU hm hr0 hF
    exact ⟨L, hL,
      (strictLocalMin_at_circularOrbit_of_effectiveDim_lt_four hU (hU' r hr0) hm hF hcirc hdim).1⟩
  · intro m L hm hcirc
    exact strictLocalMin_at_circularOrbit_of_effectiveDim_lt_four hU (hU' r hr0) hm hF hcirc hdim

/-- **General small-radius orbital instability:**
if a `C²` central potential `U` on `(0, ∞)` has force and curvature matching an attractive
potential `V(r) ~ -c₀ * r^(-e₀)` as `r → 0⁺` with `c₀ > 0` and `e₀ > 2` (so asymptotic effective
dimension `e₀ + 2 > 4`), then `effectiveDim U' U'' → e₀ + 2 > 4` as `r → 0⁺`, and there exists
`R_lo > 0` such that for every radius `0 < r < R_lo`:
1. the force is strictly attractive (`U'(r) > 0`), so circular orbits exist at radius `r`; and
2. every circular orbit at radius `r` is strictly unstable (`V_eff''(r) < 0`, strict local
   maximum, not a local minimum). -/
theorem small_circularOrbits_unstable_of_asymp {U U' U'' : ℝ → ℝ} {c₀ e₀ : ℝ}
    (hU : ∀ r : ℝ, 0 < r → HasDerivAt U (U' r) r)
    (hU' : ∀ r : ℝ, 0 < r → HasDerivAt U' (U'' r) r)
    (hc₀ : 0 < c₀) (he₀ : 2 < e₀)
    (hU'_asymp : U' ~[𝓝[>] 0] fun r : ℝ => c₀ * e₀ * r ^ (-(e₀ + 1)))
    (hU''_asymp : U'' ~[𝓝[>] 0] fun r : ℝ => -(c₀ * e₀ * (e₀ + 1)) * r ^ (-(e₀ + 2))) :
    Tendsto (effectiveDim U' U'') (𝓝[>] 0) (𝓝 (e₀ + 2)) ∧
      ∃ R_lo : ℝ, 0 < R_lo ∧ ∀ r : ℝ, 0 < r → r < R_lo →
        0 < U' r ∧ 4 < effectiveDim U' U'' r ∧
        (∀ m L : ℝ, 0 < m → IsCircularOrbit m L U r →
          deriv (deriv (vEff m L U)) r < 0 ∧
            (∀ᶠ x in 𝓝 r, x ≠ r → vEff m L U x < vEff m L U r) ∧
            ¬ IsLocalMin (vEff m L U) r ∧
            ¬ IsStableCircularOrbit m L U r) := by
  have he₀_pos : 0 < e₀ := lt_trans (by norm_num) he₀
  have ht := tendsto_effectiveDim_of_asymp self_mem_nhdsWithin hc₀ he₀_pos hU'_asymp hU''_asymp
  have hdim_ev : ∀ᶠ r in 𝓝[>] 0, 4 < effectiveDim U' U'' r :=
    ht.eventually (Ioi_mem_nhds (by linarith : 4 < e₀ + 2))
  have hF_ev : ∀ᶠ r in 𝓝[>] 0, 0 < U' r :=
    eventually_pos_of_asymp self_mem_nhdsWithin hc₀ he₀_pos hU'_asymp
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hF_ev.and hdim_ev)) with
    ⟨R_lo, hR_lo, hball⟩
  refine ⟨ht, R_lo, hR_lo, fun r hr0 hrlt => ?_⟩
  have hdist : dist r 0 < R_lo := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact hrlt
  have ⟨hF, hdim⟩ := hball hdist hr0
  refine ⟨hF, hdim, fun m L hm hcirc => ?_⟩
  exact unstable_at_circularOrbit_of_effectiveDim_gt_four hU (hU' r hr0) hm hF hcirc hdim

/-- **General two-regime crossover dichotomy:**
if a `C²` attractive central potential `U` on `(0, ∞)` with continuous `U''` behaves like
`-c * r^(-e)` (`0 < e < 2`) as `r → ∞` and like `-c₀ * r^(-e₀)` (`e₀ > 2`) as `r → 0⁺`, then
there exist `0 < R_lo < R_hi` and an intermediate crossover scale `r* ∈ [R_lo, R_hi]` such that:
- every circular orbit with `r > R_hi` is strictly stable (`V_eff''(r) > 0`, strict local minimum),
- every circular orbit with `0 < r < R_lo` is strictly unstable (`V_eff''(r) < 0`, strict local
  maximum), and
- `effectiveDim U' U'' r* = 4` at the intermediate scale `r*`. -/
theorem general_crossover_orbit_dichotomy {U U' U'' : ℝ → ℝ} {c e c₀ e₀ : ℝ}
    (hU : ∀ r : ℝ, 0 < r → HasDerivAt U (U' r) r)
    (hU' : ∀ r : ℝ, 0 < r → HasDerivAt U' (U'' r) r)
    (hU'_pos : ∀ r : ℝ, 0 < r → 0 < U' r)
    (hU''_cont : ContinuousOn U'' (Set.Ioi 0))
    (hc : 0 < c) (he0 : 0 < e) (he2 : e < 2)
    (hc₀ : 0 < c₀) (he₀ : 2 < e₀)
    (hU'_inf : U' ~[atTop] fun r : ℝ => c * e * r ^ (-(e + 1)))
    (hU''_inf : U'' ~[atTop] fun r : ℝ => -(c * e * (e + 1)) * r ^ (-(e + 2)))
    (hU'_zero : U' ~[𝓝[>] 0] fun r : ℝ => c₀ * e₀ * r ^ (-(e₀ + 1)))
    (hU''_zero : U'' ~[𝓝[>] 0] fun r : ℝ => -(c₀ * e₀ * (e₀ + 1)) * r ^ (-(e₀ + 2))) :
    ∃ R_lo R_hi r_star : ℝ, 0 < R_lo ∧ R_lo ≤ r_star ∧ r_star ≤ R_hi ∧
      effectiveDim U' U'' r_star = 4 ∧
      (∀ r : ℝ, R_hi < r → ∀ m L : ℝ, 0 < m → IsCircularOrbit m L U r →
        IsStableCircularOrbit m L U r ∧
          ∀ᶠ x in 𝓝 r, x ≠ r → vEff m L U r < vEff m L U x) ∧
      (∀ r : ℝ, 0 < r → r < R_lo → ∀ m L : ℝ, 0 < m → IsCircularOrbit m L U r →
        deriv (deriv (vEff m L U)) r < 0 ∧ ¬ IsLocalMin (vEff m L U) r) := by
  obtain ⟨_, R_hi₀, hR_hi₀, hlarge⟩ :=
    large_circularOrbits_stable_of_asymp hU hU' hc he0 he2 hU'_inf hU''_inf
  obtain ⟨_, R_lo₀, hR_lo₀, hsmall⟩ :=
    small_circularOrbits_unstable_of_asymp hU hU' hc₀ he₀ hU'_zero hU''_zero
  let R_lo : ℝ := min (R_lo₀ / 2) R_hi₀
  let R_hi : ℝ := max (R_hi₀ + 1) (R_lo + 1)
  have hR_lo_pos : 0 < R_lo := lt_min (half_pos hR_lo₀) hR_hi₀
  have hR_lo_lt : R_lo < R_lo₀ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR_lo₀)
  have hR_hi_gt : R_hi₀ < R_hi :=
    lt_of_lt_of_le (by linarith : R_hi₀ < R_hi₀ + 1) (le_max_left _ _)
  have hR_le : R_lo ≤ R_hi :=
    le_trans (by linarith : R_lo ≤ R_lo + 1) (le_max_right _ _)
  have hdim_lo : 4 < effectiveDim U' U'' R_lo := (hsmall R_lo hR_lo_pos hR_lo_lt).2.1
  have hdim_hi : effectiveDim U' U'' R_hi < 4 := (hlarge R_hi hR_hi_gt).2.1
  have hcont_dim : ContinuousOn (effectiveDim U' U'') (Set.Icc R_lo R_hi) := by
    unfold effectiveDim
    have hsub : Set.Icc R_lo R_hi ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hR_lo_pos hx.1
    have hU'_cont : ContinuousOn U' (Set.Icc R_lo R_hi) := fun x hx =>
      (hU' x (hsub hx)).continuousAt.continuousWithinAt
    refine continuousOn_const.sub ?_
    refine ContinuousOn.div (continuousOn_id.mul (hU''_cont.mono hsub)) hU'_cont ?_
    intro x hx
    exact (hU'_pos x (hsub hx)).ne'
  have hmem : (4 : ℝ) ∈ Set.Icc (effectiveDim U' U'' R_hi) (effectiveDim U' U'' R_lo) :=
    ⟨hdim_hi.le, hdim_lo.le⟩
  obtain ⟨r_star, hr_mem, hr_eq⟩ := intermediate_value_Icc' hR_le hcont_dim hmem
  refine ⟨R_lo, R_hi, r_star, hR_lo_pos, hr_mem.1, hr_mem.2, hr_eq, ?_, ?_⟩
  · intro r hr m L hm hcirc
    exact (hlarge r (lt_trans hR_hi_gt hr)).2.2.2 m L hm hcirc
  · intro r hr0 hrlt m L hm hcirc
    have h := (hsmall r hr0 (lt_trans hrlt hR_lo_lt)).2.2 m L hm hcirc
    exact ⟨h.1, h.2.2.1⟩

/-! ### 3b. Explicit Yukawa-free two-regime crossover family -/

/-- Explicit Yukawa-free two-regime gravitational potential for `p` extra compact dimensions
(ambient spatial dimension `3 + p`), compactification scale `R > 0`, and large-scale 3D coupling
`G > 0`:
`U(r) = -G * (r⁻¹ + R^p / ((p + 1) * r^(p + 1)))`.
- For `r ≫ R`, `U(r) ~ -G / r` (3D Newtonian potential).
- For `r ≪ R`, `U(r) ~ -(G * R^p / (p + 1)) / r^(1 + p)` (`(3 + p)`-dimensional Gauss potential,
  matching `G_{3+p} ≍ G * R^p`). -/
def crossoverPotential (p R G r : ℝ) : ℝ :=
  -(G * (r ^ (-1 : ℝ) + R ^ p / (p + 1) * r ^ (-(p + 1))))

/-- Exact force magnitude `U'(r) = G * (r^(-2) + R^p * r^(-(p + 2))) = (G / r²) * (1 + (R / r)^p)`
of `crossoverPotential p R G` on `r > 0`. -/
def crossoverForceMag (p R G r : ℝ) : ℝ :=
  G * (r ^ (-2 : ℝ) + R ^ p * r ^ (-(p + 2)))

/-- Exact second radial derivative `U''(r) = -G * (2 r^(-3) + (p + 2) R^p r^(-(p + 3)))`
of `crossoverPotential p R G` on `r > 0`. -/
def crossoverSecondDeriv (p R G r : ℝ) : ℝ :=
  -(G * (2 * r ^ (-3 : ℝ) + (p + 2) * R ^ p * r ^ (-(p + 3))))

/-- Exact stability crossover radius `r* = (p - 1)^(1/p) * R` for `p > 1` extra dimensions.
For `p ≥ 2` (`k_extra ≥ 2`), `R ≤ r* < 2 * R` (with `r* = R` at `p = 2`). -/
def crossoverRadius (p R : ℝ) : ℝ :=
  (p - 1) ^ p⁻¹ * R

theorem crossoverForceMag_pos {p R G r : ℝ} (hR : 0 < R) (hG : 0 < G) (hr : 0 < r) :
    0 < crossoverForceMag p R G r := by
  unfold crossoverForceMag
  have h1 : 0 < r ^ (-2 : ℝ) := Real.rpow_pos_of_pos hr _
  have h2 : 0 < R ^ p := Real.rpow_pos_of_pos hR _
  have h3 : 0 < r ^ (-(p + 2)) := Real.rpow_pos_of_pos hr _
  positivity

/-- Factored form `crossoverForceMag p R G r = (G / r²) * (1 + (R / r)^p)` on `r > 0`, `R > 0`. -/
theorem crossoverForceMag_eq_factor {p R G r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    crossoverForceMag p R G r = (G / r ^ 2) * (1 + (R / r) ^ p) := by
  unfold crossoverForceMag
  have hr2 : r ^ (-2 : ℝ) = (r ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  have hsplit : r ^ (-(p + 2)) = r ^ (-2 : ℝ) * r ^ (-p) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hdiv : (R / r) ^ p = R ^ p * r ^ (-p) := by
    rw [Real.div_rpow hR.le hr.le, div_eq_mul_inv, Real.rpow_neg hr.le]
  rw [hsplit, hdiv, hr2]
  ring

/-- First radial derivative of `crossoverPotential p R G` on `(0, ∞)` (for `p > -1`). -/
theorem hasDerivAt_crossoverPotential {p R G r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    HasDerivAt (crossoverPotential p R G) (crossoverForceMag p R G r) r := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-1 : ℝ)) ((-1 : ℝ) * r ^ ((-1 : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (-(p + 1)))
      ((-(p + 1)) * r ^ (-(p + 1) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2' := h2.const_mul (R ^ p / (p + 1))
  have hsum := ((h1.add h2').const_mul G).neg
  have hsum' : HasDerivAt (crossoverPotential p R G)
      (-(G * ((-1 : ℝ) * r ^ ((-1 : ℝ) - 1) +
        R ^ p / (p + 1) * (-(p + 1) * r ^ (-(p + 1) - 1))))) r := by
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    rfl
  convert hsum' using 1
  unfold crossoverForceMag
  have he1 : (-1 : ℝ) - 1 = -2 := by norm_num
  have he2 : -(p + 1) - 1 = -(p + 2) := by ring
  rw [he1, he2]
  field_simp [hp1]
  ring

/-- Second radial derivative of `crossoverPotential p R G` on `(0, ∞)`. -/
theorem hasDerivAt_crossoverForceMag {p R G r : ℝ} (hr : 0 < r) :
    HasDerivAt (crossoverForceMag p R G) (crossoverSecondDeriv p R G r) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-2 : ℝ)) ((-2 : ℝ) * r ^ ((-2 : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (-(p + 2)))
      ((-(p + 2)) * r ^ (-(p + 2) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hsum := (h1.add (h2.const_mul (R ^ p))).const_mul G
  have hsum' : HasDerivAt (crossoverForceMag p R G)
      (G * ((-2 : ℝ) * r ^ ((-2 : ℝ) - 1) +
        R ^ p * (-(p + 2) * r ^ (-(p + 2) - 1)))) r := by
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    rfl
  convert hsum' using 1
  unfold crossoverSecondDeriv
  have he1 : (-2 : ℝ) - 1 = -3 := by norm_num
  have he2 : -(p + 2) - 1 = -(p + 3) := by ring
  rw [he1, he2]
  ring

/-- **Exact scale-dependent effective dimension of the crossover model:**
`effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G) r = 3 + p / (1 + (r / R)^p)`.
It decreases strictly from `3 + p` as `r → 0⁺` to `3` as `r → ∞`. -/
theorem crossover_effectiveDim_eq {p R G r : ℝ} (hR : 0 < R) (hG : 0 < G) (hr : 0 < r) :
    effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G) r =
      3 + p / (1 + (r / R) ^ p) := by
  unfold effectiveDim crossoverForceMag crossoverSecondDeriv
  have hr2_ne : r ^ (-2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hRp_pos : 0 < R ^ p := Real.rpow_pos_of_pos hR _
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr _
  have hrr : (r / R) ^ p = r ^ p / R ^ p := Real.div_rpow hr.le hR.le p
  have h1 : r * r ^ (-3 : ℝ) = r ^ (-2 : ℝ) := by
    calc
      r * r ^ (-3 : ℝ) = r ^ (1 : ℝ) * r ^ (-3 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((1 : ℝ) + (-3 : ℝ)) := (Real.rpow_add hr _ _).symm
      _ = r ^ (-2 : ℝ) := by norm_num
  have h2 : r * r ^ (-(p + 3)) = r ^ (-2 : ℝ) * (r ^ p)⁻¹ := by
    calc
      r * r ^ (-(p + 3)) = r ^ (1 : ℝ) * r ^ (-(p + 3)) := by rw [Real.rpow_one]
      _ = r ^ (1 + -(p + 3)) := (Real.rpow_add hr _ _).symm
      _ = r ^ ((-2 : ℝ) + -p) := by congr 1; ring
      _ = r ^ (-2 : ℝ) * r ^ (-p) := Real.rpow_add hr _ _
      _ = r ^ (-2 : ℝ) * (r ^ p)⁻¹ := by rw [Real.rpow_neg hr.le p]
  have h3 : r ^ (-(p + 2)) = r ^ (-2 : ℝ) * (r ^ p)⁻¹ := by
    rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1; ring
  have hnum : r * -(G * (2 * r ^ (-3 : ℝ) + (p + 2) * R ^ p * r ^ (-(p + 3)))) =
      -(G * r ^ (-2 : ℝ)) * (2 + (p + 2) * R ^ p * (r ^ p)⁻¹) := by
    calc
      r * -(G * (2 * r ^ (-3 : ℝ) + (p + 2) * R ^ p * r ^ (-(p + 3))))
        = -G * (2 * (r * r ^ (-3 : ℝ)) + (p + 2) * R ^ p * (r * r ^ (-(p + 3)))) := by ring
      _ = -G * (2 * r ^ (-2 : ℝ) + (p + 2) * R ^ p * (r ^ (-2 : ℝ) * (r ^ p)⁻¹)) := by
        rw [h1, h2]
      _ = -(G * r ^ (-2 : ℝ)) * (2 + (p + 2) * R ^ p * (r ^ p)⁻¹) := by ring
  have hden : G * (r ^ (-2 : ℝ) + R ^ p * r ^ (-(p + 2))) =
      (G * r ^ (-2 : ℝ)) * (1 + R ^ p * (r ^ p)⁻¹) := by
    rw [h3]; ring
  rw [hnum, hden, hrr]
  have hGr2 : G * r ^ (-2 : ℝ) ≠ 0 := mul_ne_zero hG.ne' hr2_ne
  have hden1 : 1 + R ^ p * (r ^ p)⁻¹ ≠ 0 := by positivity
  have hden2 : 1 + r ^ p / R ^ p ≠ 0 := by positivity
  field_simp [hGr2, hden1, hden2, hrp_pos.ne', hRp_pos.ne']
  ring

/-- Large-distance asymptotic (`r → ∞`): `crossoverPotential p R G r ~ -G / r`. -/
theorem crossoverPotential_asymp_atTop {p R G : ℝ} (hp : 0 < p) (hR : 0 < R) (hG : 0 < G) :
    crossoverPotential p R G ~[atTop] fun r : ℝ => -(G * r ^ (-1 : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hq : (fun r : ℝ => crossoverPotential p R G r / -(G * r ^ (-1 : ℝ))) =ᶠ[atTop]
        (fun r : ℝ => 1 + (R ^ p / (p + 1)) * r ^ (-p)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      unfold crossoverPotential
      have hr1 : r ^ (-1 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      have hsplit : r ^ (-(p + 1)) = r ^ (-1 : ℝ) * r ^ (-p) := by
        rw [← Real.rpow_add hr]
        congr 1; ring
      rw [hsplit]
      field_simp [hG.ne', hr1]
    have ht0 : Tendsto (fun r : ℝ => r ^ (-p)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hp
    have ht : Tendsto (fun r : ℝ => 1 + (R ^ p / (p + 1)) * r ^ (-p)) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      simpa using ht0.const_mul (R ^ p / (p + 1))
    rw [add_zero] at ht
    exact ht.congr' hq.symm
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact neg_ne_zero.mpr (mul_ne_zero hG.ne' (Real.rpow_pos_of_pos hr _).ne')

/-- Short-distance asymptotic (`r → 0⁺`):
`crossoverPotential p R G r ~ -(G * R^p / (p + 1)) * r^(-(1 + p))`. -/
theorem crossoverPotential_asymp_zero {p R G : ℝ} (hp : 0 < p) (hR : 0 < R) (hG : 0 < G) :
    crossoverPotential p R G ~[𝓝[>] 0]
      fun r : ℝ => -(G * (R ^ p / (p + 1)) * r ^ (-(1 + p))) := by
  have hp1 : 0 < p + 1 := by linarith
  have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR _
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hq : (fun r : ℝ =>
          crossoverPotential p R G r / -(G * (R ^ p / (p + 1)) * r ^ (-(1 + p)))) =ᶠ[𝓝[>] 0]
        (fun r : ℝ => 1 + ((p + 1) / R ^ p) * r ^ p) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      unfold crossoverPotential
      have hrp1 : r ^ (-(p + 1)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      have hcomm : -(1 + p) = -(p + 1) := by ring
      rw [hcomm]
      have hsplit : r ^ (-1 : ℝ) = r ^ (-(p + 1)) * r ^ p := by
        rw [← Real.rpow_add hr]
        congr 1; ring
      rw [hsplit]
      field_simp [hG.ne', hRp.ne', hp1.ne', hrp1]
      ring
    have ht0 : Tendsto (fun r : ℝ => r ^ p) (𝓝[>] 0) (𝓝 0) := by
      have hc := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt
        (s := Set.Ioi (0 : ℝ))).tendsto
      rwa [Real.zero_rpow hp.ne'] at hc
    have ht : Tendsto (fun r : ℝ => 1 + ((p + 1) / R ^ p) * r ^ p) (𝓝[>] 0) (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      simpa using ht0.const_mul ((p + 1) / R ^ p)
    rw [add_zero] at ht
    exact ht.congr' hq.symm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hG.ne' (div_ne_zero hRp.ne' hp1.ne'))
      (Real.rpow_pos_of_pos hr _).ne')

/-- `effectiveDim` of the crossover potential tends to `3` as `r → ∞` and to `3 + p` as `r → 0⁺`. -/
theorem crossover_effectiveDim_limits {p R G : ℝ} (hp : 0 < p) (hR : 0 < R) (hG : 0 < G) :
    Tendsto (effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G)) atTop (𝓝 3) ∧
    Tendsto (effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G)) (𝓝[>] 0)
      (𝓝 (3 + p)) := by
  constructor
  · have hEq : effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G) =ᶠ[atTop]
        fun r : ℝ => 3 + p / (1 + (r / R) ^ p) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact crossover_effectiveDim_eq hR hG hr
    have hdiv : Tendsto (fun r : ℝ => r / R) atTop atTop :=
      Tendsto.atTop_div_const hR tendsto_id
    have hpow : Tendsto (fun r : ℝ => (r / R) ^ p) atTop atTop :=
      (tendsto_rpow_atTop hp).comp hdiv
    have h1pow : Tendsto (fun r : ℝ => 1 + (r / R) ^ p) atTop atTop :=
      tendsto_atTop_mono (fun r => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) hpow
    have hfrac : Tendsto (fun r : ℝ => p / (1 + (r / R) ^ p)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1pow
    have ht : Tendsto (fun r : ℝ => 3 + p / (1 + (r / R) ^ p)) atTop (𝓝 (3 + 0)) :=
      tendsto_const_nhds.add hfrac
    rw [add_zero] at ht
    exact ht.congr' hEq.symm
  · have hEq : effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G) =ᶠ[𝓝[>] 0]
        fun r : ℝ => 3 + p / (1 + (r / R) ^ p) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact crossover_effectiveDim_eq hR hG hr
    have hdiv : Tendsto (fun r : ℝ => r / R) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) tendsto_id
      simpa using h.div_const R
    have hpow : Tendsto (fun r : ℝ => (r / R) ^ p) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
      rw [Real.zero_rpow hp.ne'] at hc
      exact hc.comp hdiv
    have h1pow : Tendsto (fun r : ℝ => 1 + (r / R) ^ p) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hpow
    have hfrac : Tendsto (fun r : ℝ => p / (1 + (r / R) ^ p)) (𝓝[>] 0) (𝓝 p) := by
      have h := (tendsto_const_nhds (x := p)).div h1pow one_ne_zero
      rw [div_one] at h
      exact h
    have ht : Tendsto (fun r : ℝ => 3 + p / (1 + (r / R) ^ p)) (𝓝[>] 0) (𝓝 (3 + p)) :=
      tendsto_const_nhds.add hfrac
    exact ht.congr' hEq.symm

/-! ### 3c. Exact crossover scale `r* ≍ R` and sharp stability dichotomy -/

theorem crossoverRadius_pos {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    0 < crossoverRadius p R := by
  unfold crossoverRadius
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) hR

theorem crossoverRadius_eq_at_two {R : ℝ} : crossoverRadius 2 R = R := by
  unfold crossoverRadius
  norm_num

/-- Elementary bound `p - 1 < 2 ^ p` for every real `p > 1`, proved directly from
`Real.add_one_le_exp` and `Real.log_le_sub_one_of_pos`. -/
private lemma sub_one_lt_two_rpow {p : ℝ} (hp : 1 < p) : p - 1 < (2 : ℝ) ^ p := by
  have hp_pos : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ))) := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    rw [Real.exp_neg] at hexp
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos] at hexp
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hlog
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hhalf_pos : 0 < (p - 1) / 2 := by linarith
  have hlog_half : Real.log ((p - 1) / 2) ≤ (p - 1) / 2 - 1 :=
    Real.log_le_sub_one_of_pos hhalf_pos
  have hlog_eq : Real.log (p - 1) = Real.log ((p - 1) / 2) + Real.log 2 := by
    rw [← Real.log_mul hhalf_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  have hlog_lt : Real.log (p - 1) < p * Real.log 2 := by
    have h1 : Real.log (p - 1) ≤ (p - 1) / 2 := by linarith
    have h2 : (p - 1) / 2 < p * (1 / 2) := by linarith
    have h3 : p * (1 / 2) ≤ p * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_ge hp_pos.le
    linarith
  calc
    p - 1 = Real.exp (Real.log (p - 1)) := (Real.exp_log hpm1).symm
    _ < Real.exp (p * Real.log 2) := Real.exp_lt_exp.mpr hlog_lt
    _ = (2 : ℝ) ^ p := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- For every `p > 1` and `R > 0`, `crossoverRadius p R < 2 * R`. -/
theorem crossoverRadius_lt_two_mul {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    crossoverRadius p R < 2 * R := by
  unfold crossoverRadius
  have hp_pos : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hlt : (p - 1) ^ p⁻¹ < ((2 : ℝ) ^ p) ^ p⁻¹ :=
    Real.rpow_lt_rpow hpm1.le (sub_one_lt_two_rpow hp) (inv_pos.mpr hp_pos)
  have h2 : ((2 : ℝ) ^ p) ^ p⁻¹ = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  rw [h2] at hlt
  exact mul_lt_mul_of_pos_right hlt hR

/-- **Scale equivalence `r* ≍ R`:** for every `p ≥ 2` (every integer `k_extra ≥ 2`), the exact
stability transition scale `r* = crossoverRadius p R` satisfies `R ≤ r* < 2 * R`. -/
theorem crossoverRadius_comparable {p R : ℝ} (hp : 2 ≤ p) (hR : 0 < R) :
    R ≤ crossoverRadius p R ∧ crossoverRadius p R < 2 * R := by
  refine ⟨?_, crossoverRadius_lt_two_mul (by linarith) hR⟩
  unfold crossoverRadius
  have hp_pos : 0 < p := by linarith
  have h1 : (1 : ℝ) ≤ (p - 1) ^ p⁻¹ :=
    Real.one_le_rpow (by linarith : (1 : ℝ) ≤ p - 1) (inv_nonneg.mpr hp_pos.le)
  calc
    R = 1 * R := (one_mul R).symm
    _ ≤ (p - 1) ^ p⁻¹ * R := mul_le_mul_of_nonneg_right h1 hR.le

/-- Exact comparison of `effectiveDim` with `4` relative to `crossoverRadius p R` (`p > 1`). -/
theorem crossover_effectiveDim_compare {p R G r : ℝ}
    (hp : 1 < p) (hR : 0 < R) (hG : 0 < G) (hr : 0 < r) :
    (crossoverRadius p R < r ↔
      effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G) r < 4) ∧
    (r < crossoverRadius p R ↔
      4 < effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G) r) ∧
    (r = crossoverRadius p R ↔
      effectiveDim (crossoverForceMag p R G) (crossoverSecondDeriv p R G) r = 4) := by
  rw [crossover_effectiveDim_eq hR hG hr]
  have hp_pos : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hden : 0 < 1 + (r / R) ^ p := by
    have : 0 < (r / R) ^ p := Real.rpow_pos_of_pos (div_pos hr hR) _
    linarith
  have hrstar_pow : (crossoverRadius p R / R) ^ p = p - 1 := by
    unfold crossoverRadius
    rw [mul_div_cancel_right₀ _ hR.ne', ← Real.rpow_mul hpm1.le, inv_mul_cancel₀ hp_pos.ne',
      Real.rpow_one]
  have hrstar_pos : 0 < crossoverRadius p R := crossoverRadius_pos hp hR
  have hlt_pow : crossoverRadius p R < r ↔ p - 1 < (r / R) ^ p := by
    rw [← hrstar_pow]
    constructor
    · intro h
      exact Real.rpow_lt_rpow (div_nonneg hrstar_pos.le hR.le) (div_lt_div_of_pos_right h hR) hp_pos
    · intro h
      by_contra hle
      have h1 : r / R ≤ crossoverRadius p R / R := div_le_div_of_nonneg_right (le_of_not_gt hle) hR.le
      have h2 : (r / R) ^ p ≤ (crossoverRadius p R / R) ^ p :=
        Real.rpow_le_rpow (div_nonneg hr.le hR.le) h1 hp_pos.le
      linarith
  have hgt_pow : r < crossoverRadius p R ↔ (r / R) ^ p < p - 1 := by
    rw [← hrstar_pow]
    constructor
    · intro h
      exact Real.rpow_lt_rpow (div_nonneg hr.le hR.le) (div_lt_div_of_pos_right h hR) hp_pos
    · intro h
      by_contra hle
      have h1 : crossoverRadius p R / R ≤ r / R := div_le_div_of_nonneg_right (le_of_not_gt hle) hR.le
      have h2 : (crossoverRadius p R / R) ^ p ≤ (r / R) ^ p :=
        Real.rpow_le_rpow (div_nonneg hrstar_pos.le hR.le) h1 hp_pos.le
      linarith
  have heq_pow : r = crossoverRadius p R ↔ (r / R) ^ p = p - 1 := by
    constructor
    · intro h; subst h; exact hrstar_pow
    · intro h
      rcases lt_trichotomy r (crossoverRadius p R) with hlt | heq | hgt
      · linarith [hgt_pow.mp hlt]
      · exact heq
      · linarith [hlt_pow.mp hgt]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlt_pow]
    have hiff : 3 + p / (1 + (r / R) ^ p) < 4 ↔ p / (1 + (r / R) ^ p) < 1 := by
      constructor <;> intro h <;> linarith
    rw [hiff, div_lt_one hden]
    constructor <;> intro h <;> linarith
  · rw [hgt_pow]
    have hiff : 4 < 3 + p / (1 + (r / R) ^ p) ↔ 1 < p / (1 + (r / R) ^ p) := by
      constructor <;> intro h <;> linarith
    rw [hiff, one_lt_div hden]
    constructor <;> intro h <;> linarith
  · rw [heq_pow]
    have hiff : 3 + p / (1 + (r / R) ^ p) = 4 ↔ p / (1 + (r / R) ^ p) = 1 := by
      constructor <;> intro h <;> linarith
    rw [hiff, div_eq_one_iff_eq hden.ne']
    constructor <;> intro h <;> linarith

/-- **Sharp scale-separation theorem for the crossover potential (`p > 1`, e.g. `k_extra ≥ 2`):**
with `r* = crossoverRadius p R = (p - 1)^(1/p) * R` (where `R ≤ r* < 2 * R` for all `p ≥ 2`):
1. For every radius `r > 0` and mass `m > 0`, there exists `L > 0` placing a circular orbit at `r`.
2. Every circular orbit at radius `r > r*` is linearly stable (`IsStableCircularOrbit`) and a
   strict local minimum of `vEff m L (crossoverPotential p R G)`.
3. Every circular orbit at radius `0 < r < r*` is strictly unstable (`V_eff''(r) < 0`, strict
   local maximum, not a local minimum).
4. At `r = r*`, `V_eff''(r*) = 0` and `effectiveDim = 4` (marginal boundary). -/
theorem crossover_orbit_dichotomy {p R G : ℝ} (hp : 1 < p) (hR : 0 < R) (hG : 0 < G) :
    let U := crossoverPotential p R G
    let r_star := crossoverRadius p R
    0 < r_star ∧ r_star < 2 * R ∧
    (∀ r m : ℝ, 0 < r → 0 < m → ∃ L : ℝ, 0 < L ∧ IsCircularOrbit m L U r) ∧
    (∀ r m L : ℝ, r_star < r → 0 < m → IsCircularOrbit m L U r →
      IsStableCircularOrbit m L U r ∧
        ∀ᶠ x in 𝓝 r, x ≠ r → vEff m L U r < vEff m L U x) ∧
    (∀ r m L : ℝ, 0 < r → r < r_star → 0 < m → IsCircularOrbit m L U r →
      deriv (deriv (vEff m L U)) r < 0 ∧
        (∀ᶠ x in 𝓝 r, x ≠ r → vEff m L U x < vEff m L U r) ∧
        ¬ IsLocalMin (vEff m L U) r ∧
        ¬ IsStableCircularOrbit m L U r) ∧
    (∀ m L : ℝ, 0 < m → IsCircularOrbit m L U r_star →
      deriv (deriv (vEff m L U)) r_star = 0) := by
  intro U r_star
  have hU : ∀ x : ℝ, 0 < x → HasDerivAt U (crossoverForceMag p R G x) x :=
    fun x hx => hasDerivAt_crossoverPotential (by linarith) hx
  have hU' : ∀ x : ℝ, 0 < x →
      HasDerivAt (crossoverForceMag p R G) (crossoverSecondDeriv p R G x) x :=
    fun x hx => hasDerivAt_crossoverForceMag hx
  have hrstar : 0 < r_star := crossoverRadius_pos hp hR
  refine ⟨hrstar, crossoverRadius_lt_two_mul hp hR, ?_, ?_, ?_, ?_⟩
  · intro r m hr hm
    exact exists_angularMomentum_for_circularOrbit hU hm hr (crossoverForceMag_pos hR hG hr)
  · intro r m L hgt hm hcirc
    have hr : 0 < r := lt_trans hrstar hgt
    have hdim := (crossover_effectiveDim_compare hp hR hG hr).1.mp hgt
    exact strictLocalMin_at_circularOrbit_of_effectiveDim_lt_four hU (hU' r hr) hm
      (crossoverForceMag_pos hR hG hr) hcirc hdim
  · intro r m L hr hlt hm hcirc
    have hdim := (crossover_effectiveDim_compare hp hR hG hr).2.1.mp hlt
    exact unstable_at_circularOrbit_of_effectiveDim_gt_four hU (hU' r hr) hm
      (crossoverForceMag_pos hR hG hr) hcirc hdim
  · intro m L hm hcirc
    have hdim := (crossover_effectiveDim_compare hp hR hG hrstar).2.2.mp rfl
    rw [secondDeriv_at_circularOrbit_eq_effectiveDim hU (hU' r_star hrstar) hm
      (crossoverForceMag_pos hR hG hrstar) hcirc, hdim]
    ring

/-- **Honest boundary case `p = 1` (`d_total = 4`):**
for one extra dimension (`m = 1 + p = 2`, the marginal Ehrenfest exponent), `effectiveDim`
equals `3 + 1 / (1 + r / R) < 4` for every `r > 0` and approaches `4` from below as `r → 0⁺`,
with radial stiffness factor `4 - d_eff(r) = r / (r + R) → 0` as `r → 0⁺`. Thus strict
small-radius instability requires `p > 1` (`m > 2`, i.e. `k_extra ≥ 2` extra dimensions);
`p = 1` sits on the marginal boundary where subleading terms decide stability. -/
theorem crossover_p1_marginal_limit {R G : ℝ} (hR : 0 < R) (hG : 0 < G) :
    (∀ r : ℝ, 0 < r →
      effectiveDim (crossoverForceMag 1 R G) (crossoverSecondDeriv 1 R G) r < 4 ∧
      4 - effectiveDim (crossoverForceMag 1 R G) (crossoverSecondDeriv 1 R G) r = r / (r + R)) ∧
    Tendsto (effectiveDim (crossoverForceMag 1 R G) (crossoverSecondDeriv 1 R G)) (𝓝[>] 0)
      (𝓝 4) := by
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [crossover_effectiveDim_eq hR hG hr, Real.rpow_one]
    have hden : 0 < 1 + r / R := by positivity
    have hlt : 3 + 1 / (1 + r / R) < 4 := by
      have : 1 / (1 + r / R) < 1 := by
        rw [div_lt_one hden]
        linarith [div_pos hr hR]
      linarith
    refine ⟨hlt, ?_⟩
    have hrR : r + R ≠ 0 := by linarith
    field_simp [hR.ne', hrR, hden.ne']
    ring
  · have h := (crossover_effectiveDim_limits (p := 1) zero_lt_one hR hG).2
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using h

/-- **Bridge to `Unification.Rivals.DownstreamUnifications.CompactifiedSpacetime`:**
for any compactified spacetime record `C` with `2 ≤ C.compactDim` (for example `superstringCY10D`,
with `macroDim = 4`, `compactDim = 6`, `totalDim = 10`), the two-regime crossover potential at
scale `R = C.radius` hosts strictly stable 3-D circular orbits at every radius `r ≥ 2 * C.radius`
and strictly unstable circular orbits at every radius `0 < r < C.radius`.

**THESIS:** High-dimensional wholes (`C.totalDim ≥ 5`, or higher) can host stable 3-D gravitating
objects at scales large compared with the dimensions they cannot resolve. -/
theorem compactifiedSpacetime_hosts_stable_3d_orbits
    (C : Rivals.DownstreamUnifications.CompactifiedSpacetime)
    (hk : 2 ≤ C.compactDim) {G m : ℝ} (hG : 0 < G) (hm : 0 < m) :
    let p : ℝ := (C.compactDim : ℝ)
    let U := crossoverPotential p C.radius G
    (∀ r : ℝ, 2 * C.radius ≤ r →
      ∃ L : ℝ, 0 < L ∧ IsStableCircularOrbit m L U r ∧
        ∀ᶠ x in 𝓝 r, x ≠ r → vEff m L U r < vEff m L U x) ∧
    (∀ r L : ℝ, 0 < r → r < C.radius → IsCircularOrbit m L U r →
      deriv (deriv (vEff m L U)) r < 0 ∧ ¬ IsLocalMin (vEff m L U) r) := by
  intro p U
  have hp2 : (2 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hk
  have hp1 : (1 : ℝ) < p := by linarith
  have hcomp := crossoverRadius_comparable hp2 C.hRadius
  have hdich := crossover_orbit_dichotomy hp1 C.hRadius hG
  refine ⟨fun r hr => ?_, fun r L hr0 hrlt hcirc => ?_⟩
  · have hgt : crossoverRadius p C.radius < r := lt_of_lt_of_le hcomp.2 hr
    have hr0 : 0 < r := lt_trans (crossoverRadius_pos hp1 C.hRadius) hgt
    obtain ⟨L, hL, hcirc⟩ := hdich.2.2.1 r m hr0 hm
    have ⟨hstab, hmin⟩ := hdich.2.2.2.1 r m L hgt hm hcirc
    exact ⟨L, hL, hstab, hmin⟩
  · have hlt : r < crossoverRadius p C.radius := lt_of_lt_of_le hrlt hcomp.1
    have h := hdich.2.2.2.2.1 r m L hr0 hlt hm hcirc
    exact ⟨h.1, h.2.2.1⟩

/-! ## Section 4: Observation Link via `Unification.Anchors.InverseSquareLaw` -/

/-- Exact fractional-deviation floor `(rMax - rMin) / (3 * rMax + rMin)` for the free-coupling
two-regime crossover model on the torsion-balance window `[52 μm, 3000 μm]`. -/
def crossoverDeviationFloor : ℚ :=
  (rMaxMicron - rMinMicron) / (3 * rMaxMicron + rMinMicron)

/-- ILLUSTRATION. Exact rational value of `crossoverDeviationFloor` in lowest terms. -/
theorem crossoverDeviationFloor_eq : crossoverDeviationFloor = 737 / 2263 := by
  norm_num [crossoverDeviationFloor, rMinMicron, rMaxMicron]

/-- ILLUSTRATION. `crossoverDeviationFloor` exceeds `0.3256`. -/
theorem crossoverDeviationFloor_gt : (0.3256 : ℚ) < crossoverDeviationFloor := by
  rw [crossoverDeviationFloor_eq]
  norm_num

/-- Generalization of `Unification.OrbitStability.inverse_cube_cannot_track_inverse_square` to
any pure power-law force `k_n / r^n` with exponent `n ≥ 3` (all spatial dimensions `d ≥ 4`):
on any window `0 < r₁ < r₂`, the fractional deviation from `k₃ / r²` (`k₃ > 0`) at both ends
satisfies `ε ≥ (r₂ - r₁) / (r₂ + r₁)`. -/
theorem pure_higherDim_deviation_floor {n k3 kn r1 r2 ε : ℝ} (hn : 3 ≤ n)
    (h3 : 0 < k3) (hr1 : 0 < r1) (hr12 : r1 < r2)
    (hlo : |kn * r1 ^ (-n) - k3 / r1 ^ 2| ≤ ε * (k3 / r1 ^ 2))
    (hhi : |kn * r2 ^ (-n) - k3 / r2 ^ 2| ≤ ε * (k3 / r2 ^ 2)) :
    (r2 - r1) / (r2 + r1) ≤ ε := by
  have hr2 : 0 < r2 := hr1.trans hr12
  have hup : kn * r1 ^ (-n) - k3 / r1 ^ 2 ≤ ε * (k3 / r1 ^ 2) := (le_abs_self _).trans hlo
  have hdn : k3 / r2 ^ 2 - kn * r2 ^ (-n) ≤ ε * (k3 / r2 ^ 2) := by
    have := (neg_le_abs (kn * r2 ^ (-n) - k3 / r2 ^ 2)).trans hhi
    linarith
  have hr1_n : 0 < r1 ^ n := Real.rpow_pos_of_pos hr1 n
  have hr2_n : 0 < r2 ^ n := Real.rpow_pos_of_pos hr2 n
  have h1 : kn ≤ (1 + ε) * (k3 * r1 ^ (n - 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hup hr1_n.le
    have e1 : r1 ^ n * (kn * r1 ^ (-n)) = kn := by
      have h : r1 ^ n * r1 ^ (-n) = 1 := by rw [← Real.rpow_add hr1]; simp
      calc
        r1 ^ n * (kn * r1 ^ (-n)) = kn * (r1 ^ n * r1 ^ (-n)) := by ring
        _ = kn := by rw [h, mul_one]
    have e2 : r1 ^ n * (k3 / r1 ^ 2) = k3 * r1 ^ (n - 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast r1 2, ← Real.rpow_neg hr1.le]
      have h : r1 ^ n * r1 ^ (-(2 : ℝ)) = r1 ^ (n - 2) := by
        simpa [sub_eq_add_neg] using (Real.rpow_add hr1 n (-(2 : ℝ))).symm
      calc
        r1 ^ n * (k3 * r1 ^ (-((2 : ℕ) : ℝ))) = k3 * (r1 ^ n * r1 ^ (-(2 : ℝ))) := by
          push_cast; ring
        _ = k3 * r1 ^ (n - 2) := by rw [h]
    have hL : r1 ^ n * (kn * r1 ^ (-n) - k3 / r1 ^ 2) = kn - k3 * r1 ^ (n - 2) := by
      rw [mul_sub, e1, e2]
    have hR : r1 ^ n * (ε * (k3 / r1 ^ 2)) = ε * (k3 * r1 ^ (n - 2)) := by
      calc
        r1 ^ n * (ε * (k3 / r1 ^ 2)) = ε * (r1 ^ n * (k3 / r1 ^ 2)) := by ring
        _ = ε * (k3 * r1 ^ (n - 2)) := by rw [e2]
    rw [hL, hR] at hmul
    linarith
  have h2 : (1 - ε) * (k3 * r2 ^ (n - 2)) ≤ kn := by
    have hmul := mul_le_mul_of_nonneg_left hdn hr2_n.le
    have e1 : r2 ^ n * (kn * r2 ^ (-n)) = kn := by
      have h : r2 ^ n * r2 ^ (-n) = 1 := by rw [← Real.rpow_add hr2]; simp
      calc
        r2 ^ n * (kn * r2 ^ (-n)) = kn * (r2 ^ n * r2 ^ (-n)) := by ring
        _ = kn := by rw [h, mul_one]
    have e2 : r2 ^ n * (k3 / r2 ^ 2) = k3 * r2 ^ (n - 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast r2 2, ← Real.rpow_neg hr2.le]
      have h : r2 ^ n * r2 ^ (-(2 : ℝ)) = r2 ^ (n - 2) := by
        simpa [sub_eq_add_neg] using (Real.rpow_add hr2 n (-(2 : ℝ))).symm
      calc
        r2 ^ n * (k3 * r2 ^ (-((2 : ℕ) : ℝ))) = k3 * (r2 ^ n * r2 ^ (-(2 : ℝ))) := by
          push_cast; ring
        _ = k3 * r2 ^ (n - 2) := by rw [h]
    have hL : r2 ^ n * (k3 / r2 ^ 2 - kn * r2 ^ (-n)) = k3 * r2 ^ (n - 2) - kn := by
      rw [mul_sub, e1, e2]
    have hR : r2 ^ n * (ε * (k3 / r2 ^ 2)) = ε * (k3 * r2 ^ (n - 2)) := by
      calc
        r2 ^ n * (ε * (k3 / r2 ^ 2)) = ε * (r2 ^ n * (k3 / r2 ^ 2)) := by ring
        _ = ε * (k3 * r2 ^ (n - 2)) := by rw [e2]
    rw [hL, hR] at hmul
    linarith
  have hchain : (1 - ε) * (k3 * r2 ^ (n - 2)) ≤ (1 + ε) * (k3 * r1 ^ (n - 2)) := h2.trans h1
  have hcancel : (1 - ε) * r2 ^ (n - 2) ≤ (1 + ε) * r1 ^ (n - 2) := by
    nlinarith [h3]
  have hdiv_ge : r2 / r1 ≤ (r2 / r1) ^ (n - 2) := by
    have hgt1 : (1 : ℝ) ≤ r2 / r1 := (one_le_div hr1).mpr hr12.le
    calc
      r2 / r1 = (r2 / r1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (r2 / r1) ^ (n - 2) := Real.rpow_le_rpow_of_exponent_le hgt1 (by linarith)
  have hratio_pow : r2 ^ (n - 2) / r1 ^ (n - 2) = (r2 / r1) ^ (n - 2) :=
    (Real.div_rpow hr2.le hr1.le _).symm
  have hr1_p : 0 < r1 ^ (n - 2) := Real.rpow_pos_of_pos hr1 _
  have hr2_p : 0 < r2 ^ (n - 2) := Real.rpow_pos_of_pos hr2 _
  have hε_nonneg : 0 ≤ ε := by
    have hpos_rhs : 0 < k3 / r1 ^ 2 := by positivity
    have h0 : 0 ≤ ε * (k3 / r1 ^ 2) := le_trans (abs_nonneg _) hlo
    nlinarith
  have hstep1 : (1 - ε) * (r2 / r1) ^ (n - 2) ≤ 1 + ε := by
    rw [← hratio_pow]
    have h := (div_le_iff₀ hr1_p).mpr (show (1 - ε) * r2 ^ (n - 2) ≤ (1 + ε) * r1 ^ (n - 2) from hcancel)
    simpa [mul_div_assoc] using h
  have hstep2 : (1 - ε) * (r2 / r1) ≤ 1 + ε := by
    by_cases h1ε : 1 - ε ≤ 0
    · have : (r2 / r1) > 0 := div_pos hr2 hr1
      nlinarith
    · have h1ε_pos : 0 ≤ 1 - ε := le_of_not_ge h1ε
      exact le_trans (mul_le_mul_of_nonneg_left hdiv_ge h1ε_pos) hstep1
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < r2 + r1)]
  have hmul_r1 : (1 - ε) * r2 ≤ (1 + ε) * r1 := by
    have h := mul_le_mul_of_nonneg_right hstep2 hr1.le
    rw [mul_assoc, div_mul_cancel₀ _ hr1.ne'] at h
    exact h
  linarith

/-- **BRIDGE (`Unification.Anchors.InverseSquareLaw`):**
for any pure higher-dimensional power law `n ≥ 3` (all spatial dimensions `d ≥ 4`), if a force
magnitude `F` stays within fractional deviation `ε < deviationFloor = 737/763` of `k₃ / r²`
(`k₃ > 0`) at both ends of the torsion-balance window `[52 μm, 3000 μm]`, then no coupling
`k_n ≥ 0` matches `F` as `k_n / r^n` at both endpoints.
(For `n = 3` / `d = 4`, this coincides with `Anchors.InverseSquareLaw.measuredWindow_excludes_d4`.) -/
theorem pure_higherDim_excluded_on_measuredWindow {n k3 ε : ℝ} (hn : 3 ≤ n) (h3 : 0 < k3)
    (hε : ε < (deviationFloor : ℝ))
    (F : ℝ → ℝ)
    (hfitLo : |F (rMinMicron : ℝ) - k3 / (rMinMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMinMicron : ℝ) ^ 2))
    (hfitHi : |F (rMaxMicron : ℝ) - k3 / (rMaxMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMaxMicron : ℝ) ^ 2)) :
    ¬ ∃ kn : ℝ, 0 ≤ kn ∧
      F (rMinMicron : ℝ) = kn * (rMinMicron : ℝ) ^ (-n) ∧
      F (rMaxMicron : ℝ) = kn * (rMaxMicron : ℝ) ^ (-n) := by
  rintro ⟨kn, _, hlo, hhi⟩
  rw [hlo] at hfitLo
  rw [hhi] at hfitHi
  have hrmin : (0 : ℝ) < (rMinMicron : ℝ) := by norm_num [rMinMicron]
  have hrmax : (rMinMicron : ℝ) < (rMaxMicron : ℝ) := by norm_num [rMinMicron, rMaxMicron]
  have hfloor := pure_higherDim_deviation_floor hn h3 hrmin hrmax hfitLo hfitHi
  have hdef : ((rMaxMicron : ℝ) - (rMinMicron : ℝ)) / ((rMaxMicron : ℝ) + (rMinMicron : ℝ)) =
      (deviationFloor : ℝ) := by
    norm_num [deviationFloor, rMinMicron, rMaxMicron]
  rw [hdef] at hfloor
  linarith

/-- **BRIDGE (matched-coupling bound on the torsion-balance window):**
if the two-regime crossover force `crossoverForceMag p R G` (`p ≥ 1`, `R > 0`, `G > 0`) stays
within fractional deviation `ε < 1` of its asymptotic 3D inverse-square force `G / r²` at the
lower window endpoint `rMinMicron = 52 μm`, then `R ≤ ε^(1/p) * rMinMicron` and hence
`R < rMinMicron` (`52 μm`). -/
theorem crossover_matchedCoupling_radius_bound {p R G ε : ℝ}
    (hp : 1 ≤ p) (hR : 0 < R) (hG : 0 < G) (hε1 : ε < 1)
    (hlo : |crossoverForceMag p R G (rMinMicron : ℝ) - G / (rMinMicron : ℝ) ^ 2| ≤
      ε * (G / (rMinMicron : ℝ) ^ 2)) :
    R ≤ ε ^ p⁻¹ * (rMinMicron : ℝ) ∧ R < (rMinMicron : ℝ) := by
  have hrmin : (0 : ℝ) < (rMinMicron : ℝ) := by norm_num [rMinMicron]
  have hp_pos : 0 < p := by linarith
  rw [crossoverForceMag_eq_factor hR hrmin] at hlo
  have hdiff : (G / (rMinMicron : ℝ) ^ 2) * (1 + (R / (rMinMicron : ℝ)) ^ p) -
      G / (rMinMicron : ℝ) ^ 2 =
      (G / (rMinMicron : ℝ) ^ 2) * (R / (rMinMicron : ℝ)) ^ p := by ring
  rw [hdiff] at hlo
  have hposG : 0 < G / (rMinMicron : ℝ) ^ 2 := by positivity
  have hposPow : 0 < (R / (rMinMicron : ℝ)) ^ p := Real.rpow_pos_of_pos (div_pos hR hrmin) _
  rw [abs_of_pos (mul_pos hposG hposPow)] at hlo
  have hpow_le : (R / (rMinMicron : ℝ)) ^ p ≤ ε := by nlinarith
  have hdiv_le : R / (rMinMicron : ℝ) ≤ ε ^ p⁻¹ := by
    have h := Real.rpow_le_rpow hposPow.le hpow_le (inv_nonneg.mpr hp_pos.le)
    rwa [← Real.rpow_mul (div_nonneg hR.le hrmin.le), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at h
  have hR_le : R ≤ ε ^ p⁻¹ * (rMinMicron : ℝ) := (div_le_iff₀ hrmin).mp hdiv_le
  have hR_lt : R < (rMinMicron : ℝ) := by
    have hpow_lt : (R / (rMinMicron : ℝ)) ^ p < 1 := lt_of_le_of_lt hpow_le hε1
    have hdiv_lt : R / (rMinMicron : ℝ) < 1 := by
      by_contra hge
      have h1 : (1 : ℝ) ≤ (R / (rMinMicron : ℝ)) ^ p :=
        Real.one_le_rpow (le_of_not_gt hge) hp_pos.le
      linarith
    exact (div_lt_one hrmin).mp hdiv_lt
  exact ⟨hR_le, hR_lt⟩

/-- **General free-coupling window bound for the crossover force:**
for any window `0 < r₁ < r₂`, extra-dimension exponent `p ≥ 1`, crossover scale `R > 0`, and
couplings `G > 0`, `k₃ > 0` (without assuming `G = k₃`), if `crossoverForceMag p R G` lies within
fractional deviation `ε < (r₂ - r₁) / (3 * r₂ + r₁)` of `k₃ / r²` at both endpoints `r₁` and
`r₂`, then `R < r₁`. -/
theorem crossover_window_radius_lt_lower {p R G k3 r1 r2 ε : ℝ}
    (hp : 1 ≤ p) (hR : 0 < R) (hG : 0 < G) (h3 : 0 < k3)
    (hr1 : 0 < r1) (hr12 : r1 < r2)
    (hε : ε < (r2 - r1) / (3 * r2 + r1))
    (hlo : |crossoverForceMag p R G r1 - k3 / r1 ^ 2| ≤ ε * (k3 / r1 ^ 2))
    (hhi : |crossoverForceMag p R G r2 - k3 / r2 ^ 2| ≤ ε * (k3 / r2 ^ 2)) :
    R < r1 := by
  have hr2 : 0 < r2 := hr1.trans hr12
  have hp_pos : 0 < p := by linarith
  have hε_nonneg : 0 ≤ ε := by
    have hpos : 0 < k3 / r1 ^ 2 := by positivity
    have h0 : 0 ≤ ε * (k3 / r1 ^ 2) := le_trans (abs_nonneg _) hlo
    nlinarith
  have hε_lt1 : ε < 1 := by
    have hfloor_lt1 : (r2 - r1) / (3 * r2 + r1) < 1 := by
      rw [div_lt_one (by linarith : (0 : ℝ) < 3 * r2 + r1)]
      linarith
    exact lt_trans hε hfloor_lt1
  -- Extract endpoint inequalities after cancelling `1 / r_i²`.
  have hup1 : G * (1 + (R / r1) ^ p) ≤ (1 + ε) * k3 := by
    have h := (le_abs_self _).trans hlo
    rw [crossoverForceMag_eq_factor hR hr1] at h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ r1 ^ 2)
    have e1 : r1 ^ 2 * ((G / r1 ^ 2) * (1 + (R / r1) ^ p) - k3 / r1 ^ 2) =
        G * (1 + (R / r1) ^ p) - k3 := by
      field_simp [hr1.ne']
    have e2 : r1 ^ 2 * (ε * (k3 / r1 ^ 2)) = ε * k3 := by
      field_simp [hr1.ne']
    rw [e1, e2] at hmul
    linarith
  have hdn2 : (1 - ε) * k3 ≤ G * (1 + (R / r2) ^ p) := by
    have h := (neg_le_abs (crossoverForceMag p R G r2 - k3 / r2 ^ 2)).trans hhi
    rw [crossoverForceMag_eq_factor hR hr2] at h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ r2 ^ 2)
    have e1 : r2 ^ 2 * -((G / r2 ^ 2) * (1 + (R / r2) ^ p) - k3 / r2 ^ 2) =
        k3 - G * (1 + (R / r2) ^ p) := by
      field_simp [hr2.ne']
      ring
    have e2 : r2 ^ 2 * (ε * (k3 / r2 ^ 2)) = ε * k3 := by
      field_simp [hr2.ne']
    rw [e1, e2] at hmul
    linarith
  -- Eliminate `k3` and `G` to obtain `(1 - ε) (1 + (R/r1)^p) ≤ (1 + ε) (1 + (R/r2)^p)`.
  have hcomb : (1 - ε) * (1 + (R / r1) ^ p) ≤ (1 + ε) * (1 + (R / r2) ^ p) := by
    have h1 : (1 - ε) * (G * (1 + (R / r1) ^ p)) ≤ (1 - ε) * ((1 + ε) * k3) :=
      mul_le_mul_of_nonneg_left hup1 (by linarith)
    have h2 : (1 + ε) * ((1 - ε) * k3) ≤ (1 + ε) * (G * (1 + (R / r2) ^ p)) :=
      mul_le_mul_of_nonneg_left hdn2 (by linarith)
    have h3' : G * ((1 - ε) * (1 + (R / r1) ^ p)) ≤ G * ((1 + ε) * (1 + (R / r2) ^ p)) := by
      nlinarith
    exact le_of_mul_le_mul_left h3' hG
  -- Contrapositively, assume `r1 ≤ R`.
  by_contra hge
  have hR_ge : r1 ≤ R := le_of_not_gt hge
  have hRr1_ge : (1 : ℝ) ≤ (R / r1) ^ p :=
    Real.one_le_rpow ((one_le_div hr1).mpr hR_ge) hp_pos.le
  have hratio_pow : (R / r2) ^ p = (R / r1) ^ p * (r1 / r2) ^ p := by
    rw [← Real.mul_rpow (div_nonneg hR.le hr1.le) (div_nonneg hr1.le hr2.le)]
    congr 1
    field_simp [hr1.ne', hr2.ne']
  have hr12_pow : (r1 / r2) ^ p ≤ r1 / r2 := by
    have hle1 : r1 / r2 ≤ 1 := (div_le_one hr2).mpr hr12.le
    calc
      (r1 / r2) ^ p ≤ (r1 / r2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hr1 hr2) hle1 hp
      _ = r1 / r2 := Real.rpow_one _
  have hcoeff_pos : 0 < (1 - ε) - (1 + ε) * (r1 / r2) := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < 3 * r2 + r1)).mp hε
    have hmul : 0 < (1 - ε) * r2 - (1 + ε) * r1 := by nlinarith [hε_nonneg, hr2]
    have hdiv := div_pos hmul hr2
    have heq : ((1 - ε) * r2 - (1 + ε) * r1) / r2 = (1 - ε) - (1 + ε) * (r1 / r2) := by
      field_simp [hr2.ne']
    rwa [heq] at hdiv
  have hcoeff_le : (1 - ε) - (1 + ε) * (r1 / r2) ≤ (1 - ε) - (1 + ε) * (r1 / r2) ^ p := by
    nlinarith
  have hstep : (1 - ε) - (1 + ε) * (r1 / r2) ≤
      (R / r1) ^ p * ((1 - ε) - (1 + ε) * (r1 / r2) ^ p) := by
    calc
      (1 - ε) - (1 + ε) * (r1 / r2)
        = 1 * ((1 - ε) - (1 + ε) * (r1 / r2)) := (one_mul _).symm
      _ ≤ (R / r1) ^ p * ((1 - ε) - (1 + ε) * (r1 / r2)) :=
        mul_le_mul_of_nonneg_right hRr1_ge hcoeff_pos.le
      _ ≤ (R / r1) ^ p * ((1 - ε) - (1 + ε) * (r1 / r2) ^ p) :=
        mul_le_mul_of_nonneg_left hcoeff_le (by linarith)
  have hupper : (R / r1) ^ p * ((1 - ε) - (1 + ε) * (r1 / r2) ^ p) ≤ 2 * ε := by
    rw [hratio_pow] at hcomb
    linarith
  have hcontr : (1 - ε) - (1 + ε) * (r1 / r2) ≤ 2 * ε := hstep.trans hupper
  have hcontr2 : r2 - r1 ≤ ε * (3 * r2 + r1) := by
    have hmul := mul_le_mul_of_nonneg_right hcontr hr2.le
    have heq : ((1 - ε) - (1 + ε) * (r1 / r2)) * r2 = (1 - ε) * r2 - (1 + ε) * r1 := by
      field_simp [hr2.ne']
    rw [heq] at hmul
    linarith
  have hε_ge : (r2 - r1) / (3 * r2 + r1) ≤ ε :=
    (div_le_iff₀ (by linarith : (0 : ℝ) < 3 * r2 + r1)).mpr hcontr2
  linarith

/-- **BRIDGE (`Unification.Anchors.InverseSquareLaw`, free-coupling torsion-balance bound):**
assume the two-regime crossover force `crossoverForceMag p R G` (`p ≥ 1`, `R > 0`, `G > 0`) lies
within fractional deviation `ε < crossoverDeviationFloor = 737 / 2263` (> 0.3256) of some 3D
inverse-square force `k₃ / r²` (`k₃ > 0`, not required to equal `G`) at both endpoints
`rMinMicron = 52 μm` and `rMaxMicron = 3000 μm` of the torsion-balance window in
`Unification.Anchors.InverseSquareLaw`. Then the compactification scale satisfies
`R < rMinMicron` (`52 μm`).

As documented in `Unification.Anchors.InverseSquareLaw`, the endpoint fractional-deviation
inequalities are explicit hypotheses here; the anchor supplies the window endpoints
`52 μm` and `3000 μm` and does not constrain physics below `52 μm`. -/
theorem crossover_measuredWindow_radius_bound {p R G k3 ε : ℝ}
    (hp : 1 ≤ p) (hR : 0 < R) (hG : 0 < G) (h3 : 0 < k3)
    (hε : ε < (crossoverDeviationFloor : ℝ))
    (hlo : |crossoverForceMag p R G (rMinMicron : ℝ) - k3 / (rMinMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMinMicron : ℝ) ^ 2))
    (hhi : |crossoverForceMag p R G (rMaxMicron : ℝ) - k3 / (rMaxMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMaxMicron : ℝ) ^ 2)) :
    R < (rMinMicron : ℝ) := by
  have hrmin : (0 : ℝ) < (rMinMicron : ℝ) := by norm_num [rMinMicron]
  have hrmax : (rMinMicron : ℝ) < (rMaxMicron : ℝ) := by norm_num [rMinMicron, rMaxMicron]
  have hfloor : ((rMaxMicron : ℝ) - (rMinMicron : ℝ)) /
      (3 * (rMaxMicron : ℝ) + (rMinMicron : ℝ)) = (crossoverDeviationFloor : ℝ) := by
    norm_num [crossoverDeviationFloor, rMinMicron, rMaxMicron]
  rw [← hfloor] at hε
  exact crossover_window_radius_lt_lower hp hR hG h3 hrmin hrmax hε hlo hhi

/-- **BRIDGE (end-to-end consequence from the torsion-balance window to macroscopic orbits):**
for `p ≥ 2` extra dimensions (e.g. `k_extra ≥ 2`), any two-regime crossover model consistent with
the `[52 μm, 3000 μm]` inverse-square window (under the endpoint fractional-deviation hypothesis
`ε < 737 / 2263`) satisfies:
1. `R < rMinMicron` (`52 μm`),
2. `crossoverRadius p R < 2 * rMinMicron` (`104 μm`), and
3. every radius `r ≥ 2 * rMinMicron` (including the upper end `3000 μm` and all macroscopic
   gravitational scales) hosts a linearly stable, strict-local-minimum circular orbit for every
   mass `m > 0`, while every circular orbit at `0 < r < R` is strictly unstable.

**THESIS:** High-dimensional wholes whose extra dimensions stay below the torsion-balance lower
endpoint `52 μm` host stable 3-D circular orbits across all macroscopic scales. -/
theorem measuredWindow_implies_macroscopic_orbits_stable {p R G k3 ε : ℝ}
    (hp : 2 ≤ p) (hR : 0 < R) (hG : 0 < G) (h3 : 0 < k3)
    (hε : ε < (crossoverDeviationFloor : ℝ))
    (hlo : |crossoverForceMag p R G (rMinMicron : ℝ) - k3 / (rMinMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMinMicron : ℝ) ^ 2))
    (hhi : |crossoverForceMag p R G (rMaxMicron : ℝ) - k3 / (rMaxMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMaxMicron : ℝ) ^ 2)) :
    let U := crossoverPotential p R G
    R < (rMinMicron : ℝ) ∧
    crossoverRadius p R < 2 * (rMinMicron : ℝ) ∧
    (∀ r m : ℝ, 2 * (rMinMicron : ℝ) ≤ r → 0 < m →
      ∃ L : ℝ, 0 < L ∧ IsStableCircularOrbit m L U r ∧
        ∀ᶠ x in 𝓝 r, x ≠ r → vEff m L U r < vEff m L U x) ∧
    (∀ r m L : ℝ, 0 < r → r < R → 0 < m → IsCircularOrbit m L U r →
      deriv (deriv (vEff m L U)) r < 0 ∧ ¬ IsLocalMin (vEff m L U) r) := by
  intro U
  have hR_lt : R < (rMinMicron : ℝ) :=
    crossover_measuredWindow_radius_bound (by linarith) hR hG h3 hε hlo hhi
  have hp1 : 1 < p := by linarith
  have hcomp := crossoverRadius_comparable hp hR
  have hrstar_lt : crossoverRadius p R < 2 * (rMinMicron : ℝ) := by linarith [hcomp.2]
  have hdich := crossover_orbit_dichotomy hp1 hR hG
  refine ⟨hR_lt, hrstar_lt, fun r m hr hm => ?_, fun r m L hr0 hrlt hm hcirc => ?_⟩
  · have hgt : crossoverRadius p R < r := lt_of_lt_of_le hrstar_lt hr
    have hr0 : 0 < r := lt_trans (crossoverRadius_pos hp1 hR) hgt
    obtain ⟨L, hL, hcirc⟩ := hdich.2.2.1 r m hr0 hm
    have ⟨hstab, hmin⟩ := hdich.2.2.2.1 r m L hgt hm hcirc
    exact ⟨L, hL, hstab, hmin⟩
  · have hlt : r < crossoverRadius p R := lt_of_lt_of_le hrlt hcomp.1
    have h := hdich.2.2.2.2.1 r m L hr0 hlt hm hcirc
    exact ⟨h.1, h.2.2.1⟩

end

end Unification.EffectiveDimensionOrbits

#print axioms Unification.EffectiveDimensionOrbits.strictLocalMin_of_deriv_zero_secondDeriv_pos
#print axioms Unification.EffectiveDimensionOrbits.strictLocalMax_of_deriv_zero_secondDeriv_neg
#print axioms Unification.EffectiveDimensionOrbits.not_isLocalMin_of_strictLocalMax
#print axioms Unification.EffectiveDimensionOrbits.hasDerivAt_vEff_general
#print axioms Unification.EffectiveDimensionOrbits.hasDerivAt_deriv_vEff_general
#print axioms Unification.EffectiveDimensionOrbits.isCircularOrbit_general_iff
#print axioms Unification.EffectiveDimensionOrbits.exists_angularMomentum_for_circularOrbit
#print axioms Unification.EffectiveDimensionOrbits.secondDeriv_at_circularOrbit_eq_effectiveDim
#print axioms Unification.EffectiveDimensionOrbits.stable_at_circularOrbit_iff_effectiveDim_lt_four
#print axioms Unification.EffectiveDimensionOrbits.strictLocalMin_at_circularOrbit_of_effectiveDim_lt_four
#print axioms Unification.EffectiveDimensionOrbits.unstable_at_circularOrbit_of_effectiveDim_gt_four
#print axioms Unification.EffectiveDimensionOrbits.hasPowerLawForce_iff_hasGaussLaw
#print axioms Unification.EffectiveDimensionOrbits.effectiveDim_powerLaw
#print axioms Unification.EffectiveDimensionOrbits.powerLaw_secondDeriv_at_circularOrbit
#print axioms Unification.EffectiveDimensionOrbits.powerLaw_stable_at_circularOrbit_iff
#print axioms Unification.EffectiveDimensionOrbits.isCircularOrbit_powerLawCircularRadius
#print axioms Unification.EffectiveDimensionOrbits.powerLaw_stable_circularOrbit_iff
#print axioms Unification.EffectiveDimensionOrbits.powerLaw_strictLocalMin_circularOrbit_iff
#print axioms Unification.EffectiveDimensionOrbits.gaussLaw_strictLocalMin_iff_lt_four
#print axioms Unification.EffectiveDimensionOrbits.dimension_three_from_powerLaw_and_polya
#print axioms Unification.EffectiveDimensionOrbits.dimension_three_from_bounded_maintenance
#print axioms Unification.EffectiveDimensionOrbits.dimension_three_from_bounded_maintenance_srw
#print axioms Unification.EffectiveDimensionOrbits.large_circularOrbits_stable_of_asymp
#print axioms Unification.EffectiveDimensionOrbits.small_circularOrbits_unstable_of_asymp
#print axioms Unification.EffectiveDimensionOrbits.general_crossover_orbit_dichotomy
#print axioms Unification.EffectiveDimensionOrbits.crossoverForceMag_pos
#print axioms Unification.EffectiveDimensionOrbits.crossoverForceMag_eq_factor
#print axioms Unification.EffectiveDimensionOrbits.hasDerivAt_crossoverPotential
#print axioms Unification.EffectiveDimensionOrbits.hasDerivAt_crossoverForceMag
#print axioms Unification.EffectiveDimensionOrbits.crossover_effectiveDim_eq
#print axioms Unification.EffectiveDimensionOrbits.crossoverPotential_asymp_atTop
#print axioms Unification.EffectiveDimensionOrbits.crossoverPotential_asymp_zero
#print axioms Unification.EffectiveDimensionOrbits.crossover_effectiveDim_limits
#print axioms Unification.EffectiveDimensionOrbits.crossoverRadius_pos
#print axioms Unification.EffectiveDimensionOrbits.crossoverRadius_eq_at_two
#print axioms Unification.EffectiveDimensionOrbits.crossoverRadius_lt_two_mul
#print axioms Unification.EffectiveDimensionOrbits.crossoverRadius_comparable
#print axioms Unification.EffectiveDimensionOrbits.crossover_effectiveDim_compare
#print axioms Unification.EffectiveDimensionOrbits.crossover_orbit_dichotomy
#print axioms Unification.EffectiveDimensionOrbits.crossover_p1_marginal_limit
#print axioms Unification.EffectiveDimensionOrbits.compactifiedSpacetime_hosts_stable_3d_orbits
#print axioms Unification.EffectiveDimensionOrbits.crossoverDeviationFloor_eq
#print axioms Unification.EffectiveDimensionOrbits.crossoverDeviationFloor_gt
#print axioms Unification.EffectiveDimensionOrbits.pure_higherDim_deviation_floor
#print axioms Unification.EffectiveDimensionOrbits.pure_higherDim_excluded_on_measuredWindow
#print axioms Unification.EffectiveDimensionOrbits.crossover_matchedCoupling_radius_bound
#print axioms Unification.EffectiveDimensionOrbits.crossover_window_radius_lt_lower
#print axioms Unification.EffectiveDimensionOrbits.crossover_measuredWindow_radius_bound
#print axioms Unification.EffectiveDimensionOrbits.measuredWindow_implies_macroscopic_orbits_stable
