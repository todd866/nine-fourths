import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.BoxForm
import Unification.OmegaBridge

/-!
# Anisotropic records and the rectangular exponent `ω(1, 1, t)`

This module compares the rectangular exponent with symbolic scaling laws
for thin layers, rotating flows and stratified flows. The physical
identifications and empirical validation lie outside Lean.

## Upstream Source Attribution
- Rectangular matrix-multiplication exponent formula and dual exponent `α = 1/2`:
  OpenAI, *The matrix multiplication exponent is nine fourths* and
  *Euclidean geometry in the asymptotic spectrum of tensors* (24 November 2026),
  `https://github.com/openai/math` (Apache-2.0 license, unrefereed preprints;
  formalized internally in `Unification.OmegaBridge` and `Unification.BoxForm`).
  On the `(1, 1, t)` slice (`0 < t ≤ 1`),
  `ω(1, 1, t) = 2` for `t ≤ 1/2` and `ω(1, 1, t) = (2t + 1)² / (4t)` for `t ≥ 1/2`.
  For positive `a, b, c` with `(a + b) c > a b`, the surplus of
  `rectBenchmark a b c` over `(3/4)(a + b + c)` is
  `(a² (b - c)² + b² (c - a)² + c² (a - b)²) / (8 a b c)`.
  `rectExponent` selects this ordering directly when `c ≤ min a b`.

## Scope of the comparisons

  1. **Candidate weights**. A `LegWeightMap` assigns `0 < t ≤ 1` to parameters
     with `0 < η < H ≤ L`. The bundled examples are `logShareMap` and
     `linearAspectMap`. The scalar formulas `logShareOfGamma` and
     `splitFluxLogShareWeight` also extrapolate to zero at the boundary.
     The log-share candidate is `t_log = log(H / η) / log(L / η)`.
     - For `Re > 1`, `L / η = Re^(3/4)`, `H / L = Re^(-γ)` and `0 ≤ γ < 3/4`,
       `t_log = 1 - (4/3) γ` (`logShare_powerLaw_thinning`).
     - The dual switch `t_log = 1/2` occurs **if and only if**
       `H / η = (L / η)^(1/2) ↔ H = √(L η)` (`logShare_half_iff_geom_mean`,
       `logShare_half_iff_sqrt`). Under the same power laws this means
       `H / L = Re^(-3/8)` (`γ = 3/8`,
       `logShare_critical_reynolds_scaling`).
     - `recordExp logShareMap p = 2` iff `H ≤ √(L η)` and strictly rises as
       `(2 t + 1)² / (4 t)` to `9/4` for `√(L η) < H ≤ L` (`recordExp_logShare_switch_iff`).
  2. **Anisotropy surplus**.
     - For positive legs with `a b < (a + b)c`, the benchmark surplus is
       strictly positive iff the three legs are not all equal
       (`anisotropySurplus_pos_iff_nonisotropic`).
     - Full `(1, 1, t)` slice (`0 < t ≤ 1`): `0 < rectExponent 1 1 t - (3/4)(2 + t) ↔ t < 1`
       (`sliceSurplus_pos_iff_lt_one`), hence strictly positive under `logShareMap` iff `H < L`
       (`logShare_surplus_pos_iff_anisotropic`).
  3. **Conditional scaling comparisons**. `ThinLayerData` and
     `RotatingStratifiedData` stipulate numerical exponents and a Boolean.
     Their source strings carry no proof of provenance.
     - At isotropy the value `9/4` equals the stipulated 3D exponent.
       The switch `γ = 3/8` lies between the assumed exponents `0` and `1/2`.
       The third exponent `3/4` gives the boundary value `logShareOfGamma (3/4) = 0`.
     - The plateau value `2` exceeds the comparison values `1` and `3/2`.
       Scaling all three weights by `3/4` gives `3/2` on the plateau and
       `27/16` at isotropy. This expresses a power of `L / η = Re^(3/4)`
       in `Re` units (`omega_scaleRatio_base_rescaling`).
     - The split-flux formula has endpoint values `9/4` and `1`.
       For `0 < γ < 1/2` the symbolic exponents satisfy
       `1 < 9/4 - 5γ/2 < 9/4 - γ < ω(1, 1, 1 - 4γ/3) < 9/4`
       (`splitFlux_volumetric_omega_strict_chain`).

The direction of interpretation is from the trilinear exponent to a
candidate record count. Choosing the weight map, the base of the power,
or a physical transition corresponding to the switch remains conjectural.
-/

namespace Unification.AnisotropicRecord

open Unification.BoxForm
open Unification.OmegaBridge

noncomputable section

/-! ## Section 1: Aspect Parameters and Named Candidate Leg-Weight Maps -/

section LegWeightMaps

/-- Geometric and dissipation-scale parameters of a thin-layer record `L × L × H`
    with dissipation cutoff `η` satisfying `0 < η < H ≤ L` (so at least one resolved
    scale range exists along every axis, and `H ≤ L`). -/
structure AspectParams where
  /-- Horizontal integral length scale `L`. -/
  L : ℝ
  /-- Compressed vertical layer thickness `H`. -/
  H : ℝ
  /-- Small-scale dissipation cutoff `η`. -/
  eta : ℝ
  /-- Positivity of the dissipation cutoff. -/
  heta_pos : 0 < eta
  /-- Vertical thickness strictly exceeds the dissipation cutoff (`H / η > 1`). -/
  hH_gt_eta : eta < H
  /-- Layer is no thicker than its horizontal extent (`H ≤ L`). -/
  hH_le_L : H ≤ L

namespace AspectParams

lemma hL_gt_eta (p : AspectParams) : p.eta < p.L :=
  lt_of_lt_of_le p.hH_gt_eta p.hH_le_L

lemma hH_pos (p : AspectParams) : 0 < p.H :=
  lt_trans p.heta_pos p.hH_gt_eta

lemma hL_pos (p : AspectParams) : 0 < p.L :=
  lt_trans p.heta_pos p.hL_gt_eta

lemma one_lt_H_div_eta (p : AspectParams) : 1 < p.H / p.eta :=
  (one_lt_div p.heta_pos).2 p.hH_gt_eta

lemma one_lt_L_div_eta (p : AspectParams) : 1 < p.L / p.eta :=
  (one_lt_div p.heta_pos).2 p.hL_gt_eta

lemma log_H_div_eta_pos (p : AspectParams) : 0 < Real.log (p.H / p.eta) :=
  Real.log_pos p.one_lt_H_div_eta

lemma log_L_div_eta_pos (p : AspectParams) : 0 < Real.log (p.L / p.eta) :=
  Real.log_pos p.one_lt_L_div_eta

lemma H_div_eta_le_L_div_eta (p : AspectParams) : p.H / p.eta ≤ p.L / p.eta :=
  div_le_div_of_nonneg_right p.hH_le_L p.heta_pos.le

end AspectParams

/-- A candidate map assigns a strictly positive third leg weight to each
    resolved aspect ratio. Generic results take a `LegWeightMap`, while
    specialized results can use a particular map or a scalar formula. -/
structure LegWeightMap where
  /-- Candidate leg weight `t(L, H, η)`. -/
  weight : AspectParams → ℝ
  /-- Range normalization: `0 < t ≤ 1` for every resolved anisotropic record. -/
  hRange : ∀ p : AspectParams, 0 < weight p ∧ weight p ≤ 1
  /-- Isotropic normalization: a cubic record (`H = L`) maps to the symmetric point `t = 1`. -/
  hIsotropic : ∀ p : AspectParams, p.H = p.L → weight p = 1
  /-- Human-readable label for the candidate map. -/
  label : String
  /-- Descriptive flag for a log-size ratio. Its value carries no proof. -/
  isLogScaleRatio : Bool

/-- Candidate log-share map `log(H / η) / log(L / η)`, the vertical
    share of the resolved logarithmic scale range. -/
def logShareMap : LegWeightMap where
  weight p := Real.log (p.H / p.eta) / Real.log (p.L / p.eta)
  hRange p := by
    have h1 : 0 < Real.log (p.H / p.eta) := p.log_H_div_eta_pos
    have h2 : 0 < Real.log (p.L / p.eta) := p.log_L_div_eta_pos
    have hle : Real.log (p.H / p.eta) ≤ Real.log (p.L / p.eta) :=
      Real.log_le_log (div_pos p.hH_pos p.heta_pos) p.H_div_eta_le_L_div_eta
    exact ⟨div_pos h1 h2, (div_le_one h2).2 hle⟩
  hIsotropic p hHL := by
    rw [hHL]
    exact div_self p.log_L_div_eta_pos.ne'
  label := "log(H/eta) / log(L/eta) [natural log-scale share]"
  isLogScaleRatio := true

/-- Candidate linear aspect ratio `H / L`, using lengths directly. -/
def linearAspectMap : LegWeightMap where
  weight p := p.H / p.L
  hRange p := ⟨div_pos p.hH_pos p.hL_pos, (div_le_one p.hL_pos).2 p.hH_le_L⟩
  hIsotropic p hHL := by
    rw [hHL]
    exact div_self p.hL_pos.ne'
  label := "H / L [linear aspect ratio; not a log-size ratio]"
  isLogScaleRatio := false

/-- Scalar split-flux candidate. Assuming `H / L = Re^(-γ)` and
    `η_dir / L = Re^(-3/4 + γ/2)` gives the log-share formula below for
    `Re > 1` and `0 ≤ γ < 1/2`. At `γ = 1/2`, the extrapolation has
    `H = η_dir`, outside the domain of `AspectParams`. -/
def splitFluxLogShareWeight (γ : ℝ) : ℝ :=
  (3 - 6 * γ) / (3 - 2 * γ)

/-- The scalar formula equals one at zero and extrapolates to zero at
    `γ = 1/2`. For `γ < 3/2`, it equals `1/2` iff `γ = 3/10`. -/
theorem splitFluxLogShareWeight_props :
    splitFluxLogShareWeight 0 = 1 ∧
      splitFluxLogShareWeight (1 / 2) = 0 ∧
      (∀ γ : ℝ, γ < 3 / 2 → (splitFluxLogShareWeight γ = 1 / 2 ↔ γ = 3 / 10)) := by
  refine ⟨by unfold splitFluxLogShareWeight; norm_num,
    by unfold splitFluxLogShareWeight; norm_num, ?_⟩
  intro γ hγ
  have hden : 3 - 2 * γ ≠ 0 := by linarith
  unfold splitFluxLogShareWeight
  rw [div_eq_div_iff hden (by norm_num : (2 : ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- **Exact evaluation of `logShareMap` on a K41 power-law thinning family:**
    If `L / η = Re^(3/4)` and `H / L = Re^(-γ)` with `Re > 1` and `0 ≤ γ < 3/4`,
    then `logShareMap.weight p = 1 - (4 / 3) * γ`. -/
theorem logShare_powerLaw_thinning (p : AspectParams) {Re γ : ℝ}
    (hRe : 1 < Re) (hK41 : p.L / p.eta = Re ^ ((3 : ℝ) / 4))
    (hThin : p.H / p.L = Re ^ (-γ)) :
    logShareMap.weight p = 1 - (4 : ℝ) / 3 * γ := by
  have hRe_pos : 0 < Re := lt_trans zero_lt_one hRe
  have hlogRe : 0 < Real.log Re := Real.log_pos hRe
  have hH_div_eta : p.H / p.eta = Re ^ ((3 : ℝ) / 4 - γ) := by
    have hmul : p.H / p.eta = (p.H / p.L) * (p.L / p.eta) := by
      field_simp [p.hL_pos.ne', p.heta_pos.ne']
    rw [hmul, hThin, hK41, ← Real.rpow_add hRe_pos]
    congr 1
    ring
  change Real.log (p.H / p.eta) / Real.log (p.L / p.eta) = 1 - (4 : ℝ) / 3 * γ
  rw [hH_div_eta, hK41, Real.log_rpow hRe_pos, Real.log_rpow hRe_pos]
  field_simp [hlogRe.ne']

/-- Scalar formula for the log share under power-law thinning. At
    `γ = 3/4` it extrapolates to zero, where `H = η` would violate
    `AspectParams` and zero would violate `LegWeightMap.hRange`. -/
def logShareOfGamma (γ : ℝ) : ℝ :=
  1 - (4 : ℝ) / 3 * γ

end LegWeightMaps

/-! ## Section 2: Upstream `ω(1, 1, t)` Record Exponent and Critical Aspect Ratio `H = √(L η)` -/

section RecordExponentAndSwitch

/-- Consistency between `OmegaBridge.rectExponent 1 1 t` and `BoxForm.rectSlice t`
    for all `t ≤ 1`. -/
theorem rectExponent_one_one_eq_rectSlice {t : ℝ} (ht1 : t ≤ 1) :
    OmegaBridge.rectExponent 1 1 t = BoxForm.rectSlice t := by
  have hmin : t ≤ min (1 : ℝ) 1 := by simpa using ht1
  rw [OmegaBridge.rectExponent, ite_eq_left hmin]
  rfl

/-- **CONJECTURE (Upstream Record-Count Exponent under a Candidate Leg-Weight Map):**
    Evaluates OpenAI's rectangular exponent `ω(1, 1, t)` at `t = M.weight p` on the
    direct `Re`-base normalization (where `t = 1` gives `ω(1, 1, 1) = 9/4`). -/
def recordExp (M : LegWeightMap) (p : AspectParams) : ℝ :=
  OmegaBridge.rectExponent 1 1 (M.weight p)

/-- Inactive (effectively two-legged) plateau: whenever `M.weight p ≤ 1/2`, `recordExp M p = 2`. -/
theorem recordExp_inactive (M : LegWeightMap) (p : AspectParams)
    (hle : M.weight p ≤ 1 / 2) :
    recordExp M p = 2 := by
  have ⟨ht0, ht1⟩ := M.hRange p
  unfold recordExp
  exact (OmegaBridge.rectExponent_dual_iff ht0.le ht1).2 hle

/-- Active (genuinely three-legged) branch: whenever `1/2 ≤ M.weight p`,
    `recordExp M p = (2 t + 1)² / (4 t) = 2 + (2 t - 1)² / (4 t)`. -/
theorem recordExp_active (M : LegWeightMap) (p : AspectParams)
    (hge : 1 / 2 ≤ M.weight p) :
    recordExp M p = (2 * M.weight p + 1) ^ 2 / (4 * M.weight p) ∧
      recordExp M p = 2 + (2 * M.weight p - 1) ^ 2 / (4 * M.weight p) := by
  have ⟨_, ht1⟩ := M.hRange p
  unfold recordExp
  rw [rectExponent_one_one_eq_rectSlice ht1]
  exact BoxForm.rectSlice_active hge

/-- Sharp switch at `t = 1/2`: `recordExp M p > 2 ↔ 1/2 < M.weight p`. -/
theorem recordExp_strict_gt_two_iff (M : LegWeightMap) (p : AspectParams) :
    2 < recordExp M p ↔ 1 / 2 < M.weight p := by
  have ⟨ht0, ht1⟩ := M.hRange p
  unfold recordExp
  rw [rectExponent_one_one_eq_rectSlice ht1]
  exact BoxForm.rectSlice_strict_gt_two_iff ht0

/-- At isotropy (`H = L`), any normalized `LegWeightMap` recovers `recordExp M p = 9/4`. -/
theorem recordExp_isotropic (M : LegWeightMap) (p : AspectParams) (hiso : p.H = p.L) :
    recordExp M p = (9 : ℝ) / 4 := by
  unfold recordExp
  rw [M.hIsotropic p hiso]
  exact OmegaBridge.rectExponent_square

/-- Strict monotonicity of `t ↦ ω(1, 1, t)` on the active interval `[1/2, 1]`. -/
theorem rectExponent_one_one_strictMono_active {t₁ t₂ : ℝ}
    (h1 : 1 / 2 ≤ t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 1) :
    OmegaBridge.rectExponent 1 1 t₁ < OmegaBridge.rectExponent 1 1 t₂ := by
  have ht1_pos : 0 < t₁ := by linarith
  have ht2_pos : 0 < t₂ := by linarith
  rw [rectExponent_one_one_eq_rectSlice (by linarith),
    rectExponent_one_one_eq_rectSlice h2,
    (BoxForm.rectSlice_active h1).1,
    (BoxForm.rectSlice_active (by linarith)).1]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hprod : 1 < 4 * t₁ * t₂ := by nlinarith
  have hfac : 0 < (t₂ - t₁) * (4 * t₁ * t₂ - 1) :=
    mul_pos (sub_pos.mpr h12) (sub_pos.mpr hprod)
  nlinarith

/-- Bounds on `recordExp M p` for every anisotropic record: `2 ≤ recordExp M p ≤ 9/4`. -/
theorem recordExp_bounds (M : LegWeightMap) (p : AspectParams) :
    2 ≤ recordExp M p ∧ recordExp M p ≤ (9 : ℝ) / 4 := by
  have ⟨ht0, ht1⟩ := M.hRange p
  constructor
  · by_cases hle : M.weight p ≤ 1 / 2
    · rw [recordExp_inactive M p hle]
    · exact (le_of_lt ((recordExp_strict_gt_two_iff M p).2 (not_le.mp hle)))
  · by_cases hle : M.weight p ≤ 1 / 2
    · rw [recordExp_inactive M p hle]; norm_num
    · have hgt : 1 / 2 < M.weight p := not_le.mp hle
      rcases eq_or_lt_of_le ht1 with heq | hlt
      · unfold recordExp; rw [heq, OmegaBridge.rectExponent_square]
      · have hlt' := rectExponent_one_one_strictMono_active hgt.le hlt le_rfl
        rw [OmegaBridge.rectExponent_square] at hlt'
        exact hlt'.le

/-- **Critical Aspect Ratio (Power Form) under `logShareMap`:**
    `t_log = 1/2 ↔ H / η = (L / η)^(1/2)`. -/
theorem logShare_half_iff_geom_mean (p : AspectParams) :
    logShareMap.weight p = 1 / 2 ↔ p.H / p.eta = (p.L / p.eta) ^ ((1 : ℝ) / 2) := by
  have hL_pos : 0 < p.L / p.eta := div_pos p.hL_pos p.heta_pos
  have hH_pos : 0 < p.H / p.eta := div_pos p.hH_pos p.heta_pos
  have hlogL : 0 < Real.log (p.L / p.eta) := p.log_L_div_eta_pos
  change Real.log (p.H / p.eta) / Real.log (p.L / p.eta) = 1 / 2 ↔ _
  rw [div_eq_iff hlogL.ne']
  constructor
  · intro h
    have hlog : Real.log (p.H / p.eta) = Real.log ((p.L / p.eta) ^ ((1 : ℝ) / 2)) := by
      rw [Real.log_rpow hL_pos]
      linarith
    exact (Real.log_injOn_pos hH_pos (Real.rpow_pos_of_pos hL_pos _)) hlog
  · intro h
    rw [h, Real.log_rpow hL_pos]

private lemma rpow_half_div_eq_sqrt_mul_div {L eta : ℝ} (hL : 0 < L) (heta : 0 < eta) :
    (L / eta) ^ ((1 : ℝ) / 2) = Real.sqrt (L * eta) / eta := by
  calc
    (L / eta) ^ ((1 : ℝ) / 2)
        = Real.sqrt (L / eta) := (Real.sqrt_eq_rpow _).symm
    _ = Real.sqrt L / Real.sqrt eta := Real.sqrt_div hL.le _
    _ = (Real.sqrt L * Real.sqrt eta) / (Real.sqrt eta * Real.sqrt eta) := by
          rw [mul_div_mul_right _ _ (Real.sqrt_pos.mpr heta).ne']
    _ = Real.sqrt (L * eta) / eta := by
          rw [← Real.sqrt_mul hL.le, Real.mul_self_sqrt heta.le]

/-- **Critical Aspect Ratio (Geometric-Mean Form) under `logShareMap`:**
    `t_log = 1/2 ↔ H = √(L η)`. -/
theorem logShare_half_iff_sqrt (p : AspectParams) :
    logShareMap.weight p = 1 / 2 ↔ p.H = Real.sqrt (p.L * p.eta) := by
  rw [logShare_half_iff_geom_mean, rpow_half_div_eq_sqrt_mul_div p.hL_pos p.heta_pos,
    div_eq_div_iff p.heta_pos.ne' p.heta_pos.ne']
  constructor
  · intro h; exact mul_right_cancel₀ p.heta_pos.ne' h
  · intro h; rw [h]

/-- **Switch-On Criterion under `logShareMap`:**
    - `logShareMap.weight p ≤ 1/2 ↔ H ≤ √(L η)` (inactive two-legged plateau `recordExp = 2`),
    - `2 < recordExp logShareMap p ↔ √(L η) < H` (active three-legged branch). -/
theorem logShare_le_half_iff_le_sqrt (p : AspectParams) :
    logShareMap.weight p ≤ 1 / 2 ↔ p.H ≤ Real.sqrt (p.L * p.eta) := by
  have hL_pos : 0 < p.L := p.hL_pos
  have hH_pos : 0 < p.H := p.hH_pos
  have heta_pos : 0 < p.eta := p.heta_pos
  have hlogL : 0 < Real.log (p.L / p.eta) := p.log_L_div_eta_pos
  change Real.log (p.H / p.eta) / Real.log (p.L / p.eta) ≤ 1 / 2 ↔ _
  rw [div_le_iff₀ hlogL]
  have hmul : (1 : ℝ) / 2 * Real.log (p.L / p.eta) = Real.log (Real.sqrt (p.L * p.eta) / p.eta) := by
    rw [← Real.log_rpow (div_pos hL_pos heta_pos), rpow_half_div_eq_sqrt_mul_div hL_pos heta_pos]
  rw [hmul, Real.log_le_log_iff (div_pos hH_pos heta_pos)
    (div_pos (Real.sqrt_pos.mpr (mul_pos hL_pos heta_pos)) heta_pos)]
  exact div_le_div_iff_of_pos_right heta_pos

theorem recordExp_logShare_switch_iff (p : AspectParams) :
    (recordExp logShareMap p = 2 ↔ p.H ≤ Real.sqrt (p.L * p.eta)) ∧
      (2 < recordExp logShareMap p ↔ Real.sqrt (p.L * p.eta) < p.H) := by
  have h1 : recordExp logShareMap p = 2 ↔ logShareMap.weight p ≤ 1 / 2 := by
    have ⟨ht0, ht1⟩ := logShareMap.hRange p
    unfold recordExp
    exact OmegaBridge.rectExponent_dual_iff ht0.le ht1
  have h2 : 2 < recordExp logShareMap p ↔ 1 / 2 < logShareMap.weight p :=
    recordExp_strict_gt_two_iff logShareMap p
  refine ⟨h1.trans (logShare_le_half_iff_le_sqrt p), ?_⟩
  rw [h2]
  constructor
  · intro h
    by_contra hle
    exact not_lt_of_ge ((logShare_le_half_iff_le_sqrt p).2 (not_lt.mp hle)) h
  · intro h
    by_contra hle
    exact not_lt_of_ge ((logShare_le_half_iff_le_sqrt p).1 (not_lt.mp hle)) h

/-- **Critical Reynolds Scaling under `logShareMap` + K41 (`L / η = Re^(3/4)`):**
    `H = √(L η) ↔ H / L = Re^(-3/8)` (i.e., `γ_log = 3/8`). -/
theorem logShare_critical_reynolds_scaling (p : AspectParams) {Re : ℝ}
    (hRe : 0 < Re) (hK41 : p.L / p.eta = Re ^ ((3 : ℝ) / 4)) :
    p.H = Real.sqrt (p.L * p.eta) ↔ p.H / p.L = Re ^ (-(3 : ℝ) / 8) := by
  have hL_pos : 0 < p.L := p.hL_pos
  have heta_pos : 0 < p.eta := p.heta_pos
  have hsqrt_ratio : Real.sqrt (p.L * p.eta) / p.L = Re ^ (-(3 : ℝ) / 8) := by
    have heta_eq : p.eta / p.L = Re ^ (-(3 : ℝ) / 4) := by
      rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg hRe.le, ← hK41, inv_div]
    calc
      Real.sqrt (p.L * p.eta) / p.L
          = Real.sqrt ((p.L * p.eta) / (p.L * p.L)) := by
            rw [Real.sqrt_div (mul_pos hL_pos heta_pos).le, Real.sqrt_mul_self hL_pos.le]
      _ = Real.sqrt (p.eta / p.L) := by
            congr 1
            field_simp [hL_pos.ne']
      _ = (Re ^ (-(3 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := by
            rw [heta_eq, Real.sqrt_eq_rpow]
      _ = Re ^ (-(3 : ℝ) / 8) := by
            rw [← Real.rpow_mul hRe.le]
            congr 1
            norm_num
  rw [← hsqrt_ratio, div_eq_div_iff hL_pos.ne' hL_pos.ne']
  constructor
  · intro h; rw [h]
  · intro h; exact mul_right_cancel₀ hL_pos.ne' h

/-- For `0 < t ≤ 1`, scaling all three inputs by `3/4` multiplies
    `ω(1, 1, t)` by `3/4`. The scaled exponent is `3/2` for `t ≤ 1/2`
    and `27/16` at `t = 1`. If `L / η = Re^(3/4)`, this expresses
    `(L / η)^ω` as a power of `Re` with exponent `(3/4) ω`. -/
theorem omega_scaleRatio_base_rescaling {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    OmegaBridge.rectExponent ((3 : ℝ) / 4) ((3 : ℝ) / 4) ((3 : ℝ) / 4 * t) =
      ((3 : ℝ) / 4) * OmegaBridge.rectExponent 1 1 t ∧
    (t ≤ 1 / 2 →
      OmegaBridge.rectExponent ((3 : ℝ) / 4) ((3 : ℝ) / 4) ((3 : ℝ) / 4 * t) = (3 : ℝ) / 2) ∧
    OmegaBridge.rectExponent ((3 : ℝ) / 4) ((3 : ℝ) / 4) ((3 : ℝ) / 4) = (27 : ℝ) / 16 := by
  have hhom :
      OmegaBridge.rectExponent ((3 : ℝ) / 4) ((3 : ℝ) / 4) ((3 : ℝ) / 4 * t) =
        ((3 : ℝ) / 4) * OmegaBridge.rectExponent 1 1 t := by
    have hmin1 : t ≤ min (1 : ℝ) 1 := by simpa using ht1
    have hmin2 : (3 : ℝ) / 4 * t ≤ min ((3 : ℝ) / 4) ((3 : ℝ) / 4) := by
      simp only [min_self]; linarith
    rw [OmegaBridge.rectExponent, ite_eq_left hmin2, OmegaBridge.rectExponent, ite_eq_left hmin1]
    unfold OmegaBridge.rectBenchmark
    by_cases hle : t ≤ 1 / 2
    · have h1 : (1 + 1) * t - 1 * 1 ≤ 0 := by linarith
      have h2 : ((3 : ℝ) / 4 + 3 / 4) * (3 / 4 * t) - 3 / 4 * (3 / 4) ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_right h2]
      ring
    · have hgt : 1 / 2 < t := not_le.mp hle
      have h1 : 0 ≤ (1 + 1) * t - 1 * 1 := by linarith
      have h2 : 0 ≤ ((3 : ℝ) / 4 + 3 / 4) * (3 / 4 * t) - 3 / 4 * (3 / 4) := by linarith
      rw [max_eq_left h1, max_eq_left h2]
      field_simp [ht0.ne']
  refine ⟨hhom, ?_, ?_⟩
  · intro hle
    rw [hhom, (OmegaBridge.rectExponent_dual_iff ht0.le ht1).2 hle]
    norm_num
  · simp only [OmegaBridge.rectExponent, OmegaBridge.rectBenchmark, min_self, le_refl, ↓reduceIte]
    norm_num

end RecordExponentAndSwitch

/-! ## Section 3: Strict Positivity of the Anisotropy Surplus Off the Isotropic Point -/

section AnisotropySurplus

/-- For positive legs with `a b < (a + b)c`, the benchmark
    `rectBenchmark a b c` exceeds `(3/4)(a + b + c)` exactly off the
    isotropic line. The symmetric `rectExponent` selects this benchmark
    directly when `c ≤ min a b`, and otherwise permutes the legs. -/
theorem anisotropySurplus_pos_iff_nonisotropic {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hact : a * b < (a + b) * c) :
    0 < OmegaBridge.rectBenchmark a b c - (3 : ℝ) / 4 * (a + b + c) ↔ ¬(a = b ∧ b = c) := by
  have hge := OmegaBridge.rectBenchmark_ge_three_fourths_sum ha hb hc hact
  have heq := OmegaBridge.rectBenchmark_eq_three_fourths_sum_iff ha hb hc hact
  constructor
  · intro hpos hiso
    have h0 := heq.2 hiso
    linarith
  · intro hne
    have hneq : OmegaBridge.rectBenchmark a b c ≠ (3 : ℝ) / 4 * (a + b + c) :=
      fun h => hne (heq.1 h)
    exact sub_pos.mpr (lt_of_le_of_ne hge hneq.symm)

/-- Explicit `(1, 1, t)` surplus on the inactive plateau `0 < t ≤ 1/2`:
    `ω(1, 1, t) - (3/4)(2 + t) = (2 - 3 t) / 4 > 0`. -/
theorem sliceSurplus_inactive {t : ℝ} (ht0 : 0 < t) (htle : t ≤ 1 / 2) :
    OmegaBridge.rectExponent 1 1 t - (3 : ℝ) / 4 * (2 + t) = (2 - 3 * t) / 4 ∧
      0 < OmegaBridge.rectExponent 1 1 t - (3 : ℝ) / 4 * (2 + t) := by
  have ht1 : t ≤ 1 := by linarith
  rw [(OmegaBridge.rectExponent_dual_iff ht0.le ht1).2 htle]
  constructor <;> linarith

/-- Explicit `(1, 1, t)` surplus on the active branch `1/2 ≤ t ≤ 1`:
    `ω(1, 1, t) - (3/4)(2 + t) = (1 - t)² / (4 t)`. -/
theorem sliceSurplus_active {t : ℝ} (htlo : 1 / 2 ≤ t) (hthi : t ≤ 1) :
    OmegaBridge.rectExponent 1 1 t - (3 : ℝ) / 4 * (2 + t) = (1 - t) ^ 2 / (4 * t) := by
  have htpos : 0 < t := by linarith
  rw [rectExponent_one_one_eq_rectSlice hthi, (BoxForm.rectSlice_active htlo).1]
  field_simp [htpos.ne']
  ring

/-- **Full `(1, 1, t)` strict surplus characterization:**
    For every `t ∈ (0, 1]`, the anisotropy surplus `ω(1, 1, t) - (3/4)(2 + t)` is
    strictly positive **if and only if** `t < 1` (off the isotropic point), and equals `0`
    iff `t = 1`. -/
theorem sliceSurplus_pos_iff_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 < OmegaBridge.rectExponent 1 1 t - (3 : ℝ) / 4 * (2 + t) ↔ t < 1 := by
  constructor
  · intro hpos
    by_contra hge
    have heq : t = 1 := le_antisymm ht1 (not_lt.mp hge)
    rw [heq, OmegaBridge.rectExponent_square] at hpos
    linarith
  · intro hlt
    by_cases hle : t ≤ 1 / 2
    · exact (sliceSurplus_inactive ht0 hle).2
    · have hgt : 1 / 2 < t := not_le.mp hle
      rw [sliceSurplus_active hgt.le ht1]
      exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)

/-- **Strict positivity off isotropy under `logShareMap`:**
    For every `p : AspectParams`, the anisotropy surplus of `recordExp logShareMap p`
    over the linear volumetric K41 benchmark `(3/4)(2 + t_log)` is strictly positive
    **if and only if** `H < L` (strictly anisotropic record). -/
theorem logShare_surplus_pos_iff_anisotropic (p : AspectParams) :
    0 < recordExp logShareMap p - (3 : ℝ) / 4 * (2 + logShareMap.weight p) ↔ p.H < p.L := by
  have ⟨ht0, ht1⟩ := logShareMap.hRange p
  unfold recordExp
  rw [sliceSurplus_pos_iff_lt_one ht0 ht1]
  change Real.log (p.H / p.eta) / Real.log (p.L / p.eta) < 1 ↔ p.H < p.L
  have hlogL : 0 < Real.log (p.L / p.eta) := p.log_L_div_eta_pos
  rw [div_lt_one hlogL, Real.log_lt_log_iff (div_pos p.hH_pos p.heta_pos)
    (div_pos p.hL_pos p.heta_pos), div_lt_div_iff_of_pos_right p.heta_pos]

end AnisotropySurplus

/-! ## Section 4: Scaling hypotheses and source annotations -/

section PartARecordData

/-- Assumed thinning exponents, split-flux power and endpoint exponents.
    The fields fix numerical values. Checking that they describe a physical
    regime requires independent evidence. -/
structure ThinLayerData where
  /-- Assumed split-cascade onset exponent `γ = 0`. -/
  splitOnsetGamma : ℝ
  hSplitOnsetGamma : splitOnsetGamma = 0
  /-- Assumed transient transition exponent `γ = 1/2`. -/
  transient2DGamma : ℝ
  hTransient2DGamma : transient2DGamma = 1 / 2
  /-- Assumed condensate transition exponent `γ = 3/4`. -/
  condensate2DGamma : ℝ
  hCondensate2DGamma : condensate2DGamma = 3 / 4
  /-- Assumed power of `H / ℓ_f` in the direct-flux fraction. -/
  splitFluxPower : ℝ
  hSplitFluxPower : splitFluxPower = 2
  /-- 2D direct-enstrophy-cascade scaling hypothesis (reused from `Unification.BoxForm`). -/
  twoDData : BoxForm.TwoDEnstrophyHypothesis
  /-- Isotropic 3D K41 record exponent `9/4`. -/
  threeDExp : ℝ
  hThreeDExp : threeDExp = 9 / 4
  /-- Unrestricted source annotation. -/
  sources : String

/-- An instance using the stipulated thin-layer values. -/
def partAThinLayerData : ThinLayerData where
  splitOnsetGamma := 0
  hSplitOnsetGamma := rfl
  transient2DGamma := 1 / 2
  hTransient2DGamma := rfl
  condensate2DGamma := 3 / 4
  hCondensate2DGamma := rfl
  splitFluxPower := 2
  hSplitFluxPower := rfl
  twoDData := BoxForm.kraichnanEnstrophyHypothesis
  threeDExp := 9 / 4
  hThreeDExp := rfl
  sources :=
    "Celani-Musacchio-Vincenzi 2010 (10.1103/PhysRevLett.104.184506); " ++
    "Boffetta-DeLillo-Musacchio 2011 (10.1103/PhysRevE.83.066302); " ++
    "Gallet-Doering 2015 (10.1017/jfm.2015.232); " ++
    "Benavides-Alexakis 2017 (10.1017/jfm.2017.293); " ++
    "Musacchio-Boffetta 2017 (10.1063/1.4986001) & 2019 (10.1103/PhysRevFluids.4.022602); " ++
    "Alexakis-Biferale 2018 (10.1016/j.physrep.2018.08.001); " ++
    "van Kan-Alexakis 2019 (10.1017/jfm.2019.29)"

/-- Assumed exponents for rotating and stratified flows, together with a
    Boolean premise about the inverse cascade. Lean checks consistency with
    these fields. Empirical validation is external. -/
structure RotatingStratifiedData where
  /-- Assumed rotating condensate onset exponent. -/
  rotOnsetGamma : ℝ
  hRotOnsetGamma : rotOnsetGamma = 0
  /-- Assumed viscous threshold exponent for rotation. -/
  rotViscRoGamma : ℝ
  hRotViscRoGamma : rotViscRoGamma = 1 / 2
  rotZemanAtViscGamma : ℝ
  hRotZemanAtViscGamma : rotZemanAtViscGamma = 3 / 4
  /-- Assumed vertical scale exponent for stratified layers. -/
  stratPancakeGamma : ℝ
  hStratPancakeGamma : stratPancakeGamma = 1 / 2
  stratOzmidovGamma : ℝ
  hStratOzmidovGamma : stratOzmidovGamma = 3 / 4
  /-- The following field and equality stipulate inverse-cascade suppression. -/
  pureStratSuppressesInverse : Bool
  hPureStratSuppresses : pureStratSuppressesInverse = true
  /-- Unrestricted source annotation. -/
  sources : String

/-- An instance using the stipulated rotating and stratified values. -/
def partARotatingStratifiedData : RotatingStratifiedData where
  rotOnsetGamma := 0
  hRotOnsetGamma := rfl
  rotViscRoGamma := 1 / 2
  hRotViscRoGamma := rfl
  rotZemanAtViscGamma := 3 / 4
  hRotZemanAtViscGamma := rfl
  stratPancakeGamma := 1 / 2
  hStratPancakeGamma := rfl
  stratOzmidovGamma := 3 / 4
  hStratOzmidovGamma := rfl
  pureStratSuppressesInverse := true
  hPureStratSuppresses := rfl
  sources :=
    "Zeman 1994 (10.1063/1.868053); Billant-Chomaz 2001 (10.1063/1.1369125); " ++
    "Lindborg 2006 (10.1017/S0022112005008128); Brethouwer et al. 2007 (10.1017/S0022112007006854); " ++
    "Deusebio et al. 2014 (10.1103/PhysRevE.90.023005); Alexakis 2015 (10.1017/jfm.2015.82); " ++
    "Gallet 2015 (10.1017/jfm.2015.569); Sozza et al. 2015 (10.1063/1.4915074); " ++
    "Marino-Pouquet-Rosenberg 2015 (10.1103/PhysRevLett.114.114504); " ++
    "Alexakis-Biferale 2018 (10.1016/j.physrep.2018.08.001); " ++
    "Seshasayanan-Alexakis 2018 (10.1017/jfm.2018.106); van Kan-Alexakis 2020 (10.1017/jfm.2020.443)"

end PartARecordData

/-! ## Section 5: Symbolic comparisons under the scaling hypotheses -/

section SymbolicComparison

/-- Constant-flux volumetric K41 mode-count exponent along `H / L = Re^(-γ)` (`L / η = Re^(3/4)`):
    `(L / η)² (H / η) = Re^(9/4 - γ) = Re^((3/4)(2 + t_log))`. -/
def volumetricModeExp (γ : ℝ) : ℝ :=
  (9 : ℝ) / 4 - γ

/-- Candidate mode-count exponent for split flux. The assumed power
    `s = d.splitFluxPower` gives the formula `9/4 - (1 + 3s/4)γ`. -/
def splitFluxModeExp (d : ThinLayerData) (γ : ℝ) : ℝ :=
  (9 : ℝ) / 4 - (1 + (3 : ℝ) / 4 * d.splitFluxPower) * γ

theorem volumetricModeExp_eq_three_fourths_sum (γ : ℝ) :
    volumetricModeExp γ = (3 : ℝ) / 4 * (2 + logShareOfGamma γ) := by
  unfold volumetricModeExp logShareOfGamma
  ring

theorem splitFluxModeExp_eq (d : ThinLayerData) (γ : ℝ) :
    splitFluxModeExp d γ = (9 : ℝ) / 4 - (5 : ℝ) / 2 * γ := by
  unfold splitFluxModeExp
  rw [d.hSplitFluxPower]
  ring

/-- Under the supplied hypotheses, the split-flux formula equals the 3D
    exponent `9/4` at `γ = 0` and the enstrophy exponent `1` at `γ = 1/2`.
    These endpoint equalities leave physical interpolation open. -/
theorem splitFluxModeExp_endpoints (d : ThinLayerData) :
    splitFluxModeExp d d.splitOnsetGamma = d.threeDExp ∧
      splitFluxModeExp d d.transient2DGamma = BoxForm.enstrophyCellExp d.twoDData 2 := by
  rw [splitFluxModeExp_eq, splitFluxModeExp_eq, d.hSplitOnsetGamma, d.hThreeDExp,
    d.hTransient2DGamma, BoxForm.enstrophyCellExp_two]
  constructor <;> norm_num

/-- The assumed thinning exponents satisfy `0 < 3/8 < 1/2 < 3/4`.
    In reverse order the scalar log shares satisfy `0 < 1/3 < 1/2 < 1`.
    The zero at `γ = 3/4` is a boundary extrapolation outside the range
    of any bundled weight map. -/
theorem logShare_threshold_between_assumed_exponents (d : ThinLayerData) :
    d.splitOnsetGamma < (3 : ℝ) / 8 ∧
      (3 : ℝ) / 8 < d.transient2DGamma ∧
      d.transient2DGamma < d.condensate2DGamma ∧
      logShareOfGamma d.condensate2DGamma = 0 ∧
      logShareOfGamma d.transient2DGamma = 1 / 3 ∧
      logShareOfGamma ((3 : ℝ) / 8) = 1 / 2 ∧
      logShareOfGamma d.splitOnsetGamma = 1 ∧
      logShareOfGamma d.condensate2DGamma < logShareOfGamma d.transient2DGamma ∧
      logShareOfGamma d.transient2DGamma < logShareOfGamma ((3 : ℝ) / 8) ∧
      logShareOfGamma ((3 : ℝ) / 8) < logShareOfGamma d.splitOnsetGamma := by
  rw [d.hSplitOnsetGamma, d.hTransient2DGamma, d.hCondensate2DGamma]
  unfold logShareOfGamma
  norm_num

@[deprecated logShare_threshold_between_assumed_exponents (since := "2026-12-12")]
alias logShare_threshold_strictly_between_measured_transitions :=
  logShare_threshold_between_assumed_exponents

/-- On the log-share plateau `H ≤ √(L η)`, the assumed enstrophy and
    volumetric comparison values satisfy `1 < 3/2 < recordExp logShareMap p = 2`. -/
theorem plateau_mismatch_with_2D_records (d : ThinLayerData) (p : AspectParams)
    (hflat : p.H ≤ Real.sqrt (p.L * p.eta)) :
    recordExp logShareMap p = 2 ∧
      BoxForm.enstrophyCellExp d.twoDData 2 = 1 ∧
      volumetricModeExp d.condensate2DGamma = (3 : ℝ) / 2 ∧
      BoxForm.enstrophyCellExp d.twoDData 2 < volumetricModeExp d.condensate2DGamma ∧
      volumetricModeExp d.condensate2DGamma < recordExp logShareMap p ∧
      recordExp logShareMap p - BoxForm.enstrophyCellExp d.twoDData 2 = 1 := by
  have hrec : recordExp logShareMap p = 2 := (recordExp_logShare_switch_iff p).1.2 hflat
  have h2d : BoxForm.enstrophyCellExp d.twoDData 2 = 1 := BoxForm.enstrophyCellExp_two d.twoDData
  have hvol : volumetricModeExp d.condensate2DGamma = (3 : ℝ) / 2 := by
    unfold volumetricModeExp; rw [d.hCondensate2DGamma]; norm_num
  refine ⟨hrec, h2d, hvol, by linarith, by linarith, by linarith⟩

/-- With the stipulated split-flux power, for `0 < γ < 1/2` the symbolic
    exponents satisfy
    `1 < splitFluxModeExp d γ < volumetricModeExp γ < ω(1, 1, logShareOfGamma γ) < 9/4`. -/
theorem splitFlux_volumetric_omega_strict_chain (d : ThinLayerData) {γ : ℝ}
    (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    BoxForm.enstrophyCellExp d.twoDData 2 < splitFluxModeExp d γ ∧
      splitFluxModeExp d γ < volumetricModeExp γ ∧
      volumetricModeExp γ < OmegaBridge.rectExponent 1 1 (logShareOfGamma γ) ∧
      OmegaBridge.rectExponent 1 1 (logShareOfGamma γ) < d.threeDExp := by
  have h2d : BoxForm.enstrophyCellExp d.twoDData 2 = 1 := BoxForm.enstrophyCellExp_two d.twoDData
  have hs : splitFluxModeExp d γ = (9 : ℝ) / 4 - (5 : ℝ) / 2 * γ := splitFluxModeExp_eq d γ
  have hv : volumetricModeExp γ = (3 : ℝ) / 4 * (2 + logShareOfGamma γ) :=
    volumetricModeExp_eq_three_fourths_sum γ
  have ht_pos : 0 < logShareOfGamma γ := by unfold logShareOfGamma; linarith
  have ht_lt1 : logShareOfGamma γ < 1 := by unfold logShareOfGamma; linarith
  have hsurp : 0 < OmegaBridge.rectExponent 1 1 (logShareOfGamma γ) -
      (3 : ℝ) / 4 * (2 + logShareOfGamma γ) :=
    (sliceSurplus_pos_iff_lt_one ht_pos ht_lt1.le).2 ht_lt1
  have hupper : OmegaBridge.rectExponent 1 1 (logShareOfGamma γ) < (9 : ℝ) / 4 := by
    by_cases hle : logShareOfGamma γ ≤ 1 / 2
    · rw [(OmegaBridge.rectExponent_dual_iff ht_pos.le ht_lt1.le).2 hle]; norm_num
    · have hgt : 1 / 2 < logShareOfGamma γ := not_le.mp hle
      have hmono := rectExponent_one_one_strictMono_active hgt.le ht_lt1 le_rfl
      rwa [OmegaBridge.rectExponent_square] at hmono
  refine ⟨by rw [h2d, hs]; linarith, by rw [hs]; unfold volumetricModeExp; linarith,
    by rw [hv]; linarith, by rw [d.hThreeDExp]; exact hupper⟩

/-- The supplied exponents agree in groups at `0`, `1/2` and `3/4`.
    The two stratified scalar log shares are `1/3` and the boundary
    extrapolation `0`, both distinct from `1/2`. Inverse-cascade suppression
    is restated from the Boolean hypothesis. -/
theorem rotating_stratified_critical_comparison
    (d : ThinLayerData) (rs : RotatingStratifiedData) :
    d.splitOnsetGamma = rs.rotOnsetGamma ∧
      d.transient2DGamma = rs.rotViscRoGamma ∧
      d.transient2DGamma = rs.stratPancakeGamma ∧
      d.condensate2DGamma = rs.rotZemanAtViscGamma ∧
      d.condensate2DGamma = rs.stratOzmidovGamma ∧
      logShareOfGamma rs.stratPancakeGamma = 1 / 3 ∧
      logShareOfGamma rs.stratOzmidovGamma = 0 ∧
      logShareOfGamma rs.stratPancakeGamma ≠ 1 / 2 ∧
      logShareOfGamma rs.stratOzmidovGamma ≠ 1 / 2 ∧
      rs.pureStratSuppressesInverse = true := by
  rw [d.hSplitOnsetGamma, d.hTransient2DGamma, d.hCondensate2DGamma,
    rs.hRotOnsetGamma, rs.hRotViscRoGamma, rs.hRotZemanAtViscGamma,
    rs.hStratPancakeGamma, rs.hStratOzmidovGamma, rs.hPureStratSuppresses]
  unfold logShareOfGamma
  norm_num

/-- Under `logShareMap` and the supplied scaling hypotheses, isotropy gives
    the stipulated 3D exponent and zero surplus. For `H < L` the surplus is
    positive. The value `3/8` differs from all three assumed thinning
    exponents, and the enstrophy exponent is less than two. -/
theorem isotropic_agreement_and_off_isotropic_separation (d : ThinLayerData) (p : AspectParams) :
    (p.H = p.L →
      recordExp logShareMap p = d.threeDExp ∧
        recordExp logShareMap p - (3 : ℝ) / 4 * (2 + logShareMap.weight p) = 0) ∧
    (p.H < p.L →
      0 < recordExp logShareMap p - (3 : ℝ) / 4 * (2 + logShareMap.weight p)) ∧
    ((3 : ℝ) / 8 ≠ d.splitOnsetGamma ∧
      (3 : ℝ) / 8 ≠ d.transient2DGamma ∧
      (3 : ℝ) / 8 ≠ d.condensate2DGamma ∧
      BoxForm.enstrophyCellExp d.twoDData 2 < 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hHL
    have hrec : recordExp logShareMap p = (9 : ℝ) / 4 := recordExp_isotropic logShareMap p hHL
    have hw : logShareMap.weight p = 1 := logShareMap.hIsotropic p hHL
    rw [hrec, d.hThreeDExp, hw]
    constructor <;> norm_num
  · exact (logShare_surplus_pos_iff_anisotropic p).2
  · rw [d.hSplitOnsetGamma, d.hTransient2DGamma, d.hCondensate2DGamma,
      BoxForm.enstrophyCellExp_two]
    norm_num

end SymbolicComparison

end

end Unification.AnisotropicRecord

/-! ## Axiom Verification (Standard Three Lean Axioms Only) -/

#print axioms Unification.AnisotropicRecord.splitFluxLogShareWeight_props
#print axioms Unification.AnisotropicRecord.logShare_powerLaw_thinning
#print axioms Unification.AnisotropicRecord.rectExponent_one_one_eq_rectSlice
#print axioms Unification.AnisotropicRecord.recordExp_inactive
#print axioms Unification.AnisotropicRecord.recordExp_active
#print axioms Unification.AnisotropicRecord.recordExp_strict_gt_two_iff
#print axioms Unification.AnisotropicRecord.recordExp_isotropic
#print axioms Unification.AnisotropicRecord.rectExponent_one_one_strictMono_active
#print axioms Unification.AnisotropicRecord.recordExp_bounds
#print axioms Unification.AnisotropicRecord.logShare_half_iff_geom_mean
#print axioms Unification.AnisotropicRecord.logShare_half_iff_sqrt
#print axioms Unification.AnisotropicRecord.logShare_le_half_iff_le_sqrt
#print axioms Unification.AnisotropicRecord.recordExp_logShare_switch_iff
#print axioms Unification.AnisotropicRecord.logShare_critical_reynolds_scaling
#print axioms Unification.AnisotropicRecord.omega_scaleRatio_base_rescaling
#print axioms Unification.AnisotropicRecord.anisotropySurplus_pos_iff_nonisotropic
#print axioms Unification.AnisotropicRecord.sliceSurplus_inactive
#print axioms Unification.AnisotropicRecord.sliceSurplus_active
#print axioms Unification.AnisotropicRecord.sliceSurplus_pos_iff_lt_one
#print axioms Unification.AnisotropicRecord.logShare_surplus_pos_iff_anisotropic
#print axioms Unification.AnisotropicRecord.splitFluxModeExp_endpoints
#print axioms Unification.AnisotropicRecord.logShare_threshold_between_assumed_exponents
#print axioms Unification.AnisotropicRecord.plateau_mismatch_with_2D_records
#print axioms Unification.AnisotropicRecord.splitFlux_volumetric_omega_strict_chain
#print axioms Unification.AnisotropicRecord.rotating_stratified_critical_comparison
#print axioms Unification.AnisotropicRecord.isotropic_agreement_and_off_isotropic_separation
