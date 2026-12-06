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
# Anisotropic Records and OpenAI's Rectangular Exponent `ω(1, 1, t)`

This module models the relationship between OpenAI's upstream three-leg trilinear
matrix-multiplication exponent `ω(a, b, c)` on the `(1, 1, t)` slice and empirical/PDE
data from anisotropic turbulence records (thin layers, rotating flows, and stably
stratified flows).

## Upstream Source Attribution
- Rectangular matrix-multiplication exponent formula and dual exponent `α = 1/2`:
  OpenAI, *The matrix multiplication exponent is nine fourths* and
  *Euclidean geometry in the asymptotic spectrum of tensors* (24 November 2026),
  `https://github.com/openai/math` (Apache-2.0 license, unrefereed preprints;
  formalized internally in `Unification.OmegaBridge` and `Unification.BoxForm`).
  On the `(1, 1, t)` slice (`0 < t ≤ 1`),
  `ω(1, 1, t) = 2` for `t ≤ 1/2` and `ω(1, 1, t) = (2t + 1)² / (4t)` for `t ≥ 1/2`.
  On the active cone `(a + b) c > a b`, the anisotropy surplus over `(3/4)(a + b + c)` is
  `(a² (b - c)² + b² (c - a)² + c² (a - b)²) / (8 a b c)`.

## Mandatory Framing (Whole → Record) and Epistemic Status
- **Direction is strictly whole → record:** The upstream whole has no spatial dimension;
  our 3D world and its anisotropic domains `(L, H, η)` are **records** cut from the whole.
  OpenAI's `ω(a, b, c)` is upstream; turbulence counts are empirical/PDE data about records,
  never the upstream mechanism. Nothing here explains `ω` via Navier–Stokes dynamics.
- **PROVED THEOREMS (pure algebra and real analysis; standard Lean axioms
  `propext`, `Classical.choice`, `Quot.sound` only):**
  1. **Candidate leg-weight maps (`LegWeightMap`, `logShareMap`, `linearAspectMap`,
     `splitFluxLogShareWeight`):** The map from aspect parameters `(L, H, η)` to leg weight `t`
     is NOT known and is formalized strictly as a named hypothesis structure `LegWeightMap`.
     Under the natural log-share candidate `t_log = log(H / η) / log(L / η)`:
     - On a K41 power-law thinning family `L / η = Re^(3/4)`, `H / L = Re^(-γ)` (`0 ≤ γ < 3/4`),
       `t_log = 1 - (4/3) γ` (`logShare_powerLaw_thinning`).
     - The dual switch `t_log = 1/2` occurs **if and only if**
       `H / η = (L / η)^(1/2) ↔ H = √(L η)` (`logShare_half_iff_geom_mean`,
       `logShare_half_iff_sqrt`), equivalently `H / L = Re^(-3/8)` (`γ = 3/8`,
       `logShare_critical_reynolds_scaling`).
     - `recordExp logShareMap p = 2` iff `H ≤ √(L η)` and strictly rises as
       `(2 t + 1)² / (4 t)` to `9/4` for `√(L η) < H ≤ L` (`recordExp_logShare_switch_iff`).
  2. **Strict positivity of the anisotropy surplus off isotropy:**
     - General 3-leg active cone: `0 < rectBenchmark a b c - (3/4)(a + b + c) ↔ ¬(a = b ∧ b = c)`
       (`anisotropySurplus_pos_iff_nonisotropic`).
     - Full `(1, 1, t)` slice (`0 < t ≤ 1`): `0 < rectExponent 1 1 t - (3/4)(2 + t) ↔ t < 1`
       (`sliceSurplus_pos_iff_lt_one`), hence strictly positive under `logShareMap` iff `H < L`
       (`logShare_surplus_pos_iff_anisotropic`).
  3. **Symbolic comparison against Part A data (`ThinLayerData`, `RotatingStratifiedData`):**
     - **Agreement:** At isotropy `H = L` (`t = 1`, `γ = 0`), `recordExp = 9/4` matches the 3D
       K41 exponent with zero surplus; under `logShareMap`, `t = 1/2` (`γ = 3/8`) lies strictly
       inside the bidirectional split-cascade window `0 < 1/3 < 1/2 < 1`
       (`logShare_threshold_strictly_between_measured_transitions`).
     - **Discrepancies (reported plainly):**
       (i) `γ_log = 3/8` (`t = 1/2`) matches **none** of the measured/proved thin-layer
       critical scalings (`H_3D`: `γ = 0, t = 1`; `H_2D^trans`: `γ = 1/2, t = 1/3`;
       `H_2D^cond`: `γ = 3/4, t = 0`), nor the rotating/stratified `Re^(-1/2)` and `Re^(-3/4)`
       scales (`rotating_stratified_critical_comparison`).
       (ii) On the inactive plateau `t ≤ 1/2`, `recordExp = 2` strictly exceeds both the 2D
       Kraichnan enstrophy exponent `1` and the 2D K41 slice `3/2`
       (`plateau_mismatch_with_2D_records`); rescaling to base `L / η = Re^(3/4)` gives
       `(3/4) ω(1, 1, t)`, which hits `3/2` on the plateau but `27/16 ≠ 9/4` at isotropy
       (`omega_scaleRatio_base_rescaling`).
       (iii) For every `0 < γ < 1/2`, the split-flux thin-layer mode exponent `9/4 - 5γ/2`,
       the constant-flux volumetric exponent `9/4 - γ`, and OpenAI's `ω(1, 1, 1 - 4γ/3)` obey
       the strict ordering `1 < 9/4 - 5γ/2 < 9/4 - γ < ω(1, 1, 1 - 4γ/3) < 9/4`
       (`splitFlux_volumetric_omega_strict_chain`): split cascades reduce resolved modes *below*
       the linear `(3/4)(2 + t)` benchmark, whereas `ω(1, 1, t)` sits strictly *above* it.

- **CONJECTURE (Physics identification — NOT proved in Lean):**
  *Identifying OpenAI's third index weight `t` with a function of a fluid record's aspect
  parameters `(L, H, η)` (such as `log(H / η) / log(L / η)`), identifying the base size `N`
  with `Re` (or `L / η`), or reading the `(1, 1, t)` dual switch `t = 1/2` as a dimensional
  transition of a quasi-2D turbulent record are all physical **CONJECTURES**. The theorems
  below evaluate those conjectures symbolically against verified Part A record data without
  fitting any parameters.*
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

/-- **CONJECTURE (Named Hypothesis Structure):**
    A candidate map sending a record's aspect parameters `(L, H, η)` to OpenAI's third leg
    weight `t ∈ (0, 1]` on the `(1, 1, t)` slice. Because the physical dictionary from
    aspect ratio to trilinear leg weight is NOT known, it enters every downstream theorem
    explicitly as an argument of type `LegWeightMap`. -/
structure LegWeightMap where
  /-- Candidate leg weight `t(L, H, η)`. -/
  weight : AspectParams → ℝ
  /-- Range normalization: `0 < t ≤ 1` for every resolved anisotropic record. -/
  hRange : ∀ p : AspectParams, 0 < weight p ∧ weight p ≤ 1
  /-- Isotropic normalization: a cubic record (`H = L`) maps to the symmetric point `t = 1`. -/
  hIsotropic : ∀ p : AspectParams, p.H = p.L → weight p = 1
  /-- Human-readable label for the candidate map. -/
  label : String
  /-- Whether `weight` is a genuine ratio of log-sizes (matching OpenAI's log-size exponents). -/
  isLogScaleRatio : Bool

/-- **Candidate Map 1 (Natural Log-Share Map, CONJECTURE):**
    `t_log(L, H, η) = log(H / η) / log(L / η)`, i.e. the vertical axis's share of
    logarithmic resolved scales. This is the natural candidate because OpenAI's `(a, b, c)`
    in `ω(a, b, c)` are log-sizes of the three index sets. -/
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

/-- **Candidate Map 2 (Linear Aspect-Ratio Map, CONJECTURE):**
    `t_lin(L, H, η) = H / L`. Included as a contrasting candidate: it is NOT a ratio of
    log-sizes (`isLogScaleRatio = false`), even though `t_lin = 1/2` happens to sit near
    Celani et al.'s (2010) non-universal `S_c = L_z / L_f ≈ 1/2` when `L = L_f`. -/
def linearAspectMap : LegWeightMap where
  weight p := p.H / p.L
  hRange p := ⟨div_pos p.hH_pos p.hL_pos, (div_le_one p.hL_pos).2 p.hH_le_L⟩
  hIsotropic p hHL := by
    rw [hHL]
    exact div_self p.hL_pos.ne'
  label := "H / L [linear aspect ratio; not a log-size ratio]"
  isLogScaleRatio := false

/-- **Candidate Map 3 (Split-Flux Log-Share Weight, CONJECTURE):**
    Along a thinning path `H / L = Re^(-γ)` (`0 ≤ γ ≤ 1/2`) where the direct-cascade
    flux scales as `ε_dir / ε ~ (H / L)²` (Boffetta–De Lillo–Musacchio 2011; Alexakis–
    Biferale 2018 §4.2.2), the effective Kolmogorov scale enlarges to
    `η_dir = L * Re^(-3/4 + γ/2)`, giving `L / η_dir = Re^(3/4 - γ/2)` and
    `H / η_dir = Re^(3/4 - 3γ/2)`. Their log-ratio is
    `t_split(γ) = (3 - 6 γ) / (3 - 2 γ)`. -/
def splitFluxLogShareWeight (γ : ℝ) : ℝ :=
  (3 - 6 * γ) / (3 - 2 * γ)

/-- Endpoints and switch-on of the split-flux log-share map:
    `t_split(0) = 1` (isotropic 3D), `t_split(1/2) = 0` (transient 2D-ization `H_2D^trans`),
    and `t_split(γ) = 1/2 ↔ γ = 3/10` (still strictly inside `(0, 1/2)`). -/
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

/-- Linear conversion `t(γ) = 1 - (4/3) γ` from thinning exponent `γ` (in `H / L = Re^(-γ)`)
    to log-share weight `t` under `L / η = Re^(3/4)`. -/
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

/-- **Base-Normalization Trade-Off (Scale-Ratio Base `N₀ = L / η = Re^(3/4)`):**
    If instead of base `Re` one uses base `N₀ = L / η = Re^(3/4)` — equivalently feeding
    the K41 log-scales `(3/4, 3/4, (3/4) t)` directly into `ω` — degree-1 homogeneity yields
    `ω(3/4, 3/4, (3/4) t) = (3/4) ω(1, 1, t)`. This hits `3/2` (the 2D K41 slice, still
    above Kraichnan's `1`) on the inactive plateau `t ≤ 1/2`, but hits `27/16 ≠ 9/4` at
    the isotropic point `t = 1`. -/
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

/-- **General 3-leg strict surplus theorem (active cone):**
    For `a, b, c > 0` in the active cone `a * b < (a + b) * c`, OpenAI's rectangular
    exponent `rectBenchmark a b c` strictly exceeds `(3/4) * (a + b + c)` **if and only if**
    `(a, b, c)` is off the isotropic line `a = b = c`. -/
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

/-! ## Section 4: Part A Record Data as Named Hypothesis Structures with Primary Sources -/

section PartARecordData

/-- **Part A Thin-Layer Turbulence Record Data:**
    Records the measured/proved critical height scalings `H / L ∝ Re^(-γ)`, split-cascade
    flux law `ε_dir / ε ∝ (H / ℓ_f)^2`, and endpoint 2D/3D mode-count exponents as an
    explicit hypothesis structure citing Crossref-verified primary sources. -/
structure ThinLayerData where
  /-- Thinning exponent `γ_3D = 0` for the split-cascade onset `H_3D ~ 0.4–0.5 ℓ_f`
      (Re-independent at high Re: Celani–Musacchio–Vincenzi 2010 `10.1103/PhysRevLett.104.184506`;
      van Kan–Alexakis 2019 `10.1017/jfm.2019.29`, `Q_3D ≈ 2.5`). -/
  splitOnsetGamma : ℝ
  hSplitOnsetGamma : splitOnsetGamma = 0
  /-- Thinning exponent `γ_2D^trans = 1/2` for transient/linear exact 2D-ization
      `H_2D^trans ∝ ℓ_f Re^(-1/2)` (Benavides–Alexakis 2017 `10.1017/jfm.2017.293`;
      Gallet–Doering 2015 `10.1017/jfm.2015.232`; van Kan–Alexakis 2019 `10.1017/jfm.2019.29`). -/
  transient2DGamma : ℝ
  hTransient2DGamma : transient2DGamma = 1 / 2
  /-- Thinning exponent `γ_2D^cond = 3/4` for steady-state condensate exact 2D-ization
      `H_2D^cond ≈ 10 η ∝ ℓ_f Re^(-3/4)` (van Kan–Alexakis 2019 `10.1017/jfm.2019.29`,
      `η / H_2D ≈ 0.09–0.10`; Musacchio–Boffetta 2017 `10.1063/1.4986001`). -/
  condensate2DGamma : ℝ
  hCondensate2DGamma : condensate2DGamma = 3 / 4
  /-- Small-`S` direct-flux exponent `2` in `ε_dir / ε ∝ (H / ℓ_f)^2`
      (Boffetta–De Lillo–Musacchio 2011 `10.1103/PhysRevE.83.066302`;
      Alexakis–Biferale 2018 `10.1016/j.physrep.2018.08.001` §4.2.2). -/
  splitFluxPower : ℝ
  hSplitFluxPower : splitFluxPower = 2
  /-- 2D direct-enstrophy-cascade scaling hypothesis (reused from `Unification.BoxForm`). -/
  twoDData : BoxForm.TwoDEnstrophyHypothesis
  /-- Isotropic 3D K41 record exponent `9/4`. -/
  threeDExp : ℝ
  hThreeDExp : threeDExp = 9 / 4
  /-- Verified Crossref DOI provenance. -/
  sources : String

/-- Canonical Part A thin-layer data witness from Crossref-verified primary sources. -/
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

/-- **Part A Rotating and Stratified Turbulence Record Data:**
    Records the critical Rossby/Froude/buoyancy-Reynolds scaling exponents verified from
    Alexakis & Biferale (2018), Deusebio et al. (2014), Seshasayanan & Alexakis (2018),
    Brethouwer et al. (2007), Lindborg (2006), and Sozza et al. (2015). -/
structure RotatingStratifiedData where
  /-- Rotating condensate onset Rossby number `Ro^*` is `Re`-independent (`γ = 0`;
      Seshasayanan–Alexakis 2018 `10.1017/jfm.2018.106`, `Ro_f^* ≈ 0.6`;
      Alexakis 2015 `10.1017/jfm.2015.82`, `Ro_f ≈ 0.4`). -/
  rotOnsetGamma : ℝ
  hRotOnsetGamma : rotOnsetGamma = 0
  /-- Rotating viscous-condensate threshold `Ro_visc ∝ Re^(-1/2)` (`Ro_λ ~ 1`,
      Seshasayanan–Alexakis 2018 `10.1017/jfm.2018.106` eq. (3.7)), at which the
      Zeman scale `ℓ_Ω = L Ro^(3/2)` meets `η = L Re^(-3/4)` (`γ_Zeman = 3/4`). -/
  rotViscRoGamma : ℝ
  hRotViscRoGamma : rotViscRoGamma = 1 / 2
  rotZemanAtViscGamma : ℝ
  hRotZemanAtViscGamma : rotZemanAtViscGamma = 3 / 4
  /-- Stratified buoyancy-Reynolds threshold `Re_b = Re Fr^2 ~ 1` (`Fr ~ Re^(-1/2)`,
      Brethouwer–Billant–Lindborg–Chomaz 2007 `10.1017/S0022112007006854`):
      pancake vertical scale `L_v / L_h ~ Fr ~ Re^(-1/2)` (`γ = 1/2`),
      Ozmidov scale `ℓ_O / L_h ~ Fr^(3/2) ~ Re^(-3/4)` (`γ = 3/4`). -/
  stratPancakeGamma : ℝ
  hStratPancakeGamma : stratPancakeGamma = 1 / 2
  stratOzmidovGamma : ℝ
  hStratOzmidovGamma : stratOzmidovGamma = 3 / 4
  /-- Pure stable stratification suppresses the 2D inverse cascade (`S_c ≃ Fr`,
      Sozza–Boffetta–Muratore-Ginanneschi–Musacchio 2015 `10.1063/1.4915074`),
      even though pancake records are geometrically flat (`L_v / L_h ≪ 1`). -/
  pureStratSuppressesInverse : Bool
  hPureStratSuppresses : pureStratSuppressesInverse = true
  /-- Verified Crossref DOI provenance. -/
  sources : String

/-- Canonical Part A rotating/stratified data witness from Crossref-verified primary sources. -/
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

/-! ## Section 5: Symbolic Comparison of `ω(1, 1, t)` Against Part A Record Data -/

section SymbolicComparison

/-- Constant-flux volumetric K41 mode-count exponent along `H / L = Re^(-γ)` (`L / η = Re^(3/4)`):
    `(L / η)² (H / η) = Re^(9/4 - γ) = Re^((3/4)(2 + t_log))`. -/
def volumetricModeExp (γ : ℝ) : ℝ :=
  (9 : ℝ) / 4 - γ

/-- Split-flux thin-layer resolved mode-count exponent along `H / L = Re^(-γ)` when
    `ε_dir / ε ∝ (H / L)^s` (`s = 2` from Part A `ThinLayerData.splitFluxPower`):
    `η_dir = L Re^(-3/4 + s γ / 4)`, so `(L / η_dir)² (H / η_dir) = Re^(9/4 - (1 + 3 s / 4) γ)`.
    At `s = 2`, this is `9/4 - (5/2) γ`, continuously connecting `9/4` (`γ = 0`) to
    Kraichnan's `1` (`γ = 1/2 = γ_2D^trans`). -/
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

/-- **Continuous interpolation of split-flux mode count between 3D K41 (`9/4`) and
    2D Kraichnan (`1`):** at `γ = 0` (`H = L`) it equals `9/4`, and at `γ = γ_2D^trans = 1/2`
    (`H = H_2D^trans = L Re^(-1/2)`) it lands **exactly** on `BoxForm.enstrophyCellExp d.twoDData 2 = 1`. -/
theorem splitFluxModeExp_endpoints (d : ThinLayerData) :
    splitFluxModeExp d d.splitOnsetGamma = d.threeDExp ∧
      splitFluxModeExp d d.transient2DGamma = BoxForm.enstrophyCellExp d.twoDData 2 := by
  rw [splitFluxModeExp_eq, splitFluxModeExp_eq, d.hSplitOnsetGamma, d.hThreeDExp,
    d.hTransient2DGamma, BoxForm.enstrophyCellExp_two]
  constructor <;> norm_num

/-- **Critical Height Comparison Theorem (Thin Layers):**
    Under the natural log-share map `t_log = log(H / η) / log(L / η)` with `L / η = Re^(3/4)`,
    OpenAI's dual threshold `t = 1/2` (`γ_log = 3/8`, i.e., `H = √(L η) = L Re^(-3/8)`)
    sits **strictly between** the measured/proved thin-layer transitions and matches **none**
    of them:
    - in thinning-exponent space: `0 = γ_3D < 3/8 < 1/2 = γ_2D^trans < 3/4 = γ_2D^cond`,
    - in log-share space: `0 = t(γ_2D^cond) < 1/3 = t(γ_2D^trans) < 1/2 = t(3/8) < 1 = t(γ_3D)`,
    with exact non-zero gaps `1/2`, `1/6`, and `1/2` respectively. -/
theorem logShare_threshold_strictly_between_measured_transitions (d : ThinLayerData) :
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

/-- **Plateau Mismatch with 2D Turbulence Records:**
    On the inactive two-legged plateau (`H ≤ √(L η)`, i.e. `t_log ≤ 1/2`),
    `recordExp logShareMap p = 2` strictly exceeds BOTH:
    - the 2D Kraichnan direct-enstrophy-cascade exponent `1` (by `1`), and
    - the naive 2D K41 slice exponent `3/2 = volumetricModeExp (3/4)` (by `1/2`). -/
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

/-- **Strict Four-Way Separation Across the Bidirectional Window (`0 < γ < 1/2`):**
    For every thinning exponent `γ ∈ (0, 1/2)` (between isotropic 3D `H = L` and transient
    2D-ization `H = H_2D^trans = L Re^(-1/2)`), the four exponents obey the strict chain:
    `1 < splitFluxModeExp d γ < volumetricModeExp γ < ω(1, 1, logShareOfGamma γ) < 9/4`.
    In particular, split-cascade flux diversion pulls the resolved 3D mode count strictly
    *below* the volumetric K41 line `(3/4)(2 + t)`, whereas OpenAI's `ω(1, 1, t)` lies
    strictly *above* it by the positive anisotropy surplus. -/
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

/-- **Rotating and Stratified Critical-Scale Comparison:**
    Across all three anisotropic turbulence classes (thin layers, rotating flows, and stably
    stratified flows), the physical viscous/2D-ization scales sit at `γ = 1/2` (`t = 1/3`:
    thin-layer `H_2D^trans`, rotating `Ro_visc`, stratified pancake `L_v` at `Re_b = 1`) and
    `γ = 3/4` (`t = 0`: thin-layer `H_2D^cond`, rotating Zeman `ℓ_Ω ~ η`, stratified Ozmidov
    `ℓ_O ~ η`), while the onset scales sit at `γ = 0` (`t = 1`: `H_3D`, `Ro^*`). None of
    these coincides with the log-share dual threshold `γ_log = 3/8` (`t = 1/2`). -/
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

/-- **Plain Summary Theorem (Isotropic Agreement vs. Off-Isotropic Separation):**
    For any `AspectParams` under `logShareMap` and verified `ThinLayerData`:
    1. *Agreement at isotropy (`H = L`):* `recordExp = 9/4 = d.threeDExp` and the anisotropy
       surplus vanishes.
    2. *Strict positive surplus off isotropy (`H < L`):* `recordExp` strictly exceeds the
       volumetric K41 benchmark `(3/4)(2 + t_log)`.
    3. *Threshold and plateau separation:* the `logShareMap` switch `H = √(L η)` (`γ = 3/8`)
       misses `H_3D` (`γ = 0`), `H_2D^trans` (`γ = 1/2`), and `H_2D^cond` (`γ = 3/4`), and its
       inactive plateau `2` strictly exceeds Kraichnan's 2D exponent `1`. -/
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
#print axioms Unification.AnisotropicRecord.logShare_threshold_strictly_between_measured_transitions
#print axioms Unification.AnisotropicRecord.plateau_mismatch_with_2D_records
#print axioms Unification.AnisotropicRecord.splitFlux_volumetric_omega_strict_chain
#print axioms Unification.AnisotropicRecord.rotating_stratified_critical_comparison
#print axioms Unification.AnisotropicRecord.isotropic_agreement_and_off_isotropic_separation
