import NeuroImaging.Echo
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# MRI Pulse Sequences: SPGR, Spin Echo, Inversion Recovery, and Contrast Regimes

Standard MRI signal equations derived directly from `NeuroImaging.Bloch` and
`NeuroImaging.Echo`:
* **Spoiled gradient echo (SPGR / FLASH):**
  `S_SPGR = M₀ sin α (1 - exp(-TR / T₁)) / (1 - exp(-TR / T₁) cos α) · exp(-TE / T₂*)`
  (`spgrSignal`, `spgrSignal_from_bloch`, `spgrSignal_maximised_at_ernst`, computable `spgrSignalQ`).
* **Spin echo (SE):**
  `S_SE = M₀ (1 - exp(-TR / T₁)) exp(-TE / T₂)` under ideal transverse spoiling and `M_z = 0`
  recovery start (`spinEchoSignal`, `spinEchoSignal_from_bloch`, computable `spinEchoSignalQ`),
  together with the exact finite-`TE` steady-state Bloch solution
  `M₀ (1 - 2 exp(-(TR - TE/2) / T₁) + exp(-TR / T₁)) exp(-TE / T₂)`
  (`spinEchoSignalExact`, `spinEchoSignalExact_from_bloch`).
* **Inversion recovery (IR) and tissue nulling:**
  `M_z(TI) = M₀ (1 - 2 exp(-TI / T₁))` derived from `rfPulseX π` + `freeRelaxation`
  (`inversionRecoveryMz`, `inversionRecovery_from_bloch`, computable `inversionRecoveryMzQ`),
  with unique null point `TI_null = T₁ ln 2` (`nullPointTI`, `inversionRecovery_null_point_iff`,
  `inversionRecovery_sign_around_null`).
* **Contrast weighting regimes (`T₁w`, `T₂w`, `PDw`):**
  exact monotonicity and limit theorems (`t1w_shorter_T1_brighter`, `t2w_longer_T2_brighter`,
  `pdw_higher_M0_brighter`, `pdw_long_TR_limit`).

## Whole–record ontology reading

* A pulse sequence interleaves reversible unitary rotations on the upstream spin whole
  (`rfPulseX`, `rfPulseY`) with irreversible `T₁`/`T₂` relaxation to steer which tissue parameter
  (`M₀`, `T₁`, or `T₂`) dominates the finite voxel record.
* Inversion recovery at `TI = T₁ ln 2` explicitly places a chosen tissue compartment into the
  zero-signal kernel of the readout (`inversion_nulling_in_record_kernel`), illustrating that
  every contrast image is a parameter-selected cut on the same underlying biological whole.

## Standard references

* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN 978-0-471-72085-0, Ch. 15, 18.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*,
  Academic Press / Elsevier (2004), ISBN 978-0-12-092861-3, Ch. 14–16.
-/

namespace NeuroImaging.Sequences

open Filter Topology
open Unification
open NeuroImaging.Ontology
open NeuroImaging.Spin
open NeuroImaging.Bloch
open NeuroImaging.Echo

/-! ## 1. Spoiled gradient echo (SPGR / FLASH) -/

/-- Spoiled gradient-echo (SPGR / FLASH) steady-state signal magnitude at echo time `TE`,
repetition time `TR`, flip angle `α`, and effective transverse relaxation time `T₂*`. -/
noncomputable def spgrSignal (p : BlochParams) (α TR TE T2star : ℝ) : ℝ :=
  spoiledSteadyTransverse p.M0 (Real.exp (-TR / p.T1)) α * Real.exp (-TE / T2star)

/-- Computable rational SPGR signal equation given `E₁ = exp(-TR/T₁)` and `E₂* = exp(-TE/T₂*)`. -/
def spgrSignalQ (M0 sinα cosα E1 E2star : ℚ) : ℚ :=
  spoiledSteadyTransverseQ M0 E1 sinα cosα * E2star

/-- **Bloch derivation of SPGR:**
Starting from the spoiled longitudinal steady state `(0, 0, M_z,ss)` (fixed point of one `TR`
cycle under ideal transverse spoiling), applying an `x`-axis RF pulse of flip angle `α` and
`T₂*` attenuation `exp(-TE / T₂*)` produces `-spgrSignal p α TR TE T2star` along the `y`-axis. -/
theorem spgrSignal_from_bloch (p : BlochParams) (α TR TE T2star : ℝ) :
    let MzSS := spoiledSteadyMz p.M0 (Real.exp (-TR / p.T1)) α
    let afterPulse := rfPulseX α (mkVec3 0 0 MzSS)
    afterPulse 1 * Real.exp (-TE / T2star) = -spgrSignal p α TR TE T2star := by
  simp only [rfPulseX, rotX, mkVec3_one, mkVec3_two, spgrSignal,
    spoiledSteadyTransverse, spoiledSteadyMz]
  ring

/-- **Ernst angle maximises SPGR signal:**
For `M₀ > 0` and `TR > 0`, `spgrSignal` at fixed `(TR, TE, T₂*)` attains its global maximum
over all flip angles `α : ℝ` at `α = ernstAngle (exp(-TR / T₁))`. -/
theorem spgrSignal_maximised_at_ernst (p : BlochParams) (hM0 : 0 < p.M0)
    {TR : ℝ} (hTR : 0 < TR) (TE T2star α : ℝ) :
    spgrSignal p α TR TE T2star ≤
      spgrSignal p (ernstAngle (Real.exp (-TR / p.T1))) TR TE T2star := by
  have hE1_pos : 0 < Real.exp (-TR / p.T1) := Real.exp_pos _
  have hE1_lt : Real.exp (-TR / p.T1) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hTR) p.hT1
  unfold spgrSignal
  exact mul_le_mul_of_nonneg_right
    (ernstAngle_maximises_spoiledSignal hM0 hE1_pos hE1_lt α) (Real.exp_pos _).le

/-! ## 2. Spin echo (SE) signal equation from Bloch + Hahn refocusing -/

/-- Textbook spin-echo signal magnitude `S = M₀ (1 - exp(-TR / T₁)) exp(-TE / T₂)`
(valid under complete transverse spoiling at `TR` and `TR ≫ TE`, or saturation recovery
from `M_z = 0` over `TR`). -/
noncomputable def spinEchoSignal (p : BlochParams) (TR TE : ℝ) : ℝ :=
  p.M0 * (1 - Real.exp (-TR / p.T1)) * Real.exp (-TE / p.T2)

/-- Computable rational spin-echo signal `M₀ (1 - E₁) E₂` for golden-vector verification. -/
def spinEchoSignalQ (M0 E1 E2 : ℚ) : ℚ :=
  M0 * (1 - E1) * E2

/-- **Textbook spin-echo derivation from Bloch + Hahn echo:**
Under saturation recovery from `M_z = 0` over `TR` (`freeRelaxation p 0 (0, 0, 0) TR`),
followed by a `90°_y` excitation (`rfPulseY (π/2)`) and a Hahn spin echo with `180°_x` at
`τ = TE / 2` across any finite static-offset ensemble `E`, the complex echo signal at `TE`
equals `(spinEchoSignal p TR TE : ℂ)`. -/
theorem spinEchoSignal_from_bloch {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (p : BlochParams) (TR TE : ℝ) :
    let mRecovered := freeRelaxation p 0 (mkVec3 0 0 0) TR
    let mExcited := rfPulseY (Real.pi / 2) mRecovered
    Echo.spinEchoSignal E p.T2 (TE / 2) (TE / 2) (transverseComplex mExcited) =
      (spinEchoSignal p TR TE : ℂ) := by
  dsimp only
  rw [spinEcho_refocuses_static_offsets]
  have h2 : 2 * (TE / 2) = TE := by ring
  rw [h2]
  simp only [freeRelaxation, rfPulseY, rotY, transverseComplex, mkVec3_zero, mkVec3_one,
    mkVec3_two, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_mul, add_zero, zero_add,
    zero_sub, neg_mul, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    spinEchoSignal]
  push_cast
  ring

/-- Exact finite-`TE` spin-echo steady-state signal accounting for `180°` longitudinal inversion
at `TE / 2` (Bernstein, King & Zhou 2004, Eq. 14.4; Brown et al. 2014):
`S_exact = M₀ (1 - 2 exp(-(TR - TE/2) / T₁) + exp(-TR / T₁)) exp(-TE / T₂)`. -/
noncomputable def spinEchoSignalExact (p : BlochParams) (TR TE : ℝ) : ℝ :=
  p.M0 * (1 - 2 * Real.exp (-(TR - TE / 2) / p.T1) + Real.exp (-TR / p.T1)) *
    Real.exp (-TE / p.T2)

/-- **Exact finite-`TE` Bloch derivation of spin echo:**
Starting immediately after the `90°` excitation (`M_z = 0`), free `T₁` recovery over `TE / 2`,
longitudinal inversion by the `180°_x` refocusing pulse (`M_z ↦ -M_z`), and free `T₁` recovery
over the remaining interval `TR - TE / 2` yields the exact pre-excitation longitudinal
magnetisation `M₀ (1 - 2 exp(-(TR - TE/2)/T₁) + exp(-TR/T₁))`; exciting with `90°_y` and
applying `Echo.spinEcho_refocuses_static_offsets` yields `spinEchoSignalExact p TR TE`. -/
theorem spinEchoSignalExact_from_bloch {ι : Type*} [Fintype ι] (E : SpinEnsemble ι)
    (p : BlochParams) (TR TE : ℝ) :
    let mHalf := freeRelaxation p 0 (mkVec3 0 0 0) (TE / 2)
    let mInv := rfPulseX Real.pi (mkVec3 0 0 (mHalf 2))
    let mEndTR := freeRelaxation p 0 mInv (TR - TE / 2)
    let mExcited := rfPulseY (Real.pi / 2) mEndTR
    Echo.spinEchoSignal E p.T2 (TE / 2) (TE / 2) (transverseComplex mExcited) =
      (spinEchoSignalExact p TR TE : ℂ) := by
  dsimp only
  rw [spinEcho_refocuses_static_offsets]
  have h2 : 2 * (TE / 2) = TE := by ring
  have hexp_combine :
      Real.exp (-(TE / 2) / p.T1) * Real.exp (-(TR - TE / 2) / p.T1) = Real.exp (-TR / p.T1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  simp only [freeRelaxation, rfPulseX_pi_inverts_z, rfPulseY, rotY, transverseComplex,
    mkVec3_zero, mkVec3_one, mkVec3_two, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_mul,
    Complex.star_def, map_add, map_mul, Complex.conj_ofReal, spinEchoSignalExact]
  have hreal :
      p.M0 + (-(p.M0 + -(p.M0 * Real.exp (-(TE / 2) / p.T1))) - p.M0) *
          Real.exp (-(TR - TE / 2) / p.T1) =
        p.M0 * (1 - 2 * Real.exp (-(TR - TE / 2) / p.T1) + Real.exp (-TR / p.T1)) := by
    calc
      p.M0 + (-(p.M0 + -(p.M0 * Real.exp (-(TE / 2) / p.T1))) - p.M0) *
          Real.exp (-(TR - TE / 2) / p.T1)
        = p.M0 - 2 * p.M0 * Real.exp (-(TR - TE / 2) / p.T1) +
            p.M0 * (Real.exp (-(TE / 2) / p.T1) * Real.exp (-(TR - TE / 2) / p.T1)) := by ring
      _ = p.M0 - 2 * p.M0 * Real.exp (-(TR - TE / 2) / p.T1) +
            p.M0 * Real.exp (-TR / p.T1) := by rw [hexp_combine]
      _ = p.M0 * (1 - 2 * Real.exp (-(TR - TE / 2) / p.T1) + Real.exp (-TR / p.T1)) := by ring
  rw [hreal]
  push_cast
  ring

/-! ## 3. Inversion recovery (IR) and tissue null point `TI = T₁ ln 2` -/

/-- Inversion-recovery longitudinal magnetisation at inversion time `TI` after full equilibrium
inversion (`TR ≫ T₁`): `M_z(TI) = M₀ (1 - 2 exp(-TI / T₁))`. -/
noncomputable def inversionRecoveryMz (p : BlochParams) (TI : ℝ) : ℝ :=
  p.M0 * (1 - 2 * Real.exp (-TI / p.T1))

/-- Computable rational inversion-recovery longitudinal magnetisation `M₀ (1 - 2 E_TI)`. -/
def inversionRecoveryMzQ (M0 ETI : ℚ) : ℚ :=
  M0 * (1 - 2 * ETI)

/-- **Bloch derivation of inversion recovery:**
Applying a `180°_x` inversion pulse to thermal equilibrium `(0, 0, M₀)` followed by free
relaxation over `TI` produces longitudinal magnetisation `inversionRecoveryMz p TI`. -/
theorem inversionRecovery_from_bloch (p : BlochParams) (TI : ℝ) :
    (freeRelaxation p 0 (rfPulseX Real.pi (mkVec3 0 0 p.M0)) TI) 2 =
      inversionRecoveryMz p TI := by
  rw [rfPulseX_pi_inverts_z]
  simp only [freeRelaxation, mkVec3_two, inversionRecoveryMz]
  ring

/-- The inversion-recovery null time `TI_null = T₁ ln 2`. -/
noncomputable def nullPointTI (T1 : ℝ) : ℝ := T1 * Real.log 2

/-- **Inversion-recovery null-point theorem:**
For any tissue with `M₀ ≠ 0`, `M_z(TI) = 0` if and only if `TI = T₁ ln 2`. -/
theorem inversionRecovery_null_point_iff (p : BlochParams) (hM0 : p.M0 ≠ 0) (TI : ℝ) :
    inversionRecoveryMz p TI = 0 ↔ TI = nullPointTI p.T1 := by
  unfold inversionRecoveryMz nullPointTI
  have hT1_ne : p.T1 ≠ 0 := p.hT1.ne'
  constructor
  · intro h
    have h1 : 1 - 2 * Real.exp (-TI / p.T1) = 0 := (mul_eq_zero.mp h).resolve_left hM0
    have hexp : Real.exp (-TI / p.T1) = 1 / 2 := by linarith
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
    have hmul : -TI = -Real.log 2 * p.T1 := by
      rw [div_eq_iff hT1_ne] at hlog
      exact hlog
    linarith
  · intro hTI
    rw [hTI]
    have hdiv : -(p.T1 * Real.log 2) / p.T1 = -Real.log 2 := by
      field_simp [hT1_ne]
    rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring

/-- **Sign inversion around the null point:**
For `M₀ > 0`, `M_z(TI) < 0` before `TI_null = T₁ ln 2` and `M_z(TI) > 0` after `TI_null`. -/
theorem inversionRecovery_sign_around_null (p : BlochParams) (hM0 : 0 < p.M0) (TI : ℝ) :
    (TI < nullPointTI p.T1 → inversionRecoveryMz p TI < 0) ∧
    (nullPointTI p.T1 < TI → 0 < inversionRecoveryMz p TI) := by
  unfold inversionRecoveryMz nullPointTI
  have hT1 : 0 < p.T1 := p.hT1
  constructor
  · intro hlt
    have hdiv : -Real.log 2 < -TI / p.T1 := by
      rw [lt_div_iff₀ hT1]
      linarith
    have hexp : (2 : ℝ)⁻¹ < Real.exp (-TI / p.T1) := by
      have h := Real.exp_lt_exp.mpr hdiv
      rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    have hneg : 1 - 2 * Real.exp (-TI / p.T1) < 0 := by linarith
    exact mul_neg_of_pos_of_neg hM0 hneg
  · intro hgt
    have hdiv : -TI / p.T1 < -Real.log 2 := by
      rw [div_lt_iff₀ hT1]
      linarith
    have hexp : Real.exp (-TI / p.T1) < (2 : ℝ)⁻¹ := by
      have h := Real.exp_lt_exp.mpr hdiv
      rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    have hpos : 0 < 1 - 2 * Real.exp (-TI / p.T1) := by linarith
    exact mul_pos hM0 hpos

/-! ## 4. Contrast weighting regimes (`T₁w`, `T₂w`, `PDw`) -/

/-- Canonical MRI contrast-weighting parameter regimes. -/
inductive ContrastRegime : Type
  | T1Weighted
  | T2Weighted
  | PDWeighted
  | InversionNulling
  deriving DecidableEq, Repr

/-- **`T₁`-weighted contrast (`T₁w`):**
With equal equilibrium magnetisation `M₀ > 0` and equal `T₂`, at any finite `TR > 0` the
tissue with shorter `T₁` (`p₁.T1 < p₂.T1`) produces strictly brighter spin-echo signal. -/
theorem t1w_shorter_T1_brighter {p₁ p₂ : BlochParams}
    (hM0 : p₁.M0 = p₂.M0) (hM0_pos : 0 < p₁.M0) (hT2 : p₁.T2 = p₂.T2)
    (hT1 : p₁.T1 < p₂.T1) {TR : ℝ} (hTR : 0 < TR) (TE : ℝ) :
    spinEchoSignal p₂ TR TE < spinEchoSignal p₁ TR TE := by
  unfold spinEchoSignal
  rw [← hM0, ← hT2]
  have hdiv : -TR / p₁.T1 < -TR / p₂.T1 := by
    have hpos : TR / p₂.T1 < TR / p₁.T1 := div_lt_div_of_pos_left hTR p₁.hT1 hT1
    rw [neg_div, neg_div]
    linarith
  have hexp : Real.exp (-TR / p₁.T1) < Real.exp (-TR / p₂.T1) := Real.exp_lt_exp.mpr hdiv
  have h1 : 1 - Real.exp (-TR / p₂.T1) < 1 - Real.exp (-TR / p₁.T1) := by linarith
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hM0_pos) (Real.exp_pos _)

/-- **`T₂`-weighted contrast (`T₂w`):**
With equal equilibrium magnetisation `M₀ > 0` and equal `T₁`, at any `TR > 0` and `TE > 0`,
the tissue with longer `T₂` (`p₁.T2 < p₂.T2`) produces strictly brighter spin-echo signal. -/
theorem t2w_longer_T2_brighter {p₁ p₂ : BlochParams}
    (hM0 : p₁.M0 = p₂.M0) (hM0_pos : 0 < p₁.M0) (hT1 : p₁.T1 = p₂.T1)
    (hT2 : p₁.T2 < p₂.T2) {TR TE : ℝ} (hTR : 0 < TR) (hTE : 0 < TE) :
    spinEchoSignal p₁ TR TE < spinEchoSignal p₂ TR TE := by
  unfold spinEchoSignal
  rw [← hM0, ← hT1]
  have hE1_lt : Real.exp (-TR / p₁.T1) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hTR) p₁.hT1
  have hcoeff : 0 < p₁.M0 * (1 - Real.exp (-TR / p₁.T1)) :=
    mul_pos hM0_pos (by linarith)
  have hdiv : -TE / p₁.T2 < -TE / p₂.T2 := by
    have hpos : TE / p₂.T2 < TE / p₁.T2 := div_lt_div_of_pos_left hTE p₁.hT2 hT2
    rw [neg_div, neg_div]
    linarith
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hdiv) hcoeff

/-- **Proton-density weighting (`PDw`, tissue comparison):**
With equal relaxation times `T₁, T₂` and `TR > 0`, higher equilibrium magnetisation (proton
density) `p₁.M0 < p₂.M0` yields strictly brighter spin-echo signal. -/
theorem pdw_higher_M0_brighter {p₁ p₂ : BlochParams}
    (hT1 : p₁.T1 = p₂.T1) (hT2 : p₁.T2 = p₂.T2) (hM0 : p₁.M0 < p₂.M0)
    {TR : ℝ} (hTR : 0 < TR) (TE : ℝ) :
    spinEchoSignal p₁ TR TE < spinEchoSignal p₂ TR TE := by
  unfold spinEchoSignal
  rw [← hT1, ← hT2]
  have hE1_lt : Real.exp (-TR / p₁.T1) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hTR) p₁.hT1
  have hfactor : 0 < (1 - Real.exp (-TR / p₁.T1)) * Real.exp (-TE / p₁.T2) :=
    mul_pos (by linarith) (Real.exp_pos _)
  have h1 : p₁.M0 * (1 - Real.exp (-TR / p₁.T1)) * Real.exp (-TE / p₁.T2) =
      p₁.M0 * ((1 - Real.exp (-TR / p₁.T1)) * Real.exp (-TE / p₁.T2)) := by ring
  have h2 : p₂.M0 * (1 - Real.exp (-TR / p₁.T1)) * Real.exp (-TE / p₁.T2) =
      p₂.M0 * ((1 - Real.exp (-TR / p₁.T1)) * Real.exp (-TE / p₁.T2)) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right hM0 hfactor

/-- **Proton-density asymptotic regime (`TR → ∞`, `TE = 0`):**
As `TR → +∞` with `TE = 0`, the spin-echo signal converges to pure proton density `M₀`. -/
theorem pdw_long_TR_limit (p : BlochParams) :
    Tendsto (fun TR : ℝ => spinEchoSignal p TR 0) atTop (𝓝 p.M0) := by
  have hneg : Tendsto (fun TR : ℝ => -TR / p.T1) atTop atBot := by
    have h1 : Tendsto (fun TR : ℝ => TR / p.T1) atTop atTop :=
      Tendsto.atTop_div_const p.hT1 tendsto_id
    have h2 : Tendsto (fun TR : ℝ => -(TR / p.T1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    refine h2.congr fun TR => by ring
  have hexp : Tendsto (fun TR : ℝ => Real.exp (-TR / p.T1)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsub : Tendsto (fun TR : ℝ => p.M0 * (1 - Real.exp (-TR / p.T1)) * 1) atTop
      (𝓝 (p.M0 * (1 - 0) * 1)) :=
    ((tendsto_const_nhds.sub hexp).const_mul p.M0).mul_const 1
  simpa [spinEchoSignal] using hsub

/-! ## 5. Ontology reading: tissue nulling as placing a compartment in the record kernel -/

/-- **Ontology reading (inversion nulling as a selective cut):**
At `TI = T₁ ln 2`, the tissue compartment `p` has zero longitudinal magnetisation after
inversion recovery, placing it in the zero-signal kernel of the readout while any compartment
with `T₁' ≠ T₁` and `M₀' ≠ 0` remains nonzero. -/
theorem inversion_nulling_in_record_kernel (p q : BlochParams)
    (hpM0 : p.M0 ≠ 0) (hqM0 : q.M0 ≠ 0) (hne : p.T1 ≠ q.T1) :
    inversionRecoveryMz p (nullPointTI p.T1) = 0 ∧
    inversionRecoveryMz q (nullPointTI p.T1) ≠ 0 := by
  refine ⟨(inversionRecovery_null_point_iff p hpM0 (nullPointTI p.T1)).mpr rfl, ?_⟩
  intro hq0
  have heq := (inversionRecovery_null_point_iff q hqM0 (nullPointTI p.T1)).mp hq0
  unfold nullPointTI at heq
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  exact hne (mul_right_cancel₀ hlog_ne heq)

end NeuroImaging.Sequences

#print axioms NeuroImaging.Sequences.spgrSignal_from_bloch
#print axioms NeuroImaging.Sequences.spgrSignal_maximised_at_ernst
#print axioms NeuroImaging.Sequences.spinEchoSignal_from_bloch
#print axioms NeuroImaging.Sequences.spinEchoSignalExact_from_bloch
#print axioms NeuroImaging.Sequences.inversionRecovery_from_bloch
#print axioms NeuroImaging.Sequences.inversionRecovery_null_point_iff
#print axioms NeuroImaging.Sequences.inversionRecovery_sign_around_null
#print axioms NeuroImaging.Sequences.t1w_shorter_T1_brighter
#print axioms NeuroImaging.Sequences.t2w_longer_T2_brighter
#print axioms NeuroImaging.Sequences.pdw_higher_M0_brighter
#print axioms NeuroImaging.Sequences.pdw_long_TR_limit
#print axioms NeuroImaging.Sequences.inversion_nulling_in_record_kernel
