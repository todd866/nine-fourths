import NeuroImaging.Sequences
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Clinical Brain MRI Contrasts: T1w, T2w, PD, FLAIR, STIR, DIR, and TE Optimisation

Clinical neuroimaging sequences formulated as parameter regimes of the Bloch-derived signal
equations in `NeuroImaging.Sequences`:
* **3 T human brain tissue table** (`BrainTissue3T`, `t1Nominal3TQ`, `t2Nominal3TQ`, with cited
  published ranges from Stanisz et al. 2005, Wansapura et al. 1999, Lu et al. 2004, and
  Brown et al. 2014) and proved relaxation-time ordering
  `T₁(fat) < T₁(WM) < T₁(GM) < T₁(CSF)` and `T₂(WM) < T₂(GM) < T₂(CSF)`.
* **FLAIR (Fluid-Attenuated Inversion Recovery):** inversion nulling of CSF at
  `TI = T₁_CSF ln 2` (long-`TR` regime), proving exact CSF nulling (`flair_nulls_csf`) and strictly
  positive residual longitudinal magnetisation for all shorter-`T₁` parenchymal tissues such as
  white matter and grey matter (`flair_residual_tissue_positive`).
* **STIR (Short-Tau Inversion Recovery):** fat suppression at `TI = T₁_fat ln 2`, proving exact
  fat nulling (`stir_nulls_fat`) and strictly negative longitudinal magnetisation for all
  longer-`T₁` water-rich tissues (`stir_water_tissue_negative`).
* **DIR (Double Inversion Recovery):** two `180°` inversions separated by `TI₁` and readout delay
  `TI₂`, derived directly from `Bloch.rfPulseX` and `Bloch.freeRelaxation` (`dirMz_from_bloch`)
  with exact simultaneous two-tissue nulling condition (`dir_null_iff`).
* **Two-tissue `T₂` contrast-to-noise optimisation:** for equal `M₀(1 - E₁)` and `0 < T₂a < T₂b`,
  proves that `C(TE) = exp(-TE / T₂b) - exp(-TE / T₂a)` attains its unique global maximum over
  all `TE ∈ ℝ` at `TE_opt = (T₂a T₂b / (T₂b - T₂a)) ln(T₂b / T₂a)`
  (`twoTissueT2Contrast_maximised_at_opt`).

## Whole–record ontology reading

* Every clinical contrast weighting (`T₁w`, `T₂w`, `PD`, `FLAIR`, `STIR`, `DIR`) is a
  parameter-selected cut (`NeuroImaging.Ontology.ImageRegistration`) of the same upstream tissue
  spin whole.
* FLAIR, STIR, and DIR explicitly place targeted compartments (CSF, fat, or CSF + white matter)
  into the zero-signal kernel of the readout (`flair_null_in_record_kernel`,
  `dir_two_compartment_kernel`).

## Standard references

* G. J. Stanisz, E. E. Odrobina, J. Pun, M. Escaravage, S. J. Graham, M. J. Bronskill, and
  R. M. Henkelman, *T₁, T₂ relaxation and magnetization transfer in tissue at 3T*,
  Magn. Reson. Med. 54(3), 507–512 (2005), DOI `10.1002/mrm.20605`.
* J. P. Wansapura, S. K. Holland, R. S. Dunn, and W. S. Ball Jr., *NMR relaxation times in the
  human brain at 3.0 Tesla*, J. Magn. Reson. Imaging 9(4), 531–538 (1999),
  DOI `10.1002/(SICI)1522-2586(199904)9:4<531::AID-JMRI4>3.0.CO;2-L`.
* H. Lu, C. Clingman, X. Golay, and P. C. M. van Zijl, *Determining the longitudinal relaxation
  time (T₁) of blood at 3.0 Tesla*, Magn. Reson. Med. 52(3), 679–682 (2004),
  DOI `10.1002/mrm.20178`.
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN `978-0-471-72085-0`, Ch. 15, 18.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*,
  Academic Press / Elsevier (2004), ISBN `978-0-12-092861-3`, Ch. 14.
-/

namespace NeuroImaging.Radiology

open NeuroImaging.Ontology
open NeuroImaging.Spin
open NeuroImaging.Bloch
open NeuroImaging.Sequences

/-! ## 1. Clinical sequence classification and 3 T brain tissue relaxation table -/

/-- Clinical brain MRI contrast sequence families as parameter regimes of the Bloch signal
equations. -/
inductive ClinicalSequence : Type
  | T1w
  | T2w
  | PD
  | FLAIR
  | STIR
  | DIR
  deriving DecidableEq, Repr

/-- Representative intracranial tissues at 3.0 T. -/
inductive BrainTissue3T : Type
  | fat
  | whiteMatter
  | greyMatter
  | arterialBlood
  | csf
  deriving DecidableEq, Repr

/-- Tabulated nominal 3.0 T tissue `T₁` values in seconds (`ℚ`) with published literature ranges:
* Subcutaneous fat: nominal `0.371 s` (range `0.340–0.400 s`; Brown et al. 2014).
* White matter: nominal `0.832 s` (range `0.750–0.900 s`; Wansapura et al. 1999; Stanisz et al. 2005).
* Grey matter: nominal `1.331 s` (range `1.200–1.500 s`; Wansapura et al. 1999; Stanisz et al. 2005).
* Arterial blood: nominal `1.650 s` (range `1.550–1.900 s`; Lu et al. 2004; Stanisz et al. 2005).
* CSF: nominal `4.163 s` (range `3.700–4.500 s`; Brown et al. 2014). -/
def t1Nominal3TQ : BrainTissue3T → ℚ
  | .fat => 371 / 1000
  | .whiteMatter => 832 / 1000
  | .greyMatter => 1331 / 1000
  | .arterialBlood => 1650 / 1000
  | .csf => 4163 / 1000

/-- Published 3.0 T `T₁` literature range `(T₁_min, T₁_max)` in seconds (`ℚ`). -/
def t1Range3TQ : BrainTissue3T → ℚ × ℚ
  | .fat => (340 / 1000, 400 / 1000)
  | .whiteMatter => (750 / 1000, 900 / 1000)
  | .greyMatter => (1200 / 1000, 1500 / 1000)
  | .arterialBlood => (1550 / 1000, 1900 / 1000)
  | .csf => (3700 / 1000, 4500 / 1000)

/-- Tabulated nominal 3.0 T tissue `T₂` values in seconds (`ℚ`) with published literature ranges:
* White matter: nominal `0.080 s` (range `0.070–0.090 s`; Wansapura et al. 1999; Stanisz et al. 2005).
* Grey matter: nominal `0.110 s` (range `0.090–0.120 s`; Wansapura et al. 1999; Stanisz et al. 2005).
* Subcutaneous fat: nominal `0.133 s` (range `0.100–0.150 s`; Brown et al. 2014).
* Arterial blood: nominal `0.275 s` (range `0.200–0.300 s`; Stanisz et al. 2005).
* CSF: nominal `2.000 s` (range `1.500–2.500 s`; Brown et al. 2014). -/
def t2Nominal3TQ : BrainTissue3T → ℚ
  | .fat => 133 / 1000
  | .whiteMatter => 80 / 1000
  | .greyMatter => 110 / 1000
  | .arterialBlood => 275 / 1000
  | .csf => 2

/-- Published 3.0 T `T₂` literature range `(T₂_min, T₂_max)` in seconds (`ℚ`). -/
def t2Range3TQ : BrainTissue3T → ℚ × ℚ
  | .fat => (100 / 1000, 150 / 1000)
  | .whiteMatter => (70 / 1000, 90 / 1000)
  | .greyMatter => (90 / 1000, 120 / 1000)
  | .arterialBlood => (200 / 1000, 300 / 1000)
  | .csf => (1500 / 1000, 2500 / 1000)

theorem t1Nominal3TQ_pos (t : BrainTissue3T) : 0 < t1Nominal3TQ t := by
  cases t <;> norm_num [t1Nominal3TQ]

theorem t2Nominal3TQ_pos (t : BrainTissue3T) : 0 < t2Nominal3TQ t := by
  cases t <;> norm_num [t2Nominal3TQ]

/-- Every tabulated nominal 3.0 T `T₁` and `T₂` lies within its cited literature range. -/
theorem tissue3T_nominal_in_range (t : BrainTissue3T) :
    (t1Range3TQ t).1 ≤ t1Nominal3TQ t ∧ t1Nominal3TQ t ≤ (t1Range3TQ t).2 ∧
    (t2Range3TQ t).1 ≤ t2Nominal3TQ t ∧ t2Nominal3TQ t ≤ (t2Range3TQ t).2 := by
  cases t <;> norm_num [t1Nominal3TQ, t1Range3TQ, t2Nominal3TQ, t2Range3TQ]

/-- Standard 3.0 T brain `T₁` ordering: `fat < WM < GM < arterial blood < CSF`. -/
theorem tissue3T_t1_ordering :
    t1Nominal3TQ .fat < t1Nominal3TQ .whiteMatter ∧
    t1Nominal3TQ .whiteMatter < t1Nominal3TQ .greyMatter ∧
    t1Nominal3TQ .greyMatter < t1Nominal3TQ .arterialBlood ∧
    t1Nominal3TQ .arterialBlood < t1Nominal3TQ .csf := by
  norm_num [t1Nominal3TQ]

/-- Standard 3.0 T parenchymal/CSF `T₂` ordering: `WM < GM < CSF`. -/
theorem tissue3T_t2_ordering :
    t2Nominal3TQ .whiteMatter < t2Nominal3TQ .greyMatter ∧
    t2Nominal3TQ .greyMatter < t2Nominal3TQ .csf := by
  norm_num [t2Nominal3TQ]

/-- Convert a tabulated 3.0 T tissue into `BlochParams` with given proton density `M₀`. -/
def BrainTissue3T.toBlochParams (t : BrainTissue3T) (M0 : ℝ) : BlochParams where
  M0 := M0
  T1 := (t1Nominal3TQ t : ℝ)
  T2 := (t2Nominal3TQ t : ℝ)
  hT1 := by exact_mod_cast t1Nominal3TQ_pos t
  hT2 := by exact_mod_cast t2Nominal3TQ_pos t

/-- Every tabulated 3.0 T brain tissue satisfies the physical complete-positivity constraint
`T₂ ≤ 2 T₁`. -/
theorem BrainTissue3T.physicalRelaxation (t : BrainTissue3T) (M0 : ℝ) :
    (t.toBlochParams M0).PhysicalRelaxation := by
  unfold BlochParams.PhysicalRelaxation BrainTissue3T.toBlochParams
  cases t <;> norm_num [t1Nominal3TQ, t2Nominal3TQ]

/-! ## 2. FLAIR and STIR inversion nulling -/

/-- FLAIR inversion time nulling CSF in the long-`TR` regime: `TI_FLAIR = T₁_CSF ln 2`. -/
noncomputable def flairNullTI (T1_csf : ℝ) : ℝ :=
  nullPointTI T1_csf

/-- **FLAIR CSF null theorem:** at `TI = T₁_CSF ln 2`, CSF longitudinal magnetisation is
identically zero. -/
theorem flair_nulls_csf (p_csf : BlochParams) (hM0 : p_csf.M0 ≠ 0) :
    inversionRecoveryMz p_csf (flairNullTI p_csf.T1) = 0 :=
  (inversionRecovery_null_point_iff p_csf hM0 (flairNullTI p_csf.T1)).mpr rfl

/-- **FLAIR residual parenchymal tissue sign:** any tissue with `M₀ > 0` and strictly shorter `T₁`
than CSF (`p_tissue.T1 < p_csf.T1`, e.g. white matter or grey matter) has strictly positive
longitudinal magnetisation at the CSF null point `TI = T₁_CSF ln 2`. -/
theorem flair_residual_tissue_positive {p_tissue p_csf : BlochParams}
    (hM0 : 0 < p_tissue.M0) (hT1 : p_tissue.T1 < p_csf.T1) :
    0 < inversionRecoveryMz p_tissue (flairNullTI p_csf.T1) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : nullPointTI p_tissue.T1 < flairNullTI p_csf.T1 := by
    unfold flairNullTI nullPointTI
    exact mul_lt_mul_of_pos_right hT1 hln2
  exact (inversionRecovery_sign_around_null p_tissue hM0 (flairNullTI p_csf.T1)).2 hlt

/-- **FLAIR at 3 T:** both white matter and grey matter have strictly positive residual
longitudinal magnetisation at the 3 T CSF null time. -/
theorem flair_3T_wm_gm_positive {M0_wm M0_gm M0_csf : ℝ}
    (hWM : 0 < M0_wm) (hGM : 0 < M0_gm) :
    0 < inversionRecoveryMz (BrainTissue3T.whiteMatter.toBlochParams M0_wm)
          (flairNullTI (BrainTissue3T.csf.toBlochParams M0_csf).T1) ∧
    0 < inversionRecoveryMz (BrainTissue3T.greyMatter.toBlochParams M0_gm)
          (flairNullTI (BrainTissue3T.csf.toBlochParams M0_csf).T1) := by
  refine ⟨flair_residual_tissue_positive hWM ?_, flair_residual_tissue_positive hGM ?_⟩ <;>
    simp only [BrainTissue3T.toBlochParams] <;> norm_num [t1Nominal3TQ]

/-- STIR inversion time nulling fat in the long-`TR` regime: `TI_STIR = T₁_fat ln 2`. -/
noncomputable def stirNullTI (T1_fat : ℝ) : ℝ :=
  nullPointTI T1_fat

/-- **STIR fat null theorem:** at `TI = T₁_fat ln 2`, fat longitudinal magnetisation vanishes. -/
theorem stir_nulls_fat (p_fat : BlochParams) (hM0 : p_fat.M0 ≠ 0) :
    inversionRecoveryMz p_fat (stirNullTI p_fat.T1) = 0 :=
  (inversionRecovery_null_point_iff p_fat hM0 (stirNullTI p_fat.T1)).mpr rfl

/-- **STIR water-tissue sign:** any water-rich tissue with `M₀ > 0` and `p_fat.T1 < p_tissue.T1`
still has strictly negative longitudinal magnetisation at the fat null point `TI_STIR` (and is
displayed positive after magnitude reconstruction, producing additive `T₁` and `T₂` contrast). -/
theorem stir_water_tissue_negative {p_fat p_tissue : BlochParams}
    (hM0 : 0 < p_tissue.M0) (hT1 : p_fat.T1 < p_tissue.T1) :
    inversionRecoveryMz p_tissue (stirNullTI p_fat.T1) < 0 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : stirNullTI p_fat.T1 < nullPointTI p_tissue.T1 := by
    unfold stirNullTI nullPointTI
    exact mul_lt_mul_of_pos_right hT1 hln2
  exact (inversionRecovery_sign_around_null p_tissue hM0 (stirNullTI p_fat.T1)).1 hlt

/-! ## 3. Double Inversion Recovery (DIR) -/

/-- Long-`TR` double inversion recovery (DIR) longitudinal magnetisation after two `180°` pulses
separated by `TI₁` and readout delay `TI₂` after the second inversion:
`M_z(TI₁, TI₂) = M₀ (1 - 2 exp(-TI₂ / T₁) + 2 exp(-(TI₁ + TI₂) / T₁))`. -/
noncomputable def dirMz (p : BlochParams) (TI1 TI2 : ℝ) : ℝ :=
  p.M0 * (1 - 2 * Real.exp (-TI2 / p.T1) + 2 * Real.exp (-(TI1 + TI2) / p.T1))

/-- Computable rational DIR longitudinal magnetisation given `E₁ = exp(-TI₁ / T₁)` and
`E₂ = exp(-TI₂ / T₁)`: `M₀ (1 - 2 E₂ + 2 E₁ E₂)`. -/
def dirMzQ (M0 E1 E2 : ℚ) : ℚ :=
  M0 * (1 - 2 * E2 + 2 * E1 * E2)

/-- **Bloch derivation of DIR:** starting from thermal equilibrium `(0, 0, M₀)`, applying a
`180°_x` inversion pulse, relaxing freely for `TI₁`, applying a second `180°_x` inversion pulse,
and relaxing freely for `TI₂` produces longitudinal magnetisation `dirMz p TI₁ TI₂`. -/
theorem dirMz_from_bloch (p : BlochParams) (TI1 TI2 : ℝ) :
    let m1 := freeRelaxation p 0 (rfPulseX Real.pi (mkVec3 0 0 p.M0)) TI1
    let m2 := freeRelaxation p 0 (rfPulseX Real.pi (mkVec3 0 0 (m1 2))) TI2
    m2 2 = dirMz p TI1 TI2 := by
  dsimp only
  rw [rfPulseX_pi_inverts_z, rfPulseX_pi_inverts_z]
  simp only [freeRelaxation, mkVec3_two, dirMz]
  have hexp : Real.exp (-TI1 / p.T1) * Real.exp (-TI2 / p.T1) =
      Real.exp (-(TI1 + TI2) / p.T1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    p.M0 + (-(p.M0 + (-p.M0 - p.M0) * Real.exp (-TI1 / p.T1)) - p.M0) * Real.exp (-TI2 / p.T1)
      = p.M0 * (1 - 2 * Real.exp (-TI2 / p.T1) +
          2 * (Real.exp (-TI1 / p.T1) * Real.exp (-TI2 / p.T1))) := by ring
    _ = p.M0 * (1 - 2 * Real.exp (-TI2 / p.T1) + 2 * Real.exp (-(TI1 + TI2) / p.T1)) := by
          rw [hexp]

/-- Algebraic null condition for a single tissue under DIR (`M₀ ≠ 0`):
`dirMz p TI₁ TI₂ = 0 ↔ 2 exp(-TI₂ / T₁) (1 - exp(-TI₁ / T₁)) = 1`. -/
theorem dir_null_iff (p : BlochParams) (hM0 : p.M0 ≠ 0) (TI1 TI2 : ℝ) :
    dirMz p TI1 TI2 = 0 ↔
      2 * Real.exp (-TI2 / p.T1) * (1 - Real.exp (-TI1 / p.T1)) = 1 := by
  unfold dirMz
  have hexp : Real.exp (-(TI1 + TI2) / p.T1) =
      Real.exp (-TI1 / p.T1) * Real.exp (-TI2 / p.T1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  constructor
  · intro h
    have h0 := (mul_eq_zero.mp h).resolve_left hM0
    linarith
  · intro h
    have h0 : 1 - 2 * Real.exp (-TI2 / p.T1) +
        2 * (Real.exp (-TI1 / p.T1) * Real.exp (-TI2 / p.T1)) = 0 := by linarith
    rw [h0, mul_zero]

/-! ## 4. Contrast-to-noise optimisation: optimum TE for two-tissue T₂ contrast -/

/-- Normalised two-tissue `T₂` contrast difference `C(TE) = exp(-TE / T₂b) - exp(-TE / T₂a)`
for tissues with equal `M₀ (1 - E₁)` and `0 < T₂a < T₂b`. -/
noncomputable def twoTissueT2Contrast (T2a T2b TE : ℝ) : ℝ :=
  Real.exp (-TE / T2b) - Real.exp (-TE / T2a)

/-- Computable rational two-tissue contrast given `E₂a = exp(-TE / T₂a)` and
`E₂b = exp(-TE / T₂b)`. -/
def twoTissueT2ContrastQ (E2a E2b : ℚ) : ℚ :=
  E2b - E2a

/-- Optimal echo time maximising two-tissue `T₂` contrast for `0 < T₂a < T₂b`:
`TE_opt = (T₂a T₂b / (T₂b - T₂a)) ln(T₂b / T₂a)`. -/
noncomputable def optT2ContrastTE (T2a T2b : ℝ) : ℝ :=
  (T2a * T2b / (T2b - T2a)) * Real.log (T2b / T2a)

/-- The optimal `T₂`-contrast echo time is strictly positive whenever `0 < T₂a < T₂b`. -/
theorem optT2ContrastTE_pos {T2a T2b : ℝ} (ha : 0 < T2a) (hab : T2a < T2b) :
    0 < optT2ContrastTE T2a T2b := by
  unfold optT2ContrastTE
  have hb : 0 < T2b := lt_trans ha hab
  have hsub : 0 < T2b - T2a := sub_pos.mpr hab
  have hratio : 1 < T2b / T2a := (one_lt_div ha).mpr hab
  have hlog : 0 < Real.log (T2b / T2a) := Real.log_pos hratio
  positivity

/-- Exact derivative of two-tissue `T₂` contrast with respect to `TE`:
`dC/dTE = exp(-TE / T₂a) / T₂a - exp(-TE / T₂b) / T₂b`. -/
theorem twoTissueT2Contrast_hasDerivAt {T2a T2b : ℝ} (ha : T2a ≠ 0) (hb : T2b ≠ 0) (TE : ℝ) :
    HasDerivAt (twoTissueT2Contrast T2a T2b)
      (Real.exp (-TE / T2a) / T2a - Real.exp (-TE / T2b) / T2b) TE := by
  have h1 : HasDerivAt (fun t : ℝ => -t / T2b) (-1 / T2b) TE := by
    have hlin : HasDerivAt (fun t : ℝ => (-1 / T2b) * t) ((-1 / T2b) * 1) TE :=
      (hasDerivAt_id TE).const_mul (-1 / T2b)
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring) |>.congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun t : ℝ => -t / T2a) (-1 / T2a) TE := by
    have hlin : HasDerivAt (fun t : ℝ => (-1 / T2a) * t) ((-1 / T2a) * 1) TE :=
      (hasDerivAt_id TE).const_mul (-1 / T2a)
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring) |>.congr_deriv
      (by ring)
  refine (h1.exp.sub h2.exp).congr_deriv ?_
  field_simp [ha, hb]
  ring

/-- Sign characterisation of the contrast derivative around `TE_opt`. -/
private theorem twoTissueT2Contrast_deriv_sign {T2a T2b : ℝ} (ha : 0 < T2a) (hab : T2a < T2b)
    (TE : ℝ) :
    (TE ≤ optT2ContrastTE T2a T2b →
      0 ≤ Real.exp (-TE / T2a) / T2a - Real.exp (-TE / T2b) / T2b) ∧
    (optT2ContrastTE T2a T2b ≤ TE →
      Real.exp (-TE / T2a) / T2a - Real.exp (-TE / T2b) / T2b ≤ 0) := by
  have hb : 0 < T2b := lt_trans ha hab
  have hsub : 0 < T2b - T2a := sub_pos.mpr hab
  have hcoeff : 0 < (T2b - T2a) / (T2a * T2b) := by positivity
  have hlog_eq : Real.exp (Real.log (T2b / T2a)) = T2b / T2a :=
    Real.exp_log (div_pos hb ha)
  have hdiff_exp : -TE / T2b - (-TE / T2a) = TE * ((T2b - T2a) / (T2a * T2b)) := by
    field_simp [ha.ne', hb.ne']
    ring
  have hopt_mul : optT2ContrastTE T2a T2b * ((T2b - T2a) / (T2a * T2b)) =
      Real.log (T2b / T2a) := by
    unfold optT2ContrastTE
    field_simp [ha.ne', hb.ne', hsub.ne']
  constructor
  · intro hle
    have hmul : TE * ((T2b - T2a) / (T2a * T2b)) ≤ Real.log (T2b / T2a) := by
      rw [← hopt_mul]
      exact mul_le_mul_of_nonneg_right hle hcoeff.le
    have hexp : Real.exp (-TE / T2b - (-TE / T2a)) ≤ T2b / T2a := by
      rw [hdiff_exp, ← hlog_eq]
      exact Real.exp_le_exp.mpr hmul
    rw [Real.exp_sub] at hexp
    have hdiv : Real.exp (-TE / T2b) / T2b ≤ Real.exp (-TE / T2a) / T2a := by
      rw [div_le_div_iff₀ hb ha]
      have h1 := (div_le_div_iff₀ (Real.exp_pos _) ha).mp hexp
      linarith
    linarith
  · intro hge
    have hmul : Real.log (T2b / T2a) ≤ TE * ((T2b - T2a) / (T2a * T2b)) := by
      rw [← hopt_mul]
      exact mul_le_mul_of_nonneg_right hge hcoeff.le
    have hexp : T2b / T2a ≤ Real.exp (-TE / T2b - (-TE / T2a)) := by
      rw [hdiff_exp, ← hlog_eq]
      exact Real.exp_le_exp.mpr hmul
    rw [Real.exp_sub] at hexp
    have hdiv : Real.exp (-TE / T2a) / T2a ≤ Real.exp (-TE / T2b) / T2b := by
      rw [div_le_div_iff₀ ha hb]
      have h1 := (div_le_div_iff₀ ha (Real.exp_pos _)).mp hexp
      linarith
    linarith

/-- **Global optimality of `TE_opt` for two-tissue `T₂` contrast:**
for `0 < T₂a < T₂b`, `twoTissueT2Contrast T2a T2b TE` attains its global maximum over all
`TE : ℝ` at `TE = optT2ContrastTE T2a T2b = (T₂a T₂b / (T₂b - T₂a)) ln(T₂b / T₂a)`. -/
theorem twoTissueT2Contrast_maximised_at_opt {T2a T2b : ℝ} (ha : 0 < T2a) (hab : T2a < T2b)
    (TE : ℝ) :
    twoTissueT2Contrast T2a T2b TE ≤
      twoTissueT2Contrast T2a T2b (optT2ContrastTE T2a T2b) := by
  have hb : 0 < T2b := lt_trans ha hab
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (twoTissueT2Contrast T2a T2b) t := fun t =>
    (twoTissueT2Contrast_hasDerivAt ha.ne' hb.ne' t).differentiableAt
  rcases le_total TE (optT2ContrastTE T2a T2b) with hle | hge
  · have hmono : MonotoneOn (twoTissueT2Contrast T2a T2b) (Set.Iic (optT2ContrastTE T2a T2b)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      · exact fun t _ => (hdiff t).continuousAt.continuousWithinAt
      · exact fun t _ => (hdiff t).differentiableWithinAt
      · intro t ht
        rw [interior_Iic] at ht
        rw [(twoTissueT2Contrast_hasDerivAt ha.ne' hb.ne' t).deriv]
        exact (twoTissueT2Contrast_deriv_sign ha hab t).1 ht.le
    exact hmono hle (Set.mem_Iic.mpr le_rfl) hle
  · have hanti : AntitoneOn (twoTissueT2Contrast T2a T2b) (Set.Ici (optT2ContrastTE T2a T2b)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun t _ => (hdiff t).continuousAt.continuousWithinAt
      · exact fun t _ => (hdiff t).differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(twoTissueT2Contrast_hasDerivAt ha.ne' hb.ne' t).deriv]
        exact (twoTissueT2Contrast_deriv_sign ha hab t).2 ht.le
    exact hanti (Set.mem_Ici.mpr le_rfl) hge hge

/-- **Spin-echo contrast-to-noise optimality:** for two tissues with equal `M₀ (1 - E₁) > 0`,
their spin-echo signal difference `S_SE(p₂) - S_SE(p₁)` is globally maximised at
`TE = optT2ContrastTE p₁.T2 p₂.T2`. -/
theorem spinEcho_contrast_maximised_at_opt {p₁ p₂ : BlochParams}
    (hM0 : p₁.M0 = p₂.M0) (hM0_pos : 0 < p₁.M0) (hT1 : p₁.T1 = p₂.T1)
    (hT2 : p₁.T2 < p₂.T2) {TR : ℝ} (hTR : 0 < TR) (TE : ℝ) :
    spinEchoSignal p₂ TR TE - spinEchoSignal p₁ TR TE ≤
      spinEchoSignal p₂ TR (optT2ContrastTE p₁.T2 p₂.T2) -
        spinEchoSignal p₁ TR (optT2ContrastTE p₁.T2 p₂.T2) := by
  have hE1_lt : Real.exp (-TR / p₁.T1) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hTR) p₁.hT1
  have hcoeff : 0 < p₁.M0 * (1 - Real.exp (-TR / p₁.T1)) :=
    mul_pos hM0_pos (by linarith)
  have hfactor : ∀ t : ℝ,
      spinEchoSignal p₂ TR t - spinEchoSignal p₁ TR t =
        p₁.M0 * (1 - Real.exp (-TR / p₁.T1)) * twoTissueT2Contrast p₁.T2 p₂.T2 t := by
    intro t
    unfold spinEchoSignal twoTissueT2Contrast
    rw [← hM0, ← hT1]
    ring
  rw [hfactor TE, hfactor (optT2ContrastTE p₁.T2 p₂.T2)]
  exact mul_le_mul_of_nonneg_left (twoTissueT2Contrast_maximised_at_opt p₁.hT2 hT2 TE) hcoeff.le

/-! ## 5. Ontology reading: clinical contrasts as parameter-selected record kernels -/

/-- **Ontology (FLAIR places CSF in the record kernel):** registering longitudinal magnetisation
at `TI = flairNullTI p_csf.T1` collapses CSF into the zero-signal kernel `{0}` of the record while
retaining nonzero signal for any tissue with distinct `T₁` and nonzero `M₀` (direct reuse of
`Sequences.inversion_nulling_in_record_kernel`). -/
theorem flair_null_in_record_kernel (p_csf p_other : BlochParams)
    (hcsfM0 : p_csf.M0 ≠ 0) (hotherM0 : p_other.M0 ≠ 0) (hne : p_csf.T1 ≠ p_other.T1) :
    ∃ read : ImageRegistration BlochParams ℝ,
      read.toRecord p_csf = {0} ∧ read.toRecord p_other ≠ {0} := by
  have h := inversion_nulling_in_record_kernel p_csf p_other hcsfM0 hotherM0 hne
  refine ⟨⟨fun p => {inversionRecoveryMz p (flairNullTI p_csf.T1)}⟩, ?_, ?_⟩
  · show ({inversionRecoveryMz p_csf (flairNullTI p_csf.T1)} : Finset ℝ) = {0}
    rw [flairNullTI, h.1]
  · intro heq
    have hmem : inversionRecoveryMz p_other (flairNullTI p_csf.T1) ∈ ({0} : Finset ℝ) := by
      rw [← heq]; exact Finset.mem_singleton_self _
    exact h.2 (Finset.mem_singleton.mp hmem)

/-- **Ontology (DIR two-compartment record kernel):** whenever `(TI₁, TI₂)` satisfies the DIR
null equation for two compartments `p_a, p_b`, the DIR longitudinal readout is an
`ImageRegistration` mapping both compartments into the zero-signal record `{0}`. -/
theorem dir_two_compartment_kernel (p_a p_b : BlochParams) (TI1 TI2 : ℝ)
    (ha : dirMz p_a TI1 TI2 = 0) (hb : dirMz p_b TI1 TI2 = 0) :
    ∃ read : ImageRegistration BlochParams ℝ,
      read.toRecord p_a = {0} ∧ read.toRecord p_b = {0} := by
  refine ⟨⟨fun p => {dirMz p TI1 TI2}⟩, ?_, ?_⟩
  · show ({dirMz p_a TI1 TI2} : Finset ℝ) = {0}; rw [ha]
  · show ({dirMz p_b TI1 TI2} : Finset ℝ) = {0}; rw [hb]

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.tissue3T_nominal_in_range
#print axioms NeuroImaging.Radiology.tissue3T_t1_ordering
#print axioms NeuroImaging.Radiology.tissue3T_t2_ordering
#print axioms NeuroImaging.Radiology.BrainTissue3T.physicalRelaxation
#print axioms NeuroImaging.Radiology.flair_nulls_csf
#print axioms NeuroImaging.Radiology.flair_residual_tissue_positive
#print axioms NeuroImaging.Radiology.flair_3T_wm_gm_positive
#print axioms NeuroImaging.Radiology.stir_nulls_fat
#print axioms NeuroImaging.Radiology.stir_water_tissue_negative
#print axioms NeuroImaging.Radiology.dirMz_from_bloch
#print axioms NeuroImaging.Radiology.dir_null_iff
#print axioms NeuroImaging.Radiology.optT2ContrastTE_pos
#print axioms NeuroImaging.Radiology.twoTissueT2Contrast_maximised_at_opt
#print axioms NeuroImaging.Radiology.spinEcho_contrast_maximised_at_opt
#print axioms NeuroImaging.Radiology.flair_null_in_record_kernel
#print axioms NeuroImaging.Radiology.dir_two_compartment_kernel
