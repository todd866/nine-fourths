import NeuroImaging.Bloch

/-!
# MRI Safety: Specific Absorption Rate (SAR), Peripheral Nerve Stimulation (PNS), and Acoustic Noise

Formalisation of physical safety limits for clinical and research MRI (IEC 60601-2-33:2022):
* **Specific Absorption Rate (SAR) scaling:**
  under the quasi-static inductive eddy-current model (`E_ind = c_g · ω · B₁`, `ω = γ B₀`,
  `α = γ B₁ τ_rf`, `P = (σ / 2) E_ind²`, duty cycle `D = τ_rf / TR`), proves the exact scaling
  identity `SAR = (σ c_g² / (2 ρ τ_rf²)) B₀² α² D` (`sar_eq_B0_sq_flip_sq_duty`), showing
  quadratic scaling in static field `B₀` (`sar_scales_B0_sq`) and flip angle `α`
  (`sar_scales_flip_sq`), and linear scaling in duty cycle `D` (`sar_scales_duty`).
  Tabulates IEC 60601-2-33:2022 whole-body and head SAR limits (`IECSARLimits`).
* **Peripheral Nerve Stimulation (PNS) `dB/dt` limits:**
  hyperbolic rheobase–chronaxie stimulation threshold `dB/dt_thresh(t_s) = r₀ (1 + τ_c / t_s)`
  (IEC 60601-2-33:2022, `pnsThreshold`, `pnsThreshold_strictAnti`, computable `pnsThresholdQ`).
* **Acoustic noise:**
  Lorentz force `F = J × B₀` on gradient-coil conductors scaling linearly with `B₀` and gradient
  current, plus the IEC 60601-2-33:2022 `99 dBA` hearing-protection threshold
  (`AcousticSafetyModel`).

## Whole–record ontology reading

* Although an ideal RF pulse acts unitarily on the spin-1/2 ensemble
  (`NeuroImaging.Bloch.rfPulseX_is_reversible_whole`), the macroscopic RF transmitter induces
  eddy currents in conductive tissue that dissipate real ohmic Joule heat (`SAR > 0`) into the
  thermal bath, orders of magnitude above the microscopic Landauer floor of the registered image
  record (`NeuroImaging.Ontology.imageRecord_landauer_floor`).

## Standard references

* International Electrotechnical Commission, *IEC 60601-2-33:2022 — Medical electrical equipment —
  Part 2-33: Particular requirements for the basic safety and essential performance of magnetic
  resonance equipment for medical diagnosis*, 4th ed. (2022), ISBN `978-2-8322-5162-1`.
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN `978-0-471-72085-0`, Ch. 27.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*,
  Academic Press / Elsevier (2004), ISBN `978-0-12-092861-3`, Ch. 2, 7.
-/

namespace NeuroImaging.Radiology

open NeuroImaging.Spin
open NeuroImaging.Bloch

/-! ## 1. Quasi-static SAR model and exact `B₀² α² D` scaling -/

/-- Quasi-static inductive eddy-current SAR model for a homogeneous conductive body of
conductivity `σ` (`S/m`), mass density `ρ` (`kg/m³`), and geometry factor `c_g` (`m`):
* Induced electric field amplitude `E_ind = c_g · ω · B₁` where `ω = γ B₀`.
* Time-averaged RF power per unit mass over duty cycle `D`:
  `SAR = (σ / (2 ρ)) · E_ind² · D`. -/
noncomputable def quasiStaticSAR (σ ρ c_g γ B0 B1 D : ℝ) : ℝ :=
  (σ / (2 * ρ)) * (c_g * (γ * B0) * B1) ^ 2 * D

/-- **Exact SAR scaling with `B₀²`, flip angle `α²`, and duty cycle `D`:**
substituting `α = flipAngle γ B1 τ_rf = γ B₁ τ_rf` (`τ_rf ≠ 0`) into `quasiStaticSAR` yields
`SAR = (σ c_g² / (2 ρ τ_rf²)) · B₀² · α² · D`. -/
theorem sar_eq_B0_sq_flip_sq_duty {σ ρ c_g γ B0 B1 τ_rf D : ℝ} (hτ : τ_rf ≠ 0) :
    quasiStaticSAR σ ρ c_g γ B0 B1 D =
      (σ * c_g ^ 2 / (2 * ρ * τ_rf ^ 2)) * B0 ^ 2 * (flipAngle γ B1 τ_rf) ^ 2 * D := by
  unfold quasiStaticSAR flipAngle
  field_simp [hτ]

/-- SAR expressed directly in terms of flip angle `α`, pulse duration `τ_rf`, field `B₀`, and
duty cycle `D`: `SAR = K · B₀² · α² · D / τ_rf²`. -/
noncomputable def sarFromFlip (K B0 α τ_rf D : ℝ) : ℝ :=
  K * B0 ^ 2 * α ^ 2 * D / τ_rf ^ 2

/-- Computable rational SAR scaling proxy `K · B₀² · α² · D / τ_rf²`. -/
def sarProxyQ (K B0 α τ_rf D : ℚ) : ℚ :=
  K * B0 ^ 2 * α ^ 2 * D / τ_rf ^ 2

/-- Scaling static magnetic field `B₀ ↦ s · B₀` scales SAR by `s²` (e.g. `1.5 T → 3 T`
quadruples SAR at fixed flip angle, pulse duration, and duty cycle). -/
theorem sar_scales_B0_sq (K B0 α τ_rf D s : ℝ) :
    sarFromFlip K (s * B0) α τ_rf D = s ^ 2 * sarFromFlip K B0 α τ_rf D := by
  unfold sarFromFlip
  ring

/-- Scaling flip angle `α ↦ s · α` scales SAR by `s²`. -/
theorem sar_scales_flip_sq (K B0 α τ_rf D s : ℝ) :
    sarFromFlip K B0 (s * α) τ_rf D = s ^ 2 * sarFromFlip K B0 α τ_rf D := by
  unfold sarFromFlip
  ring

/-- Scaling duty cycle `D ↦ s · D` scales SAR linearly by `s`. -/
theorem sar_scales_duty (K B0 α τ_rf D s : ℝ) :
    sarFromFlip K B0 α τ_rf (s * D) = s * sarFromFlip K B0 α τ_rf D := by
  unfold sarFromFlip
  ring

/-- IEC 60601-2-33:2022 6-minute averaged SAR limits (`W / kg`, exact rationals). -/
structure IECSARLimits where
  wholeBodyNormalWPerKg : ℚ := 2
  wholeBodyFirstLevelWPerKg : ℚ := 4
  headNormalWPerKg : ℚ := 32 / 10

theorem iec_sar_normal_le_firstLevel :
    ({} : IECSARLimits).wholeBodyNormalWPerKg < ({} : IECSARLimits).wholeBodyFirstLevelWPerKg := by
  norm_num

/-! ## 2. Peripheral Nerve Stimulation (PNS) `dB/dt` limits -/

/-- Hyperbolic rheobase–chronaxie peripheral nerve stimulation (PNS) `dB/dt` threshold
(IEC 60601-2-33:2022): `dB/dt_thresh(t_s) = r₀ · (1 + τ_c / t_s)` (`T/s`), where `r₀` is the
rheobase (`≈ 20 T/s` whole-body normal-mode default `0.8 × 20 = 16 T/s`) and `τ_c` is the
effective stimulus chronaxie (`≈ 0.36 ms`). -/
noncomputable def pnsThreshold (r0 tc ts : ℝ) : ℝ :=
  r0 * (1 + tc / ts)

/-- Computable rational PNS `dB/dt` threshold `r₀ (1 + τ_c / t_s)`. -/
def pnsThresholdQ (r0 tc ts : ℚ) : ℚ :=
  r0 * (1 + tc / ts)

/-- IEC 60601-2-33:2022 PNS operating-mode compliance predicate (`normal ≤ 80%`,
`first-level ≤ 100%` of mean stimulation threshold). -/
structure PNSLimits where
  rheobaseTPerS : ℝ
  chronaxieS : ℝ
  rheobase_pos : 0 < rheobaseTPerS
  chronaxie_pos : 0 < chronaxieS
  normalModeFrac : ℝ := 4 / 5
  firstLevelFrac : ℝ := 1

/-- Longer gradient switching times `t_s` lower the PNS `dB/dt` stimulation threshold monotonically
towards the rheobase `r₀`. -/
theorem pnsThreshold_strictAnti {r0 tc : ℝ} (hr0 : 0 < r0) (htc : 0 < tc) :
    StrictAntiOn (pnsThreshold r0 tc) (Set.Ioi 0) := by
  intro t1 ht1 t2 ht2 hlt
  unfold pnsThreshold
  have hdiv : tc / t2 < tc / t1 := div_lt_div_of_pos_left htc ht1 hlt
  exact mul_lt_mul_of_pos_left (by linarith) hr0

/-- The PNS threshold always strictly exceeds the rheobase `r₀` for finite rise time `t_s > 0`. -/
theorem pnsThreshold_gt_rheobase {r0 tc ts : ℝ} (hr0 : 0 < r0) (htc : 0 < tc) (hts : 0 < ts) :
    r0 < pnsThreshold r0 tc ts := by
  unfold pnsThreshold
  have hpos : 0 < tc / ts := div_pos htc hts
  nlinarith

/-! ## 3. Acoustic noise (Lorentz gradient forces) -/

/-- Acoustic safety model for gradient switching in `B₀` (IEC 60601-2-33:2022):
Lorentz force magnitude per unit conductor length `F_L = I · B₀` scales linearly with `B₀` and
gradient current `I`; hearing protection is mandatory whenever scanner sound pressure level
exceeds `99 dBA` (and peak SPL must not exceed `140 dB`). -/
structure AcousticSafetyModel where
  gradientCurrentA : ℝ
  fieldB0T : ℝ
  lorentzForcePerM : ℝ
  splDBA : ℝ
  hearingProtectionThresholdDBA : ℝ := 99
  lorentz_eq : lorentzForcePerM = gradientCurrentA * fieldB0T
  requiresHearingProtection : Prop := hearingProtectionThresholdDBA < splDBA

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.sar_eq_B0_sq_flip_sq_duty
#print axioms NeuroImaging.Radiology.sar_scales_B0_sq
#print axioms NeuroImaging.Radiology.sar_scales_flip_sq
#print axioms NeuroImaging.Radiology.sar_scales_duty
#print axioms NeuroImaging.Radiology.iec_sar_normal_le_firstLevel
#print axioms NeuroImaging.Radiology.pnsThreshold_strictAnti
#print axioms NeuroImaging.Radiology.pnsThreshold_gt_rheobase
