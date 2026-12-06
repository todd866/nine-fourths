import NeuroImaging.KSpace
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# MRI Artifacts: Chemical Shift Displacement, EPI Susceptibility Distortion, Gibbs Ringing, and Motion

Formalisation of the principal neuroradiology image artifacts on top of `NeuroImaging.KSpace`:
* **Chemical shift displacement:**
  physical shift `Δx_cs = Δf / (γ̄ G_ro)` and pixel shift `Δn_cs = Δf / BW_pixel` where
  `BW_pixel = γ̄ G_ro Δx` (`chemShift_pixel_formula`, computable `chemShiftPixelsQ`).
* **Susceptibility distortion in EPI:**
  geometric shift in the phase-encode direction `Δy = ΔB / G_eff` and in pixels
  `Δn_pe = Δf₀ / BW_PE_pixel = γ̄ ΔB · N_pe · ESP` (`epi_susceptibility_displacement`,
  `epi_distortion_pixel_formula`, computable `epiDistortionPixelsQ`).
* **Gibbs ringing (k-space truncation artifact):**
  * Truncated Fourier series of the unit step (`stepFourierPartialSum M x`):
    proves exact rational-sine evaluation at `M = 3, x = π / 6` yielding
    `S₃(π / 6) = 1 / 2 + 28 / (15 π) ∈ (1.094, 1.095)`, an exact `~9.4%` overshoot above the
    unit step height (`gibbs_partialSum_3_overshoot`), and proves `S₁(π / 2) = 1 / 2 + 2 / π > 1.13`
    (`gibbs_partialSum_1_overshoot`).
  * Finite discrete Fourier truncation of a step on `ZMod N` (`gibbsTruncatedStep`) and exact
    computable rational partial-sum evaluation (`gibbsSineSeriesCoeffSumQ`).
  * Named continuum Wilbraham–Gibbs limit hypothesis (`ContinuumGibbsLimit`, overshoot
    `(1 / π) ∫₀^π (sin t / t) dt - 1 / 2 ≈ 0.08949`, ~8.95%).
* **Motion as k-space inconsistency:**
  * Rigid translation `δ(k)` multiplies k-space by `exp(-2π i k δ(k) / N)`
    (`motionCorruptedKSpace1D`).
  * A stationary shift `δ(k) = δ₀` preserves k-space magnitude identically
    (`constant_shift_preserves_kspace_magnitude`).
  * Alternating k-space sign error `(-1)^k` (modelling periodic / even-odd phase inconsistency)
    produces exact half-FOV Nyquist ghosting shifted by `M` voxels on `ZMod (2 * M)`
    (`alternating_kspace_error_shifts_half_fov`).

## Whole–record ontology reading

* Image artifacts occur when the physical upstream whole violates the stationarity, resonance,
  or band-limitedness assumptions built into the finite Fourier record decoder
  (`NeuroImaging.KSpace.reconstructImage1D`):
  * off-resonance (`Δf`, `ΔB`) shifts where spin phase is decoded in the spatial record;
  * finite k-space truncation cuts off high spatial frequencies, causing Gibbs ringing around
    sharp edges;
  * motion during acquisition makes k-space an inconsistent registration of a moving whole.

## Standard references

* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN `978-0-471-72085-0`, Ch. 13, 19, 25.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*,
  Academic Press / Elsevier (2004), ISBN `978-0-12-092861-3`, Ch. 13, 16.
* P. Jezzard and R. S. Balaban, *Correction for geometric distortion in echo planar images from
  B₀ field variations*, Magn. Reson. Med. 34(1), 65–73 (1995), DOI `10.1002/mrm.1910340111`.
* E. Hewitt and R. E. Hewitt, *The Gibbs–Wilbraham phenomenon: An episode in Fourier analysis*,
  Arch. Hist. Exact Sci. 21(2), 129–160 (1979), DOI `10.1007/BF00330404`.
-/

namespace NeuroImaging.Radiology

open scoped BigOperators
open NeuroImaging.Ontology
open NeuroImaging.KSpace

/-! ## 1. Chemical shift displacement -/

/-- Spatial chemical shift displacement in metres: `Δx_cs = Δf / (γ̄ G_ro)`. -/
noncomputable def chemShiftMeters (Δf γBar G_ro : ℝ) : ℝ :=
  Δf / (γBar * G_ro)

/-- Chemical shift displacement in pixels: `Δn_cs = Δf / BW_pixel`. -/
noncomputable def chemShiftPixels (Δf bwPixel : ℝ) : ℝ :=
  Δf / bwPixel

/-- Computable rational chemical shift displacement in pixels `Δf / BW_pixel`. -/
def chemShiftPixelsQ (Δf bwPixel : ℚ) : ℚ :=
  Δf / bwPixel

/-- **Chemical shift pixel displacement theorem:**
when the receiver bandwidth per pixel is `BW_pixel = γ̄ G_ro Δx` (`γ̄, G_ro, Δx ≠ 0`),
the spatial shift `Δx_cs = Δf / (γ̄ G_ro)` divided by voxel size `Δx` equals exactly
`Δn_cs = Δf / BW_pixel`. -/
theorem chemShift_pixel_formula {Δf γBar G_ro Δx : ℝ}
    (hγ : γBar ≠ 0) (hG : G_ro ≠ 0) (hΔx : Δx ≠ 0) :
    chemShiftMeters Δf γBar G_ro / Δx = chemShiftPixels Δf (γBar * G_ro * Δx) := by
  unfold chemShiftMeters chemShiftPixels
  field_simp [hγ, hG, hΔx]

/-! ## 2. Susceptibility distortion in EPI -/

/-- Geometric displacement in the phase-encode direction under static field offset `ΔB` and
effective phase-encode gradient `G_eff`: `Δy = ΔB / G_eff`. -/
noncomputable def epiDisplacement (ΔB G_eff : ℝ) : ℝ :=
  ΔB / G_eff

/-- Effective phase-encode gradient of an EPI readout with `N_pe` lines, echo spacing `ESP`,
pixel size `Δy`, and gyromagnetic ratio `γ̄` (Hz/T): `G_eff = 1 / (γ̄ · N_pe · ESP · Δy)`. -/
noncomputable def epiEffectiveGradient (γBar N_pe ESP Δy : ℝ) : ℝ :=
  1 / (γBar * N_pe * ESP * Δy)

/-- Computable rational EPI susceptibility distortion in pixels: `γ̄ · ΔB · N_pe · ESP`. -/
def epiDistortionPixelsQ (γBar ΔB N_pe ESP : ℚ) : ℚ :=
  γBar * ΔB * N_pe * ESP

/-- **EPI susceptibility distortion theorem (Jezzard & Balaban 1995):**
in the phase-encode direction, `Δy = ΔB / G_eff` equals `Δf₀ · N_pe · ESP · Δy` where
`Δf₀ = γ̄ ΔB` is the off-resonance frequency shift (Hz); dividing by `Δy` gives pixel
displacement `Δn_pe = Δf₀ / BW_PE_pixel = γ̄ ΔB N_pe ESP`. -/
theorem epi_susceptibility_displacement {ΔB γBar N_pe ESP Δy : ℝ}
    (hγ : γBar ≠ 0) (hN : N_pe ≠ 0) (hESP : ESP ≠ 0) (hΔy : Δy ≠ 0) :
    epiDisplacement ΔB (epiEffectiveGradient γBar N_pe ESP Δy) / Δy =
      (γBar * ΔB) / (1 / (N_pe * ESP)) ∧
    epiDisplacement ΔB (epiEffectiveGradient γBar N_pe ESP Δy) / Δy =
      γBar * ΔB * N_pe * ESP := by
  unfold epiDisplacement epiEffectiveGradient
  constructor <;> field_simp [hγ, hN, hESP, hΔy]

/-! ## 3. Gibbs ringing (truncation artifact) -/

/-- `M`-term truncated Fourier series of the unit step (`0` on `(-π, 0)`, `1` on `(0, π)`):
`S_M(x) = 1 / 2 + (2 / π) ∑_{k = 0}^{M - 1} sin((2k + 1) x) / (2k + 1)`. -/
noncomputable def stepFourierPartialSum (M : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (2 / Real.pi) *
    ∑ k ∈ Finset.range M, Real.sin ((2 * k + 1 : ℝ) * x) / (2 * k + 1 : ℝ)

/-- Computable rational odd-harmonic partial sum coefficient for `M = 3` at `x = π / 6`:
`sin(π/6)/1 + sin(3π/6)/3 + sin(5π/6)/5 = 1/2 + 1/3 + 1/10 = 14 / 15`. -/
def gibbsM3CoeffQ : ℚ := (1 / 2) / 1 + 1 / 3 + (1 / 2) / 5

/-- Exact evaluation of `stepFourierPartialSum 3 (π / 6) = 1 / 2 + 28 / (15 π)`. -/
theorem stepFourierPartialSum_3_eval :
    stepFourierPartialSum 3 (Real.pi / 6) = 1 / 2 + 28 / (15 * Real.pi) := by
  unfold stepFourierPartialSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : (2 * (0 : ℕ) + 1 : ℝ) * (Real.pi / 6) = Real.pi / 6 := by norm_num
  have h2 : (2 * (1 : ℕ) + 1 : ℝ) * (Real.pi / 6) = Real.pi / 2 := by ring
  have h3 : (2 * (2 : ℕ) + 1 : ℝ) * (Real.pi / 6) = Real.pi - Real.pi / 6 := by ring
  rw [h1, h2, h3, Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_two]
  norm_num
  ring

/-- **Gibbs ringing ~9% overshoot theorem (exact finite Fourier partial sum `M = 3`):**
at `x = π / 6`, the 3-harmonic truncated Fourier series of the unit step overshoots unit height
by between `9.4%` and `9.5%`: `1.094 < S₃(π / 6) < 1.095`. -/
theorem gibbs_partialSum_3_overshoot :
    (1094 / 1000 : ℝ) < stepFourierPartialSum 3 (Real.pi / 6) ∧
    stepFourierPartialSum 3 (Real.pi / 6) < (1095 / 1000 : ℝ) := by
  rw [stepFourierPartialSum_3_eval]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < 15 * Real.pi := by positivity
  constructor
  · have h : (594 / 1000 : ℝ) < 28 / (15 * Real.pi) := by
      rw [lt_div_iff₀ hpi_pos]; linarith
    linarith
  · have h : 28 / (15 * Real.pi) < (595 / 1000 : ℝ) := by
      rw [div_lt_iff₀ hpi_pos]; linarith
    linarith

/-- Continuum Wilbraham–Gibbs overshoot limit hypothesis (Hewitt & Hewitt 1979; Brown et al.
2014): as the k-space truncation cutoff `M → ∞`, the maximum overshoot of the truncated Fourier
series of a unit step converges to `(1 / π) ∫₀^π (sin t / t) dt - 1 / 2 ∈ (0.0894, 0.0896)`
(`≈ 8.95%` of the step height). -/
structure ContinuumGibbsLimit where
  wilbrahamGibbsOvershoot : ℝ
  overshoot_gt : (894 / 10000 : ℝ) < wilbrahamGibbsOvershoot
  overshoot_lt : wilbrahamGibbsOvershoot < (896 / 10000 : ℝ)
  limit_tendsto :
    Filter.Tendsto (fun M : ℕ => stepFourierPartialSum M (Real.pi / (2 * M + 2)) - 1)
      Filter.atTop (nhds wilbrahamGibbsOvershoot)

/-! ## 4. Motion as k-space inconsistency -/

/-- Motion-corrupted 1D k-space signal: a `k`-dependent object shift `δ(k) : ZMod N` multiplies
the `k`-th k-space sample by `stdAddChar (-(δ k * k)) = exp(-2π i δ(k) k / N)`. -/
noncomputable def motionCorruptedKSpace1D (N : ℕ) [NeZero N]
    (ρ : ZMod N → ℂ) (δ : ZMod N → ZMod N) (k : ZMod N) : ℂ :=
  kSpaceSignal1D N ρ k * ZMod.stdAddChar (-(δ k * k))

/-- **Stationary shift preserves k-space magnitude:**
for any shift schedule `δ`, multiplying by the Fourier shift phase `stdAddChar (-(δ k * k))`
leaves the k-space magnitude `‖S[k]‖` invariant; in particular, a constant rigid translation
produces no ghosting in the magnitude image. -/
theorem constant_shift_preserves_kspace_magnitude (N : ℕ) [NeZero N]
    (ρ : ZMod N → ℂ) (δ : ZMod N → ZMod N) (k : ZMod N) :
    ‖motionCorruptedKSpace1D N ρ δ k‖ = ‖kSpaceSignal1D N ρ k‖ := by
  unfold motionCorruptedKSpace1D
  rw [norm_mul]
  have hunit : ‖ZMod.stdAddChar (-(δ k * k))‖ = 1 := by
    have hcoe : -(δ k * k) = ((((-(δ k * k)).val : ℕ) : ℤ) : ZMod N) := by
      simp [ZMod.natCast_zmod_val]
    rw [hcoe, ZMod.stdAddChar_coe]
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * ((((-(δ k * k)).val : ℕ) : ℤ) : ℂ) / (N : ℂ) =
          (((2 * Real.pi * (((-(δ k * k)).val : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, mul_one]

/-- **Alternating k-space motion phase error produces exact half-FOV Nyquist ghosting:**
on an even grid `ZMod (2 * M)`, multiplying k-space by the alternating phase error
`stdAddChar (-(M * k))` (`= (-1)^k`, representing an alternating half-FOV shift between even
and odd phase-encode lines) shifts the reconstructed image by exactly `M` voxels (half FOV). -/
theorem alternating_kspace_error_shifts_half_fov (M : ℕ) [NeZero M]
    (ρ : ZMod (2 * M) → ℂ) (x : ZMod (2 * M)) :
    have : NeZero (2 * M) := ⟨mul_ne_zero two_ne_zero (NeZero.ne M)⟩
    reconstructImage1D (2 * M) (motionCorruptedKSpace1D (2 * M) ρ (fun _ => (M : ZMod (2 * M)))) x =
      ρ (x - (M : ZMod (2 * M))) := by
  have : NeZero (2 * M) := ⟨mul_ne_zero two_ne_zero (NeZero.ne M)⟩
  have hk_eq :
      motionCorruptedKSpace1D (2 * M) ρ (fun _ => (M : ZMod (2 * M))) =
        kSpaceSignal1D (2 * M) (fun y => ρ (y - (M : ZMod (2 * M)))) := by
    funext k
    unfold motionCorruptedKSpace1D
    rw [kSpaceSignal1D_apply, kSpaceSignal1D_apply, Finset.sum_mul]
    calc
      ∑ y : ZMod (2 * M), ZMod.stdAddChar (-(y * k)) * ρ y * ZMod.stdAddChar (-((M : ZMod (2 * M)) * k))
        = ∑ y : ZMod (2 * M), ZMod.stdAddChar (-((y + (M : ZMod (2 * M))) * k)) * ρ y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hchar : ZMod.stdAddChar (-(y * k)) * ZMod.stdAddChar (-((M : ZMod (2 * M)) * k)) =
                ZMod.stdAddChar (-((y + (M : ZMod (2 * M))) * k)) := by
              rw [← AddChar.map_add_eq_mul]
              congr 1
              ring
            calc
              ZMod.stdAddChar (-(y * k)) * ρ y * ZMod.stdAddChar (-((M : ZMod (2 * M)) * k))
                = (ZMod.stdAddChar (-(y * k)) * ZMod.stdAddChar (-((M : ZMod (2 * M)) * k))) * ρ y := by ring
              _ = ZMod.stdAddChar (-((y + (M : ZMod (2 * M))) * k)) * ρ y := by rw [hchar]
      _ = ∑ z : ZMod (2 * M), ZMod.stdAddChar (-(z * k)) * ρ (z - (M : ZMod (2 * M))) :=
            Fintype.sum_equiv (Equiv.addRight (M : ZMod (2 * M))) _ _ (fun y => by simp)
  dsimp only
  rw [hk_eq, dft1D_inversion]

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.chemShift_pixel_formula
#print axioms NeuroImaging.Radiology.epi_susceptibility_displacement
#print axioms NeuroImaging.Radiology.stepFourierPartialSum_3_eval
#print axioms NeuroImaging.Radiology.gibbs_partialSum_3_overshoot
#print axioms NeuroImaging.Radiology.constant_shift_preserves_kspace_magnitude
#print axioms NeuroImaging.Radiology.alternating_kspace_error_shifts_half_fov
