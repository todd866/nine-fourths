//! Stejskal–Tanner DWI, DTI, SWI/QSM, MRS, MRI safety, and artifacts.

use std::f64::consts::PI;

use crate::rat::Rat;

/// Narrow-pulse Stejskal–Tanner `b`-value `b_SGP = (γ G δ)² Δ`.
pub fn b_value_narrow_pulse(gamma: f64, g: f64, delta: f64, big_delta: f64) -> f64 {
    let q = gamma * g * delta;
    q * q * big_delta
}

/// Finite-pulse Stejskal–Tanner rectangular-gradient `b`-value `(γ G δ)² (Δ - δ / 3)`.
pub fn b_value_rect(gamma: f64, g: f64, delta: f64, big_delta: f64) -> f64 {
    let q = gamma * g * delta;
    q * q * (big_delta - delta / 3.0)
}

/// Exact rational Stejskal–Tanner rectangular-gradient `b`-value
/// (`NeuroImaging.Radiology.bValueRectQ`).
pub fn b_value_rect_rat(gamma: Rat, g: Rat, delta: Rat, big_delta: Rat) -> Rat {
    let q = gamma * g * delta;
    q * q * (big_delta - delta / Rat::from_int(3))
}

/// Stejskal–Tanner mono-exponential diffusion attenuation `S(b) = S₀ exp(-b D)`.
pub fn stejskal_tanner(s0: f64, b: f64, d: f64) -> f64 {
    s0 * (-b * d).exp()
}

/// Two-point Apparent Diffusion Coefficient extraction `ADC = -ln(S / S₀) / b`.
pub fn adc_two_point(s0: f64, s: f64, b: f64) -> f64 {
    -(s / s0).ln() / b
}

/// Exact rational mean diffusivity `MD = (λ₁ + λ₂ + λ₃) / 3` (`NeuroImaging.Radiology.mdQ`).
pub fn md_rat(l1: Rat, l2: Rat, l3: Rat) -> Rat {
    (l1 + l2 + l3) / Rat::from_int(3)
}

/// Floating-point mean diffusivity `(λ₁ + λ₂ + λ₃) / 3`.
pub fn mean_diffusivity(l1: f64, l2: f64, l3: f64) -> f64 {
    (l1 + l2 + l3) / 3.0
}

/// Exact rational squared fractional anisotropy (`NeuroImaging.Radiology.faSqQ`).
pub fn fa_sq_rat(l1: Rat, l2: Rat, l3: Rat) -> Rat {
    let md = md_rat(l1, l2, l3);
    let d1 = l1 - md;
    let d2 = l2 - md;
    let d3 = l3 - md;
    Rat::new(3, 2) * (d1 * d1 + d2 * d2 + d3 * d3) / (l1 * l1 + l2 * l2 + l3 * l3)
}

/// Floating-point fractional anisotropy `FA ∈ [0, 1]` from nonnegative eigenvalues.
pub fn fractional_anisotropy(l1: f64, l2: f64, l3: f64) -> f64 {
    let denom = l1 * l1 + l2 * l2 + l3 * l3;
    if denom == 0.0 {
        return 0.0;
    }
    let md = mean_diffusivity(l1, l2, l3);
    let num = 1.5 * ((l1 - md).powi(2) + (l2 - md).powi(2) + (l3 - md).powi(2));
    (num / denom).sqrt()
}

/// Exact rational GRE phase `φ = -γ ΔB TE` (`NeuroImaging.Radiology.grePhaseQ`).
pub fn gre_phase_rat(gamma: Rat, delta_b: Rat, te: Rat) -> Rat {
    -gamma * delta_b * te
}

/// Exact rational SWI negative-phase mask at normalised phase `u = φ / π`
/// (`NeuroImaging.Radiology.swiPhaseMaskNormQ`).
pub fn swi_phase_mask_norm_rat(u: Rat) -> Rat {
    if u >= Rat::ZERO {
        Rat::ONE
    } else if u > -Rat::ONE {
        Rat::ONE + u
    } else {
        Rat::ZERO
    }
}

/// Floating-point SWI negative-phase mask `f(φ) ∈ [0, 1]` (Haacke et al. 2004).
pub fn swi_phase_mask(phi: f64) -> f64 {
    if phi >= 0.0 {
        1.0
    } else if phi > -PI {
        (PI + phi) / PI
    } else {
        0.0
    }
}

/// SWI weighted signal `S_SWI = S_mag · f(φ)^m`.
pub fn swi_signal(s_mag: f64, phi: f64, m: u32) -> f64 {
    s_mag * swi_phase_mask(phi).powi(m as i32)
}

/// Exact rational QSM k-space dipole kernel `1/3 - kz² / (kx² + ky² + kz²)`
/// (`NeuroImaging.Radiology.dipoleKernelQ`).
pub fn dipole_kernel_rat(kx: Rat, ky: Rat, kz: Rat) -> Rat {
    let k2 = kx * kx + ky * ky + kz * kz;
    if k2 == Rat::ZERO {
        Rat::ZERO
    } else {
        Rat::new(1, 3) - (kz * kz) / k2
    }
}

/// Floating-point QSM k-space dipole kernel `1/3 - kz² / ‖k‖²`.
pub fn dipole_kernel(kx: f64, ky: f64, kz: f64) -> f64 {
    let k2 = kx * kx + ky * ky + kz * kz;
    if k2 == 0.0 {
        0.0
    } else {
        (1.0 / 3.0) - (kz * kz) / k2
    }
}

/// Canonical brain `¹H` MRS metabolites tabulated in `NeuroImaging.Radiology.MRS`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum BrainMetabolite {
    /// Lactate methyl doublet (`1.33 ppm`).
    Lactate,
    /// N-acetylaspartate (`2.01 ppm`).
    Naa,
    /// Creatine / phosphocreatine (`3.03 ppm`).
    Creatine,
    /// Choline-containing compounds (`3.20 ppm`).
    Choline,
    /// myo-Inositol (`3.56 ppm`).
    MyoInositol,
    /// Water (`4.70 ppm`).
    Water,
}

/// Tabulated `¹H` chemical shift in ppm (`NeuroImaging.Radiology.metabolitePpmQ`).
pub fn metabolite_ppm_rat(m: BrainMetabolite) -> Rat {
    match m {
        BrainMetabolite::Lactate => Rat::new(133, 100),
        BrainMetabolite::Naa => Rat::new(201, 100),
        BrainMetabolite::Creatine => Rat::new(303, 100),
        BrainMetabolite::Choline => Rat::new(320, 100),
        BrainMetabolite::MyoInositol => Rat::new(356, 100),
        BrainMetabolite::Water => Rat::new(470, 100),
    }
}

/// Exact rational chemical shift in ppm: `10⁶ (f - f_ref) / f_ref`
/// (`NeuroImaging.Radiology.chemicalShiftPpmQ`).
pub fn chemical_shift_ppm_rat(f: Rat, f_ref: Rat) -> Rat {
    Rat::from_int(1_000_000) * (f - f_ref) / f_ref
}

/// Spin-echo AX `J`-coupling modulation `cos(π J TE)`.
pub fn j_coupling_modulation(j_hz: f64, te: f64) -> f64 {
    (PI * j_hz * te).cos()
}

/// Exact rational SAR proxy `K B₀² α² D / τ_rf²` (`NeuroImaging.Radiology.sarProxyQ`).
pub fn sar_proxy_rat(k: Rat, b0: Rat, alpha: Rat, tau_rf: Rat, duty: Rat) -> Rat {
    k * b0 * b0 * alpha * alpha * duty / (tau_rf * tau_rf)
}

/// Exact rational PNS rheobase–chronaxie `dB/dt` threshold `r₀ (1 + τ_c / t_s)`
/// (`NeuroImaging.Radiology.pnsThresholdQ`).
pub fn pns_threshold_rat(r0: Rat, tc: Rat, ts: Rat) -> Rat {
    r0 * (Rat::ONE + tc / ts)
}

/// Exact rational chemical shift pixel displacement `Δf / BW_pixel`
/// (`NeuroImaging.Radiology.chemShiftPixelsQ`).
pub fn chem_shift_pixels_rat(delta_f: Rat, bw_pixel: Rat) -> Rat {
    delta_f / bw_pixel
}

/// Exact rational EPI susceptibility distortion in pixels `γ̄ ΔB N_pe ESP`
/// (`NeuroImaging.Radiology.epiDistortionPixelsQ`).
pub fn epi_distortion_pixels_rat(gamma_bar: Rat, delta_b: Rat, n_pe: Rat, esp: Rat) -> Rat {
    gamma_bar * delta_b * n_pe * esp
}

/// Exact rational `M = 3` odd-harmonic Gibbs partial-sum sine sum at `x = π / 6`
/// (`NeuroImaging.Radiology.gibbsM3CoeffQ`).
pub fn gibbs_m3_coeff_rat() -> Rat {
    Rat::new(1, 2) + Rat::new(1, 3) + Rat::new(1, 10)
}

/// `M`-term truncated Fourier series of the unit step:
/// `S_M(x) = 1 / 2 + (2 / π) ∑_{k = 0}^{M - 1} sin((2k + 1) x) / (2k + 1)`.
pub fn step_fourier_partial_sum(m: usize, x: f64) -> f64 {
    let mut acc = 0.0;
    for k in 0..m {
        let odd = (2 * k + 1) as f64;
        acc += (odd * x).sin() / odd;
    }
    0.5 + (2.0 / PI) * acc
}
