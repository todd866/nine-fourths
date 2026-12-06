//! Core MR physics signal equations, pulse sequences, and clinical brain contrast regimes.

use crate::rat::Rat;

/// NMR-active nuclei tabulated in `NeuroImaging.Spin`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Nucleus {
    /// Proton (`¹H`, spin 1/2).
    H1,
    /// Carbon-13 (`¹³C`, spin 1/2).
    C13,
    /// Sodium-23 (`²³Na`, spin 3/2).
    Na23,
    /// Phosphorus-31 (`³¹P`, spin 1/2).
    P31,
    /// Fluorine-19 (`¹⁹F`, spin 1/2).
    F19,
    /// Xenon-129 (`¹²⁹Xe`, spin 1/2).
    Xe129,
}

/// Tabulated gyromagnetic ratio `γ̄ = γ / (2π)` in `MHz / T` (exact rational, IUPAC 2001).
pub fn gamma_bar_mhz_per_t(n: Nucleus) -> Rat {
    match n {
        Nucleus::H1 => Rat::new(42_577_478, 1_000_000),
        Nucleus::C13 => Rat::new(107_084, 10_000),
        Nucleus::Na23 => Rat::new(11_262, 1_000),
        Nucleus::P31 => Rat::new(17_235, 1_000),
        Nucleus::F19 => Rat::new(40_078, 1_000),
        Nucleus::Xe129 => Rat::new(-11_777, 1_000),
    }
}

/// Exact rational Larmor frequency `f₀ = γ̄ B₀` in `MHz` (`NeuroImaging.Spin.larmorFreqMHzQ`).
pub fn larmor_freq_mhz_rat(n: Nucleus, b0: Rat) -> Rat {
    gamma_bar_mhz_per_t(n) * b0
}

/// Exact rational Bloch density purity `(1 + mx² + my² + mz²) / 2`
/// (`NeuroImaging.Ontology.blochPurityQ`).
pub fn bloch_purity_rat(mx: Rat, my: Rat, mz: Rat) -> Rat {
    (Rat::ONE + mx * mx + my * my + mz * mz) / Rat::from_int(2)
}

/// Exact rational Curie-law magnetisation `n ħ² γ² B₀ / (4 kT)` (`NeuroImaging.Spin.curieM0Q`).
pub fn curie_m0_rat(n: Rat, hbar: Rat, gamma: Rat, b0: Rat, kt: Rat) -> Rat {
    (n * hbar * hbar * gamma * gamma * b0) / (Rat::from_int(4) * kt)
}

/// Exact rational RF flip angle `α = γ B₁ τ` (`NeuroImaging.Bloch.flipAngleQ`).
pub fn flip_angle_rat(gamma: Rat, b1: Rat, tau: Rat) -> Rat {
    gamma * b1 * tau
}

/// Exact rational spoiled steady-state longitudinal magnetisation
/// `M₀ (1 - E₁) / (1 - E₁ cos α)` (`NeuroImaging.Bloch.spoiledSteadyMzQ`).
pub fn spoiled_steady_mz_rat(m0: Rat, e1: Rat, cos_alpha: Rat) -> Rat {
    m0 * (Rat::ONE - e1) / (Rat::ONE - e1 * cos_alpha)
}

/// Exact rational spoiled steady-state transverse magnetisation
/// `M₀ (1 - E₁) sin α / (1 - E₁ cos α)` (`NeuroImaging.Bloch.spoiledSteadyTransverseQ`).
pub fn spoiled_steady_transverse_rat(m0: Rat, e1: Rat, sin_alpha: Rat, cos_alpha: Rat) -> Rat {
    spoiled_steady_mz_rat(m0, e1, cos_alpha) * sin_alpha
}

/// Exact rational effective transverse relaxation time `T₂* = 1 / (1 / T₂ + γ ΔB₀)`
/// (`NeuroImaging.Echo.T2StarQ`).
pub fn t2_star_rat(t2: Rat, gamma: Rat, delta_b0: Rat) -> Rat {
    Rat::ONE / (Rat::ONE / t2 + gamma * delta_b0)
}

/// Exact rational field of view `FOV = 1 / Δk` (`NeuroImaging.KSpace.fovQ`).
pub fn fov_rat(dk: Rat) -> Rat {
    Rat::ONE / dk
}

/// Exact rational nominal spatial resolution `Δx = 1 / (2 k_max)` (`NeuroImaging.KSpace.resolutionQ`).
pub fn resolution_rat(k_max: Rat) -> Rat {
    Rat::ONE / (Rat::from_int(2) * k_max)
}

/// Exact rational k-space step `Δk = γ̄ G Δt` (`NeuroImaging.KSpace.kStepQ`).
pub fn k_step_rat(gamma_bar: Rat, g: Rat, dt: Rat) -> Rat {
    gamma_bar * g * dt
}

/// Exact rational squared SNR scaling `(c · ΔV)² · T_acq / σ²` (`NeuroImaging.KSpace.snrSqQ`).
pub fn snr_sq_rat(c: Rat, dv: Rat, t_acq: Rat, sigma: Rat) -> Rat {
    (c * dv) * (c * dv) * t_acq / (sigma * sigma)
}

/// Exact rational SPGR signal `M₀ (1 - E₁) sin α / (1 - E₁ cos α) · E₂*`
/// (`NeuroImaging.Sequences.spgrSignalQ`).
pub fn spgr_signal_rat(m0: Rat, sin_alpha: Rat, cos_alpha: Rat, e1: Rat, e2_star: Rat) -> Rat {
    spoiled_steady_transverse_rat(m0, e1, sin_alpha, cos_alpha) * e2_star
}

/// Floating-point SPGR / FLASH steady-state signal equation.
pub fn spgr_signal(m0: f64, t1: f64, t2_star: f64, alpha: f64, tr: f64, te: f64) -> f64 {
    let e1 = (-tr / t1).exp();
    let e2s = (-te / t2_star).exp();
    m0 * alpha.sin() * (1.0 - e1) / (1.0 - e1 * alpha.cos()) * e2s
}

/// Ernst angle `α_E = arccos(exp(-TR / T₁))` maximising SPGR signal.
pub fn ernst_angle(tr: f64, t1: f64) -> f64 {
    (-tr / t1).exp().acos()
}

/// Exact rational spin-echo signal `M₀ (1 - E₁) E₂` (`NeuroImaging.Sequences.spinEchoSignalQ`).
pub fn spin_echo_signal_rat(m0: Rat, e1: Rat, e2: Rat) -> Rat {
    m0 * (Rat::ONE - e1) * e2
}

/// Floating-point textbook spin-echo signal `M₀ (1 - exp(-TR / T₁)) exp(-TE / T₂)`.
pub fn spin_echo_signal(m0: f64, t1: f64, t2: f64, tr: f64, te: f64) -> f64 {
    m0 * (1.0 - (-tr / t1).exp()) * (-te / t2).exp()
}

/// Exact rational inversion-recovery longitudinal magnetisation `M₀ (1 - 2 E_TI)`
/// (`NeuroImaging.Sequences.inversionRecoveryMzQ`).
pub fn inversion_recovery_mz_rat(m0: Rat, e_ti: Rat) -> Rat {
    m0 * (Rat::ONE - Rat::from_int(2) * e_ti)
}

/// Floating-point inversion-recovery longitudinal magnetisation `M₀ (1 - 2 exp(-TI / T₁))`.
pub fn inversion_recovery_mz(m0: f64, t1: f64, ti: f64) -> f64 {
    m0 * (1.0 - 2.0 * (-ti / t1).exp())
}

/// Inversion-recovery null time `TI_null = T₁ ln 2` (used by FLAIR for CSF and STIR for fat).
pub fn flair_null_ti(t1_csf: f64) -> f64 {
    t1_csf * 2.0_f64.ln()
}

/// Double inversion recovery (DIR) longitudinal magnetisation at long `TR`.
pub fn dir_mz(m0: f64, t1: f64, ti1: f64, ti2: f64) -> f64 {
    m0 * (1.0 - 2.0 * (-ti2 / t1).exp() + 2.0 * (-(ti1 + ti2) / t1).exp())
}

/// Exact rational DIR longitudinal magnetisation `M₀ (1 - 2 E₂ + 2 E₁ E₂)`
/// (`NeuroImaging.Radiology.dirMzQ`).
pub fn dir_mz_rat(m0: Rat, e1: Rat, e2: Rat) -> Rat {
    m0 * (Rat::ONE - Rat::from_int(2) * e2 + Rat::from_int(2) * e1 * e2)
}

/// Exact rational two-tissue `T₂` contrast difference `E₂b - E₂a`.
pub fn two_tissue_t2_contrast_rat(e2a: Rat, e2b: Rat) -> Rat {
    e2b - e2a
}

/// Normalised two-tissue `T₂` contrast `exp(-TE / T₂b) - exp(-TE / T₂a)`.
pub fn two_tissue_t2_contrast(t2a: f64, t2b: f64, te: f64) -> f64 {
    (-te / t2b).exp() - (-te / t2a).exp()
}

/// Optimal echo time maximising two-tissue `T₂` contrast (`0 < T₂a < T₂b`):
/// `TE_opt = (T₂a T₂b / (T₂b - T₂a)) ln(T₂b / T₂a)`.
pub fn opt_t2_contrast_te(t2a: f64, t2b: f64) -> f64 {
    (t2a * t2b / (t2b - t2a)) * (t2b / t2a).ln()
}

/// Representative 3.0 T intracranial tissues tabulated in `NeuroImaging.Radiology.Contrasts`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum BrainTissue3T {
    /// Subcutaneous fat.
    Fat,
    /// Cerebral white matter.
    WhiteMatter,
    /// Cerebral grey matter.
    GreyMatter,
    /// Arterial blood.
    ArterialBlood,
    /// Cerebrospinal fluid.
    Csf,
}

/// Nominal 3.0 T `T₁` in seconds (`NeuroImaging.Radiology.t1Nominal3TQ`).
pub fn t1_nominal_3t_rat(t: BrainTissue3T) -> Rat {
    match t {
        BrainTissue3T::Fat => Rat::new(371, 1_000),
        BrainTissue3T::WhiteMatter => Rat::new(832, 1_000),
        BrainTissue3T::GreyMatter => Rat::new(1_331, 1_000),
        BrainTissue3T::ArterialBlood => Rat::new(1_650, 1_000),
        BrainTissue3T::Csf => Rat::new(4_163, 1_000),
    }
}

/// Nominal 3.0 T `T₂` in seconds (`NeuroImaging.Radiology.t2Nominal3TQ`).
pub fn t2_nominal_3t_rat(t: BrainTissue3T) -> Rat {
    match t {
        BrainTissue3T::Fat => Rat::new(133, 1_000),
        BrainTissue3T::WhiteMatter => Rat::new(80, 1_000),
        BrainTissue3T::GreyMatter => Rat::new(110, 1_000),
        BrainTissue3T::ArterialBlood => Rat::new(275, 1_000),
        BrainTissue3T::Csf => Rat::from_int(2),
    }
}
