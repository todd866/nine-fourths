//! Gadolinium relaxivity, spoiled GRE turnover, Tofts BBB leakage, DSC perfusion, and ASL.

use crate::rat::Rat;

/// Exact rational longitudinal relaxation rate `R₁(C) = R₁₀ + r₁ C`
/// (`NeuroImaging.Radiology.R1GdQ`).
pub fn r1_gd_rat(r10: Rat, r1: Rat, conc: Rat) -> Rat {
    r10 + r1 * conc
}

/// Exact rational transverse relaxation rate `R₂(C) = R₂₀ + r₂ C`
/// (`NeuroImaging.Radiology.R2GdQ`).
pub fn r2_gd_rat(r20: Rat, r2: Rat, conc: Rat) -> Rat {
    r20 + r2 * conc
}

/// Exact rational `T₁(C) = 1 / (1 / T₁₀ + r₁ C)` (`NeuroImaging.Radiology.T1GdQ`).
pub fn t1_gd_rat(t10: Rat, r1: Rat, conc: Rat) -> Rat {
    Rat::ONE / (Rat::ONE / t10 + r1 * conc)
}

/// Exact rational `T₂(C) = 1 / (1 / T₂₀ + r₂ C)` (`NeuroImaging.Radiology.T2GdQ`).
pub fn t2_gd_rat(t20: Rat, r2: Rat, conc: Rat) -> Rat {
    Rat::ONE / (Rat::ONE / t20 + r2 * conc)
}

/// Floating-point `T₁(C) = 1 / (1 / T₁₀ + r₁ C)`.
pub fn t1_gd(t10: f64, r1: f64, conc: f64) -> f64 {
    1.0 / (1.0 / t10 + r1 * conc)
}

/// Floating-point `T₂(C) = 1 / (1 / T₂₀ + r₂ C)`.
pub fn t2_gd(t20: f64, r2: f64, conc: f64) -> f64 {
    1.0 / (1.0 / t20 + r2 * conc)
}

/// Spoiled GRE signal as a function of gadolinium concentration `C` (`mM`).
#[allow(clippy::too_many_arguments)]
pub fn spgr_gd_signal(
    m0: f64,
    r10: f64,
    r2s0: f64,
    r1: f64,
    r2s: f64,
    alpha: f64,
    tr: f64,
    te: f64,
    conc: f64,
) -> f64 {
    let e1 = (-tr * (r10 + r1 * conc)).exp();
    let e2s = (-te * (r2s0 + r2s * conc)).exp();
    m0 * alpha.sin() * ((1.0 - e1) / (1.0 - e1 * alpha.cos())) * e2s
}

/// Exact turnover concentration for `α = π / 2` spoiled GRE:
/// `C* = (1 / (TR r₁)) ln(1 + (TR r₁) / (TE r₂*)) - R₁₀ / r₁`.
pub fn spgr_gd_turnover_pi_half(r10: f64, r1: f64, r2s: f64, tr: f64, te: f64) -> f64 {
    (1.0 / (tr * r1)) * (1.0 + (tr * r1) / (te * r2s)).ln() - r10 / r1
}

/// Exact rational forward-Euler step for the Tofts BBB leakage ODE
/// (`NeuroImaging.Radiology.toftsStepQ`).
pub fn tofts_step_rat(ktrans: Rat, kep: Rat, dt: Rat, cp: Rat, ct: Rat) -> Rat {
    (Rat::ONE - kep * dt) * ct + ktrans * dt * cp
}

/// Closed-form Tofts uptake for constant arterial plasma concentration `c0`.
pub fn tofts_const_cp(ktrans: f64, kep: f64, c0: f64, t: f64) -> f64 {
    (ktrans * c0 / kep) * (1.0 - (-kep * t).exp())
}

/// Exact rational Central Volume Theorem `MTT = CBV / CBF` (`NeuroImaging.Radiology.mttQ`).
pub fn mtt_rat(cbv: Rat, cbf: Rat) -> Rat {
    cbv / cbf
}

/// Exact rational truncated SVD diagonal pseudoinverse entry
/// (`NeuroImaging.Radiology.tsvdInvQ`).
pub fn tsvd_inv_rat(sigma: Rat, tau: Rat) -> Rat {
    if tau <= sigma {
        sigma.inv()
    } else {
        Rat::ZERO
    }
}

/// Floating-point truncated SVD diagonal pseudoinverse filter.
pub fn tsvd_inv(sigma: f64, tau: f64) -> f64 {
    if sigma >= tau {
        1.0 / sigma
    } else {
        0.0
    }
}

/// Exact rational Alsop et al. (2015) single-compartment pCASL CBF formula
/// (`NeuroImaging.Radiology.alsop2015PCASLCBFQ`).
pub fn alsop2015_pcasl_cbf_rat(
    lambda: Rat,
    delta_si: Rat,
    alpha: Rat,
    t1b: Rat,
    si_pd: Rat,
    e_pld_pos: Rat,
    e_tau: Rat,
) -> Rat {
    (Rat::from_int(6000) * lambda * delta_si * e_pld_pos)
        / (Rat::from_int(2) * alpha * t1b * si_pd * (Rat::ONE - e_tau))
}

/// Floating-point Alsop et al. (2015) single-compartment pCASL CBF formula (`mL / 100 g / min`).
pub fn alsop2015_pcasl_cbf(
    lambda: f64,
    delta_si: f64,
    alpha: f64,
    t1b: f64,
    si_pd: f64,
    pld: f64,
    tau: f64,
) -> f64 {
    (6000.0 * lambda * delta_si * (pld / t1b).exp())
        / (2.0 * alpha * t1b * si_pd * (1.0 - (-tau / t1b).exp()))
}
