//! Computable biological physics functions verified against `NeuroImaging.Bio.Audit` golden vectors.

use crate::rat::Rat;

/// Exact rational GHK permeability-weighted ion ratio (`NeuroImaging.Bio.Membrane.ghkRatioQ`).
#[allow(clippy::too_many_arguments)]
pub fn ghk_ratio_rat(
    p_k: Rat,
    p_na: Rat,
    p_cl: Rat,
    k_o: Rat,
    k_i: Rat,
    na_o: Rat,
    na_i: Rat,
    cl_o: Rat,
    cl_i: Rat,
) -> Rat {
    (p_k * k_o + p_na * na_o + p_cl * cl_i) / (p_k * k_i + p_na * na_i + p_cl * cl_o)
}

/// Exact rational passive membrane time constant `τ = R_m C_m`.
pub fn membrane_tau_rat(r_m: Rat, c_m: Rat) -> Rat {
    r_m * c_m
}

/// Exact rational Rall 3/2 branch check using square roots of diameters:
/// `s_parent³ == ∑ s_j³` (`NeuroImaging.Bio.Cable.rallSqrtCheckQ`).
pub fn rall_sqrt_check_rat(s_parent: Rat, daughters: &[Rat]) -> bool {
    let lhs = s_parent.pow(3);
    let rhs = daughters
        .iter()
        .copied()
        .fold(Rat::ZERO, |acc, s| acc + s.pow(3));
    lhs == rhs
}

/// Exact rational finite cable segment input conductance
/// `G_∞ (G_load + G_∞ tanh l) / (G_∞ + G_load tanh l)`.
pub fn cable_segment_conductance_rat(g_inf: Rat, tanh_l: Rat, g_load: Rat) -> Rat {
    g_inf * (g_load + g_inf * tanh_l) / (g_inf + g_load * tanh_l)
}

/// Exact rational `d`-dimensional free-diffusion mean squared displacement `2 d D t`.
pub fn msd_rat(dim: i128, d: Rat, t: Rat) -> Rat {
    Rat::from_int(2 * dim) * d * t
}

/// Exact rational tortuous extracellular effective diffusivity `D_free / λ²`.
pub fn effective_diffusivity_rat(d_free: Rat, lambda_sq: Rat) -> Rat {
    d_free / lambda_sq
}

/// Exact rational Hill haemoglobin saturation `p^n / (p^n + p50^n)`.
pub fn hill_saturation_rat(po2: Rat, p50: Rat, n: u32) -> Rat {
    let pn = po2.pow(n);
    pn / (pn + p50.pow(n))
}

/// Exact rational oxygen extraction fraction `(C_a - C_v) / C_a`.
pub fn oef_rat(ca: Rat, cv: Rat) -> Rat {
    (ca - cv) / ca
}

/// Exact rational Fick `CMRO₂ = OEF · CBF · C_a`.
pub fn cmro2_rat(oef: Rat, cbf: Rat, ca: Rat) -> Rat {
    oef * cbf * ca
}

/// Exact rational Poiseuille flow divided by `π`: `ΔP R⁴ / (8 μ L)`.
pub fn poiseuille_flow_div_pi_rat(dp: Rat, r: Rat, mu: Rat, len: Rat) -> Rat {
    dp * r.pow(4) / (Rat::from_int(8) * mu * len)
}

/// Exact rational blood volume susceptibility difference `Hct (1 - Y) Δχ_do`.
pub fn delta_chi_blood_rat(hct: Rat, y: Rat, delta_chi_do: Rat) -> Rat {
    hct * (Rat::ONE - y) * delta_chi_do
}

/// Exact rational Balloon–Windkessel baseline Jacobian eigenvalues `(-1/(α(τ₀+τ_v)), -1/τ₀)`.
pub fn balloon_eigenvalues_rat(alpha: Rat, tau0: Rat, tau_v: Rat) -> (Rat, Rat) {
    (-Rat::ONE / (alpha * (tau0 + tau_v)), -Rat::ONE / tau0)
}

/// Exact rational Obata et al. (2004) BOLD signal `V₀ (k₁(1 - q) + k₂(1 - q/v) + k₃(1 - v))`.
pub fn bold_obata_rat(v0: Rat, k1: Rat, k2: Rat, k3: Rat, v: Rat, q: Rat) -> Rat {
    v0 * (k1 * (Rat::ONE - q) + k2 * (Rat::ONE - q / v) + k3 * (Rat::ONE - v))
}

/// Exact rational linearised gradient-echo BOLD change `-TE · ΔR₂*`.
pub fn bold_linear_approx_rat(te: Rat, delta_r2_star: Rat) -> Rat {
    -te * delta_r2_star
}
