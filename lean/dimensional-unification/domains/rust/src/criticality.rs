//! Criticality, sloppy-model compression, TUR, and exact 4×4 toroidal 2D Ising FIM evaluator
//! mirroring `Domains.Criticality`.

/// Exact Onsager critical inverse temperature `β_c = ln(1 + √2) / 2` for the 2D square Ising model.
pub fn ising_2d_beta_c() -> f64 {
    (1.0 + 2.0_f64.sqrt()).ln() * 0.5
}

/// Counts how many eigenvalues in a geometric Fisher spectrum `lam0 * r^j` exceed noise floor `eps`.
pub fn count_stiff_modes(lambda0: f64, ratio: f64, eps: f64, total_dims: usize) -> usize {
    assert!(lambda0 > 0.0 && 0.0 < ratio && ratio < 1.0 && eps > 0.0);
    (0..total_dims)
        .filter(|&j| lambda0 * ratio.powi(j as i32) >= eps)
        .count()
}

/// Minimum steady-state entropy production rate from the Thermodynamic Uncertainty Relation:
/// `σ_min = 2 k_B / rel_error^2`, where `rel_error = sqrt(varJ) / J`.
pub fn tur_min_entropy_production(k_b: f64, rel_error: f64) -> f64 {
    assert!(k_b > 0.0 && rel_error > 0.0);
    2.0 * k_b / (rel_error * rel_error)
}

/// Exact 2D Ising correlation length (`ν = 1`): `ξ(δ) = ξ0 / δ`.
pub fn ising_2d_corr_length_nm(xi0_nm: f64, reduced_temp: f64) -> f64 {
    assert!(xi0_nm > 0.0 && reduced_temp > 0.0);
    xi0_nm / reduced_temp
}

/// Pure-`std` symmetric Jacobi eigensolver for a `4×4` real symmetric matrix.
/// Returns eigenvalues sorted in descending order.
pub fn jacobi_eigenvalues_4x4(mut a: [[f64; 4]; 4]) -> [f64; 4] {
    for _ in 0..80 {
        let mut p = 0usize;
        let mut q = 1usize;
        let mut max_off = 0.0_f64;
        for i in 0..4 {
            for j in (i + 1)..4 {
                let v = a[i][j].abs();
                if v > max_off {
                    max_off = v;
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-13 {
            break;
        }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;

        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;

        for r in 0..4 {
            if r != p && r != q {
                let arp = a[r][p];
                let arq = a[r][q];
                let nrp = c * arp - s * arq;
                let nrq = s * arp + c * arq;
                a[r][p] = nrp;
                a[p][r] = nrp;
                a[r][q] = nrq;
                a[q][r] = nrq;
            }
        }
    }
    let mut eigs = [a[0][0], a[1][1], a[2][2], a[3][3]];
    eigs.sort_by(|x, y| y.partial_cmp(x).unwrap_or(std::cmp::Ordering::Equal));
    eigs
}

/// Exact enumeration of the 2D `4×4` toroidal Ising model (`2^16 = 65,536` spin configurations).
///
/// For exponential family `P(s) ∝ exp(θ · φ(s))` with `θ = (β J_h, β J_v, β J_d, β h)` and
/// observables `φ = (E_h, E_v, E_d, M)` (horizontal NN, vertical NN, diagonal NNN, magnetization),
/// the exact Fisher Information Matrix equals the covariance matrix `FIM_{ab} = Cov_P(φ_a, φ_b)`.
///
/// Returns `(eigenvalues_desc, fim_4x4)`.
pub fn exact_ising_4x4_fim(
    beta: f64,
    j_h: f64,
    j_v: f64,
    j_d: f64,
    h: f64,
) -> ([f64; 4], [[f64; 4]; 4]) {
    let theta = [beta * j_h, beta * j_v, beta * j_d, beta * h];
    let n_states: u32 = 1 << 16;

    // First pass: find max log-weight for numerically stable log-sum-exp normalization.
    let mut max_log_w = f64::NEG_INFINITY;
    for state in 0..n_states {
        let mut eh = 0i32;
        let mut ev = 0i32;
        let mut ed = 0i32;
        let mut mag = 0i32;
        for r in 0..4usize {
            let rn = (r + 1) & 3;
            for c in 0..4usize {
                let cn = (c + 1) & 3;
                let cp = (c + 3) & 3;
                let s = if ((state >> (r * 4 + c)) & 1) == 1 { 1 } else { -1 };
                let sh = if ((state >> (r * 4 + cn)) & 1) == 1 { 1 } else { -1 };
                let sv = if ((state >> (rn * 4 + c)) & 1) == 1 { 1 } else { -1 };
                let sd1 = if ((state >> (rn * 4 + cn)) & 1) == 1 { 1 } else { -1 };
                let sd2 = if ((state >> (rn * 4 + cp)) & 1) == 1 { 1 } else { -1 };
                eh += s * sh;
                ev += s * sv;
                ed += s * (sd1 + sd2);
                mag += s;
            }
        }
        let log_w = theta[0] * (eh as f64)
            + theta[1] * (ev as f64)
            + theta[2] * (ed as f64)
            + theta[3] * (mag as f64);
        if log_w > max_log_w {
            max_log_w = log_w;
        }
    }

    // Second pass: accumulate exact partition function, first moments, and second moments.
    let mut z = 0.0_f64;
    let mut mean = [0.0_f64; 4];
    let mut second = [[0.0_f64; 4]; 4];
    for state in 0..n_states {
        let mut eh = 0i32;
        let mut ev = 0i32;
        let mut ed = 0i32;
        let mut mag = 0i32;
        for r in 0..4usize {
            let rn = (r + 1) & 3;
            for c in 0..4usize {
                let cn = (c + 1) & 3;
                let cp = (c + 3) & 3;
                let s = if ((state >> (r * 4 + c)) & 1) == 1 { 1 } else { -1 };
                let sh = if ((state >> (r * 4 + cn)) & 1) == 1 { 1 } else { -1 };
                let sv = if ((state >> (rn * 4 + c)) & 1) == 1 { 1 } else { -1 };
                let sd1 = if ((state >> (rn * 4 + cn)) & 1) == 1 { 1 } else { -1 };
                let sd2 = if ((state >> (rn * 4 + cp)) & 1) == 1 { 1 } else { -1 };
                eh += s * sh;
                ev += s * sv;
                ed += s * (sd1 + sd2);
                mag += s;
            }
        }
        let phi = [eh as f64, ev as f64, ed as f64, mag as f64];
        let log_w = theta[0] * phi[0] + theta[1] * phi[1] + theta[2] * phi[2] + theta[3] * phi[3];
        let w = (log_w - max_log_w).exp();
        z += w;
        for i in 0..4 {
            mean[i] += w * phi[i];
            for j in i..4 {
                second[i][j] += w * phi[i] * phi[j];
            }
        }
    }

    let mut fim = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        mean[i] /= z;
    }
    for i in 0..4 {
        for j in i..4 {
            let cov = second[i][j] / z - mean[i] * mean[j];
            fim[i][j] = cov;
            fim[j][i] = cov;
        }
    }
    let eigs = jacobi_eigenvalues_4x4(fim);
    (eigs, fim)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sloppy_fim_hides_majority_of_interior_modes() {
        let stiff = count_stiff_modes(1.0, 0.5, 1e-4, 100);
        assert_eq!(stiff, 14);
        let sloppy = 100 - stiff;
        assert_eq!(sloppy, 86);
    }

    #[test]
    fn tur_precision_costs_quadratically() {
        let s1 = tur_min_entropy_production(crate::K_B, 0.1);
        let s2 = tur_min_entropy_production(crate::K_B, 0.01);
        assert!(s1 > 0.0);
        assert!(((s2 / s1) - 100.0).abs() < 1e-10);
    }

    #[test]
    fn ising_2d_correlation_diverges_toward_tc() {
        let xi_far = ising_2d_corr_length_nm(1.0, 0.1);
        let xi_near = ising_2d_corr_length_nm(1.0, 0.01);
        assert_eq!(xi_far, 10.0);
        assert_eq!(xi_near, 100.0);
        assert!(xi_near > xi_far);
    }

    #[test]
    fn exact_ising_4x4_fim_is_psd_symmetric_and_sloppy_at_tc() {
        let beta_c = ising_2d_beta_c();
        let (eigs_c, fim_c) = exact_ising_4x4_fim(beta_c, 1.0, 1.0, 0.0, 0.0);
        for i in 0..4 {
            assert!(eigs_c[i] >= -1e-9, "negative eigenvalue: {}", eigs_c[i]);
            for j in 0..4 {
                assert!((fim_c[i][j] - fim_c[j][i]).abs() < 1e-10);
            }
        }
        let trace: f64 = (0..4).map(|i| fim_c[i][i]).sum();
        let eig_sum: f64 = eigs_c.iter().sum();
        assert!((trace - eig_sum).abs() < 1e-9);
        assert!(
            eigs_c[0] / eigs_c[3] > 10.0,
            "expected strong sloppy ratio > 10, got {}",
            eigs_c[0] / eigs_c[3]
        );

        let (_, fim_hot) = exact_ising_4x4_fim(0.1, 1.0, 1.0, 0.0, 0.0);
        let (_, fim_cold) = exact_ising_4x4_fim(1.2, 1.0, 1.0, 0.0, 0.0);
        // Energy variance Var(E_h + E_v) ∝ C_V peaks sharply near Onsager β_c,
        // while at h = 0 low-T Var(M) saturates at N^2 = 256 (bimodal ±M ground states).
        let var_e = |f: [[f64; 4]; 4]| f[0][0] + f[1][1] + 2.0 * f[0][1];
        let var_e_hot = var_e(fim_hot);
        let var_e_c = var_e(fim_c);
        let var_e_cold = var_e(fim_cold);
        assert!(
            var_e_c > var_e_hot && var_e_c > var_e_cold,
            "expected energy variance peak at critical point: hot={}, tc={}, cold={}",
            var_e_hot,
            var_e_c,
            var_e_cold
        );
        assert!(fim_cold[3][3] > 250.0 && fim_cold[3][3] <= 256.0 + 1e-9);
    }
}
