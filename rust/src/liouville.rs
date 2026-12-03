//! Exact Jacobian traces for the Euler–Zeitlin and axisymmetric fields.

use crate::mat::Mat;
use crate::operators::{solve_tracefree_batch, SphereOpsRat, TorusOpsRat};
use crate::rat::Rat;
use crate::rng::SplitMix64;

#[derive(Debug)]
pub struct LiouvilleReport {
    pub lap_trace: [Rat; 3],
    pub friction_divergence: [Rat; 3],
    pub cubic_divergence: Rat,
}

fn random_matrix(n: usize, rng: &mut SplitMix64) -> Mat<Rat> {
    let mut matrix = Mat::zeros(n);
    for i in 0..n {
        for j in 0..n {
            matrix.set(
                i,
                j,
                Rat::new(rng.gen_range_i128(-5, 5), rng.gen_range_i128(1, 5)),
            );
        }
    }
    matrix
}

fn basis(n: usize, tracefree: bool) -> Vec<((usize, usize), Mat<Rat>)> {
    let mut basis = Vec::new();
    for i in 0..n {
        for j in 0..n {
            if tracefree && i == n - 1 && i == j {
                continue;
            }
            let mut e = Mat::unit(n, i, j);
            if tracefree && i == j {
                e.set(n - 1, n - 1, Rat::NEG_ONE);
            }
            basis.push(((i, j), e));
        }
    }
    basis
}

/// Each E_ij or H_i coefficient is read from its (i,j) entry.
fn jacobian_trace(
    basis: &[((usize, usize), Mat<Rat>)],
    derivative: impl Fn(usize, &Mat<Rat>) -> Mat<Rat>,
) -> Rat {
    basis
        .iter()
        .enumerate()
        .fold(Rat::ZERO, |trace, (k, ((i, j), e))| {
            trace + derivative(k, e).get(*i, *j)
        })
}

/// DQ(W)[E] = [Lap^-1 E,W] + [Lap^-1 W,E].
fn quadratic_derivative(
    p: &Mat<Rat>,
    w: &Mat<Rat>,
    inverse_e: &Mat<Rat>,
    e: &Mat<Rat>,
) -> Mat<Rat> {
    Mat::lin(
        &Mat::comm(inverse_e, w),
        &Mat::comm(p, e),
        Rat::ONE,
        Rat::ONE,
    )
}

/// The inviscid Euler and axisymmetric fields have zero Jacobian trace.
fn check_divergences(
    label: &str,
    n: usize,
    lap: impl Fn(&Mat<Rat>) -> Mat<Rat>,
    check_swirl: bool,
    rng: &mut SplitMix64,
) -> Result<(), String> {
    let w_basis = basis(n, true);
    let b_basis = basis(n, false);
    let mut rhs: Vec<_> = w_basis.iter().map(|(_, e)| e.clone()).collect();
    for _ in 0..4 {
        let mut w = random_matrix(n, rng);
        w.add_entry(n - 1, n - 1, -w.trace());
        rhs.push(w);
    }
    let solutions = solve_tracefree_batch(n, lap, &rhs)?;
    let (basis_solutions, state_solutions) = solutions.split_at(w_basis.len());

    for (trial, (w, p)) in rhs[w_basis.len()..].iter().zip(state_solutions).enumerate() {
        let div_q = jacobian_trace(&w_basis, |k, e| {
            quadratic_derivative(p, w, &basis_solutions[k], e)
        });
        if div_q != Rat::ZERO {
            return Err(format!("{label} N={n} trial={trial}: div Q = {div_q}"));
        }

        if check_swirl {
            let b = random_matrix(n, rng);
            let wb = Mat::lin(w, &b, Rat::ONE, Rat::ONE);
            // The diagonal Jacobian blocks are D_W F_W and D_B F_B.
            let div_w = jacobian_trace(&w_basis, |k, e| {
                quadratic_derivative(p, &wb, &basis_solutions[k], e).scale(Rat::NEG_ONE)
            });
            let div_b = jacobian_trace(&b_basis, |_, e| Mat::comm(p, e).scale(Rat::NEG_ONE));
            if div_w + div_b != Rat::ZERO {
                return Err(format!(
                    "{label} N={n} trial={trial}: div F = {div_w} + {div_b}"
                ));
            }
        }
    }
    Ok(())
}

pub fn check_liouville() -> Result<LiouvilleReport, String> {
    let mut rng = SplitMix64::new(0x1100_711E);
    let mut lap_trace = [Rat::ZERO; 3];
    let mut friction_divergence = [Rat::ZERO; 3];
    let nu = Rat::new(2, 3);

    for (i, n) in (3..=5).enumerate() {
        let sphere = SphereOpsRat::new(n);
        check_divergences("sphere", n, |w| sphere.lap(w), true, &mut rng)?;

        // The spectral multiplicities give tr(Lap), and friction scales this trace by -nu.
        let basis = basis(n, true);
        lap_trace[i] = jacobian_trace(&basis, |_, e| sphere.lap(e));
        let spectrum: usize = (1..n).map(|l| (2 * l + 1) * l * (l + 1)).sum();
        friction_divergence[i] = jacobian_trace(&basis, |_, e| sphere.lap(e).scale(-nu));
        if lap_trace[i] != Rat::from_int(spectrum as i128)
            || friction_divergence[i] != -nu * lap_trace[i]
        {
            return Err(format!(
                "sphere N={n}: spectrum trace={spectrum}, measured trace={}, friction divergence={}",
                lap_trace[i], friction_divergence[i]
            ));
        }
    }

    // For the Weyl clock U and shift V, the torus Laplacian is
    // [U,[U^-1,W]] + [V,[V^-1,W]]. Its clock contribution is
    // 2 - (zeta^d + zeta^-d), exactly rational at N = 3, 4, 6.
    // The shift adds 2W minus the forward and backward cyclic shifts.
    for clock in [vec![0, 3, 3], vec![0, 2, 4, 2], vec![0, 1, 3, 4, 3, 1]] {
        let sigma = clock.iter().map(|&c| Rat::from_int(c + 2)).collect();
        let torus = TorusOpsRat::new(sigma, Rat::NEG_ONE);
        check_divergences("torus", torus.n, |w| torus.lap(w), false, &mut rng)?;
    }

    // DG(W)[E] = tr(W^2) E + 2 tr(WE) W. A nonzero value rules out an identically zero polynomial divergence.
    let n = 3;
    let basis = basis(n, true);
    let w = &basis[0].1; // H_0 = diag(1,0,-1)
    let trace_w_squared = Mat::mul(w, w).trace();
    let cubic_divergence = jacobian_trace(&basis, |_, e| {
        let cross = Rat::from_int(2) * Mat::mul(w, e).trace();
        Mat::lin(e, w, trace_w_squared, cross)
    });
    if cubic_divergence == Rat::ZERO {
        return Err("cubic control: expected nonzero divergence at diag(1,0,-1)".into());
    }

    Ok(LiouvilleReport {
        lap_trace,
        friction_divergence,
        cubic_divergence,
    })
}

#[cfg(test)]
mod tests {
    use crate::rat::Rat;

    #[test]
    fn exact_liouville_and_friction_traces_with_control() {
        let report = super::check_liouville().expect("Liouville check failed");
        assert_eq!(report.lap_trace, [36, 120, 300].map(Rat::from_int));
        assert_eq!(
            report.friction_divergence,
            [-24, -80, -200].map(Rat::from_int)
        );
        assert_eq!(report.cubic_divergence, Rat::from_int(20));
    }
}
