//! Integration tests for reversible high-dimensional metatime self-knowledge runs.

use highd_games::{MetatimeRun, MetatimeSchedule, observe_metatime};

fn base_run(schedule: MetatimeSchedule) -> MetatimeRun {
    MetatimeRun {
        n: 3,
        d: 24,
        gamma: -0.7,
        payoff_sd: 1.0,
        alpha: 0.02,
        beta: 0.15,
        internal_gain: 2.0,
        readout_lr: 0.002,
        nonlinearity: 0.0,
        integrator_dt: 0.05,
        schedule,
        seed: 7,
        burn: 128,
        samples: 512,
    }
}

#[test]
fn lognormal_zero_spread_matches_lockstep_exactly() -> Result<(), Box<dyn std::error::Error>> {
    let lock = observe_metatime(base_run(MetatimeSchedule::Lockstep { dt: 0.2 }))?;
    let ln0 = observe_metatime(base_run(MetatimeSchedule::LogNormal {
        median: 0.2,
        sigma: 0.0,
        max_dt: 50.0,
    }))?;
    for (a, b) in lock.players.iter().zip(&ln0.players) {
        assert_eq!(a.whole.marginal_tv, b.whole.marginal_tv);
        assert_eq!(a.whole.cut_effective_dim, b.whole.cut_effective_dim);
        assert_eq!(
            a.ladder.oracle.expected_accuracy,
            b.ladder.oracle.expected_accuracy
        );
        assert_eq!(a.ladder.own[0].expected_gain, b.ladder.own[0].expected_gain);
        assert!((a.delta_s_mean - 0.2).abs() < 1e-13);
        assert!(a.delta_s_sd < 1e-13);
        assert!(a.max_norm_drift < 1e-11, "norm drift={}", a.max_norm_drift);
        assert!(a.max_energy_drift < 1e-4);
    }
    Ok(())
}

#[test]
fn halving_step_size_reduces_energy_drift_and_preserves_observables()
-> Result<(), Box<dyn std::error::Error>> {
    let coarse = observe_metatime(MetatimeRun {
        integrator_dt: 0.1,
        ..base_run(MetatimeSchedule::LogNormal {
            median: 0.25,
            sigma: 1.0,
            max_dt: 50.0,
        })
    })?;
    let fine = observe_metatime(MetatimeRun {
        integrator_dt: 0.05,
        ..base_run(MetatimeSchedule::LogNormal {
            median: 0.25,
            sigma: 1.0,
            max_dt: 50.0,
        })
    })?;
    for (c, f) in coarse.players.iter().zip(&fine.players) {
        assert!(c.max_energy_drift / f.max_energy_drift > 10.0);
        assert!(
            f.max_norm_drift < 1e-11,
            "fine norm drift={}",
            f.max_norm_drift
        );
        assert!((c.whole.marginal_tv - f.whole.marginal_tv).abs() < 0.03);
        assert!(
            (c.ladder.oracle.expected_accuracy - f.ladder.oracle.expected_accuracy).abs() < 0.02
        );
        assert!((c.whole.cut_effective_dim - f.whole.cut_effective_dim).abs() < 1.0);
    }
    Ok(())
}

#[test]
fn threshold_schedule_produces_state_dependent_intervals_and_full_width_matches_oracle()
-> Result<(), Box<dyn std::error::Error>> {
    let obs = observe_metatime(base_run(MetatimeSchedule::Threshold {
        threshold: 1.0,
        min_dt: 0.1,
        max_dt: 40.0,
    }))?;
    for player in &obs.players {
        assert!(player.delta_s_sd > 0.1);
        assert!(player.delta_s_quantiles[2] > player.delta_s_quantiles[0]);
        assert!(player.threshold_cap_fraction < 0.1);
        assert!(
            player.max_norm_drift < 1e-10,
            "threshold norm drift={}",
            player.max_norm_drift
        );
        assert!(player.max_energy_drift < 1e-4);
        assert!(player.internal_projected.iter().any(|p| p.m == 3));
        let full = player
            .internal_projected
            .last()
            .ok_or("missing full internal projection")?;
        assert_eq!(full.m, 24);
        assert!(
            (full.score.expected_accuracy - player.ladder.oracle.expected_accuracy).abs() < 1e-12
        );
    }
    Ok(())
}

#[test]
fn rejects_invalid_metatime_inputs() {
    assert!(
        observe_metatime(MetatimeRun {
            d: 2,
            n: 3,
            ..base_run(MetatimeSchedule::Lockstep { dt: 0.2 })
        })
        .is_err()
    );
    assert!(
        observe_metatime(MetatimeRun {
            integrator_dt: 0.0,
            ..base_run(MetatimeSchedule::Lockstep { dt: 0.2 })
        })
        .is_err()
    );
    assert!(
        observe_metatime(base_run(MetatimeSchedule::LogNormal {
            median: 0.2,
            sigma: -0.1,
            max_dt: 10.0,
        }))
        .is_err()
    );
    assert!(
        observe_metatime(base_run(MetatimeSchedule::Threshold {
            threshold: 1.0,
            min_dt: 2.0,
            max_dt: 1.0,
        }))
        .is_err()
    );
}
