//! Analytic and numerical checks for the model and its experiments.

use state_formation::{Model, Stability, State, run_sweep, run_warnings};

#[test]
fn equilibria_and_hopf_match_the_model() -> Result<(), &'static str> {
    let invasion = Model::invasion_threshold();
    assert_eq!(invasion, 1.25);
    assert!(!Model::new(invasion)?.equilibrium().coexistence);
    assert_eq!(
        Model::new(invasion)?.equilibrium().stability,
        Stability::Critical
    );
    assert_eq!(Model::new(0.0)?.equilibrium().stability, Stability::Stable);

    let hopf = Model::closed_form_hopf();
    assert!((hopf - 5.0 / 3.0).abs() < 1e-15);
    assert!((hopf - Model::numerical_hopf()).abs() < 1e-14);
    let at_hopf = Model::new(hopf)?.equilibrium();
    assert_eq!(at_hopf.stability, Stability::Critical);
    assert!((at_hopf.state.c - 1.5).abs() < 1e-14);
    assert!((at_hopf.eigenvalues[0].im - 0.125_f64.sqrt()).abs() < 1e-14);
    assert_eq!(at_hopf.eigenvalues[2].re, -0.25);

    for (tightness, expected) in [(1.66, Stability::Stable), (1.67, Stability::Unstable)] {
        let model = Model::new(tightness)?;
        let equilibrium = model.equilibrium();
        let residual = model.derivative(equilibrium.state);
        assert_eq!(equilibrium.stability, expected);
        assert!(residual.c.abs().max(residual.e.abs()).max(residual.m.abs()) < 1e-14);
    }
    Ok(())
}

#[test]
fn rk4_preserves_extractor_free_trajectory_and_checks_domain() -> Result<(), &'static str> {
    let model = Model::new(2.0)?;
    let mut state = State {
        c: 2.0,
        e: 0.0,
        m: 0.8,
    };
    for _ in 0..100 {
        state = model.step(state, 0.02)?;
    }
    assert!((state.c - 4.0 / (1.0 + (-2.0_f64).exp())).abs() < 1e-9);
    assert_eq!(state.e, 0.0);
    assert!((state.m - 0.8 * (-0.5_f64).exp()).abs() < 1e-10);
    assert!(model.step(state, 0.0).is_err());
    assert!(model.step(state, f64::NAN).is_err());
    assert!(model.step(State { c: -1.0, ..state }, 0.02).is_err());
    assert!(model.step(Model::INITIAL, 64.0).is_err());
    assert!(Model::new(f64::INFINITY).is_err());
    assert!(Model::new(-1.0).is_err());
    Ok(())
}

#[test]
fn sweep_resolves_cycles_and_separates_peak_from_average() -> Result<(), &'static str> {
    let sweep = run_sweep(1)?;
    assert_eq!(sweep.rows.len(), 22);
    let row = |tightness| {
        sweep
            .rows
            .iter()
            .find(|row| row.tightness == tightness)
            .ok_or("missing tightness")
    };
    assert!(row(1.45)?.depletion_time.is_none());
    let earlier = row(1.7)?.depletion_time.ok_or("missing early depletion")?;
    let later = row(1.5)?.depletion_time.ok_or("missing late depletion")?;
    assert!(earlier < later);
    assert!(row(2.5)?.peak_monument > row(1.5)?.peak_monument);
    assert!(row(2.5)?.long_run_monument < row(1.5)?.long_run_monument);
    assert!(row(1.66)?.cycle.is_none());
    let near = row(1.668)?.cycle.ok_or("missing near-Hopf cycle")?;
    let far = row(2.5)?.cycle.ok_or("missing large cycle")?;
    assert!((near.period - std::f64::consts::TAU / 0.125_f64.sqrt()).abs() < 0.1);
    assert!(near.amplitude.c > 0.0 && far.amplitude.c > near.amplitude.c);
    for row in sweep.rows {
        assert!((row.long_run_draw - row.long_run_monument).abs() < 1e-5);
    }
    Ok(())
}

#[test]
fn warning_curve_and_detection_are_seeded() -> Result<(), Box<dyn std::error::Error>> {
    let first = run_warnings(20261207)?;
    let repeat = run_warnings(20261207)?;
    assert_eq!(
        serde_json::to_string(&first)?,
        serde_json::to_string(&repeat)?
    );
    let other_seed = run_warnings(20261208)?;
    assert_ne!(first.variance_cutoff, other_seed.variance_cutoff);
    assert_eq!(first.rows[3].variance, other_seed.rows[3].variance);
    for adjacent in first.rows.windows(2) {
        let (lower, upper) = (&adjacent[0], &adjacent[1]);
        assert!(lower.linear_return_time < upper.linear_return_time);
        assert!(lower.autocorrelation < upper.autocorrelation);
        assert!(lower.variance < upper.variance);
    }
    for row in &first.rows {
        assert!((row.measured_return_time / row.linear_return_time - 1.0).abs() < 0.002);
    }
    let baseline = first
        .rows
        .iter()
        .find(|row| row.tightness == first.baseline)
        .ok_or("missing baseline")?;
    assert!(baseline.detection.both < 0.08);
    assert!(
        first
            .detectable_distance_to_hopf
            .is_some_and(|distance| distance > 0.0)
    );
    Ok(())
}
