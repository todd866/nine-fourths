//! Regression checks with analytic fixed-point and period-four examples.

use highd_games::{Exponent, Game, Learning, Regime, Run, observe, observe_ladder};

fn settings() -> Run {
    Run {
        initial_seed: 7,
        measurement_seed: 19,
        burn: 1024,
        samples: 1024,
        max_period: 128,
        history: 2,
    }
}

#[test]
fn asymmetric_map_and_projected_jacobian() -> Result<(), Box<dyn std::error::Error>> {
    let game = Game::new(
        3,
        vec![1., 2., 3., -4., 2., 1., 3., 0., 1.],
        vec![4., 1., 0., 7., 2., -3., 1., 5., 2.],
    )?;
    let learning = Learning::new(0.2, 0.7)?;
    let start = [0.0; 6];
    let step = game.step(learning, &start, None)?;
    // Alice's raw row means are 2, -1/3, 4/3; Bob's are 5/3, 2, 8/3.
    let raw = [2., -1. / 3., 4. / 3., 5. / 3., 2., 8. / 3.];
    for player in 0..2 {
        let index = 3 * player;
        let mean = raw[index..index + 3].iter().sum::<f64>() / 3.;
        for (actual, raw) in step.logits[index..index + 3]
            .iter()
            .zip(&raw[index..index + 3])
        {
            assert!((actual - 0.7 * (raw - mean)).abs() < 1e-14);
        }
    }

    let logits = [1.0, 1.2, -3.1, 0.4, -1.2, 1.1];
    let v = [3.0, 4.0, 2.0, -1.0, -2.0, 2.0];
    let epsilon = 1e-5;
    let displaced = |sign| std::array::from_fn::<_, 6, _>(|i| logits[i] + sign * epsilon * v[i]);
    let plus = game.step(learning, &displaced(1.0), None)?.logits;
    let minus = game.step(learning, &displaced(-1.0), None)?.logits;
    let jv = game
        .step(learning, &logits, Some(&v))?
        .tangent
        .ok_or("missing Jv")?;
    for (i, value) in jv.iter().enumerate() {
        assert!((value - (plus[i] - minus[i]) / (2.0 * epsilon)).abs() < 1e-9);
    }
    Ok(())
}

#[test]
fn matching_pennies_checks_exponent_and_period() -> Result<(), Box<dyn std::error::Error>> {
    let game = Game::new(2, vec![1., -1., -1., 1.], vec![-1., 1., 1., -1.])?;
    let fixed = observe(&game, Learning::new(1.0, 0.5)?, settings())?;
    assert_eq!(fixed.regime, Regime::FixedPoint);
    let Exponent::Finite { mean, halves } = fixed.lyapunov else {
        panic!("expected finite contraction");
    };
    for estimate in [mean, halves[0], halves[1]] {
        assert!((estimate - 0.5_f64.ln()).abs() < 1e-12);
    }

    let cycle = observe(&game, Learning::new(1.0, 12.0)?, settings())?;
    assert_eq!(cycle.regime, Regime::LimitCycle);
    assert_eq!(cycle.period, Some(4));
    for prediction in cycle.prediction {
        assert_eq!(prediction.test_count, 512);
        assert_eq!(prediction.accuracy, 1.0);
        assert_eq!(prediction.base_rate, 0.5);
        assert_eq!(prediction.context_coverage, 1.0);
    }

    let uniform = observe(&game, Learning::new(1.0, 0.0)?, settings())?;
    assert_eq!(uniform.regime, Regime::FixedPoint);
    assert!(matches!(uniform.lyapunov, Exponent::Collapsed));
    assert_eq!(uniform.final_probabilities, vec![0.5; 4]);
    Ok(())
}

#[test]
fn rejects_invalid_inputs() -> Result<(), Box<dyn std::error::Error>> {
    assert!(Game::gaussian(1, 0.0, 0).is_err());
    assert!(Game::gaussian(2, f64::NAN, 0).is_err());
    assert!(Learning::new(0.2, f64::INFINITY).is_err());
    let game = Game::gaussian(2, -1.0, 0)?;
    let learning = Learning::new(0.0, 1.0)?;
    assert!(game.step(learning, &[0.0; 3], None).is_err());
    assert!(game.step(learning, &[0.0; 4], Some(&[0.0; 3])).is_err());
    let invalid = Run {
        max_period: 400,
        ..settings()
    };
    assert!(observe(&game, learning, invalid).is_err());
    Ok(())
}

#[test]
fn ladder_scores_the_same_actions_as_the_legacy_observer() -> Result<(), Box<dyn std::error::Error>>
{
    let game = Game::new(2, vec![1., -1., -1., 1.], vec![-1., 1., 1., -1.])?;
    let (observation, ladders) = observe_ladder(&game, Learning::new(1.0, 12.0)?, settings())?;
    assert_eq!(observation.regime, Regime::LimitCycle);
    for (legacy, ladder) in observation.prediction.iter().zip(ladders) {
        assert_eq!(ladder.test_count, 512);
        assert_eq!(ladder.test_count, legacy.test_count);
        assert_eq!(ladder.base.accuracy, legacy.base_rate);
        assert_eq!(ladder.own[1].accuracy, legacy.accuracy);
        assert_eq!(ladder.own_coverage[1], legacy.context_coverage);
        assert_eq!(ladder.oracle.expected_accuracy, legacy.policy_oracle);
        assert!(ladder.oracle.expected_gain > 0.49);
        assert_eq!(ladder.projected[0].top.accuracy, ladder.oracle.accuracy);
        assert_eq!(ladder.projected[1].random.accuracy, ladder.oracle.accuracy);
    }
    Ok(())
}
