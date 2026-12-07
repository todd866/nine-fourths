//! JSON command-line interface for the `games` crate (`games nash|replicator|rps|exit`).
#![deny(clippy::unwrap_used, clippy::expect_used)]

use std::fmt::Display;
use std::process::ExitCode;
use std::str::FromStr;

use games::core::{
    BimatrixGame, MixedStrategy, NashEquilibrium, SymmetricGame, ZeroSumGame, all_2x2_nash,
    canonical_2x2_nash,
};
use games::game_choice::{
    IndividualSeasonalPayoffs, analyze_enclosure, attainable_extraction,
    compare_seasonal_switching, is_stay_equilibrium, max_take_allocation,
};
use games::json::JsonValue as Json;
use games::replicator::{
    ExactPotentialGame, check_baum_eagon_step, discrete_replicator_orbit, integrate_replicator_rk4,
    is_interior_ess, kl_div_strategies,
};
use games::rps::{
    RpsRegime, classify_rps_regime, rps_center_payoff, rps_kl_deriv_coeff, rps_trajectory,
};
use games::{Error, Rational, RationalMatrix, Result};

const USAGE: &str = "Usage:
  games nash bimatrix <u1> <u2>
  games nash zerosum <matrix>
  games nash eval <u1> <u2> <p> <q>
  games replicator discrete <matrix> <x0> [steps]
  games replicator ess <matrix> <x_star> <x0> [dt] [steps]
  games replicator potential <u1> <u2> <phi> <row,col>
  games rps <tie> [win] [loss] [x0] [dt] [steps]
  games exit cap <leader> <surplus> <outside> [payoffs]
  games exit enclosure <leader> <surplus> <outside_before> <outside_after>
  games exit seasonal <disp_egal,disp_hier,agg_egal,agg_hier[;...]> <switch_cost>

Rationals accept integers or fractions (e.g. 3/2, -1/4).
Matrices are ';'-separated rows of ','-separated rationals.";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if matches!(args.as_slice(), [arg] if arg == "--help" || arg == "-h") {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    match run(&args) {
        Ok(value) => {
            println!("{}", value.to_json_string());
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}\n{USAGE}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<Json> {
    match args {
        [cmd, mode, u1, u2] if cmd == "nash" && mode == "bimatrix" => nash_bimatrix_json(u1, u2),
        [cmd, mode, matrix] if cmd == "nash" && mode == "zerosum" => nash_zerosum_json(matrix),
        [cmd, u1, u2] if cmd == "nash" => nash_bimatrix_json(u1, u2),
        [cmd, mode, u1, u2, p, q] if cmd == "nash" && mode == "eval" => {
            nash_eval_json(u1, u2, p, q)
        }
        [cmd, mode, matrix, x0] if cmd == "replicator" && mode == "discrete" => {
            replicator_discrete_json(matrix, x0, 1)
        }
        [cmd, mode, matrix, x0, steps] if cmd == "replicator" && mode == "discrete" => {
            replicator_discrete_json(matrix, x0, parse(steps, "steps")?)
        }
        [cmd, mode, matrix, x_star, x0] if cmd == "replicator" && mode == "ess" => {
            replicator_ess_json(matrix, x_star, x0, 0.05, 20)
        }
        [cmd, mode, matrix, x_star, x0, dt, steps] if cmd == "replicator" && mode == "ess" => {
            replicator_ess_json(matrix, x_star, x0, parse(dt, "dt")?, parse(steps, "steps")?)
        }
        [cmd, mode, u1, u2, phi, start] if cmd == "replicator" && mode == "potential" => {
            replicator_potential_json(u1, u2, phi, start)
        }
        [cmd, tie] if cmd == "rps" => rps_json(tie, "1", "1", "1/2,3/10,1/5", 0.05, 20),
        [cmd, tie, win, loss] if cmd == "rps" => rps_json(tie, win, loss, "1/2,3/10,1/5", 0.05, 20),
        [cmd, tie, win, loss, x0, dt, steps] if cmd == "rps" => {
            rps_json(tie, win, loss, x0, parse(dt, "dt")?, parse(steps, "steps")?)
        }
        [cmd, mode, leader, surplus, outside] if cmd == "exit" && mode == "cap" => {
            exit_cap_json(parse(leader, "leader")?, surplus, outside, None)
        }
        [cmd, mode, leader, surplus, outside, payoffs] if cmd == "exit" && mode == "cap" => {
            exit_cap_json(parse(leader, "leader")?, surplus, outside, Some(payoffs))
        }
        [cmd, mode, leader, surplus, before, after] if cmd == "exit" && mode == "enclosure" => {
            exit_enclosure_json(parse(leader, "leader")?, surplus, before, after)
        }
        [cmd, mode, spec, cost] if cmd == "exit" && mode == "seasonal" => {
            exit_seasonal_json(spec, cost)
        }
        _ => Err(Error::InvalidInput(
            "invalid command or argument count".into(),
        )),
    }
}

fn parse<T: FromStr>(text: &str, name: &str) -> Result<T>
where
    T::Err: Display,
{
    text.trim()
        .parse()
        .map_err(|error| Error::InvalidInput(format!("invalid {name} {text:?}: {error}")))
}

fn parse_rational(text: &str, name: &str) -> Result<Rational> {
    let trimmed = text.trim();
    if let Some((num_s, den_s)) = trimmed.split_once('/') {
        let num: i128 = parse(num_s, name)?;
        let den: i128 = parse(den_s, name)?;
        Rational::new(num, den)
    } else {
        let num: i128 = parse(trimmed, name)?;
        Ok(Rational::from_int(num))
    }
}

fn parse_rational_vec(text: &str, name: &str) -> Result<Vec<Rational>> {
    if text.trim().is_empty() {
        return Err(Error::InvalidInput(format!("{name} must not be empty")));
    }
    text.split(',')
        .map(|part| parse_rational(part, name))
        .collect()
}

fn parse_f64_or_rational_vec(text: &str, name: &str) -> Result<Vec<f64>> {
    if text.trim().is_empty() {
        return Err(Error::InvalidInput(format!("{name} must not be empty")));
    }
    text.split(',')
        .map(|part| {
            let trimmed = part.trim();
            if trimmed.contains('/') {
                Ok(parse_rational(trimmed, name)?.to_f64())
            } else {
                let v: f64 = parse(trimmed, name)?;
                if !v.is_finite() {
                    return Err(Error::InvalidInput(format!("{name} must be finite")));
                }
                Ok(v)
            }
        })
        .collect()
}

fn parse_matrix(text: &str, name: &str) -> Result<RationalMatrix> {
    if text.trim().is_empty() {
        return Err(Error::InvalidInput(format!("{name} must not be empty")));
    }
    let rows: Vec<Vec<Rational>> = text
        .split(';')
        .map(|row| parse_rational_vec(row, name))
        .collect::<Result<_>>()?;
    RationalMatrix::from_rows(&rows)
}

fn object<const N: usize>(fields: [(&str, Json); N]) -> Json {
    Json::Object(
        fields
            .into_iter()
            .map(|(key, val)| (key.into(), val))
            .collect(),
    )
}

fn array(items: impl IntoIterator<Item = Json>) -> Json {
    Json::Array(items.into_iter().collect())
}

fn rational_json(q: Rational) -> Json {
    object([
        ("num", Json::Int128(q.num())),
        ("den", Json::Int128(q.den())),
    ])
}

fn strategy_json(s: &MixedStrategy) -> Json {
    array(s.probs().iter().copied().map(rational_json))
}

fn nash_eq_json(eq: &NashEquilibrium) -> Json {
    object([
        ("row", strategy_json(&eq.row)),
        ("col", strategy_json(&eq.col)),
        ("row_payoff", rational_json(eq.row_payoff)),
        ("col_payoff", rational_json(eq.col_payoff)),
        ("is_pure", Json::Bool(eq.is_pure)),
    ])
}

fn nash_bimatrix_json(u1_s: &str, u2_s: &str) -> Result<Json> {
    let u1 = parse_matrix(u1_s, "u1")?;
    let u2 = parse_matrix(u2_s, "u2")?;
    let game = BimatrixGame::new(u1, u2)?;
    let canonical = canonical_2x2_nash(&game)?;
    let all = all_2x2_nash(&game)?;
    Ok(object([
        ("canonical", nash_eq_json(&canonical)),
        ("equilibria", array(all.iter().map(nash_eq_json))),
    ]))
}

fn nash_zerosum_json(matrix_s: &str) -> Result<Json> {
    let matrix = parse_matrix(matrix_s, "matrix")?;
    let game = ZeroSumGame::new(matrix)?;
    let sol = game.minimax()?;
    Ok(object([
        ("row", strategy_json(&sol.row)),
        ("col", strategy_json(&sol.col)),
        ("value", rational_json(sol.value)),
    ]))
}

fn nash_eval_json(u1_s: &str, u2_s: &str, p_s: &str, q_s: &str) -> Result<Json> {
    let u1 = parse_matrix(u1_s, "u1")?;
    let u2 = parse_matrix(u2_s, "u2")?;
    let game = BimatrixGame::new(u1, u2)?;
    let p = MixedStrategy::new(parse_rational_vec(p_s, "p")?)?;
    let q = MixedStrategy::new(parse_rational_vec(q_s, "q")?)?;
    let row_payoffs = game.row_pure_payoffs(&q)?;
    let col_payoffs = game.col_pure_payoffs(&p)?;
    Ok(object([
        (
            "row_expected_payoff",
            rational_json(game.row_expected_payoff(&p, &q)?),
        ),
        (
            "col_expected_payoff",
            rational_json(game.col_expected_payoff(&p, &q)?),
        ),
        (
            "row_pure_payoffs",
            array(row_payoffs.into_iter().map(rational_json)),
        ),
        (
            "col_pure_payoffs",
            array(col_payoffs.into_iter().map(rational_json)),
        ),
        (
            "is_row_best_response",
            Json::Bool(game.is_row_best_response(&p, &q)?),
        ),
        (
            "is_col_best_response",
            Json::Bool(game.is_col_best_response(&p, &q)?),
        ),
        ("is_nash", Json::Bool(game.is_nash(&p, &q)?)),
    ]))
}

fn replicator_discrete_json(matrix_s: &str, x0_s: &str, steps: usize) -> Result<Json> {
    let matrix = parse_matrix(matrix_s, "matrix")?;
    let game = SymmetricGame::new(matrix)?;
    let start = MixedStrategy::new(parse_rational_vec(x0_s, "x0")?)?;
    let orbit = discrete_replicator_orbit(&game, &start, steps)?;
    let doubly_symmetric = game.is_doubly_symmetric();

    let mut orbit_rows = Vec::with_capacity(orbit.len());
    let mut baum_eagon_rows = Vec::new();
    for (idx, state) in orbit.iter().enumerate() {
        let mean_payoff = game.expected_payoff(state, state)?;
        let kl_from_prev = if idx == 0 {
            Json::Null
        } else {
            Json::Float(kl_div_strategies(state, &orbit[idx - 1])?)
        };
        orbit_rows.push(object([
            ("step", Json::Uint(idx as u64)),
            ("state", strategy_json(state)),
            ("mean_payoff", rational_json(mean_payoff)),
            ("kl_from_prev", kl_from_prev),
        ]));
        if doubly_symmetric && idx < steps {
            let chk = check_baum_eagon_step(&game, state)?;
            baum_eagon_rows.push(object([
                ("step", Json::Uint(idx as u64)),
                ("fitness_before", rational_json(chk.fitness_before)),
                ("fitness_after", rational_json(chk.fitness_after)),
                ("kl_step", Json::Float(chk.kl_step)),
                ("lower_bound", Json::Float(chk.lower_bound)),
                ("inequality_holds", Json::Bool(chk.inequality_holds)),
            ]));
        }
    }
    Ok(object([
        ("doubly_symmetric", Json::Bool(doubly_symmetric)),
        ("steps", Json::Uint(steps as u64)),
        ("orbit", array(orbit_rows)),
        ("baum_eagon", array(baum_eagon_rows)),
    ]))
}

fn replicator_ess_json(
    matrix_s: &str,
    x_star_s: &str,
    x0_s: &str,
    dt: f64,
    steps: usize,
) -> Result<Json> {
    let matrix = parse_matrix(matrix_s, "matrix")?;
    let game = SymmetricGame::new(matrix)?;
    let x_star = MixedStrategy::new(parse_rational_vec(x_star_s, "x_star")?)?;
    let x0 = parse_f64_or_rational_vec(x0_s, "x0")?;
    let ess = is_interior_ess(&game, &x_star)?;
    let traj = integrate_replicator_rk4(&game, &x_star, &x0, dt, steps)?;
    let rows = traj.into_iter().map(|pt| {
        object([
            ("t", Json::Float(pt.t)),
            ("state", array(pt.state.into_iter().map(Json::Float))),
            ("kl_div", Json::Float(pt.kl_div)),
            ("kl_deriv", Json::Float(pt.kl_deriv)),
            ("mean_payoff", Json::Float(pt.mean_payoff)),
        ])
    });
    Ok(object([
        ("is_interior_ess", Json::Bool(ess)),
        ("x_star", strategy_json(&x_star)),
        ("trajectory", array(rows)),
    ]))
}

fn replicator_potential_json(u1_s: &str, u2_s: &str, phi_s: &str, start_s: &str) -> Result<Json> {
    let u1 = parse_matrix(u1_s, "u1")?;
    let u2 = parse_matrix(u2_s, "u2")?;
    let phi = parse_matrix(phi_s, "phi")?;
    let pot_game = ExactPotentialGame::from_bimatrix(&u1, &u2, &phi)?;
    let start_parts: Vec<usize> = start_s
        .split(',')
        .map(|p| parse(p, "start index"))
        .collect::<Result<_>>()?;
    let orbit = pot_game.improving_orbit(&start_parts)?;
    let mut rows = Vec::with_capacity(orbit.profiles.len());
    for (profile, potential) in orbit.profiles.iter().zip(orbit.potentials.iter()) {
        rows.push(object([
            (
                "profile",
                array(profile.iter().map(|&idx| Json::Uint(idx as u64))),
            ),
            ("potential", rational_json(*potential)),
            ("is_pure_nash", Json::Bool(pot_game.is_pure_nash(profile)?)),
        ]));
    }
    Ok(object([
        ("step_bound", Json::Uint(orbit.step_bound as u64)),
        ("steps_taken", Json::Uint(orbit.steps_taken as u64)),
        ("reached_pure_nash", Json::Bool(orbit.reached_pure_nash)),
        ("orbit", array(rows)),
    ]))
}

fn rps_json(
    tie_s: &str,
    win_s: &str,
    loss_s: &str,
    x0_s: &str,
    dt: f64,
    steps: usize,
) -> Result<Json> {
    let t = parse_rational(tie_s, "tie")?;
    let a = parse_rational(win_s, "win")?;
    let b = parse_rational(loss_s, "loss")?;
    let x0_vec = parse_f64_or_rational_vec(x0_s, "x0")?;
    let x0: [f64; 3] = x0_vec
        .try_into()
        .map_err(|_| Error::InvalidInput("rps x0 requires exactly 3 probabilities".into()))?;
    let regime = classify_rps_regime(t, a, b)?;
    let center_payoff = rps_center_payoff(t, a, b)?;
    let kl_deriv_coeff = rps_kl_deriv_coeff(t, a, b)?;
    let traj = rps_trajectory(t, a, b, x0, dt, steps)?;
    let rows = traj.into_iter().map(|pt| {
        object([
            ("t", Json::Float(pt.t)),
            ("state", array(pt.state.into_iter().map(Json::Float))),
            ("kl_div", Json::Float(pt.kl_div)),
            ("kl_deriv", Json::Float(pt.kl_deriv)),
            ("dist_sq", Json::Float(pt.dist_sq)),
            ("product", Json::Float(pt.product)),
        ])
    });
    Ok(object([
        ("t", rational_json(t)),
        ("a", rational_json(a)),
        ("b", rational_json(b)),
        ("regime", Json::String(regime.as_str().into())),
        (
            "center_is_ess",
            Json::Bool(regime == RpsRegime::ConvergentEss),
        ),
        ("center_payoff", rational_json(center_payoff)),
        ("kl_deriv_coeff", rational_json(kl_deriv_coeff)),
        ("trajectory", array(rows)),
    ]))
}

fn exit_cap_json(
    leader: usize,
    surplus_s: &str,
    outside_s: &str,
    payoffs_s: Option<&str>,
) -> Result<Json> {
    let surplus = parse_rational(surplus_s, "surplus")?;
    let outside = parse_rational_vec(outside_s, "outside")?;
    let cap = attainable_extraction(leader, surplus, &outside)?;
    let alloc = max_take_allocation(leader, surplus, &outside)?;
    let mut fields = vec![
        ("leader".to_string(), Json::Uint(leader as u64)),
        ("surplus".to_string(), rational_json(surplus)),
        (
            "outside".to_string(),
            array(outside.iter().copied().map(rational_json)),
        ),
        ("attainable_extraction".to_string(), rational_json(cap)),
        (
            "max_take_allocation".to_string(),
            array(alloc.into_iter().map(rational_json)),
        ),
    ];
    if let Some(ps) = payoffs_s {
        let payoffs = parse_rational_vec(ps, "payoffs")?;
        let ir = is_stay_equilibrium(leader, &payoffs, &outside)?;
        let mut sum = Rational::ZERO;
        for &p in &payoffs {
            sum = sum.checked_add(p)?;
        }
        let within_budget = sum <= surplus;
        let leader_within_cap = payoffs[leader] <= cap;
        fields.push(("is_stay_equilibrium".to_string(), Json::Bool(ir)));
        fields.push(("payoff_sum".to_string(), rational_json(sum)));
        fields.push(("within_budget".to_string(), Json::Bool(within_budget)));
        fields.push((
            "leader_within_cap".to_string(),
            Json::Bool(leader_within_cap),
        ));
    }
    Ok(Json::Object(fields.into_iter().collect()))
}

fn exit_enclosure_json(
    leader: usize,
    surplus_s: &str,
    before_s: &str,
    after_s: &str,
) -> Result<Json> {
    let surplus = parse_rational(surplus_s, "surplus")?;
    let before = parse_rational_vec(before_s, "outside_before")?;
    let after = parse_rational_vec(after_s, "outside_after")?;
    let analysis = analyze_enclosure(leader, surplus, &before, &after)?;
    Ok(object([
        ("leader", Json::Uint(leader as u64)),
        ("surplus", rational_json(surplus)),
        (
            "extraction_before",
            rational_json(analysis.extraction_before),
        ),
        ("extraction_after", rational_json(analysis.extraction_after)),
        ("enclosure_gain", rational_json(analysis.enclosure_gain)),
        (
            "strictly_raised_by_weakening",
            Json::Bool(analysis.strictly_raised_by_weakening),
        ),
        (
            "complete_enclosure_extraction",
            rational_json(analysis.complete_enclosure_extraction),
        ),
        (
            "complete_enclosure_gain",
            rational_json(analysis.complete_enclosure_gain),
        ),
    ]))
}

fn exit_seasonal_json(spec_s: &str, cost_s: &str) -> Result<Json> {
    let switch_cost = parse_rational(cost_s, "switch_cost")?;
    let mut comparisons = Vec::new();
    let mut all_dominate = true;
    for row_s in spec_s.split(';') {
        let vals = parse_rational_vec(row_s, "seasonal payoffs")?;
        if vals.len() != 4 {
            return Err(Error::InvalidInput(
                "each individual seasonal specification requires 4 values: disp_egal,disp_hier,agg_egal,agg_hier".into(),
            ));
        }
        let payoffs = IndividualSeasonalPayoffs {
            disp_egal: vals[0],
            disp_hier: vals[1],
            agg_egal: vals[2],
            agg_hier: vals[3],
        };
        let cmp = compare_seasonal_switching(payoffs, switch_cost)?;
        if !cmp.switch_dominates_both {
            all_dominate = false;
        }
        comparisons.push(object([
            ("always_egalitarian", rational_json(cmp.always_egalitarian)),
            (
                "always_hierarchical",
                rational_json(cmp.always_hierarchical),
            ),
            ("seasonal_switch", rational_json(cmp.seasonal_switch)),
            ("agg_hierarchy_gain", rational_json(cmp.agg_hierarchy_gain)),
            (
                "disp_egalitarian_gain",
                rational_json(cmp.disp_egalitarian_gain),
            ),
            (
                "switch_beats_egalitarian",
                Json::Bool(cmp.switch_beats_egalitarian),
            ),
            (
                "switch_beats_hierarchical",
                Json::Bool(cmp.switch_beats_hierarchical),
            ),
            (
                "switch_dominates_both",
                Json::Bool(cmp.switch_dominates_both),
            ),
        ]));
    }
    Ok(object([
        ("switch_cost", rational_json(switch_cost)),
        ("individuals", array(comparisons)),
        ("all_dominate_both", Json::Bool(all_dominate)),
    ]))
}
