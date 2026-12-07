//! Exact rational and tolerance-bounded floating-point tests against the live Lean 4
//! golden export (`tests/golden/lean_games_ref.json`), plus CLI and dynamical invariant tests.

use std::process::Command;

use games::core::{
    BimatrixGame, MixedStrategy, SymmetricGame, ZeroSumGame, all_2x2_nash, canonical_2x2_nash,
    col_payoff, row_payoff,
};
use games::game_choice::{
    IndividualSeasonalPayoffs, InstitutionalRegime, RuleSet, Season, SeasonalPolicy,
    analyze_enclosure, attainable_extraction, attainable_extraction_uniform,
    compare_seasonal_switching, is_stay_equilibrium, max_take_allocation, participation_payoff,
    seasonal_hunt_family,
};
use games::json::{JsonValue as Json, parse_json};
use games::replicator::{
    ExactPotentialGame, check_baum_eagon_step, discrete_replicator_orbit, integrate_replicator_rk4,
    is_interior_ess, kl_div_strategies, replicator_rhs,
};
use games::rps::{
    RpsRegime, classify_rps_regime, cyclic_rps, rps_center, rps_center_payoff, rps_dist_sq,
    rps_kl_deriv, rps_kl_deriv_coeff, rps_payoff_gap, rps_trajectory,
};
use games::{Rational, RationalMatrix};

const FIXTURE: &str = include_str!("golden/lean_games_ref.json");
const KL_TOL: f64 = 1e-12;

fn field<'a>(value: &'a Json, key: &str) -> &'a Json {
    &value.as_object().expect("JSON object")[key]
}

fn list(value: &Json) -> &[Json] {
    value.as_array().expect("JSON array")
}

fn integer(value: &Json) -> i128 {
    value.as_i128().expect("JSON integer")
}

fn boolean(value: &Json) -> bool {
    value.as_bool().expect("JSON bool")
}

fn rational(value: &Json) -> Rational {
    let num = integer(field(value, "num"));
    let den = integer(field(value, "den"));
    let q = Rational::new(num, den).expect("canonical rational");
    assert_eq!((q.num(), q.den()), (num, den), "Lean canonical (num, den)");
    q
}

fn rational_vec(value: &Json) -> Vec<Rational> {
    list(value).iter().map(rational).collect()
}

fn rational_matrix(value: &Json) -> RationalMatrix {
    let rows: Vec<Vec<Rational>> = list(value).iter().map(rational_vec).collect();
    RationalMatrix::from_rows(&rows).expect("valid matrix")
}

fn format_rat(q: Rational) -> String {
    if q.den() == 1 {
        format!("{}", q.num())
    } else {
        format!("{}/{}", q.num(), q.den())
    }
}

fn format_vec(vs: &[Rational]) -> String {
    vs.iter()
        .map(|&q| format_rat(q))
        .collect::<Vec<_>>()
        .join(",")
}

fn format_matrix(m: &RationalMatrix) -> String {
    (0..m.rows())
        .map(|r| {
            (0..m.cols())
                .map(|c| format_rat(m.get(r, c).expect("entry")))
                .collect::<Vec<_>>()
                .join(",")
        })
        .collect::<Vec<_>>()
        .join(";")
}

fn fixture() -> Json {
    let doc = parse_json(FIXTURE).expect("valid Lean golden JSON");
    assert_eq!(field(&doc, "schema").as_str(), Some("games_lean_golden_v1"));
    doc
}

fn cli(args: &[&str]) -> Json {
    let output = Command::new(env!("CARGO_BIN_EXE_games"))
        .args(args)
        .output()
        .expect("run games binary");
    assert!(
        output.status.success(),
        "{args:?} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty(), "unexpected stderr for {args:?}");
    parse_json(&String::from_utf8(output.stdout).expect("UTF-8 stdout")).expect("valid JSON")
}

#[test]
fn lean_core_bimatrix_zerosum_and_eval() {
    let doc = fixture();
    let core = field(&doc, "core");

    // 1. 2x2 Bimatrix Nash equilibria (bit-for-bit exact rationals + CLI match).
    let bimatrix_cases = list(field(core, "bimatrix_2x2"));
    assert_eq!(bimatrix_cases.len(), 6);
    for case in bimatrix_cases {
        let name = field(case, "name").as_str().expect("name");
        let u1 = rational_matrix(field(case, "u1"));
        let u2 = rational_matrix(field(case, "u2"));
        let game = BimatrixGame::new(u1.clone(), u2.clone()).expect("bimatrix");

        let canon = canonical_2x2_nash(&game).expect("canonical 2x2 NE");
        assert!(game.is_nash(&canon.row, &canon.col).expect("is_nash"));
        let exp_canon = field(case, "canonical");
        assert_eq!(
            canon.row.probs(),
            rational_vec(field(exp_canon, "row")),
            "{name}"
        );
        assert_eq!(
            canon.col.probs(),
            rational_vec(field(exp_canon, "col")),
            "{name}"
        );
        assert_eq!(
            canon.row_payoff,
            rational(field(exp_canon, "row_payoff")),
            "{name}"
        );
        assert_eq!(
            canon.col_payoff,
            rational(field(exp_canon, "col_payoff")),
            "{name}"
        );
        assert_eq!(
            canon.is_pure,
            boolean(field(exp_canon, "is_pure")),
            "{name}"
        );

        let all = all_2x2_nash(&game).expect("all 2x2 NE");
        let exp_all = list(field(case, "equilibria"));
        assert_eq!(all.len(), exp_all.len(), "{name}");
        for (got, exp) in all.iter().zip(exp_all.iter()) {
            assert!(game.is_nash(&got.row, &got.col).expect("is_nash"));
            assert_eq!(got.row.probs(), rational_vec(field(exp, "row")), "{name}");
            assert_eq!(got.col.probs(), rational_vec(field(exp, "col")), "{name}");
            assert_eq!(got.row_payoff, rational(field(exp, "row_payoff")), "{name}");
            assert_eq!(got.col_payoff, rational(field(exp, "col_payoff")), "{name}");
            assert_eq!(got.is_pure, boolean(field(exp, "is_pure")), "{name}");
        }

        // Cross-check CLI `games nash bimatrix`.
        let u1_s = format_matrix(&u1);
        let u2_s = format_matrix(&u2);
        let cli_res = cli(&["nash", "bimatrix", &u1_s, &u2_s]);
        assert_eq!(field(&cli_res, "canonical"), exp_canon, "CLI {name}");
        assert_eq!(
            field(&cli_res, "equilibria"),
            field(case, "equilibria"),
            "CLI {name}"
        );
    }

    // 2. Zero-sum minimax games (exact rationals + saddle certificate + CLI).
    let zs_cases = list(field(core, "zero_sum"));
    assert_eq!(zs_cases.len(), 6);
    for case in zs_cases {
        let name = field(case, "name").as_str().expect("name");
        let m = rational_matrix(field(case, "matrix"));
        let game = ZeroSumGame::new(m.clone()).expect("zero sum");
        let sol = game.minimax().expect("minimax");
        let exp_v = rational(field(case, "value"));
        assert_eq!(sol.value, exp_v, "minimax value {name}");
        assert_eq!(
            sol.row.probs(),
            rational_vec(field(case, "row")),
            "row {name}"
        );
        assert_eq!(
            sol.col.probs(),
            rational_vec(field(case, "col")),
            "col {name}"
        );
        // Verify exact saddle-point inequalities and bimatrix Nash equivalence.
        for i in 0..game.rows() {
            assert!(row_payoff(&m, i, &sol.col).expect("row payoff") <= sol.value);
        }
        for j in 0..game.cols() {
            assert!(col_payoff(&m, &sol.row, j).expect("col payoff") >= sol.value);
        }
        let bimatrix = game.to_bimatrix().expect("to_bimatrix");
        assert!(bimatrix.is_nash(&sol.row, &sol.col).expect("is_nash"));

        let m_s = format_matrix(&m);
        let cli_res = cli(&["nash", "zerosum", &m_s]);
        assert_eq!(
            rational(field(&cli_res, "value")),
            exp_v,
            "CLI value {name}"
        );
        assert_eq!(
            rational_vec(field(&cli_res, "row")),
            sol.row.probs(),
            "CLI row {name}"
        );
        assert_eq!(
            rational_vec(field(&cli_res, "col")),
            sol.col.probs(),
            "CLI col {name}"
        );
    }

    // 3. Mixed payoff and best-response evaluations.
    for case in list(field(core, "evaluations")) {
        let u1 = rational_matrix(field(case, "u1"));
        let u2 = rational_matrix(field(case, "u2"));
        let p = MixedStrategy::new(rational_vec(field(case, "p"))).expect("p");
        let q = MixedStrategy::new(rational_vec(field(case, "q"))).expect("q");
        let u1_s = format_matrix(&u1);
        let u2_s = format_matrix(&u2);
        let p_s = format_vec(p.probs());
        let q_s = format_vec(q.probs());
        let cli_res = cli(&["nash", "eval", &u1_s, &u2_s, &p_s, &q_s]);
        assert_eq!(
            rational(field(&cli_res, "row_expected_payoff")),
            rational(field(case, "row_expected_payoff"))
        );
        assert_eq!(
            rational(field(&cli_res, "col_expected_payoff")),
            rational(field(case, "col_expected_payoff"))
        );
        assert_eq!(
            rational_vec(field(&cli_res, "row_pure_payoffs")),
            rational_vec(field(case, "row_pure_payoffs"))
        );
        assert_eq!(
            rational_vec(field(&cli_res, "col_pure_payoffs")),
            rational_vec(field(case, "col_pure_payoffs"))
        );
        assert_eq!(
            boolean(field(&cli_res, "is_row_best_response")),
            boolean(field(case, "is_row_best_response"))
        );
        assert_eq!(
            boolean(field(&cli_res, "is_col_best_response")),
            boolean(field(case, "is_col_best_response"))
        );
        assert_eq!(
            boolean(field(&cli_res, "is_nash")),
            boolean(field(case, "is_nash"))
        );
    }
}

#[test]
fn lean_replicator_discrete_kl_and_potential() {
    let doc = fixture();
    let rep = field(&doc, "replicator");

    // 1. Exact rational discrete replicator trajectories & RHS.
    for case in list(field(rep, "discrete")) {
        let name = field(case, "name").as_str().expect("name");
        let m = rational_matrix(field(case, "matrix"));
        let game = SymmetricGame::new(m.clone()).expect("sym game");
        let x0 = MixedStrategy::new(rational_vec(field(case, "x0"))).expect("x0");
        let steps = usize::try_from(integer(field(case, "steps"))).expect("steps");
        let orbit = discrete_replicator_orbit(&game, &x0, steps).expect("orbit");
        let exp_orbit = list(field(case, "orbit"));
        assert_eq!(orbit.len(), exp_orbit.len(), "{name}");
        for (idx, (state, exp)) in orbit.iter().zip(exp_orbit.iter()).enumerate() {
            assert_eq!(
                state.probs(),
                rational_vec(field(exp, "state")),
                "{name} step {idx}"
            );
            assert_eq!(
                game.expected_payoff(state, state).expect("mean"),
                rational(field(exp, "mean_payoff")),
                "{name} mean step {idx}"
            );
            let rhs = replicator_rhs(&game, state).expect("rhs");
            assert_eq!(
                rhs,
                rational_vec(field(exp, "rhs")),
                "{name} rhs step {idx}"
            );
            // Verify replicatorRHS_sum_zero.
            let rhs_sum = rhs
                .iter()
                .try_fold(Rational::ZERO, |acc, &v| acc.checked_add(v))
                .expect("sum");
            assert_eq!(rhs_sum, Rational::ZERO, "replicatorRHS_sum_zero");
        }

        // Baum-Eagon discrete fitness-KL inequality for doubly symmetric games.
        if game.is_doubly_symmetric() {
            for state in &orbit[..steps] {
                let chk = check_baum_eagon_step(&game, state).expect("baum-eagon");
                assert!(chk.inequality_holds, "Baum-Eagon failed on {name}");
                if chk.next != *state {
                    assert!(chk.fitness_after > chk.fitness_before);
                }
            }
        }

        // Cross-check CLI `games replicator discrete`.
        let m_s = format_matrix(&m);
        let x0_s = format_vec(x0.probs());
        let steps_s = steps.to_string();
        let cli_res = cli(&["replicator", "discrete", &m_s, &x0_s, &steps_s]);
        let cli_orbit = list(field(&cli_res, "orbit"));
        assert_eq!(cli_orbit.len(), exp_orbit.len());
        for (got, exp) in cli_orbit.iter().zip(exp_orbit.iter()) {
            assert_eq!(field(got, "state"), field(exp, "state"));
            assert_eq!(field(got, "mean_payoff"), field(exp, "mean_payoff"));
        }
    }

    // 2. Lean-proved KL divergence golden vectors (Lean proof error <= 1e-15, Rust checked <= 1e-12).
    for case in list(field(rep, "kl_exact")) {
        let name = field(case, "name").as_str().expect("name");
        let p = MixedStrategy::new(rational_vec(field(case, "p"))).expect("p");
        let q = MixedStrategy::new(rational_vec(field(case, "q"))).expect("q");
        let expected = rational(field(case, "kl_div")).to_f64();
        let actual = kl_div_strategies(&p, &q).expect("kl_div");
        assert!(
            (actual - expected).abs() <= KL_TOL * expected.abs().max(1.0),
            "{name}: actual={actual:.17e}, expected={expected:.17e}"
        );
    }

    // 3. Exact potential games, improving steps, and entrance bound |image(-Phi)| - 1.
    for case in list(field(rep, "potential")) {
        let name = field(case, "name").as_str().expect("name");
        let u1 = rational_matrix(field(case, "u1"));
        let u2 = rational_matrix(field(case, "u2"));
        let phi = rational_matrix(field(case, "phi"));
        let pot_game = ExactPotentialGame::from_bimatrix(&u1, &u2, &phi).expect("potential game");
        let exp_bound = usize::try_from(integer(field(case, "step_bound"))).expect("bound");
        assert_eq!(pot_game.nash_step_bound(), exp_bound, "{name}");

        let u1_s = format_matrix(&u1);
        let u2_s = format_matrix(&u2);
        let phi_s = format_matrix(&phi);

        for orb_case in list(field(case, "orbits")) {
            let start: Vec<usize> = list(field(orb_case, "start"))
                .iter()
                .map(|v| usize::try_from(integer(v)).expect("idx"))
                .collect();
            let got = pot_game.improving_orbit(&start).expect("orbit");
            assert!(got.reached_pure_nash, "{name} {start:?}");
            assert!(got.steps_taken <= exp_bound, "{name} {start:?}");
            let exp_steps = list(field(orb_case, "steps"));
            assert_eq!(got.profiles.len(), exp_steps.len(), "{name} {start:?}");
            for (idx, (prof, exp)) in got.profiles.iter().zip(exp_steps.iter()).enumerate() {
                let exp_prof: Vec<usize> = list(field(exp, "profile"))
                    .iter()
                    .map(|v| usize::try_from(integer(v)).expect("idx"))
                    .collect();
                assert_eq!(prof, &exp_prof, "{name} step {idx}");
                assert_eq!(got.potentials[idx], rational(field(exp, "potential")));
                assert_eq!(
                    pot_game.is_pure_nash(prof).expect("is_pure_nash"),
                    boolean(field(exp, "is_pure_nash"))
                );
            }
            // Verify CLI `games replicator potential`.
            let start_s = format!("{},{}", start[0], start[1]);
            let cli_res = cli(&["replicator", "potential", &u1_s, &u2_s, &phi_s, &start_s]);
            assert_eq!(
                usize::try_from(integer(field(&cli_res, "step_bound"))).expect("bound"),
                exp_bound
            );
            assert!(boolean(field(&cli_res, "reached_pure_nash")));
            assert_eq!(field(&cli_res, "orbit"), field(orb_case, "steps"));
        }
    }
}

#[test]
fn lean_rps_regimes_and_trajectories() {
    let doc = fixture();
    let rps_cases = list(field(&doc, "rps"));
    assert_eq!(rps_cases.len(), 11);

    for case in rps_cases {
        let t = rational(field(case, "t"));
        let a = rational(field(case, "a"));
        let b = rational(field(case, "b"));
        let regime = classify_rps_regime(t, a, b).expect("regime");
        assert_eq!(
            regime.as_str(),
            field(case, "regime").as_str().expect("str")
        );
        let game = cyclic_rps(t, a, b).expect("cyclic_rps");
        let center = rps_center().expect("center");
        assert!(game.is_symmetric_nash(&center).expect("center is sym NE"));
        assert_eq!(
            is_interior_ess(&game, &center).expect("is_interior_ess"),
            boolean(field(case, "center_is_ess"))
        );
        assert_eq!(
            rps_center_payoff(t, a, b).expect("center payoff"),
            rational(field(case, "center_payoff"))
        );
        assert_eq!(
            rps_kl_deriv_coeff(t, a, b).expect("coeff"),
            rational(field(case, "kl_deriv_coeff"))
        );

        for ev in list(field(case, "evaluations")) {
            let x = MixedStrategy::new(rational_vec(field(ev, "state"))).expect("state");
            assert_eq!(
                rps_dist_sq(&x).expect("dsq"),
                rational(field(ev, "dist_sq"))
            );
            assert_eq!(
                rps_payoff_gap(t, a, b, &x).expect("gap"),
                rational(field(ev, "payoff_gap"))
            );
            assert_eq!(
                rps_kl_deriv(t, a, b, &x).expect("kl_deriv"),
                rational(field(ev, "kl_deriv"))
            );
        }
    }

    // Continuous trajectory verification in all three regimes.
    let x0 = [0.5, 0.3, 0.2];
    let dt = 0.02;
    let steps = 50;

    // Convergent ESS (tie = -1/5): D_KL strictly decreases, kl_deriv < 0.
    let conv = rps_trajectory(
        Rational::new(-1, 5).expect("rat"),
        Rational::ONE,
        Rational::ONE,
        x0,
        dt,
        steps,
    )
    .expect("conv traj");
    for w in conv.windows(2) {
        assert!(w[1].kl_div < w[0].kl_div, "KL must strictly descend");
        assert!(w[0].kl_deriv < 0.0);
    }

    // Zero-sum conserved (tie = 0): D_KL and product conserved.
    let zero = rps_trajectory(Rational::ZERO, Rational::ONE, Rational::ONE, x0, dt, steps)
        .expect("zero traj");
    let kl0 = zero[0].kl_div;
    let prod0 = zero[0].product;
    for pt in &zero {
        assert!((pt.kl_div - kl0).abs() < 1e-8, "KL drift in zero-sum RPS");
        assert!(
            (pt.product - prod0).abs() < 1e-8,
            "product drift in zero-sum RPS"
        );
        assert_eq!(pt.kl_deriv, 0.0);
    }

    // Divergent boundary (tie = 1/5): D_KL strictly increases, kl_deriv > 0.
    let div = rps_trajectory(
        Rational::new(1, 5).expect("rat"),
        Rational::ONE,
        Rational::ONE,
        x0,
        dt,
        steps,
    )
    .expect("div traj");
    for w in div.windows(2) {
        assert!(w[1].kl_div > w[0].kl_div, "KL must strictly ascend");
        assert!(w[0].kl_deriv > 0.0);
    }

    // Interior ESS continuous trajectory CLI test (`games replicator ess` and `games rps`).
    let cli_rps = cli(&["rps", "-1/5", "1", "1", "1/2,3/10,1/5", "0.02", "10"]);
    assert_eq!(
        field(&cli_rps, "regime").as_str(),
        Some(RpsRegime::ConvergentEss.as_str())
    );
    assert!(boolean(field(&cli_rps, "center_is_ess")));
    assert_eq!(list(field(&cli_rps, "trajectory")).len(), 11);

    let cli_ess = cli(&[
        "replicator",
        "ess",
        "-1/5,-1,1;1,-1/5,-1;-1,1,-1/5",
        "1/3,1/3,1/3",
        "1/2,3/10,1/5",
        "0.02",
        "10",
    ]);
    assert!(boolean(field(&cli_ess, "is_interior_ess")));
    let ess_traj = list(field(&cli_ess, "trajectory"));
    assert_eq!(ess_traj.len(), 11);
    let first_kl = field(&ess_traj[0], "kl_div").as_f64().expect("kl");
    let last_kl = field(&ess_traj[10], "kl_div").as_f64().expect("kl");
    assert!(last_kl < first_kl);

    // Check numerical d/dt D_KL agrees with analytical kl_deriv along an ESS trajectory.
    let game = cyclic_rps(
        Rational::new(-1, 5).expect("rat"),
        Rational::ONE,
        Rational::ONE,
    )
    .expect("game");
    let center = rps_center().expect("center");
    let fine = integrate_replicator_rk4(&game, &center, &x0, 1e-3, 10).expect("fine");
    let num_deriv = (fine[2].kl_div - fine[0].kl_div) / 2e-3;
    assert!((num_deriv - fine[1].kl_deriv).abs() < 1e-7);
}

#[test]
fn lean_game_choice_exit_enclosure_seasonal_and_regimes() {
    let doc = fixture();
    let gc = field(&doc, "game_choice");

    // 1. Exit caps.
    for case in list(field(gc, "exit_caps")) {
        let name = field(case, "name").as_str().expect("name");
        let leader = usize::try_from(integer(field(case, "leader"))).expect("leader");
        let surplus = rational(field(case, "surplus"));
        let outside = rational_vec(field(case, "outside"));
        let payoffs = rational_vec(field(case, "payoffs"));

        let cap = attainable_extraction(leader, surplus, &outside).expect("cap");
        assert_eq!(
            cap,
            rational(field(case, "attainable_extraction")),
            "{name}"
        );
        let alloc = max_take_allocation(leader, surplus, &outside).expect("alloc");
        assert_eq!(
            alloc,
            rational_vec(field(case, "max_take_allocation")),
            "{name}"
        );
        // Sharpness: sum(alloc) == surplus and IR holds.
        let alloc_sum = alloc
            .iter()
            .try_fold(Rational::ZERO, |a, &b| a.checked_add(b))
            .expect("sum");
        assert_eq!(alloc_sum, surplus);
        assert!(is_stay_equilibrium(leader, &alloc, &outside).expect("sharp IR"));
        assert_eq!(
            is_stay_equilibrium(leader, &payoffs, &outside).expect("ir"),
            boolean(field(case, "is_stay_equilibrium")),
            "{name}"
        );

        let cli_res = cli(&[
            "exit",
            "cap",
            &leader.to_string(),
            &format_rat(surplus),
            &format_vec(&outside),
            &format_vec(&payoffs),
        ]);
        assert_eq!(
            rational(field(&cli_res, "attainable_extraction")),
            cap,
            "CLI {name}"
        );
        assert_eq!(
            boolean(field(&cli_res, "is_stay_equilibrium")),
            boolean(field(case, "is_stay_equilibrium"))
        );
        assert_eq!(
            boolean(field(&cli_res, "within_budget")),
            boolean(field(case, "within_budget"))
        );
        assert_eq!(
            boolean(field(&cli_res, "leader_within_cap")),
            boolean(field(case, "leader_within_cap"))
        );
    }

    // Uniform specialization check.
    assert_eq!(
        attainable_extraction_uniform(4, Rational::from_int(20), Rational::from_int(3)).expect("u"),
        Rational::from_int(11)
    );
    assert_eq!(
        participation_payoff(Rational::from_int(5), Rational::from_int(3), true),
        Rational::from_int(5)
    );
    assert_eq!(
        participation_payoff(Rational::from_int(5), Rational::from_int(3), false),
        Rational::from_int(3)
    );

    // 2. Enclosure gains.
    for case in list(field(gc, "enclosures")) {
        let name = field(case, "name").as_str().expect("name");
        let leader = usize::try_from(integer(field(case, "leader"))).expect("leader");
        let surplus = rational(field(case, "surplus"));
        let before = rational_vec(field(case, "outside_before"));
        let after = rational_vec(field(case, "outside_after"));
        let analysis = analyze_enclosure(leader, surplus, &before, &after).expect("enclosure");

        assert_eq!(
            analysis.extraction_before,
            rational(field(case, "extraction_before")),
            "{name}"
        );
        assert_eq!(
            analysis.extraction_after,
            rational(field(case, "extraction_after")),
            "{name}"
        );
        assert_eq!(
            analysis.enclosure_gain,
            rational(field(case, "enclosure_gain")),
            "{name}"
        );
        assert_eq!(
            analysis
                .extraction_after
                .checked_sub(analysis.extraction_before)
                .expect("diff"),
            analysis.enclosure_gain
        );
        assert_eq!(
            analysis.strictly_raised_by_weakening,
            boolean(field(case, "strictly_raised_by_weakening")),
            "{name}"
        );
        assert_eq!(
            analysis.complete_enclosure_extraction,
            rational(field(case, "complete_enclosure_extraction"))
        );
        assert_eq!(
            analysis.complete_enclosure_gain,
            rational(field(case, "complete_enclosure_gain"))
        );

        let cli_res = cli(&[
            "exit",
            "enclosure",
            &leader.to_string(),
            &format_rat(surplus),
            &format_vec(&before),
            &format_vec(&after),
        ]);
        assert_eq!(
            rational(field(&cli_res, "enclosure_gain")),
            analysis.enclosure_gain
        );
        assert_eq!(
            boolean(field(&cli_res, "strictly_raised_by_weakening")),
            analysis.strictly_raised_by_weakening
        );
    }

    // 3. Seasonal switching with switching cost.
    for case in list(field(gc, "seasonal")) {
        let name = field(case, "name").as_str().expect("name");
        let payoffs = IndividualSeasonalPayoffs {
            disp_egal: rational(field(case, "disp_egal")),
            disp_hier: rational(field(case, "disp_hier")),
            agg_egal: rational(field(case, "agg_egal")),
            agg_hier: rational(field(case, "agg_hier")),
        };
        let cost = rational(field(case, "switch_cost"));
        let cmp = compare_seasonal_switching(payoffs, cost).expect("compare");

        assert_eq!(
            cmp.always_egalitarian,
            rational(field(case, "always_egalitarian")),
            "{name}"
        );
        assert_eq!(
            cmp.always_hierarchical,
            rational(field(case, "always_hierarchical")),
            "{name}"
        );
        assert_eq!(
            cmp.seasonal_switch,
            rational(field(case, "seasonal_switch")),
            "{name}"
        );
        assert_eq!(
            cmp.agg_hierarchy_gain,
            rational(field(case, "agg_hierarchy_gain")),
            "{name}"
        );
        assert_eq!(
            cmp.disp_egalitarian_gain,
            rational(field(case, "disp_egalitarian_gain")),
            "{name}"
        );
        assert_eq!(
            cmp.switch_beats_egalitarian,
            boolean(field(case, "switch_beats_egalitarian")),
            "{name}"
        );
        assert_eq!(
            cmp.switch_beats_hierarchical,
            boolean(field(case, "switch_beats_hierarchical")),
            "{name}"
        );
        assert_eq!(
            cmp.switch_dominates_both,
            boolean(field(case, "switch_dominates_both")),
            "{name}"
        );

        let spec = format_vec(&[
            payoffs.disp_egal,
            payoffs.disp_hier,
            payoffs.agg_egal,
            payoffs.agg_hier,
        ]);
        let cli_res = cli(&["exit", "seasonal", &spec, &format_rat(cost)]);
        let ind = &list(field(&cli_res, "individuals"))[0];
        assert_eq!(
            rational(field(ind, "seasonal_switch")),
            cmp.seasonal_switch,
            "CLI {name}"
        );
        assert_eq!(
            boolean(field(&cli_res, "all_dominate_both")),
            cmp.switch_dominates_both
        );
    }

    // 4. Single-season underdetermination & latent-option indistinguishability.
    let fam = seasonal_hunt_family(3);
    let fixed_h = InstitutionalRegime::new(
        vec![RuleSet::Hierarchical],
        SeasonalPolicy::ALWAYS_HIERARCHICAL,
    )
    .expect("fixed_h");
    let fixed_e = InstitutionalRegime::new(
        vec![RuleSet::Egalitarian],
        SeasonalPolicy::ALWAYS_EGALITARIAN,
    )
    .expect("fixed_e");
    let switching = InstitutionalRegime::new(
        vec![RuleSet::Egalitarian, RuleSet::Hierarchical],
        SeasonalPolicy::SEASONAL_SWITCH,
    )
    .expect("switching");
    let latent = InstitutionalRegime::new(
        vec![RuleSet::Egalitarian, RuleSet::Hierarchical],
        SeasonalPolicy::ALWAYS_HIERARCHICAL,
    )
    .expect("latent");

    assert_ne!(fixed_h.menu(), switching.menu());
    assert_eq!(
        fixed_h.observe_season(&fam, Season::Aggregation),
        switching.observe_season(&fam, Season::Aggregation)
    );
    assert_eq!(
        fixed_e.observe_season(&fam, Season::Dispersal),
        switching.observe_season(&fam, Season::Dispersal)
    );
    assert!(switching.observes_switch());
    assert!(switching.menu().len() >= 2);
    assert_ne!(fixed_h.menu(), latent.menu());
    assert_eq!(
        fixed_h.observe_season(&fam, Season::Dispersal),
        latent.observe_season(&fam, Season::Dispersal)
    );
    assert_eq!(
        fixed_h.observe_season(&fam, Season::Aggregation),
        latent.observe_season(&fam, Season::Aggregation)
    );
}

#[test]
fn cli_rejects_invalid_inputs_without_json_output() {
    for args in [
        &["nash"][..],
        &["nash", "bimatrix", "1,2;3,4", "1,2,3;4,5,6"],
        &["nash", "zerosum", "1/0,2;3,4"],
        &["replicator", "discrete", "0,1;1,0", "1/2,1/2", "1"],
        &[
            "replicator",
            "potential",
            "1,0;0,1",
            "0,1;1,0",
            "1,0;0,1",
            "0,0",
        ],
        &["rps", "0", "1", "1", "1/2,1/2", "0.05", "5"],
        &["exit", "cap", "5", "10", "1,2,3"],
        &["exit", "enclosure", "0", "10", "1,2", "1,2,3"],
        &["exit", "seasonal", "4,2,2", "1"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_games"))
            .args(args)
            .output()
            .expect("run games");
        assert!(!output.status.success(), "{args:?} should fail");
        assert!(output.stdout.is_empty(), "{args:?} wrote stdout on error");
        assert!(!output.stderr.is_empty(), "{args:?} missing stderr");
    }
}
