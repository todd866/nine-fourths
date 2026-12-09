//! Published golden vectors and Lean-formula cross-checks for `motor-check`.
//!
//! All published numerical parameters are taken strictly from open PubMed abstracts
//! (DOIs verified against `api.crossref.org`):
//! 1. **E. coli flagellar motor energetics**:
//!    - Stall torque `τ = 4500 pN·nm` — Berry & Berg (1997), *PNAS* 94:14433,
//!      DOI `10.1073/pnas.94.26.14433`, PMID 9405630 (abstract).
//!    - Single-cell membrane potential `|V_m| = 140 ± 14 mV` at pH 7.0 and Na⁺-motive force
//!      range `53–187 mV` — Lo, Leake, Pilizota & Berry (2007), *Biophys. J.* 93:294–302,
//!      DOI `10.1529/biophysj.106.095265`, PMID 17416615 (abstract).
//!    - Torque–speed curve knee `~200 Hz`, zero-torque speed `~350 Hz` at 23 °C — Chen & Berg
//!      (2000), *Biophys. J.* 78:1036–1041, DOI `10.1016/s0006-3495(00)76662-8`, PMID 10653817
//!      (abstract).
//!    - Maximum stator unit count `N_max ≥ 11` — Reid et al. (2006), *PNAS* 103:8066–8071,
//!      DOI `10.1073/pnas.0509932103`, PMID 16698936 (abstract).
//! 2. **Halobacterium salinarum archaellum (ATP-driven)**:
//!    - Torque `τ = 50 pN·nm`, rotation speed `23 ± 5 Hz`, ATP hydrolysis energy
//!      `ΔG_ATP = 80 pN·nm`, `6` (`60°`) or `10` (`36°`) ATP/rev — Kinosita, Uchida, Nakane &
//!      Nishizaka (2016), *Nat. Microbiol.* 1:16148, DOI `10.1038/nmicrobiol.2016.148`,
//!      PMID 27564999 (abstract).
//! 3. **Salmonella enterica hook length**:
//!    - Physiological hook length `55 nm` — Erhardt et al. (2011), *EMBO J.* 30:2948–2961,
//!      DOI `10.1038/emboj.2011.185`, PMID 21654632 (abstract).

use motor_check::cilia_hopf::DyneinOscillator;
use motor_check::conformational_spread::{
    chey_field, coupling_threshold, exact_boltzmann_ring, ising_ring_hill,
};
use motor_check::energetics::{
    audit_atp_motor, audit_ion_motor, ion_stall_torque_pn_nm, min_atp_per_rev, min_ions_per_rev,
    AtpMotorSpec, IonMotorSpec,
};
use motor_check::hook_ruler::StiffRuler;
use motor_check::kinetic_cycle::{
    audit_state_diagram, unicyclic_steady_current, StateDiagramJson,
};
use motor_check::stator_recruitment::BellCatchBond;
use motor_check::torque_speed::StatorCycle;
use motor_check::{ELEMENTARY_CHARGE_PN_NM_PER_MV, KT_298K_PN_NM};
use std::f64::consts::TAU;

#[test]
fn golden_ecoli_bfm_energetics_berry1997_lo2007() {
    // Berry & Berg (1997) abstract: ~4500 pN·nm stall torque.
    // Lo et al. (2007) abstract: V_m = -140 mV at pH 7.0; SMF up to -187 mV.
    let at_140mv = IonMotorSpec {
        label: "E. coli BFM (4500 pN·nm @ 140 mV)".to_string(),
        torque_pn_nm: 4500.0,
        imf_mv: 140.0,
        valence: 1.0,
        reported_ions_per_rev: None,
    };
    let audit_140 = audit_ion_motor(&at_140mv);
    assert!(audit_140.second_law_ok);
    // W = 2π * 4500 ≈ 28274.3339 pN·nm; q * Δp = 0.1602176634 * 140 ≈ 22.43047 pN·nm
    // n_min = 28274.3339 / 22.43047 ≈ 1260.532 ions/rev
    assert!((audit_140.min_ions_per_rev - 1260.532).abs() < 0.02);

    // At 187 mV (upper SMF in Lo et al. 2007 abstract): n_min ≈ 943.71 ions/rev
    let n_min_187 = min_ions_per_rev(4500.0, 187.0, 1.0);
    assert!((n_min_187 - 943.71).abs() < 0.05);
    assert!(n_min_187 < audit_140.min_ions_per_rev);

    // Stall torque equality round-trip: τ_stall(n_min, Δp, 1) == τ
    let stall_back = ion_stall_torque_pn_nm(audit_140.min_ions_per_rev, 140.0, 1.0);
    assert!((stall_back - 4500.0).abs() < 1e-9);

    // Second Law violation caught if a model claims too few ions (e.g. 1000 H+/rev at 140 mV, 4500 pN·nm)
    let impossible = IonMotorSpec {
        label: "Impossible E. coli BFM claim (1000 H+/rev @ 140 mV, 4500 pN·nm)".to_string(),
        torque_pn_nm: 4500.0,
        imf_mv: 140.0,
        valence: 1.0,
        reported_ions_per_rev: Some(1000.0),
    };
    let bad = audit_ion_motor(&impossible);
    assert!(!bad.second_law_ok);
    assert!(bad.efficiency.unwrap_or(0.0) > 1.0);
}

#[test]
fn golden_archaellum_kinosita2016_and_two_pi_audit() {
    // Kinosita et al. (2016) Nat. Microbiol. 1:16148 (PMID 27564999) abstract:
    // torque = 50 pN·nm, ΔG_ATP = 80 pN·nm, n_ATP = 6 (60° steps) or 10 (36° steps).
    let n_min = min_atp_per_rev(50.0, 80.0);
    // 2π * 50 / 80 = 3.9269908... → requires at least 4 ATP/rev
    assert!((n_min - (50.0 * TAU / 80.0)).abs() < 1e-12);
    assert!(n_min > 3.92 && n_min < 3.93);

    let spec6 = AtpMotorSpec {
        label: "H. salinarum archaellum (6 ATP/rev)".to_string(),
        torque_pn_nm: 50.0,
        delta_g_atp_pn_nm: 80.0,
        reported_atp_per_rev: 6.0,
    };
    let audit6 = audit_atp_motor(&spec6);
    assert!(audit6.second_law_ok);
    // True full-revolution efficiency: 2π * 50 / (6 * 80) = 65.45%
    assert!((audit6.efficiency - 0.654_498_469_5).abs() < 1e-6);
    // Per-radian ratio missing 2π: 50 / (6 * 80) = 10.42% (matches abstract's "~6-10%" upper end)
    assert!((audit6.efficiency_missing_two_pi - (50.0 / 480.0)).abs() < 1e-12);

    let spec10 = AtpMotorSpec {
        label: "H. salinarum archaellum (10 ATP/rev)".to_string(),
        torque_pn_nm: 50.0,
        delta_g_atp_pn_nm: 80.0,
        reported_atp_per_rev: 10.0,
    };
    let audit10 = audit_atp_motor(&spec10);
    assert!(audit10.second_law_ok);
    // True full-revolution efficiency: 2π * 50 / (10 * 80) = π / 8 ≈ 39.27%
    assert!((audit10.efficiency - std::f64::consts::FRAC_PI_8).abs() < 1e-12);
    // Per-radian ratio missing 2π: 50 / (10 * 80) = 6.25% (matches abstract's "~6-10%" lower end)
    assert!((audit10.efficiency_missing_two_pi - 0.0625).abs() < 1e-12);

    // 3 ATP/rev at 80 pN·nm/ATP cannot produce 50 pN·nm (240 < 314.16 pN·nm)
    let impossible = AtpMotorSpec {
        label: "Impossible 3 ATP/rev archaellum".to_string(),
        torque_pn_nm: 50.0,
        delta_g_atp_pn_nm: 80.0,
        reported_atp_per_rev: 3.0,
    };
    assert!(!audit_atp_motor(&impossible).second_law_ok);
}

#[test]
fn golden_torque_speed_two_regime_knee() {
    // Parameterise a 26-step/rev stator (Sowa et al. 2005 abstract) matching Chen & Berg (2000)
    // speed scale (~350 Hz = 2π * 350 rad/s ≈ 2199 rad/s) and stall torque (~4500 pN·nm).
    let step_angle = TAU / 26.0;
    let tau_stall = 4500.0;
    let omega_c = 2.0 * std::f64::consts::PI * 380.0; // kinetic ceiling ~380 Hz
    let k_chem = omega_c / step_angle;
    let internal_drag = (tau_stall / omega_c) * (30.0 / 350.0); // gives ω_max = 350 Hz exactly

    let motor = StatorCycle {
        k_chem,
        step_angle,
        step_free_energy: tau_stall * step_angle,
        internal_drag,
    };

    let w_max = motor.max_speed();
    let w_knee = motor.knee_speed();
    assert!((w_max / TAU - 350.0).abs() < 1e-9);
    assert!(w_knee > 0.5 * w_max && w_knee < w_max);
    // Sharp knee: plateau torque at knee stays well above 70% of stall torque
    assert!(motor.torque(w_knee) > 0.7 * tau_stall);

    // Exact inverse checks
    let test_w = 0.4 * w_max;
    assert!((motor.speed(motor.torque(test_w)) - test_w).abs() < 1e-9);

    // Exact two-regime slope separation around knee
    let secant = tau_stall / w_max;
    assert!((-motor.torque_slope(w_knee) - secant).abs() < 1e-9);
    assert!(-motor.torque_slope(0.5 * w_knee) < secant);
    assert!(-motor.torque_slope(0.5 * (w_knee + w_max)) > secant);

    // Mechanical power uniquely maximized at knee_speed
    let p_knee = motor.power(w_knee);
    for frac in [0.1, 0.3, 0.5, 0.7, 0.9] {
        let w = frac * w_max;
        if (w - w_knee).abs() > 1e-6 {
            assert!(motor.power(w) < p_knee);
        }
    }
}

#[test]
fn golden_catch_bond_stator_recruitment_reid2006_nord2017() {
    // N_max = 11 stator sites (Reid et al. 2006 abstract); catch bond (Nord et al. 2017 abstract).
    let model = BellCatchBond {
        n_max: 11,
        k_on: 0.02,
        k_off0: 0.2,
        alpha: 0.5,
        unit_torque: 120.0,
    };
    let n0 = model.eq_stators(0.0);
    let n2 = model.eq_stators(2.0);
    let n8 = model.eq_stators(8.0);
    let n30 = model.eq_stators(30.0);
    assert!(n0 < n2 && n2 < n8 && n8 < n30 && n30 < 11.0);
    assert!(n30 > 10.99);
    assert!(model.eq_torque(0.0) < model.eq_torque(8.0));

    // Slip bond moves in the opposite direction
    assert!(model.slip_bond_eq_stators(0.0) > model.slip_bond_eq_stators(4.0));
}

#[test]
fn golden_conformational_spread_exact_boltzmann_and_hill_scaling() {
    // Cross-check exact 2^N Boltzmann summation against closed-form ising_ring_hill for N = 2..10
    for n in [2usize, 4, 6, 8, 10] {
        for j in [0.0, 0.4, 1.0, 1.5] {
            let (p_coh, hill_boltz) = exact_boltzmann_ring(n, j).unwrap_or((0.0, 0.0));
            let hill_closed = ising_ring_hill(n, j);
            assert!(
                (hill_boltz - hill_closed).abs() < 1e-11,
                "mismatch at N={n}, J={j}: boltz={hill_boltz}, closed={hill_closed}"
            );
            // Finite-N lower bound N * P(coherent) ≤ boltzmannHill ≤ N
            assert!(hill_boltz + 1e-12 >= (n as f64) * p_coh);
            assert!(hill_boltz <= (n as f64) + 1e-12);
        }
        // Coherent switching above coupling_threshold(N, 0.1) guarantees P(coherent) > 0.9
        let j_thr = coupling_threshold(n, 0.1) + 0.05;
        let (p_coh, _) = exact_boltzmann_ring(n, j_thr).unwrap_or((0.0, 0.0));
        assert!(p_coh > 0.9, "expected P(coh) > 0.9 at N={n}, got {p_coh}");
    }

    // E. coli C-ring (N = 34 FliM subunits, Bai et al. 2010): Hill coefficient rises with N and J
    // and reproduces Cluzel et al. (2000) range (~10) near J ≈ 1.15 k_B T.
    let h_n34_j115 = ising_ring_hill(34, 1.15);
    assert!(h_n34_j115 > 9.5 && h_n34_j115 < 10.5);
    assert!(ising_ring_hill(34, 1.15) < ising_ring_hill(34, 1.5));
    assert!(ising_ring_hill(20, 1.5) < ising_ring_hill(34, 1.5));

    // CheY-P binding field increases with concentration when K_CW < K_CCW
    assert!(chey_field(1.0, 10.0, 0.5, 0.5) < chey_field(1.0, 10.0, 0.5, 3.0));
}

#[test]
fn golden_kinetic_cycle_json_audit_and_perpetual_motor_detection() {
    // 1. Equilibrium (zero driving force) 3-state stator cycle satisfying Wegscheider closure
    let eq_json = r#"{
        "name": "Passive 3-state stator (zero PMF)",
        "states": ["Open", "IonBound", "PowerStroke"],
        "transitions": [
            {"from": "Open", "to": "IonBound", "rate": 20.0},
            {"from": "IonBound", "to": "Open", "rate": 10.0},
            {"from": "IonBound", "to": "PowerStroke", "rate": 15.0},
            {"from": "PowerStroke", "to": "IonBound", "rate": 5.0},
            {"from": "PowerStroke", "to": "Open", "rate": 4.0},
            {"from": "Open", "to": "PowerStroke", "rate": 24.0}
        ],
        "zero_driving_force": true
    }"#;
    let eq_diag: StateDiagramJson = serde_json::from_str(eq_json).unwrap_or_else(|e| panic!("{e}"));
    let eq_rep = audit_state_diagram(&eq_diag).unwrap_or_else(|e| panic!("{e}"));
    assert!(eq_rep.cycle_closed);
    assert!(eq_rep.violations.is_empty());
    assert!(eq_rep.max_abs_affinity_kt < 1e-12);

    let (j_eq, a_eq) =
        unicyclic_steady_current(&[20.0, 15.0, 4.0], &[10.0, 5.0, 24.0]).unwrap_or((1.0, 1.0));
    assert!(j_eq.abs() < 1e-12);
    assert!(a_eq.abs() < 1e-12);

    // 2. Driven proton-powered 3-state stator cycle (Δp = 140 mV -> A = e·Δp / k_B T ≈ 5.449)
    let drive_kt = (140.0 * ELEMENTARY_CHARGE_PN_NM_PER_MV) / KT_298K_PN_NM;
    let k_drive = 4.0 * drive_kt.exp();
    let driven_json = format!(
        r#"{{
            "name": "Driven 3-state H+ stator (140 mV)",
            "states": ["Open", "IonBound", "PowerStroke"],
            "transitions": [
                {{"from": "Open", "to": "IonBound", "rate": 20.0}},
                {{"from": "IonBound", "to": "Open", "rate": 10.0}},
                {{"from": "IonBound", "to": "PowerStroke", "rate": 15.0}},
                {{"from": "PowerStroke", "to": "IonBound", "rate": 5.0}},
                {{"from": "PowerStroke", "to": "Open", "rate": {k_drive}}},
                {{"from": "Open", "to": "PowerStroke", "rate": 24.0}}
            ],
            "zero_driving_force": false
        }}"#
    );
    let driven_diag: StateDiagramJson =
        serde_json::from_str(&driven_json).unwrap_or_else(|e| panic!("{e}"));
    let driven_rep = audit_state_diagram(&driven_diag).unwrap_or_else(|e| panic!("{e}"));
    assert!(!driven_rep.cycle_closed);
    assert!(driven_rep.violations.is_empty()); // driving force is explicit, not claimed zero
    assert!((driven_rep.max_abs_affinity_kt - drive_kt).abs() < 1e-9);

    let (j_dr, a_dr) =
        unicyclic_steady_current(&[20.0, 15.0, k_drive], &[10.0, 5.0, 24.0]).unwrap_or((0.0, 0.0));
    assert!(j_dr > 0.0);
    assert!((a_dr - drive_kt).abs() < 1e-9);

    // 3. Broken passive model claiming zero driving force with Wegscheider violation (perpetual motor)
    let broken_json = r#"{
        "name": "Broken passive stator (Wegscheider violation)",
        "states": ["S0", "S1", "S2"],
        "transitions": [
            {"from": "S0", "to": "S1", "rate": 10.0},
            {"from": "S1", "to": "S0", "rate": 1.0},
            {"from": "S1", "to": "S2", "rate": 10.0},
            {"from": "S2", "to": "S1", "rate": 1.0},
            {"from": "S2", "to": "S0", "rate": 10.0},
            {"from": "S0", "to": "S2", "rate": 1.0}
        ],
        "zero_driving_force": true
    }"#;
    let broken_diag: StateDiagramJson =
        serde_json::from_str(broken_json).unwrap_or_else(|e| panic!("{e}"));
    let broken_rep = audit_state_diagram(&broken_diag).unwrap_or_else(|e| panic!("{e}"));
    assert!(!broken_rep.cycle_closed);
    assert_eq!(broken_rep.violations.len(), 1);
    assert!((broken_rep.max_abs_affinity_kt - 1000.0_f64.ln()).abs() < 1e-9);
}

#[test]
fn golden_hook_ruler_and_cilia_hopf() {
    // Salmonella FliK hook ruler: L_R = 55 nm (Erhardt et al. 2011 abstract)
    let soft = StiffRuler {
        ruler_len: 55,
        stiffness: 0.25,
    };
    let stiff = StiffRuler {
        ruler_len: 55,
        stiffness: 0.75,
    };
    assert!(soft.mean_length() >= 55.0);
    assert!(stiff.mean_length() >= 55.0);
    assert!(stiff.variance_length() < soft.variance_length());
    assert!(stiff.tail_prob(5) < soft.tail_prob(5));

    // Cilia dynein sliding-control oscillator: Hopf onset at A_c = K + γ/τ₀
    let osc = DyneinOscillator {
        stiffness: 1.0,
        drag: 1.0,
        nonlin: 1.0,
        recovery: 4.0,
        relax_time: 1.0,
    };
    assert!(osc.satisfies_hopf_regime());
    assert!((osc.crit_activity() - 2.0).abs() < 1e-12);
    assert!(osc.jac_trace(1.5) < 0.0 && osc.jac_det(1.5) > 0.0);
    assert!(osc.jac_trace(2.0).abs() < 1e-12 && osc.jac_det(2.0) > 0.0);
    assert!(osc.jac_trace(2.5) > 0.0 && osc.jac_det(2.5) > 0.0);
    assert!((osc.crit_freq().unwrap_or(0.0) - 3.0_f64.sqrt()).abs() < 1e-12);

    // Static-buckling counterexample (c * τ₀ ≤ γ)
    let buckle = DyneinOscillator {
        stiffness: 1.0,
        drag: 2.0,
        nonlin: 1.0,
        recovery: 1.0,
        relax_time: 1.0,
    };
    assert!(!buckle.satisfies_hopf_regime());
    assert!(buckle.crit_freq().is_none());
}
