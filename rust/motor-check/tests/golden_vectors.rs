//! Published benchmark values and model-parameter cross-checks for `motor-check`.
//!
//! Published numerical benchmarks cited below are taken strictly from open PubMed abstracts
//! (DOIs verified against `api.crossref.org`); any fitted or illustrative model parameters
//! (assumed PMF where a source gives torque only, drag/kinetic ceiling, catch-bond rates,
//! unit torque, and Ising coupling `J`) are explicitly marked as model parameters, not
//! published experimental data.
//! 1. **E. coli flagellar motor & chimeric Na⁺ motor energetics**:
//!    - *E. coli* H⁺-motor stall torque `τ = 4500 pN·nm` — Berry & Berg (1997), *PNAS* 94:14433,
//!      DOI `10.1073/pnas.94.26.14433`, PMID 9405630 (abstract).
//!    - Chimeric Na⁺-driven motor Na⁺-motive force (SMF) range `53–187 mV` (and single-cell
//!      membrane potential `|V_m| = 140 ± 14 mV` at pH 7.0, which is not an ion-motive force
//!      unless the concentration term vanishes) — Lo, Leake, Pilizota & Berry (2007), *Biophys. J.*
//!      93:294–302, DOI `10.1529/biophysj.106.095265`, PMID 17416615 (abstract).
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
fn golden_ecoli_bfm_energetics_berry1997_and_lo2007_smf() {
    // Condition 1: Berry & Berg (1997) abstract reports E. coli H+-motor stall torque
    // ~4500 pN·nm without a paired PMF. Here `imf_mv = 140.0` is an explicit model PMF
    // parameter (illustrative H+ driving force, not Lo et al.'s chimeric Na+ motor and not
    // an identification of |V_m| with Δp when ΔpH ≠ 0).
    let berry_parametric = IonMotorSpec {
        label: "E. coli BFM (tau = 4500 pN·nm, Berry & Berg 1997; model PMF = 140 mV)".to_string(),
        torque_pn_nm: 4500.0,
        imf_mv: 140.0,
        valence: 1.0,
        reported_ions_per_rev: None,
    };
    let audit_berry = audit_ion_motor(&berry_parametric);
    assert!(audit_berry.second_law_ok);
    // W = 2π * 4500 ≈ 28274.3339 pN·nm; q * Δp = 0.1602176634 * 140 ≈ 22.43047 pN·nm
    // n_min = 28274.3339 / 22.43047 ≈ 1260.532 ions/rev
    assert!((audit_berry.min_ions_per_rev - 1260.532).abs() < 0.02);

    // Stall torque equality round-trip: τ_stall(n_min, Δp, 1) == τ
    let stall_back = ion_stall_torque_pn_nm(audit_berry.min_ions_per_rev, 140.0, 1.0);
    assert!((stall_back - 4500.0).abs() < 1e-9);

    // Second Law violation caught if a model claims too few ions (1000 H+/rev at model Δp = 140 mV)
    let impossible = IonMotorSpec {
        label: "Impossible E. coli BFM claim (1000 H+/rev @ model PMF 140 mV, 4500 pN·nm)"
            .to_string(),
        torque_pn_nm: 4500.0,
        imf_mv: 140.0,
        valence: 1.0,
        reported_ions_per_rev: Some(1000.0),
    };
    let bad = audit_ion_motor(&impossible);
    assert!(!bad.second_law_ok);
    assert!(bad.efficiency.unwrap_or(0.0) > 1.0);

    // Condition 2: Lo et al. (2007) abstract reports chimeric Na+-motor sodium-motive force
    // (SMF, an actual ion-motive force Δp) spanning 53–187 mV. Tested separately with an
    // explicit illustrative model torque (1000 pN·nm), never paired as a Berry & Berg experiment.
    let lo_smf_low = IonMotorSpec {
        label: "Chimeric Na+ motor SMF lower bound (53 mV, Lo et al. 2007; model tau = 1000 pN·nm)"
            .to_string(),
        torque_pn_nm: 1000.0,
        imf_mv: 53.0,
        valence: 1.0,
        reported_ions_per_rev: None,
    };
    let lo_smf_high = IonMotorSpec {
        label: "Chimeric Na+ motor SMF upper bound (187 mV, Lo et al. 2007; model tau = 1000 pN·nm)"
            .to_string(),
        torque_pn_nm: 1000.0,
        imf_mv: 187.0,
        valence: 1.0,
        reported_ions_per_rev: None,
    };
    let audit_lo_low = audit_ion_motor(&lo_smf_low);
    let audit_lo_high = audit_ion_motor(&lo_smf_high);
    assert!(audit_lo_low.second_law_ok && audit_lo_high.second_law_ok);
    // At τ = 1000 pN·nm: n_min(53 mV) ≈ 739.94 ions/rev, n_min(187 mV) ≈ 209.71 ions/rev
    assert!((audit_lo_low.min_ions_per_rev - 739.94).abs() < 0.05);
    assert!((audit_lo_high.min_ions_per_rev - 209.71).abs() < 0.05);
    assert!(audit_lo_high.min_ions_per_rev < audit_lo_low.min_ions_per_rev);
    // Formula check at 187 mV and 4500 pN·nm (pure arithmetic identity, not a paired experiment)
    assert!((min_ions_per_rev(4500.0, 187.0, 1.0) - 943.71).abs() < 0.05);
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
    // Full-revolution mechanical efficiency W / E_in = 2π * 50 / (6 * 80) = 65.45%
    assert!((audit6.efficiency - 0.654_498_469_5).abs() < 1e-6);
    // Dimensionless ratio τ / (n_ATP * ΔG_ATP) without the 2π factor: 50 / (6 * 80) = 10.42%
    // (numerically matches the abstract's ~6–10% upper end; observation on abstract arithmetic
    // only — the paper body may define efficiency differently)
    assert!((audit6.efficiency_missing_two_pi - (50.0 / 480.0)).abs() < 1e-12);

    let spec10 = AtpMotorSpec {
        label: "H. salinarum archaellum (10 ATP/rev)".to_string(),
        torque_pn_nm: 50.0,
        delta_g_atp_pn_nm: 80.0,
        reported_atp_per_rev: 10.0,
    };
    let audit10 = audit_atp_motor(&spec10);
    assert!(audit10.second_law_ok);
    // Full-revolution mechanical efficiency W / E_in = 2π * 50 / (10 * 80) = π / 8 ≈ 39.27%
    assert!((audit10.efficiency - std::f64::consts::FRAC_PI_8).abs() < 1e-12);
    // Dimensionless ratio τ / (n_ATP * ΔG_ATP) without the 2π factor: 50 / (10 * 80) = 6.25%
    // (numerically matches the abstract's ~6–10% lower end; observation on abstract arithmetic only)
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
    // Published benchmarks: 26 steps/rev (Sowa et al. 2005 abstract); E. coli torque–speed curve
    // at 23 °C with knee ~200 Hz and zero-torque speed ~350 Hz (Chen & Berg 2000 abstract,
    // PMID 10653817).
    // Model parameters below (`tau_stall`, `omega_c`, `internal_drag`) are fitted to place the
    // two-step StatorCycle model's zero-torque speed at 350 Hz and knee speed at 200 Hz:
    //   ω_knee / ω_max = 1 / (1 + √r) = 200/350 = 4/7 => √r = 3/4, r = 9/16,
    //   ω_c = ω_max / (1 - r) = 800 Hz, γ = (r / (1 - r)) * (τ_stall / ω_c) = (9/7) * (τ_stall / ω_c).
    let step_angle = TAU / 26.0;
    let tau_stall = 4500.0; // illustrative stall-torque scale (model parameter)
    let omega_c = TAU * 800.0; // fitted kinetic ceiling (model parameter)
    let k_chem = omega_c / step_angle;
    let internal_drag = (tau_stall / omega_c) * (9.0 / 7.0); // fitted drag (model parameter)

    let motor = StatorCycle {
        k_chem,
        step_angle,
        step_free_energy: tau_stall * step_angle,
        internal_drag,
    };

    let w_max = motor.max_speed();
    let w_knee = motor.knee_speed();
    assert!((w_max / TAU - 350.0).abs() < 1e-9);
    assert!((w_knee / TAU - 200.0).abs() < 1e-9);
    assert!(w_knee > 0.5 * w_max && w_knee < w_max);
    // Exact plateau torque at this knee: τ(ω_knee) = (4/7) * τ_stall
    assert!((motor.torque(w_knee) / tau_stall - 4.0 / 7.0).abs() < 1e-9);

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
    // Published benchmark: N_max = 11 stator sites (Reid et al. 2006 abstract); catch-bond
    // mechanism (Nord et al. 2017 abstract).
    // Note: `k_on`, `k_off0`, `alpha`, and `unit_torque` below are illustrative model parameters,
    // not published abstract measurements.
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
    // Cross-check exact 2^N Boltzmann summation against closed-form ising_ring_hill on the grid below.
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

    // E. coli C-ring size N = 34 FliM subunits (Bai et al. 2010); Cluzel et al. (2000) reported
    // an effective Hill coefficient near 10. Here J = 1.15 k_B T is a fitted model parameter
    // (not measured by Cluzel et al.) chosen to place χ_34(J) near 10, while separate monotonicity
    // in N and in J is verified below.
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
