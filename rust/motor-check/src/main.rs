//! CLI entry point for `motor-check`.
//!
//! Usage:
//! - `motor-check --golden`: runs published golden-vector thermodynamic audits and prints JSON.
//! - `motor-check <state-diagram.json>`: audits a kinetic state-diagram JSON file for
//!   microreversibility, cycle affinities, and Wegscheider/Haldane closure violations.

use motor_check::energetics::{audit_atp_motor, audit_ion_motor, AtpMotorSpec, IonMotorSpec};
use motor_check::kinetic_cycle::{audit_state_diagram, StateDiagramJson};
use std::env;
use std::fs;
use std::process::ExitCode;

fn run_golden() -> Result<(), String> {
    // Berry & Berg (1997) reports E. coli H+-motor stall torque (~4500 pN·nm) without a paired PMF;
    // 140 mV here is an explicit model PMF parameter (not Lo et al.'s chimeric Na+ motor).
    let ecoli = IonMotorSpec {
        label: "E. coli BFM (tau = 4500 pN·nm, Berry & Berg 1997 PMID 9405630; model PMF = 140 mV)"
            .to_string(),
        torque_pn_nm: 4500.0,
        imf_mv: 140.0,
        valence: 1.0,
        reported_ions_per_rev: None,
    };
    // Lo et al. (2007) reports chimeric Na+-motor SMF range 53–187 mV; torque here is an
    // illustrative model parameter (not reported in the abstract).
    let lo_smf_upper = IonMotorSpec {
        label: "Chimeric Na+ motor SMF upper bound (Delta_p = 187 mV, Lo et al. 2007 PMID 17416615; illustrative tau = 1000 pN·nm)"
            .to_string(),
        torque_pn_nm: 1000.0,
        imf_mv: 187.0,
        valence: 1.0,
        reported_ions_per_rev: None,
    };
    let archaellum_6 = AtpMotorSpec {
        label: "H. salinarum archaellum, 6 ATP/rev (Kinosita et al. 2016, PMID 27564999)"
            .to_string(),
        torque_pn_nm: 50.0,
        delta_g_atp_pn_nm: 80.0,
        reported_atp_per_rev: 6.0,
    };
    let archaellum_10 = AtpMotorSpec {
        label: "H. salinarum archaellum, 10 ATP/rev (Kinosita et al. 2016, PMID 27564999)"
            .to_string(),
        torque_pn_nm: 50.0,
        delta_g_atp_pn_nm: 80.0,
        reported_atp_per_rev: 10.0,
    };

    let payload = serde_json::json!({
        "ion_motor": audit_ion_motor(&ecoli),
        "ion_motor_lo2007_smf": audit_ion_motor(&lo_smf_upper),
        "archaellum_6_atp": audit_atp_motor(&archaellum_6),
        "archaellum_10_atp": audit_atp_motor(&archaellum_10),
    });
    let out = serde_json::to_string_pretty(&payload).map_err(|e| e.to_string())?;
    println!("{out}");
    Ok(())
}

fn run_diagram(path: &str) -> Result<bool, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("failed to read {path}: {e}"))?;
    let diagram: StateDiagramJson =
        serde_json::from_str(&raw).map_err(|e| format!("invalid state-diagram JSON: {e}"))?;
    let report = audit_state_diagram(&diagram)?;
    let out = serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
    println!("{out}");
    Ok(report.violations.is_empty())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("Usage: motor-check (--golden | <state-diagram.json>)");
        return ExitCode::from(2);
    }
    if args[1] == "--golden" {
        match run_golden() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("error: {e}");
                ExitCode::FAILURE
            }
        }
    } else {
        match run_diagram(&args[1]) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::FAILURE,
            Err(e) => {
                eprintln!("error: {e}");
                ExitCode::from(2)
            }
        }
    }
}
