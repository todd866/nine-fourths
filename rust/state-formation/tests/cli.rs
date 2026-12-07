//! CLI output and validation tests.

use std::process::Command;

#[test]
fn trace_emits_json_and_rejects_invalid_arguments() -> Result<(), Box<dyn std::error::Error>> {
    let binary = env!("CARGO_BIN_EXE_state-formation");
    let valid = Command::new(binary)
        .args(["trace", "1.66", "0.02", "5"])
        .output()?;
    assert!(valid.status.success());
    let trace: serde_json::Value = serde_json::from_slice(&valid.stdout)?;
    assert_eq!(
        trace["states"]
            .as_array()
            .ok_or("missing trace array")?
            .len(),
        6
    );
    assert_eq!(trace["equilibrium"]["stability"], "stable");

    for args in [
        ["trace", "NaN"],
        ["trace", "-1"],
        ["sweep", "0"],
        ["warnings", "abc"],
    ] {
        let invalid = Command::new(binary).args(args).output()?;
        assert!(!invalid.status.success());
        assert!(invalid.stdout.is_empty());
        assert!(!invalid.stderr.is_empty());
    }
    Ok(())
}
