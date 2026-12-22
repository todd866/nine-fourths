//! Pure-`std` numerical evaluators mirroring the Lean 4 domain bridges under `domains/lean/`.

pub mod cosmology_dark_bulk;
pub mod criticality;
pub mod finite_time_thermo;
pub mod game_theory;
pub mod machine_learning;
pub mod metric_graph_gravity;
pub mod molecular_bio;
pub mod neurophysiology;
pub mod quantum_chemistry;
pub mod quantum_error_correction;
pub mod quantum_horizon;
pub mod turbulence_fluids;

/// Exact SI Boltzmann constant (J/K, 2019 redefinition).
pub const K_B: f64 = 1.380_649e-23;
/// Avogadro constant (mol⁻¹).
pub const N_A: f64 = 6.022_140_76e23;
/// Natural log of 2.
pub const LN_2: f64 = std::f64::consts::LN_2;

/// Minimum Landauer erasure energy (J) for 1 bit at temperature `temp_k` (K).
pub fn landauer_bit(temp_k: f64) -> f64 {
    assert!(temp_k > 0.0, "temperature must be positive");
    K_B * temp_k * LN_2
}

/// Mandatory erasure floor `(m - k)_+ * k_B T ln 2` (matches `S3.bridgeErasureFloor`).
pub fn bridge_erasure_floor(temp_k: f64, m: usize, k: usize) -> f64 {
    let diff = m.saturating_sub(k);
    (diff as f64) * landauer_bit(temp_k)
}

/// Active mediator upkeep effort `α * k * k_B T ln 2` (matches `S9.upkeepEffort`).
pub fn upkeep_effort(temp_k: f64, alpha: f64, k: usize) -> f64 {
    alpha * (k as f64) * landauer_bit(temp_k)
}

/// Combined erasure + upkeep floor (matches `S3.totalBridgeFloor`).
pub fn total_bridge_floor(temp_k: f64, m: usize, alpha: f64, k: usize) -> f64 {
    bridge_erasure_floor(temp_k, m, k) + upkeep_effort(temp_k, alpha, k)
}
