//! Weighted metric-graph coupling to delay-period anchor clocks and local horizon area
//! mirroring `Domains.MetricGraphGravity`.

use crate::landauer_bit;
use crate::quantum_horizon::horizon_area_per_bits_m2;

/// Number of anchor ticks registered in `steps` metatime steps for a site with silent delay `delay`.
pub fn delay_anchor_ticks(delay: usize, steps: usize) -> usize {
    let period = delay + 1;
    steps / period
}

/// Evaluates per-node `(ticks, heat_j, horizon_area_m2)` across a weighted metric-graph ring
/// and returns `(node_stats, max_edge_area_gradient_m2_per_m)`.
pub fn evaluate_metric_graph(
    delays: &[usize],
    edge_lengths_m: &[f64],
    bits_per_tick: usize,
    steps: usize,
    temp_k: f64,
) -> (Vec<(usize, f64, f64)>, f64) {
    assert_eq!(delays.len(), edge_lengths_m.len());
    let stats: Vec<(usize, f64, f64)> = delays
        .iter()
        .map(|&d| {
            let ticks = delay_anchor_ticks(d, steps);
            let total_bits = ticks * bits_per_tick;
            let heat = (total_bits as f64) * landauer_bit(temp_k);
            let area = horizon_area_per_bits_m2(total_bits);
            (ticks, heat, area)
        })
        .collect();
    let mut max_grad = 0.0_f64;
    for i in 0..stats.len() {
        let j = (i + 1) % stats.len();
        let len = edge_lengths_m[i];
        assert!(len > 0.0);
        let grad = (stats[i].2 - stats[j].2).abs() / len;
        if grad > max_grad {
            max_grad = grad;
        }
    }
    (stats, max_grad)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_site_delay_zero_vs_two_produces_positive_area_gradient() {
        let (stats, grad) = evaluate_metric_graph(&[0, 2], &[1.0, 1.0], 1, 1, 300.0);
        assert_eq!(stats[0].0, 1);
        assert_eq!(stats[1].0, 0);
        assert!(stats[0].2 > 0.0);
        assert_eq!(stats[1].2, 0.0);
        assert!((grad - horizon_area_per_bits_m2(1)).abs() < 1e-80);
    }

    #[test]
    fn uniform_delays_produce_zero_gradient() {
        let (_, grad) = evaluate_metric_graph(&[1, 1, 1, 1], &[1.0, 2.0, 1.5, 0.5], 2, 10, 300.0);
        assert_eq!(grad, 0.0);
    }
}
