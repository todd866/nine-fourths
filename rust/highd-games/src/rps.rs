use serde::{Deserialize, Serialize};

use crate::{Error, model::softmax};

type Policies = [[f64; 3]; 2];

/// Parameters for the continuous-time zero-sum rock–paper–scissors learning flow.
#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RpsRun {
    /// Alice's tie payoff; Bob's is its negative. Wins and losses are +1 and -1.
    pub tie: f64,
    /// Initial interior policies for Alice and Bob in rock, paper, scissors order.
    pub initial: Policies,
    /// Duration of a fourth-order symplectic integration step.
    pub dt: f64,
    /// Number of integration steps between successive reported samples.
    pub steps_per_sample: usize,
    /// Number of reported samples after the initial state.
    pub samples: usize,
}

/// Strategy trace and invariant diagnostic for the zero-sum learning flow.
#[derive(Debug, Serialize)]
pub struct RpsTrace {
    /// Initial and subsequent policies in chronological order, Alice then Bob.
    pub policies: Vec<Policies>,
    /// Maximum absolute deviation of the conserved log-policy sum, divided by three.
    pub max_invariant_drift: f64,
}

fn probabilities(logits: &[f64; 3]) -> [f64; 3] {
    let mut policy = [0.0; 3];
    softmax(logits, &mut policy);
    policy
}

fn drift(own: &mut [f64; 3], other: &[f64; 3], tie: f64, dt: f64) {
    let p = probabilities(other);
    for i in 0..3 {
        // Rock loses to paper and beats scissors. Bob uses the opposite tie payoff.
        own[i] += dt * (tie * (p[i] - 1.0 / 3.0) - p[(i + 1) % 3] + p[(i + 2) % 3]);
    }
}

fn leapfrog([alice, bob]: &mut Policies, tie: f64, dt: f64) {
    drift(alice, bob, tie, dt / 2.0);
    drift(bob, alice, -tie, dt);
    drift(alice, bob, tie, dt / 2.0);
}

fn invariant(policies: &Policies) -> f64 {
    -policies.iter().flatten().map(|p| p.ln()).sum::<f64>() / 3.0
}

/// Integrate Sato, Akiyama and Farmer's simultaneous replicator equations in logits.
///
/// Each player's logit derivative depends only on the other's policy, enabling
/// exact split subflows and a fourth-order symmetric composition.
/// # Errors
/// Returns an error for invalid inputs or non-finite or degenerate policies.
pub fn rps(run: RpsRun) -> Result<RpsTrace, Error> {
    if !(-1.0..1.0).contains(&run.tie) || run.tie == -1.0 {
        return Err(Error("tie must be strictly between -1 and 1"));
    }
    if !run.dt.is_finite() || run.dt <= 0.0 || run.steps_per_sample == 0 || run.samples == 0 {
        return Err(Error(
            "dt, samples and steps_per_sample must be positive and finite",
        ));
    }
    if run.initial.iter().any(|p| {
        p.iter().any(|v| !v.is_finite() || *v <= 0.0) || (p.iter().sum::<f64>() - 1.0).abs() > 1e-12
    }) {
        return Err(Error("initial policies must be positive and sum to one"));
    }
    let mut logits = run.initial.map(|p| {
        let logp = p.map(f64::ln);
        let mean = logp.iter().sum::<f64>() / 3.0;
        logp.map(|v| v - mean)
    });
    let c = 2.0_f64.cbrt();
    let outer = run.dt / (2.0 - c);
    let inner = -c * outer;
    let initial = logits.each_ref().map(probabilities);
    let initial_invariant = invariant(&initial);
    let mut policies = vec![initial];
    let mut max_invariant_drift: f64 = 0.0;
    for _ in 0..run.samples {
        for _ in 0..run.steps_per_sample {
            for dt in [outer, inner, outer] {
                leapfrog(&mut logits, run.tie, dt);
            }
        }
        let policy = logits.each_ref().map(probabilities);
        let drift = (invariant(&policy) - initial_invariant).abs();
        if !drift.is_finite() {
            return Err(Error(
                "replicator integration produced a non-finite or degenerate policy",
            ));
        }
        policies.push(policy);
        max_invariant_drift = max_invariant_drift.max(drift);
    }
    Ok(RpsTrace {
        policies,
        max_invariant_drift,
    })
}

#[cfg(test)]
mod tests {
    use super::{RpsRun, rps};

    #[test]
    fn nash_is_stationary_and_split_steps_bound_invariant_drift() -> Result<(), crate::Error> {
        let mut run = RpsRun {
            tie: 0.5,
            initial: [[1.0 / 3.0; 3]; 2],
            dt: 0.05,
            steps_per_sample: 10,
            samples: 100,
        };
        let nash = rps(run)?;
        assert_eq!(nash.policies[100], run.initial);
        run.initial = [[0.5, 0.01, 0.49], [0.5, 0.25, 0.25]];
        let orbit = rps(run)?;
        assert!((orbit.policies[100][0][0] - 0.5).abs() > 1e-3);
        assert!(orbit.max_invariant_drift < 1e-6);
        Ok(())
    }
}
