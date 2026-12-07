use std::f64::consts::{PI, TAU};

use serde::{Deserialize, Serialize};

use crate::{
    Error, Game, Ladder,
    ladder::{Hits, LadderCollector, Score, argmax, counts},
    model::{center, dot, finite, softmax},
    observe::sample,
    rng::Rng,
};

const FIXED_SPEC_LEN: usize = 256;
const WHOLE_SNAPSHOTS: usize = 128;
const PC_SNAPSHOTS: usize = 64;
const PC_TOP_K: usize = 4;
const PC_BINS: usize = 8;
const USTAT_LAG_BUFFER: usize = 0;
const PC_MC_SAMPLES: usize = 1024;

/// Schedule governing silent metatime evolution between consecutive cuts.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum MetatimeSchedule {
    /// Fixed metatime step between every pair of cuts (lockstep control).
    Lockstep {
        /// Constant metatime interval between consecutive registrations.
        dt: f64,
    },
    /// Independent log-normal silent metatime intervals with median `median`
    /// and log-scale spread `sigma`, capped at `max_dt`.
    LogNormal {
        /// Median silent metatime interval between cuts (reduces to lockstep at `sigma = 0`).
        median: f64,
        /// Standard deviation of `ln(delta_s)` controlling the spread of silent change.
        sigma: f64,
        /// Upper cap on a single inter-cut metatime draw.
        max_dt: f64,
    },
    /// State-dependent registration triggered on an upward crossing of the
    /// readout top-two margin `r_(1) - r_(2) >= threshold`.
    Threshold {
        /// Readout margin threshold triggering a cut registration.
        threshold: f64,
        /// Minimum refractory metatime interval after a cut before checking crossings.
        min_dt: f64,
        /// Maximum metatime waited before forcing a registration if no crossing occurs.
        max_dt: f64,
    },
}

/// Parameters for a two-player metatime high-dimensional self experiment.
#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MetatimeRun {
    /// Number of actions per player (`N >= 2`).
    pub n: usize,
    /// Complex dimension of each player's reversible internal state (`D >= N`).
    pub d: usize,
    /// Payoff correlation between Alice and Bob in `[-1, 1]`.
    pub gamma: f64,
    /// Payoff standard deviation scaling the Gaussian game matrices.
    #[serde(default = "default_one")]
    pub payoff_sd: f64,
    /// Per-cut attraction memory loss in `[0, 1]`.
    pub alpha: f64,
    /// Choice intensity weighting learned payoff attractions.
    pub beta: f64,
    /// Logit weight on the unit-variance internal state readout.
    pub internal_gain: f64,
    /// Slow learning rate adjusting readout directions from registered payoffs (`>= 0`).
    #[serde(default)]
    pub readout_lr: f64,
    /// Optional Gross–Pitaevskii nonlinearity strength `kappa >= 0` (`0` = linear unitary).
    #[serde(default)]
    pub nonlinearity: f64,
    /// Structure-preserving Yoshida integrator step size `h > 0`.
    pub integrator_dt: f64,
    /// Rule governing silent metatime elapsed between successive cuts.
    pub schedule: MetatimeSchedule,
    /// Master deterministic seed.
    pub seed: u64,
    /// Number of burn-in cuts before recording training and test cuts.
    pub burn: usize,
    /// Total number of recorded cuts (split equally into train and test halves).
    pub samples: usize,
}

fn default_one() -> f64 {
    1.0
}

/// Next-action prediction score from a width-`m` generic orthogonal projection
/// of the `D`-dimensional internal state at the cut.
#[derive(Debug, Serialize)]
pub struct InternalProjected {
    /// Number of generic internal coordinates observed at the cut.
    pub m: usize,
    /// Held-out next-action score using those `m` internal coordinates.
    pub score: Score,
}

/// High-dimensional whole self-knowledge metrics `(H)` for one player.
#[derive(Debug, Serialize)]
pub struct WholeKnowledge {
    /// Unbiased effective dimension (participation ratio) along uniform metatime.
    pub whole_effective_dim: f64,
    /// Unbiased effective dimension estimated from the agent's training cuts.
    pub cut_effective_dim: f64,
    /// Ratio `cut_effective_dim / whole_effective_dim`.
    pub effective_dim_ratio: f64,
    /// Participation ratio of the `N x N` readout covariance at training cuts.
    pub readout_effective_dim: f64,
    /// Inverse Simpson effective action count of training frequencies.
    pub action_effective_dim: f64,
    /// Total-variation distance from training frequencies to mean test cut policy.
    pub marginal_tv: f64,
    /// Total-variation distance from training frequencies to uniform-metatime policy.
    pub whole_marginal_tv: f64,
    /// Total-variation distance from stationary readout-PC Gaussian model to mean test policy.
    pub pc_action_tv: f64,
    /// Mean 1D TV distance on top internal PCs between training cuts and uniform metatime.
    pub pc_whole_tv: f64,
    /// Mean 1D TV distance on top internal PCs between training cuts and test cuts.
    pub pc_test_tv: f64,
    /// Conserved mean Hamiltonian frequency `<psi, H psi>`.
    pub spectral_mean: f64,
    /// Conserved spectral bandwidth `sqrt(||H psi||^2 - <psi, H psi>^2)`.
    pub spectral_width: f64,
    /// Wiener spectral flatness of the uniform-metatime readout trajectory.
    pub whole_spectral_flatness: f64,
    /// Wiener spectral flatness of the cut-indexed readout sequence.
    pub readout_spectral_flatness: f64,
    /// Wiener spectral flatness of the cut-indexed registered action indicators.
    pub reg_spectral_flatness: f64,
    /// Train/test Pearson correlation of cut-indexed registered action power spectra.
    pub reg_spectral_corr: f64,
    /// Train/test Pearson correlation of cut-indexed readout power spectra.
    pub readout_spectral_corr: f64,
    /// Mean lag-1 autocorrelation of readout coordinates across consecutive cuts.
    pub lag1_readout_autocorr: f64,
}

/// Full per-player output of a metatime self-knowledge run.
#[derive(Debug, Serialize)]
pub struct MetatimePlayer {
    /// High-dimensional whole statistics `(H)`.
    pub whole: WholeKnowledge,
    /// Next-action resolution ladder `(L)` on registered cuts and readout logits.
    pub ladder: Ladder,
    /// Partial internal-state projections (`r3` on the `D`-dimensional whole).
    pub internal_projected: Vec<InternalProjected>,
    /// Maximum norm drift `| ||psi||^2 - 1 |` across the entire trajectory.
    pub max_norm_drift: f64,
    /// Maximum Hamiltonian energy drift `|H(psi) - H(psi_0)|` across the trajectory.
    pub max_energy_drift: f64,
    /// Mean silent metatime interval `delta_s` across measured cuts.
    pub delta_s_mean: f64,
    /// Standard deviation of silent metatime `delta_s` across measured cuts.
    pub delta_s_sd: f64,
    /// 5th, 50th and 95th percentiles of silent metatime `delta_s`.
    pub delta_s_quantiles: [f64; 3],
    /// Fraction of measured cuts that hit `max_dt` without crossing (or were capped).
    pub threshold_cap_fraction: f64,
    /// Total elapsed metatime from initialization through the final cut.
    pub total_metatime: f64,
}

/// Combined two-player output of a metatime self-knowledge experiment.
#[derive(Debug, Serialize)]
pub struct MetatimeObservation {
    /// Alice's and Bob's measurements in order.
    pub players: [MetatimePlayer; 2],
}

/// Standalone reversible unitary propagator request for NumPy cross-checking.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PropagateRequest {
    /// Complex state dimension `D >= 2`.
    pub d: usize,
    /// Seed for Hamiltonian and initial state.
    pub seed: u64,
    /// Stream tag distinguishing players or trials.
    pub stream: u64,
    /// Optional Gross–Pitaevskii nonlinearity `kappa >= 0`.
    #[serde(default)]
    pub nonlinearity: f64,
    /// Structure-preserving Yoshida step size `h > 0`.
    pub dt: f64,
    /// Total metatime duration to integrate (`>= 0`).
    pub total_time: f64,
    /// Optional real vector of length `D` to test the orthogonal mixer round-trip.
    pub mix_vector: Option<Vec<f64>>,
}

/// Standalone propagator output exposing Hamiltonian structure and states for verification.
#[derive(Debug, Serialize)]
pub struct PropagateResult {
    /// Diagonal frequencies `omega_j`.
    pub omega: Vec<f64>,
    /// Nearest-neighbor chain coupling strength.
    pub j_ring: f64,
    /// Long-range matching coupling strength.
    pub j_long: f64,
    /// Disjoint long-range index pairs.
    pub long_pairs: Vec<[usize; 2]>,
    /// Initial state real parts.
    pub initial_re: Vec<f64>,
    /// Initial state imaginary parts.
    pub initial_im: Vec<f64>,
    /// Final state real parts.
    pub final_re: Vec<f64>,
    /// Final state imaginary parts.
    pub final_im: Vec<f64>,
    /// Initial Hamiltonian energy.
    pub initial_energy: f64,
    /// Final Hamiltonian energy.
    pub final_energy: f64,
    /// Maximum norm drift `| ||psi||^2 - 1 |` observed along steps.
    pub max_norm_drift: f64,
    /// Maximum energy drift `|H(psi) - H(psi_0)|` observed along steps.
    pub max_energy_drift: f64,
    /// Initial linear spectral mean `<psi, H psi>`.
    pub spectral_mean: f64,
    /// Initial linear spectral width `sqrt(||H psi||^2 - <psi, H psi>^2)`.
    pub spectral_width: f64,
    /// Forward orthogonal mix `Q v`, when `mix_vector` was provided.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mixed_vector: Option<Vec<f64>>,
    /// Round-trip `Q^T (Q v)`, when `mix_vector` was provided.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unmixed_vector: Option<Vec<f64>>,
}

#[derive(Clone)]
struct ComplexState {
    re: Vec<f64>,
    im: Vec<f64>,
}

impl ComplexState {
    fn haar_random(d: usize, rng: &mut Rng) -> Result<Self, Error> {
        let mut re = Vec::with_capacity(d);
        let mut im = Vec::with_capacity(d);
        for _ in 0..d {
            let (a, b) = rng.normal_pair();
            re.push(a);
            im.push(b);
        }
        let norm_sq = dot(&re, &re) + dot(&im, &im);
        if norm_sq <= 1e-24 || !norm_sq.is_finite() {
            return Err(Error("initial complex state collapsed"));
        }
        let inv = 1.0 / norm_sq.sqrt();
        for x in &mut re {
            *x *= inv;
        }
        for y in &mut im {
            *y *= inv;
        }
        Ok(Self { re, im })
    }

    fn norm_sq(&self) -> f64 {
        dot(&self.re, &self.re) + dot(&self.im, &self.im)
    }

    fn copy_from(&mut self, other: &Self) {
        self.re.copy_from_slice(&other.re);
        self.im.copy_from_slice(&other.im);
    }

    fn abs_inner_sq(&self, other: &Self) -> f64 {
        let re_part = dot(&self.re, &other.re) + dot(&self.im, &other.im);
        let im_part = dot(&self.re, &other.im) - dot(&self.im, &other.re);
        re_part * re_part + im_part * im_part
    }
}

struct Hamiltonian {
    d: usize,
    omega: Vec<f64>,
    j_ring: f64,
    j_long: f64,
    long_pairs: Vec<(usize, usize)>,
    nonlinearity: f64,
}

impl Hamiltonian {
    fn new(d: usize, nonlinearity: f64, rng: &mut Rng) -> Self {
        // Frequencies strictly in [2, 4] with couplings 0.5 ensure eigenvalues stay in [0.5, 5.5],
        // avoiding near-zero modes that would stall finite-window averaging.
        let omega: Vec<f64> = (0..d).map(|_| 2.0 + 2.0 * rng.uniform()).collect();
        let j_ring = 0.5;
        let j_long = 0.5;
        let long_pairs = if d <= 2 {
            Vec::new()
        } else if d == 3 {
            vec![(2, 0)]
        } else {
            let mut perm: Vec<usize> = (0..d).collect();
            for i in (1..d).rev() {
                let j = ((rng.uniform() * (i + 1) as f64) as usize).min(i);
                perm.swap(i, j);
            }
            perm.as_chunks::<2>()
                .0
                .iter()
                .map(|&[a, b]| (a, b))
                .collect()
        };
        Self {
            d,
            omega,
            j_ring,
            j_long,
            long_pairs,
            nonlinearity,
        }
    }

    fn energy(&self, state: &ComplexState) -> f64 {
        let mut total = 0.0;
        let nl_coeff = 0.5 * self.nonlinearity * self.d as f64;
        for j in 0..self.d {
            let mag_sq = state.re[j] * state.re[j] + state.im[j] * state.im[j];
            total += self.omega[j] * mag_sq + nl_coeff * mag_sq * mag_sq;
        }
        let mut ring = 0.0;
        for j in 0..self.d.saturating_sub(1) {
            ring += state.re[j] * state.re[j + 1] + state.im[j] * state.im[j + 1];
        }
        let mut long = 0.0;
        for &(a, b) in &self.long_pairs {
            long += state.re[a] * state.re[b] + state.im[a] * state.im[b];
        }
        total + 2.0 * self.j_ring * ring + 2.0 * self.j_long * long
    }

    fn linear_spectral_moments(&self, state: &ComplexState) -> (f64, f64) {
        let mut h_re = vec![0.0; self.d];
        let mut h_im = vec![0.0; self.d];
        for j in 0..self.d {
            h_re[j] = self.omega[j] * state.re[j];
            h_im[j] = self.omega[j] * state.im[j];
        }
        for j in 0..self.d.saturating_sub(1) {
            h_re[j] += self.j_ring * state.re[j + 1];
            h_im[j] += self.j_ring * state.im[j + 1];
            h_re[j + 1] += self.j_ring * state.re[j];
            h_im[j + 1] += self.j_ring * state.im[j];
        }
        for &(a, b) in &self.long_pairs {
            h_re[a] += self.j_long * state.re[b];
            h_im[a] += self.j_long * state.im[b];
            h_re[b] += self.j_long * state.re[a];
            h_im[b] += self.j_long * state.im[a];
        }
        let mean = dot(&state.re, &h_re) + dot(&state.im, &h_im);
        let second = dot(&h_re, &h_re) + dot(&h_im, &h_im);
        let width = (second - mean * mean).max(0.0).sqrt();
        (mean, width)
    }
}

struct StageTables {
    diag_cos: Vec<f64>,
    diag_sin: Vec<f64>,
    ring_cos: f64,
    ring_sin: f64,
    long_cos: f64,
    long_sin: f64,
    half_tau: f64,
}

impl StageTables {
    fn new(hamiltonian: &Hamiltonian, tau: f64) -> Self {
        let half_tau = 0.5 * tau;
        let (diag_cos, diag_sin) = if hamiltonian.nonlinearity == 0.0 {
            let mut c = Vec::with_capacity(hamiltonian.d);
            let mut s = Vec::with_capacity(hamiltonian.d);
            for &w in &hamiltonian.omega {
                let (sin, cos) = (half_tau * w).sin_cos();
                c.push(cos);
                s.push(sin);
            }
            (c, s)
        } else {
            (Vec::new(), Vec::new())
        };
        let (ring_sin, ring_cos) = (half_tau * hamiltonian.j_ring).sin_cos();
        let (long_sin, long_cos) = (tau * hamiltonian.j_long).sin_cos();
        Self {
            diag_cos,
            diag_sin,
            ring_cos,
            ring_sin,
            long_cos,
            long_sin,
            half_tau,
        }
    }
}

struct Propagator {
    hamiltonian: Hamiltonian,
    dt: f64,
    w1: f64,
    w0: f64,
    outer: StageTables,
    inner: StageTables,
}

impl Propagator {
    fn new(hamiltonian: Hamiltonian, dt: f64) -> Self {
        let c = 2.0_f64.cbrt();
        let w1 = 1.0 / (2.0 - c);
        let w0 = -c * w1;
        let outer = StageTables::new(&hamiltonian, w1 * dt);
        let inner = StageTables::new(&hamiltonian, w0 * dt);
        Self {
            hamiltonian,
            dt,
            w1,
            w0,
            outer,
            inner,
        }
    }

    fn apply_pair(state: &mut ComplexState, a: usize, b: usize, cos: f64, sin: f64) {
        let xa = state.re[a];
        let ya = state.im[a];
        let xb = state.re[b];
        let yb = state.im[b];
        state.re[a] = cos * xa + sin * yb;
        state.im[a] = cos * ya - sin * xb;
        state.re[b] = cos * xb + sin * ya;
        state.im[b] = cos * yb - sin * xa;
    }

    fn apply_diag_precomputed(&self, state: &mut ComplexState, stage: &StageTables) {
        if self.hamiltonian.nonlinearity == 0.0 {
            for j in 0..self.hamiltonian.d {
                let c = stage.diag_cos[j];
                let s = stage.diag_sin[j];
                let x = state.re[j];
                let y = state.im[j];
                state.re[j] = c * x + s * y;
                state.im[j] = -s * x + c * y;
            }
        } else {
            self.apply_diag_exact(state, stage.half_tau);
        }
    }

    fn apply_diag_exact(&self, state: &mut ComplexState, half_tau: f64) {
        let nl = self.hamiltonian.nonlinearity * self.hamiltonian.d as f64;
        for j in 0..self.hamiltonian.d {
            let x = state.re[j];
            let y = state.im[j];
            let freq = self.hamiltonian.omega[j] + nl * (x * x + y * y);
            let (s, c) = (half_tau * freq).sin_cos();
            state.re[j] = c * x + s * y;
            state.im[j] = -s * x + c * y;
        }
    }

    fn apply_even(&self, state: &mut ComplexState, cos: f64, sin: f64) {
        let mut j = 0;
        while j + 1 < self.hamiltonian.d {
            Self::apply_pair(state, j, j + 1, cos, sin);
            j += 2;
        }
    }

    fn apply_odd(&self, state: &mut ComplexState, cos: f64, sin: f64) {
        let mut j = 1;
        while j + 1 < self.hamiltonian.d {
            Self::apply_pair(state, j, j + 1, cos, sin);
            j += 2;
        }
    }

    fn apply_long(&self, state: &mut ComplexState, cos: f64, sin: f64) {
        for &(a, b) in &self.hamiltonian.long_pairs {
            Self::apply_pair(state, a, b, cos, sin);
        }
    }

    fn strang_precomputed(&self, state: &mut ComplexState, stage: &StageTables) {
        self.apply_diag_precomputed(state, stage);
        self.apply_even(state, stage.ring_cos, stage.ring_sin);
        self.apply_odd(state, stage.ring_cos, stage.ring_sin);
        self.apply_long(state, stage.long_cos, stage.long_sin);
        self.apply_odd(state, stage.ring_cos, stage.ring_sin);
        self.apply_even(state, stage.ring_cos, stage.ring_sin);
        self.apply_diag_precomputed(state, stage);
    }

    fn strang_exact(&self, state: &mut ComplexState, tau: f64) {
        let half = 0.5 * tau;
        let (ring_sin, ring_cos) = (half * self.hamiltonian.j_ring).sin_cos();
        let (long_sin, long_cos) = (tau * self.hamiltonian.j_long).sin_cos();
        self.apply_diag_exact(state, half);
        self.apply_even(state, ring_cos, ring_sin);
        self.apply_odd(state, ring_cos, ring_sin);
        self.apply_long(state, long_cos, long_sin);
        self.apply_odd(state, ring_cos, ring_sin);
        self.apply_even(state, ring_cos, ring_sin);
        self.apply_diag_exact(state, half);
    }

    fn step_fixed(&self, state: &mut ComplexState) {
        self.strang_precomputed(state, &self.outer);
        self.strang_precomputed(state, &self.inner);
        self.strang_precomputed(state, &self.outer);
    }

    fn step_arbitrary(&self, state: &mut ComplexState, tau: f64) {
        self.strang_exact(state, self.w1 * tau);
        self.strang_exact(state, self.w0 * tau);
        self.strang_exact(state, self.w1 * tau);
    }

    fn advance(&self, state: &mut ComplexState, delta_s: f64) {
        if delta_s == 0.0 {
            return;
        }
        let full = (delta_s / self.dt).floor() as usize;
        for _ in 0..full {
            self.step_fixed(state);
        }
        let rem = delta_s - full as f64 * self.dt;
        if rem > 1e-15 {
            self.step_arbitrary(state, rem);
        }
    }
}

struct OrthogonalMixer {
    layers: Vec<Vec<(usize, usize, f64, f64)>>,
}

impl OrthogonalMixer {
    fn new(d: usize, rng: &mut Rng) -> Self {
        let depth = (usize::BITS - (d - 1).leading_zeros()) as usize + 2;
        let mut layers = Vec::with_capacity(depth);
        let mut perm: Vec<usize> = (0..d).collect();
        for _ in 0..depth {
            for i in (1..d).rev() {
                let j = ((rng.uniform() * (i + 1) as f64) as usize).min(i);
                perm.swap(i, j);
            }
            let mut pairs = Vec::with_capacity(d / 2);
            for &[a, b] in perm.as_chunks::<2>().0 {
                let (sin, cos) = (TAU * rng.uniform()).sin_cos();
                pairs.push((a, b, cos, sin));
            }
            layers.push(pairs);
        }
        Self { layers }
    }

    fn apply(&self, values: &mut [f64]) {
        for layer in &self.layers {
            for &(a, b, cos, sin) in layer {
                let va = values[a];
                let vb = values[b];
                values[a] = cos * va - sin * vb;
                values[b] = sin * va + cos * vb;
            }
        }
    }

    fn apply_transpose(&self, values: &mut [f64]) {
        for layer in self.layers.iter().rev() {
            for &(a, b, cos, sin) in layer {
                let va = values[a];
                let vb = values[b];
                values[a] = cos * va + sin * vb;
                values[b] = -sin * va + cos * vb;
            }
        }
    }
}

struct Readout {
    n: usize,
    scale: f64,
    rows: Vec<Vec<f64>>,
    mixed_rows: Vec<Vec<f64>>,
    dirty_mixed: bool,
}

impl Readout {
    fn new(n: usize, d: usize, mixer: &OrthogonalMixer, rng: &mut Rng) -> Result<Self, Error> {
        let mut rows: Vec<Vec<f64>> = Vec::with_capacity(n);
        for _ in 0..n {
            let mut row: Vec<f64> = (0..d.div_ceil(2))
                .flat_map(|_| {
                    let (a, b) = rng.normal_pair();
                    [a, b]
                })
                .take(d)
                .collect();
            for _ in 0..2 {
                for prev in &rows {
                    let c = dot(prev, &row);
                    for (x, p) in row.iter_mut().zip(prev) {
                        *x -= c * p;
                    }
                }
            }
            let norm = dot(&row, &row).sqrt();
            if norm < 1e-12 {
                return Err(Error("readout basis lost rank"));
            }
            for x in &mut row {
                *x /= norm;
            }
            rows.push(row);
        }
        let mut mixed_rows = rows.clone();
        for row in &mut mixed_rows {
            mixer.apply(row);
        }
        Ok(Self {
            n,
            scale: (2.0 * d as f64).sqrt(),
            rows,
            mixed_rows,
            dirty_mixed: false,
        })
    }

    fn evaluate(&self, state: &ComplexState, out: &mut [f64]) {
        for (slot, row) in out.iter_mut().zip(&self.rows) {
            *slot = self.scale * dot(row, &state.re);
        }
    }

    fn update_from_payoffs(
        &mut self,
        state: &ComplexState,
        policy: &[f64],
        payoffs: &[f64],
        lr: f64,
    ) {
        if lr == 0.0 {
            return;
        }
        let mean_payoff = dot(policy, payoffs);
        for a in 0..self.n {
            let step = lr * policy[a] * (payoffs[a] - mean_payoff);
            let row = &mut self.rows[a];
            for (w, &u) in row.iter_mut().zip(&state.re) {
                *w += step * u;
            }
            let norm = dot(row, row).sqrt();
            if norm > 1e-12 {
                let inv = 1.0 / norm;
                for w in row.iter_mut() {
                    *w *= inv;
                }
            }
        }
        self.dirty_mixed = true;
    }

    fn refresh_mixed(&mut self, mixer: &OrthogonalMixer) {
        if !self.dirty_mixed {
            return;
        }
        for (dst, src) in self.mixed_rows.iter_mut().zip(&self.rows) {
            dst.copy_from_slice(src);
            mixer.apply(dst);
        }
        self.dirty_mixed = false;
    }
}

fn top_two_margin(values: &[f64]) -> f64 {
    let mut best = f64::NEG_INFINITY;
    let mut second = f64::NEG_INFINITY;
    for &v in values {
        if v > best {
            second = best;
            best = v;
        } else if v > second {
            second = v;
        }
    }
    best - second
}

struct UniformCollector {
    spec_spacing: f64,
    next_spec_s: f64,
    spec_readouts: Vec<Vec<f64>>,
    whole_spacing: f64,
    next_whole_s: f64,
    whole_states: Vec<ComplexState>,
    scratch: ComplexState,
    readout_buf: Vec<f64>,
}

impl UniformCollector {
    fn new(n: usize, d: usize, start_s: f64, spec_spacing: f64, whole_spacing: f64) -> Self {
        Self {
            spec_spacing,
            next_spec_s: start_s,
            spec_readouts: Vec::with_capacity(FIXED_SPEC_LEN),
            whole_spacing,
            next_whole_s: start_s,
            whole_states: Vec::with_capacity(WHOLE_SNAPSHOTS),
            scratch: ComplexState {
                re: vec![0.0; d],
                im: vec![0.0; d],
            },
            readout_buf: vec![0.0; n],
        }
    }

    fn capture_interval(
        &mut self,
        propagator: &Propagator,
        readout: &Readout,
        prev_state: &ComplexState,
        s_start: f64,
        s_end: f64,
    ) {
        while self.spec_readouts.len() < FIXED_SPEC_LEN && self.next_spec_s <= s_end + 1e-12 {
            let offset = (self.next_spec_s - s_start).max(0.0);
            self.scratch.copy_from(prev_state);
            propagator.advance(&mut self.scratch, offset);
            readout.evaluate(&self.scratch, &mut self.readout_buf);
            self.spec_readouts.push(self.readout_buf.clone());
            self.next_spec_s += self.spec_spacing;
        }
        while self.whole_states.len() < WHOLE_SNAPSHOTS && self.next_whole_s <= s_end + 1e-12 {
            let offset = (self.next_whole_s - s_start).max(0.0);
            self.scratch.copy_from(prev_state);
            propagator.advance(&mut self.scratch, offset);
            self.whole_states.push(self.scratch.clone());
            self.next_whole_s += self.whole_spacing;
        }
    }
}

struct PlayerSim {
    propagator: Propagator,
    state: ComplexState,
    prev_state: ComplexState,
    initial_energy: f64,
    spectral_mean: f64,
    spectral_width: f64,
    max_norm_drift: f64,
    max_energy_drift: f64,
    mixer: OrthogonalMixer,
    readout: Readout,
    attractions: Vec<f64>,
    readout_vec: Vec<f64>,
    logits: Vec<f64>,
    policy: Vec<f64>,
    mixed_state: Vec<f64>,
    partial_logits: Vec<f64>,
    internal_widths: Vec<usize>,
    internal_hits: Vec<Hits>,
    ladder: LadderCollector,
    schedule_rng: Rng,
    action_rng: Rng,
    actions: Vec<usize>,
    train_logits: Vec<Vec<f64>>,
    train_readouts: Vec<Vec<f64>>,
    test_readouts: Vec<Vec<f64>>,
    train_snapshots: Vec<ComplexState>,
    test_snapshots: Vec<ComplexState>,
    test_policy_sum: Vec<f64>,
    delta_s_values: Vec<f64>,
    cap_hits: usize,
    metatime: f64,
    uniform: Option<UniformCollector>,
    train_attractions_sum: Vec<f64>,
}

impl PlayerSim {
    #[allow(clippy::too_many_arguments)]
    fn new(
        run: &MetatimeRun,
        ham_stream: u64,
        state_stream: u64,
        readout_stream: u64,
        mixer_stream: u64,
        ladder_stream: u64,
        sched_stream: u64,
        action_stream: u64,
    ) -> Result<Self, Error> {
        let mut ham_rng = Rng::new(run.seed, ham_stream);
        let hamiltonian = Hamiltonian::new(run.d, run.nonlinearity, &mut ham_rng);
        let mut state_rng = Rng::new(run.seed, state_stream);
        let state = ComplexState::haar_random(run.d, &mut state_rng)?;
        let initial_energy = hamiltonian.energy(&state);
        let (spectral_mean, spectral_width) = hamiltonian.linear_spectral_moments(&state);
        let propagator = Propagator::new(hamiltonian, run.integrator_dt);
        let mut mixer_rng = Rng::new(20261207, mixer_stream);
        let mixer = OrthogonalMixer::new(run.d, &mut mixer_rng);
        let mut readout_rng = Rng::new(run.seed, readout_stream);
        let readout = Readout::new(run.n, run.d, &mixer, &mut readout_rng)?;
        let ladder = LadderCollector::new(run.n, 20261207, ladder_stream)?;

        let mut internal_widths: Vec<usize> = (0..)
            .map(|p| 1usize << p)
            .take_while(|&m| m < run.d)
            .chain(std::iter::once(run.n))
            .chain(std::iter::once(run.d))
            .collect();
        internal_widths.sort_unstable();
        internal_widths.dedup();

        let prev_state = state.clone();
        Ok(Self {
            propagator,
            state,
            prev_state,
            initial_energy,
            spectral_mean,
            spectral_width,
            max_norm_drift: 0.0,
            max_energy_drift: 0.0,
            mixer,
            readout,
            attractions: vec![0.0; run.n],
            readout_vec: vec![0.0; run.n],
            logits: vec![0.0; run.n],
            policy: vec![0.0; run.n],
            mixed_state: vec![0.0; run.d],
            partial_logits: vec![0.0; run.n],
            internal_hits: vec![Hits::default(); internal_widths.len()],
            internal_widths,
            ladder,
            schedule_rng: Rng::new(run.seed, sched_stream),
            action_rng: Rng::new(run.seed, action_stream),
            actions: Vec::with_capacity(run.samples),
            train_logits: Vec::with_capacity(run.samples / 2),
            train_readouts: Vec::with_capacity(run.samples / 2),
            test_readouts: Vec::with_capacity(run.samples - run.samples / 2),
            train_snapshots: Vec::with_capacity(WHOLE_SNAPSHOTS),
            test_snapshots: Vec::with_capacity(WHOLE_SNAPSHOTS),
            test_policy_sum: vec![0.0; run.n],
            delta_s_values: Vec::with_capacity(run.samples),
            cap_hits: 0,
            metatime: 0.0,
            uniform: None,
            train_attractions_sum: vec![0.0; run.n],
        })
    }

    fn check_invariants(&mut self) -> Result<(), Error> {
        let norm_drift = (self.state.norm_sq() - 1.0).abs();
        let energy_drift =
            (self.propagator.hamiltonian.energy(&self.state) - self.initial_energy).abs();
        if !norm_drift.is_finite() || !energy_drift.is_finite() {
            return Err(Error("reversible integration produced non-finite state"));
        }
        self.max_norm_drift = self.max_norm_drift.max(norm_drift);
        self.max_energy_drift = self.max_energy_drift.max(energy_drift);
        Ok(())
    }

    fn compute_policy(&mut self, run: &MetatimeRun) {
        self.readout.evaluate(&self.state, &mut self.readout_vec);
        for a in 0..run.n {
            self.logits[a] =
                run.beta * self.attractions[a] + run.internal_gain * self.readout_vec[a];
        }
        center(&mut self.logits, run.n);
        softmax(&self.logits, &mut self.policy);
    }

    fn record_internal_projections(&mut self, run: &MetatimeRun, actual: usize) {
        self.readout.refresh_mixed(&self.mixer);
        self.mixed_state.copy_from_slice(&self.state.re);
        self.mixer.apply(&mut self.mixed_state);
        for a in 0..run.n {
            self.partial_logits[a] = run.beta * self.attractions[a];
        }
        let coeff = run.internal_gain * self.readout.scale;
        let mut prev_m = 0;
        for (idx, &m) in self.internal_widths.iter().enumerate() {
            if m == run.d {
                self.internal_hits[idx].record(argmax(&self.logits), actual, &self.policy);
                break;
            }
            for a in 0..run.n {
                let w = &self.readout.mixed_rows[a][prev_m..m];
                let y = &self.mixed_state[prev_m..m];
                self.partial_logits[a] += coeff * dot(w, y);
            }
            self.internal_hits[idx].record(argmax(&self.partial_logits), actual, &self.policy);
            prev_m = m;
        }
    }

    fn advance_between_cuts(
        &mut self,
        schedule: MetatimeSchedule,
        record: bool,
    ) -> Result<(), Error> {
        let (delta_s, capped) = match schedule {
            MetatimeSchedule::Lockstep { dt } => {
                self.step_with_capture(dt);
                (dt, false)
            }
            MetatimeSchedule::LogNormal {
                median,
                sigma,
                max_dt,
            } => {
                let raw = if sigma == 0.0 {
                    median
                } else {
                    let (z, _) = self.schedule_rng.normal_pair();
                    median * (sigma * z).exp()
                };
                let capped = raw > max_dt;
                let dt = raw.min(max_dt);
                self.step_with_capture(dt);
                (dt, capped)
            }
            MetatimeSchedule::Threshold {
                threshold,
                min_dt,
                max_dt,
            } => self.advance_threshold(threshold, min_dt, max_dt),
        };
        if record {
            self.delta_s_values.push(delta_s);
            self.cap_hits += usize::from(capped);
        }
        self.check_invariants()
    }

    fn step_with_capture(&mut self, delta_s: f64) {
        let full = (delta_s / self.propagator.dt).floor() as usize;
        for _ in 0..full {
            let s_start = self.metatime;
            if self.uniform.is_some() {
                self.prev_state.copy_from(&self.state);
            }
            self.propagator.step_fixed(&mut self.state);
            self.metatime += self.propagator.dt;
            if let Some(uniform) = &mut self.uniform {
                uniform.capture_interval(
                    &self.propagator,
                    &self.readout,
                    &self.prev_state,
                    s_start,
                    self.metatime,
                );
            }
        }
        let rem = delta_s - full as f64 * self.propagator.dt;
        if rem > 1e-15 {
            let s_start = self.metatime;
            if self.uniform.is_some() {
                self.prev_state.copy_from(&self.state);
            }
            self.propagator.step_arbitrary(&mut self.state, rem);
            self.metatime += rem;
            if let Some(uniform) = &mut self.uniform {
                uniform.capture_interval(
                    &self.propagator,
                    &self.readout,
                    &self.prev_state,
                    s_start,
                    self.metatime,
                );
            }
        }
    }

    fn advance_threshold(&mut self, threshold: f64, min_dt: f64, max_dt: f64) -> (f64, bool) {
        let mut elapsed = min_dt.min(max_dt);
        self.step_with_capture(elapsed);
        if elapsed >= max_dt {
            return (elapsed, true);
        }
        self.readout.evaluate(&self.state, &mut self.readout_vec);
        let mut prev_margin = top_two_margin(&self.readout_vec);
        while elapsed + 1e-12 < max_dt {
            let step = self.propagator.dt.min(max_dt - elapsed);
            let s_start = self.metatime;
            self.prev_state.copy_from(&self.state);
            if (step - self.propagator.dt).abs() <= 1e-15 {
                self.propagator.step_fixed(&mut self.state);
            } else {
                self.propagator.step_arbitrary(&mut self.state, step);
            }
            self.readout.evaluate(&self.state, &mut self.readout_vec);
            let curr_margin = top_two_margin(&self.readout_vec);
            if prev_margin < threshold && curr_margin >= threshold {
                let frac =
                    ((threshold - prev_margin) / (curr_margin - prev_margin)).clamp(0.0, 1.0);
                let exact_step = frac * step;
                self.state.copy_from(&self.prev_state);
                self.propagator.advance(&mut self.state, exact_step);
                self.metatime = s_start + exact_step;
                if let Some(uniform) = &mut self.uniform {
                    uniform.capture_interval(
                        &self.propagator,
                        &self.readout,
                        &self.prev_state,
                        s_start,
                        self.metatime,
                    );
                }
                return (elapsed + exact_step, false);
            }
            self.metatime = s_start + step;
            if let Some(uniform) = &mut self.uniform {
                uniform.capture_interval(
                    &self.propagator,
                    &self.readout,
                    &self.prev_state,
                    s_start,
                    self.metatime,
                );
            }
            elapsed += step;
            prev_margin = curr_margin;
        }
        (elapsed, true)
    }

    fn finish_uniform_reference(&mut self) -> Result<(), Error> {
        let Some(mut uniform) = self.uniform.take() else {
            return Ok(());
        };
        let mut ref_state = self.state.clone();
        let mut s = self.metatime;
        let mut prev = ref_state.clone();
        while uniform.spec_readouts.len() < FIXED_SPEC_LEN
            || uniform.whole_states.len() < WHOLE_SNAPSHOTS
        {
            prev.copy_from(&ref_state);
            self.propagator.step_fixed(&mut ref_state);
            let s_next = s + self.propagator.dt;
            uniform.capture_interval(&self.propagator, &self.readout, &prev, s, s_next);
            s = s_next;
        }
        self.uniform = Some(uniform);
        Ok(())
    }

    fn finalize(
        mut self,
        run: &MetatimeRun,
        opponent_actions: &[usize],
        mc_stream: u64,
    ) -> Result<MetatimePlayer, Error> {
        self.finish_uniform_reference()?;
        let split = self.actions.len() / 2;
        let test_count = self.actions.len() - split;
        let ladder = self.ladder.finish(&self.actions, opponent_actions);

        let train_counts = counts(&self.actions[..split]);
        let mean_test_policy: Vec<f64> = self
            .test_policy_sum
            .iter()
            .map(|&sum| sum / test_count as f64)
            .collect();

        let internal_projected: Vec<InternalProjected> = self
            .internal_widths
            .iter()
            .zip(self.internal_hits.iter())
            .map(|(&m, &hits)| {
                let raw = hits.score(Hits::default(), test_count);
                InternalProjected {
                    m,
                    score: Score {
                        accuracy: raw.accuracy,
                        expected_accuracy: raw.expected_accuracy,
                        gain: raw.accuracy - ladder.base.accuracy,
                        expected_gain: raw.expected_accuracy - ladder.base.expected_accuracy,
                    },
                }
            })
            .collect();

        let train_freq: Vec<f64> = (0..run.n)
            .map(|a| train_counts.get(&a).copied().unwrap_or_default() as f64 / split as f64)
            .collect();
        let action_effective_dim = 1.0 / train_freq.iter().map(|p| p * p).sum::<f64>().max(1e-30);
        let marginal_tv = ladder.marginal_tv;

        // Readout covariance & PC Gaussian prediction of long-run action frequencies.
        let readout_effective_dim = readout_participation_ratio(&self.train_readouts, run.n)?;
        let pc_action_tv = pc_gaussian_action_tv(
            &self.train_logits,
            &mean_test_policy,
            run.n,
            run.seed,
            mc_stream,
        )?;

        // Whole uniform-metatime statistics.
        let uniform = self
            .uniform
            .as_ref()
            .ok_or(Error("missing uniform metatime reference"))?;
        let mean_train_attractions: Vec<f64> = self
            .train_attractions_sum
            .iter()
            .map(|&s| s / split as f64)
            .collect();
        let mut whole_policy_sum = vec![0.0; run.n];
        let mut tmp_r = vec![0.0; run.n];
        let mut tmp_z = vec![0.0; run.n];
        let mut tmp_p = vec![0.0; run.n];
        for st in &uniform.whole_states {
            self.readout.evaluate(st, &mut tmp_r);
            for a in 0..run.n {
                tmp_z[a] = run.beta * mean_train_attractions[a] + run.internal_gain * tmp_r[a];
            }
            center(&mut tmp_z, run.n);
            softmax(&tmp_z, &mut tmp_p);
            for a in 0..run.n {
                whole_policy_sum[a] += tmp_p[a];
            }
        }
        let whole_len = uniform.whole_states.len() as f64;
        let whole_marginal_tv = (0..run.n)
            .map(|a| (train_freq[a] - whole_policy_sum[a] / whole_len).abs())
            .sum::<f64>()
            / 2.0;

        let whole_effective_dim = unbiased_effective_dim(&uniform.whole_states, USTAT_LAG_BUFFER);
        let cut_effective_dim = unbiased_effective_dim(&self.train_snapshots, USTAT_LAG_BUFFER);
        let effective_dim_ratio = if whole_effective_dim > 0.0 {
            cut_effective_dim / whole_effective_dim
        } else {
            0.0
        };

        let (pc_whole_tv, pc_test_tv) = internal_pc_marginal_tv(
            &self.train_snapshots,
            &uniform.whole_states,
            &self.test_snapshots,
            run.d,
        )?;

        // Spectral metrics.
        let whole_psd = average_psd(&uniform.spec_readouts, run.n);
        let whole_spectral_flatness = spectral_flatness(&whole_psd);

        let spec_n = FIXED_SPEC_LEN
            .min(self.train_readouts.len())
            .min(self.test_readouts.len());
        let spec_pow2 = spec_n.next_power_of_two() >> usize::from(!spec_n.is_power_of_two());
        let train_readout_psd = average_psd(&self.train_readouts[..spec_pow2], run.n);
        let test_readout_psd = average_psd(&self.test_readouts[..spec_pow2], run.n);
        let readout_spectral_flatness = spectral_flatness(&train_readout_psd);
        let readout_spectral_corr = pearson_corr(&train_readout_psd, &test_readout_psd);

        let train_onehot = actions_to_onehot(&self.actions[..spec_pow2], run.n);
        let test_onehot = actions_to_onehot(&self.actions[split..split + spec_pow2], run.n);
        let train_reg_psd = average_psd(&train_onehot, run.n);
        let test_reg_psd = average_psd(&test_onehot, run.n);
        let reg_spectral_flatness = spectral_flatness(&train_reg_psd);
        let reg_spectral_corr = pearson_corr(&train_reg_psd, &test_reg_psd);

        let lag1_readout_autocorr = mean_lag1_autocorr(&self.train_readouts, run.n);

        let (delta_s_mean, delta_s_sd, delta_s_quantiles) =
            summarize_intervals(&self.delta_s_values);
        let threshold_cap_fraction = if self.delta_s_values.is_empty() {
            0.0
        } else {
            self.cap_hits as f64 / self.delta_s_values.len() as f64
        };

        Ok(MetatimePlayer {
            whole: WholeKnowledge {
                whole_effective_dim,
                cut_effective_dim,
                effective_dim_ratio,
                readout_effective_dim,
                action_effective_dim,
                marginal_tv,
                whole_marginal_tv,
                pc_action_tv,
                pc_whole_tv,
                pc_test_tv,
                spectral_mean: self.spectral_mean,
                spectral_width: self.spectral_width,
                whole_spectral_flatness,
                readout_spectral_flatness,
                reg_spectral_flatness,
                reg_spectral_corr,
                readout_spectral_corr,
                lag1_readout_autocorr,
            },
            ladder,
            internal_projected,
            max_norm_drift: self.max_norm_drift,
            max_energy_drift: self.max_energy_drift,
            delta_s_mean,
            delta_s_sd,
            delta_s_quantiles,
            threshold_cap_fraction,
            total_metatime: self.metatime,
        })
    }
}

fn validate_run(run: &MetatimeRun) -> Result<(), Error> {
    if run.n < 2 || run.d < run.n {
        return Err(Error("require n >= 2 and d >= n"));
    }
    if !(-1.0..=1.0).contains(&run.gamma) {
        return Err(Error("gamma must be in [-1, 1]"));
    }
    if !run.payoff_sd.is_finite() || run.payoff_sd <= 0.0 {
        return Err(Error("payoff_sd must be finite and positive"));
    }
    if !(0.0..=1.0).contains(&run.alpha) || !run.beta.is_finite() || run.beta < 0.0 {
        return Err(Error(
            "alpha must be in [0, 1] and beta finite and nonnegative",
        ));
    }
    if !run.internal_gain.is_finite() || run.internal_gain < 0.0 {
        return Err(Error("internal_gain must be finite and nonnegative"));
    }
    if !run.readout_lr.is_finite() || run.readout_lr < 0.0 {
        return Err(Error("readout_lr must be finite and nonnegative"));
    }
    if !run.nonlinearity.is_finite() || run.nonlinearity < 0.0 {
        return Err(Error("nonlinearity must be finite and nonnegative"));
    }
    if !run.integrator_dt.is_finite() || run.integrator_dt <= 0.0 || run.integrator_dt > 0.5 {
        return Err(Error("integrator_dt must be in (0, 0.5]"));
    }
    if run.samples < 512 || !run.samples.is_multiple_of(2) {
        return Err(Error("samples must be an even integer of at least 512"));
    }
    match run.schedule {
        MetatimeSchedule::Lockstep { dt } => {
            if !dt.is_finite() || dt <= 0.0 {
                return Err(Error("lockstep dt must be finite and positive"));
            }
        }
        MetatimeSchedule::LogNormal {
            median,
            sigma,
            max_dt,
        } => {
            if !median.is_finite()
                || median <= 0.0
                || !sigma.is_finite()
                || sigma < 0.0
                || !max_dt.is_finite()
                || max_dt < median
            {
                return Err(Error(
                    "lognormal requires positive median, sigma >= 0, and max_dt >= median",
                ));
            }
        }
        MetatimeSchedule::Threshold {
            threshold,
            min_dt,
            max_dt,
        } => {
            if !threshold.is_finite()
                || threshold <= 0.0
                || !min_dt.is_finite()
                || min_dt <= 0.0
                || !max_dt.is_finite()
                || max_dt <= min_dt
            {
                return Err(Error(
                    "threshold requires positive threshold, 0 < min_dt < max_dt",
                ));
            }
        }
    }
    Ok(())
}

/// Run a two-player metatime high-dimensional self experiment.
///
/// Each player owns a reversible unitary (or Gross–Pitaevskii) state in `C^D`
/// evolving along metatime `s` independently of the external registration clock.
/// Registered cuts read out `N` action logits via softmax, update the readout
/// from registered game payoffs, and evaluate both `(H)` whole statistics and
/// `(L)` next-action resolution-ladder scores.
///
/// # Errors
/// Returns an error for invalid parameters or non-finite numerical evolution.
pub fn observe_metatime(run: MetatimeRun) -> Result<MetatimeObservation, Error> {
    validate_run(&run)?;
    let game = Game::gaussian(run.n, run.gamma, run.seed)?;
    let mut players = [
        PlayerSim::new(
            &run,
            0x4a21_91c3_7b8e_1001,
            0x710c_f39a_2e4d_2001,
            0x89be_0542_c61a_3001,
            0x0592_e277_ef9d_4001,
            0x0592_e277_ef9d_56b0,
            0x31a4_88de_9f02_6001,
            0x94f0_3a63_2bea_0517,
        )?,
        PlayerSim::new(
            &run,
            0x4a21_91c3_7b8e_1002,
            0x710c_f39a_2e4d_2002,
            0x89be_0542_c61a_3002,
            0xff72_db04_f221_4002,
            0xff72_db04_f221_36ce,
            0x31a4_88de_9f02_6002,
            0x38a5_555e_5371_50c7,
        )?,
    ];

    let split = run.samples / 2;
    let total_cuts = run
        .burn
        .checked_add(run.samples)
        .ok_or(Error("cut count overflow"))?;
    let snap_stride = (split / WHOLE_SNAPSHOTS).max(1);
    let mut payoffs_a = vec![0.0; run.n];
    let mut payoffs_b = vec![0.0; run.n];

    // Estimate expected spacing for uniform whole snapshots over the measured window.
    let expected_dt = match run.schedule {
        MetatimeSchedule::Lockstep { dt } => dt,
        MetatimeSchedule::LogNormal {
            median,
            sigma,
            max_dt,
        } => (median * (0.5 * sigma * sigma).exp()).min(max_dt),
        MetatimeSchedule::Threshold { min_dt, max_dt, .. } => {
            (2.0 * min_dt).max(1.5).min(max_dt / 4.0)
        }
    };
    let whole_spacing = ((run.samples as f64 * expected_dt) / WHOLE_SNAPSHOTS as f64).max(1.0);

    for step in 0..total_cuts {
        if step == run.burn {
            for player in &mut players {
                player.uniform = Some(UniformCollector::new(
                    run.n,
                    run.d,
                    player.metatime,
                    0.25,
                    whole_spacing,
                ));
            }
        }
        let mut chosen = [0usize; 2];
        for (idx, player) in players.iter_mut().enumerate() {
            player.compute_policy(&run);
            let actual = sample(&player.policy, player.action_rng.uniform());
            chosen[idx] = actual;
            if step >= run.burn {
                let measured = step - run.burn;
                player.actions.push(actual);
                if measured < split {
                    player.train_logits.push(player.logits.clone());
                    player.train_readouts.push(player.readout_vec.clone());
                    for a in 0..run.n {
                        player.train_attractions_sum[a] += player.attractions[a];
                    }
                    if measured.is_multiple_of(snap_stride)
                        && player.train_snapshots.len() < WHOLE_SNAPSHOTS
                    {
                        player.train_snapshots.push(player.state.clone());
                    }
                } else {
                    let test_idx = measured - split;
                    player.test_readouts.push(player.readout_vec.clone());
                    for a in 0..run.n {
                        player.test_policy_sum[a] += player.policy[a];
                    }
                    if test_idx.is_multiple_of(snap_stride)
                        && player.test_snapshots.len() < WHOLE_SNAPSHOTS
                    {
                        player.test_snapshots.push(player.state.clone());
                    }
                    player.ladder.record(&player.logits, &player.policy, actual);
                    player.record_internal_projections(&run, actual);
                }
            }
        }

        // Learning from registered actions at the cut.
        let [act_a, act_b] = chosen;
        for a in 0..run.n {
            payoffs_a[a] = run.payoff_sd * game.alice[a * run.n + act_b];
            payoffs_b[a] = run.payoff_sd * game.bob[a * run.n + act_a];
        }
        for (player, payoffs) in players.iter_mut().zip([&payoffs_a, &payoffs_b]) {
            for (att, &pay) in player.attractions.iter_mut().zip(payoffs) {
                *att = (1.0 - run.alpha) * *att + pay;
            }
            center(&mut player.attractions, run.n);
            player.readout.update_from_payoffs(
                &player.state,
                &player.policy,
                payoffs,
                run.readout_lr,
            );
        }

        // Silent metatime evolution between cut `step` and `step + 1`.
        if step + 1 < total_cuts {
            let record_interval = step >= run.burn;
            for player in &mut players {
                player.advance_between_cuts(run.schedule, record_interval)?;
            }
        }
    }

    let [alice, bob] = players;
    let alice_actions = alice.actions.clone();
    let bob_actions = bob.actions.clone();
    let alice_res = alice.finalize(&run, &bob_actions, 0xaa11_2233_4455_6601)?;
    let bob_res = bob.finalize(&run, &alice_actions, 0xaa11_2233_4455_6602)?;
    Ok(MetatimeObservation {
        players: [alice_res, bob_res],
    })
}

/// Propagate a single reversible unitary (or nonlinear) state and return diagnostics
/// for independent NumPy verification.
///
/// # Errors
/// Returns an error for invalid dimensions, non-finite inputs, or failed evolution.
pub fn propagate_unitary(req: PropagateRequest) -> Result<PropagateResult, Error> {
    if req.d < 2
        || !req.dt.is_finite()
        || req.dt <= 0.0
        || !req.total_time.is_finite()
        || req.total_time < 0.0
    {
        return Err(Error("require d >= 2, dt > 0, and finite total_time >= 0"));
    }
    if !req.nonlinearity.is_finite() || req.nonlinearity < 0.0 {
        return Err(Error("nonlinearity must be finite and nonnegative"));
    }
    if let Some(ref v) = req.mix_vector
        && (v.len() != req.d || !finite(v))
    {
        return Err(Error("mix_vector must contain d finite entries"));
    }
    let mut ham_rng = Rng::new(req.seed, req.stream ^ 0x4a21_91c3_7b8e_1001);
    let hamiltonian = Hamiltonian::new(req.d, req.nonlinearity, &mut ham_rng);
    let mut state_rng = Rng::new(req.seed, req.stream ^ 0x710c_f39a_2e4d_2001);
    let initial = ComplexState::haar_random(req.d, &mut state_rng)?;
    let initial_energy = hamiltonian.energy(&initial);
    let (spectral_mean, spectral_width) = hamiltonian.linear_spectral_moments(&initial);
    let propagator = Propagator::new(hamiltonian, req.dt);
    let mut state = initial.clone();
    let full = (req.total_time / req.dt).floor() as usize;
    let mut max_norm_drift = 0.0_f64;
    let mut max_energy_drift = 0.0_f64;
    for _ in 0..full {
        propagator.step_fixed(&mut state);
        max_norm_drift = max_norm_drift.max((state.norm_sq() - 1.0).abs());
        max_energy_drift =
            max_energy_drift.max((propagator.hamiltonian.energy(&state) - initial_energy).abs());
    }
    let rem = req.total_time - full as f64 * req.dt;
    if rem > 1e-15 {
        propagator.step_arbitrary(&mut state, rem);
        max_norm_drift = max_norm_drift.max((state.norm_sq() - 1.0).abs());
        max_energy_drift =
            max_energy_drift.max((propagator.hamiltonian.energy(&state) - initial_energy).abs());
    }
    let final_energy = propagator.hamiltonian.energy(&state);

    let (mixed_vector, unmixed_vector) = if let Some(v) = req.mix_vector {
        let mut mixer_rng = Rng::new(req.seed, req.stream ^ 0x0592_e277_ef9d_4001);
        let mixer = OrthogonalMixer::new(req.d, &mut mixer_rng);
        let mut mixed = v;
        mixer.apply(&mut mixed);
        let mut unmixed = mixed.clone();
        mixer.apply_transpose(&mut unmixed);
        (Some(mixed), Some(unmixed))
    } else {
        (None, None)
    };

    Ok(PropagateResult {
        omega: propagator.hamiltonian.omega,
        j_ring: propagator.hamiltonian.j_ring,
        j_long: propagator.hamiltonian.j_long,
        long_pairs: propagator
            .hamiltonian
            .long_pairs
            .into_iter()
            .map(|(a, b)| [a, b])
            .collect(),
        initial_re: initial.re,
        initial_im: initial.im,
        final_re: state.re,
        final_im: state.im,
        initial_energy,
        final_energy,
        max_norm_drift,
        max_energy_drift,
        spectral_mean,
        spectral_width,
        mixed_vector,
        unmixed_vector,
    })
}

/// Unbiased lag-buffered U-statistic estimator of participation ratio `1 / tr(Sigma^2)`.
fn unbiased_effective_dim(snapshots: &[ComplexState], lag_buffer: usize) -> f64 {
    let m = snapshots.len();
    if m <= lag_buffer + 1 {
        return 0.0;
    }
    let mut sum_sq = 0.0;
    let mut pairs = 0usize;
    for i in 0..m {
        for j in (i + lag_buffer + 1)..m {
            sum_sq += snapshots[i].abs_inner_sq(&snapshots[j]);
            pairs += 1;
        }
    }
    if pairs == 0 || sum_sq <= 1e-30 {
        return 0.0;
    }
    let tr_sigma_sq = sum_sq / pairs as f64;
    1.0 / tr_sigma_sq
}

/// Exact cyclic Jacobi eigensolver for a real symmetric `k x k` matrix.
/// Returns eigenvalues sorted descending and column-major eigenvectors (`vecs[col][row]`).
fn jacobi_eigen(matrix: &[f64], k: usize) -> Result<(Vec<f64>, Vec<Vec<f64>>), Error> {
    if matrix.len() != k * k {
        return Err(Error("jacobi input must be k*k"));
    }
    let mut a = matrix.to_vec();
    let mut v = vec![0.0; k * k];
    for i in 0..k {
        v[i * k + i] = 1.0;
    }
    for _ in 0..100 {
        let mut max_off = 0.0_f64;
        for p in 0..k {
            for q in (p + 1)..k {
                max_off = max_off.max(a[p * k + q].abs());
            }
        }
        if max_off < 1e-13 {
            break;
        }
        for p in 0..k {
            for q in (p + 1)..k {
                let apq = a[p * k + q];
                if apq.abs() < 1e-15 {
                    continue;
                }
                let app = a[p * k + p];
                let aqq = a[q * k + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p * k + p] = app - t * apq;
                a[q * k + q] = aqq + t * apq;
                a[p * k + q] = 0.0;
                a[q * k + p] = 0.0;
                for r in 0..k {
                    if r != p && r != q {
                        let arp = a[r * k + p];
                        let arq = a[r * k + q];
                        a[r * k + p] = c * arp - s * arq;
                        a[p * k + r] = a[r * k + p];
                        a[r * k + q] = s * arp + c * arq;
                        a[q * k + r] = a[r * k + q];
                    }
                }
                for r in 0..k {
                    let vrp = v[r * k + p];
                    let vrq = v[r * k + q];
                    v[r * k + p] = c * vrp - s * vrq;
                    v[r * k + q] = s * vrp + c * vrq;
                }
            }
        }
    }
    let mut order: Vec<usize> = (0..k).collect();
    order.sort_by(|&i, &j| a[j * k + j].total_cmp(&a[i * k + i]));
    let evals: Vec<f64> = order.iter().map(|&i| a[i * k + i]).collect();
    let evecs: Vec<Vec<f64>> = order
        .iter()
        .map(|&col| (0..k).map(|row| v[row * k + col]).collect())
        .collect();
    Ok((evals, evecs))
}

fn mean_and_cov(samples: &[Vec<f64>], n: usize) -> (Vec<f64>, Vec<f64>) {
    let count = samples.len() as f64;
    let mut mean = vec![0.0; n];
    for row in samples {
        for (m, &x) in mean.iter_mut().zip(row) {
            *m += x / count;
        }
    }
    let mut cov = vec![0.0; n * n];
    let denom = (samples.len().saturating_sub(1)).max(1) as f64;
    for row in samples {
        for i in 0..n {
            let di = row[i] - mean[i];
            for j in i..n {
                cov[i * n + j] += di * (row[j] - mean[j]) / denom;
            }
        }
    }
    for i in 0..n {
        for j in 0..i {
            cov[i * n + j] = cov[j * n + i];
        }
    }
    (mean, cov)
}

fn readout_participation_ratio(readouts: &[Vec<f64>], n: usize) -> Result<f64, Error> {
    let (_, cov) = mean_and_cov(readouts, n);
    let (evals, _) = jacobi_eigen(&cov, n)?;
    let sum: f64 = evals.iter().map(|&x| x.max(0.0)).sum();
    let sum_sq: f64 = evals.iter().map(|&x| x.max(0.0).powi(2)).sum();
    if sum_sq <= 1e-30 {
        return Ok(0.0);
    }
    Ok(sum * sum / sum_sq)
}

fn pc_gaussian_action_tv(
    train_logits: &[Vec<f64>],
    test_mean_policy: &[f64],
    n: usize,
    seed: u64,
    stream: u64,
) -> Result<f64, Error> {
    let (mean, cov) = mean_and_cov(train_logits, n);
    let (evals, evecs) = jacobi_eigen(&cov, n)?;
    let stds: Vec<f64> = evals.iter().map(|&v| v.max(0.0).sqrt()).collect();
    let mut rng = Rng::new(seed, stream);
    let mut pred = vec![0.0; n];
    let mut z = vec![0.0; n];
    let mut p = vec![0.0; n];
    let mut xi = vec![0.0; n];
    for _ in 0..PC_MC_SAMPLES {
        let mut idx = 0;
        while idx < n {
            let (a, b) = rng.normal_pair();
            xi[idx] = a;
            if idx + 1 < n {
                xi[idx + 1] = b;
            }
            idx += 2;
        }
        z.copy_from_slice(&mean);
        for (k, (&sd, vec)) in stds.iter().zip(&evecs).enumerate() {
            let coeff = sd * xi[k];
            for (zi, &vi) in z.iter_mut().zip(vec) {
                *zi += coeff * vi;
            }
        }
        softmax(&z, &mut p);
        for (acc, &pi) in pred.iter_mut().zip(&p) {
            *acc += pi / PC_MC_SAMPLES as f64;
        }
    }
    Ok(pred
        .iter()
        .zip(test_mean_policy)
        .map(|(a, b)| (a - b).abs())
        .sum::<f64>()
        / 2.0)
}

fn internal_pc_marginal_tv(
    train_snaps: &[ComplexState],
    whole_snaps: &[ComplexState],
    test_snaps: &[ComplexState],
    d: usize,
) -> Result<(f64, f64), Error> {
    let m_basis = PC_SNAPSHOTS.min(train_snaps.len());
    if m_basis < 4 {
        return Ok((0.0, 0.0));
    }
    let stride = (train_snaps.len() / m_basis).max(1);
    let basis_snaps: Vec<&ComplexState> =
        train_snaps.iter().step_by(stride).take(m_basis).collect();
    let m = basis_snaps.len();
    let mut mean_re = vec![0.0; d];
    for st in &basis_snaps {
        for (acc, &x) in mean_re.iter_mut().zip(&st.re) {
            *acc += x / m as f64;
        }
    }
    let centered: Vec<Vec<f64>> = basis_snaps
        .iter()
        .map(|st| st.re.iter().zip(&mean_re).map(|(&x, &mu)| x - mu).collect())
        .collect();
    let mut gram = vec![0.0; m * m];
    for i in 0..m {
        for j in i..m {
            let g = dot(&centered[i], &centered[j]) / m as f64;
            gram[i * m + j] = g;
            gram[j * m + i] = g;
        }
    }
    let (evals, evecs) = jacobi_eigen(&gram, m)?;
    let k_pc = PC_TOP_K.min(d).min(m);
    let mut pc_dirs: Vec<Vec<f64>> = Vec::with_capacity(k_pc);
    for idx in 0..k_pc {
        if evals[idx] <= 1e-14 {
            break;
        }
        let mut dir = vec![0.0; d];
        for (coeff, sample) in evecs[idx].iter().zip(&centered) {
            for (acc, &val) in dir.iter_mut().zip(sample) {
                *acc += coeff * val;
            }
        }
        let norm = dot(&dir, &dir).sqrt();
        if norm > 1e-12 {
            let inv = 1.0 / norm;
            for x in &mut dir {
                *x *= inv;
            }
            pc_dirs.push(dir);
        }
    }
    if pc_dirs.is_empty() {
        return Ok((0.0, 0.0));
    }
    let mut sum_whole = 0.0;
    let mut sum_test = 0.0;
    for dir in &pc_dirs {
        let proj = |snaps: &[ComplexState]| -> Vec<f64> {
            snaps
                .iter()
                .map(|st| dot(&st.re, dir) - dot(&mean_re, dir))
                .collect()
        };
        let mut tr = proj(train_snaps);
        let wh = proj(whole_snaps);
        let te = proj(test_snaps);
        tr.sort_by(f64::total_cmp);
        let edges: Vec<f64> = (1..PC_BINS)
            .map(|b| {
                let pos = (b * tr.len()) / PC_BINS;
                tr[pos.min(tr.len() - 1)]
            })
            .collect();
        let hist = |vals: &[f64]| -> [f64; PC_BINS] {
            let mut h = [0.0; PC_BINS];
            let inv = 1.0 / vals.len().max(1) as f64;
            for &v in vals {
                let bin = edges.partition_point(|&e| e < v);
                h[bin.min(PC_BINS - 1)] += inv;
            }
            h
        };
        let h_tr = hist(&tr);
        let h_wh = hist(&wh);
        let h_te = hist(&te);
        sum_whole += h_tr
            .iter()
            .zip(&h_wh)
            .map(|(a, b)| (a - b).abs())
            .sum::<f64>()
            / 2.0;
        sum_test += h_tr
            .iter()
            .zip(&h_te)
            .map(|(a, b)| (a - b).abs())
            .sum::<f64>()
            / 2.0;
    }
    let denom = pc_dirs.len() as f64;
    Ok((sum_whole / denom, sum_test / denom))
}

fn fft_radix2(re: &mut [f64], im: &mut [f64]) {
    let n = re.len();
    let mut j = 0usize;
    for i in 1..n {
        let mut bit = n >> 1;
        while j & bit != 0 {
            j ^= bit;
            bit >>= 1;
        }
        j ^= bit;
        if i < j {
            re.swap(i, j);
            im.swap(i, j);
        }
    }
    let mut len = 2;
    while len <= n {
        let half = len / 2;
        let angle = -TAU / len as f64;
        let (wlen_im, wlen_re) = angle.sin_cos();
        let mut i = 0;
        while i < n {
            let (mut w_re, mut w_im) = (1.0, 0.0);
            for k in 0..half {
                let u_re = re[i + k];
                let u_im = im[i + k];
                let v_re = re[i + k + half] * w_re - im[i + k + half] * w_im;
                let v_im = re[i + k + half] * w_im + im[i + k + half] * w_re;
                re[i + k] = u_re + v_re;
                im[i + k] = u_im + v_im;
                re[i + k + half] = u_re - v_re;
                im[i + k + half] = u_im - v_im;
                let next_re = w_re * wlen_re - w_im * wlen_im;
                w_im = w_re * wlen_im + w_im * wlen_re;
                w_re = next_re;
            }
            i += len;
        }
        len <<= 1;
    }
}

fn average_psd(series: &[Vec<f64>], n_channels: usize) -> Vec<f64> {
    let m = series.len();
    if m < 4 || !m.is_power_of_two() {
        return Vec::new();
    }
    let bins = m / 2;
    let mut psd = vec![0.0; bins];
    let hann: Vec<f64> = (0..m)
        .map(|t| 0.5 * (1.0 - (2.0 * PI * t as f64 / (m - 1) as f64).cos()))
        .collect();
    let mut re = vec![0.0; m];
    let mut im = vec![0.0; m];
    for ch in 0..n_channels {
        let mean = series.iter().map(|v| v[ch]).sum::<f64>() / m as f64;
        for t in 0..m {
            re[t] = (series[t][ch] - mean) * hann[t];
            im[t] = 0.0;
        }
        fft_radix2(&mut re, &mut im);
        for f in 1..=bins {
            psd[f - 1] += (re[f] * re[f] + im[f] * im[f]) / n_channels as f64;
        }
    }
    psd
}

fn spectral_flatness(psd: &[f64]) -> f64 {
    if psd.is_empty() {
        return 0.0;
    }
    let arith = psd.iter().sum::<f64>() / psd.len() as f64;
    if arith <= 1e-30 {
        return 0.0;
    }
    let log_mean = psd.iter().map(|&p| (p + 1e-30).ln()).sum::<f64>() / psd.len() as f64;
    (log_mean.exp() / arith).clamp(0.0, 1.0)
}

fn pearson_corr(a: &[f64], b: &[f64]) -> f64 {
    if a.len() != b.len() || a.len() < 2 {
        return 0.0;
    }
    let n = a.len() as f64;
    let ma = a.iter().sum::<f64>() / n;
    let mb = b.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut da = 0.0;
    let mut db = 0.0;
    for (&x, &y) in a.iter().zip(b) {
        let dx = x - ma;
        let dy = y - mb;
        num += dx * dy;
        da += dx * dx;
        db += dy * dy;
    }
    let denom = (da * db).sqrt();
    if denom <= 1e-30 { 0.0 } else { num / denom }
}

fn actions_to_onehot(actions: &[usize], n: usize) -> Vec<Vec<f64>> {
    actions
        .iter()
        .map(|&a| {
            let mut row = vec![0.0; n];
            if a < n {
                row[a] = 1.0;
            }
            row
        })
        .collect()
}

fn mean_lag1_autocorr(series: &[Vec<f64>], n_channels: usize) -> f64 {
    if series.len() < 3 {
        return 0.0;
    }
    let mut total = 0.0;
    let m = series.len() - 1;
    let mut x = Vec::with_capacity(m);
    let mut y = Vec::with_capacity(m);
    for ch in 0..n_channels {
        x.clear();
        y.clear();
        for pair in series.windows(2) {
            x.push(pair[0][ch]);
            y.push(pair[1][ch]);
        }
        total += pearson_corr(&x, &y);
    }
    total / n_channels as f64
}

fn summarize_intervals(values: &[f64]) -> (f64, f64, [f64; 3]) {
    if values.is_empty() {
        return (0.0, 0.0, [0.0; 3]);
    }
    let n = values.len() as f64;
    let mean = values.iter().sum::<f64>() / n;
    let var = values.iter().map(|&v| (v - mean).powi(2)).sum::<f64>() / n;
    let mut sorted = values.to_vec();
    sorted.sort_by(f64::total_cmp);
    let quantile = |p: f64| -> f64 {
        let idx = ((sorted.len() - 1) as f64 * p).round() as usize;
        sorted[idx.min(sorted.len() - 1)]
    };
    (
        mean,
        var.sqrt(),
        [quantile(0.05), quantile(0.5), quantile(0.95)],
    )
}

#[cfg(test)]
mod tests {
    use super::{
        ComplexState, Hamiltonian, OrthogonalMixer, Propagator, jacobi_eigen,
        unbiased_effective_dim,
    };
    use crate::rng::Rng;

    #[test]
    fn yoshida_propagator_is_unitary_reversible_and_fourth_order() -> Result<(), crate::Error> {
        let mut h_rng = Rng::new(7, 11);
        let ham = Hamiltonian::new(16, 0.3, &mut h_rng);
        let mut s_rng = Rng::new(7, 13);
        let initial = ComplexState::haar_random(16, &mut s_rng)?;
        let e0 = ham.energy(&initial);

        let prop_coarse = Propagator::new(ham, 0.1);
        let mut s_coarse = initial.clone();
        let mut max_coarse = 0.0_f64;
        for _ in 0..50 {
            prop_coarse.step_fixed(&mut s_coarse);
            assert!((s_coarse.norm_sq() - 1.0).abs() < 1e-13);
            max_coarse = max_coarse.max((prop_coarse.hamiltonian.energy(&s_coarse) - e0).abs());
        }

        // Exact time reversibility: step forward then backward by -dt.
        let mut rev = initial.clone();
        prop_coarse.step_fixed(&mut rev);
        prop_coarse.step_arbitrary(&mut rev, -0.1);
        for (&a, &b) in initial.re.iter().zip(&rev.re) {
            assert!((a - b).abs() < 1e-13);
        }
        for (&a, &b) in initial.im.iter().zip(&rev.im) {
            assert!((a - b).abs() < 1e-13);
        }

        // Halving dt should reduce 4th-order energy drift by ~16x.
        let mut h_rng2 = Rng::new(7, 11);
        let ham2 = Hamiltonian::new(16, 0.3, &mut h_rng2);
        let prop_fine = Propagator::new(ham2, 0.05);
        let mut s_fine = initial;
        let mut max_fine = 0.0_f64;
        for _ in 0..100 {
            prop_fine.step_fixed(&mut s_fine);
            max_fine = max_fine.max((prop_fine.hamiltonian.energy(&s_fine) - e0).abs());
        }
        assert!(max_coarse > 1e-10);
        assert!(max_coarse / max_fine > 12.0);
        Ok(())
    }

    #[test]
    fn orthogonal_mixer_is_exact_for_odd_and_even_dimensions() {
        for d in [3, 8, 17, 64] {
            let mut rng = Rng::new(42, d as u64);
            let mixer = OrthogonalMixer::new(d, &mut rng);
            let orig: Vec<f64> = (0..d).map(|i| (i as f64 + 1.0).sin()).collect();
            let mut work = orig.clone();
            mixer.apply(&mut work);
            let norm_orig: f64 = orig.iter().map(|x| x * x).sum();
            let norm_work: f64 = work.iter().map(|x| x * x).sum();
            assert!((norm_orig - norm_work).abs() < 1e-12);
            mixer.apply_transpose(&mut work);
            for (a, b) in orig.iter().zip(&work) {
                assert!((a - b).abs() < 1e-12);
            }
        }
    }

    #[test]
    fn jacobi_and_unbiased_effective_dim_match_analytic_values() -> Result<(), crate::Error> {
        let mat = [2.0, 1.0, 0.0, 1.0, 2.0, 0.0, 0.0, 0.0, 5.0];
        let (evals, _) = jacobi_eigen(&mat, 3)?;
        assert!((evals[0] - 5.0).abs() < 1e-12);
        assert!((evals[1] - 3.0).abs() < 1e-12);
        assert!((evals[2] - 1.0).abs() < 1e-12);

        // Haar-initialized unitary orbit on C^32 has expected participation ratio (32 + 1) / 2 = 16.5.
        let mut h_rng = Rng::new(99, 1);
        let ham = Hamiltonian::new(32, 0.0, &mut h_rng);
        let mut s_rng = Rng::new(99, 2);
        let mut st = ComplexState::haar_random(32, &mut s_rng)?;
        let prop = Propagator::new(ham, 0.05);
        let mut snaps = Vec::with_capacity(128);
        for _ in 0..128 {
            prop.advance(&mut st, 3.0);
            snaps.push(st.clone());
        }
        let deff = unbiased_effective_dim(&snaps, 0);
        assert!((10.0..26.0).contains(&deff), "unexpected deff={deff}");
        Ok(())
    }
}
