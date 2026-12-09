//! Thermodynamic, kinetic-cycle, and biophysical auditor for bacterial flagellar motors,
//! archaeal archaella, and eukaryotic ciliary oscillators.
//!
//! Every computable formula mirrors a machine-checked Tier-A Lean 4 theorem under
//! `Unification.CellBio.Motors`:
//! - `energetics`: Second Law efficiency bound `τ · 2π ≤ n · q · Δp` and ATP analogue
//!   `τ · 2π ≤ n_ATP · ΔG_ATP`, plus implied stoichiometry lower bounds (`Energetics.lean`).
//! - `torque_speed`: Two-step stator mechanochemical cycle and closed-form knee speed
//!   (`TorqueSpeed.lean`).
//! - `stator_recruitment`: Catch-bond stator adsorption vs slip-bond contrast
//!   (`StatorRecruitment.lean`).
//! - `conformational_spread`: Exact 1D periodic Ising C-ring Hill coefficient, coupling
//!   threshold, and brute-force `2^N` Boltzmann cross-check (`ConformationalSpread.lean`).
//! - `kinetic_cycle`: JSON-compatible finite reversible kinetic state-diagram auditor
//!   reporting fundamental cycle affinities, Wegscheider/Haldane closure violations, and
//!   unicyclic steady-state rotation currents (`KineticCycle.lean`).
//! - `hook_ruler`: Stochastic FliK molecular ruler mean, variance, and tail narrowing
//!   (`HookRuler.lean`).
//! - `cilia_hopf`: Reduced two-variable dynein sliding-control oscillator Hopf threshold
//!   and static-buckling audit (`CiliaHopf.lean`).

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::f64::consts::TAU;

/// Exact CODATA 2018 elementary charge in `pN·nm / mV`:
/// `1 e · 1 mV = 1.602176634e-19 C · 1e-3 V · 1e21 pN·nm/J = 0.1602176634 pN·nm`.
pub const ELEMENTARY_CHARGE_PN_NM_PER_MV: f64 = 0.160_217_663_4;

/// Thermal energy `k_B T` at 298.15 K in `pN·nm` (`1.380649e-23 * 298.15 * 1e21`).
pub const KT_298K_PN_NM: f64 = 4.116_404_993_5;

/// Energetics audit functions mirroring `Unification.CellBio.Motors.Energetics`.
pub mod energetics {
    use super::{ELEMENTARY_CHARGE_PN_NM_PER_MV, TAU};
    use serde::{Deserialize, Serialize};

    /// Input specification for auditing an ion-driven bacterial flagellar motor.
    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct IonMotorSpec {
        /// Human-readable label and literature citation.
        pub label: String,
        /// Measured mechanical torque `τ` in `pN·nm`.
        pub torque_pn_nm: f64,
        /// Transmembrane ion-motive force `Δp` in `mV` (positive magnitude).
        pub imf_mv: f64,
        /// Ion charge valence `z` (1.0 for H⁺ or Na⁺).
        pub valence: f64,
        /// Optional reported ion stoichiometry `n` (ions per revolution) to audit.
        pub reported_ions_per_rev: Option<f64>,
    }

    /// Result of auditing an ion-driven rotary motor against the Second Law bound.
    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct IonMotorAudit {
        /// Input label.
        pub label: String,
        /// Mechanical work per complete revolution `W = 2π · τ` in `pN·nm`.
        pub work_per_rev_pn_nm: f64,
        /// Energy per ion `q · Δp` in `pN·nm`.
        pub energy_per_ion_pn_nm: f64,
        /// Implied thermodynamic lower bound `n_min = τ · 2π / (q · Δp)`.
        pub min_ions_per_rev: f64,
        /// Efficiency `η = (τ · 2π) / (n · q · Δp)` if `n` was provided.
        pub efficiency: Option<f64>,
        /// Thermodynamic stall torque `n · q · Δp / (2π)` if `n` was provided.
        pub stall_torque_pn_nm: Option<f64>,
        /// `true` if `reported_ions_per_rev` satisfies `n ≥ n_min` (or none was given).
        pub second_law_ok: bool,
    }

    /// Implied minimum ions per revolution `n_min(τ, Δp, z) = τ · 2π / (z · e · Δp)`.
    pub fn min_ions_per_rev(torque_pn_nm: f64, imf_mv: f64, valence: f64) -> f64 {
        let energy_per_ion = valence * ELEMENTARY_CHARGE_PN_NM_PER_MV * imf_mv;
        (torque_pn_nm * TAU) / energy_per_ion
    }

    /// Thermodynamic stall torque `τ_stall = n · z · e · Δp / (2π)` in `pN·nm`.
    pub fn ion_stall_torque_pn_nm(n_ions: f64, imf_mv: f64, valence: f64) -> f64 {
        let energy_per_ion = valence * ELEMENTARY_CHARGE_PN_NM_PER_MV * imf_mv;
        (n_ions * energy_per_ion) / TAU
    }

    /// Audits an ion-driven motor against `τ · 2π ≤ n · q · Δp`.
    pub fn audit_ion_motor(spec: &IonMotorSpec) -> IonMotorAudit {
        let work_per_rev = spec.torque_pn_nm * TAU;
        let energy_per_ion = spec.valence * ELEMENTARY_CHARGE_PN_NM_PER_MV * spec.imf_mv;
        let n_min = work_per_rev / energy_per_ion;
        let (efficiency, stall_torque, ok) = match spec.reported_ions_per_rev {
            Some(n) => {
                let e_in = n * energy_per_ion;
                let eff = work_per_rev / e_in;
                let stall = e_in / TAU;
                (Some(eff), Some(stall), n >= n_min - 1e-12)
            }
            None => (None, None, true),
        };
        IonMotorAudit {
            label: spec.label.clone(),
            work_per_rev_pn_nm: work_per_rev,
            energy_per_ion_pn_nm: energy_per_ion,
            min_ions_per_rev: n_min,
            efficiency,
            stall_torque_pn_nm: stall_torque,
            second_law_ok: ok,
        }
    }

    /// Input specification for auditing an ATP-driven rotary motor (e.g. archaellum).
    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct AtpMotorSpec {
        /// Human-readable label and literature citation.
        pub label: String,
        /// Mechanical torque `τ` in `pN·nm`.
        pub torque_pn_nm: f64,
        /// Free energy released per ATP hydrolysis `ΔG_ATP` in `pN·nm`.
        pub delta_g_atp_pn_nm: f64,
        /// Reported ATP molecules hydrolysed per revolution `n_ATP`.
        pub reported_atp_per_rev: f64,
    }

    /// Result of auditing an ATP-driven rotary motor against `τ · 2π ≤ n_ATP · ΔG_ATP`.
    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct AtpMotorAudit {
        /// Input label.
        pub label: String,
        /// Mechanical work per revolution `2π · τ` in `pN·nm`.
        pub work_per_rev_pn_nm: f64,
        /// Chemical energy input per revolution `n_ATP · ΔG_ATP` in `pN·nm`.
        pub energy_input_pn_nm: f64,
        /// Implied lower bound `n_ATP,min = τ · 2π / ΔG_ATP`.
        pub min_atp_per_rev: f64,
        /// Full-revolution thermodynamic efficiency `η = (2π · τ) / (n_ATP · ΔG_ATP)`.
        pub efficiency: f64,
        /// Per-radian ratio `τ / (n_ATP · ΔG_ATP)` (without the `2π` radian-per-revolution factor).
        pub efficiency_missing_two_pi: f64,
        /// Thermodynamic stall torque `n_ATP · ΔG_ATP / (2π)` in `pN·nm`.
        pub stall_torque_pn_nm: f64,
        /// `true` iff `reported_atp_per_rev ≥ min_atp_per_rev`.
        pub second_law_ok: bool,
    }

    /// Implied minimum ATP molecules per revolution `τ · 2π / ΔG_ATP`.
    pub fn min_atp_per_rev(torque_pn_nm: f64, delta_g_atp_pn_nm: f64) -> f64 {
        (torque_pn_nm * TAU) / delta_g_atp_pn_nm
    }

    /// Audits an ATP-driven rotary motor against `τ · 2π ≤ n_ATP · ΔG_ATP`.
    pub fn audit_atp_motor(spec: &AtpMotorSpec) -> AtpMotorAudit {
        let work_per_rev = spec.torque_pn_nm * TAU;
        let energy_input = spec.reported_atp_per_rev * spec.delta_g_atp_pn_nm;
        let n_min = work_per_rev / spec.delta_g_atp_pn_nm;
        AtpMotorAudit {
            label: spec.label.clone(),
            work_per_rev_pn_nm: work_per_rev,
            energy_input_pn_nm: energy_input,
            min_atp_per_rev: n_min,
            efficiency: work_per_rev / energy_input,
            efficiency_missing_two_pi: spec.torque_pn_nm / energy_input,
            stall_torque_pn_nm: energy_input / TAU,
            second_law_ok: spec.reported_atp_per_rev >= n_min - 1e-12,
        }
    }
}

/// Two-step stator mechanochemical cycle mirroring `Unification.CellBio.Motors.TorqueSpeed`.
pub mod torque_speed {
    use serde::{Deserialize, Serialize};

    /// Two-step stator cycle parameters `(k_c, δ, Δμ, γ)`.
    #[derive(Debug, Clone, Copy, Serialize, Deserialize)]
    pub struct StatorCycle {
        /// Chemical / ion-translocation step rate `k_c > 0`.
        pub k_chem: f64,
        /// Angular advance per step `δ > 0`.
        pub step_angle: f64,
        /// Free energy per step `Δμ > 0`.
        pub step_free_energy: f64,
        /// Internal mechanical drag `γ > 0`.
        pub internal_drag: f64,
    }

    impl StatorCycle {
        /// Thermodynamic stall torque `τ_stall = Δμ / δ`.
        pub fn stall_torque(&self) -> f64 {
            self.step_free_energy / self.step_angle
        }

        /// Kinetic rate ceiling `ω_c = δ · k_c`.
        pub fn kinetic_ceiling(&self) -> f64 {
            self.step_angle * self.k_chem
        }

        /// Zero-torque maximum speed `ω_max = ω_c · τ_stall / (τ_stall + γ · ω_c)`.
        pub fn max_speed(&self) -> f64 {
            let wc = self.kinetic_ceiling();
            let tau0 = self.stall_torque();
            (wc * tau0) / (tau0 + self.internal_drag * wc)
        }

        /// Closed-form knee speed `ω_knee = ω_c · (1 - √(γ · ω_c / (τ_stall + γ · ω_c)))`.
        pub fn knee_speed(&self) -> f64 {
            let wc = self.kinetic_ceiling();
            let tau0 = self.stall_torque();
            let r = (self.internal_drag * wc) / (tau0 + self.internal_drag * wc);
            wc * (1.0 - r.sqrt())
        }

        /// Torque as a function of speed `τ(ω) = τ_stall - (γ · ω_c · ω) / (ω_c - ω)`.
        pub fn torque(&self, omega: f64) -> f64 {
            let wc = self.kinetic_ceiling();
            self.stall_torque() - (self.internal_drag * wc * omega) / (wc - omega)
        }

        /// Exact derivative `dτ/dω = -γ · ω_c² / (ω_c - ω)²`.
        pub fn torque_slope(&self, omega: f64) -> f64 {
            let wc = self.kinetic_ceiling();
            let gap = wc - omega;
            -(self.internal_drag * wc * wc) / (gap * gap)
        }

        /// Steady-state speed as a function of load torque `ω(τ)` for `τ < τ_stall`.
        pub fn speed(&self, tau: f64) -> f64 {
            let t_step = 1.0 / self.k_chem
                + (self.internal_drag * self.step_angle) / (self.stall_torque() - tau);
            self.step_angle / t_step
        }

        /// Mechanical power `P(ω) = ω · τ(ω)`.
        pub fn power(&self, omega: f64) -> f64 {
            omega * self.torque(omega)
        }
    }
}

/// Catch-bond stator recruitment mirroring `Unification.CellBio.Motors.StatorRecruitment`.
pub mod stator_recruitment {
    use serde::{Deserialize, Serialize};

    /// Exponential Bell catch-bond stator recruitment model `k_off(L) = k_off0 · exp(-α L)`.
    #[derive(Debug, Clone, Copy, Serialize, Deserialize)]
    pub struct BellCatchBond {
        /// Maximum number of stator docking sites `N_max`.
        pub n_max: usize,
        /// Stator arrival rate `k_on > 0`.
        pub k_on: f64,
        /// Zero-load dissociation rate `k_off0 > 0`.
        pub k_off0: f64,
        /// Force sensitivity parameter `α > 0`.
        pub alpha: f64,
        /// Single-stator torque contribution `τ₁ > 0`.
        pub unit_torque: f64,
    }

    impl BellCatchBond {
        /// Catch-bond dissociation rate `k_off(L) = k_off0 · exp(-α L)`.
        pub fn k_off(&self, load: f64) -> f64 {
            self.k_off0 * (-self.alpha * load).exp()
        }

        /// Single-site equilibrium occupancy `p_bound(L) = k_on / (k_on + k_off(L))`.
        pub fn site_occupancy(&self, load: f64) -> f64 {
            self.k_on / (self.k_on + self.k_off(load))
        }

        /// Equilibrium mean number of bound stator units `N_eq(L) = N_max · p_bound(L)`.
        pub fn eq_stators(&self, load: f64) -> f64 {
            (self.n_max as f64) * self.site_occupancy(load)
        }

        /// Equilibrium high-load torque `τ_eq(L) = τ₁ · N_eq(L)`.
        pub fn eq_torque(&self, load: f64) -> f64 {
            self.unit_torque * self.eq_stators(load)
        }

        /// Slip-bond contrast equilibrium stator count with `k_off_slip(L) = k_off0 · exp(+α L)`.
        pub fn slip_bond_eq_stators(&self, load: f64) -> f64 {
            let k_off_slip = self.k_off0 * (self.alpha * load).exp();
            (self.n_max as f64) * (self.k_on / (self.k_on + k_off_slip))
        }
    }
}

/// C-ring conformational spread mirroring `Unification.CellBio.Motors.ConformationalSpread`.
pub mod conformational_spread {
    /// Closed-form 1D periodic Ising ring susceptibility / effective Hill coefficient:
    /// `χ_N(J) = ((1 + tanh J) / (1 - tanh J)) · ((1 - (tanh J)^N) / (1 + (tanh J)^N))`.
    pub fn ising_ring_hill(n: usize, j_coupling: f64) -> f64 {
        let t = j_coupling.tanh();
        let tn = t.powi(n as i32);
        ((1.0 + t) / (1.0 - t)) * ((1.0 - tn) / (1.0 + tn))
    }

    /// Explicit coupling threshold `J_crit(N, ε) = ((N - 1) · ln 2 + ln((1 - ε) / ε)) / 4`
    /// ensuring `P(coherent) > 1 - ε` at midpoint `h = 0`.
    pub fn coupling_threshold(n: usize, eps: f64) -> f64 {
        (((n.saturating_sub(1)) as f64) * 2.0_f64.ln() + ((1.0 - eps) / eps).ln()) / 4.0
    }

    /// Effective CheY-P biasing field `h(c) = (1/2) ln((1 + c / K_CW) / (1 + c / K_CCW)) - h₀`.
    pub fn chey_field(k_cw: f64, k_ccw: f64, h0: f64, conc: f64) -> f64 {
        0.5 * ((1.0 + conc / k_cw) / (1.0 + conc / k_ccw)).ln() - h0
    }

    /// Exact brute-force `2^N`-state Boltzmann evaluation of `(coherent_prob, boltzmann_hill)`
    /// at `h = 0` for small rings (`1 ≤ N ≤ 16`), directly verifying the Lean definitions.
    pub fn exact_boltzmann_ring(n: usize, j_coupling: f64) -> Option<(f64, f64)> {
        if n == 0 || n > 16 {
            return None;
        }
        let states = 1usize << n;
        let mut z = 0.0_f64;
        let mut w_coh = 0.0_f64;
        let mut m2_sum = 0.0_f64;
        let shift = j_coupling * (n as f64);
        for mask in 0..states {
            let mut domain_walls = 0usize;
            let mut mag = 0.0_f64;
            for i in 0..n {
                let s_i = (mask >> i) & 1;
                let s_next = (mask >> ((i + 1) % n)) & 1;
                if s_i != s_next {
                    domain_walls += 1;
                }
                mag += if s_i == 1 { 1.0 } else { -1.0 };
            }
            // Shift energy by -J*N for numerical stability (cancels in ratios).
            let energy_rel = -j_coupling * (n as f64) + 2.0 * j_coupling * (domain_walls as f64);
            let w = (-(energy_rel + shift)).exp();
            z += w;
            if domain_walls == 0 {
                w_coh += w;
            }
            m2_sum += w * mag * mag;
        }
        let p_coh = w_coh / z;
        let hill = (m2_sum / z) / (n as f64);
        Some((p_coh, hill))
    }
}

/// Finite reversible kinetic state-diagram auditor mirroring `Unification.CellBio.Motors.KineticCycle`.
///
/// Accepts JSON state-diagram inputs compatible with kinetic-cycle audit workflows.
pub mod kinetic_cycle {
    use super::{BTreeMap, HashMap, VecDeque};
    use serde::{Deserialize, Serialize};

    /// Directed transition entry in a kinetic state diagram JSON file.
    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct Transition {
        /// Source state identifier.
        pub from: String,
        /// Target state identifier.
        pub to: String,
        /// Transition rate constant `k_{from → to}` (must be positive for active edges).
        pub rate: f64,
    }

    /// JSON-serializable finite reversible kinetic state diagram for a motor mechanochemical cycle.
    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct StateDiagramJson {
        /// Model name.
        pub name: String,
        /// Ordered list of discrete motor conformational states.
        pub states: Vec<String>,
        /// Directed transition rates between states.
        pub transitions: Vec<Transition>,
        /// Optional explicit cycles (each a sequence of state names `[s_0, s_1, ..., s_{k-1}]`,
        /// closed implicitly by `s_{k-1} → s_0`). When omitted, a fundamental cycle basis is
        /// computed automatically from a BFS spanning forest.
        #[serde(default)]
        pub cycles: Option<Vec<Vec<String>>>,
        /// Whether the model asserts zero thermodynamic driving force (equilibrium / passive).
        /// When `true`, any cycle with `|affinity| > tol` is flagged as a Wegscheider violation.
        #[serde(default)]
        pub zero_driving_force: bool,
        /// Tolerance on `|cycle_affinity|` in `k_B T` (default `1e-9`).
        #[serde(default = "default_tol")]
        pub affinity_tol: f64,
    }

    fn default_tol() -> f64 {
        1e-9
    }

    /// Audit readout for a single directed cycle in the state diagram.
    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct CycleAudit {
        /// Sequence of states around the cycle.
        pub states: Vec<String>,
        /// Forward rate product `∏ k⁺`.
        pub forward_prod: f64,
        /// Backward rate product `∏ k⁻`.
        pub backward_prod: f64,
        /// Ratio `forward_prod / backward_prod`.
        pub cycle_ratio: f64,
        /// Dimensionless cycle affinity `A = ln(forward_prod / backward_prod)` in units of `k_B T`.
        pub cycle_affinity_kt: f64,
        /// `true` iff `|cycle_affinity_kt| ≤ tol` (satisfies Wegscheider/Haldane closure).
        pub closed: bool,
    }

    /// Full audit report returned for a kinetic state diagram.
    #[derive(Debug, Clone, Serialize, Deserialize)]
    pub struct DiagramAuditReport {
        /// Model name.
        pub name: String,
        /// Number of states.
        pub num_states: usize,
        /// Number of undirected reversible edges.
        pub num_reversible_edges: usize,
        /// Edges present in one direction without a positive reverse transition.
        pub irreversibility_violations: Vec<(String, String)>,
        /// Per-cycle Wegscheider / affinity audit results.
        pub cycles: Vec<CycleAudit>,
        /// Maximum `|cycle_affinity_kt|` across all audited cycles.
        pub max_abs_affinity_kt: f64,
        /// `true` iff all transitions are reversible and all audited cycles satisfy Wegscheider
        /// closure within tolerance.
        pub cycle_closed: bool,
        /// Violations detected (irreversible edges, or nonzero cycle affinity when
        /// `zero_driving_force` is claimed).
        pub violations: Vec<String>,
    }

    /// Audits a JSON kinetic state diagram for microreversibility, cycle affinities, and
    /// Wegscheider/Haldane closure violations.
    pub fn audit_state_diagram(diagram: &StateDiagramJson) -> Result<DiagramAuditReport, String> {
        let mut idx_map: HashMap<&str, usize> = HashMap::new();
        for (i, s) in diagram.states.iter().enumerate() {
            if idx_map.insert(s.as_str(), i).is_some() {
                return Err(format!("duplicate state name: {s}"));
            }
        }
        let n = diagram.states.len();
        let mut rates: BTreeMap<(usize, usize), f64> = BTreeMap::new();
        for t in &diagram.transitions {
            let &u = idx_map
                .get(t.from.as_str())
                .ok_or_else(|| format!("unknown source state: {}", t.from))?;
            let &v = idx_map
                .get(t.to.as_str())
                .ok_or_else(|| format!("unknown target state: {}", t.to))?;
            if u == v {
                return Err(format!("self-transition disallowed on state {}", t.from));
            }
            if !t.rate.is_finite() || t.rate < 0.0 {
                return Err(format!(
                    "invalid transition rate {} on {} -> {}",
                    t.rate, t.from, t.to
                ));
            }
            if t.rate > 0.0 {
                rates.insert((u, v), t.rate);
            }
        }

        let mut violations = Vec::new();
        let mut irrev = Vec::new();
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut rev_edge_count = 0usize;

        for &(u, v) in rates.keys() {
            if rates.contains_key(&(v, u)) {
                adj[u].push(v);
                if u < v {
                    rev_edge_count += 1;
                }
            } else {
                irrev.push((diagram.states[u].clone(), diagram.states[v].clone()));
                violations.push(format!(
                    "microreversibility violation: {} -> {} has positive rate without reverse transition",
                    diagram.states[u], diagram.states[v]
                ));
            }
        }
        for nbrs in &mut adj {
            nbrs.sort_unstable();
            nbrs.dedup();
        }

        let cycle_indices: Vec<Vec<usize>> = match &diagram.cycles {
            Some(explicit) => {
                let mut out = Vec::with_capacity(explicit.len());
                for cyc in explicit {
                    if cyc.len() < 3 {
                        return Err("explicit cycle must have at least 3 states".to_string());
                    }
                    let mut ids = Vec::with_capacity(cyc.len());
                    for s in cyc {
                        let &id = idx_map
                            .get(s.as_str())
                            .ok_or_else(|| format!("unknown state in cycle: {s}"))?;
                        ids.push(id);
                    }
                    out.push(ids);
                }
                out
            }
            None => fundamental_cycle_basis(n, &adj),
        };

        let mut cycle_audits = Vec::with_capacity(cycle_indices.len());
        let mut max_abs_aff = 0.0_f64;

        for cyc in cycle_indices {
            let m = cyc.len();
            let mut fwd = 1.0_f64;
            let mut bwd = 1.0_f64;
            for k in 0..m {
                let u = cyc[k];
                let v = cyc[(k + 1) % m];
                let kf = rates.get(&(u, v)).copied().ok_or_else(|| {
                    format!(
                        "missing forward rate {} -> {} in cycle",
                        diagram.states[u], diagram.states[v]
                    )
                })?;
                let kb = rates.get(&(v, u)).copied().ok_or_else(|| {
                    format!(
                        "missing reverse rate {} -> {} in cycle",
                        diagram.states[v], diagram.states[u]
                    )
                })?;
                fwd *= kf;
                bwd *= kb;
            }
            let ratio = fwd / bwd;
            let aff = ratio.ln();
            let closed = aff.abs() <= diagram.affinity_tol;
            if aff.abs() > max_abs_aff {
                max_abs_aff = aff.abs();
            }
            let state_names: Vec<String> = cyc.iter().map(|&i| diagram.states[i].clone()).collect();
            if diagram.zero_driving_force && !closed {
                violations.push(format!(
                    "Wegscheider violation on cycle {:?}: affinity = {:.6e} k_B T (tol {:.1e})",
                    state_names, aff, diagram.affinity_tol
                ));
            }
            cycle_audits.push(CycleAudit {
                states: state_names,
                forward_prod: fwd,
                backward_prod: bwd,
                cycle_ratio: ratio,
                cycle_affinity_kt: aff,
                closed,
            });
        }

        let cycle_closed = irrev.is_empty() && cycle_audits.iter().all(|c| c.closed);

        Ok(DiagramAuditReport {
            name: diagram.name.clone(),
            num_states: n,
            num_reversible_edges: rev_edge_count,
            irreversibility_violations: irrev,
            cycles: cycle_audits,
            max_abs_affinity_kt: max_abs_aff,
            cycle_closed,
            violations,
        })
    }

    /// Extracts a fundamental cycle basis of an undirected graph via BFS spanning forest.
    fn fundamental_cycle_basis(n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
        let mut visited = vec![false; n];
        let mut parent: Vec<Option<usize>> = vec![None; n];
        let mut depth = vec![0usize; n];
        let mut tree_edges: BTreeMap<(usize, usize), bool> = BTreeMap::new();
        let mut non_tree_edges: Vec<(usize, usize)> = Vec::new();

        for root in 0..n {
            if visited[root] {
                continue;
            }
            visited[root] = true;
            let mut q = VecDeque::new();
            q.push_back(root);
            while let Some(u) = q.pop_front() {
                for &v in &adj[u] {
                    if !visited[v] {
                        visited[v] = true;
                        parent[v] = Some(u);
                        depth[v] = depth[u] + 1;
                        let key = if u < v { (u, v) } else { (v, u) };
                        tree_edges.insert(key, true);
                        q.push_back(v);
                    }
                }
            }
        }

        for (u, nbrs) in adj.iter().enumerate() {
            for &v in nbrs {
                if u < v && !tree_edges.contains_key(&(u, v)) {
                    non_tree_edges.push((u, v));
                }
            }
        }

        let mut cycles = Vec::with_capacity(non_tree_edges.len());
        for (u, v) in non_tree_edges {
            let mut path_u = Vec::new();
            let mut path_v = Vec::new();
            let mut a = u;
            let mut b = v;
            while depth[a] > depth[b] {
                path_u.push(a);
                if let Some(p) = parent[a] {
                    a = p;
                } else {
                    break;
                }
            }
            while depth[b] > depth[a] {
                path_v.push(b);
                if let Some(p) = parent[b] {
                    b = p;
                } else {
                    break;
                }
            }
            while a != b {
                path_u.push(a);
                path_v.push(b);
                match (parent[a], parent[b]) {
                    (Some(pa), Some(pb)) => {
                        a = pa;
                        b = pb;
                    }
                    _ => break,
                }
            }
            path_u.push(a);
            path_v.reverse();
            path_u.extend(path_v);
            if path_u.len() >= 3 {
                cycles.push(path_u);
            }
        }
        cycles
    }

    /// Exact steady-state net ring current `J` and cycle affinity `A` for an `m`-state
    /// unicyclic stator ring (`k_fwd[i]: i → i+1`, `k_rev[i]: i+1 → i`), using the exact
    /// King–Altman / Hill spanning-tree formula for unicyclic rings.
    pub fn unicyclic_steady_current(k_fwd: &[f64], k_rev: &[f64]) -> Result<(f64, f64), String> {
        let m = k_fwd.len();
        if m < 3 || k_rev.len() != m {
            return Err("unicyclic ring requires m >= 3 matching forward/reverse rates".to_string());
        }
        let mut fwd_prod = 1.0_f64;
        let mut rev_prod = 1.0_f64;
        for i in 0..m {
            if k_fwd[i] <= 0.0 || k_rev[i] <= 0.0 {
                return Err("all unicyclic rates must be strictly positive".to_string());
            }
            fwd_prod *= k_fwd[i];
            rev_prod *= k_rev[i];
        }
        // King–Altman weight of state i is the sum over all m spanning trees directed into i.
        // Removing edge (r, r+1) breaks the cycle into a path directed into i.
        let mut z = 0.0_f64;
        for i in 0..m {
            let mut w_i = 0.0_f64;
            for cut in 0..m {
                // Path from (cut+1) forward to i uses k_fwd; path from cut backward to i uses k_rev.
                let mut tree_prod = 1.0_f64;
                let mut cur = (cut + 1) % m;
                while cur != i {
                    tree_prod *= k_fwd[cur];
                    cur = (cur + 1) % m;
                }
                let mut cur_b = cut;
                while cur_b != i {
                    let prev = (cur_b + m - 1) % m;
                    tree_prod *= k_rev[prev];
                    cur_b = prev;
                }
                w_i += tree_prod;
            }
            z += w_i;
        }
        let current = (fwd_prod - rev_prod) / z;
        let affinity = (fwd_prod / rev_prod).ln();
        Ok((current, affinity))
    }
}

/// Stochastic FliK molecular ruler mirroring `Unification.CellBio.Motors.HookRuler`.
pub mod hook_ruler {
    use serde::{Deserialize, Serialize};

    /// Constant-stiffness FliK stochastic ruler `(L_R, s)`.
    #[derive(Debug, Clone, Copy, Serialize, Deserialize)]
    pub struct StiffRuler {
        /// Ruler length threshold `L_R`.
        pub ruler_len: usize,
        /// Post-threshold switching stiffness `s ∈ (0, 1]`.
        pub stiffness: f64,
    }

    impl StiffRuler {
        /// Expected hook length `E[L] = L_R + (1 - s) / s`.
        pub fn mean_length(&self) -> f64 {
            (self.ruler_len as f64) + (1.0 - self.stiffness) / self.stiffness
        }

        /// Hook-length variance `Var(L) = (1 - s) / s²`.
        pub fn variance_length(&self) -> f64 {
            (1.0 - self.stiffness) / (self.stiffness * self.stiffness)
        }

        /// Survival tail `P(L ≥ L_R + m) = (1 - s)^m`.
        pub fn tail_prob(&self, excess: u32) -> f64 {
            (1.0 - self.stiffness).powi(excess as i32)
        }
    }
}

/// Reduced two-variable dynein sliding-control oscillator mirroring
/// `Unification.CellBio.Motors.CiliaHopf`.
pub mod cilia_hopf {
    use serde::{Deserialize, Serialize};

    /// Parameters of the two-variable ciliary dynein sliding-control oscillator.
    #[derive(Debug, Clone, Copy, Serialize, Deserialize)]
    pub struct DyneinOscillator {
        /// Passive elastic bending stiffness `K > 0`.
        pub stiffness: f64,
        /// Viscous drag `γ > 0`.
        pub drag: f64,
        /// Cubic nonlinear stiffening `β > 0`.
        pub nonlin: f64,
        /// Delayed recovery coupling stiffness `c > 0`.
        pub recovery: f64,
        /// Motor relaxation timescale `τ₀ > 0`.
        pub relax_time: f64,
    }

    impl DyneinOscillator {
        /// Whether dynamic recovery exceeds viscous drag (`c · τ₀ > γ`), required for a Hopf
        /// bifurcation to precede static buckling.
        pub fn satisfies_hopf_regime(&self) -> bool {
            self.recovery * self.relax_time > self.drag
        }

        /// Critical motor activity `A_c = K + γ / τ₀`.
        pub fn crit_activity(&self) -> f64 {
            self.stiffness + self.drag / self.relax_time
        }

        /// Static-buckling activity threshold `A_buck = K + c`.
        pub fn buckle_activity(&self) -> f64 {
            self.stiffness + self.recovery
        }

        /// Linearized Jacobian trace `tr J(A) = (A - A_c) / γ`.
        pub fn jac_trace(&self, activity: f64) -> f64 {
            (activity - self.crit_activity()) / self.drag
        }

        /// Linearized Jacobian determinant `det J(A) = (K + c - A) / (γ · τ₀)`.
        pub fn jac_det(&self, activity: f64) -> f64 {
            (self.buckle_activity() - activity) / (self.drag * self.relax_time)
        }

        /// Critical angular beat frequency `ω_c = √(det J(A_c))` when `c · τ₀ > γ`.
        pub fn crit_freq(&self) -> Option<f64> {
            let det = self.jac_det(self.crit_activity());
            if det > 0.0 {
                Some(det.sqrt())
            } else {
                None
            }
        }
    }
}
