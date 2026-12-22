# Granular Science Modules (`domains/`: Lean 4 + Rust)

This subfolder keeps domain-specific formalizations and numerical evaluators **cleanly isolated**
from the core spine (`DimensionalUnification/`). See `manifest.json` for exact generated file, line,
and `#print axioms` counts.

| Domain | Lean 4 Bridge (`domains/lean/Domains/`) | Pure-`std` Rust Evaluator (`domains/rust/src/`) | Key Connection to the Spine |
|---|---|---|---|
| **Neurophysiology** | `Neurophysiology.lean` | `neurophysiology.rs` | Voltage-gated hysteresis (`−70 mV / −55 mV`), `2^n` channel bank lower bound, resting hold (`0` ticks) vs. action-potential cycle (`2` ticks, and `≥ 2 k_B T ln 2` when neither switch can predict the bit it overwrites), cortical ingress leverage |
| **Molecular Biology** | `MolecularBio.lean` | `molecular_bio.rs` | Geometric proofreading error decay (`q^r`), ATP budget ceiling, binary lipid-bilayer / conformational fold bound (`I ≤ β L`) |
| **Turbulence & Fluids** | `TurbulenceFluids.lean` | `turbulence_fluids.rs` | Kolmogorov K41 `3 × 3/4 = 9/4` exponent & `d = 3` matching, `Re^{9/4}` monotonicity, subgrid projection erasure floor |
| **Quantum Chemistry** | `QuantumChemistry.lean` | `quantum_chemistry.rs` | Unimodal Goldilocks turnover of `totalBridgeFloor` (strict decrease on `k ≤ m`, strict increase on `k ≥ m`, unique min at `k = m`), coherent transport `ΔH = 0` |
| **Machine Learning** | `MachineLearning.lean` | `machine_learning.rs` | Finite latent space bridging incompatible low-D modality/token projections under a compute/energy budget, exhaustive 2-bit mismatch witness |
| **Criticality & Sloppy Layers** | `Criticality.lean` | `criticality.rs` | Machta et al. sloppy FIM compression, Barato–Seifert TUR quadratic precision–heat floor, 2D Ising `ν = 1` correlation divergence, **exact `4×4` toroidal 2D Ising (`2^16 = 65,536` states) FIM Jacobi eigensolver** ([studies ledger](CRITICALITY_STUDIES.md)) |
| **Quantum Error Correction** | `QuantumErrorCorrection.lean` | `quantum_error_correction.rs` | `[[n, k]]` stabilizer-code syndrome reset heat floor (`(n - k) k_B T ln 2`), temperature-independent horizon area floor (`4 ln 2 ħ G_N (n - k)`), erasure-free logical gates, active ingress leverage |
| **Finite-Time Thermodynamics** | `FiniteTimeThermo.lean` | `finite_time_thermo.rs` | Speed-limit overhead `(c₀ + c₁ k) / τ`, strict decrease with protocol duration, Goldilocks `k = m` preservation via `α_eff = α + c₁ / (τ k_B T ln 2)`, quasistatic convergence |
| **Metric-Graph Gravity** | `MetricGraphGravity.lean` | `metric_graph_gravity.rs` | Weighted metric graph coupled to `S5.LocalAnchorNetwork` delay-period anchor clocks, differential per-site horizon area floors, global intrinsic forward arrow |
| **Adversarial Game Theory** | `AdversarialGameTheory.lean` | `game_theory.rs` | Dual-bubble deadband silent equilibrium (`0` ticks, `0` heat), `n`-bit strategy resolution (`≥ 2^n` states, `≥ n k_B T ln 2` probe-reset heat), bidirectional coupling witness |
| **Quantum Horizon Bridge** *(mirrors `S10`)* | `S10_QuantumHorizonBridge.lean` | `quantum_horizon.rs` | 4×4 Stinespring CNOT dephasing, exact `2×2` von Neumann entropy, end-to-end `ΔS → Landauer heat → 4 ln 2 ℓ_P²` chain |
| **Cosmology Dark Bulk** *(mirrors `S11`)* | `S11_FoldRelaxationAndPredictions.lean` | `cosmology_dark_bulk.rs` | Dark-bulk gravitational excess `R_GL = 1 + δA_dark / δA_EM` and fold–crumple–relaxation mid-epoch window |

## Build & Verify

```bash
# Optional Lean 4 domain library (core spine remains defaultTargets)
lake build Domains

# Zero-dependency Rust crate (unit tests, text summary, and structured JSON output)
cargo test --manifest-path domains/rust/Cargo.toml
cargo run --quiet --manifest-path domains/rust/Cargo.toml
cargo run --quiet --manifest-path domains/rust/Cargo.toml -- --json | python3 -m json.tool
```

## Warrant Boundary

Each Lean theorem proves an exact logical consequence of the spine's typed structures using only `[propext, Classical.choice, Quot.sound]`. Each Rust module verifies exact arithmetic identities (including exact finite-lattice enumeration with zero Monte Carlo sampling noise) and illustrative physical calibrations (e.g., `T = 310.15 K` physiology, `T = 298.15 K` chemistry, `T = 15 mK` QEC, `Re = 10³..10⁸` turbulence). Physical identifications (such as mapping ATP hydrolysis cost onto `α k_B T ln 2` or real channel kinetics onto a sharp two-threshold latch) are **explicit empirical models**, not derived microscopic dynamics.
