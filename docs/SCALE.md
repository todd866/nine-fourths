# Scale and nested clocks

Hameroff, Bandyopadhyay and Lauretta describe microtubule resonances recurring in groups of three across frequency bands from hertz to terahertz. The Lean model represents the hierarchy as finitely many ideal oscillators with positive, fixed frequencies. A geometric ladder is one example. [Hameroff, Bandyopadhyay & Lauretta (2026), *Journal of Consciousness Studies* 33(1–2), 211–247, DOI 10.53765/20512201.33.1.211](https://doi.org/10.53765/20512201.33.1.211)

The results are in [Unification.Scale](../lean/mathlib/Unification/Scale.lean).

| Status | Claim | Lean result |
| --- | --- | --- |
| **Proved in the cell model** | At fixed positive spatial dimension $d$, the resolved degree count is $(L/\eta)^d$. It tends to infinity precisely when $\eta/L$ tends to zero. Without a convergence assumption, arbitrarily small relative cutoffs correspond to arbitrarily large counts. | `resolvedDegrees_tendsto_atTop_iff`, `resolvedDegrees_unbounded_iff` |
| **Conditional on Kolmogorov 1941 scaling** | Applying $L/\eta = \mathrm{Re}^{3/4}$ per axis gives $\mathrm{Re}^{3d/4}$ cells, with the ordinary-viscosity exponent from the dimension dial. The three-dimensional model gives $\mathrm{Re}^{9/4}$. | `resolvedDegrees_k41` |
| **Proved for ideal oscillators** | All frequency ratios are rational exactly when the hierarchy has a common positive period. A single irrational ratio prevents an exact joint return, and the real-time orbit of that pair is dense on the two-torus. The frequency bands in the paper give orders of magnitude. Exact rationality depends on the frequencies within them. | `Hierarchy.common_period_iff_rational_ratios`, `Hierarchy.no_return_of_irrational_ratio`, `Hierarchy.dense_pair_orbit` |
| **Proved for the specified readouts** | With a common period $T$, one clock reading $t\bmod T$ determines all level phases. Using the common reset as a shared origin gives pair entries that recover the clock-shift orbit. In the unlocked model, readouts of nonzero pair data invariant under all independent complex-unit changes of origin are precisely functions of closed loop products. A whole in the separating-test sense is certified by the additional input $S\ne0$. | `Hierarchy.phase_readout_of_common_period`, `Hierarchy.clocked_pair_entries_of_common_period`, `Hierarchy.unlocked_loop_readouts`, `Hierarchy.unlocked_carriesWhole_of_separatingTest` |

**Outside the model.** Orch OR collapse, anaesthetic data, and the physical mechanism of terahertz resonances are outside these proofs. The model also leaves out biological coupling and measured frequency ratios. Its common clock is a periodic reference in the oscillator model, with physical synchronization and frame choice treated separately elsewhere in the library.
