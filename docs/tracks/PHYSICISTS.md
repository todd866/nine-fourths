# Track B — For Physicists (Clockless Loops, Quantum Mechanics, and Horizon Thermodynamics)

**Core question:** What follows in physics when a coupled system has no global clock, and every spacetime record is paid in Landauer heat?

> **Standalone fast-track:** See **[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification)** (`S3` Goldilocks bridge, `S6` Ehrenfest + Jacobson `Clausius ⇔ Einstein`, `S10` 4×4 Stinespring CNOT dephasing & `4 ln 2 · ℓ_P²` area/bit, `S11` dark-bulk excess, and the [*Foundations of Physics* no-go draft](https://github.com/todd866/dimensional-unification/blob/main/papers/foundations-of-physics/manuscript.md)).

### 1. Special relativity rules out a free central clock
- `Unification.Simultaneity.einstein_postulates_force_lorentz_boost` derives the Lorentz boost directly from Einstein's 1905 postulates and proves no boost-invariant monotone global clock exists in $1+1$ or $1+3$ (`Unification.Simultaneity.no_central_clock`, `Unification.Simultaneity.not_exists_central_clock_4d`).
- Independent origin shifts $X_{ij} \mapsto u_i X_{ij} u_j^{-1}$ leave no individual off-diagonal entry invariant (`Unification.Clocks.exists_noninvariant_entry_of_card_ge_two`); shift-invariant observables factor precisely through closed loop products (`Unification.Clocks.shiftInvariant_iff_factors_through_cycles`).

### 2. Loop records are density matrices, and the fluid bracket is quantum
- **Traces & Born rule:** Circle-shift invariant polynomials are closed-loop sums (`Unification.Quantum.clockRecord_iff_closedLoops`), positive normalized record functionals are $\operatorname{tr}(\rho A)$ (`Unification.Quantum.record_density_unique`), Busch's additivity yields the Born rule (`Unification.Quantum.EffectProbability.born_rule`), and word traces reconstruct semisimple matrix actions up to similarity (`Unification.LoopsDetermine.loopRecords_determine_up_to_conjugacy`).
- **Ideal matrix fluid = quantum system:** Zeitlin's sine-bracket commutator has $\hbar_N = 2\pi/N$ converging to the Poisson bracket (`Unification.Quantum.poisson_coefficient_limit`), unitary transport solves von Neumann's equation with conserved Casimirs (`Unification.Correspondence.fluid_is_quantum`), and viscosity strictly lowers purity (`Unification.Correspondence.ViscousZeitlinFluid.viscosity_decoheres`).
- **Modular order finding:** In the Weyl clock-and-shift algebra, the residue ket $|1\rangle$ decomposes into normalized orbit eigenstates with exact Born probability $1/r$ (`Unification.OrderFinding.orbitPhase_born_probability`).

### 3. Horizons, Page curves, and Friedmann in one currency
- **Second Law → Landauer:** `Unification.Landauer.MemoryRegistrarModel.toRegistrar` derives $k_B T \ln 2$ per erased bit from Clausius's inequality alone.
- **Jacobson (1995):** Null-cone algebra (`Unification.Jacobson.symm_eq_smul_minkowski_of_null_vanish`), normal-frame contracted Bianchi (`Unification.Geometry.contracted_bianchi_normal`), and equilibrium Raychaudhuri focusing (`Unification.Geometry.raychaudhuri_focusing`) yield Einstein's field equation iff local Clausius registration holds (`Unification.Chain.bridge_three_canonical_horizon_gravity`).
- **Horizons & cosmology:** Schwarzschild (`Unification.BlackHole`), rotating/charged Kerr–Newman ergospheres & ZAMOs (`Unification.KerrNewman`), Rényi-2 Page curve + `[[3,1,2]]` qutrit code shadow (`Unification.PageCurve`), and de Sitter / Cai–Kim FLRW apparent-horizon registration (`Unification.Cosmology.friedmann_first_equation_of_registration_and_continuity`).

### 4. Further reading
- [Jacobson & Horizons in Lean 4](../../jacobson-lean/jacobson_lean.pdf) · [Quantum Loops paper](../../quantum-loops/quantum_loops.pdf) · [Horizons Part II](../../blackholes/horizons_part2.pdf)
