# Track D — For Skeptics (Axioms, Premises, and Sharpest Objections)

**Core question:** What is actually proved with zero physical assumptions, what is conditional on $\omega = 9/4$ (from a 2026 preprint), what depends on `P`, `H1`, or `H2`, and how are the hardest objections answered?

> **Standalone fast-track:** See **[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification)** (`S7_DimensionalClassification.lean`, [`Capstone.lean`](https://github.com/todd866/dimensional-unification/blob/main/DimensionalUnification/Capstone.lean) 65-theorem axiom audit, and [`docs/ANOMALIES_AND_PREDICTIONS.md`](https://github.com/todd866/dimensional-unification/blob/main/docs/ANOMALIES_AND_PREDICTIONS.md) warrant grading).

### 1. Epistemic separation in Lean 4
Every premise is an explicit theorem argument or `structure` field — **zero** global Lean `axiom` declarations exist beyond `{propext, Classical.choice, Quot.sound}`:
- **Tier 1 — Pure mathematics (0 physical premises):** Cut-vs-whole rank separation (`Whole.cuts_do_not_fix_whole`), separating test (`Whole.witness_not_limit_of_simultaneous_diagonal`), 3D Lie-bracket jet classification (`Whole.no_higher_solenoidal_law`), Galerkin no-excess (`Unification.Triads.galerkin_no_excess`), Zeitlin restriction (`Unification.OmegaMoves.matrixMul_restricts_commutator`), continuum infinite border rank (`Unification.InfiniteWhole.fullSymTriadLaw_borderRank_eq_top`), loop reconstruction (`Unification.LoopsDetermine.loopRecords_determine_up_to_conjugacy`), and exact Rényi-2 Page / `[[3,1,2]]` qutrit decoupling (`Unification.PageCurve.qutritCode_all_three_cuts_maximally_mixed`).
- **Tier 2 — Named physical principles (explicitly parameterized):** Einstein 1905 postulates (`Unification.Simultaneity.EinsteinBoostPostulates`), Clausius Second Law (`Unification.Landauer.ThermodynamicProcess`), K41 scaling (`Unification.Turbulence.KolmogorovScaling`), Jacobson null pencils (`Unification.Geometry.Pencils`), Busch effect additivity (`Unification.Quantum.EffectProbability`).
- **Tier 3 — External complexity input:** a 2026 preprint reports $\omega = 9/4$ (OpenAI; independent upper bounds by Amanov–van den Berg–Zuiddam and by Doğan–Lysikov–Sakabe–Walter), entered as an explicit conditional parameter (`Whole.record_side_nine_fourths`, `Unification.Registration.WholeProductScaling`).
- **Tier 4 — Unproved empirical hypotheses (`P`, `H1`, `H2`):**
  - `P` (restoring-machine registration): false for unbounded reversible machines (`Unification.Restoring.restoring_not_injective` contrasts Bennett's loophole with bounded-memory `Unification.SteadyRegistrar.bounded_whole_ratio_tendsto`).
  - `H1` (`Unification.Hinge.H1`): real 3D turbulence keeps the triad witness and resolves the standard K41 degrees-of-freedom count $\mathrm{Re}^{9/4} = (L/\eta)^3$ cells.
  - `H2` (`Unification.Hinge.H2`): biological/intelligent systems pair an `H1` whole with a low-dimensional rate-independent code layer.

### 2. Five sharpest objections, answered in one line each
1. *"Isn't $\mathrm{Re}^{9/4}$ just $(L/\eta)^3$ independent channels?"* — Yes for the K41 cell count alone; only the separating test $S \neq 0$ distinguishes a whole from $D_{n^2}$ (`Whole.diag_law_flattening_ranks`, `OBJECTIONS.md` #1).
2. *"A clocked computer multiplying matrices also passes $S \neq 0$."* — True! That is why an unclocked/clocked contrast is mandatory (`OBJECTIONS.md` #21).
3. *"Unrestricted Galerkin truncations have zero excess."* — Proved in Lean (`Unification.Triads.galerkin_no_excess`); the matrix-multiplication exponent $\omega$ lives in structure-preserving Euler–Zeitlin brackets (`Unification.OmegaMoves.matrixMul_restricts_commutator`, `OBJECTIONS.md` #9, #15).
4. *"Reversible computation evades Landauer heat."* — True with unbounded memory; bounded-memory steady-state registrars still diverge whenever $\omega > 2$ (conditionally, if $\omega = 9/4$, as $n^{1/4}$; `Unification.SteadyRegistrar.bounded_whole_ratio_tendsto`, `OBJECTIONS.md` #28).
5. *"What about the empirical JHTDB test (`flowtest`)?"* — Preregistered and reported verbatim: P1, P4(b), and $S \neq 0$ held; P2, P3, and 1D Modane failed under the stride-16 $64^3$ subsampling protocol.

### 3. Further reading
- [Full 28-item Objections & Answers](../../OBJECTIONS.md) · [SIGNIFICANCE.md](../SIGNIFICANCE.md) · [MAP.md](../MAP.md)
