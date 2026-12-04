# Rewriting P, H1 and H2

The Lean names below are in `Unification/RecordPrice.lean` and `Unification.Premises`.

## P — Derived from the second law and finite memory (`RecordPrice`, `P′`)

**Derived (`Unification/RecordPrice.lean`).** Premise P ("records cost heat") is no longer an independent premise; it is proved as a theorem of the Clausius inequality (`Landauer.ThermodynamicProcess.second_law`) and finite reusable memory (`SteadyRegistrar`).

- `RecordPrice.steady_registrar_heat` and `RecordPrice.bounded_registrar_heat`: in a `FiniteRegistrarRun` of capacity `C = Fintype.card Cell` coupled to a bath at `T > 0`, reversible-copy write stages satisfy `0 ≤ writeHeat` (`writeHeat_nonneg`) and reset stages satisfy `erasedBits * (k_B T ln 2) ≤ totalHeat` (`totalHeat_ge_erasedBits`) from `second_law` alone. Under `FiniteRegistrarRun.UniformCellReset`, combinatorial resets (`SteadyRegistrar.resets`) equal erased Shannon bits (`erasedBits_eq_resets_of_uniform`). Any valid run of `w` fresh writes therefore resets at least `w − C` cells and dissipates `≥ (w − C) k_B T ln 2` (`bounded_registrar_heat`); a steady cycle returning to its initial memory state (`IsSteadyCycle : final = start`) resets all `w` cells (`resets = w`), erases `w` bits (`w ln 2` nats), and dissipates `≥ w k_B T ln 2` and hence `≥ (w − C) k_B T ln 2` (`steady_registrar_heat`).
- `RecordPrice.record_rate_heat`: writing fresh records at rate `r` over time `t > 0` on fixed capacity `C` under `UniformCellReset` gives `totalHeat ≥ (r t − C) k_B T ln 2`. As `t → +∞`, the per-time floor `(r t − C) k_B T ln 2 / t` tends to `r k_B T ln 2` (`rate_heat_floor_tendsto`), so for every `ε > 0` the realized heat rate `totalHeat / t` eventually exceeds `r k_B T ln 2 − ε`.
- `RecordPrice.P_of_finite_registrar`: combines `steady_registrar_heat` and `record_rate_heat` with one definition (`PhysicalRecord`, `PhysicalRecordSet`: a physical record is a distinct fresh write of a steady finite-memory registrar) to construct `Registration.Registrar` (`Registrar.landauer` proved rather than assumed), derive the `Hinge.H1` turbulent record heat floor `k_B T ln 2 · Re^(9/4) ≤ totalHeat` on a single fixed finite memory, and recover the discrete-step overflow reset, window heat floor, and asymptotic `P'.heatRate` bound (`heatRate_pow_two_eq`).
- `RecordPrice.reversible_copy_free`: keeps Bennett's (1982) point explicit via zero-heat counterexample instances obeying `second_law`. Dropping `IsSteadyCycle` on capacity `C ≥ w ≥ 1` (`zeroHeatFiniteRun`) or dropping fixed finite capacity (unbounded cell supply `ℕ`, growing memory `Fin w`, or `reversibleSwapProcess` returning a local cell to blank by swapping into a fresh auxiliary cell) achieves `totalHeat = 0`, whereas keeping both forces `0 < totalHeat`. Both conditions are necessary.

**History-encoding view (`Premises.P'`).** Readouts become records, and the registrar pays Landauer heat for its writes. The restoring-machine model supplies one restoring write per separated product. `Coherence.coherence_no_erasure` gives zero erasure charge for a cohering endomap. Sustaining the interior still requires free-energy flow.

A carrier has a finite interior and a tolerance partition on its shadow. A perturbation stream can supply any word over the chosen alphabet. When the shadow returns to its class representative, the interior alone carries the remaining distinctions. If there are more histories than interior states, two histories must leave the same state. That loss of a distinction is the write in this model.

`P'.forced` gives the collision for any policy's final interior map. `P'.rate` restates `Coherence.coherence_overflow_heat` together with the Shannon bound on retained entropy. The erased-bit floor is the number of steps times log₂ of the alphabet size, less log₂ of the interior size. Under the thermal encoding premise, the corresponding heat floor is this deficit times kᵦ times bath temperature times ln 2. `P'.rate_tendsto` gives the limit of the floor per step. `P'.eventually_rate` puts the realized heat per step above that limit minus any positive slack for sufficiently long windows.

**Definitions and physical identifications that remain.**
1. *Definition of a physical record (`RecordPrice.PhysicalRecord`, `RecordPrice.PhysicalRecordSet`):* a physical record is a distinct fresh write (`SteadyRegistrar.Op.write` onto a blank cell, with overwrites counted as `reset` followed by `write`) of a steady finite-memory registrar (`IsSteadyCycle : final = start`).
2. *Definition of system entropy (`Landauer.shannonEntropy`, `Landauer.gibbsEntropy`):* statistical entropy of a finite state distribution `p` is `k_B S(p) = -k_B ∑ p(ω) ln p(ω)`.
3. *Second law of thermodynamics (`Landauer.ThermodynamicProcess.second_law`):* Clausius inequality `ΔS_system + Q / T ≥ 0` for coupling to a thermal bath with `k_B > 0` and `T > 0`.
4. *Fixed finite memory (`Fintype Mem`, capacity `C = Fintype.card Mem`):* all retained distinctions reside in a fixed finite carrier rather than being reversibly offloaded into an uncounted auxiliary reservoir (`reversible_copy_free`, and the output-register retention assumption in `P'`).
5. *Physical reset-bit identification (`RecordPrice.FiniteRegistrarRun.UniformCellReset`):* resetting an occupied binary cell erases a uniformly distributed 1-bit state (`ProbDist.uniformBit`) to a deterministic blank (`ProbDist.pointMass b`) without correlated side information, so one reset erases `1` bit (`ln 2` nats) of Shannon entropy. In `P'`, the corresponding statistical identification is uniform input histories on `History K T`; the bound concerns the heat floor per step and fixes neither sub-window write timing nor extra non-Landauer dissipation. Domain record-count hypotheses (such as `Hinge.H1.record_resolves_kolmogorov` or separated border-rank adequacy in `H1′`) belong to `H1` and the domain bridges rather than `P`.

## H1′ — A structure-preserving whole

**Old.** The Fourier–Galerkin law retains an active triad, and a separate Kolmogorov premise requires a finite record covering the Kolmogorov cell count. `GalerkinRank.galerkin_no_excess` and `GalerkinRank.galerkin_log_rank_div_log_cut` bound the ordinary Fourier–Galerkin rank relative to a cut and show that their growth exponents agree.

`H1'.borderRank_ge` and `H1'.record_gt_cut` take `Hinge.H1_zeitlin m flow` directly. This supplies m ≥ 2 and identifies the record as `flow.record`. The hinge gives a rectangular product restriction of the real matrix commutator. The rate and rank comparisons also assume that the ambient trilinear law contains the skew-Hermitian bracket `InfiniteWhole.zeitlinLaw (2 * m)` as a linear restriction.

**Proved.** `H1'.borderRank_ge` transfers the embedded product's lower bound of m² + 1 to the whole. `H1'.record_gt_cut` transfers it to the record size when the record is a budget for separated products, allowing pointwise limits. All three flattenings of the embedded matrix product have rank m² by `Whole.matrix_mul_flattening_ranks`. The record therefore exceeds each of those cuts.

For the record bound, its cells must support a separated representation up to the stated limit. A cut of the ambient whole needs its own upper bound of m². The comparison uses the block size m and these explicit rank hypotheses.

## H2′ — The code follows from overflow and heat minimization

`Hinge.H2Coherent` extends `Hinge.H2` with a sustained coherent interior, a finite code at overflow, and a feedback loop. The real-linear code and its shadow dimension bound come from `Hinge.H2`.

**New.** Compare encodings into the same finite carrier with full history erasure. Overflow makes every fitting encoding many-to-one. Keeping positive output entropy lowers the ideal heat charge compared with resetting all the history information.

`H2'.minimum` uses `P'.forced` and finds a heat-minimizing compressing encoding with positive retained entropy whenever the carrier has at least two states and is in overflow. `H2'.code_forced` gives the binary-register version and uses `Coherence.compress_cheaper` for the positive heat floor.

`H2'.code_at_first_overflow` supplies the witnesses for `Hinge.H2Coherent.encode`, `overflowRun`, `code_shorter_at_overflow` and `code_retains_entropy` when the binary register has positive bit length and fewer states than there are histories at first overflow. At `CodeOrigin.overflowStep`, these witnesses satisfy `CodeOrigin.CodePays`. The feedback fields separately require transition functions, shadow preservation, and injectivity of the joint interior–code evolution at overflow. The encoding model admits every map into the carrier and processes that attain equality in the second-law inequality. Physical attainability requires evidence about the carrier dynamics.

## Free will — Which merge occurs

The `FW` theorems are the new content. A fixed registered past can admit multiple equally cheap continuations whose next writes merge different histories.

**Proved.** `FW.not_which` constructs two optima with the same registered past, the same model heat, and a pair of histories merged by only one optimum. Even after ignoring output labels, `FW.no_selection_from_record` rules out a single function of the registered past that gives the merge relation for every optimum. `FW.no_self_record` shows that a nonempty interior cannot encode all combinations of its own state and at least two histories inside that same interior. `Metatime.metatime_necessary` gives a related silent-change result for continuous trajectories and registered clocks.

**Premises.** The two-choice result needs at least two carrier states, uniform histories and the same policy class as H2′. The self-record result assumes the full interior–history product is possible. The complete record cannot exist in that model. An independently specified selection law on the underlying state is still compatible with the two-choice result.

**Prior art.** `FW.no_self_record` is a finite counting form of a known limit. Breuer proved that no system can measure its own complete state exactly (T. Breuer, "The impossibility of accurate state self-measurements", *Philosophy of Science* 62 (1995) 197–214, doi:10.1086/289852). Wolpert proved that no physical inference device can infer every property of a universe containing it, and that two devices cannot each infer the other (D. H. Wolpert, "Physical limits of inference", *Physica D* 237 (2008) 1257–1281, doi:10.1016/j.physd.2008.03.040). The Lean statement is a machine-checked finite instance of that limit, not a new one. What is new here is `FW.not_which` and `FW.no_selection_from_record`: the record forces *that* a merge happens while leaving *which* merge undetermined by the registered past, at equal heat.

## Candidate physics claim — A structure-set rate law

`P'.excess` compares logarithmic heat rates under the rank and cut hypotheses. The number of equally likely whole input symbols per step must bound the whole's separated border rank from above. Each cut being compared must have at most m² equally likely input symbols per step. With a common step definition and bath, the whole then has a strictly higher limiting heat floor per step. A larger observed heat in the whole would require additional evidence, since a cut can dissipate more than its own floor.

To test the physical claim, specify the whole and its cuts, estimate their separated rank and flattening ranks at the same resolution, and measure the entropy of the incoming history blocks per step, including correlations across steps. Check whether the measured effective alphabets obey the calibrations and whether the carrier's accessible state count stays bounded across windows. Measure heat transferred to the bath at a common temperature, accounting for other dissipation, and compare the long-window lower envelopes across carrier sizes and across the whole and its cuts. A gap in algebraic rank by itself does not establish the required input entropy gap.

## Detail moved from the README front page (4 Dec 2026)

The public front page states the results plainly. The full statements, with their scope and premises, are kept here.

### The thesis, and what it rests on

Upstream of any complex system with no central clock is a high-dimensional whole.
It does matrix arithmetic on itself, at exponent $9/4$. Spacetime holds only its
record, and writing a record costs heat.

A **clock** here is any physical process that registers relative timing between
parts: a master oscillator, but equally a local handshake in an asynchronous circuit,
which is a clock paid for once per event between two parts. "No central clock" means
no such process is paid for across the whole. The physical claims rest on one premise
and two hypotheses. **None of them is proved here; the Lean proves what follows
from them.**

- **P (registration).** Each separated scalar product is one registered event in
  measured time. Without P, $\omega = 9/4$ is a fact of complexity theory and
  $\mathrm{Re}^{9/4}$ a fact of fluid mechanics, and neither says anything about
  the other. P now splits into three parts (`Restoring.lean`). P1 is a definition:
  registered time counts completed writes. P2, that every product costs heat, is
  false in general, since reversible computation need not erase (Bennett 1982).
  **P is now derived, not assumed (`Unification/RecordPrice.lean`).** A steady
  registrar with finite memory that writes w fresh records dissipates at least
  w k_B T ln 2 (`steady_registrar_heat`), and the long-run heat rate is at least
  the write rate times k_B T ln 2 (`record_rate_heat`). What remains is the second law
  (Clausius), a fixed finite memory, and one identification: a reset erases a
  uniformly distributed bit. Bennett's reversible copies show both conditions are
  needed (`reversible_copy_free`).
  P3 is a theorem: a machine that restores after each product
  (`RestoresAfterEachProduct`, an explicit hypothesis) registers $r$ events and pays
  at least $r\,k_B T \ln 2$ for $r$ products. P concerns the record, not the
  system. A whole is not a restoring machine: it carries perturbations forward
  or coheres. It erases nothing, so it pays no Landauer price per perturbation;
  what it pays for is the sustaining flow that keeps it coherent. A record is a state held to a tolerance, so writing
  one is a restoring step, and P3 prices every registered product. What remains is
  H1's claim that what spacetime holds of the whole is its record.
- **H1.** A turbulent flow is a high-dimensional whole upstream of spacetime: its
  law carries triangle content, and spacetime holds its record. The record is not
  static. Gravity, a weak and therefore low-rate channel, updates it, but only where
  it causes a registration; otherwise gravitational coupling is a correlation,
  as unregistered as a phase. So spacetime has a time layer of its own (a
  reading, not a theorem). In Lean, H1
  is a finite structure (the Fourier truncation contains the witness triad; the
  record holds at least the Kolmogorov cell count). "Upstream of spacetime" is the
  reading of that structure, not a field of it.
- **H2.** An intelligence is a sustained coherent whole whose code layer
  compresses at overflow and steers the whole. The code layer is a
  low-dimensional, rate-independent map that describes the whole's
  high-dimensional structure in records. Coherence is expensive (a sustaining
  flow) and is what the intelligence is built from. In Lean (`Hinge.H2Coherent`),
  the restated form implies the earlier one, and at overflow live read-and-steer
  keeps distinctions that every open-loop replay loses (`closedLoop_beats_replay`).
  **Steering is bounded by information (`Unification/FeedbackBound.lean`).** The
  Sagawa–Ueda second law with feedback (PRL 100, 080403, 2008) and its Jarzynski
  equality (PRL 104, 090602, 2010) are proved for finite systems from the second law.
  The steering advantage over open-loop replay is at most k_B T · I(code; whole)
  (`steering_advantage_le_info`). A code that retains any entropy gives a strictly
  positive closed-loop work k_B T · I > 0, while every open-loop replay gets none,
  with no capacity premises (`H2InfoSteered.closedLoop_strictly_beats_openLoop`).
- **Preregistered test of H1 (`tests/h1-dns/`).** A pipeline for the separating
  statistic on real turbulence data, preregistered before any real data was fetched.
  Synthetic validation: a random-phase field gives a null, and imposed triad coupling
  is detected. A small forced Navier–Stokes run gives a null, because the original
  statistic's sign comes only from in-plane (2D-like) triad transfer. Amendment 1
  (dated 4 Dec 2026, before any real data) adds a co-primary statistic that carries
  the sign of the 3D out-of-plane transfer. It is detected on a longer simulation
  ensemble (z ≈ 3.1–3.4), while the original statistic stays null. A detection is a
  consistency check: the Kolmogorov 4/5 law already implies a signed triple
  correlation.
- **Room for free will (`Premises.FW`).** Registration forces *that* a write
  happens, never *which*. No record recovers the selection
  (`no_selection_from_record`), and no system holds a complete record of itself
  (`no_self_record`, a finite form of Breuer 1995 and Wolpert 2008).
  `docs/PREMISES.md` restates P, H1 and H2 in this form.
- **Why our universe is 3D (`RecordAnomaly`).** Space is the record of a
  high-dimensional whole, and the question is why that record is 3D. The whole
  has no dimension: dimension belongs to the record, never to the whole. On a
  record domain of dimension 2, viscous Zeitlin flow has no dissipative anomaly:
  enstrophy only falls, so dissipation is bounded uniformly in N and vanishes in
  the ideal limit. That matrix fluid pays the N^ω evaluation cost but writes no
  record, so cost and record-writing are distinct. On a record domain of
  dimension 3, an explicit Galerkin field has positive vortex-stretching
  production, which is identically zero when the record domain has dimension 2.
  The anomaly itself (the zeroth law) stays an empirical input, and record
  domains of dimension d ≥ 4 are open. `docs/WHY_THREE.md`.
- **Shadow closure (`ShadowClosure`).** A linear system's observed shadow has an
  exact law of its own iff the hidden kernel is invariant. Under the stated
  hypothesis that the operator has no proper closed invariant subspace, no finite
  window predicts exactly and only the infinite record keeps every distinction.
  It applies to H2's code layer. `docs/SHADOW_CLOSURE.md`.
- **Zeitlin's method is forced (`ClosureRigidity`).** Take discretisations of 2D
  Euler on the sphere that are finite Lie algebras, receive a surjective,
  rotation-equivariant map from the continuum algebra, and have word-consistent
  brackets. The only ones are su(N), Zeitlin's family. Their exact evaluation costs
  at least D^(ω/2 − o(1)) in the algebra dimension D, which Zeitlin attains. Within
  this class, every structure-preserving method is Zeitlin's, and its cost is
  forced. The SU(2) multiplicity step is a written lemma; the cost chain and two
  escaping counterexamples (central padding, first-jet banks) are in Lean.
  `docs/CLOSURE_RIGIDITY.md`.
- **Spherical readout and relative accuracy (`Whole/SphericalBlock`,
  `Whole/SphericalFlagFlow`, `Whole/ZeroProductFidelity`).** On a record domain
  of dimension 2 (the sphere), one real skew-symmetric stream on the Hoppe–Yau
  stencil reads out an arbitrary matrix product. An explicit Euler–Zeitlin orbit
  on far superdiagonals solves the flow and both isospectral-midpoint equations
  exactly. Any bilinear evaluator whose error is below one relative to every exact
  product must equal that product (via the zero-product factorisation of Brešar,
  Grašič and Sánchez Ortega, 2009). So a surrogate built from r separated products
  that is uniformly accurate in this relative sense needs r at least the
  matrix-multiplication rank, and the bound transfers to the fluid reduction.
- **No compact-type closure for a 3D record (text proof, not refereed).**
  Turbulence is a high-dimensional whole whose record domain is 3D. When the record
  domain is S³, the same class with SO(4) in place of SO(3) admits no growing
  family: only bounded algebras survive. A whole with a 2D record admits exactly
  one closure (Zeitlin's); a whole with a 3D record admits none. The same holds for S⁴–S⁶ within a computed search box. This
  covers compact type only; Modin–Preston's non-compact axisymmetric closure is
  outside it. `docs/SIM_DELTA.md`.
- **Bridges to established physics (`docs/BRIDGES.md`).** A table of all 31
  physical inputs the spine uses, each marked derived, named input or ported. New
  derivations: the Clausius inequality for finite Gibbs relaxation and for
  detailed-balance protocols, from Kullback–Leibler divergence and Jarzynski
  (`GibbsClausius`); and the Margolus–Levitin speed limit (`WriteRate`). Now 15
  derived, 14 named inputs, 2 ported.

Every other physical input is a named standard principle (Lorentz invariance, the
second law, Kolmogorov scaling, the Navier–Stokes equations, horizon entropy and
the Unruh temperature). Each is stated as a field of a Lean structure, never as a
global assumption, with its source.
