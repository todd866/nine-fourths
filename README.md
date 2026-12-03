# Nine fourths

## The paper

**[Why a Warm Living System Requires a Quantum Description: Wholes, Records and the Exponent Nine Fourths](paper/whole-nine-fourths-draft.pdf)**,
Ian Todd. *Draft preprint, not yet submitted; comments welcome.*

> A living organism acts as one coherent whole, yet warm, wet tissue destroys fragile
> quantum states faster than biology could use them, so living matter is usually
> treated as classical. That conclusion assumes that a quantum description requires
> cold and isolation. This paper argues that it requires instead the absence of a
> central clock. Coupled parts that share no clock admit no part-by-part classical
> description; invariance under independent clock-origin shifts forces their
> interaction law into closed triangles, and a central clock removes that forcing.
> The witness is matrix multiplication: every single cut sees $n^2$ entries, while
> its cost is $n^{9/4}$. The exponent recurs in turbulence, where Kolmogorov's theory
> gives $\mathrm{Re}^{9/4}$ resolved cells and viscosity acts as a central clock that
> erodes the whole. Turbulence retains no record of its whole; living systems do,
> through a code-forming layer that reads and steers it.

A companion paper presents the formal theory on its own, without the biology:
**[Records Without a Clock: A Machine-Checked Theory of Measurement, from Quantum States to the Einstein Equation](paper/records-without-a-clock-draft.pdf)**
(*draft, not yet submitted*).

The Lean library below is the machine-checked backbone of both papers. Its master
theorem is `Unification.Spine.spine`. Objections and answers are in
[OBJECTIONS.md](OBJECTIONS.md).

## The library: a machine-checked theory of measurement

In November 2026 OpenAI proved that the exponent of matrix multiplication is
$\omega = 9/4$ over every field, and released a Lean 4 proof of it (see "Status of ω = 9/4" below). Multiplying two $n \times n$ matrices takes $n^{9/4 + o(1)}$ separate
scalar products, while every single cut through the product shows only $n^2$
entries. Kolmogorov's 1941 theory gives a turbulent flow at Reynolds number
$\mathrm{Re}$ about $\mathrm{Re}^{9/4}$ resolved cells, its number of degrees of
freedom. This repository holds the mathematics connecting the two. It also holds a
Lean 4 library that builds bridges from it to special relativity, thermodynamics,
turbulence, general relativity (through Jacobson's derivation of Einstein's
equation), and a model of intelligence as a whole bound to a code.

**The paper is a biology paper; the Lean is not.** The paper asks one biological
question: why living matter, warm and wet, needs a quantum description. The Lean
library is built as a general theory of measurement. It links the absence of a
global clock (special relativity), the cost of a record (thermodynamics), the
unclocked whole (quantum description), the recording of an infinitely fine-grained
flow (turbulence), Einstein's equation from the thermodynamics of horizons (general
relativity) and a whole bound to a code (intelligence). Biology is one application.

## The thesis, and what it rests on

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
- **Why three dimensions (`RecordAnomaly`).** Viscous Zeitlin flow on the 2D
  matrix fluid has no dissipative anomaly: enstrophy only falls, so dissipation
  is bounded uniformly in N and vanishes in the ideal limit. The 2D matrix fluid
  pays the N^ω evaluation cost but writes no record, so cost and record-writing
  are distinct. An explicit 3D Galerkin field has positive vortex-stretching
  production, which is identically zero in 2D. The 3D anomaly itself (the zeroth
  law) stays an empirical input, and d ≥ 4 is open. `docs/WHY_THREE.md`.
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

## What is machine-checked

### The mathematics of wholes and cuts

`lean/mathlib/Whole`: 261 theorems. `lean/core` (no Mathlib): 265 audited theorems (each checked by `#print axioms`), including `BracketSides.lean`: the side of the largest matrix product a Zeitlin-type bracket of size $N$ contains is at least $\lceil N/2 \rceil$, with a better family at $N = 2k + p$, $k \ge p^3$ ($N = 18$ gives side 10); the upper bound $m^2 \le N^2 - 1$ is proved, and two sharper upper bounds are proved from three stated inputs (a centraliser bound, the generic rank sum and Flanders' theorem). Attainment on a dense open set is not formalised.

1. **Cut ranks do not determine the whole.** The matrix-multiplication tensor $T_n$
   and $n^2$ independent channels have the same rank across every single cut, yet $T_n$ cannot
   be obtained from them, for every $n \ge 2$ over every field.
2. **The clock theorem.** Let pair relations change by independent clock-origin
   shifts, $X_{ij} \mapsto e^{i(s_i - s_j)} X_{ij}$. Then the only three-way laws with every index off the diagonal
   are closed triangles $X_{ij} Y_{jk} Z_{ki}$; in general only loop products survive. With a nonzero triangle
   coefficient the law contains matrix multiplication, so it carries the excess
   $\omega - 2 = 1/4$. Without a common clock a record can hold only loop
   products; a clock shift can change any individual entry.
3. **A finite test for a whole.** For a measured response with slices
   $M_0, M_1, M_2$, the quantity $S = M_1 \mathrm{adj}(M_0) M_2 - M_2 \mathrm{adj}(M_0) M_1$ vanishes on every response built from independent channels and on their
   limits, and is nonzero for $2 \times 2$ matrix multiplication. $S \neq 0$ certifies
   border rank above the slice side $c$; that is a whole (excess over every cut) when
   the largest flattening rank is at most $c$, as when all three legs have dimension $c$ ($T_n$). Otherwise it need not be:
   the minimal Navier–Stokes triad response gives $S \neq 0$ yet has rank 3, equal to
   its largest cut. It does not by itself detect the absence of a clock: a
   clocked computer multiplying matrices also gives $S \neq 0$, so an empirical
   test needs an independent clocked/unclocked contrast.
4. **Fluids that contain matrix multiplication.** Structure-preserving matrix
   models of two-dimensional, axisymmetric and symmetric three-dimensional flow
   evaluate an arbitrary matrix product inside one step of their dynamics, with
   Zeitlin's side-$\lfloor N/2 \rfloor$ constructions for all three Laplacians.
5. **No point-by-point law in three dimensions.** Every bilinear law on velocity
   jets that respects volume-preserving relabelling vanishes at every order but
   one, where it is the Lie bracket.
6. **The size match.** Under Kolmogorov scaling, $L/\eta \sim \mathrm{Re}^{3/4}$,
   so the cell count is $(L/\eta)^3 \sim \mathrm{Re}^{9/4}$ (exponent arithmetic).
   With $\omega = 9/4$, this equals the separated-product record of a whole of side
   $\mathrm{Re}$; the content is that the largest embedded matrix side scales as
   $\mathrm{Re}$. This is a size match, not a discriminator: a bank of independent
   channels with the same budget embeds the same matrix side. What tells a whole
   from a channel bank is the separating test on a physically selected response.
7. **Why three dimensions and ordinary viscosity.** The cell exponent is $9/4$ if
   and only if the dimension is 3 (with diffusive viscosity), and in three
   dimensions, among dissipation exponents $\alpha > 1/3$, if and only if the damping
   is diffusive ($\alpha = 1$). Linear damping leaves the
   interaction tensor unchanged. Junctions that respond only to differences of two
   readings carry no triangle content.
8. **The Euler–Zeitlin field is as hard as matrix multiplication: a checked
   skeleton** (`Whole/ZeitlinHardness.lean`). Proved without conditions: any scheme
   computing side-$N$ matrix products with $r$ separated products evaluates the Zeitlin
   field with $2r$ products of linear forms. The lower reduction
   $R(\mathrm{MM}_m) \le 2L(Q) \le 4R(\mathrm{MM}_N)$ is proved *given* a side lift and the
   inverse Laplacian as a named hypothesis (`InverseModScalars`), for the torus, the
   sphere and the twisted torus, in odd and even sizes. So is the arithmetic consequence
   $L \ge \tfrac12 \lfloor N/3 \rfloor^{9/4}$ for $N \ge 6$, from a lower bound on *rank*.
   Not formalised: an inverse for a concrete Laplacian, the passage from straight-line
   programs to products of linear forms (Strassen), the border-rank form of the premise,
   and the specialisation of the exponent theorem to each $N$. This is the cost skeleton
   of the note's Theorem A, not Theorem A itself.

### The bridges

`lean/mathlib/Unification`: 2615 audited theorems. `lean/mathlib/Speculative` (Orch-OR,
clock-invariant forms, code-bound experience; kept out of the core and audited separately):
32 theorems.

| File | Proves | Inputs |
|---|---|---|
| `Simultaneity.lean` | Collinear Lorentz boosts preserve the interval and form a one-parameter group (1+1 dimensions; x-boosts in 3+1); events simultaneous in one frame are not simultaneous in another; **no boost-invariant global time exists**. | Lorentz transformation (Einstein 1905) |
| `Clocks.lean`, `QuantumClassical.lean` | Invariants of clock shifts by arbitrary nonzero scalings are exactly loop products (for phase-only shifts, magnitudes $|X_{ij}|$ are further invariants); entries exist only once a clock is supplied. An unclocked pair-data law with triangle content has no part-by-part description; a clocked single-part law has one. The loop products themselves remain a relational description; what fails is the entry-by-entry one. | none |
| `Landauer.lean` | Erasing a bit costs at least $kT \ln 2$; $m$ cells cost $m\,kT \ln 2$; a write-and-reset registration cycle costs the same per event. The heat bound is for this registrar architecture: a lower bound on products becomes a lower bound on heat only for a registrar that must reset its memory (bounded memory in steady state); reversible computation with unbounded memory evades it. | Second law (Clausius), plus the standard identification of a memory's Shannon entropy with thermodynamic entropy (the step Norton and others contest) |
| `Registration.lean` | Heat to register a whole of side $n$ is at least proportional to $n^{9/4}$; heat for any cut grows like $n^2$; the ratio diverges. | Landauer bound; P; the separated-product scaling $\omega = 9/4$ (taken as `WholeProductScaling`) |
| `Turbulence.lean` | Records of $\mathrm{Re}^{9/4}$ cells; a faster viscous clock strictly shrinks the whole and its record; under H1 a turbulent flow fails the separating test and costs at least $kT \ln 2 \cdot \mathrm{Re}^{9/4}$ to record. Mostly exponent arithmetic on the results above. | Kolmogorov 1941; H1 |
| `Triads.lean` | The Navier–Stokes nonlinearity couples only closed Fourier triads $k + p + q = 0$; spatial translations act on Fourier phases as clock shifts; no single Fourier phase can be recovered from a translation-invariant record (the obstruction is about the spatial origin, not about time); truncated Navier–Stokes carries triangle content. Its minimal-triad response passes the separating test but has rank 3, equal to its largest cut (three products suffice), so it excludes a two-channel room without showing excess. | Navier–Stokes equations |
| `InfiniteWhole.lean` | The continuum fluid law has **no finite record**: its finite truncations have unbounded border rank, and the same holds for matrix multiplication over an infinite matrix (the structure-preserving Zeitlin models contain arbitrary matrix products). At a bounded registration rate, recording ever finer truncations takes unboundedly long. A tensor isomorphism between two wholes preserves rank and the separating obstruction (structural invariants; the dynamical version is in progress). | Landauer bound; bounded registration rate |
| `Jacobson.lean` | A symmetric form vanishing on every null vector is a multiple of the metric (proved). From Clausius $\delta Q = T\,dS$ at every local Rindler horizon with the Unruh temperature: $R_{ab} + f g_{ab} \propto T_{ab}$, and the contracted Bianchi identity fixes $f$. Result: the Einstein equation and its converse, with coupling $8\pi G$, $G = 1/(4\hbar\eta)$, for every positive pencil normalisation $c$ (it cancels against the boost parameter). `Geometry.lean` adds flat Minkowski witnesses: vacuum, and constant stress $T = \sigma g$ realising $\Lambda = 2\pi\sigma$. | Horizon entropy $\propto$ area, Unruh temperature, Clausius balance (structure fields, as in Jacobson) |
| `Geometry.lean` | From a smooth metric in coordinates: Christoffel symbols, Riemann and Ricci tensors; the **contracted Bianchi identity** proved pointwise in normal coordinates, and **Raychaudhuri focusing** (shear term included) proved at equilibrium pencils, Jacobson's setting. `einstein_of_coordinate_pencils` proves these two local identities rather than assuming them; the chart-to-global interface (divergence, differential, connected-region integration) and stress-energy conservation remain structure fields. | Local equilibrium of each horizon pencil (Jacobson's own assumption); the chart-to-global interface |
| `CodeShadow.lean` | A code of dimension $k$ registers a shadow of a whole in at most $k$ cells and leaves its triangle content intact; registering the whole in separated products costs at least its rank and erases the triangle content. Both outcomes are built into the two registration policies as defined; deriving them from a coupled whole-and-code dynamics is open. | Landauer bound; H2 |
| `Consciousness.lean` | A model of the code layer in which conscious activity is *defined* as registered change above a threshold. Consequences of that definition: a static whole writes no records; as change goes to zero, registered time slows to zero (highway hypnosis); past the code's bandwidth, registered time saturates and the unregistered share of the whole's activity tends to one. These are properties of the model, not a theory of consciousness. | The definition; code bandwidth and threshold |
| `LoopsDetermine.lean` | **Loops determine the whole.** If two semisimple complex matrix actions have equal traces on every word, they are simultaneously similar (Brauer–Nesbitt in characteristic zero, proved here from Mathlib's Jacobson density theorem: `exists_conj_of_wordTrace_eq`). Applied to clock-free records, `loopRecords_determine_up_to_conjugacy` says loop records recover a semisimple whole up to a change of basis. With `clockRecord_iff_closedLoops` (a clock-free record can hold only loops), loops are exactly what such a record holds and all it needs. Semisimplicity is necessary: a nilpotent action has the same traces as zero. | Semisimplicity of the word action |
| `Quantum.lean`, `Quantum/` | From the records of an unclocked whole to quantum mechanics. Clock shifts act by conjugation with a diagonal unitary, and the clock-invariant polynomials in the entries are exactly sums of closed-loop products; traces of matrix words are such loop sums, though not every invariant is a single trace. Every positive, normalised record functional is $A \mapsto \mathrm{tr}(\rho A)$ for a unique density matrix $\rho$, with a Hilbert-space realisation. **The Born rule** (Busch's theorem): every additive probability on effects is $\mathrm{tr}(\rho E)$ for a density matrix $\rho$ (existence). Zeitlin's fluid bracket is a commutator with $\hbar = 2\pi/N$ (sine-bracket structure constants, converging pointwise to the Poisson bracket's structure constants as $N \to \infty$); its dynamics is isospectral and unitary. **Entanglement is the whole exceeding its cuts**: $T_n$ has full Schmidt rank across every split yet no product description. The separating closure proved in `Quantum/` excludes a restricted model in which all parts share one basis; the general channel closure is `Whole/SeparatingTest`. `quantum_from_nine_fourths` builds a density matrix $S^\dagger S / \mathrm{tr}(S^\dagger S)$ from any whole that passes the separating test; it does not use the value $\omega = 9/4$ (the name will change), and the preparation is a construction, one choice among many, not a derivation. This is a quantum representation of clock-free records under the stated reconstruction inputs; that the physical records of a given system carry this algebra is the next theorem (in progress). | A finite complex observable algebra; positivity and normalisation of record functionals |
| `Primes.lean` | Counting as a code: unique factorisation makes the positive integers a free code with one dimension per prime. The Riemann gas (Julia, Spector): one bosonic mode per prime; its partition function is $\zeta(\beta)$ for $\beta > 1$, with the Euler product as the product of single-mode partition functions. The matrix Euler identity $\det(1 - uA)^{-1} = \exp \sum_k \mathrm{tr}(A^k)\, u^k / k$ (traces as loop sums) in formal power series. A bridge of vocabulary to the Riemann hypothesis, not progress on it. | Mathlib's $\zeta$ |
| `Metatime.lean` | **Metatime is necessary.** A registered clock counts completed writes in integers at a bounded rate. Any continuous history between two distinct states therefore contains a stretch of positive measure where the state changes and the count does not (intermediate value theorem). So no count-based parameter orders the change completely, every monotone calibration of the count is flat on write-free stretches, and yet a complete strictly increasing parameter of the change exists: the change runs in a time the records do not carry. With M2 (the continuum law has no finite record at a bounded rate) and M3 (no boost-invariant global time; clock-invariant readouts see only loops), neither a finer record nor a global clock removes the need. `metatime_necessary` packages this; a whole with triangle content changes without records (`change_without_records`), and so does any unitary orbit. | A continuous history; a registrar with bounded rate |
| `Collapse.lean` | The dimension dial: the record exponent is $3d/(6\alpha-2)$, which with diffusive damping is $3d/4$; it exceeds the cut exponent 2 exactly when $d > 8/3$, so 3 is the least dimension with excess (excesses $1/4$, $-1/2$, $-5/4$ at $d = 3, 2, 1$). With at most two parts, every phase-invariant polynomial factors through diagonal entries and two-cycles: a closed three-part loop needs a third part. On the $d$-dimensional cube, a readout of sensitivity at most $c/d$ has record entropy tending to zero, while antipodes differ in every coordinate. `collapse_ends_registered_time` combines these under H1. Separately from the collapse theorem, the assumed uniform-density pressure law diverges as $R \to 9M/4$ (in $G = c = 1$ units; Buchdahl's bound, with no relation to $\omega = 9/4$ asserted). The cube readout's expected writes tend to zero under its own readout assumptions (sensitivity, resolution, premise P); no dynamics joins the two limits. | H1; P; Kolmogorov 1941; Buchdahl 1959 (general case cited) |
| `BlackHole.lean` | Schwarzschild, in full units and natural units. Redshift drives a static, rate-bounded registrar's write count over any finite far-away interval to zero at the horizon; radial free fall crosses the horizon in finite proper time while exterior coordinate time diverges (`horizon_is_silent_change`). Hawking evaporation obeys the first law, Smarr's relation $Mc^2 = 2T_H S$ and a Bekenstein–Hawking bit capacity, and its energy per bit of horizon entropy is $dE/dN = k_B T_H \ln 2$, the Landauer cost at the Hawking temperature (observed earlier by Cortês and Liddle, 2024; here proved in the same library as `Landauer.lean` and `Jacobson.lean`). Jacobson's $\eta = c^3/(4G\hbar)$ matches the horizon entropy and Einstein's coupling. The radiation as a code shadow of the interior is stated as a reading. | Schwarzschild metric; Hawking temperature; Bekenstein–Hawking entropy; Landauer bound |
| `Correspondence.lean` | The ideal Zeitlin matrix fluid as a quantum system. Given its propagator (unitary and unique on the interval, from the Lax form), one conjugation transports vorticity, density matrices and effects; the von Neumann equation follows with $\hbar_N = 2\pi/N$, and Casimirs (trace powers, which are clock-invariant loop polynomials) and Born probabilities are conserved (`fluid_is_quantum`). Viscosity as decoherence: with a dissipative double-commutator term, enstrophy is non-increasing, and dissipation off the kernel forces strict enstrophy loss, spectral change and purity loss (`ViscousZeitlinFluid.viscosity_decoheres`). | Ideal-fluid and propagator fields (Lax form, skew generators); dissipativity of the viscous term |
| `Synchrony.lean` | Two coupled wholes synchronise dynamically while a specified readout channel writes nothing: the error decays as $e^{-2\kappa t}$, the sampled mean channel stays silent and incurs zero registration heat (`CoupledPair.pair_synchronises_without_records`), and the coupling's energy loss is counted separately, $\kappa\|x-y\|^2$ per unit time with total $\|x(0)-y(0)\|^2/4$ (`CoupledPair.energy_account`). A concrete silent synchronising pair exists for any tick schedule. | Skew dynamics, coupling $\kappa > 0$, the monitor's threshold |
| `SteadyRegistrar.lean` | Scopes the heat bound to an architecture. A registrar with finite memory of $C$ cells that keeps writing must reset (erase) at least $w - C$ of its $w$ writes (pigeonhole on occupancy), so its heat is at least $(w - C)\,kT\ln 2$; the bound is tight, and with unbounded memory zero heat is possible (`steady_registration_heat`). | Second Law (Clausius) per erasure; erased records are uniform bits (Landauer) |
| `Physlib/` | Bridges to Physlib (leanprover-community/physlib), with the needed definitions vendored under Apache 2.0 (attribution in `Bridges/PHYSLIB.md`). The library's 1+1 and 1+3 boosts are elements of Physlib's Lorentz group, its interval is the negative Minkowski product, and no Lorentz-invariant function increases in time at every fixed position (`no_lorentzGroup_invariant_clock`). Record functionals and Busch effect probabilities correspond bijectively to Physlib's mixed states (`MState`), preserving expectations (`busch_mstate`, `recordEquiv_expectation`); the channel layer covers CPTP maps. | Physlib's definitions (vendored) |
| `PhaseCascade.lean` | Fourier phase statistics for the turbulence tests. Averaging over spatial translations kills every single-mode amplitude and every non-closed cubic product and keeps every closed triad; squared bicoherence lies in $[0,1]$; a positive forward cascade across a cutoff forces a closed cross-scale triad with positive transfer; phase-randomised and sign-symmetric (Gaussian-like) surrogates keep the energy spectrum and have zero expected cascade. These are the formal versions of the nulls used in the flow data checks. | Navier–Stokes; the stated ensembles |
| `KerrNewman.lean` | Extends `BlackHole.lean` to rotating and charged horizons, reducing to Schwarzschild at $a = q = 0$: no static registrar inside the ergosphere; zero-angular-momentum observers co-rotate with the horizon and their registration stops there; the Christodoulou–Ruffini mass formula and Penrose extraction bound; the first law; extremal and greybody evaporation limits. | Kerr–Newman metric; Hawking temperature; area law |
| `PageCurve.lean` | Finite-dimensional quantum information: purity and Rényi-2 entropy bounds, the Page bound $S_2(\rho_R) \le \min(k, N-k)\ln 2$ along any unitary evaporation schedule, an explicit Bell-pair schedule that attains it while the whole stays pure (`early_late_radiation_coexists_with_purity`, a toy model, not a resolution of the information problem), the Lubkin–Page average, and Knill–Laflamme code shadows. Both reductions of any bipartite vector have equal traces at every positive power (`bipartite_trace_pow_symm`), not only the second. | Finite quantum mechanics |
| `Cosmology.lean` | The outward dual of `BlackHole.lean`: static registrars stop writing at the de Sitter horizon while comoving observers cross it in finite time; Gibbons–Hawking thermodynamics; apparent-horizon heat balance is equivalent to the first Friedmann equation, with $\Lambda$ as the integration constant (as in Jacobson). Under H1 and a holographic capacity hypothesis, a turbulent record of $\mathrm{Re}^{9/4}$ cells (the Kolmogorov count) must fit in the horizon's bit capacity, which caps $\mathrm{Re}$. | de Sitter / FLRW metrics; Gibbons–Hawking temperature; holographic capacity (stated) ; H1 |
| `TriadRank.lean` | Negative control for the separating test. The minimal Navier–Stokes triad response has rank, border rank and largest cut all equal to 3 (three products $a_0b_0$, $a_1b_1$, $(a_0+a_1)(b_0+b_1)$ reproduce it), so it passes the separating test without carrying a whole (`nsPaddedLaw_not_carriesWhole`). With phase-only clock shifts, entry magnitudes are invariants that loop products miss (`equal_cycles_not_phase_orbit`). | Navier–Stokes slices |
| `GalerkinRank.lean` | **The grid is the shadow.** The standard dealiased Fourier (Galerkin) truncation of 3D advection on the cube cutoff has separated rank at most $9m^3$ for padding $m > 3L$ (pointwise products on the grid, `galerkin_rank_le`). Its output cut is at least $2(\lvert K\rvert - 1)$ (`galerkin_cut_ge`), so rank is at most 18 times the cut at every cutoff (`galerkin_no_excess`) and the log-ratio tends to 1. This truncation carries no excess at any size. The matrix-multiplication content of `ZeitlinSide` and `ZeitlinHardness` comes from the structure-preserving truncations, whose bracket is a matrix commutator. | Navier–Stokes Fourier truncation |
| `OmegaMoves.lean` | **The structure-preserving fluid carries excess at finite size.** The raw Zeitlin commutator $[A,B]$ restricts rectangular matrix multiplication $p\times N\times q$ ($p=\lfloor N/2\rfloor$, $q=N-p$): put the inputs on disjoint row and column sets, the reverse product vanishes and the readout returns $AB$ (`matrixMul_restricts_commutator`, checked in Lean, with no inverse hypothesis). With $\omega = 9/4$, submultiplicativity and cyclic invariance give asymptotic rank at least $(pNq)^{3/4}$, which exceeds every cut ($N^2-1$) for $N \ge 64$, and for $N \ge 57$ by the rectangular formula with exact rational enclosures. That last step is a hand derivation in `MOVES.md`, independently refereed and not yet in Lean. Contrast `GalerkinRank.lean`. | ω = 9/4 (OpenAI 2026) |
| `Coherence.lean` | The third column beside restoring and falling apart. A cohering step returns the maintained condition (the shadow) to its tolerance class and moves the deviation into the interior, erasing nothing (`coherence_free`). This lasts at most $\log_k\lvert B\rvert$ steps for an interior of $\lvert B\rvert$ states (`coherence_steps_le_log`). Past that the system must erase and pay Landauer (`coherence_overflow`, `overflow_heat`), or summarise what it absorbed in a shorter code, which is cheaper (`compress_cheaper`). More sustaining flow gives more sustainable interior dimension and more capacity (`FlowModel`). Coherence erases nothing per perturbation but is not cheap: its cost is the sustaining flow, which grows with the interior's dimension, and what it buys is the capacity to absorb and then compress into codes. | Landauer |
| `ComplexUnregistered.lean` | Complex numbers carry the unregistered part. An unregistered continuous phase forces a complex structure on a real system (`complexStructure_of_unregisteredPhase`, single-frequency case). Magnitudes and loop phases are what a clock-free record holds, and individual phases are what it cannot hold (`record_split`). The Born rule discards independent coordinate phases (`born_discards_phase`). Consistent with the experimental refutation of real-number quantum theory in networks with independent sources (Renou et al., Nature 600:625, 2021). | Finite quantum mechanics |
| `QuantumClassical/SpectralRank.lean` | A test for excess that does not go through matrix multiplication. Any normalised multiplicative functional monotone under restriction bounds asymptotic rank from below (`RankFunctional.le_asymptoticRank`, ported from OpenAI's Apache-2.0 Lean). A value above every cut certifies that a law carries a whole (`carriesWhole_of_spectralValue`). The minimal triad admits no such certificate (`nsPaddedLaw_spectralValue_le_three`). | — |
| `Restoring.lean` | Premise P, decomposed. A restoring step merges inputs and erases $\log_2 k$ bits on a uniform tolerance class of size $k$ (`restoring_erasure_bits`); a carry-forward step erases nothing but keeps every deviation (`carry_forward_preserves_deviation`); a machine that restores after each of $r$ separated products registers $r$ events and pays at least $r\,k_B T \ln 2$ (`premiseP_for_restoring_machines`). | Landauer; Bennett |
| `OrderFinding.lean` | Order finding as an operation on the clock-and-shift algebra, with its cost. Multiplication by a unit $a$ modulo $M$ is unitary and relabels clock-and-shift operators, $C(p,q) \mapsto C(a^{-1}p, aq)$; the orbit of $a$ carries the phases $e^{2\pi i s/r}$, $r = \mathrm{ord}(a)$; a final state within trace distance $\varepsilon$ shifts every outcome probability by at most $\varepsilon$; and a single quantum system carrying the residues modulo $M$ needs at least $M$ levels (`fluid_full_register_bound`), exponential in the bit length of $M$. In the residue ket, each orbit phase is read out with Born probability exactly $1/r$ (`orbitPhase_born_probability`). | Finite quantum mechanics |
| `Scale.lean` | Resolved degrees of freedom grow without bound exactly as the relative cutoff goes to zero, with the K41 count $\mathrm{Re}^{3d/4}$; a hierarchy of rhythms has a common period iff all frequency ratios are rational, and one irrational ratio rules out any joint periodic clock while its gauge-invariant readouts factor through loop products. | K41; positive frequencies |
| `Platonic.lean` | Patterns as clock-invariant functions of pair data: they separate clock orbits, stay fixed while the representative moves, and drive record updates of at most $k$ cells; stationary histories write nothing, and registered time is positive exactly when accumulated change is. | `CodeLayer`, registrar fields |
| `OrchOR.lean` (Speculative tier) | A formal model in the spirit of Penrose–Hameroff: objective reductions as writes, registered time as their count, unitary stretches between them as silent change, and a race between environmental decoherence and reduction ($\gamma\tau$ against 1). It models the proposal; whether microtubules realise it is open, and published decoherence estimates are compared in `guides/orchor/`. | Lifetime and rate fields; H1, H2 |
| `Hinge.lean` | States H1 and H2 as structures. The finite models realise H1 and H2 at every positive Reynolds number (`Hinge.witnessFlow_h1`, `Hinge.witnessIntelligence_h2`), so the two hypotheses are jointly satisfiable. Their identification with physical turbulence or intelligence is an empirical premise. | H1, H2 |
| `Chain.lean` | **`unification`**: one theorem that, from P, H1, H2 and the named principles, concludes every bridge at once, with gravity and turbulence priced in the same currency (heat per registered bit). It is a conditional theorem and a conjunction: it shows the bridges hold together under one set of hypotheses and in one currency, not that the hypotheses hold, and it adds no derivation linking one bridge's inputs to another's. | all of the above |
| `Spine.lean` | **`spine`**: `Chain.unification` together with the later bridges; the flow-based bridges share the H1 flow and registrar, while evaporation and primes are independent of the flow: a quantum description of that flow's Navier–Stokes slices; its Fourier truncation is a cut of a continuum law with no finite record (unbounded heat and time to record); metatime is necessary (write time at least $\mathrm{Re}^{9/4}/B$); collapse (premise P); Hawking evaporation at $dE/dN = k_B T_H \ln 2$; primes as a code; and the referee answers: the ideal matrix fluid is a quantum system and viscosity decoheres it; wholes synchronise without records (the matrix case driven by the same H1); the heat bound holds for bounded memory in steady state, priced in the same bath. Bridges 17–20 add the four modules below. One cross-link is new, `turbulent_record_exceeds_horizon`: if $\mathrm{Re}^{9/4}$ exceeds a horizon's Bekenstein–Hawking bit count, writing the flow's record at the Hawking temperature costs more than $Mc^2/2$. Apart from its cross-links it is a conjunction, like `unification`. | All of the above |

As far as a public search shows, `Jacobson.lean` with `Geometry.lean` is the first
machine-checked formalization of the logical structure of Jacobson's thermodynamic
derivation of the Einstein equation: the null-cone algebra, the pointwise Bianchi
identity and focusing are proved from coordinate metrics; the thermodynamic relations
and the chart-to-global interface are inputs, as they are in Jacobson's paper.

Modelling choices in `Chain.lean`: H1 is stated over finite Fourier truncations of
Navier–Stokes (the continuum is treated in `InfiniteWhole.lean`); H2 bounds the
code dimension by the size of the proved $2 \times 2$ Navier–Stokes witness;
horizon entropy is converted to bits at $\eta / \ln 2$ per unit area.

## What is not proved

P, H1 and H2. Whether real turbulence and real tissue satisfy them is the physical
claim, and it is tested by experiment: the separating test on measured responses
with a clocked/unclocked contrast, and the prediction $r \sim c^{9/8}$ for the
largest cut $c$ and record size $r$. The separating test is a first check: it
excludes a bank of independent channels of the slice size but does not by itself
establish excess. A grid of point values carries no excess (`GalerkinRank.lean`), so
excess in a flow, if present, is carried by a description that keeps its
Lie–Poisson structure. The physical principles in the tables are cited, not proved
true.

## Layout

| Folder | Contents |
|---|---|
| `lean/core/` | Core Lean 4 proofs, standard library only. |
| `lean/mathlib/` | Lean 4 + Mathlib: `Whole/` (wholes and cuts) and `Unification/` (the bridges). |
| `rust/` | Exact-arithmetic checks in zero-dependency Rust (68 tests). |
| `checks/` | Python exact-arithmetic checks of individual identities. |
| `OBJECTIONS.md` | Objections raised in review, each with its answer and the theorems that decide it. |

## Verify

```sh
# Core Lean (needs elan; Lean 4 standard library only)
ELAN_TOOLCHAIN="$(cat lean/mathlib/lean-toolchain)" bash lean/core/verify.sh   # 265 audited theorems

# Lean + Mathlib (first run downloads the Mathlib cache)
(cd lean/mathlib && lake exe cache get && ./verify.sh)   # 261 + 2615 (+ 32 speculative) theorems

# Rust
cargo test --release --locked --manifest-path rust/Cargo.toml   # 68 tests
```

The core audit also checks the compiled theorem constants in each core module, including private helpers and compiler-generated proofs.

Each `verify.sh` fails on any `sorry`, `admit`, user-declared axiom or
`native_decide`, and checks that every audited theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

Independent kernel check: at commit `1f79107` (tag `v2026.12.03e`), the `Whole`,
`Unification` and `Audit` libraries with all their Mathlib dependencies were exported
with `lean4export` and re-checked by two independent kernels. `con-leche`, the Lean FRO's verified checker,
and `con-ron` each accepted all 708,449 declarations (`--verified`). Both checked the
same export (SHA-256 beginning `1d7475db`).

## Status of $\omega = 9/4$

$\omega = 9/4$ is OpenAI's theorem (24 November 2026,
[github.com/openai/math](https://github.com/openai/math)), proved in Lean 4.
We rebuilt that proof at commit `3344da5` (598 modules) and checked its axioms. The
headline `omega_eq` (over every field, with division allowed) and the
division-free `square_exponent` use only `propext`, `Classical.choice` and
`Quot.sound`, with no `sorry`. Some finite-size consequences in the paper, such as
its nonscalar gate count at each $n$, rest on its prose rather than on the Lean. The
upper bound also has independent proofs: Amanov, van den Berg and Zuiddam
(arXiv:2610.30054), and Doğan, Lysikov, Sakabe and Walter (arXiv:2611.09716).

## Licence

Code and proofs: MIT. Text: CC BY 4.0.

## Further reading

- [guides/collapse/](guides/collapse/): "Collapse, concentration and the loss of time", a guide to `Collapse.lean` with figures and animations.
- [docs/JACOBSON.md](docs/JACOBSON.md): the Jacobson formalization, step by step, with what is proved and what is an input.
- [docs/MAP.md](docs/MAP.md): every file and its inputs.
- [docs/SIGNIFICANCE.md](docs/SIGNIFICANCE.md) and [docs/USES.md](docs/USES.md): what the results mean and how to use them.
