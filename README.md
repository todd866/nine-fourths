# Nine fourths: a machine-checked theory of measurement

In November 2026 OpenAI proved that the exponent of matrix multiplication is
$\omega = 9/4$. Multiplying two $n \times n$ matrices takes $n^{9/4 + o(1)}$ separate
scalar products, while every single cut through the product shows only $n^2$
entries. Kolmogorov's 1941 theory gives a turbulent flow at Reynolds number
$\mathrm{Re}$ about $\mathrm{Re}^{9/4}$ resolved cells, its number of degrees of
freedom. This repository holds the mathematics connecting the two. It also holds a
Lean 4 library that builds bridges from it to special relativity, thermodynamics,
turbulence, general relativity (through Jacobson's derivation of Einstein's
equation), and a model of intelligence as a whole bound to a code.

It is the companion repository to the paper *Why a Warm Living System Requires a
Quantum Description: Wholes, Records and the Exponent Nine Fourths* (Ian Todd).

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
record, and writing a record costs heat. The physical claims rest on one premise
and two hypotheses. **None of them is proved here; the Lean proves what follows
from them.**

- **P (registration).** Each separated scalar product is one registered event in
  measured time. Without P, $\omega = 9/4$ is a fact of complexity theory and
  $\mathrm{Re}^{9/4}$ a fact of fluid mechanics, and neither says anything about
  the other.
- **H1.** A turbulent flow is a high-dimensional whole upstream of spacetime: its
  law carries triangle content, and spacetime holds only its record.
- **H2.** An intelligence is such a whole bound to a code-forming layer: a
  low-dimensional, rate-independent map that describes the whole's
  high-dimensional structure in records.

Every other physical input is a named standard principle (Lorentz invariance, the
second law, Kolmogorov scaling, the Navier–Stokes equations, horizon entropy and
the Unruh temperature). Each is stated as a field of a Lean structure, never as a
global assumption, with its source.

## What is machine-checked

### The mathematics of wholes and cuts

`lean/mathlib/Whole`: 239 theorems. `lean/core` (no Mathlib): 172 theorems.

1. **Cuts do not fix a whole.** The matrix-multiplication tensor $T_n$ and $n^2$
   independent channels look identical across every single cut, yet $T_n$ cannot
   be obtained from them, for every $n \ge 2$ over every field.
2. **The clock theorem.** Let pair relations change by independent clock-origin
   shifts, $X_{ij} \mapsto e^{i(s_i - s_j)} X_{ij}$. Then the only three-way laws
   allowed are closed triangles $X_{ij} Y_{jk} Z_{ki}$. With a nonzero triangle
   coefficient the law contains matrix multiplication, so it carries the excess
   $\omega - 2 = 1/4$. Without a common clock a record can hold only loop
   products; a clock shift can change any individual entry.
3. **A finite test for a whole.** For a measured response with slices
   $M_0, M_1, M_2$, the quantity $S = M_1 \mathrm{adj}(M_0) M_2 - M_2 \mathrm{adj}(M_0) M_1$ vanishes on every response built from independent channels and on their
   limits, and is nonzero for $2 \times 2$ matrix multiplication. $S \neq 0$
   detects a whole. It does not by itself detect the absence of a clock: a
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
   $\mathrm{Re}$.
7. **Why three dimensions and ordinary viscosity.** The cell exponent is $9/4$ if
   and only if the dimension is 3 (with diffusive viscosity), and in three
   dimensions if and only if the damping is diffusive. Linear damping leaves the
   interaction tensor unchanged. Junctions that respond only to differences of two
   readings carry no triangle content.

### The bridges

`lean/mathlib/Unification`: 638 theorems.

| File | Proves | Inputs |
|---|---|---|
| `Simultaneity.lean` | Lorentz boosts preserve the interval and form a group; events simultaneous in one frame are not simultaneous in another; **no boost-invariant global time exists**. | Lorentz transformation (Einstein 1905) |
| `Clocks.lean`, `QuantumClassical.lean` | Clock-shift invariants are exactly loop products; entries exist only once a clock is supplied. An unclocked pair-data law with triangle content has no part-by-part description; a clocked single-part law has one. | none |
| `Landauer.lean` | Erasing a bit costs at least $kT \ln 2$; $m$ cells cost $m\,kT \ln 2$; a write-and-reset registration cycle costs the same per event. | Second law (Clausius), plus the standard identification of a memory's Shannon entropy with thermodynamic entropy (the step Norton and others contest) |
| `Registration.lean` | Heat to register a whole of side $n$ grows like $n^{9/4}$; heat for any cut like $n^2$; the ratio diverges. | Landauer bound; P |
| `Turbulence.lean` | Records of $\mathrm{Re}^{9/4}$ cells; a faster viscous clock strictly shrinks the whole and its record; under H1 a turbulent flow fails the separating test and costs at least $kT \ln 2 \cdot \mathrm{Re}^{9/4}$ to record. Mostly exponent arithmetic on the results above. | Kolmogorov 1941; H1 |
| `Triads.lean` | The Navier–Stokes nonlinearity couples only closed Fourier triads $k + p + q = 0$; spatial translations act on Fourier phases as clock shifts; no single phase can be registered from a time slice; truncated Navier–Stokes carries triangle content. | Navier–Stokes equations |
| `InfiniteWhole.lean` | The continuum fluid law is matrix multiplication over an infinite matrix: its finite truncations have unbounded border rank, so it has **no finite record**, and at any bounded registration rate **measuring it takes longer than any finite time**. Two isomorphic wholes **synchronise without writing a record** and keep their triangle content. | Landauer bound; bounded registration rate |
| `Jacobson.lean` | A symmetric form vanishing on every null vector is a multiple of the metric. Clausius $\delta Q = T\,dS$ at every local Rindler horizon, with the Unruh temperature, gives $R_{ab} + f g_{ab} \propto T_{ab}$; the contracted Bianchi identity fixes $f$. Result: **the Einstein equation, with $G = 1/(4\hbar\eta)$, and its converse**. | Horizon entropy $\propto$ area, Unruh temperature |
| `Geometry.lean` | From a smooth metric in coordinates: Christoffel symbols, Riemann and Ricci tensors, the **contracted Bianchi identity** and **Raychaudhuri focusing** of a null congruence. These discharge the geometric inputs of `Jacobson.lean`: `einstein_of_coordinate_pencils` gives the Einstein equation with the geometry proved, not assumed. | Local equilibrium of each horizon pencil (Jacobson's own assumption) |
| `CodeShadow.lean` | A code of dimension $k$ registers a shadow of a whole in at most $k$ cells and leaves its triangle content intact; registering the whole in separated products costs at least its rank and erases the triangle content. | Landauer bound; H2 |
| `Consciousness.lean` | A model of the code layer in which conscious activity is *defined* as registered change above a threshold. Consequences of that definition: a static whole writes no records; as change goes to zero, registered time slows to zero (highway hypnosis); past the code's bandwidth, registered time saturates and the unregistered share of the whole's activity tends to one. These are properties of the model, not a theory of consciousness. | The definition; code bandwidth and threshold |
| `Quantum.lean`, `Quantum/` | From the records of an unclocked whole to quantum mechanics. Clock shifts act by conjugation with a diagonal unitary, and the clock-invariant polynomials are exactly sums over closed loops, i.e. traces of matrix words. Every positive, normalised record functional is $A \mapsto \mathrm{tr}(\rho A)$ for a unique density matrix $\rho$, with a Hilbert-space realisation. **The Born rule** (Busch's theorem): every additive probability on effects is $\mathrm{tr}(\rho E)$. Zeitlin's fluid bracket is a commutator with $\hbar = 2\pi/N$ (sine-bracket structure constants, converging to the Poisson bracket as $N \to \infty$); its dynamics is isospectral and unitary. **Entanglement is the whole exceeding its cuts**: $T_n$ has full Schmidt rank across every split yet no product description. `quantum_from_nine_fourths` builds a quantum state from any whole that passes the separating test. | A finite complex observable algebra; positivity and normalisation of record functionals |
| `Hinge.lean` | States H1 and H2 as structures. | H1, H2 |
| `Chain.lean` | **`unification`**: one theorem that, from P, H1, H2 and the named principles, concludes every bridge at once, with gravity and turbulence priced in the same currency (heat per registered bit). It is a conditional theorem: it shows the pieces fit together, not that the hypotheses hold. | all of the above |

As far as a public search shows, `Jacobson.lean` with `Geometry.lean` is the first
machine-checked version of Jacobson's thermodynamic derivation of the Einstein
equation.

Modelling choices in `Chain.lean`: H1 is stated over finite Fourier truncations of
Navier–Stokes (the continuum is treated in `InfiniteWhole.lean`); H2 bounds the
code dimension by the size of the proved $2 \times 2$ Navier–Stokes witness;
horizon entropy is converted to bits at $\eta / \ln 2$ per unit area.

## In progress

- `Primes.lean`: counting as a code with one dimension per prime; $\zeta(\beta)$ as
  the partition function of the Riemann gas; traces as sums over primitive loops.
- A test of H1 on the Johns Hopkins turbulence database (single Fourier phases
  against closed-triad phase sums), with predictions registered before analysis.
- The mathematical note, after its second referee pass.

## What is not proved

P, H1 and H2. Whether real turbulence and real tissue satisfy them is the physical
claim, and it is tested by experiment: the separating test on measured responses
with a clocked/unclocked contrast, and the prediction $r \sim c^{9/8}$ for the
largest cut $c$ and record size $r$. The physical principles in the tables are
cited, not proved true.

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
cd lean/core && ./verify.sh          # 172 theorems

# Lean + Mathlib (first run downloads the Mathlib cache)
cd lean/mathlib && lake exe cache get && ./verify.sh   # 239 + 638 theorems

# Rust
cd rust && cargo test --release      # 68 tests
```

Each `verify.sh` fails on any `sorry`, `admit`, user-declared axiom or
`native_decide`, and checks that every theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Status of $\omega = 9/4$

$\omega = 9/4$ is taken from OpenAI's preprint of 24 November 2026, released with a
Lean 4 formalisation of $\omega = 9/4$ and of the rectangular exponent formula.
Amanov, van den Berg and Zuiddam (arXiv:2610.30054) extend the upper bound to
every field.

## Licence

Code and proofs: MIT. Text: CC BY 4.0.
