# Nine fourths: a machine-checked theory of measurement

OpenAI proved in November 2026 that the exponent of matrix multiplication is
ω = 9/4: multiplying two n × n tables needs n^(9/4+o(1)) separate scalar products,
while every single cut through the product shows only n² entries. Kolmogorov's 1941
theory gives a turbulent flow Re^(9/4) resolved cells. This repository holds the
mathematics that connects the two, and a Lean 4 library that bridges it to the rest
of physics: special relativity, thermodynamics, turbulence, general relativity (via
Jacobson's derivation of Einstein's equation), and intelligence and consciousness as
a whole bound to a code.

It is the companion repository to the paper *Why a Warm Living System Requires a
Quantum Description: Wholes, Records and the Exponent Nine Fourths* (Ian Todd).

**The paper is a biology paper; the Lean is not.** The paper asks one biological
question: why living matter, warm and wet, needs a quantum description. The Lean
library answers a much larger one. It is a general theory of measurement, proved
from first principles and tied to the rest of physics: special relativity (no
global clock), thermodynamics (the cost of a record, from the second law), quantum
description (the unclocked whole), turbulence (how the world records an infinitely
fine-grained system), general relativity (Einstein's equation from the
thermodynamics of horizons), and intelligence and consciousness (a whole bound to a
code). Biology is one application. The library is the theory.

## The thesis

Upstream of any complex system with no central clock is a high-dimensional whole.
That whole does matrix arithmetic on itself, at exponent 9/4. Spacetime holds only
its record, and writing a record costs heat. The library takes two hypotheses as
its hinge:

- **H1.** A turbulent flow is a high-dimensional whole upstream of spacetime: its
  law carries triangle content, and spacetime holds only its record.
- **H2.** An intelligence is such a whole bound to a code-forming layer: a
  low-dimensional, rate-independent map that describes the whole's
  high-dimensional structure in records.

Everything else is either proved mathematics or a named standard principle, stated
as a field of a Lean structure (never as a global assumption) with its source.

## What is machine-checked

**Core (Lean + Mathlib, `lean/mathlib/Whole`, 239 theorems; core Lean without Mathlib, `lean/core`, 172 theorems)**

1. **Cuts do not fix a whole.** Matrix multiplication T_n and n² independent
   channels look identical across every single cut, yet T_n is not obtainable from
   them, for every n ≥ 2 over every field.
2. **The clock theorem.** Pair relations that change by independent clock-origin
   shifts admit only closed-triangle three-way laws; with a nonzero triangle
   coefficient the law contains matrix multiplication, so it carries the excess 1/4.
   Without a common clock, the only content a record can hold is loop products;
   every individual entry can be changed by a clock shift.
3. **A finite test for a whole.** S = M₁ adj(M₀) M₂ − M₂ adj(M₀) M₁ vanishes on
   every response built from independent channels and on their limits, and is
   nonzero for 2 × 2 matrix multiplication.
4. **Fluids that contain matrix multiplication.** Structure-preserving matrix
   models of two-dimensional, axisymmetric and symmetric three-dimensional flow
   evaluate an arbitrary matrix product inside one step of their dynamics, with
   Zeitlin's side ⌊N/2⌋ constructions for all three Laplacians.
5. **No point-by-point law in three dimensions.** Every bilinear law on velocity
   jets that respects volume-preserving relabelling vanishes at every order except
   one, where it is the Lie bracket.
6. **The size match.** Under Kolmogorov scaling and ω = 9/4, the largest embedded
   matrix side scales as Re, and Re^(9/4) resolved cells is the separated record of
   a whole of side Re.
7. **Why three dimensions and ordinary viscosity.** The cell exponent equals 9/4
   if and only if the dimension is 3 (with diffusive viscosity), and in three
   dimensions if and only if the damping is diffusive. Linear damping leaves the
   interaction tensor unchanged; junctions that respond only to differences of two
   readings carry no triangle content.

**Unification (`lean/mathlib/Unification`, 454 theorems)**

| File | Proves | Physical input |
|---|---|---|
| `Simultaneity.lean` | Lorentz boosts preserve the interval and form a group; events simultaneous in one frame are not in another; **no boost-invariant global time exists**. A central clock is a frame plus a synchronising process. | Lorentz transformation (Einstein 1905) |
| `Clocks.lean`, `QuantumClassical.lean` | Clock-shift invariants are exactly loop products; entries exist only once a clock is supplied. Dichotomy: an unclocked pair-data law with triangle content has no part-by-part description; a clocked single-part law does. | none |
| `Landauer.lean` | From the second law alone: erasing a bit costs at least kT ln 2; m cells cost m kT ln 2; a write-and-reset registration cycle costs the same per event. | Second law (Clausius) |
| `Registration.lean` | Heat to register a whole of side n grows like n^(9/4); heat for any cut like n²; the ratio diverges. | Landauer bound (derived above) |
| `Turbulence.lean` | Kolmogorov record of Re^(9/4) cells; a faster viscous clock strictly shrinks the whole and its record; a turbulent whole fails the separating test and costs at least kT ln 2 · Re^(9/4) to record. | Kolmogorov 1941 scaling |
| `Jacobson.lean` | A symmetric form vanishing on every null vector is a multiple of the metric. Clausius δQ = T dS at every local Rindler horizon, with the Unruh temperature, gives R + f g ∝ T; the contracted Bianchi identity fixes f; result: **the Einstein equation, with G = 1/(4ħη), and the converse**. | Entropy ∝ horizon area, Unruh temperature, local equilibrium at each horizon |
| `Geometry.lean` | From a smooth metric in coordinates: Christoffel symbols, Riemann and Ricci tensors, the **contracted Bianchi identity** (the Einstein tensor is divergence-free) and **Raychaudhuri focusing** of a null congruence. These discharge the geometric inputs of `Jacobson.lean`: `einstein_of_coordinate_pencils` gives the Einstein equation from Clausius at every local horizon, with the geometry proved rather than assumed. | Local equilibrium of each horizon pencil (Jacobson's own assumption) |
| `Triads.lean` | The Navier–Stokes nonlinearity couples only closed Fourier triads k + p + q = 0; spatial translations act on Fourier phases as clock shifts; no single phase can be registered from a time slice; truncated and continuum Navier–Stokes carry triangle content. | Navier–Stokes equations |
| `CodeShadow.lean` | A code of dimension k registers a shadow of a whole for at most k cells and leaves its triangle content intact; registering the whole in separated products costs at least its rank and provably erases the triangle content. **An intelligence resists decoherence by registering a shadow.** | Landauer bound |
| `Consciousness.lean` | A sustained push writes records; a static whole writes none and is not conscious; as change goes to zero, registered time slows to zero (highway hypnosis); past the code's bandwidth, registered time saturates and the unregistered share of the whole's activity tends to one (time dilation). | Code bandwidth and threshold |

As far as a public search shows, `Jacobson.lean` is the first machine-checked
version of Jacobson's thermodynamic derivation of the Einstein equation.

## In progress

- `InfiniteWhole.lean`: the continuum fluid law is matrix multiplication over an
  infinite matrix, with infinite border rank; every finite record is a cut;
  measuring it takes unbounded registered time; isomorphic wholes synchronise
  without writing records.
- The mathematical note, after its second referee pass.

## What is not proved

That real turbulence and real tissue satisfy H1 and H2. That is the physical claim;
the separating test on measured responses, and the prediction r ~ c^(9/8) for the
largest cut c and record size r, are how it is tested. The physical principles in
the table are cited, not proved true: Lean proves what follows from them.

## Layout

| Folder | Contents |
|---|---|
| `lean/core/` | Core Lean 4 proofs, standard library only. |
| `lean/mathlib/` | Lean 4 + Mathlib: `Whole/` (the mathematics of wholes and cuts) and `Unification/` (the bridges). |
| `rust/` | Exact-arithmetic checks in zero-dependency Rust (68 tests). |
| `checks/` | Python exact-arithmetic checks of individual identities. |
| `OBJECTIONS.md` | Objections raised in review, each with its answer and the theorems that decide it. |

## Verify

```sh
# Core Lean (needs elan; Lean 4 standard library only)
cd lean/core && ./verify.sh          # 172 theorems

# Lean + Mathlib (first run downloads the Mathlib cache)
cd lean/mathlib && lake exe cache get && ./verify.sh   # 239 + 454 theorems

# Rust
cd rust && cargo test --release      # 68 tests
```

Each `verify.sh` fails on any `sorry`, `admit`, user-declared axiom or
`native_decide`, and checks that every theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Status of ω = 9/4

ω = 9/4 is taken from OpenAI's preprint of 24 November 2026, released with a Lean 4
formalisation of ω = 9/4 and of the rectangular exponent formula. Amanov, van den
Berg and Zuiddam (arXiv:2610.30054) extend the upper bound to every field.

## Licence

Code and proofs: MIT. Text: CC BY 4.0.
