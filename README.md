# Nine fourths

**Two fields, eighty-five years apart, arrived at the same strange number. This
repository asks what it would take for that to be no accident, and checks the answer
by computer.**

## The number

In 1941 Andrei Kolmogorov worked out how much detail a turbulent flow holds. Stir a
fluid hard enough and it breaks into eddies inside eddies, down to a smallest scale
where viscosity smooths everything out. Count the independent pieces between the
largest eddy and the smallest and you get about $\mathrm{Re}^{9/4}$, where the
Reynolds number $\mathrm{Re}$ measures how violently the fluid is stirred. That
exponent is why a faithful simulation of a jet engine or a weather front is still out
of reach: double the turbulence and the work goes up almost fivefold.

The nine-fourths has a plain origin. Each side of the flow holds about
$\mathrm{Re}^{3/4}$ eddies, and the flow has three sides:
$(\mathrm{Re}^{3/4})^3 = \mathrm{Re}^{9/4}$. The 9 comes from space having three
dimensions.

In November 2026 a team at OpenAI settled a question from a different world entirely:
how many multiplications it takes to multiply two $n \times n$ tables of numbers. The
schoolbook method uses $n^3$. Decades of cleverness had pushed that down, and the new
result pins the cost at about $n^{9/4}$. The answer itself is only $n^2$ numbers, so
the work needed to make it is larger than anything you can see in it.

Nobody has a reason why arithmetic on tables and the eddies in a river should share an
exponent. Coincidences like this are usually dismissed. This project takes it as a
clue.

## The reading

Suppose they are the same fact seen twice. A turbulent flow would then be something
richer than a fluid in three-dimensional space. It would be a high-dimensional whole
doing that matrix arithmetic, and the three-dimensional flow we watch would be the
**record** it leaves: the part an observer can hold.

That takes two premises, and everything here follows from them:

1. **The whole is high and variably dimensional.** How many dimensions it shows depends
   on how, and at what scale, it is looked at.
2. **Measurement is dimensional collapse.** A measurement cuts the whole down to a
   low-dimensional record.

A shadow is a fair picture. The object casting it has more dimensions than the wall,
and the wall keeps only what the light lets through. The 9/4 is the price of the
object; the $n^2$, or the three-dimensional flow, is the shadow.

One consequence matters as much as the premises: **no dimension is privileged.** The
whole has no dimension of its own, so the three of space cannot be assumed. It has to
come out of what a record can be. Part of the work here shows that a lasting record
needs at least three dimensions, and that three is the fewest that work. Why the
record stops at three is still open ([WHY_THREE](docs/WHY_THREE.md)).

Taking a coincidence seriously is cheap; following it through is not. Every step here
is written in [Lean 4](https://lean-lang.org), a proof assistant that checks each line
of a mathematical argument mechanically, so nothing rests on a reader's trust, ours
included.

## What kind of theory this is

This is an ontology of time, dynamics and information: an account of what there is.
It is not a rigid construct for squeezing new numbers out of the universe.

The whole pulses. It expands into higher dimension, evolves there, and collapses onto
low-dimensional records. A collapse forces collisions, because more states arrive than
the record can tell apart, and the classes of states that collide are **codes**. Time is
made of the beats between clocks. Pinning a record down costs work. An intelligence is
the same process, bound to a code it can learn and remember with.

The record is open because the whole underdetermines every record. That openness
belongs to the world, not to a free parameter of the theory, so new numbers are not the
measure of it. The evidence it looks for is that known results from separate fields
are readings of one structure: quantum correlation bounds, the second law, dephasing,
the locking of oscillators, aliasing, and the grain of the integers on which the Lean
proof of the Riemann hypothesis turns. The Lean library's job is to show that sharing:
one definition of pulse, record, code and clock, with the known theorems falling out as
instances of it. Readings are labelled as readings. Every compiled statement claims no
more than it states, and a reading that does not fit is reported plainly.

## What came out of it

From those premises, plus inputs stated openly (see [What is assumed](#what-is-assumed)),
the library proves several thousand theorems. In plain terms:

- **Records cost heat.** Anything with finite memory that keeps writing records must
  give off heat, at least $k_B T \ln 2$ per record. This is derived from the second law
  of thermodynamics (`RecordPrice`).
- **Without a shared clock there is no part-by-part description.** When parts share no
  clock, the only things a record can hold are closed loops of their interactions, and
  those loops determine the whole (`Clocks`, `LoopsDetermine`).
- **Quantum mechanics falls out of clock-free records.** Every consistent way of
  reading such records is a quantum state (a density matrix), and the Born rule for
  probabilities follows. Entanglement is the whole exceeding its parts (`Quantum`).
- **Why space has three dimensions.** A two-dimensional record of the matrix fluid pays
  the full $9/4$ cost but keeps no lasting record of it. From three dimensions up, vortex
  stretching switches on and energy is lost to the small scales (`RecordAnomaly`,
  [WHY_THREE](docs/WHY_THREE.md)). A flow confined to a plane never stretches, in any
  dimension (`PlanarNoStretching`).
- **Only structure at every scale can lose energy.** Onsager's threshold has two
  halves. The energy-conserving half is proved here in Fourier form: a flow smoother than
  exponent 1/3 conserves energy, and a flow with a finite grain loses none at all
  (`OnsagerFlux`). The other half, which builds rough flows that do lose energy (convex
  integration), is being formalised step by step: the Beltrami building blocks, their
  averages, the geometric lemma, mollification and the inverse divergence (with sharp
  constants) are in Lean ([blueprint](docs/CONVEX_INTEGRATION_BLUEPRINT.md)).
- **No finite model captures a 3D record.** On a sphere, finite matrix models of a
  2D flow exist, and Zeitlin's is the only structure-preserving one (a written proof).
  For a 3D record there is none: no finite model keeps the sphere's full rotational
  symmetry with a rotation-invariant measure of size. This is proved in Lean, with the
  classification of Lie algebras taken as named inputs: one in the compact case, three
  in general (`S3Closure`, `S3ClosureGeneral`, [S3 no-go](docs/S3_NONCOMPACT_PROOF.md),
  [matrix models](docs/MATRIX_S3.md)). The membrane-style alternative, a three-input
  bracket, fails too for 3-algebras with a positive-definite metric. That is in Lean,
  with the classification of those algebras and the sphere's bracket values as named
  inputs (`TernaryS3`, [TERNARY_S3](docs/TERNARY_S3.md)). For Lorentzian 3-algebras it
  is proved on paper, assuming an extra rotation-invariant measure of size
  ([LORENTZIAN_S3](docs/LORENTZIAN_S3.md)).
- **A lasting leak needs an infinite whole.** A finite whole always brings its record
  back near where it started. That return is in principle only: the deeper the hidden
  part, the longer it takes, with no promise it happens in any physical time
  (`ShadowLeak`). For a bath of oscillators, an exact return needs a time of at least
  $2\pi/\Delta\omega$, which grows with the number of oscillators when their frequencies
  are evenly spaced in a fixed band (`BathLeak`, [return time](docs/RETURN_TIME_DEPTH.md)).
- **Gravity from the thermodynamics of horizons.** Einstein's equation follows from
  heat balance at every local horizon, as Jacobson showed in 1995. This is, as far as
  we can find, the first machine-checked version of that argument (`Jacobson`,
  `Geometry`). Black holes and cosmological horizons are priced in the same currency:
  heat per recorded bit (`BlackHole`, `Cosmology`).
- **Intelligence as a whole that steers itself.** A code layer that reads and steers
  its whole beats any fixed replay, by at most the information the code holds about the
  whole (the Sagawa–Ueda bound, `FeedbackBound`).
- **Room for free will.** Recording forces *that* a write happens, never *which* one.
  No record recovers the selection, and no system holds a complete record of itself
  (`Premises.FW`).

One theorem, `Unification.Spine.spine`, ties the bridges together under a single set
of hypotheses.

**Where to start.** Reader tracks for
[biologists](docs/tracks/BIOLOGISTS.md), [physicists](docs/tracks/PHYSICISTS.md),
[mathematicians](docs/tracks/MATHEMATICIANS.md) and
[sceptics](docs/tracks/SKEPTICS.md). Illustrated guides on
[black holes](guides/blackholes/README.md), [collapse](guides/collapse/README.md),
[entanglement](guides/entanglement/README.md) and [metatime](guides/metatime/README.md).
The full list of results, file by file, is the [catalogue](docs/CATALOGUE.md).

## What is assumed, and what is proved

The premises at the top are a change of view, not a theorem. What the library adds to
them comes in four kinds, and [BRIDGES](docs/BRIDGES.md) labels every row:

- **Proved in Lean**, from the inputs a theorem states. Lean checks every step, and only
  Lean's three standard axioms are used.
- **Established physics, brought in as a named input.** This covers Lorentz invariance,
  the second law, the Navier–Stokes and Euler equations, Kolmogorov scaling, the
  dissipative anomaly, horizon entropy, and the Rindler mode decomposition behind the
  Unruh temperature. Some of these inputs have been partly derived in Lean since they
  were first added. The ledger says which ones.
- **The programme's own hypotheses**: P, H1 and H2 below. These are not standard
  physics, and nothing here proves them. Identifying Kolmogorov's viscous time with
  the registrar's clock is a further modelling hypothesis.
- **Modelling conditions.** Many results hold only under conditions that the theorem
  states. The quantum representation assumes a complex observable algebra, positivity,
  normalisation and additivity of effects. The heat-per-record bound assumes memory
  reuse and erasure. The same modules give zero-heat examples once those conditions are
  dropped.

The [spine](lean/mathlib/Unification/Spine.lean) assembles these results as a conditional
conjunction. It holds under shared hypotheses, with some cross-links, and it does not
derive each bridge from the one before. Nothing is a hidden axiom. But "everything
follows from one assumption" would overstate it.

- **P (recording).** Each separate multiplication the whole performs is one recorded event,
  and each record costs heat. The cost is derived from the second law for machines with
  finite memory (`Restoring`, `RecordPrice`). Without P, $\omega = 9/4$ is a fact of
  complexity theory and $\mathrm{Re}^{9/4}$ a fact of fluid mechanics, and neither says
  anything about the other.
- **H1 (turbulence).** The assumption applied to fluids. On the sphere, every
  structure-preserving finite closure of the ideal flow is built on Zeitlin's matrix model
  and pays its matrix-multiplication cost (`ClosureRigidity`; the step that singles out
  Zeitlin's model is a written proof). That model is a quantum system (`Correspondence`). A
  whole with the dissipative anomaly is not faithful to any finite model of it
  (`NotFiniteRecord`). On the three-sphere, no sequence of finite models keeps all the
  stated symmetry, Lie-algebra and convergence properties at once. That result uses three
  named inputs and is in `S3ClosureGeneral`. It does not cover Galerkin truncations or
  energy methods, so it is not a barrier to Navier–Stokes regularity (scope:
  [PREMISES](docs/PREMISES.md)).
- **H2 (intelligence).** The assumption applied to living systems: a whole bound to a code,
  a low-dimensional layer that describes and steers it ([H2](docs/H2.md), `FeedbackBound`).

The results stand or fall with their bridges: if the Navier–Stokes equations, Kolmogorov
scaling or the second law failed, the theorems built on them would fall with them. The exact
scope of each result is in [PREMISES](docs/PREMISES.md); objections raised in review, with
answers, are in [OBJECTIONS](OBJECTIONS.md). The statistics pipeline in
[tests/h1-dns](tests/h1-dns) is a preregistered consistency check on simulation data, not
what the results rest on.

## The papers

- **[Why a Warm Living System Requires a Quantum Description: Wholes, Records and the Exponent Nine Fourths](paper/whole-nine-fourths-draft.pdf)**,
  Ian Todd. Draft preprint; comments welcome. A biology paper: it argues that living
  matter needs a quantum description not because it is cold or isolated, but because
  its parts share no central clock.
- **[Records Without a Clock](paper/records-without-a-clock-draft.pdf)** (draft): the
  formal theory on its own.
- Guide papers in [guides/](guides) explain what each cluster of the Lean says.

## Check it yourself

```sh
# Core Lean (needs elan; Lean 4 standard library only)
ELAN_TOOLCHAIN="$(cat lean/mathlib/lean-toolchain)" bash lean/core/verify.sh

# Lean + Mathlib (the first run downloads the Mathlib cache)
(cd lean/mathlib && lake exe cache get && ./verify.sh)

# Rust exact-arithmetic checks
cargo test --release --locked --manifest-path rust/Cargo.toml
```

Each `verify.sh` fails on any `sorry`, `admit`, user-declared axiom or
`native_decide`, and checks that every audited theorem depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Current counts: 265
core theorems, 299 in `Whole/`, 5209 in `Unification/`, and 32 in `Speculative/`
(Orch-OR and other models, kept out of the core and audited separately).

Independent kernel check: at commit `1f79107` (tag `v2026.12.03e`), the `Whole`,
`Unification` and `Audit` libraries with all their Mathlib dependencies were exported
with `lean4export` and re-checked by two independent kernels, `con-leche` (the Lean
FRO's verified checker) and `con-ron`. Both accepted all 708,449 declarations.

## Status of $\omega = 9/4$

$\omega = 9/4$ is OpenAI's theorem (24 November 2026,
[github.com/openai/math](https://github.com/openai/math)), proved in Lean 4. We rebuilt
that proof at commit `3344da5` and checked its axioms: the headline `omega_eq` and the
division-free `square_exponent` use only the three standard axioms, with no `sorry`.
The upper bound also has independent proofs: Amanov, van den Berg and Zuiddam
(arXiv:2610.30054), and Doğan, Lysikov, Sakabe and Walter (arXiv:2611.09716).

## Layout

| Folder | Contents |
|---|---|
| `lean/core/` | Core Lean 4 proofs, standard library only |
| `lean/mathlib/` | Lean 4 + Mathlib: `Whole/` (wholes and cuts), `Unification/` (the bridges), `Speculative/` |
| `rust/`, `checks/` | Exact-arithmetic checks in Rust and Python |
| `docs/` | The [catalogue](docs/CATALOGUE.md), premises, bridges, proofs in prose |
| `paper/`, `note/`, `guides/`, `writeups/` | Papers, the short note, guide papers, shorter write-ups |
| `tests/` | The preregistered H1 test pipeline |

## Licence

Code and proofs: MIT. Text: CC BY 4.0.
