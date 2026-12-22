# The bridge between realms is a program, not an equation

22 December 2026. The standing premises, by number, are in [ONTOLOGY.md](ONTOLOGY.md) (premise 33); the thermodynamic
route to the field equation is summarised in [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md).

**Unification here is a composition of stateful programs, not a single equation.** A memoryless equation maps the present
state of one realm to the next. Reversible space with hysteresis carries internal state across steps in metatime, so the
description changes dimension between layers.

## The two stages and their composite

1. **Programs as a category (`Program/Program.lean`, `Program/NotEquation.lean`).** A typed program is an initialized
   Mealy machine (`Mealy σ α β`) stepping along an input history in metatime, with no clock. Sequential composition
   (`Mealy.comp`) is associative and unital up to explicit state equivalence (`StateEquiv`), and alphabets with programs
   modulo run equivalence form a `CategoryTheory.Category` (`Alphabet`). Memoryless equations (`IsEquation`) sit inside as
   one-state programs.
2. **Stage 1: QM → heat (`Program/QuantumToHeat.lean`).** `qmToHeatProgram` reads a finite history of quantum measurements
   (unitary + block pinching) and maintains the post-measurement state, outcome record, and cumulative heat. At each step
   it emits the outcome distribution, the minimal Landauer heat `k_B T ΔS_vN`, and the tight full-memory erasure heat
   `k_B T H(outcome)`.
3. **Stage 2: heat → geometry (`Program/HeatToGeometry.lean`).** `pointGeometryProgram` and `regionGeometryProgram` read
   a sequence of cuts (`Whole`) as a state-reversible program over metatime (`n ↦ n + 1`, with an intrinsic forward arrow
   at `0`), emitting each cut's thermodynamic and entanglement books (`CutBook`).
4. **Composite (`Program/Unified.lean`).** `unifiedProgram` is `Mealy.comp` of Stage 1 and Stage 2, mapping finite quantum
   measurement histories directly to the paired quantum-heat and geometric cut record.

## What is proved

* **Programs are not equations** (`card_state_ge_of_distinguishable`, `modCounter_min_states`,
  `exists_reversible_not_equation`): for every `n ≥ 2`, `modCounter n` is a reversible `n`-state hysteresis program whose
  history map equals no equation and no program with fewer than `n` states.
* **Quantum measurement order matters** (`qubit_same_final_state`, `qubit_diff_records`, `qubit_diff_totalErasure`,
  `qmToHeat_not_fn_of_final_state`, `qmToHeatProgram_not_equation`): on `|0⟩⟨0|`, the non-commuting orders `[measZ, measX]`
  and `[measX, measZ]` end in the exact same final state `I/2`, yet leave different outcome records and pay different tight
  erasure heat (`k_B T ln 2` vs `2 k_B T ln 2`). Stage 1 is not an equation, even restricted to its heat output alone.
* **Composite books and field equation** (`unified`): along any finite measurement history, Stage 1's step heats telescope
  to `k_B T (S(ρ_t) − S(ρ₀))` and obey `QuantumCutRecord`'s Clausius floor; every emitted cut obeys Landauer's books
  (`linksLost = heat − waste`, `0 ≤ waste`, `linksLost ≤ gained ≤ heat`) with no assumptions; and in the metatime limit
  there is a unique symmetric conserved tensor field `T` with `G + Λ g = 8πG T` and one `Λ` across the chart, plus the
  pointwise `Whole.consequences`.
* **Composite is not an equation, and inputs are consistent** (`unified_not_equation`, `unified_inhabited`): `unifiedProgram`
  equals no memoryless equation, and every hypothesis structure (`QuantumInputs`, `FieldInputs`, `PointInputs`) is
  inhabited simultaneously using the qubit witness and `Whole.dust_universe`.

## What is INPUT

* `QuantumInputs` (Stage 1): a `QuantumCutRecord` (Landauer's second law at each measurement step) with full initial memory.
* `FieldInputs` (Stage 2): `LinkField` (premises 1, 6, 18 + additivity and smoothness), `Whole.Links` (premise 18 extended
  to equal-volume small spheres with one `Λ`), and `Whole.Balanced` (heats of links and matter balance in the limit).

## What is not yet shown

* **No dynamical coupling between Stage 1's measurements and Stage 2's balls.** `Mealy.comp` chains the types and metatime
  step index of Stage 1 and Stage 2; nothing here derives the balls' internal unitaries `(W p n).U` from the quantum
  measurement list `xs`.
* **The open gravity inputs remain open.** Why a sphere carries less by what its links lost (`Whole.Links`), why one `Λ`
  serves every point, and why links and matter balance (`Whole.Balanced`) are still inputs, as in
  [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md).
* **The inhabitation witness is fitted.** `Whole.dust_universe` shows consistency, not that nature selects those inputs.
