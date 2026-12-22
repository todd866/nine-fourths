# The bridge between realms is a program, not an equation

22 December 2026. The standing premises, by number, are in [ONTOLOGY.md](ONTOLOGY.md) (premises 0 and 33); the
thermodynamic route to the field equation is summarised in [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md).

**Unification here is a composition of stateful programs, not a single equation.** A memoryless equation maps the present
state of one realm to the next. Reversible space with hysteresis carries internal state across steps in metatime, so the
description changes dimension between layers.

## The two stages and their composite

1. **Programs as a category (`Program/Program.lean`, `Program/NotEquation.lean`).** A typed program is an initialized
   Mealy machine (`Mealy σ α β`) stepping along an input history in metatime, with no clock. Sequential composition
   (`Mealy.comp`) is associative and unital up to explicit state equivalence (`StateEquiv`), and alphabets with programs
   modulo run equivalence form a `CategoryTheory.Category` (`instCategoryAlphabet`). Memoryless functions (`ProgHom.ofFn`)
   embed faithfully and functorially (`ofFn_id`, `ofFn_comp`, `ofFn_injective`) as one-state programs.
2. **Stage 1: QM → heat (`Program/QuantumToHeat.lean`).** Each measurement `MeasOp` acts as a genuine rotated projective
   measurement in the lab basis (`Uᴴ · pinch_{blk}(U ρ Uᴴ) · U`, idempotent). `qmToHeatProgram` registers a finite history
   of measurements and emits each step's outcome distribution, minimal Landauer heat `k_B T ΔS_vN`, and tight 0-bit
   erasure heat `k_B T H(outcome)`. A step registers (`HeatStep.registered`) when `0 < erasureHeat`, defining a
   `RegistrationCore.TickCount ℕ` (`qmTickCount`, matching `QuantumHistory.regTickCount`).
3. **Stage 2: heat → geometry (`Program/HeatToGeometry.lean`).** `pointGeometryProgram` and `regionGeometryProgram`
   consume Stage 1's `HeatStep` stream: following premise 0 (time is the count of registrations), their cut-index state
   advances `n ↦ n + 1` **only** on a registered step (`0 < erasureHeat`) and stays fixed otherwise, emitting the cut
   reached (`CutBook`). On a registering input, `hasForwardArrow` is a structural embedding of `Nat.succ` (`0` has no
   predecessor); on an unregistered input, there is no forward arrow (`noForwardArrow_of_not_registered`).
4. **Composite (`Program/Unified.lean`).** `unifiedProgram` composes Stage 1 and Stage 2 via `Mealy.comp`, mapping finite
   quantum measurement histories to paired quantum-heat and geometric cut records whose cut index is Stage 1's
   registration tick count.

## What is proved

* **Programs are not equations** (`card_state_ge_of_distinguishable`, `modCounter_min_states`,
  `exists_reversible_not_equation`): for every `n ≥ 2`, `modCounter n` is a reversible `n`-state hysteresis program whose
  history map equals no equation and no **finite-state** program with fewer than `n` states.
* **Quantum measurement order matters (starting from `|0⟩⟨0|`)** (`measZ_measX_proj_not_commute`,
  `measX_apply_coherentPair`, `qubit_measX_coherentPair_zero_heat`, `qubit_same_final_state`, `qubit_diff_records`,
  `qubit_diff_totalErasure`, `qubit_diff_reg_count`, `qmToHeat_not_fn_of_final_state`, `qmToHeatProgram_not_equation`):
  `measZ` and `measX` have non-commuting projectors (`|0⟩⟨0|` vs `|+⟩⟨+|`); `measX` fixes `|+⟩⟨+|` with zero heat and zero
  registrations on `[measX, measX]`. Starting from `|0⟩⟨0|` (`ket0`), `[measZ, measX]` and `[measX, measZ]` reach the exact
  same final state `I/2`, yet leave different outcome records, pay different tight erasure heat (`k_B T ln 2` vs
  `2 k_B T ln 2`), and advance the geometry to different cuts (`1` vs `2`). `qmToHeatProgram_not_equation` (and
  `unified_not_equation`) follow directly from this `[measZ, measX]` vs `[measX, measZ]` comparison on `ket0`. Starting
  from `I/2` (`maxMixed`), every qubit `MeasOp Bool Bool` fixes `I/2`, so `qmToHeatProgram bath maxMixed` *is* a memoryless
  equation (`qmToHeatProgram_maxMixed_isEquation`).
* **Registration-driven cut index** (`unifiedProgram_state_cut`, `unifiedProgram_cut_eq_tickCount`,
  `unifiedProgram_cut_zero_of_no_reg`, `unifiedProgram_qubit_zero_reg`, `unifiedProgram_qubit_order_changes_cut`): after
  any history `xs`, Stage 2 sits at cut index `registrationCount` (matching `H.regTickCount.count xs.length`); histories
  with no registration (such as `[measZ, measZ]` on `ket0`) stay at cut `0`.
* **Composite books and run-limit field equation** (`unified`): along `xs`, Stage 1's step heats telescope to
  `k_B T (S(ρ_t) − S(ρ₀))` and obey `QuantumCutRecord`'s Clausius floor; every emitted cut obeys Landauer's books
  (`linksLost = heat − waste`, `0 ≤ waste`, `linksLost ≤ gained ≤ heat`) with no assumptions. Along any sequence of quantum
  histories `seq` whose registration count tends to infinity, the cuts `unifiedCutReached bath ρ₀ W (seq m)` reached by
  the run converge at every `p ∈ U` and rest frame `u` to a unique symmetric conserved tensor field `T` (via their matter
  heats) and to `G_p − Λ` (via their link deficits), with `G + Λ g = 8πG T` and one `Λ` across `U`. Symmetry,
  `divTensor = 0`, and `G + Λ g = 8πG T` are statements about this limiting tensor field `T` rather than a single finite
  run. From `Whole.consequences`, `unified` keeps **exact** five pointwise conclusions: unique `T` read by the run's
  heats, `G + Λ g = 8πG T`, Landauer floor met in the limit (`(heat − linksLost)/w → 0`), vanishing mutual information
  (`mutualInfo/w → 0`), and vanishing blind-reading cost (`readCost/w → 0`). The remaining four pointwise clauses of
  `Whole.consequences` (time-time order-face, blind-reading uniqueness & `readCost ≤ waste`, `LinksHotter` energy
  nonnegativity, and unbounded single-cut error when `T` is not a multiple of the metric) are proved along growing-tick
  runs in `HeatToGeometry.pointGeometry_consequences`.
* **Composite is not an equation, and inputs are consistent** (`unified_not_equation`, `unified_inhabited`): starting from
  `ket0`, `unifiedProgram bath ket0 W` equals no memoryless equation. `unified_inhabited` simultaneously inhabits
  `QuantumInputs` with a 1-bit outcome-storing memory `M = Bool` (`tightFullCutRecord`; the degenerate `M = Unit` record is
  relabelled `zeroBitCutRecord` as a 0-bit structural witness), `FieldInputs` (`Whole.dust_universe`), and the growing-tick
  qubit sequence `m ↦ List.replicate m measX`.

## What is INPUT

* `QuantumInputs` (Stage 1): a `QuantumCutRecord` (Landauer's second law at each measurement step) with full initial memory.
* `FieldInputs` (Stage 2): `LinkField` (premises 1, 6, 18 + additivity and smoothness), `Whole.Links` (premise 18 extended
  to equal-volume small spheres with one `Λ`), and `Whole.Balanced` (heats of links and matter balance in the limit).

## What is not yet shown

* **No dynamical coupling from Stage 1's density matrices to Stage 2's ball unitaries.** Stage 2 consumes Stage 1's
  registration ticks (`0 < erasureHeat`) to advance the cut index, but nothing here derives the balls' internal unitaries
  `(W p n).U` from `xs`.
* **The open gravity inputs remain open.** Why a sphere carries less by what its links lost (`Whole.Links`), why one `Λ`
  serves every point, and why links and matter balance (`Whole.Balanced`) are still inputs, as in
  [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md).
* **The inhabitation witness is fitted.** `Whole.dust_universe` shows consistency, not that nature selects those inputs.
