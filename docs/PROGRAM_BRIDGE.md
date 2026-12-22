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
2. **Stage 1: QM → heat, selective (`Program/QuantumToHeat.lean`).** Each measurement `MeasOp` has rotated lab-basis
   projectors `op.proj b = Uᴴ · Π_b · U`. Rather than tracking only the non-selective ensemble average, `qmToHeatProgram`
   is **selective**: it reads `(op, b) : MeasOp ι β × β`, carries the conditional (post-outcome) density matrix
   `op.collapse ρ b` (`P_b ρ P_b / p` when `0 < p`, unchanged when `p = 0`) and cumulative branch probability `branchProb`,
   and emits each step's conditional outcome distribution `q = op.outcomeDist ρ`, realized outcome `b`, conditional
   probability `p = q.prob b`, single-branch surprisal heat `k_B T (-ln p)` (or `0` when `p = 0`), and conditional erasure
   heat `k_B T H(q)`. Following premise 0 (a registration is a collapse that identifies distinct states), a step registers
   (`HeatStep.registered`) iff `0 < surprisalHeat`, equivalently `0 < p < 1` (and on valid `0 < p` steps, equivalently
   `0 < condErasureHeat`). Cumulative registration counts form a `RegistrationCore.TickCount ℕ` (`qmTickCount`,
   `qmStreamTickCount`).
3. **Stage 2: heat → geometry (`Program/HeatToGeometry.lean`).** `pointGeometryProgram` and `regionGeometryProgram`
   consume Stage 1's `HeatStep` stream: following premise 0 (time is the count of registrations), their cut-index state
   advances `n ↦ n + 1` **only** on a registered step (`0 < surprisalHeat`) and stays fixed otherwise, emitting the cut
   reached (`CutBook`). On a registering input, `hasForwardArrow` is a structural embedding of `Nat.succ` (`0` has no
   predecessor); on an unregistered input, there is no forward arrow (`noForwardArrow_of_not_registered`).
4. **Composite (`Program/Unified.lean`).** `unifiedProgram` composes Stage 1 and Stage 2 via `Mealy.comp`, mapping finite
   selective measurement-outcome histories `List (MeasOp ι β × β)` to paired selective heat steps and geometric cut books
   whose cut index is Stage 1's selective registration tick count.

## What is proved

* **Programs are not equations** (`card_state_ge_of_distinguishable`, `modCounter_min_states`,
  `exists_reversible_not_equation`): for every `n ≥ 2`, `modCounter n` is a reversible `n`-state hysteresis program whose
  history map equals no equation and no **finite-state** program with fewer than `n` states.
* **Selective collapse: repetition learns nothing; alternation keeps registering** (`MeasOp.outcomeDist_collapse_self`,
  `MeasOp.collapse_idempotent`, `qmToHeat_repeat_step_zero`, `qmToHeat_replicate_succ_regCount`,
  `qmToHeat_replicate_regCount_le_one`, `qubit_repeat_measX_registers_once`, `qubit_alternatingZX_valid`,
  `qubit_alternatingZX_reg_count`): after any valid step `(op, b)` (`0 < p`), the conditional state assigns probability `1`
  to outcome `b`, so immediately repeating `(op, b)` emits `0` surprisal heat, `0` conditional erasure heat, and `0` ticks;
  `List.replicate (m + 1) (op, b)` registers at most once (on `|0⟩⟨0|`, `[(measX, false), (measX, false)]` and
  `List.replicate (m + 1) (measX, false)` register exactly `1` tick). By contrast, alternating non-commuting measurements
  `alternatingZX m` (`(measX, false), (measZ, false), (measX, false), …`) from `|0⟩⟨0|` is a valid branch
  (`branchProb = (1/2)^m > 0`) that registers every step (`m` ticks in `m` steps).
* **Exact selective ↔ ensemble link (`QuantumClausius`)** (`MeasOp.ensemble_eq_sum_collapse`,
  `qmToHeat_branchProb_eq_seqDist`, `qmToHeat_validBranch_iff_seqDist_pos`, `qmToHeat_expected_state_eq_ensemble`,
  `qmToHeat_expected_surprisalHeat_eq_seqDist`, `qmToHeat_expected_condErasureHeat_eq_seqDist`,
  `qmToHeat_ensemble_vnHeat_le_expected_selective`, `qmToHeat_expected_selective_le_cutRecord_heat_general`,
  `qmToHeat_expected_selective_le_cutRecord_heat`): for any measurement stream `opStream` and matching `QuantumHistory` `H`,
  each branch's cumulative probability equals `(H.seqDist m).prob bs`; averaging the selective post-outcome states over
  `H.seqDist m` equals the non-selective ensemble state `H.state m` (rotated back to the lab frame); and the expectations
  of total selective surprisal heat and total conditional erasure heat both equal `k_B T H(H.seqDist m)` exactly. For any
  full-memory `QuantumCutRecord` `Q` matching `opStream`,
  `k_B T (S(Q.hist.state m) − S(ρ₀)) ≤ 𝔼[selective heat] = k_B T H(Q.hist.seqDist m) ≤ Q.toHistory.heat 0 m`.
* **Quantum measurement order matters (selective)** (`measZ_measX_proj_not_commute`, `qubit_measX_coherentPair_zero_heat`,
  `qubit_measZ_ket0_zero_reg`, `qubit_diff_order_ZX_vs_XZ`, `qubit_same_final_state_diff_heat`,
  `qmToHeat_not_fn_of_final_state`, `qmToHeat_surprisalHeat_not_equation`, `qmToHeatProgram_not_equation`,
  `qmToHeatProgram_maxMixed_not_equation`): `measZ.proj false` (`|0⟩⟨0|`) and `measX.proj false` (`|+⟩⟨+|`) do not commute.
  Starting from `|0⟩⟨0|`, the valid branches `[(measZ, false), (measX, false)]` and `[(measX, false), (measZ, false)]` leave
  different outcome records, pay different total surprisal and conditional erasure heats (`k_B T ln 2` vs `2 k_B T ln 2`),
  and advance Stage 2 to different cuts (`1` vs `2`); `(measZ, false)` emits `0` heat before `(measX, false)` and
  `k_B T ln 2` after, proving `qmToHeatProgram_not_equation` and `unified_not_equation`. Both
  `[(measZ, false), (measZ, false)]` and `[(measX, false), (measZ, false)]` end in the same conditional state `|0⟩⟨0|` yet
  pay `0` vs `2 k_B T ln 2` heat (`qmToHeat_not_fn_of_final_state`). Unlike the non-selective ensemble map, selective
  collapse also breaks equationhood on `I/2` (`qmToHeatProgram_maxMixed_not_equation`: `[(measZ, false), (measZ, false)]`
  collapses `I/2` to `|0⟩⟨0|` on step 0 and emits `[k_B T ln 2, 0]`).
* **Registration-driven cut index** (`unifiedProgram_state_cut`, `unifiedProgram_cut_eq_tickCount`,
  `unifiedProgram_cut_eq_streamTickCount`, `unifiedProgram_cut_zero_of_no_reg`, `unifiedProgram_qubit_zero_reg`,
  `unifiedProgram_qubit_repeat_measX_cut_one`, `unifiedProgram_qubit_order_changes_cut`,
  `unifiedProgram_qubit_growing_alternating`): after any selective history `xs`, Stage 2 sits at cut index
  `registrationCount`; `[(measZ, false), (measZ, false)]` stays at cut `0`, repeating `(measX, false)` stays at cut `1`,
  Z/X order gives cut `1` vs `2`, and `alternatingZX m` reaches cut `m` (`→ ∞`).
* **Composite books and run-limit field equation on one single stream** (`unified`): stated on **one single infinite
  selective history** `stream : ℕ → MeasOp ι β × β` (prefixes `streamPrefix stream m`, measurement stream
  `opStream k := (stream k).1`) under one `QuantumStreamInputs` matching that same `opStream`, one `FieldInputs` on a 4D
  region `U`, branch validity for every prefix `m`, and unbounded selective registration count along `streamPrefix stream m`:
  1. For every prefix `m`, averaging Stage 1's selective trajectories over `qinp.record.hist.seqDist m` recovers the
     ensemble state and obeys `k_B T ΔS_vN ≤ 𝔼[selective heat] = k_B T H(seqDist m) ≤ qinp.record.toHistory.heat 0 m`, the
     realized branch has positive probability, and the reached cut index equals `(qmStreamTickCount bath ρ₀ stream).count m`.
  2. For every prefix `m` and step `k < m`, every emitted cut obeys Landauer's books (`linksLost = heat − waste`,
     `0 ≤ waste`, `linksLost ≤ gained ≤ heat`) with no assumptions.
  3. Along the same stream prefixes `streamPrefix stream m` as `m → ∞`, there exists a symmetric, conserved tensor field
     `T : Tensor 4` (`T.IsSymm`, `divTensor = 0`) whose value `atPoint p T` and frame matrix
     `(finp.F p)ᵀ * atPoint p T * finp.F p` are **uniquely determined at every `p ∈ U`** by the reached cuts' matter heats
     (on `U = Set.univ` this uniquely fixes `T` everywhere; outside a proper subset `U ⊂ Vec 4`, `T` is not constrained by
     the cuts on `U`), whose link deficits converge to `G_p − Λ`, and which obeys `G + Λ g = 8πG T` on `U` with one `Λ`.
     From `Whole.consequences`, `unified` keeps **exact** five pointwise conclusions: `T` (unique on `U`) read by the run's
     heats, `G + Λ g = 8πG T`, Landauer floor met in the limit (`(heat − linksLost)/w → 0`), vanishing mutual information
     (`mutualInfo/w → 0`), and vanishing blind-reading cost (`readCost/w → 0`). The remaining four pointwise clauses of
     `Whole.consequences` (time-time order-face, blind-reading uniqueness & `readCost ≤ waste`, `LinksHotter` energy
     nonnegativity, and unbounded single-cut error when `T` is not a multiple of the metric) are proved along growing-tick
     runs in `HeatToGeometry.pointGeometry_consequences`.
* **Composite is not an equation, and all inputs are consistent on one stream** (`unified_not_equation`,
  `unified_inhabited`): starting from `ket0`, `unifiedProgram bath ket0 W` equals no memoryless equation. `unified_inhabited`
  simultaneously inhabits `QuantumStreamInputs` with a 1-bit outcome-storing memory `M = Bool` (`tightFullCutRecord`),
  `FieldInputs` on `Set.univ` (`Whole.dust_universe`), branch validity at every prefix, and unbounded selective registration
  count (`m → ∞`) on the **same single alternating non-commuting stream** `alternatingZXStep`.

## What is INPUT

* `QuantumStreamInputs` (Stage 1): a `QuantumCutRecord` (Landauer's second law at each measurement step) matching
  `opStream` with full initial memory.
* `FieldInputs` (Stage 2): `LinkField` (premises 1, 6, 18 + additivity and smoothness), `Whole.Links` (premise 18 extended
  to equal-volume small spheres with one `Λ`), and `Whole.Balanced` (heats of links and matter balance in the limit).

## What is not yet shown

* **Stage 1 → Stage 2 coupling is a spatially uniform 1-bit registration tick, not a dynamical derivation of `W`.**
  `regionGeometryProgram` collapses each emitted `HeatStep β` to a single global bit `h.tick ∈ {0, 1}`
  (`0 < h.surprisalHeat`), advancing every point `p : Vec 4` in lockstep. Because `bath.kT > 0` cancels out of
  `0 < bath.kT * (-Real.log p)`, `unifiedCutReached` depends on Stage 1 solely through that spatially uniform registration
  count — independent of `bath.kT`, the magnitudes of `surprisalHeat` or `condErasureHeat`, `finp`, and `(W p n).ρ`,
  `(W p n).U`, or `(W p n).ℓ`. Under `hgrow`, clause (3) is subsequence convergence along this tick index on a pre-given
  family of balls `W` with uncoupled `bath` (separate from the local modular temperature `2π/ħ` of `W`). Nothing here
  derives `(W p n).U`, `(W p n).ρ`, `(W p n).ℓ`, or local point-dependent clock rates from the quantum measurement history.
* **The open gravity inputs remain open.** Why a sphere carries less by what its links lost (`Whole.Links`), why one `Λ`
  serves every point, and why links and matter balance (`Whole.Balanced`) are still inputs, as in
  [REGISTRATION_HEAT.md](REGISTRATION_HEAT.md).
* **The inhabitation witness is fitted.** `Whole.dust_universe` shows consistency, not that nature selects those inputs.
