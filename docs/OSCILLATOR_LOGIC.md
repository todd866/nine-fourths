# Oscillator logic

How logic is encoded in oscillatory modes, and what each kind of gate costs in registrations. Module: `lean/mathlib/Unification/OscillatorLogic.lean`. Premises: [ONTOLOGY.md](ONTOLOGY.md), "The first question" and "The folds". Counts: [REGISTRATION_CORE.md](REGISTRATION_CORE.md).

Three statuses are kept apart below. **THEOREM**: proved in Lean, no sorry, axioms only `propext`, `Classical.choice`, `Quot.sound`. **READING**: an interpretation of a theorem, not proved. There are no named hypotheses in this module: every statement is unconditional.

## What is proved

### 1. A bit is a relative phase

Phases live on the circle `TimeInfiniteD.Phase` (`AddCircle (2π)`). The bit `false` is phase 0, the bit `true` is phase π, both relative to a reference mode (`bitPhase`, `Encodes`, `readBit`).

| Theorem | Statement |
| --- | --- |
| `readBit_encode` | The mode `r + bitPhase b` reads as `b` against the reference `r`. |
| `readBit_gauge`, `encodes_gauge` | Shifting every phase by the same amount, reference included, changes no reading. |
| `no_shared_mode_no_bit` | A reading of a single mode that a common shift leaves unchanged is constant. With no shared mode there is no bit. |

### 2. Reversible gates

| Theorem | Statement |
| --- | --- |
| `bitPhase_not` | NOT is the shift by π. |
| `bitPhase_xor` | XOR is phase addition: 0 + 0 = 0, 0 + π = π, π + π = 0. |
| `notGate_encodes`, `xorGate_encodes`, `cnotGate_encodes`, `xorGate_gauge` | The phase gates act on encoded bits as NOT, XOR and controlled-NOT, and commute with the gauge. |
| `reversible_gates_bijective` | NOT, controlled-NOT on phases, and their Boolean versions are bijections. |
| `reversible_gates_count_zero` | On any whole, a cut performing XOR or NOT keeps its count (`RegistrationCore.cutCount`) at zero at every step. |
| `phase_gates_change_without_time` | On a reversible whole with no fixed state, the state changes at every step while the XOR cut's count stays zero (`RegistrationCore.change_without_time`). |

### 3. Threshold gates are registrations

The inputs' unit phasors `e^{iφ}` are summed and a threshold is applied to one reading of the sum. "At least `m` of `N`" covers AND (`m = N`), OR (`m = 1`) and majority (`m = 2`, `N = 3`). Every window below is exact: the gate is computed for that range of thresholds and for no other (`atLeast_iff`).

| Reading of the sum | Value on a register with `c` true bits | "At least `m`" window | Theorem |
| --- | --- | --- | --- |
| Presence: on inputs carry a common phasor, off inputs nothing; normalised energy `‖Σ‖²/N` | `c²/N` | `(m−1)²/N < θ ≤ m²/N` | `presence_atLeast_iff` |
| The same, AND | | `(N−1)²/N < θ ≤ N` | `presence_and_iff`; equal to `SharedEvent.OrderRegistration` (`presence_and_iff_orderRegistration`) |
| Interference with the reference: `‖Σᵢ (e^{iφᵢ} − e^{ir})‖²` | `4c²` | `4(m−1)² < θ ≤ 4m²` | `interference_atLeast_iff`, `interference_and_iff`, `interference_or_iff` (OR: `0 < θ ≤ 4`) |
| Alignment with the reference: `−Re Σᵢ e^{i(φᵢ − r)}` | `2c − N` | `2(m−1) − N < θ ≤ 2m − N` | `alignment_atLeast_iff` |
| Majority of three | | interference `4 < θ ≤ 16`; alignment `−1 < θ ≤ 1` | `majority_three` |

Also proved:

- `normSq_three`: for three bit-phases, `‖Σ e^{iφ}‖²` is 9 when all three agree and 1 when two stand against one.
- `no_reference_no_majority`, `no_threshold_on_inputEnergy`: a reading of the input modes alone that the gauge leaves unchanged gives a register and its complement the same value. So it computes no "at least `m`" gate: not AND, not OR, not majority. The energy of the summed input phasors is such a reading. The reference must enter the reading, as in the interference and alignment ports.
- `gate_not_injective`: every Boolean gate on two or more bits merges distinct inputs.

### The headline

`reversible_free_threshold_ticks`. Take one reversible whole: the two-sided shift `freeWhole` on sequences of `N`-bit registers, with `N ≥ 2`. A layer reads the register delivered at each label and adds to it, mode by mode, the phases computed from its memory (`layerCut`). Then:

- a layer that applies any bijection of registers keeps its count at zero at every step;
- a layer that applies any gate of `N` bits (its output added to every mode) ticks at every positive step, and its count is unending;
- the two counts share no clock (`RegistrationCore.cuts_no_shared_clock`).

`layer_tick_iff` gives the exact criterion: at every positive step a layer's count advances if and only if its map is not injective. That is `RegistrationCore.tick_iff_collapse` applied to gates. Reversible gates leave every count at zero; every threshold gate is a registration.

### 4. Universality

`maj_false`, `maj_true`: maj(a, b, 0) = a ∧ b and maj(a, b, 1) = a ∨ b. `Circuit` is the inductive type of circuits over the inputs, constants, NOT and majority; `Circuit.complete` proves that every Boolean function of `n` bits is computed by one, through the disjunctive normal form (`Circuit.dnf`, `Circuit.eval_dnf`). With `majority_three`, each majority gate is a threshold on summed phasors with the reference, and each NOT is the shift by π.

### 5. Dimensions as rules

A rule is an integer relation `Σ kᵢ φᵢ = 0` among phases (`ruleHom`, `rule`).

| Theorem | Statement |
| --- | --- |
| `prime_modes_free`, `prime_modes_free_fin` | The prime frequencies `log p` satisfy no nontrivial integer relation (from `CombinationTones.integerCombinationTone_injective` and `PrimePhaseCycles.modeEnergy_linearIndependent`). |
| `rule_isClosed`, `rule_ne_top` | A nonzero rule cuts out a proper closed subgroup of the torus of free phases. |
| `rule_quotient` | The torus modulo a nonzero rule is exactly one circle: the rule removes one dimension. |
| `mem_rule_single` | The coordinate rule "mode `j` at phase zero" leaves the other modes free. |
| `flow_mem_rule`, `flow_closure_subset`, `flow_not_dense` | A free flow `t ↦ (t ωᵢ)` whose frequencies obey a nonzero rule stays in the rule's subgroup, its orbit closure lies there, and it is not dense. |
| `primeFlow_in_no_rule` | On any finite set of primes, from any label on, the prime flow lies in no nonzero rule (density, `TimeInfiniteD.dense_primeFlow_projection`). |

## Readings

Each item is an interpretation of the theorems above, not a theorem.

- **READING.** A bit needs a shared mode. The reference against which phases are read is a collective mode: in the language of [ONTOLOGY.md](ONTOLOGY.md), a fold. Before the first fold there is no reference and so no bit (`no_shared_mode_no_bit`): the folds' first point, "before the first fold there can be no logic", stated for phases.
- **READING.** A programme for the substrate is a choice of relations among its modes. The prime modes are free variables (`prime_modes_free`). Each relation is a fold that ties free phases together and removes one dimension (`rule_quotient`); adding a mode adds a variable. Programming the substrate means choosing which relations hold.
- **READING.** Reversible gates are the substrate's own changes: they carry no time (`reversible_gates_count_zero`). Every gate that decides, AND, OR or majority, is a registration, and that is where a count advances (`reversible_free_threshold_ticks`). The count kept by the cut that computes advances once for each threshold gate applied to distinct realised inputs, and at no other step (`layer_tick_iff`).
- **READING.** Because majority with NOT and constants is universal, every finite computation can be written with phase shifts (free of time) and majority thresholds against a reference (registrations).

## Not claimed

- That a physical oscillator system implements the interference or alignment port. The ports are definitions on phasors.
- How the reference mode arises from the prime system. The module takes a reference as given; deriving it from a fold (for example from `Folds.finite_fold_recurs`) is open.
- A count of threshold gates that a given Boolean function needs. `Circuit.complete` uses the disjunctive normal form, which is exponential in `n`.
- The dimension of the rule's subgroup as a manifold. `rule_quotient` states the removal of one dimension as an isomorphism of groups between the quotient and one circle.

## Next steps

1. Rules from folds: show that a fold of a finite cut (`Folds.finite_fold_recurs`) supplies a reference mode on which `readBit` is defined, so a bit is the output of a fold.
2. Threshold count as a clock: for a circuit, the count of `layerCut` ticks equals the number of non-injective gates applied to distinct realised inputs.
3. Rules on the prime flow: impose a relation on a finite set of primes by coupling, and prove the coupled orbit closure is the rule's subtorus.
