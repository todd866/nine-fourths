# Coding high-dimensional structure: folding as a rule set

What does it mean for a physical system to *hold* a high-dimensional structure?
[ONTOLOGY.md](ONTOLOGY.md) puts the question first: "for an oscillatory system
the first question is how logic is encoded in oscillatory modes: how dimensions
are used as logical rules". `Unification.OscillatorLogic` answers it for the
substrate -- a rule is an integer relation among phases, and a nonzero rule
removes exactly one dimension of the torus (`rule_quotient`).

This page is that answer carried into a real system. A chain's degrees of freedom
are its modes of oscillation, and a state of motion is the vector of their
frequencies. A native contact is a rule: a relation the modes obey once it is
made -- a resonance, not a condition at an instant, because a relation holds along
a whole history exactly when the frequency vector obeys it (`flow_obeys_iff`).
Folding is the accumulation of resonances, each one locking modes together and
removing a dimension of the motion.

Module: [RuleRank](../lean/mathlib/Unification/CellBio/Folding/RuleRank.lean).

## The axiom: what a fold does

The author, 19 December 2026: applying category theory to folds in oscillatory
systems needs an axiomatic commitment about the effect a fold has, and a
low-dimensional model of the high-dimensional thing without one is a category
error. Everything below this section until now counted only half of a fold.

[FoldAxiom](../lean/mathlib/Unification/CellBio/Folding/FoldAxiom.lean) states the
commitment. A fold of `X` onto `Y` is a collapse `X → Y` together with a side
`X → Bool`, and the pair loses nothing. The collapse is the measurement; the side
is what the fold creates. Proved from that alone, with no clock anywhere:

| Theorem | Statement |
| --- | --- |
| `fibre_le_two`, `side_ne_of_identified` | A fold identifies at most two things, and they differ exactly by their side. |
| `side_not_of_base` | If the fold identifies anything, its side is not a function of the collapsed state: a distinction nothing downstream of the collapse could compute. |
| `side_of_base_iff` | The converse: a fold's side is a function of the collapsed state exactly when the collapse identifies nothing. No collapse, no information; information appears with the collapse. |
| `FoldsTo.exists_injective`, `FoldsTo.card_le` | `n` folds give an injection into the final state times `n` yes/no values; `card X ≤ 2ⁿ · card Z`. One fold, one bit: dimension used as logic. |
| `later_side_blind` | A later fold's side cannot tell apart the two leaves of an earlier fold. Order matters, and only a fold's own side reads inside it. |
| `hinge_eq_zero_iff`, `hinge_surjective`, `recover` | For an exact fold, a field on `X` splits into what the collapse keeps (the sum over leaves) and the **hinge**, the relative motion of the two leaves. The hinge vanishes iff the field is pulled back from `Y`, and every field on `Y` is some hinge. The hinge is the mode the fold adds. |
| `reflectAll_parity`, `even_of_order_preserving`, `odd_of_order_reversing` | On a chain index a fold is a reflection about its fold point. `k` folds compose to `i ↦ (−1)ᵏ i + t`, so a parallel pairing takes an even number of folds and an antiparallel one an odd number. |

How this sits with the rule count below. `RuleRank` counts the dimensions the
collapses remove; that half is still right. It never counted what each fold
creates: a side (a bit of logic) and a hinge (a new collective mode). A native
structure is a composition of folds in an order, not a list of contacts acting
as forces; the contact map records which things were identified.

The parity theorem is not an independent check: in three dimensions continuity
already forces the parity of direction reversals between two paired strands
(the crossover connection of parallel strands is two folds). It shows the axiom
agrees with the geometry.

## The dictionary

| Substrate | Chain |
| --- | --- |
| Mode | A mode of oscillation of the chain; its phase runs as `ω t` |
| Rule: a relation among modes | A contact: the resonance its modes obey once two residues touch |
| Fold: the relations in force | A partly folded state, as the subspace of rules it has locked |
| Registration | Making a contact |
| Dimension removed | A mode of motion locked |

## What is proved

**THEOREM** below means proved in Lean with no `sorry`, axioms only `propext`,
`Classical.choice`, `Quot.sound`. Every statement in `RuleRank` is unconditional;
the `CollapsePrice`, `WaitTime` and `FoldHeat` rows carry the hypotheses their own
modules name -- for the heat rows, that the block starts uniform, ends in a point
mass, and has size `a/δ`.

| Theorem | Statement |
| --- | --- |
| `flow_obeys_iff`, `flow_admissible_iff` | A rule holds along a whole history exactly when the frequency vector obeys it. Rules constrain the spectrum, not one configuration. |
| `cost_add_freedom` | What a fold has spent and what it has left add to the number of modes: `cost R + freedom R = m`. |
| `cost_insert_of_mem`, `admissible_insert_of_mem` | A contact already forced by the contacts in place costs no registration and changes no admissible configuration. |
| `cost_insert_of_notMem`, `admissible_insert_lt` | An independent contact removes exactly one dimension, and strictly shrinks the admissible set. |
| `ticks_add_cost`, `ticks_eq_cost` | Walk the contacts in any order, counting the steps that collapse something: the count is the rank of the whole set. **The price of a fold is a function of its contacts, not of its path.** |
| `loop_free_contact`, `cost_loop_le` | If the rules around a cycle sum to zero, one of them is already forced by the rest: closing a loop of `k + 1` contacts costs at most `k`. |
| `priceFunctor` | Folds ordered by what they force are a category; the price is a functor out of it. |
| `price_sup_of_disjoint` | Folds with no rule in common: their prices add. |
| `price_sup_add_price_inf` | In general the price is a valuation. What two folds share is paid once. |
| `price_mul`, `price_mono` (`CollapsePrice`) | A collapse merges distinguishable states, so its price is `log N`: merging independently merged sets adds, merging more costs more. For `N < 1` -- nothing left to merge -- `log N` is negative, and "price" is then a misnomer. |
| `modePrice_eq`, `modePrice_antitone` | Registering a mode of stiffness `k` to resolution `δ` costs `½ log(T/(k δ²))`. A softer mode costs more. |
| `totalPrice_eq` | A spectrum's price splits as `(m/2)·log(T/δ²) − ½ Σ log kᵢ`: a term that only counts modes, so is fixed by chain length, and a log-determinant. |
| `totalPrice_const` | Equal stiffnesses make the total a bare count times a unit price. That is the only case where counting suffices. |
| `logWait_eq` (`WaitTime`) | The waiting time splits into the price of the collapse and the rate at which attempts arrive, `sqrt v / σ`. (That the arriving waves come from the modes around the coordinate is a *reading* of this identity, not part of it: the statement is a log identity in three free reals, and the modal decomposition appears in no Lean statement.) |
| `waitTime_eq`, `waitTime_strictMono_sigma` | The spread enters **squared**: a floppy coordinate merges more states *and* its attempts are slower. |
| `waitTime_antitone_speed` | Faster waves register sooner. Amplitude and frequency pull opposite ways and neither alone sets the time. |
| `log_total_sub_log_sup_le_log_card` | A fold's time is the time of its **dearest single registration**, give or take `log` of how many there are. The bound is pinned to an *attained* maximum here; `log_total_sub_log_max_le_log_card` takes any upper bound and so alone says nothing about the dearest one. |
| `sup_le_total` | The other half of that bracket: the fold's time is at least its dearest single wait. |
| `JointPeriod.jointPeriod_ge` (borrowed) | `jointPeriod n` is the **lcm** of `1 … n` -- not the product of the periods, which it is strictly below unless they are pairwise coprime -- and the bound is `7 ≤ n → 2^n ≤ jointPeriod n` (Nair 1982). It is **false for `n = 1, 2, 3, 4` and `6`**. Asymptotically, adding clocks **multiplies** a wait. |
| Alignment law (borrowed, BioSystems R1 App. C.1) | `M` free rhythms lie within `η` of a reference for exactly `(η/π)^(M−1)` of the time, so a registration needing a dwell `D` waits at least `D (π/η)^(M−1)`. |
| `PhaseSlipPeriod` (borrowed) | With coupling `K` and detuning `Δω`, the slip period is `2π/√((Δω)² − 4K²)`; **below threshold the relative phase is stationary** and the relation simply locks. |
| `price_card_eq_shannonEntropy_uniform` (`FoldHeat`) | The price of a collapse **is** the Shannon entropy of what it merged, when the merged states are **equally likely**. Off the uniform case `shannonEntropy_le_log_card` runs the other way: the price is then an *upper* bound on the entropy. |
| `heat_ge_price`, `cycle_heat_ge_price` | So the second law charges it: registering a block of equally likely configurations down to one exports at least `k_B T ×` its price, and a register that must be cleared before it registers again pays that over the cycle (Bennett 1982). |
| `heat_ge_modePrice` | Pinning one mode of stiffness `k` to resolution `δ`, from a uniform block of `amplitude T k / δ` states, exports at least `k_B T × (1/2) log(T/(k δ²))`, the mode's thermal energy `T` being the bath's own `k_B T`. When `k δ² > T` -- a mode already inside the resolution -- that floor is **negative**, hence weaker than the second law's own `0 ≤ heat`; a negative floor is not a rebate. |
| `heat_ge_price_of_states` | The same floor in the form `CollapsePrice` states it, for a block whose size is an amplitude over a resolution. |
| `heat_ge_totalPrice` | **Given** a floor for each mode, the floors add: the spectrum's total floor is `k_B T ×` the total price. |
| `heat_ge_totalPrice_of_registrations` | And the per-mode floors need not be given. With one actual registration per mode -- a uniform block of that mode's states taken to one, in the same bath -- each floor *is* `heat_ge_modePrice`, so the total law follows from `second_law` alone. What stays assumed is that a fold is that. |
| `states_amplitude_of_stiffness` | The block the heat rows ask for exists: a mode of stiffness `T/(δn)²` resolves into exactly `n` of them. So those rows are not vacuous. |
| `price_one_heat_floor_zero` | A contact the others already force has a heat floor of zero: `cost_insert_of_mem` read as a heat. |
| `locks_iff` (`PhaseLock`) | A relation has a stationary relative phase **exactly** when its detuning is within twice its coupling, `\|Δω\| ≤ 2K`. Below that it locks; above it the phase slips for ever. |
| `exists_followsAdler_no_turn` | Locked, there is a trajectory of the phase equation that never completes a turn: the two modes make **no registrations of each other at all**. |
| `detuning_eq_zero_of_mem_span` | Once a set of relations is locked, every relation in their integer span has detuning **exactly zero**. |
| `implied_locks_without_coupling` | So an implied contact locks at **zero coupling**: it needs no interaction to hold and cannot slip. `cost_insert_of_mem` as a fact about the motion, not about a rank. |
| `slipPeriod_strictAnti_of_gt` | Above threshold the slip period falls strictly as the detuning grows, so the slowest slipping relation is the one **nearest its threshold**, not the one furthest from it. |
| `slipPeriod_diverges_at_threshold` (borrowed from `PhaseSlipPeriod`) | And the time between a relation's registrations diverges as it is driven down to its threshold. |

## Why the category, and not just the number

The reason to make the folds a category rather than a list of states is that it
says which questions have answers. An arrow is "forces at least as much"; a
functor out of that order is any quantity that cannot go down as more is forced
and that depends on the fold, not on how the fold was reached. `priceFunctor`
says the registered price is such a quantity. Be clear about how much that is:
in a preorder every diagram commutes, so the functor's whole content is
monotonicity, and the work is done elsewhere. It is worth writing down because it
fixes the shape -- what the objects are, what an arrow is, what a quantity on
folds must satisfy to be well defined -- and because the join laws below are
statements about that shape rather than about any one pathway.

`ticks_eq_cost` is the same fact
from the other side, in the form a pathway cares about: two folding routes
through the same contacts register the same number of collapses, even when they
make the contacts in different orders and even when one route makes a contact the
other never has to.

`price_sup_add_price_inf` is what the functor does to joins, and it is where
cooperativity lives. Two sub-folds that share rules cost less together than
apart, by exactly the rank of what they share. A cooperative unit is not a set of
contacts that happen to form together; it is a set of contacts whose rules are
dependent, so that the first few force the rest for free.

## The dynamics under the count: locking

Everything above is a count or a price; nothing in it moves. The dynamics was put
to data once, as free rhythms *waiting* to align ([FOLD_DEPTH.md](FOLD_DEPTH.md),
seventh attempt), and it failed on magnitude four times out of four in the same
direction: a protein pays about a fifth of a free rhythm's cost per clock. The
measurement says folding is not alignment waited for. It is **locking**.

[PhaseLock](../lean/mathlib/Unification/CellBio/Folding/PhaseLock.lean) states that
side. A rule's own phase runs at its **detuning** `Δω(r) = Σ rᵢ ωᵢ`, linear in the
rule; the contact couples the modes it joins with strength `K`; the relative phase
obeys Adler's equation. The repository already had the slipping side
(`PhaseSlipPeriod`); the locked side was proved nowhere, and it is the side the
measurement points at.

Two things come out that the rank picture could not say.

**An implied contact needs no interaction.** After a set of locks the remaining
motion annihilates each locked rule, so every rule in their integer span has
detuning exactly zero and locks at `K = 0`. `cost_insert_of_mem` stops being a
convention about what to count and becomes a fact about the motion: a forced
contact cannot slip, whatever the chemistry does or does not supply.

**The rate-limiting relation is the marginal one.** `slipPeriod_strictAnti_of_gt`
puts the longest wait at the *smallest* positive margin `|Δω| − 2K`, and the wait
diverges as the margin goes to zero. Combined with `WaitTime`'s bracket -- a fold's
time is its dearest single registration, give or take `log` of how many there are
-- the fold's clock is set by the one relation sitting just above its threshold,
not by the whole spectrum. That was measured, and it failed: at the only coupling the model supplies, almost
every relation of almost every chain is already locked, so the slip period supplies
no waiting at all and no rate variation. The run, its three predictions and the
coupling scan are in [FOLD_DEPTH.md](FOLD_DEPTH.md), eighth attempt.

**Where the boundary sits.** Premise 5 of [ONTOLOGY.md](ONTOLOGY.md) asks where
classical determinism in the record gives way to reversible high-dimensional
change. For a chain this threshold answers it relation by relation: below it the
pair keeps no count of itself and is reversible and unregistered; above it each
slip is a registration. The locking threshold is the registration bandwidth, made
of the chain's own couplings.

What is **not** claimed: that the chain's modes obey Adler's equation. That is the
standard reduction of a coupled pair, stated here and not derived, exactly as the
rules themselves are given. And no rate is predicted: the margin was measured along the walk
over 116 chains and predicts nothing that long-range order does not already carry
([FOLD_DEPTH.md](FOLD_DEPTH.md), eighth attempt).

## Readings

Each item is an interpretation of the theorems, not a theorem.

- **READING.** Contact count is the wrong unit for the cost of folding. The
  right one is the rank of the contact set's rules. Two proteins with the same
  number of native contacts pay different prices if their contacts carry
  different numbers of independent relations.
- **READING.** A loop closes for free. The last contact of a cycle is implied by
  the others (`loop_free_contact`), so it registers nothing: no collapse, no
  Landauer cost. This is the shape behind contact order -- a long-range contact
  is expensive when it is independent, and free when the loop it closes is
  already determined.
- **READING.** Counting independent constraints against degrees of freedom is
  what rigidity theory already does for proteins -- Maxwell counting, rigidity
  percolation, the pebble game -- where a contact beyond the rank is called
  redundant. What is added here is the price: a redundant constraint does not
  merely fail to stiffen anything, it registers nothing, and the registered total
  is path-independent. Whether the two counts agree on real structures is to be
  checked against that literature, not assumed.
- **READING.** `cost_insert_of_mem` is `RegistrationCore.tick_iff_collapse` for
  contacts. A step advances a count exactly when it is not injective, and an
  implied contact is injective on the admissible set.

## What is not claimed

- That a contact is linear in the dihedral angles. The rules here are given, not
  derived from a force field. The theorems are about whatever rules a model
  supplies; the linear form is the first case, not the general one.
- That real native contacts are dependent. That is a measurement. The point of
  stating the law is that the measurement is now worth making: for a solved
  structure, the gap between the contact count and the rank of the contact rules
  is a number nobody has had a reason to compute.
- Any rate from `RuleRank` alone. This file says how many registrations there
  are; `CollapsePrice` says what each costs, and `WaitTime` says what pays for
  one and so how long it waits. That last step assumes the arriving amplitudes
  are thermal and the attempts are harmonic level crossings: both are the
  standard readings, stated rather than derived.

## Measured

[FOLD_DEPTH.md](FOLD_DEPTH.md) takes this model to 70 two-state folders with
measured rates. The headline: the *total* price saturates and predicts nothing
(r = −0.22, no better than length), but the number of registrations that must be
made **in sequence** predicts folding rate at r = −0.73, beating relative contact
order and tying the best existing structural predictor. Dropping the implied
contacts -- the part that comes from this ontology and not from topology -- is
what makes it work: without that filter the same count gives R² 0.38 instead of
0.53.

These were run again after a fault in the join to the published rates, which had
counted one chain twice and four measurements under two chains each. Before, they
read 78 folders, −0.72, 0.37 and 0.52. The tie now holds on chains held out at random
too, where depth used to come second.

## The heat law

[FoldHeat.lean](../lean/mathlib/Unification/CellBio/Folding/FoldHeat.lean) joins
this file's price to `Unification.Landauer`. The join is an identification, not a
new assumption: a collapse's price is the Shannon entropy of what it merged, and
`Landauer` already charges `k_B T` times an entropy from the second law alone. So
given a floor for each mode the floors add, and a fold of total price `P` cannot
then be made for less than `k_B T P` of exported heat; a fold that forces no new
relation has a floor of zero, which is not the same as being free -- `0 ≤ heat` is
all that is left of the charge.

The per-mode floors need not be assumed. `heat_ge_totalPrice_of_registrations`
takes instead one *registration* per mode -- a process in the same bath carrying a
uniform block of that mode's states down to one -- and derives each floor from
`heat_ge_modePrice`, so the total law rests on `second_law` and nothing else. The
modelling has not gone away; it has moved into hypotheses one can read: that a fold
is one erasure per mode, from a uniform block, in one bath. And the blocks those
hypotheses ask for exist -- `states_amplitude_of_stiffness` exhibits a stiffness
for every block size -- so the statements are not vacuous.

That is the cell-biology leg of the one heat law in the BioSystems draft's
Appendix D. The draft applies a `k_B T ×` (an entropy) floor to a dephasing
history and to a horizon patch; a protein closing its native contacts is the
third case, and it is the one where the right-hand side is *computed* chain by
chain ([FOLD_DEPTH.md](FOLD_DEPTH.md)) and its one free scale calibrated against a
measured entropy. The entropy is `log N` per collapse, not `ln 2`: a varying
price is the whole difference from a unit-price model. Nothing is added to the physics: the only
physical field in play is `Landauer.ThermodynamicProcess.second_law`, which the
repository already carried.

What this does **not** do: attain the floor (the second law gives an inequality),
cover non-uniform blocks (the floors here are the uniform ones, where counting
states and measuring entropy agree -- `shannonEntropy_le_log_card` is the general
statement), or time a fold. Timing is `WaitTime`, and it does not work yet.

## Next

1. **Measure the gap.** For a set of solved structures, build the contact rule
   set in a stated linearisation and compute rank against contact count. Check
   first whether a rigidity-theory implementation already computes this number
   under another name; if it does, the work is to attach the price to it rather
   than to recompute it. The
   prediction to test is that the gap tracks cooperativity, and that two-state
   folders have a larger gap than multi-state ones at equal contact count.
2. **Rules from the substrate.** `OscillatorLogic.rule_quotient` is this file's
   `cost_insert_of_notMem` over ℤ on the torus. Stating both from one definition
   needs the integer lattice version here, where a rule can remove a dimension or
   only a component. The honest form of this file over ℤ is open.
3. **Non-linear rules.** A contact is really a constraint surface, not a
   hyperplane. The rank of a set of constraints becomes the codimension of their
   intersection, and `cost_insert_of_mem` becomes a statement about a constraint
   implied by the others near a point. Whether the path-independence of
   `ticks_eq_cost` survives that is the first thing to check, and the first place
   it could fail.
4. **Join to the order question.** [BIOLOGY.md](BIOLOGY.md) asks what order of
   sequence statistic a contact hides from (`ContactOrder`). A rule's order and a
   statistic's order are different numbers about the same contact. Relating them
   would say which contacts a pairwise method misses *and* which of those are
   free.
