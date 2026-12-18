# Coding high-dimensional structure: folding as a rule set

What does it mean for a physical system to *hold* a high-dimensional structure?
[ONTOLOGY.md](ONTOLOGY.md) puts the question first: "for an oscillatory system
the first question is how logic is encoded in oscillatory modes: how dimensions
are used as logical rules". `Unification.OscillatorLogic` answers it for the
substrate -- a rule is an integer relation among phases, and a nonzero rule
removes exactly one dimension of the torus (`rule_quotient`).

This page is that answer carried into a real system. A protein is a chain of
rotatable bonds, so its conformations are a torus of phases, one coordinate per
bond. A native contact is a rule. Folding is the sequence of registrations that
impose the rules.

Module: [RuleRank](../lean/mathlib/Unification/CellBio/Folding/RuleRank.lean).

## The dictionary

| Substrate | Chain |
| --- | --- |
| Mode | Rotatable bond; its phase is the dihedral angle |
| Rule: a relation among phases | A contact: the relation the bond angles satisfy when two residues touch |
| Fold: the relations in force | A partly folded state, as the subspace of rules it has fixed |
| Registration | Making a contact |
| Dimension removed | Conformational freedom lost |

## What is proved

**THEOREM** below means proved in Lean with no `sorry`, axioms only `propext`,
`Classical.choice`, `Quot.sound`. Every statement in the module is unconditional.

| Theorem | Statement |
| --- | --- |
| `cost_add_freedom` | What a fold has spent and what it has left add to the number of modes: `cost R + freedom R = m`. |
| `cost_insert_of_mem`, `admissible_insert_of_mem` | A contact already forced by the contacts in place costs no registration and changes no admissible configuration. |
| `cost_insert_of_notMem`, `admissible_insert_lt` | An independent contact removes exactly one dimension, and strictly shrinks the admissible set. |
| `ticks_add_cost`, `ticks_eq_cost` | Walk the contacts in any order, counting the steps that collapse something: the count is the rank of the whole set. **The price of a fold is a function of its contacts, not of its path.** |
| `loop_free_contact`, `cost_loop_le` | If the rules around a cycle sum to zero, one of them is already forced by the rest: closing a loop of `k + 1` contacts costs at most `k`. |
| `priceFunctor` | Folds ordered by what they force are a category; the price is a functor out of it. |
| `price_sup_of_disjoint` | Folds with no rule in common: their prices add. |
| `price_sup_add_price_inf` | In general the price is a valuation. What two folds share is paid once. |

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
- Any rate. Nothing here says how fast a registration happens, only how many
  there are.

## Next

1. **Measure the gap.** For a set of solved structures, build the contact rule
   set in a stated linearisation and compute rank against contact count. The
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
