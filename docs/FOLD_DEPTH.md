# Folding time as a count of registrations: the first measurement

[FOLD_RULES.md](FOLD_RULES.md) says what a fold costs: the rank of its rule set.
This page takes that model to measured folding rates, states what it predicts
before looking, and reports what came back -- including the comparison it does
not win.

Tools: [rulerank.py](../tools/folding/rulerank.py) builds the rules from a
structure; [compare.py](../tools/folding/compare.py) puts them against published
rates. Our measurements of the structures are in
[docs/data/folding_depth.csv](data/folding_depth.csv).

## The quantity the ontology picks out

Time is the count of registrations. A fold's total count is its rank -- and that
saturates. A folded protein's contacts take away every rotatable mode, so `rank`
is within a few of `modes` for every chain measured here, which makes it a
function of length and nothing else. The total is not the interesting number.

What the ontology says next is that registrations are not free to happen at
once. Two contacts whose rules share a mode cannot register simultaneously;
contacts with disjoint supports can. A contact's support is an interval along
the chain, so:

> **depth** = the largest number of *independent* contacts whose intervals all
> cover one bond.

That is how many registrations the fold must make **in sequence**, whatever else
happens in parallel. The independence filter is the part that belongs to this
ontology and to nothing else: a contact the others already force registers
nothing (`cost_insert_of_mem`), so it is dropped before the counting.

## What was predicted, before the comparison was run

Written down with four structures seen and no rate looked at:

1. `ln kf` falls with depth, for two-state folders.
2. Depth carries information relative contact order does not.
3. `rank` alone predicts little beyond chain length, because it saturates.

And the conditions for being wrong: if 1 fails the registration reading of
folding time is wrong as stated; if 1 holds and 2 fails, depth is a repackaging
of contact order and earns nothing; if 3 fails the saturation argument is wrong
and the model needs rebuilding rather than tuning.

## The data

126 chains with measured folding rates, compiled from the literature by Censoni
and Martínez and published with their 2018 paper
([doi:10.1093/bioinformatics/bty478](https://doi.org/10.1093/bioinformatics/bty478),
data at [github.com/luciano-censoni/sarw-lnkf](https://github.com/luciano-censoni/sarw-lnkf)).
117 chains parsed; 78 of them are marked two-state. Their table supplies the
rates, the published contact order and the two-state labels; everything else
here is measured from the structure by `rulerank.py`, at a 6 Å heavy-atom cutoff
with a least separation of 3. Their file is not copied into this repository:
`compare.py` joins the two at the moment of use.

## What came back

Correlation with `ln kf`, two-state folders, n = 78. Pearson first, Spearman
second.

| Quantity | r | ρ |
| --- | --- | --- |
| **log depth** | **−0.721** | **−0.713** |
| long-range order (contacts past 12 residues, over length) | −0.725 | −0.748 |
| depth | −0.681 | −0.713 |
| relative contact order (as published) | −0.603 | −0.637 |
| absolute contact order, recomputed here | −0.623 | −0.667 |
| log depth, **without** the independence filter | −0.611 | −0.613 |
| rank: the total registrations | −0.216 | −0.377 |
| chain length | −0.210 | −0.393 |

Fits, same set, R²: log depth 0.520, long-range order 0.525, contact order
0.364, log absolute contact order 0.276, every rival together 0.535, every rival
with log depth 0.577.

Partial correlations with `ln kf`, each controlling for the other:

| | r | ρ |
| --- | --- | --- |
| log depth, controlling for contact order | −0.514 | −0.482 |
| contact order, controlling for log depth | −0.155 | −0.187 |
| log depth, controlling for absolute contact order | −0.586 | −0.549 |
| log depth, controlling for long-range order | −0.295 | −0.190 |
| long-range order, controlling for log depth | −0.310 | −0.299 |
| log depth, controlling for its own no-filter version | −0.505 | −0.467 |
| no-filter depth, controlling for log depth | −0.163 | −0.103 |
| chain length, controlling for log depth | +0.055 | +0.047 |

### Reading the table

**Prediction 1 holds.** Folding rate falls with depth, r = −0.72 on 78 two-state
folders.

**Prediction 3 holds.** The total count of registrations predicts almost nothing
(−0.22), no better than length. The ontology's quantity is the ordering of the
registrations, not how many there are.

**Prediction 2 holds against contact order and fails against long-range order.**
Depth beats relative contact order (R² 0.520 against 0.364) and absolute contact
order (0.276), and once depth is in, contact order has almost nothing left
(−0.155). But long-range order -- the count of contacts reaching past twelve
residues, over length -- does exactly as well as depth (0.525 against 0.520), and
the two split the difference when controlled against each other (−0.31 and
−0.30). Depth adds about 0.04 of R² over every rival together. **On this dataset
depth is not a better predictor than the best existing one.**

**The independence filter is what makes depth work.** This is the one part of
the model that comes from the ontology rather than from topology, and it is
doing the work: counting overlaps without dropping the implied contacts gives
R² 0.373 instead of 0.520, and once the filtered depth is in, the unfiltered one
retains −0.16. A contact the others already force really does behave as though
it costs nothing.

## What this is and is not

It is: a quantity derived from the ontology, stated in advance, that predicts
measured folding rates about as well as the best structural predictor in the
literature, and better than the one most often used -- with the ontology's own
ingredient, not the topology, carrying the difference.

It is not a new best predictor, and this page does not claim one. The fair
summary is that the registration picture **explains** why long-range contacts
govern folding rate: a long-range contact's rule covers many modes, so it forces
other registrations to wait. Long-range order counts those contacts; depth
counts the ones that actually register. That the two agree to within 0.005 of R²
is the result -- not a victory over them.

## Where it could still be wrong

- **One dataset, no held-out test.** Nothing here is cross-validated, and the
  comparisons were run on the same 78 chains that suggested them.
- **Contact definitions differ.** Relative contact order recomputed here
  correlates at −0.435 where the published column gives −0.603, so our contact
  set is not theirs. Depth is computed from our weaker contacts, which makes the
  comparison conservative, but it is still not like for like.
- **The basis is a choice.** Contacts are tested for independence in order of
  increasing reach -- the order a chain can make them in. A different order
  gives a different basis and could give a different depth. `ticks_eq_cost` says
  the *total* is order-independent; depth is not, and nothing proved here says
  which order a protein uses.
- **The linearisation is a choice.** Rules are the contact Jacobian at the
  native structure. A contact is really a constraint surface.
- **Rates are not all measured alike.** Temperature and pH vary across the
  compilation, and no correction was applied here.
- **Prior art on redundancy.** Censoni and Martínez already argue that most
  contacts carry no new information and that a few percent of them suffice.
  Their redundancy is nearness in index space (`|i−m| + |j−n| ≤ 8`); the
  redundancy here is linear dependence of the constraint rows. The claims are
  close enough that any further work must read that paper properly, which has
  not been done.

## Next

1. **Hold out.** Fit on half, test on half; repeat with the split by structural
   class. Until that is done the numbers above are descriptions, not
   predictions.
2. **Same contacts as the baseline.** Recompute depth on the contact definition
   that reproduces the published contact order, so the comparison is like for
   like.
3. **Where depth and long-range order disagree.** They agree on average; the
   chains where they differ are where the registration picture says something
   long-range order cannot. Those chains are the experiment.
4. **Φ-values.** Depth says which contacts register early. Φ-value analysis
   measures which contacts are formed in the transition state. That is a
   per-residue test, and much sharper than a rate correlation.
