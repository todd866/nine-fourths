# Folding time as registrations, counted and then priced

[FOLD_RULES.md](FOLD_RULES.md) says what a fold costs: the rank of its rule set,
and -- once a collapse is priced by the states it merges -- the price of each
registration in it. This page takes both to measured folding rates.

Eight models were tried in order, each less of a shortcut than the last. One
survives a held-out test. The rest are kept below as a table of what failed and
the number that killed it, so that none of them is tried a ninth time; the full
working for each is in this file's history (at commit `725783fc` and earlier).

Tools: [rulerank.py](../tools/folding/rulerank.py) builds the rules from a
structure; [compare.py](../tools/folding/compare.py) puts them against published
rates; [pricedecomp.py](../tools/folding/pricedecomp.py) runs the resolution
tests. Our measurements are in [docs/data/folding_depth.csv](data/folding_depth.csv).

## What stands

**Held out at random, 400 splits of 70 two-state chains, a third held out each time:**

| model | mean R² | sd | worst |
|---|---|---|---|
| contact order alone | 0.281 | 0.187 | −0.512 |
| **long-range order alone** | **0.451** | 0.134 | −0.043 |
| log depth alone | 0.449 | 0.146 | −0.215 |
| long-range order + log depth | 0.468 | 0.136 | −0.101 |
| **long-range order + path price per registration** | **0.497** | **0.117** | −0.075 |

Long-range order and the price per registration are the best pair tried, and the
price's gain over long-range order alone is about 0.046 of R², with the sign the
derivation requires and a coefficient that was not chosen. **Depth ties long-range
order** (0.449 against 0.451): a quantity derived from the rule rank predicts the
rate as well as the standard structural predictor, which is the clearest thing on
this page.

**Two qualifications, established here and not to be dropped when this is quoted.**

1. *At the resolution where the price predicts, it is not acting as a price.* If
   `δ` is small enough that every registration is charged, then exactly
   `price / registration = ½ · mean log compliance − log δ`. At `δ = 0.4 Å` the fit
   gives slope 0.5000 against the predicted 0.5, intercept 0.9163 against the
   predicted `−log 0.4 = 0.9163`, correlation 1.000000. So the quantity that
   improved the prediction carries no information about resolution, thresholding or
   collapse pricing: its content is how compliant the contact set is, in the log.
   Held out, `long-range order + price at 0.4 Å` and `long-range order + mean log
   compliance` score the same to three decimals.
2. *Held out by structural class the gain is not distinguishable from zero.* Fitting
   on all classes but one and testing on the one held out, the price gains on α and
   on β and loses about as much on α+β (0.296 to 0.116). Random splits mix the
   classes, so part of the random-split gain was a within-class gain.

So: long-range order and the clock count predict folding rate out of sample, and the
log-compliance of the contact set helps on random splits. What does **not** stand is
that a quantity derived as a *collapse price* earns its place by that derivation.

## The price is a heat, and that part needs no rate

[`FoldHeat.lean`](../lean/mathlib/Unification/CellBio/Folding/FoldHeat.lean) ties the
price to `Unification.Landauer`: the price of a collapse **is** the Shannon entropy
of what it merged (`price_card_eq_shannonEntropy_uniform`), and the second law
already charges `k_B T` times an entropy. So, given a floor for each mode, a fold of
total price `P` exports at least `k_B T P`; a register cleared before it registers
again pays that over the cycle; and a contact the others already force has a floor of
zero, which is not the same as free, since `0 ≤ heat` is what remains. The only
physical law in play is `Landauer.ThermodynamicProcess.second_law`.

That makes the right-hand side checkable, because the entropy a chain loses on
folding has been measured. A registration is charged only when its compliance still
exceeds `δ²`, so the walk's price at resolution `δ` is
`Σ over {cᵢ > δ²} of ½ log(cᵢ / δ²)`, and one run fixes the price at every
resolution. **Calibrated against measured conformational entropy the resolution comes
out at about 1.0 Å.**

**The two legs want different resolutions and that is unresolved.** The predictive
gain needs `δ ≤ 0.6 Å`; the entropy match needs `δ ≈ 1.0 Å`. Each stands where it
stands. The combined reading -- one quantity that both prices the heat and predicts
the rate -- does not. The heat result never used a rate and is untouched by the
rate findings above; the two are no longer one story.

## What was tried and failed

| | model | what killed it |
|---|---|---|
| 1 | the count of registrations: the rank of the contact rules | −0.220 against `ln kf`; a unit-price count can only ever predict length |
| 2 | the same count weighted by compliance on the native slow modes (`slow_half`) | −0.173 raw, −0.046 after long-range order. The network was built on the **native** structure, so the slow motions it finds are the ones the native contacts have already killed: it asks a question whose answer is built in |
| 3 | fold it, recomputing the spectrum as each contact registers | does not run. A bare backbone of `n` residues has exactly `3n − (n−1)` zero modes (197 for 98 residues, 303 for 151, both measured), and every spring removes exactly one degree of freedom, so there is no softest live mode to choose |
| 4 | a price per registration, derived from the states a collapse merges | the derived sign came out wrong on the native spectrum |
| 5 | the price paid along the fold's own path | **survives**: see above, with both qualifications |
| 6 | the waiting time for the registration to be paid for | predicted `wait_max` to beat `wait_mean`; measured \|r\| 0.350 against 0.713. Predicted `wait_total` to beat the price and depth held out; measured **−0.099**, worse than the tested chains' own mean. The parameter-free slope came out 0.953 ± 0.806 against a predicted 1, which is not refuted and is not evidence either: `ln kf` spans 15.4 nats across these chains and the waiting time spans 3.3, so a slope of 1 cannot produce the rates whatever its sign |
| 7 | the alignment law borrowed from the BioSystems draft, `(η/π)^(M−1)` | magnitude failed in the same direction four times out of four: a protein pays about a fifth of a free rhythm's cost per clock. Not machine-checked here, and `JointPeriod`'s bound `2^n ≤ jointPeriod n` holds only for `n ≥ 7` -- five of its first six cases are false |
| 8 | the threshold margin: a coupled registration locks rather than waits ([`PhaseLock`](../lean/mathlib/Unification/CellBio/Folding/PhaseLock.lean)) | the wait is undefined for all but 4 of 70 chains, because 74 of 78 two-state chains lock every relation. The log mean detuning is −0.63 raw, −0.094 after the two controls, and held out adds nothing (0.454 against 0.451). In the containment form, 12 of 38 implied-to-tolerance contacts do not lock |

Attempt 8's own definition was corrected before the run and not by fitting: the
margin was first registered with `Δω = 1/√(gᵀH⁻¹g)`, which sends an implied
contact to *infinite* detuning where `implied_locks_without_coupling` proves it is
exactly zero. It was replaced by the spread of rates across the contact's support
before any rate was looked at.

## The data, and one join corrected

Rates are the compilation of Censoni and Martinez (2018); structures come from the
PDB. The published table is keyed by PDB id and chain, and an earlier version of
`compare.py` let a later row overwrite an earlier one. **1HRC A is listed twice**,
as multi-state at `ln kf` 8.5 and as two-state at 8.0; it came through once at 8.0
and sat on both sides of 180 of the 400 random splits. The join now leaves out, with
a printed reason, every chain the table is not clear about: 1HRC A, 1RA9 A (no rate),
and four pairs given one measurement between them (1BF4/1BNZ, 1EAL/2EAL, 1O6X/1PBA,
1POH/2HPR). **78 two-state rows become 70 chains**, a random split keeps chains
sharing a protein name on one side, and rows with no class label are on neither side
of a class split -- four of those five are all-helix, and the old class test fitted on
them while α was held out.

Correcting it moved every held-out number down and left the shape: long-range order
0.478 to 0.451, with the price 0.512 to 0.497, the gain still about 0.05. Held out by
class the α+β loss sharpened. Three figures that had been quoted over every chain as
if two-state are corrected with it.

## Where it could still be wrong

- **One dataset.** The held-out tests above are splits of the same 70 chains, not
  a second compilation. They tell apart overfitting from signal; they do not tell
  whether either survives a different set of proteins or a different laboratory's
  rates.
- **Six of the 70 rows look wrong in the published table, and are still used.** Three
  rates belong to part of the chain measured here. The table's own fragment columns give
  1PIN A's to 34 residues and 1U5P A's to 110, where our rows are the whole chains
  (153 and 211), and 1FMK A's comes from a paper on the src SH3 domain, where our row
  is a 437-residue kinase. The published contact orders of 1LMB 3 (1.0) and 1URN A
  (2.8), both solved bound to nucleic acid, are far below what their contacts give.
  Without those five the baseline is stronger, published contact order reaching
  −0.669 and 0.346 held out; depth and long-range order stay level (0.467 and 0.464);
  and the price's gain falls from 0.05 to 0.03. The sixth is 1E41 A, whose published
  length is 12 for a structure of 104 residues. It enters only through chain length,
  so it moves the many-term rivals and none of the one- and two-term models.
- **Contact definitions differ.** Relative contact order recomputed here
  correlates at −0.425 where the published column gives −0.619, so our contact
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
- **Prior art on redundancy, now read.** Censoni and Martinez, *Prediction of
  kinetics of protein folding with non-redundant contact information*,
  Bioinformatics 34(23):4034-4038 (2018), is the source of the rate table used
  here, and it makes a neighbouring claim. Their quantity is not a rank: it is
  the mean information content of a residue pair against a self-avoiding-walk
  null distribution of the Cα-Cα distance at that sequence separation. Their
  redundancy is a sequence rule -- pairs `(i,j)` and `(m,n)` are redundant when
  `|i−m| + |j−n| ≤ 8` -- applied by sorting on information and discarding any
  pair redundant with a more informative one. On 95 proteins they report Pearson
  correlations against `−ln kf` of 0.64 for contact order, 0.69 for their measure
  on all contacts and 0.68 after pruning to 4.1% of contacts, with overlapping
  confidence intervals, and they do hold out (66 train / 29 test, five repeats,
  about 10% drop).

  What that settles for this page: **nothing in their work uses normal modes, an
  elastic network, stiffness, compliance, a Jacobian or matrix rank.** Their
  pruning says most contacts are near-duplicates in index space; the filter here
  says most are linearly dependent on the rest, which is a different statement
  and is the one `cost_insert_of_mem` is about. Their result does show that a
  heavily pruned contact set predicts as well as the full one, which is
  independent support for the premise that the informative part of a contact map
  is small -- arrived at without this ontology. Their held-out test is also a
  standard this page has not yet met.
- **Prior art on the compliance itself, now read.** A log of an inverse-Hessian
  quantity is already an established folding-rate predictor, and this page did not
  cite it. Micheletti, Lattanzi and Maritan, *Elastic properties of proteins:
  insight on the folding process and evolutionary selection of native structures*
  ([arXiv:cond-mat/0204400](https://arxiv.org/abs/cond-mat/0204400)), build a
  harmonic Hamiltonian over Cα contacts at a 7.5 Å cutoff and correlate **the
  logarithm of the slowest relaxation time** `log λ₀ = −log ω₀` with experimental
  folding rates, reporting `r = 0.73` on about 26 to 30 two-state folders, with the
  null probability `2 × 10⁻⁴`. Two caveats they state: the temperature at which the
  correlation peaks was chosen at that peak, so the figure is an in-sample maximum,
  and no held-out test is reported. Also relevant, though it does not touch rates:
  Zhang et al., *Unifying constraints linking protein folding and native dynamics
  decoded from AlphaFold*
  ([bioRxiv 2026.01.08.698426](https://www.biorxiv.org/content/10.64898/2026.01.08.698426v1)),
  which uses `S = log det C` over the eight lowest nonzero modes of an 8 Å Cα
  network and correlates it with contact order and with melting temperature, not
  with `ln kf`.

  What that settles for this page: **the family is not new.** "A log of something
  built from `H⁻¹` predicts folding rate" is 2002 work, at a correlation comparable
  to what is reported here, and the deflation above makes this page's own quantity a
  member of that family rather than a consequence of a collapse price. What is not
  in either paper, as far as these readings go, is the **per-contact** form -- a mean
  over native contacts of `log(gᶜᵀ H⁻¹ gᶜ)`, the compliance along each contact's own
  direction, accumulated along a registration order -- as against a global
  relaxation time or a global log-determinant over modes. That difference is the
  only part of the quantity here that is candidate-new, it is a difference of form
  rather than of mechanism, and on the evidence above a gain across structural
  classes is not established. Neither paper's supplementary material was read, so this
  is not a settled novelty claim in either direction.

## Next

1. **A second compilation of rates.** The held-out tests are splits of one set of 70
   chains. Everything above is one dataset, and that is the first thing to fix.
2. **The same contacts as the baseline.** Recompute depth on the contact definition
   that reproduces the published contact order, so the comparison is like for like.
3. **Where depth and long-range order disagree.** They agree on average; the chains
   where they differ are where the registration picture says something long-range
   order cannot. Those chains are the experiment.
4. **Φ-values.** Depth says which contacts register early; Φ-value analysis measures
   which contacts form in the transition state. That is a per-residue test, and much
   sharper than a rate correlation.

Not next: a ninth model fitted to these 70 chains. The table above is what that
produces.
