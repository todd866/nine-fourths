# Cell biology

Import [Unification.CellBio](../lean/mathlib/Unification/CellBio.lean) for the
whole section, or follow a link below for a narrower dependency. Each constraint
applies to models satisfying the hypotheses in that file.

| Layer | Existing modules | What follows | Next question |
| --- | --- | --- | --- |
| [Fungal partner choice](FUNGI.md#when-communication-groups-matter) | [Assortment](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean) | Under a two-route sampling law, the excess probability of two focal founders equals the within-group sampling probability times variance between groups. | How closely does communication predict realised pairing? |
| [Nuclear clock exchange](FUNGAL_ONTOLOGY.md#what-can-a-pooled-protein-trace-reveal) | [ClockExchange](../lean/mathlib/Unification/CellBio/Fungi/ClockExchange.lean) | A pooled measurement predicts its successor for every allocation exactly when both compartments retain the same fraction. | Can differences in retention reveal otherwise hidden exchange? |
| [Fungal individuality](FUNGAL_ONTOLOGY.md) | [ReproductiveUnit](../lean/mathlib/Unification/CellBio/Fungi/ReproductiveUnit.lean) | Source groups and sampled pairs give identical total output but can predict opposite lineage changes. | At which level does output depend on composition? |
| [Fungal drift](FUNGI.md#how-often-can-drift-reverse-the-ranks) | [NeutralDrift](../lean/mathlib/Unification/CellBio/Fungi/NeutralDrift.lean) | Remaining within-line variation bounds the discrepancy between a large reversal probability and a cross moment. | What determines the effective number of independent descendants? |
| [Shared environments](FUNGI.md#can-a-changing-environment-explain-the-reversals) | [SharedSchedule](../lean/mathlib/Unification/CellBio/Fungi/SharedSchedule.lean) | Across a shared schedule of paired selection and switching, every pair of lines has the same rank orientation. | How much variation comes from drift or different encounters? |
| [Fungal rank reversals](FUNGI.md#can-one-frequency-forecast-cover-every-line) | [RankReversal](../lean/mathlib/Unification/CellBio/Fungi/RankReversal.lean) | Shared paired-founder dynamics preserve rank. Two published lines reverse order even allowing errors below 14.5 percentage points at both times. | Which differences between lines account for the reversal? |
| [Snowflake yeast](FUNGI.md#when-do-more-fragments-compensate-for-a-delay) | [ClusterRenewal](../lean/mathlib/Unification/CellBio/Fungi/ClusterRenewal.lean) | After a uniform one-step delay, the viable recruitment multiplier must exceed the old growth factor to improve growth. | How do fragment size and age affect recruitment? |
| [Mycelial transport](FUNGI.md#which-way-does-the-cargo-move) | [NetFlow](../lean/mathlib/Unification/CellBio/Fungi/NetFlow.lean) | Pooling bins can create apparent counterflow. Sharp load bounds decide when crossing counts certify net transport direction. | Are particle loads known separately in each direction? |
| [Tracked yeast cohorts](FUNGI.md#how-much-can-changing-membership-explain) | [TrackTurnover](../lean/mathlib/Unification/CellBio/Fungi/TrackTurnover.lean), [PhaseWitness](../lean/mathlib/Unification/CellBio/Fungi/PhaseWitness.lean) | Track overlap bounds the coherence loss explainable by membership changes. Equal harmonic magnitudes can give different slopes at fixed membership. | How reliable is label continuity when a cell disappears from the record? |
| [Yeast phase forecasts](FUNGI.md#can-the-second-harmonic-predict-the-next-change) | [PhaseDrift](../lean/mathlib/Unification/CellBio/Fungi/PhaseDrift.lean) | The equal-frequency Kuramoto field fixes the instantaneous coherence slope from two oriented harmonics. Across three recordings this direction gives no consistent forecasting advantage over its rotated counterpart. | Which changes reflect population turnover or shared forcing? |
| [Budding yeast cell-cycle phases](FUNGI.md#what-a-single-synchrony-score-misses) | [PhaseHarmonics](../lean/mathlib/Unification/CellBio/Fungi/PhaseHarmonics.lean) | The first two phase harmonics determine the mean and variance of pairwise alignment. Published frames can have nearly equal means and different variances. | How much variation is attributable to phase-estimation uncertainty? |
| [Fungal group size](FUNGI.md#can-changing-partners-explain-the-crossing) | [GroupYield](../lean/mathlib/Unification/CellBio/Fungi/GroupYield.lean), [YieldContrast](../lean/mathlib/Unification/CellBio/Fungi/YieldContrast.lean) | Any complete pairing with fixed type outputs preserves the sign of the yield gap. A triple response can equal a context-dependent pair response at every frequency. | Which independent observations distinguish group size from environmental effects? |
| [Fungal yield data](FUNGI.md#a-check-against-the-published-yields) | [YieldCurve](../lean/mathlib/Unification/CellBio/Fungi/YieldCurve.lean) | A fixed pair law constrains all mixed yields to one side of the endpoint chord. Published means cross it. | Which departures from the pair law can account for the shape? |
| Fungal signalling and assortment | [TipCoordination](../lean/mathlib/Unification/CellBio/Fungi/TipCoordination.lean), [PatchShare](../lean/mathlib/Unification/CellBio/Fungi/PatchShare.lean) | Separate tip counts miss complementarity. In a linear yield model the variance of patch composition can reverse a lineage gain. | Can communication preferences explain patch variance? |
| [Fungal cooperation](FUNGI.md) | [PairOutput](../lean/mathlib/Unification/CellBio/Fungi/PairOutput.lean) | With independent pairing and mutual advantage when rare, all mixed starts approach coexistence. Total spore output can fall as one lineage gains share. | How does partner choice change the equilibrium? |
| Chemistry and reaction networks | [Balance](../lean/mathlib/Unification/CellBio/Chemistry/Balance.lean), [kinetic cycle](../lean/mathlib/Unification/CellBio/Motors/KineticCycle.lean), [thermal bounds](../lean/mathlib/Unification/GibbsClausius.lean) | Detailed balance forces cycle closure. A strictly positive state distribution gives nonnegative entropy production. | Which compatible changes also respect irreversible steps? |
| Membranes and transport | [Membrane](../lean/mathlib/NeuroImaging/Bio/Membrane.lean), [cable](../lean/mathlib/NeuroImaging/Bio/Cable.lean), [diffusion](../lean/mathlib/NeuroImaging/Bio/Diffusion.lean), [transport](../lean/mathlib/Unification/RegistrationAssistedTransport.lean), [turnover](../lean/mathlib/Unification/ReceiverOnset/Turnover.lean) | A model transfer rate peaks at a specific driving energy. A trained receiver recovers in two steps after one slot is erased. With only one of three slots left, it cannot recover. | How does a pump change the passive equilibrium? |
| Protein folding | [Basin occupancy](../lean/mathlib/Unification/CellBio/Folding/Basin.lean), [delay coverage](../lean/mathlib/Unification/CellBio/Folding/DelayCoverage.lean), [contact order](../lean/mathlib/Unification/CellBio/Folding/ContactOrder.lean), [rule rank](../lean/mathlib/Unification/CellBio/Folding/RuleRank.lean) | An exact two-state law for every preparation requires equal next-step folded probabilities for states with the same label. A contact can hide from every sequence statistic below its own order, so no bounded-order coupling analysis is complete. A fold's registered price is the rank of its contact rules, not the number of its contacts, so it does not depend on the order the contacts are made in, and a loop's last contact is free ([FOLD_RULES.md](FOLD_RULES.md)). Measured against 70 two-state folders, the total price predicts nothing but the registrations that must be made in sequence predict folding rate at r = -0.68, and tie long-range order held out ([FOLD_DEPTH.md](FOLD_DEPTH.md)). | The triples a pairwise model cannot reproduce sit at contacts, but not at the contacts pairwise scores miss: what distinguishes the two sets? Where depth and long-range order disagree, which is right? |
| Disordered exchange | [DisorderedExchange](../lean/mathlib/Unification/CellBio/Folding/DisorderedExchange.lean) | Partner residence and occupied service can differ. Matching visible transitions preserves responses to finite feedback tests. | Which challenges expose a change in the response? |
| Coordinated coverage | [CoordinatedCoverage](../lean/mathlib/Unification/CellBio/Folding/CoordinatedCoverage.lean) | With exactly uniform proper marginals, excluding the all-false assignment forces the odd parity law. | Which joint assignments protect both sites? |
| Functional identity | [JointRenewal](../lean/mathlib/Unification/CellBio/Folding/JointRenewal.lean) | Preserving the response law and meeting demand under arbitrary switching require both matching visible transitions and a common reserve bound. | Which changes of partner preserve service under load? |
| Continuing turnover | [RenewingIdentity](../lean/mathlib/Unification/CellBio/Folding/RenewingIdentity.lean) | A bounded rank that increases whenever a role keeps its occupant is equivalent to a uniform bound on uninterrupted tenure in supported transitions. | Can every role change hands while response and supply persist? |
| Motors | [All eight modules](../lean/mathlib/Unification/CellBio/Motors.lean) | The energy budget bounds torque and gives a minimum ion count per revolution. | Which measured loads violate the budget? |
| Codes and proofreading | [Copying](../lean/mathlib/Unification/CodesFromCollisions.lean), [proofreading](../lean/mathlib/Unification/RegistrationAssistedTransport.lean), [timing](../lean/mathlib/Unification/CodeTiming.lean), [geometry](../lean/mathlib/Unification/CodeLayerGeometry.lean), [shadow](../lean/mathlib/Unification/CodeShadow.lean), [fibres](../lean/mathlib/Unification/CodeFibre.lean) | Repeated discrimination reduces error geometrically in the stated model. A target error places a lower bound on free energy. A permutation that leaves a readout unchanged moves exactly those statistics that are not functions of that readout. | What changes with correlated copying errors? |
| Sensing and feedback | [Feedback](../lean/mathlib/Unification/FeedbackBound.lean), [receivers](../lean/mathlib/Unification/ReceiverOnset.lean), [Classical](../lean/mathlib/Unification/Signalling/Classical.lean), [Record](../lean/mathlib/Unification/Signalling/Record.lean), [SelfOpaque](../lean/mathlib/Unification/Signalling/SelfOpaque.lean) | Mutual information bounds the work advantage available from feedback under the finite protocol assumptions. | When can two sensors share that advantage? |
| Regulatory networks | [Population means](../lean/mathlib/Unification/CellBio/Networks/AggregateRecord.lean), [circulation](../lean/mathlib/Unification/CellBio/Networks/Circulation.lean), [message passing](../lean/mathlib/Unification/CellBio/Networks/MessagePassing.lean), [search](../lean/mathlib/Unification/CellBio/Networks/SubnetworkSearch.lean) | Means and omissions recover individuals. The mean alone leaves a full network free for each additional sample. | Test larger searches against exhaustive results. |
| Multicellular life and ageing | [ComplexityProfile](../lean/mathlib/Unification/Multicellular/ComplexityProfile.lean), [Contract](../lean/mathlib/Unification/Multicellular/Contract.lean), [Surveillance](../lean/mathlib/Unification/Multicellular/Surveillance.lean), [Ageing](../lean/mathlib/Unification/Multicellular/Ageing.lean), [HonestLimit](../lean/mathlib/Unification/Multicellular/HonestLimit.lean) | A lagging marker can stay above a threshold after the underlying declining quantity crosses it. | Which paired measurements reveal the decline? |
| Origins | [Wet–dry cycles](../lean/mathlib/Unification/CellBio/Origins/WetDry.lean), [code formation](../lean/mathlib/Unification/CodeOrigin.lean) | Positive carry-over and constant positive yield give strict accumulation from zero. Complete washout resets the stock. | What changes if yield depends on the stock? |
| Neural imaging | [Biological physics](../lean/mathlib/NeuroImaging/Bio.lean) | The diffusion and vascular models relate physiological parameters to measurable signals. | Which parameter changes leave the signal unchanged? |
| Population change | [Selection](../lean/mathlib/Unification/Anthro/Price.lean), [replicator dynamics](../lean/mathlib/Games/Replicator.lean), [cyclic competition](../lean/mathlib/Games/RockPaperScissors.lean) | The change in a mean trait splits into selection and transmission terms. | Can distinct mixtures produce the same trend? |
| Statistics audit | [Blind-spot library](../lean/mathlib/Unification/StatAudit.lean), [registry](../audit/statistics/registry.json), [guide](../audit/statistics/README.md) | Proper-subset marginals miss parity constraints, group means miss individual sign, stationary snapshots miss cycle current and direction, zero product-moment correlation misses parabolic dependence, and proportional likelihoods give different tail p-values under different stopping rules. | Which extra observables or design constraints close each blind spot? |

[CONJECTURES.md](CONJECTURES.md) maps Anthropic's Claude Conjectures catalogue onto this library's ontology: where its 270 entries sit in the record-to-product chain, with counts, and pairings with the theorems above. Each pairing is a labelled reading, not a result.

## What order of statistic does a contact hide from?

Coupling analysis predicts which residues touch by reading **pairwise** statistics of
a sequence alignment: the one- and two-site frequencies. Its working definition of a
contact is the graphical-model one — two residues are coupled when fixing all the
others leaves them dependent.

[`ContactOrder`](../lean/mathlib/Unification/CellBio/Folding/ContactOrder.lean) shows
that this is a cut at order two, and that the cut can hide an arbitrary amount. Take
the uniform ensemble on binary sequences and the uniform ensemble on those of even
parity. The two agree on the marginal of **every proper subset** of residues, so on
every one- and two-site frequency. In the first, no pair is coupled. In the second,
*every* pair is coupled: flipping one residue of a pair reverses the parity and
flipping both restores it, so one diagonal of the conditional two-by-two table holds
all of the mass and the other holds none.

The consequence is one-sided in a usable way. A predictor that reads only those
statistics and reports a contact only where one exists must report **no** contact on
the parity ensemble, yet all `n (n − 1) / 2` pairs are contacts there
(`predictor_from_lowOrder_misses_every_contact`). What a pairwise method loses are
false negatives, and no amount of extra sequence recovers them: the limit is the
order of the statistic, not the sample size. Taking `n = k + 1` gives the general
form — for every order `k` there is a chain long enough that a complete contact
graph is invisible at order `k` (`contacts_need_unbounded_order`). Pairwise coupling
analysis is `k = 2`.

That is an existence result about ensembles, not a claim about proteins. Whether real
families sit anywhere near it is a separate, measurable question, and the answer is
that they do, modestly.

### Measuring it: three families carry coupling above order two

[`tools/folding/triplet_order.py`](../tools/folding/triplet_order.py) fits, to a Pfam
alignment, the pairwise maximum-entropy model that reproduces its observed one- and
two-site statistics — by Boltzmann-machine learning with Gibbs sampling, to a
residual below 0.03 on every moment — and then compares the observed **connected**
third-order correlation of every residue triple against that model's. The model is
the point of the exercise: a pairwise model already manufactures apparent three-body
correlation through chains of pair couplings, and that is the confound no local
triplet test can control. The scale for the comparison comes from the model too:
replicate data sets of the alignment's own effective size are drawn from it, and
their spread is the null.

Each column is reduced to one bit, consensus residue or not. Sequences are reweighted
at 80% identity, because an alignment is a phylogeny and not a sample. Two further
controls decide the result:

- **Gaps.** An indel removes a block of columns at once, so gap structure is
  higher-order correlated by construction, and coding a gap as "not the consensus"
  hands that straight to the statistic. Only sequences with no gap at all in the kept
  columns are used. Relaxing this to 20% was the first run, and it showed why not to:
  every one of the strongest triples sat in one glutamate-rich variable loop.
- **Sequence register.** Neighbouring residues correlate through local structure and
  through a one-residue alignment shift alike, so `--min-sep 5` requires the members
  of a triple to be at least five columns apart.

With both in force:

| Pfam family | columns | effective *N* | RMS third-order gap, data / model | \|z\| > 3 | \|z\| > 5 |
| --- | --- | --- | --- | --- | --- |
| PF00014 Kunitz/BPTI | 51 | 1604 | **1.18** | 1.64% (0.41% expected) | 0.09% (0.00%) |
| PF00018 SH3 | 43 | 860 | **1.40** | 3.54% (0.29%) | 0.28% (0.00%) |
| PF00595 PDZ | 70 | 590 | **1.37** | 3.38% (0.25%) | 0.22% (0.00%) |

The expected figures are what the fitted model's own replicates give, so the
enrichment of strongly discrepant triples is four- to thirteen-fold. `--control`
reruns the whole pipeline on data drawn from the fitted model instead of the
alignment: there the ratios are 0.98, 0.96 and 0.98, and no triple at all exceeds
`|z| = 5` in any of the three. So the pipeline reports nothing when there is nothing,
and something when there is.

The effect is not large — a fifth to two fifths more third-order correlation than a
pairwise model can carry — and it is not a disulfide phenomenon: the two families
without disulfides show it more strongly than Kunitz, which has six cysteines in
three bonds.

### Where those triples sit: at the structure, but not at the missed contacts

Excess third-order correlation is a fact about sequence. Whether it is a fact about
structure is the test that decides whether any of this describes folding, and
[`tools/folding/triplet_structure.py`](../tools/folding/triplet_structure.py) runs it.
Alignment columns are mapped to residues by aligning a family member's own structural
sequence to the profile of the match columns; for PF00014 against 5PTI the mapping is
exact, placing all six cysteine columns on bovine trypsin inhibitor's Cys 5, 14, 30,
38, 51 and 55. Contacts follow the convention of the coupling-analysis literature,
C-beta to C-beta within 8 Å at a separation of five or more residues, and the null is
a permutation of the discrepancy scores across triples, which keeps the contact map
and the triple set fixed and destroys only the association between them.

Two questions, with opposite answers.

**Are high-discrepancy triples enriched for contacts? Yes, in all three families.**
Taking the top *L* triples by `|z|`, where *L* is the number of mapped columns:

| | ≥1 of the 3 pairs in contact | ≥2 pairs | all 3 pairs |
| --- | --- | --- | --- |
| PF00014 / 5PTI | 45.1% vs 26.0%, *p* = 0.004 | 7.8% vs 1.8%, *p* = 0.012 | 0% vs 0.2% |
| PF00018 / 1SHG | 46.5% vs 28.8%, *p* = 0.007 | 18.6% vs 2.6%, *p* = 0.0002 | 11.6% vs 0.3%, *p* = 0.0002 |
| PF00595 / 1BE9 | 30.9% vs 18.4%, *p* = 0.009 | 1.5% vs 0.8%, *p* = 0.45 | 1.5% vs 0.1%, *p* = 0.074 |

The second figure in each cell is the base rate over every tested triple. SH3 is the
striking case: an eighth of its top triples are fully contacting triangles against a
base rate of three in a thousand, a fortyfold enrichment. So the triples a pairwise
model cannot account for are not scattered — they lie on the fold.

**Do they mark the contacts the pairwise score misses? No.** This was the sharper
prediction, since the theorem says a pairwise method's losses are false negatives, and
it fails. Scoring each pair by the largest `|z|` of any triple containing it, and
asking whether the top *L* such pairs are enriched for contacts that the same model's
own APC-corrected coupling score leaves outside its top *L*: PF00014 gives 7.8%
against 6.3%, *p* = 0.40; PF00595 gives 5.9% against 5.2%, *p* = 0.48; PF00018 is
marginal at 14.0% against 7.2%, *p* = 0.072. Where the triple score does mark contacts
it marks ones the pairwise score already has (PF00018, contacts of any kind, 20.9%
against 8.7%, *p* = 0.011).

So the measurement supports the premise the theorem needs — real families carry
coupling above order two, and it is structural — and does not support the application
that would make it useful, that third-order statistics recover what pairwise ones
miss. On this evidence they do not.

**What is still not shown.** Three families is three families, and each was scored
against a single structure. Reducing a column to one bit throws away most of the
alphabet, so these are lower bounds on the alphabet's own higher-order structure and
say nothing about which amino acids are involved. The fit residual of 0.03 on every
moment is an upper bound on how much of the third-order gap is the fitter's own, not a
proof that none of it is. And an association between discrepant triples and contacts
is not the mechanism of `ContactOrder`: nothing here exhibits a protein constraint of
parity type, which remains a mathematical witness rather than an observed one.

## What can a population network tell you?

For $N ≥ 2$ networks on the same edges, multiply the mean by $N$ and subtract
$N-1$ times the mean computed without sample $q$. The difference is exactly
sample $q$ on every edge. For normalized weights, both the omitted weight and
the remaining mass must be nonzero to use the weighted formula. With only the
mean, no named sample is determined when there is at least one edge. For $d$
edges the space of compatible real weights has dimension $(N-1)d$.
Squaring the means before reconstruction can change the answer. For two samples with edge
values $x,y$, the estimate minus the omitted sample’s square is $-(x-y)^2/2$.

## Can snapshots reveal the direction of a cycle?

A three-state ring with clockwise rate two and counterclockwise rate one
spends a third of its time in each state at stationarity. Swapping the rates
leaves that distribution unchanged and reverses the current from $1/3$ to
$-1/3$. Even perfect knowledge of all simultaneous state frequencies cannot
distinguish the two. The proof rules out even a universally correct sign prediction from occupancy alone.

## When can iteration stop?

For a finite nonempty edge set with fixed evidence, sum the absolute values of
the incoming coefficients for each edge. If every sum is at most $k < 1$,
all initial scores converge to the same fixed point. Divide the largest
absolute change in the last update by $1-k$ to bound the previous estimate’s
largest error relative to that fixed point. This measures numerical accuracy
without establishing that the inferred interactions are real.

## Which subnetwork wins?

For a small edge pool, specify a feasibility test and an edge budget $B$.
Exhaustive search returns every feasible subset tied for the highest sum of
edge scores. An empty result means no subset passed the constraints.
If each score can change by at most $ε$, a lead greater than $2Bε$ over
every competitor guarantees the same unique winner. The stopping bound above
can supply $ε$ when the scores come from message passing.

## Can reactions explain a measured change?

Subtract net exchange with the surroundings from the change in amounts.
The remainder is a real linear combination of reaction vectors exactly
when every conserved linear total agrees. For a measured total, compare
the absolute discrepancy with the sum of the error bounds on the initial,
final and exchanged amounts. A larger discrepancy rules out the proposed
balance. Agreement alone does not guarantee a feasible reaction sequence.

## Does material accumulate across wet–dry cycles?

Suppose each wet phase retains a fraction $ρ$ of the old stock and each dry
phase adds a fixed positive amount $b$. Starting from zero, complete washout
leaves exactly $b$ after every cycle. For $0 < ρ < 1$ the stock rises toward
$b/(1-ρ)$. With full retention it grows by $b$ per cycle. For a total
conserved by the reactions, the added amount must come from net exchange.
These assumptions do not establish that a particular chemical system has
positive yield or retention.

## What attracts during folding?

Choose a set of conformations to call folded and fix the observation interval.
If every outside state enters with probability $a$ and every inside state
exits with probability $b$, folded occupancy approaches $a/(a+b)$ whenever
$0 < a+b < 2$. The deviation is multiplied by $1-a-b$ each step. For example, entry and exit probabilities of $3/8$ and $1/8$ give the same
limiting fraction as $3/16$ and $1/16$. The first pair halves the deviation
at each step. The second retains three quarters of it. The worked example
uses the first pair and allows any finite deterministic hidden dynamics.
One hidden bit can alternate forever.

There is a test for the two-state description. If two individual states with the
same label differ by $d$ in their probability of being folded one step later,
any prediction from that label alone misses by at least $d/2$ for one of
them. This is the finite [lumpability condition](https://people.nmsu.edu/jtian/publications/2006-3.pdf)
applied to a chosen basin. Compare [transition path analysis](https://pmc.ncbi.nlm.nih.gov/articles/PMC1100744/)
and [single-molecule tests of a reduced coordinate](https://www.nature.com/articles/nphys3677).
These results do not select a native structure or establish a mechanism for a particular protein.

## What does a cell pay for a readout?

A cell that reads its own membrane, leaves a mark, and has to restore the register
-- pump the gradients back -- before it can respond again is the picture.
[`RegisterCycle.lean`](../lean/mathlib/Unification/CellBio/RegisterCycle.lean)
puts a floor under that cycle, for a readout fine enough to resolve every state it
reads, and for a register with one microstate per such state.

Dephasing in a basis takes a state to the diagonal matrix of its own diagonal, and
the spectrum of a diagonal matrix **is** that diagonal, so its von Neumann entropy
is exactly the Shannon entropy of the readout's outcome distribution
(`entropy_pinch_self_eq_outcomeEntropy`). The entropy the readout *produces* is
that minus the entropy of the state read, so it is at most the entropy of the
label, with equality exactly when the state read has zero entropy -- the pure case,
though purity as such is not what the theorem says
(`production_le_outcomeEntropy`, `production_eq_outcomeEntropy_iff_zero_entropy`).
Chaining that with the already-merged reset bound
(`Landauer.RegistrationCycle.totalHeat_ge`, Bennett 1982) gives
`heat_ge_production`: **the cycle exports at least `k_B T` times the entropy the
readout produced.** Where the state has no coherence in its own basis the
production is zero, so the floor is zero -- which is not the cycle being free, only
the charge falling back to `0 ≤ heat`.

For **any** cut, coarse or fine, a weaker bound does hold and is proved: the
production is at most the entropy of the *finest* label, the diagonal of the state
read (`production_le_finest_outcomeEntropy`, charged by
`heat_ge_production_of_cut`). A cut leaves the diagonal alone, and refining a
readout can only raise the entropy, so the finest label's entropy sits above every
cut's production. That is **not** step 5 for a coarse cut: step 5 asks for the
entropy of the cut's *own* label, which is smaller whenever a block holds more than
one state, so the bound is weak exactly where a coarse cut differs from a fine one.

How weak is now a machine-checked quantity rather than a caveat. The gap between
the two right-hand sides is `H(diag ρ) − H(p)`, and it is nonnegative
(`finest_bound_shortfall_nonneg`), because grouping outcomes can only lose entropy
-- `negMulLog` is superadditive on the nonnegatives, since `x log x ≤ x log(x+y)`
termwise, and that extends over any finite family. So the bound proved here is
never stronger than step 5's and is weaker by exactly that much. At the finest cut
the gap vanishes, which `labelEntropy_id_eq_outcomeEntropy` proves and which is why
`production_le_outcomeEntropy` is the sharp statement there.

Three things to be straight about. The chained bound is *weaker* than the merged
`totalHeat_ge` it comes from, which already gives `k_B T` times the label entropy;
what is added is the reading of the right-hand side as the production, not extra
thermodynamic strength. The entropy of a diagonal density matrix was already in the
repository (`EntanglementSharedStructure.vonNeumannEntropy_diagonal`, with
`vonNeumannEntropy_nonneg` beside it), so the new content is the specialisation to
the rank-one pinch, not that lemma. And a **threshold** readout -- two outcomes --
is a coarse cut, so despite being the obvious biological case it is *not* what that
module proves; it is proved further down this page, in `CoarseReadout`.

The rest of this section is a record of how the coarse case was closed, written as
it happened. Where it says the coarse cut is out of reach, read that as the
position at the time: the final subsection proves it.

Why this is here: it is the first half of step 5 of the BioSystems draft's
Appendix D, which the draft lists as open -- "the entropy produced in the system is
at most the entropy of that label" -- in the finest-cut case. A coarser cut, where
several basis states share a label, is true but out of reach here, and not for the
reason first recorded: concavity of entropy points the wrong way, giving
`S(∑ pᵦ ρᵦ) ≥ ∑ pᵦ S(ρᵦ)` where the step needed is `∑ pᵦ S(ρᵦ) ≤ S(ρ)`. The route
is the Araki-Lieb triangle inequality on the Stinespring dilation of the readout.
Mathlib has no von Neumann entropy at all, and at the time this was written nothing
in this repository proved Araki-Lieb or subadditivity for it, so there was nothing
to borrow. Mathlib still has none; the two are now proved here, in
`Quantum/ArakiLieb` and `Quantum/KroneckerLog`.

The route to it is now written down, and its first two bricks are laid. Dilate the
readout: with `B` a register started in a pure state there is a unitary `U` on
`A ⊗ B` with `U(ρ ⊗ |0><0|)U^H = σ`, `Tr_B σ = P(ρ)`, `Tr_A σ = diag(p)`. A unitary
on a product with a pure ancilla does not move entropy, so `S(σ) = S(ρ)`, and the
Araki-Lieb triangle inequality `S(AB) >= S(A) - S(B)` reads
`S(ρ) >= S(P(ρ)) - H(p)` -- step 5 exactly, for a cut of any coarseness. Araki-Lieb
in turn needs only purification and subadditivity, and subadditivity is
`D(ρ_AB || ρ_A ⊗ ρ_B) >= 0`, which is Klein's inequality -- already proved here as
`quantumRelEnt_nonneg_and_eq_zero_iff`.

What stood in the way was not any of those steps but a gap one level below them.
`spectralMap` applies a function to a Hermitian matrix through *Mathlib's chosen*
eigenvector unitary, and nothing said the answer agrees with the one you get from a
diagonalisation you built yourself -- so there was no way to compute the logarithm
of a matrix assembled out of others, and in particular no `log(ρ_A ⊗ ρ_B)`.
[SpectralCalculus](../lean/mathlib/Unification/Quantum/SpectralCalculus.lean)
closes it. `spectralMap_eq_of_spectral` proves basis independence by an elementary
argument -- two diagonalisations force `diag(λ)W = W diag(d)`, so `W i j` vanishes
unless `λ i = d j`, whence `g` satisfies the same relation whatever `g` is, with
degeneracy and reordering costing nothing -- and `matrixLog_kronecker` gives
`log(A ⊗ B) = log A ⊗ 1 + 1 ⊗ log B` for positive definite `A`, `B`. Both are
general facts about Hermitian matrices, not about this programme, and both are
upstreamable.

[Subadditivity](../lean/mathlib/Unification/Quantum/Subadditivity.lean) is the
next link, and it is proved. The content is an identity, not an inequality:
`vonNeumann_add_sub_eq_relEnt_kronecker` shows the gap is exactly
`D(rho_AB || rho_A x rho_B)`, so Klein's inequality gives
`vonNeumannEntropy_le_add_marginals` and
`vonNeumannEntropy_eq_add_marginals_iff` -- equality precisely for a product
state. Besides the Kronecker logarithm it needs only two trace pairings,
`trace_mul_kronecker_one` and `trace_mul_one_kronecker`: an operator acting on one
factor alone sees only that factor's marginal. Both are proved from the definition
of the partial trace. The marginals must be faithful, because the logarithm of a
singular state is undefined and Klein's inequality carries its own support
hypothesis; the usual restriction-to-support argument for a singular marginal is
not done here.

[Purification](../lean/mathlib/Unification/Quantum/Purification.lean) is the next
link, and it is proved: `purifyMat` writes the spectral decomposition as a vector,
`M i k = U i k sqrt(l k)`, and `purifyMat_mul_conjTranspose` gives `M M^H = rho`, so
`purify_reducedLeft` says the state is the left marginal of a pure state on the
doubled system. The construction was chosen so the *complementary* marginal is not
merely isospectral with `rho` but literally diagonal
(`purifyMat_transpose_mul_conjTranspose`), which is what lets
`vonNeumannEntropy_purifyRight` give `S(C) = S(rho)` from `vonNeumannEntropy_diagonal`
alone, with no Schmidt decomposition.

That is the `S(AB) = S(C)` half of Araki-Lieb. The other half, `S(A) = S(BC)`, is a
*different* bipartition of the same pure state -- rows `A`, columns `B x C` -- and
for that the complementary marginal is not diagonal by construction. It needs the
general statement that both marginals of a pure state carry the same entropy, i.e.
that `N N^H` and `N^H N` have the same nonzero spectrum for rectangular `N`.

That piece is now proved, in
[Isospectral](../lean/mathlib/Unification/Quantum/Isospectral.lean), and with no
singular value decomposition. Mathlib's `charpoly_mul_comm'` gives
`X^|k| (N N^H).charpoly = X^|i| (N^H N).charpoly`, so the two root multisets agree
once padded with zeros, and `Real.negMulLog` vanishes at zero, so the padding
contributes nothing to the entropy sum: `sum_negMulLog_eigenvalues_comm`. With
`sum_negMulLog_eigenvalues_eq_roots` reading the entropy off the roots and
`charpoly_transpose` handling the transpose,
`vonNeumannEntropy_reducedLeft_eq_reducedRight` gives the Schmidt statement in the
generality Araki-Lieb needs: both marginals of a pure state carry the same entropy,
for any bipartition.

What is left is **not** the structure of Araki-Lieb, which these pieces now
assemble, but a support condition. Subadditivity as proved here needs faithful
marginals, and the dilation of a readout is never faithful: it is an isometry into
a larger space, so its rank is that of the state it dilates. Closing that is either
the support restriction for Klein's inequality -- the kernel hypothesis that
`quantumRelEnt_nonneg_and_eq_zero_iff` already takes is the right one, and
`supp(rho_AB)` is contained in `supp(rho_A) x supp(rho_B)`, which
`posSemidef_eq_zero_of_trace_eq_zero` can deliver -- or purifying into a space sized
by the rank rather than the whole doubled system.

The geometric half of the first route is now proved, in
[MarginalSupport](../lean/mathlib/Unification/Quantum/MarginalSupport.lean):
`mulVec_eq_zero_of_partialTraceRight_mulVec_eq_zero` says a vector killed by a
marginal kills the joint state along its whole fibre, `rho (u x v) = 0` for every
`v`, and `mulVec_eq_zero_of_partialTraceLeft_mulVec_eq_zero` says the same on the
other factor. No spectral theory is needed: for positive semidefinite `rho` the
quadratic form at `u x e_k`, summed over `k`, is exactly the quadratic form of
`Tr_B rho` at `u`; each term is nonnegative, so a vanishing total forces each to
vanish, and for a positive semidefinite matrix a vanishing quadratic form means a
vanishing image. Linearity in the second factor finishes it.

That gives Klein's kernel hypothesis on *product* vectors, and
[KroneckerKernel](../lean/mathlib/Unification/Quantum/KroneckerKernel.lean) removes
the restriction: `mulVec_eq_zero_of_kroneckerMarginals` says that if
`(rho_A x rho_B) w = 0` then `rho w = 0` for *any* `w`. The step is the spanning
argument. The Kronecker product of the two eigenvector unitaries diagonalises
`rho_A x rho_B` with eigenvalues `a_j b_k` -- `kronecker_mulVec_prod` gives the
factorwise action on a product vector, and the eigenvector columns are products --
so expanding `w` in that basis, a coefficient can be nonzero only where
`a_j b_k = 0`, and there one factor's eigenvector is killed by its own marginal,
which is exactly where `MarginalSupport` applies.

So Klein's hypothesis for `D(rho_AB || rho_A x rho_B)` is available with no
faithfulness assumption at all. The second ingredient was the Kronecker logarithm,
and it is now settled too, in
[KroneckerLog](../lean/mathlib/Unification/Quantum/KroneckerLog.lean) -- settled
rather than proved, because the identity `log(A x B) = log A x 1 + 1 x log B` is
*false* for a singular factor and cannot be rescued. With Mathlib's `log 0 = 0`,
the two matrices differ exactly on the eigenvalue pairs where `a_j = 0` or
`b_k = 0`, and they really do differ there. What survives is the only thing the
entropy argument uses: the *trace against the joint state* is the same either way.
`trace_mul_matrixLog_kroneckerMarginals` proves it by reading both logarithms in
the product eigenbasis -- `kronecker_spectral` for the diagonalisation,
`matrixLog_kronecker_eq_diagonal` and `kronecker_logSum_eq_diagonal` for the two
diagonals, `trace_mul_conj_diagonal` to turn the trace into a sum of quadratic
forms -- and killing the sum term by term: where the two diagonals disagree the
eigenvalue product vanishes, so the basis vector lies in `ker(rho_A x rho_B)`, so
by `KroneckerKernel` it lies in `ker rho_AB` and the quadratic form is zero.

**Subadditivity therefore holds for every joint state.**
`vonNeumann_add_sub_eq_relEnt_marginals` gives the identity
`S(rho_A) + S(rho_B) - S(rho_AB) = D(rho_AB || rho_A x rho_B)` with no hypothesis,
`vonNeumannEntropy_le_add_marginals'` the inequality, and
`vonNeumannEntropy_eq_add_marginals_iff'` equality exactly for a product state. The
faithful versions in `Subadditivity` are kept as they were landed; these supersede
them. That removes the obstruction named above -- the dilation of a readout is an
isometry, hence never faithful -- and the Araki-Lieb assembly is no longer blocked
on a support condition. What remains for step 5 is to put the pieces together: the
dilation itself, and `S(A) <= S(B) + S(AB)` from subadditivity applied to it.

Both are now done, and **step 5 for a coarse readout is proved**.
[ArakiLieb](../lean/mathlib/Unification/Quantum/ArakiLieb.lean) gives
`vonNeumannEntropy_marginalRight_le_add`: `S(rho_B) <= S(rho_A) + S(rho_AB)` for
every bipartite state. The proof purifies `rho_AB` and regroups the purification's
coefficient matrix as a coefficient matrix for the cut `B : AC` -- `arakiMat`, a
relabelling of entries, which is all a regrouping of a pure state is -- so that
`S(rho_B) = S(rho_AC)` by the Schmidt statement, `rho_AC` has marginals `rho_A` and
one isospectral with `rho_AB`, and subadditivity on the cut `A : C` closes it. That
last step is the one that needed the faithfulness hypothesis gone: `rho_AC` is a
marginal of a pure state on a doubled space, so its own marginals are singular
whenever `rho_AB` is not of full rank.

[CoarseReadout](../lean/mathlib/Unification/CellBio/CoarseReadout.lean) then builds
the dilation. The block projectors stack into an isometry
`readoutIsometry : H -> K x H`, `V = sum_b |b> (x) Pi_b` -- label factor first, as
the index type `beta x iota` has it -- and `V rho V^H` has the
pinch as its system marginal (`marginalRight_dilateReadout` -- by construction,
since tracing out the label adds up `Pi_b rho Pi_b`, which is what the pinch *is*),
the label distribution as its label marginal (`marginalLeft_dilateReadout`,
diagonal because the projectors are orthogonal), and `S(rho)` as its own entropy
(`vonNeumannEntropy_conjIsometry`: writing `rho = R R^H` the dilated state is
`(VR)(VR)^H` and `(VR)^H (VR) = R^H R`, so the nonzero spectra agree). Araki-Lieb
on it is `vonNeumannEntropy_pinch_le_add`:

`S(P(rho)) <= H(p) + S(rho)` for **every** state and every block map,

which is step 5's first inequality for a coarse cut, and
`heat_ge_production_of_blocks` chains it to the registration cycle's own bound to
give `kT (S(P(rho)) - S(rho)) <= Q`. No diagonality, no faithfulness, no rank
condition. The threshold readout -- the physically relevant case, and the one the
draft's Appendix D actually needs -- is covered.

One tempting shortcut is now closed off, in the module itself. It looks as though
the coarse case becomes classical as soon as the cut leaves no coherence *within* a
block, because each block's state is then diagonal and every `S(ρ_b)` is a Shannon
entropy. It does not. `pinchDensity_eq_id_of_noWithinBlockCoherence` shows such a
cut is not coarse at all -- it pinches to the same state the finest cut does -- and
`production_eq_relEnt_diag_of_noWithinBlockCoherence` turns step 5 for it into
`D(ρ ‖ diag ρ) ≤ H(p)`, the coherence destroyed bounded by the entropy of the
*coarse* label. That is still quantum: the right-hand side can be as small as the
log of the number of blocks while the left counts every basis state. The classical
grouping inequality proved above runs the other way, `H(p) ≤ H(diag ρ)`, and does
not help. What is genuinely free is only the state with no coherence at all:
`production_eq_zero_of_diagonal` and `heat_ge_production_of_diagonal` give step 5
for a classical state under any cut however coarse, because the production is then
zero.

## How much can a delay trace recover?

Even perfect knowledge of the entire folded fraction over time cannot
distinguish the hidden updates in the example. That observable fails to
separate the underlying states. The [classical delay theorem](https://www.math.ucdavis.edu/~saito/data/synchrosqueezing/takens_detect-strange-attractors-turbulence.pdf)
concerns generic measurements of smooth deterministic dynamics.

Coverage poses a second problem. A trace with $T$ readings, $m+1$ readings
per window and lag $L$ supplies at most $T-mL$ complete windows when one
window fits. If one decoded point per window must cover a $d$-dimensional
closed sup-norm ball of radius $r>0$ to within $ε/2$ for $ε>0$, the trace needs at least
$mL+(⌊r/ε⌋+1)^d$ readings. The grid term grows exponentially in $d$ when $r ≥ ε$.
It makes no assumption about independence or mixing. The relevant dimension
belongs to the region to be covered. Counting atomic coordinates alone
cannot establish it.

## Thesis

A measurement is a record of a larger state. The [finite measurement
limit](../lean/mathlib/Unification/Multicellular/HonestLimit.lean) gives one
precise case. When there are fewer possible readings than states, some states
share a reading. Applying that interpretation to a particular tissue requires
a choice of states and a measurement map.

## The oscillator: the same result with no finite dimension anywhere

Everything above is about `Matrix ι ι ℂ` with `Fintype ι`. The ontology's
oscillators are not finite-dimensional -- that is the content of the dimension
ladder in `BitFromIt.DimensionLadder`, where a clocked finite-dimensional model
sits strictly below an unclocked continuous one -- so a theorem about a finite
index type does not by itself say anything about registering a mode. The reading
behind step 5 is about a mode, so the result has to be available there.

[OscillatorRegister](../lean/mathlib/Unification/CellBio/OscillatorRegister.lean)
does the case that matters, on an arbitrary complex inner product space with no
finiteness hypothesis of any kind. What makes it possible without an
infinite-dimensional entropy theory is a fact about the *readout* rather than the
state: a coarse readout of a pure state leaves a **finite-rank record**. A readout
with outcomes `beta` splits the state into mutually orthogonal components
`v b = Pi_b psi` (`BlockSplit`), and the registered state is supported on their
span, of dimension at most `|beta|` however large the mode's state space is. Its
matrix in that frame is the Gram matrix `<v b, v b'>`, which orthogonality makes
diagonal with the Born weights on it (`record_eq_diagonal`). Hence:

* `vonNeumannEntropy_recordDensity` -- the record's entropy is exactly `H(p)`;
* `vonNeumannEntropy_trivial` -- the state read carries none, since the readout
  that merges everything leaves the `1 x 1` identity;
* `production_eq_bornEntropy` -- so the entropy the readout produces is exactly
  `H(p)`. An identity, not a bound: the finite-dimensional inequality of
  `CoarseReadout` is **tight** here, and tight in any dimension;
* `heat_ge_production_pure` -- and the cycle charges `k_B T` times it.

The witness is the draft's own proposed test. `equalSuperposition` is two levels of
a mode in equal superposition on `l^2(N, C)`, read by a two-outcome detector, and
`production_equalSuperposition` computes the production as exactly `log 2`.
`not_finiteDimensional_l2` checks the space is not finite-dimensional -- the same
rank argument `FiniteLifts.not_finiteDimensional_l2` uses for the real case -- so
`CoarseReadout` could not have been applied to it at all.

### A mixed state of finite rank, with no operator anywhere

The pure case is an identity, but a cell's modes are not in pure states. The
mixed case does not need a trace-class entropy either, and saying it did was a
shortcut: a state of **finite rank** needs no operator at all. It is an
*ensemble* -- a finite family of vectors `w j` with `sum_j ||w j||^2 = 1`, with
`rho = sum_j |w j><w j|` -- and its record is the Gram matrix `<w j, w j'>`,
which carries the state's spectrum, since the nonzero spectrum of `W^H W` is that
of `W W^H = rho`. Nothing in the module constructs `rho` as an operator; the
finite data is the whole content.

`gramDensity` is the one construction everything rests on: a finite family of
vectors in *any* inner product space whose squared norms sum to one has a Gram
matrix that is a density matrix. `MixedReadout` is such an ensemble together with
a readout, written as its components `comp b j = Pi_b (w j)`, orthogonal across
outcomes. Then

* `joint` -- the Gram matrix of the doubly-indexed family is a state on
  `beta x J`, the cq-state. Cross-outcome orthogonality makes it block-diagonal
  in the outcome, so it is the record of the *pinched* state, whose ensemble is
  exactly the components `{Pi_b w j}`;
* `marginalRight_joint` -- tracing out the outcome returns the Gram matrix of the
  `w j`, i.e. the record of the state that was read;
* `marginalLeft_joint` -- tracing out the ensemble returns `diagonal p` with
  `p b = sum_j ||Pi_b w j||^2`, Born's rule for the outcome;
* `production_le_bornEntropy` -- **unconditional subadditivity**, the result
  `vonNeumannEntropy_le_add_marginals'` proved above for every joint
  state, then gives step 5: the entropy the readout produces is at most the
  outcome's. For every finite-rank state on an arbitrary inner product space, with
  no limit taken and no trace-class theory used;
* `heat_ge_production_mixed` -- and the cycle charges `k_B T` times it;
* `production_nonneg` -- and the production is nonnegative, so it is a production
  and not a signed difference.

What carries the argument is the same fact as in the pure case: a coarse readout
of a finite-rank state leaves a finite record, so the dimension of the mode's
state space never enters. `vonNeumannEntropy_state_ofBlockSplit` checks the two
halves fit: a pure state is the `J = Unit` case, where the state's own record is
the `1 x 1` identity and the inequality degenerates to the identity above.

**Where the finite-rank result stops.** Registration does not extend it, and the
first version of this section claimed it did. **Pinching never lowers rank**: if `u`
is in the range of `Pi_b` and `Pi_b rho Pi_b u = 0` then `<u, rho u> = 0`, so
Cauchy-Schwarz for the positive form `(x,y) -> <x, rho y>` puts `u` in `ker rho`;
the pinch being block diagonal, `ker(pinch rho)` is contained in `ker rho`, so
`rank rho <= rank(pinch rho)`. A thermally occupied mode read by a detector with
infinite-dimensional blocks still has infinite rank after any number of
registrations. So the finite-rank result is about a mode *prepared* at finite rank,
not a mode at 310 K, and the sentence that said otherwise has been withdrawn -- it
was the kind of claim this page exists to catch. The mode at 310 K is covered
instead by the next section, which never needs its state to have finite rank.

### The thermal mode: what a finite cut of an unbounded ensemble produces

The first version of this section said a state of **infinite rank** -- a thermally
occupied mode, spectrum `(1-x) x^n` -- was out of reach, because it needs `S(rho)`
for infinite support, a trace-class entropy Mathlib does not have. The honest
correction is narrower than the one that was written here next. The obstruction is
not removed; it is **sidestepped**. What can be proved without any operator entropy
is a statement about each finite cut of the ensemble, plus the convergence of those
bounds. The inequality for `rho` itself is still not proved, and the wording that
said the trace-class reading was simply *wrong* was itself wrong -- it contradicted
the concession two sentences later.

What the ontology does supply is the order of business: a readout has finitely many
outcomes and leaves one finite record, whatever the length of the ensemble the state
is presented by. So the bound can be stated per cut and the mode's entropy can
enter only as a limit of finite outcome distributions. Note what the index is: in
`CountableReadout` it runs over **ensemble members** -- energy levels of the thermal
mode -- not over registrations. A thermal mode at 310 K is the readout's *input*; it
is not assembled by a history of registrations, and no appeal to "records are
finite" makes its ensemble finite.

[ThermalMode](../lean/mathlib/Unification/CellBio/ThermalMode.lean) does this. A
`CountableReadout` is a finite-outcome readout of a state given as a countable
ensemble, `comp b j = Pi_b (w j)` with `sum_b sum'_j ||comp b j||^2 = 1`. Then

* `trunc N` is the ensemble cut at its first `N` members, renormalised -- a
  finite-rank `MixedReadout`, so every theorem above applies to it verbatim;
* `weight N` is the share of the state that cut carries, `tendsto_weight` sends it
  to one, and `eventually_weight_pos` says deep enough cuts are not trivial;
* `production_le_truncEntropy` -- the sharp inequality for each cut, no `eps`: that
  cut's production is at most the outcome entropy that cut itself shows;
* `tendsto_truncEntropy` -- the cuts' outcome entropies converge to the mode's. The
  only finiteness this uses is the finiteness of the **outcomes**: the sum over
  `beta` is finite, so continuity of `negMulLog` suffices, and the ensemble may be
  as infinite as it likes;
* `eventually_production_le` -- hence for every `eps > 0`, all sufficiently deep
  cuts produce at most `H(p) + eps`, with `H(p)` the mode's own outcome entropy;
* `heat_ge_production_trunc` -- and each cut's cycle is charged `k_B T` times what
  it produced.

`thermalMode` is the mode itself: levels occupied as `(1-x) x^n` on `l^2(N, C)`,
read by a detector that distinguishes the ground state from the rest.
`thermalMode_weight` computes the share the first `N` levels carry as exactly
`1 - x^N`, so `thermalMode_weight_lt_one` says no finite cut ever exhausts the mode,
while `thermalMode_weight_pos` says every cut past the first level holds something,
and `thermalMode_eventually_production_le_of_one_le` states the bound with nothing
left to discharge. `thermalMode_shannonEntropy` computes the limit of the bound as
the binary entropy of the ground-state occupation, `negMulLog x + negMulLog (1-x)`.

**That witness, on its own, tests nothing.** A detector diagonal in the number basis
*commutes* with a thermal state: it reads populations it does not disturb.
`thermalMode_production_eq_zero` proves it -- the production is exactly `0` at every
cut -- so for that readout the inequality says only `0 <= H(p)`. The first draft of
this section presented it as a test of the bound, which it is not. The general
criterion is `production_pos_of_gram_mul_ne_zero`: a readout produces entropy as
soon as two outcomes' Gram matrices fail to annihilate each other (and
`production_pos_iff` makes that exact, via the coordinate realisation and
`vonNeumann_pinch_gt_iff`).

`thermalRotated` is the witness with content: **the same state**, presented in the
ensemble that rotates its two lowest levels into `(|0> +- |1>)/sqrt(2)`, read by the
**same** ground-state detector. The ensemble is a presentation, not the state, so
this is the thermal mode again -- but now the detector does not commute with it. The
Gram product's `(0,0)` entry is `lambda_0 (lambda_0 - lambda_1) / 4`, nonzero
because `lambda_1 = x lambda_0` with `x < 1`, so `thermalRotated_production_pos`
gives a **strictly positive** production for a two-member cut, and
`thermalRotated_heat_pos` turns it into a strictly positive floor on the heat the
cycle must export. That is the inequality constraining something.

**What is and is not claimed.** The bound is on the production of each finite cut of
the ensemble, and on the limit of those bounds. It is *not* phrased as
`S(P(rho)) - S(rho)` for the idealised operator `rho`, which would need a
trace-class entropy and its lower semicontinuity -- von Neumann entropy is only
lower semicontinuous, which is exactly why truncate-and-pass-to-the-limit does not
by itself give the operator statement. Nothing in the module constructs `rho`. What
the module delivers is: every finite cut obeys step 5, the bounds converge, and for
a non-commuting detector the production is strictly positive.

Two more things the section should not be read as saying. The generality is **not**
escape from finite dimension: every inhabitant of `BlockSplit` or `MixedReadout`
lives on the span of its components, of dimension at most `|beta| |J|`, so this is
finite-dimensional mathematics re-presented. What it buys is that no frame is chosen
and the blocks need not be basis-aligned, where `CoarseReadout` quantifies over a
labelling `blk` of basis vectors. And the step from the record's entropy to the
state's, which the first version of this section left as prose, is now a theorem
from the other end. `W` is not a matrix when `H` is infinite-dimensional, so the
usual `W^H W` versus `W W^H` argument cannot be applied to it; but each diagonal
block of the joint record is itself a Gram matrix, so its Hermitian square root
(`psdSqrt`, in `Quantum/PsdSqrt.lean`, built on the repo's own `spectralMap` since
Mathlib has no matrix square root) realises that block in coordinates.
`exists_matrixState_pinch_eq_joint` then exhibits a matrix state on `beta x J` whose
pinch along the outcome **is** the joint record and whose entropy **is** the state's,
so `S(joint) - S(state)` is literally a pinch production, and `production_nonneg`
follows from `vonNeumann_pinch_ge`. What is still not constructed is `rho` as an
operator on `H`, and no statement here needs it. The pure case needs none of this:
`record_eq_diagonal` makes the record the pinch's matrix in an orthonormal frame.

## What would finish the cell-biology leg

The goal this work serves -- supporting the physics unification from the cell-biology
side -- has no completion criterion as usually stated, which makes it impossible to
say whether any day's work advanced it. This is an attempt at one. Each item is
either checkable by machine or decidable by reading a number, and the status is as
of the latest commit on this branch.

| # | What would have to hold | Status |
|---|---|---|
| 1 | A fold's collapse price is an entropy the second law charges, from `second_law` alone and not from an assumed per-mode floor | **Done.** `heat_ge_totalPrice_of_registrations`, with `states_amplitude_of_stiffness` ruling out vacuity |
| 2 | Step 5's first inequality, for a readout that resolves every state | **Done.** `production_le_outcomeEntropy`, chained by `heat_ge_production` |
| 3 | Step 5's first inequality for a **coarse** cut -- the threshold readout, which is the physical case | **Done, for every state.** `production_le_labelEntropy` and `heat_ge_production_of_blocks`, from Araki-Lieb (`vonNeumannEntropy_marginalRight_le_add`) applied to the dilation of the readout (`dilateReadout`). The chain took seven modules: `SpectralCalculus`, `Subadditivity`, `Purification`, `Isospectral`, `MarginalSupport`, `KroneckerKernel`, `KroneckerLog`. The distance that used to be measured (`finest_bound_shortfall_nonneg`) and the shortcut that did not close it (`production_eq_relEnt_diag_of_noWithinBlockCoherence`) are kept as they were |
| 4 | The registration resolution the heat floor implies is one number, not one per chain, and is solved rather than extrapolated | **Done.** Median 1.02 Å, sd 0.05, over 117 rows, solved per chain from the compliance sequences |
| 5 | That resolution is a *prediction* rather than an input | **Failed, and conceded.** It is set by the unit stiffness and unit thermal energy the walk is computed at; only its near-constancy across chains is a result |
| 6 | A quantity derived from the ontology predicts folding rate out of sample, and earns its place by the derivation | **Failed, and conceded.** At the resolution where it predicts, the price per registration is an exact affine function of the mean log compliance; it does not survive a leave-one-class-out split; and the family is prior art (Micheletti et al. 2002, `r = 0.73`) |
| 7 | The paper's status markings match what the companion contains | **Done.** PR #312 would have narrowed step 5's clause and added the coarse readout to the **Not shown** list. Item 3 made both edits wrong: the clause is accurate as the paper already has it, and `[Proved, in review]` is earned. The PR is closed unmerged, with the reasoning on it. One caveat the paper does not make and neither does this row: what the companion proves for *any* cut is finite-dimensional. Item 9 now adds the mode -- pure, finite-rank mixed, and a thermally occupied one as the finite cuts of its ensemble, with the operator statement itself still not proved |
| 9 | The coarse-readout result is available for an oscillator -- a state space that is not finite-dimensional, as the ontology's modes are | **Done for every finite-rank state; the thermal case is covered as finite cuts, not as an operator.** `production_eq_bornEntropy` and `heat_ge_production_pure` hold on any complex inner product space with no finiteness hypothesis, as an identity rather than a bound, and `production_le_bornEntropy` and `heat_ge_production_mixed` give the inequality for any finite-rank mixed state presented as an ensemble, from `gramDensity` and unconditional subadditivity, again with no finiteness hypothesis on the space. `production_equalSuperposition_eq` is the draft's own test case on `l^2(N, C)`, production exactly `log 2`, with `not_finiteDimensional_l2` checking the space. For a thermally occupied mode, what is proved is one statement per finite cut of its ensemble -- `production_le_truncEntropy` sharply, `eventually_production_le` in the limit -- together with `thermalMode_weight = 1 - x^N`, which shows no finite cut exhausts it. The inequality for `rho` itself is **not** proved and is not claimed: that step wants a trace-class entropy and its lower semicontinuity. The witness is no longer empty: a ground-state detector commutes with a thermal state and produces exactly zero (`thermalMode_production_eq_zero`), so `thermalRotated` presents the same state in a rotated ensemble and gets a strictly positive production (`thermalRotated_production_pos`) and a strictly positive heat floor (`thermalRotated_heat_pos`), with `production_pos_of_gram_mul_ne_zero` and `production_pos_iff` as the general criteria. In the mixed case the step from the Gram matrix's entropy to the state's is itself a theorem (`exists_matrixState_pinch_eq_joint`, via a Hermitian matrix square root), which also makes the production nonnegative (`production_nonneg`); what is not constructed is `rho` as an operator on `H`, which no statement needs |
| 8 | Every statement above has had an independent adversarial read, and every finding is acted on | **Done.** All four folding modules have been read; the reads are recorded on #305. The `CollapsePrice`/`WaitTime` read found a false borrowed claim, a one-sided bound sold as a bracket, and a stale READING that called a failed prediction untested -- all corrected. The nine-module quantum chain behind item 3 has now had its own read: no mathematical error, and five stale or overstated prose claims -- a surviving "out of reach" docstring, a false provenance sentence on this page, an "open" note in `Purification`, a dropped `k_B T`, and a tensor factor order written backwards in two places -- all corrected in the commit that records the read. The oscillator module of item 9 has now had its own read as well: no mathematical error in the Lean, and the Audit section's axiom prints are clean, but the prose carried a **false claim** -- that finitely many registrations leave a finite-rank state, refuted by the rank-monotonicity of pinching -- plus a unit slip (one bit written as one nat), a backwards justification in `joint`, a witness theorem that stated a Born entropy where the page claimed a production, and the unformalised Gram-to-operator step left unmarked. All are corrected or withdrawn above; the missing production corollary (`production_equalSuperposition_eq`) is now proved; and two of the gaps the read named -- the unformalised bridge and the unproved nonnegativity -- have since been closed rather than only marked. The thermal module of item 9 has had a read of its own, and it found the worst defect of the set: the one witness the section offered, a ground-state detector on a thermal mode, **commutes with the state**, so the inequality it was presented as testing read `0 <= H(p)`. It also found the title and two paragraphs overclaiming ("step 5 for a mode of infinite rank" when every object the inequality touches is a finite cut), the index `j` described as registrations when it runs over ensemble members, an "infinite rank" claim never witnessed, a self-contradicting "that reading was wrong", a dropped lower-semicontinuity sentence, a duplicated sentence spliced into this page, and a row still saying the thermal case was not covered. The empty witness is answered rather than removed: `thermalMode_production_eq_zero` now states its production is zero, `production_pos_of_gram_mul_ne_zero` gives a checkable strictness criterion, and `thermalRotated` is a witness the detector does not commute with. The rest are corrected above |

Two of these came back **failed**, and that is the useful part of writing them down:
items 5 and 6 were the page's headline claims a day ago. What survives is the heat
leg -- items 1, 2, 3, 4 and now 9 -- which never used a folding rate and is
untouched by the rate findings. Item 9 was half open when it was added, on the
reading that a mixed mode needs the entropy of a trace-class operator; that was a
shortcut, and redoing it from the premises closed it for every state of finite
rank, which is every state finitely many registrations can produce. What is left out of
item 9 is a real gap, not a phrasing: the thermal mode is covered cut by cut, with
the bounds converging, and the inequality for the idealised operator is still not
proved. Claiming otherwise is the mistake this page caught twice in two days.
Both reads are part of item 8 above, and the claims they corrected are corrected --
including a false sentence of this section's own, which the oscillator read caught
and which is now withdrawn in both places it appeared.

Item 9 was added after the owner pointed out that the ontology's oscillators are
infinitely dimensional, so a theorem about finite matrices settles nothing about
them. That is right, and it is the kind of thing this table exists to catch: items
2 and 3 were both marked done while the whole chain lived on the finite rung of the
repository's own dimension ladder.

## Related work elsewhere

This scope check compares the stated results and available module lists. None
of these projects is a dependency.

- [Reaction network theory](https://github.com/akutuva21/crnt-lean) studies how reaction structure constrains dynamics. [Chemistry foundations](https://github.com/FormalChem/FormalChem) includes stoichiometry and detailed balance. Both are relevant to conservation laws.
- [Computing with reaction networks](https://arxiv.org/abs/2607.13531) treats computation and population protocols, including limits of stochastic dynamics.
- [Quartet identifiability](https://github.com/vltanh/lean4-allman2023) and [quartet reconstruction](https://github.com/formal-phylogenetics/lean4-tob-qmc) concern tree structure inferred from gene topologies. The observations here are edge weights averaged across samples.
