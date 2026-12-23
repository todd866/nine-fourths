# What counts as one fungus?

In *Neurospora crassa* many nuclei can share a cytoplasm and a circadian
rhythm while contributing to different groups of offspring. A clock, a
transport network and a reproductive individual can each have a different
boundary. The question for a model is which boundary governs the event
being explained.

This is a selective map of primary studies and a proposed interpretation.
The [mathematical guide](FUNGI.md) gives the assumptions, numerical checks
and counterexamples. Results from different species and studies are kept
separate. No single recording follows all these processes together.

## What has actually been followed?

| Process | Molecular or population evidence | What remains unresolved |
|---|---|---|
| Rhythm before contact | In *N. crassa*, fluorescent EOP-1 repeatedly localised to the tip of isolated germlings as well as interacting ones. Interacting partners alternated recruitment, with a cycle of roughly eight minutes per cell. EOP-1 binds SO, but SO stayed in the cytoplasm in isolated germlings. [EOP-1 study, Figs 1, 4 and 5](https://doi.org/10.1371/journal.pgen.1012087) | A period alone cannot tell us whether another cell is participating. Published models already couple two tips: [Goryachev et al.](https://doi.org/10.1002/bies.201100135) for alternation in *N. crassa*, and [Wernet et al.](https://doi.org/10.7554/eLife.83310) for the isolated rhythm, entrainment and alternation in *Arthrobotrys flagrans*. The EOP-1 authors leave open whether such a model still fits *N. crassa*. |
| Partner recognition | [MAK-2 and SO imaging](https://doi.org/10.1073/pnas.0907039106) resolves alternating recruitment. [DOC-1 and DOC-2 genetics](https://pubmed.ncbi.nlm.nih.gov/27077707/) relates communication groups to molecular identity. | Localisation is observable. The interpretation of each phase as sending or receiving is a mechanistic model. |
| Contact and fusion | [CWR-1 and CWR-2](https://pubmed.ncbi.nlm.nih.gov/31474536/) provide a compatibility check at cell-wall remodelling in *N. crassa*. | Approach does not guarantee fusion. A graph that records only encounters loses this distinction. |
| Internal boundaries | In *Aspergillus oryzae*, [Woronin bodies dynamically close septal pores](https://pubmed.ncbi.nlm.nih.gov/23106143/), contributing to differences between hyphae. [Calcium imaging](https://pubmed.ncbi.nlm.nih.gov/36896124/) in *A. nidulans* shows local responses in a mycelial network. | Anatomical continuity does not specify which signals travel how far. Calcium dynamics alone do not demonstrate ephaptic transmission. |
| A shared daily clock | In *N. crassa*, [single-molecule RNA observations](https://pmc.ncbi.nlm.nih.gov/articles/PMC9351534/) resolve the local distribution of clock transcripts. [Live protein imaging](https://pubmed.ncbi.nlm.nih.gov/42154498/) finds synchronous cycles of nuclear FRQ localisation despite heterogeneous frq expression, and exchange of clock components among nuclei. | A uniform protein rhythm can coexist with variable transcription. A model should reproduce both readings at once. |
| Nuclear ancestry | [Nuclear tracking](https://pmc.ncbi.nlm.nih.gov/articles/PMC3740868/) documents movement and mixing in *N. crassa*. [Ma et al.](https://doi.org/10.1098/rspb.2015.2470) infer reproductive units from the distribution of nuclear types among spores. | Motion through a common network does not determine which nuclei are inherited together. |
| Transport and trade | [Pulsatile tracer movement](https://markfricker.org/wp-content/uploads/2015/12/tlalka_et_al-2002-new_phytologist-153-173.pdf) in *Phanerochaete velutina*, [bidirectional traffic](https://doi.org/10.1038/s41586-025-08614-x) in mycorrhizal fungi and [partner-dependent resource allocation](https://pubmed.ncbi.nlm.nih.gov/21836016/) address different aspects of transport. | A local speed, a net delivery and an exchange between partners require different observations. |
| Memory | In budding yeast, [a cytoplasmically transmitted enzyme](https://doi.org/10.1016/j.cub.2007.10.044) contributes to more rapid GAL reactivation after previous exposure. | A lasting response can have an identifiable molecular carrier. Whether a relationship learned between organisms persists through a similar mechanism remains open. |
| Collective reproduction | [Snowflake yeast](https://doi.org/10.1073/pnas.1115323109) produce daughter clusters. In *N. crassa*, [lineage success and colony yield](https://doi.org/10.1038/s41467-021-21050-5) can move in opposite directions. | A change in abundance needs a specified unit, denominator and time horizon. |

## Thesis — the individual depends on the process

Model a fungal system as a population of compartments, nuclei and partners
in an environment. For each state keep local molecular activity, the
connections that currently pass each kind of material, retained molecular
state, and the distribution of descendants. The physical layout constrains
the connections. It does not fix them. Let the following relations vary
independently until evidence links them.

* Which sites influence one another's phase?
* Which sites exchange a particular molecule?
* Which sites share a response to a later signal?
* Which nuclei leave descendants together?

These relations can overlap without forming disjoint groups. A pairwise
influence can be directed. A shared descendant can involve several nuclei.
The first modelling task is to specify the relation for each output.
A code in the stronger sense proposed here requires a retained distinction,
a reader whose later response depends on it, and an environment in which
the distinction has consequences. Mere synchrony does not establish those
three conditions.

Consider two clocks. A germling can keep its own cycle and align its
recruitment with a partner. Within a syncytium, diffusing clock proteins
can coordinate nuclear localisation despite variable local production.
A common measure of synchrony could hide the difference. These studies
do not track the same oscillator across scales.

## A measurable distinction between two candidate individuals

[ReproductiveUnit](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean)
compares two uses of the same output law. The motivation is the difference
between sample and two-nucleus spore heterozygosity in Ma et al. The
following is an idealised sampling model, not a reanalysis of their counts.

Let x be the focal nuclear fraction in a source group, m its weighted mean
and V its weighted variance. Select a group, then draw two nuclei independently
within it. The probability h of an unlike pair satisfies

    2m(1 − m) − h = 2V.

This identity requires matching weights and independent sampling within
groups. Correlated packaging or unequal contributions to the two samples
can also affect the contrast. Even with the assumed sampling, the two
moments need not identify the number or physical extent of groups.

Now let the [patch output law](FUNGI.md#what-changes-when-founders-occupy-different-patches)
act either on the source composition or on the fraction in each drawn pair.
Both descriptions give total output B − cm. The focal output in the
source model exceeds the pair model by (c + k)h/4 when this quantity
is positive. The nonlinear output term makes the difference.

| Common observation or prediction | Source as unit | Pair as unit |
|---|---:|---:|
| Starting focal share | 1/2 | 1/2 |
| Unlike-pair frequency | 1/4 | 1/4 |
| Total output | 7/2 | 7/2 |
| Next focal share | 15/28 | 27/56 |

The example gives source fractions 0, 1/2 and 1 weights 1/4, 1/2 and
1/4 respectively, with B = 4, c = 1 and k = 2. The numbers are constructed.
The next share rises in one model and falls in the other. Where the
output law acts matters even when the composition, sampling law, output
coefficients and total production agree.

## What can a pooled protein trace reveal?

[Live imaging in Neurospora](https://pubmed.ncbi.nlm.nih.gov/42154498/)
found heterogeneous expression of the clock gene *frq*, synchronous
nuclear localisation of its protein FRQ and exchange of clock components.
These are three distinct observations. Consider what would survive if
only the total nuclear signal were retained.

[ClockExchange](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean)
isolates one process. Two nuclei initially contain amounts x and y.
In a short interval without synthesis each retains a fraction a or b
of its starting amount, with an additional net transfer q(x − y) from
the first to the second. Take 0 ≤ q ≤ min(a,b) and a,b ≤ 1. The first
total after the update is ax + by for every q.

* With equal retention, the total after n intervals is aⁿ(x + y).
  The difference is (a − 2q)ⁿ(x − y). For a = 1, a pair starting at
  (1,0) can stay there, equalise in one step or swap places at every
  step. The pooled trace is constantly one in all three cases.
* With unequal known retention, two successive totals determine both
  initial amounts. Changing the transfer coefficient from r to q changes
  the third total by (b − a)(q − r)(x − y). A difference in retention
  makes internal exchange visible when the starting amounts differ.
  Near equal retention the reconstruction amplifies measurement error.

This directly applies the physics library's kernel criterion. The hidden
difference (1,−1) stays hidden precisely when a = b. Under that condition
even an arbitrarily long exact total cannot distinguish persistent
heterogeneity from complete mixing. The example models redistribution
during a fixed interval. It leaves synthesis, feedback, cytoplasmic
storage and the origin of the daily rhythm open. The coefficients are
illustrative. [Exact arithmetic checks](../checks/verify_fungal_exchange.py)
cover 1,375 traces.

## Comparison with the physics model

The [physics premises](ONTOLOGY.md) describe a reversible whole, local
registration and finite records. Keep four comparisons separate.

1. **Prediction.** [ShadowClosure](../lean/mathlib/Unification/ShadowClosure.lean)
   gives a kernel criterion for a linear readout under linear dynamics.
   Here two candidate nonlinear laws produce the same current readings
   and different successors. This is ambiguity across models. The
   [phase witness](FUNGI.md#can-the-second-harmonic-predict-the-next-change)
   instead holds a law fixed and changes the hidden state. Neither
   argument requires infinitely many degrees of freedom.
2. **Registration.** [ExchangeSpace](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/ExchangeSpace.lean)
   (now in the workshop repository) asks whether the earlier reading can be recovered from the later one.
   Forecasting asks the converse. A record that fails to predict the
   future need not have erased the past. A microscopy frame counts an
   observer's sample. A cell's own registration would require a change
   in what the cell subsequently does.
3. **Oscillation.** The observations constrain phase order, molecular
   exchange and delay. The physics model still needs to explain how its
   modes generate those couplings. The observed periods do not select
   a prime spectrum. An open biochemical oscillator with protein exchange
   is a concrete competing account.
4. **Cost.** [CommitmentRecord](../lean/mathlib/Unification/Signalling/Record.lean)
   makes a thermodynamic process an explicit premise. The fungal records
   here supply neither an erasure protocol nor a mapping from molecular
   work to a matrix multiplication problem. They do not establish a
   nine-fourths efficiency exponent.

A useful comparison would require one model to explain the onset of
alternation while preserving the isolated rhythm (Wernet et al. do this for
*A. flagrans*), and another to explain how much nuclear variation survives
protein sharing. Compare them with the observed changes at both scales. If
local exchange suffices, any additional substrate proposal must identify a
further consequence. If a model fails, first locate the failure in the
interaction law, the assumed unit or the observation map. Only then ask
whether the underlying physics needs to change.
