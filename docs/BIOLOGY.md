# Cell biology

Import [Unification.CellBio](../lean/mathlib/Unification/CellBio.lean) for the
whole section, or follow a link below for a narrower dependency. Each constraint
applies to models satisfying the hypotheses in that file.

| Layer | Existing modules | What follows | Next question |
| --- | --- | --- | --- |
| [Fungal partner choice](FUNGI.md#when-communication-groups-matter) | [Assortment](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean) | Under a two-route sampling law, the excess probability of two focal founders equals the within-group sampling probability times variance between groups. | How closely does communication predict realised pairing? |
| [Nuclear clock exchange](FUNGAL_ONTOLOGY.md#what-can-a-pooled-protein-trace-reveal) | [ClockExchange](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean) | A pooled measurement predicts its successor for every allocation exactly when both compartments retain the same fraction. | Can differences in retention reveal otherwise hidden exchange? |
| [Fungal individuality](FUNGAL_ONTOLOGY.md) | [ReproductiveUnit](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean) | Source groups and sampled pairs give identical total output but can predict opposite lineage changes. | At which level does output depend on composition? |
| [Fungal drift](FUNGI.md#how-often-can-drift-reverse-the-ranks) | [NeutralDrift](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean) | Remaining within-line variation bounds the discrepancy between a large reversal probability and a cross moment. | What determines the effective number of independent descendants? |
| [Shared environments](FUNGI.md#can-a-changing-environment-explain-the-reversals) | [SharedSchedule](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean) | Across a shared schedule of paired selection and switching, every pair of lines has the same rank orientation. | How much variation comes from drift or different encounters? |
| [Fungal rank reversals](FUNGI.md#can-one-frequency-forecast-cover-every-line) | [RankReversal](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean) | Shared paired-founder dynamics preserve rank. Two published lines reverse order even allowing errors below 14.5 percentage points at both times. | Does the *ham-8* mutation in line 16 account for the reversal? |
| [Snowflake yeast](FUNGI.md#when-do-more-fragments-compensate-for-a-delay) | [ClusterRenewal](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean) | After a uniform one-step delay, the viable recruitment multiplier must exceed the old growth factor to improve growth. | How do fragment size and age affect recruitment? |
| [Mycelial transport](FUNGI.md#which-way-does-the-cargo-move) | [NetFlow](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean) | Pooling bins can create apparent counterflow. Sharp load bounds decide when crossing counts certify net transport direction. | Are particle loads known separately in each direction? |
| [Tracked yeast cohorts](FUNGI.md#how-much-can-changing-membership-explain) | [TrackTurnover](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean), [PhaseWitness](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean) | Track overlap bounds the coherence loss explainable by membership changes. Equal harmonic magnitudes can give different slopes at fixed membership. | How reliable is label continuity when a cell disappears from the record? |
| [Yeast phase forecasts](FUNGI.md#can-the-second-harmonic-predict-the-next-change) | [PhaseDrift](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean) | The equal-frequency Kuramoto field fixes the instantaneous coherence slope from two oriented harmonics. Across three recordings this direction gives no consistent forecasting advantage over its rotated counterpart. | How much of the change remains once turnover and the imposed medium switches are accounted for? |
| [Budding yeast cell-cycle phases](FUNGI.md#what-a-single-synchrony-score-misses) | [PhaseHarmonics](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean) | The first two phase harmonics determine the mean and variance of pairwise alignment. Published frames can have nearly equal means and different variances. | How much variation is attributable to phase-estimation uncertainty? |
| [Fungal group size](FUNGI.md#can-changing-partners-explain-the-crossing) | [GroupYield](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean), [YieldContrast](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean) | With complete pairing and fixed type outputs, the yield gap cannot have opposite signs at two compositions, however partners are chosen. A triple response can equal a context-dependent pair response at every frequency. | Which independent observations distinguish group size from environmental effects? |
| [Fungal yield data](FUNGI.md#a-check-against-the-published-yields) | [YieldCurve](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean) | A fixed pair law constrains all mixed yields to one side of the endpoint chord. Published means cross it. | Which departures from the pair law can account for the shape? |
| Fungal signalling and assortment | [TipCoordination](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean), [PatchShare](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean) | Separate tip counts miss complementarity. In a linear yield model the variance of patch composition can reverse a lineage gain. | Can communication preferences explain patch variance? |
| [Fungal cooperation](FUNGI.md) | [PairOutput](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean) | With independent pairing and mutual advantage when rare, all mixed starts approach coexistence. Total spore output can fall as one lineage gains share. | How does partner choice change the equilibrium? |
| Chemistry and reaction networks | [Balance](../lean/mathlib/Unification/CellBio/Chemistry/Balance.lean), [kinetic cycle](../lean/mathlib/Unification/CellBio/Motors/KineticCycle.lean), [thermal bounds](../lean/mathlib/Unification/GibbsClausius.lean) | Detailed balance forces cycle closure. A strictly positive state distribution gives nonnegative entropy production. | Which compatible changes also respect irreversible steps? |
| Membranes and transport | [Membrane](../lean/mathlib/NeuroImaging/Bio/Membrane.lean), [cable](../lean/mathlib/NeuroImaging/Bio/Cable.lean), [diffusion](../lean/mathlib/NeuroImaging/Bio/Diffusion.lean), [transport](../lean/mathlib/Unification/RegistrationAssistedTransport.lean), [turnover](../lean/mathlib/Unification/ReceiverOnset/Turnover.lean) | A model transfer rate peaks at a specific driving energy. A trained receiver recovers in two steps after one slot is erased. With only one of three slots left, it cannot recover. | How does a pump change the passive equilibrium? |
| Protein folding | [Basin occupancy](../lean/mathlib/Unification/CellBio/Folding/Basin.lean), [delay coverage](../lean/mathlib/Unification/CellBio/Folding/DelayCoverage.lean) | An exact two-state law for every preparation requires equal next-step folded probabilities for states with the same label. | Which additional measurement best separates states with different exit probabilities? |
| Disordered exchange | [DisorderedExchange](../lean/mathlib/Unification/CellBio/Folding/DisorderedExchange.lean) | Partner residence and occupied service can differ. Matching visible transitions preserves responses to finite feedback tests. | Which challenges expose a change in the response? |
| Coordinated coverage | [CoordinatedCoverage](../lean/mathlib/Unification/CellBio/Folding/CoordinatedCoverage.lean) | With exactly uniform proper marginals, excluding the all-false assignment forces the odd parity law. In even populations it is the only such law that never empties either site. In odd populations every such law empties one with probability 2/2^n. | What survives when the marginals are only approximately uniform? |
| Functional identity | [JointRenewal](../lean/mathlib/Unification/CellBio/Folding/JointRenewal.lean) | Preserving the response law and meeting demand under arbitrary switching require both matching visible transitions and a common reserve bound. | Which changes of partner preserve service under load? |
| Continuing turnover | [RenewingIdentity](../lean/mathlib/Unification/CellBio/Folding/RenewingIdentity.lean) | A bounded rank that increases whenever a role keeps its occupant is equivalent to a uniform bound on uninterrupted tenure in supported transitions. | Can every role change hands while response and supply persist? |
| Motors | [All eight modules](../lean/mathlib/Unification/CellBio/Motors.lean) | The energy budget bounds torque and gives a minimum ion count per revolution. | Which measured loads violate the budget? |
| Codes and proofreading | [Copying](../lean/mathlib/Unification/CodesFromCollisions.lean), [proofreading](../lean/mathlib/Unification/RegistrationAssistedTransport.lean), [timing](../lean/mathlib/Unification/CodeTiming.lean), [geometry](../lean/mathlib/Unification/CodeLayerGeometry.lean), [shadow](../lean/mathlib/Unification/CodeShadow.lean) | Repeated discrimination reduces error geometrically in the stated model. A target error places a lower bound on free energy. | What changes with correlated copying errors? |
| Sensing and feedback | [Feedback](../lean/mathlib/Unification/FeedbackBound.lean), [receivers](../lean/mathlib/Unification/ReceiverOnset.lean), [Classical](../lean/mathlib/Unification/Signalling/Classical.lean), [Record](../lean/mathlib/Unification/Signalling/Record.lean), [SelfOpaque](../lean/mathlib/Unification/Signalling/SelfOpaque.lean) | Mutual information bounds the work advantage available from feedback under the finite protocol assumptions. | When can two sensors share that advantage? |
| Regulatory networks | [Population means](../lean/mathlib/Unification/CellBio/Networks/AggregateRecord.lean), [circulation](../lean/mathlib/Unification/CellBio/Networks/Circulation.lean), [message passing](../lean/mathlib/Unification/CellBio/Networks/MessagePassing.lean), [search](../lean/mathlib/Unification/CellBio/Networks/SubnetworkSearch.lean) | Means and omissions recover individuals. The mean alone leaves a full network free for each additional sample. | Test larger searches against exhaustive results. |
| Multicellular life and ageing | [ComplexityProfile](../lean/mathlib/Unification/Multicellular/ComplexityProfile.lean), [Contract](../lean/mathlib/Unification/Multicellular/Contract.lean), [Surveillance](../lean/mathlib/Unification/Multicellular/Surveillance.lean), [Ageing](../lean/mathlib/Unification/Multicellular/Ageing.lean), [HonestLimit](../lean/mathlib/Unification/Multicellular/HonestLimit.lean) | A lagging marker can stay above a threshold after the underlying declining quantity crosses it. | Which paired measurements reveal the decline? |
| Origins | [Wet–dry cycles](../lean/mathlib/Unification/CellBio/Origins/WetDry.lean), [code formation](../lean/mathlib/Unification/CodeOrigin.lean) | Positive carry-over and constant positive yield give strict accumulation from zero. Complete washout resets the stock. | What changes if yield depends on the stock? |
| Neural imaging | [Biological physics](../lean/mathlib/NeuroImaging/Bio.lean) | The diffusion and vascular models relate physiological parameters to measurable signals. | Which parameter changes leave the signal unchanged? |
| Population change | [Selection](../lean/mathlib/Unification/Anthro/Price.lean), [replicator dynamics](../lean/mathlib/Games/Replicator.lean), [cyclic competition](../lean/mathlib/Games/RockPaperScissors.lean) | The change in a mean trait splits into selection and transmission terms. | Can distinct mixtures produce the same trend? |
| Statistics audit | [Blind-spot library](../lean/mathlib/Unification/StatAudit.lean), [registry](../audit/statistics/registry.json), [guide](../audit/statistics/README.md) | Proper-subset marginals miss parity constraints, group means miss individual sign, stationary snapshots miss cycle current and direction, zero product-moment correlation misses parabolic dependence, and proportional likelihoods give different tail p-values under different stopping rules. | Which extra observables or design constraints close each blind spot? |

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

## Related work elsewhere

This scope check compares the stated results and available module lists. None
of these projects is a dependency.

- [Reaction network theory](https://github.com/akutuva21/crnt-lean) studies how reaction structure constrains dynamics. [Chemistry foundations](https://github.com/FormalChem/FormalChem) includes stoichiometry and detailed balance. Both are relevant to conservation laws.
- [Computing with reaction networks](https://arxiv.org/abs/2607.13531) treats computation and population protocols, including limits of stochastic dynamics.
- [Quartet identifiability](https://github.com/vltanh/lean4-allman2023) and [quartet reconstruction](https://github.com/formal-phylogenetics/lean4-tob-qmc) concern tree structure inferred from gene topologies. The observations here are edge weights averaged across samples.
