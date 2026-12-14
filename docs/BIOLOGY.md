# Cell biology

Import [Unification.CellBio](../lean/mathlib/Unification/CellBio.lean) for the
whole section, or follow a link below for a narrower dependency. Each constraint
applies to models satisfying the hypotheses in that file.

| Layer | Existing modules | What follows | Next question |
| --- | --- | --- | --- |
| Chemistry and reaction networks | [Balance](../lean/mathlib/Unification/CellBio/Chemistry/Balance.lean), [kinetic cycle](../lean/mathlib/Unification/CellBio/Motors/KineticCycle.lean), [thermal bounds](../lean/mathlib/Unification/GibbsClausius.lean) | Detailed balance forces cycle closure. A strictly positive state distribution gives nonnegative entropy production. | Which compatible changes also respect irreversible steps? |
| Membranes and transport | [Membrane](../lean/mathlib/NeuroImaging/Bio/Membrane.lean), [cable](../lean/mathlib/NeuroImaging/Bio/Cable.lean), [diffusion](../lean/mathlib/NeuroImaging/Bio/Diffusion.lean), [transport](../lean/mathlib/Unification/RegistrationAssistedTransport.lean), [turnover](../lean/mathlib/Unification/ReceiverOnset/Turnover.lean) | A model transfer rate peaks at a specific driving energy. A trained receiver recovers in two steps after one slot is erased. With only one of three slots left, it cannot recover. | How does a pump change the passive equilibrium? |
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
Squaring the means before reconstruction can change the answer. With two edge
values $x,y$, the estimate minus the omitted sample’s square is $-(x-y)^2/2$.

## Can snapshots reveal the direction of a cycle?

A three-state ring with clockwise rate two and counterclockwise rate one
spends a third of its time in each state at stationarity. Swapping the rates
leaves that distribution unchanged and reverses the current from $1/3$ to
$-1/3$. Even perfect knowledge of all simultaneous state frequencies cannot
distinguish the two. The sign proof uses net current, which requires information about ordered transitions.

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
