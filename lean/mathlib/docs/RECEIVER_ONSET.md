# Formation of a selective receiver

Can a contact whose initial response is zero acquire a specific response, use it to maintain the organisation that produced it, and pass it on? This model gives an existence result. Two founders can obey identical laws and acquire different receptive fields. They subsequently respond differently to an identical stimulus. At a stipulated division, the two descendants can each rebuild the founder's receptive field from half its signed contact amplitude.

## The contact

Let $x$ be a local activity, $y$ a remote activity and $r$ the efficacy of their contact. All three are real. Write $C(z)=\max(-1,\min(1,z))$. The free update is

$$
(x',y',r')=\big(C(x/2+4yr),\ C(y/2+4xr),\ C(r/2+4xy)\big).
$$

At $r=0$, neither activity steers the other. Two active carriers can still change the contact through their product $xy$. Once $r$ forms, it changes both activities, which in turn regenerate it. The factors $1/2$ and $4$, saturation, and the ability of the contact to deform are constitutive assumptions. The model starts with available activity. It supplies no teaching signal or target receiver during free evolution.

The reciprocal product has a precedent in continuous structural-balance dynamics, where the sign of a triad product determines balance. Here the acquisition basin, input selectivity, return-path intervention and partition at division are the quantities being proved. [Kułakowski, Gawroński and Gronek (2005)](https://doi.org/10.1142/S012918310500742X)

## What forms

For $3/4\leq x,y\leq1$ and $|r|\leq1/256$, two free updates give $(1,1,1)$ exactly. Reversing the initial sign of one carrier reverses the learned sign. There is also an open neighbourhood of failure. When all three magnitudes are initially at most $m\leq1/16$, their common bound after $n$ steps is $m(3/4)^n$. These bounds leave the basin boundary open.

For directional selectivity, let $y,r$ be vectors in a real inner-product space and keep $x$ scalar. The first update uses $4\langle y,r\rangle$. The vector updates use $4xr$ and $4xy$, respectively, added to half the previous vector before radial saturation at unit norm. From any $(x,v,0)$ with $x$ and $\lVert v\rVert$ in $[3/4,1]$, the receiver after two updates is $v/\lVert v\rVert$. The law commutes with every linear isometry. The initial relative activity supplies the direction. The law supplies the capacity to acquire one.

After acquisition, reset both carriers and apply the same weak probes to two receivers. Responses are the local activity after one actual update.

| Founder's input direction | Probe along $u$ | Probe along $v$ |
| --- | ---: | ---: |
| Unit direction $u$ | $1/2$ | $0$ |
| Orthogonal unit direction $v$ | $0$ | $1/2$ |

The probes have magnitude $1/8$. More generally, a formed receiver is silent exactly on the hyperplane perpendicular to its acquired direction. This crossover distinguishes selectivity from a change in overall gain. The raw influence $q\mapsto4\langle r,q\rangle$ starts at rank zero. The acquired direction defines a rank-one linear channel and instantiates the existing `CodeShadow.CodeLayer` interface. The physical output also includes the local activity and saturation. The result supplies the channel component of H2. The remaining hypotheses on a turbulent whole, registration and cost require separate arguments.

## Persistence and inheritance

| Intervention | Lean result |
| --- | --- |
| Remove only the influence of $r$ on the carriers. | The contact still forms at full amplitude after the first update from $(1,1,0)$. It then decays to zero. Reciprocal feedback accounts for lasting retention. |
| Counterbalance two-port exposure histories and insert an identical neutral interval. | Each individual port has the same multiset of complete traces across classes. The same one-sided cue gives $+1$ in both aligned histories and $-1$ in both opposed histories. |
| Replace one scalar coordinate with zero. | Two free updates restore any of the four organised corners. Any finite replacement sequence works given two repair updates between events. Simultaneous loss of two coordinates leaves the system on an axis. |
| Update the scalar coordinates one at a time. | Acquisition holds within nine events if each of three successive sweeps visits all three coordinates once, in any order. Eight can be insufficient. Delaying the first receiver update for six carrier updates can keep the receiver at or below $1/8$ thereafter. |
| Partition an acquired vector receiver equally. | The parent keeps its carriers. The daughter starts with $x=1$, $y=0$ and half the parent's receiver. The two shares sum to the original receiver at division. Free updates regenerate the same directional response throughout every finite line of descent. Withhold the share from a scalar daughter and its activity halves each step while its receiver stays zero. |

The times here are counts of update events. Exact direction inheritance uses a noise-free state space. The two-direction crossover already works in a real plane. The model assumes an existing deformable contact, bounded modes and a resource-bearing daughter at each imposed division. It leaves the physical origin of those components, autonomous division, construction costs, and differential reproduction open. No molecular realisation or thermodynamic cost follows from the recurrence.

## Verification

From `ontology/formal-mathlib`, run `lake build Unification.ReceiverOnset` for this result or `bash verify.sh` for the full spine. The public declarations include `Directional.form_from_vector`, `Directional.evolve_isometry`, `Directional.orthogonal_histories_select_probes`, `Directional.direction_persists_through_partition` and `Directional.formed_channel_cells` in the `Unification.ReceiverOnset` namespace.

The [deposited-feedback extension](DEPOSITED_FEEDBACK.md) follows the same law into moving phase families and compares it with gravitational growth and stellar enrichment.
