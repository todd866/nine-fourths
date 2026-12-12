# Does a two-headed planarian remember how it got there?

[Levin and ingression](PLATONIC.md) · [Response bounds](../lean/mathlib/Speculative/Regeneration/Response.lean) · [Closed-loop result](../lean/mathlib/Speculative/Regeneration.lean) · [Reproduce the numbers](../checks/verify_regeneration.py)

[A separate local model](LOCAL_RING.md) shows how two passing signals can restore a one-site or two-site pattern. It also proves how much extra damage a detector can tolerate by using the order of events.

A planarian can look single-headed and later regenerate with two heads. Suppose two animals now look double-headed, but only one passed through this cryptic intermediate. Would they respond alike to a reset?

Two explanations lead to very different predictions. Becoming double-headed might select animals that already had a different susceptibility. Alternatively, the transition itself might change how an animal responds. A third possibility is a difference between populations, observation times or endpoints. The published aggregate results leave the key comparison open.

## The observations and the missing cell

The source is [Durant et al. (2017), Biophysical Journal 112, 2231–2243](https://doi.org/10.1016/j.bpj.2017.04.011). See [Figs. 1C, 4F and 5 and accompanying text](https://www.chrisfieldsresearch.com/bioelectric-epigenetics-BJ-2017.pdf) and [supplementary Figs. S1–S3](https://www.chrisfieldsresearch.com/bioelectric-epigenetics-BJ-2017-suppl.pdf). A denotes ordinary follow-up in water. B denotes the study's reset condition. A reset means a stable return to wild type, a stronger outcome than merely having one head at one observation.

| Starting history | Response | Symbol | Reported or derived rate |
|---|---|---|---:|
| Cryptic, single-headed | Becomes double-headed in A | $p$ | 23% of 155 |
| Cryptic, single-headed | Fails to reset in B | $b$ | 1% of 100 |
| Double-headed reference | Fails to reset in B | $d$ | 66% of 102 |
| Double-headed **via the cryptic route in A** | Fails to reset in B | $q$ | Unknown |

The B entries use the complements of the 99% and 34% stable wild-type rates shown in Fig. 5. The specific 23% in Fig. 1C differs from the schematic 25% in Fig. 5. The groups are separate. The source does not establish the proportion of the reference group that took the route of interest. Fig. S2 documents the mature anterior structures of double-headed animals of cryptic origin. Anatomy alone does not supply the missing response.

## Two predictions for the missing cell

Partition a common cryptic source population into those that would switch in A and those that would stay single-headed. Write $r$ and $s$ for their respective direct B failure risks. This assumes a common joint distribution of potential outcomes, allowing arbitrary dependence. It also requires comparable cohorts and endpoints. Then

$$
b = pr + (1-p)s, \qquad \max(0,b+p-1) \le pr \le \min(b,p).
$$

Every point in this interval is attainable when $0<p<1$. In particular, all direct failures can belong to the switchers.

* **Pure selection.** If susceptibility is preserved, $q=r\le b/p$. At the printed rates this gives at most $1/23$, about **4.35%**.
* **Common double-headed response.** If all routes yield the reference risk, $q=d$, about **66%**. Here the risk among switchers must have changed by at least **61.65 percentage points**.

Neither prediction is a measurement of $q$. More generally the two signed discrepancies satisfy

$$
(q-r)+(d-q)\ \ge\ d-b/p.
$$

The first term is the risk change among switchers. The second compares their later response with the reference. The sum leaves open how much each contributes. Even a large first term would require ruling out timing, attrition and other changes before assigning a biological cause. The [response proofs](../lean/mathlib/Speculative/Regeneration/Response.lean) cover the sharp interval, the trade-off, sensitivity to errors and the case of repeated selection.

There is also a prediction about **origins alone**. Suppose a fraction $w$ of the double-headed reference population followed the cryptic route and the remainder have an unknown risk $v$. If that route is comparable, $d=wq+(1-w)v$. Even if every other animal fails to reset, pure selection requires

$
w \le \frac{1-d}{1-b/p} .
$

At the printed rates this is **35.55%**. The ceiling is sharp when $0<p\le1$ and $0\le b<p$ with $b/p<d$. Take $q=b/p$ and set $v=(d-wq)/(1-w)$. The proof is `origin_share_iff`. This is a population statement. Below we ask what an actual count from the 102-animal table could tell us.

## Which changes must reach the record?

[The existing ingression model](PLATONIC.md) reads polynomial patterns of pair data. Changing the local clock origins leaves the update unchanged. The new result turns that invariance into a quantitative constraint.

Assume a fixed code, writer and risk function for each history. The risk function may depend on a fixed background for that history. Its only changing input is the registration update. For a finite population with nonnegative weights, count the weight $M$ of selected histories that both leave their original clock orbit and change the value of at least one closed-loop monomial in a pattern used by the reader. The identity of that monomial can differ across histories.

$$
M \ge pq-b.
$$

Why? If a risk changes, its update must differ. By `Platonic.ingress_eq_of_sameOrbit`, the difference cannot be a clock shift. If all supported closed-loop products agreed, evaluating every selected polynomial would give the same result and therefore the same update. On a history where something changes, the increase in a probability is at most one. Summing gives the bound. No nonzero-entry assumption is needed for this direction.

With weights normalised to one, $p$ is selected mass and $pq$ is later failure mass among the selected histories. The direct failure mass in those histories is at most $b$. If $q=d$ at the printed rates, the model requires changed loop products on at least **14.18% of the source population**, or **61.65% of switchers**. If $q$ is smaller, the lower bound falls. At $q\le b/p$ it gives no positive minimum.

If only the route share is available, `pooled_mass_bound` gives $w M \ge p(d+w-1)-wb$ using the mixture equation and $v\le 1$. A strictly positive right side would force a change under the reader assumptions even without a separate estimate of $q$.

The inference runs one way. Many changes to pair data can be invisible to this reader. Allow a different reader, or give it independent access to history, and a changed response need not imply changed loop products. The study did not measure the model's pair data. The theorem neither establishes a physical clock mechanism in tissue nor uses a turbulence exponent.

## What can incomplete origin records establish?

Suppose an archive links some outcomes to the route of interest. Let $f,s$ count known failures and resets on that route, and $u,v$ count failures and resets whose origins are unknown. Omit known other routes. No random-missingness assumption is needed for the following sample bounds.

If the final route size is unknown, assign every unlinked reset and no unlinked failures to get the smallest possible fraction. Reverse these assignments for the largest.

$$
\frac{f}{f+s+v}\ \le\ \widehat q\ \le\ \frac{f+u}{f+s+u}.
$$

These expressions apply to nonzero denominators. An empty route has no failure fraction. The checker handles the cases where every nonempty completion has the same outcome. If exactly $m$ unlinked outcomes belong to the route, the possible additional failures are every integer from $\max(0,m-v)$ to $\min(u,m)$. The Lean proofs `assigned_iff` and `assigned_extrema` certify both endpoints. The inequalities in `canFit_iff` and `fixed_size_iff` test compatibility with a given ceiling.

**Illustration, not recovered lineage data.** Assuming nearest whole-percent reporting, 34% of 102 implies 35 resets and 67 other outcomes. Suppose two failures were known to be from the cryptic route, with the other 100 origins unknown. The most favourable completion gives $2/37$ or 5.41%. If 40 of the unknowns were also known to belong to this route, the minimum rises to $7/42$ or 16.67%.

**Even an origin count without outcome links can help.** Suppose none of the 102 individual outcomes are linked to origins, but exactly $n$ are known to come through the cryptic route. At most 35 of them reset. For $n>0$ the lowest possible failure fraction is $\max(0,n-35)/n$. Lean's `route_count_iff` shows that the fraction can fit $1/23$ exactly when $n\le36$. At 37, at least two must have failed. This version uses the integer counts implied by rounding, so its threshold need not equal 35.55% of 102.

These are sample fractions. Exceeding a point prediction is not a statistical rejection.

### Sensitivity to sampling

Treat each count as binomial within its group. This assumption could fail because the paper pools replicates and outcomes may be related. For each calculation use three one-sided exact binomial limits, each with tail probability $0.05/3$. The union bound yields at least 95% simultaneous coverage for the three inputs under those assumptions. The two calculations have separate coverage statements. No independence between groups is needed for that step.

1. **Reference comparison.** Allow either 35 or 36 of 155 to account for the rounded 23%. The outward-rounded limits give $p\ge0.15788$, $b\le0.05897$, $d\ge0.54795$. Thus $d-b/p\ge0.1744$. This leaves $q$ unknown.
2. **Hypothetical origin table.** Replace the bound on $d$ with a bound on $q$. Use the smallest possible number of route failures and all 35 possible resets. The lower confidence limit increases with additional failures and decreases with additional resets. With 35 confirmed route failures it is 0.36849. With 36 it is 0.37613, above $0.05897/0.15788$. Thus **36** is the first count to clear this conservative criterion, compared with **two** for the point-rate arithmetic. This requires binomial sampling of the underlying route group conditional on its size, even if the archive lacks some labels. The count 36 is specific to this example and rule.

With only the number of route members known, the same second calculation covers the entire table. At 70 members, at least 35 must have failed. At 71, at least 36 must have failed. The latter is the first count that clears the conservative comparison. These thresholds assume the rounded counts above. No such origin count is asserted here.

| Hypothetical information available for the 102 animals | First count above the point ceiling | First count above the simultaneous binomial ceiling |
|---|---:|---:|
| Confirmed route failures, other origins unknown | 2 | 36 |
| Total route members, individual outcomes unlinked | 37 | 71 |

The script inverts binomial tails by integer arithmetic. See NIST on [binomial confidence limits](https://www.itl.nist.gov/div898/software/dataplot/refman2/auxillar/exacbici.htm) and [simultaneous bounds](https://www.itl.nist.gov/div898/handbook/prc/section4/prc473.htm). The comparisons are exploratory. They do not correct for choosing a question after inspecting the published data.

## Can a loop attain the bound while every individual edge looks the same?

Yes, in a constructed example. For each word $i$ from 0 to 9,999 let $g(i)=+1$ for $i<100$ and $-1$ otherwise. Give two directed edges opposite orientations and values $R$ and $R g(i)$, where $R$ is a uniform sign. Each edge by itself is equally likely to be positive or negative at **every** word. Their product is exactly $g(i)$ and is invariant under shifts of the two clock origins. The Lean proofs `single_edge` and `read_cycle` verify the two-value symmetry and the increment written by the existing registration model.

| Gate | Edges when the mask is +1 | Edges when the mask is −1 | Product for either mask |
|---|---|---|---:|
| Inside | (+1, +1) | (−1, −1) | +1 |
| Outside | (+1, −1) | (−1, +1) | −1 |

Select the first 2,300 words. Start with auxiliary label zero. Use the reversible map described below while keeping the mask fixed. The direct gate accepts the first 100 words. After the map it accepts the first 1,518. The only changed two-cycle products are on words 100 through 1,517 inclusive, as proved by `moved_iff`. That is exactly **1,418 of 10,000** words, attaining $pq-b$ for this example.

### What survives when the loop returns to its initial value?

The construction `loopEcho` computes the intermediate state, flips a separate output bit when the registered product is positive, then undoes the transport. Both the word **and the auxiliary label** return to their initial values. So do both edge values, since the mask stays fixed. With an initially clear bit, reading the original word directly would give 100 positive responses among the selected 2,300. Reading at the intermediate step gives 1,518. The final workspace is identical in the two cases. The output distinguishes them on exactly 1,418 words.

The proofs `echo_spec`, `echo_hits` and `echo_involutive` establish that the workspace is restored, that the transient computation produces the stated hits and that repeating the same operation restores even the output bit. The calculation is a reversible construction with a specified global transport rule. Whether local oscillator dynamics can implement this specific map remains open. [The ring construction](LOCAL_RING.md) instead proves distributed pattern readout directly from neighbour interactions.

An observer who can follow the same edge through time could detect flips. The equality concerns single-time marginal distributions. The example also retains information in the auxiliary coordinate. Returning the pattern to its initial value does not imply that a persistent outcome can be left without a record.

## How much hidden state does this require?

There are several different questions here.

* **Two fixed response modes.** A preparation-dependent mixture of two fixed response pairs gives collinear rows in the A/B table if each preparation uses the same mixture weights across contexts. At the nominal rates, including the double-headed A response of 100% in Fig. 1B, this would require a wild-type A risk of at least 21.82%, even with an unknown wild-type B risk. This conflicts with the schematic wild-type A response of zero. A single continuous coordinate with nonlinear readout can still fit the table. So can a bit with an additional shared random variable. The examples are in the proof and checker.
* **Reversible transport.** Give 10,000 equally weighted words a fixed B failure window of 100 positions. Select 2,300 words. Reaching a 66% failure fraction among them requires 1,518 distinguishable inputs to land in those positions. An injective map with a common auxiliary alphabet needs at least 16 labels since $15\times100<1518$. The involution `swapWord` attains 16 with a clean auxiliary register. This construction uses the displayed rates as exact model inputs. It places no lower bound on biological storage capacity.
* **Local visibility.** An index $i$ can be represented as $x$ and $i-x$ modulo 10,000. If $x$ is uniform at each fixed $i$, both components individually have the same uniform distribution for every index. Their sum reveals the index. The permutation `partner` supplies the symmetry. This example concerns encoding and does not supply a local dynamical implementation of the reversible map.

The W, C and D distinction already appears in the original paper. [Grodstein and Levin (2022)](https://doi.org/10.1089/bioe.2021.0036) develop a physiological model. [Blattner (2026, preprint)](https://doi.org/10.64898/2026.04.01.715890) describes a geometric model with a reduced scalar example. The contribution here is the route comparison and its conditional connection to invariant records. The most useful archival information would be outcomes by origin and replicate, with the follow-up and exclusions for each group.

## Verification

From the repository root, the first command runs the arithmetic checks and exhausts 160,000 inputs to the reversible map. The next three use hypothetical origin tables. The last command builds the new Lean modules once the repository's pinned packages are available.

```sh
python3 checks/verify_regeneration.py
python3 checks/verify_regeneration.py --table 2 0 65 35
python3 checks/verify_regeneration.py --table 2 0 65 35 --extra 40
python3 checks/verify_regeneration.py --table 0 0 67 35 --extra 37
(cd lean/mathlib && lake build Speculative.Regeneration)
```

The Lean statements concern algebra, finite assignments and the clock model. The empirical inputs, cohort assumptions and binomial calculation are separate.
