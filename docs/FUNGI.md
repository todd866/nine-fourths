# Fungal coordination and reproductive conflict

[What counts as one fungus?](FUNGAL_ONTOLOGY.md) connects the molecular studies to the physics assumptions.

In *Neurospora crassa*, a lineage can gain a larger share of a shrinking
spore pool. To compare success across scales, retain both the fraction of
spores assigned to a lineage and the colony's total output. To compare
signalling across partners, retain which observations occurred together.
A separate activity count for each tip loses that information.

For population data, see the [yield comparison](#a-check-against-the-published-yields).
For budding yeast, see the [phase records](#what-a-single-synchrony-score-misses),
[tracking analysis](#how-much-can-changing-membership-explain) and
[forecast comparison](#retrospective-forecast-comparison).

For snowflake yeast, see [fragmentation and recruitment](#when-do-more-fragments-compensate-for-a-delay).
For mycorrhizal networks, see [particle traffic and cargo](#which-way-does-the-cargo-move).

For changes across transfers, see [rank reversals](#can-one-frequency-forecast-cover-every-line),
[shared environments](#can-a-changing-environment-explain-the-reversals),
[neutral drift](#how-often-can-drift-reverse-the-ranks) and
[selection with drift](#what-if-selection-brings-the-lines-closer).

[Reproduce the comparisons](#reproducing-the-comparisons) or browse the
[Lean modules](../lean/mathlib/Unification/CellBio/Fungi).

## Observations

| Scale | Reported result | Distinction to retain |
| --- | --- | --- |
| Cell tips | [Fleissner et al. (2009)](https://doi.org/10.1073/pnas.0907039106) observed alternating recruitment of MAK-2 and SO during communication between germlings. | Protein localisation at one tip and its timing relative to the partner |
| Partner choice | [Heller et al. (2016)](https://doi.org/10.1371/journal.pbio.1002431) identified communication groups among wild isolates. | Pre-contact communication, genealogical relatedness and compatibility after fusion |
| Colony | [Bastiaans et al. (2016)](https://doi.org/10.1038/ncomms11435) found that higher relatedness protected cooperation over generations. | Composition within colonies and differences between colonies |
| Population | [Somatic deficiency causes reproductive parasitism in a fungus (2021), Fig. 1](https://doi.org/10.1038/s41467-021-21050-5) reports that a knockout of *so*, the gene for the SO tip protein in the first row, gains share up to about 30% initial frequency and loses share at higher frequencies. Total spore yield declined as its initial frequency rose. | Starting mixture, share among descendants and absolute output |

The last comparison uses the whole competition mixture. A nuclear fraction
inside a fused mycelium has a different denominator. The reported crossover
belongs to that comparison. It supplies no universal constant for fungi.

## What two tip records can tell us

[TipCoordination](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean)
uses a common observation window. If each tip is active at two of four
ticks, they can be active together every time or take turns perfectly.
For activity sets A and B the number of ticks with exactly one active tip
is |A| + |B| − 2|A ∩ B|. It cannot exceed either the total active count or
the total inactive count. One consequence on paper is that reordering paired ticks preserves this number,
so an alternating sequence and two long blocks can score equally well.
The statistic tests complementarity. A test of switching needs temporal order.

## A model of frequency dependence

[PairOutput](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean)
assumes independent random partners and pooling of expected outputs.
The entries give output per founder.

| Founder | A partner | B partner |
| --- | ---: | ---: |
| A | a | b |
| B | c | d |

At B fraction x, expected output per founder is
W(x) = a(1−x)² + (b+c)x(1−x) + dx². In B to A odds r = x/(1−x),
the next odds are r(c+dr)/(a+br). Suppose outputs are positive, c > a
and b > d. Each type then has the higher expected output when rare.
The equilibrium odds are z = (c−a)/(b−d). Each round multiplies the
signed distance from z by (a+dr)/(a+br), strictly between zero and one.
Along the trajectory this factor is bounded above by its value at the
smaller of the starting and equilibrium odds. Lean proves convergence in odds for
every mixed start. The factor also shows why the trajectory cannot cross
the equilibrium. Converting odds back to fractions via r/(1+r) preserves
the limit. Pure starts lie outside the convergence theorem. They remain
pure by direct counting because the model has no mutation or immigration.

A separate condition, 2d < b+c ≤ 2a, makes W strictly decreasing.
For example, take (a,b,c,d) = (4,2,5,1). Starting at one quarter B,
the next fraction is 8/29 and the limiting fraction is one half.
Expected output falls from 29/8 towards 3. These numbers illustrate
the model. They were chosen independently of the reported crossover.

## What changes when founders occupy different patches?

[PatchShare](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean)
considers a separate model. Give each patch weight proportional to its
starting size. Let x denote its focal fraction, m the weighted mean across
patches and V the weighted variance. Suppose the patch produces B − cx
units per founder and the focal lineage receives x(B − cx) + kx(1 − x).
Only use parameters for which both lineages have nonnegative output in
each patch and pooled output is positive.

After pooling, the focal fraction rises exactly when

**k m(1 − m) > (k + c) V.**

At fixed m and positive k and c, variation between patches reduces the
within-patch gain from mixed membership and gives less weight among
descendants to patches with many focal founders. Both effects enter the
same threshold. For two equally large patches with B = 4, c = 2 and k = 1,
the starting mean is one half in both rows.

| Initial fractions | Variance | Pooled focal fraction |
| --- | ---: | ---: |
| 1/4 and 3/4 | 1/16 | 25/48 |
| 1/8 and 7/8 | 9/64 | 85/192 |

These are illustrative calculations. Patch variance is a property of the
initial distribution. The model does not derive it from tip recognition.

## When communication groups matter

[Assortment](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean)
connects partner choice to the patch comparison. Draw the first founder
at random. With probability p, draw the second independently from the
first founder’s communication group. Otherwise draw independently from
the whole population. Each pair forms a patch. This is a proposed sampling
law. Heller et al. report cross-group communication, including a group
(CG4) that interacts with two others (CG2 and CG3). A group label alone
cannot specify the probability of forming a pair.

Let m be the population fraction of the focal lineage and G the variance
of that fraction across communication groups, weighted by group size.
The probability that both founders are focal is m² + pG. The variance
of the focal fraction **among pairs** is therefore [m(1−m) + pG]/2.
The distinction matters even under random pairing, which leaves a
sampling variance of m(1−m)/2. Substituting in the patch result gives
the exact condition for an increase in focal share,

**(k − c)m(1 − m) > (k + c)pG.**

When every group has the same composition, preference has no effect on
this comparison. For two equally common groups with focal fractions 1/6
and 5/6, take B = 2, c = 1 and k = 2. The next share is 1/2 + (3 − 4p)/36.
It rises to 7/12 under random pairing and falls to 17/36 under exclusive
within-group pairing. The direction changes at p = 3/4. This example
holds the composition of the groups fixed for one round. It does not
predict how those groups form or persist.

## A check against the published yields

[YieldCurve](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean)
gives a diagnostic for the independent pairing model. Let L(x) be the
straight line joining the two pure-population yields. For fixed outputs,

**W(x) − L(x) = x(1 − x)[(c − a) + (b − d)].**

Here a, b, c and d have the meanings in the paired-founder table.
Both lineages having an advantage when rare puts every interior yield
above the line. With fixed pair outputs, a linear yield cannot give both strict advantages.
Even without those advantages, the difference cannot change sign inside
the interval. Conversely, redistributing a mixed pair’s output between
the two lineages can reverse their relative success without changing
any total yield. A declining yield alone cannot diagnose exploitation.

The [published source workbook](https://media.springernature.com/original/springer-static/esm/art%3A10.1038%2Fs41467-021-21050-5/MediaObjects/41467_2021_21050_MOESM6_ESM.xlsx)
contains a main sheet named **Figure 1b** and a separate inset. The
[reproduction script](../checks/verify_fungal_yields.py) checks the
workbook digest and uses the main sheet only. It uses the recorded
starting fractions and the reported yield scale. Six of nine interior
means lie below the endpoint line and three above. The observed means
therefore cannot be interpolated exactly by a single fixed pair law.

For each mean y with plotted half-width h, allow y to range from y − h
to y + h. Vary both endpoint means over their own bars as well. The
following are all the interior points whose gap retains its sign.

| Starting fraction | Mean minus line | Smallest gap | Largest gap |
| ---: | ---: | ---: | ---: |
| 0.25373 | −0.74540 | −1.44354 | −0.04726 |
| 0.49223 | −0.25212 | −0.48752 | −0.01671 |
| 0.78502 | +0.28469 | +0.00871 | +0.56067 |

These are sensitivity ranges at fixed starting fractions. The authors
report pointwise 95% confidence intervals from three biological replicates.
The ranges share endpoints and have no assigned simultaneous confidence
level. The comparison neither rejects a population law at a specified
significance level nor identifies a cause of the departures. In particular,
the linear patch yield above also cannot reproduce the observed curvature
at fixed m, even if pairing changes. A richer yield model would need an
independent biological justification.

## Can changing partners explain the crossing?

[GroupYield](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean)
allows any distribution of pair types at each frequency. Suppose every
founder enters one equally weighted pair. Write v for the fraction of
pairs that are mixed and h for mean output per founder in a mixed pair.
Conservation fixes the two pure-pair fractions at 1 − x − v/2 and x − v/2.
Subtracting the endpoint line gives

**W(x) − L(x) = v [h − (a + d)/2].**

Even if v changes arbitrarily with composition, it cannot be negative.
So changing partners alone cannot explain a crossing with fixed outputs.
Unpaired founders, different contributions per patch, and a changing
environment can all take a population outside these assumptions.

### How much flexibility is needed?

Compare two descriptive models on the 11 main Figure 1b means. Within
each model, founders are independent draws and the mean yield conditional
on group composition is fixed. Each candidate curve gets a score equal
to its largest absolute deviation from a reported mean divided by that
point’s error-bar half-width. A score of one just reaches a bar.

| Independent draws | Lowest possible score | Conditional yields from zero to all focal founders |
| --- | ---: | --- |
| Two | 1.328625180 | 4.28466, 2.42200, 0.51770 |
| Three | 0.999167323 | 4.64734, 2.29940, 2.17318, 0.50504 |

The best quadratic needs bars about 33% wider. The cubic fits with only
0.083% of a bar to spare at its tightest points. This is an in-sample
comparison using the printed numbers as given. It is sensitive to rounding
and cannot establish a biological group size or predict a new sample.

[YieldContrast](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean)
proves a lower bound. Choose signed weights whose weighted sum against
each composition probability vanishes. Every predicted curve then has
weighted sum zero. If y denotes the reported means and e their bar
half-widths, every score is at least |Σ wᵢ yᵢ| / Σ |wᵢ| eᵢ when the
denominator is positive.

The [exact arithmetic check](../checks/verify_fungal_contrast.py) verifies
these cancellations on four frequencies for pairs and five for triples.
It then finds nonnegative conditional yields attaining the respective
lower bounds across all 11 frequencies. Lean checks the general triple
identity and error inequality. Python checks the workbook arithmetic.
From the repository root run `python3 checks/verify_fungal_contrast.py`.
The script accepts the original workbook path as an optional argument
and verifies its digest before reading it.

### A separate experiment in the same paper

The authors describe the Figure 1b inset as a separate experiment.
After fitting both curves on the main panel, the script reads the
**Figure 1b (insert)** sheet and evaluates the same coefficients on its
ten frequencies. Each point uses the inset’s own error bar.

| Main-panel fit | Inset means within one half-width of the prediction | Largest deviation in half-widths |
| --- | ---: | ---: |
| Quadratic | 8 of 10 | 1.98107 |
| Cubic | 7 of 10 | 2.19693 |

All eight interior inset means lie below the line joining the inset’s own
endpoints. All eight sensitivity ranges include zero. The inset samples
a narrower range of mixtures, so it cannot settle the high-frequency
crossing seen in the main panel. Without recalibration for differences between experiments, the cubic
from the main panel performed worse on both inset measures. This retrospective check offers no
basis for inferring a three-founder mechanism.

### Why a cubic cannot identify the mechanism

For triple outputs a, b, c, d in order of focal founder count, let a mixed
pair instead have mean output

**h(x) = [(1 − x)(3b − a) + x(3c − d)] / 2.**

With the same pure yields a and d, independent pairs reproduce the full
triple curve at every x. In the fitted example this mixed output stays
positive. Group size and the response of a mixed pair to its surroundings
are therefore distinct explanations of the same aggregate observation.
An independent record of local group composition and its associated output
would help separate them.

## What a single synchrony score misses

A second example comes from budding yeast, *Saccharomyces cerevisiae*.
[Perrino et al. (2021)](https://doi.org/10.1038/s41467-021-22689-w)
used a computer to switch the growth medium and so synchronise engineered
cells, and tracked the result with estimated cell-cycle phases. In their
Figure 4, panels f–j and p–t are feedback-controlled runs. Panels k–o had
fixed pulses every 80 minutes, which the authors report did not synchronise
the cells satisfactorily. For phases θⱼ write R₁ for the magnitude of the
mean of exp(iθⱼ) and R₂ for the same calculation with each angle doubled.
Doubling maps opposite phases to the same angle. A high R₂ can thus
accompany a low R₁.

For a uniformly drawn ordered pair of cells, including pairs of a cell
with itself, let A = cos(θⱼ − θᵢ). [AlignmentArrow](../lean/mathlib/Unification/AlignmentArrow.lean)
gives E[A] = R₁². [PhaseHarmonics](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean)
uses the double-angle identity to obtain

**Var(A) = (1 + R₂²)/2 − R₁⁴.**

This lets a biologist calculate the spread in pair alignment from two
sums over cells. The second harmonic is a second moment of a pair
statistic. It does not establish an irreducible interaction among three
or more cells, and neither number identifies individual partners.

### Reading the published phase estimates

The [reanalysis](../checks/verify_fungal_harmonics.py) follows the
[authors’ phase field and indexing](https://github.com/dibbelab/Cycloop/blob/ea26553465cac600f14cbc109b83c9a42da15e39/Computational_Analysis/Cycling/process_output_data.m).
It uses all three Figure 4 files under Cycling/Output_data and reads
PhaseMAT.stimaf. Each file contains 500 frames with 450 nonempty phase
arrays. On every nonempty frame, direct enumeration of the ordered pairs
agrees with both moment formulas to absolute tolerance 10⁻¹².

For example, frames 110 and 119 of panels k–o each have 68 estimated
phases. R₁ is 0.14299 and 0.14293 respectively. R₂ changes from 0.11732
to 0.47596 and the variance of A changes from 0.50646 to 0.61285.
Removing each cell’s comparison with itself gives 0.49949 and 0.60746.
For this extra check the script subtracts the N diagonal contributions
of one from each raw moment sum and divides by N(N−1), then recomputes
the variance. It checks this against enumeration for every frame with
N > 1. This is a numerical check outside the Lean statement.

The original comparison is the largest variance difference among the matched frames in
this recording. The typical difference is smaller.

Within each file, match frames with exactly the same number of phases,
at least 20, and an absolute R₁ difference of at most 0.01. Each pair
of frames is counted once. The last column repeats the median using a
tolerance of 0.005.

| Figure 4 panels | Matches | Median absolute variance difference | Largest | Tighter matches and median |
| --- | ---: | ---: | ---: | ---: |
| f–j | 17 | 0.01313 | 0.14975 | 9, 0.01476 |
| k–o | 23 | 0.01413 | 0.10639 | 9, 0.01647 |
| p–t | 30 | 0.02386 | 0.07716 | 16, 0.02341 |

As another summary, among frames with at least 20 phases and
0.1 ≤ R₁ < 0.2, the 10th, 50th and 90th percentiles of R₂ were
(0.152, 0.282, 0.355) in f–j (40 frames), (0.172, 0.247, 0.403)
in k–o (73 frames) and (0.253, 0.327, 0.381) in p–t (173 frames).
The count cutoff, band and tolerances are exploratory choices. Frames
are serially dependent and may appear in several comparisons. Cell
identities need not match. The shared external drive is part of the
experiment, and the authors report that cells quickly desynchronise once
the controller is turned off. These recordings are not evidence that the
cells influence one another directly.

With NumPy and SciPy available, run `python3 checks/verify_fungal_harmonics.py`
from the repository root. Supply a directory of the three original MAT
files as an optional argument for offline use. The script checks each
file’s digest before loading it.

## Can the second harmonic predict the next change?

Write Z₁ and Z₂ for the complex averages before taking absolute values.
Let S = |Z₁|². The quantity D = Re(conj(Z₁)² Z₂) records the orientation of
the second harmonic relative to the first. Rotating every phase together
leaves D unchanged. Even knowing both magnitudes need not fix D.

[PhaseDrift](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean)
uses the existing Kuramoto velocity field for a fixed population with
a common intrinsic frequency and coupling K. If this law holds at one
instant, the instantaneous derivative is

**dS/dt = K(S − D).**

For example, count cells at phases 0, π, π/2 and 3π/2 in that order.
Counts (4, 2, 1, 1) and (2, 0, 3, 3) both give |Z₁| = 1/4 and |Z₂| = 1/2.
The second harmonic changes sign. At unit coupling the slopes of S are
1/32 and 3/32. [PhaseWitness](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean)
checks the magnitudes and proves the two slopes conditional on the stated
instantaneous velocity law. The Python check evaluates the same constructed
example directly from the velocities. It is independent of the recordings.

The formula has no division by S and applies even at zero coherence.
If the law holds throughout the trajectory with nonnegative K, S cannot
decrease. Changes in population membership, heterogeneous intrinsic rates,
external inputs and estimation error can all matter in the yeast data.

The estimated S falls by more than 10⁻¹² on 208, 223 and 229 of the 449
successive steps of recordings f–j, k–o and p–t respectively. Restricting
to steps with unchanged cell counts gives 14/32, 11/19 and 18/39.
Equal counts do not guarantee equal membership. These estimates cannot
be read literally as exact trajectories of that simple model.

### How much can changing membership explain?

The public [feedback controller code](https://raw.githubusercontent.com/dibbelab/Cycloop/ea26553465cac600f14cbc109b83c9a42da15e39/Illustrative_Platform_Code/Reference_Oscillator/ctrlRefOsc.m)
stores labels and phase estimates in the same order after exclusions.
The [turnover check](../checks/verify_fungal_turnover.py) verifies that
the arrays have equal lengths and labels are unique in each frame.
It compares adjacent frames within each recording. Of 90 transitions
with equal counts, only five have identical sets of labels. One of the
1,347 transitions has no common labels and is excluded from comparisons
on the intersection.

Let C be the labels present in both frames. Evaluate squared coherence S
on the full first frame, restrict to C, advance to the second frame on C,
then include the new labels. The three changes add exactly to the observed
change. A fall among retained tracks can coexist with a rise overall.

| Figure 4 panels | Nonempty intersections | Full-frame drops | Shared-track drops | Drops in both | Forced by bound |
| --- | ---: | ---: | ---: | ---: | ---: |
| f–j | 448 | 208 | 264 | 172 | 15 |
| k–o | 449 | 223 | 280 | 170 | 0 |
| p–t | 449 | 229 | 219 | 142 | 2 |
| Total | 1,346 | 660 | 763 | 484 | 17 |

Across the 1,240 transitions retaining at least 20 labels, 709 have a
shared-track decline. Of the 608 full-frame declines in that subset,
451 persist among the shared tracks. A drop means a decrease in estimated S larger than 10⁻¹². This cutoff
guards against floating-point roundoff. It cannot distinguish changes
in the underlying phases from estimation noise. Repeated frames and
overlapping cohorts make these descriptive counts dependent.

The following sensitivity check applies larger absolute cutoffs to the
same 1,346 comparisons. The last column requires both decreases to exceed
the stated cutoff on the same step. None is a calibrated noise threshold.

| Cutoff in squared coherence | Full-frame drops | Shared-track drops | Both |
| ---: | ---: | ---: | ---: |
| 0.001 | 633 | 710 | 449 |
| 0.01 | 421 | 394 | 246 |
| 0.05 | 108 | 88 | 55 |

[TrackTurnover](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean)
also gives a test requiring only the two aggregate readings and overlap
counts. For frame sizes n and m, mean phase coherences R and R′, and
c common labels, form

**nR − mR′ − (n + m − 2c).**

Each lost or entering unit phasor can change the length of a sum by at
most one. The expression therefore bounds from below the drop in the
length of the common cohort’s phasor sum. A positive value forces a drop
in the cohort’s coherence, since its size is fixed. It also lower-bounds
the sum of the straight-line distances travelled by the shared unit
phasors. The "Forced by bound" column of the panel table counts values
above 10⁻⁹. This is a sufficient test and misses many drops visible with
track-level data.

The comparison concerns recorded labels. Tracking error, selective
visibility, changing neighbours and the phase estimator itself can affect
the result. An intersection of two lists of labels does not establish
that the corresponding cells form a closed population. For reproduction,
run `python3 checks/verify_fungal_turnover.py` with the same optional
input directory as the harmonic check.

### Retrospective forecast comparison

The [forecast check](../checks/verify_fungal_forecast.py) predicts the
change in S five frames ahead. Persistence predicts zero change.
The baseline uses S at the current frame, one frame ago and five frames
ago, plus log cell count. Three separate extensions add |Z₂|, D or the
imaginary component Q = Im(conj(Z₁)² Z₂). Q tests whether the particular
direction selected by the differential equation matters. It may itself
carry information.

The table reports root mean squared errors for S. Lower values are better.
Each fit standardises using training rows alone, centres the response and
uses ridge regression with penalty one on the sum of squared errors.
Predictions are unclipped.

| Evaluation | Panels | Persistence | Baseline | Add magnitude | Add D | Add Q |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Later frames | f–j | 0.04248 | 0.05918 | 0.04149 | 0.06256 | 0.07372 |
| Later frames | k–o | 0.05305 | 0.05936 | 0.06008 | 0.06113 | 0.06730 |
| Later frames | p–t | 0.01189 | 0.03233 | 0.03097 | 0.02776 | 0.02693 |
| Held-out recording | f–j | 0.12849 | 0.11221 | 0.11156 | 0.11196 | 0.10952 |
| Held-out recording | k–o | 0.05409 | 0.05350 | 0.05193 | 0.05299 | 0.05100 |
| Held-out recording | p–t | 0.06554 | 0.06133 | 0.06754 | 0.06067 | 0.05827 |

For later frames, both training origins and targets lie in the first
300 nonempty frames. The last 150 supply 145 forecast origins and their
targets. The baseline and its extensions include frame number in this
comparison. Feedback control ended at this split in f–j and 50 frames
before it in p–t. Coherence is lower and changes less afterwards, which
lowers the persistence error. The k–o run was pulsed throughout, and
persistence has the lowest later-frame error there. For held-out
recordings, the other two entire recordings supply training examples.
Frame number is omitted and the test has 440 forecast origins. The two
evaluations answer different questions.

D improves slightly on the baseline in each held-out recording, but Q
does better in all three. In the main table D trails persistence on all three later-frame tests.
The script also reports one- and ten-frame horizons and penalties of
0.1 and 10. At ten frames D beats Q in the held-out k–o recording.
With penalty 10, D beats persistence on later k–o frames but falls
slightly behind the baseline.
There are only three recordings, targets overlap and the published phase
estimates are treated as given. This retrospective exercise does not
establish that the model describes the cells’ interaction mechanism.

As a sensitivity check, requiring at least 20 estimated phases at each
forecast origin leaves 384, 440 and 416 held-out origins. D now improves
on the baseline in two of three recordings. Q beats D in two of three.
The same filter changes the f–j later-frame baseline error from 0.05918
to 0.22002 even though all 145 test frames remain. Removing 56 training
examples has a large effect on extrapolation with frame number included.

A further check drops frame number from all later-frame fits, since test
times lie beyond the range seen in training. The f–j baseline error now
changes from 0.04705 to 0.03967 under the same filter. The deterioration
therefore depends on the choice of model. Without frame number and with
all origins, Q beats D on all three later tests at five frames and unit
penalty. Q also beats persistence on f–j and k–o but trails it on p–t.
These checks were prompted by the first results and are exploratory.

Run `python3 checks/verify_fungal_forecast.py` with the same dependencies
and optional data directory as the harmonic check.

## Interpretation and limits

[FractalCooperation](../lean/mathlib/Games/Papers/FractalCooperation.lean)
gives a general Price decomposition. [Circulation](../lean/mathlib/Unification/CellBio/Networks/Circulation.lean)
shows why a stationary snapshot can miss directed dynamics. Neither the
timing of protein recruitment nor a measured change of reproductive share
identifies a unique interaction law. In particular, communication groups
give a reason to question independent pairing. Fusion in the 2021 study
gives another. Wild type fused readily with the *so* knockout, but two
knockout strains almost never fused with each other (Fig. 2a).

**Thesis.** A shared biological code could preserve a relation between
partners that each partner's separate record loses. Alternation is a
candidate relation. Establishing a code would also require evidence that a
reader uses that relation and that its use affects subsequent interactions.
The population model leaves this link open.

## Which way does the cargo move?

In [*A travelling-wave strategy for plant–fungal trade*](https://doi.org/10.1038/s41586-025-08614-x),
the travelling wave describes the advance of a growing fungal network.
Inside the network particles moved in both directions. The authors analysed
over 100,000 trajectories and reported mean speeds towards the tips about
30% higher than towards the roots early in development (Fig. 5).
A speed ratio alone leaves open how many particles crossed a section
and what each carried.

[NetFlow](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean)
gives two tests for a record that includes crossings. Choose one section
of a hypha, fix its orientation and count tipward and rootward crossings
in each time bin. Count repeated crossings each time. Write the two
counts as U and V and call their minimum the number of matched pairs.

* Two bins with counts (5,5) and (5,5) give the same pooled totals
  as (10,0) and (0,10). The first record contains ten matched pairs
  within bins. In the second all ten arise from a reversal between bins.
  In general, subtract the within-bin matches in each bin. The smaller
  of the two remaining directional totals is exactly the number of extra
  matches created by pooling (`pooled_overlap`). Even a match within a
  bin leaves timing unresolved at finer scales.
* Suppose the mean amount carried per crossing in either direction can
  vary independently between L and H. For total counts U and V, the
  possible net tipward amount lies between LU − HV and HU − LV
  (`cargo_bounds`). Loads of L tipward and H rootward attain the lower
  endpoint, and the reverse attains the upper. Net tipward transport is
  guaranteed precisely when LU > HV (`forward_iff`). For example,
  13 tipward and 10 rootward crossings with loads between 1 and 2 allow
  anything from −7 to +16 units. These are illustrative counts, independent
  of the published speed ratio. The bounds cover only the tracked cargo.

**Thesis.** A compact record can preserve enough information for one
decision and lose what another decision needs. Counts and load bounds
can settle the direction of net transport while leaving the timing of
reversals entirely open. Whether a fungal network uses such a distinction
to regulate trade remains a biological question.

## When do more fragments compensate for a delay?

[Ratcliff and colleagues](https://doi.org/10.1073/pnas.1115323109)
observed snowflake yeast clusters releasing smaller clusters that grew
before reproducing. They linked cell death to separation and a change
in relative offspring size. [Pentz and colleagues](https://doi.org/10.1098/rsif.2016.0121)
found that yeast with elevated cell death kept a similar rate when grown
as single cells, so death was not simply a side effect of the cluster.
Bud scars showed that older cells were more likely to be dying, and in
their model offspring clusters carry a smaller share of old cells than
their parents.

[ClusterRenewal](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean)
uses the [Leslie renewal equation](../lean/mathlib/Unification/Spine/LeslieMatrix.lean).
At each parent age t starting at 1, count expected successful recruits
per original parent, including survival to that age. The growth factor
λ is the unique positive number for which the sum of those counts
discounted by λ to the power t equals one. The schedule has finite
support, nonnegative entries and at least one positive entry.

Suppose every recruitment moves one time step later and viable output
at each age changes by a common factor k. The discounted sum at the
old growth factor becomes k/λ. Since this sum decreases with the trial
growth factor, the new growth factor is higher exactly when **k > λ**.
For a declining population even unchanged recruitment can clear that
threshold. Slower decline still need not mean persistence.

With a fixed divisible offspring budget, let c be the new cost per
fragment divided by the old cost and p the corresponding ratio of
establishment probabilities. Then k = p/c. If λ = 1.5 and the cost
halves, survival must exceed 75% of its old value. At 70% the population
produces 40% more viable recruits over a lifetime and still grows more
slowly. These numbers illustrate the model. The papers do not establish
a uniform delay, a fixed budget or a particular survival ratio.

For a biologist comparing two cluster types, record both the age at
which a daughter joins the reproducing population and how many daughters
reach that point. Use the full schedules if different ages shift by
different amounts. A growth-rate comparison in a fixed environment
does not settle who wins under frequency-dependent competition.

Run `python3 checks/verify_fungal_renewal.py` for exact comparisons
across 16,128 constructed cases.

## Can one frequency forecast cover every line?

In [Bastiaans et al. (2016), Table 1](https://doi.org/10.1038/ncomms11435),
two *Neurospora* lines in the low-relatedness treatment exchanged ranks.
In line 16 the frequency of the low-yield morphotype rose from 15% at
transfer 31 to 38% at transfer 41. In line 12 it fell from 52% to 9%.
These frequencies describe scored cultures. They do not directly measure
the fraction of nuclei within a mycelium.

[RankReversal](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean)
shows that the paired-founder model preserves frequency order across
any common number of updates with shared coefficients, provided a > 0,
the other outputs are nonnegative and neither line starts as pure B.
This holds even when both types benefit from rarity. Two populations can
approach one another without ever crossing. The gaps in this example are
large enough to distinguish these possibilities. Moving each of the four
observations by less than 14.5 percentage points preserves the reversal.
This bound uses half the smaller of the two gaps, 37 and 29 points.

### How well could a more flexible curve do?

Hold the starting values fixed. Among *all* nondecreasing forecasts,
the smallest possible maximum absolute error is half the largest downward
gap between end values ordered by start. Any fitted pair must absorb
that gap. Conversely, at each start take the largest observed end value
at or below that start, subtract the error allowance and clip at zero.
The proof of `fit_iff` shows why that single curve suffices.

| Lines in Table 1 | Largest reversal | Best maximum error | Lower bound allowing rounding |
|---|---|---:|---:|
| All eight low-relatedness lines | 13 and 9 | 32 points | 31.63 points |
| Six after excluding pooled morphotypes | 16 and 15 | 16.5 points | 16.10 points |
| Five of those six, all *so* mutants (line 16 removed) | 10 and 12 | 3.5 points | 3.12 points |
| Three listed high-relatedness lines | None | 0 | 0 |

The rounding check allows every integer count consistent with the
reported sample size and nearest percentage, including ties. Lines 11
and 13 combine multiple morphotypes. Line 16 was set aside after the
reversals were seen, so the five-line fit is only descriptive. The 16
versus 15 comparison depends on a small initial gap, which is why the
two-time check above uses lines 16 and 12. The table includes only lines
with qualifying morphotypes. A perfect fit to three selected lines cannot
establish a treatment effect.

[Reproduce the calculations](../checks/verify_fungal_ranks.py) with
`python3 checks/verify_fungal_ranks.py`. As a separate sensitivity check,
assume independent binomial draws within each line and time, with fixed
classification. Exact one-sided binomial tails place the initial proportions
for lines 16 and 12 on opposite sides of 30%, and the final proportions
on opposite sides of 23% in reverse order. Each worst-case tail is below
0.05/64, using two tails for 16 lines at two times. This amounts to
inverting simultaneous conservative binomial intervals. Dependence among
cultures or changing classification can invalidate that interpretation.
The deterministic error bounds require no sampling model.

**Thesis.** The same frequency label can group different biological
states. To decide whether it is useful for forecasting, check whether a
single update law transfers across lines. A rank reversal leaves several
possibilities open, including different morphotypes, differing partner
composition, stochastic change and a shared law that is nonmonotone.
It gives no estimate of the number of hidden variables. One difference is
already known. The low-yield type isolated from line 16 after transfer 31
carries a stop codon in *ham-8*, and the one from line 12 a stop codon in
*so* ([2021 study](https://doi.org/10.1038/s41467-021-21050-5), Supplementary
Data 1). That study found no competitive gain for a *ham-8* knockout started
at 14%, so the gene difference alone does not yet explain the rise in line 16.

## Can a changing environment explain the reversals?

In the same [published table](https://doi.org/10.1038/ncomms11435),
lines 15 and 9 kept their order (16% versus 87%, then 5% versus 36%).
Lines 16 and 12 reversed theirs. None of these four lines pools the
multiple morphotypes flagged in the table. The combination of outcomes
is more informative than either pair alone.

[SharedSchedule](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean)
lets all four paired-founder outputs change every round. After reproduction,
a fraction u of type A switches to B and a fraction v of B switches to A.
Both fractions can also change every round. Every line experiences the same
sequence. This is a deterministic model of expected proportions. Mutation
is one possible interpretation of switching. The table supplies no mutation
rates.

The selection step strictly preserves order for finite nonnegative odds
when a and c are positive and b and d are nonnegative. In frequencies the
switching step sends p to u + (1 − u − v)p. In odds, `run_gap` proves
that the final difference between two lines equals their initial difference
times a strictly positive factor times the product of (1 − u − v) across
rounds. The positive factor can depend on the pair. The product is shared.
The model assumes u < 1 to keep odds finite.

* A positive product preserves every strict rank.
* A negative product reverses every strict rank.
* A zero product makes all lines coincide from then on.

For lines 15 and 9, reversing or erasing the order requires at least 15.5
percentage points of error somewhere across the four observations. For
lines 16 and 12, preserving or erasing the order requires at least 14.5.
Thus even allowing either sign, no shared schedule fits all four lines
with every error below **14.5 percentage points**. This is a lower bound.
The model need not attain it.

[The exact check](../checks/verify_fungal_switching.py) pools offspring
directly for 3,375 three-round schedules and tests all six pairs among
four starting odds. It also checks both orientations against Table 1.
The calculation allows arbitrary error in either direction up to the
specified radius. That radius is a sensitivity measure, not a confidence
interval. Independent sampling of descendants can scramble ranks even
under identical rules. Line-specific interactions or a different
frequency response could also account for these data. The authors measured
the response directly in two other lines. Starting at 50% at the
experiment's usual density, the low-yield type lost share in line 10 and
gained it in line 13 (Fig. 6b, c), so one response does not fit both.

## How often can drift reverse the ranks?

Consider lines 16 and 12 in [Bastiaans et al., Table 1](https://doi.org/10.1038/ncomms11435).
Treat the reported starting fractions 0.15 and 0.52 as exact. Call the
later fractions X and Y. After ten transfers the reported gap was
0.38 − 0.09 = 0.29. How often would independent drift alone generate
that much separation in the opposite direction?

Use the [neutral Wright–Fisher model](https://ocw.mit.edu/courses/hst-508-quantitative-genomics-fall-2005/aad420032640a927d69dc1a8b2a08750_hst508lecture1.pdf)
as a comparison. Each line independently draws N times from its current
composition at each step. Assume one such step per transfer, though the
authors estimate 6.64 divisions, assuming simple binary fission. N measures
the strength of resampling in this model. The number of cultures scored
in the paper describes observation precision and does not supply N.

The transfer size gives a scale: about 2 × 10⁶ spores founded each new
culture (Methods). With N of that size and one neutral step per transfer,
the gap X − Y has a standard deviation of 0.0014 after ten transfers,
against a reported change of 0.66. In this model, drift alone reaches a 1%
chance of a gap that large only if fewer than about 50 nuclei effectively
founded each culture.

| Assumed N | Any reversal X > Y | X − Y ≥ 0.29 | Both X ≥ 0.38 and Y ≤ 0.09 |
|---:|---:|---:|---:|
| 10 | 13.23% | 9.24% | 4.61% |
| 20 | 13.84% | 5.64% | 1.82% |
| 200 | 0.420% | 0.000233% | 0.00000536% |

The first two columns peak at different sizes on this grid. At small N,
many outcomes are ties at zero or one. Also, only multiples of 1/N can
occur, so a fixed cutoff can change its meaning abruptly. The third
column asks for movement past both individual endpoints. A pair can
have a large gap while missing one endpoint.

### Why some reversals survive long periods of neutral drift

Write H(x) = x(1 − x). [NeutralDrift](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean)
proves a bound for any joint distribution on finite support. For a fixed
threshold 0 < d < 1,

    min(d, 1 − d) |Pr(X − Y ≥ d) − E[X(1 − Y)]| ≤ E[H(X) + H(Y)].

At fixation X and Y each take only zero or one. The indicator of a
large positive gap then agrees exactly with X(1 − Y). The inequality
quantifies the error while either line remains mixed.

Under independent neutral sampling the cross moment stays at
0.15 × (1 − 0.52) = 0.072. The first two binomial moments give a
factor of 1 − 1/N per step for expected H, as formalised conditionally
in `variation_decay`. Iterating this identity and taking the limit on
paper gives **7.2%** for any fixed positive threshold below one as
time tends to infinity at fixed finite N. The bound need not be tight
after ten steps. It does not cover the strict zero-threshold event.

[The calculation](../checks/verify_fungal_drift.py) propagates both full
probability distributions, checks the moments and uses rational arithmetic
to cross-check the large-gap probability through N = 10. Run it with
NumPy and SciPy. The comparison selects a pair and thresholds after seeing
the data. It omits observation noise and does not estimate selection,
ancestry or effective population size.

## What if selection brings the lines closer?

The deterministic ordering result and the neutral calculation leave
room for selection and drift to act together. Suppose both founders in
a mixed pair produce 1 + b units each and like pairs produce one per
founder. Here b denotes a bonus, so the four coefficients in PairOutput
are (1, 1 + b, 1 + b, 1). Selection alone moves interior frequencies
towards one half when b is positive. Independent draws from those
closer distributions can then exchange the ranks.

This illustrates how selection narrows a gap and is not an account of these
lines. With b positive a mixed culture out-yields both pure ones, and the
source paper rejects such mutualism because every line's yield was
intermediate between those of its component types.

[The combined calculation](../checks/verify_fungal_joint.py) applies this
rule before each of ten independent resampling steps per line. It also
models the final score as a separate binomial draw from each endpoint,
using the reported sample sizes of 295 and 500 for lines 16 and 12.
The table gives the probability of a reversal by at least 29 percentage
points for those two lines at an illustrative N of 100.

| Mixed-pair bonus | Underlying fractions | Scored fractions |
|---:|---:|---:|
| 0 | 0.0566% | 0.0606% |
| 0.1 | 0.1032% | 0.1133% |
| 1 | 0.0978% | 0.1598% |

The ordering of the two positive bonuses changes when scoring is included.
A stronger pull towards the centre can also reduce the spread of the
underlying fractions. Scoring noise need not raise the probability in
every case. For example, at N = 20 with no bonus it falls from 5.64% to
5.34%.

There are five pairs starting at least 37 points apart among the six
low-relatedness lines without pooled morphotypes. For N = 100 and b = 1
the chance that at least one of those pairs shows a scored reversal of
29 points or more lies between 0.1598% and 0.6003% (rounded). The maximum
individual probability and the sum give the two bounds even when pairs
share a line. The cutoffs and the pair of interest were chosen from the
same table. These are sensitivity calculations for specified models.
They do not correct for that choice or uncertainty in the initial scores.
Neither the bonus nor N was fitted to the observations.

## Reproducing the comparisons

The [offline suite](../checks/fungal_suite.py) runs the numerical checks
and follows the fungal imports from the cell biology index. It requires
Python 3.10 or newer, NumPy and SciPy. Supply the original
[Figure 1 workbook](https://media.springernature.com/original/springer-static/esm/art%3A10.1038%2Fs41467-021-21050-5/MediaObjects/41467_2021_21050_MOESM6_ESM.xlsx)
and a directory containing the three
[Figure 4 files](https://github.com/dibbelab/Cycloop/tree/ea26553465cac600f14cbc109b83c9a42da15e39/Computational_Analysis/Cycling/Output_data)
named in [the phase reader](../checks/verify_fungal_harmonics.py).
The readers verify the four file digests before analysis. The transfer
comparison uses [transcribed Table 1 values](../checks/verify_fungal_ranks.py).
From the repository root run

```sh
python3 checks/fungal_suite.py /path/to/workbook.xlsx /path/to/Output_data
```

The Lean proofs cover the stated mathematical models. The Python checks
cover data extraction, reported examples and numerical comparisons. To
check the proofs through their shared import, run the following from
the repository root with the project's Lean toolchain and dependencies.

```sh
(cd lean/mathlib && lake build Unification.CellBio)
```
