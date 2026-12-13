# Can one comparison rule select two channels and count its own updates?

A particular relaxation of a finite set of oscillators does both. An infinite family can share its complete intensity history with just two modes. [Selective removal](#a-test-that-breaks-the-equivalence) can distinguish them.

The two-channel symmetry is generally attained only in the limit. A device with finite precision can see it earlier. Two successive exact total intensities give an event count up to an additive constant. Resolving the count becomes increasingly demanding.

[Lean proof](../lean/mathlib/Unification/Spine/PhaseAlignment.lean) · [Integration](../lean/mathlib/Unification/Spine/Resolution.lean) · [Independent rational calculation](../checks/verify_phase_alignment.py)

## What the rule assumes

Each mode has two real quadratures $z_i=(x_i,y_i)$. There are no spacetime coordinates, metric on a set of positions, clock periods or prescribed principal axes. There **is** a Euclidean inner product in the quadrature plane and a choice of simultaneous updates. Every mode can use every other mode and itself. One application of the map is an event. The model takes succession as given and assigns no durations.

Write $S=\sum_j z_j z_j^\top$, $T=\mathrm{tr}\,S=\sum_j |z_j|^2>0$ and $J_{ij}=x_i y_j-y_i x_j$. We call $T$ intensity. Its Lean name is `energy`. Identifying it with a physical energy requires units and a physical model. $J$ is a signed phase comparison.

For oscillator $i$, require the next quadrature pair $u$ to minimise

$$
P_i(u)=\sum_j\left[(u\cdot z_j-z_i\cdot z_j)^2+(u\wedge z_j)^2\right].
$$

The terms penalise changing the old projections and leaving a phase mismatch. Both have unit weight. The ensemble on the right is held fixed for the entire update. Completing the square gives

$$
z_i'=\frac{1}{T}\sum_j (z_i\cdot z_j)z_j=\frac{S z_i}{T},
\qquad P_i(u)-P_i(z_i')=T|u-z_i'|^2 .
$$

This justifies the update from the chosen objective (`best_response`, `unique_response`). The objective, equal weights and interaction range are hypotheses. The rule commutes with a common rotation of the phase reference (`step_turn`).

## Where two channels come from

Use principal axes of the initial $S$ to analyse the update. Label their powers $A\ge B\ge0$. In this frame the mixed moment vanishes and stays zero. The same update multiplies the components by $A/T$ and $B/T$. As a result,

$$
A'=\frac{A^3}{T^2},\qquad B'=\frac{B^3}{T^2},\qquad
r_n=\frac{B_n}{A_n}=r_0^{3^n}.
$$

For $A>B$, the weak component vanishes in the limit. The strong component approaches $w_i=m x_i$ with $m\ge1-r_0>0$ (`locks`). Centring, $\sum_i z_i=0$, guarantees that both signs occur among the survivors. Some modes may disappear. The power imbalance selects the axis. Exactly balanced initial powers cannot spontaneously pick an axis under this deterministic law.

Assign the pair response

$$
K_{ij}=\frac{|z_i||z_j|-z_i\cdot z_j}{2}.
$$

For the limiting line, $K_{ij}=w_i^+w_j^-+w_i^-w_j^+$ where $w_i^\pm=\max(\pm w_i,0)$. For nonnegative input weights $s_i$ the full comparison $\tfrac12\sum K_{ij}s_i s_j$ becomes the product of two sums $\sum w_i^+s_i$ and $\sum w_i^-s_i$. Multiplying one group of inputs by $g>1$ and the other by $1/g$ preserves every comparison. This symmetry acts on the readout. It need not preserve centring of the original oscillators.

`selection` supplies both hypotheses of [ChannelSelection](CHANNEL_SELECTION.md), including existence of a common family of probes. It does not physically implement the probes or fix a gain. `Spine.alignment_coordinates` proves the limiting factorisation. If coherent phase access, a relative quarter turn, balanced mixing and agreement on diagonal records are supplied, the earlier uniqueness result for the $1+3$ determinant applies. An ambient spacetime, spatial directions and a field equation do not follow from this calculation.

| Initial condition or test | Consequence |
|---|---|
| $A=B>0$ | Every amplitude halves. Three quarters of the intensity disappears per event without selection. |
| $B=0$, $A>0$ | All vectors already share a line. The update fixes them. |
| All amplitudes lie on the same positive ray | Without centring, the entire pair response can vanish. |
| Centred, some $J_{ij}\ne0$ | Exact nontrivial gain symmetry is impossible at every finite event (`finite_obstruction`). |
| Centred, $A>B$, any fixed limiting gain and $\varepsilon>0$ | Eventually every pair passes the absolute gain residual test $|g_i g_j K_{ij}-K_{ij}|<\varepsilon$. One active pair stays above half its positive limiting response (`effective_symmetry`). |

The last statement is simultaneous over the finite ensemble. Its tolerance is absolute. It gives no uniform estimate over arbitrary gain choices or ensemble sizes. The infinite-index static comparison theorem is separate.

## A count with no elapsed time

With $0<B<A$, two consecutive intensity readings suffice. Recover the contrast and define an index

$$
q=\sqrt{\frac{4T'-T}{3T}},\qquad
r=\frac{1-q}{1+q},\qquad
C(T,T')=\frac{\log(-\log r)}{\log 3}.
$$

`observable_count` shows $C(T_n,T_{n+1})-C(T_0,T_1)=n$ without needing an eigenframe at the detector. The identity uses the known update law, consecutive samples and exact arithmetic. It excludes the balanced and already collinear cases. The index counts succession. A durable register, SI seconds and a rule for comparing two distinct systems are further requirements.

A stronger check for a proposed realisation uses **three consecutive intensities** (`three_readings`). The test has no adjustable rate.

$$
9 T_n T_{n+1}(T_{n+1}-T_{n+2})=(T_n-T_{n+1})^3 .
$$

For example, take all four sign combinations $(\pm2,\pm1)$. The following numbers are rounded only for display.

| Event | Total intensity | Fraction lost on this update | Weak/strong power |
|---:|---:|---:|---:|
| 0 | 20.000000 | 0.48 | 0.25 |
| 1 | 10.400000 | 0.0454438 | 0.015625 |
| 2 | 9.927385 | 0.000011444 | $3.81\times10^{-6}$ |
| 3 | 9.927271 | $1.67\times10^{-16}$ | $5.55\times10^{-17}$ |
| 4 | 9.927271 | $5.13\times10^{-49}$ | $1.71\times10^{-49}$ |

A violation beyond known sampling and measurement errors rules out this exact rule for the experiment. Passing is only a necessary condition. Skipping events, adding an external drive or changing the update can change the test. For an isolated run, `finite_visible` shows only finitely many drops exceed any positive threshold. If each record costs at least $\epsilon$ in these units, funding $n$ successive records from the losses requires $n\epsilon\le T_0$ (`paid_events`).

## What an infinite family can hide

[PhaseMoments.lean](../lean/mathlib/Unification/Spine/PhaseMoments.lean) extends the update to any label set with $\sum_i x_i^2,\sum_i y_i^2<\infty$. The proof uses convergent unconditional sums of the actual pair interactions. At zero total intensity the all-zero state stays zero by convention. In this section use the original axes and write

$
A=\sum_i x_i^2,\qquad B=\sum_i y_i^2,\qquad D=\sum_i x_i y_i .
$

For $A>0$ two columns $(\sqrt A,D/\sqrt A)$ and $(0,\sqrt{B-D^2/A})$ have the same three sums. For $A=0$ use one zero column and $(0,\sqrt B)$. The mixed sum converges by $2|xy|\le x^2+y^2$. Every common linear transformation preserves equality of the three sums between two ensembles. Since $S/T$ is determined by those sums, the same two initial columns reproduce every later second moment and total intensity (`two_modes`). They need no schedule of future readings.

This is a statement about the available observations. The surrogate need not be centred, and the result does not identify individual modes, their pair responses, or their full dynamics. The infinite model assumes finite total power and this particular low-rank interaction. The finite centring and sign selection argument is separate.

Two more consequences hold for square-summable inputs.

- Even matching only the first two total intensities suffices to fix all later totals, provided the first is positive (`forecast`). The three-reading relation gives the induction step.
- When $D^2<AB$ and either $A\ne B$ or $D\ne0$, the exact event count above works unchanged (`count`).

### A test that breaks the equivalence

Take $z_n=(2^{-n},(-1/2)^n)$ for $n=0,1,\ldots$. Every oscillator is active. Now $A=B=4/3$, $D=4/5$, and $T=8/3$. The principal powers are unequal because $D\ne0$. Two fixed modes reproduce the entire passive intensity history, including the count (`infinite_witness`).

Prepare that initial state afresh for each trial. Zero one named mode before the first update and measure total intensity. Muting $n$ leaves $8/3-2\cdot4^{-n}$. The first three trials predict $2/3,\ 13/6,\ 61/24$. The closest two results are $3/8$ apart. **Any two fixed predicted readings miss at least one trial by more than $\epsilon$ whenever $\epsilon<3/16$.**

More generally, for $m\ge2$ trials, fewer than $m$ fixed outputs cannot cover all readings within absolute tolerance $\epsilon<\tfrac34\,4^{-(m-2)}$ (`finite_test`). This tolerance is the total permitted mismatch, including uncertainty about both prediction and observation. Independent mode access, repeatable preparation and one fixed output per action matter. A surrogate with a tunable response to each intervention has a different action set. Seeing three distinct readings could reject a two-action model. No finite collection of trials establishes infinitely many modes.

## What is lost, and who can read it?

Writing $D=\det S$, the interaction gives

$$
\sum_{ij}J_{ij}^2=2D,\qquad
\Delta=T-T'=\frac{3D}{T},\qquad
J'_{ij}=\frac{D}{T^2}J_{ij}.
$$

Even as intensity falls, `recover_run` shows the exact full state is injective at every fixed finite depth on positive inputs. `hidden_patterns` handles two distinct weak patterns with equal weak power, the same strong components and zero mixed moment. Their entire intensity traces agree, and their quadratures eventually differ by less than any fixed positive tolerance. In the four-mode example swap the weak signs on only the last two labelled modes. Rounding each coordinate to six decimal places hides the difference at event 3. At exact precision it persists.

Now reverse *every* weak sign, $z_i\mapsto (x_i,-y_i)$. The two histories have exactly the same intensities and the same $K_{ij}$ at every event. A detector with an orientation reference can instead read $F_{ij}=J_{ij}/\sqrt T$. This extra output changes sign. We assume access to all ordered pairs. The squared norm $\sum_{ij}F_{ij}^2$ accounts for $2\Delta/3$, and $\sum_i P_i(z_i')/T$ accounts for the remaining $\Delta/3$. This is an algebraic balance. The model contains no bath, heat law or process for preserving the output.

Suppose the detector adds unknown errors whose **total squared norm** over all ordered pairs and the first $N$ events is at most $b$. The two possible noisy traces are disjoint exactly when

$$
b < \sum_{n<N,i,j} F_{ij,n}^2 = \frac{2}{3}(T_0-T_N).
$$

The zero trace is compatible with either orientation at equality. Below the threshold, the sum of the two squared distances to opposite signals rules out a common reading (`mirror_threshold`). This is worst-case distinguishability of two known alternatives. It makes no independence or Gaussian assumption.

One real number suffices once the candidate template $F$ is known. Form $\sum_{n,i,j}\mathrm{read}_{ij,n}F_{ij,n}$. Its sign selects the correct orientation throughout the guaranteed range (`single_readout`). A single binary decision still needs access to the input data and the template. It cannot identify an arbitrary input state.

There is a limit to waiting. Since $T'\ge T/4$, the three-reading identity gives $\Delta_{n+1}\le\Delta_n/4$. Summing yields

$$
\sum_{n<N,i,j}F_{ij,n}^2\le\frac43\sum_{i,j} F_{ij,0}^2 .
$$

The balanced ensemble gives equality in each decay step (`decay`, `window_bound`). For the four-mode example the first threshold is $6.4$. The first two events together raise it to about $6.7151$. These are limits on total squared error in the specified channel. An independently powered apparatus, repeated fresh preparations or a different normalisation can change the result.

## Relation to the mass and horizon calculation

One **additional calibration** interprets $A/T,B/T$ as the two probabilities of a [binary report](RECORD_TREE.md). For $0<B<A$ in principal axes this gives the report contrast $q=(A-B)/T$ and the first-layer squared gap $M_1^2=q^2/(1-q^2)$. Under that choice, `gap_release` and `gap_threshold` give

$$
(1+M_1^2)\Delta=\tfrac34 T,\qquad
b_{\mathrm{critical},1}=\frac{T}{2(1+M_1^2)}.
$$

At fixed intensity, a larger calibrated gap gives **less** tolerance to noise in this orientation test. The report favours the strong axis as phase lag disappears. Learning which axis dominates and learning the sign of a phase lag are different measurements.

`Spine.alignment_resolution` also assumes the earlier network, full flow resolution, whole-mass identification, Hawking-temperature registrar and [heat budget](GRAVITY_RECORD.md). The tree may be read at any depth. For $H=\mathrm{Re}^{9/4}\log 2/(4\pi)$ the earlier bound implies $H\le M_1^2$. Thus $(1+H)\Delta\le 3T/4$, and distinguishing the two mirror inputs with this signed detector over **any finite window** requires $3(1+H)b<2T$. No physical equivalence between oscillator power, mass, registration heat and spacetime has been established. The argument supplies a consistency test if those identifications are proposed.

## A conservative control

To test the intuition that alignment necessarily entails energy transfer, consider a separate pair interaction of complex amplitudes $z,w$ with real $u,v$ satisfying $u^2+v^2=1$.

$$
(z,w)\longmapsto(uz+ivw,uw+ivz).
$$

`exchange` proves conservation of total intensity and a change in the first intensity of $v^2(|w|^2-|z|^2)-2uv\,\mathrm{Im}(\bar z w)$. Equal-power aligned or antialigned inputs exchange zero net intensity in this control. At equal powers the magnitude of the transfer is maximal in quadrature. A specific coupling and a record mechanism are needed to connect phase, transfer and memory. This control gives no universal rule for other interactions.

## Context and reproduction

The matrix operation uses a familiar power iteration. With the modes as columns of $Z$, the update is $ZZ^\top Z/\|Z\|_F^2$. For background on raising singular values to odd powers see [Halko, Martinsson and Tropp, §4.5](https://amath.colorado.edu/faculty/martinss/Pubs/2010_HMT_random_review.pdf). [Skardal, Ott and Restrepo](https://arxiv.org/abs/1107.1511) analyse phase clustering from higher harmonics in a different oscillator model. Neither reference is evidence for the physical calibrations here.

Run `python3 -B checks/verify_phase_alignment.py` from the repository root. It evaluates pair updates directly using fractions, tests 216 seeded rational updates, and checks controls including isotropy, a fixed line, alternative attenuation, six-place rounding, the mirror threshold and a conservative mixer. For the infinite example it sums both geometric tails exactly, compares the history to the two-mode prediction and checks the removal thresholds through 16 actions. The four-mode count reconstructs the ratio from two intensities with an exact rational square root before taking numerical logarithms. Tests use synthetic states only. The Lean proofs cover the stated real-valued cases.
