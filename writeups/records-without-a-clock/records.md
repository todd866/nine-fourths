# Records Without a Clock

## A Machine-Checked Theory of Measurement, from Quantum States to the Einstein Equation

Ian Todd, Sydney Medical School, University of Sydney

*Draft, not yet submitted. The PDF (records.pdf) is the reference version; this Markdown is converted from the LaTeX source and may render some notation imperfectly.*

### Abstract

Measurement makes a record of a physical process. What can such a record
retain without a common clock, and what does it cost to keep making
records with reusable memory? For finite pair data with everywhere-
nonzero entries over a field, observations invariant under independent
vertex shifts factor through closed-walk products. For complex entry
polynomials on finite label and vertex sets, invariant monomials are
products of closed walks. A positive, normalised linear functional on a
finite complex matrix algebra has a unique density matrix. A
nonnegative, normalised assignment on all its effects that is additive
for admissible sums has a single Born density. Each supplied ideal
matrix-fluid trajectory transports a prepared density by unitary
conjugation with a state-dependent generator. In a nonempty finite-
memory model that charges only for unbiased-bit resets, the minimum
average heat tends to one Landauer unit per write. In the supplied
normal-frame geometry of dimension at least three, local horizon
Clausius balance in bit units gives the Einstein equation. Along the
positive-mass Schwarzschild family, the marginal energy per horizon bit
equals the Landauer unit at the Hawking temperature. A local receiver
turns nested phase coincidences into ticks. Its threshold controls how
often the clock writes, and free comoving matter waves give an explicit
proper-time calibration. Lean checks the receiver and calibration
identities. A geometric calculation gives the high-threshold clock rate.

## Introduction

A measurement produces a record when a registration device retains a
distinguished outcome. The physical process can change between such
registrations. Two questions then arise. Which distinctions can the
record retain when the parts of a system have independently adjustable
clock settings? What heat must the registering apparatus deliver to its
bath when it must repeatedly recover blank memory? These questions
concern the contents of a record and the thermodynamic conditions of
producing it.

The algebraic answer depends on the model of clock changes. Here
independent shifts act on pair data by changing the clock convention at
each endpoint. Closed-walk products survive these shifts. On
everywhere-nonzero real pair data a suitable shift can change any
off-diagonal entry. The thermodynamic answer depends on the memory
cycle. Resetting a uniformly distributed bit in contact with a bath at
temperature $`T`$ costs at least $`k_{\mathrm B}T\ln 2`$ in heat
(Landauer 1961). The same bound applies to a write followed by this
reset. A finite stock of fresh memory postpones the resets. At fixed
memory capacity the initial supply of blank cells contributes a
vanishing correction to the minimum average heat.

These facts motivate a theory of measurement as registration. The
quantum part adds the complex matrix algebra, positivity and
normalisation of expectations, and additivity for effect probabilities.
Its dynamics use an evolution law or a supplied transport. The gravity
part uses the local null pencils, heat flux, area entropy density and
Unruh temperature of Jacobson (1995). It uses the Landauer heat unit to
express the local Clausius relation. Both constructions make the
assumptions of measurement explicit using different mathematical
structures.

The programme has one physical premise and two hypotheses. **Premise P
(registration)** identifies accessible spacetime readouts with the
records of an underlying interaction law. On the thermal branch a
registrar makes each record, with a Second-Law write-and-reset cycle
supplying the heat bound. For separated-product encodings we budget one
cell per term and assume the record has enough cells for the specified
rank bound. **Hypothesis H1 (resolved whole)** supplies a flow law
containing a specified closed triad and a finite record whose
cardinality is at least the stipulated cell count.
Section <a href="#sec:spine" data-reference-type="ref"
data-reference="sec:spine">7</a> gives the instance used by the library.
**Hypothesis H2 (code layer)** supplies a system with its own H1 flow
and a surjective real-linear code from a pseudometric real module to a
finite real module of dimension at most two. The image of a state under
this code is its shadow. A separate rate layer has positive bandwidth
and threshold parameters. Several component theorems require only their
local hypotheses.

The proofs are written in Lean 4 with Mathlib (<span class="nocase">de
Moura and Ullrich</span> 2021; The mathlib Community 2020; Todd 2026).
The Mathlib script enumerates and audits the theorems and lemmas in
`Whole` and `Unification`. The core script checks its explicit axiom
audits. Appendix <a href="#app:proofs" data-reference-type="ref"
data-reference="app:proofs">9</a> gives the source revision, counts and
verification commands.

## Clocks and records

Einstein’s synchronisation procedure fixes simultaneity in a chosen
inertial frame (Einstein 1905). The library’s
`Simultaneity.no_central_clock` excludes a real-valued function on
$`1+1`$ events that is both invariant under all boosts and strictly
increases with coordinate time at every fixed spatial position. The
version `Simultaneity.not_exists_central_clock_4d` excludes the
analogous function on $`1+3`$ events using boosts along a fixed spatial
axis. The ordering condition specifies the kind of global clock at
issue.

The algebraic model starts from an action on pair data. For a finite set
of vertices over a field, the local shift sends $`X_{ij}`$ to
$`u_iX_{ij}u_j^{-1}`$ for an invertible scalar $`u_i`$ at each vertex.
The orbit criterion on everywhere-nonzero data is a special case of the
diagonal-similarity criterion of Engel and Schneider (1973,
Theorem 4.1). In the clock model,
`Clocks.shiftInvariant_iff_factors_through_cycles` formalises its
readout consequence. An observation is invariant under all such shifts
exactly when it factors through all closed-walk products. A walk can
repeat vertices, and diagonal entries are loops of length one. Over the
reals a suitable shift changes each off-diagonal coordinate, as in
`Clocks.entry_not_shiftInvariant`. A supplied clock consists of a
gauge-fixing section and a synchronisation carrier linking every ordered
pair. The readout `Clocks.CentralClock.entryOfOrbit` evaluates entries
of the selected representative on the orbit. In the core integer-phase
model, a trilinear monomial has zero total additive shift for every
integer shift exactly when each vertex has zero weight. When all three
factors are off diagonal, the balanced monomials are the two
orientations of a triangle (Todd 2026).

A cut is a partial view of a multilinear law. A flattening groups its
variables into two blocks and views the tensor as a linear map between
them. Equal flattening ranks can coexist with different full laws. For
matrices of side $`n\geq 2`$ over a field, `Whole.cuts_do_not_fix_whole`
rules out an exact linear factorisation of matrix multiplication through
`Whole.diagLaw`, the coordinatewise product on $`n^2`$ coordinates. For
real pair data of the same size, `QuantumClassical.pairDataLaw_apply`
gives the family
``` math
\bigl(\operatorname{pairDataLaw}_{n,\alpha,\beta}(X,Y)\bigr)_{ij}
 = \alpha\sum_{k=1}^{n} X_{ik}Y_{kj} + \beta\,\delta_{ij}X_{ii}Y_{ii}.
```
The second term is supported only on the matrix diagonal. For this
family, `QuantumClassical.pairDataLaw_dichotomy` states that the real
border rank exceeds the largest flattening rank exactly when
$`\alpha\ne 0`$.

For three square response slices $`M_0,M_1,M_2`$, the separating test
uses the adjugate form of Strassen’s commutation equations (Strassen
1983)
``` math
\begin{equation}
 \mathcal S(M_0,M_1,M_2)
 = M_1\operatorname{adj}(M_0)M_2 - M_2\operatorname{adj}(M_0)M_1 .
 \label{eq:test}
\end{equation}
```
When $`M_0`$ is invertible, vanishing of $`\mathcal S`$ is equivalent to
commutation of $`M_1M_0^{-1}`$ and $`M_2M_0^{-1}`$. The adjugate makes
the test polynomial, so it also applies at singular $`M_0`$. The library
proves $`\mathcal S=0`$ for finite square matrices over a commutative
ring with shared left and right factors through diagonal matrices of the
same side, and passes the identity to entrywise limits over the reals.
Strassen’s border-rank implication gives a lower bound above $`c`$ when
the test is nonzero on real slices of side $`c`$. The bound also holds
for any real law that restricts to the slice-triple law by linear maps
in all three legs.
Section <a href="#sec:spine" data-reference-type="ref"
data-reference="sec:spine">7</a> applies the test to the real H1 triad.
To establish excess over the largest cut by this test, that cut must
itself have rank at most $`c`$, as it does when all three legs have
dimension $`c`$.

## Quantum description from clock-free records

## Closed words and positive functionals

For complex matrix entries the local phases form a circle at each vertex
and act by diagonal unitary conjugation. For finite label and vertex
sets, `Quantum.clockRecord_iff_closedLoops` says that invariant complex
entry polynomials are exactly those supported on monomials that split
into products of closed walks. This formalises the
dimension-vector-$`(1,\ldots,1)`$ case of the quiver invariant theorem
of Le Bruyn and Procesi (1990) as a statement about clock records, with
one directed arrow per labelled entry. The matrices being evaluated may
have zero entries. The orbit statement in
Section <a href="#sec:clocks" data-reference-type="ref"
data-reference="sec:clocks">2</a> applies to one everywhere-nonzero
array under arbitrary nonzero scalar shifts. Circle shifts also preserve
the entry magnitudes $`|X_{ij}|`$, which lie outside the entry
polynomial algebra. With decidable vertex equality, a word trace
$`\operatorname{tr}(A_{\ell_1}\cdots A_{\ell_m})`$ sums closed products
over vertex indices. `Quantum.wordTrace_clockRecord` proves invariance
at any word length, and `Quantum.wordTrace_is_loop_sum` checks that the
polynomial support consists of closed-walk monomials.

The state theorem makes a further choice about the domain of
expectations. Take the full algebra $`M_N(\mathbb C)`$, with
$`N\geq 1`$, and a complex-linear functional $`\varphi`$ on it. Require
$`\varphi(A^\dagger A)\geq 0`$ and $`\varphi(I)=1`$. The trace pairing
is nondegenerate, and positivity on squares makes its representing
matrix positive semidefinite. The result is
``` math
\begin{equation}
 \exists!\ \rho \quad \text{with}\quad \rho\succeq0,\quad \operatorname{tr}\rho=1,\quad
 \varphi(A)=\operatorname{tr}(\rho A)\quad\text{for all }A\in M_N(\mathbb C).
 \label{eq:state}
\end{equation}
```
Conversely a density matrix gives such a functional. This conditional
characterisation uses linearity on all matrices. The classification of
invariant polynomials alone does not prescribe that domain or determine
a state from a list of loop values. When matrices are expressed in a
changed clock convention, the trace of the state and observable product
has the same value under a common conjugation.

## Effects and the Born rule

An effect $`E`$ satisfies $`0\preceq E\preceq I`$ in the finite complex
matrix algebra. The library takes a single nonnegative assignment
$`\mu(E)`$ on all effects, normalised at $`I`$ and additive whenever
$`E+F\preceq I`$. These are the inputs of `Quantum.EffectProbability`.
The proof extends the probability to the positive cone, then to a
positive complex-linear functional on the matrix algebra.
Equation <a href="#eq:state" data-reference-type="eqref"
data-reference="eq:state">[eq:state]</a> provides a density, and the
theorem concludes
``` math
\begin{equation}
 \mu(E)=\operatorname{tr}(\rho E).
 \label{eq:born}
\end{equation}
```
The same density serves every choice of measurement. This is the
finite-dimensional effects version of the representation theorem (Busch
2003), extending the line of Gleason (1957), whose theorem concerns
probabilities on subspaces. The effects assumption applies also in
dimension two. A finite family of orthogonal projections summing to
$`I`$ gives the projective special case. For a rank-one outcome
$`P_e=|e\rangle\langle e|`$ with $`e`$ a unit vector, its probability is
$`\langle e,\rho e\rangle`$. For a pure preparation $`\rho=P_\psi`$ with
$`\psi`$ a unit vector, this is $`|\langle e,\psi\rangle|^2`$.

In the finite quantum bridge the separating witness supplies a
particular preparation. For general complex response slices with nonzero
obstruction $`S`$, normalising $`S^\dagger S`$ gives a
response-dependent density that represents a positive record functional
and yields a common probability assignment on effects. For every H1
truncation containing the fixed witness,
`Quantum.galerkin_prepared_density` gives $`\rho=I_2/2`$. The
preparation therefore predicts probability $`1/2`$ for every rank-one
outcome.

## Dynamics and the matrix-fluid correspondence

For matrix side $`N>0`$, the finite torus Weyl bracket has an exact sine
coefficient with dimensionless scale $`\hbar_N=2\pi/N`$. At fixed
integer mode indices, the rescaled coefficient tends to the Poisson
coefficient as $`N\to\infty`$.

For a time-independent Hermitian $`H`$, an initial density $`\rho_0`$
and this choice of scale, the finite evolution is
``` math
\begin{equation}
 \dot\rho=-\frac{i}{\hbar_N}[H,\rho],\qquad
 U(t)=\exp(-itH/\hbar_N),\qquad \rho(t)=U(t)\rho_0U(t)^\dagger .
 \label{eq:vn}
\end{equation}
```
The library proves that this orbit has the given derivative and
preserves the density conditions. Every solution on the real line
satisfying the displayed derivative at all times follows the unitary
orbit of its value at zero.

A separate construction gives all three objects in an ideal matrix-fluid
model of Zeitlin type (Zeitlin 1991). On a nonempty finite complex
matrix space, supply an anti-Hermitian vorticity $`W(t)`$ solving
$`\dot W=[B(t),W]`$ on a convex time interval containing zero. The
stream map $`P_{\!f}`$ preserves anti-Hermitian matrices and gives
$`B(t)=P_{\!f}(W(t))`$. Supply a transport solving
$`\dot U=B(t)U,\ U(0)=I`$ on that interval. The stated derivatives are
taken within the interval. The proof derives unitarity and transported
vorticity from those data. To obtain a state, take a preparation $`f`$
equivariant under every unitary conjugation with positive semidefinite
$`f(iW(0))`$ of nonzero trace. The same $`U`$ transports the state and
the intervention:
``` math
\begin{equation}
 \rho(t)=\frac{f(iW(t))}{\operatorname{tr}f(iW(t))},\qquad
 H_{\mathrm{eff}}(t)=i\hbar_N B(t),\qquad
 E(t)=U(t)E(0)U(t)^\dagger .
 \label{eq:fluid}
\end{equation}
```
The state satisfies the von Neumann equation with $`H_{\mathrm{eff}}`$.
Powers of $`W`$ have conserved traces, which are loop records. Transport
preserves the effect interval bijectively and the Born probability of a
co-transported effect is constant. Holding an effect fixed is a
different protocol. `Correspondence.fluid_is_quantum` collects these
statements for a single $`N`$-level system along its supplied fluid
trajectory. The generator $`H_{\mathrm{eff}}=i\hbar_N P_{\!f}(W)`$
depends on the vorticity state, so each trajectory is a unitary
conjugation with its own transport. The Zeitlin flow map
$`W(0)\mapsto W(t)`$ is in general nonlinear. Superpositions of initial
states do not in general evolve as superpositions. The correspondence
establishes trajectory-wise transport in one matrix algebra, without
giving linear many-body quantum evolution.

The viscous model supplies an anti-Hermitian matrix solution on the
whole real line. It adds $`\nu L(W)`$ with $`\nu>0`$, where $`L`$ is
trace-free and dissipative in the Hilbert–Schmidt product, with equality
in the dissipation bound only in its kernel.
`Correspondence.ViscousZeitlinFluid.viscosity_decoheres` proves that
enstrophy $`\operatorname{tr}(W^\dagger W)`$ is nonincreasing and falls
strictly between endpoints that enclose a time with $`L(W)\ne 0`$. The
endpoint vorticities are inequivalent under unitary conjugation, and the
characteristic polynomials of $`iW`$ differ. For real $`\epsilon\ne 0`$
and nonzero normalising trace at zero, the purity functional of the
affine normalisation of $`I+\epsilon iW`$ also decreases strictly. To
interpret it as density-matrix purity one needs positivity. For example,
$`\epsilon^2\operatorname{tr}(W(0)^\dagger W(0))\leq 1`$ suffices at
nonnegative times with nonzero normalising trace. A normalised square,
by comparison, is invariant under nonzero scalar rescaling. Here
decoherence refers to loss of affine purity and unitary transport in the
stated model.

## The cost of a record

## Write, reset and reuse

In the formal model a thermodynamic process has an initial and final
distribution on a finite state space and delivers heat $`Q`$ to a
positive-temperature bath. Its `Landauer.ThermodynamicProcess` field
`second_law` assumes nonnegative total entropy production, with bath
entropy change $`Q/T`$. Erasure to a point mass then costs at least the
initial Gibbs entropy times $`T`$. In particular a uniformly distributed
binary cell costs at least $`k_{\mathrm B}T\ln 2`$ to reset (Landauer
1961).

A registration cycle copies the event into a blank cell and then resets
the cell. The write acts on the joint source and memory. A faithful copy
preserves their joint entropy, since the probabilities on the diagonal
of the joint distribution are those of the source. The Second Law bounds
write heat below by zero. Resetting the copy, treated as an unbiased bit
without retained side information in the reset model, supplies the
Landauer cost. The registrar sums cycle heat over a finite set $`R`$ of
registered cells, so
``` math
\begin{equation}
 Q(R)\geq |R|k_{\mathrm B}T\ln 2.
 \label{eq:heat}
\end{equation}
```
A nested cut $`R_{\mathrm c}\subseteq R`$ costs less when it drops
cells, with the difference given by the heat assigned to
$`R\setminus R_{\mathrm c}`$. More general whole-to-cut comparisons
require separate bounds on the sizes and costs of their respective
records. An ideal cut is priced by multiplying its modelled bit count by
the Landauer unit.

A write need not reset a cell at the same instant. The steady model has
$`C>0`$ one-bit cells. Valid runs write into blanks and reset filled
cells, and their heat account charges only for resets of uniform bits.
For $`w`$ writes at least $`w-C`$ resets are required from any legal
initial occupancy. For $`w\geq C`$, a run starting from blank memory
attains the minimum by filling the cells and then resetting and reusing
them.
``` math
\begin{equation}
 Q_{\min}(w,C)=(w-C)k_{\mathrm B}T\ln 2,\qquad
 \lim_{w\to\infty}\frac{Q_{\min}(w,C)}{w}=k_{\mathrm B}T\ln 2\quad(C\ \text{fixed}).
 \label{eq:steady}
\end{equation}
```
For $`w\leq C`$ the model admits zero heat with no resets. Unbounded
memory can supply fresh cells for arbitrarily many writes. This is the
reversible-computation loophole (Bennett 1973) in operational form. The
heat bound here is a consequence of reuse under the specified entropy
loss. It does not price an isolated reversible copy, correlation-aware
erasure, or the cost of building the memory itself.

## Synchronisation and readout

Coupling can align two systems even when a registrar produces an empty
record. In the real inner-product model, the common internal dynamics
preserve the norm of the mean. Symmetric diffusive coupling at rate
$`\kappa>0`$ contracts the norm of the difference by $`e^{-2\kappa t}`$.
At the supplied finite set of ticks, a monitor of the mean norm that
starts below threshold stays below it. Its record is empty and its
registration heat is zero. The coupling’s energy dissipation is
accounted for separately. This is
`Synchrony.CoupledPair.pair_synchronises_without_records`.

The co-advected model supplies two complex matrix trajectories and their
transport for all real times, with a shared skew generator and identity
transport at zero. Positive coupling contracts the error enstrophy by
$`e^{-4\kappa t}`$, and the mean retains its trace powers. Give each
trajectory an attached real trilinear law with a separating witness.
Under pullback by the common unitary conjugation, each law still has a
witness by `Synchrony.wholes_synchronise_dynamically`. The spine obtains
these two input witnesses if the H1 slice law is a linear restriction of
each attached law.

## Gravity at the boundary of registration

## Local Clausius balance in bits

Jacobson (1995) used the equilibrium Clausius relation on each local
Rindler horizon to obtain the Einstein equation. A pencil is a small
bundle of null generators through a local horizon cross-section. Use
$`k_{\mathrm B}=1`$ in this subsection and write $`\eta>0`$ for entropy
per unit area. The effective area change $`\delta A`$ is the leading
pencil area coefficient with the past-horizon orientation. Its signed
entropy change in bits is $`\delta N_{\rm bit}=\eta\,\delta A/\ln 2`$.
Matching the registrar’s bath parameter to the local Unruh temperature
turns its linear bit-to-heat conversion into the Clausius right-hand
side.
``` math
\begin{equation}
 \delta Q=T_U\ln 2\,\delta N_{\rm bit}=T_U\eta\,\delta A .
 \label{eq:clausius}
\end{equation}
```
The first equality imposes equilibrium balance at every point and
nonzero null generator. The second is a conversion of units. The
expression acts on signed real entropy bits, whereas the finite-memory
bound counts completed operations.

The geometric proof has a local part. In a supplied normal chart, the
library proves the pointwise contracted Bianchi identity for its smooth
metric data and vanishing divergence of the Einstein tensor at the
point. The null Raychaudhuri equation (Jacobson 1995, Eq. (4)) applies
to an affinely parametrised null generator. With the optical map zero on
the transverse screen at the section, the expansion derivative there is
$`-R_{ab}u^a u^b`$. Over the past affine interval $`[-L,0]`$ with
$`L>0`$, integrating the first-order expansion gives the leading area
change $`(L^2/2)R_{ab}u^a u^b`$ per unit transverse area. Write
$`a=L^2/2`$ for the pencil weight.

The pencils supply symmetric stress, flux
$`\delta Q=\kappa a\,T_{ab}u^a u^b`$, Unruh temperature
$`T_U=\hbar\kappa/(2\pi)`$ and universal area entropy density $`\eta`$
(Unruh 1976; Jacobson 1995). The positive acceleration $`\kappa`$ and
pencil weight cancel from the balance. The residual symmetric tensor
$`R_{ab}-2\pi T_{ab}/(\hbar\eta)`$ vanishes on all nonzero null
contractions. In dimension at least three the null-cone lemma identifies
it as a scalar multiple of the metric in each supplied normal frame. The
region supplies compatibility of chart derivatives with field divergence
and scalar differential, the divergence rule for scalar metric
multiples, conservation of stress-energy and the principle that a
function of zero differential on the region is constant. Together with
the local Bianchi identity this gives the equation in the supplied
frames.
``` math
\begin{equation}
 R_{ab}-\tfrac12 Rg_{ab}+\Lambda g_{ab}
 =\frac{2\pi}{\hbar\eta}T_{ab},\qquad
 G_{\rm N}=\frac{1}{4\hbar\eta}\quad(c=1).
 \label{eq:einstein}
\end{equation}
```
A single integration constant $`\Lambda`$ serves the entire region. The
conversion to $`G_{\rm N}`$ expresses the coupling in terms of the input
entropy density. Conversely, null contraction of the frame equation
recovers the same bit balance with the matched bath and pencils. The
coordinate route obtains the field Bianchi identity from the chart
identities and the region’s compatibility assumptions. The standalone
Jacobson interface takes field Bianchi as an input.

## Capacity and marginal evaporation energy

For the Schwarzschild family of positive mass $`M`$, restore $`c`$ and
$`k_{\mathrm B}`$. The library uses the Schwarzschild area and Hawking
temperature formulas and expresses Bekenstein–Hawking entropy as a real
bit budget (Bekenstein 1973; Hawking 1975). The Schwarzschild case of
the Smarr relation (Smarr 1973) gives the corresponding energy budget.
``` math
\begin{equation}
 S_{\rm BH}=\frac{k_{\mathrm B}c^3 A}{4G\hbar},\qquad
 N_{\rm BH}=\frac{S_{\rm BH}}{k_{\mathrm B}\ln 2},\qquad
 N_{\rm BH}k_{\mathrm B}T_H\ln 2=T_H S_{\rm BH}=\tfrac12 Mc^2 .
 \label{eq:smarr}
\end{equation}
```
This budget multiplies the whole capacity by the instantaneous
temperature. As $`M`$ changes, the temperature changes too. Cortês and
Liddle observed that the marginal identity saturates the Landauer
bound.[^1] In the library this identity is
``` math
\begin{equation}
 \frac{d(Mc^2)}{dN_{\rm BH}}=k_{\mathrm B}T_H\ln 2 .
 \label{eq:evap}
\end{equation}
```
`BlackHole.evaporation_at_landauer_bound` proves this identity of the
Schwarzschild formulas. It also gives an ideal endpoint erasure with the
same heat, specified by initial and final bit distributions and zero
excess entropy production. For a decrease of both mass energy and
horizon bits, the energy lost per bit lost equals the instantaneous
Landauer unit. A spectrum and evaporation history would require a model
of the radiating field.

Take a finite record and a registrar satisfying the per-cell Landauer
bound at the Hawking temperature. If the record has more cells than
$`N_{\rm BH}`$, its assigned bit entropy exceeds $`S_{\rm BH}`$ and its
registration heat exceeds $`Mc^2/2`$. The theorem
`Spine.turbulent_record_exceeds_horizon` applies this comparison when
H1’s lower bound already exceeds the Schwarzschild bit budget.

## Metatime

A registered clock has a nonnegative, nondecreasing accumulator whose
integer part counts completed writes. A positive finite channel rate
bounds the accumulator’s increase per unit of the registrar’s
nondecreasing elapsed time. On a continuous real-parameter arc in a
metric state space with distinct endpoints, some subinterval of positive
length has a constant count and distinct endpoint states. This uses only
monotonicity and the finite range of counts between the endpoints. If
the state stayed constant within each count level, continuity at
transitions would make the entire arc constant.

The bundled theorem `Metatime.metatime_necessary` also takes finitely
indexed real response slices with a nonzero separating test. On the
silent stretch, two distinct states give the same count, so a decoder
using only that count cannot reconstruct the state at every time. Any
monotone function of the count is likewise constant there. The real
parameter used to specify the arc already orders that stretch. I use
*metatime* for this continuous change that the registered count leaves
unresolved.

The continuum result concerns the polarised real trilinear interaction
on finitely supported solenoidal Fourier fields on $`\mathbb Z^3`$. For
every finite bound on separated border rank, some finite Fourier
restriction of this law exceeds the bound, even when pointwise limits of
sequences of separated laws are allowed.
`Metatime.change_beyond_every_record` establishes
`Metatime.ContinuumObstruction` for a supplied positive-rate channel.
Given a registrar obeying the per-cell Landauer bound and any finite
heat and time budgets, there is a single truncation for which both
budgets are exceeded by every record whose cardinality bounds the real
border rank and whose elapsed time meets the channel constraint. This is
a cost of the specified representation on the finite-support domain.

## A clock that writes on coincidence

Consider a receiver at which several oscillations meet. Let $`p_i>0`$ be
their local amplitudes divided by their sum, and measure phases
$`\phi_i`$ in radians. The receiver reads the normalised intensity
``` math
\begin{equation}
 C=\left|\sum_i p_i e^{i\phi_i}\right|^2,\qquad
 1-C=\sum_{i<j}p_i p_j\left|e^{i\phi_i}-e^{i\phi_j}\right|^2 .
 \label{eq:beat-deficit}
\end{equation}
```
A common carrier phase cancels. Every pair agrees at $`C=1`$. At finite
tolerance the weights determine how far a weak mode can depart from the
others. The phases compared here meet at one physical receiver. In the
independent clock conventions of
Sect. <a href="#sec:clocks" data-reference-type="ref"
data-reference="sec:clocks">2</a>, the analogous inputs would have to be
comparable return amplitudes, for instance phases of closed-walk
products.

The receiver arms when $`C`$ falls to $`L`$, triggers a write at the
first subsequent rise to $`H>L`$, and waits for another low before
triggering again. A bright interval can then initiate a single record.
Any strictly increasing bijective relabelling of the same observed
trajectory preserves the order and number of these triggers. For two
modes of distinct frequencies the intensity repeats at their difference
frequency. If the thresholds lie strictly between its minimum and
maximum, there is one write per beat. With three initially aligned tones
at $`f_0, f_0+1`$ and $`f_0+0.1`$ Hz, the fast pair realigns each second
and the three realign every ten seconds
(Fig. <a href="#fig:beat-clock" data-reference-type="ref"
data-reference="fig:beat-clock">1</a>). Coincidence detection has
precedents in models of interval timing (Miall 1989). Mode-locked lasers
provide a measured example in which the pulse envelope recurs while the
carrier phase slips (Jones et al. 2000).

<figure id="fig:beat-clock" data-latex-placement="tb">
<a href="beat_clock.pdf">View the two- and three-mode intensity traces (PDF)</a>
<figcaption>Normalised intensity for the fast pair (top) and all three
tones (bottom), calculated from Eq. <a href="#eq:beat-deficit"
data-reference-type="eqref"
data-reference="eq:beat-deficit">12</a> with equal
amplitudes in each panel. Triangles in the lower panel mark write
triggers at the rising threshold 0.98 (dashed), just before exact
alignment at 0 and 10 s. The receiver rearms at 0.85 (dotted). The
carrier frequency cancels from both traces.</figcaption>
</figure>

These triggers can drive the spine’s `Metatime.RegisteredClock`. Suppose
$`|\Delta C|\leq S\,\Delta\tau`$ in the receiver’s own time, with
$`S>0`$. For fixed weights and angular frequencies $`\omega_i`$ measured
in that time, any $`S\geq 2\sum_i p_i|\omega_i-\omega_c|`$ suffices, for
any carrier frequency $`\omega_c`$. Between triggers, $`C`$ falls from
$`H`$ to $`L`$ and rises to $`H`$ again. The minimum spacing
$`2(H-L)/S`$ makes the trigger count finite on a bounded observation
window.

At service rate $`B\geq S/[2(H-L)]`$, each trigger starts one write that
completes once $`1/B`$ of receiver time has elapsed, by the next trigger
if there is one. Cumulative completed and partial work increases at most
at rate $`B`$. Its integer part counts durable writes. Under H1, a
receiver starting empty needs at least $`\mathrm{Re}^{9/4}/B`$ of its
own time to complete as many writes as the flow record has cells.

In a two-stage clock the fast receiver supplies the pulses that the slow
receiver can record. Let the fast pair deliver a pulse on turn $`k`$, at
$`t_k=k+e_k`$ in units of the fast period, with $`|e_k|<1/2`$. Give the
slow oscillator a maximum every $`m`$ fast periods. Its receiver writes
on each delivered pulse within half a fast period of a maximum at
$`mz`$, for an integer $`m\geq2`$ and $`z\in\mathbb Z`$. Exactly the
pulses with $`m\mid k`$ get through. A multiple lands inside the window;
every other nominal turn is at least one full period from every window
centre. Thus a ten-to-one clock tolerates a bounded early or late
arrival at every fast turn. Disconnecting the fast pulse stops the outer
clock even if the slow wave continues. The write can also feed back on
the waves. If each outer write corrects a fraction $`g`$ of the
fast-stage timing error and each intervening fast cycle adds at most
$`d`$ of error, the divider keeps its schedule whenever $`md<g/2`$ and
the initial pulse is in range
(Appendix <a href="#app:coincidence" data-reference-type="ref"
data-reference="app:coincidence">B</a>).

The boundary can now be varied while the waves stay the same. For $`r`$
relative phases sampled uniformly, let the detector accept intensity
within $`\epsilon`$ of its maximum. Near full alignment the fraction of
accepted configurations scales as $`\epsilon^{r/2}`$. With a constant
nonzero relative velocity, the mean rate of entries scales as
$`\epsilon^{(r-1)/2}`$.
Appendix <a href="#app:coincidence" data-reference-type="ref"
data-reference="app:coincidence">B</a> derives the coefficients and the
change of exponent when the receiver samples too slowly. The ten-second
example follows a single periodic orbit. The ensemble law describes
uniformly random initial phases. It also gives long-run rates for linear
drift with rationally independent relative frequencies. A tick selects a
neighbourhood of alignment and leaves a count in memory. A contraction
of the subsequent internal dynamics would require a model of how the
write acts back on the oscillators.

A calibration against proper time asks a further physical question. For
two free, comoving massive modes in one inertial laboratory, their phase
difference along the receiver’s path advances by
$`(m_i-m_j)c^2\,d\tau/\hbar`$.
Appendix <a href="#app:coincidence" data-reference-type="ref"
data-reference="app:coincidence">B</a> obtains this from the
relativistic dispersion relation and the plane-wave phase. When every
mode follows its rest phase law up to the same carrier drift, the whole
intensity trace is the rest trace evaluated at proper time. The same
high and low crossings then select the same local events, including
irregular coincidences. This calibrates the receiver wherever its mode
dynamics meet that condition. Optical-clock comparisons already resolve
both motion and gravitational height differences (Chou et al. 2010).

## The spine

## The H1 instance

The H1 instance uses a finite solenoidal Fourier interaction for
three-dimensional incompressible Navier–Stokes. Assume that the mode set
contains the library’s fixed closed triad and that the finite record has
at least the stipulated Kolmogorov (K41) cell count (Kolmogorov 1991).
With outer and dissipation scales $`L`$ and $`\ell`$, the assumed
relation $`L/\ell=\mathrm{Re}^{3/4}`$ gives
$`|R|\geq(L/\ell)^3=\mathrm{Re}^{9/4}`$. This premise is a cardinality
bound on the record. Polarisation removes the linear viscous term from
the interaction.

The first check on the retained triad is the separating test. It is
nonzero on three real slices of side two, which rules out two
independent separated channels. Three products suffice and the output
flattening has rank three, so this response has exact rank and border
rank equal to its largest cut (`Triads.nsSliceTripleLaw_rank_le_three`,
`Triads.nsSliceTripleLaw_third_flattening_rank` and
`Triads.nsSliceTripleLaw_borderRank`).

The Fourier grid is a low-dimensional shadow of the flow. For the
ordered complex advection on centred three-dimensional Fourier cubes,
`Triads.galerkin_no_excess` bounds the exact separated rank by 18 times
the output cut at every cutoff. Thus there is no exponent excess, as
made precise by `Triads.galerkin_log_rank_div_log_cut`. The bound allows
a finite-size rank gap. The clock-free and clocked comparison in
Section <a href="#sec:discussion" data-reference-type="ref"
data-reference="sec:discussion">8</a> is a proposed registration
protocol for this H1 flow.

Zeitlin’s matrix fluid is a separate example from two-dimensional ideal
hydrodynamics (Zeitlin 1991). It retains a Lie–Poisson bracket and
vorticity invariants. `InfiniteWhole.matMulLaw_isRestriction_zeitlinLaw`
embeds real $`m\times m`$ matrix multiplication as a linear restriction
of the $`\mathfrak u(2m)`$ commutator law. For $`m\geq 2`$, the embedded
multiplication tensor has border rank greater than its largest
flattening rank.

The H1 record heat is at least $`\mathrm{Re}^{9/4}k_{\mathrm B}T\ln 2`$,
or $`\mathrm{Re}^{1/4}`$ times the ideal Landauer price of
$`\mathrm{Re}^2`$ bits in the same bath. Along the supplied H1 ladder
calibrated by $`\mathrm{Re}=n`$ for $`n\geq 1`$, the ratio diverges. The
ratio also diverges for cuts priced by the same registrar with at most
$`n^2`$ cells, nonempty for $`n\geq 1`$, and with a common positive
upper bound on per-cell heat. When the H1 lower bound exceeds
$`N_{\rm BH}`$, the matched Hawking-temperature registrar crosses both
Schwarzschild budgets. For a continuous arc with distinct endpoint
states, the metatime bridge also gives a write-time bound of
$`\mathrm{Re}^{9/4}/B`$ from a reset at rate $`B`$ once the count
reaches the H1 record cardinality.

A separate result concerns the matrix multiplication exponent
$`\omega`$. OpenAI’s 24 November 2026 preprint reports $`\omega_F=9/4`$
over every field. The released Lean statement uses division-free
arithmetic and requires formal polynomial identities over finite fields.
The preprint and its released Lean proof, which uses only the three
standard axioms, have yet to undergo independent peer review.[^2]
Amanov, van den Berg and Zuiddam give the upper bound over every
field.[^3] The K41 cell-count exponent and $`\omega`$ are different
quantities. The heat and time inequalities use K41, and nothing proved
in this paper depends on the value of $`\omega`$.

## One conditional theorem

`Spine.spine` combines the four conclusions of `Chain.unification` with
the eighteen fields of `Spine.LaterBridges`. It takes a matrix side of
at least two, real law coefficients and an observation type, an H1 flow
and Reynolds ladder, an H2 system with its own flow, and a metric state
space for the metatime field. It also takes a region and pencils in
dimension at least three, with bit Clausius balance at the canonical
local horizon baths. The H1 and continuum heat results use the supplied
memory registrar. The steady runs share only its bath and supply their
own cells and erasure processes. Individual fields retain their local
hypotheses and may take their own registrars.
Table <a href="#tab:spine" data-reference-type="ref"
data-reference="tab:spine">[tab:spine]</a> lists the bridges discussed
here, of the 22 in the pinned spine.

<div class="longtable">

@L.18L.41L.35@

  
Bridge & Lean declaration & Scope  
Bridge & Lean declaration & Scope  
Clock and whole & `Chain.bridge_one_no_clock_to_whole` & Fixed Lorentz
and scalar-shift models, nonzero real pair data, real law coefficients
and side $`n\geq 2`$.  
H1 whole and heat & `Chain.bridge_two_turbulent_whole` & H1 flow and
ladder, Second-Law memory registrar.  
Horizon gravity & `Chain.bridge_three_einstein_of_registration_clausius`
& Region, equilibrium pencils, flux, temperature and bit Clausius
relation.  
Code and timing & `Chain.bridge_four_intelligence_and_time` & The
rate-independent H2 shadow leaves the slice law intact by construction.
At an assigned price of one Landauer unit per real image dimension and
per separated product term, the shadow costs less than the separated
policies with a stipulated cut-bounded after-law. A physical heat
comparison requires a finite encoding, precision and a reset
distribution. A separate layer caps the write rate.  
Quantum laws & `Quantum.galerkin_quantum` & The retained triad gives a
side-two preparation and packages the conditional side-two state, effect
and evolution laws.  
Continuum restriction & `Spine.turbulent_truncation_in_continuum` &
Fourier truncation in the flow structure.  
Continuum heat and time &
`InfiniteWhole.continuum_registration_heat_and_time_unbounded` & Shared
Landauer registrar, positive channel rate and a finite record large
enough for the real border-rank bound.  
Metatime and write-time & `Metatime.metatime_from_nine_fourths` & H1,
continuous arc with distinct endpoint states and a registered clock. The
write-time bound starts at reset and applies when the count reaches the
record cardinality.  
Collapse readout & `Collapse.collapse_ends_registered_time` & With H1,
the mean-centred binary tail indicator of
$`\lvert f_d-\mathbb E f_d\rvert\geq\delta`$ on the uniform cube has
vanishing entropy as $`d\to\infty`$ for fixed $`\delta>0`$ and
sensitivity at most $`1/d`$ per coordinate. Mean writes vanish if each
unit window writes at most once on antipodal disagreement and zero times
on agreement.  
Horizon capacity & `Spine.turbulent_record_exceeds_horizon` & H1,
positive Schwarzschild mass, Hawking-temperature registrar and capacity
threshold.  
Marginal evaporation & `BlackHole.evaporation_at_landauer_bound` &
Schwarzschild thermodynamic expressions and positive mass.  
Prime code & `Primes.primes_bridge` & Arithmetic coding and partition
identities for inverse temperature above one with a prime registrar.
Loop identities for a finite real matrix, a shift and positive walk
length.  
Ideal correspondence & `Correspondence.fluid_is_quantum` & Ideal
solution, transport and admissible equivariant preparation.  
Viscous correspondence &
`Correspondence.ViscousZeitlinFluid.viscosity_decoheres` & Global matrix
solution, strict dissipation at an interior instant and nonzero affine
readout parameters.  
Vector synchronisation &
`Synchrony.CoupledPair.pair_synchronises_without_records` & Coupled
solution and below-threshold clocked mean monitor.  
Matrix synchronisation & `Spine.LaterBridges.wholesSync` & Global
co-advected pair and transport. The two attached laws restrict to the H1
witness slices.  
Steady memory & `SteadyRegistrar.steady_registration_heat` & The shared
bath, with each run supplying nonempty finite memory and its own
erasures.  

</div>

Several displayed bridges use results or models from another part of the
construction. `Quantum.galerkin_quantum` uses the retained H1 triad to
supply the preparation in the finite quantum package.
`Spine.turbulent_record_exceeds_horizon` compares the H1 record with the
Schwarzschild bit and heat budgets.
`Spine.turbulent_truncation_in_continuum` places the flow’s truncation
inside the continuum law whose finite separated record is obstructed.
This restriction follows from the truncation and holds independently of
the H1 inequalities. `Synchrony.separatingWitness_of_hinge` supplies
witnesses for both attached laws in the matrix synchronisation field
when the H1 slices restrict from each. The horizon balance suffices for
the frame Einstein equation with the stated geometry and pencils.

## Discussion

A test of P requires an operational account of which timing choices can
be varied while holding the underlying interventions fixed. For a
pair-data model, specify independent shifts, fix the common conventions
used to label responses, and compare retained observations across the
shifts. A reproducible off-diagonal amplitude in the clock-free record
that follows the shift-dependent coordinate, after controlling for an
inadvertent common reference, would contradict the proposed invariant
readout. Finding additional invariants would call for revising the
transformation model or the allowed response domain.

The separating test gives a more specific contrast for H1. With a shared
timing reference, use three calibrated interventions to reconstruct the
response slices of the proposed active triad in a common gauge and
estimate $`\mathcal S`$, propagating the joint errors in the slices. The
pinned H1 slices have $`M_0=-2I_2`$, $`M_1=\operatorname{diag}(-2,0)`$
and $`M_2`$ with zero diagonal and both off-diagonal entries equal to
$`-1`$. Conjugation by $`\operatorname{diag}(1,-1)`$ fixes $`M_0,M_1`$,
sends $`M_2`$ to $`-M_2`$ and reverses the sign of $`\mathcal S`$.
Invariant features therefore agree on the two triples even though the
off-diagonal entries of $`\mathcal S`$ differ.

In the unclocked condition, use matched interventions and target
$`\det\mathcal S`$, which is invariant under simultaneous conjugation of
the slices. For side two, substitute
$`\operatorname{adj}(M_0)=\operatorname{tr}(M_0)I_2-M_0`$ into
Eq. <a href="#eq:test" data-reference-type="eqref"
data-reference="eq:test">[eq:test]</a> and measure the trace words in
the expansions of $`\operatorname{tr}\mathcal S`$ and
$`\operatorname{tr}(\mathcal S^2)`$. These invariant measurements give
$`\det\mathcal S=((\operatorname{tr}\mathcal S)^2-\operatorname{tr}(\mathcal S^2))/2`$,
with uncertainty propagated from the joint trace estimates. The pinned
slices give $`\mathcal S_{12}=-4`$, $`\mathcal S_{21}=4`$ and zero
diagonal, so the prediction in this normalisation is
$`\det\mathcal S=16`$.

A reliably nonzero determinant excludes a pre-specified bank of
independent channels of the slice size. Establishing excess requires a
comparison with the largest flattening rank. A bound incompatible with
the predicted determinant, under adequate calibration, resolution and
the claimed triad assumptions, would disconfirm that application of H1.
A single zero test is compatible with many laws and is insufficient to
establish separability. The cell-count premise has a separate test. A
record shown to resolve the stipulated degrees of freedom with fewer
cells, under the same accounting, would defeat the completeness bound
for that encoding.

These comparisons can distinguish assumptions about a physical record
from consequences of the mathematics. The invariant domain, the full
matrix algebra of expectations, the resetting protocol, the permitted
separated encodings and the local-equilibrium horizon model each fix a
different part of the problem. The library provides finite examples and
conditional theorems. Experimental point estimates, resource budgets for
a particular detector, and the identification of its clock
transformations would have to come from a measurement model and data.

The boundary of registration is a candidate place for quantum
description and gravitation to meet. The finite quantum results describe
how invariant products and admissible preparations become probabilities.
The horizon result describes how a local Clausius balance, written in
bit units, constrains geometry. Further work would have to justify when
the preparation and record of an actual physical system also supply the
horizon entropy and flux. The shared language of records gives that
question a definite form.

## Statements and Declarations

## Funding

No specific funding was received for this work.

## Competing interests

Ian Todd reports no competing interests.

## Author contributions

Ian Todd is the sole author. He developed the theses, premises and
argument and takes responsibility for the manuscript.

## Data availability

This theoretical study generated no empirical datasets.

## Code availability

The Lean library and verification scripts are available in the public
[nine-fourths release
`v2026.12.03e`](https://github.com/todd866/nine-fourths/tree/v2026.12.03e).
Appendix <a href="#app:proofs" data-reference-type="ref"
data-reference="app:proofs">9</a> identifies the public and private
commits and gives reproduction commands. The companion Lean files for
the coincidence clock and its integration with the spine are included
with this manuscript revision. The companion README lists the
integration proofs.
Appendix <a href="#app:coincidence" data-reference-type="ref"
data-reference="app:coincidence">B</a> gives the coincidence-clock
results and the manuscript proofs.

## AI use

The theses, premises and argument are mine. Anthropic Claude, OpenAI
Codex, Google Gemini and Z.ai GLM produced most of the Lean library and
much of the drafting under my direction. Lean checks the cited formal
results. The gate-volume and entry-rate asymptotics for coherent
intensity have a separate proof in
Appendix <a href="#app:coincidence" data-reference-type="ref"
data-reference="app:coincidence">B</a>. The axiom audits permit only
`propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. As an
independent check, the library at the pinned commit (the Whole,
Unification and audit modules with all their Mathlib dependencies) was
exported with `lean4export` and re-checked by two kernels outside Lean:
`con-leche` and its Rust port `con-ron`. Both accepted all 708,449
declarations.

<div class="appendices">

## Proof index and reproduction

The proof index refers to the pinned private source of Todd (2026) and
its public export.

|  |  |
|:---|:---|
| Private source | `1f79107f72ba5966a96a841ed50f24547dbf5098` |
| Public commit | `60da8445eee1bf76f9269c90af3af79ae1c481b3` |
| Public tag | [`v2026.12.03e`](https://github.com/todd866/nine-fourths/tree/v2026.12.03e) |

The core has 265 audited theorems (each checked by `#print axioms`). The
Mathlib audit covers 258 unique theorems and lemmas in `Whole` and 1,728
in `Unification`. Table <a href="#tab:spine" data-reference-type="ref"
data-reference="tab:spine">[tab:spine]</a> lists the bridges discussed
here, of the 22 in the pinned spine.

Run these commands from a checkout of the public tag, with the Mathlib
dependencies installed.

    git rev-parse HEAD
    core_lean=$(cd lean/mathlib && elan which lean)
    (cd lean/core && LEAN="$core_lean" bash verify.sh)
    (cd lean/mathlib && bash verify.sh)

In the private source, the corresponding directories are
`ontology/formal` and `ontology/formal-mathlib`. The Mathlib toolchain
file selects Lean through Elan. The same binary is used for the core
checks. The Mathlib manifest pins the dependency revisions. The
verification scripts compile the sources, check for proof shortcuts and
inspect theorem dependencies with `#print axioms`. The mathematical
content of the physical hypotheses is recorded in structure fields.
Table <a href="#tab:proof-index" data-reference-type="ref"
data-reference="tab:proof-index">[tab:proof-index]</a> maps the results
in the text to their corresponding declarations. Search the indicated
files for the declaration identifiers and inspect the enclosing
namespaces. To locate the top-level specification, run

    rg -n '^theorem spine\b' lean/mathlib/Unification/Spine.lean

The standalone Jacobson interface assumes the field Bianchi identity.
The coordinate route obtains it from the normal-chart identity and the
region’s chart-to-field premises.

<div class="longtable">

@L.22L.49L.23@

  
Result & Lean declaration & File  
Result & Lean declaration & File  
H1 and H2 inputs & `Hinge.H1` & `Hinge.lean`  
& `Hinge.H2` & `Hinge.lean`  
Thermal model for P & `Landauer.MemoryRegistrarModel` &
`Landauer.lean`  
No global clock & `Simultaneity.no_central_clock` &
`Simultaneity.lean`  
& `Simultaneity.not_exists_central_clock_4d` & `Simultaneity.lean`  
Orbit invariants & `Clocks.shiftInvariant_iff_factors_through_cycles` &
`Clocks.lean`  
Off-diagonal entry & `Clocks.entry_not_shiftInvariant` & `Clocks.lean`  
Clocked representative & `Clocks.CentralClock.entryOfOrbit` &
`Clocks.lean`  
Core clock theorem & `ClockTheorem.gauge_invariant_iff_weight_zero` &
`ClockTheorem.lean`  
& `ClockTheorem.offDiag_balanced_iff_triangles` & `ClockTheorem.lean`  
Equal flattening ranks & `Whole.matrix_mul_flattening_ranks` &
`Whole/CutsVsWhole.lean`  
& `Whole.diag_law_flattening_ranks` & `Whole/CutsVsWhole.lean`  
Whole obstruction & `Whole.cuts_do_not_fix_whole` &
`Whole/CutsVsWhole.lean`  
Pair-data family & `QuantumClassical.pairDataLaw_dichotomy` &
`QuantumClassical.lean`  
Test <a href="#eq:test" data-reference-type="eqref"
data-reference="eq:test">[eq:test]</a> & `Whole.separatingTest` &
`Whole/SeparatingTest.lean`  
& `Whole.separatingTest_simultaneous_diagonal` &
`Whole/SeparatingTest.lean`  
& `Whole.separatingTest_limit_real` & `Whole/SeparatingTest.lean`  
Polynomial records & `Quantum.clockRecord_iff_closedLoops` &
`Quantum/Records.lean`  
Word trace invariance & `Quantum.wordTrace_clockRecord` &
`Quantum/Records.lean`  
& `Quantum.wordTrace_is_loop_sum` & `Quantum/Records.lean`  
State <a href="#eq:state" data-reference-type="eqref"
data-reference="eq:state">[eq:state]</a> &
`Quantum.record_density_unique` & `Quantum/States.lean`  
& `Quantum.density_defines_record` & `Quantum/States.lean`  
Probability inputs & `Quantum.EffectProbability` &
`Quantum/Effects.lean`  
Born rule <a href="#eq:born" data-reference-type="eqref"
data-reference="eq:born">[eq:born]</a> &
`Quantum.EffectProbability.born_rule` & `Quantum/Effects.lean`  
& `Quantum.EffectProbability.projective_born_rule` &
`Quantum/Effects.lean`  
& `Quantum.pure_born_probability` & `Quantum/States.lean`  
Triad preparation & `Quantum.triangle_record` &
`Quantum/Preparation.lean`  
& `Quantum.triangle_born` & `Quantum.lean`  
Matrix scale & `Quantum.hbar` & `Quantum/Dynamics.lean`  
Weyl and Poisson & `Quantum.rescaled_weyl_bracket` &
`Quantum/Dynamics.lean`  
& `Quantum.poisson_coefficient_limit` & `Quantum/Dynamics.lean`  
Dynamics <a href="#eq:vn" data-reference-type="eqref"
data-reference="eq:vn">[eq:vn]</a> & `Quantum.unitary_orbit_deriv` &
`Quantum/Dynamics.lean`  
& `Quantum.von_neumann_solution` & `Quantum/Dynamics.lean`  
& `Quantum.propagator_preserves_density` & `Quantum/Dynamics.lean`  
Ideal fluid <a href="#eq:fluid" data-reference-type="eqref"
data-reference="eq:fluid">[eq:fluid]</a> &
`Correspondence.fluid_is_quantum` & `Correspondence.lean`  
Viscous fluid & `Correspondence.ViscousZeitlinFluid.viscosity_decoheres`
& `Correspondence.lean`  
& `Correspondence.ViscousZeitlinFluid.affine_density` &
`Correspondence.lean`  
& `Correspondence.squareState_scale_invariant` & `Correspondence.lean`  
Second-Law input & `Landauer.ThermodynamicProcess` & `Landauer.lean`  
Bit erasure and cycle & `Landauer.landauer_bit_erasure` &
`Landauer.lean`  
& `Landauer.BitRegistrationCycle.totalHeat_ge_landauer` &
`Landauer.lean`  
Record heat <a href="#eq:heat" data-reference-type="eqref"
data-reference="eq:heat">[eq:heat]</a> &
`Landauer.MemoryRegistrarModel.toRegistrar_recordHeat_ge` &
`Landauer.lean`  
Nested cut & `Registration.Registrar.recordHeat_union_eq_add_sdiff` &
`Registration.lean`  
& `Registration.Registrar.recordHeat_strictMono` & `Registration.lean`  
Steady heat <a href="#eq:steady" data-reference-type="eqref"
data-reference="eq:steady">[eq:steady]</a> &
`SteadyRegistrar.steady_registration_heat` & `SteadyRegistrar.lean`  
Fresh memory & `SteadyRegistrar.unbounded_writes` &
`SteadyRegistrar.lean`  
Silent synchronisation &
`Synchrony.CoupledPair.pair_synchronises_without_records` &
`Synchrony.lean`  
Advected laws & `Synchrony.wholes_synchronise_dynamically` &
`Synchrony.lean`  
Clausius <a href="#eq:clausius" data-reference-type="eqref"
data-reference="eq:clausius">[eq:clausius]</a> &
`Chain.horizon_minHeat_eq_clausius_rhs` & `Chain.lean`  
& `Chain.clausius_iff_registration_heat` & `Chain.lean`  
Bianchi in a frame & `Geometry.contracted_bianchi_normal` &
`Geometry.lean`  
& `Geometry.einstein_divergence_zero` & `Geometry.lean`  
Bianchi in the region & `Geometry.region_contracted_bianchi` &
`Geometry.lean`  
Equilibrium focusing & `Geometry.raychaudhuri_focusing` &
`Geometry.lean`  
& `Geometry.raychaudhuri_area` & `Geometry.lean`  
& `Geometry.integrated_linearized_area` & `Geometry.lean`  
Einstein <a href="#eq:einstein" data-reference-type="eqref"
data-reference="eq:einstein">[eq:einstein]</a> &
`Jacobson.symm_eq_smul_minkowski_of_null_vanish` & `Jacobson.lean`  
& `Jacobson.jacobson_einstein_equation_standard` & `Jacobson.lean`  
& `Geometry.einstein_of_coordinate_pencils` & `Geometry.lean`  
Einstein and Clausius & `Chain.bridge_three_horizon_gravity` &
`Chain.lean`  
Entropy and Smarr <a href="#eq:smarr" data-reference-type="eqref"
data-reference="eq:smarr">[eq:smarr]</a> & `BlackHole.bhEntropy_eq_area`
& `BlackHole.lean`  
& `BlackHole.bhBits_eq_area` & `BlackHole.lean`  
& `BlackHole.smarr_schwarzschild` & `BlackHole.lean`  
Marginal heat <a href="#eq:evap" data-reference-type="eqref"
data-reference="eq:evap">[eq:evap]</a> &
`BlackHole.evaporation_at_landauer_bound` & `BlackHole.lean`  
Capacity & `BlackHole.horizon_capacity_cap` & `BlackHole.lean`  
Count and silent arc & `Metatime.RegisteredClock` & `Metatime.lean`  
& `Metatime.silent_change_on_arc` & `Metatime.lean`  
& `Metatime.metatime_necessary` & `Metatime.lean`  
Continuum obstruction & `Metatime.ContinuumObstruction` &
`Metatime.lean`  
& `Metatime.change_beyond_every_record` & `Metatime.lean`  
Infinite border rank &
`InfiniteWhole.fullSymTriadLaw_no_finite_borderRank` &
`InfiniteWhole.lean`  
Border rank from slices &
`InfiniteWhole.borderRank_ge_card_succ_of_separatingTest_ne_zero` &
`InfiniteWhole.lean`  
Heat and deadlines &
`InfiniteWhole.continuum_registration_heat_and_time_unbounded` &
`InfiniteWhole.lean`  
H1 count & `Hinge.record_card_ge_re_nine_fourths` & `Hinge.lean`  
Triad rank and cut & `Triads.nsSliceTripleLaw_rank_le_three` &
`TriadRank.lean`  
& `Triads.nsSliceTripleLaw_third_flattening_rank` & `TriadRank.lean`  
& `Triads.nsSliceTripleLaw_borderRank` & `TriadRank.lean`  
Fourier-grid rank bound & `Triads.galerkin_no_excess` &
`GalerkinRank.lean`  
Fourier-grid exponent & `Triads.galerkin_log_rank_div_log_cut` &
`GalerkinRank.lean`  
Zeitlin matrix product &
`InfiniteWhole.matMulLaw_isRestriction_zeitlinLaw` &
`InfiniteWhole.lean`  
Product rank gap & `InfiniteWhole.matMulLaw_borderRank_ge` &
`InfiniteWhole.lean`  
Clock and whole & `Chain.bridge_one_no_clock_to_whole` & `Chain.lean`  
H1 heat and cuts & `Chain.bridge_two_turbulent_whole` & `Chain.lean`  
Horizon gravity & `Chain.bridge_three_einstein_of_registration_clausius`
& `Chain.lean`  
Code and timing & `Chain.bridge_four_intelligence_and_time` &
`Chain.lean`  
& `CodeShadow.intelligence_resists_decoherence_of_cut` &
`CodeShadow.lean`  
Combined chain & `Chain.unification` & `Chain.lean`  
Quantum laws for H1 & `Quantum.galerkin_quantum` & `Quantum.lean`  
H1 write-time & `Metatime.metatime_from_nine_fourths` &
`Metatime.lean`  
H1 horizon cross-link & `Spine.turbulent_record_exceeds_horizon` &
`Spine.lean`  
Continuum cross-link & `Spine.turbulent_truncation_in_continuum` &
`Spine.lean`  
Witness cross-link & `Synchrony.separatingWitness_of_hinge` &
`Synchrony.lean`  
& `Spine.LaterBridges.wholesSync` & `Spine.lean`  
Collapse readout & `Collapse.collapse_ends_registered_time` &
`Collapse.lean`  
Prime code & `Primes.primes_bridge` & `Primes.lean`  
Later bridge package & `Spine.LaterBridges` & `Spine.lean`  
Combined spine & `Spine.spine` & `Spine.lean`  

</div>

## What an alignment clock retains

##### Intensity and entry rate.

Take $`r+1`$ modes with fixed positive weights and $`r\geq1`$. Set
$`x_i=\phi_i-\phi_0`$ for $`1\leq i\leq r`$. Give this relative torus
uniform probability measure, with each angle in radians. Suppose
$`\dot x=v\ne0`$ is constant in the chosen time unit. Write
$`K_\epsilon=\{x:C(x)\geq1-\epsilon\}`$, $`P_\epsilon`$ for its
probability and $`J_\epsilon`$ for the ensemble mean number of inward
crossings per unit time. With $`p=(p_1,\ldots,p_r)^\top`$,
$`H=\operatorname{diag}(p)-pp^\top`$, and $`\kappa_j`$ the volume of the
unit $`j`$-ball ($`\kappa_0=1`$), the high-threshold laws are
``` math
\begin{align}
 P_\epsilon &\sim \frac{\kappa_r}{(2\pi)^r\sqrt{\det H}}\,\epsilon^{r/2},\label{eq:beat-volume}\\
 J_\epsilon &\sim \frac{\kappa_{r-1}\sqrt{v^\top H v}}{(2\pi)^r\sqrt{\det H}}\,\epsilon^{(r-1)/2}.
 \label{eq:beat-rate}
\end{align}
```
For two modes the second expression is
$`|\dot\phi_1-\dot\phi_0|/(2\pi)`$. It is then exact at every threshold
strictly between the intensity extrema. For several modes, a threshold
sweep can count independent relative phases only if the phase
distribution and the sampling cadence are controlled. Adding harmonics
of one oscillator can leave a signal on a one-dimensional orbit.

*Derivation.* Expanding the squared modulus gives
Eq. <a href="#eq:beat-deficit" data-reference-type="eqref"
data-reference="eq:beat-deficit">12</a>. Equality of the
phases gives the unique maximum on the relative torus. Near the maximum,
$`1-C=x^\top Hx+O(\|x\|^4)`$. The quadratic form is the weighted
variance of $`(0,x_1,\ldots,x_r)`$, hence positive definite. The matrix
determinant lemma gives $`\det H=\prod_{i=0}^r p_i`$. For small
$`\epsilon`$, compactness confines the gate to a single chart, where its
lifts are disjoint and strictly convex by positivity of the Hessian. The
quartic remainder bounds the gate between two copies of $`H^{-1/2}B_r`$
with radii $`\sqrt{\epsilon}(1\pm O(\epsilon))`$. Taking volumes yields
Eq. <a href="#eq:beat-volume" data-reference-type="eqref"
data-reference="eq:beat-volume">B1</a>.

Every line parallel to $`v`$ that meets the interior of a convex lift
has one incoming end. Under uniform translation the incoming probability
per unit time is $`\|v\|`$ times the projected area normal to $`v`$,
divided by $`(2\pi)^r`$. Equivalently this flux is the one-sided
derivative of the lost overlap with a small translate (Galerne 2011).
For the ellipsoid $`H^{-1/2}B_r`$, change variables to the unit ball.
The displacement becomes $`H^{1/2}v\,dt`$ and volume acquires the factor
$`1/\sqrt{\det H}`$. The same inner and outer ellipsoids bound the
projected areas, giving
Eq. <a href="#eq:beat-rate" data-reference-type="eqref"
data-reference="eq:beat-rate">B2</a>. For a hysteretic
receiver this rate applies once both the trigger and rearm levels bound
nested convex lifts near the maximum. A straight trajectory visits the
inner gate at most once before leaving the outer lift. Level-crossing
rates for sums of oscillatory signals also have an engineering
literature (Pätzold et al. 2012).

##### Sampling and memory.

At cadence $`h`$, a detector that registers a transition from outside to
inside $`K`$ at consecutive samples has write probability
$`\mu(K)-\mu(K\cap(K+hv))`$ per sample. For a fixed nonzero shift modulo
$`2\pi`$, a sufficiently narrow intensity gate and its translate are
disjoint. Its sampled rate is then $`P_\epsilon/h`$, with exponent
$`r/2`$. Sampling at a complete return gives zero entries. The
displacement in the local ellipsoid coordinates is
$`h\sqrt{v^\top H v}`$. Keeping this much smaller than
$`\sqrt{\epsilon}`$ resolves the leading continuous crossing rate. These
sample formulas concern a one-threshold detector; a sampled
two-threshold latch can also miss the intervening rearm.

A receiver that checks each relative phase against its own interval
gives an exact comparison. Take intervals of widths $`0<w_i<1`$ in turns
and detunings $`b_i`$ in turns per unit time. The open fraction is
$`\prod_i w_i`$. At a sufficiently short lag the overlap is
$`\prod_i (w_i-|b_i|h)`$; the mean continuous tick rate is therefore
$`\sum_i |b_i|\prod_{j\ne i}w_j`$. In a finite cyclic phase grid the
corresponding entry count over initial states is
$`\prod_i a_i-\prod_i d_i`$, where $`a_i`$ counts accepted bins and
$`d_i`$ counts their overlap with the shifted window. A shared shift of
all absolute phases leaves every relative tuple fixed. With $`q`$ bins
per mode each such tuple has exactly $`q`$ absolute realisations. A
positive-width window retains a range in every relative direction. Exact
alignment leaves only the common phase free.

Retaining the sample indices changes the information available to an
observer. On a finite phase group traversed completely by the sampled
orbit, two starting phases produce the same indexed tick train exactly
when their displacement preserves the entry set: each sample tests one
translate of that set, and the orbit tests them all. For a four-bin
phase advancing by one bin, a gate accepting bins 0 and 1 writes once
per circuit from every starting phase. The position of that write among
four indexed samples recovers the initial bin. An event counter alone
cannot recover it from the number of ticks per circuit.

##### Maintaining the nested clock.

Assume every fast pulse reaches the receiver and an initial outer write
occurs with arrival error $`|e|<1/2`$, in fast periods. At an outer
write let a coupling advance or retard the fast phase so that its
remaining timing error is $`(1-g)e`$, with $`0<g\leq1`$. During the next
$`j`$ fast cycles let each added error have magnitude at most $`d`$. The
arrival error at the $`j`$-th pulse is bounded by $`(1-g)|e|+jd`$. If
$`md<g/2`$, this is below $`1/2`$ for every $`1\leq j\leq m`$. The first
$`m-1`$ pulses miss the slow acceptance window, and pulse $`m`$ lands
inside it. Its write applies the next correction, so induction keeps the
divider in range for arbitrarily many cycles. With zero disturbance,
every write multiplies the error by $`1-g`$. A partial correction
contracts differences while retaining a continuous range of errors at
every finite step. A full correction $`g=1`$ erases the immediately
preceding error in this coordinate. The correcting coupling needs a slow
phase reference and a way to respond differently to early and late
arrivals. Intensity at a single instant is even under reversal of all
relative phases. If errors $`+e`$ and $`-e`$ both elicit the same
additive kick $`k`$, at least one of $`|e+k|`$ and $`|-e+k|`$ is at
least $`e`$, for $`e>0`$. A signed phase comparison, or a coupling with
this directional response, supplies information absent from the single
brightness reading. The signed error can act within the receiver even
when its outward record contains just one tick.

##### Proper-time calibration.

For a free plane wave in one space dimension let $`E^2=p^2c^2+m^2c^4`$,
$`E,m>0`$, and let the group velocity be $`v=pc^2/E`$ with $`|v|<c`$.
Along the comoving path $`x=vt`$, choose the phase convention
$`(Et-px)/\hbar`$. Substituting $`p=Ev/c^2`$ into the dispersion
relation and taking the positive root gives
``` math
E-pv=E(1-v^2/c^2)=mc^2\sqrt{1-v^2/c^2}.
```
For two coherently comparable modes sharing this velocity, any common
carrier phase cancels in their difference. Their proper beat period is
$`2\pi\hbar/(|m_i-m_j|c^2)`$ for distinct masses, and the coordinate
period is longer by $`(1-v^2/c^2)^{-1/2}`$. This describes free
propagation along an inertial worldline. Two internal states of one
atom, coherently prepared and mixed at readout, give a physical
interpretation of the two masses. Their rest-energy difference is the
transition energy (Roura 2020).

More generally, suppose $`f_i`$ are calibrated rest frequencies in turns
per unit proper time, $`s`$ parametrises the worldline, and $`u_i(s)`$
are the measured phase rates in turns per unit $`s`$. Every pair has its
assigned rate $`(f_i-f_j)\,d\tau/ds`$ precisely when there is a single
drift $`g(s)`$ for which $`u_i=f_i\,d\tau/ds+g(s)`$ for all modes.
Subtracting a reference mode gives the common drift. Taking differences
gives the converse. Let $`\Phi_i`$ be unwrapped phases in turns. After
integration from event $`a`$, each phase is
$`\Phi_i(a)+f_i[\tau(s)-\tau(a)]+G(s)`$ with the same $`G`$ for every
mode. A receiver invariant under common phase shifts therefore reads its
entire rest signal as a function of elapsed proper time. Along a
strictly increasing proper-time parametrisation, the two-threshold rule
transports the write set event for event. If an outer receiver reads the
fast receiver’s pulses and a slow mode following this same law, both of
its inputs undergo the same relabelling. The recorded events can have
unequal proper-time intervals. For a pair with strictly advancing
relative phase and distinct fixed rest frequencies, counting marker
crossings over an interval estimates its proper duration with error
strictly below one beat period. A differential chirp can preserve the
order of ticks and destroy this calibration.

##### Verification.

The accompanying Lean modules check the weighted intensity identity and
exact alignment, finite gate and fibre counts, indexed histories,
rearming under an order-preserving reparametrisation, the nested divider
and its timing-error bound under feedback, the rectangular short-lag
derivative and the calibration identities. The high-threshold intensity
asymptotics in
Eqs. <a href="#eq:beat-volume" data-reference-type="eqref"
data-reference="eq:beat-volume">B1</a> and
<a href="#eq:beat-rate" data-reference-type="eqref"
data-reference="eq:beat-rate">B2</a> have the geometric
proof above. Independent quadrature over one uniformly distributed phase
checks both coefficients for two choices of three positive weights.
Figure <a href="#fig:beat-clock" data-reference-type="ref"
data-reference="fig:beat-clock">1</a> is a deterministic evaluation of
three specified tones. An experimental test would vary the threshold at
fixed amplitudes and detunings, randomise initial phases, and resolve
the individual entries before comparing occupancy and tick-rate slopes.

</div>

<div id="refs" class="references csl-bib-body hanging-indent">

<div id="ref-bekenstein1973" class="csl-entry">

Bekenstein, Jacob D. 1973. “Black Holes and Entropy.” *Physical Review
D* 7 (8): 2333–46. <https://doi.org/10.1103/PhysRevD.7.2333>.

</div>

<div id="ref-bennett1973" class="csl-entry">

Bennett, Charles H. 1973. “Logical Reversibility of Computation.” *IBM
Journal of Research and Development* 17 (6): 525–32.
<https://doi.org/10.1147/rd.176.0525>.

</div>

<div id="ref-busch2003" class="csl-entry">

Busch, Paul. 2003. “Quantum States and Generalized Observables: A Simple
Proof of Gleason’s Theorem.” *Physical Review Letters* 91 (12): 120403.
<https://doi.org/10.1103/PhysRevLett.91.120403>.

</div>

<div id="ref-chou2010" class="csl-entry">

Chou, C. W., D. B. Hume, T. Rosenband, and D. J. Wineland. 2010.
“Optical Clocks and Relativity.” *Science* 329: 1630–33.
<https://doi.org/10.1126/science.1192720>.

</div>

<div id="ref-lean4" class="csl-entry">

<span class="nocase">de Moura, Leonardo, and Sebastian Ullrich</span>.
2021. “The Lean 4 Theorem Prover and Programming Language.” *Automated
Deduction – CADE 28* (Cham), Lecture notes in computer science, vol.
12699: 625–35. <https://doi.org/10.1007/978-3-030-79876-5_37>.

</div>

<div id="ref-einstein1905" class="csl-entry">

Einstein, Albert. 1905. “Zur Elektrodynamik Bewegter körper.” *Annalen
Der Physik* 322 (10): 891–921.
<https://doi.org/10.1002/andp.19053221004>.

</div>

<div id="ref-engel1973" class="csl-entry">

Engel, Gernot M., and Hans Schneider. 1973. “Cyclic and Diagonal
Products on a Matrix.” *Linear Algebra and Its Applications* 7 (4):
301–35. <https://doi.org/10.1016/S0024-3795(73)80003-5>.

</div>

<div id="ref-galerne2011" class="csl-entry">

Galerne, Bruno. 2011. “Computation of the Perimeter of Measurable Sets
via Their Covariogram. Applications to Random Sets.” *Image Analysis and
Stereology* 30: 39–51. <https://doi.org/10.5566/ias.v30.p39-51>.

</div>

<div id="ref-gleason1957" class="csl-entry">

Gleason, Andrew M. 1957. “Measures on the Closed Subspaces of a Hilbert
Space.” *Journal of Mathematics and Mechanics* 6 (4): 885–93.
<https://doi.org/10.1512/iumj.1957.6.56050>.

</div>

<div id="ref-hawking1975" class="csl-entry">

Hawking, Stephen W. 1975. “Particle Creation by Black Holes.”
*Communications in Mathematical Physics* 43 (3): 199–220.
<https://doi.org/10.1007/BF02345020>.

</div>

<div id="ref-jacobson1995" class="csl-entry">

Jacobson, Ted. 1995. “Thermodynamics of Spacetime: The Einstein Equation
of State.” *Physical Review Letters* 75 (7): 1260–63.
<https://doi.org/10.1103/PhysRevLett.75.1260>.

</div>

<div id="ref-jones2000" class="csl-entry">

Jones, D. J., S. A. Diddams, J. K. Ranka, et al. 2000. “Carrier-Envelope
Phase Control of Femtosecond Mode-Locked Lasers and Direct Optical
Frequency Synthesis.” *Science* 288: 635–39.
<https://doi.org/10.1126/science.288.5466.635>.

</div>

<div id="ref-kolmogorov1941" class="csl-entry">

Kolmogorov, A. N. 1991. “The Local Structure of Turbulence in
Incompressible Viscous Fluid for Very Large Reynolds Numbers.”
*Proceedings of the Royal Society of London. Series A* 434 (1890): 9–13.
<https://doi.org/10.1098/rspa.1991.0075>.

</div>

<div id="ref-landauer1961" class="csl-entry">

Landauer, Rolf. 1961. “Irreversibility and Heat Generation in the
Computing Process.” *IBM Journal of Research and Development* 5 (3):
183–91. <https://doi.org/10.1147/rd.53.0183>.

</div>

<div id="ref-lebruyn1990" class="csl-entry">

Le Bruyn, Lieven, and Claudio Procesi. 1990. “Semisimple Representations
of Quivers.” *Transactions of the American Mathematical Society* 317
(2): 585–98. <https://doi.org/10.1090/S0002-9947-1990-0958897-0>.

</div>

<div id="ref-miall1989" class="csl-entry">

Miall, R. C. 1989. “The Storage of Time Intervals Using Oscillating
Neurons.” *Neural Computation* 1: 359–71.
<https://doi.org/10.1162/neco.1989.1.3.359>.

</div>

<div id="ref-cisoids2012" class="csl-entry">

Pätzold, Matthias, Javier Vázquez Castillo, Carlos A. Gutiérrez, and R.
Parra Michel. 2012. “An Exact Solution for the Level-Crossing Rate and
the Average Duration of Fades of the Envelope of Sum-of-Cisoids
Processes.” *Procedia Technology* 3: 30–40.
<https://doi.org/10.1016/j.protcy.2012.03.004>.

</div>

<div id="ref-roura2020" class="csl-entry">

Roura, Albert. 2020. “Gravitational Redshift in Quantum-Clock
Interferometry.” *Physical Review X* 10: 021014.
<https://doi.org/10.1103/PhysRevX.10.021014>.

</div>

<div id="ref-smarr1973" class="csl-entry">

Smarr, Larry. 1973. “Mass Formula for Kerr Black Holes.” *Physical
Review Letters* 30 (2): 71–73.
<https://doi.org/10.1103/PhysRevLett.30.71>.

</div>

<div id="ref-strassen1983" class="csl-entry">

Strassen, Volker. 1983. “Rank and Optimal Computation of Generic
Tensors.” *Linear Algebra and Its Applications* 52–53: 645–85.
<https://doi.org/10.1016/0024-3795(83)80041-X>.

</div>

<div id="ref-mathlib" class="csl-entry">

The mathlib Community. 2020. “The Lean Mathematical Library.”
*Proceedings of the 9th ACM SIGPLAN International Conference on
Certified Programs and Proofs* (New York, NY, USA), 367–81.
<https://doi.org/10.1145/3372885.3373824>.

</div>

<div id="ref-ninefourths" class="csl-entry">

Todd, Ian. 2026. *Nine Fourths: A Machine-Checked Theory of
Measurement*. Software.
<https://github.com/todd866/nine-fourths/tree/v2026.12.03e>.

</div>

<div id="ref-unruh1976" class="csl-entry">

Unruh, William G. 1976. “Notes on Black-Hole Evaporation.” *Physical
Review D* 14 (4): 870–92. <https://doi.org/10.1103/PhysRevD.14.870>.

</div>

<div id="ref-zeitlin1991" class="csl-entry">

Zeitlin, Vladimir. 1991. “Finite-Mode Analogs of 2D Ideal Hydrodynamics:
Coadjoint Orbits and Local Canonical Structure.” *Physica D: Nonlinear
Phenomena* 49 (3): 353–62.
<https://doi.org/10.1016/0167-2789(91)90152-Y>.

</div>

</div>

[^1]: M. Cortês and A. R. Liddle, *Hawking evaporation and the Landauer
    Principle* (2024),
    [arXiv:2407.08777](https://arxiv.org/abs/2407.08777).

[^2]: OpenAI, *The matrix multiplication exponent is nine fourths*,
    preprint dated 24 November 2026. The
    [preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf)
    and the [Lean scope
    note](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md)
    are separate from the proof library in
    Appendix <a href="#app:proofs" data-reference-type="ref"
    data-reference="app:proofs">9</a>.

[^3]: A. Amanov, M. van den Berg and J. Zuiddam, *Multiplying matrices
    via polynomials: exposition and barriers* (2026),
    [arXiv:2610.30054](https://arxiv.org/abs/2610.30054).
