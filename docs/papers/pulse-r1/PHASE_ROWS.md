# How much work must different phase readings share?

[Five-page calculation](phase-rows.pdf) · [TeX](phase-rows.tex) · [Lean](PhaseRows.lean) · [Finite checks](check_phase_rows.py)

The [resolved-side theorem](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/lean/omega-bridge/ResolvedSide.lean) allows unrestricted real linear encoders and a decoder around a single Fourier interaction. The Kolmogorov cutoff is an input. The theorem gives logarithmic exponent one for the largest recoverable side. An [independent bank of scalar products](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/docs/RESOLVED_SIDE.md) passes the same test.

The supplement asks what it takes to supply the phases in a particular receiver. An unbounded linear shear transports one complex wave. The receiver reads its phase at three fixed locations in a unit interval. The locations can depend on the problem size. Samples at a prescribed cadence give an exact table that cancels the unwanted products. For a unit wavenumber the shortest possible time span grows as the square of the digit width. Viscous damping then limits the matrix side to order $R^{2/3}$ at fixed amplitude floor for this layout. Here $R$ is inverse nondimensional viscosity, with unit shear and unit observation length. The calculation assumes exact phases above the floor. It does not bound arbitrary turbulent flows.

## How fast must the receiver read?

A shorter wavelength lets the probes distinguish phases sooner. Viscosity damps that wave faster. Allow any single positive integer wavenumber, fix the amplitude floor and require successive readings to be at least $1/J$ apart. For side $n=d^4$, [page 4](phase-rows.pdf#page=4) gives the largest side supported by the phase source up to constant factors as the minimum grows.

$$n_{\max}\asymp\min\{R,\ (RJ)^{4/7},\ (RJ^3)^{4/9}\}.$$

| Available rate | Largest side, up to constants |
|---|---|
| Fixed positive rate | $R^{4/9}$ |
| $J=R^{1/6}$ | $R^{2/3}$ |
| $J=R^{1/2}$ | $R^{6/7}$ |
| $J=R^{3/4}$ or faster | $R$ |

For example, take $d=16$. The unit wave needs almost 256 time units to deliver 4,096 rows on the original schedule. A wave with 256 cycles per unit length delivers the same rows in one unit at 4,096 readings per unit time, provided the damping budget suffices. Shifting the first probe from $1/256$ to $1/240$ then makes two columns identical. For this schedule we also bound how far **all** probes may drift from their nominal positions while preserving a well-conditioned table, assuming constant offsets during the run.

The temporal exponent $3/4$ follows from fitting $d^3$ rows for side $d^4$ into bounded time at the linear target. The proof uses neither the Kolmogorov cutoff nor the rank exponent. It prices one ingredient of the calculation. The choice of wavelength, probe placement and timing remain external, and supplying the phases leaves the product cost below to be paid.

## Does choosing the split put nine-fourths in by hand?

Let the target side $N$ grow in proportion to $R$. Choose **any** number $b$ of coarse positions and any digit width $d\ge2$ with $bd\ge N$. Cover the target in one layout with zero padding. Count all $A=b^3$ triples in this layout. The smallest count compatible with supplying the phases changes with the sampling cap.

| Sampling cap | Optimal digit width, in order | Smallest coarse count, in order |
|---|---|---|
| Fixed positive rate | $N^{1/9}$ | $N^{8/3}$ |
| At least order $R^{3/4}$ | $N^{1/4}$ | $N^{9/4}$ |

The orthogonality condition involves only the fine digits. It cancels the same mismatched terms separately at each coarse triple, whatever the range of the outer sums. This is why the construction works at any $b$. Tiled layouts fall outside the count.

Viscosity limits the digit width to at most order $N^{1/4}$. This leaves at least order $N^{3/4}$ coarse positions per index. The schedule on [page 4](phase-rows.pdf#page=4) attains both orders with a fast enough receiver. [Page 5](phase-rows.pdf#page=5) proves the matching bounds and shows why a slower receiver needs more coarse addresses.

This derives a count without importing a matrix rank theorem. It still assumes the linear target and the three-index layout. Halve the **exponent** of the target to $N\asymp R^{1/2}$ and the minimum at fast sampling changes to $N^{3/2}$. An address is a location in the calculation. It can cost several products, and different addresses may share a product. The separate rank argument below asks how much sharing would be necessary.

## Can competition select the phase arrangement?

A [follow-up calculation](https://github.com/todd866/workshop/blob/44a18bbe443e21fe108c317be51d0294692ea10f/checks/fluid-clocks/SHEAR_RACE.md) gives the receivers independent random sign matrices. Each receiver pays for the coarse addresses it occupies and for the mean power of its output. The prescribed encoding passes every desired term at unit gain, so excess power measures mean squared error without supplying the answer.

Take $N=m^4$ proportional to $R$ and require an exact split $bd=N$. Under the stated shear budget, matching a feasible reference forces order $N^{9/4}$ addresses even with unrestricted sampling and imperfect answers. With a unit window and at most $m^3$ slots separated by at least $1/m^3$ including wraparound, every winner also has $d=m$ and three distinct levels of phase winding. Some productive layouts resist every single-probe improvement. This contest supplies the operand wiring, selection rule and comparison of mean powers. It counts addresses. Whether a fluid can evolve the receiver and share the arithmetic remains open.

## How much must the readings share?

For a matrix of side $n=d^4$, the count $d^9=n^{9/4}$ covers the coarse addresses. A receiver still has to combine $d^3$ readings in the square phase table. Partition the readings into groups, allow any exact trilinear decomposition within a group and charge every product separately across groups. Write $W$ for the number of products of three linear forms and $q$ for the largest group. Assume that a complex matrix trace of side $z$ needs at least $z^{9/4}$ such products.

At side **65,536** the square table has **4,096** readings. The bounds give three ways to check a proposed receiver.

| Restriction | Necessary cost or width |
|---|---|
| Charge every reading separately | At least $8n^{9/4}$ products |
| No group has more than 256 readings | At least $2n^{9/4}$ products |
| Budget of at most $n^{9/4}$ products | At least one group contains 490 or more readings |

**How many turns does that cover?** In the unit-duration schedule the fastest probe makes $d^2$ turns per unit time. Consecutive rows are $1/d^3$ apart, so any $q$ rows span at least $(q-1)/d$ turns. For $d=16$ the last row of the table above therefore requires one group spanning at least $489/16$ turns, a little over 30. At any fixed multiple of the target cost the span in turns is at least of order $n^{5/16}$ by the bound below. These are times of acquisition. The receiver could store the rows and process them later. The bound does not require a fluid to retain a memory over that interval or show that the budget can be attained.

**Why the bound changes.** For any positive exact table, keeping just the zero digit in each operand gives $Wq\ge n^{39/16}$. In the square shear table the other digits still do useful work within each group. Page 3 of the calculation shows how to extract a rectangular matrix product from tensor powers even when repeated phases occur with unequal multiplicities. For $q\le d^2$ this gives $W^4 q\ge d^{39}$. More generally,

$$W^4\le Ld^{36},\quad 1\le L<d\quad\Longrightarrow\quad Lq^4\ge d^3(d^2-d+1)^3.$$

Thus a fixed multiple of $n^{9/4}$ requires a group of at least order $n^{9/16}$ in this layout. The general zero-digit argument only required order $n^{3/16}$. Even a subpolynomial cost overhead requires $q\ge n^{9/16-o(1)}$.

This tests architectures that compute exact partial traces against separately charged budgets. Approximation and reusing products across groups change the question. The count does not price energy, physical storage, elapsed time or the linear maps. There is no inference that a flow or a cell chooses this organisation.

## Reproduce the checks

* Run `python3 -B check_carrier_rate.py` for 630 exact schedules, 110 full frequency tables, deliberate probe collisions, 16,034 splits passing the necessary inequalities and 102 padded constructions. With the same Mathlib pin below, run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/CarrierRate.lean`. Its first seven results check the scalar bounds given the packing, sampling and damping inequalities, the carrier rounding step, the necessary rate at a linear target and the collision identity. In particular, `spacing` uses the supplied minimum span and `schedule` verifies the sufficient budget with the rounded carrier. The final two statements bound the address count using the stated digit inequalities and target. The perturbation estimate and the construction of the Fourier table are written arguments.

* Run `python3 -B check_phase_rows.py` with Python 3.11 or newer. Only the standard library is needed. It checks 1,089 layouts, 184,819 trace coefficients and the exact shear schedules for digit widths 2 through 20. A further 642 groups test interpolation and fibre counts over finite fields, including every nonempty subset for $d=2$. A mixed-size example checks a common substitution on two tensor factors. Controls shorten the radix, collide distinct probes and drop one row of the table.
* From a Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with Lean 4.36.0 run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/PhaseRows.lean`. The 17 declarations include the dimension bound, scalar counts, prefix estimate, averaging and the width inequality subject to the per-group rank floor and integer $L$. The shear solution, frequency packing, semicircle argument, trace identity, tensor restrictions and limiting argument are written proofs. The earlier resolved-side proof has [its own toolchain](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/docs/RESOLVED_SIDE.md).
* Run `pdflatex -no-shell-escape -halt-on-error phase-rows.tex` twice to reproduce the extract.
