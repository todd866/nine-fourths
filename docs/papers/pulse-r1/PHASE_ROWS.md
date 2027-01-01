# How much work must different phase readings share?

[Three-page calculation](phase-rows.pdf) · [TeX](phase-rows.tex) · [Lean](PhaseRows.lean) · [Finite checks](check_phase_rows.py)

The [resolved-side theorem](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/lean/omega-bridge/ResolvedSide.lean) allows unrestricted real linear encoders and a decoder around a single Fourier interaction. The Kolmogorov cutoff is an input. The theorem gives logarithmic exponent one for the largest recoverable side. An [independent bank of scalar products](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/docs/RESOLVED_SIDE.md) passes the same test.

The supplement asks what it takes to supply the phases in a particular receiver. An unbounded linear shear transports one complex wave. The receiver reads its phase at three fixed locations in a unit interval. The locations can depend on the problem size. Samples at a prescribed cadence give an exact table that cancels the unwanted products. The shortest possible time span grows as the square of the digit width. Viscous damping then limits the matrix side to order $R^{2/3}$ at fixed amplitude floor for this layout. Here $R$ is inverse nondimensional viscosity, with unit shear and unit observation length. The calculation assumes exact phases above the floor. It does not bound arbitrary turbulent flows.

## How much must the readings share?

For a matrix of side $n=d^4$, the count $d^9=n^{9/4}$ covers the coarse addresses. A receiver still has to combine $d^3$ readings in the square phase table. Partition the readings into groups, allow any exact trilinear decomposition within a group and charge every product separately across groups. Write $W$ for the number of products of three linear forms and $q$ for the largest group. Assume that a complex matrix trace of side $z$ needs at least $z^{9/4}$ such products.

At side **65,536** the square table has **4,096** readings. The bounds give three ways to check a proposed receiver.

| Restriction | Necessary cost or width |
|---|---|
| Charge every reading separately | At least $8n^{9/4}$ products |
| No group has more than 256 readings | At least $2n^{9/4}$ products |
| Budget of at most $n^{9/4}$ products | At least one group contains 490 or more readings |

The last row is a necessary condition. It leaves attainability open. Readings can be far apart in time and still belong to the same group.

**Why the bound changes.** For any positive exact table, keeping just the zero digit in each operand gives $Wq\ge n^{39/16}$. In the square shear table the other digits still do useful work within each group. The last page of the calculation shows how to extract a rectangular matrix product from tensor powers even when repeated phases occur with unequal multiplicities. For $q\le d^2$ this gives $W^4 q\ge d^{39}$. More generally,

$$W^4\le Ld^{36},\quad 1\le L<d\quad\Longrightarrow\quad Lq^4\ge d^3(d^2-d+1)^3.$$

Thus a fixed multiple of $n^{9/4}$ requires a group of at least order $n^{9/16}$ in this layout. The general zero-digit argument only required order $n^{3/16}$. Even a subpolynomial cost overhead requires $q\ge n^{9/16-o(1)}$.

This tests architectures that compute exact partial traces against separately charged budgets. Approximation and reusing products across groups change the question. The count does not price energy, physical storage, elapsed time or the linear maps. There is no inference that a flow or a cell chooses this organisation.

## Reproduce the checks

* Run `python3 -B check_phase_rows.py` with Python 3.11 or newer. Only the standard library is needed. It checks 1,089 layouts, 184,819 trace coefficients and the exact shear schedules for digit widths 2 through 20. A further 642 groups test interpolation and fibre counts over finite fields, including every nonempty subset for $d=2$. A mixed-size example checks a common substitution on two tensor factors. Controls shorten the radix, collide distinct probes and drop one row of the table.
* From a Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with Lean 4.36.0 run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/PhaseRows.lean`. The 17 declarations include the dimension bound, scalar counts, prefix estimate, averaging and the width inequality subject to the per-group rank floor and integer $L$. The shear solution, frequency packing, semicircle argument, trace identity, tensor restrictions and limiting argument are written proofs. The earlier resolved-side proof has [its own toolchain](https://github.com/todd866/nine-fourths/blob/4721a53081a59decb8d82f579b5a3e0d93bed28d/docs/RESOLVED_SIDE.md).
* Run `pdflatex -no-shell-escape -halt-on-error phase-rows.tex` twice to reproduce the extract.
