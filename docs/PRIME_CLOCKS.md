# Prime clocks and the Riemann hypothesis

At an integer cutoff $N$, the prime frequencies $\log p$ span a rational vector space of dimension **exactly** $\pi(N)$. Raising the cutoff from 10 to 11 adds a fifth independent frequency. This gives the beat model a precise meaning for variable dimension. The measurements below count cycles in turns.

The centered fluid Laplacian now supplies a concrete spectral realization. Its shear frequencies recover the in-band prime record, and its nonlinear field gives a separate test of mode transfer. [Torus arithmetic and fluid dynamics](TORUS_ARITHMETIC.md)

## What returns

`Unification.PrimePhaseCycles.modeEnergy_linearIndependent` derives independence from the existing prime-factorization code and its energy $\log n$. For primes $p<q$, the two phase factors agree exactly after $2\pi/(\log q-\log p)$ units of time. The faster mode has gained one full turn (`pairwise_beat`). Both modes can be back at their **starting** phase together only at $t=0$ (`no_common_period`).

For any $k$ chosen modes, any real sampling interval, and any positive integer $Q$, some sample $1\le j\le Q^k$ lands within $1/Q$ of a whole turn in **every** coordinate (`prime_phase_return`). This upper bound leaves open how early the first return occurs. The exact dimension and its divergence are `cutoff_finrank` and `cutoff_finrank_tendsto`.

## What RH says about the waves

A prime contributes the phase $e^{-it\log p}$ to a local Euler factor (`Unification.PrimePhaseCycles.prime_phase_factor`). The ordinary absolutely convergent Euler product for $\zeta(s)$ applies for $\Re s>1$. A different set of frequencies, the imaginary parts of the nontrivial zeros $\rho$, occurs in the explicit formula for the weighted prime count $\psi(x)$. A single numerator $x^\rho$ rotates with phase $\Im(\rho)\log x$ and has magnitude $x^{\Re(\rho)}$ for $x>0$.

`Unification.PrimeZeroModes.rh_iff_squareRootModes` proves that RH is equivalent to **every** such numerator having magnitude $\sqrt{x}$. The converse already follows by measuring at $x=e$. The corresponding weighted term has magnitude $\sqrt{x}/|\rho|$ (`weighted_zero_mode_norm`). The source checks individual modes. Controlling their sum needs a separate analytic theorem. The closed companion `Unification.PrimeZeroModes.squareRootModes` supplies the RH proof term from the community edition. [Pinned RH theorem](https://github.com/leanprover-community/riemann-hypothesis/blob/6dc438c6fe95c63fce405571d3f5d8be945ac14f/src/Main.lean)

## Can one preparation recover every prime power?

The [fixed-state calculation](PRIME_ORBIT_READOUT.md) uses the same
prime phases to recover the negative logarithmic derivative of zeta
for real part greater than one. At real part one half it recovers
both signs of the prime contribution with a preparation specific to
the cutoff. Equating the resulting trace to the zero sum still
requires the explicit formula as an input. Matching the unwindowed
total at zero parameter needs an unbounded product of state norms
as the cutoff expands.

## A resolution bound for the prime record

The record here is Chebyshev's $\psi(x)=\sum_{p^a\le x,\,a\ge1}\log p$. Combining the RH theorem with the checked Schoenfeld equivalence gives $|\psi(x)-x|<\sqrt{x}\,(\log x)^2/(8\pi)$ for $x\ge73.2$. The closed companion `Unification.PrimeRecordResolution.Verified.resolution` therefore guarantees $|\psi(x)-x|/x<\delta$ whenever $\delta>0$, $x\ge73.2$, and

$$
x\;\ge\;\frac{(\log x)^4}{(8\pi\delta)^2}.
$$

This is a sufficient test at a given $x$. The factor $\delta^{-2}$ is the structural parallel with an inverse-square clock-resolution estimate. The logarithm also varies with $x$, and an individual observation may meet the tolerance earlier. The companion also proves convergence of the relative deviation to zero. [Schoenfeld equivalence](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627) · [Independent end-to-end verification](https://math.mit.edu/~drew/shortgrh/#schoenfeld)

## Divisibility and the square-root balance

`Unification.PrimeBalance.rational_product_formula` gives the normalized product over all places of a nonzero rational. For an integer $z\ne0$, bounds on its $p$-adic norms at distinct primes force $|z|\ge\prod_p p^{k_p}$ (`prime_power_product_le_natAbs`). Separately, `sqrt_balance` and `sqrt_balance_eq_iff` show that $x/m+m$ attains its minimum $2\sqrt{x}$ at $m=\sqrt{x}$ for $x>0$. This balance supplies an exact comparison for the shared exponent. A derivation of the zero locations from prime-clock recurrence would require a further theorem.

## Replaying the proof connections

The four modules are imported by `Unification.lean` in the Lean 4.36 spine. Its spectral theorem is an equivalence, and its resolution theorem accepts the precise Schoenfeld inequality as a premise. The two files in `Bridges/RH/` close those results by importing actual proof terms. Each compiles the shared consumer source in its upstream Lean environment.

The closed theorems have their own Lake packages. Run either build from the Mathlib spine directory.

```sh
(cd Bridges/RH/current && lake build)
(cd Bridges/RH/bound && lake build)
```

In the first package, `import Bridges.RH.ZeroModes` gives the closed spectral result. In the second, `import Bridges.RH.Bound` gives the closed precision guarantee. Each package pins its dependencies and checks the axioms of its exported conclusions during the build. The upstream projects provide compiled caches for faster replay.

| Package | Community RH revision | Other proof dependency | Lean |
| --- | --- | --- | --- |
| `current` | `6dc438c6` | — | 4.37.0-rc1 |
| `bound` | `e063a923` | Schoenfeld `0e52d7b1` | 4.35.0 |

The two proofs in `bound` share Mathlib `56a00585`. Keeping the packages independent lets each elaborate the same consumer source under its own Mathlib pin. [Current proof and cache instructions](https://github.com/leanprover-community/riemann-hypothesis/tree/6dc438c6fe95c63fce405571d3f5d8be945ac14f) · [Compatible proof and cache instructions](https://github.com/leanprover-community/riemann-hypothesis/tree/e063a923620ee7787b4a1270421478645bf66bdb)

The documentation checker reads a second declaration index for the two companion toolchains. From `ontology/formal-mathlib`, run `python3 Bridges/RH/audit.py` after updating a pin or a local proof. It builds each package and queries Lean for the transitive axioms of the exported theorems.
