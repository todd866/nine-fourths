# The circuit cost of checking a registrar cycle

A batch names cells to write, in order. The registrar then resets the same cells in reverse order. A write to an occupied cell fails, as does a reset of an empty cell. The spine proves that the entire cycle succeeds exactly when each address occurs once and every addressed cell was initially blank. A successful cycle restores the initial occupied set. This holds for every list length and every initial state. The result is available as `LaterBridges.registrarCycleValidity` in `Unification.Spine`.

With empty initial memory, the verifier's variable input is the address bits. On $m$ addresses of $k$ bits each, bit $b$ of address $i$ occupies the same position in the input to both the registrar and the element-distinctness decision. Lean proves equality of the two Boolean functions for every $m,k$. The checker does not need a conversion circuit. [Weis's circuit definitions and transfer theorem](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/CircuitLowerBound.lean)

For $2^w$ addresses of width $2w$, write $N=2^w(2w)$ for the number of input bits. The companion proves that for some $\sigma>0$ and all sufficiently large $w$, every exact verifier made of gates with at most two inputs satisfies $Nw^\sigma < 18s+6N+12$, where $s$ is its gate count. On the complete binary gate basis, the minimum gate count eventually exceeds $cN$ for every fixed $c$. Depth and fan-out may vary freely. The address space grows with $w$, and the initial empty memory is fixed. [OpenAI's list-distinctness theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex)

This answers how much Boolean circuitry is needed to decide legality for arbitrary batches. The erasure heat of a particular legal execution depends on its resets, its bath and the information erased. A physical link to the turbulence cutoff still requires the assumptions in the [spine dependency map](MAP.md).

## Verification

The main spine builds `Unification/RegistrarCycle.lean` with Lean 4.36.0. The companion builds that same source with Lean 4.34.1, then imports the upstream circuit proof. The companion's closed theorems are `cycle_check_gate_lower_bound` and `cycle_check_superlinear` (namespace `SteadyRegistrar`) in `Bridges/ListDistinctness/RegistrarLowerBound.lean`, checked by that companion's own `verify.sh` rather than the main proof graph.

To reproduce the companion, use Weis revision `eea4c995b8693f510be51cb685765864863046fb`. Its `verify-lean.sh` prepares OpenAI revision `3344da59991ed94f9ba711217b29c1d760badfa6`, builds the pinned libraries and emits `CircuitLowerBound.olean`. From that prepared OpenAI `lean/` directory, run the following with `FORMAL_MATHLIB` set to this project's Lean package directory. The script checks the registrar source, the quantitative bound and the complete-basis minimum, then replays the imported proof with the Lean kernel. [Upstream verification script](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/verify-lean.sh)

```sh
lake env bash "$FORMAL_MATHLIB/Bridges/ListDistinctness/verify.sh"
```
