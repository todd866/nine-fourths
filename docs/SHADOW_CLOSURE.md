# When can a finite record predict its next reading?

| Question | What the library measures |
| --- | --- |
| How much can one cut see? | Flattening rank counts the independent directions visible across that split. |
| How many separated products describe the whole interaction? | Separated-product border rank counts terms while allowing limits. It can exceed every single cut rank. |
| Can a finite readout through time predict its next value? | The history kernel contains the state differences hidden by all readings so far. Prediction asks whether those differences are still hidden at the next step. |

For any linear update and linear readout, the current reading gives an exact law for its next value precisely when the update preserves the readout kernel. States with the same reading then have the same next reading. For a nonempty window, the test is equivalent to invariance of its history kernel. An empty window predicts the first reading only if the readout is zero. In a state space of dimension `n`, the first `n` readings always suffice to predict the next one. This is the finite-dimensional Kalman observability argument. Once the history kernel stops shrinking, it stays fixed. The library's H2 code obeys the same kernel test whenever a linear state update is supplied.

Suppose an infinite-dimensional bounded operator has only the zero space and the whole space as closed invariant subspaces. For any nonzero continuous linear readout into a finite-dimensional space and any finite window, two states can agree throughout that window and differ on the very next reading. The full record is injective, so every distinct pair eventually differs in a reading, with no deadline shared by all pairs. Lamport's arbiter offers a parallel in how a distinction can lack a uniform time bound. [Buridan's Principle](https://lamport.azurewebsites.net/pubs/buridan.pdf)

Anthropic's Lean-checked counterexample of 2 December 2026 gives such an operator on complex ℓ². The library states the no-proper-closed-invariant-subspace property as a hypothesis rather than importing it, only because that formalization is built on a different Mathlib version. In complex dimension at least two, an eigenvector gives a closed invariant line. On infinite-dimensional complex Hilbert space, a unitary operator has a proper nonzero spectral subspace or is a scalar operator. The claimed operator therefore lies outside the library's fluid and qubit models. [Anthropic formalization](https://github.com/anthropics/formal-math/pull/72)
