# Third-party notices

`lean/pulse/Unification/Physlib/` holds small ports from [Physlib](https://github.com/leanprover-community/physlib), under Apache 2.0, the same licence as this repository ([LICENSE](LICENSE)). Each file names its authors and the upstream files it comes from:

- `QuantumInfo.lean`: Alex Meiburg, Leonardo A. Lessa
- `Lorentz.lean`: Matteo Cipollina, Joseph Tooby-Smith
- `Channels.lean`: see its header

Their headers point to `Bridges/PHYSLIB.md`, which is kept [at the tag `full-library-2026-12-23`](https://github.com/todd866/nine-fourths/blob/full-library-2026-12-23/lean/mathlib/Bridges/PHYSLIB.md). Lean 4, Mathlib and the Riemann hypothesis proof that `lean/rh-bridge` builds against are used as dependencies and are not copied.
