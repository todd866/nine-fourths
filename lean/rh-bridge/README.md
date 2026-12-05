# rh-bridge: the Riemann hypothesis proof's grain squeeze as a pulse

This folder is a small Lean library, `PulseBridge`, that builds **against** the machine-checked proof of the
Riemann hypothesis in [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead1` (Lean 4.35.0,
that project's pinned Mathlib). None of the proof's files are copied or changed here; the bridge calls its theorems.

What it shows (statements and scope in [REPORT.md](REPORT.md)):

- `rh_cap_is_hadamard`: the proof's Hadamard bound on the lifted lattice vectors is the **cap** of a squeeze on the
  log-size of a Gram-determinant record.
- `rh_floor_is_grain`: the proof's determinant lower bound, from the product formula, is the **floor** of the same
  squeeze.
- `rh_star_is_squeeze`: the inequality that combines them in the main argument is an instance of that squeeze, given
  the estimates the proof supplies (choice of vectors, index, completion of a basis).
- `PrimonGas.partition_eq_zeta`, `partition_eq_euler`: the proof's `riemannZeta` is the partition function of the
  prime gas and its Euler product, for real β > 1.

- `OrderColumns` (added after submission): the algebraic steps showing the proof can carry which-came-first
  information. `commutator_column` (a commutator difference is the difference of the two multiplication orders),
  `two_gen_kernel_trivial`, `exists_choice_linearIndependent`, `order_columns_full_rank` (one order difference per
  column keeps full rank) and `bezout_span`. Transferring the column replacement into the proof's main inequality
  (constant-factor costs) is still pen-and-paper.

The bridge does not reprove or explain the Riemann hypothesis: the deep inputs stay in the upstream proof. Every
bridge theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Build

```sh
git clone https://github.com/lsernau/grh-lean && cd grh-lean && git checkout 72fead1 && cd grh
cp -R /path/to/nine-fourths/lean/rh-bridge/PulseBridge /path/to/nine-fourths/lean/rh-bridge/PulseBridge.lean .
cat >> lakefile.toml <<'TOML'

[[lean_lib]]
name = "PulseBridge"
srcDir = ".."
globs = ["PulseBridge.*"]
TOML
lake exe cache get
lake build PulseBridge PulseBridge.Audit
```

This accompanies the "grain squeeze" section of *Pulses of dimensional expansion and collapse* (submitted to
*BioSystems*, 5 December 2026).
