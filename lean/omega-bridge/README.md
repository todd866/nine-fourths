# omega-bridge: the ω = 9/4 proof's decisive comparisons as grain squeezes

A small Lean library, `OmegaBridge`, that builds **against** OpenAI's machine-checked proof that the
matrix-multiplication exponent is 9/4, in [openai/math](https://github.com/openai/math) at commit `3344da5`
(Lean 4.34.1, that project's pinned Mathlib). None of the proof's files are copied or changed; the bridge calls its
theorems.

What it shows (statements, step-by-step verdicts and scope in [REPORT.md](REPORT.md)):

- `omega_lower_is_squeeze`: for any exact division-free circuit multiplying two n×n matrices (n ≥ 2), the rank of
  the matrix-multiplication tensor lies between n^(9/4) (the **floor**) and twice the circuit's multiplication count
  (the **cap**).
- `compressed_list_is_squeeze`: in the decisive step of the lower bound, the size of one exact list-distinctness
  network is held between a hardness floor and a compression cap; the upstream iteration makes the cap fall below
  the floor, which is the contradiction.
- `formalOmega_lower_bound_via_lists`: the division-free exponent is at least 9/4 over every field, by that route.
- `determinant_is_squeeze`, `tripling_is_squeeze`: in the upper-bound construction, a tag floor and a degeneration cap
  hold the same character value.

The same squeeze shape appears in the Riemann hypothesis proof ([`../rh-bridge`](../rh-bridge/README.md)). Each proof
has to produce both of its inequalities on its own: the shared shape gives no implication between the two results.
Every bridge theorem, and every upstream result it calls, depends only on `propext`, `Classical.choice` and
`Quot.sound`.

## Build

```sh
git clone https://github.com/openai/math && cd math && git checkout 3344da5 && cd lean
cp -R /path/to/nine-fourths/lean/omega-bridge/OmegaBridge /path/to/nine-fourths/lean/omega-bridge/OmegaBridge.lean .
printf '\nlean_lib OmegaBridge where\n  globs := #[`OmegaBridge, `OmegaBridge.+]\n' >> lakefile.lean
lake exe cache get
lake build OmegaBridge
lake env lean OmegaBridge/Audit.lean
```

This accompanies the cycle's arithmetic in *Pulses of dimensional expansion and collapse* (submitted to
*BioSystems*, 5 December 2026); the bridge postdates the submission.
