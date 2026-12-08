import Unification.Rewriting.Basic
import Unification.Rewriting.MinimumAmbiguity
import Unification.Rewriting.ContinuumAmbiguity
import Unification.Rewriting.SemiThueCensus

/-!
# Rewriting Causality: One Rewrite Log, Many Causal Histories

Standalone Lean 4 formalization of Wolfram's string substitution systems, updating events,
causal dependency posets, linear extensions, and ball-growth dimension (Wolfram 2020,
*A Class of Models with the Potential to Represent Fundamental Physics*, §4.5, §5.1–5.2,
§5.5, §5.7–5.11, §8.22):

- `Unification.Rewriting.Basic`: string substitution systems, Newman length-descent
  confluence, token-tracked traces, `CausalDAG`, heights, and linear extensions.
- `Unification.Rewriting.MinimumAmbiguity`: exact minimum initial word length 5 for
  globally confluent binary 2-rule `ab → c` causal ambiguity under identical word, rule,
  and per-height logs (`00001` under `{00 → 0, 01 → 0}`).
- `Unification.Rewriting.ContinuumAmbiguity`: exact continuum (`2^ℵ₀`) of ordered and
  unordered rooted causal trees from one fair split/flip-and-length log on
  `{A → AA, B → BB, A → B, B → A}`, realizing both `Θ(r²)` and `≥ 2^r ≥ 2^(r/2)` ball growth.
- `Unification.Rewriting.SemiThueCensus`: exhaustive census of all 210 one-rule binary
  semi-Thue systems (`1 ≤ |u| ≤ 3, 0 ≤ |v| ≤ 3`) on strings of length `≤ 8`
  (210/210 unrestricted, 162/210 complete iff `¬(u <:+: v)`, 72/210 connected non-chains).
-/
