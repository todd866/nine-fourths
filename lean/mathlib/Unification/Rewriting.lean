import Unification.Rewriting.Basic
import Unification.Rewriting.MinimumAmbiguity
import Unification.Rewriting.ContinuumAmbiguity
import Unification.Rewriting.SemiThueCensus

/-!
# Rewriting Causality: One Rewrite Log, Many Causal Histories

Standalone Lean 4 formalization of Wolfram's string substitution systems, string
Church–Rosser confluence, updating events, causal dependency posets, linear extensions
(totalizations of the event poset), and rooted causal ball volumes `V_r(0)` (Wolfram 2020,
*A Class of Models with the Potential to Represent Fundamental Physics*, §4.5, §5.1–5.2,
§5.5, §5.7–5.11, §8.22):

- `Unification.Rewriting.Basic`: string substitution systems, Newman length-descent string
  confluence, token-tracked traces, `CausalDAG`, heights, and linear extensions.
- `Unification.Rewriting.MinimumAmbiguity`: exact minimum initial word length 5 for
  globally string-confluent binary 2-rule `ab → c` causal ambiguity under identical word,
  rule, and per-height logs (`00001` under `{00 → 0, 01 → 0}`).
- `Unification.Rewriting.ContinuumAmbiguity`: exact continuum (`2^ℵ₀`) of ordered and
  unordered rooted causal trees from one position-discarding fair split/flip-and-length log
  on `{A → AA, B → BB, A → B, B → A}`, realizing both exact quadratic rooted ball volume
  `V_r(0) = (r + 1)(r + 2) / 2 = Θ(r²)` and exponential volume `V_r(0) ≥ 2^r ≥ 2^(r/2)`.
- `Unification.Rewriting.SemiThueCensus`: census of all 210 one-rule binary semi-Thue
  systems (`1 ≤ |u| ≤ 3, 0 ≤ |v| ≤ 3`) on strings of length `≤ 8`:
  210/210 unrestricted `≥ 2` linear extensions (PROVED), 162/210 complete-reduction `≥ 2`
  linear extensions iff `¬(u <:+: v)` (PROVED), exact 72/210 YES / 138/210 NO dichotomy
  for 3-event connected non-chains (PROVED, both on strings `≤ 8` and unbounded), and
  combinatorial count of 120/210 self-overlap-free LHS rules (PROVED; causal-graph
  invariance not formalized here). Absence of `≥ 4`-event connected non-chains among the
  remaining 138 rules is checked only up to 5 events by Rust BFS (not proved in Lean).
-/
