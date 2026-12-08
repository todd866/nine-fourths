# One Rewrite Log, Many Causal Histories

> **Headline summary (Targets A–C):** In Wolfram's string-substitution systems, a complete chronological log of states, rule applications, and causal heights does **not** fix the causal event poset even for globally state-confluent binary `2 → 1` rules (exact minimum initial word length **5**, witness `00001` under `{00 → 0, 01 → 0}`). In infinite fair split-then-flip rewriting from `A` under `{A → AA, B → BB, A → B, B → A}`, a single **position-discarding** split/flip-and-length log admits **exact continuum (`2^ℵ₀`)** non-isomorphic rooted causal trees — both ordered and unordered — including histories with rooted causal ball volume `Θ(r²)` and histories with volume `≥ 2^r ≥ 2^⌊r/2⌋` (this result depends on discarding token positions; retaining exact token indices fixes a unique tree). Across all **210** one-rule binary semi-Thue systems with `1 ≤ |u| ≤ 3` and `0 ≤ |v| ≤ 3`, **210/210** admit a dependency poset on strings of length `≤ 8` with at least two linear extensions, **162/210** admit a complete (normal-form) reduction on strings of length `≤ 8` with at least two linear extensions (if and only if `u` is not a substring of `v`; **48/210** have no nontrivial normal form), and **72/210** admit a 3-event causally connected non-chain on strings of length `≤ 8`.

---

## Scope and Method (S3 Framing)

The mathematical objects studied here are Stephen Wolfram's own string-substitution systems, updating events, causal dependency graphs, causal invariance, and ball-growth dimension, formalized directly from his technical introduction (*A Class of Models with the Potential to Represent Fundamental Physics*, *Complex Systems* 29(2), 2020, pp. 107–536; arXiv:2004.08210). Because the Lean definitions implement Wolfram's own objects rather than a proxy, every theorem bears directly on those rewriting systems.

A positive underdetermination result shows that a specified observable log of a rewriting history underdetermines its causal order and/or its ball-growth dimension. It does **not** show Wolfram's physical programme wrong (nor does it refute causal invariance where causal invariance actually holds), and it says nothing about the Nine-Fourths ontology except by structural contrast.

---

## 1. Primary Definitions (Wolfram 2020)

All Lean definitions in [`Unification/Rewriting/Basic.lean`](../lean/mathlib/Unification/Rewriting/Basic.lean) follow Wolfram (2020) directly:

| Concept | Wolfram (2020) citation | Formalization in `Unification.Rewriting` |
|---|---|---|
| **String substitution system** | §5.1, *String Substitution Systems*, pp. 202–204 | `Rule α` (`lhs → rhs`), `Step sys`, `Steps sys` (`ReflTransGen`) |
| **State confluence / path independence** | §5.2, *The Phenomenon of Causal Invariance*, pp. 206–208; §5.5, *Testing for Causal Invariance*, pp. 220–225 | `LocallyConfluent sys`, `Confluent sys`, `CriticalOverlapsJoinable` |
| **Updating events & direct causal edges** | §5.7, *Events and Their Causal Relationships*, pp. 229–231 ("Does one event depend on the other — in the sense that all or part of its input comes from the output of the other event?") | `Token α` (`val`, `producer : Option Nat`), `applyAt`, `CausalDAG.DirectEdge` (`p ∈ G.parents e`) |
| **Individual causal graphs** | §5.8, *Causal Graphs for Particular Updating Sequences*, pp. 233–234; §5.9, *The Significance of Causal Invariance*, pp. 235–236 | `traceCausalDAG`, `CausalDAG.EventPoset`, `RootedTreeIso`, `OrderedCausalTreeIso` |
| **Causal foliations & linearizations** | §5.10, *Causal Foliations and Causal Cones*, pp. 238–241 | `CausalDAG.LinearExtension` (order-preserving permutations of `Fin n`) |
| **Ball-growth dimension `V_r(X)`** | §4.5, *The Notion of Dimension*, pp. 163–171 (`V_r(X)` = number of vertices within graph distance `r`; polynomial `V_r ~ r^d` vs exponential growth on trees where `Δ(r)` diverges, pp. 170–171) | `SplitFlipHistory.depth`, `SplitFlipHistory.ball`, `SplitFlipHistory.ballSize` |
| **Rule-space multiway system / ruliad** | §8.22, *Multiway Systems in the Space of All Possible Rules*, pp. 472–475 | Discussed in §5 below |

---

## 2. Target A — Minimum Word Length for Confluent Causal Ambiguity

**Claim.** Over all globally confluent binary string substitution systems with exactly two distinct rules of the form `ab → c` (`a, b, c ∈ {0, 1}`), the minimum initial word length admitting two complete reductions that:
1. both use both rules,
2. have identical chronological word sequences,
3. have identical rule sequences, and
4. have identical per-height event counts (with causal edge `producer → consumer` and `height = 1 + max parent height`, roots at height `1`),

yet have **non-isomorphic causal event posets**, is **5**.

**Result: PROVED** in [`Unification/Rewriting/MinimumAmbiguity.lean`](../lean/mathlib/Unification/Rewriting/MinimumAmbiguity.lean).

### Witness (`00001` under `{00 → 0, 01 → 0}`)

- **System:** `witnessSys = [00 → 0, 01 → 0]` (`witnessSys_isTwoRuleBinary`).
- **Global confluence:** Proved by length descent (`confluent_of_locallyConfluent_of_lengthDecreasing`, Newman's lemma) plus critical-overlap joinability (`confluent_of_criticalOverlaps_twoToOne`): the overlap `000` joins in 0 steps (`00 = 00`), and the overlap `001` joins in 1 step (`(00)1 → 01 → 0` and `0(01) → 00 → 0`), yielding `witnessSys_confluent`.
- **Two complete reductions from `00001`:**
  - `witnessSteps₁ = [(r₀, 0), (r₁, 2), (r₀, 0), (r₀, 0)]`:
    - `00001 → e₀ 001 → e₀ 0 e₁ → e₂ e₁ → e₃`
    - Parents: `e₀: ∅`, `e₁: ∅`, `e₂: {e₀}`, `e₃: {e₁, e₂}` (4 strict order pairs: `e₀ < e₂`, `e₀ < e₃`, `e₂ < e₃`, `e₁ < e₃`).
  - `witnessSteps₂ = [(r₀, 1), (r₁, 2), (r₀, 1), (r₀, 0)]`:
    - `00001 → 0 e₀ 01 → 0 e₀ e₁ → 0 e₂ → e₃`
    - Parents: `e₀: ∅`, `e₁: ∅`, `e₂: {e₀, e₁}`, `e₃: {e₂}` (5 strict order pairs: `e₀ < e₂`, `e₁ < e₂`, `e₂ < e₃`, `e₀ < e₃`, `e₁ < e₃`).
- **Agreement of logs:** Both complete reductions have word sequence `[00001, 0001, 000, 00, 0]`, rule sequence `[0, 1, 0, 0]` (using both rules), per-event heights `[1, 1, 2, 3]`, identical per-height counts, and even identical per-`(rule, height)` counts (`witness_length_five`).
- **Non-isomorphism:** `witnessDAG₂` contains a non-maximal element (`e₂`) with two distinct strict predecessors (`e₀, e₁`) and a strict successor (`e₃`); `witnessDAG₁` contains no such quadruple (`witness_posets_nonisomorphic : IsEmpty (EventPoset witnessDAG₁ ≃o EventPoset witnessDAG₂)`).

### Exhaustion Below Length 5

For **every** binary `2 → 1` rewriting system (confluent or not, with any number of rules) and any initial word `w₀` with `|w₀| < 5`, any two valid traces of equal length with identical per-height event counts have order-isomorphic causal event posets (`no_ambiguity_below_five`):
- Each `2 → 1` step decreases live token count by `1`, produces `1` token with a fresh event id, and consumes `2` tokens, so every event has out-degree `≤ 1` and every root event (no child) retains its unique token in the final state (`runStepsAux_twoToOne_invariants`).
- Hence `E + R ≤ |w₀| ≤ 4` (where `E` is the number of events and `R` is the number of roots).
  - For `E ∈ {0, 1}` the poset is unique.
  - For `E = 2`, the 2-chain and 2-antichain are separated by `heightCount 2` (`dag2_le_iff_heightCount2`).
  - For `E = 3`, `R ≤ 4 - 3 = 1` forces `2` to be the unique root, so `1 → 2` is forced and `0` must point to either `1` (3-chain, `heightCount 3 = 1`) or `2` (cherry, `heightCount 3 = 0`), separated by `heightCount 3` (`dag3_le_iff_heightCount3`).
- Combining the length-5 witness and the `< 5` structural obstruction gives `minimum_ambiguous_length_is_five : IsLeast { n | AmbiguousConfluentLength n } 5`.

---

## 3. Target B — Continuum Causal Trees and Divergent Growth Dimensions from One Position-Free Log

**Headline caveat (what the log records and discards):** The log records **only** `(opKind, resultingWordLength)` at each step — i.e., `split` (`length = n + 2`) followed by `flip` (`length = n + 2`) in round `n` — and **discards token positions `pos t`**. The continuum ambiguity and growth-dimension divergence depend essentially on discarding token positions: if the log recorded the exact token index `pos t` at every step, the entire execution and its causal tree would be uniquely determined.

**Claim.** Start from `A` with rules `splitFlipSys = {A → AA, B → BB, A → B, B → A}`. In every round apply one split (even step) then one flip (odd step). Call a history *fair* if every produced token occurrence is eventually consumed. Among fair histories sharing this split/flip-and-length log:
1. There are **exactly `2^ℵ₀` (`𝔠`)** ordered causal trees up to rooted isomorphism preserving split-child order (and, strictly stronger, **exactly `2^ℵ₀`** even up to *unordered* rooted causal tree isomorphism).
2. Some fair history (`quadHistory`) has rooted causal ball volume `V_r(0) = Θ(r²)` (exact formula `(r + 1)(r + 2) / 2`).
3. Some fair history (`expHistory`) has rooted causal ball volume `V_r(0) ≥ 2^r ≥ 2^⌊r/2⌋` for every `r : ℕ`.

**Result: PROVED** in [`Unification/Rewriting/ContinuumAmbiguity.lean`](../lean/mathlib/Unification/Rewriting/ContinuumAmbiguity.lean).

### Constructions

1. **Continuum family (`spineHistory b`, `b : ℕ → Bool`):**
   - Keep the spine token at the rightmost index `n` (before split `2n`) and rays `0, 1, …, n - 1` at fixed indices `0, …, n - 1`.
   - Split `2n` splits the spine at index `n`, leaving left child as stationary newborn ray `n` and right child at index `n + 1` as the new spine token.
   - Flip `2n + 1`: on odd round `n = 2k + 1`, flip ray `(Nat.unpair k).1` (fair dovetailing); on even round `n = 2k`, flip the spine token at index `n + 1` if `b k = true`, or ray `0` if `b k = false`.
   - Every `spineHistory b` is fair (`spineHistory_isFair`), every even event is branching (`IsBranching`) and every odd event has out-degree `1` (`spineHistory_not_branching_odd`), and the unique next branching descendant of `2m` is `2(m + 1)` at distance `2` when `m = 2k ∧ b k = true` and distance `1` otherwise (`spineHistory_step2_iff`).
   - Thus any **unordered** `RootedTreeIso (spineHistory b₁) (spineHistory b₂)` fixes every `2n` by induction and forces `b₁ = b₂` (`spineHistory_iso_imp_eq`). Together with the upper bound `|FairHistory| ≤ |ℕ → ℕ| = 𝔠` (`mk_fairHistory_le_continuum`), this proves both `card_orderedCausalTrees_eq_continuum` and `card_unorderedCausalTrees_eq_continuum`.
2. **Quadratic growth (`quadHistory := spineHistory (fun _ => false)`):**
   - Every split `S_n` sits at depth `n` on the spine, and its `k`-th flip on ray `j` sits at depth `j + k`.
   - The coordinate map `quadCoord : ℕ ≃ ℕ × ℕ` (`quadCoord_bijective`) satisfies `quadHistory.depth e = (quadCoord e).1 + (quadCoord e).2` (`quadHistory_depth_eq_coord_sum`), giving exact ball volume `V_r(0) = (r + 1)(r + 2) / 2` (`quadHistory_ballSize_exact`) and `(r + 1)² / 2 ≤ V_r(0) ≤ (r + 1)²` (`quadHistory_ballSize_theta_sq`).
   - In Wolfram's ball-growth dimension (§4.5, pp. 164–166), `V_r(0) ~ r²/2` has effective dimension **`d = 2`**.
3. **Exponential growth (`expHistory`):**
   - Keep a unary flip-spine at index `0` (`pos (2n + 1) = 0`), and split the growing binary tree breadth-first via `pos (2n) = 2(n - 2^⌊log₂ n⌋) + 1` for `n ≥ 1`.
   - The resulting split events obey the exact binary-heap parent relation `parent (2n) = some (2(n / 2))` (`expHistory_parent_split`), so `expHistory` is fair (`expHistory_isFair`), every `n < 2^r` satisfies `depth (2n) ≤ r` (`expHistory_depth_split_le`), and `V_r(0) ≥ 2^r ≥ 2^(r / 2)` for every `r : ℕ` (`expHistory_ballSize_ge_pow`).
   - In Wolfram's ball-growth dimension (§4.5, pp. 170–171), exponential growth means the logarithmic dimension estimator `Δ(r)` diverges (`d = ∞`).

---

## 4. Target C — Census of One-Rule Binary Semi-Thue Systems (`|u|, |v| ≤ 3`) on Strings `≤ 8`

**Claim.** For every one-rule semi-Thue system `u → v` on `≤ 2` letters with both sides of length `≤ 3` (`1 ≤ |u| ≤ 3, 0 ≤ |v| ≤ 3`; 210 systems total, 196 non-erasing), decide whether some dependency poset on strings of length `≤ 8` has at least two linear extensions, and report the census table (Rust enumeration + Lean-checked certificates).

**Result: PROVED** in [`rust/src/bin/rewriting_census.rs`](../rust/src/bin/rewriting_census.rs) and [`Unification/Rewriting/SemiThueCensus.lean`](../lean/mathlib/Unification/Rewriting/SemiThueCensus.lean).

### Exact Census Results (210 systems, max string length `≤ 8`)

1. **Unrestricted dependency posets (literal Grok #5 ii):** **210 / 210 YES**.
   Every rule `u → v` with `1 ≤ |u| ≤ 3` and `|v| ≤ 3` admits the two-event trace `u ++ u → v ++ u → v ++ v` (all strings have length `≤ 6 ≤ 8`) whose two events are causally independent (2-antichain), yielding two distinct linear extensions `id` and `swap 0 1` (`every_box_rule_two_linearExtensions`).
2. **Complete (normal-form) reduction dependency posets on strings `≤ 8`:** **162 / 210 YES, 48 / 210 NO — exact iff `¬ (u <:+: v)`** (`complete_twoLinExt_iff_not_infix`).
   - Whenever `u` is a contiguous substring of `v` (48 rules), every non-empty reduction ends in a string containing `v`, hence containing `u`, so no non-empty reduction can reach a normal form; the only complete reductions are 0-event reductions on normal forms, whose empty poset has only 1 linear extension (`no_complete_twoLinExt_of_infix`).
   - For all 162 remaining rules (`¬ (u <:+: v)`), Rust enumerates a shortest normal-form continuation from `u ++ u → v ++ u → v ++ v` staying within length `≤ 8`, and Lean verifies all 162 witness traces by kernel `decide` (`completeCerts_valid`, `completeCerts_cover`).
3. **Causally connected non-chain dependency posets on strings `≤ 8`:** **72 / 210 YES** (all 72 are non-erasing; all 72 have 3-event V-fork or Λ-join witnesses verified by kernel `decide` in `connectedCerts_valid`, `connected_nonchain_certified_rules`). The remaining 138 rules found no connected non-chain within depth `≤ 5` on strings `≤ 8` in the Rust BFS (`rewriting_census.rs`); only the 72 positive witnesses are Lean-certified (status `PROVED` for the 72 witnesses, `ILLUSTRATION` / Rust-enumerated upper bound for the remaining 138).

### Breakdown by `(|u|, |v|)`

| `|u|` | `|v|` | Total | Unrestricted `≥ 2` linext (Lean) | Complete `≥ 2` linext (Lean) | `u <:+: v` (No NF, Lean) | Connected non-chain `≥ 2` (Lean certs) |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 2 | 2 | 2 | 0 | 0 |
| 1 | 1 | 4 | 4 | 2 | 2 | 0 |
| 1 | 2 | 8 | 8 | 2 | 6 | 2 |
| 1 | 3 | 16 | 16 | 2 | 14 | 8 |
| 2 | 0 | 4 | 4 | 4 | 0 | 0 |
| 2 | 1 | 8 | 8 | 8 | 0 | 2 |
| 2 | 2 | 16 | 16 | 12 | 4 | 4 |
| 2 | 3 | 32 | 32 | 18 | 14 | 12 |
| 3 | 0 | 8 | 8 | 8 | 0 | 0 |
| 3 | 1 | 16 | 16 | 16 | 0 | 8 |
| 3 | 2 | 32 | 32 | 32 | 0 | 12 |
| 3 | 3 | 64 | 64 | 56 | 8 | 24 |
| **Total** | | **210** | **210** | **162** | **48** | **72** |

### Breakdown by Active Alphabet

| Active alphabet | Total | Unrestricted `≥ 2` | Complete `≥ 2` | Connected non-chain `≥ 2` |
|---|---:|---:|---:|---:|
| Unary `{0}` only | 12 | 12 | 6 | 8 |
| Unary `{1}` only | 12 | 12 | 6 | 8 |
| Uses both `{0, 1}` | 186 | 186 | 150 | 56 |
| **Total** | **210** | **210** | **162** | **72** |

Also in this box, **120 / 210** rules have self-overlap-free left-hand sides (Wolfram §5.5, p. 221 sufficient condition for causal invariance of one-rule systems).

---

## 5. Target D — Relation to Causal Invariance and the Ruliad

### Where Wolfram's Causal Invariance Applies, and Where A–C Sit

1. **State confluence (§5.2, §5.5) vs causal-graph isomorphism (§5.9) — Target A:**
   In Wolfram (2020), §5.5 (p. 223) tests causal invariance by checking whether all branch pairs (critical pairs) in the multiway state graph resolve, while §5.9 (p. 235) states that whenever a rule is causal invariant, every path of evolution yields an isomorphic causal graph. **Target A sits directly in the gap between those two notions.** The system `{00 → 0, 01 → 0}` is terminating and globally **state-confluent** (`witnessSys_confluent` — every critical pair resolves, every initial string has a unique normal form), yet from `00001` two complete reductions yield **non-isomorphic** causal event posets (`witness_posets_nonisomorphic`). The reason is that `{00 → 0, 01 → 0}` has non-orthogonal (overlapping) left-hand sides (`00` overlaps itself and `01`), so even though the *string* normal form is path-independent, the *token-ancestry* poset depends on which overlapping redexes fire first. By contrast, Wolfram's non-overlapping sufficient condition (§5.5, p. 221) *does* forbid this phenomenon because non-overlapping rules have no critical pairs at all (and indeed in a non-overlapping terminating system, the causal poset is path-independent).
2. **Non-causal-invariant single system with position-free observation — Target B:**
   The system `{A → AA, B → BB, A → B, B → A}` is **not** state-confluent (`A` branches to `AA` and `B`, and `B → BB` vs `A → AA` diverge in letter counts on finite steps) and is **not** causally invariant in Wolfram's §5.9 sense. Target B does not contradict Wolfram's causal-invariance theorems; instead, it quantifies how severely a position-free operational log underdetermines causal structure and ball-growth dimension once overlapping/non-commuting rules are present: a single fixed fair log hides `2^ℵ₀` non-isomorphic causal trees spanning both finite (`d = 2`) and infinite (`d = ∞`) ball-growth dimension.
3. **One-rule systems and causal linearizations — Target C:**
   Even for the **120** self-overlap-free (causally invariant) rules in the 210-rule box, every single one admits dependency posets with multiple linear extensions on strings of length `≤ 8` (210/210 unrestricted; 162/210 complete). In Wolfram's framework (§5.10, pp. 238–241), multiple linear extensions of one *fixed* causal poset correspond to distinct **foliations** (spacelike slicings / updating orders) of the *same* causal graph — this is the discrete analogue of coordinate-time freedom rather than causal ambiguity. What Target C shows is that non-total causal orders (multiple linearizations) are universal across the entire small one-rule box, while *connected* non-chain branching/merging requires specific structural interaction between `u` and `v` (72/210 certified rules).

### Does the Ruliad Fix a Time Order or a Dimension?

In Wolfram (2020 §8.22, pp. 472–475), the rule-space multiway system (later termed the *ruliad*) is the union/entangled limit of **all possible rewriting rules** and all possible updating sequences. Restricting strictly to what Theorems A–C prove:

- **Time order (causal partial order and its linearizations):**
  - Even inside a **single** globally state-confluent binary rule system (`{00 → 0, 01 → 0}`), the complete chronological word/rule/height log does not fix the causal partial order (`minimum_ambiguous_length_is_five`).
  - Even inside a **single** fixed causal poset of any one-rule semi-Thue system in the 210-rule box, the causal partial order does not fix a unique total time order (linear extension) on strings of length `≤ 8` (`every_box_rule_two_linearExtensions`, `complete_twoLinExt_iff_not_infix`).
  - Inside a single 4-rule system (`{A → AA, B → BB, A → B, B → A}`), one fixed fair split/flip-and-length log admits `2^ℵ₀` pairwise non-isomorphic causal trees (`card_unorderedCausalTrees_eq_continuum`).
  - Therefore, the collection of all string-substitution histories contained in the ruliad does **not** by itself single out a unique causal partial order or a unique total time order; selecting one requires additional structure beyond the rule set and position-free state/event logs (in Wolfram's account, §8.22 p. 475, a choice of foliation / observer embedding).
- **Ball-growth dimension:**
  - Even within a **single** 4-rule system `{A → AA, B → BB, A → B, B → A}` and a **single** fair split/flip-and-length log, fair histories realize both `V_r(0) = Θ(r²)` (`quadHistory_ballSize_theta_sq`, effective ball-growth dimension `2`) and `V_r(0) ≥ 2^r` (`expHistory_ballSize_ge_pow`, exponential / infinite ball-growth dimension).
  - Because both finite-dimensional polynomial growth and infinite-dimensional exponential growth already coexist inside a single 4-rule sub-system of the ruliad, the ruliad as the space of all rewriting rules does **not** fix a unique ball-growth dimension by itself; any definite dimension (such as `d = 3`) requires an additional selection principle beyond rule-space membership and position-free logs.

No claim is made here about whether Wolfram's observer-foliation mechanism succeeds or fails in physics, nor does any theorem here establish properties of the Nine-Fourths ontology; these results characterize strictly the mathematical behavior of Wolfram's string-substitution systems, event posets, and ball volumes.

---

## 6. Declaration and Fidelity Audit Table (F1–F9)

All Lean declarations reside in `lean/mathlib/Unification/Rewriting/` with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms (verified by `lean/mathlib/verify.sh` using only `propext`, `Classical.choice`, `Quot.sound`).

| Claim | Lean Declaration | Module | Status (F9) | Notes |
|---|---|---|---|---|
| Newman length-descent confluence | `Unification.Rewriting.confluent_of_locallyConfluent_of_lengthDecreasing` | `Basic.lean` | **PROVED** | General for any alphabet & length-decreasing system |
| Critical-overlap confluence (`2 → 1`) | `Unification.Rewriting.MinimumAmbiguity.confluent_of_criticalOverlaps_twoToOne` | `MinimumAmbiguity.lean` | **PROVED** | Reduces global confluence to length-2 & length-3 overlaps |
| `{00 → 0, 01 → 0}` is globally confluent | `Unification.Rewriting.MinimumAmbiguity.witnessSys_confluent` | `MinimumAmbiguity.lean` | **PROVED** | Zero extra premises |
| `00001` witness: identical word/rule/height logs, non-isomorphic event posets | `Unification.Rewriting.MinimumAmbiguity.witness_length_five` | `MinimumAmbiguity.lean` | **PROVED** | Also matches per-`(rule, height)` counts |
| Exhaustion below length 5 | `Unification.Rewriting.MinimumAmbiguity.no_ambiguity_below_five` | `MinimumAmbiguity.lean` | **PROVED** | Holds for all `2 → 1` systems, not just confluent 2-rule |
| Target A exact minimum = 5 | `Unification.Rewriting.MinimumAmbiguity.minimum_ambiguous_length_is_five` | `MinimumAmbiguity.lean` | **PROVED** | `IsLeast { n \| AmbiguousConfluentLength n } 5` |
| Every split-then-flip step is a valid rewrite | `Unification.Rewriting.ContinuumAmbiguity.SplitFlipHistory.step_valid` | `ContinuumAmbiguity.lean` | **PROVED** | Uses `{A → AA, B → BB, A → B, B → A}` |
| Identical split/flip-and-length log | `Unification.Rewriting.ContinuumAmbiguity.SplitFlipHistory.log_eq` | `ContinuumAmbiguity.lean` | **PROVED** | Discards token positions `pos t` |
| Exactly `2^ℵ₀` ordered causal trees | `Unification.Rewriting.ContinuumAmbiguity.card_orderedCausalTrees_eq_continuum` | `ContinuumAmbiguity.lean` | **PROVED** | `Cardinal.mk OrderedCausalTreeClass = 𝔠` |
| Exactly `2^ℵ₀` unordered causal trees | `Unification.Rewriting.ContinuumAmbiguity.card_unorderedCausalTrees_eq_continuum` | `ContinuumAmbiguity.lean` | **PROVED** | Strictly stronger than ordered version |
| Quadratic ball growth `Θ(r²)` | `Unification.Rewriting.ContinuumAmbiguity.quadHistory_ballSize_exact`, `quadHistory_ballSize_theta_sq` | `ContinuumAmbiguity.lean` | **PROVED** | Exact `V_r(0) = (r + 1)(r + 2) / 2` |
| Exponential ball growth `≥ 2^⌊r/2⌋` | `Unification.Rewriting.ContinuumAmbiguity.expHistory_ballSize_ge_pow` | `ContinuumAmbiguity.lean` | **PROVED** | Proves `2^r ≤ V_r(0)` and `2^(r/2) ≤ V_r(0)` |
| 210/210 unrestricted `≥ 2` linear extensions (`≤ 8`) | `Unification.Rewriting.SemiThueCensus.every_box_rule_two_linearExtensions`, `census_total_count` | `SemiThueCensus.lean` | **PROVED** | Universal proof on `u ++ u` |
| 162/210 complete `≥ 2` linext iff `¬(u <:+: v)` | `Unification.Rewriting.SemiThueCensus.complete_twoLinExt_iff_not_infix`, `census_complete_yes_count`, `census_complete_no_count` | `SemiThueCensus.lean` | **PROVED** | 162 Rust certs kernel-checked; 48 NO proved algebraically |
| 72/210 connected 3-event non-chains (`≤ 8`) | `Unification.Rewriting.SemiThueCensus.connected_nonchain_certified_rules`, `connectedCerts_length` | `SemiThueCensus.lean` | **PROVED** | 72 distinct rules kernel-checked; remaining 138 are Rust-enumerated negative up to depth 5 (`ILLUSTRATION`) |
| Ruliad does not fix unique time order or dimension without extra selection | Consequence of Targets A–C + Wolfram §8.22 | This document (§5) | **THESIS** | Descriptive synthesis; no claim beyond the proved theorems |
