# One Rewrite Log, Many Causal Histories

> **Headline summary (Targets A–C):**
> - **Target A (`PROVED`):** In string-substitution systems, a complete chronological log of states, rule applications, and causal heights does **not** fix the causal event poset even for globally **string-confluent** (Church–Rosser) binary `2 → 1` rules (exact minimum initial word length **5**, witness `00001` under `{00 → 0, 01 → 0}`).
> - **Target B (`PROVED`):** In infinite fair split-then-flip rewriting from `A` under `{A → AA, B → BB, A → B, B → A}`, a single **position-discarding** split/flip-and-length log admits **exact continuum (`2^ℵ₀`)** non-isomorphic rooted causal trees — both ordered and unordered — including a history with exact quadratic rooted causal ball volume `V_r(0) = (r + 1)(r + 2) / 2 = Θ(r²)` and a history with exponential rooted causal ball volume `V_r(0) ≥ 2^r ≥ 2^⌊r/2⌋` (this result depends on discarding token positions; retaining exact token indices fixes a unique tree).
> - **Target C (`PROVED` for Layers 1, 2, 3a and combinatorial counts; `ILLUSTRATION` for `≥ 4`-event connected non-chains):** Across all **210** one-rule binary semi-Thue systems with `1 ≤ |u| ≤ 3` and `0 ≤ |v| ≤ 3`:
>   - **210 / 210** admit a dependency poset on strings of length `≤ 8` with at least two linear extensions (`PROVED`);
>   - **162 / 210 YES, 48 / 210 NO** admit a complete (normal-form) reduction on strings of length `≤ 8` with at least two linear extensions, **if and only if** `¬ (u <:+: v)` (`PROVED`);
>   - **72 / 210 YES, 138 / 210 NO** admit a **3-event** causally connected non-chain (V-fork or Λ-join), both on strings of length `≤ 8` and on strings of arbitrary length (`PROVED` exact dichotomy); for **arbitrary-length (`≥ 4`-event)** connected non-chains on the remaining 138 rules, a Rust BFS capped at 5 events on strings `≤ 8` finds no additional witnesses (`ILLUSTRATION`, not proved in Lean);
>   - **120 / 210** have a self-overlap-free left-hand side (`PROVED` combinatorial word-border count; causal-graph invariance is not formalized here).

---

## Scope and Method (S3 Framing)

The Lean modules in [`lean/mathlib/Unification/Rewriting/`](../lean/mathlib/Unification/Rewriting/) formalize five concrete mathematical objects inspired by Stephen Wolfram's technical introduction (*A Class of Models with the Potential to Represent Fundamental Physics*, *Complex Systems* 29(2), 2020, pp. 107–536; arXiv:2004.08210):
1. string-substitution systems (`Rule`, `Step`, `Steps`),
2. **string Church–Rosser confluence** (`LocallyConfluent`, `Confluent`, `CriticalOverlapsJoinable`),
3. token-tracked updating events and per-trace causal dependency DAGs (`Token`, `applyAt`, `traceCausalDAG`, `CausalDAG.EventPoset`),
4. **linear extensions** (totalizations) of a finite event poset (`CausalDAG.LinearExtension`), and
5. **rooted causal ball volumes `V_r(0)`** from root event `0` on infinite split-then-flip trees (`SplitFlipHistory.ballSize`).

Where Wolfram (2020) uses broader concepts — **causal-graph invariance** (§5.9), **antichain causal foliations** (§5.10), **vertex-general ball-growth dimension `V_r(X)` and estimator `Δ(r)`** (§4.5), and the **ruliad** (§8.22) — Section 1 and Section 5 state Wolfram's definition explicitly with citations and specify how the formalized objects relate to it. In particular, the ruliad discussion in Section 5 is explicitly labeled **`THESIS`** (interpretive synthesis, not a proved Lean corollary).

A positive underdetermination result shows that a specified observable log of a rewriting history underdetermines its causal event poset and/or its rooted causal ball volume growth. It does **not** show Wolfram's physical programme wrong (nor does it refute causal-graph invariance where causal-graph invariance holds), and it says nothing about the Nine-Fourths ontology except by structural contrast.

---

## 1. Primary Definitions and Relation to Wolfram (2020)

All core definitions live in [`Unification/Rewriting/Basic.lean`](../lean/mathlib/Unification/Rewriting/Basic.lean) (and rooted tree balls in [`Unification/Rewriting/ContinuumAmbiguity.lean`](../lean/mathlib/Unification/Rewriting/ContinuumAmbiguity.lean)):

| Formalized object | Lean declaration | Wolfram (2020) counterpart & citation | Exact relation / difference |
|---|---|---|---|
| **String substitution system** | `Rule α` (`lhs → rhs`), `Step sys`, `Steps sys` (`ReflTransGen`) | §5.1, *String Substitution Systems*, pp. 202–204 | Direct match. |
| **String state confluence (Church–Rosser)** | `LocallyConfluent sys`, `Confluent sys`, `CriticalOverlapsJoinable` | §5.2, *The Phenomenon of Causal Invariance*, pp. 206–208; §5.5, *Testing for Causal Invariance*, pp. 220–225; §5.9, *The Significance of Causal Invariance*, pp. 235–236 | **Narrower than Wolfram's causal invariance:** Wolfram (§5.9, p. 235) defines causal invariance as every updating path producing an **isomorphic causal graph**. Our `Confluent` is string Church–Rosser confluence (every string divergence rejoins to a common string; §5.5 tests branch-pair joinability). Target A shows that string Church–Rosser confluence does **not** imply causal-graph isomorphism. |
| **Updating events & direct causal edges** | `Token α` (`val`, `producer : Option Nat`), `applyAt`, `CausalDAG.DirectEdge` (`p ∈ G.parents e`) | §5.7, *Events and Their Causal Relationships*, pp. 229–231 ("Does one event depend on the other — in the sense that all or part of its input comes from the output of the other event?") | Direct match to the input/output token-ancestry criterion. |
| **Per-trace causal graphs & event posets** | `traceCausalDAG`, `CausalDAG.EventPoset`, `RootedTreeIso`, `OrderedCausalTreeIso` | §5.8, *Causal Graphs for Particular Updating Sequences*, pp. 233–234 | Direct match for per-trace causal graphs and their transitive-closure posets / rooted tree isomorphisms. |
| **Linear extensions (totalizations of an event poset)** | `CausalDAG.LinearExtension` (order-preserving permutations `Fin n ≃ Fin n`) | §5.10, *Causal Foliations and Causal Cones*, pp. 238–241 | **Narrower than Wolfram's causal foliations:** Wolfram (§5.10, pp. 238–241) defines a *causal foliation* as an ordered partition of the causal graph into spacelike **antichain slices** (allowing simultaneous updates of spacelike-separated events). Our `LinearExtension` is strictly a **total order** (a singleton-slice sequentialization). Every linear extension is a maximally fine foliation, and a finite poset has `≥ 2` linear extensions iff it is not a chain (equivalently, contains at least two spacelike-incomparable events). |
| **Rooted causal ball volume `V_r(0)`** | `SplitFlipHistory.depth`, `SplitFlipHistory.ball`, `SplitFlipHistory.ballSize` | §4.5, *The Notion of Dimension*, pp. 163–171 (`V_r(X)` = vertices within graph distance `r` of `X`; polynomial vs exponential volume growth and logarithmic estimator `Δ(r)`) | **Root-only volume, no dimension operator:** Lean formalizes graph-distance balls from root event `0` (`V_r(0)`) on unary-parent causal trees and proves explicit volume bounds (`Θ(r²)` vs `≥ 2^r ≥ 2^⌊r/2⌋`). Neither vertex-general `V_r(X)` nor a dimension operator `Δ(r)` is formalized in Lean. |
| **Rule-space multiway system / ruliad** | *Not formalized in Lean* | §8.22, *Multiway Systems in the Space of All Possible Rules*, pp. 472–475 | Discussed only as an interpretive **`THESIS`** in §5 below. |

---

## 2. Target A — Minimum Word Length for String-Confluent Causal Ambiguity

**Claim.** Over all globally **string-confluent** (Church–Rosser) binary string substitution systems with exactly two distinct rules of the form `ab → c` (`a, b, c ∈ {0, 1}`), the minimum initial word length admitting two complete reductions that:
1. both use both rules,
2. have identical chronological word sequences,
3. have identical rule sequences, and
4. have identical per-height event counts (with causal edge `producer → consumer` and `height = 1 + max parent height`, roots at height `1`),

yet have **non-isomorphic causal event posets**, is **5**.

**Status: `PROVED`** in [`Unification/Rewriting/MinimumAmbiguity.lean`](../lean/mathlib/Unification/Rewriting/MinimumAmbiguity.lean).

### Witness (`00001` under `{00 → 0, 01 → 0}`)

- **System:** `witnessSys = [00 → 0, 01 → 0]` (`witnessSys_isTwoRuleBinary`).
- **Global string confluence:** Proved by length descent (`confluent_of_locallyConfluent_of_lengthDecreasing`, Newman's lemma) plus critical-overlap joinability (`confluent_of_criticalOverlaps_twoToOne`): the overlap `000` joins in 0 steps (`00 = 00`), and the overlap `001` joins in 1 step (`(00)1 → 01 → 0` and `0(01) → 00 → 0`), yielding `witnessSys_confluent`.
- **Two complete reductions from `00001`:**
  - `witnessSteps₁ = [(r₀, 0), (r₁, 2), (r₀, 0), (r₀, 0)]`:
    - `00001 → e₀ 001 → e₀ 0 e₁ → e₂ e₁ → e₃`
    - Parents: `e₀: ∅`, `e₁: ∅`, `e₂: {e₀}`, `e₃: {e₁, e₂}` (4 strict order pairs: `e₀ < e₂`, `e₀ < e₃`, `e₂ < e₃`, `e₁ < e₃`).
  - `witnessSteps₂ = [(r₀, 1), (r₁, 2), (r₀, 1), (r₀, 0)]`:
    - `00001 → 0 e₀ 01 → 0 e₀ e₁ → 0 e₂ → e₃`
    - Parents: `e₀: ∅`, `e₁: ∅`, `e₂: {e₀, e₁}`, `e₃: {e₂}` (5 strict order pairs: `e₀ < e₂`, `e₁ < e₂`, `e₂ < e₃`, `e₀ < e₃`, `e₁ < e₃`).
- **Agreement of logs:** Both complete reductions have word sequence `[00001, 0001, 000, 00, 0]`, rule sequence `[0, 1, 0, 0]` (using both rules), per-event heights `[1, 1, 2, 3]`, identical per-height counts, and identical per-`(rule, height)` counts (`witness_length_five`).
- **Non-isomorphism:** `witnessDAG₂` contains a non-maximal element (`e₂`) with two distinct strict predecessors (`e₀, e₁`) and a strict successor (`e₃`); `witnessDAG₁` contains no such quadruple (`witness_posets_nonisomorphic : IsEmpty (EventPoset witnessDAG₁ ≃o EventPoset witnessDAG₂)`).

### Exhaustion Below Length 5

For **every** binary `2 → 1` rewriting system (string-confluent or not, with any number of rules) and any initial word `w₀` with `|w₀| < 5`, any two valid traces of equal length with identical per-height event counts have order-isomorphic causal event posets (`no_ambiguity_below_five`):
- Each `2 → 1` step decreases live token count by `1`, produces `1` token with a fresh event id, and consumes `2` tokens, so every event has out-degree `≤ 1` and every root event (no child) retains its unique token in the final state (`runStepsAux_twoToOne_invariants`).
- Hence `E + R ≤ |w₀| ≤ 4` (where `E` is the number of events and `R` is the number of roots).
  - For `E ∈ {0, 1}` the poset is unique.
  - For `E = 2`, the 2-chain and 2-antichain are separated by `heightCount 2` (`dag2_le_iff_heightCount2`).
  - For `E = 3`, `R ≤ 4 - 3 = 1` forces `2` to be the unique root, so `1 → 2` is forced and `0` must point to either `1` (3-chain, `heightCount 3 = 1`) or `2` (cherry, `heightCount 3 = 0`), separated by `heightCount 3` (`dag3_le_iff_heightCount3`).
- Combining the length-5 witness and the `< 5` structural obstruction gives `minimum_ambiguous_length_is_five : IsLeast { n | AmbiguousConfluentLength n } 5`.

---

## 3. Target B — Continuum Causal Trees and Divergent Rooted Ball Volumes from One Position-Free Log

**Headline caveat (what the log records and discards):** The log records **only** `(opKind, resultingWordLength)` at each step — i.e., `split` (`length = n + 2`) followed by `flip` (`length = n + 2`) in round `n` — and **discards token positions `pos t`**. The continuum ambiguity and rooted ball-volume divergence depend essentially on discarding token positions: if the log recorded the exact token index `pos t` at every step, the entire execution and its causal tree would be uniquely determined.

**Claim.** Start from `A` with rules `splitFlipSys = {A → AA, B → BB, A → B, B → A}`. In every round apply one split (even step) then one flip (odd step). Call a history *fair* if every produced token occurrence is eventually consumed. Among fair histories sharing this split/flip-and-length log:
1. There are **exactly `2^ℵ₀` (`𝔠`)** ordered causal trees up to rooted isomorphism preserving split-child order (and, strictly stronger, **exactly `2^ℵ₀`** even up to *unordered* rooted causal tree isomorphism).
2. Some fair history (`quadHistory`) has exact rooted causal ball volume `V_r(0) = (r + 1)(r + 2) / 2`, satisfying `(r + 1)² / 2 ≤ V_r(0) ≤ (r + 1)²` (`Θ(r²)`).
3. Some fair history (`expHistory`) has rooted causal ball volume `V_r(0) ≥ 2^r` (and hence `V_r(0) ≥ 2^⌊r/2⌋`) for every `r : ℕ`.

**Status: `PROVED`** in [`Unification/Rewriting/ContinuumAmbiguity.lean`](../lean/mathlib/Unification/Rewriting/ContinuumAmbiguity.lean).

### Constructions

1. **Continuum family (`spineHistory b`, `b : ℕ → Bool`):**
   - Keep the spine token at the rightmost index `n` (before split `2n`) and rays `0, 1, …, n - 1` at fixed indices `0, …, n - 1`.
   - Split `2n` splits the spine at index `n`, leaving left child as stationary newborn ray `n` and right child at index `n + 1` as the new spine token.
   - Flip `2n + 1`: on odd round `n = 2k + 1`, flip ray `(Nat.unpair k).1` (fair dovetailing); on even round `n = 2k`, flip the spine token at index `n + 1` if `b k = true`, or ray `0` if `b k = false`.
   - Every `spineHistory b` is fair (`spineHistory_isFair`), every even event is branching (`IsBranching`) and every odd event has out-degree `1` (`spineHistory_not_branching_odd`), and the unique next branching descendant of `2m` is `2(m + 1)` at distance `2` when `m = 2k ∧ b k = true` and distance `1` otherwise (`spineHistory_step2_iff`).
   - Thus any **unordered** `RootedTreeIso (spineHistory b₁) (spineHistory b₂)` fixes every `2n` by induction and forces `b₁ = b₂` (`spineHistory_iso_imp_eq`). Together with the upper bound `|FairHistory| ≤ |ℕ → ℕ| = 𝔠` (`mk_fairHistory_le_continuum`), this proves both `card_orderedCausalTrees_eq_continuum` and `card_unorderedCausalTrees_eq_continuum`.
2. **Quadratic rooted ball volume (`quadHistory := spineHistory (fun _ => false)`):**
   - Every split `S_n` sits at depth `n` on the spine, and its `k`-th flip on ray `j` sits at depth `j + k`.
   - The coordinate map `quadCoord : ℕ ≃ ℕ × ℕ` (`quadCoord_bijective`) satisfies `quadHistory.depth e = (quadCoord e).1 + (quadCoord e).2` (`quadHistory_depth_eq_coord_sum`).
   - Proved volume bounds: exact formula `V_r(0) = (r + 1)(r + 2) / 2` (`quadHistory_ballSize_exact`) and quadratic sandwich `(r + 1)² / 2 ≤ V_r(0) ≤ (r + 1)²` (`quadHistory_ballSize_theta_sq`). (No dimension operator is formalized in Lean; in Wolfram §4.5, pp. 164–166, `V_r ~ r²` is quadratic polynomial ball growth.)
3. **Exponential rooted ball volume (`expHistory`):**
   - Keep a unary flip-spine at index `0` (`pos (2n + 1) = 0`), and split the growing binary tree breadth-first via `pos (2n) = 2(n - 2^⌊log₂ n⌋) + 1` for `n ≥ 1`.
   - The resulting split events obey the exact binary-heap parent relation `parent (2n) = some (2(n / 2))` (`expHistory_parent_split`), so `expHistory` is fair (`expHistory_isFair`), every `n < 2^r` satisfies `depth (2n) ≤ r` (`expHistory_depth_split_le`).
   - Proved volume bound: `2^r ≤ V_r(0)` and `2^(r / 2) ≤ V_r(0)` for every `r : ℕ` (`expHistory_ballSize_ge_pow`). (No dimension operator is formalized in Lean; Wolfram §4.5, pp. 170–171, contrasts polynomial volume growth with exponential growth on branching trees.)

---

## 4. Target C — Census of One-Rule Binary Semi-Thue Systems (`|u|, |v| ≤ 3`) on Strings `≤ 8`

**Box:** All **210** one-rule semi-Thue systems `u → v` on `{0, 1}` with `1 ≤ |u| ≤ 3` and `0 ≤ |v| ≤ 3` (196 non-erasing + 14 erasing; 12 unary-`0` + 12 unary-`1` + 186 mixed; verified in `census_total_count`, `census_nonErasing_count`, `census_alphabet_split`).

Implemented and verified in [`Unification/Rewriting/SemiThueCensus.lean`](../lean/mathlib/Unification/Rewriting/SemiThueCensus.lean) and [`rust/src/bin/rewriting_census.rs`](../rust/src/bin/rewriting_census.rs).

### Census Results by Layer (with F9 Status)

1. **Unrestricted dependency posets (`HasTwoLinExtLe8`) — `PROVED` (210 / 210 YES):**
   Every rule `u → v` with `1 ≤ |u| ≤ 3` and `|v| ≤ 3` admits the two-event trace `u ++ u → v ++ u → v ++ v` (all strings have length `≤ 6 ≤ 8`) whose two events are causally independent (2-antichain), yielding two distinct linear extensions `id` and `swap 0 1` (`every_box_rule_two_linearExtensions`).
2. **Complete (normal-form) reduction dependency posets on strings `≤ 8` (`HasCompleteTwoLinExtLe8`) — `PROVED` (exact dichotomy: 162 / 210 YES, 48 / 210 NO iff `¬ (u <:+: v)`):**
   - Whenever `u` is a contiguous substring of `v` (48 rules), every non-empty reduction ends in a string containing `v`, hence containing `u`, so no non-empty reduction can reach a normal form; the only complete reductions are 0-event reductions on normal forms, whose empty poset has only 1 linear extension (`no_complete_twoLinExt_of_infix`).
   - For all 162 remaining rules (`¬ (u <:+: v)`), Rust enumerates a shortest normal-form continuation from `u ++ u → v ++ u → v ++ v` staying within length `≤ 8`, and Lean verifies all 162 witness traces by kernel `decide` (`completeCerts_valid`, `completeCerts_cover`, `complete_twoLinExt_iff_not_infix`).
3. **Causally connected non-chain dependency posets:**
   - **3-event connected non-chains (`HasConnected3NonChainLe8` on strings `≤ 8`, and unbounded `HasConnected3NonChain` on strings of any length) — `PROVED` (exact dichotomy: 72 / 210 YES, 138 / 210 NO):**
     - **Positive side (72 rules, all non-erasing):** Lean kernel-verifies 72 distinct 3-event V-fork or Λ-join witness traces on strings `≤ 8` (`connectedCerts_valid`, `connected_nonchain_certified_rules`).
     - **Negative side (138 rules, all string lengths):** `vfork_or_lambdajoin_of_hasConnected3NonChain` proves universally (with no length cap) that any rule admitting a 3-event V-fork or Λ-join must satisfy the computable word-overlap condition `canVForkBool u v || canLambdaJoinBool u v`. Kernel verification (`connectedCerts_cover`, `census_connected3_yes_count`, `census_connected3_no_count`) shows that this condition holds on **exactly** the 72 certified rules, establishing both `connected3Le8_iff_vfork_or_lambdajoin` (strings `≤ 8`) and `connected3_iff_vfork_or_lambdajoin` (unbounded string length).
   - **Arbitrary-length (`≥ 4`-event) connected non-chains on the remaining 138 rules — `ILLUSTRATION` (computed bounded search, not proved in Lean):**
     - The Lean proof excludes 3-event connected non-chains for all 138 rules, but does **not** rule out connected non-chains of `≥ 4` events. In `rust/src/bin/rewriting_census.rs`, a BFS capped at 5 events on strings of length `≤ 8` finds 0 additional witnesses among those 138 rules.
4. **Combinatorial self-overlap-free LHS count — `PROVED` (120 / 210):**
   `census_noSelfOverlap_count` proves in Lean (cross-checked by `has_self_overlap` in Rust) that **120 / 210** rules in the box have a self-overlap-free left-hand side (no non-empty proper border: 8 of the 14 LHS words × 15 RHS words). This is purely a word-combinatorics count; causal-graph invariance of these 120 rules is **not** formalized or proved here.

### Breakdown by `(|u|, |v|)` (all columns Lean-verified in `census_table_by_len_and_alphabet`)

| `|u|` | `|v|` | Total | Unrestricted `≥ 2` linext (Lean) | Complete `≥ 2` linext (Lean) | `u <:+: v` (No NF, Lean) | 3-event connected non-chain (Lean exact)* |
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

### Breakdown by Active Alphabet (all columns Lean-verified in `census_table_by_len_and_alphabet`)

| Active alphabet | Total | Unrestricted `≥ 2` (Lean) | Complete `≥ 2` (Lean) | 3-event connected non-chain (Lean exact)* |
|---|---:|---:|---:|---:|
| Unary `{0}` only | 12 | 12 | 6 | 8 |
| Unary `{1}` only | 12 | 12 | 6 | 8 |
| Uses both `{0, 1}` | 186 | 186 | 150 | 56 |
| **Total** | **210** | **210** | **162** | **72** |

*\*For the rightmost column, every row is exact in Lean for **3-event** connected non-chains (`HasConnected3NonChainLe8` and unbounded `HasConnected3NonChain`: 72 YES, 138 NO). For `≥ 4`-event connected non-chains among the 138 negative rules, only a Rust BFS capped at 5 events on strings `≤ 8` was run (`ILLUSTRATION`, 0 additional witnesses found).*

---

## 5. Target D — Relation to Wolfram's Concepts and the Ruliad

### How Targets A–C Relate to Wolfram (2020)

1. **String Church–Rosser confluence (§5.5) vs causal-graph isomorphism (§5.9) — Target A (`PROVED`):**
   In Wolfram (2020), §5.5 (p. 223) tests branch-pair joinability (critical pairs) in the multiway state graph, while §5.9 (p. 235) defines causal invariance as every updating path producing an isomorphic causal graph. **Target A sits in the gap between string Church–Rosser confluence and causal-graph isomorphism.** The system `{00 → 0, 01 → 0}` is terminating and globally **string-confluent** (`witnessSys_confluent` — every critical pair resolves and every initial string has a unique normal form), yet from `00001` two complete reductions yield **non-isomorphic** causal event posets (`witness_posets_nonisomorphic`). The mechanism is that `{00 → 0, 01 → 0}` has overlapping left-hand sides (`00` overlaps itself and `01`), so even though the final string is path-independent, the token-ancestry poset depends on which overlapping redexes fire first. Wolfram's §5.5 (p. 221) non-overlapping criterion rules out such LHS overlaps by excluding critical pairs altogether (we do not formalize or prove causal-graph invariance for non-overlapping systems in Lean here).
2. **Non-confluent single system with position-free observation — Target B (`PROVED`):**
   The system `{A → AA, B → BB, A → B, B → A}` is **not** string-confluent (`A` branches to `AA` and `B`, and `B → BB` vs `A → AA` diverge in letter counts on finite steps) and is **not** causally invariant in Wolfram's §5.9 sense. Target B does not contradict causal invariance; instead, it quantifies how severely a position-discarding operational log underdetermines causal structure and rooted ball-volume growth once non-commuting rules are present: a single fixed fair log hides `2^ℵ₀` non-isomorphic rooted causal trees realizing both exact quadratic rooted ball volume `V_r(0) = (r + 1)(r + 2) / 2 = Θ(r²)` (`quadHistory_ballSize_exact`, `quadHistory_ballSize_theta_sq`) and exponential rooted ball volume `V_r(0) ≥ 2^r ≥ 2^⌊r/2⌋` (`expHistory_ballSize_ge_pow`).
3. **One-rule systems, self-overlap-free LHSs, and linear extensions — Target C (`PROVED` for linear extensions, 3-event connected non-chains, and combinatorial LHS count):**
   Every one-rule system in the 210-rule box — including all **120** rules with self-overlap-free LHS (`census_noSelfOverlap_count`; causal-graph invariance is not proved here) — admits dependency posets on strings of length `≤ 8` with at least two distinct **linear extensions** (210/210 unrestricted; 162/210 complete). A linear extension (`CausalDAG.LinearExtension`) is a **total order** (sequential updating order / singleton-slice traversal) compatible with a fixed causal partial order, whereas Wolfram's *causal foliations* (§5.10, pp. 238–241) partition events into ordered spacelike antichain slices allowing simultaneous updates. Having `≥ 2` linear extensions is equivalent to the poset not being a chain (possessing at least two spacelike-incomparable events). Target C shows that non-total causal orders are universal across the small one-rule box, while *3-event connected* non-chains (V-forks and Λ-joins) occur on **72 / 210** rules (`connected3Le8_iff_vfork_or_lambdajoin`, `connected3_iff_vfork_or_lambdajoin`).

### Interpretive Synthesis on the Ruliad (`THESIS` — not a Lean theorem)

> **Status: `THESIS`.** Neither Wolfram's ruliad (§8.22, pp. 472–475) nor a spacetime/ball-growth dimension operator (such as `d = 3`) is formalized in Lean. The remarks below are an interpretive synthesis of Targets A–C, **not** a deduced corollary proved by the Lean theorems.

In Wolfram (2020 §8.22, pp. 472–475), the rule-space multiway system (later called the *ruliad*) is conceived as the union/entangled limit of **all possible rewriting rules** and all possible updating sequences. Targets A–C prove three specific mathematical facts about concrete string-substitution sub-systems:
- **Causal partial order (`PROVED` for `{00 → 0, 01 → 0}`):** Even inside one globally string-confluent binary `2 → 1` system, a complete chronological word/rule/height log does not fix the causal event poset (`minimum_ambiguous_length_is_five`).
- **Sequential order / linear extensions (`PROVED` for the 210-rule box):** Inside every one-rule binary semi-Thue system with `1 ≤ |u| ≤ 3, 0 ≤ |v| ≤ 3`, there exist dependency posets on strings `≤ 8` with multiple linear extensions (`every_box_rule_two_linearExtensions`, `complete_twoLinExt_iff_not_infix`).
- **Rooted causal trees and rooted ball volumes (`PROVED` for `{A → AA, B → BB, A → B, B → A}`):** One fixed position-discarding fair split/flip-and-length log admits `2^ℵ₀` pairwise non-isomorphic rooted causal trees (`card_unorderedCausalTrees_eq_continuum`), realizing both exact quadratic rooted ball volume `V_r(0) = (r + 1)(r + 2) / 2` (`quadHistory_ballSize_exact`, `quadHistory_ballSize_theta_sq`) and exponential rooted ball volume `V_r(0) ≥ 2^r ≥ 2^⌊r/2⌋` (`expHistory_ballSize_ge_pow`).

**Interpretive thesis (`THESIS`):** Because these concrete sub-systems already exhibit underdetermination of the causal event poset, non-uniqueness of sequential linearizations, and coexistence of quadratic (`V_r(0) = Θ(r²)`) and exponential (`V_r(0) ≥ 2^r`) rooted ball-volume growth under a single position-free log, we advance the interpretive thesis that rule-space membership and position-free state/event logs do not by themselves single out a unique causal partial order, total time order, or rooted ball-volume growth regime; selecting one requires additional structure (in Wolfram's account, §8.22 p. 475, a choice of observer/foliation embedding). No claim is made here about whether Wolfram's observer-foliation mechanism succeeds or fails in physics, nor does any theorem here establish a dimension operator or properties of the Nine-Fourths ontology.

---

## 6. Declaration and Fidelity Audit Table (F1–F9)

All Lean declarations reside in `lean/mathlib/Unification/Rewriting/` with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero `set_option maxRecDepth` overrides (verified by `lean/mathlib/verify.sh` using only `propext`, `Classical.choice`, `Quot.sound`).

| Claim | Lean Declaration / Source | Module | Status (F9) | Notes |
|---|---|---|---|---|
| Newman length-descent string confluence | `Unification.Rewriting.confluent_of_locallyConfluent_of_lengthDecreasing` | `Basic.lean` | **PROVED** | General for any alphabet & length-decreasing system |
| Critical-overlap string confluence (`2 → 1`) | `Unification.Rewriting.MinimumAmbiguity.confluent_of_criticalOverlaps_twoToOne` | `MinimumAmbiguity.lean` | **PROVED** | Reduces global string confluence to length-2 & length-3 overlaps |
| `{00 → 0, 01 → 0}` is globally string-confluent | `Unification.Rewriting.MinimumAmbiguity.witnessSys_confluent` | `MinimumAmbiguity.lean` | **PROVED** | String Church–Rosser confluence; zero extra premises |
| `00001` witness: identical word/rule/height logs, non-isomorphic event posets | `Unification.Rewriting.MinimumAmbiguity.witness_length_five` | `MinimumAmbiguity.lean` | **PROVED** | Also matches per-`(rule, height)` counts |
| Exhaustion below length 5 | `Unification.Rewriting.MinimumAmbiguity.no_ambiguity_below_five` | `MinimumAmbiguity.lean` | **PROVED** | Holds for all `2 → 1` systems, not just string-confluent 2-rule |
| Target A exact minimum = 5 | `Unification.Rewriting.MinimumAmbiguity.minimum_ambiguous_length_is_five` | `MinimumAmbiguity.lean` | **PROVED** | `IsLeast { n \| AmbiguousConfluentLength n } 5` |
| Every split-then-flip step is a valid rewrite | `Unification.Rewriting.ContinuumAmbiguity.SplitFlipHistory.step_valid` | `ContinuumAmbiguity.lean` | **PROVED** | Uses `{A → AA, B → BB, A → B, B → A}` |
| Identical split/flip-and-length log | `Unification.Rewriting.ContinuumAmbiguity.SplitFlipHistory.log_eq` | `ContinuumAmbiguity.lean` | **PROVED** | Discards token positions `pos t` |
| Exactly `2^ℵ₀` ordered causal trees | `Unification.Rewriting.ContinuumAmbiguity.card_orderedCausalTrees_eq_continuum` | `ContinuumAmbiguity.lean` | **PROVED** | `Cardinal.mk OrderedCausalTreeClass = 𝔠` |
| Exactly `2^ℵ₀` unordered causal trees | `Unification.Rewriting.ContinuumAmbiguity.card_unorderedCausalTrees_eq_continuum` | `ContinuumAmbiguity.lean` | **PROVED** | Strictly stronger than ordered version |
| Quadratic rooted ball volume `Θ(r²)` | `Unification.Rewriting.ContinuumAmbiguity.quadHistory_ballSize_exact`, `quadHistory_ballSize_theta_sq` | `ContinuumAmbiguity.lean` | **PROVED** | Exact `V_r(0) = (r + 1)(r + 2) / 2` and `(r+1)²/2 ≤ V_r(0) ≤ (r+1)²` |
| Exponential rooted ball volume `≥ 2^r ≥ 2^⌊r/2⌋` | `Unification.Rewriting.ContinuumAmbiguity.expHistory_ballSize_ge_pow` | `ContinuumAmbiguity.lean` | **PROVED** | Explicit rooted ball lower bound; no dimension operator |
| 210/210 unrestricted `≥ 2` linear extensions (`≤ 8`) | `Unification.Rewriting.SemiThueCensus.every_box_rule_two_linearExtensions`, `census_total_count` | `SemiThueCensus.lean` | **PROVED** | Universal proof on `u ++ u` |
| 162/210 complete `≥ 2` linext iff `¬(u <:+: v)` (`≤ 8`) | `Unification.Rewriting.SemiThueCensus.complete_twoLinExt_iff_not_infix`, `census_complete_yes_count`, `census_complete_no_count` | `SemiThueCensus.lean` | **PROVED** | 162 certs kernel-checked; 48 NO proved algebraically |
| 72/210 YES, 138/210 NO **3-event** connected non-chains (`≤ 8` and unbounded) | `Unification.Rewriting.SemiThueCensus.connected3Le8_iff_vfork_or_lambdajoin`, `connected3_iff_vfork_or_lambdajoin`, `vfork_or_lambdajoin_of_hasConnected3NonChain`, `census_connected3_yes_count`, `census_connected3_no_count` | `SemiThueCensus.lean` | **PROVED** | 72 3-event witnesses kernel-checked; 138 NO proved algebraically for all string lengths |
| Breakdown tables by `(|u|, |v|)` and active alphabet (`12 + 12 + 186 = 210`) | `Unification.Rewriting.SemiThueCensus.census_table_by_len_and_alphabet`, `census_alphabet_split` | `SemiThueCensus.lean` | **PROVED** | Kernel-checked exact counts across all 210 rules |
| 120/210 self-overlap-free LHS rules | `Unification.Rewriting.SemiThueCensus.census_noSelfOverlap_count` | `SemiThueCensus.lean` | **PROVED** | Pure combinatorial word-border count; causal-graph invariance is **not** proved here |
| No `4–5`-event connected non-chains among the 138 rules on strings `≤ 8` | `find_connected_nonchain(..., 8, 5)` | `rust/src/bin/rewriting_census.rs` | **ILLUSTRATION** | Bounded Rust BFS up to 5 events; `≥ 4`-event absence not proved in Lean |
| Ruliad does not fix unique causal order, time order, or rooted ball-volume growth regime without extra selection | Interpretive synthesis of Targets A–C + Wolfram §8.22 | This document (§5) | **THESIS** | Interpretive thesis, not a Lean corollary; ruliad and dimension operators are not formalized |
