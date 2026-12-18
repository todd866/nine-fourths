# Claude Conjectures and the nine-fourths ontology

On 17 December 2026 Anthropic published [Claude Conjectures](https://conjectures.claude.com/), 270 candidate discoveries in molecular biology found by teams of Claude agents in public data, with a [technical paper](https://www.anthropic.com/document/scaling-agentic-discovery-reveals-anomalous-biological-phenomena). Four have experimental support; the rest are untested.

This page works out where the catalogue meets this library's ontology. The short answer: in one place, sharply, and it is not where a first reading suggests. Five conjectures describe systems that carry a second code **inside the fibre of the genetic-code readout** — in the synonymous choice that translation throws away — and the control that detects them is a permutation that holds the protein fixed. That is this library's collision-class picture, with a theorem attached that the library does not yet have.

## What the ontology actually says

The founding assumption is that a high-dimensional whole leaves a low-dimensional record, and the content is about **order**: how much of a joint object survives in its low-order cuts.

- [`Whole/CutsVsWhole`](../lean/mathlib/Whole/CutsVsWhole.lean): matrix multiplication and the diagonal law of the same dimension share **all three flattening ranks** (`n * n` each), yet every nonzero slice of matrix multiplication has rank at least `n` while the diagonal law has rank-one slices, so no bilinear isomorphism exists for `n ≥ 2`. Agreeing on every pairwise cut does not fix the object.
- [`Whole/SeparatingTest`](../lean/mathlib/Whole/SeparatingTest.lean): `S(M₀,M₁,M₂) = M₁ adj(M₀) M₂ − M₂ adj(M₀) M₁` vanishes on every simultaneously diagonalisable triple `Mᵢ = U Dᵢ V`, and passes to limits, so it vanishes on the whole closure. Nonvanishing certifies content that no common basis explains — irreducibly three-way structure.
- [`StatAudit/Parity`](../lean/mathlib/Unification/StatAudit/Parity.lean): the uniform distribution on `n` bits and the uniform distribution on even-parity strings agree on every proper-subset marginal and differ on joint independence.

Three statements of one shape: **a statistic built from low-order margins is blind to structure that exists only jointly.** The nine-fourths is the quantitative version — `9/4` is a quarter above the `n²` entries of the answer, and [`CancellationMeet`](../lean/mathlib/Unification/CancellationMeet.lean) proves the coincidence is exact and unique (`coincidence_iff_dim`: `m·d/(d+1) = w ↔ w < m ∧ d = w/(m−w)`; with `m = 3`, `w = 9/4` gives `d = 3`, and against the `k`-leg tripod exponent `2k²/(k²−1)` coincidence holds only at `k = d = 3`).

## A codon is a three-leg tensor — and where that reading is cheap

A codon maps `A × A × A → amino acid` with `|A| = 4`: a three-leg tensor. The standard code is very nearly determined by its first-two-legs flattening, because position 3 is the wobble position. So codon reassignment is formally a witness that the codon tensor is not fixed by its `(1,2)` cut, and the catalogue has many: GAA split from GAG (#4), AGU from AGC (#66), UGU from UGC (#89), AAA from AAG (#127), AUA read as leucine (#132), ACA as cysteate (#180), CAG as glutamate (#199), UUA as a stop (#302).

**Every one of these is a third-position distinction, and that is close to tautological.** Synonymy *lives* at position 3, so any conjecture splitting a synonymous pair must be a position-3 conjecture. The distributions match because they are the same distribution. Restating the genetic code's degeneracy in tensor language adds nothing by itself, and I do not want to bank anything on it.

What is not tautological is the next step.

## The finding: five systems use the fibre of the genetic code

Translation is a readout `obs : codon → amino acid`. Its fibres are the synonymy classes, and standard practice calls motion inside a fibre *silent* or *synonymous* — free variation, carrying nothing. Five conjectures say the fibre is functional, and each loads it with a **different** second code:

| | What the synonymous choice carries | Evidence |
| --- | --- | --- |
| **#90** | the spacing of DNA chemical marks along the coding strand | GG spaced more evenly than composition predicts, against a synonymous shuffle |
| **#178** | DNA palindromes that proteins bind inside their own coding sequence | palindrome bases covary with residues encoded elsewhere, "even to synonymous base changes" |
| **#186** | a seven-nucleotide mRNA cleavage motif | count far exceeds a synonymous shuffle (mean 52) |
| **#54** | direct repeats marking sites for precise excision in nerve cells | repeats about a third as numerous as expected after shuffling synonymous codons |
| **#84** | the match between a helical-repeat protein and its RNA target | synonymous substitutions ranked by predicted effect on the protein–target match |

#90 states it in the catalogue's own words: **"A gene could then specify both a protein and a pattern of DNA modification."**

In the library's terms, this is two codes on one carrier, orthogonal by construction: one is the image of `obs`, the other lives in its fibres. [`CodeLayerGeometry`](../lean/mathlib/Unification/CodeLayerGeometry.lean) already distinguishes a record that *discards* each cycle's code (at most `|M|` distinct histories) from one that *inherits* it (exponentially many). These five systems inherit what translation discards. The library has `collisionClass`, `codePartition` and that discarded/inherited split, but **no theorem about two codes sharing one carrier** — no statement of what the joint record distinguishes, or what it costs. That is a precise gap, and it was found by comparison rather than by sorting.

## The control that finds them is the fibre-preserving permutation

A synonymous shuffle permutes codons within synonymy classes. It holds the translated protein *exactly* fixed and destroys only what translation discards. So it has power against fibre-carried structure and none against anything the protein determines — and that is a theorem, not a slogan. It is now proved, in [`Unification.CodeFibre`](../lean/mathlib/Unification/CodeFibre.lean):

- `Preserves obs σ` says a permutation `σ` of the carrier leaves the readout `obs` pointwise unchanged, so it moves states only inside a fibre. `Factors obs T` says a statistic `T` is a function of the readout alone.
- **Zero power** (`invariant_of_factors`): if `T` factors through `obs`, then `T (σ w) = T w` for every readout-preserving `σ` and every `w`. A control built from such a permutation cannot move it at all.
- **The converse** (`eq_of_invariant`): if `T` is invariant under *every* readout-preserving permutation, it agrees on any two states the readout cannot separate. The witness is the transposition of two states in one fibre (`preserves_swap`), which preserves the readout precisely because the two share a value.
- **The characterisation** (`invariant_iff_constant_on_fibres`): invariance under all of them holds exactly when `T` is constant on each fibre.
- **The inference** (`not_factors_of_shuffle_changes`): if some readout-preserving permutation changes `T`, then `T` is not a function of the readout. This is the step those five entries take.

Read `obs` as translation: the fibres are the synonymy classes, a readout-preserving permutation is a synonymous shuffle, and `not_factors_of_shuffle_changes` says that a signal the shuffle destroys is not a function of the protein, so it is carried by what translation discards. The module compiles under Lean 4.36.0 with Mathlib on the three standard axioms, with no `sorry`, no `native_decide` and no custom axioms.

**What the module does not do.** It fixes what a class of controls can detect, in a finite combinatorial setting. It says nothing about statistical power at finite sample size, nothing about whether any organism uses its fibres, and nothing about which sequence feature a given statistic measures. The `THESIS` block in the module header marks the biological reading as a reading.

## What I got wrong on the first pass

Worth recording, because both errors were the same error — reaching for a big number instead of a sharp one.

- I reported that **48% of the corpus uses a marginal-preserving null**, as evidence that the catalogue's reasoning is systematically higher-order. The pattern behind that number matched any mention of chance. Separating the controls by *what they hold fixed* (`tools/conjectures/nulls.py`): 45% mention a permutation control at all, but 18% of the corpus is composition-preserving shuffling, which is the routine first-order control of all genomics and carries no weight here. Controls that permute one unit among its partners are **18 entries (6%)**; fibre-preserving ones are **five**. The strong version of the claim is false, and the true version is narrow.
- The **bucket counts** in the corpus map below sort 270 entries into bins named after library modules. They are reproducible and they are not an argument. A taxonomy fitted to a corpus cannot be wrong in an interesting way.

## Biology runs codes in both directions

The ontology must not be read as "biological codes are irreducibly high-order", because the catalogue contains clear instances of the opposite:

- **Maximally separable.** The recognition codes — one protein repeat per DNA base (#23), two bases per repeat (#51), one repeat per codon (#56, #59), a modular code (#135), a one-to-one code (#188) — are ciphers that factorise completely, TAL effectors being the textbook case. Their whole appeal is that they *are* determined by their one-unit cuts.
- **Irreducibly joint.** FRIDGE (#31) has two five-base guides that pair with opposite strands and overlap, spanning 8 bp in most cases: `5 + 5 − 2 = 8`. Neither guide alone carries the signal — the guides' ends are complementary in **92% of repeats against 37% by chance**, and the paper says the targeting rule was inferred from covariation between the two segments. TIGR-Tas (#82) is the same shape, and explicit that the pairing "[had] not shown obvious covariation" before: ninth bases complementary in 46% against **29% of spacer pairs shuffled within arrays**.

FRIDGE is the one of the four experimentally confirmed conjectures whose inference was explicitly from covariation, and it was confirmed in the first experiment. One case is not a pattern, and I note it as a case.

So the ontology's claim is not that biology is high-order. It is that **order is a property that varies between systems, and anomalies accumulate where a system's actual order exceeds the order of the description used to read it.** The genetic code read as `(1,2)`-determined, a guide pair read one guide at a time, a coding sequence read only for its protein: each is a cut, and each has a catalogue entry inside it.

## Where the ontology does not reach

- **The exponent does not transfer, and claiming it would be numerology.** `9/4` comes from a three-leg tensor rank exponent and a 3-D light-cone packing, both with a size parameter going to infinity; `coincidence_iff_dim` needs an `m`, a `d` and a `w`. A codon tensor is `4 × 4 × 4`, fixed and tiny, with no cost model and no asymptotic parameter. Nothing in this catalogue supplies one. What transfers is the qualitative theorem that agreeing cuts do not fix the object — not the number.
- **Mixed arity cannot currently be stated.** [`CodeDepth`](../lean/mathlib/Unification/CodeDepth.lean) handles symbols spanning `b^k` letters at a fixed `k`. Conjectures where the arity itself varies — four-base codons (#30, #43), five bases (#72), 8–16 nucleotides (#29), exons of 1 and 2 nucleotides (#1, #15) — are not expressible in it. These raise the readout's arity rather than refining one leg, which is a different move from codon reassignment and the library has no vocabulary for it.
- **The separating test has no biological instance here.** `S(M₀,M₁,M₂)` needs three matrices over a ring with a common basis question. The covariation statistics above are pairwise excesses over a shuffle, which is the *shape* of a test vanishing on the separable model, not an instance of this one. I have not found a three-way biological structure in the catalogue that the test would apply to.

## Lean targets

In order of value over cost.

1. ~~**Fibre-preserving permutations and power.**~~ Done: [`Unification.CodeFibre`](../lean/mathlib/Unification/CodeFibre.lean), nine theorems, described above.
2. **What a second code on the fibre costs.** `CodeFibre` has the separation half: `joint_separates_iff` and `joint_separates_within_fibre` show that two states in one fibre of the first readout, differing in the second, are separated by the joint record and not by the first. The thermodynamic half is open — by `copy_into_full_register_heat_ge_entropy` the heat floor for registering both should be the joint entropy, additive only when the two are independent, so a second code carried on the fibre is not free. That needs the counting results of `CodeLayerGeometry` joined to the `Landauer` bound, and is the natural next module.
3. **Marginal-blind testing has no power.** A corollary of `parity_blindSpot`: any test depending only on proper-subset marginals has zero power against a dependence carried solely by the joint distribution. Reuses the existing witness.
4. **Channel-loss trade-off.** In [`Surveillance`](../lean/mathlib/Unification/Multicellular/Surveillance.lean): for `0 < q < 1` and `b < C`, residual error `q^((C−b)·L)` is at most the original `q^(C·L₀)` exactly when `(C − b)·L ≥ C·L₀`. Gives [MULTICELLULAR.md](MULTICELLULAR.md) a named case in the lineages that lost a channel (#38, #14, #252, #273).

## The corpus map

Reproducible, and not an argument (see *What I got wrong*). Buckets are this library's, not the catalogue's; `classify.py --check` reports 82% agreement with a hand-coded 39-entry sample, but the rules were tuned after I read all 270 titles, so that measures fidelity to one reading rather than independent confirmation. All seven surviving disagreements are entries that genuinely sit in two buckets.

| Family | Entries | Buckets |
| --- | --- | --- |
| The record does not fix the product | 88 (32%) | record-underdetermines 52, record-rewritten 36 |
| The code itself | 80 (29%) | readout-map 19, recognition-code 19, alphabet-extended 18, word-length 13, record-geometry 6, decoder-swapped 5 |
| Channels | 63 (23%) | channel-new 50, channel-lost 13 |
| The standard cut mislabels | 16 (5%) | annotation-miscut 16 |
| The whole spread over many records | 8 (2%) | distributed-whole 8 |
| Other | 15 (5%) | metabolism, phylogeny, protein shape, one about MRI |

The 15 in `other` are the only evidence the taxonomy is not vacuous. A scheme that captured everything would be worth less.

## Infrastructure

In `tools/conjectures/`. The catalogue publishes no licence, so its text is cached outside the repository (default `~/.local/state/conjectures/`, override with `CONJECTURES_STATE`); only these scripts and our own codings are checked in. Fetching is serial at one request a second; `robots.txt` disallows `/yours`, `/search`, `/oauth/` and blocks `ClaudeBot` and `CCBot`, none of which applies here.

```sh
python3 tools/conjectures/ingest.py              # fetch and parse all 270 -> entries.jsonl
python3 tools/conjectures/ingest.py --offline    # re-parse the cache, no network
python3 tools/conjectures/analyze.py             # evidence layers and measurement modalities
python3 tools/conjectures/classify.py            # bucket every entry
python3 tools/conjectures/classify.py --check    # agreement with the hand coding
python3 tools/conjectures/nulls.py               # controls, by what they hold fixed
python3 tools/conjectures/nulls.py --sentences   # the control sentences themselves
```

## What this page does not claim

- **No conjecture is evidence for the ontology, and the ontology predicted none of them.** Placing a finding after the fact costs nothing. The fibre result is a case where the library's vocabulary names something the field calls "silent", which is a claim about vocabulary, not about having been right.
- **The evidence for individual entries is not assessed.** The catalogue's own caveats are reproduced, not evaluated: #4 may be a glutamate adduct, #30 may be ordinary ribosomal slippage, #293's structural comparison predicts the opposite of its own claim.
- **Five entries out of 270 is five.** The fibre family is sharp, not large. I have not checked whether synonymous-shuffle controls are rarer in the catalogue than in genomics generally, which is the comparison that would say whether anything unusual is going on.
- **The grants are not open to this repository.** $120,000 plus credits per conjecture, one per conjecture, requiring an academic or nonprofit institution with its approval. A collaborating lab could apply. The [grant terms](https://conjectures.claude.com/grant-terms) did not render as text and have not been read.

Work claim: [#254](https://github.com/todd866/nine-fourths/issues/254).
