# Claude Conjectures and the nine-fourths ontology

On 17 December 2026 Anthropic published [Claude Conjectures](https://conjectures.claude.com/), 270 candidate discoveries in molecular biology, with a [technical paper](https://www.anthropic.com/document/scaling-agentic-discovery-reveals-anomalous-biological-phenomena). Teams of Claude agents found them in public sequence, expression, proteomic and structural data; Anthropic's scientists curated them. Four have experimental support. The rest are untested.

This page asks two questions:

1. **Where do these findings sit in this library's ontology?** The answer is specific: three quarters of the catalogue is about the relation between a stored record and what gets read off it, which is the one relation the library is built around.
2. **Does the ontology say anything about how they were found?** It suggests a reading of the discovery method, and that reading is the paper's own account of itself in different words.

Nothing here is a proof, and no conjecture here is evidence for the ontology. The library predicted none of these findings. What follows is a map, with the counts that back it and the ways it could be wrong.

## The ontology, in one paragraph

Start from one assumption: **a high-dimensional whole leaves a low-dimensional record** ([README](../README.md#one-assumption-and-the-two-nine-fourths)). Push more possible states into fewer cells and distinct states must share a cell. Those shared cells are collisions, and in [CodesFromCollisions](../lean/mathlib/Unification/CodesFromCollisions.lean) the collision classes *are* the code: a code is not something added to the system, it is the partition the readout cannot see past. Keeping the record fresh forces erasure, which has a heat price; the repeated contractions give a local clock; and no set of low-dimensional cuts fixes the whole ([Whole/CutsVsWhole](../lean/mathlib/Whole/CutsVsWhole.lean)), the excess over the naive count being the nine-fourths. For [BIOLOGY.md](BIOLOGY.md) the consequence is blunt: a measurement, an annotation, a marker is a record of a larger state, and a rule that reads only the record errs wherever the record collides.

**One direction change, stated up front.** In the library the record is downstream: the whole exists and leaves a trace. In molecular biology the genome is treated as upstream: the source that specifies the product. The mapping used here is that the genome is the *low-dimensional carrier* and the cell's actual molecular state is the *high-dimensional whole*. What the two have in common is the claim that the carrier does not determine the whole. A reader who rejects that identification should reject this whole page; it is the load-bearing step, and it is an interpretation, not a theorem.

## What the corpus actually contains

All 270 entries were fetched and parsed (`tools/conjectures/ingest.py`) and bucketed by where in the record-to-product chain they sit (`tools/conjectures/classify.py`). The buckets are this library's, not the catalogue's.

| Family | Entries | Buckets |
| --- | --- | --- |
| The record does not fix the product | 88 (32%) | record-underdetermines 52, record-rewritten 36 |
| The code itself | 80 (29%) | readout-map 19, recognition-code 19, alphabet-extended 18, word-length 13, record-geometry 6, decoder-swapped 5 |
| Channels | 63 (23%) | channel-new 50, channel-lost 13 |
| The standard cut mislabels | 16 (5%) | annotation-miscut 16 |
| The whole spread over many records | 8 (2%) | distributed-whole 8 |
| Other | 15 (5%) | metabolism, phylogeny, protein shape, one about MRI |

What the buckets mean:

- **readout-map** — which symbol means what: GAA read as a 23rd amino acid (#4), two genetic codes in one virus (#182), UUA as a fourth stop (#302).
- **word-length** — what counts as one symbol: four-base codons (#30, #43), five bases (#72), 8–16 nucleotides (#29), exons of 1 and 2 nucleotides (#1, #15).
- **alphabet-extended** — more letters than four: adenine and thymine both replaced (#27), 2-aminoadenine made for defence (#280).
- **recognition-code** — a second code layer, one protein repeat or guide unit per target unit (#23, #51, #56, #59, #135).
- **decoder-swapped** — the reader itself substituted: a phage supplying its own 16S rRNA to host ribosomes (#68).
- **record-geometry** — the record carries helical phase, not only symbols: genomes organised in 7-bp steps (#120), gene spacing evolving by whole turns (#266).
- **record-underdetermines** — the product is not colinear with any gene: mRNAs assembled from guide RNAs with no gene of their own (#24), ribosomes bypassing inserts (#222, #224), hundreds of editing sites (#10, #84).
- **record-rewritten** — the stored record itself changed in the body: programmed excision (#60, #123), somatic receptor assembly (#50, #104).

**The code and record families together are 168 of 270, 62%.** Add the mislabelled-annotation and distributed-whole families and it is 192, 71%.

### How far to trust those counts

The rules are keyword rules over the title, falling back to the summary. Against a hand coding of a deterministic 39-entry sample (`tools/conjectures/codings.tsv`, `classify.py --check`) they agree **82%**. Three caveats, in descending order of seriousness:

1. **The rules were tuned after I read all 270 titles.** So 82% measures whether the rules faithfully restate one reading of the corpus. It is not an independent confirmation of anything. A second coder, given the bucket definitions and not the rules, is the test that has not been run.
2. **The buckets are not mutually exclusive.** All seven surviving disagreements are entries that genuinely sit in two: a repeat protein directing crossovers (#53) is both a new channel and a recognition code; an editing enzyme whose edits became heritable DNA changes (#87) is both. Precedence order, not biology, decides those.
3. **A taxonomy that captures 94% of a corpus should be suspected of being unfalsifiable.** The 15 in `other` are the only evidence it is not vacuous: ordinary metabolism (#32, #36), phylogeny (#161), protein shape (#294), physics (#233). If the residue were zero I would not believe the exercise.

## Three patterns

### 1. The findings cluster where biology assumes the record is injective

Molecular biology routinely reads a genome through summaries that treat distinct states as the same: a fixed codon table, a triplet frame, four letters, "gene present if the assembly has it", "fold follows from sequence". Each is a cut, and each has collision classes. The catalogue's density is inside exactly those classes.

The clearest case is the genetic code itself, which *is* a collision structure in the library's precise sense: sixty-one codons mapping onto twenty amino acids, so synonymous codons are one collision class. Entry #4 splits that class — GAA and GAG stop being interchangeable. Entry #66 splits AGU from AGC; #89 splits UGU from UGC; #127 splits AAA from AAG. That is four independent instances of one formal move: **refining a collision class that a standard readout cannot see past.**

This is not the library having predicted anything. The genetic code's degeneracy is textbook, and that degeneracy is a many-to-one map is a restatement, not an insight. What the ontology adds is that the refinement has a price and a precondition, and those are statable (§ Candidate Lean statements).

### 2. The discovery method removed the second cut

The paper's own diagnosis: bioinformatic pipelines "typically detect features selected in advance, capturing only a small fraction of what the datasets contain." Genome gazing gave models "the sequence and its ORFs, without tools or the organism name" and asked for "anything that seems novel, unusual, interesting or previously undescribed" — 15.4 million windows of up to 64 kb, 601 billion bases.

In the library's terms, a pipeline applies a second cut on top of the genome: it searches for features chosen in advance, so anything outside its feature set is in a collision class of the pipeline and invisible to it, however much data is fed in. Reading the raw window removes that second cut. And it is testable that the reading is doing the work rather than recall: when the data were withheld, the strongest model stated the central claim of only one conjecture out of 270.

I want to be careful about what this explains. "Looking at the raw data finds things that pre-filtered searches miss" is not a deep consequence of a formal ontology — it is close to a truism, and any working bioinformatician would say it. The ontology's contribution is only that it makes the truism sharp enough to state as a theorem about marginals, which is the next pattern.

### 3. The evidence is a conjunction no single layer carries

Entry #4's layers, each with a routine alternative:

| Layer | The observation | Its own stated limitation |
| --- | --- | --- |
| Mass spectra | a residue 165.010 Da where glutamate is expected | an adduct of glutamate could mimic it |
| Codon pairing | at 26 of 26 GAA sites, 1 of 78 GAG | could be post-translational |
| Isotopes and fragments | about one sulfur, formula fits homocysteate | mass alone cannot fix the isomer |
| Gene content | the usual GAA tRNA absent in 659 of 681 genomes | the long tRNA might just carry glutamate |

No layer settles it; the conjunction is the claim. Mechanically, across the corpus: mean 3.96 evidence layers, mean 4.34 measurement modalities, 94% joining three or more modalities, 97% with at least two layers whose data sources are not nested (`tools/conjectures/analyze.py`).

**One of those numbers is worthless and I should say so.** Every entry has a limitation paragraph on every layer — 270 of 270, 100%. That is the catalogue's house template, true by construction, and evidence about Anthropic's editorial process rather than about nature. The informative numbers are the layer and modality counts, which the template does not force.

The formal counterpart is already in the library. [`StatAudit.parity_blindSpot`](../lean/mathlib/Unification/StatAudit/Parity.lean) exhibits two systems agreeing on every proper-subset marginal while differing on joint independence: a dependence present only in the joint distribution. A quality-control pipeline that checks layers one at a time is a filter on marginals.

## Pairings with specific theorems

Each is a **reading** in the sense of [CONTRIBUTING.md](../CONTRIBUTING.md), not what the theorem proves.

**#4, #66, #89, #127 — codon reassignment.** [CodesFromCollisions](../lean/mathlib/Unification/CodesFromCollisions.lean) gives collisions forced by a shrinking readout (`forced_collision_of_collapse`), the code as the induced partition (`codePartition_isPartition`), and the heat floor for copying a word into a full register (`copy_into_full_register_heat_ge_entropy`). Splitting one fibre requires a decoder that separates the two states — in #4, a tRNA that pairs with GAA and not GAG. The entry's evidence points the same way: the usual GAA tRNA is missing from 97% of the genomes carrying the candidate enzymes.

**#30, #29, #43, #72, #1 — word length.** [CodeDepth](../lean/mathlib/Unification/CodeDepth.lean) handles symbols spanning `b^k` letters but nothing of mixed length. A genome mixing three- and four-letter words is a variable-length code, and #30's own prediction — slower evolution at quadruplet sites, because a substitution shifts the frame — is a claim about how many single-letter changes break the parse.

**#38, #14, #252, #273 — a channel lost across a lineage.** [Surveillance](../lean/mathlib/Unification/Multicellular/Surveillance.lean) proves integrated error `q^(C·L)` falling strictly in channels and contact length, with residual `q^((C−b)·L)` when `b` channels are compromised. A germ-line loss is that case made permanent: holding the error target then needs longer contact or better per-channel discrimination. #38's suggested follow-ups — a class II form doing class I's job, altered T-cell receptor usage — are both compensations of that kind. The model does not say which, or that either occurs.

**#293, #295 — the host decides.** [Basin](../lean/mathlib/Unification/CellBio/Folding/Basin.lean) allows the state to include the environment: two states with the same label but different next occupancies force any label-only predictor to err by at least half the gap (`hidden_state_error`). Take the sequence as the label and the host's folding machinery as the hidden coordinate. No new theorem — a worked example for the folding row of [BIOLOGY.md](BIOLOGY.md).

## Candidate Lean statements

In rough order of value over cost.

1. **Marginal-blind testing has no power (short, and the formal core of pattern 3).** A corollary of `parity_blindSpot`: any test depending only on proper-subset marginals has zero power against a dependence carried solely by the joint distribution, while the joint test separates. Reuses the existing witness.
2. **Splitting a collision class.** Refine a readout by splitting one fibre in two. Then (a) the code gains one word; (b) any decoder realising it factors through a map separating the two states; (c) for a stated word distribution the minimum copy heat rises by the split's binary entropy weighted by that fibre's probability. (a) and (b) are finite combinatorics; (c) reuses `copy_into_full_register_heat_ge_entropy`.
3. **Mixed-length parsing.** For a code whose words are 3 or 4 letters and fixed by their first three plus one look-ahead: a sufficient condition for unique parse, and a count of the single-letter substitutions that change it, rising with the number of four-letter words. A new module.
4. **Channel-loss trade-off.** In `Surveillance`: for `0 < q < 1` and `b < C`, the residual `q^((C−b)·L)` is at most the original `q^(C·L₀)` exactly when `(C − b)·L ≥ C·L₀`. A few lines, and it gives [MULTICELLULAR.md](MULTICELLULAR.md) a named case.

## Infrastructure

In `tools/conjectures/`. The catalogue publishes no licence, so its text is cached outside the repository (default `~/.local/state/conjectures/`, override with `CONJECTURES_STATE`); only these scripts and our own codings are checked in. Fetching is serial at one request a second, and `robots.txt` was checked (it disallows `/yours`, `/search`, `/oauth/`, and blocks `ClaudeBot` and `CCBot`; this is neither).

```sh
python3 tools/conjectures/ingest.py              # fetch and parse all 270 -> entries.jsonl
python3 tools/conjectures/ingest.py --offline    # re-parse the cache, no network
python3 tools/conjectures/analyze.py             # evidence-layer and modality features
python3 tools/conjectures/classify.py            # bucket every entry
python3 tools/conjectures/classify.py --check    # agreement with the hand coding
python3 tools/conjectures/classify.py --sample N # a sample to hand-code
```

## What this page does not claim

- **No conjecture is evidence for the ontology, and the ontology predicted none of them.** A framework that can place a finding after the fact has done nothing; the counts above describe a corpus, they do not confirm a thesis.
- **The evidence for any individual entry is not assessed here.** The catalogue's own caveats are substantial and are reproduced, not evaluated: #4 may be a glutamate adduct, #30 may be ordinary ribosomal slippage, #293's own structural comparison predicts the opposite of its claim.
- **The taxonomy is this library's and imposed from outside.** 82% agreement on a sample I coded myself after writing the rules, with overlapping buckets.
- **The grants are not open to this repository.** $120,000 plus Claude credits per conjecture, one grant per conjecture, requiring an academic or nonprofit institution with its approval. A collaborating lab could apply; nine-fourths as it stands could not. The [grant terms](https://conjectures.claude.com/grant-terms) did not render as text and have not been read.

Work claim: [#254](https://github.com/todd866/nine-fourths/issues/254).
