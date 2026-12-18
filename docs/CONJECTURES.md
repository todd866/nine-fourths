# Claude Conjectures and the cell-biology theorems

On 17 December 2026 Anthropic published [Claude Conjectures](https://conjectures.claude.com/), a catalogue of several hundred candidate discoveries in molecular biology. Teams of Claude agents found them in public genomic, proteomic and structural data, and Anthropic's scientists refined them. Each entry states a claim, its evidence, its caveats and suggested follow-up work. None has been confirmed by experiment, and the catalogue expects some to be wrong. This page uses entry numbers from the catalogue's [Genome gazing](https://conjectures.claude.com/genome-gazing) list. They were read on 18 December 2026.

This page pairs a few entries with theorems already in this library. The two kinds of claim are different:

- An entry is an **empirical claim**. No Lean statement can prove or refute it.
- A theorem here holds **for a stated model**. It does not say that a cell is that model.

Each pairing below names the model, says what the model predicts for the entry, and says what a new Lean statement would have to prove. Every biological reading is **CONJECTURE** in the sense of [CONTRIBUTING.md](../CONTRIBUTING.md). If an entry is refuted, the theorem still stands and only the reading falls.

## 1. Codon reassignment as splitting a collision class

**Entry #4.** Some soil bacteria of the order Solirubrobacterales may read GAA as a 23rd amino acid, probably homocysteate, while GAG keeps its usual meaning, glutamate. The evidence comes from public soil mass spectra and from tRNA gene content. Genomes carrying both candidate biosynthetic enzymes lack the usual tRNA for GAA in 659 of 681 cases.

**What the library has.** In [CodesFromCollisions](../lean/mathlib/Unification/CodesFromCollisions.lean), a code is the partition of states that a finite readout `obs : Omega → M` cannot tell apart (`collisionClass`, `codePartition_isPartition`). If the readout has fewer values than there are states, some distinct states must share a value (`forced_collision_of_collapse`). Copying a code word into a full register costs at least `k_B T ln 2` times the entropy of the word distribution (`copy_into_full_register_heat_ge_entropy`).

**Reading (CONJECTURE).** In the standard code, GAA and GAG fall in one collision class: both read as glutamate. Entry #4 would split that class in two. The model then requires the reading map to separate the two codons. Here that means a decoder pairs with GAA and not with GAG. The entry's own evidence points the same way: the usual tRNA for GAA is missing from the genomes that carry the candidate enzymes, and the entry lists anticodon modification as an open question.

**Candidate Lean statement.** Refine a readout `obs` by splitting one fibre into two.
1. The new code has one more word.
2. Any decoder that realises the refined code must factor through a map that separates the two states.
3. For a stated word distribution, the minimum copy heat rises by the binary entropy of the split, weighted by that fibre's probability.

Parts 1 and 2 are finite combinatorics. Part 3 reuses `copy_into_full_register_heat_ge_entropy`.

## 2. Four-base codons as a variable-length code

**Entry #30.** The mitochondria of two marine protists may encode about 85% of prolines with four-base units: UCU or UCC followed by A, G or U. **Entry #29** proposes viral tRNAs that read 8 to 16 nucleotides as one unit.

**What the library has.** [CodeDepth](../lean/mathlib/Unification/CodeDepth.lean) treats codes whose symbols span `b^k` letters. It counts their valid words (`word_counts`), their rarity (`depth_rarity`), their formation cost (`formation_heat`) and their break-even use count (`break_even`). The library has no theorem about codes that mix word lengths.

**Reading (CONJECTURE).** A genome that mixes three- and four-base words is a variable-length code. It can be parsed only if the four-base units are recognised from their first three bases plus context. Entry #30 predicts that point substitutions at the quadruplet sites shift the reading frame, so those sites should evolve more slowly than the same sites in relatives that use triplets. That is a claim about how far a parse survives a single letter change, and it can be counted.

**Candidate Lean statement.** Take a mixed code in which every word of length 3 or 4 is fixed by its first three letters plus one look-ahead letter.
1. State a sufficient condition for every finite string to have at most one parse.
2. Count the single-letter substitutions that change the parse.
3. Show that the count rises in proportion to the number of four-letter words.

This is a new module. It does not change `CodeDepth`.

## 3. Losing a surveillance channel across a lineage

**Entry #38.** Hummingbirds may have lost MHC class I antigen presentation and CD8 T cells, probably in their common ancestor about 22 million years ago, while keeping class II. All eight species studied share disabling deletions in B2M, CD8A and CD8B. No intact class I transcripts appear in 72 public RNA libraries.

**What the library has.** [Surveillance](../lean/mathlib/Unification/Multicellular/Surveillance.lean) proves that with `C` independent channels and contact length `L`, the integrated false-pass probability `q^(C·L)` falls strictly in both (`integratedError_strictAnti_channels`, `integratedError_strictAnti_contactLength`). If `b` channels are compromised, the residual evasion is `q^((C−b)·L)` (`pdl1_evasion_bound_integrated`). [Contract](../lean/mathlib/Unification/Multicellular/Contract.lean) proves that a check that only reads self-reported markers can be evaded (`masquerade_possible_under_self_report`). It also proves that more synapse channels lower the readout error floor (`markers_are_low_dim_record_of_synapse`).

**Reading (CONJECTURE).** Removing one channel class from every cell, permanently, is the `b`-compromised case with the loss built into the germ line. The model predicts that a fixed overall error target can be met only by raising `L` or the per-channel discrimination of the remaining channels. If neither rises, the error rate goes up. The entry's suggested follow-ups (a class II form doing class I's job, and different T-cell receptor segment usage compared with swifts) are both forms of compensation. The model does not say which one, if either, occurs.

**Candidate Lean statement.** Most of this is already proved. A short corollary in `Surveillance` could state the trade-off directly: for fixed `0 < q < 1` and `b < C`, the residual error `q^((C−b)·L)` after losing `b` channels is at most the original `q^(C·L₀)` exactly when `(C − b)·L ≥ C·L₀`. That would let [MULTICELLULAR.md](MULTICELLULAR.md) cite a named case.

## 4. Whether a protein folds depends on the host

**Entry #293.** Eukaryote-like tubulins of a marine bacterium may fold without the chaperonin CCT, which eukaryotic tubulins require. **Entry #295.** Membrane proteins from bacteria that lack the signal recognition particle may still need it when expressed in another host.

**What the library has.** In [Basin](../lean/mathlib/Unification/CellBio/Folding/Basin.lean), the finite state may include the environment. If two states carry the same label but give different next folded occupancies, every predictor that reads only the label errs by at least half the gap on one of them (`hidden_state_error`).

**Reading (CONJECTURE).** Treat the protein sequence as the label and the host's folding and targeting machinery as the hidden coordinate. Both entries then say that a property often attributed to the sequence alone depends on that hidden coordinate. `hidden_state_error` sets a lower bound on the error of any rule that predicts chaperone or SRP dependence from the sequence alone, once two hosts disagree. This adds no new theorem. It is a worked example for the folding row of [BIOLOGY.md](BIOLOGY.md).

## What this page does not claim

- It does not assess the evidence for any entry. The catalogue's own caveats apply, and they are substantial. For example, entry #4 notes that an adduct of glutamate could mimic the mass shift, and entry #30 names ribosomal slippage as the default explanation.
- It does not say that the library predicted any of these findings.
- The candidate Lean statements are proposals. Nothing on this page has been proved beyond the theorems it names.

Work claim: [#254](https://github.com/todd866/nine-fourths/issues/254).
