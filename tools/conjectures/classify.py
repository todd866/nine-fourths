#!/usr/bin/env python3
"""Assign each conjecture a primary ontological bucket, by ordered keyword rules.

The buckets name *where in the record-to-product chain* a conjecture sits, in the
sense of docs/CONJECTURES.md. Rules are applied in order; the first match wins,
so the list runs from the most specific pattern to the most general.

    python3 tools/conjectures/classify.py             # table + counts
    python3 tools/conjectures/classify.py --check     # agreement with codings.tsv
    python3 tools/conjectures/classify.py --sample 40 # deterministic sample to hand-code

Output columns: id, bucket, title. Hand codings live in codings.tsv beside this
script; --check reports where the rules and the hand coding disagree, which is the
only honest measure of how far these counts can be trusted.
"""
from __future__ import annotations

import argparse
import csv
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

STATE = Path(os.environ.get("CONJECTURES_STATE", Path.home() / ".local/state/conjectures"))
HERE = Path(__file__).resolve().parent

# (bucket, pattern). Ordered: first match wins.
RULES: list[tuple[str, str]] = [
    # Ordered from the most specific structural claim about the code to the most
    # general claim about mechanism. The first five say something about the code
    # itself; the rest about what the code is used for.

    # --- what counts as one symbol -------------------------------------------
    ("word-length", r"four-base codon|quadruplet|as a single codon|decode five bases|"
                    r"two-base codon|fourth stop codon|1-?\s*and\s*2-?nucleotide exons|"
                    r"exons? only one codon|one-codon exons|short exons|skip the next nucleotide|"
                    r"stepping back one base|part of a four-nucleotide codon|"
                    r"assemble codons|one or two nucleotides at a time"),

    # --- which symbol means what ---------------------------------------------
    ("readout-map", r"may read the |read[s]? the \w+ codon|read some \w+ stop codons|"
                    r"codon[s]? \w+ and \w+ may (?:specify|encode)|"
                    r"may (?:specify|encode) different forms|reassign|23rd amino acid|"
                    r"noncanonical amino acid|two genetic codes|variant genetic code|"
                    r"insert glutamine at several stop codons|skip stop codons|"
                    r"as a fourth stop codon|translate the glutamine codon|"
                    r"split between serine and arginine|stop codon \w+ to encode|"
                    r"read a serine codon as glycine|starts translation at the arginine codon|"
                    r"mostly as leucine|cysteate|iodinate|brominate|"
                    r"translate a gene with \d+.{0,4}\d* stop codons"),

    # --- the readout alphabet is larger than the four bases -------------------
    ("alphabet-extended", r"modified base|modified adenine|modified guanine|"
                          r"replace (?:both )?adenine and thymine|replace most DNA adenine|"
                          r"unidentified DNA modification|cytosine modification|"
                          r"chemical marks|methylate|methylation|radical SAM|"
                          r"2-aminoadenine|dense cytosine|modify their own DNA|"
                          r"modify (?:its|their) ribosomal RNA|pseudouridylation|pseudouridine|"
                          r"imprinting"),

    # --- the record carries helical phase, not just symbols -------------------
    ("record-geometry", r"7-?bp steps|two-turn|whole turns of the DNA helix|"
                        r"about one helical turn|helical turn|periodicity|GC skew|"
                        r"nucleosome-positioning|both DNA turns|gapped palindrome"),

    # --- a recognition code: one repeat or guide unit per target unit ---------
    ("recognition-code", r"one base per repeat|two bases per protein repeat|"
                         r"each match three codons|codon by codon|segment by segment|"
                         r"residue by residue|one-to-one code|modular code|"
                         r"may specify the DNA targets|read insertion sites|"
                         r"TAL-?like|TALE-?like|zinc-?finger arrays? may|"
                         r"repeat proteins? may (?:recognize|bind|help)|"
                         r"may recognize short peptides|pair by a one-to-one|"
                         r"pockets that coevolve|tandem DNA repeats beside|"
                         r"each recognize a different insertion site|built-in tracrRNA|"
                         r"third variable nucleotide|overlapping half-sites"),

    # --- the reading machinery itself is substituted or supplied in trans ------
    ("decoder-swapped", r"supply their own 16S|own tRNA|initiator tRNA|"
                        r"may import an algal methyltransferase|"
                        r"help .{0,30}ribosomes? (?:to )?translate|translate across frameshift|"
                        r"obtain its selenocysteine insertion hairpin|"
                        r"mistranslating tRNAs|extra synthetases|"
                        r"divergent aspartyl-tRNA synthetase|second isoleucine anticodon|"
                        r"anticodon-like loops|genes that their bacterial hosts translate"),

    # --- the product is not fixed by the stored record ------------------------
    ("record-underdetermines", r"edit(?:s|ing|ed)?\b|recode their mitochondrial RNA|trans-?splic|"
                               r"religate|assembl\w+ (?:mRNA|receptor|codons|coding)|"
                               r"from overlapping guide RNA templates|rather than from genes|"
                               r"yield in-frame mRNAs|bypass|frameshift|self-splic|"
                               r"splice themselves|splicing to build|circulariz|"
                               r"catalyzes their own splicing|"
                               r"donate a spliced leader|spliced leader|lack the inserted nucleotides|"
                               r"removes?\b.{0,20}introns|remove hairpin-forming introns|"
                               r"third spliceosome|lower its minimum intron length|"
                               r"deaminat|A-to-G|C-to-T|U to G|cytidine to uridine|G-to-C|T-to-G|"
                               r"incomplete genes"),

    # --- the stored record is itself rewritten in the body --------------------
    ("record-rewritten", r"somatic|excis\w+|programmed DNA deletion|lose heterozygosity|"
                         r"diversify a protein by copying|recopying|rewrite entire peptide cores|"
                         r"copying dozens of stored templates|shuffle|preassembled|"
                         r"rebuild incomplete|replacement of their 3|copy many host mRNAs|"
                         r"reverse transcrib|retrocopy|retrotranspos|copies? .{0,20}piRNAs|"
                         r"inherited as DNA changes|heritable (?:A-to-G|mutations|combinations)|"
                         r"ordered differently in haploid|assemble gene cassette arrays"),

    # --- a channel of defence or surveillance, lost or gained ------------------
    ("channel-lost", r"may have lost|may lack|that humans lack|lost together|"
                     r"without POLE1|without the chaperonin|lacking the signal recognition|"
                     r"replace primase|instead of DnaE|instead of building it|"
                     r"may have independently lost"),

    ("channel-new", r"nuclease|restriction enzyme|restriction-?like|defen[cs]e|anti-?phage|"
                    r"CRISPR|Cas\d|TnpB|Fanzor|transposase|inflammasome|gasdermin|"
                    r"immunity-related|Z-DNA|toxin|terminase|injection system|"
                    r"recombinase|integrase|ribozyme|telomere resolvase"),

    # --- the whole is spread over many separate records -----------------------
    ("distributed-whole", r"hundreds of small extrachromosomal|hundreds of circular segments|"
                          r"split into hundreds|RNA genome tenfold larger|single-gene RNAs|"
                          r"stack in tandem|swarm|extrachromosomal DNA|"
                          r"two protein halves|naturally split|split intein|split nucleosome|"
                          r"assemble from two protein halves|travel together on mobile elements"),

    # --- the standard annotation puts the thing in the wrong class ------------
    ("annotation-miscut", r"largely overlooked|may belong to|catalogs mostly omit|"
                          r"noncoding RNA .{0,30}may encode|may also (?:brominate|modify|contain|splice)|"
                          r"known for its role in|distant homologs? of|"
                          r"may be a miniature|may instead|may actually|"
                          r"may be related to|may descend from|relatives of|"
                          r"may form a family|of unknown function may|"
                          r"may have acquired|may branch between|may derive from|"
                          r"may also contain the fold|head-targeting signals|"
                          r"homologs? of archaeal|homolog of p52|evolved independently"),
]


# Buckets grouped by which part of the record-to-product chain they touch.
FAMILY = {
    "word-length": "the code itself",
    "readout-map": "the code itself",
    "alphabet-extended": "the code itself",
    "record-geometry": "the code itself",
    "recognition-code": "the code itself",
    "decoder-swapped": "the code itself",
    "record-underdetermines": "record does not fix the product",
    "record-rewritten": "record does not fix the product",
    "channel-new": "channels",
    "channel-lost": "channels",
    "distributed-whole": "whole spread over many records",
    "annotation-miscut": "the standard cut mislabels",
    "other": "other",
}


def classify(entry: dict) -> str:
    """Bucket an entry: the title states the claim, so it is matched first.

    A summary also carries background and controls ("...regulatory DNA
    methylation [1]. Eukaryotes nevertheless..."), which matched rules on prose
    that is not the conjecture. So the title is tried against every rule before
    the summary is consulted at all.
    """
    for blob in (entry.get("title", ""), entry.get("summary", "")):
        for name, pat in RULES:
            if re.search(pat, blob, re.I):
                return name
    return "other"


def load() -> list[dict]:
    path = STATE / "entries.jsonl"
    if not path.exists():
        print(f"no {path}; run ingest.py first", file=sys.stderr)
        sys.exit(1)
    return [json.loads(l) for l in path.open()]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="compare with codings.tsv")
    ap.add_argument("--sample", type=int, default=0, help="print every Nth-ish entry to hand-code")
    args = ap.parse_args()
    entries = sorted(load(), key=lambda e: e["id"])
    for e in entries:
        e["bucket"] = classify(e)

    if args.sample:
        step = max(1, len(entries) // args.sample)
        print("id\tbucket\ttitle")
        for e in entries[::step][: args.sample]:
            print(f"{e['id']}\t{e['bucket']}\t{e['title']}")
        return 0

    if args.check:
        path = HERE / "codings.tsv"
        if not path.exists():
            print(f"no {path}", file=sys.stderr)
            return 1
        hand = {}
        with path.open() as f:
            lines = [l for l in f if not l.startswith("#")]
            for row in csv.DictReader(lines, delimiter="\t"):
                if row.get("id", "").strip().isdigit():
                    hand[int(row["id"])] = row["bucket"].strip()
        by_id = {e["id"]: e for e in entries}
        agree, rows = 0, []
        for eid, want in sorted(hand.items()):
            got = by_id[eid]["bucket"] if eid in by_id else "MISSING"
            if got == want:
                agree += 1
            else:
                rows.append((eid, want, got, by_id[eid]["title"][:60] if eid in by_id else ""))
        n = len(hand)
        print(f"hand-coded: {n}   agree: {agree} ({100*agree//max(n,1)}%)")
        if rows:
            print("\ndisagreements (id, hand, rules, title):")
            for r in rows:
                print(f"  {r[0]:4d}  {r[1]:24s} {r[2]:24s} {r[3]}")
        return 0

    print("id\tbucket\ttitle")
    for e in entries:
        print(f"{e['id']}\t{e['bucket']}\t{e['title']}")
    n = len(entries)
    print("\ncounts:", file=sys.stderr)
    for name, k in Counter(e["bucket"] for e in entries).most_common():
        print(f"  {k:4d}  {100*k//n:3d}%  {name}", file=sys.stderr)
    print("\nfamilies:", file=sys.stderr)
    fams = Counter(FAMILY[e["bucket"]] for e in entries)
    for name, k in fams.most_common():
        print(f"  {k:4d}  {100*k//n:3d}%  {name}", file=sys.stderr)
    coded = n - fams["other"]
    print(f"\n  {coded}/{n} ({100*coded//n}%) outside 'other'", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
