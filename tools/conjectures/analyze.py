#!/usr/bin/env python3
"""Mechanical features of the Claude Conjectures entries, for the coding schema.

Reads STATE/entries.jsonl (see ingest.py) and writes STATE/features.tsv plus a
summary to stdout. Everything here is counted from the entry's own structure, so
it is reproducible; the judgement columns of docs/CONJECTURES.md are coded
separately in tools/conjectures/codings.tsv.

Counted per entry:
  layers        number of "Supporting evidence" blocks
  limited       blocks carrying a "Limitations." paragraph
  sources       distinct named data sources
  modalities    distinct measurement modalities across all blocks (see MODALITY)
  spread        blocks whose data-source set differs from the first block's
  independent   layers whose source set is not a subset of another layer's

The conjunction claim this tests: an entry's evidence joins several modalities,
and each layer carries its own artifact explanation (its Limitations line), so no
single layer settles it. See docs/CONJECTURES.md.
"""
from __future__ import annotations

import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

STATE = Path(os.environ.get("CONJECTURES_STATE", Path.home() / ".local/state/conjectures"))

MODALITY = {
    "dna": r"\b(genome|metagenome|contig|assembl|DNA|GTDB|SRA|k-?mer|nucleotide|read[s]? |sequenc)",
    "rna": r"\b(RNA-?seq|transcriptom|mRNA|tRNA|transcript|expression|cDNA|RNA projects)",
    "protein": r"\b(proteom|mass spectr|spectra|peptide|PRIDE|MassIVE|Swiss-?Prot|Pfam|residue mass)",
    "structure": r"\b(structur|AlphaFold|fold|PDB|VIA-align|conformation|docking)",
    "phylogeny": r"\b(phylogen|ortholog|homolog|conserv|alignment across|tree|lineage|clade)",
    "statistics": r"\b(depleted|enrich|control mass|false discovery|expected under|Markov model|odds|chance)",
}

# Proposed ontology bucket, by keyword on title + summary. A proposal only: the
# hand coding in codings.tsv overrides it.
BUCKET = [
    ("code-refined", r"\b(codon|synonymous|genetic code|amino acid|recode|reassign|stop codon|read[s]? \w+ as)"),
    ("word-length", r"\b(four-base|quadruplet|five bases|8–16|two anticodon|exon[s]? shorter|1-?nt|frameshift)"),
    ("record-vs-whole", r"\b(no associated gene|without a gene|assembled from|guide RNA|editing|edited|religat|splic)"),
    ("channel-lost", r"\b(may have lost|lost both|lack|absence of|without the|no longer)"),
    ("channel-new", r"\b(nuclease|restriction|defen[cs]e|immun|CRISPR|toxin|anti-?phage|editor)"),
    ("hidden-context", r"\b(chaperon|host|heterolog|expressed in|folding|import)"),
    ("nesting", r"\b(swarm|array|repeat|tandem|nested|copies|minicircle|element)"),
]


def modalities(entry: dict) -> set[str]:
    blob = " ".join(
        [entry.get("summary", "")]
        + [b.get("claim", "") + " " + b.get("data", "") + " " + b.get("inputs", "") + " " + b.get("method", "")
           for b in entry.get("evidence", [])]
        + entry.get("data_sources", [])
    )
    return {k for k, pat in MODALITY.items() if re.search(pat, blob, re.I)}


def source_sets(entry: dict) -> list[frozenset]:
    out = []
    for b in entry.get("evidence", []):
        s = {x.strip() for x in re.split(r"[;,]", b.get("data", "")) if x.strip()}
        out.append(frozenset(s))
    return out


def independent_layers(sets: list[frozenset]) -> int:
    """Layers whose source set is contained in no other layer's."""
    n = 0
    for i, a in enumerate(sets):
        if not a:
            continue
        if not any(i != j and a < b for j, b in enumerate(sets)):
            n += 1
    return n


def bucket(entry: dict) -> str:
    blob = entry.get("title", "") + " " + entry.get("summary", "")
    hits = [name for name, pat in BUCKET if re.search(pat, blob, re.I)]
    return "|".join(hits) if hits else "unclassified"


def main() -> int:
    path = STATE / "entries.jsonl"
    if not path.exists():
        print(f"no {path}; run ingest.py first", file=sys.stderr)
        return 1
    entries = [json.loads(l) for l in path.open()]
    rows = []
    for e in entries:
        ss = source_sets(e)
        mods = modalities(e)
        first = ss[0] if ss else frozenset()
        rows.append({
            "id": e["id"],
            "layers": len(e.get("evidence", [])),
            "limited": sum(1 for b in e.get("evidence", []) if b.get("limitations")),
            "sources": len({x for s in ss for x in s}),
            "modalities": len(mods),
            "mods": ",".join(sorted(mods)),
            "spread": sum(1 for s in ss[1:] if s != first),
            "independent": independent_layers(ss),
            "followups": len(e.get("followups", [])),
            "status": e.get("status", ""),
            "outcome": " / ".join(e.get("outcome", "").split("\n")),
            "bucket": bucket(e),
            "title": e.get("title", ""),
        })
    cols = ["id", "layers", "limited", "sources", "modalities", "spread", "independent",
            "followups", "status", "outcome", "bucket", "mods", "title"]
    out = STATE / "features.tsv"
    with out.open("w") as f:
        f.write("\t".join(cols) + "\n")
        for r in rows:
            f.write("\t".join(re.sub(r"\s+", " ", str(r[c])) for c in cols) + "\n")

    n = len(rows)
    def frac(pred):
        k = sum(1 for r in rows if pred(r))
        return f"{k}/{n} ({100*k//max(n,1)}%)"
    print(f"entries: {n}  ->  {out}")
    print(f"layers >= 3:            {frac(lambda r: r['layers'] >= 3)}")
    print(f"layers >= 2:            {frac(lambda r: r['layers'] >= 2)}")
    print(f"every layer limited:    {frac(lambda r: r['layers'] and r['limited'] == r['layers'])}")
    print(f"modalities >= 2:        {frac(lambda r: r['modalities'] >= 2)}")
    print(f"modalities >= 3:        {frac(lambda r: r['modalities'] >= 3)}")
    print(f"independent layers >=2: {frac(lambda r: r['independent'] >= 2)}")
    print(f"has outcome line:       {frac(lambda r: r['outcome'])}")
    print(f"experimentally supported:{frac(lambda r: r['status'] == 'Experimentally supported')}")
    if rows:
        print("mean layers: %.2f   mean sources: %.2f   mean modalities: %.2f" % (
            sum(r["layers"] for r in rows) / n,
            sum(r["sources"] for r in rows) / n,
            sum(r["modalities"] for r in rows) / n))
    print("\nproposed buckets:")
    for name, k in Counter(b for r in rows for b in r["bucket"].split("|")).most_common():
        print(f"  {k:4d}  {name}")
    print("\nmodality combinations (top 10):")
    for name, k in Counter(r["mods"] for r in rows).most_common(10):
        print(f"  {k:4d}  {name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
