"""Tests for tools/conjectures/{ingest,classify,analyze}.py.

Everything runs offline against a small synthetic cache, so the catalogue is
never fetched here.
"""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS = REPO_ROOT / "tools" / "conjectures"

PAGE = """<!doctype html><html><head><title>x</title></head><body class="site">
<noscript><p class="plain">Parts of this site need JavaScript.</p></noscript>
<div class="shell"><main id="view"><article class="plain">
<h1>{title}</h1>
{outcome}
<h2>Significance if true</h2><p>Why it would matter.</p>
<h2>Summary</h2><p>{summary}</p>
<h2>Supporting evidence</h2>
<h3>First layer claim.</h3>
<p>Observation one.</p>
<p>Limitations. An adduct could mimic it.</p>
<p>Data Soil metaproteomes; GTDB release 232</p>
<p>Inputs PRIDE spectra.</p>
<p>Method A custom program matched spectra.</p>
<h3>Second layer claim.</h3>
<p>Observation two from RNA-seq transcripts.</p>
<p>Limitations. Could be post-translational.</p>
<p>Data Soil RNA projects</p>
<h2>Potential follow-ups</h2>
<h3>Does the tRNA lack a modification?</h3><p>Maybe.</p>
<h2>Data</h2><h3>Soil metaproteomes</h3><h3>GTDB release 232</h3>
</article></main></div></body></html>"""

INDEX = """<main id="view"><nav class="plain">
<p><a href="/genome-gazing/4"><span>Some soil bacteria may read the glutamate codon GAA as a 23rd amino acid</span></a></p>
<p><a href="/genome-gazing/31"><span>A family of phage nucleases may use short RNA guides to cut DNA at 8-bp sites</span></a></p>
<p><a href="/genome-gazing/30"><span>Mitochondria of two marine protists may encode most prolines with four-base codons</span></a></p>
</nav></main>"""

ENTRIES = {
    4: ("Some soil bacteria may read the glutamate codon GAA as a 23rd amino acid", "", "Mass spectra show a heavier residue."),
    31: ("Experimentally supported: A family of phage nucleases may use short RNA guides to cut DNA at 8-bp sites",
         "<h2>Outcome</h2><p>Experimentally supported\nTested by Anthropic, October 2026</p>",
         "A nuclease family beside repeat arrays."),
    30: ("Mitochondria of two marine protists may encode most prolines with four-base codons", "",
         "Frameshifts cluster at UCU and UCC, read as a single codon."),
}


class ConjecturesToolsTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.state = Path(self.tmp.name)
        raw = self.state / "raw"
        raw.mkdir()
        (raw / "index.html").write_text(INDEX)
        for eid, (title, outcome, summary) in ENTRIES.items():
            (raw / f"{eid}.html").write_text(PAGE.format(title=title, outcome=outcome, summary=summary))
        self.env = dict(os.environ, CONJECTURES_STATE=str(self.state))

    def entries(self):
        with (self.state / "entries.jsonl").open() as f:
            return {e["id"]: e for e in (json.loads(l) for l in f)}

    def run_tool(self, name, *args):
        proc = subprocess.run([sys.executable, str(TOOLS / name), *args],
                              capture_output=True, text=True, env=self.env)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return proc

    def test_ingest_parses_offline_without_network(self):
        self.run_tool("ingest.py", "--offline")
        entries = self.entries()
        self.assertEqual(set(entries), {4, 30, 31})

        e = entries[4]
        self.assertEqual(e["title"], "Some soil bacteria may read the glutamate codon GAA as a 23rd amino acid")
        self.assertEqual(e["url"], "https://conjectures.claude.com/genome-gazing/4")
        self.assertEqual(len(e["evidence"]), 2)
        self.assertEqual(e["evidence"][0]["claim"], "First layer claim.")
        self.assertEqual(e["evidence"][0]["text"], "Observation one.")
        self.assertIn("adduct", e["evidence"][0]["limitations"])
        self.assertIn("GTDB release 232", e["evidence"][0]["data"])
        self.assertIn("PRIDE", e["evidence"][0]["inputs"])
        self.assertIn("custom program", e["evidence"][0]["method"])
        self.assertEqual(e["followups"], ["Does the tRNA lack a modification?"])
        self.assertEqual(e["data_sources"], ["Soil metaproteomes", "GTDB release 232"])
        # The JavaScript notice sits outside <main> and must not reach the text.
        self.assertNotIn("JavaScript", json.dumps(e))

    def test_ingest_splits_status_prefix_from_title(self):
        self.run_tool("ingest.py", "--offline")
        entries = self.entries()
        self.assertEqual(entries[31]["status"], "Experimentally supported")
        self.assertTrue(entries[31]["title"].startswith("A family of phage nucleases"))
        self.assertIn("Tested by Anthropic", entries[31]["outcome"])
        self.assertEqual(entries[4]["status"], "")

    def test_analyze_counts_layers_and_modalities(self):
        self.run_tool("ingest.py", "--offline")
        out = self.run_tool("analyze.py").stdout
        self.assertIn("entries: 3", out)
        rows = (self.state / "features.tsv").read_text().splitlines()
        header = rows[0].split("\t")
        self.assertEqual(rows[0].count("\t"), rows[1].count("\t"),
                         "a field holding a newline would break the row")
        by_id = {r.split("\t")[0]: dict(zip(header, r.split("\t"))) for r in rows[1:]}
        self.assertEqual(by_id["4"]["layers"], "2")
        self.assertEqual(by_id["4"]["limited"], "2")
        self.assertIn("protein", by_id["4"]["mods"])
        self.assertIn("rna", by_id["4"]["mods"])

    def test_classify_buckets_by_title_not_background(self):
        self.run_tool("ingest.py", "--offline")
        out = self.run_tool("classify.py").stdout
        got = {line.split("\t")[0]: line.split("\t")[1]
               for line in out.splitlines()[1:] if "\t" in line}
        self.assertEqual(got["4"], "readout-map")
        self.assertEqual(got["30"], "word-length")
        self.assertEqual(got["31"], "channel-new")

    def test_hand_coding_agreement_is_reported(self):
        self.run_tool("ingest.py", "--offline")
        out = self.run_tool("classify.py", "--check").stdout
        self.assertIn("hand-coded:", out)

    def test_checked_in_codings_agree_with_the_rules(self):
        """The repository's own sample must stay at the agreement the docs quote."""
        coded = [l for l in (TOOLS / "codings.tsv").read_text().splitlines()
                 if l and not l.startswith("#")]
        self.assertEqual(coded[0].split("\t"), ["id", "bucket", "note"])
        self.assertGreaterEqual(len(coded) - 1, 30)
        sys.path.insert(0, str(TOOLS))
        try:
            import classify
        finally:
            sys.path.pop(0)
        for row in coded[1:]:
            bucket = row.split("\t")[1]
            self.assertIn(bucket, classify.FAMILY, f"{bucket} is not a known bucket")


STANDARD_NCBIEAA = ("FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTT"
                    "NNKKSSRRVVVVAAAADDEEGGGG")
FAKE_GC = """Genetic-code-table ::= {{
 {{
  name "Standard" ,
  id 1 ,
  ncbieaa  "{std}",
  sncbieaa "---M------------------------------MM----"
 }},
 {{
  name "Toy" ,
  id 99 ,
  ncbieaa  "{toy}",
  sncbieaa "----------------------------------------"
 }}
}}
"""


class CodeFrontierTests(unittest.TestCase):
    """The fibre-capacity computation, offline and on a synthetic table file."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import code_frontier
        finally:
            sys.path.pop(0)
        cls.cf = code_frontier

    def write_fake(self, root: Path) -> None:
        toy = STANDARD_NCBIEAA.replace("L", "F", 1)
        (root / "gc.prt").write_text(FAKE_GC.format(std=STANDARD_NCBIEAA, toy=toy))

    def test_parses_tables_and_codon_order(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            self.write_fake(root)
            old = self.cf.STATE
            self.cf.STATE = root
            try:
                tables = self.cf.load_tables(offline=True)
            finally:
                self.cf.STATE = old
        self.assertEqual(sorted(tables), [1, 99])
        name, code = tables[1]
        self.assertEqual(name, "Standard")
        self.assertEqual(len(code), 64)
        # gc.prt lists codons with base 1 slowest over TCAG, so the first
        # letter is TTT and the last is GGG.
        self.assertEqual(code["TTT"], "F")
        self.assertEqual(code["GGG"], "G")
        self.assertEqual(code["ATG"], "M")
        self.assertEqual(code["TGA"], "*")

    def test_components_of_a_known_set(self):
        comps = self.cf.components(["TCT", "TCC", "AGT", "AGC"])
        self.assertEqual(sorted(comps), [["AGC", "AGT"], ["TCC", "TCT"]])
        self.assertEqual(len(self.cf.components(["TCT", "TCC", "TCA", "TCG"])), 1)

    def test_standard_code_capacity(self):
        order = [a + b + c for a in self.cf.BASES for b in self.cf.BASES
                 for c in self.cf.BASES]
        code = dict(zip(order, STANDARD_NCBIEAA))
        a = self.cf.analyse(code)
        self.assertEqual(a["sense"], 61)
        self.assertEqual(len(a["fibres"]), 20)
        self.assertEqual(a["total_silent"], 67)
        # Serine is the only synonymous class that one base change cannot
        # traverse, so the code's cost-free capacity is exactly one bit.
        self.assertEqual(list(a["disconnected"]), ["S"])
        self.assertEqual(a["free_bits"], 1.0)
        self.assertEqual({len(c) for c in a["comps"]["S"]}, {2, 4})

    def test_frontier_is_monotone_and_starts_free(self):
        order = [a + b + c for a in self.cf.BASES for b in self.cf.BASES
                 for c in self.cf.BASES]
        a = self.cf.analyse(dict(zip(order, STANDARD_NCBIEAA)))
        f = self.cf.pareto(a["frontier"])
        self.assertEqual(f(0.0), 67)
        self.assertEqual(f(1.0), 67)   # the free bit costs nothing
        self.assertEqual(f(2.0), 66)   # the second bit costs one silent step
        prev = 68
        for bits in [0, 1, 2, 4, 8, 16, 24]:
            cur = f(float(bits))
            self.assertLessEqual(cur, prev)
            prev = cur


class FibreSignalTests(unittest.TestCase):
    """The clustering statistic, on synthetic coding sequence with a known answer."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import fibre_signal
        finally:
            sys.path.pop(0)
        cls.fs = fibre_signal

    def test_rejects_sequences_that_are_not_clean_coding(self):
        ok = "ATG" + "TCT" * 40 + "TAA"
        self.assertIsNotNone(self.fs.codons(ok))
        self.assertIsNone(self.fs.codons(ok[:-1]))            # not a multiple of three
        self.assertIsNone(self.fs.codons("ATG" + "TCT" * 40))  # no stop
        self.assertIsNone(self.fs.codons("ATG" + "TAA" * 40 + "TAA"))  # internal stop
        self.assertIsNone(self.fs.codons("ATGNNN" + "TCT" * 40 + "TAA"))
        self.assertIsNone(self.fs.codons("ATGTCTTAA"))        # too short

    def test_lag_correlation_sees_blocks_and_alternation(self):
        blocked = [[0] * 20 + [1] * 20]
        r, n = self.fs.lag_corr(blocked)
        self.assertEqual(n, 39)
        self.assertGreater(r, 0.9)
        alternating = [[i % 2 for i in range(40)]]
        self.assertLess(self.fs.lag_corr(alternating)[0], -0.9)

    def test_min_gap_drops_neighbouring_residues(self):
        # Two sites one residue apart and two sites far apart.
        tracks = [[0, 1, 0, 1]]
        where = [[0, 1, 50, 51]]
        self.assertEqual(self.fs.lag_corr(tracks, 1, where, 1)[1], 3)
        self.assertEqual(self.fs.lag_corr(tracks, 1, where, 3)[1], 1)

    def test_classes_cover_the_free_bit_and_its_paid_siblings(self):
        free = [k for k, (_m, cost) in self.fs.CLASSES.items() if cost == 0]
        self.assertEqual(free, ["S block AGY|UCN", "S block, Y only"])
        for name in ("S within AGY", "S within UCN"):
            self.assertEqual(self.fs.CLASSES[name][1], 1)
        # Every class is a genuine one-bit choice inside one synonymy class.
        for name, (m, _cost) in self.fs.CLASSES.items():
            self.assertEqual(set(m.values()), {0, 1}, name)

    def test_end_to_end_on_a_planted_signal(self):
        """A gene whose serine block choice is blocked, not alternating, must show
        positive excess against the within-gene shuffle."""
        import random
        body = ("AGC" + "GCT") * 30 + ("TCT" + "GCT") * 30
        fasta = ">g1 planted\n" + "ATG" + body + "TAA" + "\n"
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "planted.fna"
            path.write_text(fasta * 5)
            tracks, where, kept, total = self.fs.collect(str(path))
        self.assertEqual((kept, total), (5, 5))
        tr = tracks["S block AGY|UCN"]
        self.assertEqual(len(tr), 5)
        r = self.fs.lag_corr(tr)[0]
        rng = random.Random(3)
        null = [self.fs.lag_corr(self.fs.shuffled(tr, rng))[0] for _ in range(50)]
        self.assertGreater(r - sum(null) / len(null), 0.5)


if __name__ == "__main__":
    unittest.main()
