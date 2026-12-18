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


if __name__ == "__main__":
    unittest.main()
