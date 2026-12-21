"""Tests for tools/folding.

Mostly the parts that run on plain Python: alignment parsing, the gap filters, the
local three-site test, and the join of structures to published rates. The fitting of
the sequence model needs numpy and is not exercised here; its own correctness check is
the tool's `--control` mode, which reruns the whole pipeline on data drawn from the
fitted model. The few tests of the rate fits are skipped where numpy or scipy is
missing.
"""
import contextlib
import csv
from importlib.util import find_spec
import io
from pathlib import Path
import random
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS = REPO_ROOT / "tools" / "folding"

STOCKHOLM = """# STOCKHOLM 1.0
#=GF ID   Test_family
#=GS seq1/1-6  AC  P00001

seq1/1-6            ACDE
seq2/1-6            A-DE
seq3/1-6            ACDQ
#=GC seq_cons       ACDE

seq1/1-6            FG
seq2/1-6            FG
seq3/1-6            -G
//
"""


class ParsingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import triplet_order
        finally:
            sys.path.pop(0)
        cls.to = triplet_order

    def write(self, text: str) -> str:
        d = tempfile.mkdtemp()
        p = Path(d) / "aln.sto"
        p.write_text(text)
        return str(p)

    def test_parse_joins_wrapped_blocks_and_skips_annotation(self):
        names, seqs = self.to.parse_stockholm(self.write(STOCKHOLM))
        self.assertEqual(names, ["seq1/1-6", "seq2/1-6", "seq3/1-6"])
        self.assertEqual(seqs, ["ACDEFG", "A-DEFG", "ACDQ-G"])

    def test_gap_column_filter(self):
        _, seqs = self.to.parse_stockholm(self.write(STOCKHOLM))
        # Columns 1 and 4 carry one gap in three sequences, which is a third.
        self.assertEqual(self.to.keep_columns(seqs, 0.2), [0, 2, 3, 5])
        self.assertEqual(self.to.keep_columns(seqs, 0.5), [0, 1, 2, 3, 4, 5])

    def test_consensus_is_the_commonest_non_gap_residue(self):
        _, seqs = self.to.parse_stockholm(self.write(STOCKHOLM))
        cols = self.to.keep_columns(seqs, 0.5)
        self.assertEqual("".join(self.to.consensus(seqs, cols)), "ACDEFG")


class InteractionInformationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import triplet_order
        finally:
            sys.path.pop(0)
        cls.to = triplet_order

    def test_independent_table_has_none(self):
        p = {(a, b, c): 0.125 for a in (0, 1) for b in (0, 1) for c in (0, 1)}
        self.assertLess(abs(self.to.interaction_information(p)), 1e-9)

    def test_product_of_unequal_marginals_has_none(self):
        pa, pb, pc = 0.3, 0.7, 0.2
        p = {}
        for a in (0, 1):
            for b in (0, 1):
                for c in (0, 1):
                    p[(a, b, c)] = ((pa if a else 1 - pa) * (pb if b else 1 - pb)
                                    * (pc if c else 1 - pc))
        self.assertLess(abs(self.to.interaction_information(p)), 1e-8)

    def test_parity_table_is_exactly_one_bit(self):
        """Even parity on three bits: every pair margin is uniform, so the pairwise
        model is the uniform distribution on eight states and the gap is one bit.
        This is the witness `CellBio.Folding.ContactOrder` is built on."""
        p = {(a, b, c): (0.25 if (a + b + c) % 2 == 0 else 0.0)
             for a in (0, 1) for b in (0, 1) for c in (0, 1)}
        self.assertAlmostEqual(self.to.interaction_information(p), 1.0, places=6)

    def test_pairwise_only_dependence_has_none(self):
        """A table whose only structure is one pair carries no three-site term."""
        p = {}
        for a in (0, 1):
            for b in (0, 1):
                for c in (0, 1):
                    pair = 0.4 if a == b else 0.1
                    p[(a, b, c)] = pair * (0.5)
        self.assertLess(abs(self.to.interaction_information(p)), 1e-8)


class StructureTests(unittest.TestCase):
    """The plain-Python half of tools/folding/triplet_structure.py: structure
    parsing, the column-to-residue alignment, contacts and the permutation test."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import triplet_structure
        finally:
            sys.path.pop(0)
        cls.ts = triplet_structure

    def tiny_pdb(self) -> str:
        """Three alanines in a line, 4 and 12 angstroms apart, plus a glycine with
        no C-beta and a water that must be ignored."""
        lines = [
            "ATOM      1  CA  ALA A   1       0.000   0.000   0.000  1.00  0.00           C",
            "ATOM      2  CB  ALA A   1       0.000   0.000   0.000  1.00  0.00           C",
            "ATOM      3  CA  ALA A   7       4.000   0.000   0.000  1.00  0.00           C",
            "ATOM      4  CB  ALA A   7       4.000   0.000   0.000  1.00  0.00           C",
            "ATOM      5  CA  ALA A  13      16.000   0.000   0.000  1.00  0.00           C",
            "ATOM      6  CB  ALA A  13      16.000   0.000   0.000  1.00  0.00           C",
            "ATOM      7  CA  GLY A  19      18.000   0.000   0.000  1.00  0.00           C",
            "HETATM    8  O   HOH A 101       1.000   1.000   1.000  1.00  0.00           O",
            "END",
        ]
        d = tempfile.mkdtemp()
        q = Path(d) / "tiny.pdb"
        q.write_text("\n".join(lines) + "\n")
        return str(q)

    def test_parses_one_chain_and_falls_back_to_c_alpha(self):
        chain, res = self.ts.parse_structure(Path(self.tiny_pdb()), None)
        self.assertEqual(chain, "A")
        self.assertEqual([r[0] for r in res], [1, 7, 13, 19])
        self.assertEqual("".join(r[1] for r in res), "AAAG")
        # The glycine has no C-beta, so its C-alpha stands in.
        self.assertEqual(res[3][2], (18.0, 0.0, 0.0))

    def test_contacts_respect_the_cutoff_and_the_separation(self):
        _, res = self.ts.parse_structure(Path(self.tiny_pdb()), None)
        cm = self.ts.contact_map(res, 8.0, 5)
        self.assertIn((0, 1), cm)      # 4 angstroms, 6 residues apart
        self.assertNotIn((0, 2), cm)   # 16 angstroms
        self.assertIn((2, 3), cm)      # 2 angstroms, 6 apart
        # A separation of 7 drops the pairs that are only 6 residues apart.
        self.assertEqual(self.ts.contact_map(res, 8.0, 7), set())

    def test_profile_alignment_recovers_an_identity_mapping(self):
        seqs = ["ACDEFGHIKL"] * 10
        prof = self.ts.column_profile(seqs, list(range(10)))
        mapping = self.ts.align_profile(prof, "ACDEFGHIKL")
        self.assertEqual(mapping, list(range(10)))

    def test_profile_alignment_absorbs_an_insertion(self):
        seqs = ["ACDEFGHIKL"] * 10
        prof = self.ts.column_profile(seqs, list(range(10)))
        mapping = self.ts.align_profile(prof, "ACDEFPPGHIKL")
        self.assertEqual(mapping[:5], [0, 1, 2, 3, 4])
        self.assertEqual(mapping[5:], [7, 8, 9, 10, 11])

    def test_enrichment_reports_the_base_rate_and_a_permutation_p(self):
        import random
        rng = random.Random(1)
        # Perfect association: the twenty highest scores are exactly the flagged.
        flagged = [True] * 20 + [False] * 180
        scores = [100.0 - i for i in range(200)]
        hit, base, p = self.ts.enrichment(flagged, scores, 20, 2000, rng)
        self.assertEqual(hit, 1.0)
        self.assertAlmostEqual(base, 0.1)
        self.assertLess(p, 0.01)
        # No association: flags spread evenly through the ranking.
        flagged2 = [i % 10 == 0 for i in range(200)]
        hit2, base2, p2 = self.ts.enrichment(flagged2, scores, 20, 2000, rng)
        self.assertAlmostEqual(hit2, 0.1)
        self.assertAlmostEqual(base2, 0.1)
        self.assertGreater(p2, 0.2)


def tool(name: str):
    """Import one of the scripts in tools/folding."""
    sys.path.insert(0, str(TOOLS))
    try:
        return __import__(name)
    finally:
        sys.path.pop(0)


def published(chain, rate, temperature=25, ph=7, folding="Two"):
    """A row of the rates table, with invented values. `chain` is "1ABC A"."""
    pdb_id, letter = chain.split()
    return {"PDB Id": pdb_id, "Chain": letter, "Name": f"PROTEIN {chain}",
            "Protein Length": 100, "Structural Class": "A", "Folding Type": folding,
            "Contact Order": 12.5, "ln kf": rate, "Temperature": temperature, "pH": ph}


def tables(rates, measured=None):
    """Write a rates table and a table of structures. By default there is a structure
    row for every row of the rates table, which is what a chain listed twice gave."""
    if measured is None:
        measured = [(row["PDB Id"], row["Chain"], 2.5) for row in rates]
    folder = Path(tempfile.mkdtemp())
    with (folder / "rates.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rates[0]))
        writer.writeheader()
        writer.writerows(rates)
    with (folder / "ranks.csv").open("w", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(["pdb", "chain", "residues", "lro", "align_mean"])
        writer.writerows((pdb_id, chain, 100, lro, 40.0) for pdb_id, chain, lro in measured)
    return folder / "ranks.csv", folder / "rates.csv"


class RateJoinTests(unittest.TestCase):
    """What tools/folding/compare.py does where the rates table is not clear about a
    chain, and what one side of a hold-out split may contain."""

    def join(self, rates, measured=None):
        """The chains that got a rate, with it, and what was printed."""
        said = io.StringIO()
        with contextlib.redirect_stdout(said):
            rows = tool("compare").load(*tables(rates, measured))
        return [(row["pdb"], row["ln_kf"]) for row in rows], said.getvalue()

    def test_a_chain_with_two_rates_is_left_out_and_named(self):
        """The case in the published table: one chain, once multi-state and once
        two-state. The later row used to replace the earlier, for both structure rows."""
        twice = [published("1AAA A", 8.5, 22.5, folding="Multi"),
                 published("1AAA A", 8.0, 20)]
        for order in (twice, twice[::-1]):
            rows, said = self.join(order + [published("2BBB A", 3.0)])
            self.assertEqual(rows, [("2BBBA", 3.0)])
            self.assertIn("1AAA A", said)
            self.assertIn("Multi at ln kf 8.5", said)
            self.assertIn("Two at ln kf 8.0", said)

    def test_one_measurement_under_two_chains_counts_for_neither(self):
        rows, said = self.join([published("1AAA A", 2.7, 20), published("2BBB A", 3.0),
                                published("3CCC A", "2.70", "20.0")])
        self.assertEqual(rows, [("2BBBA", 3.0)])
        self.assertIn("1AAA A and 3CCC A", said)

    def test_the_same_rate_under_other_conditions_is_kept(self):
        rows, said = self.join([published("1AAA A", 7.33, ph=7),
                                published("2BBB A", 7.33, ph=5)])
        self.assertEqual(rows, [("1AAAA", 7.33), ("2BBBA", 7.33)])
        self.assertEqual(said, "")

    def test_a_structure_listed_twice_is_one_row(self):
        rows, _ = self.join([published("1AAA A", 4.0)],
                            [("1AAA", "A", 2.5), ("1AAA", "A", 2.5)])
        self.assertEqual(rows, [("1AAAA", 4.0)])

    def test_a_structure_with_two_measurements_is_left_out_and_named(self):
        rows, said = self.join([published("1AAA A", 4.0), published("2BBB A", 3.0)],
                               [("1AAA", "A", 2.5), ("1AAA", "A", 1.5),
                                ("2BBB", "A", 2.0)])
        self.assertEqual(rows, [("2BBBA", 3.0)])
        self.assertIn("1AAA A", said)

    def test_a_split_never_divides_a_protein(self):
        """Names repeat as they do in the table: homologues, and a chain given twice."""
        split = tool("compare").split
        proteins = ["a", "b", "c", "b", "d", "e", "f", "e", "g", "e", "h", "i"]
        rng = random.Random(1)
        for _ in range(500):
            order = rng.sample(range(9), 9)
            test, train = split(proteins, order, 4)
            self.assertEqual(sorted(test + train), list(range(12)))
            self.assertFalse({proteins[i] for i in test} & {proteins[i] for i in train})
            self.assertGreaterEqual(len(test), 4)

    def test_the_committed_measurements_have_one_row_per_chain(self):
        with (REPO_ROOT / "docs/data/folding_depth.csv").open(newline="") as handle:
            chains = [(row["pdb"], row["chain"]) for row in csv.DictReader(handle)]
        self.assertEqual(len(chains), len(set(chains)))


@unittest.skipUnless(find_spec("numpy") and find_spec("scipy"), "needs numpy and scipy")
class RateFitTests(unittest.TestCase):
    """The fits in tools/folding/compare.py and pricedecomp.py, on made-up rows."""

    def test_a_chain_is_not_predicted_from_its_own_copy(self):
        """Every chain sits at zero but one, which is given twice and far away. With a
        copy on each side of a split the far one is predicted exactly, R^2 near 1."""
        rows = [{"pdb": f"c{i}", "protein": f"c{i}", "lro": 0.0,
                 "ln_kf": 0.1 * (-1) ** i} for i in range(28)]
        rows += [{"pdb": "far", "protein": "far", "lro": 1.0, "ln_kf": 100.0}] * 2
        mean, _, _ = tool("compare").holdout(rows, ["lro"], 200, 1 / 3, 1)
        self.assertLess(mean, 0.0)

    def test_a_held_out_class_is_predicted_from_the_other_classes_alone(self):
        """Classes A and B follow one line. Everything a fit must not touch when A is
        held out sits far off it: no class label, a class too small to use, and a
        class-B copy of a protein in A."""
        compare = tool("compare")

        def row(name, sclass, lro, rate):
            return {"pdb": name, "protein": name, "sclass": sclass, "lro": lro,
                    "ln_kf": rate}
        rows = [row(f"{c}{i}", c, float(i), 3.0 - 2.0 * i) for c in "AB" for i in range(12)]
        rows += [row(f"none{i}", "", 1.0, 900.0) for i in range(12)]
        rows += [row(f"small{i}", "A/B", 1.0, -900.0) for i in range(3)]
        rows += [row("A0", "B", 5.0, 900.0)]
        self.assertEqual(compare.classes(rows), ["A", "B"])
        (truth, predicted), = compare.class_holdout(rows, ["lro"], ["A"])
        self.assertEqual(len(truth), 12)
        self.assertAlmostEqual(compare.r_squared(truth, predicted), 1.0, places=9)

    def test_the_price_script_uses_the_same_join(self):
        """It used to have its own, with the same fault."""
        ranks, rates = tables([published("1AAA A", 8.5, 22.5, folding="Multi"),
                               published("1AAA A", 8.0, 20), published("2BBB A", 3.0)])
        compliances = ranks.with_name("compliances.txt")
        compliances.write_text("1AAA,A,100,1.0 2.0\n2BBB,A,100,1.0 3.0\n")
        with contextlib.redirect_stdout(io.StringIO()):
            rows = tool("pricedecomp").load(ranks, rates, compliances)
        self.assertEqual(len(rows), 1)


if __name__ == "__main__":
    unittest.main()
