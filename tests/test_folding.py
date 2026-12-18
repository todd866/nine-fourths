"""Tests for tools/folding/triplet_order.py.

Only the parts that run on plain Python are covered: alignment parsing, the gap
filters, and the local three-site test. The model fitting needs numpy and is not
exercised here; its own correctness check is the tool's `--control` mode, which
reruns the whole pipeline on data drawn from the fitted model.
"""
from pathlib import Path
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


if __name__ == "__main__":
    unittest.main()
