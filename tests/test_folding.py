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


if __name__ == "__main__":
    unittest.main()
