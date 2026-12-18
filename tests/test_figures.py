"""Tests for tools/figures/figcheck.py and tools/figures/onpage.py.

The PDF and PNG readers are given files built here byte by byte, so the tests say
what the readers do rather than what one matplotlib version happens to emit. The
parts that need `tectonic` -- measuring a document's real column, putting a figure
on its page -- are not exercised: a test suite that has to compile LaTeX is not one
anybody runs, and `onpage.py --measure` prints its numbers for a person to check.
What is covered here is everything that decides a verdict from bytes already on
disk: fonts, raster images, page width, the sizes at which text is set, dots per
inch, `\\graphicspath` resolution, the PDF/PNG companion rule, and the arithmetic
that turns a drawn width and a placement width into the size text reaches the page.
"""
from pathlib import Path
import argparse
import struct
import sys
import tempfile
import unittest
import zlib

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS = REPO_ROOT / "tools" / "figures"


def build_pdf(width: float = 400.0, height: float = 300.0, *, fonts: int = 1,
              embed: bool = True, type3: bool = False, images: int = 0,
              font_sizes: tuple[float, ...] = (9.0,), compress: bool = True,
              pages: int = 1, glyphs: int = 40) -> bytes:
    """A file with the markers the scan looks for, not a readable document.

    An entry of `font_sizes` is a size, or a `(size, glyph count)` pair when the
    run length matters -- a mathtext subscript shows two or three characters where
    a tick label shows dozens.

    `figcheck` decides from the markers a PDF writer leaves -- `/BaseFont`,
    `/FontFile`, `/Subtype /Image`, `/MediaBox`, and the `Tf` operators inside the
    content stream -- so a file carrying just those markers is the right subject.
    """
    body = [b"%PDF-1.4\n"]
    body.append(f"/MediaBox [0 0 {width} {height}]\n".encode())
    for i in range(pages):
        body.append(b"/Type /Page\n")
    for i in range(fonts):
        kind = b"/Type3" if type3 else b"/Type1"
        body.append(b"/BaseFont /AAAAAA+DejaVuSans%d %s\n" % (i, kind))
        if embed:
            body.append(b"/FontFile3 42 0 R\n")
    for i in range(images):
        body.append(b"/Subtype /Image\n")
    runs = [(f, glyphs) if isinstance(f, (int, float)) else f for f in font_sizes]
    stream = b" ".join(b"/F0 %.2f Tf (%s) Tj" % (size, b"x" * n)
                       for size, n in runs)
    if compress:
        stream = zlib.compress(stream)
    body.append(b"stream\n" + stream + b"\nendstream\n")
    body.append(b"/Producer (test)\n%%EOF\n")
    return b"".join(body)


def build_png(width: int = 100, height: int = 80, dpi: float | None = 300.0) -> bytes:
    def chunk(kind: bytes, payload: bytes) -> bytes:
        return (struct.pack(">I", len(payload)) + kind + payload
                + struct.pack(">I", zlib.crc32(kind + payload)))

    out = [b"\x89PNG\r\n\x1a\n",
           chunk(b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 6, 0, 0, 0))]
    if dpi is not None:
        ppu = int(round(dpi / 0.0254))
        out.append(chunk(b"pHYs", struct.pack(">IIB", ppu, ppu, 1)))
    out.append(chunk(b"IDAT", zlib.compress(b"\x00" * (width * height * 4 + height))))
    out.append(chunk(b"IEND", b""))
    return b"".join(out)


def args(**over) -> argparse.Namespace:
    base = dict(width_pt=None, width_tol=6.0, min_dpi=300.0, allow_type3=False,
                allow_raster=None, place_pt=None, min_font_pt=6.0, from_tex=None,
                min_run=4)
    base.update(over)
    return argparse.Namespace(**base)


class ReaderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import figcheck
        finally:
            sys.path.pop(0)
        cls.fc = figcheck

    def write(self, name: str, data: bytes) -> Path:
        d = Path(tempfile.mkdtemp())
        p = d / name
        p.write_bytes(data)
        return p

    def test_media_box_gives_the_drawn_width(self):
        f = self.fc.PdfFacts(self.write("a.pdf", build_pdf(612.5, 300.25)))
        self.assertAlmostEqual(f.width_pt, 612.5)
        self.assertAlmostEqual(f.height_pt, 300.25)

    def test_font_sizes_come_out_of_a_compressed_stream(self):
        f = self.fc.PdfFacts(self.write(
            "a.pdf", build_pdf(font_sizes=(4.83, 9.0, 11.5), compress=True)))
        self.assertEqual(f.font_sizes, [4.83, 9.0, 11.5])
        self.assertEqual(f.glyphs_per_size[9.0], 40)
        self.assertEqual(f.longest_run[9.0], 40)

    def test_font_sizes_come_out_of_a_plain_stream_too(self):
        f = self.fc.PdfFacts(self.write(
            "a.pdf", build_pdf(font_sizes=(7.25,), compress=False)))
        self.assertEqual(f.font_sizes, [7.25])

    def test_a_stream_that_is_not_deflate_is_passed_over_not_fatal(self):
        raw = build_pdf(compress=False)
        raw = raw.replace(b"stream\n", b"stream\n\xff\xfe\x00garbage ", 1)
        f = self.fc.PdfFacts(self.write("a.pdf", raw))
        self.assertEqual(f.font_sizes, [9.0])

    def test_embedded_and_unembedded_fonts_are_told_apart(self):
        good = self.fc.PdfFacts(self.write("a.pdf", build_pdf(fonts=2, embed=True)))
        self.assertEqual(len(good.base_fonts), 2)
        self.assertGreaterEqual(good.embedded, 2)
        bad = self.fc.PdfFacts(self.write("b.pdf", build_pdf(fonts=2, embed=False)))
        self.assertEqual(bad.embedded, 0)

    def test_png_dpi_and_pixel_size(self):
        info = self.fc.png_facts(self.write("a.png", build_png(120, 90, dpi=300)))
        self.assertEqual((info["width"], info["height"]), (120, 90))
        self.assertAlmostEqual(info["dpi"], 300.0, places=0)

    def test_png_without_phys_reports_no_dpi(self):
        info = self.fc.png_facts(self.write("a.png", build_png(dpi=None)))
        self.assertIsNone(info["dpi"])

    def test_a_file_that_is_not_a_png_reports_nothing_rather_than_raising(self):
        info = self.fc.png_facts(self.write("a.png", b"not a png at all"))
        self.assertEqual(info["width"], None)


class CheckTests(unittest.TestCase):
    """The verdicts, on a tree laid out like a guide."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import figcheck
        finally:
            sys.path.pop(0)
        cls.fc = figcheck

    def tree(self, tex: str, figures: dict[str, bytes],
             subdir: str = "figures") -> Path:
        root = Path(tempfile.mkdtemp()) / "guide"
        (root / subdir).mkdir(parents=True)
        (root / "doc.tex").write_text(tex)
        for name, data in figures.items():
            (root / subdir / name).write_bytes(data)
        return root

    def faults(self, root: Path, **over) -> list[str]:
        return self.fc.check(root, args(**over))

    def test_a_clean_pair_passes(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=300)})
        self.assertEqual(self.faults(root), [])

    def test_graphicspath_is_honoured(self):
        root = self.tree(
            "\\documentclass{article}\\graphicspath{{figures/}}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{fig1}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=300)})
        self.assertEqual(self.faults(root), [])

    def test_an_include_that_resolves_to_nothing_is_a_fault(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/missing.pdf}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=300)})
        self.assertEqual(len([f for f in self.faults(root)
                              if "resolves to nothing" in f]), 1)

    def test_a_macro_parameter_is_not_read_as_a_file_name(self):
        root = self.tree(
            "\\documentclass{article}"
            "\\newcommand{\\fig}[1]{\\includegraphics{figures/#1}}"
            "\\begin{document}\\includegraphics[width=\\textwidth]{figures/fig1.pdf}"
            "\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=300)})
        self.assertEqual(self.faults(root), [])

    def test_a_png_counts_as_referenced_when_its_pdf_partner_is(self):
        """LaTeX cites the stem and takes the PDF; the PNG is for the README."""
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=300)})
        self.assertEqual([f for f in self.faults(root) if "refers to it" in f], [])

    def test_a_figure_nothing_refers_to_is_a_fault(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=300),
             "orphan.pdf": build_pdf(), "orphan.png": build_png(dpi=300)})
        self.assertEqual(len([f for f in self.faults(root) if "refers to it" in f]), 2)

    def test_type3_is_reported_unless_allowed(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(type3=True), "fig1.png": build_png(dpi=300)})
        self.assertEqual(len([f for f in self.faults(root) if "Type 3" in f]), 1)
        self.assertEqual([f for f in self.faults(root, allow_type3=True)
                          if "Type 3" in f], [])

    def test_a_raster_image_is_reported_unless_the_file_is_named(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(images=2), "fig1.png": build_png(dpi=300)})
        self.assertEqual(len([f for f in self.faults(root) if "raster" in f]), 1)
        self.assertEqual([f for f in self.faults(root, allow_raster=["fig1.pdf"])
                          if "raster" in f], [])

    def test_a_png_below_the_dpi_floor_is_a_fault(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=220)})
        self.assertEqual(len([f for f in self.faults(root) if "dpi" in f]), 1)
        self.assertEqual([f for f in self.faults(root, min_dpi=200.0)
                          if "dpi" in f], [])

    def test_a_missing_companion_is_a_fault_both_ways(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}"
            "\\includegraphics[width=\\textwidth]{figures/fig2.png}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig2.png": build_png(dpi=300)})
        got = self.faults(root)
        self.assertIn("fig1.pdf: no PNG companion", "\n".join(got))
        self.assertIn("fig2.png: no PDF companion", "\n".join(got))

    def test_width_outside_the_tolerance_is_a_fault(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(width=400.0), "fig1.png": build_png(dpi=300)})
        self.assertEqual([f for f in self.faults(root, width_pt=[246.0, 402.0])
                          if "not within" in f], [])
        self.assertEqual(len([f for f in self.faults(root, width_pt=[246.0, 510.0])
                              if "not within" in f]), 1)

    def test_text_is_judged_at_the_size_it_reaches_the_page(self):
        """A figure drawn twice too wide halves every label in it."""
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(width=960.0, font_sizes=(9.0,)),
             "fig1.png": build_png(dpi=300)})
        got = [f for f in self.faults(root, place_pt=480.0) if "reaches the page" in f]
        self.assertEqual(len(got), 1)
        self.assertIn("4.50 pt", got[0])
        # At its natural width the same text is fine.
        self.assertEqual([f for f in self.faults(root, place_pt=960.0)
                          if "reaches the page" in f], [])

    def test_a_mathtext_subscript_is_not_mistaken_for_a_label(self):
        """Short runs well below the label size are subscripts, not small text."""
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(width=480.0,
                                   font_sizes=[(9.0, 200)] + [(5.25, 2)] * 20),
             "fig1.png": build_png(dpi=300)})
        facts = self.fc.PdfFacts(root / "figures" / "fig1.pdf")
        self.assertEqual(facts.font_sizes, [5.25, 9.0])
        # Forty glyphs at 5.25 pt, but never more than two in a row.
        self.assertEqual(facts.glyphs_per_size[5.25], 40)
        self.assertEqual(facts.longest_run[5.25], 2)
        self.assertEqual(facts.smallest_text(4), 9.0)
        self.assertEqual([f for f in self.faults(root, place_pt=480.0)
                          if "reaches the page" in f], [])

    def test_a_label_at_a_small_size_is_still_judged(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(width=480.0,
                                   font_sizes=((5.25, 18), (9.0, 200))),
             "fig1.png": build_png(dpi=300)})
        got = [f for f in self.faults(root, place_pt=480.0) if "reaches the page" in f]
        self.assertEqual(len(got), 1)
        self.assertIn("5.25 pt", got[0])

    def test_a_figure_with_no_text_is_not_judged_on_text(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(width=960.0, font_sizes=()),
             "fig1.png": build_png(dpi=300)})
        self.assertEqual([f for f in self.faults(root, place_pt=480.0)
                          if "reaches the page" in f], [])

    def test_animation_frames_are_left_out_of_the_paper_rules(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=300)})
        anim = root / "figures" / "anim"
        anim.mkdir()
        (anim / "infall_frame_001.png").write_bytes(build_png(dpi=72))
        self.assertEqual(self.faults(root), [])
        self.assertEqual(len(self.fc.figure_files(root)), 2)
        self.assertEqual(len(self.fc.figure_files(root, frames=True)), 3)

    def test_a_script_importing_a_module_that_is_not_in_the_tree_is_a_fault(self):
        root = self.tree(
            "\\documentclass{article}\\begin{document}"
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}\\end{document}",
            {"fig1.pdf": build_pdf(), "fig1.png": build_png(dpi=300)})
        (root / "make_figures.py").write_text(
            "from matplotlib import pyplot as plt\n"
            "from nowhere_at_all import apply_style\n")
        got = [f for f in self.faults(root) if "nowhere_at_all" in f]
        self.assertEqual(len(got), 1)
        self.assertIn("cannot run", got[0])


class PlacementTests(unittest.TestCase):
    """Reading each figure's placement width out of the document's own markup."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import figcheck
        finally:
            sys.path.pop(0)
        cls.fc = figcheck

    def widths(self, tex: str, dims: dict[str, float]) -> dict[str, dict]:
        """`placement_widths` with the compile stubbed: the arithmetic is the point."""
        import types
        doc = Path(tempfile.mkdtemp()) / "doc.tex"
        doc.write_text(tex)
        fake = types.SimpleNamespace(measure=lambda tex, pre: dims)
        saved = sys.modules.get("onpage")
        sys.modules["onpage"] = fake
        try:
            return self.fc.placement_widths([doc])
        finally:
            if saved is None:
                del sys.modules["onpage"]
            else:
                sys.modules["onpage"] = saved

    DIMS = {"textwidth": 480.0, "columnwidth": 240.0}

    def test_a_bare_textwidth_is_a_factor_of_one(self):
        got = self.widths(
            "\\includegraphics[width=\\textwidth]{figures/fig1.pdf}", self.DIMS)
        self.assertAlmostEqual(got["fig1"]["place"], 480.0)

    def test_a_factor_multiplies_the_measured_width(self):
        got = self.widths(
            "\\includegraphics[width=0.94\\textwidth]{figures/fig1.pdf}\n"
            "\\includegraphics[width=0.5\\columnwidth]{figures/fig2.pdf}", self.DIMS)
        self.assertAlmostEqual(got["fig1"]["place"], 451.2)
        self.assertAlmostEqual(got["fig2"]["place"], 120.0)

    def test_linewidth_is_taken_as_the_column(self):
        got = self.widths(
            "\\includegraphics[width=\\linewidth]{figures/fig1.pdf}", self.DIMS)
        self.assertAlmostEqual(got["fig1"]["place"], 240.0)

    def test_an_include_with_no_width_option_records_no_placement(self):
        got = self.widths("\\includegraphics{figures/fig1.pdf}", self.DIMS)
        self.assertIsNone(got["fig1"]["place"])
        self.assertAlmostEqual(got["fig1"]["block"], 480.0)

    def test_the_widest_placement_wins_when_a_figure_is_used_twice(self):
        got = self.widths(
            "\\includegraphics[width=0.4\\textwidth]{figures/fig1.pdf}\n"
            "\\includegraphics[width=0.9\\textwidth]{figures/fig1.pdf}", self.DIMS)
        self.assertAlmostEqual(got["fig1"]["place"], 432.0)


class OnPageTests(unittest.TestCase):
    """The parts of onpage.py that need no TeX."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(TOOLS))
        try:
            import onpage
        finally:
            sys.path.pop(0)
        cls.op = onpage

    def doc(self, text: str) -> Path:
        p = Path(tempfile.mkdtemp()) / "doc.tex"
        p.write_text(text)
        return p

    def test_the_preamble_is_everything_before_begin_document(self):
        pre = self.op.preamble_of(self.doc(
            "stray text\n\\documentclass[11pt]{article}\n"
            "\\usepackage{graphicx}\n\\begin{document}\nbody\n\\end{document}\n"))
        self.assertTrue(pre.startswith("\\documentclass[11pt]{article}"))
        self.assertIn("graphicx", pre)
        self.assertNotIn("body", pre)

    def test_a_file_with_no_documentclass_is_refused(self):
        with self.assertRaises(SystemExit):
            self.op.preamble_of(self.doc("\\begin{document}\\end{document}"))


if __name__ == "__main__":
    unittest.main()
