#!/usr/bin/env python3
"""Mechanical checks on this repository's figures and the LaTeX that uses them.

PaperDraw (github.com/xzx34/PaperDraw, Apache-2.0) is a harness that has agents draw
a paper's figures and a person pick among them. Its `STANDARDS.md` describes itself
as "defaults, distilled from many rounds in which one author judged pictures by eye",
and it states no numeric threshold at all. The ideas worth taking from it are its
*list of things worth checking* -- fonts, width against the real column, the figure
seen on its page, the figure referenced where it is meant to be -- and this file
takes them, with thresholds, as something a script decides rather than an eye.

That split matters here. Every figure under `guides/*/figures` is produced by a
`make_figures.py` from quantities computed out of the Lean modules, so what a figure
*shows* is already checked by construction. What is not checked is whether the file
is usable in a paper: a figure with an unembedded font, a raster image hidden inside
a vector PDF, a width that matches no column, or no reference from any source file.

Checks, each of which fails loudly rather than warns:

* every font a figure PDF names has an embedded program (or is Type 3, whose glyphs
  are inline by construction, which is reported since some venues refuse it);
* a PDF figure carries no raster image XObject unless `--allow-raster` names it;
* the smallest *label* in a figure -- the smallest size that shows an unbroken
  run of at least `--min-run` glyphs, which skips the one- and two-character
  subscripts mathtext sets well below their label's size -- reaches the page at
  `--min-font-pt` points, after the scaling LaTeX applies to fit the figure into
  the width it is placed at. `--from-tex` reads that width out of the document --
  its measured `\\columnwidth` times the factor the figure's own
  `\\includegraphics` asks for -- and `--place-pt` gives it by hand;
* every `\\includegraphics` in a `.tex` resolves to a file that exists;
* every figure file in a `figures/` directory is referenced by some `.tex` or `.md`;
* a PDF figure has a PNG companion and the reverse, which is this repository's
  convention, and the PNG is at least `--min-dpi` dots per inch;
* every figure script's local imports resolve to a file in the tree, so a figure
  can actually be rebuilt rather than only existing;
* with `--width-pt`, a figure's page width is within `--width-tol` points of one of
  the given widths, which are the real `\\columnwidth` and `\\textwidth` of the
  document it goes in (`onpage.py --measure` prints them).

    python3 tools/figures/figcheck.py guides
    python3 tools/figures/figcheck.py guides/blackholes \
        --from-tex guides/blackholes/blackholes.tex guides/blackholes/horizons_part2.tex
    python3 tools/figures/figcheck.py --list guides          # inventory, no verdict

PDFs are read by scanning their bytes, with each Flate-compressed stream inflated
so the text-setting operators can be read too. That is enough for the ones
matplotlib writes: they carry no compressed *object* streams, and if one ever does,
the scan says so instead of passing it silently. No dependencies beyond the
standard library.
"""
from __future__ import annotations

import argparse
import re
import struct
import sys
import zlib
from pathlib import Path

FIG_EXT = (".pdf", ".png", ".svg", ".eps", ".jpg", ".jpeg")
INCLUDE = re.compile(r"\\includegraphics\s*(?:\[[^\]]*\])?\s*\{([^}]*)\}")
GRAPHICSPATH = re.compile(r"\\graphicspath\s*\{((?:\s*\{[^}]*\}\s*)+)\}")
WIDTH_HINT = re.compile(r"width\s*=\s*([0-9.]*)\s*\\(columnwidth|textwidth|linewidth)")
SET_FONT = re.compile(rb"/F\d+\s+([\d.]+)\s+Tf")
SHOW_TEXT = re.compile(
    rb"/F\d+\s+([\d.]+)\s+Tf"
    rb"|\[((?:[^\]\\]|\\.)*)\]\s*TJ"
    rb"|\(((?:[^)\\]|\\.)*)\)\s*Tj"
    rb"|<([0-9A-Fa-f\s]*)>\s*Tj")
HEX_RUN = re.compile(rb"<([0-9A-Fa-f\s]*)>")
STR_RUN = re.compile(rb"\(((?:[^)\\]|\\.)*)\)")
LOCAL_IMPORT = re.compile(r"^\s*from\s+([A-Za-z_][\w]*)\s+import\b", re.M)
THIRD_PARTY = {
    "matplotlib", "numpy", "scipy", "PIL", "pandas", "mpl_toolkits", "pathlib",
    "typing", "dataclasses", "collections", "itertools", "functools", "math",
    "os", "sys", "json", "csv", "argparse", "subprocess", "tempfile", "shutil",
    "textwrap", "warnings", "random", "time", "datetime", "__future__", "io",
    "abc", "enum", "copy", "glob", "re", "string", "hashlib", "struct", "zlib",
}


# ----------------------------------------------------------------- PDF reading

class PdfFacts:
    def __init__(self, path: Path):
        self.path = path
        data = path.read_bytes()
        self.size = len(data)
        self.object_streams = data.count(b"/ObjStm")
        self.base_fonts = sorted(set(m.decode("latin-1") for m in
                                    re.findall(rb"/BaseFont\s*/([#\w+.-]+)", data)))
        self.embedded = (data.count(b"/FontFile") - data.count(b"/FontFile2")
                         - data.count(b"/FontFile3"))
        self.embedded += data.count(b"/FontFile2") + data.count(b"/FontFile3")
        self.type3 = data.count(b"/Type3")
        self.images = len(re.findall(rb"/Subtype\s*/Image", data))
        box = re.search(rb"/MediaBox\s*\[\s*([-\d.]+)\s+([-\d.]+)\s+([-\d.]+)\s+"
                        rb"([-\d.]+)\s*\]", data)
        if box:
            x0, y0, x1, y1 = (float(v) for v in box.groups())
            self.width_pt, self.height_pt = x1 - x0, y1 - y0
        else:
            self.width_pt = self.height_pt = None
        self.pages = max(len(re.findall(rb"/Type\s*/Page[^s]", data)), 1)
        self.runs_per_size = _runs_per_size(data)
        self.glyphs_per_size = {size: sum(runs)
                                for size, runs in self.runs_per_size.items()}
        self.longest_run = {size: max(runs)
                            for size, runs in self.runs_per_size.items()}
        self.font_sizes = sorted(self.runs_per_size)

    def smallest_text(self, min_run: int) -> float | None:
        """The smallest size that shows a run of at least `min_run` glyphs."""
        carrying = [s for s, longest in self.longest_run.items()
                    if longest >= min_run]
        return min(carrying) if carrying else None
        self.producer = ""
        prod = re.search(rb"/Producer\s*\(([^)]*)\)", data)
        if prod:
            self.producer = prod.group(1).decode("latin-1")


def _content_streams(data: bytes):
    """Each content stream, inflated when it is deflated."""
    for m in re.finditer(rb"stream\r?\n", data):
        start = m.end()
        end = data.find(b"endstream", start)
        if end < 0:
            continue
        chunk = data[start:end]
        try:
            yield zlib.decompress(chunk)
        except zlib.error:
            yield chunk


def _runs_per_size(data: bytes) -> dict[float, list[int]]:
    """The length of each run of glyphs shown, grouped by the size it is set at.

    A size alone says too little. mathtext sets a subscript at about seven tenths
    of its label's size and a nested one smaller still, so the *smallest* size in
    a figure is almost always a subscript, while the axis and tick labels sit
    several points above it. Nor is the total enough: a figure with fifteen
    subscripts shows thirty glyphs at the subscript size.

    What separates them is the longest run. A subscript is one to three
    characters; a label, a legend entry or an annotation produces a longer piece
    somewhere, even though matplotlib splits text into kerned pieces and so
    understates run length. Every size below 6 pt in this repository's figures
    turned out to consist of nothing but two-glyph runs.

    A size here is in the figure's own points, which is what the text measures
    only when the figure is placed at its natural width.
    """
    runs: dict[float, list[int]] = {}
    for body in _content_streams(data):
        size = None
        for tok in SHOW_TEXT.finditer(body):
            if tok.group(1) is not None:
                size = float(tok.group(1))
                continue
            if size is None:
                continue
            if tok.group(2) is not None:                      # [ ... ] TJ
                n = sum(len(piece) for piece in STR_RUN.findall(tok.group(2)))
                n += sum(len(h.replace(b" ", b"")) // 4
                         for h in HEX_RUN.findall(tok.group(2)))
            elif tok.group(3) is not None:                    # ( ... ) Tj
                n = len(tok.group(3))
            else:                                             # < ... > Tj
                n = len(tok.group(4).replace(b" ", b"")) // 4
            runs.setdefault(size, []).append(n)
    return runs


def png_facts(path: Path) -> dict:
    """Pixel size and dots per inch of a PNG, from IHDR and pHYs."""
    data = path.read_bytes()
    out: dict = {"width": None, "height": None, "dpi": None, "size": len(data)}
    if data[:8] != b"\x89PNG\r\n\x1a\n":
        return out
    pos = 8
    while pos + 8 <= len(data):
        length, kind = struct.unpack(">I4s", data[pos:pos + 8])
        body = data[pos + 8:pos + 8 + length]
        if kind == b"IHDR" and length >= 8:
            out["width"], out["height"] = struct.unpack(">II", body[:8])
        elif kind == b"pHYs" and length >= 9:
            ppux, ppuy, unit = struct.unpack(">IIB", body[:9])
            if unit == 1:
                out["dpi"] = round(ppux * 0.0254, 1)
        elif kind == b"IDAT":
            break
        pos += 12 + length
    return out


# -------------------------------------------------------------------- checking

def figure_files(root: Path, frames: bool = False) -> list[Path]:
    """Figure files: anything of a figure type under a `figures/` directory.

    Animation frames live under `figures/anim/` and are stills of a movie, not
    displays for a paper, so the paper rules do not apply to them; `frames` keeps
    them for the inventory.
    """
    out = []
    for p in root.rglob("*"):
        if p.suffix.lower() not in FIG_EXT or ".lake" in p.parts:
            continue
        if "figures" not in p.parts:
            continue
        if not frames and ("anim" in p.parts or "_frame_" in p.name):
            continue
        out.append(p)
    return sorted(out)


def source_files(root: Path) -> list[Path]:
    return sorted(p for p in root.rglob("*")
                  if p.suffix in (".tex", ".md") and ".lake" not in p.parts)


def placement_widths(docs: list[Path]) -> dict[str, dict]:
    """For each figure a document includes, how wide it is on the page.

    The numbers come from the document itself: `onpage.measure` compiles the real
    preamble to learn what `\\columnwidth` and `\\textwidth` are, and the factor
    comes from the `\\includegraphics` option that names one of them -- a bare
    `width=\\textwidth` being a factor of one. Each entry carries `place`, the width
    the figure is scaled to, which is None when the option sets no width and the
    figure therefore goes in at its natural size, and `block`, the width of the
    text block it has to fit into.
    """
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import onpage

    out: dict[str, dict] = {}
    for doc in docs:
        dims = onpage.measure(doc, None)
        body = doc.read_text(errors="replace")
        for m in re.finditer(r"\\includegraphics\s*(?:\[([^\]]*)\])?\s*\{([^}]*)\}",
                             body):
            opts, target = m.group(1) or "", m.group(2).strip()
            if "#" in target or "\\" in target:
                continue
            hint = WIDTH_HINT.search(opts)
            place = None
            if hint:
                key = "textwidth" if hint.group(2) == "textwidth" else "columnwidth"
                place = float(hint.group(1) or 1.0) * dims[key]
            entry = out.setdefault(Path(target).stem,
                                   {"place": None, "block": dims["textwidth"]})
            if place is not None:
                entry["place"] = max(entry["place"] or 0.0, place)
    return out


def check(root: Path, args) -> list[str]:
    faults: list[str] = []
    figs = figure_files(root)
    srcs = source_files(root)
    allow_raster = {Path(p).name for p in (args.allow_raster or [])}
    placed: dict[str, dict] = {}
    if args.from_tex is not None:
        docs = [Path(d) for d in args.from_tex]
        if not docs:
            docs = [t for t in srcs if t.suffix == ".tex"
                    and "\\documentclass" in t.read_text(errors="replace")]
        placed = placement_widths(docs)

    # ---- every \includegraphics resolves, honouring \graphicspath
    referenced: set[str] = set()
    for tex in (p for p in srcs if p.suffix == ".tex"):
        body = tex.read_text(errors="replace")
        roots = [tex.parent]
        for group in GRAPHICSPATH.findall(body):
            for piece in re.findall(r"\{([^}]*)\}", group):
                roots.append(tex.parent / piece.strip())
        for target in INCLUDE.findall(body):
            stem = target.strip()
            if "#" in stem or "\\" in stem:
                continue        # a macro parameter, not a file name
            referenced.add(Path(stem).name)
            referenced.add(Path(stem).stem)
            found = False
            for base in (r / stem for r in roots):
                if base.suffix:
                    found = found or base.exists()
                else:
                    found = found or any(base.with_suffix(e).exists()
                                         for e in (".pdf", ".png", ".jpg", ".eps"))
            if not found:
                faults.append(f"{tex}: \\includegraphics{{{stem}}} resolves to nothing")

    # ---- markdown references too, so a figure used only in a README counts as used
    for md in (p for p in srcs if p.suffix == ".md"):
        body = md.read_text(errors="replace")
        for name in re.findall(r"[\w./-]+\.(?:pdf|png|svg|eps|jpg|jpeg)", body):
            referenced.add(Path(name).name)

    # ---- every figure script's local imports exist in the tree
    repo = Path(__file__).resolve().parents[2]
    for script in sorted(root.rglob("make*figures*.py")):
        body = script.read_text(errors="replace")
        for name in set(LOCAL_IMPORT.findall(body)):
            if name in THIRD_PARTY or name.startswith("_"):
                continue
            if any(True for _ in repo.rglob(f"{name}.py")):
                continue
            faults.append(f"{script}: imports `{name}`, and no {name}.py is in the "
                          "tree, so the script cannot run and its figures cannot be "
                          "rebuilt")

    for fig in figs:
        rel = fig.relative_to(root) if root in fig.parents or root == fig.parent else fig
        # A companion counts as referenced when its partner is: LaTeX cites the
        # stem and picks the PDF, while a README links the PNG.
        names = {fig.name, fig.stem}
        for ext in (".pdf", ".png"):
            names.add(fig.with_suffix(ext).name)
        if not (names & referenced):
            faults.append(f"{fig}: no .tex or .md refers to it")

        if fig.suffix.lower() == ".pdf":
            f = PdfFacts(fig)
            if f.object_streams:
                faults.append(f"{fig}: carries compressed object streams; this scan "
                              "cannot vouch for its fonts")
            if f.base_fonts and f.embedded < len(f.base_fonts) and not f.type3:
                faults.append(f"{fig}: names {len(f.base_fonts)} fonts but embeds "
                              f"{f.embedded} font programs ({', '.join(f.base_fonts)})")
            if f.type3 and not args.allow_type3:
                faults.append(f"{fig}: uses Type 3 fonts, which some venues refuse; "
                              "set matplotlib's pdf.fonttype to 42, or pass "
                              "--allow-type3")
            if f.images and fig.name not in allow_raster:
                faults.append(f"{fig}: has {f.images} raster image(s) inside a vector "
                              "figure; pass --allow-raster if that is deliberate")
            if f.pages > 1:
                faults.append(f"{fig}: has {f.pages} pages; a figure is one page")
            if args.width_pt and f.width_pt is not None:
                if not any(abs(f.width_pt - w) <= args.width_tol
                           for w in args.width_pt):
                    wanted = ", ".join(f"{w:.1f}" for w in args.width_pt)
                    faults.append(f"{fig}: {f.width_pt:.1f} pt wide, which is not "
                                  f"within {args.width_tol:.0f} pt of any of {wanted}")
            entry = placed.get(fig.stem)
            place = entry["place"] if entry else args.place_pt
            if (entry and entry["place"] is None and f.width_pt
                    and f.width_pt > entry["block"] + args.width_tol):
                faults.append(
                    f"{fig}: included with no width option, so it goes on the page "
                    f"at its natural {f.width_pt:.1f} pt, wider than the "
                    f"{entry['block']:.1f} pt text block it has to fit into")
            if place is None and args.width_pt and len(args.width_pt) == 1:
                place = args.width_pt[0]
            drawn = f.smallest_text(args.min_run)
            if place and f.width_pt and drawn is not None:
                scale = place / f.width_pt
                smallest = drawn * scale
                if smallest < args.min_font_pt:
                    n = f.longest_run[drawn]
                    faults.append(
                        f"{fig}: drawn {f.width_pt:.1f} pt wide and placed at "
                        f"{place:.1f} pt, a scale of {scale:.2f}, so its smallest "
                        f"label (a run of {n} glyphs at {drawn:.2f} pt as drawn) "
                        f"reaches the page at {smallest:.2f} pt, below "
                        f"{args.min_font_pt:.1f}")
            png = fig.with_suffix(".png")
            if not png.exists():
                faults.append(f"{fig}: no PNG companion")

        if fig.suffix.lower() == ".png":
            pdf = fig.with_suffix(".pdf")
            info = png_facts(fig)
            if not pdf.exists() and fig.parent.name == "figures":
                faults.append(f"{fig}: no PDF companion")
            if info["dpi"] is not None and info["dpi"] < args.min_dpi:
                faults.append(f"{fig}: {info['dpi']:.0f} dpi, below {args.min_dpi}")
    return faults


def inventory(root: Path) -> None:
    figs = figure_files(root, frames=True)
    print(f"{'file':<58} {'kind':>5} {'w pt':>7} {'h pt':>7} {'fonts':>6} "
          f"{'emb':>4} {'img':>4} {'dpi':>6} {'minpt':>6}")
    for fig in figs:
        rel = str(fig)
        if len(rel) > 57:
            rel = "..." + rel[-54:]
        if fig.suffix.lower() == ".pdf":
            f = PdfFacts(fig)
            print(f"{rel:<58} {'pdf':>5} {f.width_pt or 0:>7.1f} "
                  f"{f.height_pt or 0:>7.1f} {len(f.base_fonts):>6} {f.embedded:>4} "
                  f"{f.images:>4} {'':>6} "
                  f"{f.smallest_text(4) or 0:>6.2f}")
        elif fig.suffix.lower() == ".png":
            i = png_facts(fig)
            dpi = f"{i['dpi']:.0f}" if i["dpi"] else "-"
            print(f"{rel:<58} {'png':>5} {'':>7} {'':>7} {'':>6} {'':>4} {'':>4} "
                  f"{dpi:>6}")
        else:
            print(f"{rel:<58} {fig.suffix.lstrip('.'):>5}")
    print(f"\n{len(figs)} figure files")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("root", nargs="?", default="guides",
                    help="directory to walk; figures are files under a figures/ dir")
    ap.add_argument("--width-pt", nargs="*", type=float, default=None,
                    help="acceptable figure widths in points, normally the "
                         "document's columnwidth and textwidth")
    ap.add_argument("--width-tol", type=float, default=6.0)
    ap.add_argument("--place-pt", type=float, default=None,
                    help="width in points at which these figures are placed on the "
                         "page; with it, the smallest text in each figure is "
                         "checked at the size it reaches the page")
    ap.add_argument("--from-tex", nargs="*", default=None, metavar="DOC.tex",
                    help="take each figure's placement width from these documents, "
                         "or from every document under the root when given no "
                         "names: "
                         "their real columnwidth and textwidth, measured by "
                         "compiling the preamble, times the factor its own "
                         "\\includegraphics asks for. Needs tectonic")
    ap.add_argument("--min-font-pt", type=float, default=6.0,
                    help="smallest text a figure may show on the page (default 6)")
    ap.add_argument("--min-run", type=int, default=4,
                    help="how long an unbroken run of glyphs a size must show "
                         "before it counts as a label rather than as a mathtext "
                         "subscript (default 4)")
    ap.add_argument("--min-dpi", type=float, default=300.0)
    ap.add_argument("--allow-type3", action="store_true")
    ap.add_argument("--allow-raster", nargs="*", default=None,
                    help="file names that may contain a raster image")
    ap.add_argument("--list", action="store_true", help="print an inventory and stop")
    args = ap.parse_args()
    root = Path(args.root)
    if not root.is_dir():
        print(f"not a directory: {root}", file=sys.stderr)
        return 2
    if args.list:
        inventory(root)
        return 0
    faults = check(root, args)
    if not faults:
        print(f"OK: {len(figure_files(root))} figure files under {root} pass")
        return 0
    for f in faults:
        print(f)
    print(f"\n{len(faults)} fault(s)")
    return 1


if __name__ == "__main__":
    sys.exit(main())
