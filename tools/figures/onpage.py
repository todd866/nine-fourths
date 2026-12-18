#!/usr/bin/env python3
"""Measure a document's real column width, and see a figure on its page at that width.

Two jobs, both taken from PaperDraw (github.com/xzx34/PaperDraw, Apache-2.0). Its
`STANDARDS.md` says a display's width is "the width of one column or of both, as
measured with \\the\\columnwidth and \\the\\textwidth", and its `onpage.py` renders
"a picture on its page". Neither is hard; both are missing here, and without them a
figure's size is a guess made in `figsize=` and never checked against the document it
goes in. This repository's figures range from 508 to 867 points wide, which is what
guessing looks like.

    python3 tools/figures/onpage.py --measure guides/blackholes/blackholes.tex
    python3 tools/figures/onpage.py guides/blackholes/blackholes.tex \\
        guides/blackholes/figures/fig1_registration_freezing.pdf -o /tmp/onpage.pdf

`--measure` compiles a probe that loads the document's own preamble and prints
`\\textwidth`, `\\columnwidth`, `\\textheight` and the page size in points. Without
it, the figure is placed in a one-page document using that same preamble, at
`--width` (default: one column), with filler text above and below so the figure is
seen in a column of type rather than alone on white. The result is a PDF to look at.

The preamble is taken verbatim from the document's own source, between
`\\documentclass` and `\\begin{document}`, so the type, the geometry and the column
count are the real ones. A preamble that reads external files may need `--preamble`
to point at a trimmed copy instead.

Needs `tectonic` on the path. Nothing else; no Python dependencies.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PROBE = r"""
\begin{document}
\typeout{FIGCHECK textwidth=\the\textwidth}
\typeout{FIGCHECK columnwidth=\the\columnwidth}
\typeout{FIGCHECK textheight=\the\textheight}
\typeout{FIGCHECK paperwidth=\the\paperwidth}
\typeout{FIGCHECK paperheight=\the\paperheight}
\mbox{}
\end{document}
"""

FILLER = (
    "The paragraph below stands in for the body text, so that the display is seen "
    "in a column of type rather than alone on white. Its length is arbitrary and "
    "its content means nothing. "
)


def preamble_of(tex: Path) -> str:
    body = tex.read_text(errors="replace")
    start = body.find("\\documentclass")
    end = body.find("\\begin{document}")
    if start < 0 or end < 0 or end < start:
        raise SystemExit(f"{tex}: no \\documentclass ... \\begin{{document}} found")
    return body[start:end]


def run_tectonic(source: str, workdir: Path, name: str, extra: list[Path]) -> tuple[Path, str]:
    src = workdir / f"{name}.tex"
    src.write_text(source)
    for item in extra:
        target = workdir / item.name
        if not target.exists():
            shutil.copy2(item, target)
    proc = subprocess.run(
        ["tectonic", src.name, "--outdir", str(workdir), "--keep-logs",
         "--print", "--chatter", "minimal"],
        cwd=workdir, capture_output=True, text=True, timeout=900)
    log = proc.stdout + proc.stderr
    pdf = workdir / f"{name}.pdf"
    if not pdf.exists():
        tail = "\n".join(log.strip().splitlines()[-25:])
        raise SystemExit(f"tectonic failed:\n{tail}")
    return pdf, log


def measure(tex: Path, preamble: str | None) -> dict[str, float]:
    pre = preamble if preamble is not None else preamble_of(tex)
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        _, log = run_tectonic(pre + PROBE, work, "probe", [])
    out: dict[str, float] = {}
    for key, value in re.findall(r"FIGCHECK (\w+)=([\d.]+)pt", log):
        out[key] = float(value)
    if not out:
        raise SystemExit("the probe compiled but printed no measurements; the "
                         "preamble may redefine \\typeout or swallow the log")
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("tex", help="the document whose page the figure goes on")
    ap.add_argument("figure", nargs="?", help="a figure PDF or PNG to place")
    ap.add_argument("-o", "--out", default=None, help="where to write the page PDF")
    ap.add_argument("--measure", action="store_true",
                    help="print the document's widths in points and stop")
    ap.add_argument("--width", default=None,
                    help="figure width: a number of points, or `column` or `text`")
    ap.add_argument("--preamble", default=None,
                    help="a file to use as the preamble instead of the document's")
    ap.add_argument("--span", action="store_true",
                    help="place the figure across both columns (figure*)")
    args = ap.parse_args()

    if shutil.which("tectonic") is None:
        print("tectonic is not on the path; install it into ~/.local/bin "
              "(see docs/FIGURES.md)", file=sys.stderr)
        return 2
    tex = Path(args.tex)
    if not tex.exists():
        print(f"no such file: {tex}", file=sys.stderr)
        return 2
    pre = Path(args.preamble).read_text() if args.preamble else None

    sizes = measure(tex, pre)
    if args.measure or not args.figure:
        for key in ("paperwidth", "paperheight", "textwidth", "textheight",
                    "columnwidth"):
            if key in sizes:
                pt = sizes[key]
                print(f"  {key:<13} {pt:>8.2f} pt   {pt / 72.27:>6.3f} in   "
                      f"{pt * 25.4 / 72.27:>6.1f} mm")
        twocol = abs(sizes.get("columnwidth", 0) - sizes.get("textwidth", 0)) > 1
        print(f"\n  {'two columns' if twocol else 'one column'}; size a figure to "
              f"{sizes.get('columnwidth', 0):.1f} pt"
              + (f" or {sizes['textwidth']:.1f} pt across both" if twocol else ""))
        return 0

    fig = Path(args.figure)
    if not fig.exists():
        print(f"no such figure: {fig}", file=sys.stderr)
        return 2
    if args.width is None:
        width = r"\columnwidth"
    elif args.width in ("column", "text"):
        width = "\\columnwidth" if args.width == "column" else "\\textwidth"
    else:
        width = f"{float(args.width)}pt"

    env = "figure*" if args.span else "figure"
    pre_text = preamble_of(tex) if pre is None else pre
    if "graphicx" not in pre_text:
        pre_text += "\n\\usepackage{graphicx}\n"
    doc = pre_text + (
        "\\begin{document}\n"
        + FILLER * 6 + "\n\n"
        + f"\\begin{{{env}}}[tb]\n\\centering\n"
        + f"\\includegraphics[width={width}]{{{fig.name}}}\n"
        + "\\caption{Placed by tools/figures/onpage.py at "
        + width.replace("\\", "\\textbackslash ") + ". This caption is filler.}\n"
        + f"\\end{{{env}}}\n\n"
        + FILLER * 10 + "\n"
        + "\\end{document}\n")

    out = Path(args.out) if args.out else Path.cwd() / f"{fig.stem}-onpage.pdf"
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        pdf, _ = run_tectonic(doc, work, "onpage", [fig])
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(pdf, out)
    print(f"  wrote {out}")
    print(f"  figure is {fig.name} at {width}; the document's column is "
          f"{sizes.get('columnwidth', 0):.1f} pt and its text block "
          f"{sizes.get('textwidth', 0):.1f} pt")
    return 0


if __name__ == "__main__":
    sys.exit(main())
