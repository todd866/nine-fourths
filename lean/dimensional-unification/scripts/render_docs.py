#!/usr/bin/env python3
"""Print docs/field_guide.html to PDF, and its figures to the PNG files that README.md shows.

Run it after editing the guide, so that the three stay in step. It needs Google Chrome or
Chromium, or the path of one in $CHROME.

  python3 scripts/render_docs.py
"""

from __future__ import annotations

import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

DOCS = pathlib.Path(__file__).resolve().parent.parent / "docs"
GUIDE = DOCS / "field_guide.html"
FIGURES = {1: "proof_chain", 3: "record_to_einstein", 4: "stratified_sphere_goldilocks", 5: "six_regime_scorecard"}
WIDTH = 720


def chrome() -> str:
    mac = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
    names = ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser")
    for path in (os.environ.get("CHROME"), mac if os.path.exists(mac) else None, *map(shutil.which, names)):
        if path:
            return path
    sys.exit("ERROR: no Chrome or Chromium found; set $CHROME to one")


def main() -> None:
    html = GUIDE.read_text(encoding="utf-8")
    style = re.search(r"<style>.*?</style>", html, re.DOTALL).group(0)
    figures = {
        int(re.search(r"Figure (\d+)\.", block).group(1)): block
        for block in re.findall(r'<div class="figure".*?</svg>\s*<div class="fig-cap">.*?</div>\s*</div>', html, re.DOTALL)
    }
    with tempfile.TemporaryDirectory() as tmp:
        base = [chrome(), "--headless=new", "--disable-gpu", "--no-first-run", f"--user-data-dir={tmp}/profile"]

        def run(*args: str) -> str:
            return subprocess.run([*base, *args], check=True, capture_output=True, text=True).stdout

        pdf = DOCS / "Dimensional_Unification_Field_Guide.pdf"
        run("--no-pdf-header-footer", f"--print-to-pdf={pdf}", GUIDE.as_uri())
        print(f"wrote {pdf.name}")
        for number, name in FIGURES.items():
            block = re.sub(r"<strong>Figure \d+\.</strong>\s*", "", figures[number])
            page = pathlib.Path(tmp) / f"{name}.html"
            page.write_text(
                f'<!DOCTYPE html><html lang="en"><meta charset="utf-8">{style}'
                f"<style>body{{width:{WIDTH}px;padding:4px}} .figure{{margin:0!important}}</style><body>{block}"
                "<script>document.title = Math.ceil(document.body.getBoundingClientRect().height)</script></body></html>",
                encoding="utf-8",
            )
            height = re.search(r"<title>(\d+)</title>", run("--dump-dom", page.as_uri())).group(1)
            run("--hide-scrollbars", "--force-device-scale-factor=2", f"--window-size={WIDTH},{height}",
                f"--screenshot={DOCS / 'figures' / name}.png", page.as_uri())
            print(f"wrote figures/{name}.png")


if __name__ == "__main__":
    main()
