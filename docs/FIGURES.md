# Figures

Every figure under `guides/*/figures/` is drawn by that guide's `make_figures.py`
from quantities computed out of the Lean modules, and each panel is tagged
`[Theorem]`, `[Standard physics]` or `[Reading]`. So what a figure *claims* is
checked by construction, and that is the hard half.

The easy half was not checked at all. A figure can be faithful and still be
unusable: a font nobody embedded, a raster image buried in a vector PDF, a PNG at
210 dots per inch, a file no document refers to, a script that cannot be rerun, or
— the one that turned out to matter most here — text that is legible in the file
and illegible on the page.

`tools/figures/figcheck.py` decides all of that from the bytes on disk.

    python3 tools/figures/figcheck.py guides --from-tex --allow-raster \
        fig7_anim_infall_stills.pdf fig8_anim_evap_stills.pdf \
        fig9_anim_conc_stills.pdf fig_separating_test.pdf \
        fig_zeitlin_snapshot.pdf fig4_clock_theorem.pdf

    python3 tools/figures/figcheck.py guides --list        # inventory, no verdict

Those six carry a raster image on purpose: three are montages of animation stills,
and three show a field snapshot or a filled matrix that is an image by nature.
Every other figure is vector throughout. `--from-tex` needs `tectonic`, because it
compiles each document's preamble to measure its column.

## What is checked

| Check | Threshold | Why this one |
| --- | --- | --- |
| Every named font has an embedded program | all of them | an unembedded font is substituted at the printer |
| Type 3 fonts | none, unless `--allow-type3` | several venues refuse them outright |
| Raster images inside a vector PDF | none, unless `--allow-raster` names the file | a raster panel does not survive being enlarged |
| Page count | one | a two-page figure silently loses a page |
| `\includegraphics` resolves | all of them, honouring `\graphicspath` | a missing figure is a build failure |
| Each figure is referred to by some `.tex` or `.md` | all of them | an unreferenced figure is either dead or forgotten |
| PDF and PNG companions | both present | the convention here: LaTeX takes the PDF, the README links the PNG |
| PNG resolution | at least `--min-dpi`, default 300 | below that it is visibly soft in print |
| A figure script's local imports exist in the tree | all of them | otherwise the figure cannot be rebuilt, only possessed |
| Smallest label as it reaches the page | at least `--min-font-pt`, default 6 | see below |
| Drawn width, against widths given with `--width-pt` | within `--width-tol`, default 6 pt | a figure drawn to no column is scaled to fit |

## Text is judged at the size it reaches the page, not the size it was set at

A figure PDF records the sizes at which its text is set, in its own points. LaTeX
then scales the whole file to the width it is placed at, and *every* size in it
scales with it. A tick label set at 9 pt in a figure drawn 960 pt wide and placed
at 480 pt arrives on the page at 4.5 pt.

So `figcheck` takes the placement width from the document itself. `--from-tex`
compiles each document's own preamble to learn what its `\columnwidth` and
`\textwidth` really are, reads the factor out of each figure's own
`\includegraphics` option — a bare `width=\textwidth` being a factor of one — and
multiplies. `--place-pt` gives the width by hand when there is no document to read.
A figure included with no width option is reported separately if its natural width
overflows the text block.

A size on its own says too little, though. mathtext sets a subscript at about
seven tenths of its label's size and a nested one smaller still, so the *smallest*
size in almost any figure is a subscript of two or three characters. Nor is the
total enough: a figure with fifteen subscripts shows thirty glyphs at the subscript
size. What separates a label from a subscript is the longest unbroken run, so the
size checked against the floor is the smallest one that shows a run of at least
`--min-run` glyphs, four by default. In this repository's figures every size below
6 pt turned out to be made of nothing but two-glyph runs.

This is the check that found something. Seven figures fail it, six of them the main
figures of `guides/blackholes`: they are drawn 1.6 to 1.8 times wider than the text
block they are placed in, so runs of 22 to 54 glyphs — axis titles, annotations,
legend entries — reach the page between 4.0 and 4.8 pt. None of that is visible
while looking at a figure file on its own, which is how all of them had been looked
at.

## Seeing a figure where it will actually appear

`tools/figures/onpage.py` compiles one figure into the document it belongs to,
using that document's own preamble, so it can be judged in a column of type rather
than alone on white.

    python3 tools/figures/onpage.py guides/blackholes/blackholes.tex \
        guides/blackholes/figures/fig1_registration_freezing.pdf -o /tmp/look.pdf
    python3 tools/figures/onpage.py --measure guides/blackholes/blackholes.tex

`--measure` prints the paper, text-block and column widths, which is also where the
numbers for `--width-pt` come from. `--width column|text|<pt>` sets the placement
width, `--span` uses `figure*`, and `--preamble FILE` substitutes a preamble when
the document's own will not compile here.

## Building the documents

[tectonic](https://tectonic-typesetting.github.io/) 0.17.0 is installed at
`~/.local/bin/tectonic` on the cloud worker. It is a single binary that fetches the
packages a document asks for and caches them, so it needs no TeX distribution.
Before it there was no TeX engine on the box at all and the two drafts in `paper/`
had been built elsewhere; all eight documents in this repository now build here.

    tectonic guides/blackholes/blackholes.tex

## Credit, and what was not taken

The list of things worth checking comes from
[PaperDraw](https://github.com/xzx34/PaperDraw) (Apache-2.0), a harness that has
agents draw a paper's figures and a person pick among the candidates. Its
`STANDARDS.md` describes itself as defaults distilled from rounds of one author
judging pictures by eye, and it states no numeric threshold at all; its value here
was the *list* — fonts, width against the real column, the figure seen on its page,
the figure referenced where it belongs — not any number.

What is taken is that list, plus two mechanisms: measuring the real column by
compiling `\the\columnwidth`, and rendering a figure into its own document. What is
not taken is the generate-and-pick loop. Figures here are not drawn to be chosen
between; they are computed from the formalised quantities, and a second candidate
would have to come from a different theorem.

The thresholds in the table above are this repository's, and a script decides them.

## Known faults

Six faults remain, all of them the main figures of `guides/blackholes`:
Figures 1 to 6 are drawn 780 to 867 pt wide for a 481 pt text block, so their
smallest labels reach the page between 4.0 and 4.8 pt.

Scaling the canvas down is not the fix, and the attempt is worth recording so the
next person does not repeat it. Shrinking a figure in shape leaves its text at the
same number of points while the panels around it shrink, so the text takes 1.8
times more of the width and collides with everything: a trial run of Figure 4 at
6.654 in buried the panel title under its own epistemic badge and ran the panel-c
heading through the axis label. The constraint is a ratio — a label must be at
least 6/481, or 1.25%, of the figure's width, where Figure 4's is 0.66% — and no
resizing changes it. These six need re-laying out: fewer panels per row, or the
annotations moved out of the plot area, or the figure split in two.

Everything else now passes. `guides/scripts/ninefourths_style.py` was
reconstructed (`guides/blackholes/make_part2_figures.py` had imported it since it
was written, from a file that was never committed, so that script could not run at
all); its two figures are redrawn at the width they are placed at, with TrueType
glyphs in place of Type 3. `collapse`, `entanglement` and `metatime` now save PNGs
at 300 dpi rather than 210 or 220, and `orchor` saves a PNG beside each PDF.
