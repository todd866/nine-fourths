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

## Drawing a figure for the page it goes on

Two rules, both learned by getting them wrong:

**Draw a figure at the width it is placed at.** Not wider. A figure drawn 860 pt
wide for a 481 pt text block is scaled to 56%, and every label in it with it. The
widths are in `guides/scripts/ninefourths_style.py` as `TEXT_WIDTH_IN`, measured
per guide; `guides/blackholes/make_figures.py` keeps its own copy as a module
constant.

**Scaling a figure down in shape does not fix a figure that is too wide.** The
text keeps its point size while the panels shrink around it, so it takes a larger
share of the width and collides with everything. A trial of Figure 4 at 6.654 in
buried the panel heading under its own epistemic badge and ran the panel-c title
through the axis label. The quantity that has to change is a ratio: a label must
be at least 6/481, or 1.25% of the figure's width, and Figure 4's smallest was
0.66%. What changes it is giving each panel more of the width, which means
stacking panels that used to sit side by side. Figures 1 to 6 of `blackholes` were
one or two rows of two and three panels; they are now single columns of two and
three. Each panel ends up *wider* than it was before — Figure 1's panels went from
5.3 in to 6.65 in — so nothing is crowded, and the smallest labels moved from 4.0
to 4.8 pt on the page up to 7.3 to 8.2 pt.

A figure is a float, so there is a ceiling: past about 8.6 in tall, counting its
caption, LaTeX reports `Float too large for page` and carries the figure to the
end of the document. Figures 3 and 5 are sized just under it. The guide went from
18 pages to 21, which is what legible figures cost here.

## What figcheck cannot see: the layout audit

`figcheck` reads the finished PDF, where it can measure font sizes, widths and
image resolution. It cannot tell that a label sits on top of another label, or
that a line of text has run out of the box drawn around it: in a PDF those are
just two strings and a rectangle, all of them perfectly legal.

So that check lives where the figure is drawn, as `audit` in
`guides/scripts/ninefourths_style.py`, ported from the one
`guides/metatime/make_figures.py` already had. Given a drawn figure it reports:

- **Text outside the figure canvas.** A margin set too tight pushes tick labels
  or a panel heading off the edge, where only `bbox_inches="tight"` rescues them,
  and that quietly widens the saved file past the text block.
- **Two pieces of text overlapping.** Measured from the rendered glyph boxes.
- **Text escaping a `FancyBboxPatch` it sits in.** A callout box is drawn at a
  fixed size while the text in it is whatever mathtext makes of it.
- **A plotted curve crossing a callout box.** The box is placed by hand in data
  coordinates, so a change of limits anywhere else in the panel slides the data
  under it.

`guides/blackholes/make_figures.py` runs it on every figure as it is saved and
prints `layout problems: none` or a numbered list at the end of the run. For the
other guides, whose scripts do not call it,

    uv run --no-project --with matplotlib --with scipy --with pillow \
        python3 tools/figures/auditlayout.py          # every guide
    ... python3 tools/figures/auditlayout.py guides/metatime   # one of them

runs each script with `Figure.savefig` wrapped: audit the figure, then write it
to a scratch directory rather than the repository, so a check never rewrites a
tracked figure. It takes about eight minutes for all seven scripts.

Three things it had to learn before its reports were worth reading, each of which
had it crying wolf over a figure that was fine:

- **Each script gets its own process.** A figure script sets rcParams globally
  and does not put them back, so running two in one process measures the
  second one's text in the first one's font. One guide reported an overlap in
  the batch that it does not report alone.
- **Only redirect writes inside the repository.** Redirecting every write handed
  an animation writer a path where it wanted a buffer, and moved a script's own
  scratch stills out from under the line that read them back.
- **`ax.axis("off")` does not hide the tick labels from the audit.** They stay
  in place reporting themselves visible, which is how a diagram with no axes at
  all reported six tick labels off the canvas.

Two subtleties are worth recording:

**Measure an `Annotation` with `Text.get_window_extent`, not its own.**
`Annotation.get_window_extent` includes the arrow, so a label on a long leader
line "overlaps" everything its arrow crosses. Figure 2 produced two such false
positives. A collision is about the glyphs, so the audit calls
`matplotlib.text.Text.get_window_extent(text, renderer=renderer)` explicitly.
(metatime's original `audit` still has this bug; it has never bitten there.)

**Text past the canvas edge only matters without a tight bbox.**
`bbox_inches="tight"` crops to the artists, so the text is not lost: the saved
figure simply comes out larger than the one that was drawn, which is figcheck's
business, since the cost is measured against the width the figure is placed at.
The audit takes a `tight` flag and skips the rule when it is set. Every guide but
`collapse` saves tight.

**A line under an opaque box is not a collision.** The curve-crossing check
compares zorder: if the box is opaque and the line is drawn beneath it, the line
is hidden and there is nothing to see. Without that test, Figure 2's panel (a)
reports three faults for the constant-$t$ slices passing behind its callouts.

**Fit the box to the text, not the text to the box.** `fit_box` in the same
module draws the figure once, measures the artists that belong in a box, and
resets the patch's bounds in data coordinates with a padding in points. Figure
4's `ΔA = 4 ln 2 ℓ_P²` was over its box edge by 13 px before this.

The audit found five problems the eye had missed on figures that had already been
re-laid out and looked right: three real (a twin-axis label and two panel labels
off the canvas) and two of its own making, since fixed. The curve-crossing rule
came later, from a reader's eye rather than the tool's: Figure 4's $N_{\mathrm{BH}}(M)$
box sat on the capacity curve. That is the pattern worth noting — each rule here
was added after a person saw something the checks could not.

## Known faults

None. `figcheck guides --from-tex` with the six `--allow-raster` names above
reports `OK: 72 figure files under guides pass`; the blackholes layout audit
reports `layout problems: none`; `auditlayout.py` reports
`OK: no layout problems in 7 figure script(s)`; and `blackholes.tex` builds with no
`Float too large for page`. The hbox warnings it does issue are all in prose
paragraphs (lines 141, 198, 270, 296, 303, 431, 455, 463), none at a figure.
