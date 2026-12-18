"""Shared matplotlib style for the guide figure scripts.

`guides/blackholes/make_part2_figures.py` has imported this module since it was
written, and the module was never committed, so that script has never been
runnable from a clean checkout -- `tools/figures/figcheck.py` reports exactly that.
This file is a reconstruction from the two things that pin it down: the calls the
script makes (`apply_style("light")`, then `pal["accent"]`, `pal["teal"]`,
`pal["navy"]`, `pal["muted"]`, and `add_epistemic_badge`), and the look of the nine
figures its sibling `make_figures.py` produces, whose palette and rcParams are
inline in that file. The colours below are that palette.

Two things are deliberately different from the inline version, because they are
what `figcheck` found wrong with every figure in the repository:

* `pdf.fonttype` is 42, so glyphs are embedded as TrueType rather than as the
  Type 3 inline programs several venues refuse;
* figures are sized against the width they are actually placed at. A figure drawn
  9.2 in wide and placed in a 6.65 in text block is scaled to 72%, and every label
  in it with it, which is how 7.5 pt legends arrive on the page at 5.2 pt. Use
  `width_in()` for the figure's width and let the text keep its size.

    from ninefourths_style import apply_style, add_epistemic_badge, width_in
    pal = apply_style("light")
    fig, axes = plt.subplots(1, 2, figsize=(width_in("blackholes", 0.94), 2.4))
"""
from __future__ import annotations

import math

import matplotlib.pyplot as plt

# ----------------------------------------------------------------- the palette

LIGHT = {
    "ink": "#18202B",
    "ink_mid": "#4A5568",
    "muted": "#718096",
    "grid": "#E4E8EF",
    "panel": "#FAFBFD",
    "navy": "#1B4F8A",
    "navy_mid": "#3D78B2",
    "navy_light": "#DDEAF7",
    "teal": "#126B74",
    "teal_mid": "#2B939D",
    "teal_light": "#DEF1F2",
    "accent": "#B63A27",
    "accent_mid": "#D86248",
    "accent_light": "#FBE7E3",
    "ochre": "#B07518",
    "plum": "#5B487B",
    "background": "#FFFFFF",
}

DARK = dict(LIGHT, **{
    "ink": "#E8ECF2",
    "ink_mid": "#B6C0CE",
    "muted": "#8A94A4",
    "grid": "#2A323E",
    "panel": "#171C24",
    "navy": "#6FA8DC",
    "teal": "#58BFC8",
    "accent": "#E4806C",
    "background": "#11151B",
})

# The measured `\textwidth` of each guide's document, in inches, from
# `python3 tools/figures/onpage.py --measure <doc>.tex`. A figure placed with
# `width=f\textwidth` should be drawn `f` times this wide and no wider.
TEXT_WIDTH_IN = {
    "blackholes": 6.654,
    "collapse": 6.535,
    "entanglement": 6.654,
    "metatime": 6.654,
    "orchor": 6.535,
    "record-price": 6.654,
}


def width_in(guide: str, fraction: float = 1.0) -> float:
    """The width in inches to draw a figure that goes in `guide` at `fraction`."""
    try:
        return TEXT_WIDTH_IN[guide] * fraction
    except KeyError:
        raise KeyError(f"no measured text width for guide {guide!r}; measure it "
                       f"with tools/figures/onpage.py --measure and add it here")


def apply_style(mode: str = "light") -> dict[str, str]:
    """Set the rcParams for a guide figure and return the palette.

    Sizes are in final points: a figure drawn at the width it is placed at is not
    rescaled, so a 7.5 pt tick label is 7.5 pt on the page.
    """
    if mode not in ("light", "dark"):
        raise ValueError(f"mode is 'light' or 'dark', not {mode!r}")
    pal = LIGHT if mode == "light" else DARK
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["STIXGeneral", "DejaVu Serif"],
        "mathtext.fontset": "stix",
        "font.size": 9.0,
        "axes.titlesize": 9.5,
        "axes.titleweight": "normal",
        "axes.labelsize": 9.0,
        "axes.edgecolor": pal["ink"],
        "axes.linewidth": 0.85,
        "axes.labelcolor": pal["ink"],
        "axes.facecolor": pal["background"],
        "axes.grid": False,
        "text.color": pal["ink"],
        "xtick.color": pal["ink"],
        "ytick.color": pal["ink"],
        "xtick.labelsize": 7.6,
        "ytick.labelsize": 7.6,
        "xtick.major.width": 0.75,
        "ytick.major.width": 0.75,
        "xtick.major.size": 3.5,
        "ytick.major.size": 3.5,
        "grid.color": pal["grid"],
        "grid.linewidth": 0.55,
        "legend.frameon": True,
        "legend.facecolor": pal["background"],
        "legend.edgecolor": "#D6DCE5",
        "legend.framealpha": 0.94,
        "legend.fontsize": 7.6,
        "figure.facecolor": pal["background"],
        "savefig.facecolor": pal["background"],
        "savefig.dpi": 300,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })
    return pal


def style_axes(ax: plt.Axes, pal: dict[str, str], grid: str = "both") -> None:
    """The guides' axis convention: no top or right spine, a faint grid behind."""
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color(pal["ink"])
    ax.spines["bottom"].set_color(pal["ink"])
    if grid in ("both", "x", "y"):
        ax.grid(True, axis=grid, color=pal["grid"], linewidth=0.55, zorder=0)
    ax.set_axisbelow(True)


_CORNERS = {
    "upper left": (0.02, 0.97, "left", "top"),
    "upper right": (0.98, 0.97, "right", "top"),
    "lower left": (0.02, 0.03, "left", "bottom"),
    "lower right": (0.98, 0.03, "right", "bottom"),
    "center right": (0.98, 0.50, "right", "center"),
    "center left": (0.02, 0.50, "left", "center"),
}


def add_epistemic_badge(ax: plt.Axes, text: str, loc: str = "upper right",
                        y: float | None = None, pal: dict[str, str] | None = None
                        ) -> None:
    """Mark what kind of claim a panel makes: Theorem, Standard physics, Reading.

    The guides' invariant is that a reader can tell a machine-checked quantity
    from a textbook relation from an interpretation without leaving the figure.
    The guides write the tag in brackets -- `[Theorem]` -- and the brackets are
    added here when the caller leaves them out. `y` overrides the corner's
    vertical position in axes coordinates.
    """
    if loc not in _CORNERS:
        raise ValueError(f"loc is one of {sorted(_CORNERS)}, not {loc!r}")
    pal = pal or LIGHT
    x, y_default, ha, va = _CORNERS[loc]
    label = text if text.startswith("[") else f"[{text}]"
    ax.text(
        x, y_default if y is None else y, label,
        transform=ax.transAxes, fontsize=6.8, color=pal["ink_mid"],
        ha=ha, va=va, zorder=6,
        bbox=dict(boxstyle="round,pad=0.26", facecolor="#F4F6FA",
                  edgecolor="#D8DEE8", linewidth=0.6, alpha=0.95),
    )


def fit_box(fig, patch, artists, pad_pt: float = 5.0) -> None:
    """Resize a `FancyBboxPatch` drawn in data coordinates to hold `artists`.

    A callout box is drawn in data coordinates and its text is drawn in points,
    so the two drift apart whenever the axes change: limits, aspect, the figure's
    width. Rather than tune the box by hand after every such change, measure the
    text and fit the box to it. Call this after the artists exist and before the
    figure is saved.
    """
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    boxes = [a.get_window_extent(renderer=renderer) for a in artists]
    x0 = min(b.x0 for b in boxes)
    x1 = max(b.x1 for b in boxes)
    y0 = min(b.y0 for b in boxes)
    y1 = max(b.y1 for b in boxes)
    pad = pad_pt * fig.dpi / 72.0
    inv = patch.axes.transData.inverted()
    (dx0, dy0), (dx1, dy1) = inv.transform([(x0 - pad, y0 - pad),
                                            (x1 + pad, y1 + pad)])
    patch.set_bounds(dx0, dy0, dx1 - dx0, dy1 - dy0)


# ----------------------------------------------------------------- the audit

def _crosses(box, start, end) -> bool:
    """True if the segment `start`-`end` meets `box` (Liang-Barsky clipping)."""
    x0, y0 = float(start[0]), float(start[1])
    x1, y1 = float(end[0]), float(end[1])
    if not (math.isfinite(x0) and math.isfinite(y0)
            and math.isfinite(x1) and math.isfinite(y1)):
        return False
    dx, dy = x1 - x0, y1 - y0
    t0, t1 = 0.0, 1.0
    for p, q in ((-dx, x0 - box.x0), (dx, box.x1 - x0),
                 (-dy, y0 - box.y0), (dy, box.y1 - y0)):
        if p == 0.0:
            if q < 0.0:
                return False
            continue
        r = q / p
        if p < 0.0:
            if r > t1:
                return False
            t0 = max(t0, r)
        else:
            if r < t0:
                return False
            t1 = min(t1, r)
    return t0 <= t1


def audit(fig, name: str = "", tight: bool = False) -> list[str]:
    """Report text that collides with the canvas edge, other text, its box, or a curve.

    The first two checks are `guides/metatime/make_figures.py`'s `audit`, which
    has been catching this class of fault in that guide for a while; this is that
    function, generalised and moved somewhere every guide can import it.

    The third check is new, and it is the one that matters for a callout: a label
    drawn inside a rounded box keeps its point size while the box, drawn in data
    coordinates, moves with the axes. Nothing in the figure's own code notices
    when the text outgrows the box. So: a text whose centre lies inside a patch
    belongs to that patch, and must stay inside it.

    The fourth is the same fault seen from outside: a callout box is placed by
    hand in data coordinates, so a change of limits anywhere else in the panel
    slides the plotted data under it. A curve may not cross a box.

    Returns the problems, so a caller can count them or fail on them.
    """
    import matplotlib
    import matplotlib.transforms
    problems: list[str] = []
    try:
        fig.canvas.draw()
        renderer = fig.canvas.get_renderer()
        width, height = fig.bbox.size

        # Tick labels for ticks outside the view are laid out but not drawn,
        # and neither is anything on an axes whose frame is switched off --
        # `ax.axis("off")` leaves the labels in place, reporting themselves
        # visible, which is how a diagram with no axes at all reports six
        # tick labels off the canvas.
        hidden = set()
        for ax in fig.axes:
            for axis in (ax.xaxis, ax.yaxis):
                if not getattr(ax, "axison", True):
                    for tick in axis.get_major_ticks() + axis.get_minor_ticks():
                        hidden.update((tick.label1, tick.label2))
                    hidden.add(axis.get_label())
                    continue
                lo, hi = sorted(axis.get_view_interval())
                for tick in axis.get_major_ticks() + axis.get_minor_ticks():
                    if not lo <= tick.get_loc() <= hi:
                        hidden.update((tick.label1, tick.label2))

        items = []
        for text in fig.findobj(matplotlib.text.Text):
            label = text.get_text().strip()
            if not label or not text.get_visible() or text in hidden:
                continue
            # An Annotation's own get_window_extent takes in its arrow, so a
            # label on a long leader line would "overlap" everything the arrow
            # crosses. Text's method measures the glyphs alone, which is what a
            # collision is about.
            box = matplotlib.text.Text.get_window_extent(text, renderer=renderer)
            if box.width > 0 and box.height > 0:
                items.append((label, box, text))

        # `bbox_inches="tight"` crops to the artists, so text past the canvas
        # is not lost -- the saved figure simply comes out larger than the one
        # that was drawn. That is figcheck's business, since what it costs is
        # measured against the width the figure is placed at. Without a tight
        # bbox the same text is cut off, which is this check's business.
        if not tight:
            for label, box, _ in items:
                if (box.x0 < -0.5 or box.y0 < -0.5
                        or box.x1 > width + 0.5 or box.y1 > height + 0.5):
                    problems.append(f"text clipped by the canvas edge: {label!r}")

        for i in range(len(items)):
            for j in range(i + 1, len(items)):
                a, b = items[i][1], items[j][1]
                over_x = min(a.x1, b.x1) - max(a.x0, b.x0)
                over_y = min(a.y1, b.y1) - max(a.y0, b.y0)
                smaller = min(a.width * a.height, b.width * b.height)
                if smaller > 0 and over_x > 0 and over_y > 0:
                    if over_x * over_y > 0.3 * smaller:
                        problems.append(
                            f"overlap: {items[i][0]!r} / {items[j][0]!r}")

        # A text sitting inside a box has to fit in it.
        boxes = []
        for patch in fig.findobj(matplotlib.patches.FancyBboxPatch):
            if patch.get_visible():
                boxes.append((patch, patch.get_window_extent(renderer=renderer)))
        for label, tb, _ in items:
            cx, cy = (tb.x0 + tb.x1) / 2, (tb.y0 + tb.y1) / 2
            for _, pb in boxes:
                if not (pb.x0 <= cx <= pb.x1 and pb.y0 <= cy <= pb.y1):
                    continue
                out = max(pb.x0 - tb.x0, tb.x1 - pb.x1,
                          pb.y0 - tb.y0, tb.y1 - pb.y1)
                if out > 1.0:        # one pixel of slack for rounded corners
                    problems.append(
                        f"text escapes its box by {out:.0f} px: {label!r}")
                break

        # A callout box must not be crossed by a plotted curve. The box is
        # placed by hand in data coordinates, so a change of limits anywhere
        # else in the panel can slide the data under it.
        for text in fig.findobj(matplotlib.text.Text):
            patch = text.get_bbox_patch()
            label = text.get_text().strip()
            if patch is None or not text.get_visible() or not label:
                continue
            ax = text.axes
            if ax is None:
                continue
            pb = patch.get_window_extent(renderer=renderer)
            pb = pb.expanded(1.0, 1.0).frozen()
            pb = matplotlib.transforms.Bbox.from_extents(
                pb.x0 + 1.0, pb.y0 + 1.0, pb.x1 - 1.0, pb.y1 - 1.0)
            # An opaque box hides whatever is drawn under it, so only a line
            # drawn on top of the box is a collision anyone can see.
            opaque = (patch.get_alpha() in (None, 1.0)
                      and matplotlib.colors.to_rgba(patch.get_facecolor())[3] == 1.0)
            for line in ax.get_lines():
                if (not line.get_visible() or line.get_linestyle() in ("None", " ", "")
                        or line.get_linewidth() <= 0):
                    continue
                if opaque and line.get_zorder() < text.get_zorder():
                    continue
                points = line.get_xydata()
                if len(points) < 2:
                    continue
                xy = ax.transData.transform(points)
                if any(_crosses(pb, xy[k], xy[k + 1]) for k in range(len(xy) - 1)):
                    problems.append(
                        f"line {line.get_label()!r} crosses the box around {label!r}")
                    break
    except Exception as error:      # the audit must never stop a figure run
        problems.append(f"audit failed: {error!r}")

    for problem in problems:
        print(f"  [layout] {name}: {problem}")
    return problems
