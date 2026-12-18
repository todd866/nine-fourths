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
