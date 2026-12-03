# Collapse, concentration and the loss of time

[Read the paper](collapse.pdf) · [LaTeX source](collapse.tex)

At diffusive damping, three is the least spatial dimension whose Kolmogorov cell-count exponent exceeds the matrix cut exponent. The guide follows the separate Lean results on three-part loops, concentration on uniform binary cubes, and completed writes under Premise P. It then reads those results alongside Schwarzschild redshift and the static Buchdahl limit.

[Collapse](../../lean/mathlib/Unification/Collapse.lean) · [Metatime](../../lean/mathlib/Unification/Metatime.lean) · [BlackHole](../../lean/mathlib/Unification/BlackHole.lean) · [RecordMatch](../../lean/mathlib/Whole/RecordMatch.lean)

## A fixed readout on a growing sphere

![The first-coordinate density narrows around zero as the sphere's ambient dimension rises from 3 to 1,000. The right panel traces the exact probability of leaving the fixed central bin.](figures/readout_narrowing.gif)

[MP4](figures/readout_narrowing.mp4) · [Static figure](figures/fig04_sphere_concentration.pdf)

## The cascade projected from three directions to one

![Three nested dyadic grids flatten to a plane and then to a line. The finest grid has 512 centres in the cube, 64 distinct projected centres in the plane, and 8 on the line.](figures/cascade_projection.gif)

[MP4](figures/cascade_projection.mp4)

The animation projects cell centres at each refinement level to illustrate the confinement reading.

## Reproduce the paper

Run these commands from this folder with NumPy, SciPy, Matplotlib and Pillow available in the local Python environment. The figure script also emits silent MP4 files when FFmpeg is available.

    .venv/bin/python make_figures.py
    pdflatex -halt-on-error collapse.tex
    bibtex collapse
    pdflatex -halt-on-error collapse.tex
    pdflatex -halt-on-error collapse.tex
