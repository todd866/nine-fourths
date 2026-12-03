# Orchestrated objective reduction as a write clock

The [Lean module](../../lean/mathlib/Unification/OrchOR.lean) gives
conditional results about a periodic reduction schedule, a dimer contact graph,
and a deterministic race between reduction and environmental registration.
The guide explains the assumptions, results and their interpretation.
[PDF](orchor.pdf) · [LaTeX source](orchor.tex)

- [Lifetime curve](figures/fig01_lifetime.pdf) uses a linear energy assumption
  anchored to Hameroff and Penrose's 25 ms example.
- [Rate comparison](figures/fig02_regimes.pdf) plots the published decoherence
  estimates against both the energy implied by 25 ms and the review's printed
  energy estimate.
- [Seam lattice](figures/fig03_lattice.pdf) shows the three dimer vertices in
  the proof on a 13-protofilament B-lattice with an A-type seam.
- [Unitary drift](figures/unitary-drift.gif) shows a qubit observable between
  scripted reductions alongside the integer write counter. A
  [still figure](figures/fig04_unitary_drift.pdf) is available for print.

The coherence times and tubulin count are published model estimates. The
two energy anchors give different predictions and are reported separately.
The continuum theorem concerns separated-product records. The nested-scale
bridge is pending the library's nested-clock module.

## Reproduce

Run from this directory. Figure generation uses NumPy, Matplotlib and Pillow.
The numerical check uses only the Python standard library.

    python3 check.py
    python3 make_figures.py
    pdflatex -halt-on-error -interaction=nonstopmode orchor.tex
    pdflatex -halt-on-error -interaction=nonstopmode orchor.tex
