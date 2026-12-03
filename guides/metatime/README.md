# Metatime: change without a clock

Guide paper for the Lean module `lean/mathlib/Unification/Metatime.lean`
(with `Clocks.lean`, `Simultaneity.lean`, `Consciousness.lean` and the parts of
`InfiniteWhole.lean` it imports).

- Paper ([PDF](metatime.pdf), [LaTeX](metatime.tex)), [bibliography](references.bib) and
  [citation audit](CITATIONS_CHECKED.md).
  Every claim is labelled as proved in Lean (with the theorem name), standard physics or
  mathematics (with a citation), or a reading. No reading is upgraded.
- Figures and animations: [`make_figures.py`](make_figures.py) regenerates everything from
  the proved formulas. From this folder, with `numpy`, `scipy`, `matplotlib` and Pillow installed:

  ```sh
  python3 -m venv .venv
  .venv/bin/pip install numpy scipy matplotlib pillow
  .venv/bin/python make_figures.py
  pdflatex metatime && bibtex metatime && pdflatex metatime && pdflatex metatime
  ```

  MP4 files are written when `ffmpeg` is on the path. Nothing plays audio.

## The argument in one picture

| Step | Status | Lean anchor | Figure |
| --- | --- | --- | --- |
| A bounded-rate record counts in integers | Theorem | `RegisteredClock.count_from_reset`, `RegisteredClock.writes_in_unit` | `fig1_silent_change` |
| Continuous change runs between writes | Theorem | `silent_change_on_arc`, `unitary_change_without_records`, `subthreshold_experience` | `fig1`, `fig2`, `fig6`; animation 1 |
| A parameter beyond every count is needed | Theorem | `metatime_necessary` | |
| Change outruns every record | Theorem | `change_beyond_every_record` | |
| No global registered time | Theorem | `no_global_registered_time`, `Simultaneity.no_central_clock` | `fig4`, `fig5`; animation 2 |
| Write time at least Re^(9/4)/B | Theorem, conditional on the hypothesis `Hinge.H1` and K41 scaling | `metatime_from_nine_fourths` | `fig3_write_bound` |
| Metatime is change itself, registered or not | Reading | | |

## Stills

![A continuous 16-dimensional state with discrete writes](figures/fig1_silent_change.png)

![Write count against Hilbert-Schmidt change](figures/fig2_write_count.png)

![The Re^(9/4)/B write-time bound](figures/fig3_write_bound.png)

![Entries move under independent clocks, loop products do not](figures/fig4_clock_theorem.png)

![Two events on one line lie on one boost orbit](figures/fig5_no_central_clock.png)

![Registered-time rate, dilation ratio and upstream fraction](figures/fig6_saturation.png)

The paper also carries one drawn diagram (TikZ, in `metatime.tex`): how the five results depend on each other.

## Animations

A 16-dimensional state changes continuously while a counter advances only at threshold
crossings:

<img src="figures/anim/anim1_threshold_counter.gif" width="720" alt="State changing continuously, counter ticking at threshold crossings">

[MP4](figures/anim/anim1_threshold_counter.mp4)

Six parts have independent phase shifts. Entry phases drift, while entry magnitudes
and loop products stay fixed.

<img src="figures/anim/anim2_independent_clocks.gif" width="720" alt="Entry phases drift while loop products stay fixed">

[MP4](figures/anim/anim2_independent_clocks.mp4)

Still frames of both animations, for inspection, are `figures/anim/anim*_frame_*.png`.
