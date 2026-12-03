# Black Hole Horizons as Registration Boundaries — Figures & Animations

Companion figure suite, animations, and build scripts for [`blackholes.tex`](blackholes.tex) ([`blackholes.pdf`](blackholes.pdf)), computed directly from the exact formulas formalised in:

- `lean/mathlib/Unification/BlackHole.lean`
- `lean/mathlib/Unification/Collapse.lean`

Every figure preserves the paper's explicit epistemic tags: **[Theorem]** (proved in Lean 4 + Mathlib), **[Standard physics]** (established GR/QFT/probability results), and **[Reading]** (structural interpretation).

---

## Animations

### (a) Infalling Proper Clock vs. Far-Away Observer
Radial free fall from rest at $r_0 = 4\,r_{\mathrm{s}}$: the infaller's proper clock $\tau$ advances steadily across $r = r_{\mathrm{s}}$ ($\tau_{\mathrm{H}} = 11.84\,r_{\mathrm{s}}/c$) to $r = 0$ ($\tau_{\mathrm{sing}} = 4\pi\,r_{\mathrm{s}}/c \approx 12.57\,r_{\mathrm{s}}/c$), while the far-away observer's received tick rate $\mathrm{d}\tau/\mathrm{d}t_{\mathrm{obs}} = (1 - r_{\mathrm{s}}/r)/(\sqrt{1 - r_{\mathrm{s}}/r_0} + \sqrt{r_{\mathrm{s}}/r - r_{\mathrm{s}}/r_0})$ vanishes at $r = r_{\mathrm{s}}$ and arrival time $t_{\mathrm{obs}}$ diverges (`horizon_is_silent_change`).

![Infalling proper clock vs far-away observer](animations/anim_infall_clock.gif)

- Silent MP4: [`animations/anim_infall_clock.mp4`](animations/anim_infall_clock.mp4)
- Storyboard stills in PDF: [`figures/fig7_anim_infall_stills.pdf`](figures/fig7_anim_infall_stills.pdf) / [PNG](figures/fig7_anim_infall_stills.png)

### (b) Hawking Evaporation at the Exact Landauer Bound
Shrinking Schwarzschild horizon $r_{\mathrm{s}}(t)/r_{\mathrm{s}}(0) = M(t)/M_0 = (1 - t/t_{\mathrm{evap}})^{1/3}$ radiating Hawking quanta at rising temperature $T_{\mathrm{H}} \propto M^{-1}$, while the energy per lost horizon bit remains identically pinned at $\mathrm{d}E/\mathrm{d}N_{\mathrm{BH}} = k_{\mathrm{B}} T_{\mathrm{H}} \ln 2$ ($\Delta S_{\mathrm{tot}} = 0$, `evaporation_at_landauer_bound`) and $M c^2 / (2 T_{\mathrm{H}} S) = 1$ (`smarr_schwarzschild`).

![Hawking evaporation at exact Landauer saturation](animations/anim_hawking_evaporation.gif)

- Silent MP4: [`animations/anim_hawking_evaporation.mp4`](animations/anim_hawking_evaporation.mp4)
- Storyboard stills in PDF: [`figures/fig8_anim_evap_stills.pdf`](figures/fig8_anim_evap_stills.pdf) / [PNG](figures/fig8_anim_evap_stills.png)

### (c) Concentration of Measure as Dimension Climbs
Exact marginal density $p_n(x_1) = \frac{\Gamma(n/2)}{\sqrt{\pi}\,\Gamma((n-1)/2)}(1-x_1^2)^{(n-3)/2}$ of a 1-Lipschitz readout on $S^{n-1}$ narrowing from uniform ($n = 3$) into a fixed-resolution central bin $|x_1| < 0.25$ as $n \to 1000$, driving overflow probability and binary record entropy to zero (`concentration_kills_information`, `infinite_whole_changes_unregistered`).

![Measure concentration on S^(n-1) as dimension climbs](animations/anim_measure_concentration.gif)

- Silent MP4: [`animations/anim_measure_concentration.mp4`](animations/anim_measure_concentration.mp4)
- Storyboard stills in PDF: [`figures/fig9_anim_conc_stills.pdf`](figures/fig9_anim_conc_stills.pdf) / [PNG](figures/fig9_anim_conc_stills.png)

---

## Static Figures (Vector PDF + 300-DPI PNG)

| Paper Fig. | Files | Topic & Primary Anchors |
|---|---|---|
| Fig. 1 | [`fig1_registration_freezing.pdf`](figures/fig1_registration_freezing.pdf) / [PNG](figures/fig1_registration_freezing.png) | Redshift $f(r)=\sqrt{1-r_{\mathrm{s}}/r}$, work envelope $B f(r)\Delta t$, integer write count $\lfloor B f(r)\Delta t\rfloor \to 0$ (`registration_stops_at_horizon`) |
| Fig. 2 | [`fig2_silent_change_geodesic.pdf`](figures/fig2_silent_change_geodesic.pdf) / [PNG](figures/fig2_silent_change_geodesic.png) | Radial free-fall geodesic on ingoing Eddington–Finkelstein axes with exact light cones, finite $\tau_{\mathrm{H}}$ vs. divergent $t(r)$ and tortoise bound (`horizon_is_silent_change`, `infall_coord_time_tendsto_atTop`) |
| Fig. 3 | [`fig7_anim_infall_stills.pdf`](figures/fig7_anim_infall_stills.pdf) / [PNG](figures/fig7_anim_infall_stills.png) | 4-frame storyboard of Animation (a) |
| Fig. 4 | [`fig4_horizon_capacity_jacobson.pdf`](figures/fig4_horizon_capacity_jacobson.pdf) / [PNG](figures/fig4_horizon_capacity_jacobson.png) | Equal-area spherical Voronoi horizon tiling ($4\ln 2\,\ell_{\mathrm{P}}^2$ per bit), 50-decade $N_{\mathrm{BH}}(M)$ scaling, Jacobson $\eta = c^3/(4G\hbar)$ bridge (`bhBits_eq_area`, `jacobson_field_consistent_with_bh`) |
| Fig. 5 | [`fig3_hawking_landauer.pdf`](figures/fig3_hawking_landauer.pdf) / [PNG](figures/fig3_hawking_landauer.png) | Hawking evaporation trajectory, exact Landauer ratio $= 1$, geometric Smarr identity $M c^2 = 2 T_{\mathrm{H}} S$ (`evaporation_at_landauer_bound`, `smarr_schwarzschild`) |
| Fig. 6 | [`fig8_anim_evap_stills.pdf`](figures/fig8_anim_evap_stills.pdf) / [PNG](figures/fig8_anim_evap_stills.png) | 4-frame storyboard of Animation (b) |
| Fig. 7 | [`fig5_collapse_concentration.pdf`](figures/fig5_collapse_concentration.pdf) / [PNG](figures/fig5_collapse_concentration.png) | Collapse junction (`Unification.Collapse`): 3D $\to$ 2D $\to$ 1D exponent drop, explicit Lévy concentration on $S^{n-1}$ for $n = 3, 10, 100, 1000$, vanishing binary-record entropy |
| Fig. 8 | [`fig9_anim_conc_stills.pdf`](figures/fig9_anim_conc_stills.pdf) / [PNG](figures/fig9_anim_conc_stills.png) | 4-frame storyboard of Animation (c) |
| Fig. 9 | [`fig6_buchdahl_compactness.pdf`](figures/fig6_buchdahl_compactness.pdf) / [PNG](figures/fig6_buchdahl_compactness.png) | Buchdahl compactness limit $R > 9GM/(4c^2)$, central pressure divergence, surface lapse $f(R)$ across photon sphere, Buchdahl limit, and Schwarzschild horizon (`buchdahl_uniform_density`, `buchdahl_pressure_diverges`) |

---

## Regenerating Everything

From `turbulence-ninefourths/blackholes/`:

```bash
# 1. Create local Python environment (once; gitignored)
uv venv --python 3.13 .venv
uv pip install --python .venv/bin/python numpy scipy matplotlib pillow

# 2. Regenerate all figures (PDF + PNG), animations (GIF + silent MP4), and storyboard stills
.venv/bin/python make_figures.py

# 3. Rebuild the paper PDF
pdflatex blackholes.tex && bibtex blackholes && pdflatex blackholes.tex && pdflatex blackholes.tex
```

Useful subsets:
- `.venv/bin/python make_figures.py --verify` — run numerical verification checks against the exact formulas only.
- `.venv/bin/python make_figures.py --stills` — regenerate all 6 main figures and 3 storyboard plates without re-encoding GIF/MP4.
- `.venv/bin/python make_figures.py --only fig2 anim_infall` — regenerate selected targets.

`ffmpeg` is used automatically when present on `PATH` to produce palette-optimized GIFs (< 8 MB each) and silent H.264 MP4s (`-an`); if `ffmpeg` is absent, the script falls back to Pillow for GIF output.
