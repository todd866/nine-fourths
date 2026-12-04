# The Price of a Record

Guide paper: [PDF](record_price.pdf) · [LaTeX](record_price.tex) · [citation audit](CITATIONS_CHECKED.md).
Lean sources, all in `lean/mathlib/Unification/`:
[Landauer.lean](../../lean/mathlib/Unification/Landauer.lean),
[SteadyRegistrar.lean](../../lean/mathlib/Unification/SteadyRegistrar.lean),
[RecordPrice.lean](../../lean/mathlib/Unification/RecordPrice.lean),
[FeedbackBound.lean](../../lean/mathlib/Unification/FeedbackBound.lean),
[GibbsClausius.lean](../../lean/mathlib/Unification/GibbsClausius.lean),
[WriteRate.lean](../../lean/mathlib/Unification/WriteRate.lean).
Programme notes it reproduces: [BRIDGES.md](../docs/BRIDGES.md), [PREMISES.md](../docs/PREMISES.md).

The paper explains what these six modules say about the heat a finite-memory registrar pays per
record. Each section separates **[Theorem]** (proved in Lean, quoted by module and theorem name),
**[Standard physics]** (cited by DOI) and **[Reading]**.

## The claim, at its status

| Statement | Status | Where |
| --- | --- | --- |
| A transition of a finite memory delivers at least $k_B\,T\,[S(p)-S(q)]$ of heat; erasing a uniform bit costs $k_B\,T\ln 2$ | theorem, from the Clausius field `second_law` | `Landauer.heat_ge_of_second_law`, `landauer_bit_erasure` |
| A registrar of $C$ cells pays at least $(w-C)\,k_B\,T\ln 2$ for $w$ writes; the bound is attained; zero heat is possible iff $w\le C$ | theorem | `SteadyRegistrar.steady_registration_heat` |
| Premise P (records cost heat) on a steady cycle: $w\,k_B\,T\ln 2\le\text{totalHeat}$; heat rate at least $r\,k_B\,T\ln 2$; both conditions necessary | theorem | `RecordPrice.P_of_finite_registrar`, `reversible_copy_free` |
| $k_B\,T\ln 2\cdot\mathrm{Re}^{9/4}\le\text{totalHeat}$ on one fixed memory | theorem, conditional on H1 | `RecordPrice.P_of_finite_registrar` |
| Steering lowers the price by at most $k_B\,T\,I\le\mathrm{codeBits}\cdot k_B\,T\ln 2$ | theorem (Sagawa–Ueda, finite classical form) | `FeedbackBound.steering_advantage_le_info`, `steering_avoided_heat_le_info` |
| Clausius field for Gibbs relaxation and for detailed-balance protocols | theorem | `GibbsClausius.relaxation_production_eq_kl`, `equilibrium_production` |
| Orthogonality time $\pi\hbar/2\sigma_E$ and $\pi\hbar/[2(\bar E-E_0)]$; price times rate capped | theorem | `WriteRate.write_time_ge`, `margolus_levitin_time_ge`, `landauer_heat_rate_le` |
| The exponent $9/4$ of the record equals the exponent of matrix multiplication | hypothesis (H1); the matrix exponent is proved elsewhere in Lean | `Registration.WholeProductScaling`, `Hinge.H1` |

## Figures

All stills exist as PDF and PNG in `figures/`, drawn from the Lean formulas by one script:

| File | Content |
| --- | --- |
| `figures/fig1_steady_registrar` | Least heat per record on $C$ cells, and a tight run with $w-C$ resets |
| `figures/fig2_record_rate` | Finite-window heat-rate floor, and the two floors against $w$ |
| `figures/fig3_turbulent_record` | Record cells $\mathrm{Re}^{9/4}$, and whole-to-cut heat ratio on fixed memory |
| `figures/fig4_steering` | Credit of a one-bit code, the floor a code can reach, the capacity condition |
| `figures/fig5_gibbs_clausius` | Entropy production of Gibbs relaxation, and the bridge counts before and after |
| `figures/fig6_write_rate` | Margolus–Levitin chord, the attaining rotation, price times rate, Newtonian examples |

## Rebuilding

```sh
python3 make_figures.py --verify     # numbers quoted in the text
python3 make_figures.py              # figures/*.pdf and figures/*.png (numpy, matplotlib)
pdflatex record_price && bibtex record_price && pdflatex record_price && pdflatex record_price
```

Lean modules are checked from `lean/mathlib/` with `lake env lean Unification/<Module>.lean`, or all together with `./verify.sh`.
