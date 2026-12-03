# The gap between the programme and turbulence simulations

Started 4 Dec 2026. The question: what do direct numerical simulations (DNS) of turbulence measure, what does the programme claim, and where do they differ? Treat the gap as data, not noise.

## What the two Lyapunov studies actually report

**Berera and Clark** (arXiv:1909.03525), forced isotropic DNS:
- Range: Re ≈ 50–212, on grids of 48³ to 150³, with k_max η ≥ 1.25 and band forcing.
- Number of positive Lyapunov exponents: N₊ = (0.008 ± 0.002) Re^(2.35 ± 0.05).
- Kolmogorov–Sinai entropy: h_KS T = (0.0008 ± 0.0002) Re^(2.65 ± 0.06).
- Attractor dimension at Re ≈ 212: D ≈ 5704. Kaplan–Yorke was computed directly only at low Re; higher-Re values were rescaled from those via spectrum-shape collapse.
- The authors note that the deviation from Kolmogorov goes the *opposite* way to the multifractal intermittency prediction (Meneveau and Nelkin 1989, slightly below Re^(9/4)). The same opposite sign appears for the largest exponent (Berera and Ho, PRL 120; Boffetta and Musacchio, PRL 119). They offer finite-Re effects as an explanation, but don't establish it.

**Hassanaly and Raman** (arXiv:1910.11804), linearly forced isotropic DNS:
- Range: Re_λ 15.6–37.7, on grids of 32³ to 128³, with k_max η 1.1–1.5.
- Kaplan–Yorke dimension: D_KY = 57.7, 128.7, 232.5 and 1430.7. The last value is extrapolated from only 49 exponents, all of them positive.
- Fit: D_KY ∝ (L/η)^(2.8 ± 0.1), against Landau–Lifshitz's (L/η)³.
- The leading Lyapunov vectors concentrate in a shrinking fraction of the domain as Re rises, and they correlate with enstrophy.

## Derived facts (arithmetic on the reported fits)

1. **Fewer than 1% of the grid's degrees of freedom are active.**
   - Berera–Clark at Re ≈ 212: D ≈ 5704 against about 10⁶ real degrees of freedom on a dealiased 150³ grid, about 0.5%.
   - Hassanaly–Raman: 0.2–0.6% across cases 1 and 4.
   - Kolmogorov's (L/η)³ is a grid count. The attractor uses a small, Re-dependent fraction of it.
2. **More directions, each slower.** The mean positive exponent is h_KS/N₊ ∝ Re^(0.30). Kolmogorov expects every active direction to grow at the Kolmogorov rate, ∝ Re^(1/2) in large-eddy units. So the simulations show *more* unstable directions than Kolmogorov predicts (2.35 against 2.25), each growing *more slowly* (0.30 against 0.50).
   - This is the signature of growth spread across coupled directions, rather than a bank of independent eddies each turning over at its own rate.
   - The reading is offered as a hypothesis; the fits alone don't establish it.
3. **The measurements don't agree with each other.** Converted with L/η ∝ Re^(3/4), Hassanaly–Raman gives Re^(2.10 ± 0.07), against Berera–Clark's 2.35 ± 0.05.
   - Both studies sit at low Re with barely resolved small scales.
   - Neither shows that its dimension is converged in resolution at fixed Re.

## Candidate sources of the gap, each testable

| | Candidate | What would show it |
|---|---|---|
| D1 | **The grid is the shadow.** The finite-dimensionality of the 3D Navier–Stokes attractor is unproven (it is tied to the regularity problem), and every 3D DNS is a Fourier–Galerkin truncation, which carries no bracket excess (`GalerkinRank`). | D_KY at **fixed** viscosity and forcing, swept over resolution k_max η ≈ 1 → 3. If it keeps growing, the count measures the grid, not the flow. If it converges, the flow's dimension is finite at that Re, and that settles D1 for that regime. |
| D2 | **A different object.** A Lyapunov count measures the unstable directions of the truncated dynamics. The programme's claim concerns the record and response of a whole (`thm:test`, the separating statistic S). | Compute D_KY and S on the same runs. Ask whether triad phase coherence (S against spectrum-preserving surrogates) tracks the active fraction or is independent of it. |
| D3 | **Too early to tell.** Re ≤ 212 has essentially no inertial range. | Check the local slope across Re (Berera–Clark data). Larger runs are beyond our compute. |
| D4 | **Forcing.** Band forcing and linear forcing set the large-scale phases differently. | Repeat D1 with both forcings. Hassanaly–Raman report insensitivity, but only at their lowest Re. |

D1 and D2 are the experiments we can run ourselves on a single workstation. D1 is the resolution study neither paper did. Whichever way it comes out, the result is informative.

## Not claimed

None of this shows that the simulations are wrong. They are a Galerkin shadow by construction, and the question is what that shadow omits. A converged D_KY that keeps scaling like Re^(2.35) would stand as a measurement the programme has to explain. In the record language: it would be a property of the flow, not of the grid.
