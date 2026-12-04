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

### D1 has a structural side (full text proof; Lean-checked except one named classification input; not refereed)

Status: full text proof in `docs/S3_NOGO_PROOF.md`; machine-checked in `Unification/S3Closure/` (main theorem `Unification.S3Closure.s3_no_compact_closure`) except for one named input, the Killing–Cartan list of compact simple Lie algebras, and the text-only identification of the divergence-free fields on S³ as an SO(4)-module. Not refereed.

**Framing.** Turbulence is not a 3D system. It is a high-dimensional whole, and its *record* (the domain in which it is resolved and registered) is 3D. Below, "2D" and "3D" name the record domain, not the system.
- K41's count reads Re^(9/4) = (Re^(3/4))³: the cube is the record dimension, and 3/4 is the scale law.
- ω is a property of the whole's bracket, the three-way interaction.
- The conjecture behind the programme, properly stated, is that the cost of the whole's interaction equals the size of the record it leaves. With a 2D record, the rigid-class version holds: cost = (record modes)^(ω/2). With a 3D record, it can only be shown at the writing interface, through dissipation.

When the record domain is 2D, the structure-preserving discretisation (Zeitlin) works because the vorticity bracket on the sphere closes into the compact Lie algebras su(N). A rigidity argument (4 Dec 2026; `docs/CLOSURE_RIGIDITY.md` for the 2D-record case) asks the same question when the record domain is 3D.

**Statement.** Consider sequences of finite-dimensional compact-type Lie algebras with these properties:
- each receives a surjective, SO(4)-equivariant map from the divergence-free vector fields on S³;
- their brackets are consistent on every fixed Lie word;
- they converge in the L² norm.

No such sequence exists. On S², the same class contains exactly the Zeitlin family. In words: *a whole whose record domain is 3D admits no finite compact-type closure; with a 2D record domain it admits exactly one (Zeitlin's).*

**Sketch.**
- Divergence-free fields on S³ split into Spin(4) types (a,b) with |a − b| = 1, each occurring once.
- SO(4) is connected, so it acts by inner automorphisms. A parity rule on (a,b)⊗(a,b) then leaves only a short, bounded list: the semisimple part is one compact simple ideal of dimension at most 248 (classical ones: su(2), so(4), sp(6), so(9); g₂ is an exceptional example), or so(4) = su(2)⊕su(2). Only the Killing–Cartan list is used, not Dynkin's subalgebra classification.
- A bounded algebra cannot carry modes of arbitrarily high degree, so there is no converging family.

**Limits, stated plainly.**
- **Compact type is an assumption.** "Compact type" means a positive ad-invariant inner product. In 2D, enstrophy being a Casimir justifies it. In 3D nothing comparable does: helicity is indefinite, and enstrophy is not conserved.
- **What exists is non-compact.** The known 3D closures are non-compact-type; Modin–Preston's axisymmetric model is su(N) ⋉ u(N)_ab. So the honest form of the result is: *the compact-type route that makes Zeitlin work in 2D is structurally closed in 3D*.
- **The full connected SO(4) is needed.** Under one SU(2) factor alone, under SO(3), under O(4), or under a finite group, the argument fails.
- **Higher dimensions (computed for d ≤ 6 within a search box; general d unproved).** The same search on S⁴, S⁵ and S⁶ under SO(d+1) (`check/closure_sd_search.py`, results in `check/closure_sd_results.txt`) finds only bounded algebras. The largest are so(14), so(20) and so(27), all built on the (2,0,…) representation. The box is classical types only, at most 3 summands and dim V ≤ 200. Run on S², the search recovers the Zeitlin family. Within this class, S² is the only dimension with a growing family.
- **The torus is not a 3D/2D contrast.** Continuous translations on T³ give a no-go, but the same holds for T² in 2D, which is why Zeitlin's torus keeps only Z_N². The contrast is S² against S³.
- **S²×S¹ is open.**
- **Novelty is unknown.** No prior statement is known to us. Related mechanisms are Takhtajan's Nambu mechanics (CMP 160, 1994) and the non-associativity of fuzzy S³.

**Consequence for D1.** When the record domain is 3D, no analogue of Zeitlin's method exists in this class. So every DNS on a 3D domain, including every published Lyapunov count, is computed on a non-structure-preserving truncation of the record.

**The resolution study, reframed.** The resolution sweep compares the WHOLE (active unstable directions, D_KY) with the RECORD (resolved modes, ∝ (k_max)³). If the two separate as resolution increases at fixed Re, that is evidence that the whole and its record differ in size. If D_KY tracks the resolved-mode count, the count measures the record. Whether that truncation misses something the flow has is still the empirical question below.

D1 and D2 are the experiments we can run ourselves on a single workstation. D1 is the resolution study neither paper did. Whichever way it comes out, the result is informative.

## Not claimed

None of this shows that the simulations are wrong. They are a Galerkin shadow by construction, and the question is what that shadow omits. A converged D_KY that keeps scaling like Re^(2.35) would stand as a measurement the programme has to explain. In the record language: it would be a property of the flow, not of the grid.
