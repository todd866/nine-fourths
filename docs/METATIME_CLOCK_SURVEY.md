# Blow-up absorbed by metatime: a prior-art survey

4 December 2026. Ian Todd asked whether a registration clock can push a singularity out of registered time. This note is the literature check. It is not a theorem.

The claim under survey is this. A finite-rate record needs a registered time \(\tau\) with
\[
\frac{d\tau}{dt}\propto\text{registration demand}.
\]
Near a three-dimensional self-similar blow-up the demand is taken to scale as \((T_\*-t)^{-3/2}\), so \(\tau\to\infty\) as \(t\to T_\*\) from below, and the shadow never holds the singular field. The Giga–Kohn time \(-\log(T_\*-t)\) is named as the same law with demand exponent \(1\). An exterior view of Schwarzschild infall, \(t\approx-(1/\kappa)\log(T_\*-\tau_{\mathrm{proper}})\), is named as that same logarithm, with \(\kappa\) the surface gravity.

Two symbol warnings before the citations. In the Navier–Stokes sentence, \(t\) is the time that reaches \(T_\*\) in finite time and \(\tau\) is the clock that diverges. In the Schwarzschild formula as written above, the divergent clock is the exterior \(t\) and the finite clock is the infaller’s proper time. The logarithm matches after that swap. And the Schwarzschild logarithm is the approach to the horizon as seen from outside. It is not a parametrisation of the curvature singularity at \(r=0\), which does not lie in the causal past of future null infinity.

## What was opened

Crossref, OpenAlex, and Semantic Scholar were queried on 4 December 2026. The Indiana University Mathematics Journal page for the 1987 Giga–Kohn paper was opened. The arXiv API returned HTTP 429, so arXiv identifiers below are those carried by Semantic Scholar or OpenAlex records, not pages re-fetched from arXiv. Keyword searches in OpenAlex for a registration clock, a measurement clock scaled by degrees of freedom, and a self-similar registration time returned unrelated top hits; that is not a proof that no such paper exists. Abstracts were used where the databases returned them. Theorem statements for older papers are the statements those papers are cited for; the PDFs were not re-read. Anything still unchecked is marked.

DOIs for Landauer (1961), Margolus–Levitin (1998), Lloyd (2000), and Bekenstein (1981) are taken from `turbulence-ninefourths/metatime/CITATIONS_CHECKED.md` and were not re-queried.

## The exponent the claim is using

Leray’s backward self-similar ansatz for Navier–Stokes fixes the exponents by viscosity. With \(T_\*\) the putative blow-up time,
\[
u(x,t)=(T_\*-t)^{-1/2}\,U\bigl(x\,(T_\*-t)^{-1/2}\bigr),
\]
up to the conventional constant inside the square root (Leray, Acta Math. 63 (1934), 193–248, doi:10.1007/bf02547354). The length that carries the profile is \(\lambda(t)\sim(T_\*-t)^{1/2}\). The speed is \(\sim(T_\*-t)^{-1/2}\).

Resolve a region of fixed diameter \(L\) with cells of side \(\lambda(t)\). The cell count is
\[
N(t)\sim\bigl(L/\lambda(t)\bigr)^3\sim(T_\*-t)^{-3/2}.
\]
Set \(d\tau/dt=N(t)\). Then, with \(s=T_\*-t\),
\[
\int_{t}^{T_\*}(T_\*-r)^{-3/2}\,dr=\int_{0}^{s}u^{-3/2}\,du=\infty,
\]
because the antiderivative is proportional to \(u^{-1/2}\). Every laboratory instant before \(T_\*\) has finite \(\tau\). The singular instant does not.

The integral \(\int_0(T_\*-t)^{-\alpha}\,dt\) diverges at \(T_\*\) for every \(\alpha\ge 1\). Exponent \(1\) is the logarithm. Exponent \(3/2\) diverges more strongly. Three readings of “demand”, all for this same Leray scaling on a fixed domain, give three powers:

| What is counted per unit laboratory time | Power of \((T_\*-t)\) | Registered time up to \(T_\*\) |
| --- | --- | --- |
| Eddy turnovers, \(V/\lambda\sim(T_\*-t)^{-1}\) | \(-1\) | \(-\log(T_\*-t)\) |
| Cells in a fixed volume, \(N\sim(T_\*-t)^{-3/2}\) | \(-3/2\) | diverges as \((T_\*-t)^{-1/2}\) |
| A serial write of every cell at the turnover rate, \(N\cdot V/\lambda\) | \(-5/2\) | diverges |

The claim is the middle row. The Giga–Kohn time is the first row. If the only active region has diameter \(\sim\lambda\), the cell count in the similarity chart is \(O(1)\), and multiplying by the turnover rate returns the first row again.

Euler scaling is different, because there is no viscosity to fix \(\lambda\sim(T_\*-t)^{1/2}\). A Type I Euler blow-up has speed \(\sim(T_\*-t)^{-1}\) and length \(\sim(T_\*-t)\), so a fixed-domain cell count goes as \((T_\*-t)^{-3}\). A Type II Navier–Stokes blow-up shrinks faster than \((T_\*-t)^{1/2}\), so a fixed-domain cell count is larger than \((T_\*-t)^{-3/2}\). The exact power \(-3/2\) is the Leray, Type I, fixed-domain count.

## 1. Time reparametrisation that regularises a singularity

These constructions change the independent variable so that a singularity of the original equation becomes an ordinary point, an equilibrium at infinity, or the end of an infinite rescaled-time axis. None of them sets the new time equal to a count of resolved degrees of freedom.

**Sundman.** The three-body memoir is Karl F. Sundman, “Mémoire sur le problème des trois corps”, Acta Math. 36 (1913), 105–179, doi:10.1007/bf02422379. Crossref and OpenAlex both date that volume 1913. Henkel’s historical note dates the solution to 1909 and points to Sundman’s earlier papers in Acta Societatis Scientiarum Fennicae (arXiv:physics/0203001, doi:10.48550/arXiv.physics/0203001). The label “Sundman (1912)” was not returned by either database. The method replaces Newtonian time by a new independent variable in which, when the angular momentum is nonzero, binary collisions are regular points and the coordinates are analytic. The new time slows where a mutual distance vanishes. The point of the change is continuation through the collision, not an infinite unread record of an unresolved cascade. The explicit factor in \(dt\) was not copied from the memoir in this session.

**Levi-Civita.** Tullio Levi-Civita, “Sur la résolution qualitative du problème restreint des trois corps”, Acta Math. 30 (1906), 305–327, doi:10.1007/bf02418577, and “Sur la régularisation du problème des trois corps”, Acta Math. 42 (1920), 99–144, doi:10.1007/bf02404404. The planar regularisation is a conformal squaring of the collision plane together with a time change proportional to the distance from the collision, so that the collision becomes a regular point of an oscillator. A modern exposition of that transformation, the Kustaanheimo–Stiefel transformation, and radial inversion is Alessandra Celletti, “The Levi-Civita, KS and Radial-Inversion Regularizing Transformations”, Lecture Notes in Physics (2002), 25–48, doi:10.1007/3-540-48009-9_2. The chapter was not re-read.

**Poincaré compactification.** Poincaré’s study of polynomial planar vector fields by central projection onto a sphere, with infinity as the equator, begins in the 1881 memoir on curves defined by a differential equation. No DOI for that memoir was found. Enrique A. González Velasco, “Generic properties of polynomial vector fields at infinity”, Trans. Amer. Math. Soc. 143 (1969), doi:10.1090/s0002-9947-1969-0252788-8, states the construction and records that the field induced on the sphere by central projection does not extend to the equator until time is rescaled. Crossref’s page field for this article is broken (it reports a single page); the page range is not repeated here. The rescaling depends on the degree of the polynomial. It is not a count of modes.

**Giga–Kohn.** Yoshikazu Giga and Robert V. Kohn, “Asymptotically self-similar blow-up of semilinear heat equations”, Comm. Pure Appl. Math. 38 (1985), 297–319, doi:10.1002/cpa.3160380304; “Characterizing Blowup Using Similarity Variables”, Indiana Univ. Math. J. 36 (1987), no. 1, 1–40, doi:10.1512/iumj.1987.36.36001 (title and pages read from the journal’s article page; Crossref’s title field for this DOI is empty); “Nondegeneracy of blowup for semilinear heat equations”, Comm. Pure Appl. Math. 42 (1989), 845–884, doi:10.1002/cpa.3160420607. The similarity variables for a blow-up at time \(T_\*\) are
\[
y=\frac{x}{(T_\*-t)^{1/2}},\qquad s=-\log(T_\*-t).
\]
Then \(ds/dt=(T_\*-t)^{-1}\), which is demand exponent \(1\) in the table above. The logarithm is the choice that makes the rescaled equation autonomous: the chain rule on a parabolically shrinking length produces a drift \(\tfrac12 y\cdot\nabla\), with no leftover explicit time. It is fixed by the scaling symmetry of the heat equation. In these coordinates a blow-up is an orbit defined for all \(s\in[s_0,\infty)\), and an asymptotically self-similar blow-up is an orbit whose \(\omega\)-limit is a stationary profile. The solution is not thereby extended through \(T_\*\).

**Dynamical rescaling.** When the rate is not exactly self-similar, the scale \(\lambda(t)\) is left free and the time is advanced by something like \(\int dt/\lambda(t)^2\). For the focusing cubic nonlinear Schrödinger equation this was a numerical method in the 1980s: D. W. McLaughlin, G. C. Papanicolaou, C. Sulem, and P. L. Sulem, Phys. Rev. A 34 (1986), 1200–1210, doi:10.1103/PhysRevA.34.1200; M. J. Landman, G. Papanicolaou, C. Sulem, and P. L. Sulem, Phys. Rev. A 38 (1988), 3837–3843, doi:10.1103/PhysRevA.38.3837. The 1988 abstract states a two-dimensional rate \(\bigl(\log\log(T_\*-t)^{-1}/(T_\*-t)\bigr)^{1/2}\) and contrasts it with three dimensions. The phrase “dynamic rescaling” was not in the abstracts retrieved here; that these papers are the numerical source of the method is the usual attribution. The rigorous blow-up dynamics and rate bound for the mass-critical nonlinear Schrödinger equation are Frank Merle and Pierre Raphaël, Ann. of Math. 161 (2005), 157–222, doi:10.4007/annals.2005.161.157. The book-length survey of similarity variables across singularity formation is Jens Eggers and Marco Antonio Fontelos, *Singularities: Formation, Structure, and Propagation*, Cambridge University Press, 2015, doi:10.1017/cbo9781316161692. The book was not re-read. In all of this the reparametrisation is fixed by the equation’s scaling, which for a parabolic scale \(\lambda\sim(T_\*-t)^{1/2}\) is again exponent \(1\), even when a logarithmic correction multiplies \(\lambda\).

**Lapse collapse.** A coordinate time in general relativity can be chosen so that the slices stall before a singularity. Estabrook, Wahlquist, Christensen, DeWitt, Smarr, and Tsiang, “Maximally Slicing a Black Hole”, Phys. Rev. D 7 (1973), 2814–2817, doi:10.1103/PhysRevD.7.2814, is the standard maximal-slicing study of Schwarzschild. The lapse collapses and the coordinate evolution does not reach the singularity in finite slice time. The limiting-radius statement was not re-derived here. The stall is geometric. It is not a count of fluid degrees of freedom. The same geometry is the Schwarzschild half of the claim, written out in the next paragraph but one.

## 2. Navier–Stokes blow-up, and what is actually excluded

**The self-similar ansatz, and the no-go theorems.** Leray’s 1934 paper, cited above, introduces the self-similar blow-up profile and the global weak solutions now called Leray–Hopf solutions. J. Nečas, M. Růžička, and V. Šverák, “On Leray’s self-similar solutions of the Navier-Stokes equations”, Acta Math. 176 (1996), 283–294, doi:10.1007/bf02551584, exclude a nonzero Leray profile in \(L^3(\mathbb{R}^3)\). Tai-Peng Tsai, “On Leray’s Self-Similar Solutions of the Navier-Stokes Equations Satisfying Local Energy Estimates”, Arch. Rational Mech. Anal. 143 (1998), 29–51, doi:10.1007/s002050050099, removes the global \(L^3\) requirement and excludes a self-similar solution that satisfies the local energy inequality. Dongho Chae, “Nonexistence of asymptotically self-similar singularities in the Euler and the Navier–Stokes equations”, Math. Ann. 338 (2007), 435–449, doi:10.1007/s00208-007-0082-6, is the extension from exact self-similarity to asymptotic self-similarity; the function-space hypotheses were not re-read. The endpoint regularity theorem is L. Escauriaza, G. Seregin, and V. Šverák, Russian Math. Surveys 58 (2003), 211–250, doi:10.1070/rm2003v058n02abeh000609: boundedness in \(L^3\) up to \(T_\*\) rules out a blow-up, by a backward-uniqueness argument for the rescaled ancient solution.

These theorems bear directly on the exponent \(-3/2\). That power is the fixed-domain cell count of a Leray blow-up. In the classes Nečas–Růžička–Šverák and Tsai treat, that blow-up does not occur. A scale-adapted record of a profile that did occur would sit in the similarity chart, where the cell count is the complexity of \(U(y)\), not \((T_\*-t)^{-3/2}\).

Partial regularity is a different statement. L. Caffarelli, R. Kohn, and L. Nirenberg, “Partial regularity of suitable weak solutions of the Navier-Stokes equations”, Comm. Pure Appl. Math. 35 (1982), 771–831, doi:10.1002/cpa.3160350604, prove that the singular set of a suitable weak solution has one-dimensional parabolic Hausdorff measure zero. A singularity, if it exists, is a small set in spacetime. The theorem does not move it to infinite time.

**Forward self-similar solutions.** Hao Jia and Vladimír Šverák, Invent. Math. 196, 233–265, doi:10.1007/s00222-013-0468-x (OpenAlex records the year as 2013), construct large forward self-similar solutions and local-in-space estimates near the initial time. Forward self-similarity is large-data behaviour for \(t>0\), a solution that exists forward from singular data at the initial instant. A backward self-similar blow-up is the opposite time direction.

**Non-uniqueness of weak solutions.** Tristan Buckmaster and Vlad Vicol, Ann. of Math. 189 (2019), 101–144, doi:10.4007/annals.2019.189.1.3, prove non-uniqueness of finite-energy weak solutions. Dallas Albritton, Elia Brué, and Maria Colombo, Ann. of Math. 196 (2022), doi:10.4007/annals.2022.196.1.3, arXiv:2112.03116, exhibit two distinct Leray solutions with zero initial velocity and the same body force. Both results are about weak solutions. A smooth finite-time blow-up is a separate claim. The 2026 forced blow-up preprints below are about smooth solutions with a force; Albritton–Brué–Colombo is about two weak solutions sharing a force.

**Tao’s averaged equation.** Terence Tao, “Finite time blowup for an averaged three-dimensional Navier-Stokes equation”, J. Amer. Math. Soc. 29, no. 3, 601–674, doi:10.1090/jams/838, arXiv:1402.0290. Crossref dates the online issue 30 June 2015; the volume number in the usual citation is 29 (2016). The abstract’s theorem is finite-time blow-up for
\[
\partial_t u=\Delta u+\widetilde B(u,u),
\]
where \(\widetilde B\) is an average of the Euler bilinear term over rotations and Fourier multipliers of order zero, still energy-cancelling. The average is not the Navier–Stokes bilinear term. The abstract says the construction analyses an ODE system related to a dyadic Navier–Stokes model of Katz and Pavlović, and that any proof of global regularity for the true equation has to use some property of \(B\) that the average does not share. The abstract does not contain the words “fluid computer”. That name belongs to the surrounding exposition of the programme; it was not re-checked against the paper’s introduction in this session.

**Euler with a boundary, computer-assisted.** Guo Luo and Thomas Y. Hou, “Potentially singular solutions of the 3D axisymmetric Euler equations”, Proc. Natl. Acad. Sci. USA 111 (2014), 12968–12973, doi:10.1073/pnas.1405238111, is the numerical evidence: smooth axisymmetric Euler data with a boundary, a possible singularity away from the axis. Jiajie Chen, Thomas Y. Hou, and De Huang, “Asymptotically self-similar blowup of the Hou–Luo model for the 3D Euler equations”, Ann. PDE 8 (2022), doi:10.1007/s40818-022-00140-7, is a blow-up theorem for that model. The three-dimensional Euler result is Chen and Hou, “Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data”. Part I, the analysis, is arXiv:2210.07191 (Semantic Scholar date 13 October 2022). Part II, the rigorous numerics, is Multiscale Model. Simul. 23 (2025), 25–130, doi:10.1137/23m1580395, published online 6 January 2025. Part II still cites Part I as that preprint. An OpenAlex title search restricted to 2023–2026 found Part II and no journal version of Part I. Status on 4 December 2026: Part II is a published computer-assisted argument; Part I was not found as a journal article; the blow-up is for the two-dimensional Boussinesq equations and for three-dimensional axisymmetric Euler with a boundary and smooth finite-energy data. It is not a Navier–Stokes theorem, and the boundary is part of the result. The scaling is nearly self-similar Euler scaling, not the Leray power \(-3/2\).

**Forced Navier–Stokes, 2026.** These are preprints or deposits. None was refereed in the records found. Proofs were not checked. OpenAI’s own manuscript was not opened.

| Source | What it claims | Status found on 4 Dec 2026 |
| --- | --- | --- |
| Zhen Lei and Xiao Ren, arXiv:2609.35406 (28 Sep 2026), doi:10.48550/arXiv.2609.35406 | A readable account of the profile-construction part of an OpenAI manuscript “Finite Time Blowup for Navier-Stokes”. Approximately self-similar axisymmetric background, a divergence-form stress, a remainder flat in \(1-t\). The abstract says they claim no original mathematical contribution. | arXiv preprint. Not a journal article. |
| Lei and Ren, arXiv:2611.06869 (4 Nov 2026), doi:10.48550/arXiv.2611.06869 | Oscillatory pulses cancel the stress and leave a smooth force. A local solution of forced 3D incompressible Navier–Stokes with \(\limsup_{t\uparrow 1}\|u\|_{L^\infty}=\infty\). Again, no original contribution claimed. | arXiv preprint. |
| Lei and Ren, arXiv:2611.41379 (30 Nov 2026), doi:10.48550/arXiv.2611.41379 | A simplified proof of the same OpenAI result. From rest, bounded kinetic energy, finite dissipation, a Type II singularity at \((t,x)=(1,0)\). The force is smooth, compactly supported, and flat to all orders at that point. A restart gives smooth nonzero data and a uniformly small force, still a force. | arXiv preprint. The abstract calls the rate Type II, so the fixed-grid count is not \((T_\*-t)^{-3/2}\). |
| Ali Bouzekri, arXiv:2611.31565 (23 Nov 2026) | Four regularity criteria for forced Navier–Stokes. The abstract says the OpenAI forced blow-up violates each hypothesis. Violating a sufficient condition for regularity is consistent with a blow-up; it is not an independent construction. | arXiv preprint. Not found in the Crossref query used here. |
| OpenAI, “Finite Time Blowup for Navier-Stokes”, described as a September 2026 manuscript | Lei–Ren treat it as the source they are exposing. Matthew Arthur Carlo, Zenodo, doi:10.5281/zenodo.22768363, says the announcement claimed a Millennium-problem resolution and that the linked paper was an Euler blow-up, later the only paper left on the page. | Primary manuscript not opened when this survey was written (4 Dec). Update, 22 Dec 2026: statements (C) and (D) are proved in Lean on Formal Conjectures' statements, and this repository's rebuild passed Comparator with the Lean and nanoda kernels on 18 Dec (`external/openai-navier-stokes`, docs/EXTERNAL_RESULTS.md); Clay says the problem "has apparently been settled", with no prize decision. The unforced statements (A) and (B) stay open. |
| Tayfun Er, SSRN, doi:10.2139/ssrn.7462678, Crossref record created 17 Sep 2026 | A blow-up construction for periodic 3D Navier–Stokes. The abstract does not identify the result with the OpenAI manuscript. | SSRN preprint. Not assessed. |
| Levent Alpöge and Tristan Buckmaster, 2026 | Named in this repository’s `OBJECTIONS.md` as an unforced blow-up claim, incomplete at posting on 20 November 2026. A Zenodo visualization (Zeynep Azra Sezgin, doi:10.5281/zenodo.24539275) describes a “19-arm” spiral in their preprint and is not a proof. | The manuscript was not found in Crossref or OpenAlex. Update, 22 Dec 2026: it is at github.com/tristanbuckmaster/navier-stokes (20 Nov 2026); its Lean result `breakdown_on_space` assumes `PeriodicSimilarityProfileExists`, whose certificate is unreleased, so unforced blowup stays open (docs/EXTERNAL_RESULTS.md). |

## 3. Blow-up called unphysical because a cutoff arrives first

This is a different conclusion from the claim. The equation is replaced, or declared outside its range, before \(T_\*\). The clock is left alone.

The classical cutoff is viscosity, at the Kolmogorov scale. Dmytro Bandak, Nigel Goldenfeld, Alexei A. Mailybaev, and Gregory L. Eyink, “Dissipation-range fluid turbulence and thermal noise”, Phys. Rev. E 105, 065113 (2022), doi:10.1103/PhysRevE.105.065113, arXiv:2107.13954, argue that thermal fluctuations are already order-one at about that scale, several orders of magnitude above the mean free path. The abstract’s conclusion is that deterministic incompressible Navier–Stokes is the wrong equation in the dissipation range, and that the Landau–Lifshitz fluctuating equation is the right one; Kraichnan’s exponentially decaying deterministic spectrum is replaced by thermal equipartition just below the Kolmogorov length. The same four authors, “Spontaneous Stochasticity Amplifies Even Thermal Noise to the Largest Scales of Turbulence in a Few Eddy Turnover Times”, Phys. Rev. Lett. 132, 104002 (2024), doi:10.1103/PhysRevLett.132.104002, is the paper whose title states the amplification. The 2022 paper is thermal noise at the dissipation scale. The phrase in the task, “thermal noise and spontaneous stochasticity”, splits across these two papers.

The information bounds sit in the same family. They limit how much can be recorded in a region, or how fast a physical device can change state. They were not found, in the searches above, to be used as a clock that integrates fluid degrees of freedom out to infinite time. The checked citations are: Rolf Landauer, IBM J. Res. Dev. 5 (1961), 183–191, doi:10.1147/rd.53.0183; Jacob D. Bekenstein, Phys. Rev. D 23 (1981), 287–298, doi:10.1103/PhysRevD.23.287; Norman Margolus and Lev B. Levitin, Physica D 120 (1998), 188–195, doi:10.1016/S0167-2789(98)00054-2; Seth Lloyd, Nature 406 (2000), 1047–1054, doi:10.1038/35023282. Lloyd’s bound grows with the energy available to the computer. A blow-up that dumps more energy into small scales makes that bound looser, which is the opposite of a stall, unless a separate argument says the record’s cost diverges faster than the available operations. That argument was not found in these four papers.

## 4. Clocks that slow near a horizon or a singularity

**The frozen collapse.** J. R. Oppenheimer and H. Snyder, “On Continued Gravitational Contraction”, Phys. Rev. 56 (1939), 455–459, doi:10.1103/PhysRev.56.455, show that a distant observer sees the collapsing surface slow without limit as it approaches its gravitational radius. Exterior Schwarzschild time to the horizon is infinite. Proper time of the infaller to the horizon, and onward to \(r=0\), is finite.

The logarithmic form in the claim is the time at which an outside observer receives the infaller’s signals. J. M. Bardeen, B. Carter, and S. W. Hawking, “The four laws of black hole mechanics”, Comm. Math. Phys. 31 (1973), 161–170, doi:10.1007/bf01645742, define the surface gravity. For Schwarzschild in geometric units, \(\kappa=1/(4M)\). Radial fall from rest at infinity has conserved energy \(1\), so \(dr/d\tau\to-1\) at the horizon and \(r-2M\) is proportional to \(T_\*-\tau_{\mathrm{proper}}\). Proper distance to the horizon vanishes as the square root of that difference, and the Schwarzschild time on the worldline diverges as \(-2M\log(T_\*-\tau_{\mathrm{proper}})=-(1/(2\kappa))\log(T_\*-\tau_{\mathrm{proper}})\). An outgoing ray from the same event picks up a tortoise delay of the same leading size. The reception time at fixed \(r\) therefore diverges as
\[
t\approx-\frac1\kappa\log(T_\*-\tau_{\mathrm{proper}}).
\]
The coefficient \(1/\kappa\) is for this geodesic, seen from outside. A different energy changes the numerical factor in front of the logarithm; the power of the logarithm stays \(1\). The formula was derived for this note from those geodesic identities. It was not copied from Bardeen–Carter–Hawking. The cause is the redshift. The event in the logarithm is horizon crossing, as seen from outside.

**A later object with the same nickname.** Ram Brustein, A. J. M. Medved, and Tamar Simhon, “Black holes as frozen stars”, Phys. Rev. D 105, 024019 (2022), doi:10.1103/PhysRevD.105.024019, and the regular-coordinate follow-up in Fortschr. Phys. (2023), doi:10.1002/prop.202300188, construct a black-hole mimicker whose interior has maximally negative radial pressure, with each spherical shell a surface of infinite redshift. The abstract presents it as a classical geometry standing in for a highly entropic string configuration. It is a proposed regular substitute for a black hole. It is not the 1939 freezing of a collapse in exterior time, and it is not a registration count.

**Page–Wootters.** Don N. Page and William K. Wootters, “Evolution without evolution: Dynamics described by stationary observables”, Phys. Rev. D 27 (1983), 2885–2892, doi:10.1103/PhysRevD.27.2885. The total state is stationary. Change is correlation between a subsystem and a clock subsystem. The paper does not discuss singularities, and it does not scale the clock rate by the number of degrees of freedom the clock must resolve.

**Thermal time.** Alain Connes and Carlo Rovelli, “Von Neumann algebra automorphisms and time-thermodynamics relation in generally covariant quantum theories”, Class. Quantum Grav. 11 (1994), 2899–2917, doi:10.1088/0264-9381/11/12/007. The flow of time is the modular automorphism group of the algebra of observables in a given state. Carlo Rovelli and Matteo Smerlak, “Thermal time and Tolman–Ehrenfest effect: ‘temperature as the speed of time’”, Class. Quantum Grav. 28 (2011), 075007, doi:10.1088/0264-9381/28/7/075007. Their abstract’s identity is that, in equilibrium, temperature is the rate of thermal time with respect to proper time. The rate depends on the state, through the temperature. It does not depend on a count of resolved fluid modes. For a black-hole equilibrium state the modular flow reproduces a geometric Killing time, which is the redshifted time of the previous paragraphs, still at exponent \(1\), still not a cell count.

**A singularity that depends on the clock.** Mark J. Gotay and Jacques Demaret, “Quantum cosmological singularities”, Phys. Rev. D 28 (1983), 2402–2413, doi:10.1103/PhysRevD.28.2402. In the quantised cosmological models they study, whether the model is singular depends on which geometric quantity is used as the internal time. This is the closest theorem found to “the singularity moves when the clock changes”. The clocks are cosmological observables. They are not registration demand. The PDF was not re-read; the statement here is the result the paper is cited for.

**Infinite structure inside finite time.** V. A. Belinskiǐ, I. M. Khalatnikov, and E. M. Lifshitz, “Oscillatory approach to a singular point in the relativistic cosmology”, Advances in Physics 19 (1970), 525–573, doi:10.1080/00018737000101171, give the oscillatory approach to a cosmological singularity: infinitely many Kasner epochs, and a finite proper time to the singularity. Mark Hogarth, “Non-Turing Computers and Non-Turing Computability”, PSA 1994, doi:10.1086/psaprocbienmeetp.1994.1.193018, defines Malament–Hogarth spacetimes, in which a curve of infinite proper time fits into the causal past of a single event, so that infinitely many computational steps complete in a finite span of an observer’s time. The abstract states that consequence. Both results are geometry in which a diverging count of structured events does not force the relevant physical time to diverge.

**A 2026 gravitational version of the conclusion.** Ricardo Teixeira, “Kinematic Freezing: How Extreme Gravitational Time Dilation Prevents Finite-Time Blowup in the 3D Navier-Stokes Equations”, Zenodo, doi:10.5281/zenodo.23700850, argues from the ADM lapse that coordinate time stalls where the lapse collapses, and calls the result a theorem that Navier–Stokes blow-up does not occur in finite coordinate time. The deposit was not checked. The mechanism in the abstract is gravitational time dilation. It is not a registration clock.

## (a) Has anyone proposed this clock?

No paper retrieved here states the proposal in the form asked: that the physical clock is a registration or measurement clock whose rate scales with the number of resolved degrees of freedom, and that a singularity is thereby pushed to infinite registered time.

The ingredients are old, and they are in different papers.

- Time reparametrisation can move a singularity to infinity or through a regular point: Sundman, Levi-Civita, Poincaré compactification, Giga–Kohn, dynamical rescaling, maximal slicing.
- The specific function \(-\log(T_\*-t)\) is the Giga–Kohn time, and it is also the exterior Schwarzschild time of horizon approach, up to the factor \(1/\kappa\) and the swap of symbols noted at the top.
- A change of clock can change whether a cosmological model is called singular: Gotay and Demaret.
- A state-dependent rate of time, temperature against proper time, is thermal time: Connes–Rovelli and Rovelli–Smerlak.
- Continuum blow-up can be called unphysical because thermal noise, or a molecular cutoff, or an entropy bound, arrives while the field is still smooth: Bandak–Goldenfeld–Mailybaev–Eyink, and the information bounds cited above.
- Infinite oscillations, or infinite computation, can fit into a finite geometric time: Belinskiǐ–Khalatnikov–Lifshitz, Malament–Hogarth.

None of those authors writes \(d\tau/dt\) proportional to a three-dimensional cell count. OpenAlex keyword searches did not put such a paper in the top ranks. That search is fuzzy, and it was not a complete literature sweep.

Inside this repository, `OBJECTIONS.md` §8 records an earlier reading, `read:blowup-time`, in which registered time slows because structure is forced below the scale that can be registered, and the coordinate used for that reading is \(s=-\log(T-t)\). That is exponent \(1\). It is this programme’s reading, not an independent paper, and it does not state the power \(-3/2\).

## (b) Which part is new?

The new part, on the evidence gathered, is the identification of registered time with the integral of registration demand, together with the concrete demand
\[
\frac{d\tau}{dt}\propto(T_\*-t)^{-3/2}
\]
for a three-dimensional self-similar blow-up, and the dictionary that sorts older reparametrisations by that exponent: Giga–Kohn and the exterior Schwarzschild logarithm as exponent \(1\), the fixed-domain Leray cell count as exponent \(3/2\).

The conclusion “\(\tau\to\infty\) before \(T_\*\)” is then an integral test. It is new as a reading of that particular integrand. The same qualitative divergence already holds for the exponent-\(1\) clocks, which are not new. What those older clocks do not say is that the physical tick is one tick per resolved degree of freedom.

## (c) The strongest objection

The power \(-3/2\) is the number of cells in a fixed laboratory volume at the Leray scale. It is not an invariant of the blow-up, and in the class where that blow-up is understood it does not occur.

A registrar who uses the similarity coordinates \((y,s)\) of a Leray profile records a field \(U(y)\) whose descriptive cost stays finite if \(U\) stays regular, while \(s=-\log(T_\*-t)\) already runs to infinity. Nečas–Růžička–Šverák and Tsai say that this profile is zero for an \(L^3\) solution and for a solution that satisfies the local energy inequality. The blow-ups actually claimed in 2022–26 are on different scalings: Chen–Hou is nearly self-similar Euler with a boundary, and the Lei–Ren account of the OpenAI example is a forced Type II Navier–Stokes singularity. Neither is a source of the equality \(N(t)\sim(T_\*-t)^{-3/2}\).

The integral test is also easy to satisfy for a reason that does not select this clock. Any \(d\tau/dt\) that blows up at least as fast as \((T_\*-t)^{-1}\) sends \(\tau\) to infinity at \(T_\*\). Turnovers, cell counts, and serial writes do it at three different powers. Calling one of them the physical clock is a further postulate. Sundman’s change of time does more than diverge: the transformed vector field extends through the collision. The cell-count integral regrades the approach to \(T_\*\). At every finite \(\tau\) the field is smooth, and \(\|u\|\) is unbounded as \(\tau\to\infty\). That end of the \(\tau\)-line is still a singularity of the solution, now placed at infinity. The shadow has no last tick at which the singular field is written. The equation has not been regularised.

A bounded write rate in laboratory time does not reproduce the postulate. If \(d(\text{writes})/dt\le B<\infty\), then a registered time that merely counts writes stays finite up to \(T_\*\). The proportionality \(d\tau/dt\propto(T_\*-t)^{-3/2}\) is unbounded in \(t\). The finite rate has to be a rate per unit \(\tau\), with \(\tau\) defined so that the bound holds. That definition is the claim.

Belinskiǐ–Khalatnikov–Lifshitz is the external counterexample to the step “a diverging count of structured events cannot fit into a finite physical time”. Their oscillatory singularity has infinitely many epochs and a finite proper time. Proper time is not this registered time. The example shows that the divergence has to be tied to a specified clock, and that geometry already contains clocks for which the tie fails.

## What remains unchecked

- OpenAI’s manuscript and the September 2026 announcement page.
- The Alpöge–Buckmaster manuscript.
- The proofs in Lei–Ren, Bouzekri, Er, Teixeira, and Carlo.
- PDFs of Sundman, Levi-Civita, Giga–Kohn, Leray, Nečas–Růžička–Šverák, Tsai, Chae, Eggers–Fontelos, and Gotay–Demaret. The similarity variables, the Leray exponents, the \(L^3\) and local-energy exclusions, and the Gotay–Demaret clock dependence are stated as those papers are standardly cited.
- A systematic search beyond the databases and keywords named above. Absence from the top of an OpenAlex keyword search is weak evidence.
