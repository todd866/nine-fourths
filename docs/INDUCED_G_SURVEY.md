# Induced Newton constant: prior art

4 December 2026. Survey of one idea against the papers named below. The idea is Ian Todd’s, stated the same day: renormalisation hides the infinite-dimensional substrate in every interaction except gravity, and there Newton’s constant reads out the substrate’s mode count, because horizon entanglement entropy scales as area over \(\varepsilon^{2}\) and that is the same divergence that renormalises \(G_N\).

In this repository the thermodynamic relation is already formalised, and \(\eta\) is an assumption. `Unification/Jacobson.lean` defines `newtonG ħ η = 1 / (4 * ħ * η)` and proves, for an input \(\eta > 0\), that Clausius balance on local Rindler horizons is equivalent to Einstein’s equation with that coupling (`couplingConstant_eq_eight_pi_newtonG`, `clausius_iff_einstein_standard`). `docs/JACOBSON.md` records the same status: the entropy-area law is an input. `Unification/Chain.lean` rewrites the Clausius balance using signed entropy in bit units. `horizonBitDensity` is \(\eta / \ln 2\) bits per unit area, and `bridge_three_horizon_gravity` equates the horizon flux to the linear function `minHeat` evaluated on \(\eta\,\delta A/\ln 2\) at the local Unruh temperature. The bit density is still computed from the input \(\eta\). `Unification/WriteRate.lean` bounds the time to joint orthogonality, `write_time_ge`: \(t \ge \pi \hbar / (2\,\Delta E)\). `Unification/RecordPrice.lean` bounds the heat of a steady finite-memory registrar: at least one \(k_B T \ln 2\) per reset. Neither file defines a length, a mode density, or \(G_N\).

What was opened is listed at the end. A claim not taken from an opened page is marked unconfirmed.

## 1. Sakharov (1967 / 1968)

English reprint: A. D. Sakharov, “Vacuum Quantum Fluctuations in Curved Space and the Theory of Gravitation”, *General Relativity and Gravitation* **32**, 365–367 (2000), [doi:10.1023/A:1001947813563](https://doi.org/10.1023/A:1001947813563). Jacobson (1994) and Visser (2002) cite the translation *Sov. Phys. Dokl.* **12**, 1040 (1968). Visser also cites *Dokl. Akad. Nauk Ser. Fiz.* **177**, 70, and dates that volume 1968. The Russian issue was not opened here, so the year printed on it is unverified. There is no arXiv id.

The reading used below is Matt Visser, “Sakharov’s induced gravity: a modern perspective”, *Mod. Phys. Lett. A* **17**, 977–992 (2002), [arXiv:gr-qc/0204062](https://arxiv.org/abs/gr-qc/0204062), [doi:10.1142/S0217732302006886](https://doi.org/10.1142/S0217732302006886). Visser says the original is three pages and four formulas. Those four formulas were not transcribed from the reprint. Equation (29) below is Visser’s reconstruction of the interpretation, not a quotation of Sakharov.

**Shows.** One-loop quantum field theory on a classical Lorentzian background produces an effective action containing a cosmological term, an Einstein–Hilbert term, and curvature-squared terms, whether or not those terms were present at tree level. With a proper-time cutoff \(\kappa\), Visser’s regulated expressions are

\[
\Lambda = \Lambda_0 - \frac{1}{32\pi^{2}}\,\mathrm{str}\!\left[\frac{\kappa^{4}}{2} - m^{2}\kappa^{2} + \frac{m^{4}}{2}\ln\frac{\kappa^{2}}{m^{2}}\right] + \text{finite},
\]

\[
\frac{1}{G} = \frac{1}{G_0} - \frac{1}{2\pi}\,\mathrm{str}\!\left[k_1\kappa^{2} - k_1 m^{2}\ln\frac{\kappa^{2}}{m^{2}}\right] + \text{finite}.
\]

The supertrace sums species and weights fermions with a minus sign. The Seeley–DeWitt weights \(k_1\) depend on spin and on the non-minimal coupling. In Visser’s table a minimal scalar has \(k_1 = 1/6\), a conformal scalar has \(k_1 = 0\), a Dirac spinor has \(k_1 = -1/3\), and a massless spin-1 field has \(k_1 = -2/3\). His caption says the statistics minus is included in the supermultiplet rows. It does not say that the Dirac entry is to be multiplied by a further minus before it is inserted into \(\mathrm{str}[k_1]\). The entry is reported here as tabulated.

Visser’s account of Sakharov’s reading is: set the tree-level constants to zero, take one loop to dominate, take dimensionless numbers to be of order one, put the cutoff at the Planck scale, and set aside \(\Lambda\) and the curvature-squared couplings. The Newton constant is then induced,

\[
\frac{1}{G} \approx -\frac{1}{2\pi}\,\mathrm{str}[k_1]\,\kappa^{2}, \qquad \mathrm{str}[k_1] \approx -1.
\]

So, on that reading, \(1/G\) is fixed by the cutoff and by a spectral combination \(\mathrm{str}[k_1]\), not by a universal count of modes.

**Does not show.** Sakharov, as reconstructed by Visser, does not derive \(G\) from horizon entanglement, does not mention an area law, and does not say that renormalisation conceals a substrate in every other coupling. The same loop induces \(\Lambda\) at order \(\kappa^{4}\). Visser’s formula for that term is set to the observed value by taking \(\mathrm{str}[I] \approx 0\) by hand. Pauli’s finiteness conditions, which Visser records from the 1950–51 lectures, set \(\mathrm{str}(k_1) = 0\) and remove the quadratic divergence in \(1/G\) entirely; \(G\) is then a finite mass logarithm plus a bare term. That route contradicts one-loop dominance. Visser also notes that zeta-function and dimensional regularisation hide the power divergences the Sakharov reading uses.

## 2. Area-law entropy: Bombelli–Koul–Lee–Sorkin (1986) and Srednicki (1993)

Luca Bombelli, Rabinder K. Koul, Joohan Lee, and Rafael D. Sorkin, “A Quantum Source of Entropy for Black Holes”, *Phys. Rev. D* **34**, 373–383 (1986), [doi:10.1103/PhysRevD.34.373](https://doi.org/10.1103/PhysRevD.34.373). No arXiv id. The article itself was not opened. The abstract on INSPIRE, sourced there to APS, says: a quantum field on a black-hole background defines an effective density matrix whose statistical entropy contributes to the black-hole entropy; in a simplified case that contribution is finite and proportional to the area; the same calculation gives the entropy of a real Gaussian density matrix.

Mark Srednicki, “Entropy and Area”, *Phys. Rev. Lett.* **71**, 666–669 (1993), [arXiv:hep-th/9303048](https://arxiv.org/abs/hep-th/9303048), [doi:10.1103/PhysRevLett.71.666](https://doi.org/10.1103/PhysRevLett.71.666). This text was read.

**Shows.** For one free massless scalar in its ground state, the von Neumann entropy of the exterior of an imaginary sphere is proportional to the area of the sphere, not to its volume. The argument that it cannot scale with volume is that the interior and exterior reductions have the same nonzero eigenvalues, so they have the same entropy, and the only geometric feature they share is the boundary. A dimensionful scale is required. With an ultraviolet cutoff \(M\) and an infrared cutoff \(\mu\), Srednicki expects a function of \(M^{2} A\), and then shows

\[
S = \kappa M^{2} A,
\]

where \(\kappa\) depends only on how \(M\) is defined. On a radial lattice of 60 sites the numerical fit is \(S = 0.30\, M^{2} R^{2}\), independent of the infrared box for radii up to half the box. He compares this with \(S_{\mathrm{BH}} = \tfrac{1}{4} M_{\mathrm{Pl}}^{2} A\): the flat-space entropy has the right order of magnitude if \(M\) is of order the Planck mass. The boundary in the calculation is imaginary and need not be dynamical.

His note added, written after he had seen Bombelli, Koul, Lee, and Sorkin, says they obtained an equivalent entropy for coupled oscillators, and that their argument for a quantum field is proportional to area only when the field is heavy enough that its Compton wavelength is much smaller than \(R\). That sentence is Srednicki’s report. It was not re-checked against their text.

**Does not show.** Neither paper equates the coefficient to \(1/(4G)\). Srednicki’s \(\kappa\) is an artefact of the cutoff definition; the lattice fit is not \(\tfrac{1}{4} M^{2} A\). The calculation is one massless scalar in flat space, or, for Bombelli et al., a simplified model whose continuum massless limit is not established by the abstract. There is no renormalisation of \(G_N\), no species sum, and no statement that the same divergence is the Einstein–Hilbert counterterm.

## 3. Susskind and Uglum (1994)

Leonard Susskind and John Uglum, “Black Hole Entropy in Canonical Quantum Gravity and Superstring Theory”, *Phys. Rev. D* **50**, 2700–2711 (1994), [arXiv:hep-th/9401070](https://arxiv.org/abs/hep-th/9401070), [doi:10.1103/PhysRevD.50.2700](https://doi.org/10.1103/PhysRevD.50.2700). The abstract and the publication record were read. The derivation was not redone from the paper.

**Shows.** For a free scalar on a fixed eternal Schwarzschild background, in the infinite-mass limit, the entropy per unit area diverges quadratically at the horizon. Those quantum corrections to the entropy per unit area are equivalent to the quantum corrections to the gravitational coupling. In superstring theory the entropy per unit area is finite to all orders in perturbation theory. The configurations that supply the classical piece are open superstrings with both ends on the horizon. The abstract ties this to the information problem; it does not claim to have solved it.

**Does not show.** The abstract does not say that the measured low-energy \(G_N\) equals a mode count. In field theory the divergence is absorbed into the coupling. In string theory the result is finite, so there is no leftover \(\varepsilon\) to read. Species dependence, non-minimal couplings, and the sign of the induced term are outside the abstract. Jacobson (1994) cites this preprint as the argument that \(G\) and the entanglement entropy are renormalised by the same fluctuations.

## 4. Jacobson (1994, 1995, 2012, 2016)

### 1994, induced gravity and entanglement

Ted Jacobson, “Black Hole Entropy and Induced Gravity”, [arXiv:gr-qc/9404039](https://arxiv.org/abs/gr-qc/9404039), [doi:10.48550/arXiv.gr-qc/9404039](https://doi.org/10.48550/arXiv.gr-qc/9404039). INSPIRE record 37806 has this e-print and no journal entry. The essay was read.

**Shows.** Entanglement entropy across a horizon diverges in continuum field theory. A short-distance cutoff \(L_c\) makes it finite, and a Planckian cutoff makes it of order the Bekenstein–Hawking entropy. He names the species problem: at fixed Planck length the entanglement entropy grows with the number of fields, while \(A/(4 L_{\mathrm{Pl}}^{2})\) appears not to. Adjusting the cutoff by hand to restore the area law would be artificial. His resolution is that the cutoff stays fixed and the Planck length depends on the species, because the same fluctuations renormalise \(G\). The local effective action has divergent coefficients \(a_0 \sim L_c^{-4}\), \(a_1 \sim L_c^{-2}\), \(a_2 \sim \ln L_c\). The leading horizon contribution to the entanglement entropy is \(4\pi \hbar a_1 A\), the Bekenstein–Hawking form with \(\hbar a_1\) in place of \(1/(16\pi G)\). The entropy of the fields therefore contributes to \(A/(4\hbar G_{\mathrm{ren}})\) in proportion to their contribution to \(1/G_{\mathrm{ren}}\), independently of the number of fields and of their interactions, on the reasoning in the essay. If the whole gravitational action is induced in Sakharov’s sense, the black-hole entropy is entirely entanglement entropy. If a bare Einstein term remains, the entropy is a hybrid of entanglement and whatever a bare term means.

**Does not show.** The essay does not compute \(a_1\) species by species, and it does not claim the result for non-minimal couplings; those enter the later papers. It does not set \(L_c\) by a heat or a write rate. It assumes a cutoff that preserves the use of a generally covariant local action, and it notes that a covariance-breaking cutoff need not produce only covariant counterterms. “Substrate” is not the word he uses. The quantity he identifies with \(1/G_{\mathrm{ren}}\) is the entanglement per unit area of the quantum fields that induce the action.

### 1995, the equation of state

Ted Jacobson, “Thermodynamics of Spacetime: The Einstein Equation of State”, *Phys. Rev. Lett.* **75**, 1260–1263 (1995), [arXiv:gr-qc/9504004](https://arxiv.org/abs/gr-qc/9504004), [doi:10.1103/PhysRevLett.75.1260](https://doi.org/10.1103/PhysRevLett.75.1260). The paper was read. This is the argument formalised in `Unification/Jacobson.lean`.

**Shows.** Assume local equilibrium, Unruh temperature \(T = \hbar\kappa/(2\pi)\), heat equal to the boost-energy flux across a local Rindler horizon, and an entropy proportional to area, \(dS = \eta\,\delta A\). Raychaudhuri focusing at vanishing expansion and shear, plus \(\delta Q = T\, dS\) for every null direction, gives

\[
R_{ab} - \tfrac{1}{2} R g_{ab} + \Lambda g_{ab} = \frac{2\pi}{\hbar\eta}\, T_{ab}.
\]

He then writes: the constant \(\eta\) determines Newton’s constant as \(G = (4\hbar\eta)^{-1}\). That is the repository identity `newtonG`. He is explicit that \(\eta\) is not fixed by the argument. A microscopic theory might later compute it from a fundamental length. He also says why one might expect the area law: with a cutoff length \(\ell_c\), vacuum entanglement across a horizon is finite and proportional to area in units of \(\ell_c^{2}\), provided the curvature radius is much larger than \(\ell_c\). Thermodynamic consistency then requires \(\ell_c\) of order the Planck length, because \(\eta^{-1/2}\) is twice \((\hbar G)^{1/2}\). Subleading dependence of the entropy on curvature produces subleading field equations. \(\Lambda\) is not determined.

**Does not show.** The 1995 paper does not derive \(\eta\) from a mode count. Setting \(\ell_c\) to the Planck length after \(G = (4\hbar\eta)^{-1}\) and \(\eta \sim 1/\ell_c^{2}\) is a consistency condition, not an independent measurement of \(G\). He declines to use the holographic bound as support, because that support then came from black-hole thermodynamics and would be circular. The repository copies this logical order: \(\eta\) in, \(G_N\) out.

### 2012, entropy density and the species count

Ted Jacobson, “Gravitation and vacuum entanglement entropy”, *Int. J. Mod. Phys. D* **21**, 1242006 (2012), [arXiv:1204.6349](https://arxiv.org/abs/1204.6349), [doi:10.1142/S0218271812420060](https://doi.org/10.1142/S0218271812420060). The essay was read. It is included because it is the place he states the relation in the form the idea needs, and then states why a species count does not automatically supply it.

**Shows.** If the entropy per unit area \(\alpha\) of every local causal horizon is finite, and if \(\delta S = \delta Q/T\) holds, the geometry is dynamical and Einstein’s equation follows, with

\[
G = \frac{1}{4\hbar\alpha}.
\]

Finiteness of the entanglement is doing the work: a theory with no gravity can have infinite horizon entropy, and the finiteness assumption implies gravity. He then asks whether \(\alpha \sim N/\ell_c^{2}\) reproduces the low-energy Newton constant \(G_0\). Replacing \(G\) by a running coupling \(G(G_0,\ell,N)\), the cutoff condition \(\ell_c^{2} = \hbar G(G_0,\ell_c,N)\) yields \(S \sim NA/\ell_c^{2}\), which scales as the Bekenstein–Hawking entropy only if

\[
\frac{N}{\ell_c(G_0,N)^{2}} \sim \frac{1}{\hbar G_0}.
\]

He says this is plausible because \(N\) species each contribute to the low-energy action, and that it makes sense only if that action is entirely induced.

**Does not show.** He says the species argument is incomplete. The theory is strongly coupled at the cutoff. \(N\) fluctuating fields might weight the fluctuation energy by an extra \(\sqrt{N}\) and change the scaling. Non-minimally coupled fields of one sign, and gauge and graviton fields as treated by the methods he cites, push the running of \(G\) the other way. The bare term need not vanish: “there is no apparent reason to suppose that it must be so.” A hard cutoff at a fixed proper length also picks a frame. He cites the results that Lorentz violation of that kind conflicts with the generalised second law. His own conclusion in the essay is that the thermodynamic identity equates a finite horizon entropy to \(A/(4\hbar G_0)\) whatever the ultraviolet physics, and that this identity does not extend to higher-curvature corrections when the only ultraviolet length is the Planck length.

### 2016, entanglement equilibrium

Ted Jacobson, “Entanglement Equilibrium and the Einstein Equation”, *Phys. Rev. Lett.* **116**, 201101 (2016), [arXiv:1505.04753](https://arxiv.org/abs/1505.04753), [doi:10.1103/PhysRevLett.116.201101](https://doi.org/10.1103/PhysRevLett.116.201101). Only the abstract of the published version (v4) was read.

**Shows, from the abstract.** Entanglement entropy in small geodesic balls is assumed maximal at fixed volume, in a locally maximally symmetric vacuum. For first-order variations of the local vacuum of conformal fields, that stationarity holds if and only if the Einstein equation holds. For nonconformal fields the same conclusion needs a conjecture about the variation of the entanglement entropy. The comment line says the derivation is only for first-order variations of the quantum-field vacuum, and that the curvature of the local reference geometry depends on the ball radius.

**Does not show, on the pages opened.** The abstract does not contain \(G = 1/(4\hbar\eta)\), a cutoff, or a species count. Those remain in the 1995 and 2012 papers. The body of the 2016 paper was not opened, so any formula in the body is unconfirmed here.

## 5. Later work

### Solodukhin’s review

Sergey N. Solodukhin, “Entanglement entropy of black holes”, *Living Rev. Relativity* **14**, 8 (2011), [arXiv:1104.3712](https://arxiv.org/abs/1104.3712), [doi:10.12942/lrr-2011-8](https://doi.org/10.12942/lrr-2011-8). The review text was read at the sections cited by equation number.

**Area law, and what “universal” means there.** For a wide class of Lorentz-invariant propagators, the entropy of a planar cut is proportional to area for any function \(F(p^{2})\) in the wave operator. The degree of the divergence depends on \(F\). The entropy remains ultraviolet divergent even when the coincidence limit of the two-point function is finite. In \(d\) dimensions the leading divergence of a minimally coupled scalar is

\[
S = \frac{1}{6(d-2)(4\pi)^{(d-2)/2}}\frac{A}{\varepsilon^{d-2}}.
\]

In four dimensions the scalar result is

\[
S = \frac{A}{48\pi\varepsilon^{2}} - \frac{1}{144\pi}\int_{\Sigma}\left(R + 6X - \tfrac{1}{5}(R_{ii} - 2R_{ijij})\right)\ln\varepsilon.
\]

He separates two statements that are easy to mix. Proportionality to area is stable under changes of \(F(p^{2})\). The power-divergent coefficients are not universal: they depend on the regulator and on the calculation. The logarithmic coefficient, in even dimensions, is universal in the sense that it is fixed by the conformal anomaly and does not depend on the scheme.

**Where the divergence matches \(1/G\).** For minimally coupled scalars and Dirac fermions, the quadratic divergence in the entanglement entropy is the same one that renormalises \(G\). Each such field contributes positively to both. For \(N_0\) minimal scalars and \(N_{1/2}\) Dirac fermions, with \(N = N_0 + 2N_{1/2}\),

\[
\frac{1}{G_{\mathrm{ind}}} = \frac{N}{12\pi\varepsilon^{2}}, \qquad S_{\mathrm{ent}} = \frac{NA}{48\pi\varepsilon^{2}} = \frac{A}{4G_{\mathrm{ind}}}.
\]

In that model the induced Newton constant is the entanglement per unit area. Interactions at one loop multiply the leading term by \(N\) and do not change its form; they appear in the subleading terms. This is the sharpest published equality of the kind the idea asks about, and it is stated for minimal matter only.

**Where it does not match.** Section 3.16 is the non-minimal puzzle. The renormalisation of Newton’s constant for a non-minimally coupled scalar is weighted by \((1/6 - \xi)\). On a Ricci-flat background the field operator does not see \(\xi\), so the entanglement calculation is the minimal one and the two divergences differ by

\[
S^{\mathrm{non\text{-}min}}_{\xi} = \frac{(-\xi)}{(d-2)(4\pi)^{(d-2)/2}}\frac{A}{\varepsilon^{d-2}}.
\]

That remainder has no statistical interpretation he accepts, and it has no fixed sign. Putting a delta-function into the Ricci scalar on the cone restores agreement with \(1/G\), including a factor \((1/6 - \xi)\), but the resulting entropy is negative for \(\xi > 1/6\), and the delta-function potential is not motivated by the Lorentzian theory whose entanglement is being computed. The same mismatch appears for an Abelian vector and for the graviton: non-minimal terms in the field operator contribute negatively to \(1/G\) and do not contribute to the entanglement entropy. His summary in 2011: the match holds for minimally coupled scalars and fermions; for gauge bosons and gravitons the treatment was not available.

A conformal scalar still has the area term \(A/(48\pi\varepsilon^{2})\) in his equation (83). The quadratic piece of \(1/G\) for that field vanishes at \(\xi = 1/6\). So the area coefficient of the entanglement and the coefficient that shifts \(G\) are not the same number once \(\xi\) is free.

**Induced gravity and the species puzzle.** Section 8 lists three obstacles to equating Bekenstein–Hawking entropy with entanglement: the first is ultraviolet divergent and the second is a measured finite quantity; entanglement scales with the number of species and \(A/(4G)\) appears not to; gauge bosons, gravitons, and non-minimal fields do not behave like minimal fields. For minimal constituents the induced-gravity model removes the first two, by the equality above. For the ultraviolet-finite models of Frolov, Fursaev, and Zelnikov, which cancel the divergences by including non-minimal scalars, he records

\[
S_{\mathrm{BH}} = S_{\mathrm{ent}} - Q, \qquad Q = 2\pi\sum_{s}\xi_{s}\int_{\Sigma}\langle\phi_{s}^{2}\rangle,
\]

with \(Q\) still divergent. In those models \(G_{\mathrm{ind}}\) can be finite while \(S_{\mathrm{ent}}\) is not, so they are not equal. His closing judgment: explaining the Bekenstein–Hawking entropy as entanglement is not yet achieved; the non-minimal puzzle and a real string calculation were the open pieces.

He also writes the saturated species relation \(\Lambda = M_{\mathrm{Pl}}/\sqrt{N}\) and attributes it to Dvali, as a relation whose black-hole arguments are independent of the entropy calculation. If that equality holds, it enforces \(S_{\mathrm{ent}} = S_{\mathrm{BH}}\) and answers the species puzzle. Dvali’s own 2007 statement, read below, is an inequality. The review’s equality is the saturated case. A Kaluza–Klein illustration is given in the review and referred to Dvali and Solodukhin, [arXiv:0806.3976](https://arxiv.org/abs/0806.3976). That paper was not opened. The review itself notes that the Kaluza–Klein species are gravitons, so the non-minimal puzzle is still present in the example.

### The species bound

Gia Dvali, “Black Holes and Large \(N\) Species Solution to the Hierarchy Problem”, *Fortschr. Phys.* **58**, 528–536 (2010), [arXiv:0706.2050](https://arxiv.org/abs/0706.2050), [doi:10.1002/prop.201000009](https://doi.org/10.1002/prop.201000009). The bound and the perturbative section were read.

**Shows.** Any consistent theory with \(N\) exactly \(Z_2\)-stable species of mass \(\Lambda\) must satisfy, at large \(N\) and up to a factor that grows as \(\ln N\),

\[
M_P^{2} \gtrsim N\Lambda^{2}.
\]

The black-hole argument: a hole that stores the maximum discrete charge has mass \(N\Lambda\), and it can return that charge only after its Hawking temperature reaches \(\Lambda\), at which point energy conservation limits the number of emitted quanta to about \(M_P^{2}/\Lambda^{2}\). That number has to be at least \(N\). Perturbatively, each species shifts the Planck mass by a contribution of order \(\Lambda^{2}\), so \(N\) species shift it by order \(N\Lambda^{2}\), absent accidental cancellations. He describes this as gravity weakened by \(1/N\).

**Does not show.** The theorem is a lower bound on \(M_P\), equivalently an upper bound on \(N\) at fixed cutoff, or an upper bound on \(\Lambda\) at fixed \(M_P\). It is not the equality \(1/G = N/\varepsilon^{2}\). Saturation is a possible reading of his hierarchy proposal (\(N \sim 10^{32}\) near the weak scale). It is not what the black-hole argument proves. The species in the proof have a mass \(\Lambda\) and a stability assumption. \(\Lambda\) is not a registration length, and the bound does not mention Landauer heat or a write rate. Solodukhin’s later use of the saturated form should not be substituted for this inequality.

The follow-up with Michele Redi, *Phys. Rev. D* **77**, 045027 (2008), [arXiv:0710.4344](https://arxiv.org/abs/0710.4344), is the paper Solodukhin cites beside 0706.2050. It was not opened.

### The Bousso bound

Raphael Bousso, “A Covariant Entropy Conjecture”, *JHEP* **07** (1999) 004, [arXiv:hep-th/9905177](https://arxiv.org/abs/hep-th/9905177), [doi:10.1088/1126-6708/1999/07/004](https://doi.org/10.1088/1126-6708/1999/07/004). The statement, the unit convention, and the opening sections were read.

**Shows.** In any spacetime admitted by Einstein’s equation, if \(A\) is the area of a surface and \(L\) is a hypersurface generated by surface-orthogonal null geodesics of non-positive expansion, the entropy on \(L\) satisfies \(S \le A/4\). The units are \(\hbar = c = G = k = 1\), so \(A/4\) is \(A/(4G\hbar)\) when those constants are restored. The bound can be saturated in the cosmological and black-hole examples he gives. Because it is time-reversal invariant, he argues that its origin is statistical, and that it limits the number of independent degrees of freedom.

**Does not show.** \(G\) is an input, through Einstein’s equation and through the choice of units. The bound does not compute \(G\) from a mode count. It does constrain the idea: an entanglement entropy \(NA/(48\pi\varepsilon^{2})\) larger than \(A/(4G)\) on a lightsheet would violate the conjecture. Srednicki’s single scalar at \(M = M_{\mathrm{Pl}}\) sits below that line. His fit \(S = 0.30\, M^{2} R^{2}\) is \(S = [0.30/(4\pi)] M^{2} A\), while \(S_{\mathrm{BH}} = M_{\mathrm{Pl}}^{2} A/4\), and the ratio of those coefficients is \(0.30/\pi\).

### Contact terms, and a later renormalisation claim

Daniel Kabat, “Black Hole Entropy and Entropy of Entanglement”, *Nucl. Phys. B* **453**, 281–302 (1995), [arXiv:hep-th/9503016](https://arxiv.org/abs/hep-th/9503016), [doi:10.1016/0550-3213(95)00443-V](https://doi.org/10.1016/0550-3213(95)00443-V). Abstract only. For spins \(0\) and \(1/2\) he finds the one-loop black-hole entropy identical to the entanglement entropy. For spin 1 they differ by a contact interaction with the horizon, present in the black-hole entropy and absent from the entanglement entropy. He identifies that contact term with the field-theory limit of the open-string coupling of Susskind and Uglum.

Finn Larsen and Frank Wilczek, “Renormalization of Black Hole Entropy and of the Gravitational Coupling Constant”, *Nucl. Phys. B* **458**, 249–266 (1996), [arXiv:hep-th/9506066](https://arxiv.org/abs/hep-th/9506066), [doi:10.1016/0550-3213(95)00548-X](https://doi.org/10.1016/0550-3213(95)00548-X). Abstract only. In a Euclidean formulation, proportionality of the entropy divergence to the divergence of \(G\) is a low-energy theorem, so renormalising \(G\) makes the entropy finite and equal to its semiclassical value. Geometric entropy allows the same renormalisation and is not an intrinsically positive quantity. For scalars it depends on the curvature coupling even in a flat-space limit.

Sergey N. Solodukhin, “One-loop Renormalization of Black Hole Entropy Due to Nonminimally Coupled Matter”, *Phys. Rev. D* **52**, 7046 (1995), [arXiv:hep-th/9504022](https://arxiv.org/abs/hep-th/9504022), [doi:10.1103/PhysRevD.52.7046](https://doi.org/10.1103/PhysRevD.52.7046). Abstract only. He says the statement that entropy divergences are renormalised by the gravitational couplings is proved there for non-minimally coupled scalar matter. The 2011 review, which is his later and longer account, distinguishes that cone calculation from the Lorentzian entanglement entropy and keeps the mismatch for the latter. Both documents are his. The 2011 distinction is the one used in the answers below, because the 1995 paper was not opened past the abstract.

Joshua H. Cooperman and Markus A. Luty, “Renormalization of Entanglement Entropy and the Gravitational Effective Action”, *JHEP* **12** (2014) 045, [arXiv:1302.1878](https://arxiv.org/abs/1302.1878), [doi:10.1007/JHEP12(2014)045](https://doi.org/10.1007/JHEP12(2014)045). Abstract only, and later than the review. For states defined by a path integral, the Callan–Wilczek entropy is made ultraviolet-finite by the counterterms that cancel the divergences of the gravitational effective action, and the leading term is the renormalised Bekenstein–Hawking entropy. Subleading divergences depend on the state. This is a claim that the divergences match for that definition of the entropy. It was not checked in the paper, and it does not say that the coefficient equals a count of positive von Neumann modes of every species.

## Answers

### (a) Is “\(G_N\) measures the substrate’s degrees of freedom per unit area at the cutoff” already stated, and by whom?

The equality \(G = 1/(4\hbar\eta)\), with \(\eta\) the entropy per unit area, is stated by Jacobson in 1995, and again in 2012 with \(\eta\) replaced by a finite horizon entanglement density \(\alpha\). That is exactly the identity proved in `Unification/Jacobson.lean` from an assumed \(\eta\). It says that \(G\) and the entropy density are reciprocals. It does not say where the density comes from.

The stronger reading, that this density is the cutoff-scale mode count of the fields, is stated in a restricted form.

- Jacobson (1994): if the whole Einstein–Hilbert term is induced, black-hole entropy is entanglement entropy, and \(1/G_{\mathrm{ren}}\) tracks that entropy per unit area, including its dependence on the field content. A bare Einstein term leaves a hybrid.
- Solodukhin (2011), equations (319) and (320): for \(N\) minimally coupled scalars and Dirac fermions, \(1/G_{\mathrm{ind}} = N/(12\pi\varepsilon^{2})\) and \(S_{\mathrm{ent}} = A/(4G_{\mathrm{ind}})\). In that model \(G_{\mathrm{ind}}\) is the entanglement per unit area at the cutoff.
- Susskind and Uglum (1994): the quadratic divergence in the entropy per unit area of a free scalar is the quantum correction to the gravitational coupling. They do not identify the renormalised low-energy \(G_N\) with a count of modes.
- Dvali (2007): \(M_P^{2} \gtrsim N\Lambda^{2}\). Perturbatively the shift is of order \(N\Lambda^{2}\). The proved statement is a bound, not a measurement.
- Visser’s reconstruction of Sakharov: \(1/G\) is induced by \(\mathrm{str}[k_1]\kappa^{2}\), with \(\mathrm{str}[k_1]\) of order one put in by hand. The weights \(k_1\) are not a universal mode count. A conformal scalar has \(k_1 = 0\).

No source opened here says that renormalisation hides an infinite-dimensional substrate in every non-gravitational coupling and that only \(G_N\) reads it out. On the ordinary renormalisation route in Visser’s section 7, the divergence in \(1/G\) is absorbed into a bare \(G_0\), as other divergences are absorbed into bare couplings. Gravity is special in the Sakharov reading because the tree-level constants are set to zero, not because renormalisation fails to hide the cutoff there. The same loop produces a cosmological term of order \(\kappa^{4}\), which that reading sets aside.

### (b) What would be new if the cutoff were a physical registration scale?

The new piece would be the identification of \(\varepsilon\), or of \(\eta\), with a scale fixed by the write-rate bound and the Landauer heat, and then kept. It would not be the algebra \(G_N = 1/(4\hbar\eta)\), which is Jacobson (1995) and the Lean proof. It would not be the statement that, for minimal fields, the area divergence and the renormalisation of \(G\) are the same divergence, which is Susskind–Uglum (1994), Jacobson (1994), and Solodukhin (2011), equations (319)–(320). It would not be the observation that a Planckian cutoff makes the flat-space entropy comparable to \(A/(4G)\), which is Srednicki (1993) and which Jacobson (1995) already notes is required for consistency once \(G = (4\hbar\eta)^{-1}\) and \(\eta \sim 1/\ell_c^{2}\). Using \(\ell_P\) as the cutoff after that identification is circular: \(\ell_P\) is defined from \(G\).

A registration scale would be non-circular only if \(\varepsilon\) were fixed without using \(G\), and \(\eta\) were then predicted. The repository does not do that. `write_time_ge` gives a time from an energy spread. `RecordPrice` gives a heat per reset. `horizonBitDensity` converts an assumed \(\eta\) into bits. Nothing in those files multiplies a write rate by a heat to produce a length or a density of states.

The cutoffs in the papers are a proper-time regulator (Visser), a Planck length chosen to match the area law (Jacobson 1994 and 1995), the species mass \(\Lambda\) in Dvali’s bound, or a string length. Pauli’s and Frolov–Fursaev’s versions, as Visser and Solodukhin describe them, do the opposite of keeping a cutoff: they cancel the power divergences and leave \(G\) as a finite logarithm of masses. An INSPIRE query on 4 December 2026 for the title words Landauer and “induced gravity” returned no hits. That is one query, not a census of the literature.

Keeping \(\varepsilon\) would also keep the cosmological term. In Visser’s formulas the same cutoff that induces \(1/G\) at order \(\kappa^{2}\) induces \(\Lambda\) at order \(\kappa^{4}\). A physical cutoff that is not subtracted does not remove that term. Sakharov’s reading, on Visser’s account, ignores it. A registration-scale version would have to say what happens to it.

### (c) The strongest objection, and whether it survives

The strongest objection to reading \(G_N\) as the substrate’s von Neumann mode count per unit area is the mismatch for non-minimal matter, gauge fields, and the graviton.

Solodukhin (2011), section 3.16: for minimally coupled scalars and fermions the entanglement divergence and the shift in \(1/G\) match, and both are positive. For a non-minimally coupled scalar they do not, unless one adds a horizon contact term that can be negative and that he refuses to call entanglement entropy. The same split appears for an Abelian vector and for the graviton. Kabat’s abstract (1995) is the spin-1 case of the same split: a contact term on the horizon is present in the black-hole entropy and absent from the entanglement entropy. Larsen and Wilczek’s abstract (1996) adds that the geometric entropy which does renormalise with \(G\) need not be positive, and that it depends on the curvature coupling. Visser’s table is the flat-space version of the same fact: \(k_1\) changes sign with spin and vanishes for a conformal scalar, so \(\mathrm{str}[k_1]\kappa^{2}\) is not a count of fields.

This objection survives against the idea as stated. The Standard Model contains gauge bosons, and gravity contains a graviton. Solodukhin’s 2011 conclusion is that the matching treatment of those fields was not available, and that the Bekenstein–Hawking entropy had not been shown to be entanglement entropy. Cooperman and Luty (2014), from their abstract, later claim that the Callan–Wilczek entropy of path-integral states is finite after the gravitational counterterms, with leading term \(A/(4G_{\mathrm{ren}})\). That claim, if it holds, saves the matching of divergences for that definition. It does not say that \(G_N\) equals the number of positive-entropy modes per unit area. The contact term remains the difference between those two readings. The body of their paper was not opened.

Two further objections survive for a cutoff one refuses to remove.

The cosmological term survives. Visser’s one-loop formula induces \(\Lambda\) at order \(\kappa^{4}\) from the same integral that induces \(1/G\). Setting the tree-level cosmological constant to zero does not remove it. Dvali’s bound does not cancel it.

The frame problem survives against a cutoff that is a fixed proper length. Jacobson (2012) argues that such a cutoff picks a preferred frame and, by the papers he cites, conflicts with the generalised second law. Whether a scale built from `WriteRate` and `RecordPrice` can be stated without a preferred frame is not decided by those files. They are written for a diagonal coupling and a thermal bath, with no Lorentzian cutoff.

Dvali’s inequality does not by itself refute the idea. It says \(N\) at scale \(\Lambda\) cannot exceed about \(M_P^{2}/\Lambda^{2}\). A registration-scale prediction with \(N/\varepsilon^{2}\) larger than \(1/G\) would contradict it, and would also contradict Bousso’s \(S \le A/4\) in Planck units. A prediction that merely saturates the bound repeats Solodukhin’s minimal-field model and is not new. A prediction that uses the bound as an equality has to add the assumption Dvali did not prove.

What does not survive is the blunt claim that the area divergence and the renormalisation of \(G\) are unrelated. For minimal scalars and fermions they are the same divergence. That is Susskind and Uglum, Jacobson (1994), Larsen and Wilczek’s low-energy theorem as stated in their abstract, and Solodukhin’s equations (319)–(320). The idea’s step past that point is the one the non-minimal mismatch, the bare term, and the cosmological term still block.

## What was opened

Read as texts: Visser, [arXiv:gr-qc/0204062](https://arxiv.org/abs/gr-qc/0204062); Srednicki, [arXiv:hep-th/9303048](https://arxiv.org/abs/hep-th/9303048); Jacobson, [arXiv:gr-qc/9404039](https://arxiv.org/abs/gr-qc/9404039), [arXiv:gr-qc/9504004](https://arxiv.org/abs/gr-qc/9504004), and [arXiv:1204.6349](https://arxiv.org/abs/1204.6349); Dvali, [arXiv:0706.2050](https://arxiv.org/abs/0706.2050), through the bound and the perturbative argument; Bousso, [arXiv:hep-th/9905177](https://arxiv.org/abs/hep-th/9905177), through the statement and the unit convention; Solodukhin, [arXiv:1104.3712](https://arxiv.org/abs/1104.3712), at the sections cited above. Local files: `Unification/Jacobson.lean`, `Unification/Chain.lean` (the horizon-bit definitions and Bridge 3), the headers and the named theorems of `Unification/WriteRate.lean` and `Unification/RecordPrice.lean`, and `docs/JACOBSON.md`.

Abstract and publication record only: Bombelli, Koul, Lee, and Sorkin (the PDF was not opened); Susskind and Uglum; Jacobson 2016; Kabat; Larsen and Wilczek; Solodukhin 1995; Cooperman and Luty. Dvali and Redi, [arXiv:0710.4344](https://arxiv.org/abs/0710.4344), and Dvali and Solodukhin, [arXiv:0806.3976](https://arxiv.org/abs/0806.3976), were not opened. Sakharov’s four formulas were not read off the reprint; the Russian title-page year was not checked. The INSPIRE query `t landauer and t "induced gravity"` returned no records. No other literature search was completed.
