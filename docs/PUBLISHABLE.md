# Candidate standalone papers in `nine-fourths` (ranked by desk-reject risk)

Assessment as of 3 December 2026 against `papers` `main` (`a51a649`, including `note-polish`) + `MIDPOINT.md`. Ranked from lowest desk-reject risk (strongest standalone fit) to non-standalone material.

---

## 1. Lead: `note.tex` Theorem A (`note-polish`, merged on `main` at `a51a649`) + `docs/MIDPOINT.md`

- **Core result:** One evaluation of the Euler–Zeitlin vector field $Q_N(W) = [\Delta^{-1}W, W]$ contains an exact $\lfloor N/2\rfloor \times \lfloor N/2\rfloor$ matrix product over $\mathbb{C}$ on both the sphere (Hoppe–Yau Laplacian) and the torus (double-commutator and Zeitlin's $a^2 + b^2$ symbol), fixing its algebraic complexity exponent at $\omega$ against exponent $2$ for pseudo-spectral truncation. With [MIDPOINT.md](MIDPOINT.md) (`check/verify_midpoint_h1.py`), every straight-line implementation over $\mathbb{C}(h)$ of the Modin–Viviani isospectral midpoint method using a fixed iteration count $k \ge 0$ inherits the lower bound $\tfrac{1}{2}\lfloor N/2\rfloor^\omega$.
- **Why it clears desk review:**
  - Directly answers the published open problem of Cifani, Viviani, and Modin (*J. Comput. Phys.* 473, 2023, `10.1016/j.jcp.2022.111772`) for both field evaluation and fixed-iteration midpoint steps.
  - Clear novelty boundary against Lim–Ye (2020) and Bari (2022): those cover the bracket with independent arguments on $\mathfrak{sl}_N$; Theorem A proves the hardness survives when the discrete Laplacian ties the two slots together.
  - Completely independent of unrefereed claims ($\omega = 9/4$), turbulence phenomenology, biology, and `H1`/`H2`.
- **Target venues:** *BIT Numerical Mathematics*, *Journal of Computational Dynamics*, *Linear Algebra and its Applications*, or *SIAM J. Matrix Analysis and Applications* (with *BIT* / *JCD* matching the Modin–Viviani computational hydrodynamics community).

---

## 2. Narrow overlap: `highdimensional/physics/141_zeitlin_cost` (*Physical Review Fluids* letter)

- **Core result:** Matrix-commutator lower bound + centred torus polarization + 3D Fourier–Galerkin zero-excess bound (`GalerkinRank.lean`), plus conditional $N \ge 57$ / $N \ge 512$ thresholds.
- **Assessment:** Overlaps heavily with Candidate 1 while covering a narrower operator scope (omits the sphere / Hoppe–Yau Laplacian and fixed-iteration midpoint integrators) and tying its headline thresholds to the unrefereed $\omega = 9/4$ preprint. Its own `INTENT.md` notes desk rejection is more likely than external review at *PRF* or *JFM Rapids*.
- **Recommendation:** Fold `141`'s 3D Galerkin bound (`Unification.Triads.galerkin_no_excess`, rank $\le 18 \times \text{output cut}$) and `Unification/CenteredKernel.lean` / `Unification/ZeitlinExcess.lean` references into Candidate 1 rather than submitting two competing Zeitlin notes.

---

## 3. Viable secondary formalisation paper: Algebraic core of Jacobson (1995) (`Unification/Jacobson.lean` + `Geometry.lean`)

- **Core result:** First known Lean 4 formalisation of the null-cone proportionality lemma in signature $(-, +, \dots, +)$ ($d \ge 3$), point-level Clausius $\iff$ Einstein equivalence from horizon thermodynamics, and coordinate-level contracted Bianchi + equilibrium Raychaudhuri focusing (`Unification/Jacobson.lean`, `Geometry.lean`).
- **Assessment:** Clean fit for *CPP*, *ITP*, or upstreaming to `Physlib`, provided the abstract and scope table state plainly that thermodynamic identifications ($T_U$, $\delta S$), $\nabla_a T^{ab} = 0$, and the chart-to-global manifold gluing remain explicit structure premises rather than full pseudo-Riemannian differential geometry on smooth Lorentzian manifolds.

---

## 4. Not standalone papers (supporting machinery or already known)

- **Individual `SCOUT.md` ports** (`ChoiKraus.lean`, `ReversibleUnitary.lean`, `TomographyUncertainty.lean`, `MixtureKraft.lean`): Valuable strengthening of the Lean proof library, but standard/textbook or ported theorems (Choi–Kraus, Wigner/CPTP unitarity, Robertson uncertainty, Shannon concavity, Kraft inequality, $\operatorname{ord}_{2^n}(5) = 2^{n-2}$).
- **`flowtest` triad phase coherence alone:** Helical triad phase coherence in 3D DNS confirms known Navier–Stokes cascade structure (Waleffe 1992; Murray & Bustamante 2018); only a multi-$\mathrm{Re}$ / viscosity-clocked contrast or a short methods note on the Modane 1D amplitude-intermittency vs. phase-only bicoherence confound would carry independent empirical value.
- **Clock theorem (`ClockTheorem.lean`, `Clocks.lean`):** Gauge invariants on a graph factoring through closed Wilson loops is classical; strong as a foundational lemma inside the measurement framework, not as a standalone mathematics paper.
- **Papers 139 (*BioSystems*) and 14 (*Foundations of Physics*) as currently framed:** Carry the highest desk-reject risk if submitted before a refereed Theorem A publication exists to anchor the complexity claims, because their macro-unification framing precedes the concrete algebraic theorems.
