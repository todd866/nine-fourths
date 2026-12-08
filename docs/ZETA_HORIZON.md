# Finite Zeta Records and the Critical Circle

## What this result means (S3)

This study is about genuine zeta functions of curves over finite fields (Weil polynomials), not a stand-in. It asks how much of a finite record of point counts is needed before the whole (the spectrum) is forced onto the critical circle. A positive result is a theorem: finite readouts certify spectral balance only past an exact horizon. It bears on the programme's reading of the Riemann hypothesis as faithfulness of a finite counting readout; it does not bear on the Riemann hypothesis over $\mathbb{Q}$.

Related modules in this repository: [Prime clocks and the Riemann hypothesis](PRIME_CLOCKS.md), [`PrimeGasControl.lean`](../lean/mathlib/Unification/PrimeGasControl.lean), and [`ShearSpectralZeta.lean`](../lean/mathlib/Unification/ShearSpectralZeta.lean).

---

## Summary of certified results

### Part A — Exact critical-circle horizons $H(q)$ for reciprocal sextics ($q \in \{2, 3, 5\}$)

Consider integer $q$-reciprocal monic sextics (the shape of a genus-3 curve Weil polynomial over $\mathbb{F}_q$):

$$
P(u) = u^6 + a u^5 + b u^4 + c u^3 + q b u^2 + q^2 a u + q^3 \in \mathbb{Z}[u].
$$

Let $\alpha_1, \dots, \alpha_6 \in \mathbb{C}$ be its six complex roots, $S_j = \sum_{i=1}^6 \alpha_i^j$ the $j$-th Newton power sum, and

$$
B_j = \frac{1}{j} \sum_{m \mid j} \mu(j/m)\bigl(q^m + 1 - S_m\bigr)
$$

the Möbius-inverted degree-$j$ closed-point count. Define the **finite-record horizon** $H(q)$ as the least positive integer $h$ such that every $(a, b, c) \in \mathbb{Z}^3$ satisfying both the Hasse–Weil trace bound $S_j^2 \le 36 q^j$ and $B_j \in \mathbb{Z}_{\ge 0}$ for all $1 \le j \le h$ has all six roots on the critical circle $|\alpha_i| = \sqrt{q}$. Define $H_{\mathrm{trace}}(q)$ analogously using only $S_j^2 \le 36 q^j$ for $1 \le j \le h$.

| $q$ | Certified $H(q)$ | Certified $H_{\mathrm{trace}}(q)$ | Full-record extremal survivor(s) $(a, b, c)$ | Endpoint defect $4q(q+b)^2 - (2qa+c)^2$ | First failing degree $j$ |
| --- | ---: | ---: | --- | ---: | ---: |
| $2$ | **20** | **20** | $(-3, 4, -5)$ | $288 - 289 = -1$ | $20$ (trace bound) |
| $3$ | **28** | **28** | $(0, -1, -7)$ and $(0, -1, 7)$ | $48 - 49 = -1$ | $28$ (trace bound) |
| $5$ | **56** | **56** | $(8, 31, 81)$ | $25{,}920 - 25{,}921 = -1$ | $56$ ($S_{56} = 223664444951526911598$) |

Two structural findings emerge from the certification:

1. **Closed-point nonnegativity does not lower the horizon for $q \in \{2, 3, 5\}$.** In every case $H(q) = H_{\mathrm{trace}}(q)$, because at least one member of the sign-reflection pair $\{(a, b, c), (-a, b, -c)\}$ attaining $H_{\mathrm{trace}}(q)$ also maintains $B_j \in \mathbb{Z}_{\ge 0}$ for every $1 \le j < H(q)$.
2. **Pell-defect-$-1$ mechanism.** Under $x = u + q/u$, $P(u)/u^3$ reduces to the monic real cubic
   $$
   Q(x) = x^3 + a x^2 + (b - 3q) x + (c - 2qa),
   $$
   and all six roots of $P$ lie on $|u| = \sqrt{q}$ if and only if all three roots of $Q$ are real and lie in $[-2\sqrt{q}, 2\sqrt{q}]$ (`onCriticalCircle_iff_onCircleTest`). Each extremal off-circle survivor has $\Delta(Q) > 0$ (three real cubic roots: two inside $[-2\sqrt{q}, 2\sqrt{q}]$ yielding four on-circle roots of $P$, and one barely outside) and misses the endpoint inequality $4q(q+b)^2 \ge (2qa+c)^2$ by exactly $-1$, giving a real reciprocal pair with $|\alpha|/\sqrt{q} \approx 1.0662$ ($q=2$), $1.0407$ ($q=3$), and $1.0178$ ($q=5$).

---

### Part B — Fibre obstruction for genus-3 hyperelliptic curves $y^2 = f(x)$ over $\mathbb{F}_3$

Consider all monic squarefree polynomials $f \in \mathbb{F}_3[x]$ of degree $7$, defining smooth projective genus-3 hyperelliptic curves $C_f : y^2 = f(x)$ with projective point counts $N_m = \#C_f(\mathbb{F}_{3^m}) = 1 + \#\{(x, y) \in \mathbb{F}_{3^m}^2 \mid y^2 = f(x)\}$ and Weil coefficients $(a_1, a_2, a_3)$ recovered from $(N_1, N_2, N_3)$ via Newton's identities.

Across all $3^7 = 2{,}187$ monic degree-7 polynomials over $\mathbb{F}_3$:

- **$1{,}458$** are squarefree ($3^7 - 3^6$), all $1{,}458$ pass `onCircleTest` (realizing $218$ distinct Weil polynomials out of the $677$ reciprocal sextics on $|\alpha| = \sqrt{3}$);
- **$54$** squarefree curves belong to the $p$-rank-0 cohort defined by $3 \mid a_1$, $3 \mid a_2$, $3 \mid a_3$;
- Partitioning those $54$ curves by the two-step point-count fibre $(N_1, N_2)$ yields six fibres:

| Fibre $(N_1, N_2)$ | Cohort curves | $9 \mid a_3$ | $9 \nmid a_3$ | Distinct $N_3$ | Distinct $a_3$ | Mixed? |
| --- | ---: | ---: | ---: | --- | --- | --- |
| $(1, 13)$ | $3$ | $0$ | $3$ | $\{19\}$ | $\{-12\}$ | No |
| $(1, 19)$ | $3$ | $0$ | $3$ | $\{37\}$ | $\{-15\}$ | No |
| **$(4, 10)$** | **$36$** | **$24$** | **$12$** | **$\{10, 28, 46\}$** | **$\{-6, 0, 6\}$** | **Yes** |
| $(4, 16)$ | $6$ | $6$ | $0$ | $\{28\}$ | $\{0\}$ | No |
| $(7, 13)$ | $3$ | $0$ | $3$ | $\{37\}$ | $\{12\}$ | No |
| $(7, 19)$ | $3$ | $0$ | $3$ | $\{19\}$ | $\{15\}$ | No |

Thus **uniquely** the fibre $(N_1, N_2) = (4, 10)$ mixes $9 \mid a_3$ and $9 \nmid a_3$ (`mixed_fibre_iff`), with explicit squarefree witnesses:

- $f_1(x) = x^7 + 2$: $(N_1, N_2, N_3) = (4, 10, 28)$, $(a_1, a_2, a_3) = (0, 0, 0)$, so $9 \mid a_3$;
- $f_2(x) = x^7 + x + 1$: $(N_1, N_2, N_3) = (4, 10, 46)$, $(a_1, a_2, a_3) = (0, 0, 6)$, so $3 \mid a_3$ and $9 \nmid a_3$.

#### Cited named premise (Newton-polygon / roots-of-unity bridge)

- **NAMED PREMISE (`NewtonPolygonSupersingularBridge`):** By classical Dieudonné / Honda–Tate theory (Manin 1963; Tate 1966; Oort 1991), for a smooth genus-3 curve over $\mathbb{F}_3$ with $3 \mid a_1, a_2, a_3$ ($p$-rank $0$), the $3$-adic Newton polygon of $P(u) = u^6 + a_1 u^5 + a_2 u^4 + a_3 u^3 + 3 a_2 u^2 + 9 a_1 u + 27$ has pure slope $1/2$ — equivalently, all normalized Frobenius eigenvalues $\alpha_i / \sqrt{3}$ are roots of unity (supersingular Jacobian) — if and only if $v_3(a_3) \ge 2$, i.e. $9 \mid a_3$ (otherwise $v_3(a_3) = 1 < 3/2$ forces slopes $\{1/3, 2/3\}$). This bridge is stated as an explicit hypothesis in Lean (`NewtonPolygonSupersingularBridge`) and is **not** formalized here. Conditionally on it, `supersingular_unseparated_fibre_iff` shows that $(N_1, N_2) = (4, 10)$ is the unique cohort fibre where two point counts fail to distinguish supersingular curves from non-supersingular curves.

---

## Proof architecture and certificate sizes

The Lean development lives under [`lean/mathlib/Unification/ZetaHorizon/`](../lean/mathlib/Unification/ZetaHorizon/) (zero `sorry`, zero `native_decide`, zero custom axioms, zero `set_option` overrides), cross-checked independently by a zero-dependency exact arbitrary-precision integer Rust crate [`rust/zeta-horizon/`](../rust/zeta-horizon/).

| Component | Finite search domain | Exact certificate / slice decomposition | Independent Rust verifier |
| --- | --- | --- | --- |
| $q = 2$, $H(2) = 20$ | $2{,}343$ box triples ($215$ on-circle, $2{,}128$ off-circle); $1{,}178$ half-box triples | $9$ reflected `a`-slices (`q2_slice_0`–`q2_slice_8`) + checked power-sum certificate `cert_q2` (length $20$) for `(-3, 4, -5)` | Exact `BigInt` full-box sweep (`exhaustive_horizon_search(2, 40)`) |
| $q = 3$, $H(3) = 28$ | $8{,}169$ box triples ($677$ on-circle, $7{,}492$ off-circle); $4{,}094$ half-box triples | $11$ reflected `a`-slices (`q3_slice_0`–`q3_slice_10`, $22$ `b`-sub-slices) + checked certificates `cert_q3`, `cert_q3_symm` (length $28$ each) for `(0, -1, ±7)` | Exact `BigInt` full-box sweep (`exhaustive_horizon_search(3, 50)`) |
| $q = 5$, $H(5) = 56$ | $37{,}035$ box triples ($2{,}953$ on-circle, $34{,}082$ off-circle); $18{,}533$ half-box triples | $14$ reflected `a`-slices (`q5_slice_0`–`q5_slice_13`, $56$ `b`-sub-slices) + checked certificate `cert_q5` (length $57$, through $S_{56}$) for `(8, 31, 81)` | Exact `BigInt` full-box sweep (`exhaustive_horizon_search(5, 80)`) |
| Möbius table $1..56$ | $56$ integers | Single divisor-sum kernel check (`muTable_divisor_sum`) + strong induction via `moebius_mul_coe_zeta` | Exact Möbius sieve (`mobius_table`) |
| $\mathbb{F}_3$ deg-7 fibres | $2{,}187$ monic deg-7 polynomials ($1{,}458$ squarefree, $54$ cohort) | $9$ `(c6, c5)`-slices (`slice_0_0`–`slice_2_2`) with Frobenius orbit reduction ($3$ reps in $\mathbb{F}_9$, $8$ reps in $\mathbb{F}_{27}$) + Bezout squarefreeness proofs for $x^7+2$ and $x^7+x+1$ | Full $2{,}187$-polynomial sweep (`enumerate_f3_hyperelliptic_cohort`), runtime ~0.1 s total across all tests |

Exact arbitrary-precision arithmetic (`BigInt`) is essential: at $q = 5$, $S_{56} = 223{,}664{,}444{,}951{,}526{,}911{,}598$, so $S_{56}^2 \approx 5.00 \times 10^{40} > 2^{127} - 1$, overflowing 128-bit integers.

---

## Novelty assessment

Literature checked: Serre (*Rational Points on Curves over Finite Fields*, Harvard 1985 / SMF), Lauter & Serre (2002), Howe & Lauter (*Improved upper bounds for the number of points on curves over finite fields*, 2003/2012), Kedlaya (*Search techniques for root-unitary polynomials*, 2008), Haloui (*The characteristic polynomials of abelian varieties of dimension 3 over finite fields*, J. Number Theory 2010), LMFDB genus-3 abelian variety enumerations, and characteristic-3 hyperelliptic Newton-polygon stratification (Manin 1963, Tate 1966, Oort 1991, Pries / Cais–Pries).

- **Classical / known:** The reciprocal-sextic to real-cubic reduction $x = u + q/u$ with $Q(x) = x^3 + a x^2 + (b - 3q)x + (c - 2qa)$ and interval $[-2\sqrt{q}, 2\sqrt{q}]$ is standard in Weil-polynomial enumeration (Serre, Kedlaya 2008, Haloui 2010); the counts of on-circle integer reciprocal sextics ($215, 677, 2953$ for $q = 2, 3, 5$) match the known root-unitary / $q$-Weil sextic region; the Newton-polygon characterization of supersingularity ($9 \mid a_3$ inside $3 \mid a_1, a_2, a_3$) is classical (Manin–Tate–Oort).
- **New in this work (not located in the surveyed literature):**
  1. The **finite-record horizon problem** and its machine-certified exact values $H(2) = 20$, $H(3) = 28$, $H(5) = 56$ for reciprocal sextics over $\mathbb{F}_q$;
  2. The coincidence $H(q) = H_{\mathrm{trace}}(q)$ for $q \in \{2, 3, 5\}$ driven by Pell-defect-$-1$ off-circle perturbations ($4q(q+b)^2 - (2qa+c)^2 = -1$);
  3. The machine-checked exhaustive proof that inside the $3 \mid a_1, a_2, a_3$ cohort of monic squarefree degree-7 hyperelliptic curves over $\mathbb{F}_3$, **uniquely** the fibre $(N_1, N_2) = (4, 10)$ fails to separate $9 \mid a_3$ from $9 \nmid a_3$.

---

## Claim status ledger (F1–F9)

Every declaration listed below is checked against Lean 4.36.0 / Mathlib with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Claim | Lean declaration | Status (F9) | Notes / Premises |
| --- | --- | --- | --- |
| Reciprocal identity $P(u) = u^3 Q(u + q/u)$ ($u \ne 0$) | `Unification.ZetaHorizon.aeval_sexticPoly_eq_mul_reducedCubic` | PROVED | Exact algebraic identity over $\mathbb{C}$ |
| All roots of $P$ lie on $\|z\| = \sqrt{q}$ iff `onCircleTest q a b c = true` | `Unification.ZetaHorizon.onCriticalCircle_iff_onCircleTest` | PROVED | Bidirectional over all $q > 0$, $(a, b, c) \in \mathbb{Z}^3$ |
| `powerSum q a b c j` equals $\sum_{i=1}^6 \alpha_i^j$ for the 6 complex roots of $P$ | `Unification.ZetaHorizon.powerSum_eq_root_sum` | PROVED | Paired with `exists_complex_roots_sexticPoly` |
| First three trace bounds confine $(a, b, c)$ to the finite box | `Unification.ZetaHorizon.passesTraceBound_box` | PROVED | Used in `Certificate.lean` |
| Reflected box checker implies critical-circle membership | `Unification.ZetaHorizon.checkSliceA_sound` | PROVED | Soundness of kernel-checked slices |
| Pure trace bounds force critical circle at $(2,20)$, $(3,28)$, $(5,56)$ | `Unification.ZetaHorizon.traceForces_q2`, `traceForces_q3`, `traceForces_q5` | PROVED | Quantified over all $(a, b, c) \in \mathbb{Z}^3$ |
| Lookup table equals `ArithmeticFunction.moebius` on $1..56$ | `Unification.ZetaHorizon.moebius_eq_muTable` | PROVED | Via `ArithmeticFunction.moebius_mul_coe_zeta` |
| Extremal off-circle witnesses pass full record through $H(q) - 1$ | `Unification.ZetaHorizon.witness_q2_passes`, `witness_q3_passes`, `witness_q5_passes` | PROVED | Paired with `witness_q*_off_circle` |
| Exact horizon $H(2) = 20$ | `Unification.ZetaHorizon.horizon_q2` | PROVED | `IsExactHorizon 2 20` |
| Exact horizon $H(3) = 28$ | `Unification.ZetaHorizon.horizon_q3` | PROVED | `IsExactHorizon 3 28` |
| Exact horizon $H(5) = 56$ | `Unification.ZetaHorizon.horizon_q5` | PROVED | `IsExactHorizon 5 56` |
| Pure trace horizon equals $H(q)$ for $q \in \{2, 3, 5\}$ | `Unification.ZetaHorizon.traceHorizon_q2`, `traceHorizon_q3`, `traceHorizon_q5` | PROVED | Exact optimality of trace-only forcing |
| Explicit fields $\mathbb{F}_9$ (`card = 9`) and $\mathbb{F}_{27}$ (`card = 27`) over $\mathbb{F}_3$ | `Unification.ZetaHorizon.F9.card_eq`, `F27.card_eq` | PROVED | `Field` + `Algebra (ZMod 3)` instances |
| Orbit-reduced point-count formulas match `#C(K)` | `Unification.ZetaHorizon.N1_monicDeg7`, `N2_monicDeg7`, `N3_monicDeg7` | PROVED | Genuine affine+infinity point counts |
| Witnesses $x^7+2$ and $x^7+x+1$ are squarefree with counts $(4,10,28)$ and $(4,10,46)$ | `Unification.ZetaHorizon.witnessPoly1_counts`, `witnessPoly2_counts`, `witnessPoly1_squarefree`, `witnessPoly2_squarefree` | PROVED | Bezout identities over $\mathbb{F}_3[x]$ |
| Uniquely $(N_1, N_2) = (4, 10)$ mixes $9 \mid a_3$ and $9 \nmid a_3$ on the cohort | `Unification.ZetaHorizon.mixed_fibre_iff` | PROVED | Quantified over all $f \in \mathbb{F}_3[x]$ |
| Newton-polygon / roots-of-unity supersingularity criterion ($9 \mid a_3$) | `Unification.ZetaHorizon.NewtonPolygonSupersingularBridge` | NAMED PREMISE | Manin 1963; Tate 1966; Oort 1991 (not formalized) |
| Uniquely $(N_1, N_2) = (4, 10)$ fails to separate supersingular from non-supersingular curves in the cohort | `Unification.ZetaHorizon.supersingular_unseparated_fibre_iff` | CONDITIONAL | Conditional on `NewtonPolygonSupersingularBridge` |

---

## One-paragraph reading

For genuine genus-3 reciprocal zeta polynomials over $\mathbb{F}_q$ ($q \in \{2, 3, 5\}$), finite records of point counts and Hasse–Weil trace bounds force the entire Frobenius spectrum onto the critical circle $|\alpha_i| = \sqrt{q}$ if and only if the readout extends past an exact finite horizon — $H(2) = 20$, $H(3) = 28$, and $H(5) = 56$ — below which Pell-defect-$-1$ off-circle polynomials pass every trace and closed-point-positivity check without leaving the admissible record. Even once a polynomial is known to come from a smooth genus-3 hyperelliptic curve over $\mathbb{F}_3$ (so the critical circle already holds by Weil's theorem), a two-step count record $(N_1, N_2)$ still leaves an isolated ambiguity: inside the $p$-rank-0 cohort ($3 \mid a_1, a_2, a_3$), uniquely the fibre $(N_1, N_2) = (4, 10)$ fails to separate $9 \mid a_3$ ($x^7 + 2$, counts $(4, 10, 28)$) from $9 \nmid a_3$ ($x^7 + x + 1$, counts $(4, 10, 46)$), requiring the third readout $N_3$ to resolve the Newton-polygon stratum under the Manin–Tate–Oort bridge. These results establish sharp, machine-certified thresholds for finite-record spectral faithfulness over finite fields; they do not bear on the Riemann hypothesis over $\mathbb{Q}$.
