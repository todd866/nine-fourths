# Claim census of De Luca, Silverstein and Torroba, "A Frontier de Sitter model in M theory" (18 Dec 2026)

## 1. Source and status

- **Preprint:** G. B. De Luca, E. Silverstein, G. Torroba, *A Frontier de Sitter model in M theory*, arXiv:2612.30255v1
  [hep-th], 18 December 2026, 121 pp. Developed with OpenAI's GPT-Ada (Sec. 1.2). Supplement: `github.com/gbdl/ds-frontier`
  (Python packages `Stability12`, `section5`, `VolumeBarrier`; Lean check of the wall bundle, App. F).
- **Status:** unrefereed. Page numbers below are PDF pages (printed page + 1).
- **Formalisation:** `lean/mathlib/Unification/DeSitterM/` (`Potential`, `Minimum`, `Frontier`, `WholeRead`). No `sorry`, no
  new axiom, no `native_decide`. All names are in namespace `Unification.DeSitterM`; a prefix such as `Potential.` below
  names the file, not a namespace (except `Comparison.`, which is the structure's namespace).

Status key for the Lean column:

- **PROVED**: the claim, as stated in the paper, is a theorem from the named inputs.
- **PROVED-WEAKER**: a theorem with an extra input the paper leaves implicit, or a weaker form.
- **INPUT**: a hypothesis or structure field in Lean, with its error budget; the paper supplies it by numerics, estimate or
  physics outside the model.
- **CERTIFIED**: the arithmetic of a quoted number is checked by `norm_num`.
- **NOT FORMALISED**: outside the spine (stated, not used).

Kind: **identity** (exact algebra), **proved** (a mathematical statement the paper proves), **numerical** (computed in the
supplement), **estimate** (EFT power counting or matching), **assumption** (taken as given).

## 2. The paper's own summary

Abstract and Sec. 1 (pp. 1–9): a two-tier +, −, + balance gives a metastable de Sitter minimum of the four-dimensional
Einstein-frame potential, with `Λ/M₄² ≃ 7 × 10⁻³⁵`. Tier one: OM5 tension nearly cancels Nil curvature plus OM5-sourced flux
in a perfect square (1.1). Tier two: along the direction (4.18), Casimir energy against fluxes and wall field gives
`A ρ⁻¹⁸ − B ρ⁻²¹ + C ρ⁻²⁴` (1.4), (4.19), with a positive minimum in a narrow window (4.23). Stability in all EFT directions is
argued twice: (i) Sec. 5.1, residual forces `j` and a comparison matrix `M` up to KK momentum `0.12/ℓ₁₁` give a nearby
stationary point and an energy shift `< 8.94 × 10⁻¹⁰` against a trial energy `≃ 1.01 × 10⁻³` (5.25)–(5.29); (ii) Secs.
5.2–5.5, two-step minimisation: a well tolerance `ε = 405 ppm` of the Casimir magnitude (5.31) against an estimated total
correction `279 ppm` (Table 3, (5.44)), giving `4.2 × 10⁻³⁵ ≲ V_min/M₄⁴ ≲ 9 × 10⁻³⁵` (5.45). The paper calls its control
"numerical rather than parametric" (p. 4).

## 3. Claim ledger

| # | Ref | PDF p. | Plain statement | Kind | Lean |
| --- | --- | --- | --- | --- | --- |
| 1 | (1.1) | 6 | `A/L⁹ − 2√(AB)/L¹² + B/L¹⁵ = L⁻⁷(√A/L − √B/L⁴)²`. | identity | PROVED `Potential.volume_square` (`A, B ≥ 0`, `L ≠ 0`); for `A, L > 0`, `B ≥ 0` zero exactly at `L³ = √B/√A`, `volume_square_eq_zero_iff`. |
| 2 | (1.1), p. 6; (2.25)–(2.26), p. 16; (2.4)–(2.5), p. 12 | 6, 12, 16 | The cross term is exactly the one completing the square: Bianchi gives twist × flux = total charge (`N c₀ = −32`), local supersymmetry gives tension = charge. | identity from two physical inputs | PROVED from INPUTs: `FirstTier` (fields `bianchi`, `bps`), `FirstTier.energy_eq`, `energy_nonneg`, `energy_eq_zero_iff`; a tension off the BPS value by `δ` lowers the floor by at most `|δ|`, `first_tier_budget`. |
| 3 | (1.2), (4.8) | 6, 32 | `a = 4F/(XY)`, `ℓ_B = 8q/(UVFZ)`, `a ℓ_B = 32q/(XYUVZ)`. | identity | Exponent vectors only (row 5). |
| 4 | p. 35 | 35 | At (4.25) `a/ℓ_B ≃ 0.99946`, so `(a − ℓ_B)²/a² ≃ 2.9 × 10⁻⁷` of the curvature energy remains in the square. | numerical | CERTIFIED `Frontier.square_remainder` (from the rounded ratio). |
| 5 | (1.3), (1.4), (4.18)–(4.19) | 6–7, 34 | Under `(X,Y) ∝ ρ^{5/2}`, `(U,V,F,W,Z) ∝ ρ`, the potential terms scale as `ρ⁻¹⁸`, `ρ⁻²¹`, `ρ⁻²⁴`. | identity | PROVED `Potential.monomial_scale` (general), `reference_degrees` (the seven term exponents, with the Einstein-frame factor `ρ⁻¹⁰`). |
| 6 | (2.42)–(2.43) | 21 | Leading Casimir density `ρ_Cas = −256 Γ(11/2)/(2π^{11/2}) Σ_{j∈(ℤ+1/2)⁵} |b_j|⁻¹¹`, `b_j` linear in `(U,V,F,W,Z)`. | proved (heat kernel, image sum) | Homogeneity PROVED `Potential.windingSum_smul` (any exponent); no winding vanishes, `halfOdd_ne_zero`. The heat-kernel integral and the prefactor: NOT FORMALISED. |
| 7 | (4.15)–(4.17) | 33–34 | Reference potential `E_ref`; `b = 0` is stationary with `∂²_b E_ref > 0`. | identity / numerical | Terms enter only through their exponents (row 5); the `b` curvature is inside the INPUT of rows 12–13. |
| 8 | (4.20) | 34 | `A, B, C > 0` in the sector of interest. | numerical | INPUT (hypotheses of `window_iff`). |
| 9 | (4.22)–(4.23) | 34 | With `x = ρ⁻³`, `V = x⁶(A − Bx + Cx²)`; stationary points solve `6A − 7Bx + 8Cx² = 0`; the larger root is a positive minimum exactly when `1/4 < AC/B² < 49/192`. | proved | PROVED `Potential.window_iff` (both directions: a stationary point with positive second derivative and positive energy exists iff the window holds), `window_localMin` (a local minimum of positive energy at some `x > 0`; the proof uses the larger root `xPlus`), `rho_localMin` (the same in `ρ`, through `potentialRho = threeTerm ∘ ρ⁻³`). Inhabited: `window_example`. |
| 10 | (4.24)–(4.25) | 35 | The flux choice `(4,4,−4,−4,20/3,79968)` and the eleven-field stationary point. | numerical | INPUT (the paper does not print `A, B, C`; they need the winding sum). |
| 11 | (4.26), (4.30) | 35, 37 | `V_ref,min/M₄⁴ ≃ 7.02 × 10⁻³⁵ > 0`, `H₄/M₄ = √(V/3M₄⁴) ≃ 4.84 × 10⁻¹⁸`. | numerical | INPUT for `V`; the Hubble arithmetic CERTIFIED `Frontier.hubble_ref` using `Cosmology.deSitterHubble` with `c = 1`. |
| 12 | (4.28), Tables 1–2 | 35–36 | All eleven eigenvalues of the normalised static Hessian are positive (smallest 16.3). | numerical | INPUT; a positive-definite form stays so under a perturbation smaller than its floor, PROVED `Minimum.posDef_of_perturb`. |
| 13 | (5.25) | 47 | Residual forces `j = (4.10 × 10⁻⁷, 2.36 × 10⁻⁵)`, comparison matrix `M = [[0.979, −0.052], [−0.052, 0.315]]`, valid for `r₁ ≤ 10⁻⁴`, `u₀ r₂ ≤ 1.05 × 10⁻⁷`. | numerical (Taylor bounds, `Stability12`) | INPUT: structure `Minimum.Comparison` (fields `lower`: the energy bound integrated from `j` and `M`; `face₁`, `face₂`: the radial force at each face of the box is at least `(M r − j)ᵢ`, the paper's footnote 20). The budgets behind the rounded entries (p. 47: `M₁₁ ≥ 0.98 − 0.000077`, `M₂₂ ≥ 0.995(0.35668 − 0.03833 − 0.00093)`, `|M₁₂| ≤ 0.000552 + 0.05071`, `j₁ ≤ 4 × 10⁻⁷ + 7.32 × 10⁻⁹`, `j₂ ≤ |(22.709, 5.334, 3.542)| × 10⁻⁶`) CERTIFIED `Frontier.budgets`; `stability12` takes the budgets, not the rounded entries, through `Comparison.weaken`. The paper's budgets bound `(E_v, −E_p)` at the origin; reading them as bounds on `V_eff` is part of this INPUT and is not implied: eliminating the warp modes adds `m j_p/M_pp` to the force on the fields they mix with (in a two-mode quadratic with the numbers of (5.25), with all of `j₂` on a warp mode, about nine times `j₁`). The box `R = (4.5 × 10⁻⁶, 7.65 × 10⁻⁵)` lies in the tested region, `Frontier.box_fits`. |
| 14 | (5.26)–(5.27), footnote 20 | 47–48 | A stationary point exists with `r ≤ M⁻¹ j < (4.44 × 10⁻⁶, 7.57 × 10⁻⁵)` (Brouwer). | proved | PROVED-WEAKER. The paper's `E(v, p)` is a saddle (minimum in the fields `v`, maximum in the warp modes `p`, `E_pp < 0`), its force field `(E_v, −E_p)` is not a gradient, and it uses Brouwer. Lean proves the statement for one function `V` (the energy after the warp constraint is solved, `V_eff`), by compactness: `Comparison.exists_min` gives a local minimum in the open box whenever `(M R − j)ᵢ > 0`. So `j` and `M` are bounds on `V_eff`, not on `E_v(0, 0)`. Lean locates the minimum only in the box `‖ξ‖ < R₁`, `‖η‖ < R₂` (finite-dimensional field spaces, `ProperSpace`), not at `r ≤ M⁻¹ j`. `M⁻¹ j` CERTIFIED, `Frontier.inv_j`. |
| 15 | (5.27) | 48 | "The mixing is too weak to overturn either positive curvature, `0.052² < 0.979 × 0.315`." | proved + numerical | PROVED `Minimum.block_pos` (a form bounded below by `M` on the two group norms is positive definite when `M₁₁ > 0` and `m² < M₁₁M₂₂`); CERTIFIED in `Frontier.stability12`. |
| 16 | (5.28) | 48 | Solving the warp constraint (`E_pp < 0`) can only raise the Hessian: `E_vv − E_vp E_pp⁻¹ E_pv ≥ E_vv`. | proved | PROVED-WEAKER, `Minimum.warp_raises`: for a quadratic energy, at a warp-stationary `p` (`E_pp p = −E_pv v`), `E(v,p) ≥ vᵀE_vv v` when `E_pp ≤ 0`. The Schur-complement Hessian statement for the nonlinear energy is not formalised. |
| 17 | (5.29) | 48 | `|E_* − E(0,0)| ≤ max_{r≥0}(jᵀr − ½rᵀMr) = ½ jᵀM⁻¹j < 8.94 × 10⁻¹⁰`. | proved + numerical | PROVED-WEAKER. `Minimum.quad_le`: `jᵀr − ½rᵀMr ≤ ½jᵀM⁻¹j` for all real `r` (an upper bound, not the equality with the maximum) and the lower half `V(z*) ≥ E₀ − ½ jᵀM⁻¹j` in `exists_min`; the number CERTIFIED in `stability12`. The upper half `E_* ≤ E(0,0) + ½jᵀM⁻¹j` is not proved: `exists_min` gives `V(z*) ≤ V(y)` on the box, but `Comparison` has no upper bound on `V(0) − E₀`. |
| 18 | p. 48 | 48 | `E(0,0) = 0.9993348175 − 0.9983279761 ≃ 1.01 × 10⁻³`, omitted windings and profile change `< 4.4 × 10⁻⁹`. | numerical | INPUT with budget (`hE` of `stability12`); the conclusion `V(z*) > 10⁻³` CERTIFIED. |
| 19 | p. 48 | 48 | "This establishes a positive local minimum of the potential with the stated momentum cutoff." | conclusion | PROVED-WEAKER from rows 13 and 18 (for `V_eff`, as row 14): `Frontier.stability12`. Joint satisfiability: `Frontier.example12` (an explicit quadratic on `ℝ × ℝ` with forces and matrix inside the budgets meets every field of `Comparison`), `example12_min`. The `10⁻³` is in the paper's normalised units of `E`, not `V/M₄⁴`. The unforced modes the paper checks separately on p. 48 are outside the statement. |
| 20 | Sec. 5.2, Fig. 3 | 49–50 | Two-step minimisation: a minimum along the valley floor `χ*(φ)` is a minimum in the combined field space. | proved (informal) | PROVED-WEAKER `Minimum.valley_min`: needs the valley to be uniform (one radius `r` for all nearby `φ`) and `χ*` continuous at the floor minimum. The paper uses both without stating them. |
| 21 | (5.31) | 51 | With `|V_rel − V₀| ≤ ε`: if `V₀ − ε > 0` throughout and every boundary point has a trial with `V₀(edge) − ε(edge) > V₀(trial) + ε(trial)`, the minimum is interior and positive. | proved | PROVED `Minimum.two_step` (from `exists_isLocalMin_of_competitor`, a compact region whose boundary points all have lower competitors); also gives the bracket used for (5.45). |
| 22 | pp. 51–52 | 51–52 | `ε = 405 ppm`; wall gap `≥ 924 ppm` at `b = ±0.35`, leaving `924 − 810 = 114 ppm`. | numerical | INPUT; arithmetic CERTIFIED `Frontier.wall_gap`. |
| 23 | Table 3, (5.44) | 57, 63 | `|V_rel − V₀| ≲ 279 ppm < 405 ppm`; entries `0.30, 25+4, 90+23, 69+11+1, 19.76, 27, 7, 1.50`. | estimate (EFT matching, power counting) | INPUT (field `band` of `two_step`); the sum `≤ 279` and the margin `126` CERTIFIED `Frontier.table3`. |
| 24 | (5.45) | 63 | `4.2 × 10⁻³⁵ ≲ V_min/M₄⁴ ≲ 9 × 10⁻³⁵`, `3.7 × 10⁻¹⁸ ≲ H₄/M₄ ≲ 5.5 × 10⁻¹⁸`. | numerical | The bracket form PROVED in `two_step`; the Hubble arithmetic CERTIFIED `Frontier.hubble_range`. |
| 25 | p. 63 | 63 | Spin-2 tower keeps its gap above `m² = 2H²` (Higuchi). | assumption | NOT FORMALISED. |
| 26 | Sec. 5.6 | 64–73 | Barrier insensitive to higher-dimension operators. | estimate | NOT FORMALISED. |
| 27 | Sec. 2.4, App. A, F | 17–20, 74–87, 109–112 | Wall Chern–Simons period fixes `p'₃ = 20/3 + 8m₃`; one global C-field realises the fluxes; their own Lean check. | proved (theirs) | NOT FORMALISED here (outside the spine; the authors' Lean covers the bundle). |
| 28 | Sec. 3 | 21–30 | Matched OM5 profiles; the localisation energy cancels against tension cross term. | estimate | Enters only through the INPUT `band`. |

## 4. The spine

1. `Potential.FirstTier.energy_eq`: tier one is a perfect square, from Bianchi and BPS (rows 1–2).
2. `Potential.reference_degrees`, `windingSum_smul`: the exponents −18, −21, −24 (rows 5–6).
3. `Potential.window_iff`, `rho_localMin`: tier two has a positive minimum exactly in `1/4 < AC/B² < 49/192` (row 9).
4. `Minimum.Comparison.exists_min`: forces and comparison matrix give an interior local minimum and the energy bound (rows
   13–17).
5. `Minimum.two_step`, `Minimum.valley_min`: the two-step argument (rows 20–21).
6. `Minimum.posDef_of_perturb`, `block_pos`, `warp_raises`: the Hessian statements (rows 12, 15, 16).
7. `Frontier.stability12` with `Frontier.example12`: the paper's numbers give a local minimum of energy above `10⁻³`
   (rows 18–19), and the inputs can all hold together.
8. `Frontier.table3`, `wall_gap`, `hubble_ref`, `hubble_range`: the quoted numbers (rows 11, 22–24).

## 5. What stays INPUT and why

- `A, B, C` (row 8) and the stationary point (row 10): need the winding sum over `(ℤ + 1/2)⁵` at the fitted radii; the
  paper does not print them.
- The comparison data `j`, `M` and their validity region (row 13): Taylor bounds over all KK modes to `0.12/ℓ₁₁`, computed
  in `Stability12`. Lean takes the integrated bounds as fields of `Comparison`.
- The correction band `|V_rel − V₀| ≤ ε` (row 23): EFT matching at the OM5 cores and loop estimates. This is the paper's
  "assumptions on local source matching and M-theory EFT power counting"; no theorem can replace it.
- The Hessian eigenvalues (row 12): numerical.

## 6. Reading against the ontology

`DeSitterM/WholeRead.lean`. READING: the compact directions of the paper are degrees of freedom (premise 2). Eleven are
stabilised (seven lengths, three shears, the wall amplitude); two bulk axions and the wall Wilson angle stay flat at this
order (p. 8). The four-dimensional record sees only the energy locked into their
configuration at the minimum, a vacuum energy `V`. Theorems:

- `vacuum_whole_iff`: a whole of prime oscillators whose curvature is `G = −(Λ_c + αV) η` (de Sitter when `Λ_c + αV > 0`) and whose matter is
  the vacuum stress `T = −V η` exists, with the assumptions of `Whole.whole_iff` (`Area` with constant `Λ_c`, `Reads`,
  `Balanced`, `LinksHotter`), exactly when `V ≥ 0`.
- `vacuum_reading`: in every such whole with curvature `−Λ η` the cuts' constant is `Λ_c = Λ − αV` (the observed `Λ` less
  the locked energy), which is at most `Λ`, and in each cut and rest frame the two reading errors add up to the waste over
  `η`, which is not negative (`Whole.identity`).
- `finite_sector_vacuum`: if the matter's charge is carried by a finite sector (the hypothesis of
  `CutStationarity.finite_charge_forces_vacuum`), the matter that the heat of a whole reads, with the links the hotter
  side, is a vacuum stress `−V η` with `V ≥ 0`.
- `witness_whole`: at the one point of `LambdaWitness.region`, its geometry with constant `Λ` carries such a whole for every
  split `Λ = Λ_c + αV` with `V ≥ 0`, with constant `Λ_c`. This is pointwise: the region has one point, so
  `field_equation_of_links` (which needs a chart) is not used.
- `frontier_whole`: the minimum of `stability12`, its energy converted by any positive unit `κ` (the `10⁻³` is in the
  paper's normalised units, not `V/M₄⁴`), is the matter of one with any chosen real constant `Λ_c`; its curvature is
  de Sitter when `Λ_c + ακV > 0`, in particular for every `Λ_c ≥ 0`.

`Whole.Reads` is what places `V` on the matter side: it is an assumption of each theorem above, as in
`Whole.whole_iff`; `BallModular.charge_of_conformal` does not cover `T = −V η`.

READING (stated in the module): a positive `Λ` is energy locked into the configuration of the compact degrees of freedom
(premise 22). Its sign is the sign of heat that the matter takes from the hotter links (`Whole.LinksHotter.energy_nonneg`),
so locked vacuum energy cannot be negative; an anti-de Sitter minimum can sit in a whole only through the cuts' constant,
never as locked energy. The paper's negative contributions (OM5 tension, Casimir energy) are admissible because only their
total is locked: the de Sitter condition `V₀ − ε > 0` of (5.31) is the condition for the minimum's energy to be locked.

## 7. Not done

- The heat-kernel derivation of (2.42) and the Gamma-function prefactor.
- Brouwer's theorem (not in Mathlib): replaced by a compactness argument on `V_eff`, the energy with the warp constraint
  solved. The paper's saddle-point statement for `E(v, p)` itself (rows 14, 17) is not proved; Lean's inputs are bounds on
  `V_eff`. The step from bounds on `E(v, p)` to bounds on `V_eff` (`warp_raises` covers the quadratic part) is not
  formalised for the full nonlinear energy.
- `field_equation_of_links` over a chart: `LambdaWitness` has one point, so the ontology theorems are pointwise.
- Sec. 5.6 operator sensitivity, App. A–F, the spin-2 gap assumption.
