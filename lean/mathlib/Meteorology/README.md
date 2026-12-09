# Meteorology (`lean/mathlib/Meteorology`)

Machine-checked atmospheric physics and forecast interpolation theorems over exact real numbers `ℝ` (Lean 4.36 + Mathlib `v4.36.0`), backing the Isobar weather core specified in `~/Projects/constraint/specs/isobar/DESIGN.md`.

> **Scope (`ℝ`, not `f64`):** Every theorem in this library is proved over mathematical real numbers `ℝ`. Floating-point (`f64`) rounding error, subnormal/overflow limits, and `NaN` propagation in Rust (`crates/isobar-core`) or TypeScript (`web/src/lib/`) are **not** formalised here.

Every theorem and helper lemma is proved directly in Mathlib with zero `sorry`, zero `admit`, zero `native_decide`, and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```sh
cd lean/mathlib
lake build Meteorology
./verify.sh
```

## Declaration Count

`verify.sh` audits every `theorem` and `lemma` declared under `Meteorology/`. Core theorems, supporting helper lemmas, and the `Meteorology.Turbulence` Reading are separated below:

| Module | Main theorems (`theorem`) | Helper lemmas (`lemma`) | Subtotal |
| --- | ---: | ---: | ---: |
| `Meteorology/Moisture.lean` | 14 | 8 | 22 |
| `Meteorology/Apparent.lean` | 13 | 2 | 15 |
| `Meteorology/Ladder.lean` | 16 | 13 | 29 |
| `Meteorology/Geostrophic.lean` | 10 | 4 | 14 |
| `Meteorology/Hydrostatic.lean` | 8 | 0 | 8 |
| `Meteorology/Adiabat.lean` | 11 | 1 | 12 |
| **Core Meteorology subtotal** | **72** | **28** | **100** |
| `Meteorology/Turbulence.lean` (*Reading*, separate) | 4 Reading instantiations | 5 Reading helpers | 9 |
| **Total audited by `verify.sh`** | **76** | **33** | **109** |

## Theorem Table

### 1. Moisture (`Meteorology/Moisture.lean`)

Magnus–Tetens saturation vapour pressure $e_s(T) = 6.105 \exp\!\left(\frac{17.27\,T}{237.7 + T}\right)\ \text{hPa}$ and its exact real inverse $T_d(e) = \frac{237.7 \ln(e / 6.105)}{17.27 - \ln(e / 6.105)}$ over `ℝ`. Let $U = 6.105\,e^{17.27}$.

*Helper lemmas (8):* `magnusA_pos`, `magnusB_pos`, `magnusC_pos`, `magnusUpperBound_pos`, `magnusExponent_eq_sub`, `magnusExponent_lt_magnusB`, `magnusExponent_strictMonoOn`, `log_div_magnusA_lt_magnusB`.

| Lean theorem | Exact statement (over `ℝ`) | Isobar / Rust function backed |
| --- | --- | --- |
| `satVapourPressure_pos` | $\forall T \in \mathbb{R},\ e_s(T) > 0$ | `isobar_core::moisture` (Magnus $e_s$, `web/src/lib/feels.ts`) |
| `satVapourPressure_lt_upperBound` | For $T > -237.7$, $e_s(T) < 6.105\,e^{17.27}$ | `isobar_core::moisture` (exact Magnus image upper bound) |
| `satVapourPressure_strictMonoOn` | $e_s$ is strictly increasing on $(-237.7, +\infty)$ | `isobar_core::moisture` ($e_s$ monotonicity) |
| `satVapourPressure_lt_iff`, `satVapourPressure_le_iff` | For $T_1, T_2 > -237.7$, $e_s(T_1) < e_s(T_2) \iff T_1 < T_2$ (and $\le$) | `isobar_core::moisture` (order preservation) |
| `dewPoint_gt_neg_magnusC` | For $0 < e < U$, $T_d(e) > -237.7$ | `isobar_core::moisture` (dew-point domain safety) |
| `satVapourPressure_dewPoint` | For $0 < e < U$, $e_s(T_d(e)) = e$ | `isobar_core::moisture` (`RH ↔ Td` right inverse) |
| `dewPoint_satVapourPressure` | For $T > -237.7$, $T_d(e_s(T)) = T$ | `isobar_core::moisture` (`RH ↔ Td` left inverse / 100% RH) |
| `dewPoint_le_iff_le_satVapourPressure` | For $0 < e < U$ and $T > -237.7$, $T_d(e) \le T \iff e \le e_s(T)$ | `isobar_core::moisture` (saturation invariant) |
| `dewPoint_lt_iff_lt_satVapourPressure` | For $0 < e < U$ and $T > -237.7$, $T_d(e) < T \iff e < e_s(T)$ | `isobar_core::moisture` (strict sub-saturation invariant) |
| `dewPoint_le_iff_relativeHumidity_le_one` | For $0 < e < U$ and $T > -237.7$, $T_d(e) \le T \iff \mathrm{RH}(e, T) \le 1$ | `isobar_core::moisture` (`RH ≤ 100% ⇔ Td ≤ T`) |
| `dewPoint_vapourPressureFromRH_le` | For $0 < \mathrm{rh} \le 1$ (strictly positive; excludes $\mathrm{rh} = 0$ where $\ln 0$ is singular) and $T > -237.7$, $T_d(\mathrm{rh}\cdot e_s(T)) \le T$ | `isobar_core::moisture` (RH-to-dew-point bound) |
| `dewPoint_strictMonoOn`, `dewPoint_lt_iff` | $T_d(e)$ is strictly increasing on $(0, U)$; for $e_1, e_2 \in (0, U)$, $T_d(e_1) < T_d(e_2) \iff e_1 < e_2$ | `isobar_core::moisture` (dew-point monotonicity) |

### 2. Apparent Temperature (`Meteorology/Apparent.lean`)

Steadman (1994) apparent temperature $\mathrm{AT}(T_a, e, w_s, Q) = T_a + 0.348\,e - 0.70\,w_s + \frac{0.70\,Q}{w_s + 10} - 4.25$ over `ℝ`.

*Helper lemmas (2):* `apparentTemp_ws_sub`, `apparentTemp_Q_zero`.

| Lean theorem | Exact statement (over `ℝ`) | Isobar / Rust function backed |
| --- | --- | --- |
| `apparentTemp_strictMono_Ta` | For all $e, w_s, Q \in \mathbb{R}$, $T_a \mapsto \mathrm{AT}(T_a, e, w_s, Q)$ is strictly increasing on $\mathbb{R}$ | `isobar_core::feels` (Steadman AT, `web/src/lib/feels.ts`) |
| `apparentTemp_strictMono_e` | For all $T_a, w_s, Q \in \mathbb{R}$, $e \mapsto \mathrm{AT}(T_a, e, w_s, Q)$ is strictly increasing on $\mathbb{R}$ | `isobar_core::feels` (humidity contribution) |
| `apparentTemp_strictMono_Q` | For $w_s \ge 0$, $Q \mapsto \mathrm{AT}(T_a, e, w_s, Q)$ is strictly increasing on $\mathbb{R}$ | `isobar_core::feels` (`0.1 · shortwave` solar term) |
| `apparentTemp_ws_lt_iff` | For $0 \le w_{s,1} < w_{s,2}$, $\mathrm{AT}(w_{s,2}) < \mathrm{AT}(w_{s,1}) \iff -(w_{s,1}+10)(w_{s,2}+10) < Q$ | `isobar_core::feels` (exact pairwise wind-cooling iff) |
| `apparentTemp_ws_gt_of_lt_neg_prod` | For $0 \le w_{s,1} < w_{s,2}$ and $Q < -(w_{s,1}+10)(w_{s,2}+10)$, $\mathrm{AT}(w_{s,1}) < \mathrm{AT}(w_{s,2})$ | `isobar_core::feels` (pairwise reversal under strong radiative cooling) |
| `hasDerivAt_apparentTemp_ws` | For $w_s + 10 \ne 0$, `HasDerivAt (fun w => apparentTemp Ta e w Q) (-0.70 * (1 + Q / (ws + 10)^2)) ws` | `isobar_core::feels` (exact wind-speed derivative) |
| `apparentTemp_ws_deriv_neg_iff` | For $w_s \ge 0$ and `HasDerivAt (fun w => apparentTemp Ta e w Q) dAT ws`, $d\mathrm{AT} < 0 \iff -(w_s+10)^2 < Q$ | `isobar_core::feels` (local wind-cooling sign iff) |
| `apparentTemp_strictAntiOn_ws_iff` | `StrictAntiOn (fun ws => apparentTemp Ta e ws Q) (Set.Ici 0)` $\iff -100 \le Q$ (sharp at $Q = -100$) | `isobar_core::feels` (sharp global wind-cooling iff) |
| `apparentTemp_strictAntiOn_ws_of_ge_neg_hundred`, `apparentTemp_strictAntiOn_ws_of_nonneg` | For $Q \ge -100$ (and in particular all $Q \ge 0$), $\mathrm{AT}$ is strictly decreasing in $w_s$ on $[0, +\infty)$ | `isobar_core::feels` (day/night wind-chill monotonicity) |
| `apparentTemp_le_of_Q_eq_zero`, `apparentTemp_Q_zero_ws_zero` | For $Q = 0$ and $w_s \ge 0$, $\mathrm{AT}(T_a, e, w_s, 0) \le T_a + 0.348\,e - 4.25$, with equality at $w_s = 0$ | `isobar_core::feels` (night `Q = 0` shade bound) |
| `apparentTemp_strictMonoOn_dewPoint` | For all $T_a, w_s, Q \in \mathbb{R}$, $T_d \mapsto \mathrm{AT}(T_a, e_s(T_d), w_s, Q)$ is strictly increasing on $(-237.7, +\infty)$ | `isobar_core::feels` (dew-point-preferred path) |

### 3. Forecast Ladder & Rain Rate (`Meteorology/Ladder.lean`)

Exact real-number (`ℝ`) model of the linear frame blend $v(t) = (1 - t)\,a + t\,b$, clamped $n$-knot piecewise-linear ladder interpolation `clampedLadder` over a strictly increasing `(hour, value)` list, and step rain rate $r = (A_1 - A_0) / \text{gap}$. Floating-point (`f64`) arithmetic in Rust/TypeScript is not covered.

*Helper lemmas (13):* `blend_const`, `timeFraction_left`, `timeFraction_right`, `knotsMin_le_head`, `head_le_knotsMax`, `knotsMin_le_of_mem`, `le_knotsMax_of_mem`, `knotsMin_mem`, `knotsMax_mem`, `clampedLadderAux_at_knot`, `clampedLadderAux_ge_knotsMin`, `clampedLadderAux_le_knotsMax`, `continuous_clampedLadderAux`.

| Lean theorem | Exact statement (over `ℝ`, not `f64`) | Isobar / Rust function backed |
| --- | --- | --- |
| `blend_zero`, `blend_one` | `blend a b 0 = a` and `blend a b 1 = b` for all $a, b \in \mathbb{R}$ | `isobar_core::ladder::sample` (`web/src/lib/interpolate.ts`) |
| `blend_ge_min`, `blend_le_max`, `blend_mem_Icc` | For $t \in [0, 1]$, $\min(a, b) \le \text{blend}\,a\,b\,t \le \max(a, b)$ | `isobar_core::ladder::sample` (single-step no-overshoot) |
| `timeFraction_mem_Icc` | For $h_0 < h_1$ and $x \in [h_0, h_1]$, `timeFraction h₀ h₁ x ∈ [0, 1]` | `isobar_core::ladder::frame_blend` (actual-gap weight) |
| `clampedLadder_left_clamp` | For nonempty `(h₀, v₀) :: rest` and $x \le h_0$, `clampedLadder ((h₀, v₀) :: rest) x = v₀` | `isobar_core::ladder::sample` (pre-first-hour clamp) |
| `clampedLadder_right_clamp` | For strictly increasing `(h₀, v₀) :: rest` and $x \ge h_{\text{last}}$, `clampedLadder` equals $v_{\text{last}}$ | `isobar_core::ladder::sample` (post-last-hour clamp) |
| `clampedLadder_at_knot` | For strictly increasing `knots` and `(h, v) ∈ knots`, `clampedLadder knots h = v` | `isobar_core::ladder::sample` (exact knot agreement) |
| `clampedLadder_on_segment` | For strictly increasing `pre ++ (hᵢ, vᵢ) :: (hⱼ, vⱼ) :: suf` and $x \in [h_i, h_j]$, `clampedLadder` equals `blend vᵢ vⱼ (timeFraction hᵢ hⱼ x)` | `isobar_core::ladder::frame_blend` (interior linear blend) |
| `clampedLadder_mem_Icc` | For strictly increasing `(h₀, v₀) :: rest` and all $x \in \mathbb{R}$, `knotsMin ≤ clampedLadder knots x ≤ knotsMax` (where `knotsMin`/`knotsMax` are attained knot extrema) | `isobar_core::ladder::sample` (global $n$-knot no-overshoot) |
| `continuous_clampedLadder` | For any strictly increasing `knots`, `Continuous (clampedLadder knots)` on all of $\mathbb{R}$ | `isobar_core::ladder` (scrubbing continuity across all $n$ knots and step changes) |
| `rainRate_nonneg` | For $a_0 \le a_1$ and $\text{gap} > 0$, $0 \le \text{rainRate}\,a_0\,a_1\,\text{gap}$ | `isobar_core::rain` (step rain rate nonnegativity) |
| `rainRate_mul_gap`, `rainRate_recovers_accum`, `rainRate_sum_recovers_total` | For $\text{gap} \ne 0$, $\text{rate}\cdot\text{gap} = a_1 - a_0$, $a_0 + \text{rate}\cdot\text{gap} = a_1$, and for $\forall k < n,\ \text{gap}(k) \ne 0$, $\sum_{k=0}^{n-1} \text{rate}_k \cdot \text{gap}_k = a(n) - a(0)$ | `isobar_core::rain` (single- and multi-step accumulation conservation) |

### 4. Geostrophic Balance (`Meteorology/Geostrophic.lean`)

Horizontal geostrophic wind $\mathbf{v}_g = \frac{1}{\rho f}\,\mathbf{k} \times \nabla p$ on $\mathbb{R}^2$. Note that geographic labels ("Southern Hemisphere", "Northern Hemisphere", "low", "high") enter purely as explicit sign hypotheses on $f$ and $\mathbf{r} \cdot \nabla p$.

*Helper lemmas (4):* `normSq_nonneg`, `normSq_pos_of_ne_zero`, `vecNorm_nonneg`, `rot90_rot90`.

| Lean theorem | Exact statement (over `ℝ²`) | Atmospheric physics interpretation |
| --- | --- | --- |
| `geostrophicWind_balance`, `geostrophicWind_unique` | For $\rho \ne 0$ and $f \ne 0$, $\mathbf{v}_g$ is the unique vector in $\mathbb{R}^2$ solving $f(\mathbf{k} \times \mathbf{v}) = -\frac{1}{\rho}\nabla p$ | Geostrophic momentum balance |
| `geostrophicWind_dot_gradP` | For all $\rho, f \in \mathbb{R}$ and $\nabla p \in \mathbb{R}^2$, $\mathbf{v}_g \cdot \nabla p = 0$ | Flow orthogonal to $\nabla p$ (along isobars) |
| `geostrophicWind_norm`, `geostrophicWind_norm_strictMono` | For $\rho > 0$ and $f \ne 0$, $\|\mathbf{v}_g\| = \|\nabla p\| / (\rho |f|)$, strictly increasing in $\|\nabla p\|$ | MSLP gradient-to-wind speed scaling |
| `cross2D_geostrophicWind` | For all $\rho, f \in \mathbb{R}$ and $\mathbf{r}, \nabla p \in \mathbb{R}^2$, $\text{cross2D}\,\mathbf{r}\,\mathbf{v}_g = (\mathbf{r} \cdot \nabla p) / (\rho f)$ | Signed angular-momentum identity |
| `southern_hemisphere_low_clockwise` | Under sign hypotheses $\rho > 0$, $f < 0$, and $\mathbf{r} \cdot \nabla p > 0$, $\text{cross2D}\,\mathbf{r}\,\mathbf{v}_g < 0$ | SH ($f < 0$) low ($\mathbf{r}\cdot\nabla p > 0$) clockwise sign |
| `northern_hemisphere_low_counterclockwise` | Under sign hypotheses $\rho > 0$, $f > 0$, and $\mathbf{r} \cdot \nabla p > 0$, $\text{cross2D}\,\mathbf{r}\,\mathbf{v}_g > 0$ | NH ($f > 0$) low ($\mathbf{r}\cdot\nabla p > 0$) counterclockwise sign |
| `southern_hemisphere_high_counterclockwise` | Under sign hypotheses $\rho > 0$, $f < 0$, and $\mathbf{r} \cdot \nabla p < 0$, $\text{cross2D}\,\mathbf{r}\,\mathbf{v}_g > 0$ | SH ($f < 0$) high ($\mathbf{r}\cdot\nabla p < 0$) counterclockwise sign |
| `buys_ballot_southern_hemisphere` | Under sign hypotheses $\rho > 0$, $f < 0$, and $\nabla p \ne (0, 0)$, $\text{cross2D}\,\nabla p\,\mathbf{v}_g < 0$ | SH ($f < 0$) Buys Ballot sign law |

### 5. Hydrostatic Balance (`Meteorology/Hydrostatic.lean`)

Ideal gas $\rho = p / (R T)$, scale height $H = R T / g$, and isothermal pressure $p(z) = p_0 \exp(-g z / (R T))$ over `ℝ`.

*Helper lemmas (0).*

| Lean theorem | Exact statement (over `ℝ`) | Atmospheric physics interpretation |
| --- | --- | --- |
| `scaleHeight_pos` | For $R, T, g > 0$, $H = R T / g > 0$ | Positive isothermal scale height |
| `isothermalPressure_eq_scaleHeight` | For $g, R, T \ne 0$ and $z \in \mathbb{R}$, $p(z) = p_0 \exp(-z / H)$ | Scale-height form of barometric profile |
| `isothermalPressure_zero`, `isothermalPressure_pos` | $p(0) = p_0$; for $p_0 > 0$, $p(z) > 0$ for all $z \in \mathbb{R}$ | Surface boundary condition and positivity |
| `isothermalPressure_scaleHeight` | For $g, R, T \ne 0$, $p(H) = p_0 e^{-1}$ | One-scale-height $e$-folding |
| `isothermalPressure_strictAnti` | For $p_0, g, R, T > 0$, $z \mapsto p(z)$ is strictly decreasing on $\mathbb{R}$ | Vertical pressure-level ordering |
| `hasDerivAt_isothermalPressure` | For all $p_0, g, R, T, z \in \mathbb{R}$, `HasDerivAt (isothermalPressure p₀ g R T) (-(idealGasDensity R T (p z) * g)) z` | Isothermal hydrostatic ODE solution |
| `isothermalPressure_unique` | On any convex $s \subseteq \mathbb{R}$ with $0 \in s$, for $g, R, T > 0$, any $p$ with $p(0) = p_0$ and `HasDerivWithinAt p (-(idealGasDensity R T (p z) * g)) s z` on $s$ equals `isothermalPressure p₀ g R T` on $s$ | Uniqueness on any convex altitude domain containing $0$ |

### 6. Potential Temperature & Hydrostatic Isentropic Column (`Meteorology/Adiabat.lean`)

Poisson's potential temperature $\theta(T, p) = T\,(p_0 / p)^{R / c_p}$ and dry adiabatic lapse rate $\Gamma_d = g / c_p$ over `ℝ`.

> **Modelling scope:** The lapse-rate theorems describe a **hydrostatic isentropic column** where the same temperature profile $T(z)$ enters both Poisson's formula $\theta(T(z), p(z))$ and the ideal-gas hydrostatic density $\rho = p / (R T)$. The first law of thermodynamics and a displaced parcel with $T_{\text{parcel}} \ne T_{\text{env}}$ are not formalised here.

*Helper lemmas (1):* `potentialTemp_eq_mul_rpow_neg`.

| Lean theorem | Exact statement (over `ℝ`) | Atmospheric physics interpretation |
| --- | --- | --- |
| `potentialTemp_pos`, `potentialTemp_at_ref` | For $p_0, T, p > 0$, $\theta > 0$; for $p_0 > 0$, $\theta(T, p_0) = T$ | Basic potential-temperature properties |
| `hasDerivWithinAt_potentialTemp`, `hasDerivAt_potentialTemp` | For $p_0, p(z) > 0$ and `HasDerivWithinAt` (or `HasDerivAt`) of $T, p$ at $z$, $\frac{d\theta}{dz} = \left(dT - \frac{R}{c_p} T(z) \frac{dp}{p(z)}\right)(p_0/p(z))^{R/c_p}$ | Vertical derivative of Poisson's $\theta$ |
| `hasDerivWithinAt_potentialTemp_hydrostatic`, `hasDerivAt_potentialTemp_hydrostatic` | Additionally assuming $R, c_p, T(z) > 0$ and hydrostatic $dp/dz = -\rho g$ (same $T(z)$), $\frac{d\theta}{dz} = \left(dT + \frac{g}{c_p}\right)(p_0/p(z))^{R/c_p}$ | Hydrostatic column $\theta$-gradient |
| `dry_adiabatic_lapse_rate`, `dry_adiabatic_lapse_rate_of_const_potentialTemp` | Under `hasDerivAt_potentialTemp_hydrostatic`'s hypotheses ($p_0, R, c_p, T(z), p(z) > 0$) and $d\theta/dz = 0$ (or constant $\theta$), $dT = -g / c_p$ | Hydrostatic isentropic column lapse rate |
| `dry_adiabat_temp_linear` | On any convex $s \ni 0$, with $p_0, R, c_p > 0$, $T, p > 0$ on $s$, `DifferentiableOn ℝ T s`, hydrostatic `HasDerivWithinAt p (-ρ g) s z` on $s$, and $\theta = \theta_0$ on $s$: $\forall z \in s,\ T(z) = T(0) - (g / c_p)\,z$ | Linear temperature profile on a convex altitude domain |
| `dry_adiabat_temp_linear_satisfiable` | For any $T_0, p_0, R, c_p, g > 0$ and $0 \le H < c_p T_0 / g$, the explicit polytropic column on $[0, H]$ satisfies every hypothesis of `dry_adiabat_temp_linear` | Non-vacuity witness on bounded domains $[0, H]$ below $c_p T_0 / g$ |
| `static_stability_iff` | Under `hasDerivAt_potentialTemp_hydrostatic`'s hypotheses ($p_0, R, c_p, T(z), p(z) > 0$) and `HasDerivAt (θ ∘ (T, p)) dθ z`, $0 < d\theta \iff -dT < g / c_p$ | Derivative-based dry static stability criterion |

### 7. Boundary-Layer Turbulence Bridge (`Meteorology/Turbulence.lean`) — *Reading* (counted separately)

> **Status: Reading, not a new turbulence derivation and not counted among the 72 core Meteorology theorems.** Reuses `Unification.K41FromLedger` unchanged without editing any file under `Unification/`.

*Reading helper lemmas (5):* `reynolds_pos`, `dissipation_pos`, `kolmogorovMicroscale_pos`, `cutoffWavenumber_pos`, `cutoffWavenumber_eq`.

| Lean declaration | Exact statement (over `ℝ`) | Role |
| --- | --- | --- |
| `AtmosphericBoundaryLayerReading.cutoff_balance_holds` | By definition of $k_d = 1/\eta = (\varepsilon/\nu^3)^{1/4}$, directly instantiates `Unification.K41FromLedger.cutoff_balance_iff` to give `resetRate ν k_d = 1 / derivedTau ε k_d` | Definitional specialization of `cutoff_balance_iff` to ABL parameters |
| `AtmosphericBoundaryLayerReading.scale_separation_eq_reynolds_three_fourths` | Instantiates `Unification.K41FromLedger.cutoff_reynolds_iff` on $(U, L, \nu)$ to give $L / \eta = \mathrm{Re}^{3/4}$ | Reading specialization for ABL scale separation |
| `standardABL_reynolds`, `standardABL_scale_separation` | Exact rational/real specialization of the Reading at $U = 10$, $L = 1000$, $\nu = 1.5 \times 10^{-5}$: $\mathrm{Re} = \frac{2}{3}\times 10^9$ and $L/\eta = (\frac{2}{3}\times 10^9)^{3/4}$ | Concrete rational evaluation of the Reading (not an empirical or floating-point check) |
