# Meteorology (`lean/mathlib/Meteorology`)

Machine-checked atmospheric physics and forecast interpolation theorems over `ℝ` (Lean 4.36 + Mathlib `v4.36.0`), backing the Isobar weather core specified in `~/Projects/constraint/specs/isobar/DESIGN.md`.

Every theorem is proved directly in Mathlib with zero `sorry`, zero `admit`, zero `native_decide`, and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```sh
cd lean/mathlib
lake build Meteorology
./verify.sh
```

## Theorem Table

### 1. Moisture (`Meteorology/Moisture.lean`)

Magnus–Tetens saturation vapour pressure $e_s(T) = 6.105 \exp\!\left(\frac{17.27\,T}{237.7 + T}\right)\ \text{hPa}$ and its exact inverse $T_d(e)$.

| Lean theorem | Plain statement | Isobar / Rust function backed |
| --- | --- | --- |
| `satVapourPressure_pos` | $e_s(T) > 0$ for every $T \in \mathbb{R}$ | `isobar_core::moisture` (Magnus $e_s$, `web/src/lib/feels.ts`) |
| `satVapourPressure_lt_upperBound` | $e_s(T) < 6.105\,e^{17.27}$ on $T > -237.7$ | `isobar_core::moisture` (exact Magnus image upper bound) |
| `satVapourPressure_strictMonoOn` | $e_s$ is strictly increasing on $T > -237.7$ | `isobar_core::moisture` ($e_s$ monotonicity) |
| `satVapourPressure_lt_iff`, `satVapourPressure_le_iff` | $e_s(T_1) < e_s(T_2) \iff T_1 < T_2$ (and $\le$) on $T > -237.7$ | `isobar_core::moisture` (order preservation) |
| `dewPoint_gt_neg_magnusC` | $T_d(e) > -237.7$ for $e \in (0, 6.105\,e^{17.27})$ | `isobar_core::moisture` (dew-point domain safety) |
| `satVapourPressure_dewPoint` | $e_s(T_d(e)) = e$ on $(0, 6.105\,e^{17.27})$ | `isobar_core::moisture` (`RH ↔ Td` round-trip) |
| `dewPoint_satVapourPressure` | $T_d(e_s(T)) = T$ for $T > -237.7$ | `isobar_core::moisture` (100% RH identity) |
| `dewPoint_le_iff_le_satVapourPressure` | $T_d(e) \le T \iff e \le e_s(T)$ | `isobar_core::moisture` (saturation invariant) |
| `dewPoint_le_iff_relativeHumidity_le_one` | $T_d(e) \le T \iff \mathrm{RH}(e, T) \le 1$ ($\mathrm{RH} \le 100\%$) | `isobar_core::moisture` (`RH ≤ 100% ⇔ Td ≤ T`) |
| `dewPoint_vapourPressureFromRH_le` | For $0 < \mathrm{RH} \le 1$ and $T > -237.7$, $T_d(\mathrm{RH}\cdot e_s(T)) \le T$ | `isobar_core::moisture` (RH-to-dew-point clamp invariant) |
| `dewPoint_strictMonoOn`, `dewPoint_lt_iff` | $T_d(e)$ is strictly increasing in $e$ on $(0, 6.105\,e^{17.27})$ | `isobar_core::moisture` (dew-point monotonicity) |

### 2. Apparent Temperature (`Meteorology/Apparent.lean`)

Steadman (1994) apparent temperature $\mathrm{AT}(T_a, e, w_s, Q) = T_a + 0.348\,e - 0.70\,w_s + \frac{0.70\,Q}{w_s + 10} - 4.25$.

| Lean theorem | Plain statement | Isobar / Rust function backed |
| --- | --- | --- |
| `apparentTemp_strictMono_Ta` | $\mathrm{AT}$ is strictly increasing in air temperature $T_a$ | `isobar_core::feels` (Steadman AT, `web/src/lib/feels.ts` / `FeelsEvaluate`) |
| `apparentTemp_strictMono_e` | $\mathrm{AT}$ is strictly increasing in vapour pressure $e$ | `isobar_core::feels` (humidity contribution) |
| `apparentTemp_strictMono_Q` | $\mathrm{AT}$ is strictly increasing in absorbed radiation $Q$ for $w_s \ge 0$ | `isobar_core::feels` (`0.1 · shortwave` solar term) |
| `apparentTemp_ws_sub`, `apparentTemp_ws_lt_iff` | For $0 \le w_{s,1} < w_{s,2}$, $\mathrm{AT}(w_{s,2}) < \mathrm{AT}(w_{s,1}) \iff -(w_{s,1}+10)(w_{s,2}+10) < Q$ | `isobar_core::feels` (exact wind-chill condition) |
| `hasDerivAt_apparentTemp_ws`, `apparentTemp_ws_deriv_neg_iff` | $\partial \mathrm{AT}/\partial w_s = -0.70(1 + Q/(w_s+10)^2) < 0 \iff -(w_s+10)^2 < Q$ | `isobar_core::feels` (wind-speed sensitivity) |
| `apparentTemp_strictAntiOn_ws_of_ge_neg_hundred`, `apparentTemp_strictAntiOn_ws_of_nonneg` | $\mathrm{AT}$ is strictly decreasing in $w_s \ge 0$ whenever $Q \ge -100$ (in particular all $Q \ge 0$) | `isobar_core::feels` (day/night wind-chill monotonicity) |
| `apparentTemp_ws_gt_of_lt_neg_prod` | Converse: if $Q < -(w_{s,1}+10)(w_{s,2}+10)$, wind raises $\mathrm{AT}$ (sharpness of threshold) | `isobar_core::feels` (threshold sharpness) |
| `apparentTemp_Q_zero`, `apparentTemp_le_of_Q_eq_zero`, `apparentTemp_Q_zero_ws_zero` | With $Q = 0$ and $w_s \ge 0$, $\mathrm{AT} \le T_a + 0.348\,e - 4.25$ (attained at $w_s = 0$) | `isobar_core::feels` (night `Q = 0` shade bound) |
| `apparentTemp_strictMonoOn_dewPoint` | $\mathrm{AT}(T_a, e_s(T_d), w_s, Q)$ is strictly increasing in $T_d > -237.7$ | `isobar_core::feels` (dew-point-preferred path) |

### 3. Forecast Ladder & Rain Rate (`Meteorology/Ladder.lean`)

Linear frame blend $v(t) = (1 - t)\,a + t\,b$ and step rain rate $r = (A_1 - A_0) / \Delta t$.

| Lean theorem | Plain statement | Isobar / Rust function backed |
| --- | --- | --- |
| `blend_zero`, `blend_one`, `blend_const` | $v(0) = a$, $v(1) = b$, and constant values stay constant | `isobar_core::ladder::sample` (`web/src/lib/interpolate.ts`) |
| `blend_ge_min`, `blend_le_max`, `blend_mem_Icc` | For $t \in [0, 1]$, $\min(a, b) \le v(t) \le \max(a, b)$ (no overshoot) | `isobar_core::ladder::sample` (bounded interpolation) |
| `blend_knot_eq` | Segment $k$ at $t = 1$ equals segment $k + 1$ at $t = 0$ | `isobar_core::ladder::frame_blend` (knot agreement) |
| `timeFraction_mem_Icc`, `piecewiseLadder_at_knot` | On $[h_0, h_1]$, $t = (x - h_0)/(h_1 - h_0) \in [0, 1]$ and hits $v_1$ at $h_1$ | `isobar_core::ladder::frame_blend` (actual-gap blend weight) |
| `continuous_piecewiseLadder`, `continuousAt_piecewiseLadder_knot` | Piecewise-linear ladder across $h_0 < h_1 < h_2$ is continuous everywhere, including at knot $h_1$ | `isobar_core::ladder` (scrubbing continuity across 3 h / 6 h step changes) |
| `rainRate_nonneg` | Monotone accumulation $A_0 \le A_1$ with $\text{gap} > 0$ gives rate $\ge 0$ | `isobar_core::rain` (step rain rate) |
| `rainRate_mul_gap`, `rainRate_recovers_accum`, `rainRate_sum_recovers_total` | $\text{rate}\cdot\text{gap} = A_1 - A_0$, and multi-step sum telescopes to $A_n - A_0$ | `isobar_core::rain` (accumulation conservation across steps) |

### 4. Geostrophic Balance (`Meteorology/Geostrophic.lean`)

Horizontal geostrophic wind $\mathbf{v}_g = \frac{1}{\rho f}\,\mathbf{k} \times \nabla p$ on $\mathbb{R}^2$.

| Lean theorem | Plain statement | Isobar / atmospheric physics backed |
| --- | --- | --- |
| `geostrophicWind_balance`, `geostrophicWind_unique` | $\mathbf{v}_g$ is the unique solution to $f(\mathbf{k} \times \mathbf{v}_g) = -\frac{1}{\rho}\nabla p$ | Isobar MSLP synoptic wind-field physics |
| `geostrophicWind_dot_gradP` | $\mathbf{v}_g \cdot \nabla p = 0$ (wind flows along isobars) | Isobar isobar-contouring / wind alignment |
| `geostrophicWind_norm`, `geostrophicWind_norm_strictMono` | $\|\mathbf{v}_g\| = \|\nabla p\| / (\rho |f|)$; tighter isobars imply stronger wind | Isobar MSLP gradient-to-wind scaling |
| `cross2D_geostrophicWind` | $(\mathbf{r} \times \mathbf{v}_g)_z = (\mathbf{r} \cdot \nabla p) / (\rho f)$ | Synoptic angular-momentum / circulation sign |
| `southern_hemisphere_low_clockwise` | For $\rho > 0$, $f < 0$, and outward $\mathbf{r} \cdot \nabla p > 0$, $(\mathbf{r} \times \mathbf{v}_g)_z < 0$ (clockwise) | Australian / Southern Hemisphere cyclone circulation |
| `northern_hemisphere_low_counterclockwise`, `southern_hemisphere_high_counterclockwise`, `buys_ballot_southern_hemisphere` | Companion NH low, SH high, and SH Buys Ballot sign laws | Hemispheric synoptic sanity checks |

### 5. Hydrostatic Balance (`Meteorology/Hydrostatic.lean`)

Ideal gas $\rho = p / (R T)$, scale height $H = R T / g$, and isothermal pressure $p(z) = p_0 \exp(-g z / (R T))$.

| Lean theorem | Plain statement | Isobar / atmospheric physics backed |
| --- | --- | --- |
| `scaleHeight_pos`, `isothermalPressure_eq_scaleHeight` | $H = R T / g > 0$ and $p(z) = p_0 \exp(-z / H)$ | Pressure-altitude / barometric scale height |
| `isothermalPressure_zero`, `isothermalPressure_pos`, `isothermalPressure_scaleHeight`, `isothermalPressure_strictAnti` | $p(0) = p_0$, $p(z) > 0$, $p(H) = p_0 e^{-1}$, strictly decreasing with altitude | Vertical pressure-level ordering |
| `hasDerivAt_isothermalPressure` | $\frac{dp}{dz} = -\rho g$ (`HasDerivAt`) | Hydrostatic balance differential equation |
| `isothermalPressure_unique` | Unique global solution on $\mathbb{R}$ with $p(0) = p_0$ (integrating factor proof) | Uniqueness of barometric pressure profile |

### 6. Potential Temperature & Dry Adiabat (`Meteorology/Adiabat.lean`)

Potential temperature $\theta = T\,(p_0 / p)^{R / c_p}$ and dry adiabatic lapse rate $\Gamma_d = g / c_p$.

| Lean theorem | Plain statement | Isobar / atmospheric physics backed |
| --- | --- | --- |
| `potentialTemp_pos`, `potentialTemp_at_ref` | $\theta > 0$ for positive $p_0, T, p$, and $\theta(T, p_0) = T$ | Vertical-sounding potential temperature |
| `hasDerivAt_potentialTemp` | $\frac{d\theta}{dz} = \left(\frac{dT}{dz} - \frac{R}{c_p} T \frac{dp/dz}{p}\right)(p_0/p)^{R/c_p}$ | General vertical potential-temperature derivative |
| `hasDerivAt_potentialTemp_hydrostatic` | Under hydrostatic balance, $\frac{d\theta}{dz} = \left(\frac{dT}{dz} + \frac{g}{c_p}\right)(p_0/p)^{R/c_p}$ | Hydrostatic sounding thermodynamics |
| `dry_adiabatic_lapse_rate`, `dry_adiabatic_lapse_rate_of_const_potentialTemp` | Along a dry adiabat ($d\theta/dz = 0$ or constant $\theta$), $dT/dz = -g / c_p$ | Dry adiabatic lapse rate $\Gamma_d = g / c_p$ |
| `dry_adiabat_temp_linear` | A globally dry-adiabatic hydrostatic column has $T(z) = T(0) - (g / c_p)\,z$ | Dry-adiabatic temperature profile |
| `static_stability_iff` | $d\theta/dz > 0 \iff -dT/dz < g / c_p$ | Dry static stability criterion |

### 7. Boundary-Layer Turbulence Bridge (`Meteorology/Turbulence.lean`) — *Reading*

> **Status: Reading, not a new derivation of atmospheric turbulence.** Reuses `Unification.K41FromLedger` unchanged without editing any file under `Unification/`.

| Lean theorem | Plain statement | Role |
| --- | --- | --- |
| `AtmosphericBoundaryLayerReading.cutoffWavenumber_eq` | $k_d = 1 / \eta = (\varepsilon / \nu^3)^{1/4}$ for $\eta = (\nu^3 / \varepsilon)^{1/4}$ | Reading mapping ABL parameters to Kolmogorov scale |
| `AtmosphericBoundaryLayerReading.cutoff_balance_holds` | Viscous reset rate $\nu k_d^2$ matches derived K41 transfer rate $1/\tau(k_d)$ (`cutoff_balance_iff`) | Instantiates `Unification.K41FromLedger` on ABL scales |
| `AtmosphericBoundaryLayerReading.scale_separation_eq_reynolds_three_fourths` | $L / \eta = \mathrm{Re}^{3/4}$ (`cutoff_reynolds_iff`) | ABL outer-to-inner scale separation |
| `standardABL_reynolds`, `standardABL_scale_separation` | For $U = 10\ \text{m/s}$, $L = 1000\ \text{m}$, $\nu = 1.5 \times 10^{-5}\ \text{m}^2/\text{s}$: $\mathrm{Re} = \frac{2}{3}\times 10^9$ and $L/\eta = (\frac{2}{3}\times 10^9)^{3/4}$ | Concrete daytime boundary-layer numerical check |
