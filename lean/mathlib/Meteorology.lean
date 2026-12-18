/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Meteorology.Moisture
import Meteorology.Apparent
import Meteorology.Ladder
import Meteorology.Geostrophic
import Meteorology.Hydrostatic
import Meteorology.Adiabat
import Meteorology.Turbulence

/-!
# Meteorology

Machine-checked atmospheric physics and forecast interpolation theorems over `ℝ`, backing the
Isobar weather core.

* `Meteorology.Moisture`: Magnus saturation vapour pressure, exact dew-point inverse, monotonicity,
  and the saturation equivalence `Td ≤ T ↔ e ≤ e_s(T)` (`RH ≤ 100%`) on the Magnus domain
  (`0 < e < 6.105 · exp(17.27)`, `T > -237.7`) over exact reals `ℝ`.
* `Meteorology.Apparent`: Steadman (1994) apparent temperature monotonicity in `Ta`, `e`, `Q`,
  exact pairwise and global wind-speed decrease equivalences (sharp at `Q = -100`), local
  derivative sign equivalence, and the zero-radiation upper bound.
* `Meteorology.Ladder`: linear frame-blend no-overshoot and endpoint properties, clamped `n`-knot
  piecewise-linear interpolation over strictly increasing hour lists (global min/max bounds and
  continuity on `ℝ`), and rain-rate nonnegativity under monotone accumulation and accumulation recovery (over `ℝ`, not `f64`).
* `Meteorology.Geostrophic`: geostrophic balance on `ℝ²`, isobar orthogonality, wind speed
  `|v_g| = |∇p| / (ρ · |f|)`, and hemispheric circulation sign theorems under explicit sign
  hypotheses on `ρ`, `f`, and `r · ∇p`.
* `Meteorology.Hydrostatic`: ideal-gas hydrostatic balance `dp/dz = -ρ g`, isothermal exponential
  profile, scale height `H = R · T / g`, and ODE uniqueness on any convex altitude domain `s ∋ 0`
  with `g, R, T > 0`.
* `Meteorology.Adiabat`: Poisson potential temperature `θ = T · (p₀ / p)^(R / cp)`, hydrostatic
  isentropic column lapse rate `dT/dz = -g / cp` (`cp > 0`), linear temperature profile on a convex
  domain `s ∋ 0` with an explicit polytropic satisfiability witness on `[0, H]` (`H < cp·T₀/g`),
  and the derivative-based dry static stability criterion.
* `Meteorology.Turbulence`: atmospheric boundary-layer Reading (counted separately from core
  theorems) instantiating the K41 ledger cutoff (`Unification.K41FromLedger`) without modifying
  `Unification`.
-/
