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
Isobar weather core (`~/Projects/constraint/specs/isobar/DESIGN.md`).

* `Meteorology.Moisture`: Magnus saturation vapour pressure, exact dew-point inverse, monotonicity,
  and the saturation equivalence `Td ≤ T ↔ e ≤ e_s(T)` (`RH ≤ 100%`).
* `Meteorology.Apparent`: Steadman (1994) apparent temperature monotonicity in `Ta`, `e`, `Q`,
  exact wind-speed decrease condition, and the zero-radiation upper bound.
* `Meteorology.Ladder`: linear frame-blend no-overshoot and endpoint properties, algebraic and
  topological continuity across ladder knots, and rain-rate monotonicity and accumulation recovery.
* `Meteorology.Geostrophic`: geostrophic balance on `ℝ²`, isobar orthogonality, wind speed
  `|v_g| = |∇p| / (ρ · |f|)`, and Southern Hemisphere clockwise low-pressure circulation.
* `Meteorology.Hydrostatic`: ideal-gas hydrostatic balance `dp/dz = -ρ g`, isothermal exponential
  profile, scale height `H = R · T / g`, and global ODE uniqueness.
* `Meteorology.Adiabat`: Poisson potential temperature `θ = T · (p₀ / p)^(R / cp)`, derivation of
  the dry adiabatic lapse rate `dT/dz = -g / cp`, and the dry static stability criterion.
* `Meteorology.Turbulence`: atmospheric boundary-layer Reading instantiating the K41 ledger
  cutoff (`Unification.K41FromLedger`) without modifying `Unification`.
-/
