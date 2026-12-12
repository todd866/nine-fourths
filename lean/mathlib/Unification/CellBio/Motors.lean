/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Unification.CellBio.Motors.Energetics
import Unification.CellBio.Motors.TorqueSpeed
import Unification.CellBio.Motors.StatorRecruitment
import Unification.CellBio.Motors.ConformationalSpread
import Unification.CellBio.Motors.KineticCycle
import Unification.CellBio.Motors.HookRuler
import Unification.CellBio.Motors.CiliaHopf
import Unification.CellBio.Motors.Cooption

/-!
# Cell Biology — Flagellar and Ciliary Molecular Motors (Layer 1 Aggregator)

**Tier A** — standard biophysics, statistical mechanics, and chemical kinetics, upstreamable,
no nine-fourths programme ontology. (The Tier-B measurement-cut reading for hook-length control
lives strictly in `docs/MOTORS.md`.)

## Submodules

* `Unification.CellBio.Motors.Energetics` — Bacterial flagellar motor (ion-motive force) and
  archaellum (ATP hydrolysis) Second Law efficiency bounds, stall-torque equality, and
  computable stoichiometry lower bounds via `Unification.Landauer` and `Unification.GibbsClausius`.
* `Unification.CellBio.Motors.TorqueSpeed` — The two-step stator cycle gives inverse laws
  for `0 < ω ≤ ω_max` and `τ < τ_stall`, with stall torque at zero speed. The slope magnitude
  lies below the secant magnitude on `[0, ω_knee)` and above it on `(ω_knee, ω_max]`.
  Mechanical power peaks at the knee.
* `Unification.CellBio.Motors.StatorRecruitment` — A positive, strictly decreasing unbinding
  rate gives increasing equilibrium recruitment. In the exponential `BellCatchBond` model
  the mean tends to capacity at high load. In the exponential slip model it tends to zero.
* `Unification.CellBio.Motors.ConformationalSpread` — For a nonempty ring at zero field,
  nonnegative coupling above the threshold gives a lower bound on equilibrium coherence
  probability. The module also gives a domain-wall bound and the fluctuation–dissipation
  Hill slope. The separate susceptibility formula `isingRingHill N J`
  increases strictly in `N` for `J > 0` and in `J ≥ 0` for `N ≥ 2`.
* `Unification.CellBio.Motors.KineticCycle` — With connected support and cycle closure, every
  positive steady state has zero entropy production and zero edge currents, interpreted as
  no sustained net rotation. For a unicyclic stator, `HasRingCurrent π J` implies that the
  common current has the sign of the cycle affinity.
* `Unification.CellBio.Motors.HookRuler` — Termination has zero probability below the ruler
  length. For `HookRuler.StiffRuler` with constant post-threshold hazard, the mean and
  variance are explicit. Increasing stiffness reduces variance and the probability of
  exceeding the ruler length by at least `m` steps for each `m ≥ 1`.
* `Unification.CellBio.Motors.CiliaHopf` — For `γ < c τ₀`, the Jacobian trace crosses zero
  transversely at `A_c < K + c`. Applying an abstract premise gives its supplied predicate
  just above `A_c`. The determinant vanishes at `K + c`, interpreted as the static-buckling
  threshold. For `c τ₀ ≤ γ`, this threshold lies at or below `A_c`, with simultaneous zeros
  when `c τ₀ = γ`.
* `Unification.CellBio.Motors.Cooption` — Stepwise co-option graph reachability for multi-part
  assembly and obstruction theorem without intermediate functions.
-/
