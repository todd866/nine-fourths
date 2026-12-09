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
* `Unification.CellBio.Motors.TorqueSpeed` — Two-step stator mechanochemical cycle, exact
  torque–speed inversion, two-regime plateau/kinetic-fall separation, closed-form knee speed,
  and mechanical power optimality.
* `Unification.CellBio.Motors.StatorRecruitment` — Load-dependent catch-bond stator recruitment
  via `Unification.Spine.MarkovChain`, saturation at high load, and slip-bond counterexample.
* `Unification.CellBio.Motors.ConformationalSpread` — Exact `2^N`-state C-ring Ising /
  conformational-spread model (`Unification.WriteFluctuation.gibbs`), domain-wall bound,
  coherent switching above coupling threshold, exact fluctuation–dissipation Hill slope, and
  monotonicity of the 1D periodic Ising susceptibility in `N` and `J`.
* `Unification.CellBio.Motors.KineticCycle` — Finite reversible kinetic state diagrams,
  Wegscheider–Haldane cycle condition, Kolmogorov cycle closure, Schnakenberg entropy
  production, no-perpetual-motor theorem, and unicyclic stator sign law.
* `Unification.CellBio.Motors.HookRuler` — FliK stochastic molecular ruler, ruler-length lower
  bound, exact mean and variance, and variance/tail narrowing with ruler stiffness.
* `Unification.CellBio.Motors.CiliaHopf` — Reduced two-variable dynein sliding-control
  oscillator, exact Mathlib Jacobian, algebraic and transversality Hopf conditions at critical
  motor activity, named Hopf premise, and static-buckling scope counterexample.
* `Unification.CellBio.Motors.Cooption` — Stepwise co-option graph reachability for multi-part
  assembly and obstruction theorem without intermediate functions.
-/
