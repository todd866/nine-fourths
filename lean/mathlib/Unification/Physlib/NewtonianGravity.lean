/-
Copyright (c) 2026 Hannah Dawe. All rights reserved.
Copyright (c) 2026 Qianli Ma. All rights reserved.
Copyright (c) 2026 Chengyuan AI Lab. All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Hannah Dawe, Jessica Syafaq Muthmaina, Qianli Ma
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Unification.WriteRate
import Unification.KerrNewman

/-!
# Port of Physlib's Newtonian gravitation, vis-viva orbital energy and Kepler conservation

Provenance (ported):
* `Physlib/ClassicalMechanics/OrbitalMechanics/VisViva.lean` — `VisViva`,
  `VisViva.ConfigurationSpace`, `speedCircular`, `speedCircular_sq`,
  `speedCircular_eq_radius_mul_angularRate`, `periodTwoBody`, `periodTwoBody_sq`, `reflexRadius`,
  `reflexSpeed`, `reflexSpeed_pow_three`, `specificOrbitalEnergy`,
  `specificOrbitalEnergy_speedCircular`, `speedEscape`, `speedEscape_sq`, `speedEscape_pos`,
  `specificOrbitalEnergy_speedEscape`, `speedEscape_eq_sqrt_two_mul_speedCircular`,
  `speedEscape_sq_eq_two_mul_speedCircular_sq`, `speedCircular_lt_speedEscape`;
* `PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/NewtonianGravity.lean` and
  `BinaryStar.lean` — `pairGravityAcceleration`, `pairGravityForce`, `pairGravityForce_reverse`
  (Newton's third law), `hasDerivAt_deriv_relativePosition_of_gravity` (two-body Kepler ODE);
* `PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Optimality/PlanarState.lean` and
  `KeplerConservation.lean` — `PlanarState`, `KeplerArc`, `KeplerArc.radius_deriv`,
  `KeplerArc.angular_deriv_zero`, `KeplerArc.energy_deriv_zero`, `KeplerArc.angular_conserved`,
  `KeplerArc.energy_conserved`.

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Lean `v4.36.0`, Mathlib `v4.36.0`.
Adapted to Lean `v4.34.1` and Mathlib commit `d13f23b7`.

Adaptations:
* every declaration lives under `Unification.Physlib`;
* `VisViva` and its 13 lemmas are ported verbatim;
* `pairGravityAcceleration`, `pairGravityForce` and the two-body Kepler reduction are specialized
  from `ReferenceFrame d` torsor wrappers to `EuclideanSpace ℝ (Fin d)`;
* `PlanarState.specificEnergy` scales upstream `PlanarState.energy` (`v² - 2 μ / r`) by `1 / 2` to
  match `VisViva.specificOrbitalEnergy` (`v² / 2 - μ / r`);
* the final section bridges Physlib's Newtonian potential and orbital energy to
  `Unification.WriteRate.newtonianEnergy`, `Unification.WriteRate.gravitational_write_time_ge`,
  `Unification.BlackHole.schwarzschildRadius` and `Unification.KerrNewman.outerHorizon`.
-/

namespace Unification.Physlib

/-! ## A. Vis-viva equation, specific orbital energy and escape speed
(upstream `Physlib/ClassicalMechanics/OrbitalMechanics/VisViva.lean`) -/

/-- System parameters for circular orbital mechanics and specific orbital energy.
Upstream: `ClassicalMechanics.VisViva`. -/
structure VisViva where
  G : ℝ
  M : ℝ
  m : ℝ

namespace VisViva

/-- Orbital configuration radius. Upstream: `ClassicalMechanics.VisViva.ConfigurationSpace`. -/
structure ConfigurationSpace where
  r : ℝ

/-- Circular orbital speed `√(G M / r)`. Upstream: `VisViva.speedCircular`. -/
noncomputable def speedCircular (sys : VisViva) (cfg : ConfigurationSpace) : ℝ :=
  Real.sqrt (sys.G * sys.M / cfg.r)

/-- Upstream: `VisViva.speedCircular_sq`. -/
lemma speedCircular_sq (sys : VisViva) (cfg : ConfigurationSpace) (hr : 0 < cfg.r)
    (hG : 0 < sys.G) (hM : 0 < sys.M) :
    (sys.speedCircular cfg) ^ 2 = sys.G * sys.M / cfg.r :=
  Real.sq_sqrt (by positivity)

/-- Upstream: `VisViva.speedCircular_eq_radius_mul_angularRate`. -/
lemma speedCircular_eq_radius_mul_angularRate (sys : VisViva) (cfg : ConfigurationSpace)
    (hr : 0 < cfg.r) (hG : 0 < sys.G) (hM : 0 < sys.M) :
    sys.speedCircular cfg = cfg.r * Real.sqrt (sys.G * sys.M / cfg.r ^ 3) := by
  have hmu : 0 ≤ sys.G * sys.M := (mul_pos hG hM).le
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hr.le (Real.sqrt_nonneg _))).mp
  change (sys.speedCircular cfg) ^ 2 = _
  rw [sys.speedCircular_sq cfg hr hG hM, mul_pow, Real.sq_sqrt (div_nonneg hmu (by positivity))]
  field_simp [hr.ne']

/-- Period of a circular two-body orbit `2π √(r³ / (G (M + m)))`.
Upstream: `VisViva.periodTwoBody`. -/
noncomputable def periodTwoBody (sys : VisViva) (cfg : ConfigurationSpace) : ℝ :=
  2 * Real.pi * Real.sqrt (cfg.r ^ 3 / (sys.G * (sys.M + sys.m)))

/-- Kepler's third law `P² G (M + m) = 4π² r³`. Upstream: `VisViva.periodTwoBody_sq`. -/
lemma periodTwoBody_sq (sys : VisViva) (cfg : ConfigurationSpace) (hr : 0 < cfg.r)
    (hG : 0 < sys.G) (hM : 0 < sys.M) (hm : 0 < sys.m) :
    sys.periodTwoBody cfg ^ 2 * (sys.G * (sys.M + sys.m)) = 4 * Real.pi ^ 2 * cfg.r ^ 3 := by
  have hGM : 0 < sys.G * (sys.M + sys.m) := mul_pos hG (add_pos hM hm)
  rw [periodTwoBody, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Distance of the central body from the barycentre. Upstream: `VisViva.reflexRadius`. -/
noncomputable def reflexRadius (sys : VisViva) (cfg : ConfigurationSpace) : ℝ :=
  sys.m * cfg.r / (sys.M + sys.m)

/-- Reflex speed of the central body. Upstream: `VisViva.reflexSpeed`. -/
noncomputable def reflexSpeed (sys : VisViva) (cfg : ConfigurationSpace) : ℝ :=
  2 * Real.pi * sys.reflexRadius cfg / sys.periodTwoBody cfg

/-- Upstream: `VisViva.reflexSpeed_pow_three`. -/
lemma reflexSpeed_pow_three (sys : VisViva) (cfg : ConfigurationSpace) (hr : 0 < cfg.r)
    (hG : 0 < sys.G) (hM : 0 < sys.M) (hm : 0 < sys.m) :
    sys.reflexSpeed cfg ^ 3 =
      2 * Real.pi * sys.G * sys.m ^ 3 / (sys.periodTwoBody cfg * (sys.M + sys.m) ^ 2) := by
  have hP : 0 < sys.periodTwoBody cfg := by
    have : 0 < cfg.r ^ 3 / (sys.G * (sys.M + sys.m)) := by positivity
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr this)
  have hK := sys.periodTwoBody_sq cfg hr hG hM hm
  rw [reflexSpeed, reflexRadius, div_pow, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linear_combination -hK

/-- Specific orbital energy `v² / 2 - G M / r` (kinetic plus gravitational potential per unit
mass). Upstream: `VisViva.specificOrbitalEnergy`. -/
noncomputable def specificOrbitalEnergy (sys : VisViva) (cfg : ConfigurationSpace) (v : ℝ) : ℝ :=
  v ^ 2 / 2 - sys.G * sys.M / cfg.r

/-- Upstream: `VisViva.specificOrbitalEnergy_speedCircular`. -/
lemma specificOrbitalEnergy_speedCircular (sys : VisViva) (cfg : ConfigurationSpace)
    (hr : 0 < cfg.r) (hG : 0 < sys.G) (hM : 0 < sys.M) :
    sys.specificOrbitalEnergy cfg (sys.speedCircular cfg) = -(sys.G * sys.M / cfg.r) / 2 := by
  rw [specificOrbitalEnergy, sys.speedCircular_sq cfg hr hG hM]
  ring

/-- Escape speed `√(2 G M / r)`. Upstream: `VisViva.speedEscape`. -/
noncomputable def speedEscape (sys : VisViva) (cfg : ConfigurationSpace) : ℝ :=
  Real.sqrt (2 * sys.G * sys.M / cfg.r)

/-- Upstream: `VisViva.speedEscape_sq`. -/
lemma speedEscape_sq (sys : VisViva) (cfg : ConfigurationSpace) (hr : 0 < cfg.r)
    (hG : 0 < sys.G) (hM : 0 < sys.M) :
    sys.speedEscape cfg ^ 2 = 2 * sys.G * sys.M / cfg.r :=
  Real.sq_sqrt (by positivity)

/-- Upstream: `VisViva.speedEscape_pos`. -/
lemma speedEscape_pos (sys : VisViva) (cfg : ConfigurationSpace) (hr : 0 < cfg.r)
    (hG : 0 < sys.G) (hM : 0 < sys.M) :
    0 < sys.speedEscape cfg :=
  Real.sqrt_pos.mpr (by positivity)

/-- Upstream: `VisViva.specificOrbitalEnergy_speedEscape`. -/
lemma specificOrbitalEnergy_speedEscape (sys : VisViva) (cfg : ConfigurationSpace)
    (hr : 0 < cfg.r) (hG : 0 < sys.G) (hM : 0 < sys.M) :
    sys.specificOrbitalEnergy cfg (sys.speedEscape cfg) = 0 := by
  rw [specificOrbitalEnergy, sys.speedEscape_sq cfg hr hG hM]
  ring

/-- Upstream: `VisViva.speedEscape_eq_sqrt_two_mul_speedCircular`. -/
lemma speedEscape_eq_sqrt_two_mul_speedCircular (sys : VisViva) (cfg : ConfigurationSpace) :
    sys.speedEscape cfg = Real.sqrt 2 * sys.speedCircular cfg := by
  rw [speedEscape, speedCircular, ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  congr 1
  ring

/-- Upstream: `VisViva.speedEscape_sq_eq_two_mul_speedCircular_sq`. -/
lemma speedEscape_sq_eq_two_mul_speedCircular_sq (sys : VisViva) (cfg : ConfigurationSpace) :
    sys.speedEscape cfg ^ 2 = 2 * sys.speedCircular cfg ^ 2 := by
  rw [speedEscape_eq_sqrt_two_mul_speedCircular, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Upstream: `VisViva.speedCircular_lt_speedEscape`. -/
lemma speedCircular_lt_speedEscape (sys : VisViva) (cfg : ConfigurationSpace) (hr : 0 < cfg.r)
    (hG : 0 < sys.G) (hM : 0 < sys.M) :
    sys.speedCircular cfg < sys.speedEscape cfg := by
  rw [speedCircular, speedEscape, Real.sqrt_lt_sqrt_iff (by positivity),
    show 2 * sys.G * sys.M / cfg.r = 2 * (sys.G * sys.M / cfg.r) by ring]
  have h : 0 < sys.G * sys.M / cfg.r := by positivity
  linarith

end VisViva

/-! ## B. Pairwise Newtonian gravitation and two-body Kepler ODE
(upstream `NewtonianGravity.lean` and `BinaryStar.lean`) -/

namespace NewtonianGravity

/-- Gravitational acceleration exerted by a source of mass `m_s` at `x_s` on a target at `x_t`.
Upstream: `ClassicalMechanics.ReferenceFrame.pairGravityAcceleration`. -/
noncomputable def pairGravityAcceleration {d : ℕ} (G m_s : ℝ)
    (x_s x_t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (G * m_s / ‖x_s - x_t‖ ^ 3) • (x_s - x_t)

/-- Newtonian gravitational force exerted by `(m_s, x_s)` on `(m_t, x_t)`.
Upstream: `ClassicalMechanics.ReferenceFrame.pairGravity`. -/
noncomputable def pairGravityForce {d : ℕ} (G m_s m_t : ℝ)
    (x_s x_t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  m_t • pairGravityAcceleration G m_s x_s x_t

/-- Newton's third law for pairwise gravitation: exchanging source and target negates the force.
Upstream: `ClassicalMechanics.ReferenceFrame.pairGravity_reverse`. -/
theorem pairGravityForce_reverse {d : ℕ} (G m₁ m₂ : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    pairGravityForce G m₂ m₁ x₂ x₁ = -pairGravityForce G m₁ m₂ x₁ x₂ := by
  unfold pairGravityForce pairGravityAcceleration
  rw [norm_sub_rev x₂ x₁, show x₂ - x₁ = -(x₁ - x₂) by abel,
    smul_neg, smul_neg, smul_smul, smul_smul, neg_inj]
  congr 1
  ring

/-- Two-body Kepler reduction: under mutual inverse-square accelerations, the relative position
`r = x₁ - x₀` obeys `r'' = -(G (m₀ + m₁) / ‖r‖³) r` at every collision-free time.
Upstream: `NewtonianSystem.hasDerivAt_deriv_relativePosition_of_gravity`. -/
theorem hasDerivAt_deriv_relativePosition_of_gravity {d : ℕ} (G m₀ m₁ : ℝ)
    (x₀ x₁ v₀ v₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (hx₀ : ∀ s, HasDerivAt x₀ (v₀ s) s) (hx₁ : ∀ s, HasDerivAt x₁ (v₁ s) s)
    {t : ℝ}
    (hv₀ : HasDerivAt v₀ (pairGravityAcceleration G m₁ (x₁ t) (x₀ t)) t)
    (hv₁ : HasDerivAt v₁ (pairGravityAcceleration G m₀ (x₀ t) (x₁ t)) t)
    (hne : x₁ t ≠ x₀ t) :
    HasDerivAt (deriv (fun s => x₁ s - x₀ s))
      (-(G * (m₀ + m₁) / ‖x₁ t - x₀ t‖ ^ 3) • (x₁ t - x₀ t)) t := by
  have hderiv : deriv (fun s => x₁ s - x₀ s) = fun s => v₁ s - v₀ s :=
    funext fun s => ((hx₁ s).sub (hx₀ s)).deriv
  rw [hderiv]
  convert hv₁.sub hv₀ using 1
  unfold pairGravityAcceleration
  set r := x₁ t - x₀ t
  have hrev : x₀ t - x₁ t = -r := by dsimp [r]; abel
  have hrpos : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [hrev, norm_neg, smul_neg, ← neg_smul, ← sub_smul]
  congr 1
  field_simp [hrpos]
  ring

end NewtonianGravity

/-! ## C. Conservation of orbital energy and angular momentum along Newtonian Kepler arcs
(upstream `Hohmann/Optimality/PlanarState.lean` and `KeplerConservation.lean`) -/

/-- Planar Cartesian phase-space state. Upstream: `HohmannOptimality.PlanarState`. -/
structure PlanarState where
  x : ℝ
  y : ℝ
  vx : ℝ
  vy : ℝ

namespace PlanarState

/-- Radial distance `√(x² + y²)`. Upstream: `PlanarState.radius`. -/
noncomputable def radius (s : PlanarState) : ℝ := Real.sqrt (s.x ^ 2 + s.y ^ 2)

/-- Specific angular momentum `x vy - y vx`. Upstream: `PlanarState.angular`. -/
def angular (s : PlanarState) : ℝ := s.x * s.vy - s.y * s.vx

/-- Twice the specific mechanical energy `vx² + vy² - 2 μ / r`. Upstream: `PlanarState.energy`. -/
noncomputable def energy (s : PlanarState) (mu : ℝ) : ℝ :=
  s.vx ^ 2 + s.vy ^ 2 - 2 * mu / s.radius

/-- Specific mechanical energy `(vx² + vy²) / 2 - μ / r = energy / 2`. -/
noncomputable def specificEnergy (s : PlanarState) (mu : ℝ) : ℝ :=
  (s.vx ^ 2 + s.vy ^ 2) / 2 - mu / s.radius

lemma specificEnergy_eq_half_energy (s : PlanarState) (mu : ℝ) :
    s.specificEnergy mu = s.energy mu / 2 := by
  unfold specificEnergy energy
  ring

end PlanarState

/-- Noncollision planar trajectory obeying Newtonian inverse-square central acceleration
`v' = -μ r / ‖r‖³` on `[t₀, t₁]`. Upstream: `HohmannOptimality.KeplerArc`. -/
structure KeplerArc (mu : ℝ) where
  t₀ : ℝ
  t₁ : ℝ
  time_order : t₀ < t₁
  x : ℝ → ℝ
  y : ℝ → ℝ
  vx : ℝ → ℝ
  vy : ℝ → ℝ
  radius_pos : ∀ t ∈ Set.Icc t₀ t₁, 0 < Real.sqrt (x t ^ 2 + y t ^ 2)
  dx : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (vx t) t
  dy : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt y (vy t) t
  dvx : ∀ t ∈ Set.Icc t₀ t₁,
    HasDerivAt vx (-mu * x t / (Real.sqrt (x t ^ 2 + y t ^ 2)) ^ 3) t
  dvy : ∀ t ∈ Set.Icc t₀ t₁,
    HasDerivAt vy (-mu * y t / (Real.sqrt (x t ^ 2 + y t ^ 2)) ^ 3) t

namespace KeplerArc

/-- Instantaneous planar state. Upstream: `KeplerArc.state`. -/
def state {mu : ℝ} (a : KeplerArc mu) (t : ℝ) : PlanarState :=
  ⟨a.x t, a.y t, a.vx t, a.vy t⟩

/-- Upstream: `KeplerArc.radius_deriv`. -/
lemma radius_deriv {mu t : ℝ} (a : KeplerArc mu) (ht : t ∈ Set.Icc a.t₀ a.t₁) :
    HasDerivAt (fun u => (a.state u).radius)
      ((a.x t * a.vx t + a.y t * a.vy t) / (a.state t).radius) t := by
  have hr := a.radius_pos t ht
  have harg : a.x t ^ 2 + a.y t ^ 2 ≠ 0 := by
    intro hz
    rw [hz, Real.sqrt_zero] at hr
    exact lt_irrefl 0 hr
  have hd := (((a.dx t ht).pow 2).add ((a.dy t ht).pow 2)).sqrt harg
  refine hd.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  change _ / (2 * (a.state t).radius) = _
  field_simp [hr.ne']

/-- Specific angular momentum has zero derivative along a Newtonian coast.
Upstream: `KeplerArc.angular_deriv_zero`. -/
lemma angular_deriv_zero {mu t : ℝ} (a : KeplerArc mu) (ht : t ∈ Set.Icc a.t₀ a.t₁) :
    HasDerivAt (fun u => (a.state u).angular) 0 t := by
  have hd := ((a.dx t ht).mul (a.dvy t ht)).sub ((a.dy t ht).mul (a.dvx t ht))
  refine hd.congr_deriv ?_
  field_simp [(a.radius_pos t ht).ne']
  ring

/-- Specific mechanical energy `v² - 2 μ / r` has zero derivative along a Newtonian coast:
`-μ / r` is the exact potential of the inverse-square force `-μ r / r³`.
Upstream: `KeplerArc.energy_deriv_zero`. -/
lemma energy_deriv_zero {mu t : ℝ} (a : KeplerArc mu) (ht : t ∈ Set.Icc a.t₀ a.t₁) :
    HasDerivAt (fun u => (a.state u).energy mu) 0 t := by
  have hr : (a.state t).radius ≠ 0 := (a.radius_pos t ht).ne'
  have hk := ((a.dvx t ht).pow 2).add ((a.dvy t ht).pow 2)
  have hp := (hasDerivAt_const t (2 * mu)).div (a.radius_deriv ht) hr
  refine (hk.sub hp).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  dsimp only [PlanarState.radius, KeplerArc.state] at hr ⊢
  field_simp [hr]
  ring

lemma equal_endpoints_of_zero_deriv {f : ℝ → ℝ} {t₀ t₁ : ℝ} (hab : t₀ ≤ t₁)
    (hd : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt f 0 t) : f t₁ = f t₀ := by
  have hc : ContinuousOn f (Set.Icc t₀ t₁) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hh : ∀ t ∈ Set.Ico t₀ t₁, HasDerivWithinAt f 0 (Set.Ici t) t := fun t ht =>
    (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
  exact constant_of_has_deriv_right_zero hc hh t₁ ⟨hab, le_rfl⟩

/-- Conservation of mechanical energy along any Newtonian Kepler coast.
Upstream: `KeplerArc.energy_conserved`. -/
theorem energy_conserved {mu : ℝ} (a : KeplerArc mu) :
    (a.state a.t₀).energy mu = (a.state a.t₁).energy mu :=
  (equal_endpoints_of_zero_deriv a.time_order.le fun _ ht => a.energy_deriv_zero ht).symm

/-- Conservation of specific mechanical energy `(vx² + vy²) / 2 - μ / r`. -/
theorem specificEnergy_conserved {mu : ℝ} (a : KeplerArc mu) :
    (a.state a.t₀).specificEnergy mu = (a.state a.t₁).specificEnergy mu := by
  rw [PlanarState.specificEnergy_eq_half_energy, PlanarState.specificEnergy_eq_half_energy,
    a.energy_conserved]

/-- Conservation of angular momentum along any Newtonian Kepler coast.
Upstream: `KeplerArc.angular_conserved`. -/
theorem angular_conserved {mu : ℝ} (a : KeplerArc mu) :
    (a.state a.t₀).angular = (a.state a.t₁).angular :=
  (equal_endpoints_of_zero_deriv a.time_order.le fun _ ht => a.angular_deriv_zero ht).symm

end KeplerArc

/-! ## D. Bridges to `WriteRate`, `BlackHole` and `KerrNewman` -/

namespace NewtonianGravity

/-- Bridge: `WriteRate.newtonianEnergy G m₁ m₂ d dx b` equals the two-body rest (`v = 0`) orbital
energy `m₂ * (VisViva.mk G m₁ m₂).specificOrbitalEnergy ⟨r_b⟩ 0` at separation
`r_b = if b then d + dx else d`. -/
theorem newtonianEnergy_eq_visViva_rest (G m₁ m₂ d dx : ℝ) (b : Bool) :
    WriteRate.newtonianEnergy G m₁ m₂ d dx b =
      m₂ * (VisViva.mk G m₁ m₂).specificOrbitalEnergy ⟨if b then d + dx else d⟩ 0 := by
  unfold WriteRate.newtonianEnergy VisViva.specificOrbitalEnergy
  ring

/-- Bridge: Along any `KeplerArc (G * m₁)`, subtracting kinetic energy from the conserved
two-body energy `m₂ * specificEnergy` recovers `WriteRate.newtonianEnergy` at the branch radii. -/
theorem keplerArc_potential_eq_newtonianEnergy {G m₁ m₂ d dx t : ℝ}
    (a : KeplerArc (G * m₁)) (b : Bool)
    (hr : (a.state t).radius = if b then d + dx else d) :
    m₂ * ((a.state t).specificEnergy (G * m₁) - ((a.vx t) ^ 2 + (a.vy t) ^ 2) / 2) =
      WriteRate.newtonianEnergy G m₁ m₂ d dx b := by
  unfold PlanarState.specificEnergy WriteRate.newtonianEnergy
  rw [hr]
  dsimp only [KeplerArc.state]
  ring

/-- Bridge: The gravitational Margolus–Levitin orthogonality time bound
`WriteRate.gravitational_write_time_ge` expressed directly in terms of Physlib `VisViva`
two-body rest energies. -/
theorem gravitational_write_time_ge_of_visViva (sys : VisViva) {d dx ħ t : ℝ}
    (p : Landauer.ProbDist Bool)
    (hG : 0 < sys.G) (hM : 0 < sys.M) (hm : 0 < sys.m) (hd : 0 < d) (hdx : 0 < dx)
    (hħ : 0 < ħ) (ht : 0 ≤ t)
    (hw : WriteRate.overlap p
      (fun b => sys.m * sys.specificOrbitalEnergy ⟨if b then d + dx else d⟩ 0) ħ t = 0) :
    Real.pi * ħ / (sys.G * sys.M * sys.m * dx / (d * (d + dx))) ≤ t := by
  have heq : (fun b => sys.m * sys.specificOrbitalEnergy ⟨if b then d + dx else d⟩ 0) =
      WriteRate.newtonianEnergy sys.G sys.M sys.m d dx := by
    funext b
    exact (newtonianEnergy_eq_visViva_rest sys.G sys.M sys.m d dx b).symm
  rw [heq] at hw
  exact WriteRate.gravitational_write_time_ge p hG hM hm hd hdx hħ ht hw

/-- Bridge (Michell 1784; Laplace 1796): Physlib's Newtonian escape speed `VisViva.speedEscape`
equals the speed of light `pc.c` if and only if the radius equals `BlackHole.schwarzschildRadius`
(and hence `KerrNewman.outerHorizon pc M 0 0`). -/
theorem speedEscape_eq_c_iff_schwarzschildRadius (pc : BlackHole.PhysicalConstants)
    {M m r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    (VisViva.mk pc.G M m).speedEscape ⟨r⟩ = pc.c ↔
      r = BlackHole.schwarzschildRadius pc M := by
  have hG := pc.hG
  have hc := pc.hc
  constructor
  · intro hesc
    have hsq := (VisViva.mk pc.G M m).speedEscape_sq ⟨r⟩ hr hG hM
    rw [hesc] at hsq
    dsimp only at hsq
    unfold BlackHole.schwarzschildRadius
    have hc2 : pc.c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    rw [eq_div_iff hc2]
    have hmul := (eq_div_iff hr.ne').mp hsq
    linarith
  · rintro rfl
    unfold VisViva.speedEscape BlackHole.schwarzschildRadius
    dsimp only
    have hGM : 2 * pc.G * M ≠ 0 := by positivity
    have hc2 : pc.c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have hsimp : 2 * pc.G * M / (2 * pc.G * M / pc.c ^ 2) = pc.c ^ 2 := by
      field_simp [hGM, hc2]
    rw [hsimp, Real.sqrt_sq hc.le]

/-- Bridge: At `(a = 0, q = 0)`, `KerrNewman.outerHorizon pc M 0 0` is the unique radius where
`VisViva.speedEscape` reaches `pc.c`. -/
theorem speedEscape_eq_c_iff_kerrNewman_outerHorizon (pc : BlackHole.PhysicalConstants)
    {M m r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    (VisViva.mk pc.G M m).speedEscape ⟨r⟩ = pc.c ↔
      r = KerrNewman.outerHorizon pc M 0 0 := by
  rw [speedEscape_eq_c_iff_schwarzschildRadius pc hM hr,
    KerrNewman.outerHorizon_schwarzschild pc hM]

end NewtonianGravity

end Unification.Physlib

#print axioms Unification.Physlib.VisViva.speedCircular_sq
#print axioms Unification.Physlib.VisViva.speedCircular_eq_radius_mul_angularRate
#print axioms Unification.Physlib.VisViva.periodTwoBody_sq
#print axioms Unification.Physlib.VisViva.reflexSpeed_pow_three
#print axioms Unification.Physlib.VisViva.specificOrbitalEnergy_speedCircular
#print axioms Unification.Physlib.VisViva.speedEscape_sq
#print axioms Unification.Physlib.VisViva.speedEscape_pos
#print axioms Unification.Physlib.VisViva.specificOrbitalEnergy_speedEscape
#print axioms Unification.Physlib.VisViva.speedEscape_eq_sqrt_two_mul_speedCircular
#print axioms Unification.Physlib.VisViva.speedEscape_sq_eq_two_mul_speedCircular_sq
#print axioms Unification.Physlib.VisViva.speedCircular_lt_speedEscape
#print axioms Unification.Physlib.NewtonianGravity.pairGravityForce_reverse
#print axioms Unification.Physlib.NewtonianGravity.hasDerivAt_deriv_relativePosition_of_gravity
#print axioms Unification.Physlib.PlanarState.specificEnergy_eq_half_energy
#print axioms Unification.Physlib.KeplerArc.radius_deriv
#print axioms Unification.Physlib.KeplerArc.angular_deriv_zero
#print axioms Unification.Physlib.KeplerArc.energy_deriv_zero
#print axioms Unification.Physlib.KeplerArc.equal_endpoints_of_zero_deriv
#print axioms Unification.Physlib.KeplerArc.energy_conserved
#print axioms Unification.Physlib.KeplerArc.specificEnergy_conserved
#print axioms Unification.Physlib.KeplerArc.angular_conserved
#print axioms Unification.Physlib.NewtonianGravity.newtonianEnergy_eq_visViva_rest
#print axioms Unification.Physlib.NewtonianGravity.keplerArc_potential_eq_newtonianEnergy
#print axioms Unification.Physlib.NewtonianGravity.gravitational_write_time_ge_of_visViva
#print axioms Unification.Physlib.NewtonianGravity.speedEscape_eq_c_iff_schwarzschildRadius
#print axioms Unification.Physlib.NewtonianGravity.speedEscape_eq_c_iff_kerrNewman_outerHorizon
