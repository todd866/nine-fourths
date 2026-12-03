import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.BlackHole

/-!
# Kerr–Newman Horizons, Frame-Dragging Clock Locking, Penrose Bounds, First Law, and Greybody Evaporation

This module extends `Unification.BlackHole` from static uncharged Schwarzschild horizons to
rotating and charged Kerr–Newman black holes (Kerr 1963; Newman et al. 1965), and moves beyond
quasistatic equilibrium to extremal zero-temperature limits and irreversible greybody
evaporation into cold environments:

- **Part KN1 (Horizon geometry, Schwarzschild reductions, ergosphere, and ZAMO clock locking):**
  In arbitrary positive physical units `(G, c, ħ, k_B)` (`BlackHole.PhysicalConstants`), we
  define the gravitational mass radius `m = G M / c²`, signed geometrized charge length
  `q = √G Q / c²` (`q² = G Q² / c⁴`), outer/inner Boyer–Lindquist horizons `r_±`, horizon area
  `A`, horizon angular velocity `Ω_H`, electrostatic horizon potential `Φ_H`, surface gravity
  `κ`, Hawking temperature `T_H`, Bekenstein–Hawking entropy `S = η A k_B` (via
  `BlackHole.jacobsonEta`), and bit capacity `N_BH = S / (k_B ln 2)`. At `(a = 0, q = 0)` every
  quantity reduces identically to its `Unification.BlackHole` counterpart. Inside the ergosphere
  `r_+ ≤ r < r_E(θ)`, the Boyer–Lindquist static metric factor `g_tt` changes sign
  (`blStaticFactor_neg_in_ergosphere`), excluding any timelike static (`Ω = 0`) registrar
  (`no_static_registrar_in_ergosphere`). Co-rotating Zero-Angular-Momentum Observers (ZAMOs,
  Bardeen, Press & Teukolsky 1972) have frame-dragging angular velocity `omegaZAMO(r, θ) → Ω_H`
  independently of latitude `θ` as `r → r_+⁺` (`omegaZAMO_tendsto_horizonOmega`), while the
  ZAMO lapse vanishes so accumulated registration work and integer writes tend to `0` at the
  outer horizon (`zamo_registration_stops_at_horizon`).

- **Part KN2 (Christodoulou–Ruffini mass-energy, irreducible capacity, and Penrose bounds):**
  Defining irreducible mass `M_irr(S) = BlackHole.massOfEntropy pc S` and the full-unit
  Christodoulou–Ruffini energy `knEnergy pc S J Q` (Christodoulou 1970; Christodoulou &
  Ruffini 1971), we prove `knEnergy_eq_massEnergy` (`knEnergy = M c²` for all subextremal and
  extremal Kerr–Newman states), `irreducibleEnergy_le_knEnergy` with equality iff `J = 0 ∧ Q = 0`,
  the Penrose–Hawking work extraction bound under `AreaLawTransition` (Penrose 1969; Hawking
  1971), and the exact extremal irreducible mass ratios `M / √2` for extremal Kerr and `M / 2`
  for extremal Reissner–Nordström.

- **Part KN3 (General Smarr formula, partial-derivative First Law, and equilibrium bit heat):**
  Using signed electric charge `Q ∈ ℝ`, we prove the general Kerr–Newman Smarr identity
  `M c² = 2 T_H S + 2 Ω_H J + Φ_H Q` (`smarr_kerr_newman`), the exact Mathlib `HasDerivAt`
  First Law along arbitrary differentiable trajectories `(S(t), J(t), Q(t))` as well as all
  three partial derivatives `∂E/∂S = T_H`, `∂E/∂J = Ω_H`, `∂E/∂Q = Φ_H` (Bardeen, Carter &
  Hawking 1973; Smarr 1973), the work-adjusted equilibrium identity `∂E/∂N_BH|_{J,Q} = k_B T_H ln 2`
  realised by an ideal one-bit erasure at `T_H` (`kn_evaporation_at_landauer_bound`), and the
  work-adjusted horizon registration capacity cap (`kn_horizon_capacity_cap`).

- **Part KN4 (Extremal zero-temperature limit and irreversible greybody evaporation):**
  At extremality `a² + q² = m²`, surface gravity, `T_H`, and Landauer heat per bit vanish
  (`extremal_knTemp_eq_zero`, `knTemp_tendsto_zero_extremal`), while horizon area, entropy, and
  code capacity remain strictly positive (`extremal_knBits_pos`) and the tortoise integral
  diverges as a `(r - m)⁻¹` power law (`extremal_tortoise_tendsto_atTop`). Conversely, when
  horizon bit energy `δE = k_B T_H ln 2` is emitted into a colder bath `0 < T_env < T_H` or
  free-streamed through greybody / Stefan–Boltzmann radiation with entropy-to-energy ratio
  `γ > 1 / T_H` (instantiated at `γ = 4 / (3 T_H)`, Page 1976; Zurek 1982), total entropy
  production per erased horizon bit is strictly positive (`cold_bath_erasure_strictly_irreversible`,
  `greybody_evaporation_entropy_pos`, `stefan_boltzmann_four_thirds_excess`).

Every physical constant enters through `BlackHole.PhysicalConstants`, and every physical
postulate enters as an explicit named field of a `structure` citing its primary literature
source.
-/

namespace Unification.KerrNewman

open Filter Set Topology MeasureTheory
open scoped Topology

/-! ### Section 1 (KN1): Kerr–Newman Horizon Geometry, Ergosphere, and ZAMO Clock Locking -/

/-- Gravitational mass radius `m = G M / c²` (half the Schwarzschild radius `r_s = 2 m`). -/
noncomputable def gravRadius (pc : BlackHole.PhysicalConstants) (M : ℝ) : ℝ :=
  pc.G * M / pc.c ^ 2

/-- Signed geometrized charge length `q = √G Q / c²` for Gaussian electric charge `Q ∈ ℝ`,
    satisfying `q² = G Q² / c⁴` while preserving the sign of `Q` (Newman et al. 1965). -/
noncomputable def chargeLength (pc : BlackHole.PhysicalConstants) (Q : ℝ) : ℝ :=
  Real.sqrt pc.G * Q / pc.c ^ 2

/-- Angular momentum `J = M a c` associated with mass `M` and Kerr spin length `a`
    (Kerr 1963; Boyer & Lindquist 1967). -/
def angMom (pc : BlackHole.PhysicalConstants) (M a : ℝ) : ℝ :=
  M * a * pc.c

/-- Kerr–Newman horizon discriminant `m² - a² - q²`, nonnegative in the subextremal/extremal
    regime `a² + q² ≤ m²` and zero at extremality (Newman et al. 1965). -/
noncomputable def knDisc (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  (gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2

/-- Outer event-horizon radius `r_+ = m + √(m² - a² - q²)` in Boyer–Lindquist coordinates
    (Kerr 1963; Newman et al. 1965; Boyer & Lindquist 1967). -/
noncomputable def outerHorizon (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  gravRadius pc M + Real.sqrt (knDisc pc M a q)

/-- Inner Cauchy-horizon radius `r_- = m - √(m² - a² - q²)` in Boyer–Lindquist coordinates
    (Newman et al. 1965; Boyer & Lindquist 1967). -/
noncomputable def innerHorizon (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  gravRadius pc M - Real.sqrt (knDisc pc M a q)

/-- Event-horizon area `A = 4 π (r_+² + a²)` of a Kerr–Newman black hole
    (Christodoulou 1970; Smarr 1973). -/
noncomputable def knArea (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  4 * Real.pi * ((outerHorizon pc M a q) ^ 2 + a ^ 2)

/-- Horizon angular velocity `Ω_H = a c / (r_+² + a²)` of a Kerr–Newman black hole
    (Carter 1973; Bardeen, Carter & Hawking 1973; Smarr 1973). -/
noncomputable def horizonOmega (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  a * pc.c / ((outerHorizon pc M a q) ^ 2 + a ^ 2)

/-- Electrostatic corotating horizon potential `Φ_H = Q r_+ / (r_+² + a²)` in Gaussian units
    (Christodoulou & Ruffini 1971; Smarr 1973). -/
noncomputable def horizonPhi (pc : BlackHole.PhysicalConstants) (M a q Q : ℝ) : ℝ :=
  Q * outerHorizon pc M a q / ((outerHorizon pc M a q) ^ 2 + a ^ 2)

/-- Horizon surface gravity `κ = c² (r_+ - r_-) / (2 (r_+² + a²))` of a Kerr–Newman black hole
    (Bardeen, Carter & Hawking 1973). -/
noncomputable def surfaceGravity (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  pc.c ^ 2 * (outerHorizon pc M a q - innerHorizon pc M a q) /
    (2 * ((outerHorizon pc M a q) ^ 2 + a ^ 2))

/-- Hawking temperature `T_H = ħ κ / (2 π c k_B)` of a Kerr–Newman black hole
    (Hawking 1975, Commun. Math. Phys. 43:199; Bardeen, Carter & Hawking 1973). -/
noncomputable def knTemp (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  pc.ħ * surfaceGravity pc M a q / (2 * Real.pi * pc.c * pc.kB)

/-- Bekenstein–Hawking entropy `S = η A k_B` of a Kerr–Newman horizon, defined via
    `BlackHole.jacobsonEta pc = c³ / (4 G ħ)` (Bekenstein 1973; Hawking 1975; Jacobson 1995). -/
noncomputable def knEntropy (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  BlackHole.jacobsonEta pc * knArea pc M a q * pc.kB

/-- Bekenstein–Hawking binary code capacity `N_BH = S / (k_B ln 2)` of a Kerr–Newman horizon
    (Bekenstein 1973, 1981). -/
noncomputable def knBits (pc : BlackHole.PhysicalConstants) (M a q : ℝ) : ℝ :=
  knEntropy pc M a q / (pc.kB * Real.log 2)

theorem gravRadius_pos (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    0 < gravRadius pc M := by
  unfold gravRadius
  have hG := pc.hG; have hc := pc.hc
  positivity

theorem two_mul_gravRadius (pc : BlackHole.PhysicalConstants) (M : ℝ) :
    2 * gravRadius pc M = BlackHole.schwarzschildRadius pc M := by
  unfold gravRadius BlackHole.schwarzschildRadius
  ring

theorem chargeLength_zero (pc : BlackHole.PhysicalConstants) :
    chargeLength pc 0 = 0 := by
  simp [chargeLength]

theorem chargeLength_sq (pc : BlackHole.PhysicalConstants) (Q : ℝ) :
    (chargeLength pc Q) ^ 2 = pc.G * Q ^ 2 / pc.c ^ 4 := by
  unfold chargeLength
  have hc : pc.c ≠ 0 := pc.hc.ne'
  have hsq : (Real.sqrt pc.G) ^ 2 = pc.G := Real.sq_sqrt pc.hG.le
  field_simp [hc]
  rw [hsq]
  ring

theorem charge_sq_of_chargeLength (pc : BlackHole.PhysicalConstants) (Q : ℝ) :
    Q ^ 2 = pc.c ^ 4 * (chargeLength pc Q) ^ 2 / pc.G := by
  rw [chargeLength_sq]
  have hG : pc.G ≠ 0 := pc.hG.ne'
  have hc : pc.c ≠ 0 := pc.hc.ne'
  field_simp [hG, hc]

theorem outerHorizon_ge_gravRadius (pc : BlackHole.PhysicalConstants) (M a q : ℝ) :
    gravRadius pc M ≤ outerHorizon pc M a q := by
  unfold outerHorizon
  linarith [Real.sqrt_nonneg (knDisc pc M a q)]

theorem outerHorizon_pos (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) (a q : ℝ) :
    0 < outerHorizon pc M a q :=
  (gravRadius_pos pc hM).trans_le (outerHorizon_ge_gravRadius pc M a q)

theorem outerHorizon_sq_add_spin_sq_pos (pc : BlackHole.PhysicalConstants) {M : ℝ}
    (hM : 0 < M) (a q : ℝ) :
    0 < (outerHorizon pc M a q) ^ 2 + a ^ 2 := by
  have hr := outerHorizon_pos pc hM a q
  positivity

/-- Fundamental Boyer–Lindquist horizon quadratic identity `r_+² + a² = 2 m r_+ - q²` for
    subextremal or extremal Kerr–Newman black holes (`a² + q² ≤ m²`). -/
theorem outerHorizon_sq_add_spin_sq_eq (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) :
    (outerHorizon pc M a q) ^ 2 + a ^ 2 =
      2 * gravRadius pc M * outerHorizon pc M a q - q ^ 2 := by
  unfold outerHorizon knDisc
  have hdisc : 0 ≤ (gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2 := by linarith
  have hsq : (Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2)) ^ 2 =
      (gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2 := Real.sq_sqrt hdisc
  calc
    (gravRadius pc M + Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2)) ^ 2 + a ^ 2
        = (gravRadius pc M) ^ 2 +
            2 * gravRadius pc M * Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2) +
            (Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2)) ^ 2 + a ^ 2 := by ring
    _ = (gravRadius pc M) ^ 2 +
            2 * gravRadius pc M * Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2) +
            ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2) + a ^ 2 := by rw [hsq]
    _ = 2 * gravRadius pc M *
          (gravRadius pc M + Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2)) - q ^ 2 := by
            ring

theorem outerHorizon_sub_innerHorizon (pc : BlackHole.PhysicalConstants) (M a q : ℝ) :
    outerHorizon pc M a q - innerHorizon pc M a q = 2 * Real.sqrt (knDisc pc M a q) := by
  unfold outerHorizon innerHorizon
  ring

theorem knArea_pos (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) (a q : ℝ) :
    0 < knArea pc M a q := by
  unfold knArea
  have hpi := Real.pi_pos
  have hden := outerHorizon_sq_add_spin_sq_pos pc hM a q
  positivity

theorem knEntropy_pos (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) (a q : ℝ) :
    0 < knEntropy pc M a q := by
  unfold knEntropy
  exact mul_pos (mul_pos (BlackHole.jacobsonEta_pos pc) (knArea_pos pc hM a q)) pc.hkB

theorem knBits_pos (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) (a q : ℝ) :
    0 < knBits pc M a q := by
  unfold knBits
  exact div_pos (knEntropy_pos pc hM a q) (mul_pos pc.hkB (Real.log_pos one_lt_two))

theorem surfaceGravity_nonneg (pc : BlackHole.PhysicalConstants) (M a q : ℝ) :
    0 ≤ surfaceGravity pc M a q := by
  unfold surfaceGravity
  rw [outerHorizon_sub_innerHorizon]
  have hc := pc.hc
  have hs := Real.sqrt_nonneg (knDisc pc M a q)
  positivity

theorem knTemp_nonneg (pc : BlackHole.PhysicalConstants) (M a q : ℝ) :
    0 ≤ knTemp pc M a q := by
  unfold knTemp
  have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB; have hpi := Real.pi_pos
  have hκ := surfaceGravity_nonneg pc M a q
  positivity

theorem surfaceGravity_pos (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 < (gravRadius pc M) ^ 2) :
    0 < surfaceGravity pc M a q := by
  unfold surfaceGravity
  rw [outerHorizon_sub_innerHorizon]
  have hdisc : 0 < knDisc pc M a q := by
    unfold knDisc
    linarith
  have hs : 0 < Real.sqrt (knDisc pc M a q) := Real.sqrt_pos.mpr hdisc
  have hden := outerHorizon_sq_add_spin_sq_pos pc hM a q
  have hc := pc.hc
  positivity

theorem knTemp_pos (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 < (gravRadius pc M) ^ 2) :
    0 < knTemp pc M a q := by
  unfold knTemp
  have hκ := surfaceGravity_pos pc hM hsub
  have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB; have hpi := Real.pi_pos
  positivity

/-! #### Exact Reductions to `Unification.BlackHole` at `(a = 0, q = 0)` -/

/-- (KN1) At `(a = 0, q = 0)` and `M > 0`, the outer Kerr–Newman horizon reduces identically
    to the Schwarzschild radius `2 G M / c²`. -/
theorem outerHorizon_schwarzschild (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    outerHorizon pc M 0 0 = BlackHole.schwarzschildRadius pc M := by
  unfold outerHorizon knDisc
  have hm : 0 ≤ gravRadius pc M := (gravRadius_pos pc hM).le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [Real.sqrt_sq hm, ← two_mul_gravRadius]
  ring

/-- (KN1) At `(a = 0, q = 0)` and `M > 0`, the inner Cauchy horizon vanishes (`r_- = 0`). -/
theorem innerHorizon_schwarzschild (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    innerHorizon pc M 0 0 = 0 := by
  unfold innerHorizon knDisc
  have hm : 0 ≤ gravRadius pc M := (gravRadius_pos pc hM).le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [Real.sqrt_sq hm]
  ring

/-- (KN1) At `(a = 0, q = 0)` and `M > 0`, the Kerr–Newman horizon area reduces identically
    to `BlackHole.horizonArea pc M`. -/
theorem knArea_schwarzschild (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    knArea pc M 0 0 = BlackHole.horizonArea pc M := by
  unfold knArea BlackHole.horizonArea
  rw [outerHorizon_schwarzschild pc hM]
  ring

/-- (KN1) At `(a = 0, q = 0)` and `M > 0`, the Kerr–Newman Hawking temperature reduces
    identically to `BlackHole.hawkingTemp pc M`. -/
theorem knTemp_schwarzschild (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    knTemp pc M 0 0 = BlackHole.hawkingTemp pc M := by
  unfold knTemp surfaceGravity BlackHole.hawkingTemp
  rw [outerHorizon_schwarzschild pc hM, innerHorizon_schwarzschild pc hM]
  unfold BlackHole.schwarzschildRadius
  have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'; have hpi := Real.pi_pos.ne'
  field_simp [hG, hc, hħ, hkB, hpi, hM.ne']
  ring

/-- (KN1) At `(a = 0, q = 0)` and `M > 0`, the Kerr–Newman Bekenstein–Hawking entropy reduces
    identically to `BlackHole.bhEntropy pc M`. -/
theorem knEntropy_schwarzschild (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    knEntropy pc M 0 0 = BlackHole.bhEntropy pc M := by
  unfold knEntropy
  rw [knArea_schwarzschild pc hM]
  exact (BlackHole.bhEntropy_eq_jacobsonEta_mul_area pc M).1.symm

/-- (KN1) At `(a = 0, q = 0)` and `M > 0`, the Kerr–Newman horizon bit capacity reduces
    identically to `BlackHole.bhBits pc M`. -/
theorem knBits_schwarzschild (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    knBits pc M 0 0 = BlackHole.bhBits pc M := by
  unfold knBits BlackHole.bhBits
  rw [knEntropy_schwarzschild pc hM]

/-! #### Ergosphere, Static Limit, and No-Static-Registrar Theorem -/

/-- Boyer–Lindquist outer static-limit (ergosphere) radius
    `r_E(θ) = m + √(m² - a² cos² θ - q²)` (Kerr 1963; Penrose 1969; Boyer & Lindquist 1967). -/
noncomputable def ergoRadius (pc : BlackHole.PhysicalConstants) (M a q θ : ℝ) : ℝ :=
  gravRadius pc M + Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 * (Real.cos θ) ^ 2 - q ^ 2)

/-- Numerator `r² - 2 m r + a² cos² θ + q²` of `-g_tt / c²` in Boyer–Lindquist coordinates:
    `-g_tt / c² = blStaticFactor / (r² + a² cos² θ)` (Newman et al. 1965). -/
noncomputable def blStaticFactor (pc : BlackHole.PhysicalConstants) (M a q r θ : ℝ) : ℝ :=
  r ^ 2 - 2 * gravRadius pc M * r + a ^ 2 * (Real.cos θ) ^ 2 + q ^ 2

/-- (KN1) The outer horizon never exceeds the static-limit radius: `r_+ ≤ r_E(θ)`. -/
theorem outerHorizon_le_ergoRadius (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (_hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (θ : ℝ) :
    outerHorizon pc M a q ≤ ergoRadius pc M a q θ := by
  unfold outerHorizon ergoRadius knDisc
  have hcos : a ^ 2 * (Real.cos θ) ^ 2 ≤ a ^ 2 := by
    have h1 : (Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    nlinarith [sq_nonneg a]
  exact add_le_add_right (Real.sqrt_le_sqrt (by linarith)) _

/-- (KN1) Away from the rotation axis (`a sin θ ≠ 0`), the ergosphere strictly encloses the
    outer event horizon: `r_+ < r_E(θ)`. -/
theorem outerHorizon_lt_ergoRadius (pc : BlackHole.PhysicalConstants) {M a q θ : ℝ}
    (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (hsin : a * Real.sin θ ≠ 0) :
    outerHorizon pc M a q < ergoRadius pc M a q θ := by
  unfold outerHorizon ergoRadius knDisc
  have hdisc : 0 ≤ (gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2 := by linarith
  have hpos : 0 < (a * Real.sin θ) ^ 2 := sq_pos_of_ne_zero hsin
  have htrig : a ^ 2 - a ^ 2 * (Real.cos θ) ^ 2 = (a * Real.sin θ) ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq θ
    calc
      a ^ 2 - a ^ 2 * (Real.cos θ) ^ 2
          = a ^ 2 * (1 - (Real.cos θ) ^ 2) := by ring
      _ = a ^ 2 * (Real.sin θ) ^ 2 := by
            have h1 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by linarith
            rw [h1]
      _ = (a * Real.sin θ) ^ 2 := by ring
  have hlt : (gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2 <
      (gravRadius pc M) ^ 2 - a ^ 2 * (Real.cos θ) ^ 2 - q ^ 2 := by linarith
  exact add_lt_add_right (Real.sqrt_lt_sqrt hdisc hlt) _

/-- (KN1) Everywhere inside the ergosphere (`r_+ ≤ r < r_E(θ)`), the Boyer–Lindquist static
    metric factor is strictly negative (`blStaticFactor < 0`), so `∂_t` is spacelike
    (Penrose 1969; Newman et al. 1965). -/
theorem blStaticFactor_neg_in_ergosphere (pc : BlackHole.PhysicalConstants) {M a q r θ : ℝ}
    (hr_lo : outerHorizon pc M a q ≤ r) (hr_hi : r < ergoRadius pc M a q θ) :
    blStaticFactor pc M a q r θ < 0 := by
  set m := gravRadius pc M
  set dE := m ^ 2 - a ^ 2 * (Real.cos θ) ^ 2 - q ^ 2
  have hm_le_r : m ≤ r := (outerHorizon_ge_gravRadius pc M a q).trans hr_lo
  have hrm_nonneg : 0 ≤ r - m := sub_nonneg.mpr hm_le_r
  have hrm_lt : r - m < Real.sqrt dE := by
    unfold ergoRadius at hr_hi
    linarith
  have hsqrt_pos : 0 < Real.sqrt dE := hrm_nonneg.trans_lt hrm_lt
  have hdE_pos : 0 < dE := Real.sqrt_pos.mp hsqrt_pos
  have hsq_lt : (r - m) ^ 2 < (Real.sqrt dE) ^ 2 :=
    pow_lt_pow_left₀ hrm_lt hrm_nonneg (by norm_num)
  rw [Real.sq_sqrt hdE_pos.le] at hsq_lt
  unfold blStaticFactor
  linarith

/-- Outside the static limit (`r_E(θ) < r`) for subextremal/extremal Kerr–Newman parameters
    (`a² + q² ≤ m²`), `blStaticFactor` is strictly positive so static worldlines are timelike. -/
theorem blStaticFactor_pos_outside_ergosphere (pc : BlackHole.PhysicalConstants) {M a q r θ : ℝ}
    (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (hr : ergoRadius pc M a q θ < r) :
    0 < blStaticFactor pc M a q r θ := by
  set m := gravRadius pc M
  set dE := m ^ 2 - a ^ 2 * (Real.cos θ) ^ 2 - q ^ 2
  have hcos : a ^ 2 * (Real.cos θ) ^ 2 ≤ a ^ 2 := by
    have h1 : (Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    nlinarith [sq_nonneg a]
  have hdE_nonneg : 0 ≤ dE := by
    dsimp [dE, m]
    linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt dE := Real.sqrt_nonneg dE
  have hrm_gt : Real.sqrt dE < r - m := by
    unfold ergoRadius at hr
    linarith
  have hsq_lt : (Real.sqrt dE) ^ 2 < (r - m) ^ 2 :=
    pow_lt_pow_left₀ hrm_gt hsqrt_nonneg (by norm_num)
  rw [Real.sq_sqrt hdE_nonneg] at hsq_lt
  unfold blStaticFactor
  linarith

/-- A static registrar (`Ω = dφ/dt = 0`, fixed `(r, θ, φ)`) in Boyer–Lindquist coordinates of
    a Kerr–Newman spacetime (Kerr 1963; Newman et al. 1965; Boyer & Lindquist 1967;
    Penrose 1969). Along a future-directed timelike static worldline, `-g_tt / c²` must be
    strictly positive (`0 < blStaticFactor`). -/
structure BLStaticRegistrar (pc : BlackHole.PhysicalConstants) (M a q r θ : ℝ) where
  /-- Underlying finite-rate registrar (`Metatime.RegisteredClock`). -/
  clock : Metatime.RegisteredClock
  /-- Non-coincidence with the ring singularity (`Σ = r² + a² cos² θ > 0`). -/
  sigma_pos : 0 < r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2
  /-- Timelike condition `-g_tt > 0` for a static (`Ω = 0`) Boyer–Lindquist worldline
      (Newman et al. 1965; Penrose 1969). -/
  timelike_static : 0 < blStaticFactor pc M a q r θ
  /-- Static Boyer–Lindquist gravitational time dilation
      `Δτ = √(blStaticFactor / (r² + a² cos² θ)) Δt`. -/
  static_proper_time : ∀ s t : ℝ,
    clock.ownTime t - clock.ownTime s =
      Real.sqrt (blStaticFactor pc M a q r θ / (r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2)) * (t - s)

/-- (KN1, No-Static-Registrar Theorem) No static (`Ω = 0`) registrar can follow a timelike
    worldline anywhere inside the Kerr–Newman ergosphere `r_+ ≤ r < r_E(θ)`: every physical
    registrar in the ergosphere is forced to co-rotate with the black hole (Penrose 1969). -/
theorem no_static_registrar_in_ergosphere (pc : BlackHole.PhysicalConstants) {M a q r θ : ℝ}
    (hr_lo : outerHorizon pc M a q ≤ r) (hr_hi : r < ergoRadius pc M a q θ) :
    ¬ Nonempty (BLStaticRegistrar pc M a q r θ) := by
  rintro ⟨reg⟩
  linarith [reg.timelike_static, blStaticFactor_neg_in_ergosphere pc hr_lo hr_hi]

/-! #### Frame-Dragging ZAMO Angular Velocity and Horizon Clock Locking -/

/-- Boyer–Lindquist radial horizon polynomial `Δ(r) = r² - 2 m r + a² + q²`
    (Kerr 1963; Newman et al. 1965; Boyer & Lindquist 1967). -/
noncomputable def blDelta (pc : BlackHole.PhysicalConstants) (M a q r : ℝ) : ℝ :=
  r ^ 2 - 2 * gravRadius pc M * r + a ^ 2 + q ^ 2

/-- Boyer–Lindquist metric function `Σ(r, θ) = r² + a² cos² θ`. -/
noncomputable def blSigma (a r θ : ℝ) : ℝ :=
  r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2

/-- Boyer–Lindquist azimuthal metric denominator
    `𝒜(r, θ) = (r² + a²)² - a² Δ(r) sin² θ` (Bardeen, Press & Teukolsky 1972). -/
noncomputable def blMetricA (pc : BlackHole.PhysicalConstants) (M a q r θ : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * blDelta pc M a q r * (Real.sin θ) ^ 2

/-- Frame-dragging angular velocity `ω_ZAMO(r, θ) = -g_{tφ} / g_{φφ}` of a Zero-Angular-Momentum
    Observer (ZAMO) in Boyer–Lindquist coordinates (Bardeen, Press & Teukolsky 1972):
    `ω_ZAMO = a c (2 m r - q²) / [(r² + a²)² - a² Δ(r) sin² θ]`. -/
noncomputable def omegaZAMO (pc : BlackHole.PhysicalConstants) (M a q r θ : ℝ) : ℝ :=
  a * pc.c * (2 * gravRadius pc M * r - q ^ 2) /
    ((r ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * (r ^ 2 - 2 * gravRadius pc M * r + a ^ 2 + q ^ 2) * (Real.sin θ) ^ 2)

/-- ZAMO gravitational lapse `α_ZAMO(r, θ) = √(Σ(r, θ) Δ(r) / 𝒜(r, θ))` relating ZAMO proper
    time `dτ` to far-away Boyer–Lindquist coordinate time `dt` via `dτ = α_ZAMO dt`
    (Bardeen, Press & Teukolsky 1972; Thorne, Price & Macdonald 1986). -/
noncomputable def zamoLapse (pc : BlackHole.PhysicalConstants) (M a q r θ : ℝ) : ℝ :=
  Real.sqrt (blSigma a r θ * blDelta pc M a q r / blMetricA pc M a q r θ)

theorem blDelta_factored (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (r : ℝ) :
    blDelta pc M a q r = (r - outerHorizon pc M a q) * (r - innerHorizon pc M a q) := by
  unfold blDelta outerHorizon innerHorizon knDisc
  have hdisc : 0 ≤ (gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2 := by linarith
  have hsq := Real.sq_sqrt hdisc
  calc
    r ^ 2 - 2 * gravRadius pc M * r + a ^ 2 + q ^ 2
        = (r - gravRadius pc M) ^ 2 - ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2) := by ring
    _ = (r - gravRadius pc M) ^ 2 -
          (Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2)) ^ 2 := by rw [hsq]
    _ = (r - (gravRadius pc M + Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2))) *
          (r - (gravRadius pc M - Real.sqrt ((gravRadius pc M) ^ 2 - a ^ 2 - q ^ 2))) := by
            ring

theorem blDelta_outerHorizon (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) :
    blDelta pc M a q (outerHorizon pc M a q) = 0 := by
  rw [blDelta_factored pc hsub]
  ring

theorem blDelta_pos_of_gt (pc : BlackHole.PhysicalConstants) {M a q r : ℝ}
    (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (hr : outerHorizon pc M a q < r) :
    0 < blDelta pc M a q r := by
  rw [blDelta_factored pc hsub]
  have h1 : 0 < r - outerHorizon pc M a q := sub_pos.mpr hr
  have h2 : innerHorizon pc M a q ≤ outerHorizon pc M a q := by
    unfold innerHorizon outerHorizon
    linarith [Real.sqrt_nonneg (knDisc pc M a q)]
  exact mul_pos h1 (sub_pos.mpr (h2.trans_lt hr))

theorem blDelta_nonneg_of_ge (pc : BlackHole.PhysicalConstants) {M a q r : ℝ}
    (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (hr : outerHorizon pc M a q ≤ r) :
    0 ≤ blDelta pc M a q r := by
  rw [blDelta_factored pc hsub]
  have h1 : 0 ≤ r - outerHorizon pc M a q := sub_nonneg.mpr hr
  have h2 : innerHorizon pc M a q ≤ outerHorizon pc M a q := by
    unfold innerHorizon outerHorizon
    linarith [Real.sqrt_nonneg (knDisc pc M a q)]
  exact mul_nonneg h1 (sub_nonneg.mpr (h2.trans hr))

theorem blMetricA_pos (pc : BlackHole.PhysicalConstants) {M a q r : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2)
    (hr : outerHorizon pc M a q ≤ r) (θ : ℝ) :
    0 < blMetricA pc M a q r θ := by
  set m := gravRadius pc M
  have hm : 0 < m := gravRadius_pos pc hM
  have hm_le_r : m ≤ r := (outerHorizon_ge_gravRadius pc M a q).trans hr
  have hΔ : 0 ≤ blDelta pc M a q r := blDelta_nonneg_of_ge pc hsub hr
  have hsin : (Real.sin θ) ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hsin_mul : a ^ 2 * blDelta pc M a q r * (Real.sin θ) ^ 2 ≤ a ^ 2 * blDelta pc M a q r := by
    have haΔ : 0 ≤ a ^ 2 * blDelta pc M a q r := mul_nonneg (sq_nonneg a) hΔ
    nlinarith
  have hident : (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * blDelta pc M a q r =
      r ^ 4 + a ^ 2 * (r ^ 2 - q ^ 2) + 2 * m * a ^ 2 * r := by
    unfold blDelta
    dsimp [m]
    ring
  have hq_le_m : q ^ 2 ≤ m ^ 2 := by nlinarith [sq_nonneg a]
  have hm_sq_le_r_sq : m ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hm.le hm_le_r 2
  have hr_pos : 0 < r := hm.trans_le hm_le_r
  have hrq : 0 ≤ a ^ 2 * (r ^ 2 - q ^ 2) := mul_nonneg (sq_nonneg a) (by linarith)
  have hmar : 0 ≤ 2 * m * a ^ 2 * r := by positivity
  have hr4 : 0 < r ^ 4 := by positivity
  unfold blMetricA
  linarith

/-- (KN1) Exact evaluation of `omegaZAMO` at `r = r_+`: at the outer horizon, frame dragging
    locks to the rigid horizon angular velocity `Ω_H` independently of polar angle `θ`. -/
theorem omegaZAMO_at_outerHorizon (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (θ : ℝ) :
    omegaZAMO pc M a q (outerHorizon pc M a q) θ = horizonOmega pc M a q := by
  unfold omegaZAMO horizonOmega
  have hΔ : (outerHorizon pc M a q) ^ 2 - 2 * gravRadius pc M * outerHorizon pc M a q +
      a ^ 2 + q ^ 2 = 0 := blDelta_outerHorizon pc hsub
  have h2mr : 2 * gravRadius pc M * outerHorizon pc M a q - q ^ 2 =
      (outerHorizon pc M a q) ^ 2 + a ^ 2 := (outerHorizon_sq_add_spin_sq_eq pc hsub).symm
  have hpos : (outerHorizon pc M a q) ^ 2 + a ^ 2 ≠ 0 :=
    (outerHorizon_sq_add_spin_sq_pos pc hM a q).ne'
  rw [hΔ, h2mr]
  field_simp [hpos]
  ring

/-- (KN1, Frame-Dragging Clock Locking) As `r → r_+⁺`, the ZAMO frame-dragging angular velocity
    `omegaZAMO(r, θ)` converges to the rigid horizon angular velocity `horizonOmega = a c / (r_+² + a²)`
    for every latitude `θ` (Bardeen, Press & Teukolsky 1972; Bardeen, Carter & Hawking 1973). -/
theorem omegaZAMO_tendsto_horizonOmega (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (θ : ℝ) :
    Tendsto (fun r : ℝ => omegaZAMO pc M a q r θ)
      (𝓝[>] (outerHorizon pc M a q)) (𝓝 (horizonOmega pc M a q)) := by
  set rplus := outerHorizon pc M a q
  have hden_ne : ((rplus ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * (rplus ^ 2 - 2 * gravRadius pc M * rplus + a ^ 2 + q ^ 2) * (Real.sin θ) ^ 2) ≠ 0 :=
    (blMetricA_pos pc hM hsub le_rfl θ).ne'
  have hcont_num : ContinuousAt (fun r : ℝ => a * pc.c * (2 * gravRadius pc M * r - q ^ 2)) rplus :=
    by fun_prop
  have hcont_den : ContinuousAt (fun r : ℝ =>
      (r ^ 2 + a ^ 2) ^ 2 -
        a ^ 2 * (r ^ 2 - 2 * gravRadius pc M * r + a ^ 2 + q ^ 2) * (Real.sin θ) ^ 2) rplus :=
    by fun_prop
  have hcont : ContinuousAt (fun r : ℝ => omegaZAMO pc M a q r θ) rplus :=
    hcont_num.div hcont_den hden_ne
  rw [← omegaZAMO_at_outerHorizon pc hM hsub θ]
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-- (KN1) At `(a = 0, q = 0)` and `r > 0`, the ZAMO lapse reduces identically to the
    Schwarzschild redshift factor `BlackHole.redshift r_s r`. -/
theorem zamoLapse_schwarzschild (pc : BlackHole.PhysicalConstants) (M : ℝ) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    zamoLapse pc M 0 0 r θ = BlackHole.redshift (BlackHole.schwarzschildRadius pc M) r := by
  unfold zamoLapse blSigma blDelta blMetricA BlackHole.redshift
  rw [← two_mul_gravRadius]
  congr 1
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]
  ring

theorem zamoLapse_nonneg (pc : BlackHole.PhysicalConstants) (M a q r θ : ℝ) :
    0 ≤ zamoLapse pc M a q r θ :=
  Real.sqrt_nonneg _

theorem zamoLapse_pos (pc : BlackHole.PhysicalConstants) {M a q r : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2)
    (hr : outerHorizon pc M a q < r) (θ : ℝ) :
    0 < zamoLapse pc M a q r θ := by
  unfold zamoLapse
  have hr_pos : 0 < r := (outerHorizon_pos pc hM a q).trans hr
  have hSig : 0 < blSigma a r θ := by
    unfold blSigma
    positivity
  have hΔ : 0 < blDelta pc M a q r := blDelta_pos_of_gt pc hsub hr
  have hA : 0 < blMetricA pc M a q r θ := blMetricA_pos pc hM hsub hr.le θ
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hSig hΔ) hA)

theorem zamoLapse_at_outerHorizon (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (θ : ℝ) :
    zamoLapse pc M a q (outerHorizon pc M a q) θ = 0 := by
  unfold zamoLapse
  rw [blDelta_outerHorizon pc hsub, mul_zero, zero_div, Real.sqrt_zero]

/-- (KN1) As `r → r_+⁺`, the ZAMO gravitational lapse `zamoLapse(r, θ)` tends to `0`. -/
theorem zamoLapse_tendsto_zero_outerHorizon (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2) (θ : ℝ) :
    Tendsto (fun r : ℝ => zamoLapse pc M a q r θ)
      (𝓝[>] (outerHorizon pc M a q)) (𝓝 0) := by
  set rplus := outerHorizon pc M a q
  have hA_ne : blMetricA pc M a q rplus θ ≠ 0 := (blMetricA_pos pc hM hsub le_rfl θ).ne'
  have hcont_inner : ContinuousAt
      (fun r : ℝ => blSigma a r θ * blDelta pc M a q r / blMetricA pc M a q r θ) rplus := by
    refine ContinuousAt.div ?_ ?_ hA_ne
    · unfold blSigma blDelta; fun_prop
    · unfold blMetricA blDelta; fun_prop
  have hcont : ContinuousAt (fun r : ℝ => zamoLapse pc M a q r θ) rplus :=
    (Real.continuous_sqrt.continuousAt).comp hcont_inner
  rw [← zamoLapse_at_outerHorizon pc hsub θ]
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-- A Zero-Angular-Momentum Observer (ZAMO) registrar hovering at Boyer–Lindquist `(r, θ)`
    outside a Kerr–Newman horizon, co-rotating at the frame-dragging angular velocity
    `omegaZAMO(r, θ)` so that its proper time advances relative to far-away coordinate time `t`
    by `Δτ = zamoLapse(r, θ) Δt` (Bardeen, Press & Teukolsky 1972; Kerr 1963;
    Newman et al. 1965). -/
structure ZAMORegistrar (pc : BlackHole.PhysicalConstants) (M a q r θ : ℝ) where
  /-- Underlying finite-rate registrar (`Metatime.RegisteredClock`). -/
  clock : Metatime.RegisteredClock
  /-- ZAMO gravitational time-dilation law `Δτ = α_ZAMO(r, θ) Δt`
      (Bardeen, Press & Teukolsky 1972). -/
  zamo_proper_time : ∀ s t : ℝ,
    clock.ownTime t - clock.ownTime s = zamoLapse pc M a q r θ * (t - s)

namespace ZAMORegistrar

/-- Re-expressing a ZAMO registrar at `r > r_+` directly as a `Metatime.RegisteredClock` in
    far-away Boyer–Lindquist coordinate time (`ownTime = id`) with redshifted channel rate
    `B * zamoLapse(r, θ)`. -/
noncomputable def asFarClock {pc : BlackHole.PhysicalConstants} {M a q r θ : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2)
    (hr : outerHorizon pc M a q < r) (Z : ZAMORegistrar pc M a q r θ) :
    Metatime.RegisteredClock where
  work := Z.clock.work
  work_nonneg := Z.clock.work_nonneg
  work_mono := Z.clock.work_mono
  ownTime := id
  time_mono := monotone_id
  channel := ⟨Z.clock.channel.rate * zamoLapse pc M a q r θ,
    mul_pos Z.clock.channel.rate_pos (zamoLapse_pos pc hM hsub hr θ)⟩
  rate_bound := by
    intro s t hst
    have h := Z.clock.rate_bound s t hst
    rw [Z.zamo_proper_time s t] at h
    simpa [mul_assoc] using h

/-- Over any far-away Boyer–Lindquist coordinate interval `[t₀, t₁]`, a ZAMO registrar at
    `(r, θ)` accumulates at most `(rate * zamoLapse(r, θ)) * (t₁ - t₀)` units of work. -/
theorem far_rate_bound {pc : BlackHole.PhysicalConstants} {M a q r θ : ℝ}
    (Z : ZAMORegistrar pc M a q r θ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    Z.clock.work t₁ - Z.clock.work t₀ ≤
      (Z.clock.channel.rate * zamoLapse pc M a q r θ) * (t₁ - t₀) := by
  have h := Z.clock.rate_bound t₀ t₁ ht
  rw [Z.zamo_proper_time t₀ t₁] at h
  linarith

/-- From an integer accumulator start (`work t₀ = count t₀`), the completed integer write count
    of a ZAMO registrar on `[t₀, t₁]` is bounded by `(rate * zamoLapse(r, θ)) * (t₁ - t₀)`. -/
theorem writes_card_le_of_int_start {pc : BlackHole.PhysicalConstants} {M a q r θ : ℝ}
    (Z : ZAMORegistrar pc M a q r θ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hint : Z.clock.work t₀ = (Z.clock.count t₀ : ℝ)) :
    (((Z.clock.writes t₀ t₁).card : ℕ) : ℝ) ≤
      (Z.clock.channel.rate * zamoLapse pc M a q r θ) * (t₁ - t₀) := by
  have hrate := Z.far_rate_bound ht
  have hmono : Z.clock.count t₀ ≤ Z.clock.count t₁ := Z.clock.count_mono ht
  have hcard : (Z.clock.writes t₀ t₁).card = Z.clock.count t₁ - Z.clock.count t₀ := by
    simp [Metatime.RegisteredClock.writes, Nat.card_Ioc]
  rw [hcard, Nat.cast_sub hmono]
  have hle : (Z.clock.count t₁ : ℝ) ≤ Z.clock.work t₁ := Nat.floor_le (Z.clock.work_nonneg t₁)
  linarith

end ZAMORegistrar

/-- (KN1, main ZAMO theorem) **ZAMO registration stops at the Kerr–Newman outer horizon:**
    Even though ZAMO registrars co-rotate with frame dragging (`omegaZAMO → Ω_H`) so as to
    remain timelike inside the ergosphere all the way down to `r_+`, for any family `Z r` at
    latitude `θ` with uniform proper-rate bound `B > 0` over `[t₀, t₁]` (`t₀ ≤ t₁`):
    1. Accumulated registration work `(Z r).clock.work t₁ - (Z r).clock.work t₀` tends to `0`
       as `r → r_+⁺`.
    2. From integer initial accumulators (`work t₀ = count t₀`), the completed write count
       `((Z r).clock.writes t₀ t₁).card` is eventually `0` near `r_+` and tends to `0`. -/
theorem zamo_registration_stops_at_horizon (pc : BlackHole.PhysicalConstants)
    {M a q θ B t₀ t₁ : ℝ} (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2)
    (_hB : 0 < B) (ht : t₀ ≤ t₁)
    (Z : ∀ r : ℝ, ZAMORegistrar pc M a q r θ)
    (hRate : ∀ r : ℝ, outerHorizon pc M a q < r → (Z r).clock.channel.rate ≤ B) :
    Tendsto (fun r : ℝ => (Z r).clock.work t₁ - (Z r).clock.work t₀)
      (𝓝[>] (outerHorizon pc M a q)) (𝓝 0) ∧
    ((∀ r : ℝ, outerHorizon pc M a q < r →
        (Z r).clock.work t₀ = ((Z r).clock.count t₀ : ℝ)) →
      (∀ᶠ r in 𝓝[>] (outerHorizon pc M a q), ((Z r).clock.writes t₀ t₁).card = 0) ∧
      Tendsto (fun r : ℝ => (((Z r).clock.writes t₀ t₁).card : ℝ))
        (𝓝[>] (outerHorizon pc M a q)) (𝓝 0)) := by
  set rplus := outerHorizon pc M a q
  have hbound_tendsto :
      Tendsto (fun r : ℝ => (B * zamoLapse pc M a q r θ) * (t₁ - t₀)) (𝓝[>] rplus) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (B * zamoLapse pc M a q r θ) * (t₁ - t₀))
        (𝓝[>] rplus) (𝓝 ((B * 0) * (t₁ - t₀))) :=
      (tendsto_const_nhds.mul (zamoLapse_tendsto_zero_outerHorizon pc hM hsub θ)).mul
        tendsto_const_nhds
    simpa using h1
  have hupper : ∀ r : ℝ, rplus < r →
      (Z r).clock.work t₁ - (Z r).clock.work t₀ ≤
        (B * zamoLapse pc M a q r θ) * (t₁ - t₀) := by
    intro r hr
    have h1 := (Z r).far_rate_bound ht
    have h2 : (Z r).clock.channel.rate * zamoLapse pc M a q r θ ≤ B * zamoLapse pc M a q r θ :=
      mul_le_mul_of_nonneg_right (hRate r hr) (zamoLapse_nonneg pc M a q r θ)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht))
  have hwork_tendsto :
      Tendsto (fun r : ℝ => (Z r).clock.work t₁ - (Z r).clock.work t₀) (𝓝[>] rplus) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto ?_ ?_
    · exact Eventually.of_forall fun r => sub_nonneg.mpr ((Z r).clock.work_mono ht)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hupper r hr
  refine ⟨hwork_tendsto, fun hint => ?_⟩
  have hev_lt_one : ∀ᶠ r in 𝓝[>] rplus, (B * zamoLapse pc M a q r θ) * (t₁ - t₀) < 1 :=
    hbound_tendsto.eventually (gt_mem_nhds zero_lt_one)
  have hev_zero : ∀ᶠ r in 𝓝[>] rplus, ((Z r).clock.writes t₀ t₁).card = 0 := by
    filter_upwards [self_mem_nhdsWithin, hev_lt_one] with r hr hlt
    have hcard_le :
        (((Z r).clock.writes t₀ t₁).card : ℝ) ≤ (B * zamoLapse pc M a q r θ) * (t₁ - t₀) := by
      have h1 := (Z r).writes_card_le_of_int_start ht (hint r hr)
      have h2 : (Z r).clock.channel.rate * zamoLapse pc M a q r θ ≤ B * zamoLapse pc M a q r θ :=
        mul_le_mul_of_nonneg_right (hRate r hr) (zamoLapse_nonneg pc M a q r θ)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr ht))
    have hcard_lt : (((Z r).clock.writes t₀ t₁).card : ℝ) < 1 := hcard_le.trans_lt hlt
    have hnat_lt : ((Z r).clock.writes t₀ t₁).card < 1 := by exact_mod_cast hcard_lt
    omega
  refine ⟨hev_zero, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_zero] with r hr
  simp [hr]

/-! ### Section 2 (KN2): Christodoulou–Ruffini Formula, Irreducible Mass, and Penrose Bounds -/

/-- Christodoulou irreducible mass `M_irr(S) = √(ħ c S / (4 π G k_B))`, equal to the mass of a
    Schwarzschild black hole carrying the same Bekenstein–Hawking entropy `S`
    (Christodoulou 1970, Phys. Rev. Lett. 25:1596; Bekenstein 1973; Hawking 1975). -/
noncomputable def irreducibleMass (pc : BlackHole.PhysicalConstants) (S : ℝ) : ℝ :=
  BlackHole.massOfEntropy pc S

/-- Christodoulou–Ruffini mass function `M(S, J, Q)` in arbitrary positive units `(G, c, ħ, k_B)`
    with Gaussian electric charge `Q`:
    `M(S, J, Q) = √((M_irr + Q² / (4 G M_irr))² + c² J² / (4 G² M_irr²))`
    (Christodoulou 1970; Christodoulou & Ruffini 1971, Phys. Rev. D 4:3552). -/
noncomputable def knMass (pc : BlackHole.PhysicalConstants) (S J Q : ℝ) : ℝ :=
  let Mirr := irreducibleMass pc S
  Real.sqrt ((Mirr + Q ^ 2 / (4 * pc.G * Mirr)) ^ 2 +
    pc.c ^ 2 * J ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2))

/-- Christodoulou–Ruffini total mass-energy `E(S, J, Q) = M(S, J, Q) c²`
    (Christodoulou 1970; Christodoulou & Ruffini 1971, Phys. Rev. D 4:3552). -/
noncomputable def knEnergy (pc : BlackHole.PhysicalConstants) (S J Q : ℝ) : ℝ :=
  BlackHole.massEnergy pc (knMass pc S J Q)

theorem irreducibleMass_nonneg (pc : BlackHole.PhysicalConstants) (S : ℝ) :
    0 ≤ irreducibleMass pc S :=
  Real.sqrt_nonneg _

theorem irreducibleMass_pos (pc : BlackHole.PhysicalConstants) {S : ℝ} (hS : 0 < S) :
    0 < irreducibleMass pc S := by
  unfold irreducibleMass BlackHole.massOfEntropy
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  exact Real.sqrt_pos.mpr (by positivity)

theorem irreducibleMass_sq (pc : BlackHole.PhysicalConstants) {S : ℝ} (hS : 0 ≤ S) :
    (irreducibleMass pc S) ^ 2 = pc.ħ * pc.c * S / (4 * Real.pi * pc.G * pc.kB) := by
  unfold irreducibleMass BlackHole.massOfEntropy
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  exact Real.sq_sqrt (by positivity)

theorem irreducibleMass_mono (pc : BlackHole.PhysicalConstants) {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) :
    irreducibleMass pc S₁ ≤ irreducibleMass pc S₂ := by
  unfold irreducibleMass BlackHole.massOfEntropy
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  have hcoeff : 0 ≤ pc.ħ * pc.c / (4 * Real.pi * pc.G * pc.kB) := by positivity
  have hle : pc.ħ * pc.c * S₁ / (4 * Real.pi * pc.G * pc.kB) ≤
      pc.ħ * pc.c * S₂ / (4 * Real.pi * pc.G * pc.kB) := by
    have h1 : (pc.ħ * pc.c / (4 * Real.pi * pc.G * pc.kB)) * S₁ ≤
        (pc.ħ * pc.c / (4 * Real.pi * pc.G * pc.kB)) * S₂ :=
      mul_le_mul_of_nonneg_left hS hcoeff
    convert h1 using 1 <;> ring
  exact Real.sqrt_le_sqrt hle

/-- Closed-form expression for the irreducible mass of a Kerr–Newman horizon:
    `M_irr(S_KN) = (c² / (2 G)) √(r_+² + a²)`. -/
theorem irreducibleMass_knEntropy (pc : BlackHole.PhysicalConstants) (M a q : ℝ) :
    irreducibleMass pc (knEntropy pc M a q) =
      (pc.c ^ 2 / (2 * pc.G)) * Real.sqrt ((outerHorizon pc M a q) ^ 2 + a ^ 2) := by
  unfold irreducibleMass BlackHole.massOfEntropy knEntropy BlackHole.jacobsonEta knArea
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  have hinner :
      pc.ħ * pc.c *
          (pc.c ^ 3 / (4 * pc.G * pc.ħ) *
            (4 * Real.pi * ((outerHorizon pc M a q) ^ 2 + a ^ 2)) * pc.kB) /
          (4 * Real.pi * pc.G * pc.kB) =
        (pc.c ^ 2 / (2 * pc.G)) ^ 2 * ((outerHorizon pc M a q) ^ 2 + a ^ 2) := by
    field_simp [hG.ne', hc.ne', hħ.ne', hkB.ne', hpi.ne']
    ring
  rw [hinner, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- (KN2) Exact Christodoulou–Ruffini mass-energy identity for any `(q, Q)` satisfying
    `Q² = c⁴ q² / G`: at `S = knEntropy pc M a q` and `J = M a c`, `knEnergy pc S J Q = M c²`. -/
theorem knEnergy_eq_massEnergy_of_sq (pc : BlackHole.PhysicalConstants) {M a q Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 ≤ (gravRadius pc M) ^ 2)
    (hQ : Q ^ 2 = pc.c ^ 4 * q ^ 2 / pc.G) :
    knEnergy pc (knEntropy pc M a q) (angMom pc M a) Q = BlackHole.massEnergy pc M := by
  unfold knEnergy BlackHole.massEnergy knMass angMom
  congr 1
  set rplus := outerHorizon pc M a q
  set Mirr := irreducibleMass pc (knEntropy pc M a q)
  have hG := pc.hG; have hc := pc.hc
  have hr2a2_pos : 0 < rplus ^ 2 + a ^ 2 := outerHorizon_sq_add_spin_sq_pos pc hM a q
  have hMirr_eq : Mirr = (pc.c ^ 2 / (2 * pc.G)) * Real.sqrt (rplus ^ 2 + a ^ 2) :=
    irreducibleMass_knEntropy pc M a q
  have hMirr_pos : 0 < Mirr := by
    rw [hMirr_eq]
    have hsqrt : 0 < Real.sqrt (rplus ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hr2a2_pos
    positivity
  have hMirr_sq : Mirr ^ 2 = pc.c ^ 4 * (rplus ^ 2 + a ^ 2) / (4 * pc.G ^ 2) := by
    rw [hMirr_eq, mul_pow, Real.sq_sqrt hr2a2_pos.le]
    field_simp [hG.ne']
    ring
  have hrplus_id : rplus ^ 2 + a ^ 2 + q ^ 2 = 2 * gravRadius pc M * rplus := by
    linarith [outerHorizon_sq_add_spin_sq_eq pc hsub]
  have hnum1 : 4 * pc.G * Mirr ^ 2 + Q ^ 2 = 2 * M * pc.c ^ 2 * rplus := by
    rw [hMirr_sq, hQ]
    have h1 : 4 * pc.G * (pc.c ^ 4 * (rplus ^ 2 + a ^ 2) / (4 * pc.G ^ 2)) +
        pc.c ^ 4 * q ^ 2 / pc.G =
        pc.c ^ 4 / pc.G * (rplus ^ 2 + a ^ 2 + q ^ 2) := by
      field_simp [hG.ne']
    rw [h1, hrplus_id]
    unfold gravRadius
    field_simp [hG.ne', hc.ne']
  have hrad : (Mirr + Q ^ 2 / (4 * pc.G * Mirr)) ^ 2 +
      pc.c ^ 2 * (M * a * pc.c) ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2) = M ^ 2 := by
    have hcomb : (Mirr + Q ^ 2 / (4 * pc.G * Mirr)) ^ 2 +
        pc.c ^ 2 * (M * a * pc.c) ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2) =
        ((4 * pc.G * Mirr ^ 2 + Q ^ 2) ^ 2 + 4 * M ^ 2 * a ^ 2 * pc.c ^ 4) /
          (16 * pc.G ^ 2 * Mirr ^ 2) := by
      field_simp [hG.ne', hMirr_pos.ne']
      ring
    rw [hcomb, hnum1, hMirr_sq]
    field_simp [hG.ne', hc.ne', hr2a2_pos.ne']
    ring
  change Real.sqrt ((Mirr + Q ^ 2 / (4 * pc.G * Mirr)) ^ 2 +
    pc.c ^ 2 * (M * a * pc.c) ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2)) = M
  rw [hrad, Real.sqrt_sq hM.le]

/-- (KN2) Exact Christodoulou–Ruffini mass-energy identity parameterized directly by signed
    electric charge `Q ∈ ℝ` (`q = chargeLength pc Q`). -/
theorem knEnergy_eq_massEnergy (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 ≤ (gravRadius pc M) ^ 2) :
    knEnergy pc (knEntropy pc M a (chargeLength pc Q)) (angMom pc M a) Q =
      BlackHole.massEnergy pc M :=
  knEnergy_eq_massEnergy_of_sq pc hM hsub (charge_sq_of_chargeLength pc Q)

/-- At `(J = 0, Q = 0)`, the Christodoulou–Ruffini mass-energy reduces identically to
    `BlackHole.energyOfEntropy pc S`. -/
theorem knEnergy_zero_spin_charge (pc : BlackHole.PhysicalConstants) (S : ℝ) :
    knEnergy pc S 0 0 = BlackHole.energyOfEntropy pc S := by
  unfold knEnergy BlackHole.energyOfEntropy knMass irreducibleMass
  congr 1
  have h0 : 0 ≤ BlackHole.massOfEntropy pc S := Real.sqrt_nonneg _
  simp [Real.sqrt_sq h0]

/-- (KN2) Total Kerr–Newman energy always dominates the irreducible rest energy `M_irr(S) c²`
    (Christodoulou 1970; Christodoulou & Ruffini 1971). -/
theorem irreducibleEnergy_le_knEnergy (pc : BlackHole.PhysicalConstants) (S J Q : ℝ) :
    irreducibleMass pc S * pc.c ^ 2 ≤ knEnergy pc S J Q := by
  unfold knEnergy BlackHole.massEnergy knMass
  set Mirr := irreducibleMass pc S
  have hMirr : 0 ≤ Mirr := irreducibleMass_nonneg pc S
  have hG := pc.hG; have hc := pc.hc
  have hq_nonneg : 0 ≤ Q ^ 2 / (4 * pc.G * Mirr) :=
    div_nonneg (sq_nonneg Q) (mul_nonneg (by positivity) hMirr)
  have hj_nonneg : 0 ≤ pc.c ^ 2 * J ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2) := by positivity
  have hsq : Mirr ^ 2 ≤ (Mirr + Q ^ 2 / (4 * pc.G * Mirr)) ^ 2 +
      pc.c ^ 2 * J ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2) := by
    have h1 : Mirr ^ 2 ≤ (Mirr + Q ^ 2 / (4 * pc.G * Mirr)) ^ 2 :=
      pow_le_pow_left₀ hMirr (by linarith) 2
    linarith
  have hle : Mirr ≤ Real.sqrt ((Mirr + Q ^ 2 / (4 * pc.G * Mirr)) ^ 2 +
      pc.c ^ 2 * J ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2)) := by
    calc
      Mirr = Real.sqrt (Mirr ^ 2) := (Real.sqrt_sq hMirr).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg pc.c)

/-- (KN2) For `S > 0`, the Christodoulou–Ruffini energy equals the irreducible rest energy
    `M_irr(S) c²` if and only if both angular momentum and charge vanish (`J = 0 ∧ Q = 0`). -/
theorem knEnergy_eq_irreducibleEnergy_iff (pc : BlackHole.PhysicalConstants) {S : ℝ}
    (hS : 0 < S) (J Q : ℝ) :
    knEnergy pc S J Q = irreducibleMass pc S * pc.c ^ 2 ↔ J = 0 ∧ Q = 0 := by
  constructor
  · intro hEq
    unfold knEnergy BlackHole.massEnergy knMass at hEq
    set Mirr := irreducibleMass pc S
    have hMirr : 0 < Mirr := irreducibleMass_pos pc hS
    have hc2 : pc.c ^ 2 ≠ 0 := pow_ne_zero 2 pc.hc.ne'
    have hmass : Real.sqrt ((Mirr + Q ^ 2 / (4 * pc.G * Mirr)) ^ 2 +
        pc.c ^ 2 * J ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2)) = Mirr :=
      mul_right_cancel₀ hc2 hEq
    set u := Q ^ 2 / (4 * pc.G * Mirr)
    set v := pc.c ^ 2 * J ^ 2 / (4 * pc.G ^ 2 * Mirr ^ 2)
    have hu : 0 ≤ u := by dsimp [u]; have hG := pc.hG; positivity
    have hv : 0 ≤ v := by dsimp [v]; have hG := pc.hG; have hc := pc.hc; positivity
    have hsq : (Mirr + u) ^ 2 + v = Mirr ^ 2 := by
      have hnonneg : 0 ≤ (Mirr + u) ^ 2 + v := by positivity
      calc
        (Mirr + u) ^ 2 + v = (Real.sqrt ((Mirr + u) ^ 2 + v)) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ = Mirr ^ 2 := by rw [hmass]
    have hu0 : u = 0 := by nlinarith
    have hv0 : v = 0 := by nlinarith
    have hG := pc.hG; have hc := pc.hc
    have hQ2 : Q ^ 2 = 0 := by
      dsimp [u] at hu0
      have hden : 4 * pc.G * Mirr ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hu0).resolve_right hden
    have hJ2 : J ^ 2 = 0 := by
      dsimp [v] at hv0
      have hden : 4 * pc.G ^ 2 * Mirr ^ 2 ≠ 0 := by positivity
      have hnum : pc.c ^ 2 * J ^ 2 = 0 := (div_eq_zero_iff.mp hv0).resolve_right hden
      exact (mul_eq_zero.mp hnum).resolve_left hc2
    exact ⟨sq_eq_zero_iff.mp hJ2, sq_eq_zero_iff.mp hQ2⟩
  · rintro ⟨rfl, rfl⟩
    rw [knEnergy_zero_spin_charge]
    rfl

/-- Physical transition between two Kerr–Newman black-hole equilibrium states `(S₁, J₁, Q₁)` and
    `(S₂, J₂, Q₂)` obeying Hawking's Area Theorem / Second Law of Black Hole Mechanics `S₁ ≤ S₂`
    (Hawking 1971, Phys. Rev. Lett. 26:1344; Bardeen, Carter & Hawking 1973; Penrose 1969). -/
structure AreaLawTransition where
  /-- Initial horizon entropy `S₁`. -/
  S₁ : ℝ
  /-- Initial angular momentum `J₁`. -/
  J₁ : ℝ
  /-- Initial electric charge `Q₁`. -/
  Q₁ : ℝ
  /-- Final horizon entropy `S₂`. -/
  S₂ : ℝ
  /-- Final angular momentum `J₂`. -/
  J₂ : ℝ
  /-- Final electric charge `Q₂`. -/
  Q₂ : ℝ
  /-- Hawking's Area Theorem / Second Law of Black Hole Mechanics: horizon area (hence
      Bekenstein–Hawking entropy `S = η A k_B`) is nondecreasing in any classical process
      obeying the null energy condition (Hawking 1971; Bardeen, Carter & Hawking 1973). -/
  area_nondecreasing : S₁ ≤ S₂

/-- (KN2, Penrose–Christodoulou–Hawking Work Bound) Across any `AreaLawTransition` (`S₁ ≤ S₂`),
    the total extractable energy `E(S₁, J₁, Q₁) - E(S₂, J₂, Q₂)` is bounded above by the
    rotational-electrostatic free energy `E(S₁, J₁, Q₁) - M_irr(S₁) c²`; the irreducible
    horizon record `S₁` sets a permanent floor `M_irr(S₁) c²` on the final rest energy
    (Penrose 1969; Christodoulou 1970; Hawking 1971). -/
theorem penrose_extractable_work_le (pc : BlackHole.PhysicalConstants) (tr : AreaLawTransition) :
    knEnergy pc tr.S₁ tr.J₁ tr.Q₁ - knEnergy pc tr.S₂ tr.J₂ tr.Q₂ ≤
      knEnergy pc tr.S₁ tr.J₁ tr.Q₁ - irreducibleMass pc tr.S₁ * pc.c ^ 2 := by
  have hmono : irreducibleMass pc tr.S₁ * pc.c ^ 2 ≤ irreducibleMass pc tr.S₂ * pc.c ^ 2 :=
    mul_le_mul_of_nonneg_right (irreducibleMass_mono pc tr.area_nondecreasing) (sq_nonneg pc.c)
  have hfloor : irreducibleMass pc tr.S₂ * pc.c ^ 2 ≤ knEnergy pc tr.S₂ tr.J₂ tr.Q₂ :=
    irreducibleEnergy_le_knEnergy pc tr.S₂ tr.J₂ tr.Q₂
  linarith

/-- Saturation of the Penrose–Christodoulou–Hawking bound (`S₁ > 0`): maximum extractable work
    `E₁ - M_irr(S₁) c²` is achieved if and only if the process is reversible (`S₂ = S₁`) and
    leaves a static uncharged Schwarzschild remnant (`J₂ = 0 ∧ Q₂ = 0`). -/
theorem penrose_extractable_work_eq_iff (pc : BlackHole.PhysicalConstants)
    (tr : AreaLawTransition) (hS₁ : 0 < tr.S₁) :
    knEnergy pc tr.S₁ tr.J₁ tr.Q₁ - knEnergy pc tr.S₂ tr.J₂ tr.Q₂ =
      knEnergy pc tr.S₁ tr.J₁ tr.Q₁ - irreducibleMass pc tr.S₁ * pc.c ^ 2 ↔
      tr.S₂ = tr.S₁ ∧ tr.J₂ = 0 ∧ tr.Q₂ = 0 := by
  have hc2_pos : 0 < pc.c ^ 2 := sq_pos_of_pos pc.hc
  have hS₂ : 0 < tr.S₂ := hS₁.trans_le tr.area_nondecreasing
  constructor
  · intro hEq
    have hE₂ : knEnergy pc tr.S₂ tr.J₂ tr.Q₂ = irreducibleMass pc tr.S₁ * pc.c ^ 2 := by linarith
    have hmono : irreducibleMass pc tr.S₁ * pc.c ^ 2 ≤ irreducibleMass pc tr.S₂ * pc.c ^ 2 :=
      mul_le_mul_of_nonneg_right (irreducibleMass_mono pc tr.area_nondecreasing) hc2_pos.le
    have hfloor : irreducibleMass pc tr.S₂ * pc.c ^ 2 ≤ knEnergy pc tr.S₂ tr.J₂ tr.Q₂ :=
      irreducibleEnergy_le_knEnergy pc tr.S₂ tr.J₂ tr.Q₂
    have hMirr_eq : irreducibleMass pc tr.S₂ = irreducibleMass pc tr.S₁ := by
      have h1 : irreducibleMass pc tr.S₂ * pc.c ^ 2 = irreducibleMass pc tr.S₁ * pc.c ^ 2 := by
        linarith
      exact mul_right_cancel₀ hc2_pos.ne' h1
    have hE₂' : knEnergy pc tr.S₂ tr.J₂ tr.Q₂ = irreducibleMass pc tr.S₂ * pc.c ^ 2 := by
      rw [hMirr_eq]
      exact hE₂
    obtain ⟨hJ₂, hQ₂⟩ := (knEnergy_eq_irreducibleEnergy_iff pc hS₂ tr.J₂ tr.Q₂).mp hE₂'
    have hsq_eq : (irreducibleMass pc tr.S₂) ^ 2 = (irreducibleMass pc tr.S₁) ^ 2 :=
      congrArg (· ^ 2) hMirr_eq
    rw [irreducibleMass_sq pc hS₂.le, irreducibleMass_sq pc hS₁.le] at hsq_eq
    have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
    have hpi := Real.pi_pos
    have hS_eq : tr.S₂ = tr.S₁ := by
      field_simp [hG.ne', hc.ne', hħ.ne', hkB.ne', hpi.ne'] at hsq_eq
      linarith
    exact ⟨hS_eq, hJ₂, hQ₂⟩
  · rintro ⟨hS_eq, hJ₂, hQ₂⟩
    have hE₂ : knEnergy pc tr.S₂ tr.J₂ tr.Q₂ = irreducibleMass pc tr.S₂ * pc.c ^ 2 :=
      (knEnergy_eq_irreducibleEnergy_iff pc hS₂ tr.J₂ tr.Q₂).mpr ⟨hJ₂, hQ₂⟩
    rw [hE₂, hS_eq]

/-- (KN2) For a neutral extremal Kerr black hole (`q = 0`, `a = m = G M / c²`, `M > 0`), the
    irreducible mass is `M / √2`, yielding the maximum Penrose rotational extraction fraction
    `1 - 1 / √2 ≈ 29.3%` (Penrose 1969; Christodoulou 1970). -/
theorem extremal_kerr_irreducible_ratio (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    irreducibleMass pc (knEntropy pc M (gravRadius pc M) 0) = M / Real.sqrt 2 := by
  rw [irreducibleMass_knEntropy]
  set m := gravRadius pc M
  have hm : 0 < m := gravRadius_pos pc hM
  have hr : outerHorizon pc M m 0 = m := by
    unfold outerHorizon knDisc
    have hz : m ^ 2 - m ^ 2 - 0 ^ 2 = 0 := by ring
    dsimp [m] at hz ⊢
    rw [hz, Real.sqrt_zero, add_zero]
  rw [hr]
  have h2m : m ^ 2 + m ^ 2 = 2 * m ^ 2 := by ring
  rw [h2m, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hm.le]
  dsimp [m]
  unfold gravRadius
  have hG := pc.hG.ne'; have hc := pc.hc.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hG, hc, hs2]
  rw [hsq2]

/-- (KN2) For a non-rotating extremal Reissner–Nordström black hole (`a = 0`, `q = m = G M / c²`,
    `M > 0`), the irreducible mass is `M / 2`, yielding the maximum electrostatic extraction
    fraction `1 / 2 = 50%` (Christodoulou & Ruffini 1971). -/
theorem extremal_rn_irreducible_ratio (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    irreducibleMass pc (knEntropy pc M 0 (gravRadius pc M)) = M / 2 := by
  rw [irreducibleMass_knEntropy]
  set m := gravRadius pc M
  have hm : 0 < m := gravRadius_pos pc hM
  have hr : outerHorizon pc M 0 m = m := by
    unfold outerHorizon knDisc
    have hz : m ^ 2 - 0 ^ 2 - m ^ 2 = 0 := by ring
    dsimp [m] at hz ⊢
    rw [hz, Real.sqrt_zero, add_zero]
  rw [hr]
  have hm2 : m ^ 2 + (0 : ℝ) ^ 2 = m ^ 2 := by ring
  rw [hm2, Real.sqrt_sq hm.le]
  dsimp [m]
  unfold gravRadius
  have hG := pc.hG.ne'; have hc := pc.hc.ne'
  field_simp [hG, hc]

/-! ### Section 3 (KN3): General Smarr Formula, Partial-Derivative First Law, and Landauer Saturation -/

/-- (KN3, General Kerr–Newman Smarr Formula) For any subextremal or extremal Kerr–Newman black
    hole (`M > 0`, `a² + q² ≤ m²`) with signed electric charge `Q ∈ ℝ` (`q = chargeLength pc Q`)
    and angular momentum `J = M a c`,
    `M c² = 2 T_H S + 2 Ω_H J + Φ_H Q` (Smarr 1973, Phys. Rev. Lett. 30:71). -/
theorem smarr_kerr_newman (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 ≤ (gravRadius pc M) ^ 2) :
    BlackHole.massEnergy pc M =
      2 * knTemp pc M a (chargeLength pc Q) * knEntropy pc M a (chargeLength pc Q) +
      2 * horizonOmega pc M a (chargeLength pc Q) * (M * a * pc.c) +
      horizonPhi pc M a (chargeLength pc Q) Q * Q := by
  set q := chargeLength pc Q
  set m := gravRadius pc M
  set s := Real.sqrt (knDisc pc M a q)
  set rplus := outerHorizon pc M a q
  have hG := pc.hG.ne'; have hc := pc.hc.ne'; have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'; have hpi := Real.pi_pos.ne'
  have hr2a2 : rplus ^ 2 + a ^ 2 ≠ 0 := (outerHorizon_sq_add_spin_sq_pos pc hM a q).ne'
  have hs_sq : s ^ 2 = m ^ 2 - a ^ 2 - q ^ 2 := by
    dsimp [s]
    unfold knDisc
    exact Real.sq_sqrt (by linarith)
  have hrplus_def : rplus = m + s := rfl
  have hQ_sq : Q ^ 2 = pc.c ^ 4 * q ^ 2 / pc.G := charge_sq_of_chargeLength pc Q
  have hterm1 : 2 * knTemp pc M a q * knEntropy pc M a q = pc.c ^ 4 * s / pc.G := by
    unfold knTemp surfaceGravity knEntropy BlackHole.jacobsonEta knArea
    rw [outerHorizon_sub_innerHorizon]
    change 2 * (pc.ħ * (pc.c ^ 2 * (2 * s) / (2 * (rplus ^ 2 + a ^ 2))) /
        (2 * Real.pi * pc.c * pc.kB)) *
      (pc.c ^ 3 / (4 * pc.G * pc.ħ) * (4 * Real.pi * (rplus ^ 2 + a ^ 2)) * pc.kB) =
      pc.c ^ 4 * s / pc.G
    field_simp [hG, hc, hħ, hkB, hpi, hr2a2]
  have hterm2 : 2 * horizonOmega pc M a q * (M * a * pc.c) =
      pc.c ^ 4 * (2 * m * a ^ 2) / (pc.G * (rplus ^ 2 + a ^ 2)) := by
    unfold horizonOmega
    change 2 * (a * pc.c / (rplus ^ 2 + a ^ 2)) * (M * a * pc.c) =
      pc.c ^ 4 * (2 * m * a ^ 2) / (pc.G * (rplus ^ 2 + a ^ 2))
    dsimp [m]
    unfold gravRadius
    field_simp [hG, hc, hr2a2]
  have hterm3 : horizonPhi pc M a q Q * Q =
      pc.c ^ 4 * (q ^ 2 * rplus) / (pc.G * (rplus ^ 2 + a ^ 2)) := by
    unfold horizonPhi
    change (Q * rplus / (rplus ^ 2 + a ^ 2)) * Q =
      pc.c ^ 4 * (q ^ 2 * rplus) / (pc.G * (rplus ^ 2 + a ^ 2))
    have hmul : (Q * rplus / (rplus ^ 2 + a ^ 2)) * Q = Q ^ 2 * rplus / (rplus ^ 2 + a ^ 2) := by
      ring
    rw [hmul, hQ_sq]
    field_simp [hG, hr2a2]
  rw [hterm1, hterm2, hterm3]
  have hpoly : s * (rplus ^ 2 + a ^ 2) + 2 * m * a ^ 2 + q ^ 2 * rplus =
      m * (rplus ^ 2 + a ^ 2) := by
    rw [hrplus_def]
    calc
      s * ((m + s) ^ 2 + a ^ 2) + 2 * m * a ^ 2 + q ^ 2 * (m + s)
          = m * ((m + s) ^ 2 + a ^ 2) + (m + s) * (s ^ 2 - (m ^ 2 - a ^ 2 - q ^ 2)) := by ring
      _ = m * ((m + s) ^ 2 + a ^ 2) := by rw [hs_sq]; ring
  have hsum : pc.c ^ 4 * s / pc.G +
      pc.c ^ 4 * (2 * m * a ^ 2) / (pc.G * (rplus ^ 2 + a ^ 2)) +
      pc.c ^ 4 * (q ^ 2 * rplus) / (pc.G * (rplus ^ 2 + a ^ 2)) =
      pc.c ^ 4 * (s * (rplus ^ 2 + a ^ 2) + 2 * m * a ^ 2 + q ^ 2 * rplus) /
        (pc.G * (rplus ^ 2 + a ^ 2)) := by
    field_simp [hG, hr2a2]
  rw [hsum, hpoly]
  dsimp [m]
  unfold BlackHole.massEnergy gravRadius
  field_simp [hG, hc, hr2a2]

/-- Pure rational form of the Christodoulou–Ruffini squared-mass radicand valid on `S > 0`,
    eliminating nested square roots when computing `HasDerivAt` of `knEnergy`. -/
noncomputable def knRadicandRat (pc : BlackHole.PhysicalConstants) (S J Q : ℝ) : ℝ :=
  let α := pc.ħ * pc.c / (4 * Real.pi * pc.G * pc.kB)
  α * S + Q ^ 2 / (2 * pc.G) +
    (Q ^ 4 + 4 * pc.c ^ 2 * J ^ 2) / (16 * pc.G ^ 2 * α) * S⁻¹

theorem knMass_radicand_eq_rat (pc : BlackHole.PhysicalConstants) {S : ℝ}
    (hS : 0 < S) (J Q : ℝ) :
    (irreducibleMass pc S + Q ^ 2 / (4 * pc.G * irreducibleMass pc S)) ^ 2 +
        pc.c ^ 2 * J ^ 2 / (4 * pc.G ^ 2 * (irreducibleMass pc S) ^ 2) =
      knRadicandRat pc S J Q := by
  unfold knRadicandRat
  set α := pc.ħ * pc.c / (4 * Real.pi * pc.G * pc.kB)
  set μ := irreducibleMass pc S
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  have hα_pos : 0 < α := by positivity
  have hμ_pos : 0 < μ := irreducibleMass_pos pc hS
  have hμ_sq : μ ^ 2 = α * S := by
    dsimp [μ, α]
    rw [irreducibleMass_sq pc hS.le]
    ring
  have hlhs : (μ + Q ^ 2 / (4 * pc.G * μ)) ^ 2 + pc.c ^ 2 * J ^ 2 / (4 * pc.G ^ 2 * μ ^ 2) =
      (16 * pc.G ^ 2 * (μ ^ 2) ^ 2 + 8 * pc.G * μ ^ 2 * Q ^ 2 + Q ^ 4 + 4 * pc.c ^ 2 * J ^ 2) /
        (16 * pc.G ^ 2 * μ ^ 2) := by
    field_simp [hG.ne', hμ_pos.ne']
    ring
  rw [hlhs, hμ_sq]
  field_simp [hG.ne', hα_pos.ne', hS.ne']
  ring

/-- (KN3, Master Curve First Law) Along any differentiable trajectory `t ↦ (S(t), J(t), Qf(t))`
    passing through a Kerr–Newman equilibrium `(S₀, J₀, Q)` (`M > 0`, `a² + q² ≤ m²`) at `t₀`
    with derivatives `(dS, dJ, dQ)`, the Christodoulou–Ruffini energy `E(S(t), J(t), Qf(t))` is
    differentiable at `t₀` with exact derivative `T_H dS + Ω_H dJ + Φ_H dQ`
    (Bardeen, Carter & Hawking 1973; Christodoulou & Ruffini 1971). -/
theorem first_law_hasDerivAt_curve (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 ≤ (gravRadius pc M) ^ 2)
    {S J Qf : ℝ → ℝ} {dS dJ dQ t₀ : ℝ}
    (hS₀ : S t₀ = knEntropy pc M a (chargeLength pc Q))
    (hJ₀ : J t₀ = angMom pc M a)
    (hQ₀ : Qf t₀ = Q)
    (hS : HasDerivAt S dS t₀)
    (hJ : HasDerivAt J dJ t₀)
    (hQf : HasDerivAt Qf dQ t₀) :
    HasDerivAt (fun t : ℝ => knEnergy pc (S t) (J t) (Qf t))
      (knTemp pc M a (chargeLength pc Q) * dS +
        horizonOmega pc M a (chargeLength pc Q) * dJ +
        horizonPhi pc M a (chargeLength pc Q) Q * dQ) t₀ := by
  set q := chargeLength pc Q
  set m := gravRadius pc M
  set s := Real.sqrt (knDisc pc M a q)
  set rplus := outerHorizon pc M a q
  set S₀ := knEntropy pc M a q
  set J₀ := angMom pc M a
  set α := pc.ħ * pc.c / (4 * Real.pi * pc.G * pc.kB)
  have hG := pc.hG; have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB
  have hpi := Real.pi_pos
  have hα_pos : 0 < α := by positivity
  have hS₀_pos : 0 < S₀ := knEntropy_pos pc hM a q
  have hS_t₀_pos : 0 < S t₀ := by rw [hS₀]; exact hS₀_pos
  have hev_pos : ∀ᶠ t in 𝓝 t₀, 0 < S t :=
    hS.continuousAt.eventually (lt_mem_nhds hS_t₀_pos)
  have hev_eq : (fun t : ℝ => knEnergy pc (S t) (J t) (Qf t)) =ᶠ[𝓝 t₀]
      (fun t : ℝ => Real.sqrt (knRadicandRat pc (S t) (J t) (Qf t)) * pc.c ^ 2) := by
    filter_upwards [hev_pos] with t ht
    unfold knEnergy BlackHole.massEnergy knMass
    dsimp only
    rw [knMass_radicand_eq_rat pc ht (J t) (Qf t)]
  -- Differentiate knRadicandRat along (S t, J t, Qf t)
  have hd_Sterm : HasDerivAt (fun t : ℝ => α * S t) (α * dS) t₀ := hS.const_mul α
  have hd_Q2 : HasDerivAt (fun t : ℝ => (Qf t) ^ 2) (2 * Q * dQ) t₀ := by
    convert hQf.pow 2 using 1
    rw [hQ₀]
    ring
  have hd_Q4 : HasDerivAt (fun t : ℝ => (Qf t) ^ 4) (4 * Q ^ 3 * dQ) t₀ := by
    convert hQf.pow 4 using 1
    rw [hQ₀]
    ring
  have hd_J2 : HasDerivAt (fun t : ℝ => (J t) ^ 2) (2 * J₀ * dJ) t₀ := by
    convert hJ.pow 2 using 1
    rw [hJ₀]
    ring
  have hd_mid : HasDerivAt (fun t : ℝ => (Qf t) ^ 2 / (2 * pc.G))
      (2 * Q * dQ / (2 * pc.G)) t₀ := hd_Q2.div_const (2 * pc.G)
  have hd_num : HasDerivAt
      (fun t : ℝ => ((Qf t) ^ 4 + 4 * pc.c ^ 2 * (J t) ^ 2) / (16 * pc.G ^ 2 * α))
      ((4 * Q ^ 3 * dQ + 4 * pc.c ^ 2 * (2 * J₀ * dJ)) / (16 * pc.G ^ 2 * α)) t₀ :=
    (hd_Q4.add (hd_J2.const_mul (4 * pc.c ^ 2))).div_const (16 * pc.G ^ 2 * α)
  have hd_invS : HasDerivAt (fun t : ℝ => (S t)⁻¹) (-dS / S₀ ^ 2) t₀ := by
    have h := hS.inv hS_t₀_pos.ne'
    rw [hS₀] at h
    exact h
  have hd_tail := hd_num.mul hd_invS
  rw [hQ₀, hJ₀, hS₀] at hd_tail
  have hd_rat : HasDerivAt (fun t : ℝ => knRadicandRat pc (S t) (J t) (Qf t))
      (α * dS + 2 * Q * dQ / (2 * pc.G) +
        (((4 * Q ^ 3 * dQ + 4 * pc.c ^ 2 * (2 * J₀ * dJ)) / (16 * pc.G ^ 2 * α)) * S₀⁻¹ +
          ((Q ^ 4 + 4 * pc.c ^ 2 * J₀ ^ 2) / (16 * pc.G ^ 2 * α)) * (-dS / S₀ ^ 2))) t₀ :=
    (hd_Sterm.add hd_mid).add hd_tail
  -- Value of knRadicandRat at t₀ is M ^ 2 > 0
  have hrat_val : knRadicandRat pc (S t₀) (J t₀) (Qf t₀) = M ^ 2 := by
    rw [hS₀, hJ₀, hQ₀, ← knMass_radicand_eq_rat pc hS₀_pos J₀ Q]
    have hE := knEnergy_eq_massEnergy pc hM hsub
    unfold knEnergy BlackHole.massEnergy knMass at hE
    have hmass : Real.sqrt
        ((irreducibleMass pc S₀ + Q ^ 2 / (4 * pc.G * irreducibleMass pc S₀)) ^ 2 +
          pc.c ^ 2 * J₀ ^ 2 / (4 * pc.G ^ 2 * (irreducibleMass pc S₀) ^ 2)) = M :=
      mul_right_cancel₀ (pow_ne_zero 2 hc.ne') hE
    have hnonneg : 0 ≤
        (irreducibleMass pc S₀ + Q ^ 2 / (4 * pc.G * irreducibleMass pc S₀)) ^ 2 +
          pc.c ^ 2 * J₀ ^ 2 / (4 * pc.G ^ 2 * (irreducibleMass pc S₀) ^ 2) := by positivity
    calc
      (irreducibleMass pc S₀ + Q ^ 2 / (4 * pc.G * irreducibleMass pc S₀)) ^ 2 +
          pc.c ^ 2 * J₀ ^ 2 / (4 * pc.G ^ 2 * (irreducibleMass pc S₀) ^ 2)
          = (Real.sqrt _) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ = M ^ 2 := by rw [hmass]
  have hd_sqrt := (Real.hasDerivAt_sqrt (by rw [hrat_val]; exact (sq_pos_of_pos hM).ne')).comp
      t₀ hd_rat
  have hd_E := hd_sqrt.mul_const (pc.c ^ 2)
  rw [hrat_val, Real.sqrt_sq hM.le] at hd_E
  -- Simplify the exact derivative coefficient to T_H dS + Ω_H dJ + Φ_H dQ
  have hr2a2_pos : 0 < rplus ^ 2 + a ^ 2 := outerHorizon_sq_add_spin_sq_pos pc hM a q
  have hr2a2 : rplus ^ 2 + a ^ 2 ≠ 0 := hr2a2_pos.ne'
  have hαS₀ : α * S₀ = pc.c ^ 4 * (rplus ^ 2 + a ^ 2) / (4 * pc.G ^ 2) := by
    dsimp [α, S₀, rplus]
    unfold knEntropy BlackHole.jacobsonEta knArea
    field_simp [hG.ne', hc.ne', hħ.ne', hkB.ne', hpi.ne']
  have hQ_sq : Q ^ 2 = pc.c ^ 4 * q ^ 2 / pc.G := charge_sq_of_chargeLength pc Q
  have hQ_4 : Q ^ 4 = pc.c ^ 8 * q ^ 4 / pc.G ^ 2 := by
    calc
      Q ^ 4 = (Q ^ 2) ^ 2 := by ring
      _ = (pc.c ^ 4 * q ^ 2 / pc.G) ^ 2 := by rw [hQ_sq]
      _ = pc.c ^ 8 * q ^ 4 / pc.G ^ 2 := by field_simp [hG.ne']
  have hs_sq : s ^ 2 = m ^ 2 - a ^ 2 - q ^ 2 := by
    dsimp [s]
    unfold knDisc
    exact Real.sq_sqrt (by linarith)
  have hfact_S : (rplus ^ 2 + a ^ 2) ^ 2 - (q ^ 4 + 4 * m ^ 2 * a ^ 2) =
      4 * m * s * (rplus ^ 2 + a ^ 2) := by
    have hr_def : rplus = m + s := rfl
    have hq2 : q ^ 2 = m ^ 2 - a ^ 2 - s ^ 2 := by linarith
    have hq4 : q ^ 4 = (m ^ 2 - a ^ 2 - s ^ 2) ^ 2 := by
      calc
        q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = (m ^ 2 - a ^ 2 - s ^ 2) ^ 2 := by rw [hq2]
    rw [hr_def, hq4]
    ring
  have hrplus_id : rplus ^ 2 + a ^ 2 + q ^ 2 = 2 * m * rplus := by
    linarith [outerHorizon_sq_add_spin_sq_eq pc hsub]
  have h16αS₀ : 16 * pc.G ^ 2 * α * S₀ = 4 * pc.c ^ 4 * (rplus ^ 2 + a ^ 2) := by
    have h1 : 16 * pc.G ^ 2 * α * S₀ = 16 * pc.G ^ 2 * (α * S₀) := by ring
    rw [h1, hαS₀]
    field_simp [hG.ne']
    ring
  have hcoeff_S :
      1 / (2 * M) * (α - (Q ^ 4 + 4 * pc.c ^ 2 * J₀ ^ 2) / (16 * pc.G ^ 2 * α * S₀ ^ 2)) *
          pc.c ^ 2 = knTemp pc M a q := by
    have hratio : (Q ^ 4 + 4 * pc.c ^ 2 * J₀ ^ 2) / (16 * pc.G ^ 2 * α * S₀ ^ 2) =
        α * (q ^ 4 + 4 * m ^ 2 * a ^ 2) / (rplus ^ 2 + a ^ 2) ^ 2 := by
      have h1 : 16 * pc.G ^ 2 * α * S₀ ^ 2 = 16 * pc.G ^ 2 * (α * S₀) ^ 2 / α := by
        field_simp [hα_pos.ne']
      rw [h1, hαS₀, hQ_4]
      dsimp [J₀, m]
      unfold angMom gravRadius
      field_simp [hG.ne', hc.ne', hα_pos.ne', hr2a2]
      ring
    rw [hratio]
    have hdiff : α - α * (q ^ 4 + 4 * m ^ 2 * a ^ 2) / (rplus ^ 2 + a ^ 2) ^ 2 =
        α * ((rplus ^ 2 + a ^ 2) ^ 2 - (q ^ 4 + 4 * m ^ 2 * a ^ 2)) /
          (rplus ^ 2 + a ^ 2) ^ 2 := by
      field_simp [hr2a2]
    rw [hdiff, hfact_S]
    unfold knTemp surfaceGravity
    rw [outerHorizon_sub_innerHorizon]
    change 1 / (2 * M) * (α * (4 * m * s * (rplus ^ 2 + a ^ 2)) / (rplus ^ 2 + a ^ 2) ^ 2) *
        pc.c ^ 2 =
      pc.ħ * (pc.c ^ 2 * (2 * s) / (2 * (rplus ^ 2 + a ^ 2))) / (2 * Real.pi * pc.c * pc.kB)
    dsimp [α, m]
    unfold gravRadius
    field_simp [hG.ne', hc.ne', hħ.ne', hkB.ne', hpi.ne', hM.ne', hr2a2]
  have hcoeff_J :
      1 / (2 * M) * ((4 * pc.c ^ 2 * (2 * J₀)) / (16 * pc.G ^ 2 * α * S₀)) * pc.c ^ 2 =
        horizonOmega pc M a q := by
    rw [h16αS₀]
    unfold horizonOmega
    change 1 / (2 * M) *
        ((4 * pc.c ^ 2 * (2 * J₀)) / (4 * pc.c ^ 4 * (rplus ^ 2 + a ^ 2))) *
        pc.c ^ 2 = a * pc.c / (rplus ^ 2 + a ^ 2)
    dsimp [J₀]
    unfold angMom
    field_simp [hc.ne', hM.ne', hr2a2]
  have hcoeff_Q :
      1 / (2 * M) * (2 * Q / (2 * pc.G) + 4 * Q ^ 3 / (16 * pc.G ^ 2 * α * S₀)) * pc.c ^ 2 =
        horizonPhi pc M a q Q := by
    rw [h16αS₀]
    have hQ3 : Q ^ 3 = Q * (pc.c ^ 4 * q ^ 2 / pc.G) := by
      calc
        Q ^ 3 = Q * Q ^ 2 := by ring
        _ = Q * (pc.c ^ 4 * q ^ 2 / pc.G) := by rw [hQ_sq]
    rw [hQ3]
    have hcomb : 2 * Q / (2 * pc.G) +
        4 * (Q * (pc.c ^ 4 * q ^ 2 / pc.G)) /
          (4 * pc.c ^ 4 * (rplus ^ 2 + a ^ 2)) =
        Q * (rplus ^ 2 + a ^ 2 + q ^ 2) / (pc.G * (rplus ^ 2 + a ^ 2)) := by
      field_simp [hG.ne', hc.ne', hr2a2]
    rw [hcomb, hrplus_id]
    unfold horizonPhi
    change 1 / (2 * M) * (Q * (2 * m * rplus) / (pc.G * (rplus ^ 2 + a ^ 2))) * pc.c ^ 2 =
      Q * rplus / (rplus ^ 2 + a ^ 2)
    dsimp [m]
    unfold gravRadius
    field_simp [hG.ne', hc.ne', hM.ne', hr2a2]
  have hlin :
      1 / (2 * M) *
          (α * dS + 2 * Q * dQ / (2 * pc.G) +
            (((4 * Q ^ 3 * dQ + 4 * pc.c ^ 2 * (2 * J₀ * dJ)) / (16 * pc.G ^ 2 * α)) * S₀⁻¹ +
              ((Q ^ 4 + 4 * pc.c ^ 2 * J₀ ^ 2) / (16 * pc.G ^ 2 * α)) * (-dS / S₀ ^ 2))) *
          pc.c ^ 2 =
        knTemp pc M a q * dS + horizonOmega pc M a q * dJ + horizonPhi pc M a q Q * dQ := by
    rw [← hcoeff_S, ← hcoeff_J, ← hcoeff_Q]
    field_simp [hM.ne', hG.ne', hα_pos.ne', hS₀_pos.ne']
    ring
  rw [hlin] at hd_E
  exact hd_E.congr_of_eventuallyEq hev_eq

/-- (KN3, Partial-Derivative First Law in `S`) Holding `(J₀, Q)` fixed,
    `∂E / ∂S |_{(S₀, J₀, Q)} = T_H` (Bardeen, Carter & Hawking 1973; Hawking 1975). -/
theorem first_law_hasDerivAt_S (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 ≤ (gravRadius pc M) ^ 2) :
    HasDerivAt (fun S : ℝ => knEnergy pc S (angMom pc M a) Q)
      (knTemp pc M a (chargeLength pc Q))
      (knEntropy pc M a (chargeLength pc Q)) := by
  set S₀ := knEntropy pc M a (chargeLength pc Q)
  set J₀ := angMom pc M a
  have hd := first_law_hasDerivAt_curve pc hM hsub
    (S := fun S => S) (J := fun _ => J₀) (Qf := fun _ => Q) (t₀ := S₀)
    rfl rfl rfl (hasDerivAt_id S₀) (hasDerivAt_const S₀ J₀) (hasDerivAt_const S₀ Q)
  simpa using hd

/-- (KN3, Partial-Derivative First Law in `J`) Holding `(S₀, Q)` fixed,
    `∂E / ∂J |_{(S₀, J₀, Q)} = Ω_H` (Bardeen, Carter & Hawking 1973; Smarr 1973). -/
theorem first_law_hasDerivAt_J (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 ≤ (gravRadius pc M) ^ 2) :
    HasDerivAt (fun J : ℝ => knEnergy pc (knEntropy pc M a (chargeLength pc Q)) J Q)
      (horizonOmega pc M a (chargeLength pc Q))
      (angMom pc M a) := by
  set S₀ := knEntropy pc M a (chargeLength pc Q)
  set J₀ := angMom pc M a
  have hd := first_law_hasDerivAt_curve pc hM hsub
    (S := fun _ => S₀) (J := fun J => J) (Qf := fun _ => Q) (t₀ := J₀)
    rfl rfl rfl (hasDerivAt_const J₀ S₀) (hasDerivAt_id J₀) (hasDerivAt_const J₀ Q)
  simpa using hd

/-- (KN3, Partial-Derivative First Law in `Q`) Holding `(S₀, J₀)` fixed,
    `∂E / ∂Q' |_{(S₀, J₀, Q)} = Φ_H` for positive, negative, and zero charge `Q`
    (Christodoulou & Ruffini 1971; Smarr 1973). -/
theorem first_law_hasDerivAt_Q (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 ≤ (gravRadius pc M) ^ 2) :
    HasDerivAt (fun Q' : ℝ =>
        knEnergy pc (knEntropy pc M a (chargeLength pc Q)) (angMom pc M a) Q')
      (horizonPhi pc M a (chargeLength pc Q) Q) Q := by
  set S₀ := knEntropy pc M a (chargeLength pc Q)
  set J₀ := angMom pc M a
  have hd := first_law_hasDerivAt_curve pc hM hsub
    (S := fun _ => S₀) (J := fun _ => J₀) (Qf := fun Q' => Q') (t₀ := Q)
    rfl rfl rfl (hasDerivAt_const Q S₀) (hasDerivAt_const Q J₀) (hasDerivAt_id Q)
  simpa using hd

/-! #### Work-Adjusted Landauer Saturation and Capacity Cap -/

/-- Christodoulou–Ruffini energy expressed as a function of binary horizon record capacity
    `N = S / (k_B ln 2)` at angular momentum `J` and electric charge `Q`. -/
noncomputable def knEnergyOfBits (pc : BlackHole.PhysicalConstants) (J Q N : ℝ) : ℝ :=
  knEnergy pc (N * (pc.kB * Real.log 2)) J Q

/-- The Hawking thermal bath of a strictly subextremal Kerr–Newman black hole (`a² + q² < m²`,
    `M > 0`), where `T_H > 0` (`Landauer.ThermalBath`). -/
noncomputable def knHawkingBath (pc : BlackHole.PhysicalConstants) (M a q : ℝ)
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 < (gravRadius pc M) ^ 2) :
    Landauer.ThermalBath where
  k := pc.kB
  T := knTemp pc M a q
  hk := pc.hkB
  hT := knTemp_pos pc hM hsub

theorem knHawkingBath_kT (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + q ^ 2 < (gravRadius pc M) ^ 2) :
    (knHawkingBath pc M a q hM hsub).kT = pc.kB * knTemp pc M a q :=
  rfl

/-- (KN3) Work-adjusted differential Landauer identity along any differentiable curve
    `t ↦ (N(t), J(t), Qf(t))` through a Kerr–Newman state:
    `dE/dt = (k_B T_H ln 2) dN/dt + Ω_H dJ/dt + Φ_H dQ/dt`. -/
theorem kn_work_adjusted_landauer_deriv (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 ≤ (gravRadius pc M) ^ 2)
    {N J Qf : ℝ → ℝ} {dN dJ dQ t₀ : ℝ}
    (hN₀ : N t₀ = knBits pc M a (chargeLength pc Q))
    (hJ₀ : J t₀ = angMom pc M a)
    (hQ₀ : Qf t₀ = Q)
    (hN : HasDerivAt N dN t₀)
    (hJ : HasDerivAt J dJ t₀)
    (hQf : HasDerivAt Qf dQ t₀) :
    HasDerivAt (fun t : ℝ => knEnergyOfBits pc (J t) (Qf t) (N t))
      ((pc.kB * knTemp pc M a (chargeLength pc Q) * Real.log 2) * dN +
        horizonOmega pc M a (chargeLength pc Q) * dJ +
        horizonPhi pc M a (chargeLength pc Q) Q * dQ) t₀ := by
  have hklog : pc.kB * Real.log 2 ≠ 0 := (mul_pos pc.hkB (Real.log_pos one_lt_two)).ne'
  have hS₀ : N t₀ * (pc.kB * Real.log 2) = knEntropy pc M a (chargeLength pc Q) := by
    rw [hN₀]
    unfold knBits
    exact div_mul_cancel₀ _ hklog
  have hS : HasDerivAt (fun t : ℝ => N t * (pc.kB * Real.log 2))
      (dN * (pc.kB * Real.log 2)) t₀ := hN.mul_const (pc.kB * Real.log 2)
  have hd := first_law_hasDerivAt_curve pc hM hsub
    (S := fun t => N t * (pc.kB * Real.log 2)) (J := J) (Qf := Qf) (t₀ := t₀)
    hS₀ hJ₀ hQ₀ hS hJ hQf
  unfold knEnergyOfBits
  convert hd using 1
  ring

/-- Exact `HasDerivAt` of `knEnergyOfBits` with respect to bit count `N` at fixed `(J₀, Q)`:
    `∂E / ∂N |_{(J₀, Q)} = k_B T_H ln 2`. -/
theorem hasDerivAt_knEnergyOfBits (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 ≤ (gravRadius pc M) ^ 2) :
    HasDerivAt (knEnergyOfBits pc (angMom pc M a) Q)
      (pc.kB * knTemp pc M a (chargeLength pc Q) * Real.log 2)
      (knBits pc M a (chargeLength pc Q)) := by
  set N₀ := knBits pc M a (chargeLength pc Q)
  set J₀ := angMom pc M a
  have hd := kn_work_adjusted_landauer_deriv pc hM hsub
    (N := fun N => N) (J := fun _ => J₀) (Qf := fun _ => Q) (t₀ := N₀)
    rfl rfl rfl (hasDerivAt_id N₀) (hasDerivAt_const N₀ J₀) (hasDerivAt_const N₀ Q)
  simpa using hd

/-- Single-bit erasure process coupled to the Kerr–Newman Hawking bath at fixed `(J₀, Q)`
    (equivalently after subtracting rotational and electrostatic work `Ω_H dJ + Φ_H dQ`),
    delivering heat `Q_heat = ∂E/∂N|_{J,Q} = k_B T_H ln 2` (Landauer 1961; Hawking 1975). -/
noncomputable def knBitErasure (pc : BlackHole.PhysicalConstants) (M a Q : ℝ)
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 < (gravRadius pc M) ^ 2) (b₀ : Bool) :
    Landauer.ThermodynamicProcess (Ω := Bool)
      (knHawkingBath pc M a (chargeLength pc Q) hM hsub) where
  initial := Landauer.ProbDist.uniformBit
  final := Landauer.ProbDist.pointMass b₀
  heat := deriv (knEnergyOfBits pc (angMom pc M a) Q) (knBits pc M a (chargeLength pc Q))
  second_law := by
    rw [(hasDerivAt_knEnergyOfBits pc hM hsub.le).deriv]
    rw [Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
    dsimp only [Landauer.ThermalBath.entropyChange, knHawkingBath]
    have hT : knTemp pc M a (chargeLength pc Q) ≠ 0 := (knTemp_pos pc hM hsub).ne'
    have hz : (0 : ℝ) - pc.kB * Real.log 2 +
        (pc.kB * knTemp pc M a (chargeLength pc Q) * Real.log 2) /
          knTemp pc M a (chargeLength pc Q) = 0 := by
      field_simp [hT]
      ring
    linarith

/-- (KN3, main equilibrium bit-energy theorem) **Along the subextremal Kerr–Newman equilibrium
    family at fixed `(J, Q)`, `∂E/∂N_BH|_{J,Q} = k_B T_H ln 2`:**
    For any strictly subextremal Kerr–Newman black hole (`M > 0`, `a² + q² < m²`) with signed
    charge `Q ∈ ℝ` (`q = chargeLength pc Q`):
    1. Holding `(J₀, Q)` fixed (subtracting mechanical/electrostatic work `Ω_H dJ + Φ_H dQ`),
       `HasDerivAt (knEnergyOfBits pc (angMom pc M a) Q) (k_B T_H ln 2) (knBits pc M a q)`.
    2. For every reset state `b₀ : Bool`, `knBitErasure pc M a Q hM hsub b₀` realises an ideal
       one-bit erasure at `T_H` (`Landauer.landauer_bit_erasure` with equality and zero excess
       entropy `ΔS_sys + ΔS_bath = 0`; free evaporation into cold space is strictly irreversible,
       as proved in Section 4). -/
theorem kn_evaporation_at_landauer_bound (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 < (gravRadius pc M) ^ 2) :
    let q := chargeLength pc Q
    let bath := knHawkingBath pc M a q hM hsub
    HasDerivAt (knEnergyOfBits pc (angMom pc M a) Q)
      (bath.kT * Real.log 2) (knBits pc M a q) ∧
    deriv (knEnergyOfBits pc (angMom pc M a) Q) (knBits pc M a q) = bath.kT * Real.log 2 ∧
    ∀ b₀ : Bool,
      let proc := knBitErasure pc M a Q hM hsub b₀
      bath.kT * Real.log 2 ≤ proc.heat ∧
      proc.heat = bath.kT * Real.log 2 ∧
      Landauer.gibbsEntropy bath.k proc.final -
        Landauer.gibbsEntropy bath.k proc.initial +
        bath.entropyChange proc.heat = 0 := by
  set q := chargeLength pc Q
  set bath := knHawkingBath pc M a q hM hsub
  have hd : HasDerivAt (knEnergyOfBits pc (angMom pc M a) Q)
      (bath.kT * Real.log 2) (knBits pc M a q) :=
    hasDerivAt_knEnergyOfBits pc hM hsub.le
  have hderiv : deriv (knEnergyOfBits pc (angMom pc M a) Q) (knBits pc M a q) =
      bath.kT * Real.log 2 := hd.deriv
  refine ⟨hd, hderiv, fun b₀ => ?_⟩
  refine ⟨Landauer.landauer_bit_erasure (knBitErasure pc M a Q hM hsub b₀) b₀ rfl rfl,
    hderiv, ?_⟩
  change Landauer.gibbsEntropy bath.k (Landauer.ProbDist.pointMass b₀) -
      Landauer.gibbsEntropy bath.k Landauer.ProbDist.uniformBit +
      bath.entropyChange (deriv (knEnergyOfBits pc (angMom pc M a) Q) (knBits pc M a q)) = 0
  rw [hderiv, Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
  unfold Landauer.ThermalBath.entropyChange Landauer.ThermalBath.kT
  have hT : bath.T ≠ 0 := bath.hT.ne'
  field_simp [hT]
  ring

/-- (KN3, Work-Adjusted Kerr–Newman Registration Capacity Cap)
    For any `Registration.Registrar` operating at the Kerr–Newman Hawking scale
    `reg.kT = k_B T_H` (`a² + q² < m²`, `M > 0`), any record `R` whose heat budget stays within
    the Smarr thermal share `(M c² - 2 Ω_H J - Φ_H Q) / 2` satisfies `|R| ≤ knBits pc M a q`. -/
theorem kn_horizon_capacity_cap {Cell : Type*} (pc : BlackHole.PhysicalConstants) {M a Q : ℝ}
    (hM : 0 < M) (hsub : a ^ 2 + (chargeLength pc Q) ^ 2 < (gravRadius pc M) ^ 2)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * knTemp pc M a (chargeLength pc Q))
    (R : Registration.Record Cell) :
    let q := chargeLength pc Q
    let thermalShare :=
      (BlackHole.massEnergy pc M - 2 * horizonOmega pc M a q * (M * a * pc.c) -
        horizonPhi pc M a q Q * Q) / 2
    (knBits pc M a q < (R.card : ℝ) →
      knEntropy pc M a q < (R.card : ℝ) * (pc.kB * Real.log 2) ∧
      thermalShare < reg.recordHeat R) ∧
    (reg.recordHeat R ≤ thermalShare → (R.card : ℝ) ≤ knBits pc M a q) := by
  set q := chargeLength pc Q
  set thermalShare :=
    (BlackHole.massEnergy pc M - 2 * horizonOmega pc M a q * (M * a * pc.c) -
      horizonPhi pc M a q Q * Q) / 2
  have hklog : 0 < pc.kB * Real.log 2 := mul_pos pc.hkB (Real.log_pos one_lt_two)
  have hT : 0 < knTemp pc M a q := knTemp_pos pc hM hsub
  have hsmarr : knTemp pc M a q * knEntropy pc M a q = thermalShare := by
    dsimp [thermalShare]
    linarith [smarr_kerr_newman pc hM hsub.le]
  have hlandauer : (R.card : ℝ) * (pc.kB * knTemp pc M a q * Real.log 2) ≤ reg.recordHeat R := by
    simpa [hTemp] using reg.recordHeat_ge_card_mul_landauer R
  have hcap_imp :
      knBits pc M a q < (R.card : ℝ) →
        knEntropy pc M a q < (R.card : ℝ) * (pc.kB * Real.log 2) ∧
        thermalShare < reg.recordHeat R := by
    intro hgt
    have hent : knEntropy pc M a q < (R.card : ℝ) * (pc.kB * Real.log 2) := by
      unfold knBits at hgt
      exact (div_lt_iff₀ hklog).mp hgt
    have hheat : thermalShare < reg.recordHeat R := by
      have hmul : knTemp pc M a q * knEntropy pc M a q <
          knTemp pc M a q * ((R.card : ℝ) * (pc.kB * Real.log 2)) :=
        mul_lt_mul_of_pos_left hent hT
      have heq : knTemp pc M a q * ((R.card : ℝ) * (pc.kB * Real.log 2)) =
          (R.card : ℝ) * (pc.kB * knTemp pc M a q * Real.log 2) := by ring
      linarith
    exact ⟨hent, hheat⟩
  refine ⟨hcap_imp, fun hbudget => ?_⟩
  by_contra hnot
  push Not at hnot
  have hlt := (hcap_imp hnot).2
  dsimp [thermalShare] at hlt
  linarith

/-! ### Section 4 (KN4): Extremal Zero-Temperature Limit and Irreversible Greybody Evaporation -/

/-- (KN4) At extremality `a² + q² = m²`, both horizons coincide (`r_+ = r_- = m`), surface
    gravity vanishes (`κ = 0`), Hawking temperature vanishes (`T_H = 0`), and the quasistatic
    Landauer heat per bit vanishes (`k_B T_H ln 2 = 0`) (Bardeen, Carter & Hawking 1973). -/
theorem extremal_knTemp_eq_zero (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hext : a ^ 2 + q ^ 2 = (gravRadius pc M) ^ 2) :
    outerHorizon pc M a q = gravRadius pc M ∧
    innerHorizon pc M a q = gravRadius pc M ∧
    surfaceGravity pc M a q = 0 ∧
    knTemp pc M a q = 0 ∧
    pc.kB * knTemp pc M a q * Real.log 2 = 0 := by
  have hdisc : knDisc pc M a q = 0 := by
    unfold knDisc
    linarith
  have hrp : outerHorizon pc M a q = gravRadius pc M := by
    unfold outerHorizon
    rw [hdisc, Real.sqrt_zero, add_zero]
  have hrm : innerHorizon pc M a q = gravRadius pc M := by
    unfold innerHorizon
    rw [hdisc, Real.sqrt_zero, sub_zero]
  have hκ : surfaceGravity pc M a q = 0 := by
    unfold surfaceGravity
    rw [hrp, hrm, sub_self, mul_zero, zero_div]
  have hT : knTemp pc M a q = 0 := by
    unfold knTemp
    rw [hκ, mul_zero, zero_div]
  refine ⟨hrp, hrm, hκ, hT, ?_⟩
  rw [hT]
  ring

/-- (KN4) As any family of parameters `(a'(x), q'(x))` approaches the extremal surface
    `a'(x)² + q'(x)² → m²` (in particular from the subextremal interior `a'² + q'² < m²`), both
    the Hawking temperature `knTemp` and the Landauer bit heat `k_B T_H ln 2` tend to `0`. -/
theorem knTemp_tendsto_zero_extremal {α : Type*} {l : Filter α}
    (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (a' q' : α → ℝ)
    (hext : Tendsto (fun x : α => (a' x) ^ 2 + (q' x) ^ 2) l (𝓝 ((gravRadius pc M) ^ 2))) :
    Tendsto (fun x : α => knTemp pc M (a' x) (q' x)) l (𝓝 0) ∧
    Tendsto (fun x : α => pc.kB * knTemp pc M (a' x) (q' x) * Real.log 2) l (𝓝 0) := by
  set m := gravRadius pc M
  have hm : 0 < m := gravRadius_pos pc hM
  have hc := pc.hc; have hħ := pc.hħ; have hkB := pc.hkB; have hpi := Real.pi_pos
  have hdisc_tendsto :
      Tendsto (fun x : α => knDisc pc M (a' x) (q' x)) l (𝓝 0) := by
    have h1 : Tendsto (fun x : α => m ^ 2 - ((a' x) ^ 2 + (q' x) ^ 2)) l (𝓝 (m ^ 2 - m ^ 2)) :=
      tendsto_const_nhds.sub hext
    simpa [knDisc, m, sub_sub] using h1
  have hsqrt_tendsto :
      Tendsto (fun x : α => Real.sqrt (knDisc pc M (a' x) (q' x))) l (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hdisc_tendsto
    rwa [Real.sqrt_zero] at h
  set C := pc.ħ * pc.c / (2 * Real.pi * pc.kB * m ^ 2)
  have hupper_tendsto :
      Tendsto (fun x : α => C * Real.sqrt (knDisc pc M (a' x) (q' x))) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hsqrt_tendsto
  have hT_le : ∀ x : α,
      knTemp pc M (a' x) (q' x) ≤ C * Real.sqrt (knDisc pc M (a' x) (q' x)) := by
    intro x
    set s := Real.sqrt (knDisc pc M (a' x) (q' x))
    set rplus := outerHorizon pc M (a' x) (q' x)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hm_le_r : m ≤ rplus := outerHorizon_ge_gravRadius pc M (a' x) (q' x)
    have hm2_le : m ^ 2 ≤ rplus ^ 2 + (a' x) ^ 2 := by
      have h1 : m ^ 2 ≤ rplus ^ 2 := pow_le_pow_left₀ hm.le hm_le_r 2
      linarith [sq_nonneg (a' x)]
    have hr2a2_pos : 0 < rplus ^ 2 + (a' x) ^ 2 :=
      outerHorizon_sq_add_spin_sq_pos pc hM (a' x) (q' x)
    have hinv_le : 1 / (rplus ^ 2 + (a' x) ^ 2) ≤ 1 / m ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hm) hm2_le
    have hrew : knTemp pc M (a' x) (q' x) =
        (pc.ħ * pc.c * s / (2 * Real.pi * pc.kB)) * (1 / (rplus ^ 2 + (a' x) ^ 2)) := by
      unfold knTemp surfaceGravity
      rw [outerHorizon_sub_innerHorizon]
      change pc.ħ * (pc.c ^ 2 * (2 * s) / (2 * (rplus ^ 2 + (a' x) ^ 2))) /
          (2 * Real.pi * pc.c * pc.kB) =
        (pc.ħ * pc.c * s / (2 * Real.pi * pc.kB)) * (1 / (rplus ^ 2 + (a' x) ^ 2))
      field_simp [hc.ne', hpi.ne', hkB.ne', hr2a2_pos.ne']
    have hrhs : C * s = (pc.ħ * pc.c * s / (2 * Real.pi * pc.kB)) * (1 / m ^ 2) := by
      dsimp [C]
      field_simp [hpi.ne', hkB.ne', hm.ne']
    rw [hrew, hrhs]
    exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hT_tendsto : Tendsto (fun x : α => knTemp pc M (a' x) (q' x)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
      (fun x => knTemp_nonneg pc M (a' x) (q' x)) hT_le
  refine ⟨hT_tendsto, ?_⟩
  have hbit : Tendsto (fun x : α => pc.kB * knTemp pc M (a' x) (q' x) * Real.log 2) l
      (𝓝 (pc.kB * 0 * Real.log 2)) :=
    (tendsto_const_nhds.mul hT_tendsto).mul tendsto_const_nhds
  simpa using hbit

/-- (KN4) Despite having zero Hawking temperature (`T_H = 0`) and zero Landauer erasure heat
    per bit (`k_B T_H ln 2 = 0`), an extremal Kerr–Newman black hole (`M > 0`, `a² + q² = m²`)
    retains strictly positive horizon area `A = 4 π (m² + a²) > 0`, Bekenstein–Hawking entropy
    `S > 0`, and binary code capacity `N_BH > 0`! -/
theorem extremal_knBits_pos (pc : BlackHole.PhysicalConstants) {M a q : ℝ}
    (hM : 0 < M) (hext : a ^ 2 + q ^ 2 = (gravRadius pc M) ^ 2) :
    knArea pc M a q = 4 * Real.pi * ((gravRadius pc M) ^ 2 + a ^ 2) ∧
    0 < knArea pc M a q ∧
    0 < knEntropy pc M a q ∧
    0 < knBits pc M a q := by
  have hrp : outerHorizon pc M a q = gravRadius pc M :=
    (extremal_knTemp_eq_zero pc hext).1
  refine ⟨?_, knArea_pos pc hM a q, knEntropy_pos pc hM a q, knBits_pos pc hM a q⟩
  unfold knArea
  rw [hrp]

/-- Exact antiderivative identity for the extremal near-horizon throat integrand `m² / (u - m)²`
    for `m < r ≤ r₀`: `∫ u in r..r₀, m² / (u - m)² = m² / (r - m) - m² / (r₀ - m)`. -/
theorem extremal_throat_lower_integral_eq {m r r₀ : ℝ} (hr : m < r) (hrr₀ : r ≤ r₀) :
    ∫ u in r..r₀, m ^ 2 / (u - m) ^ 2 = m ^ 2 / (r - m) - m ^ 2 / (r₀ - m) := by
  have hcont : ContinuousOn (fun u : ℝ => m ^ 2 / (u - m) ^ 2) (Icc r r₀) := by
    refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) ?_
    intro u hu
    exact pow_ne_zero 2 (sub_pos.mpr (hr.trans_le hu.1)).ne'
  have hint : IntervalIntegrable (fun u : ℝ => m ^ 2 / (u - m) ^ 2) volume r r₀ :=
    hcont.intervalIntegrable_of_Icc hrr₀
  have hderiv : ∀ u ∈ uIcc r r₀,
      HasDerivAt (fun x : ℝ => -(m ^ 2) * (x - m)⁻¹) (m ^ 2 / (u - m) ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hrr₀] at hu
    have hsub_pos : 0 < u - m := sub_pos.mpr (hr.trans_le hu.1)
    have h1 : HasDerivAt (fun x : ℝ => x - m) 1 u := (hasDerivAt_id u).sub_const m
    have h2 : HasDerivAt (fun x : ℝ => (x - m)⁻¹) (-1 / (u - m) ^ 2) u :=
      h1.inv hsub_pos.ne'
    have h3 := h2.const_mul (-(m ^ 2))
    convert h3 using 1
    field_simp [hsub_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- (KN4) Power-law `(r - m)⁻¹` divergence of the extremal Kerr–Newman tortoise integral
    `∫_r^{r₀} (u² + a²) / (u - m)² du → +∞` as `r → m⁺` (`m = gravRadius pc M`, `M > 0`),
    reflecting the infinite proper spatial throat of an extremal horizon (Carter 1973). -/
theorem extremal_tortoise_tendsto_atTop (pc : BlackHole.PhysicalConstants) {M a r₀ : ℝ}
    (hM : 0 < M) (hr₀ : gravRadius pc M < r₀) :
    Tendsto (fun r : ℝ => ∫ u in r..r₀, (u ^ 2 + a ^ 2) / (u - gravRadius pc M) ^ 2)
      (𝓝[>] (gravRadius pc M)) atTop := by
  set m := gravRadius pc M
  have hm : 0 < m := gravRadius_pos pc hM
  have hdiff_tendsto : Tendsto (fun r : ℝ => r - m) (𝓝[>] m) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun r : ℝ => r - m) (𝓝[>] m) (𝓝 (m - m)) :=
        tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.sub continuous_const).tendsto m)
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr (mem_Ioi.mp hr)
  have hinv_tendsto : Tendsto (fun r : ℝ => m ^ 2 / (r - m)) (𝓝[>] m) atTop := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop (sq_pos_of_pos hm) (tendsto_inv_nhdsGT_zero.comp hdiff_tendsto)
  have hbase_formula :
      Tendsto (fun r : ℝ => m ^ 2 / (r - m) - m ^ 2 / (r₀ - m)) (𝓝[>] m) atTop := by
    simpa [sub_eq_add_neg] using hinv_tendsto.atTop_add (tendsto_const_nhds (x := -(m ^ 2 / (r₀ - m))))
  have hev : ∀ᶠ r in 𝓝[>] m, r < r₀ :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (gt_mem_nhds hr₀)
  have hbase : Tendsto (fun r : ℝ => ∫ u in r..r₀, m ^ 2 / (u - m) ^ 2) (𝓝[>] m) atTop := by
    refine hbase_formula.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev] with r hr hlt
    exact (extremal_throat_lower_integral_eq hr hlt.le).symm
  refine tendsto_atTop_mono' (𝓝[>] m) ?_ hbase
  filter_upwards [self_mem_nhdsWithin, hev] with r hr hlt
  have hcont_left : ContinuousOn (fun u : ℝ => m ^ 2 / (u - m) ^ 2) (Icc r r₀) := by
    refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) ?_
    intro u hu
    exact pow_ne_zero 2 (sub_pos.mpr (hr.trans_le hu.1)).ne'
  have hcont_right : ContinuousOn (fun u : ℝ => (u ^ 2 + a ^ 2) / (u - m) ^ 2) (Icc r r₀) := by
    refine ((continuousOn_id.pow 2).add continuousOn_const).div
      ((continuousOn_id.sub continuousOn_const).pow 2) ?_
    intro u hu
    exact pow_ne_zero 2 (sub_pos.mpr (hr.trans_le hu.1)).ne'
  refine intervalIntegral.integral_mono_on hlt.le
    (hcont_left.intervalIntegrable_of_Icc hlt.le)
    (hcont_right.intervalIntegrable_of_Icc hlt.le) ?_
  intro u hu
  have hm_lt_u : m < u := hr.trans_le hu.1
  have hnum_le : m ^ 2 ≤ u ^ 2 + a ^ 2 := by
    have h1 : m ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hm.le hm_lt_u.le 2
    linarith [sq_nonneg a]
  exact div_le_div_of_nonneg_right hnum_le (sq_nonneg (u - m))

/-! #### Irreversible Evaporation into Cold Baths and Greybody Radiation -/

/-- Single-bit horizon erasure delivering the Hawking bit energy `δE = k_B T_H ln 2` into a
    colder exterior thermal bath `envBath` (`envBath.k = k_B`, `0 < envBath.T ≤ T_H`)
    (Hawking 1975; Clausius 1865; Landauer 1961). -/
noncomputable def coldBathBitErasure (envBath : Landauer.ThermalBath) (TH : ℝ)
    (hT : envBath.T ≤ TH) (b₀ : Bool) :
    Landauer.ThermodynamicProcess (Ω := Bool) envBath where
  initial := Landauer.ProbDist.uniformBit
  final := Landauer.ProbDist.pointMass b₀
  heat := envBath.k * TH * Real.log 2
  second_law := by
    rw [Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
    unfold Landauer.ThermalBath.entropyChange
    have hk := envBath.hk
    have hTe := envBath.hT
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hratio : 1 ≤ TH / envBath.T := (one_le_div hTe).mpr hT
    have hrew : (0 : ℝ) - envBath.k * Real.log 2 +
        (envBath.k * TH * Real.log 2) / envBath.T =
        envBath.k * Real.log 2 * (TH / envBath.T - 1) := by
      field_simp [hTe.ne']
      ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg hk.le hlog.le) (sub_nonneg.mpr hratio)

/-- (KN4, Cold-Bath Irreversibility) When horizon energy `δE = k_B T_H ln 2` per erased bit is
    absorbed by a colder exterior `Landauer.ThermalBath` (`0 < T_env < T_H`), total Clausius
    entropy production equals `k_B ln 2 (T_H / T_env - 1) > 0` strictly (Hawking 1975;
    Bekenstein 1974; Landauer 1961). -/
theorem cold_bath_erasure_strictly_irreversible (envBath : Landauer.ThermalBath) {TH : ℝ}
    (hT_lt : envBath.T < TH) (b₀ : Bool) :
    let proc := coldBathBitErasure envBath TH hT_lt.le b₀
    let ΔS_tot := Landauer.gibbsEntropy envBath.k proc.final -
      Landauer.gibbsEntropy envBath.k proc.initial +
      envBath.entropyChange proc.heat
    envBath.kT * Real.log 2 < proc.heat ∧
    ΔS_tot = envBath.k * Real.log 2 * (TH / envBath.T - 1) ∧
    0 < ΔS_tot := by
  set proc := coldBathBitErasure envBath TH hT_lt.le b₀
  have hk := envBath.hk
  have hTe := envBath.hT
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hheat_gt : envBath.kT * Real.log 2 < proc.heat := by
    change (envBath.k * envBath.T) * Real.log 2 < envBath.k * TH * Real.log 2
    have h1 : envBath.k * envBath.T < envBath.k * TH := mul_lt_mul_of_pos_left hT_lt hk
    exact mul_lt_mul_of_pos_right h1 hlog
  have hΔS_eq : Landauer.gibbsEntropy envBath.k proc.final -
      Landauer.gibbsEntropy envBath.k proc.initial +
      envBath.entropyChange proc.heat =
      envBath.k * Real.log 2 * (TH / envBath.T - 1) := by
    change Landauer.gibbsEntropy envBath.k (Landauer.ProbDist.pointMass b₀) -
        Landauer.gibbsEntropy envBath.k Landauer.ProbDist.uniformBit +
        envBath.entropyChange (envBath.k * TH * Real.log 2) =
      envBath.k * Real.log 2 * (TH / envBath.T - 1)
    rw [Landauer.gibbsEntropy_pointMass, Landauer.gibbsEntropy_uniformBit]
    unfold Landauer.ThermalBath.entropyChange
    field_simp [hTe.ne']
    ring
  have hratio_gt : 1 < TH / envBath.T := (one_lt_div hTe).mpr hT_lt
  have hΔS_pos : 0 < envBath.k * Real.log 2 * (TH / envBath.T - 1) :=
    mul_pos (mul_pos hk hlog) (sub_pos.mpr hratio_gt)
  exact ⟨hheat_gt, hΔS_eq, hΔS_eq.symm ▸ hΔS_pos⟩

/-- Free-streaming / greybody Hawking radiation emission channel into empty space: emitted
    quanta disperse irreversibly across the black-hole potential barrier with radiation
    entropy-to-energy ratio `γ = δS_rad / δE > 1 / T_H` (Hawking 1975; Page 1976, Phys. Rev. D
    13:198; Zurek 1982, Phys. Rev. Lett. 49:1683). -/
structure GreybodyEmissionChannel where
  /-- Horizon Hawking temperature `T_H > 0`. -/
  TH : ℝ
  /-- Positivity of the Hawking temperature. -/
  hTH : 0 < TH
  /-- Entropy-to-energy ratio `γ = δS_rad / δE` of outgoing Hawking quanta at infinity. -/
  gamma : ℝ
  /-- Irreversible free-streaming / greybody dispersion hypothesis: outgoing radiation into
      empty space carries strictly more entropy per unit energy than the reversible equilibrium
      ratio `1 / T_H` (Page 1976; Zurek 1982). -/
  super_hawking : 1 / TH < gamma

/-- (KN4, Greybody Irreversibility) For any `GreybodyEmissionChannel` (`γ > 1 / T_H`), emitting
    the horizon bit energy `δE = k_B T_H ln 2` produces outgoing radiation entropy
    `δS_rad = γ δE` strictly exceeding the horizon's `k_B ln 2` entropy loss:
    `δS_rad - k_B ln 2 = (γ T_H - 1) k_B ln 2 > 0` (Bekenstein 1974; Page 1976; Zurek 1982). -/
theorem greybody_evaporation_entropy_pos (pc : BlackHole.PhysicalConstants)
    (ch : GreybodyEmissionChannel) :
    let δE := pc.kB * ch.TH * Real.log 2
    let δS_rad := ch.gamma * δE
    δS_rad - pc.kB * Real.log 2 = (ch.gamma * ch.TH - 1) * (pc.kB * Real.log 2) ∧
    0 < δS_rad - pc.kB * Real.log 2 := by
  have hklog : 0 < pc.kB * Real.log 2 := mul_pos pc.hkB (Real.log_pos one_lt_two)
  have hgt : 1 < ch.gamma * ch.TH := by
    have h := mul_lt_mul_of_pos_right ch.super_hawking ch.hTH
    rw [one_div_mul_cancel ch.hTH.ne'] at h
    exact h
  have hident : ch.gamma * (pc.kB * ch.TH * Real.log 2) - pc.kB * Real.log 2 =
      (ch.gamma * ch.TH - 1) * (pc.kB * Real.log 2) := by ring
  refine ⟨hident, ?_⟩
  rw [hident]
  exact mul_pos (sub_pos.mpr hgt) hklog

/-- Canonical `3 + 1`-dimensional relativistic blackbody (Stefan–Boltzmann) emission channel at
    temperature `T_H > 0`, with `γ = 4 / (3 T_H)` (`s = (4 / 3) u / T_H`, Planck 1901;
    Page 1976; Zurek 1982). -/
noncomputable def blackbodyEmissionChannel (TH : ℝ) (hTH : 0 < TH) : GreybodyEmissionChannel where
  TH := TH
  hTH := hTH
  gamma := 4 / (3 * TH)
  super_hawking := by
    have h3 : (0 : ℝ) < 3 * TH := by positivity
    rw [div_lt_div_iff₀ hTH h3]
    linarith

/-- (KN4, Stefan–Boltzmann `4 / 3` Radiation Entropy Excess) Under ideal `3 + 1`-dimensional
    relativistic blackbody emission (`γ = 4 / (3 T_H)`), each `k_B ln 2` bit of horizon entropy
    lost generates `(4 / 3) k_B ln 2` of radiation entropy, yielding a strictly positive net
    generalised-entropy excess of `(1 / 3) k_B ln 2 > 0` per bit (Page 1976; Zurek 1982). -/
theorem stefan_boltzmann_four_thirds_excess (pc : BlackHole.PhysicalConstants) {TH : ℝ}
    (hTH : 0 < TH) :
    let δE := pc.kB * TH * Real.log 2
    let δS_rad := (4 / (3 * TH)) * δE
    δS_rad = (4 / 3 : ℝ) * (pc.kB * Real.log 2) ∧
    δS_rad - pc.kB * Real.log 2 = (1 / 3 : ℝ) * (pc.kB * Real.log 2) ∧
    0 < δS_rad - pc.kB * Real.log 2 := by
  have hklog : 0 < pc.kB * Real.log 2 := mul_pos pc.hkB (Real.log_pos one_lt_two)
  have hrad : (4 / (3 * TH)) * (pc.kB * TH * Real.log 2) =
      (4 / 3 : ℝ) * (pc.kB * Real.log 2) := by
    field_simp [hTH.ne']
  have hdiff : (4 / (3 * TH)) * (pc.kB * TH * Real.log 2) - pc.kB * Real.log 2 =
      (1 / 3 : ℝ) * (pc.kB * Real.log 2) := by
    rw [hrad]
    ring
  refine ⟨hrad, hdiff, ?_⟩
  rw [hdiff]
  positivity

end Unification.KerrNewman

#print axioms Unification.KerrNewman.gravRadius_pos
#print axioms Unification.KerrNewman.two_mul_gravRadius
#print axioms Unification.KerrNewman.chargeLength_zero
#print axioms Unification.KerrNewman.chargeLength_sq
#print axioms Unification.KerrNewman.charge_sq_of_chargeLength
#print axioms Unification.KerrNewman.outerHorizon_ge_gravRadius
#print axioms Unification.KerrNewman.outerHorizon_pos
#print axioms Unification.KerrNewman.outerHorizon_sq_add_spin_sq_pos
#print axioms Unification.KerrNewman.outerHorizon_sq_add_spin_sq_eq
#print axioms Unification.KerrNewman.outerHorizon_sub_innerHorizon
#print axioms Unification.KerrNewman.knArea_pos
#print axioms Unification.KerrNewman.knEntropy_pos
#print axioms Unification.KerrNewman.knBits_pos
#print axioms Unification.KerrNewman.surfaceGravity_nonneg
#print axioms Unification.KerrNewman.knTemp_nonneg
#print axioms Unification.KerrNewman.surfaceGravity_pos
#print axioms Unification.KerrNewman.knTemp_pos
#print axioms Unification.KerrNewman.outerHorizon_schwarzschild
#print axioms Unification.KerrNewman.innerHorizon_schwarzschild
#print axioms Unification.KerrNewman.knArea_schwarzschild
#print axioms Unification.KerrNewman.knTemp_schwarzschild
#print axioms Unification.KerrNewman.knEntropy_schwarzschild
#print axioms Unification.KerrNewman.knBits_schwarzschild
#print axioms Unification.KerrNewman.outerHorizon_le_ergoRadius
#print axioms Unification.KerrNewman.outerHorizon_lt_ergoRadius
#print axioms Unification.KerrNewman.blStaticFactor_neg_in_ergosphere
#print axioms Unification.KerrNewman.blStaticFactor_pos_outside_ergosphere
#print axioms Unification.KerrNewman.no_static_registrar_in_ergosphere
#print axioms Unification.KerrNewman.blDelta_factored
#print axioms Unification.KerrNewman.blDelta_outerHorizon
#print axioms Unification.KerrNewman.blDelta_pos_of_gt
#print axioms Unification.KerrNewman.blDelta_nonneg_of_ge
#print axioms Unification.KerrNewman.blMetricA_pos
#print axioms Unification.KerrNewman.omegaZAMO_at_outerHorizon
#print axioms Unification.KerrNewman.omegaZAMO_tendsto_horizonOmega
#print axioms Unification.KerrNewman.zamoLapse_schwarzschild
#print axioms Unification.KerrNewman.zamoLapse_nonneg
#print axioms Unification.KerrNewman.zamoLapse_pos
#print axioms Unification.KerrNewman.zamoLapse_at_outerHorizon
#print axioms Unification.KerrNewman.zamoLapse_tendsto_zero_outerHorizon
#print axioms Unification.KerrNewman.ZAMORegistrar.far_rate_bound
#print axioms Unification.KerrNewman.ZAMORegistrar.writes_card_le_of_int_start
#print axioms Unification.KerrNewman.zamo_registration_stops_at_horizon
#print axioms Unification.KerrNewman.irreducibleMass_nonneg
#print axioms Unification.KerrNewman.irreducibleMass_pos
#print axioms Unification.KerrNewman.irreducibleMass_sq
#print axioms Unification.KerrNewman.irreducibleMass_mono
#print axioms Unification.KerrNewman.irreducibleMass_knEntropy
#print axioms Unification.KerrNewman.knEnergy_eq_massEnergy_of_sq
#print axioms Unification.KerrNewman.knEnergy_eq_massEnergy
#print axioms Unification.KerrNewman.knEnergy_zero_spin_charge
#print axioms Unification.KerrNewman.irreducibleEnergy_le_knEnergy
#print axioms Unification.KerrNewman.knEnergy_eq_irreducibleEnergy_iff
#print axioms Unification.KerrNewman.penrose_extractable_work_le
#print axioms Unification.KerrNewman.penrose_extractable_work_eq_iff
#print axioms Unification.KerrNewman.extremal_kerr_irreducible_ratio
#print axioms Unification.KerrNewman.extremal_rn_irreducible_ratio
#print axioms Unification.KerrNewman.smarr_kerr_newman
#print axioms Unification.KerrNewman.knMass_radicand_eq_rat
#print axioms Unification.KerrNewman.first_law_hasDerivAt_curve
#print axioms Unification.KerrNewman.first_law_hasDerivAt_S
#print axioms Unification.KerrNewman.first_law_hasDerivAt_J
#print axioms Unification.KerrNewman.first_law_hasDerivAt_Q
#print axioms Unification.KerrNewman.knHawkingBath_kT
#print axioms Unification.KerrNewman.kn_work_adjusted_landauer_deriv
#print axioms Unification.KerrNewman.hasDerivAt_knEnergyOfBits
#print axioms Unification.KerrNewman.kn_evaporation_at_landauer_bound
#print axioms Unification.KerrNewman.kn_horizon_capacity_cap
#print axioms Unification.KerrNewman.extremal_knTemp_eq_zero
#print axioms Unification.KerrNewman.knTemp_tendsto_zero_extremal
#print axioms Unification.KerrNewman.extremal_knBits_pos
#print axioms Unification.KerrNewman.extremal_throat_lower_integral_eq
#print axioms Unification.KerrNewman.extremal_tortoise_tendsto_atTop
#print axioms Unification.KerrNewman.cold_bath_erasure_strictly_irreversible
#print axioms Unification.KerrNewman.greybody_evaporation_entropy_pos
#print axioms Unification.KerrNewman.stefan_boltzmann_four_thirds_excess
