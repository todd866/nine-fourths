import Unification.OrbitStability

/-!
# A short-range test of the inverse-square law against the Gauss-force exponents

A published torsion-balance test of the gravitational `1/r²` law enters as
explicit rational data, as hypotheses. Data are never asserted as theorems.

J. G. Lee, E. G. Adelberger, T. S. Cook, S. M. Fleischer and B. R. Heckel,
*New Test of the Gravitational 1/r² Law at Separations down to 52 μm*, Phys.
Rev. Lett. **124**, 101101 (2020), doi `10.1103/PhysRevLett.124.101101`
(Crossref: title, authors, volume and article number as quoted). The arXiv
abstract (`2002.11761`) states that data were taken at detector–attractor
separations between 52 μm and 3.0 mm, that Newtonian gravity gave an excellent
fit, and that gravitational-strength Yukawa interactions are limited with 95%
confidence to ranges below 38.6 μm.

The two window endpoints enter as `rMinMicron = 52` and `rMaxMicron = 3000`.
The Yukawa range bound is context only. It is stated in the `α`–`λ` family, and
no declaration consumes it.

**Scale coverage.** The data constrain the force law only on the window
`52 μm ≤ r ≤ 3.0 mm`. The measurement says nothing here about other scales.

The hub is `Unification.OrbitStability`. By Gauss's law the central force in
`d` spatial dimensions is `centralForce d k r = -k * r ^ (1 - d)`. Its
magnitude is `k / r²` at `d = 3` and `k / r³` at `d = 4`
(`centralForce_three_abs`, `centralForce_four_abs`), and
`inverse_cube_cannot_track_inverse_square` says that no inverse-cube force
tracks an inverse-square force across a window `r₁ < r₂` to fractional
deviation `ε` at both ends unless `ε ≥ (r₂ − r₁)/(r₂ + r₁)`.

**BRIDGE.** Both theorems below are BRIDGE. The hub theorems take the measured
window endpoints, and the endpoint inequalities stated at them, as hypotheses.

* `measuredWindow_d4_deviation_floor`: a `d = 4` Gauss force within fractional
  deviation `ε` of any inverse-square law at both ends of the measured window
  has `ε ≥ 737/763`, which exceeds `0.9659`. Hub theorem:
  `inverse_cube_cannot_track_inverse_square`.
* `measuredWindow_excludes_d4`: if a force `F` lies within fractional deviation
  `ε < 737/763` of an inverse-square law at both ends of the window, no
  `d = 4` Gauss force reproduces it at both ends. The hub takes the window
  endpoints. `ε`, its bound and the fit of `F` are premises of this anchor.

The hypotheses `ε < 737/763` and the two endpoint inequalities on `F` are not
numbers printed by the source. The source reports its fit quality in the
Yukawa family, and no declaration consumes that report. Reading it as a bound
on the power-law deviation `ε` is a step this anchor adds. It is a premise of
`measuredWindow_excludes_d4`, not a result, and not an inference the source
makes. The premises can be met: `F(r) = k₃ / r²` with `ε = 0` satisfies them.

**ILLUSTRATION.** `deviationFloor_eq` and `deviationFloor_gt` evaluate the
constant `737/763`. `three_is_unique_stable_dimension` combines two hub
theorems that take no data: `d = 3` is the unique dimension with both a
summable return series and a linearly stable circular orbit under the canonical
Gauss-law potential
(`stable_dimension_gaussPotential_iff_three`), and `d = 4` has no linearly
stable circular orbit (`d4_no_stable_circularOrbit`).

**What this anchor does not show.** It does not show that space has three
dimensions because of any property of records. The dimension is an input to
every statement here. It is not a test of any ontology, and it fixes no number
that standard physics leaves free.
-/

namespace Unification.Anchors.InverseSquareLaw

open Unification.OrbitStability

/-- Lower end of the measured separation window, in μm. -/
def rMinMicron : ℚ := 52

/-- Upper end of the measured separation window (3.0 mm), in μm. -/
def rMaxMicron : ℚ := 3000

/-- The fractional-deviation floor forced on an inverse-cube mimic of an
inverse-square law over the measured window:
`(rMax − rMin)/(rMax + rMin) = 2948/3052`. -/
def deviationFloor : ℚ := (rMaxMicron - rMinMicron) / (rMaxMicron + rMinMicron)

/-- ILLUSTRATION. The floor in lowest terms. -/
theorem deviationFloor_eq : deviationFloor = 737 / 763 := by
  norm_num [deviationFloor, rMinMicron, rMaxMicron]

/-- ILLUSTRATION. The floor exceeds `0.9659`. -/
theorem deviationFloor_gt : (0.9659 : ℚ) < deviationFloor := by
  rw [deviationFloor_eq]
  norm_num

/-- BRIDGE. Over the measured window `[52 μm, 3.0 mm]`, any `d = 4` Gauss-law
force that stays within fractional deviation `ε` of any inverse-square law at
both window ends has `ε ≥ 737/763`. Hub theorem:
`inverse_cube_cannot_track_inverse_square`. The window endpoints are the
measured data, and the hub theorem takes them and the endpoint inequalities
as hypotheses. -/
theorem measuredWindow_d4_deviation_floor {k3 k4 ε : ℝ} (h3 : 0 < k3) (h4 : 0 ≤ k4)
    (hlo : abs (|centralForce 4 k4 ((rMinMicron : ℝ))| - k3 / (rMinMicron : ℝ) ^ 2) ≤
      ε * (k3 / (rMinMicron : ℝ) ^ 2))
    (hhi : abs (|centralForce 4 k4 ((rMaxMicron : ℝ))| - k3 / (rMaxMicron : ℝ) ^ 2) ≤
      ε * (k3 / (rMaxMicron : ℝ) ^ 2)) :
    (deviationFloor : ℝ) ≤ ε := by
  have hrmin : (0 : ℝ) < (rMinMicron : ℝ) := by norm_num [rMinMicron]
  have hrmax : ((rMinMicron : ℝ)) < (rMaxMicron : ℝ) := by norm_num [rMinMicron, rMaxMicron]
  have hlo' : |k4 / (rMinMicron : ℝ) ^ 3 - k3 / (rMinMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMinMicron : ℝ) ^ 2) := by
    rw [centralForce_four_abs h4 hrmin] at hlo
    exact hlo
  have hhi' : |k4 / (rMaxMicron : ℝ) ^ 3 - k3 / (rMaxMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMaxMicron : ℝ) ^ 2) := by
    rw [centralForce_four_abs h4 (hrmin.trans hrmax)] at hhi
    exact hhi
  have h := inverse_cube_cannot_track_inverse_square h3 hrmin hrmax hlo' hhi'
  have h52 : ((rMinMicron : ℚ) : ℝ) = 52 := by norm_num [rMinMicron]
  have h3000 : ((rMaxMicron : ℚ) : ℝ) = 3000 := by norm_num [rMaxMicron]
  have hdf : ((deviationFloor : ℚ) : ℝ) = 737 / 763 := by norm_num [deviationFloor_eq]
  rw [h52, h3000] at h
  rw [hdf]
  linarith

/-- BRIDGE. If a force `F` lies within fractional deviation `ε < 737/763` of an
inverse-square law `k₃ / r²` at both ends of the measured window, then no
`d = 4` Gauss-law force reproduces `F` at both ends. Hub theorems:
`inverse_cube_cannot_track_inverse_square`, `centralForce_four_abs`. They take
the window endpoints as hypotheses. The bound on `ε` and the two endpoint
inequalities on `F` are premises of this anchor: the source prints none of
them and reports its fit in the Yukawa family. -/
theorem measuredWindow_excludes_d4 {k3 ε : ℝ} (h3 : 0 < k3)
    (hε : ε < (deviationFloor : ℝ))
    (F : ℝ → ℝ)
    (hfitLo : |F ((rMinMicron : ℝ)) - k3 / (rMinMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMinMicron : ℝ) ^ 2))
    (hfitHi : |F ((rMaxMicron : ℝ)) - k3 / (rMaxMicron : ℝ) ^ 2| ≤
      ε * (k3 / (rMaxMicron : ℝ) ^ 2)) :
    ¬ ∃ k4 : ℝ, 0 ≤ k4 ∧
      F ((rMinMicron : ℝ)) = |centralForce 4 k4 ((rMinMicron : ℝ))| ∧
      F ((rMaxMicron : ℝ)) = |centralForce 4 k4 ((rMaxMicron : ℝ))| := by
  rintro ⟨k4, h4, hFlo, hFhi⟩
  rw [hFlo] at hfitLo
  rw [hFhi] at hfitHi
  have hfloor := measuredWindow_d4_deviation_floor h3 h4 hfitLo hfitHi
  linarith

/-- ILLUSTRATION. `d = 3` is the unique dimension with both a summable return
series and a linearly stable circular orbit under the canonical Gauss-law
potential, and `d = 4` has no linearly
stable circular orbit. Hub theorems: `stable_dimension_gaussPotential_iff_three`,
`d4_no_stable_circularOrbit`, `hasGaussLaw_gaussPotential`. No measured value
is a hypothesis. -/
theorem three_is_unique_stable_dimension {m k L : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hL : 0 < L) :
    (RecordEscapes 3 ∧ HasStableBoundOrbit 3 m k L) ∧
      (∀ d : ℕ, (RecordEscapes d ∧ HasStableBoundOrbit d m k L) → d = 3) ∧
      ¬ ∃ r₀ : ℝ, IsStableCircularOrbit m L (gaussPotential 4 k) r₀ := by
  refine ⟨(stable_dimension_gaussPotential_iff_three 3 hm hk hL).mpr rfl,
    fun d hd => (stable_dimension_gaussPotential_iff_three d hm hk hL).mp hd, ?_⟩
  exact d4_no_stable_circularOrbit (hasGaussLaw_gaussPotential (by norm_num) k) hm hk hL

end Unification.Anchors.InverseSquareLaw

#print axioms Unification.Anchors.InverseSquareLaw.deviationFloor_eq
#print axioms Unification.Anchors.InverseSquareLaw.deviationFloor_gt
#print axioms Unification.Anchors.InverseSquareLaw.measuredWindow_d4_deviation_floor
#print axioms Unification.Anchors.InverseSquareLaw.measuredWindow_excludes_d4
#print axioms Unification.Anchors.InverseSquareLaw.three_is_unique_stable_dimension
