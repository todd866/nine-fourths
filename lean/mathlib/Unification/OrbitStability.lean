import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Unification.Polya

/-!
# Orbital stability of a Gauss-law force, by dimension

In `d` spatial dimensions the field of a point source falls off as `r ^ (1 - d)`
by Gauss's law, which gives an attractive central force `F(r) = -k * r ^ (1 - d)`
with `k > 0`. For a particle of mass `m > 0` and angular momentum `L > 0` the
effective radial potential is `V_eff(r) = L^2 / (2 * m * r^2) + U(r)`, where
`HasGaussLaw d k U` says `U'(r) = k * r ^ (1 - d)` on `(0, ∞)`. The canonical
antiderivative is `gaussPotential d k`: logarithmic at `d = 2`, and
`-(k / (d - 2)) * r ^ (2 - d)` for `d ≥ 3`.

## 1. Circular orbits

For every natural `d`, `m > 0`, `k > 0`, `L > 0` and any `U` with `HasGaussLaw d k U`:

1. First and second radial derivatives of `V_eff` on `(0, ∞)`
   (`hasDerivAt_vEff`, `deriv_vEff_eq`, `secondDeriv_vEff_eq`).
2. A circular orbit is a positive radius with `V_eff'(r₀) = 0`. We define linear
   stability at such a radius by `V_eff''(r₀) > 0` (`IsCircularOrbit`, `IsStableCircularOrbit`).
3. At any circular orbit `V_eff''(r₀) = (4 - d) * L^2 / (m * r₀^4)`
   (`secondDeriv_at_circularOrbit`), so linear stability holds exactly when
   `d < 4` (`stable_at_circularOrbit_iff`).
4. At `d = 4` no linearly stable circular orbit exists (`d4_no_stable_circularOrbit`).
5. A linearly stable circular orbit exists if and only if `d < 4`
   (`ehrenfest_stable_circularOrbit_iff`, for any such `U`;
   `ehrenfest_gaussPotential_iff`, for the canonical `gaussPotential d k`).
   Both statements are restricted to `d ≥ 2`, not to every natural `d`. The
   general form does not use that hypothesis in its proof. The canonical form
   does: `gaussPotential d k` is proved to obey `HasGaussLaw d k` only for
   `d ≥ 2`.

## 2. Combination with Pólya's theorem (`Unification.Polya`)

`Polya.not_summable_returnProb_iff` says the return probabilities of simple
symmetric random walk on `ℤ^d` are not summable exactly when `d ≤ 2`. `RecordEscapes d`
is that summability. Combining the two,

`stable_dimension_gaussPotential_iff_three`: for `m, k, L > 0`, dimension `d` has both a
summable return series and a linearly stable circular orbit under the canonical Gauss-law
potential `gaussPotential d k` if and only if `d = 3`.

`Unification.Anchors.InverseSquareLaw` places a published test of the `1/r²` law
against these statements. That placement instantiates
`inverse_cube_cannot_track_inverse_square` at the endpoints of the measured
window. It is not a test of any ontology, and it fixes no number that standard
physics leaves free:
the dimension of space is an input to both statements, not an output.

## References

- **P. Ehrenfest (1917)**, *In what way does it become manifest in the fundamental laws
  of physics that space has three dimensions?*, Proc. Amsterdam Acad. **20**, 200–209.
  German journal version: Annalen der Physik **366**(5), 440–446 (1920),
  doi `10.1002/andp.19203660503`.
- **G. Pólya (1921)**, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die
  Irrfahrt im Straßennetz*, Mathematische Annalen **84**, 149–160,
  doi `10.1007/BF01458701`.
-/

namespace Unification.OrbitStability

open Filter Topology

noncomputable section

/-! ## Section 1: Gauss-Law Central Force and Effective Radial Potential -/

/-- Attractive central force `F(r) = -k * r ^ (1 - d)` from Gauss's law in `d` spatial dimensions
with coupling strength `k > 0`. -/
def centralForce (d : ℕ) (k r : ℝ) : ℝ :=
  -(k * r ^ (1 - (d : ℝ)))

/-- A radial potential `U : ℝ → ℝ` obeys the `d`-dimensional Gauss-law force law with coupling `k`
if `U'(r) = -F(r) = k * r ^ (1 - d)` for every `r > 0`. This handles `d = 2` (logarithmic
potential) and `d ≥ 3` (inverse-power potential) uniformly without fixing an additive constant. -/
def HasGaussLaw (d : ℕ) (k : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → HasDerivAt U (k * r ^ (1 - (d : ℝ))) r

/-- Canonical explicit Gauss-law radial potential for natural dimension `d`:
- `d = 2`: logarithmic potential `k * log r`,
- for `d ≠ 2`, the power law `-(k / (d - 2)) * r ^ (2 - d)` has positive exponent
  at `d = 0, 1` and is an inverse power for `d ≥ 3` (giving `-k / r` at `d = 3`). -/
def gaussPotential (d : ℕ) (k r : ℝ) : ℝ :=
  if d = 2 then k * Real.log r
  else -(k / ((d : ℝ) - 2)) * r ^ (2 - (d : ℝ))

/-- Effective radial potential `V_eff(r) = L^2 / (2 * m * r^2) + U(r)` for a particle of mass `m`
and angular momentum `L` in a central potential `U`. -/
def vEff (m L : ℝ) (U : ℝ → ℝ) (r : ℝ) : ℝ :=
  L ^ 2 / (2 * m * r ^ 2) + U r

/-- Analytic first radial derivative `V_eff'(r) = -(L^2 / m) * r^(-3) + k * r^(1 - d)`. -/
def vEffDeriv (d : ℕ) (m k L r : ℝ) : ℝ :=
  -(L ^ 2 / m) * r ^ (-3 : ℝ) + k * r ^ (1 - (d : ℝ))

/-- Analytic second radial derivative `V_eff''(r) = (3 * L^2 / m) * r^(-4) + k * (1 - d) * r^(-d)`. -/
def vEffSecondDeriv (d : ℕ) (m k L r : ℝ) : ℝ :=
  (3 * L ^ 2 / m) * r ^ (-4 : ℝ) + k * (1 - (d : ℝ)) * r ^ (-(d : ℝ))

/-- The canonical potential `gaussPotential d k` obeys `HasGaussLaw d k` for every `d ≥ 2`
(including the logarithmic `d = 2` case). -/
theorem hasGaussLaw_gaussPotential {d : ℕ} (hd : 2 ≤ d) (k : ℝ) :
    HasGaussLaw d k (gaussPotential d k) := by
  intro r hr
  unfold gaussPotential
  split_ifs with hd2
  · subst hd2
    have hlog : HasDerivAt (fun x : ℝ => k * Real.log x) (k * r⁻¹) r :=
      (Real.hasDerivAt_log hr.ne').const_mul k
    have hexp : r ^ (1 - ((2 : ℕ) : ℝ)) = r⁻¹ := by
      rw [show (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rwa [hexp]
  · have hd3 : 3 ≤ d := by omega
    have hdm2 : (d : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hpow : HasDerivAt (fun x : ℝ => x ^ (2 - (d : ℝ)))
        ((2 - (d : ℝ)) * r ^ ((2 - (d : ℝ)) - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hmul := hpow.const_mul (-(k / ((d : ℝ) - 2)))
    convert hmul using 1
    have hsub : (2 - (d : ℝ)) - 1 = 1 - (d : ℝ) := by ring
    rw [hsub]
    have hcoeff : -(k / ((d : ℝ) - 2)) * (2 - (d : ℝ)) = k := by
      have : 2 - (d : ℝ) = -((d : ℝ) - 2) := by ring
      rw [this]
      field_simp [hdm2]
    calc
      k * r ^ (1 - (d : ℝ)) = (-(k / ((d : ℝ) - 2)) * (2 - (d : ℝ))) * r ^ (1 - (d : ℝ)) := by
        rw [hcoeff]
      _ = -(k / ((d : ℝ) - 2)) * ((2 - (d : ℝ)) * r ^ (1 - (d : ℝ))) := by ring

/-! ## Section 2: First and Second Radial Derivatives of `V_eff` on `(0, ∞)` -/

/-- Derivative of the centrifugal barrier `L^2 / (2 * m * r^2)` at `r > 0`. -/
theorem hasDerivAt_centrifugal {m L r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => L ^ 2 / (2 * m * x ^ 2)) (-(L ^ 2 / m) * r ^ (-3 : ℝ)) r := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (2 * r ^ (1 : ℕ)) r := by
    simpa using hasDerivAt_pow 2 r
  have hden : HasDerivAt (fun x : ℝ => 2 * m * x ^ (2 : ℕ)) (2 * m * (2 * r ^ (1 : ℕ))) r :=
    hpow.const_mul (2 * m)
  have hden_ne : 2 * m * r ^ (2 : ℕ) ≠ 0 := by positivity
  have hinv := (hden.inv hden_ne).const_mul (L ^ 2)
  have hfun : (fun y : ℝ => L ^ 2 * (fun x : ℝ => 2 * m * x ^ (2 : ℕ))⁻¹ y) =
      (fun x : ℝ => L ^ 2 / (2 * m * x ^ (2 : ℕ))) := by
    funext x
    simp [div_eq_mul_inv]
  rw [hfun] at hinv
  convert hinv using 1
  have hr3 : r ^ (-3 : ℝ) = (r ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [hr3]
  have hmne : m ≠ 0 := hm.ne'
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hmne, hrne]

/-- First radial derivative of `V_eff` at `r > 0` under `HasGaussLaw d k U`. -/
theorem hasDerivAt_vEff {d : ℕ} {m k L r : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (vEff m L U) (vEffDeriv d m k L r) r :=
  (hasDerivAt_centrifugal hm hr).add (hU r hr)

/-- Exact formula for `deriv (vEff m L U) r` at `r > 0`. -/
theorem deriv_vEff_eq {d : ℕ} {m k L r : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hr : 0 < r) :
    deriv (vEff m L U) r = vEffDeriv d m k L r :=
  (hasDerivAt_vEff hU hm hr).deriv

/-- Derivative of the analytic first derivative `vEffDeriv d m k L` at `r > 0`. -/
theorem hasDerivAt_vEffDeriv {d : ℕ} {m k L r : ℝ} (hr : 0 < r) :
    HasDerivAt (vEffDeriv d m k L) (vEffSecondDeriv d m k L r) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-3 : ℝ)) ((-3 : ℝ) * r ^ ((-3 : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h1' := h1.const_mul (-(L ^ 2 / m))
  have h2 : HasDerivAt (fun x : ℝ => x ^ (1 - (d : ℝ)))
      ((1 - (d : ℝ)) * r ^ ((1 - (d : ℝ)) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2' := h2.const_mul k
  have hadd := h1'.add h2'
  have hfun : ((fun y : ℝ => -(L ^ 2 / m) * y ^ (-3 : ℝ)) +
      fun y : ℝ => k * y ^ (1 - (d : ℝ))) = vEffDeriv d m k L := by
    funext x
    rfl
  rw [hfun] at hadd
  convert hadd using 1
  unfold vEffSecondDeriv
  have he1 : (-3 : ℝ) - 1 = -4 := by norm_num
  have he2 : (1 - (d : ℝ)) - 1 = -(d : ℝ) := by ring
  rw [he1, he2]
  ring

/-- Second radial derivative of `V_eff` at `r > 0` under `HasGaussLaw d k U`. -/
theorem hasDerivAt_deriv_vEff {d : ℕ} {m k L r : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (deriv (vEff m L U)) (vEffSecondDeriv d m k L r) r := by
  have hEq : deriv (vEff m L U) =ᶠ[nhds r] vEffDeriv d m k L := by
    filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds (Set.mem_Ioi.mpr hr)] with x hx
    exact deriv_vEff_eq hU hm (Set.mem_Ioi.mp hx)
  exact (hasDerivAt_vEffDeriv hr).congr_of_eventuallyEq hEq

/-- Exact formula for `deriv (deriv (vEff m L U)) r` at `r > 0`. -/
theorem secondDeriv_vEff_eq {d : ℕ} {m k L r : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hr : 0 < r) :
    deriv (deriv (vEff m L U)) r = vEffSecondDeriv d m k L r :=
  (hasDerivAt_deriv_vEff hU hm hr).deriv

/-! ## Section 3: Circular Orbits and their stability -/

/-- A positive radius where `deriv (vEff m L U) r₀ = 0`. This expresses force balance
when the effective potential is differentiable there, as under `HasGaussLaw d k U`
with `m > 0`. At a point of nondifferentiability Lean also returns zero for `deriv`. -/
def IsCircularOrbit (m L : ℝ) (U : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ deriv (vEff m L U) r₀ = 0

/-- We adopt positive radial curvature `V_eff''(r₀) > 0` at a circular orbit as the
criterion for linear stability. -/
def IsStableCircularOrbit (m L : ℝ) (U : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  IsCircularOrbit m L U r₀ ∧ 0 < deriv (deriv (vEff m L U)) r₀

/-- For `d ≠ 4`, positive `m, k, L` and `HasGaussLaw d k U`, this gives a circular
orbit radius (`isCircularOrbit_circularRadius`). At `d = 4` the exponent evaluates
to zero, so the formula returns one regardless of whether an orbit exists. -/
def circularRadius (d : ℕ) (m k L : ℝ) : ℝ :=
  (L ^ 2 / (m * k)) ^ ((4 - (d : ℝ))⁻¹)

theorem circularRadius_pos (d : ℕ) {m k L : ℝ} (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    0 < circularRadius d m k L := by
  unfold circularRadius
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Algebraic factoring of `vEffDeriv d m k L r` on `r > 0`. -/
theorem vEffDeriv_eq_factor {d : ℕ} {m k L r : ℝ} (hr : 0 < r) :
    vEffDeriv d m k L r = r ^ (-3 : ℝ) * (k * r ^ (4 - (d : ℝ)) - L ^ 2 / m) := by
  unfold vEffDeriv
  have hsplit : r ^ (-3 : ℝ) * r ^ (4 - (d : ℝ)) = r ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  calc
    -(L ^ 2 / m) * r ^ (-3 : ℝ) + k * r ^ (1 - (d : ℝ))
      = -(L ^ 2 / m) * r ^ (-3 : ℝ) + k * (r ^ (-3 : ℝ) * r ^ (4 - (d : ℝ))) := by rw [hsplit]
    _ = r ^ (-3 : ℝ) * (k * r ^ (4 - (d : ℝ)) - L ^ 2 / m) := by ring

/-- Force balance characterization of circular orbits: `r₀ > 0` is a circular orbit iff
`r₀ ^ (4 - d) = L^2 / (m * k)`. -/
theorem isCircularOrbit_iff {d : ℕ} {m k L r₀ : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hk : 0 < k) :
    IsCircularOrbit m L U r₀ ↔ 0 < r₀ ∧ r₀ ^ (4 - (d : ℝ)) = L ^ 2 / (m * k) := by
  constructor
  · rintro ⟨hr₀, hderiv⟩
    refine ⟨hr₀, ?_⟩
    rw [deriv_vEff_eq hU hm hr₀, vEffDeriv_eq_factor hr₀] at hderiv
    have hr3_ne : r₀ ^ (-3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr₀ _).ne'
    have hbal : k * r₀ ^ (4 - (d : ℝ)) - L ^ 2 / m = 0 :=
      (mul_eq_zero.mp hderiv).resolve_left hr3_ne
    have hmul : k * r₀ ^ (4 - (d : ℝ)) = L ^ 2 / m := sub_eq_zero.mp hbal
    have hk_ne : k ≠ 0 := hk.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    calc
      r₀ ^ (4 - (d : ℝ)) = (k * r₀ ^ (4 - (d : ℝ))) / k := by field_simp [hk_ne]
      _ = (L ^ 2 / m) / k := by rw [hmul]
      _ = L ^ 2 / (m * k) := by field_simp [hm_ne, hk_ne]
  · rintro ⟨hr₀, hpow⟩
    refine ⟨hr₀, ?_⟩
    rw [deriv_vEff_eq hU hm hr₀, vEffDeriv_eq_factor hr₀, hpow]
    have hk_ne : k ≠ 0 := hk.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    have hzero : k * (L ^ 2 / (m * k)) - L ^ 2 / m = 0 := by
      field_simp [hm_ne, hk_ne]
      ring
    rw [hzero, mul_zero]

/-- Exact radial curvature at any circular orbit `r₀ > 0` (valid for all `d`):
`V_eff''(r₀) = (4 - d) * L^2 / (m * r₀^4)`. -/
theorem secondDeriv_at_circularOrbit {d : ℕ} {m k L r₀ : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hk : 0 < k) (hcirc : IsCircularOrbit m L U r₀) :
    deriv (deriv (vEff m L U)) r₀ = (4 - (d : ℝ)) * L ^ 2 / (m * r₀ ^ 4) := by
  have ⟨hr₀, hpow⟩ := (isCircularOrbit_iff hU hm hk).mp hcirc
  rw [secondDeriv_vEff_eq hU hm hr₀]
  unfold vEffSecondDeriv
  have hsplit : r₀ ^ (-(d : ℝ)) = r₀ ^ (-4 : ℝ) * r₀ ^ (4 - (d : ℝ)) := by
    rw [← Real.rpow_add hr₀]
    congr 1
    ring
  have hr4 : r₀ ^ (-4 : ℝ) = (r₀ ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le, Real.rpow_natCast]
  rw [hsplit, hpow, hr4]
  have hm_ne : m ≠ 0 := hm.ne'
  have hk_ne : k ≠ 0 := hk.ne'
  have hr_ne : r₀ ≠ 0 := hr₀.ne'
  field_simp [hm_ne, hk_ne, hr_ne]
  ring

/-- At any circular orbit `r₀ > 0`, linear stability (`V_eff''(r₀) > 0`) holds iff `d < 4`. -/
theorem stable_at_circularOrbit_iff {d : ℕ} {m k L r₀ : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L)
    (hcirc : IsCircularOrbit m L U r₀) :
    0 < deriv (deriv (vEff m L U)) r₀ ↔ d < 4 := by
  rw [secondDeriv_at_circularOrbit hU hm hk hcirc]
  have hr₀ : 0 < r₀ := hcirc.1
  have hpos : 0 < L ^ 2 / (m * r₀ ^ 4) := by positivity
  rw [show (4 - (d : ℝ)) * L ^ 2 / (m * r₀ ^ 4) = (4 - (d : ℝ)) * (L ^ 2 / (m * r₀ ^ 4)) by ring]
  rw [mul_pos_iff_of_pos_right hpos, sub_pos]
  exact_mod_cast Iff.rfl

/-- For `d ≠ 4`, `circularRadius d m k L` satisfies the force-balance equation. -/
theorem isCircularOrbit_circularRadius {d : ℕ} (hd4 : d ≠ 4) {m k L : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    IsCircularOrbit m L U (circularRadius d m k L) := by
  rw [isCircularOrbit_iff hU hm hk]
  refine ⟨circularRadius_pos d hm hk hL, ?_⟩
  unfold circularRadius
  have hbase : 0 ≤ L ^ 2 / (m * k) := by positivity
  have hne : (4 : ℝ) - (d : ℝ) ≠ 0 := by
    intro h
    have h4 : (d : ℝ) = (4 : ℝ) := by linarith
    exact hd4 (by exact_mod_cast h4)
  rw [← Real.rpow_mul hbase, inv_mul_cancel₀ hne, Real.rpow_one]

/-- At `d = 4`, no linearly stable circular orbit exists.
Separately, `isCircularOrbit_iff` gives no circular orbit if `L^2 ≠ m * k` and a circular
orbit at every positive radius otherwise. In the latter case
`secondDeriv_at_circularOrbit` gives zero curvature at each such radius. -/
theorem d4_no_stable_circularOrbit {m k L : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw 4 k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    ¬ ∃ r₀ : ℝ, IsStableCircularOrbit m L U r₀ := by
  rintro ⟨r₀, hcirc, hstab⟩
  have hlt : (4 : ℕ) < 4 := (stable_at_circularOrbit_iff hU hm hk hL hcirc).mp hstab
  exact Nat.lt_irrefl 4 hlt

/-- **Ehrenfest (1917), general Gauss-law form:** with attractive Gauss-law force
`F(r) = -k * r^(1 - d)` (`k > 0`), mass `m > 0` and angular momentum `L > 0`, a linearly
stable circular orbit exists if and only if `d < 4`. The statement is restricted to
`d ≥ 2`. The hypothesis `_hd : 2 ≤ d` is not used by the proof; it is kept because the
canonical form `ehrenfest_gaussPotential_iff` supplies it. -/
theorem ehrenfest_stable_circularOrbit_iff {d : ℕ} (_hd : 2 ≤ d) {m k L : ℝ} {U : ℝ → ℝ}
    (hU : HasGaussLaw d k U) (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    (∃ r₀ : ℝ, IsStableCircularOrbit m L U r₀) ↔ d < 4 := by
  constructor
  · rintro ⟨r₀, hcirc, hstab⟩
    exact (stable_at_circularOrbit_iff hU hm hk hL hcirc).mp hstab
  · intro hlt
    have hd4 : d ≠ 4 := by omega
    have hcirc := isCircularOrbit_circularRadius hd4 hU hm hk hL
    exact ⟨circularRadius d m k L, hcirc,
      (stable_at_circularOrbit_iff hU hm hk hL hcirc).mpr hlt⟩

/-- **Ehrenfest (1917), canonical potential form:** for `d ≥ 2` and `gaussPotential d k`,
a linearly stable circular orbit exists if and only if `d < 4`. Here `hd` is used: it
gives `HasGaussLaw d k (gaussPotential d k)`. -/
theorem ehrenfest_gaussPotential_iff {d : ℕ} (hd : 2 ≤ d) {m k L : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    (∃ r₀ : ℝ, IsStableCircularOrbit m L (gaussPotential d k) r₀) ↔ d < 4 :=
  ehrenfest_stable_circularOrbit_iff hd (hasGaussLaw_gaussPotential hd k) hm hk hL

/-! ## Section 4: Combination with `Unification.Polya` -/

/-- The return probabilities of simple symmetric random walk on `ℤ^d` are summable (a finite
expected number of returns to the origin). -/
def RecordEscapes (d : ℕ) : Prop :=
  Summable (Polya.returnProb d)

/-- `Polya.not_summable_returnProb_iff`: the return-probability series on `ℤ^d` is summable
if and only if `3 ≤ d`. -/
theorem recordEscapes_iff (d : ℕ) : RecordEscapes d ↔ 3 ≤ d := by
  unfold RecordEscapes
  have h := (Polya.not_summable_returnProb_iff d).not
  rw [not_not] at h
  exact h.trans (by omega : ¬ d ≤ 2 ↔ 3 ≤ d)

/-- Spatial dimension `d` has a linearly stable circular orbit under the canonical
`d`-dimensional Gauss-law potential `gaussPotential d k` (`d ≥ 2`, `m, k, L > 0`). -/
def HasStableBoundOrbit (d : ℕ) (m k L : ℝ) : Prop :=
  2 ≤ d ∧ ∃ r₀ : ℝ, IsStableCircularOrbit m L (gaussPotential d k) r₀

theorem hasStableBoundOrbit_iff {d : ℕ} {m k L : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    HasStableBoundOrbit d m k L ↔ 2 ≤ d ∧ d < 4 := by
  unfold HasStableBoundOrbit
  constructor
  · rintro ⟨hd, horb⟩
    exact ⟨hd, (ehrenfest_gaussPotential_iff hd hm hk hL).mp horb⟩
  · rintro ⟨hd, hlt⟩
    exact ⟨hd, (ehrenfest_gaussPotential_iff hd hm hk hL).mpr hlt⟩

/-- **`d = 3` is the unique dimension with both properties.** For all natural `d` and positive
`m, k, L`: the return-probability series on `ℤ^d` is summable and the `d`-dimensional Gauss-law
force has a linearly stable circular orbit under the canonical potential `gaussPotential d k`
if and only if `d = 3`. -/
theorem stable_dimension_gaussPotential_iff_three (d : ℕ) {m k L : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) :
    (RecordEscapes d ∧ HasStableBoundOrbit d m k L) ↔ d = 3 := by
  rw [recordEscapes_iff, hasStableBoundOrbit_iff hm hk hL]
  omega

/-! ## Section 5: The force exponents of `d = 3` and `d = 4` -/

/-- The magnitude of the `d = 3` Gauss-law force is the inverse-square law `k / r²`. -/
theorem centralForce_three_abs {k r : ℝ} (hk : 0 ≤ k) (hr : 0 < r) :
    |centralForce 3 k r| = k / r ^ 2 := by
  unfold centralForce
  rw [abs_neg, abs_of_nonneg (mul_nonneg hk (Real.rpow_pos_of_pos hr _).le),
    show (1 : ℝ) - ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv]

/-- The magnitude of the `d = 4` Gauss-law force is the inverse-cube law `k / r³`. -/
theorem centralForce_four_abs {k r : ℝ} (hk : 0 ≤ k) (hr : 0 < r) :
    |centralForce 4 k r| = k / r ^ 3 := by
  unfold centralForce
  rw [abs_neg, abs_of_nonneg (mul_nonneg hk (Real.rpow_pos_of_pos hr _).le),
    show (1 : ℝ) - ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv]

/-- **No inverse-cube force tracks an inverse-square force across a window.** If an
inverse-cube force `k₄ / r³` stays within fractional deviation `ε` of an inverse-square
force `k₃ / r²` (`k₃ > 0`) at both ends of a window `0 < r₁ < r₂`, then
`ε ≥ (r₂ − r₁)/(r₂ + r₁)`. This floor increases with the ratio `r₂/r₁`. -/
theorem inverse_cube_cannot_track_inverse_square {k3 k4 r1 r2 ε : ℝ} (h3 : 0 < k3)
    (hr1 : 0 < r1) (hr12 : r1 < r2)
    (hlo : |k4 / r1 ^ 3 - k3 / r1 ^ 2| ≤ ε * (k3 / r1 ^ 2))
    (hhi : |k4 / r2 ^ 3 - k3 / r2 ^ 2| ≤ ε * (k3 / r2 ^ 2)) :
    (r2 - r1) / (r2 + r1) ≤ ε := by
  have hr2 : 0 < r2 := hr1.trans hr12
  -- At the inner end: k₄ ≤ (1 + ε) k₃ r₁.
  have hup : k4 / r1 ^ 3 - k3 / r1 ^ 2 ≤ ε * (k3 / r1 ^ 2) :=
    (le_abs_self _).trans hlo
  -- At the outer end: k₄ ≥ (1 − ε) k₃ r₂.
  have hdn : k3 / r2 ^ 2 - k4 / r2 ^ 3 ≤ ε * (k3 / r2 ^ 2) := by
    have := (neg_le_abs (k4 / r2 ^ 3 - k3 / r2 ^ 2)).trans hhi
    linarith
  have h1 : k4 ≤ (1 + ε) * (k3 * r1) := by
    have hmul := mul_le_mul_of_nonneg_left hup (le_of_lt (by positivity : (0:ℝ) < r1 ^ 3))
    have e1 : r1 ^ 3 * (k4 / r1 ^ 3 - k3 / r1 ^ 2) = k4 - k3 * r1 := by
      field_simp
    have e2 : r1 ^ 3 * (ε * (k3 / r1 ^ 2)) = ε * (k3 * r1) := by
      field_simp
    rw [e1, e2] at hmul
    linarith
  have h2 : (1 - ε) * (k3 * r2) ≤ k4 := by
    have hmul := mul_le_mul_of_nonneg_left hdn (le_of_lt (by positivity : (0:ℝ) < r2 ^ 3))
    have e1 : r2 ^ 3 * (k3 / r2 ^ 2 - k4 / r2 ^ 3) = k3 * r2 - k4 := by
      field_simp
    have e2 : r2 ^ 3 * (ε * (k3 / r2 ^ 2)) = ε * (k3 * r2) := by
      field_simp
    rw [e1, e2] at hmul
    linarith
  -- Combine: (1 − ε) r₂ ≤ (1 + ε) r₁, i.e. ε (r₁ + r₂) ≥ r₂ − r₁.
  have hchain : (1 - ε) * (k3 * r2) ≤ (1 + ε) * (k3 * r1) := h2.trans h1
  rw [div_le_iff₀ (by linarith : (0:ℝ) < r2 + r1)]
  nlinarith [h3]

end

end Unification.OrbitStability

#print axioms Unification.OrbitStability.hasGaussLaw_gaussPotential
#print axioms Unification.OrbitStability.secondDeriv_at_circularOrbit
#print axioms Unification.OrbitStability.stable_at_circularOrbit_iff
#print axioms Unification.OrbitStability.d4_no_stable_circularOrbit
#print axioms Unification.OrbitStability.ehrenfest_gaussPotential_iff
#print axioms Unification.OrbitStability.recordEscapes_iff
#print axioms Unification.OrbitStability.stable_dimension_gaussPotential_iff_three
#print axioms Unification.OrbitStability.centralForce_three_abs
#print axioms Unification.OrbitStability.centralForce_four_abs
#print axioms Unification.OrbitStability.inverse_cube_cannot_track_inverse_square
