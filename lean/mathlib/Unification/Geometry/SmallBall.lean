import Unification.EntanglementEquilibrium
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The area deficit of a small ball for the slices of constant curvature (section AE)

Section AE of `docs/archive/REGISTRATION_HEAT_LOG.md`. The three-dimensional slice of constant
curvature `K` is `dr² + S_K(r)² dΩ²` (`sk`). The library has no surface measure on a Riemannian
manifold, so the sphere's area and the ball's volume are **defined by the radial formulas**
(DEFINITION OF THE MODEL): `sphereArea K r = 4π S_K(r)²`, `ballVolume K r = ∫₀^r sphereArea K`.
COMPARISON: these are the areas of geodesic spheres and volumes of geodesic balls of the round
sphere, flat space and hyperbolic space.

**THEOREMS.**
* Taylor bounds one order past Mathlib's: `cos_bound6`, `sin_bound7`, `cosh_bound6`, `sinh_bound7`.
* Closed forms: `sphereArea_pos_closed`, `sphereArea_neg_closed`, `ballVolume_pos_closed`,
  `ballVolume_neg_closed`, `ballVolume_zero`.
* To order `K²`: `sk_sq_bound` (`|S_K² − (r² − Kr⁴/3)| ≤ K²r⁶/15`), `ballVolume_bound`
  (`|3V/(4π) − (r³ − Kr⁵/5)| ≤ K²r⁷/40`), for `4|K|r² ≤ 1`.
* Fixed volume: `exists_fixed_volume`, `fixed_volume_radius_lt`, `fixed_volume_core`,
  `fixed_volume_radius`.
* `areaDeficitCoefficient_four`: Jacobson's `Ω₂ℓ⁴/(4² − 1)` is `4πℓ⁴/15`.
* `area_deficit_bound`: `|δA + (4πℓ⁴/15)·3K| ≤ (6π/5)K²ℓ⁶` at fixed volume, `16|K|ℓ² ≤ 1`;
  `area_deficit_relative` against a reference slice `K'`; `tendsto_area_deficit`:
  `δA/ℓ⁴ → −(Ω₂/15)·3K` as `ℓ → 0⁺`.
-/

namespace Unification.Geometry.SmallBall

open Real Finset
open Unification.EntanglementEquilibrium (unitSphereArea areaDeficitCoefficient)

/-- **THEOREM**. `|cos x − (1 − x²/2 + x⁴/24)| ≤ x⁶/600` for `|x| ≤ 1`. -/
theorem cos_bound6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 600 := by
  have hxc : ‖(x : ℂ)‖ ≤ 1 := by simpa using hx
  have key : ‖Complex.cos x - (1 - (x : ℂ) ^ 2 / 2 + (x : ℂ) ^ 4 / 24)‖ ≤ ‖(x : ℂ)‖ ^ 6 / 600 :=
    calc
      ‖Complex.cos x - (1 - (x : ℂ) ^ 2 / 2 + (x : ℂ) ^ 4 / 24)‖ =
          ‖(Complex.exp (-x * Complex.I) - ∑ m ∈ range 6, (-x * Complex.I) ^ m / m.factorial) / 2 +
           (Complex.exp (x * Complex.I) - ∑ m ∈ range 6, (x * Complex.I) ^ m / m.factorial) / 2‖ := by
        simp [Complex.cos, field, Finset.sum_range_succ, Nat.factorial]
        grind [Complex.I_sq, two_ne_zero]
      _ ≤ ‖Complex.exp (-x * Complex.I) - ∑ m ∈ range 6, (-x * Complex.I) ^ m / m.factorial‖ / 2 +
          ‖Complex.exp (x * Complex.I) - ∑ m ∈ range 6, (x * Complex.I) ^ m / m.factorial‖ / 2 := by
        grw [norm_add_le]
        simp
      _ ≤ ‖-(x : ℂ) * Complex.I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 +
          ‖(x : ℂ) * Complex.I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 := by
        grw [Complex.exp_bound (by simpa) (by simp), Complex.exp_bound (by simpa) (by simp)]
      _ ≤ ‖(x : ℂ)‖ ^ 6 / 600 := by
        simp only [norm_mul, norm_neg, Complex.norm_I, mul_one]
        have h0 : 0 ≤ |x| ^ 6 := by positivity
        norm_num [Nat.factorial]
        nlinarith
  have e : Complex.cos x - (1 - (x : ℂ) ^ 2 / 2 + (x : ℂ) ^ 4 / 24) =
      ((Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at key
  have hx6 : ‖(x : ℂ)‖ ^ 6 = x ^ 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs, pow_abs, abs_of_nonneg (by positivity)]
  rwa [hx6] at key

/-- **THEOREM**. `|sin x − (x − x³/6 + x⁵/120)| ≤ |x|⁷/4000` for `|x| ≤ 1`. -/
theorem sin_bound7 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 4000 := by
  have hxc : ‖(x : ℂ)‖ ≤ 1 := by simpa using hx
  have key : ‖Complex.sin x - ((x : ℂ) - (x : ℂ) ^ 3 / 6 + (x : ℂ) ^ 5 / 120)‖ ≤
      ‖(x : ℂ)‖ ^ 7 / 4000 :=
    calc
      ‖Complex.sin x - ((x : ℂ) - (x : ℂ) ^ 3 / 6 + (x : ℂ) ^ 5 / 120)‖ =
          ‖(Complex.exp (-x * Complex.I) - ∑ m ∈ range 7, (-x * Complex.I) ^ m / m.factorial) *
              Complex.I / 2 -
           (Complex.exp (x * Complex.I) - ∑ m ∈ range 7, (x * Complex.I) ^ m / m.factorial) *
              Complex.I / 2‖ := by
        simp [Complex.sin, field, Finset.sum_range_succ, Nat.factorial]
        grind [Complex.I_sq, two_ne_zero]
      _ ≤ ‖Complex.exp (-x * Complex.I) - ∑ m ∈ range 7, (-x * Complex.I) ^ m / m.factorial‖ / 2 +
          ‖Complex.exp (x * Complex.I) - ∑ m ∈ range 7, (x * Complex.I) ^ m / m.factorial‖ / 2 := by
        grw [norm_sub_le]
        simp
      _ ≤ ‖-(x : ℂ) * Complex.I‖ ^ 7 * (Nat.succ 7 * (Nat.factorial 7 * (7 : ℕ) : ℝ)⁻¹) / 2 +
          ‖(x : ℂ) * Complex.I‖ ^ 7 * (Nat.succ 7 * (Nat.factorial 7 * (7 : ℕ) : ℝ)⁻¹) / 2 := by
        grw [Complex.exp_bound (by simpa) (by simp), Complex.exp_bound (by simpa) (by simp)]
      _ ≤ ‖(x : ℂ)‖ ^ 7 / 4000 := by
        simp only [norm_mul, norm_neg, Complex.norm_I, mul_one]
        have h0 : 0 ≤ |x| ^ 7 := by positivity
        norm_num [Nat.factorial]
        nlinarith
  have e : Complex.sin x - ((x : ℂ) - (x : ℂ) ^ 3 / 6 + (x : ℂ) ^ 5 / 120) =
      ((Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at key
  rwa [Complex.norm_real, Real.norm_eq_abs] at key

/-- **THEOREM**. `|cosh x − (1 + x²/2 + x⁴/24)| ≤ x⁶/600` for `|x| ≤ 1`. -/
theorem cosh_bound6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 600 := by
  have h1 := Real.exp_bound hx (n := 6) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by simpa using hx) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  rw [abs_neg] at h2
  rw [Real.cosh_eq]
  have hx6 : |x| ^ 6 = x ^ 6 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  rw [hx6] at h1 h2
  have h0 : 0 ≤ x ^ 6 := by positivity
  rw [abs_le] at h1 h2 ⊢
  norm_num at h1 h2
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **THEOREM**. `|sinh x − (x + x³/6 + x⁵/120)| ≤ |x|⁷/4000` for `|x| ≤ 1`. -/
theorem sinh_bound7 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 4000 := by
  have h1 := Real.exp_bound hx (n := 7) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by simpa using hx) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  rw [abs_neg] at h2
  rw [Real.sinh_eq]
  have h0 : 0 ≤ |x| ^ 7 := by positivity
  rw [abs_le] at h1 h2 ⊢
  norm_num at h1 h2
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The constant-curvature slice: the radial function, the sphere's area and the ball's volume -/

/-- The radial function of the three-dimensional slice of constant curvature `K`:
`S_K(r) = sin(√K r)/√K` (`K > 0`), `r` (`K = 0`), `sinh(√(−K) r)/√(−K)` (`K < 0`). -/
noncomputable def sk (K r : ℝ) : ℝ :=
  if 0 < K then Real.sin (√K * r) / √K
  else if K < 0 then Real.sinh (√(-K) * r) / √(-K) else r

/-- **DEFINITION OF THE MODEL**. The area of the geodesic sphere of radius `r` in the slice
`dr² + S_K(r)² dΩ²`: `4π S_K(r)²`. -/
noncomputable def sphereArea (K r : ℝ) : ℝ := 4 * π * sk K r ^ 2

/-- **DEFINITION OF THE MODEL**. The volume of the geodesic ball of radius `r`:
`∫₀^r 4π S_K(s)² ds`. -/
noncomputable def ballVolume (K r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, sphereArea K s

theorem sk_pos {K : ℝ} (hK : 0 < K) (r : ℝ) : sk K r = Real.sin (√K * r) / √K := by
  simp [sk, hK]

theorem sk_neg {K : ℝ} (hK : K < 0) (r : ℝ) : sk K r = Real.sinh (√(-K) * r) / √(-K) := by
  simp [sk, hK, not_lt.mpr hK.le]

theorem sk_zero (r : ℝ) : sk 0 r = r := by simp [sk]

theorem continuous_sk (K : ℝ) : Continuous (sk K) := by
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · rw [show sk K = fun r => Real.sinh (√(-K) * r) / √(-K) from funext (sk_neg hK)]
    fun_prop
  · rw [show sk 0 = fun r => r from funext sk_zero]; fun_prop
  · rw [show sk K = fun r => Real.sin (√K * r) / √K from funext (sk_pos hK)]
    fun_prop

theorem continuous_sphereArea (K : ℝ) : Continuous (sphereArea K) := by
  unfold sphereArea; have := continuous_sk K; fun_prop

theorem sphereArea_nonneg (K r : ℝ) : 0 ≤ sphereArea K r := by
  unfold sphereArea; positivity

theorem sphereArea_zero (r : ℝ) : sphereArea 0 r = 4 * π * r ^ 2 := by
  simp [sphereArea, sk_zero]

/-- **THEOREM** (closed form, `K > 0`). `A = 2π(1 − cos(2√K r))/K`. -/
theorem sphereArea_pos_closed {K : ℝ} (hK : 0 < K) (r : ℝ) :
    sphereArea K r = 2 * π * (1 - Real.cos (2 * (√K * r))) / K := by
  have hk : √K ^ 2 = K := Real.sq_sqrt hK.le
  have hk0 : √K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  rw [sphereArea, sk_pos hK, div_pow, hk, Real.sin_sq_eq_half_sub]
  field_simp
  ring

/-- **THEOREM** (closed form, `K < 0`). `A = 2π(cosh(2√(−K) r) − 1)/(−K)`. -/
theorem sphereArea_neg_closed {K : ℝ} (hK : K < 0) (r : ℝ) :
    sphereArea K r = 2 * π * (Real.cosh (2 * (√(-K) * r)) - 1) / (-K) := by
  have hk : √(-K) ^ 2 = -K := Real.sq_sqrt (by linarith)
  have hk0 : √(-K) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hK0 : -K ≠ 0 := by linarith
  rw [sphereArea, sk_neg hK, div_pow, hk, Real.cosh_two_mul, Real.cosh_sq]
  field_simp
  ring

/-- **THEOREM** (closed form, `K > 0`). `V = π(2√K r − sin(2√K r))/√K³`. -/
theorem ballVolume_pos_closed {K : ℝ} (hK : 0 < K) (r : ℝ) :
    ballVolume K r = π * (2 * (√K * r) - Real.sin (2 * (√K * r))) / √K ^ 3 := by
  set k := √K with hkdef
  have hk : k ^ 2 = K := Real.sq_sqrt hK.le
  have hk0 : k ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) r, HasDerivAt
      (fun s => π * (2 * (k * s) - Real.sin (2 * (k * s))) / k ^ 3) (sphereArea K s) s := by
    intro s _
    have h1 : HasDerivAt (fun s => 2 * (k * s)) (2 * k) s := by
      simpa using ((hasDerivAt_id s).const_mul k).const_mul 2
    have h2 := (Real.hasDerivAt_sin (2 * (k * s))).comp s h1
    have h3 : HasDerivAt (fun s => π * (2 * (k * s) - Real.sin (2 * (k * s))) / k ^ 3)
        (π * (2 * k - Real.cos (2 * (k * s)) * (2 * k)) / k ^ 3) s :=
      ((h1.sub h2).const_mul π).div_const (k ^ 3)
    convert h3 using 1
    rw [sphereArea_pos_closed hK, ← hkdef]
    clear_value k
    subst hk
    field_simp
  rw [ballVolume, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_sphereArea K).intervalIntegrable _ _)]
  simp

/-- **THEOREM** (closed form, `K < 0`). `V = π(sinh(2√(−K) r) − 2√(−K) r)/√(−K)³`. -/
theorem ballVolume_neg_closed {K : ℝ} (hK : K < 0) (r : ℝ) :
    ballVolume K r = π * (Real.sinh (2 * (√(-K) * r)) - 2 * (√(-K) * r)) / √(-K) ^ 3 := by
  set k := √(-K) with hkdef
  have hk : k ^ 2 = -K := Real.sq_sqrt (by linarith)
  have hk0 : k ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) r, HasDerivAt
      (fun s => π * (Real.sinh (2 * (k * s)) - 2 * (k * s)) / k ^ 3) (sphereArea K s) s := by
    intro s _
    have h1 : HasDerivAt (fun s => 2 * (k * s)) (2 * k) s := by
      simpa using ((hasDerivAt_id s).const_mul k).const_mul 2
    have h2 := (Real.hasDerivAt_sinh (2 * (k * s))).comp s h1
    have h3 : HasDerivAt (fun s => π * (Real.sinh (2 * (k * s)) - 2 * (k * s)) / k ^ 3)
        (π * (Real.cosh (2 * (k * s)) * (2 * k) - 2 * k) / k ^ 3) s :=
      ((h2.sub h1).const_mul π).div_const (k ^ 3)
    convert h3 using 1
    rw [sphereArea_neg_closed hK, ← hkdef, ← hk]
    field_simp
  rw [ballVolume, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_sphereArea K).intervalIntegrable _ _)]
  simp

/-- **THEOREM** (closed form, flat). `V = 4π r³/3`. -/
theorem ballVolume_zero (r : ℝ) : ballVolume 0 r = 4 * π * r ^ 3 / 3 := by
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) r, HasDerivAt (fun s => 4 * π * s ^ 3 / 3)
      (sphereArea 0 s) s := by
    intro s _
    rw [sphereArea_zero]
    convert ((hasDerivAt_pow 3 s).const_mul (4 * π)).div_const 3 using 1
    push_cast; ring
  rw [ballVolume, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_sphereArea 0).intervalIntegrable _ _)]
  simp

/-! ## The area and the volume to order `K²`, with explicit constants -/

theorem abs_le_one_of_sq {y : ℝ} (h : y ^ 2 ≤ 1) : |y| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; exact h

private theorem area_aux_pos {k r : ℝ} (hk : 0 < k) (h : 4 * k ^ 2 * r ^ 2 ≤ 1) :
    |(Real.sin (k * r) / k) ^ 2 - (r ^ 2 - k ^ 2 * r ^ 4 / 3)| ≤ (k ^ 2) ^ 2 * r ^ 6 / 15 := by
  set y := 2 * (k * r) with hy
  have hy1 : |y| ≤ 1 := abs_le_one_of_sq (by rw [hy]; nlinarith)
  have hb := cos_bound6 hy1
  have hk2 : 0 < 2 * k ^ 2 := by positivity
  have id : (Real.sin (k * r) / k) ^ 2 - (r ^ 2 - k ^ 2 * r ^ 4 / 3) =
      -(Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)) / (2 * k ^ 2) := by
    rw [div_pow, Real.sin_sq_eq_half_sub, hy]
    field_simp
    ring
  rw [id, abs_div, abs_neg, abs_of_pos hk2, div_le_iff₀ hk2]
  calc _ ≤ y ^ 6 / 600 := hb
    _ = 64 * (k ^ 6 * r ^ 6) / 600 := by rw [hy]; ring
    _ ≤ 80 * (k ^ 6 * r ^ 6) / 600 := by gcongr; norm_num
    _ = (k ^ 2) ^ 2 * r ^ 6 / 15 * (2 * k ^ 2) := by ring

private theorem area_aux_neg {k r : ℝ} (hk : 0 < k) (h : 4 * k ^ 2 * r ^ 2 ≤ 1) :
    |(Real.sinh (k * r) / k) ^ 2 - (r ^ 2 + k ^ 2 * r ^ 4 / 3)| ≤ (k ^ 2) ^ 2 * r ^ 6 / 15 := by
  set y := 2 * (k * r) with hy
  have hy1 : |y| ≤ 1 := abs_le_one_of_sq (by rw [hy]; nlinarith)
  have hb := cosh_bound6 hy1
  have hk2 : 0 < 2 * k ^ 2 := by positivity
  have hsq : Real.sinh (k * r) ^ 2 = (Real.cosh y - 1) / 2 := by
    rw [hy, Real.cosh_two_mul, Real.cosh_sq]; ring
  have id : (Real.sinh (k * r) / k) ^ 2 - (r ^ 2 + k ^ 2 * r ^ 4 / 3) =
      (Real.cosh y - (1 + y ^ 2 / 2 + y ^ 4 / 24)) / (2 * k ^ 2) := by
    rw [div_pow, hsq, hy]
    field_simp
    ring
  rw [id, abs_div, abs_of_pos hk2, div_le_iff₀ hk2]
  calc _ ≤ y ^ 6 / 600 := hb
    _ = 64 * (k ^ 6 * r ^ 6) / 600 := by rw [hy]; ring
    _ ≤ 80 * (k ^ 6 * r ^ 6) / 600 := by gcongr; norm_num
    _ = (k ^ 2) ^ 2 * r ^ 6 / 15 * (2 * k ^ 2) := by ring

/-- **THEOREM** (the sphere's area to order `K²`). For `4|K| r² ≤ 1`:
`|S_K(r)² − (r² − K r⁴/3)| ≤ K² r⁶/15`, i.e. `A = 4π r² (1 − K r²/3) + O(K² r⁶)`. -/
theorem sk_sq_bound {K r : ℝ} (h : 4 * |K| * r ^ 2 ≤ 1) :
    |sk K r ^ 2 - (r ^ 2 - K * r ^ 4 / 3)| ≤ K ^ 2 * r ^ 6 / 15 := by
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · have hk : 0 < √(-K) := Real.sqrt_pos.mpr (by linarith)
    have hk2 : √(-K) ^ 2 = -K := Real.sq_sqrt (by linarith)
    have := area_aux_neg hk (r := r) (by rw [hk2, ← abs_of_neg hK]; exact h)
    rw [hk2] at this
    rw [sk_neg hK]
    convert this using 2 <;> ring
  · simp [sk_zero]
  · have hk : 0 < √K := Real.sqrt_pos.mpr hK
    have hk2 : √K ^ 2 = K := Real.sq_sqrt hK.le
    have := area_aux_pos hk (r := r) (by rw [hk2, ← abs_of_pos hK]; exact h)
    rw [hk2] at this
    rw [sk_pos hK]
    exact this

private theorem volume_aux_pos {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (h : 4 * k ^ 2 * r ^ 2 ≤ 1) :
    |3 * (π * (2 * (k * r) - Real.sin (2 * (k * r))) / k ^ 3) / (4 * π) -
      (r ^ 3 - k ^ 2 * r ^ 5 / 5)| ≤ (k ^ 2) ^ 2 * r ^ 7 / 40 := by
  set y := 2 * (k * r) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : |y| ≤ 1 := abs_le_one_of_sq (by rw [hy]; nlinarith)
  have hb := sin_bound7 hy1
  rw [abs_of_nonneg hy0] at hb
  have hk3 : 0 < 4 * k ^ 3 := by positivity
  have id : 3 * (π * (y - Real.sin y) / k ^ 3) / (4 * π) - (r ^ 3 - k ^ 2 * r ^ 5 / 5) =
      -(3 * (Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120))) / (4 * k ^ 3) := by
    rw [hy]
    field_simp
    ring
  rw [id, abs_div, abs_neg, abs_mul, abs_of_pos hk3, div_le_iff₀ hk3, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  calc 3 * |Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120)| ≤ 3 * (y ^ 7 / 4000) := by gcongr
    _ = 384 * (k ^ 7 * r ^ 7) / 4000 := by rw [hy]; ring
    _ ≤ 400 * (k ^ 7 * r ^ 7) / 4000 := by gcongr; norm_num
    _ = (k ^ 2) ^ 2 * r ^ 7 / 40 * (4 * k ^ 3) := by ring

private theorem volume_aux_neg {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (h : 4 * k ^ 2 * r ^ 2 ≤ 1) :
    |3 * (π * (Real.sinh (2 * (k * r)) - 2 * (k * r)) / k ^ 3) / (4 * π) -
      (r ^ 3 + k ^ 2 * r ^ 5 / 5)| ≤ (k ^ 2) ^ 2 * r ^ 7 / 40 := by
  set y := 2 * (k * r) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : |y| ≤ 1 := abs_le_one_of_sq (by rw [hy]; nlinarith)
  have hb := sinh_bound7 hy1
  rw [abs_of_nonneg hy0] at hb
  have hk3 : 0 < 4 * k ^ 3 := by positivity
  have id : 3 * (π * (Real.sinh y - y) / k ^ 3) / (4 * π) - (r ^ 3 + k ^ 2 * r ^ 5 / 5) =
      (3 * (Real.sinh y - (y + y ^ 3 / 6 + y ^ 5 / 120))) / (4 * k ^ 3) := by
    rw [hy]
    field_simp
    ring
  rw [id, abs_div, abs_mul, abs_of_pos hk3, div_le_iff₀ hk3, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  calc 3 * |Real.sinh y - (y + y ^ 3 / 6 + y ^ 5 / 120)| ≤ 3 * (y ^ 7 / 4000) := by gcongr
    _ = 384 * (k ^ 7 * r ^ 7) / 4000 := by rw [hy]; ring
    _ ≤ 400 * (k ^ 7 * r ^ 7) / 4000 := by gcongr; norm_num
    _ = (k ^ 2) ^ 2 * r ^ 7 / 40 * (4 * k ^ 3) := by ring

/-- **THEOREM** (the ball's volume to order `K²`). For `0 ≤ r`, `4|K| r² ≤ 1`:
`|3V/(4π) − (r³ − K r⁵/5)| ≤ K² r⁷/40`, i.e. `V = (4π r³/3)(1 − K r²/5) + O(K² r⁷)`. -/
theorem ballVolume_bound {K r : ℝ} (hr : 0 ≤ r) (h : 4 * |K| * r ^ 2 ≤ 1) :
    |3 * ballVolume K r / (4 * π) - (r ^ 3 - K * r ^ 5 / 5)| ≤ K ^ 2 * r ^ 7 / 40 := by
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · have hk : 0 < √(-K) := Real.sqrt_pos.mpr (by linarith)
    have hk2 : √(-K) ^ 2 = -K := Real.sq_sqrt (by linarith)
    have := volume_aux_neg hk hr (by rw [hk2, ← abs_of_neg hK]; exact h)
    rw [hk2] at this
    rw [ballVolume_neg_closed hK, mul_div_assoc]
    convert this using 2 <;> ring
  · rw [ballVolume_zero]; field_simp; simp
  · have hk : 0 < √K := Real.sqrt_pos.mpr hK
    have hk2 : √K ^ 2 = K := Real.sq_sqrt hK.le
    have := volume_aux_pos hk hr (by rw [hk2, ← abs_of_pos hK]; exact h)
    rw [hk2] at this
    rw [ballVolume_pos_closed hK]
    exact this

/-! ## Fixed volume: the algebra -/

/-- **THEOREM** (the fixed-volume step, in units of the curved ball's radius). With `u = K r²`,
`α = A/(4π r²)`, `ω = 3V/(4π r³)` and `t = ℓ/r` (the flat ball of the same volume has radius `ℓ`,
so `t³ = ω`): if `|u| ≤ 1/4`, `|α − (1 − u/3)| ≤ u²/15` and `|ω − (1 − u/5)| ≤ u²/40`, then
`|α − t² + (u/5) t⁴| ≤ u²/4`, and `49/50 ≤ t`. -/
theorem fixed_volume_core {u α ω t : ℝ} (hu : |u| ≤ 1 / 4) (hα : |α - (1 - u / 3)| ≤ u ^ 2 / 15)
    (hω : |ω - (1 - u / 5)| ≤ u ^ 2 / 40) (ht : 0 ≤ t) (htω : t ^ 3 = ω) :
    |α - t ^ 2 + u / 5 * t ^ 4| ≤ u ^ 2 / 4 ∧ 49 / 50 ≤ t := by
  have hu' := abs_le.mp hu
  have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
  have hu2' : 0 ≤ u ^ 2 := sq_nonneg u
  have hω' := abs_le.mp hω
  have hωlo : 948 / 1000 ≤ ω := by linarith
  have hωhi : ω ≤ 1052 / 1000 := by linarith
  have htlo : 49 / 50 ≤ t := by
    by_contra hc
    replace hc := not_le.mp hc
    have : t ^ 3 < (49 / 50) ^ 3 := pow_lt_pow_left₀ hc ht (by norm_num)
    norm_num at this; linarith
  have hthi : t ≤ 51 / 50 := by
    by_contra hc
    replace hc := not_le.mp hc
    have : (51 / 50 : ℝ) ^ 3 < t ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    norm_num at this; linarith
  refine ⟨?_, htlo⟩
  set m := 1 - 2 * u / 15 with hm
  have hmlo : 29 / 30 ≤ m := by rw [hm]; linarith
  -- `|ω² − m³| ≤ u²/14`
  set δ := ω - (1 - u / 5) with hδ
  have hD : ω ^ 2 - m ^ 3 = δ * (ω + 1 - u / 5) + u ^ 2 * (-1 / 75 + 8 * u / 3375) := by
    rw [hδ, hm]; ring
  have h1 : |δ * (ω + 1 - u / 5)| ≤ u ^ 2 / 40 * (211 / 100) := by
    rw [abs_mul]
    apply mul_le_mul hω _ (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> linarith
  have h2 : |u ^ 2 * (-1 / 75 + 8 * u / 3375)| ≤ u ^ 2 * (1 / 75 + 2 / 3375) := by
    rw [abs_mul, abs_of_nonneg hu2']
    apply mul_le_mul_of_nonneg_left _ hu2'
    rw [abs_le]; constructor <;> linarith
  have hDb : |ω ^ 2 - m ^ 3| ≤ u ^ 2 / 14 := by
    rw [hD]
    calc _ ≤ |δ * (ω + 1 - u / 5)| + |u ^ 2 * (-1 / 75 + 8 * u / 3375)| := abs_add_le _ _
      _ ≤ u ^ 2 / 40 * (211 / 100) + u ^ 2 * (1 / 75 + 2 / 3375) := add_le_add h1 h2
      _ ≤ u ^ 2 / 14 := by linarith
  -- `|t² − m| ≤ u²/13`
  have hQ : (93 / 100 : ℝ) ≤ t ^ 4 + t ^ 2 * m + m ^ 2 := by
    have : (0 : ℝ) ≤ t ^ 4 + t ^ 2 * m := by
      have : 0 ≤ m := by linarith
      positivity
    have : (29 / 30 : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) hmlo 2
    norm_num at this
    linarith
  have hfac : ω ^ 2 - m ^ 3 = (t ^ 2 - m) * (t ^ 4 + t ^ 2 * m + m ^ 2) := by
    rw [← htω]; ring
  have htm : |t ^ 2 - m| ≤ u ^ 2 / 13 := by
    have hpos : (0 : ℝ) < t ^ 4 + t ^ 2 * m + m ^ 2 := by linarith
    rw [hfac, abs_mul, abs_of_pos hpos] at hDb
    have : |t ^ 2 - m| * (93 / 100) ≤ u ^ 2 / 14 :=
      le_trans (mul_le_mul_of_nonneg_left hQ (abs_nonneg _)) hDb
    linarith
  -- the combination
  have hsplit : α - t ^ 2 + u / 5 * t ^ 4 =
      (α - (1 - u / 3)) - (t ^ 2 - m) + u / 5 * (((t ^ 2 - m) - 2 * u / 15) * (t ^ 2 + 1)) := by
    rw [hm]; ring
  have ht21 : |(t ^ 2 - m) - 2 * u / 15| ≤ |u| * (1 / 52 + 2 / 15) := by
    calc _ ≤ |t ^ 2 - m| + |2 * u / 15| := abs_sub _ _
      _ ≤ u ^ 2 / 13 + 2 * |u| / 15 := by
          refine add_le_add htm (le_of_eq ?_)
          rw [abs_div, abs_mul]; norm_num
      _ ≤ |u| * (1 / 52 + 2 / 15) := by
          have : u ^ 2 = |u| * |u| := by rw [abs_mul_abs_self]; ring
          have hu0 := abs_nonneg u
          have : |u| * |u| ≤ |u| * (1 / 4) := mul_le_mul_of_nonneg_left hu hu0
          rw [‹u ^ 2 = |u| * |u|›]; linarith
  have htp : |t ^ 2 + 1| ≤ 2041 / 1000 := by
    rw [abs_of_pos (by positivity)]
    have : t ^ 2 ≤ (51 / 50) ^ 2 := pow_le_pow_left₀ ht hthi 2
    norm_num at this; linarith
  have h3 : |u / 5 * (((t ^ 2 - m) - 2 * u / 15) * (t ^ 2 + 1))| ≤
      u ^ 2 * ((1 / 52 + 2 / 15) * (2041 / 1000) / 5) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hu0 := abs_nonneg u
    calc |u| / 5 * (|(t ^ 2 - m) - 2 * u / 15| * |t ^ 2 + 1|)
        ≤ |u| / 5 * ((|u| * (1 / 52 + 2 / 15)) * (2041 / 1000)) := by
          gcongr
      _ = (|u| * |u|) * ((1 / 52 + 2 / 15) * (2041 / 1000) / 5) := by ring
      _ = u ^ 2 * ((1 / 52 + 2 / 15) * (2041 / 1000) / 5) := by rw [abs_mul_abs_self]; ring
  rw [hsplit]
  calc _ ≤ |(α - (1 - u / 3)) - (t ^ 2 - m)| + |u / 5 * (((t ^ 2 - m) - 2 * u / 15) * (t ^ 2 + 1))| :=
        abs_add_le _ _
    _ ≤ (|α - (1 - u / 3)| + |t ^ 2 - m|) + |u / 5 * (((t ^ 2 - m) - 2 * u / 15) * (t ^ 2 + 1))| := by
        gcongr; exact abs_sub _ _
    _ ≤ (u ^ 2 / 15 + u ^ 2 / 13) + u ^ 2 * ((1 / 52 + 2 / 15) * (2041 / 1000) / 5) := by
        gcongr
    _ = u ^ 2 * (1 / 15 + 1 / 13 + (1 / 52 + 2 / 15) * (2041 / 1000) / 5) := by ring
    _ ≤ u ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left (by norm_num) hu2'
    _ = u ^ 2 / 4 := by ring

/-! ## The fixed-volume area deficit -/

/-- **THEOREM** (in terms of the curved ball's radius). If the curved ball of radius `r > 0`
(`4|K| r² ≤ 1`) has the volume of the flat ball of radius `ℓ ≥ 0`, then
`|S_K(r)² − ℓ² + (K/5) ℓ⁴| ≤ K² r⁶/4` and `r ≤ (50/49) ℓ`. -/
theorem fixed_volume_radius {K r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ) (h : 4 * |K| * r ^ 2 ≤ 1)
    (hV : ballVolume K r = ballVolume 0 ℓ) :
    |sk K r ^ 2 - ℓ ^ 2 + K / 5 * ℓ ^ 4| ≤ K ^ 2 * r ^ 6 / 4 ∧ r ≤ 50 / 49 * ℓ := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hr3 : 0 < r ^ 3 := by positivity
  set u := K * r ^ 2 with hu
  have hu1 : |u| ≤ 1 / 4 := by
    rw [hu, abs_mul, abs_of_pos hr2]; linarith
  have hA := sk_sq_bound h
  have hVb := ballVolume_bound hr.le h
  rw [hV, ballVolume_zero] at hVb
  have hα : |sk K r ^ 2 / r ^ 2 - (1 - u / 3)| ≤ u ^ 2 / 15 := by
    have e : sk K r ^ 2 / r ^ 2 - (1 - u / 3) = (sk K r ^ 2 - (r ^ 2 - K * r ^ 4 / 3)) / r ^ 2 := by
      rw [hu]; field_simp
    rw [e, abs_div, abs_of_pos hr2, div_le_iff₀ hr2]
    calc _ ≤ K ^ 2 * r ^ 6 / 15 := hA
      _ = u ^ 2 / 15 * r ^ 2 := by rw [hu]; ring
  have hω : |(ℓ / r) ^ 3 - (1 - u / 5)| ≤ u ^ 2 / 40 := by
    have e : (ℓ / r) ^ 3 - (1 - u / 5) =
        (3 * (4 * π * ℓ ^ 3 / 3) / (4 * π) - (r ^ 3 - K * r ^ 5 / 5)) / r ^ 3 := by
      rw [hu]; field_simp
    rw [e, abs_div, abs_of_pos hr3, div_le_iff₀ hr3]
    calc _ ≤ K ^ 2 * r ^ 7 / 40 := hVb
      _ = u ^ 2 / 40 * r ^ 3 := by rw [hu]; ring
  obtain ⟨hcore, ht⟩ := fixed_volume_core hu1 hα hω (by positivity) rfl
  refine ⟨?_, ?_⟩
  · have e : sk K r ^ 2 - ℓ ^ 2 + K / 5 * ℓ ^ 4 =
        (sk K r ^ 2 / r ^ 2 - (ℓ / r) ^ 2 + u / 5 * (ℓ / r) ^ 4) * r ^ 2 := by
      rw [hu]; field_simp
    rw [e, abs_mul, abs_of_pos hr2]
    calc _ ≤ u ^ 2 / 4 * r ^ 2 := mul_le_mul_of_nonneg_right hcore hr2.le
      _ = K ^ 2 * r ^ 6 / 4 := by rw [hu]; ring
  · rw [le_div_iff₀ hr] at ht; linarith

/-- **THEOREM**. `Ω₂ = unitSphereArea 3 = 4π`. -/
theorem unitSphereArea_three : unitSphereArea 3 = 4 * π := by
  have hG : Real.Gamma ((3 : ℕ) / 2 : ℝ) = √π / 2 := by
    rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hp : π ^ ((3 : ℕ) / 2 : ℝ) = π * √π := by
    rw [show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  rw [unitSphereArea, hG, hp]
  field_simp
  norm_num

/-- **THEOREM**. Jacobson's coefficient at `d = 4`: `Ω₂ ℓ⁴/(4² − 1) = 4π ℓ⁴/15`. -/
theorem areaDeficitCoefficient_four (ℓ : ℝ) : areaDeficitCoefficient 4 ℓ = 4 * π * ℓ ^ 4 / 15 := by
  rw [areaDeficitCoefficient, show (4 : ℕ) - 1 = 3 from rfl, unitSphereArea_three]
  norm_num

/-- `ballVolume K` is continuous. -/
theorem continuous_ballVolume (K : ℝ) : Continuous (ballVolume K) :=
  intervalIntegral.continuous_primitive
    (fun a b => (continuous_sphereArea K).intervalIntegrable a b) 0

/-- **THEOREM**. The volume grows with the radius. -/
theorem ballVolume_mono (K : ℝ) {a b : ℝ} (hab : a ≤ b) : ballVolume K a ≤ ballVolume K b := by
  have hi := fun x y => (continuous_sphereArea K).intervalIntegrable (μ := MeasureTheory.volume) x y
  have e := intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
  have : 0 ≤ ∫ s in a..b, sphereArea K s :=
    intervalIntegral.integral_nonneg hab (fun s _ => sphereArea_nonneg K s)
  unfold ballVolume; linarith

/-- The volume at `r = 2ℓ` exceeds the flat ball's of radius `ℓ` when `16|K|ℓ² ≤ 1`. -/
theorem ballVolume_two_gt {K ℓ : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K| * ℓ ^ 2 ≤ 1) :
    ballVolume 0 ℓ < ballVolume K (2 * ℓ) := by
  have h4 : 4 * |K| * (2 * ℓ) ^ 2 ≤ 1 := by nlinarith
  have hb := abs_le.mp (ballVolume_bound (by positivity : (0 : ℝ) ≤ 2 * ℓ) h4)
  rw [ballVolume_zero]
  have hℓ3 : 0 < ℓ ^ 3 := by positivity
  have hK1 : |K| * ℓ ^ 2 ≤ 1 / 16 := by linarith
  have hK0 := abs_nonneg K
  have hKℓ5 : K * ℓ ^ 5 ≤ ℓ ^ 3 / 16 := by
    have : K * ℓ ^ 5 ≤ |K| * ℓ ^ 2 * ℓ ^ 3 := by
      rw [show |K| * ℓ ^ 2 * ℓ ^ 3 = |K| * ℓ ^ 5 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    nlinarith
  have hK2ℓ7 : K ^ 2 * ℓ ^ 7 ≤ ℓ ^ 3 / 256 := by
    have : K ^ 2 * ℓ ^ 7 = (|K| * ℓ ^ 2) ^ 2 * ℓ ^ 3 := by rw [mul_pow, sq_abs]; ring
    rw [this]
    have : (|K| * ℓ ^ 2) ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
    nlinarith
  have hπ := Real.pi_pos
  have key : ℓ ^ 3 < 3 * ballVolume K (2 * ℓ) / (4 * π) := by nlinarith
  rw [lt_div_iff₀ (by positivity)] at key
  linarith

/-- **THEOREM** (existence). For `ℓ > 0`, `16|K|ℓ² ≤ 1`, a ball of the curved slice has the volume
of the flat ball of radius `ℓ`, with radius in `(0, 2ℓ)`. -/
theorem exists_fixed_volume {K ℓ : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K| * ℓ ^ 2 ≤ 1) :
    ∃ r, 0 ≤ r ∧ ballVolume K r = ballVolume 0 ℓ := by
  have h0 : ballVolume K 0 = 0 := by simp [ballVolume]
  have hpos : 0 ≤ ballVolume 0 ℓ := by rw [ballVolume_zero]; positivity
  have hmem : ballVolume 0 ℓ ∈ Set.Icc (ballVolume K 0) (ballVolume K (2 * ℓ)) :=
    ⟨by rw [h0]; exact hpos, (ballVolume_two_gt hℓ hK).le⟩
  obtain ⟨r, hr, hrV⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * ℓ)
    (continuous_ballVolume K).continuousOn hmem
  exact ⟨r, hr.1, hrV⟩

/-- **THEOREM** (every such ball is small). If `ballVolume K r = ballVolume 0 ℓ`, `0 ≤ r`, `ℓ > 0`,
`16|K|ℓ² ≤ 1`, then `0 < r < 2ℓ`. -/
theorem fixed_volume_radius_lt {K ℓ r : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K| * ℓ ^ 2 ≤ 1) (hr : 0 ≤ r)
    (hV : ballVolume K r = ballVolume 0 ℓ) : 0 < r ∧ r < 2 * ℓ := by
  refine ⟨lt_of_le_of_ne hr fun h => ?_, lt_of_not_ge fun h => ?_⟩
  · subst h
    have : ballVolume K 0 = 0 := by simp [ballVolume]
    rw [this, ballVolume_zero] at hV
    have : 0 < 4 * π * ℓ ^ 3 / 3 := by positivity
    linarith
  · have := ballVolume_mono K h
    have := ballVolume_two_gt hℓ hK
    linarith

/-- **THEOREM** (the fixed-volume area deficit of a small ball, `D = 3`, with an explicit error).
For the slice of constant curvature `K`, a ball of radius `ℓ > 0` with `16|K|ℓ² ≤ 1`, and any ball
`r ≥ 0` of the curved slice with the flat ball's volume:
`|δA + (Ω₂ ℓ⁴/15)(3K)| ≤ (6π/5) K² ℓ⁶`, `δA = A_K(r) − A_flat(ℓ)`, where `Ω₂ ℓ⁴/15` is
`areaDeficitCoefficient 4 ℓ`. -/
theorem area_deficit_bound {K ℓ r : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K| * ℓ ^ 2 ≤ 1) (hr : 0 ≤ r)
    (hV : ballVolume K r = ballVolume 0 ℓ) :
    |(sphereArea K r - sphereArea 0 ℓ) + areaDeficitCoefficient 4 ℓ * (3 * K)| ≤
      6 * π / 5 * (K ^ 2 * ℓ ^ 6) := by
  obtain ⟨hr0, hr2⟩ := fixed_volume_radius_lt hℓ hK hr hV
  have h4 : 4 * |K| * r ^ 2 ≤ 1 := by
    have : r ^ 2 ≤ (2 * ℓ) ^ 2 := pow_le_pow_left₀ hr hr2.le 2
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * |K|)
    nlinarith
  obtain ⟨hb, hrl⟩ := fixed_volume_radius hr0 hℓ.le h4 hV
  have e : (sphereArea K r - sphereArea 0 ℓ) + areaDeficitCoefficient 4 ℓ * (3 * K) =
      4 * π * (sk K r ^ 2 - ℓ ^ 2 + K / 5 * ℓ ^ 4) := by
    rw [areaDeficitCoefficient_four, sphereArea, sphereArea_zero]; ring
  have hr6 : r ^ 6 ≤ (50 / 49 * ℓ) ^ 6 := pow_le_pow_left₀ hr hrl 6
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 4 * π * |sk K r ^ 2 - ℓ ^ 2 + K / 5 * ℓ ^ 4| ≤ 4 * π * (K ^ 2 * r ^ 6 / 4) := by gcongr
    _ ≤ 4 * π * (K ^ 2 * (50 / 49 * ℓ) ^ 6 / 4) := by gcongr
    _ ≤ 6 * π / 5 * (K ^ 2 * ℓ ^ 6) := by
        have hπ := Real.pi_pos
        have : 0 ≤ π * (K ^ 2 * ℓ ^ 6) := by positivity
        have e2 : 4 * π * (K ^ 2 * (50 / 49 * ℓ) ^ 6 / 4) = (50 / 49) ^ 6 * (π * (K ^ 2 * ℓ ^ 6)) := by
          ring
        rw [e2, show 6 * π / 5 * (K ^ 2 * ℓ ^ 6) = 6 / 5 * (π * (K ^ 2 * ℓ ^ 6)) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) this

/-- **THEOREM** (against a curved reference). Two slices, `K` and `K'`, balls `r`, `r'` of each with
the flat volume of radius `ℓ`: `|(A_K(r) − A_{K'}(r')) + (Ω₂ ℓ⁴/15)(3K − 3K')| ≤ (6π/5)(K² + K'²) ℓ⁶`.
With `λ = 3K'` this is Jacobson's deficit against a maximally symmetric reference of curvature `λ`. -/
theorem area_deficit_relative {K K' ℓ r r' : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K| * ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * ℓ ^ 2 ≤ 1) (hr : 0 ≤ r) (hV : ballVolume K r = ballVolume 0 ℓ)
    (hr' : 0 ≤ r') (hV' : ballVolume K' r' = ballVolume 0 ℓ) :
    |(sphereArea K r - sphereArea K' r') + areaDeficitCoefficient 4 ℓ * (3 * K - 3 * K')| ≤
      6 * π / 5 * ((K ^ 2 + K' ^ 2) * ℓ ^ 6) := by
  have h1 := area_deficit_bound hℓ hK hr hV
  have h2 := area_deficit_bound hℓ hK' hr' hV'
  have e : (sphereArea K r - sphereArea K' r') + areaDeficitCoefficient 4 ℓ * (3 * K - 3 * K') =
      ((sphereArea K r - sphereArea 0 ℓ) + areaDeficitCoefficient 4 ℓ * (3 * K)) -
      ((sphereArea K' r' - sphereArea 0 ℓ) + areaDeficitCoefficient 4 ℓ * (3 * K')) := by ring
  rw [e]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 6 * π / 5 * (K ^ 2 * ℓ ^ 6) + 6 * π / 5 * (K' ^ 2 * ℓ ^ 6) := add_le_add h1 h2
    _ = _ := by ring

/-- The radius of a ball of the curved slice with the volume of the flat ball of radius `ℓ`
(a choice; `0` if there is none). -/
noncomputable def fixedVolumeRadius (K ℓ : ℝ) : ℝ :=
  open Classical in if h : ∃ r, 0 ≤ r ∧ ballVolume K r = ballVolume 0 ℓ then h.choose else 0

/-- **THEOREM** (the limit). For fixed `K`, as `ℓ → 0⁺`,
`δA/ℓ⁴ → −(Ω₂/15) · 3K`, with `δA` the fixed-volume area change and `3K = G₀₀`. -/
theorem tendsto_area_deficit (K : ℝ) :
    Filter.Tendsto (fun ℓ => (sphereArea K (fixedVolumeRadius K ℓ) - sphereArea 0 ℓ) / ℓ ^ 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(unitSphereArea 3 / 15) * (3 * K))) := by
  rw [unitSphereArea_three]
  have hev : ∀ᶠ ℓ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖(sphereArea K (fixedVolumeRadius K ℓ) - sphereArea 0 ℓ) / ℓ ^ 4 - -(4 * π / 15) * (3 * K)‖
        ≤ 6 * π / 5 * K ^ 2 * ℓ ^ 2 := by
    have hsmall : ∀ᶠ ℓ in nhds (0 : ℝ), 16 * |K| * ℓ ^ 2 < 1 := by
      have : Continuous fun ℓ : ℝ => 16 * |K| * ℓ ^ 2 := by fun_prop
      exact this.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsmall] with ℓ hℓ hs
    have hℓ : 0 < ℓ := hℓ
    have hex := exists_fixed_volume hℓ hs.le
    have hspec : 0 ≤ fixedVolumeRadius K ℓ ∧
        ballVolume K (fixedVolumeRadius K ℓ) = ballVolume 0 ℓ := by
      unfold fixedVolumeRadius; simp only [hex, ↓reduceDIte]; exact hex.choose_spec
    have hb := area_deficit_bound hℓ hs.le hspec.1 hspec.2
    rw [areaDeficitCoefficient_four] at hb
    have hℓ4 : 0 < ℓ ^ 4 := by positivity
    have e : (sphereArea K (fixedVolumeRadius K ℓ) - sphereArea 0 ℓ) / ℓ ^ 4 -
        -(4 * π / 15) * (3 * K) =
        ((sphereArea K (fixedVolumeRadius K ℓ) - sphereArea 0 ℓ) + 4 * π * ℓ ^ 4 / 15 * (3 * K)) /
          ℓ ^ 4 := by
      field_simp; ring
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hℓ4, div_le_iff₀ hℓ4]
    calc _ ≤ _ := hb
      _ = 6 * π / 5 * K ^ 2 * ℓ ^ 2 * ℓ ^ 4 := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hev ?_
  have : Filter.Tendsto (fun ℓ : ℝ => 6 * π / 5 * K ^ 2 * ℓ ^ 2) (nhds 0) (nhds 0) := by
    have hc : Continuous fun ℓ : ℝ => 6 * π / 5 * K ^ 2 * ℓ ^ 2 := by fun_prop
    simpa using hc.tendsto 0
  exact this.mono_left nhdsWithin_le_nhds

end Unification.Geometry.SmallBall

#print axioms Unification.Geometry.SmallBall.cos_bound6
#print axioms Unification.Geometry.SmallBall.sin_bound7
#print axioms Unification.Geometry.SmallBall.cosh_bound6
#print axioms Unification.Geometry.SmallBall.sinh_bound7
#print axioms Unification.Geometry.SmallBall.sk_pos
#print axioms Unification.Geometry.SmallBall.sk_neg
#print axioms Unification.Geometry.SmallBall.sk_zero
#print axioms Unification.Geometry.SmallBall.continuous_sk
#print axioms Unification.Geometry.SmallBall.continuous_sphereArea
#print axioms Unification.Geometry.SmallBall.sphereArea_nonneg
#print axioms Unification.Geometry.SmallBall.sphereArea_zero
#print axioms Unification.Geometry.SmallBall.sphereArea_pos_closed
#print axioms Unification.Geometry.SmallBall.sphereArea_neg_closed
#print axioms Unification.Geometry.SmallBall.ballVolume_pos_closed
#print axioms Unification.Geometry.SmallBall.ballVolume_neg_closed
#print axioms Unification.Geometry.SmallBall.ballVolume_zero
#print axioms Unification.Geometry.SmallBall.abs_le_one_of_sq
#print axioms Unification.Geometry.SmallBall.sk_sq_bound
#print axioms Unification.Geometry.SmallBall.ballVolume_bound
#print axioms Unification.Geometry.SmallBall.fixed_volume_core
#print axioms Unification.Geometry.SmallBall.fixed_volume_radius
#print axioms Unification.Geometry.SmallBall.unitSphereArea_three
#print axioms Unification.Geometry.SmallBall.areaDeficitCoefficient_four
#print axioms Unification.Geometry.SmallBall.continuous_ballVolume
#print axioms Unification.Geometry.SmallBall.ballVolume_mono
#print axioms Unification.Geometry.SmallBall.ballVolume_two_gt
#print axioms Unification.Geometry.SmallBall.exists_fixed_volume
#print axioms Unification.Geometry.SmallBall.fixed_volume_radius_lt
#print axioms Unification.Geometry.SmallBall.area_deficit_bound
#print axioms Unification.Geometry.SmallBall.area_deficit_relative
#print axioms Unification.Geometry.SmallBall.tendsto_area_deficit
