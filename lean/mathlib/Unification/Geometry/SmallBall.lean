import Unification.EntanglementEquilibrium
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Taylor bounds for `cos`, `sin`, `cosh`, `sinh` one order past Mathlib's

Mathlib's `Real.cos_bound` and `Real.sin_bound` stop at `x⁴` and `x⁵`. The fixed-volume area
deficit of a small ball needs one more order of each, with explicit constants, for `|x| ≤ 1`.
All four follow from `Complex.exp_bound` / `Real.exp_bound` as in Mathlib.
-/

namespace Unification.Geometry.SmallBall

open Real Finset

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

end Unification.Geometry.SmallBall
