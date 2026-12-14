import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Onset order and coherence tails

Participation density `ρ` on log-depth `u ≥ 0`. Coherence `Z(t) = ∫₀^∞ ρ(u) e^{itu} du`;
potential at distance `r` is proportional to `−|Z(r/a)|`.

**THESIS.** `d = k + 3` matches potential `∝ 1/r^{d−2}` to tail `∝ 1/t^{k+1}` (`dim_of_onset_order`); power
only, not isotropy. Three dimensions ↔ plain step onset.

Every analytic statement is proved directly from Mathlib:
- `step_onset_exact` and `step_onset_abs`: exact Laplace/Fourier integral and modulus for a step
  onset `λ e^{−λu}` on `(0, ∞)`.
- `polynomial_onset_exact`, `polynomial_onset_abs`, `polynomial_onset_abs_le`, and
  `polynomial_onset_tail` / `polynomial_onset_tail_ratio`: exact integral `(λ/(λ − it))^{k+1}`,
  modulus `(1 + t²/λ²)^{−(k+1)/2}`, and algebraic tail `(λ/|t|)^{k+1}` for order-`k` onset.
- `tail_set_by_onset_jump`: integration by parts on `(0, ∞)` plus the Riemann–Lebesgue lemma
  proving `|Z(t)| · |t| → |ρ(0⁺)|` for any integrable density with integrable derivative.
- `gaussian_blurred_onset_exact` and `gaussian_blurred_onset_strip`: full-line Gaussian blur
  `e^{−u²/2}` on `ℝ` achieves an exponential Yukawa envelope (whereas truncating the same Gaussian
  sharply at `u = 0` restores a `1/|t|` algebraic tail, `gaussian_halfline_onset_tail`).
- `dim_of_onset_order` and `range_bound_from_carrier_mass`: algebraic dimension matching and
  Yukawa carrier-mass range bound.
-/

namespace Unification.OnsetOrderLaw

open MeasureTheory Complex Real Set Filter
open scoped Topology BigOperators

noncomputable section

/-- Half-line coherence integral `Z(t) = ∫₀^∞ ρ(u) e^{itu} du` for a sharp onset at `u = 0`. -/
noncomputable def coherenceZ (ρ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ρ u * Complex.exp (Complex.I * t * u)

/-- Full-line coherence integral `∫_{-∞}^{∞} ρ(u) e^{itu} du`, used when an onset is blurred
across `u = 0`. Agrees with `coherenceZ` whenever `ρ` vanishes for `u ≤ 0`. -/
noncomputable def coherenceZFull (ρ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, ρ u * Complex.exp (Complex.I * t * u)

noncomputable def coherenceAbs (ρ : ℝ → ℂ) (t : ℝ) : ℝ := ‖coherenceZ ρ t‖

noncomputable def stepDensity (lam : ℝ) (u : ℝ) : ℝ := lam * Real.exp (-lam * u)

noncomputable def polynomialOnsetDensity (lam : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  lam ^ (k + 1) * u ^ k * Real.exp (-lam * u) / Nat.factorial k

noncomputable def yukawaRange (a w : ℝ) : ℝ := a / w

noncomputable def gaussianOnsetDensity (u : ℝ) : ℝ := Real.exp (-u ^ 2 / 2)

theorem coherenceZFull_eq_coherenceZ {ρ : ℝ → ℂ} (hρ : ∀ u ≤ (0 : ℝ), ρ u = 0) (t : ℝ) :
    coherenceZFull ρ t = coherenceZ ρ t := by
  rw [coherenceZFull, coherenceZ, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1 with u
  by_cases hu : 0 < u
  · simp [Set.indicator_of_mem (mem_Ioi.mpr hu)]
  · rw [Set.indicator_of_notMem hu, hρ u (not_lt.mp hu), zero_mul]

private lemma integral_cexp_neg_smul_Ioi {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-s * u) = (1 : ℂ) / s := by
  have ha : (-s).re < 0 := by rw [Complex.neg_re]; exact neg_lt.mpr hs
  calc
    _ = ∫ u in Ioi (0 : ℝ), Complex.exp ((-s) * u) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [neg_mul]
    _ = (1 : ℂ) / s := by
      simpa [Complex.exp_zero] using integral_exp_mul_complex_Ioi ha 0

private lemma norm_lam_div_lam_sub_mul_I {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ‖(lam : ℂ) / ((lam : ℂ) - t * Complex.I)‖ = 1 / Real.sqrt (1 + t ^ 2 / lam ^ 2) := by
  have hns : Complex.normSq ((lam : ℂ) - t * Complex.I) = lam ^ 2 * (1 + t ^ 2 / lam ^ 2) := by
    rw [Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      sub_im, mul_im, add_zero, zero_sub]
    field_simp [hlam.ne']
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam.le, Complex.norm_def, hns,
    Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  field_simp [hlam.ne']

/-- Step onset: `∫₀^∞ λ e^{-λu} e^{itu} du = λ/(λ - it)` (Plummer). -/
theorem step_onset_exact {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    coherenceZ (fun u => (stepDensity lam u : ℂ)) t = (lam : ℂ) / (lam - t * Complex.I) := by
  let s : ℂ := (lam : ℂ) - t * Complex.I
  have hs : 0 < s.re := by simp [s, hlam]
  have hint : ∀ u : ℝ,
      (stepDensity lam u : ℂ) * Complex.exp (Complex.I * t * u) =
        (lam : ℂ) * Complex.exp (-s * u) := by
    intro u
    simp only [stepDensity, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, s]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [coherenceZ]
  simp_rw [hint]
  rw [integral_const_mul, integral_cexp_neg_smul_Ioi hs, mul_one_div]

/-- Exact modulus for a step onset: `|Z(t)| = 1 / √(1 + t²/λ²)`. -/
theorem step_onset_abs {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    coherenceAbs (fun u => (stepDensity lam u : ℂ)) t =
      1 / Real.sqrt (1 + t ^ 2 / lam ^ 2) := by
  rw [coherenceAbs, step_onset_exact hlam t, norm_lam_div_lam_sub_mul_I hlam t]

private lemma tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => u ^ n * Real.exp (-a * u)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (a * u) ^ n * Real.exp (-(a * u))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (Filter.Tendsto.const_mul_atTop ha tendsto_id)
  have h2 : Tendsto (fun u : ℝ => (a ^ n)⁻¹ * ((a * u) ^ n * Real.exp (-(a * u)))) atTop (𝓝 0) := by
    simpa using h1.const_mul (a ^ n)⁻¹
  refine h2.congr fun u => ?_
  have han : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
  rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ han, neg_mul]

private lemma pow_mul_exp_neg_le_factorial_div (n : ℕ) {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ n * Real.exp (-a * u) ≤ (Nat.factorial n : ℝ) / a ^ n := by
  have hsum : (a * u) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (a * u) := by
    have hle := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le hu) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hterm : (a * u) ^ n / (Nat.factorial n : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (a * u) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (mul_nonneg ha.le hu) i)
        (Nat.cast_nonneg _)) hmem
    exact hterm.trans hle
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have han : (0 : ℝ) < a ^ n := pow_pos ha n
  have hexp : 0 < Real.exp (a * u) := Real.exp_pos _
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp han]
  have h1 : (a * u) ^ n ≤ Real.exp (a * u) * (Nat.factorial n : ℝ) :=
    (div_le_iff₀ hfac).mp hsum
  rw [mul_pow] at h1
  nlinarith

private lemma integrableOn_pow_mul_cexp_neg_smul_Ioi (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ n * Complex.exp (-s * u)) (Ioi (0 : ℝ)) := by
  set a : ℝ := s.re / 2
  have ha : 0 < a := half_pos hs
  have hdom : IntegrableOn (fun u : ℝ => ((Nat.factorial n : ℝ) / a ^ n) * Real.exp (-a * u))
      (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hnorm : ‖(u : ℂ) ^ n * Complex.exp (-s * u)‖ = u ^ n * Real.exp (-s.re * u) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0, Complex.norm_exp]
      simp [mul_re, neg_re, ofReal_re, ofReal_im]
    rw [hnorm]
    have hsplit : Real.exp (-s.re * u) = Real.exp (-a * u) * Real.exp (-a * u) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [a]
      ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le_factorial_div n ha hu0)
      (Real.exp_pos _).le

private lemma integral_pow_mul_cexp_neg_smul_Ioi (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ k * Complex.exp (-s * u) =
      (Nat.factorial k : ℂ) / s ^ (k + 1) := by
  have hsne : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  induction k with
  | zero =>
    simpa [Nat.factorial_zero, pow_one] using integral_cexp_neg_smul_Ioi hs
  | succ k ih =>
    let F : ℝ → ℂ := fun u => (u : ℂ) ^ (k + 1) * Complex.exp (-s * u)
    let F' : ℝ → ℂ := fun u =>
      ((k + 1 : ℕ) : ℂ) * ((u : ℂ) ^ k * Complex.exp (-s * u)) -
        s * ((u : ℂ) ^ (k + 1) * Complex.exp (-s * u))
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (F' u) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (u : ℂ) ^ k) u := by
        simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using
          (hasDerivAt_pow (k + 1) u).ofReal_comp
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-s * (x : ℂ)))
          (Complex.exp (-s * (u : ℂ)) * (-s)) u := by
        have hlin : HasDerivAt (fun x : ℝ => -s * (x : ℂ)) (-s) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
        exact hlin.cexp
      convert h1.mul h2 using 1
      dsimp [F']
      ring
    have hF'_int : IntegrableOn F' (Ioi (0 : ℝ)) :=
      ((integrableOn_pow_mul_cexp_neg_smul_Ioi k hs).const_mul ((k + 1 : ℕ) : ℂ)).sub
        ((integrableOn_pow_mul_cexp_neg_smul_Ioi (k + 1) hs).const_mul s)
    have hF_top : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero (k + 1) hs).congr' ?_
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
      dsimp [F]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu, Complex.norm_exp]
      simp [mul_re, neg_re, ofReal_re, ofReal_im]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int hF_top
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsplit : ∫ u in Ioi (0 : ℝ), F' u =
        ((k + 1 : ℕ) : ℂ) * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ k * Complex.exp (-s * u)) -
          s * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (k + 1) * Complex.exp (-s * u)) := by
      dsimp [F']
      rw [integral_sub
        ((integrableOn_pow_mul_cexp_neg_smul_Ioi k hs).const_mul _)
        ((integrableOn_pow_mul_cexp_neg_smul_Ioi (k + 1) hs).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hsplit] at hftc
    have heq : s * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (k + 1) * Complex.exp (-s * u)) =
        ((k + 1 : ℕ) : ℂ) * ((Nat.factorial k : ℂ) / s ^ (k + 1)) := by
      rw [← ih]
      exact (sub_eq_zero.mp hftc).symm
    calc
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (k + 1) * Complex.exp (-s * u)
          = (((k + 1 : ℕ) : ℂ) * ((Nat.factorial k : ℂ) / s ^ (k + 1))) / s :=
            eq_div_of_mul_eq hsne (by rw [mul_comm]; exact heq)
      _ = (Nat.factorial (k + 1) : ℂ) / s ^ (k + 2) := by
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
            field_simp [hsne]
            ring

/-- Exact Laplace/Fourier integral for order-`k` polynomial onset:
`∫₀^∞ (λ^{k+1} u^k e^{-λu} / k!) e^{itu} du = (λ / (λ - it))^{k+1}`. -/
theorem polynomial_onset_exact {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (t : ℝ) :
    coherenceZ (fun u => (polynomialOnsetDensity lam k u : ℂ)) t =
      ((lam : ℂ) / (lam - t * Complex.I)) ^ (k + 1) := by
  let s : ℂ := (lam : ℂ) - t * Complex.I
  have hs : 0 < s.re := by simp [s, hlam]
  have hsne : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hint : ∀ u : ℝ,
      (polynomialOnsetDensity lam k u : ℂ) * Complex.exp (Complex.I * t * u) =
        ((lam : ℂ) ^ (k + 1) / (Nat.factorial k : ℂ)) *
          ((u : ℂ) ^ k * Complex.exp (-s * u)) := by
    intro u
    simp only [polynomialOnsetDensity, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast, s]
    have hexp : Complex.exp (-(lam : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) =
        Complex.exp (-((lam : ℂ) - (t : ℂ) * Complex.I) * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      (lam : ℂ) ^ (k + 1) * (u : ℂ) ^ k * Complex.exp (-(lam : ℂ) * (u : ℂ)) /
          (Nat.factorial k : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
          = ((lam : ℂ) ^ (k + 1) / (Nat.factorial k : ℂ)) *
              ((u : ℂ) ^ k * (Complex.exp (-(lam : ℂ) * (u : ℂ)) *
                Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))) := by ring
      _ = ((lam : ℂ) ^ (k + 1) / (Nat.factorial k : ℂ)) *
            ((u : ℂ) ^ k * Complex.exp (-((lam : ℂ) - (t : ℂ) * Complex.I) * (u : ℂ))) := by
            rw [hexp]
  rw [coherenceZ]
  simp_rw [hint]
  rw [integral_const_mul, integral_pow_mul_cexp_neg_smul_Ioi k hs]
  rw [div_pow]
  dsimp only [s] at hsne ⊢
  field_simp [hfac, hsne]

theorem polynomial_onset_zero_eq_step (lam : ℝ) :
    polynomialOnsetDensity lam 0 = stepDensity lam := by
  funext u
  simp [polynomialOnsetDensity, stepDensity, Nat.factorial_zero, pow_one]

/-- Exact modulus for order-`k` polynomial onset:
`|Z(t)| = (1 + t²/λ²)^{-(k+1)/2}`. -/
theorem polynomial_onset_abs {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (t : ℝ) :
    coherenceAbs (fun u => (polynomialOnsetDensity lam k u : ℂ)) t =
      (1 + t ^ 2 / lam ^ 2) ^ (-((k + 1 : ℝ) / 2)) := by
  have hx : 0 ≤ 1 + t ^ 2 / lam ^ 2 := by positivity
  rw [coherenceAbs, polynomial_onset_exact hlam k t, norm_pow, norm_lam_div_lam_sub_mul_I hlam t,
    Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- Pointwise algebraic tail bound for order-`k` onset: `|Z(t)| ≤ (λ/|t|)^{k+1}` for `t ≠ 0`. -/
theorem polynomial_onset_abs_le {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    coherenceAbs (fun u => (polynomialOnsetDensity lam k u : ℂ)) t ≤ (lam / |t|) ^ (k + 1) := by
  rw [coherenceAbs, polynomial_onset_exact hlam k t, norm_pow, norm_lam_div_lam_sub_mul_I hlam t]
  have htabs : 0 < |t| := abs_pos.mpr ht
  have h1 : |t| / lam ≤ Real.sqrt (1 + t ^ 2 / lam ^ 2) := by
    have hsq : (|t| / lam) ^ 2 = t ^ 2 / lam ^ 2 := by rw [div_pow, sq_abs]
    rw [← Real.sqrt_sq (div_nonneg htabs.le hlam.le), hsq]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : 1 / Real.sqrt (1 + t ^ 2 / lam ^ 2) ≤ lam / |t| := by
    have hpos : 0 < |t| / lam := div_pos htabs hlam
    calc
      1 / Real.sqrt (1 + t ^ 2 / lam ^ 2) ≤ 1 / (|t| / lam) :=
        one_div_le_one_div_of_le hpos h1
      _ = lam / |t| := one_div_div |t| lam
  exact pow_le_pow_left₀ (by positivity) h2 (k + 1)

/-- Exact tail scaling for order-`k` onset: `|Z(t)| · |t|^{k+1} → λ^{k+1}` as `t → ∞`. -/
theorem polynomial_onset_tail {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Tendsto
      (fun t : ℝ => coherenceAbs (fun u => (polynomialOnsetDensity lam k u : ℂ)) t * |t| ^ (k + 1))
      atTop (𝓝 (lam ^ (k + 1))) := by
  have hbase : Tendsto (fun t : ℝ => (1 / Real.sqrt (1 + t ^ 2 / lam ^ 2)) * |t|)
      atTop (𝓝 lam) := by
    have hinv : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hrad : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2 + 1 / lam ^ 2)
        atTop (𝓝 (0 + 1 / lam ^ 2)) := hinv.add tendsto_const_nhds
    have hsqrt : Tendsto (fun t : ℝ => Real.sqrt ((1 : ℝ) / t ^ 2 + 1 / lam ^ 2))
        atTop (𝓝 (Real.sqrt (1 / lam ^ 2))) := by
      simpa using hrad.sqrt
    have hsqrt_val : Real.sqrt (1 / lam ^ 2) = 1 / lam := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hlam.le]
    rw [hsqrt_val] at hsqrt
    have hquot : Tendsto (fun t : ℝ => 1 / Real.sqrt ((1 : ℝ) / t ^ 2 + 1 / lam ^ 2))
        atTop (𝓝 (1 / (1 / lam))) :=
      tendsto_const_nhds.div hsqrt (one_div_ne_zero hlam.ne')
    rw [one_div_one_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have htabs : |t| = t := abs_of_pos ht0
    have hfac : 1 + t ^ 2 / lam ^ 2 = t ^ 2 * ((1 : ℝ) / t ^ 2 + 1 / lam ^ 2) := by
      field_simp [ht0.ne', hlam.ne']
    rw [htabs, hfac, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
    field_simp [ht0.ne']
  have hpow := hbase.pow (k + 1)
  refine hpow.congr fun t => ?_
  rw [coherenceAbs, polynomial_onset_exact hlam k t, norm_pow,
    norm_lam_div_lam_sub_mul_I hlam t, mul_pow]

/-- Ratio form of the order-`k` tail: `|Z(t)| / (λ/|t|)^{k+1} → 1` as `t → ∞`. -/
theorem polynomial_onset_tail_ratio {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Tendsto
      (fun t : ℝ =>
        coherenceAbs (fun u => (polynomialOnsetDensity lam k u : ℂ)) t / (lam / |t|) ^ (k + 1))
      atTop (𝓝 1) := by
  have hlim := (polynomial_onset_tail hlam k).div_const (lam ^ (k + 1))
  rw [div_self (pow_ne_zero (k + 1) hlam.ne')] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have htabs : |t| ≠ 0 := (abs_pos.mpr ht0.ne').ne'
  rw [div_pow, div_div_eq_mul_div, mul_div_assoc]

/-- Riemann–Lebesgue lemma on the half-line `(0, ∞)` for the derivative integral. -/
theorem onset_deriv_riemann_lebesgue (ρ' : ℝ → ℝ) :
    Tendsto (fun t : ℝ =>
      ∫ u in Ioi (0 : ℝ), (ρ' u : ℂ) * Complex.exp (Complex.I * t * u))
      (cocompact ℝ) (𝓝 0) := by
  let f : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun u => (ρ' u : ℂ))
  have hrl : Tendsto (fun w : ℝ => ∫ u : ℝ, Real.fourierChar (-(u * w)) • f u)
      (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_integral_exp_smul_cocompact f
  have hcne : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let φ : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹) hcne
  have hcomp := hrl.comp φ.toCocompactMap.cocompact_tendsto'
  refine hcomp.congr fun t => ?_
  change ∫ u : ℝ, Real.fourierChar (-(u * (-(2 * Real.pi)⁻¹ * t))) • f u =
    ∫ u in Ioi (0 : ℝ), (ρ' u : ℂ) * Complex.exp (Complex.I * t * u)
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1 with u
  rw [Circle.smul_def, Real.fourierChar_apply]
  have harg : 2 * Real.pi * -(u * (-(2 * Real.pi)⁻¹ * t)) = t * u := by
    field_simp [Real.pi_ne_zero]
  have hexp : Complex.exp (↑(2 * Real.pi * -(u * (-(2 * Real.pi)⁻¹ * t))) * Complex.I) =
      Complex.exp (Complex.I * t * u) := by
    rw [harg]
    congr 1
    push_cast
    ring
  rw [hexp]
  dsimp [f]
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · simp [Set.indicator_of_mem hu, mul_comm]
  · simp [Set.indicator_of_notMem hu]

private lemma integrableOn_real_mul_cexp_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (t : ℝ) :
    IntegrableOn (fun u : ℝ => (g u : ℂ) * Complex.exp (Complex.I * t * u)) (Ioi (0 : ℝ)) := by
  refine hg.norm.mono' ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with u
    have hre : (Complex.I * (t : ℂ) * (u : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, hre, Real.exp_zero, mul_one,
      Real.norm_eq_abs]

/-- Integration by parts for `coherenceZ` on `(0, ∞)`. -/
theorem coherenceZ_ibp {ρ ρ' : ℝ → ℝ}
    (hcont : ContinuousWithinAt ρ (Ici 0) 0)
    (hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt ρ (ρ' u) u)
    (hρ : IntegrableOn ρ (Ioi (0 : ℝ)))
    (hρ' : IntegrableOn ρ' (Ioi (0 : ℝ)))
    (t : ℝ) :
    (Complex.I * t) * coherenceZ (fun u => (ρ u : ℂ)) t =
      -(ρ 0 : ℂ) - ∫ u in Ioi (0 : ℝ), (ρ' u : ℂ) * Complex.exp (Complex.I * t * u) := by
  have hρ_zero : Tendsto ρ atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hρ' hρ
  let G : ℝ → ℂ := fun u => (ρ u : ℂ) * Complex.exp (Complex.I * t * u)
  let G' : ℝ → ℂ := fun u =>
    (ρ' u : ℂ) * Complex.exp (Complex.I * t * u) +
      (Complex.I * t) * ((ρ u : ℂ) * Complex.exp (Complex.I * t * u))
  have hG_cont : ContinuousWithinAt G (Ici 0) 0 := by
    have h1 : ContinuousWithinAt (fun u : ℝ => (ρ u : ℂ)) (Ici 0) 0 :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hcont
    have h2 : ContinuousWithinAt (fun u : ℝ => Complex.exp (Complex.I * t * u)) (Ici 0) 0 :=
      (by fun_prop : Continuous fun u : ℝ => Complex.exp (Complex.I * t * u)).continuousWithinAt
    exact h1.mul h2
  have hG_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (G' u) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => (ρ x : ℂ)) (ρ' u : ℂ) u :=
      (hderiv u hu).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * t * (x : ℂ)))
        (Complex.exp (Complex.I * t * (u : ℂ)) * (Complex.I * t)) u := by
      have hlin : HasDerivAt (fun x : ℝ => Complex.I * t * (x : ℂ)) (Complex.I * t) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * t)
      exact hlin.cexp
    convert h1.mul h2 using 1
    dsimp [G']
    ring
  have hG'_int : IntegrableOn G' (Ioi (0 : ℝ)) :=
    (integrableOn_real_mul_cexp_Ioi hρ' t).add
      ((integrableOn_real_mul_cexp_Ioi hρ t).const_mul (Complex.I * t))
  have hG_top : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_lim : Tendsto (fun u : ℝ => ‖ρ u‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hρ_zero
    refine hnorm_lim.congr fun u => ?_
    dsimp [G]
    have hre : (Complex.I * (t : ℂ) * (u : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, hre, Real.exp_zero, mul_one,
      Real.norm_eq_abs]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hG'_int hG_top
  have hG0 : G 0 = (ρ 0 : ℂ) := by simp [G]
  rw [hG0, zero_sub] at hftc
  have hsplit : ∫ u in Ioi (0 : ℝ), G' u =
      (∫ u in Ioi (0 : ℝ), (ρ' u : ℂ) * Complex.exp (Complex.I * t * u)) +
        (Complex.I * t) * coherenceZ (fun u => (ρ u : ℂ)) t := by
    dsimp [G']
    rw [integral_add (integrableOn_real_mul_cexp_Ioi hρ' t)
      ((integrableOn_real_mul_cexp_Ioi hρ t).const_mul _),
      integral_const_mul, coherenceZ]
  rw [hsplit] at hftc
  exact eq_sub_of_add_eq' hftc

/-- Universal step-onset tail law: for any integrable density `ρ` on `(0, ∞)` with continuous
right-hand onset `ρ(0⁺) = ρ 0` and integrable derivative `ρ'`, `|Z(t)| · |t| → |ρ(0)|` as
`t → ∞`. -/
theorem tail_set_by_onset_jump {ρ ρ' : ℝ → ℝ}
    (hcont : ContinuousWithinAt ρ (Ici 0) 0)
    (hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt ρ (ρ' u) u)
    (hρ : IntegrableOn ρ (Ioi (0 : ℝ)))
    (hρ' : IntegrableOn ρ' (Ioi (0 : ℝ))) :
    Tendsto (fun t : ℝ => ‖coherenceZ (fun u => (ρ u : ℂ)) t‖ * |t|) atTop (𝓝 |ρ 0|) := by
  have hrl : Tendsto
      (fun t : ℝ => ∫ u in Ioi (0 : ℝ), (ρ' u : ℂ) * Complex.exp (Complex.I * t * u))
      atTop (𝓝 0) :=
    (onset_deriv_riemann_lebesgue ρ').mono_left atTop_le_cocompact
  have hsub : Tendsto
      (fun t : ℝ => -(ρ 0 : ℂ) -
        ∫ u in Ioi (0 : ℝ), (ρ' u : ℂ) * Complex.exp (Complex.I * t * u))
      atTop (𝓝 (-(ρ 0 : ℂ))) := by
    simpa using tendsto_const_nhds.sub hrl
  have hnorm : Tendsto
      (fun t : ℝ => ‖-(ρ 0 : ℂ) -
        ∫ u in Ioi (0 : ℝ), (ρ' u : ℂ) * Complex.exp (Complex.I * t * u)‖)
      atTop (𝓝 ‖-(ρ 0 : ℂ)‖) := hsub.norm
  have htarget : ‖-(ρ 0 : ℂ)‖ = |ρ 0| := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  rw [htarget] at hnorm
  refine hnorm.congr fun t => ?_
  rw [← coherenceZ_ibp hcont hderiv hρ hρ' t, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_comm]

/-- Exponential Yukawa coherence envelope for a density blurred across `u = 0` on `ℝ`. -/
structure BlurredOnsetStrip (ρ : ℝ → ℂ) (w C : ℝ) : Prop where
  envelope : ∀ t, ‖coherenceZFull ρ t‖ ≤ C * Real.exp (-w * |t|)

theorem blurred_onset_finite_range {ρ : ℝ → ℂ} {w C a : ℝ}
    (_h : BlurredOnsetStrip ρ w C) (hw : 0 < w) (ha : 0 < a) :
    0 < yukawaRange a w := div_pos ha hw

/-- Exact full-line coherence integral for the Gaussian blur `e^{-u²/2}`:
`∫_{-∞}^{∞} e^{-u²/2} e^{itu} du = √(2π) e^{-t²/2}`. -/
theorem gaussian_blurred_onset_exact (t : ℝ) :
    coherenceZFull (fun u => (gaussianOnsetDensity u : ℂ)) t =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2) := by
  have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hfg := fourierIntegral_gaussian hb (t : ℂ)
  have hint : ∀ u : ℝ,
      (gaussianOnsetDensity u : ℂ) * Complex.exp (Complex.I * t * u) =
        Complex.exp (Complex.I * (t : ℂ) * u) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2) := by
    intro u
    simp only [gaussianOnsetDensity, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [mul_comm]
    congr 2
    ring
  rw [coherenceZFull]
  simp_rw [hint]
  rw [hfg]
  have hbase : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  have hsqrt : ((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hnonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hnonneg,
      ← Real.sqrt_eq_rpow]
  have hexp : -(t : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) = -(t : ℂ) ^ 2 / 2 := by ring
  rw [hbase, hsqrt, hexp]

/-- Gaussian blur on `ℝ` satisfies the exponential Yukawa envelope with strip width `w = 1/2`
and prefactor `√(2π) e^{1/2}`. -/
theorem gaussian_blurred_onset_strip :
    BlurredOnsetStrip (fun u => (gaussianOnsetDensity u : ℂ)) (1 / 2 : ℝ)
      (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)) := by
  refine ⟨fun t => ?_⟩
  rw [gaussian_blurred_onset_exact t, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  have hre : (-(t : ℂ) ^ 2 / 2).re = -t ^ 2 / 2 := by
    norm_cast
  rw [hre, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ (|t| - 1 / 2) ^ 2 := sq_nonneg _
  have habs : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

/-- Contrast: truncating the same Gaussian sharply at `u = 0` leaves a unit jump `ρ(0⁺) = 1`,
restoring the `1/|t|` algebraic tail `|Z(t)| · |t| → 1`. -/
theorem gaussian_halfline_onset_tail :
    Tendsto (fun t : ℝ => ‖coherenceZ (fun u => (gaussianOnsetDensity u : ℂ)) t‖ * |t|)
      atTop (𝓝 1) := by
  have hcont : ContinuousWithinAt gaussianOnsetDensity (Ici 0) 0 := by
    have hc : Continuous gaussianOnsetDensity := by
      unfold gaussianOnsetDensity
      exact Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)
    exact hc.continuousWithinAt
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt gaussianOnsetDensity (-u * Real.exp (-u ^ 2 / 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      convert (hsq.neg.div_const 2) using 1
      ring
    change HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (-u * Real.exp (-u ^ 2 / 2)) u
    simpa [mul_comm] using h1.exp
  have hρ : IntegrableOn gaussianOnsetDensity (Ioi (0 : ℝ)) := by
    have heq : gaussianOnsetDensity = fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
      funext fun u => by dsimp [gaussianOnsetDensity]; congr 1; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
  have hρ' : IntegrableOn (fun u : ℝ => -u * Real.exp (-u ^ 2 / 2)) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / 4)) (Ioi (0 : ℝ)) := by
      have heq : (fun u : ℝ => Real.exp (-u ^ 2 / 4)) =
          fun u : ℝ => Real.exp (-(1 / 4 : ℝ) * u ^ 2) :=
        funext fun u => by congr 1; ring
      rw [heq]
      exact (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
    have hmeas : AEStronglyMeasurable (fun u : ℝ => -u * Real.exp (-u ^ 2 / 2))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (continuous_neg.mul
        (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))).aestronglyMeasurable
    refine (hdom.const_mul 2).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt (mem_Ioi.mp hu)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hu0,
      abs_of_pos (Real.exp_pos _)]
    have hexp_split : Real.exp (-u ^ 2 / 2) = Real.exp (-u ^ 2 / 4) * Real.exp (-u ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hu_le : u ≤ 2 * Real.exp (u ^ 2 / 4) := by
      have h1 : u ^ 2 / 4 + 1 ≤ Real.exp (u ^ 2 / 4) := Real.add_one_le_exp _
      have h2 : 0 ≤ (u - 2) ^ 2 := sq_nonneg _
      nlinarith
    have hmul : u * Real.exp (-u ^ 2 / 4) ≤ 2 := by
      have hpos : 0 < Real.exp (u ^ 2 / 4) := Real.exp_pos _
      rw [show -u ^ 2 / 4 = -(u ^ 2 / 4) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_iff₀ hpos).mpr hu_le
    rw [hexp_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  simpa [gaussianOnsetDensity] using tail_set_by_onset_jump hcont hderiv hρ hρ'

theorem dim_of_onset_order {d k : ℕ} : d = k + 3 ↔ d - 2 = k + 1 := by omega

theorem range_bound_from_carrier_mass {m m0 a w hbar c : ℝ}
    (hm : 0 < m) (hmass : m < m0) (ha : 0 < a) (_hw : 0 < w) (hc : 0 < c) (hhbar : 0 < hbar)
    (hrange : a / w = hbar / (m * c)) :
    w < a * m0 * c / hbar := by
  have hrange' : w = a * m * c / hbar := by
    field_simp [hhbar.ne', (mul_pos hm hc).ne'] at hrange ⊢
    linarith
  rw [hrange']
  exact div_lt_div_of_pos_right
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_left hmass (mul_pos ha hc))
    hhbar

end

end Unification.OnsetOrderLaw
