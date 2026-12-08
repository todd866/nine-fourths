import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Reciprocal sextics and the critical-circle cubic reduction

For a positive integer `q` and integer coefficients `(a, b, c)`, consider the
`q`-reciprocal sextic polynomial

`P(u) = u^6 + a u^5 + b u^4 + c u^3 + q b u^2 + q^2 a u + q^3`.

Setting `x = u + q / u` reduces `P(u) / u^3` to the real cubic

`Q(x) = x^3 + a x^2 + (b - 3q) x + (c - 2qa)`.

This module proves the exact bidirectional equivalence between:
1. every complex root `α` of `P` lying on the critical circle `‖α‖ = √q`, and
2. five exact integer polynomial inequalities on `(q, a, b, c)` expressing
   `disc(Q) ≥ 0` together with the Taylor/Fourier-Budan endpoint bounds at
   `x = ±2√q`.
-/

namespace Unification.ZetaHorizon

open Polynomial

/-- The `q`-reciprocal monic sextic
`P(u) = u^6 + a u^5 + b u^4 + c u^3 + q b u^2 + q^2 a u + q^3` over `ℤ`. -/
noncomputable def sexticPoly (q : ℕ) (a b c : ℤ) : ℤ[X] :=
  X ^ 6 + C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 +
    C ((q : ℤ) * b) * X ^ 2 + C ((q : ℤ) ^ 2 * a) * X + C ((q : ℤ) ^ 3)

/-- The reduced monic cubic `Q(x) = x^3 + a x^2 + (b - 3q) x + (c - 2qa)` over `ℤ`. -/
noncomputable def reducedCubic (q : ℕ) (a b c : ℤ) : ℤ[X] :=
  X ^ 3 + C a * X ^ 2 + C (b - 3 * (q : ℤ)) * X + C (c - 2 * (q : ℤ) * a)

/-- All complex roots of the reciprocal sextic lie on the critical circle `‖z‖ = √q`. -/
def OnCriticalCircle (q : ℕ) (a b c : ℤ) : Prop :=
  ∀ z : ℂ, aeval z (sexticPoly q a b c) = 0 → ‖z‖ = Real.sqrt q

/-- Discriminant of the monic cubic `x^3 + a x^2 + p x + r`. -/
def cubicDisc (a p r : ℤ) : ℤ :=
  18 * a * p * r - 4 * a ^ 3 * r + a ^ 2 * p ^ 2 - 4 * p ^ 3 - 27 * r ^ 2

/-- Exact integer test for all 6 roots of `sexticPoly q a b c` lying on `‖z‖ = √q`. -/
def onCircleTest (q : ℕ) (a b c : ℤ) : Bool :=
  let qz : ℤ := q
  let p := b - 3 * qz
  let r := c - 2 * qz * a
  decide (0 ≤ cubicDisc a p r) &&
    decide (a ^ 2 ≤ 36 * qz) &&
    decide (0 ≤ 9 * qz + b) &&
    decide (16 * qz * a ^ 2 ≤ (9 * qz + b) ^ 2) &&
    decide (0 ≤ qz + b) &&
    decide ((2 * qz * a + c) ^ 2 ≤ 4 * qz * (qz + b) ^ 2)

/-- Evaluation formula for `sexticPoly` at any complex number. -/
theorem aeval_sexticPoly (q : ℕ) (a b c : ℤ) (u : ℂ) :
    aeval u (sexticPoly q a b c) =
      u ^ 6 + (a : ℂ) * u ^ 5 + (b : ℂ) * u ^ 4 + (c : ℂ) * u ^ 3 +
        ((q : ℂ) * (b : ℂ)) * u ^ 2 + ((q : ℂ) ^ 2 * (a : ℂ)) * u + (q : ℂ) ^ 3 := by
  simp [sexticPoly]

/-- Evaluation formula for `reducedCubic` at any complex number. -/
theorem aeval_reducedCubic (q : ℕ) (a b c : ℤ) (x : ℂ) :
    aeval x (reducedCubic q a b c) =
      x ^ 3 + (a : ℂ) * x ^ 2 + ((b : ℂ) - 3 * (q : ℂ)) * x + ((c : ℂ) - 2 * (q : ℂ) * (a : ℂ)) := by
  simp [reducedCubic, map_ofNat]

/-- Reciprocal reduction identity: `P(u) = u^3 * Q(u + q / u)` for `u ≠ 0`. -/
theorem aeval_sexticPoly_eq_mul_reducedCubic (q : ℕ) (a b c : ℤ) {u : ℂ} (hu : u ≠ 0) :
    aeval u (sexticPoly q a b c) = u ^ 3 * aeval (u + (q : ℂ) / u) (reducedCubic q a b c) := by
  rw [aeval_sexticPoly, aeval_reducedCubic]
  field_simp [hu]
  ring

/-- Zero is never a root of `sexticPoly` when `0 < q`. -/
theorem aeval_sexticPoly_zero_ne {q : ℕ} (hq : 0 < q) (a b c : ℤ) :
    aeval (0 : ℂ) (sexticPoly q a b c) ≠ 0 := by
  rw [aeval_sexticPoly]
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  simpa using pow_ne_zero 3 hq'

/-- For `r ∈ ℝ` with `|r| ≤ 2 √q`, every complex root of `u^2 - r u + q = 0` has `‖u‖ = √q`. -/
private theorem norm_eq_sqrt_of_quadratic {q : ℕ} {r : ℝ}
    (hr : |r| ≤ 2 * Real.sqrt q) {u : ℂ} (hu : u ^ 2 - (r : ℂ) * u + (q : ℂ) = 0) :
    ‖u‖ = Real.sqrt q := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr2 : r ^ 2 ≤ 4 * (q : ℝ) := by
    have h1 : |r| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
      nlinarith [abs_nonneg r, Real.sqrt_nonneg (q : ℝ)]
    rw [sq_abs, mul_pow, Real.sq_sqrt hq0] at h1
    linarith
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.zero_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.zero_im, sq, zero_mul, sub_zero, add_zero] at hre him
  have him' : u.im * (2 * u.re - r) = 0 := by linarith
  have hnorm_sq : u.re * u.re + u.im * u.im = (q : ℝ) := by
    rcases mul_eq_zero.mp him' with him0 | hre0
    · have hquad : (2 * u.re - r) ^ 2 = r ^ 2 - 4 * (q : ℝ) := by nlinarith [hre, him0]
      have hge : 0 ≤ (2 * u.re - r) ^ 2 := sq_nonneg _
      have hzero : 2 * u.re - r = 0 := by nlinarith
      nlinarith [hre, him0, hzero]
    · linear_combination -hre + u.re * hre0
  have hns : ‖u‖ ^ 2 = (q : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact hnorm_sq
  have hsqrt : Real.sqrt (‖u‖ ^ 2) = Real.sqrt q := congrArg Real.sqrt hns
  rwa [Real.sqrt_sq (norm_nonneg u)] at hsqrt

/-- Critical-circle roots of `P` correspond exactly to real roots of `Q` in `[-2√q, 2√q]`. -/
theorem onCriticalCircle_iff_reducedCubic_roots {q : ℕ} (hq : 0 < q) (a b c : ℤ) :
    OnCriticalCircle q a b c ↔
      ∀ x : ℂ, aeval x (reducedCubic q a b c) = 0 →
        ∃ r : ℝ, x = (r : ℂ) ∧ |r| ≤ 2 * Real.sqrt q := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  constructor
  · intro hcirc x hx
    -- Solve `u^2 - x u + q = 0` over `ℂ`.
    let quad : ℂ[X] := X ^ 2 - C x * X + C (q : ℂ)
    have hdeg : quad.degree ≠ 0 := by
      have h1 : (X ^ 2 - C x * X + C (q : ℂ) : ℂ[X]).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (by
        intro h0
        have := congrArg (fun f : ℂ[X] ↦ f.coeff 2) h0
        simp [quad] at this)]
      rw [h1]
      decide
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root quad hdeg
    have hu_eq : u ^ 2 - x * u + (q : ℂ) = 0 := by
      simpa [quad, Polynomial.IsRoot] using hu
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0] at hu_eq
      simp [hqC] at hu_eq
    have hx_eq : u + (q : ℂ) / u = x := by
      field_simp [hu_ne]
      linear_combination hu_eq
    have hPu : aeval u (sexticPoly q a b c) = 0 := by
      rw [aeval_sexticPoly_eq_mul_reducedCubic q a b c hu_ne, hx_eq, hx, mul_zero]
    have hnorm : ‖u‖ = Real.sqrt q := hcirc u hPu
    have hmul_conj : u * starRingEnd ℂ u = (q : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, Real.sq_sqrt hq0]
      norm_cast
    have hdiv : (q : ℂ) / u = starRingEnd ℂ u := by
      rw [div_eq_iff hu_ne, mul_comm, hmul_conj]
    have hx_real : x = ((2 * u.re : ℝ) : ℂ) := by
      rw [← hx_eq, hdiv, Complex.add_conj]
    refine ⟨2 * u.re, hx_real, ?_⟩
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hle : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
    linarith [hnorm]
  · intro hcubic u hPu
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0] at hPu
      exact aeval_sexticPoly_zero_ne hq a b c hPu
    have hQ : aeval (u + (q : ℂ) / u) (reducedCubic q a b c) = 0 := by
      have hmul := aeval_sexticPoly_eq_mul_reducedCubic q a b c hu_ne
      rw [hPu] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_left (pow_ne_zero 3 hu_ne)
    obtain ⟨r, hr_eq, hr_bd⟩ := hcubic (u + (q : ℂ) / u) hQ
    have hquad : u ^ 2 - (r : ℂ) * u + (q : ℂ) = 0 := by
      have h1 : u + (q : ℂ) / u = (r : ℂ) := hr_eq
      have h2 : (u + (q : ℂ) / u) * u = (r : ℂ) * u := congrArg (· * u) h1
      rw [add_mul, div_mul_cancel₀ _ hu_ne] at h2
      linear_combination h2
    exact norm_eq_sqrt_of_quadratic hr_bd hquad

/-- Extract Vieta formulas from a factored monic real cubic. -/
private theorem cubic_vieta_of_fac {a p r x₁ x₂ x₃ : ℝ}
    (hfac : ∀ z : ℂ, z ^ 3 + (a : ℂ) * z ^ 2 + (p : ℂ) * z + (r : ℂ) =
      (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * (z - (x₃ : ℂ))) :
    a = -(x₁ + x₂ + x₃) ∧ p = x₁ * x₂ + x₂ * x₃ + x₃ * x₁ ∧ r = -(x₁ * x₂ * x₃) := by
  have hreal : ∀ t : ℝ, t ^ 3 + a * t ^ 2 + p * t + r = (t - x₁) * (t - x₂) * (t - x₃) :=
    fun t ↦ Complex.ofReal_injective (by push_cast; exact hfac (t : ℂ))
  have h0 := hreal 0
  have h1 := hreal 1
  have hm1 := hreal (-1)
  have h2 := hreal 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A monic real cubic `x^3 + a x^2 + p x + r` splits into three real linear factors
if and only if its discriminant is nonnegative. -/
private theorem real_cubic_splits_iff_disc_nonneg (a p r : ℝ) :
    (∃ x₁ x₂ x₃ : ℝ,
      ∀ z : ℂ, z ^ 3 + (a : ℂ) * z ^ 2 + (p : ℂ) * z + (r : ℂ) =
        (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * (z - (x₃ : ℂ))) ↔
    0 ≤ 18 * a * p * r - 4 * a ^ 3 * r + a ^ 2 * p ^ 2 - 4 * p ^ 3 - 27 * r ^ 2 := by
  constructor
  · rintro ⟨x₁, x₂, x₃, hfac⟩
    obtain ⟨ha, hp, hr⟩ := cubic_vieta_of_fac hfac
    have hdisc :
        18 * a * p * r - 4 * a ^ 3 * r + a ^ 2 * p ^ 2 - 4 * p ^ 3 - 27 * r ^ 2 =
          (x₁ - x₂) ^ 2 * (x₂ - x₃) ^ 2 * (x₃ - x₁) ^ 2 := by
      rw [ha, hp, hr]
      ring
    rw [hdisc]
    positivity
  · intro hdisc
    -- Depress the cubic via `x = y - a / 3`.
    set pt : ℝ := p - a ^ 2 / 3
    set rt : ℝ := 2 * a ^ 3 / 27 - a * p / 3 + r
    have hdep_disc : -4 * pt ^ 3 - 27 * rt ^ 2 =
        18 * a * p * r - 4 * a ^ 3 * r + a ^ 2 * p ^ 2 - 4 * p ^ 3 - 27 * r ^ 2 := by
      simp only [pt, rt]
      ring
    have hdep_nonneg : 0 ≤ -4 * pt ^ 3 - 27 * rt ^ 2 := by linarith
    by_cases hpt : 0 ≤ pt
    · have hpt3 : 0 ≤ pt ^ 3 := pow_nonneg hpt 3
      have hrt2 : 0 ≤ rt ^ 2 := sq_nonneg rt
      have hpt3_eq : pt ^ 3 = 0 := by linarith
      have hpt0 : pt = 0 := by
        by_contra h
        exact absurd hpt3_eq (pow_ne_zero 3 h)
      have hrt2_eq : rt ^ 2 = 0 := by linarith
      have hrt0 : rt = 0 := sq_eq_zero_iff.mp hrt2_eq
      refine ⟨-a / 3, -a / 3, -a / 3, fun z ↦ ?_⟩
      have hp_eq : p = a ^ 2 / 3 := by linarith [show p - a ^ 2 / 3 = 0 from hpt0]
      have hr_eq : r = a ^ 3 / 27 := by
        have : 2 * a ^ 3 / 27 - a * p / 3 + r = 0 := hrt0
        rw [hp_eq] at this
        linarith
      rw [hp_eq, hr_eq]
      push_cast
      ring
    · push Not at hpt
      set s : ℝ := Real.sqrt (-pt / 3)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs2 : s ^ 2 = -pt / 3 := Real.sq_sqrt (by linarith)
      have hpt_eq : pt = -3 * s ^ 2 := by linarith
      have hrt_bd : rt ^ 2 ≤ 4 * s ^ 6 := by
        have h1 : 0 ≤ -4 * (-3 * s ^ 2) ^ 3 - 27 * rt ^ 2 := by rwa [hpt_eq] at hdep_nonneg
        nlinarith
      have hrt_le : rt ≤ 2 * s ^ 3 := by nlinarith [pow_pos hs_pos 3]
      have hrt_ge : -(2 * s ^ 3) ≤ rt := by nlinarith [pow_pos hs_pos 3]
      -- Find a root `y₀ ∈ [-s, s]` of `f(y) = y^3 - 3 s^2 y + rt` by IVT.
      let f : ℝ → ℝ := fun y ↦ y ^ 3 - 3 * s ^ 2 * y + rt
      have hf_cont : ContinuousOn f (Set.Icc (-s) s) := by
        unfold f
        fun_prop
      have hf_neg_s : 0 ≤ f (-s) := by
        dsimp [f]
        nlinarith
      have hf_pos_s : f s ≤ 0 := by
        dsimp [f]
        nlinarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (f s) (f (-s)) := ⟨hf_pos_s, hf_neg_s⟩
      obtain ⟨y₀, hy₀_mem, hy₀_root⟩ :=
        intermediate_value_Icc' (by linarith : -s ≤ s) hf_cont h0_mem
      have hy₀_sq : y₀ ^ 2 ≤ s ^ 2 := by
        rcases hy₀_mem with ⟨h1, h2⟩
        nlinarith
      -- Quotient quadratic `y^2 + y₀ y + (y₀^2 - 3 s^2)` has discriminant `12 s^2 - 3 y₀^2 ≥ 9 s^2 > 0`.
      set Δ₂ : ℝ := 12 * s ^ 2 - 3 * y₀ ^ 2
      have hΔ₂ : 0 ≤ Δ₂ := by dsimp [Δ₂]; nlinarith
      set d : ℝ := Real.sqrt Δ₂
      have hd2 : d ^ 2 = 12 * s ^ 2 - 3 * y₀ ^ 2 := Real.sq_sqrt hΔ₂
      set y₁ : ℝ := (-y₀ + d) / 2
      set y₂ : ℝ := (-y₀ - d) / 2
      have hrt_from_y₀ : rt = 3 * s ^ 2 * y₀ - y₀ ^ 3 := by
        dsimp [f] at hy₀_root
        linarith
      refine ⟨y₀ - a / 3, y₁ - a / 3, y₂ - a / 3, fun z ↦ ?_⟩
      have hp_from_pt : p = a ^ 2 / 3 - 3 * s ^ 2 := by
        have : p - a ^ 2 / 3 = -3 * s ^ 2 := hpt_eq
        linarith
      have hr_from_rt : r = rt - 2 * a ^ 3 / 27 + a * p / 3 := by
        have : 2 * a ^ 3 / 27 - a * p / 3 + r = rt := rfl
        linarith
      rw [hr_from_rt, hp_from_pt, hrt_from_y₀]
      have hd2C : (d : ℂ) ^ 2 = 12 * (s : ℂ) ^ 2 - 3 * (y₀ : ℂ) ^ 2 := by
        exact_mod_cast hd2
      simp only [y₁, y₂]
      push_cast
      linear_combination ((z - (y₀ : ℂ) + (a : ℂ) / 3) / 4) * hd2C

/-- A factored real cubic has all roots in `[-M, M]` iff its value,
first derivative, and second derivative satisfy the Taylor/Fourier-Budan sign bounds at `±M`. -/
private theorem roots_in_interval_iff_taylor {M : ℝ} (x₁ x₂ x₃ : ℝ) :
    (|x₁| ≤ M ∧ |x₂| ≤ M ∧ |x₃| ≤ M) ↔
      let a := -(x₁ + x₂ + x₃)
      let p := x₁ * x₂ + x₂ * x₃ + x₃ * x₁
      let r := -(x₁ * x₂ * x₃)
      (0 ≤ M ^ 3 + a * M ^ 2 + p * M + r) ∧
      (0 ≤ 3 * M ^ 2 + 2 * a * M + p) ∧
      (0 ≤ 6 * M + 2 * a) ∧
      ((-M) ^ 3 + a * (-M) ^ 2 + p * (-M) + r ≤ 0) ∧
      (0 ≤ 3 * (-M) ^ 2 + 2 * a * (-M) + p) ∧
      (6 * (-M) + 2 * a ≤ 0) := by
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3⟩
    have u1 : 0 ≤ M - x₁ := by linarith [abs_le.mp h1]
    have u2 : 0 ≤ M - x₂ := by linarith [abs_le.mp h2]
    have u3 : 0 ≤ M - x₃ := by linarith [abs_le.mp h3]
    have v1 : 0 ≤ M + x₁ := by linarith [abs_le.mp h1]
    have v2 : 0 ≤ M + x₂ := by linarith [abs_le.mp h2]
    have v3 : 0 ≤ M + x₃ := by linarith [abs_le.mp h3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : M ^ 3 + -(x₁ + x₂ + x₃) * M ^ 2 + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * M + -(x₁ * x₂ * x₃) =
          (M - x₁) * (M - x₂) * (M - x₃) := by ring
      rw [this]; positivity
    · have : 3 * M ^ 2 + 2 * -(x₁ + x₂ + x₃) * M + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) =
          (M - x₁) * (M - x₂) + (M - x₂) * (M - x₃) + (M - x₃) * (M - x₁) := by ring
      rw [this]; positivity
    · linarith
    · have : (-M) ^ 3 + -(x₁ + x₂ + x₃) * (-M) ^ 2 + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * (-M) +
          -(x₁ * x₂ * x₃) = -((M + x₁) * (M + x₂) * (M + x₃)) := by ring
      rw [this]; nlinarith [mul_nonneg (mul_nonneg v1 v2) v3]
    · have : 3 * (-M) ^ 2 + 2 * -(x₁ + x₂ + x₃) * (-M) + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) =
          (M + x₁) * (M + x₂) + (M + x₂) * (M + x₃) + (M + x₃) * (M + x₁) := by ring
      rw [this]; positivity
    · linarith
  · rintro ⟨hqM, hqpM, hqppM, hqmM, hqpmM, hqppmM⟩
    -- Helper: Taylor expansion around `M` and `-M` rules out any root outside `[-M, M]`.
    have bound_root : ∀ x : ℝ,
        x ^ 3 + -(x₁ + x₂ + x₃) * x ^ 2 + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * x + -(x₁ * x₂ * x₃) = 0 →
        |x| ≤ M := by
      intro x hx
      rw [abs_le]
      constructor
      · by_contra hlt
        push Not at hlt
        set t : ℝ := -M - x
        have ht : 0 < t := by linarith
        have htaylor :
            x ^ 3 + -(x₁ + x₂ + x₃) * x ^ 2 + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * x + -(x₁ * x₂ * x₃) =
            ((-M) ^ 3 + -(x₁ + x₂ + x₃) * (-M) ^ 2 + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * (-M) +
              -(x₁ * x₂ * x₃)) -
            (3 * (-M) ^ 2 + 2 * -(x₁ + x₂ + x₃) * (-M) + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) * t +
            ((6 * (-M) + 2 * -(x₁ + x₂ + x₃)) / 2) * t ^ 2 - t ^ 3 := by
          simp only [t]; ring
        have ht3 : 0 < t ^ 3 := pow_pos ht 3
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith
      · by_contra hgt
        push Not at hgt
        set t : ℝ := x - M
        have ht : 0 < t := by linarith
        have htaylor :
            x ^ 3 + -(x₁ + x₂ + x₃) * x ^ 2 + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * x + -(x₁ * x₂ * x₃) =
            (M ^ 3 + -(x₁ + x₂ + x₃) * M ^ 2 + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * M + -(x₁ * x₂ * x₃)) +
            (3 * M ^ 2 + 2 * -(x₁ + x₂ + x₃) * M + (x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) * t +
            ((6 * M + 2 * -(x₁ + x₂ + x₃)) / 2) * t ^ 2 + t ^ 3 := by
          simp only [t]; ring
        have ht3 : 0 < t ^ 3 := pow_pos ht 3
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith
    exact ⟨bound_root x₁ (by ring), bound_root x₂ (by ring), bound_root x₃ (by ring)⟩

/-- Helper relating `A ≥ |B|` to `A ≥ 0 ∧ B^2 ≤ A^2` for reals. -/
private theorem le_iff_nonneg_and_sq_le {A B : ℝ} :
    (|B| ≤ A) ↔ (0 ≤ A ∧ B ^ 2 ≤ A ^ 2) := by
  constructor
  · intro h
    have hA : 0 ≤ A := le_trans (abs_nonneg B) h
    refine ⟨hA, ?_⟩
    have : |B| ^ 2 ≤ A ^ 2 := by nlinarith [abs_nonneg B]
    rwa [sq_abs] at this
  · rintro ⟨hA, hsq⟩
    rw [abs_le]
    constructor <;> nlinarith

/-- Main reduction theorem: all complex roots of the reciprocal sextic `P(u)` lie on
the critical circle `‖α‖ = √q` if and only if the exact integer test `onCircleTest q a b c` holds. -/
theorem onCriticalCircle_iff_onCircleTest {q : ℕ} (hq : 0 < q) (a b c : ℤ) :
    OnCriticalCircle q a b c ↔ onCircleTest q a b c = true := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hqR
  set sq : ℝ := Real.sqrt q
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hqR
  have hsq2 : sq ^ 2 = (q : ℝ) := Real.sq_sqrt hq0
  set M : ℝ := 2 * sq
  set pZ : ℤ := b - 3 * (q : ℤ)
  set rZ : ℤ := c - 2 * (q : ℤ) * a
  set aR : ℝ := (a : ℝ)
  set bR : ℝ := (b : ℝ)
  set cR : ℝ := (c : ℝ)
  set pR : ℝ := (pZ : ℝ)
  set rR : ℝ := (rZ : ℝ)
  have hpR : pR = bR - 3 * (q : ℝ) := by simp [pR, pZ, bR]
  have hrR : rR = cR - 2 * (q : ℝ) * aR := by simp [rR, rZ, aR, cR]

  -- Unpack `onCircleTest q a b c = true` into its 6 integer inequalities.
  have htest_iff : onCircleTest q a b c = true ↔
      (0 ≤ cubicDisc a pZ rZ) ∧
      (a ^ 2 ≤ 36 * (q : ℤ)) ∧
      (0 ≤ 9 * (q : ℤ) + b) ∧
      (16 * (q : ℤ) * a ^ 2 ≤ (9 * (q : ℤ) + b) ^ 2) ∧
      (0 ≤ (q : ℤ) + b) ∧
      ((2 * (q : ℤ) * a + c) ^ 2 ≤ 4 * (q : ℤ) * ((q : ℤ) + b) ^ 2) := by
    simp only [onCircleTest, Bool.and_eq_true, decide_eq_true_eq, pZ, rZ]
    tauto

  -- Rewrite the 6 Taylor inequalities at `M = 2 √q` in terms of the integer inequalities.
  have htaylor_iff :
      ((0 ≤ M ^ 3 + aR * M ^ 2 + pR * M + rR) ∧
       (0 ≤ 3 * M ^ 2 + 2 * aR * M + pR) ∧
       (0 ≤ 6 * M + 2 * aR) ∧
       ((-M) ^ 3 + aR * (-M) ^ 2 + pR * (-M) + rR ≤ 0) ∧
       (0 ≤ 3 * (-M) ^ 2 + 2 * aR * (-M) + pR) ∧
       (6 * (-M) + 2 * aR ≤ 0)) ↔
      ((aR ^ 2 ≤ 36 * (q : ℝ)) ∧
       (0 ≤ 9 * (q : ℝ) + bR) ∧
       (16 * (q : ℝ) * aR ^ 2 ≤ (9 * (q : ℝ) + bR) ^ 2) ∧
       (0 ≤ (q : ℝ) + bR) ∧
       ((2 * (q : ℝ) * aR + cR) ^ 2 ≤ 4 * (q : ℝ) * ((q : ℝ) + bR) ^ 2)) := by
    have hQM : M ^ 3 + aR * M ^ 2 + pR * M + rR = 2 * sq * ((q : ℝ) + bR) + (2 * (q : ℝ) * aR + cR) := by
      rw [hpR, hrR]; simp only [M]; linear_combination (8 * sq + 4 * aR) * hsq2
    have hQmM : (-M) ^ 3 + aR * (-M) ^ 2 + pR * (-M) + rR =
        -(2 * sq * ((q : ℝ) + bR)) + (2 * (q : ℝ) * aR + cR) := by
      rw [hpR, hrR]; simp only [M]; linear_combination (-8 * sq + 4 * aR) * hsq2
    have hQpM : 3 * M ^ 2 + 2 * aR * M + pR = (9 * (q : ℝ) + bR) + 4 * aR * sq := by
      rw [hpR]; simp only [M]; linear_combination 12 * hsq2
    have hQpmM : 3 * (-M) ^ 2 + 2 * aR * (-M) + pR = (9 * (q : ℝ) + bR) - 4 * aR * sq := by
      rw [hpR]; simp only [M]; linear_combination 12 * hsq2
    have hQppM : 6 * M + 2 * aR = 12 * sq + 2 * aR := by simp only [M]; ring
    have hQppmM : 6 * (-M) + 2 * aR = -(12 * sq) + 2 * aR := by simp only [M]; ring
    rw [hQM, hQmM, hQpM, hQpmM, hQppM, hQppmM]
    -- Equivalence for each pair
    have e1 : (0 ≤ 12 * sq + 2 * aR ∧ -(12 * sq) + 2 * aR ≤ 0) ↔ aR ^ 2 ≤ 36 * (q : ℝ) := by
      have h1 : (0 ≤ 12 * sq + 2 * aR ∧ -(12 * sq) + 2 * aR ≤ 0) ↔ |aR| ≤ 6 * sq := by
        rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith
      rw [h1, le_iff_nonneg_and_sq_le]
      have hsq6 : (6 * sq) ^ 2 = 36 * (q : ℝ) := by linear_combination 36 * hsq2
      rw [hsq6]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by positivity, h⟩⟩
    have e2 : (0 ≤ (9 * (q : ℝ) + bR) + 4 * aR * sq ∧ 0 ≤ (9 * (q : ℝ) + bR) - 4 * aR * sq) ↔
        (0 ≤ 9 * (q : ℝ) + bR ∧ 16 * (q : ℝ) * aR ^ 2 ≤ (9 * (q : ℝ) + bR) ^ 2) := by
      have h1 : (0 ≤ (9 * (q : ℝ) + bR) + 4 * aR * sq ∧ 0 ≤ (9 * (q : ℝ) + bR) - 4 * aR * sq) ↔
          |4 * aR * sq| ≤ 9 * (q : ℝ) + bR := by
        rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith
      rw [h1, le_iff_nonneg_and_sq_le]
      have h4 : (4 * aR * sq) ^ 2 = 16 * (q : ℝ) * aR ^ 2 := by linear_combination 16 * aR ^ 2 * hsq2
      rw [h4]
    have e3 : (0 ≤ 2 * sq * ((q : ℝ) + bR) + (2 * (q : ℝ) * aR + cR) ∧
               -(2 * sq * ((q : ℝ) + bR)) + (2 * (q : ℝ) * aR + cR) ≤ 0) ↔
        (0 ≤ (q : ℝ) + bR ∧ (2 * (q : ℝ) * aR + cR) ^ 2 ≤ 4 * (q : ℝ) * ((q : ℝ) + bR) ^ 2) := by
      have h1 : (0 ≤ 2 * sq * ((q : ℝ) + bR) + (2 * (q : ℝ) * aR + cR) ∧
                 -(2 * sq * ((q : ℝ) + bR)) + (2 * (q : ℝ) * aR + cR) ≤ 0) ↔
          |2 * (q : ℝ) * aR + cR| ≤ 2 * sq * ((q : ℝ) + bR) := by
        rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith
      rw [h1, le_iff_nonneg_and_sq_le]
      have h2s : (2 * sq * ((q : ℝ) + bR)) ^ 2 = 4 * (q : ℝ) * ((q : ℝ) + bR) ^ 2 := by
        linear_combination 4 * ((q : ℝ) + bR) ^ 2 * hsq2
      rw [h2s]
      constructor
      · rintro ⟨hnn, hsqle⟩
        refine ⟨?_, hsqle⟩
        by_contra hlt
        push Not at hlt
        nlinarith [hsq_pos]
      · rintro ⟨hnn, hsqle⟩
        exact ⟨by positivity, hsqle⟩
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have g1 := e1.mp ⟨h3, h6⟩
      have g2 := e2.mp ⟨h2, h5⟩
      have g3 := e3.mp ⟨h1, h4⟩
      exact ⟨g1, g2.1, g2.2, g3.1, g3.2⟩
    · rintro ⟨g1, g21, g22, g31, g32⟩
      have h1 := e1.mpr g1
      have h2 := e2.mpr ⟨g21, g22⟩
      have h3 := e3.mpr ⟨g31, g32⟩
      exact ⟨h3.1, h2.1, h1.1, h3.2, h2.2, h1.2⟩

  rw [onCriticalCircle_iff_reducedCubic_roots hq, htest_iff]
  constructor
  · intro hroots
    -- `reducedCubic` splits over `ℂ` into 3 linear factors; by `hroots`, each root is real in `[-M, M]`.
    let Qc : ℂ[X] := (reducedCubic q a b c).map (Int.castRingHom ℂ)
    have hQc_monic : Qc.Monic := by
      have hm : (reducedCubic q a b c).Monic := by
        unfold reducedCubic
        monicity!
      exact hm.map _
    have hQc_deg : Qc.natDegree = 3 := by
      have hd : (reducedCubic q a b c).natDegree = 3 := by
        unfold reducedCubic
        compute_degree!
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hd]
    have hsplit : Qc.Splits := IsAlgClosed.splits Qc
    have hcard : Qc.roots.card = 3 := by
      rw [hsplit.natDegree_eq_card_roots.symm, hQc_deg]
    obtain ⟨z₁, z₂, z₃, hroots_eq⟩ : ∃ z₁ z₂ z₃ : ℂ, Qc.roots = {z₁, z₂, z₃} := by
      have hlist := Multiset.card_eq_three.mp hcard
      exact hlist
    have hQc_eval : ∀ z : ℂ,
        z ^ 3 + (aR : ℂ) * z ^ 2 + (pR : ℂ) * z + (rR : ℂ) =
          (z - z₁) * (z - z₂) * (z - z₃) := by
      intro z
      have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQc_monic
        (by rw [hcard, hQc_deg])
      rw [hroots_eq] at hprod
      have hev := congrArg (Polynomial.eval z) hprod
      simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
      have hlhs : Polynomial.eval z Qc = aeval z (reducedCubic q a b c) := by
        simp [Qc, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [hlhs, aeval_reducedCubic] at hev
      have : z ^ 3 + (aR : ℂ) * z ^ 2 + (pR : ℂ) * z + (rR : ℂ) =
          z ^ 3 + (a : ℂ) * z ^ 2 + ((b : ℂ) - 3 * (q : ℂ)) * z +
            ((c : ℂ) - 2 * (q : ℂ) * (a : ℂ)) := by
        simp [aR, pR, rR, pZ, rZ]
      rw [this, ← hev]
      ring
    have hz_root : ∀ z ∈ ({z₁, z₂, z₃} : Multiset ℂ), aeval z (reducedCubic q a b c) = 0 := by
      intro z hz
      rw [← hroots_eq, Polynomial.mem_roots hQc_monic.ne_zero] at hz
      simpa [Qc, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz
    obtain ⟨x₁, hx₁, hb₁⟩ := hroots z₁ (hz_root z₁ (by simp))
    obtain ⟨x₂, hx₂, hb₂⟩ := hroots z₂ (hz_root z₂ (by simp))
    obtain ⟨x₃, hx₃, hb₃⟩ := hroots z₃ (hz_root z₃ (by simp))
    have hfac : ∀ z : ℂ,
        z ^ 3 + (aR : ℂ) * z ^ 2 + (pR : ℂ) * z + (rR : ℂ) =
          (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * (z - (x₃ : ℂ)) := by
      intro z; rw [hQc_eval z, hx₁, hx₂, hx₃]
    have hdiscR : 0 ≤ 18 * aR * pR * rR - 4 * aR ^ 3 * rR + aR ^ 2 * pR ^ 2 -
        4 * pR ^ 3 - 27 * rR ^ 2 :=
      (real_cubic_splits_iff_disc_nonneg aR pR rR).mp ⟨x₁, x₂, x₃, hfac⟩
    obtain ⟨ha_eq, hp_eq, hr_eq⟩ := cubic_vieta_of_fac hfac
    have htay := (roots_in_interval_iff_taylor (M := M) x₁ x₂ x₃).mp ⟨hb₁, hb₂, hb₃⟩
    rw [← ha_eq, ← hp_eq, ← hr_eq] at htay
    have hintR := htaylor_iff.mp htay
    dsimp only [aR, bR, cR] at hintR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (show (0 : ℝ) ≤ (cubicDisc a pZ rZ : ℝ) by
        simpa [cubicDisc, aR, pR, rR] using hdiscR)
    · exact_mod_cast hintR.1
    · exact_mod_cast hintR.2.1
    · exact_mod_cast hintR.2.2.1
    · exact_mod_cast hintR.2.2.2.1
    · exact_mod_cast hintR.2.2.2.2
  · rintro ⟨hdiscZ, ha2Z, h9bZ, h9b2Z, hqbZ, hqb2Z⟩
    have hdiscR : 0 ≤ 18 * aR * pR * rR - 4 * aR ^ 3 * rR + aR ^ 2 * pR ^ 2 -
        4 * pR ^ 3 - 27 * rR ^ 2 := by
      have : (0 : ℝ) ≤ (cubicDisc a pZ rZ : ℝ) := by exact_mod_cast hdiscZ
      simpa [cubicDisc, aR, pR, rR] using this
    obtain ⟨x₁, x₂, x₃, hfac⟩ := (real_cubic_splits_iff_disc_nonneg aR pR rR).mpr hdiscR
    obtain ⟨ha_eq, hp_eq, hr_eq⟩ := cubic_vieta_of_fac hfac
    have hintR :
        (aR ^ 2 ≤ 36 * (q : ℝ)) ∧
        (0 ≤ 9 * (q : ℝ) + bR) ∧
        (16 * (q : ℝ) * aR ^ 2 ≤ (9 * (q : ℝ) + bR) ^ 2) ∧
        (0 ≤ (q : ℝ) + bR) ∧
        ((2 * (q : ℝ) * aR + cR) ^ 2 ≤ 4 * (q : ℝ) * ((q : ℝ) + bR) ^ 2) := by
      dsimp only [aR, bR, cR]
      refine ⟨by exact_mod_cast ha2Z, by exact_mod_cast h9bZ, by exact_mod_cast h9b2Z,
        by exact_mod_cast hqbZ, by exact_mod_cast hqb2Z⟩
    have htay := htaylor_iff.mpr hintR
    rw [ha_eq, hp_eq, hr_eq] at htay
    obtain ⟨hb₁, hb₂, hb₃⟩ := (roots_in_interval_iff_taylor (M := M) x₁ x₂ x₃).mpr htay
    intro z hz
    have hzeq : (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * (z - (x₃ : ℂ)) = 0 := by
      rw [← hfac z]
      have : z ^ 3 + (aR : ℂ) * z ^ 2 + (pR : ℂ) * z + (rR : ℂ) = aeval z (reducedCubic q a b c) := by
        rw [aeval_reducedCubic]
        simp [aR, pR, rR, pZ, rZ]
      rw [this, hz]
    rcases mul_eq_zero.mp hzeq with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨x₁, sub_eq_zero.mp h1, hb₁⟩
      · exact ⟨x₂, sub_eq_zero.mp h2, hb₂⟩
    · exact ⟨x₃, sub_eq_zero.mp h3, hb₃⟩

/-- Negating `(a, c)` reflects the roots `u ↦ -u` and preserves `OnCriticalCircle`. -/
theorem onCriticalCircle_neg_symm (q : ℕ) (a b c : ℤ) :
    OnCriticalCircle q (-a) b (-c) ↔ OnCriticalCircle q a b c := by
  have heval : ∀ z : ℂ, aeval z (sexticPoly q (-a) b (-c)) = aeval (-z) (sexticPoly q a b c) := by
    intro z
    simp [sexticPoly]
    ring
  constructor
  · intro h z hz
    have hz' : aeval (-z) (sexticPoly q (-a) b (-c)) = 0 := by
      rw [heval (-z), neg_neg]
      exact hz
    simpa [norm_neg] using h (-z) hz'
  · intro h z hz
    rw [heval z] at hz
    simpa [norm_neg] using h (-z) hz

end Unification.ZetaHorizon

#print axioms Unification.ZetaHorizon.aeval_sexticPoly
#print axioms Unification.ZetaHorizon.aeval_reducedCubic
#print axioms Unification.ZetaHorizon.aeval_sexticPoly_eq_mul_reducedCubic
#print axioms Unification.ZetaHorizon.aeval_sexticPoly_zero_ne
#print axioms Unification.ZetaHorizon.onCriticalCircle_iff_reducedCubic_roots
#print axioms Unification.ZetaHorizon.onCriticalCircle_iff_onCircleTest
#print axioms Unification.ZetaHorizon.onCriticalCircle_neg_symm
