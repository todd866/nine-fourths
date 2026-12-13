import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Unification.Jacobson

/-!
# Unruh temperature from the principal branch

The proved chain starts at the principal branch of Mathlib's `Complex.cpow`.
For `x > 0`, that branch assigns `arg(-x) = π` (values in `(-π, π]`, the upper
edge of the cut, not `-π`). Hence

`(-x)^{i y} = e^{-π y} · x^{i y}`.

**Conventions, separate from the mode reading.** `k_B = 1` is the unit in
`gibbsWeight`: the exponent is `-β ℏ ω`. `κ > 0` is the sign of the boost.
The branch is the upper edge `arg = π`. Squaring the continuation modulus
`e^{-π ω / κ}` gives the geometric base `e^{-2 π ω / κ}`. The coefficient
`2π` in the exponent gives `β ℏ ω = 2 π ω / κ` and `T = ℏ κ / (2π)`.

**The mode reading is an input.** `RindlerModeReading` fixes the scalar exponent
parameter to `ω / κ`, equates the Bogoliubov modulus `|β / α|` with the
continuation ratio, and supplies the positive-branch `squeezeAmplitude` at
each level. `gibbs_iff_unruhTemperature` shows that the squared amplitudes
equal the Gibbs weights at every level if and only if `T = ℏ κ / (2π)`.

`HorizonThermo.ofUnruh` sets `unruh_temp` to the quotient `ℏ κ / (2π)` by
`rfl`. `jacobson_pointwise` rewrites that field. The Gibbs content is
`gibbs_iff_unruhTemperature` and `ofUnruh_temperature`.
-/

namespace Unification.Unruh

open scoped BigOperators

/-! ### 1. Principal branch and the Bogoliubov ratio -/

/-- Upper edge of the branch cut: `arg(-x) = π` for `x > 0`.

Mathlib's `Complex.arg` takes values in `(-π, π]`. A negative real lies on the
cut and is assigned the upper edge `π`, not the lower edge `-π`. -/
theorem arg_neg_real_of_pos (x : ℝ) (hx : 0 < x) :
    Complex.arg (↑(-x) : ℂ) = Real.pi :=
  Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hx)

/-- **Analytic continuation, principal branch.**

For `x > 0` and `y ∈ ℝ`, Mathlib's `Complex.cpow` — `z^w = exp(log z * w)` for
`z ≠ 0`, with `Complex.log` the principal logarithm — satisfies

`(-x)^{I y} = exp(-π y) · x^{I y}`.

The factor `exp(-π y)` is `exp(log(-x) * I y)` with `log(-x) = log x + π I`,
because `arg(-x) = π`. The other edge `arg = -π` would give `exp(+π y)`. -/
theorem neg_cpow_I (x y : ℝ) (hx : 0 < x) :
    ((-x : ℝ) : ℂ) ^ (Complex.I * (y : ℂ)) =
      (Real.exp (-Real.pi * y) : ℂ) * ((x : ℂ) ^ (Complex.I * (y : ℂ))) := by
  have hxneg : -x < 0 := neg_lt_zero.mpr hx
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hnxC : ((-x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxneg.ne
  rw [Complex.cpow_def_of_ne_zero hnxC, Complex.cpow_def_of_ne_zero hxC,
    Complex.ofReal_exp, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  have hlogx : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
    (Complex.ofReal_log hx.le).symm
  have hlognx : Complex.log ((-x : ℝ) : ℂ) =
      (Real.log x : ℂ) + (Real.pi : ℂ) * Complex.I := by
    unfold Complex.log
    rw [arg_neg_real_of_pos x hx, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos hx]
  rw [hlognx, hlogx]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    ((Real.log x : ℂ) + (Real.pi : ℂ) * Complex.I) * (Complex.I * (y : ℂ))
        = (Real.log x : ℂ) * (Complex.I * (y : ℂ)) +
            (Real.pi : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
    _ = (Real.log x : ℂ) * (Complex.I * (y : ℂ)) +
          (Real.pi : ℂ) * (y : ℂ) * (-1) := by rw [hI]
    _ = ((-Real.pi * y : ℝ) : ℂ) + (Real.log x : ℂ) * (Complex.I * (y : ℂ)) := by
          rw [mul_neg_one, add_comm]
          push_cast
          rw [← neg_mul]

/-- Continuation factor of the right-wedge mode `x^{I y}` to the left-wedge
point `-x`, on the principal branch. -/
noncomputable def wedgeContinuation (x y : ℝ) : ℂ :=
  ((-x : ℝ) : ℂ) ^ (Complex.I * (y : ℂ)) / ((x : ℂ) ^ (Complex.I * (y : ℂ)))

theorem wedgeContinuation_eq (x y : ℝ) (hx : 0 < x) :
    wedgeContinuation x y = (Real.exp (-Real.pi * y) : ℂ) := by
  unfold wedgeContinuation
  rw [neg_cpow_I x y hx]
  have hpow : ((x : ℂ) ^ (Complex.I * (y : ℂ))) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl (by exact_mod_cast hx.ne')
  exact mul_div_cancel_right₀ _ hpow

/-- Modulus of the principal-branch continuation from the right-wedge point `1`
to the left-wedge point `-1`, at Rindler ratio `y`.

`bogoliubovRatio_eq` is the continuation theorem: this modulus equals
`e^{-π y}`. The identification with the Bogoliubov coefficient `|β / α|` is
the field `RindlerModeReading.modulus_is_continuation`, not this definition. -/
noncomputable def bogoliubovRatio (y : ℝ) : ℝ :=
  ‖wedgeContinuation 1 y‖

theorem bogoliubovRatio_eq (y : ℝ) :
    bogoliubovRatio y = Real.exp (-Real.pi * y) := by
  unfold bogoliubovRatio
  rw [wedgeContinuation_eq 1 y one_pos, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- At `y = ω / κ` the same modulus is `e^{-π ω / κ}`. -/
theorem bogoliubovRatio_frequency (ω κ : ℝ) :
    bogoliubovRatio (ω / κ) = Real.exp (-Real.pi * ω / κ) := by
  rw [bogoliubovRatio_eq]
  congr 1
  ring

theorem bogoliubovRatio_mem_Ioo (ω κ : ℝ) (hω : 0 < ω) (hκ : 0 < κ) :
    bogoliubovRatio (ω / κ) ∈ Set.Ioo (-1) 1 := by
  rw [bogoliubovRatio_frequency]
  refine ⟨?_, ?_⟩
  · linarith [Real.exp_pos (-Real.pi * ω / κ)]
  · rw [Real.exp_lt_one_iff]
    have hπω : 0 < Real.pi * ω := mul_pos Real.pi_pos hω
    rw [show -Real.pi * ω / κ = -(Real.pi * ω) / κ by
      refine congrArg (fun t => t / κ) ?_
      ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hπω) hκ

/-! ### 2. Two-mode squeeze -/

/-- Squared Schmidt coefficient `cₙ = (1 - q) qⁿ` of a geometric two-mode state. -/
noncomputable def schmidtCoeffSq (q : ℝ) (n : ℕ) : ℝ :=
  (1 - q) * q ^ n

/-- Amplitude `(tanh r)ⁿ / cosh r` of `|n⟩_L |n⟩_R` in the two-mode squeezed vacuum. -/
noncomputable def squeezeAmplitude (r : ℝ) (n : ℕ) : ℝ :=
  Real.tanh r ^ n / Real.cosh r

theorem schmidt_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < schmidtCoeffSq q n := by
  unfold schmidtCoeffSq
  exact mul_pos (sub_pos.mpr hq1) (pow_pos hq0 n)

theorem schmidt_succ (q : ℝ) (n : ℕ) :
    schmidtCoeffSq q (n + 1) = q * schmidtCoeffSq q n := by
  unfold schmidtCoeffSq
  rw [pow_succ]
  ring

/-- Consecutive squared Schmidt coefficients are in the ratio `q`, for `q ∈ (0, 1)`. -/
theorem schmidt_ratio (q : ℝ) (n : ℕ) (hq0 : 0 < q) (hq1 : q < 1) :
    schmidtCoeffSq q (n + 1) / schmidtCoeffSq q n = q := by
  have hc : schmidtCoeffSq q n ≠ 0 := (schmidt_pos q hq0 hq1 n).ne'
  rw [schmidt_succ, mul_div_cancel_right₀ _ hc]

/-- The squared coefficients are a geometric series: `∑ cₙ = 1` for `q ∈ [0, 1)`. -/
theorem hasSum_schmidt (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (schmidtCoeffSq q) 1 := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1).symm
  have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q)
  rw [mul_inv_cancel₀ hne] at hgeom
  exact hgeom.congr_fun fun n => by
    unfold schmidtCoeffSq
    rfl

theorem schmidt_tsum (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, schmidtCoeffSq q n = 1 :=
  (hasSum_schmidt q hq0 hq1).tsum_eq

theorem squeezeAmplitude_sq (r : ℝ) (n : ℕ) :
    squeezeAmplitude r n ^ 2 = schmidtCoeffSq (Real.tanh r ^ 2) n := by
  unfold squeezeAmplitude schmidtCoeffSq
  have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  have hc2 : Real.cosh r ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hsech : 1 / Real.cosh r ^ 2 = 1 - Real.tanh r ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff hc2]
    have hcancel : (Real.sinh r / Real.cosh r) ^ 2 * Real.cosh r ^ 2 = Real.sinh r ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ hc2]
    rw [sub_mul, one_mul, hcancel, ← Real.cosh_sq_sub_sinh_sq r]
  calc
    (Real.tanh r ^ n / Real.cosh r) ^ 2
        = (Real.tanh r ^ n) ^ 2 / Real.cosh r ^ 2 := by rw [div_pow]
    _ = Real.tanh r ^ (n * 2) / Real.cosh r ^ 2 := by rw [← pow_mul]
    _ = Real.tanh r ^ (2 * n) / Real.cosh r ^ 2 := by rw [Nat.mul_comm]
    _ = (Real.tanh r ^ 2) ^ n / Real.cosh r ^ 2 := by rw [pow_mul]
    _ = (Real.tanh r ^ 2) ^ n * (1 / Real.cosh r ^ 2) := by
          rw [div_eq_mul_inv, ← one_div]
    _ = (1 - Real.tanh r ^ 2) * (Real.tanh r ^ 2) ^ n := by
          rw [hsech, mul_comm]

theorem hasSum_squeezeAmplitude_sq (r : ℝ) :
    HasSum (fun n : ℕ => squeezeAmplitude r n ^ 2) 1 := by
  have hq1 : Real.tanh r ^ 2 < 1 := Real.tanh_sq_lt_one r
  have hq0 : 0 ≤ Real.tanh r ^ 2 := sq_nonneg _
  simpa [squeezeAmplitude_sq] using hasSum_schmidt _ hq0 hq1

/-- Rapidity whose `tanh` is the Bogoliubov ratio `e^{-π ω / κ}`. -/
noncomputable def squeezeRapidity (ω κ : ℝ) : ℝ :=
  Real.artanh (bogoliubovRatio (ω / κ))

theorem tanh_squeezeRapidity (ω κ : ℝ) (hω : 0 < ω) (hκ : 0 < κ) :
    Real.tanh (squeezeRapidity ω κ) = bogoliubovRatio (ω / κ) := by
  unfold squeezeRapidity
  exact Real.tanh_artanh (bogoliubovRatio_mem_Ioo ω κ hω hκ)

/-- `q = e^{-2 π ω / κ}`, the geometric base fixed by `|β / α| = e^{-π ω / κ}`. -/
noncomputable def rindlerBase (ω κ : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * ω / κ)

theorem rindlerBase_eq_continuation (ω κ : ℝ) :
    rindlerBase ω κ = bogoliubovRatio (ω / κ) ^ 2 := by
  rw [bogoliubovRatio_frequency, rindlerBase, ← Real.exp_nat_mul]
  congr 1
  ring

theorem rindlerBase_eq_tanh_sq (ω κ : ℝ) (hω : 0 < ω) (hκ : 0 < κ) :
    rindlerBase ω κ = Real.tanh (squeezeRapidity ω κ) ^ 2 := by
  rw [rindlerBase_eq_continuation, tanh_squeezeRapidity ω κ hω hκ]

theorem rindlerBase_mem_Ioo (ω κ : ℝ) (hω : 0 < ω) (hκ : 0 < κ) :
    0 < rindlerBase ω κ ∧ rindlerBase ω κ < 1 := by
  unfold rindlerBase
  constructor
  · positivity
  · rw [Real.exp_lt_one_iff]
    have hpos : 0 < 2 * Real.pi * ω := by positivity
    rw [show -2 * Real.pi * ω / κ = -(2 * Real.pi * ω) / κ by
      refine congrArg (fun t => t / κ) ?_
      ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hκ

/-- `tanh r = e^{-π ω / κ}` solves `|α|² - |β|² = 1` with `|β / α| = e^{-π ω / κ}`,
taking the positive branch `α = cosh r`, `β = sinh r`. Equivalently
`cosh² r = 1 / (1 - e^{-2 π ω / κ})`. -/
theorem bogoliubov_solved (ω κ : ℝ) (hω : 0 < ω) (hκ : 0 < κ) :
    Real.cosh (squeezeRapidity ω κ) ^ 2 - Real.sinh (squeezeRapidity ω κ) ^ 2 = 1 ∧
      Real.sinh (squeezeRapidity ω κ) / Real.cosh (squeezeRapidity ω κ) =
        bogoliubovRatio (ω / κ) ∧
      Real.cosh (squeezeRapidity ω κ) ^ 2 =
        1 / (1 - Real.exp (-2 * Real.pi * ω / κ)) := by
  set r := squeezeRapidity ω κ
  have ht : Real.tanh r = bogoliubovRatio (ω / κ) :=
    tanh_squeezeRapidity ω κ hω hκ
  have ht' : Real.tanh r = Real.exp (-Real.pi * ω / κ) := by
    rw [ht, bogoliubovRatio_frequency]
  have hsub : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  have hratio : Real.sinh r / Real.cosh r = bogoliubovRatio (ω / κ) := by
    rw [← Real.tanh_eq_sinh_div_cosh, ht]
  refine ⟨hsub, hratio, ?_⟩
  have hs : Real.sinh r = Real.tanh r * Real.cosh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos r).ne']
  have hfac : Real.cosh r ^ 2 * (1 - Real.tanh r ^ 2) = 1 := by
    calc
      Real.cosh r ^ 2 * (1 - Real.tanh r ^ 2)
          = Real.cosh r ^ 2 - (Real.tanh r * Real.cosh r) ^ 2 := by ring
      _ = Real.cosh r ^ 2 - Real.sinh r ^ 2 := by rw [hs]
      _ = 1 := hsub
  rw [ht'] at hfac
  have hexp : Real.exp (-Real.pi * ω / κ) ^ 2 =
      Real.exp (-2 * Real.pi * ω / κ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hfac
  have hlt : Real.exp (-2 * Real.pi * ω / κ) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < 2 * Real.pi * ω := by positivity
    rw [show -2 * Real.pi * ω / κ = -(2 * Real.pi * ω) / κ by
      refine congrArg (fun t => t / κ) ?_
      ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hκ
  have hden : 1 - Real.exp (-2 * Real.pi * ω / κ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt hlt).symm
  rw [eq_div_iff hden]
  exact hfac

/-- Physical reading of one Rindler mode. None of the fields is a temperature.

`modeExponent` is the scalar parameter of the continuation power, fixed to
`ω / κ` by `mode_is_pure_power`. `betaOverAlpha` is the Bogoliubov modulus
`|β / α|`. `reducedAmplitude` gives the amplitude at each level on the positive
squeeze branch. `Real.artanh` of a ratio in `(0, 1)` gives the positive rapidity
`r` with `α = cosh r` and `β = sinh r`.

`k_B = 1`, `κ > 0` and `arg = π` are conventions of the continuation, stated
in the module docstring, not further fields of this structure. -/
structure RindlerModeReading (ω κ : ℝ) where
  hω : 0 < ω
  hκ : 0 < κ
  modeExponent : ℝ
  mode_is_pure_power : modeExponent = ω / κ
  betaOverAlpha : ℝ
  modulus_is_continuation : betaOverAlpha = bogoliubovRatio modeExponent
  reducedAmplitude : ℕ → ℝ
  reduced_is_positive_squeeze : ∀ n,
    reducedAmplitude n = squeezeAmplitude (Real.artanh betaOverAlpha) n

/-- The continuation packaged as a reading. This does not derive the reading
from a field operator; it only shows the three equations can be satisfied
together without mentioning `unruhTemperature`. -/
noncomputable def RindlerModeReading.ofPurePower (ω κ : ℝ) (hω : 0 < ω) (hκ : 0 < κ) :
    RindlerModeReading ω κ where
  hω := hω
  hκ := hκ
  modeExponent := ω / κ
  mode_is_pure_power := rfl
  betaOverAlpha := bogoliubovRatio (ω / κ)
  modulus_is_continuation := rfl
  reducedAmplitude n := squeezeAmplitude (Real.artanh (bogoliubovRatio (ω / κ))) n
  reduced_is_positive_squeeze _ := rfl

/-! ### 3. Squared amplitudes and Gibbs weights -/

private lemma neg_mul_div (a b : ℝ) : -a / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private lemma neg_two_pi_div (ω κ : ℝ) :
    -2 * Real.pi * ω / κ = -(2 * Real.pi * ω / κ) := by
  have hcoef : -2 * Real.pi * ω = -(2 * Real.pi * ω) := by ring
  rw [hcoef]
  exact neg_mul_div _ _

/-- Gibbs weight of the level `n` for `H = ℏ ω n` at inverse temperature `β`
(`k_B = 1`): `(1 - e^{-β ℏ ω}) e^{-n β ℏ ω}`. -/
noncomputable def gibbsWeight (β ħ ω : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.exp (-β * ħ * ω)) * Real.exp (-(n : ℝ) * β * ħ * ω)

/-- The geometric weights with base `e^{-2 π ω / κ}` are the Gibbs weights
if and only if `β ℏ ω = 2 π ω / κ`. -/
theorem gibbs_iff_exponent (ω κ ħ β : ℝ) :
    (∀ n : ℕ, schmidtCoeffSq (rindlerBase ω κ) n = gibbsWeight β ħ ω n) ↔
      β * ħ * ω = 2 * Real.pi * ω / κ := by
  constructor
  · intro h
    have h0 := h 0
    simp only [schmidtCoeffSq, gibbsWeight, pow_zero, Nat.cast_zero, neg_zero, zero_mul,
      Real.exp_zero, mul_one] at h0
    have hq : rindlerBase ω κ = Real.exp (-β * ħ * ω) := by linarith
    unfold rindlerBase at hq
    rw [Real.exp_eq_exp] at hq
    calc
      β * ħ * ω = -(-β * ħ * ω) := by ring
      _ = -(-2 * Real.pi * ω / κ) := by rw [← hq]
      _ = -(-(2 * Real.pi * ω / κ)) := by rw [neg_two_pi_div]
      _ = 2 * Real.pi * ω / κ := by rw [neg_neg]
  · intro h n
    simp only [schmidtCoeffSq, gibbsWeight, rindlerBase]
    have hbase : -β * ħ * ω = -2 * Real.pi * ω / κ := by
      have hneg : -β * ħ * ω = -(β * ħ * ω) := by ring
      rw [hneg, h]
      exact (neg_two_pi_div ω κ).symm
    have hn : -(n : ℝ) * β * ħ * ω = (n : ℝ) * (-(2 * Real.pi * ω / κ)) := by
      calc
        -(n : ℝ) * β * ħ * ω = (n : ℝ) * (-(β * ħ * ω)) := by ring
        _ = (n : ℝ) * (-(2 * Real.pi * ω / κ)) := by rw [h]
    have hpow :
        Real.exp ((n : ℝ) * (-(2 * Real.pi * ω / κ))) =
          Real.exp (-(2 * Real.pi * ω / κ)) ^ n := by
      rw [← Real.exp_nat_mul]
    have hsign : -(2 * Real.pi * ω / κ) = -2 * Real.pi * ω / κ :=
      (neg_two_pi_div ω κ).symm
    rw [hbase, hn, hpow, hsign]

/-- Unruh temperature `T_U = ℏ κ / (2π)`, with `k_B = 1`.

Under `RindlerModeReading`, this is the unique temperature at which the
squared amplitudes equal the Gibbs weights at every level. See
`gibbs_iff_unruhTemperature` and `temperature_unique`. -/
noncomputable def unruhTemperature (ħ κ : ℝ) : ℝ :=
  ħ * κ / (2 * Real.pi)

theorem gibbs_iff_unruhTemperature (ω κ ħ β : ℝ) (hħ : 0 < ħ)
    (R : RindlerModeReading ω κ) :
    (∀ n : ℕ, R.reducedAmplitude n ^ 2 = gibbsWeight β ħ ω n) ↔
      1 / β = unruhTemperature ħ κ := by
  have hω : 0 < ω := R.hω
  have hκ : 0 < κ := R.hκ
  have hsq : ∀ n, R.reducedAmplitude n ^ 2 =
      schmidtCoeffSq (Real.tanh (squeezeRapidity ω κ) ^ 2) n := by
    intro n
    rw [R.reduced_is_positive_squeeze, R.modulus_is_continuation, R.mode_is_pure_power,
      squeezeAmplitude_sq]
    unfold squeezeRapidity
    rfl
  simp_rw [hsq]
  rw [← rindlerBase_eq_tanh_sq ω κ hω hκ, gibbs_iff_exponent]
  constructor
  · intro h
    have hβeq : β = 2 * Real.pi / (ħ * κ) := by
      field_simp [hω.ne', hκ.ne', hħ.ne'] at h ⊢
      linarith
    have hβne : β ≠ 0 := by
      rw [hβeq]
      positivity
    rw [div_eq_iff hβne, hβeq]
    unfold unruhTemperature
    field_simp [hħ.ne', hκ.ne', Real.pi_ne_zero]
  · intro hT
    have hTne : unruhTemperature ħ κ ≠ 0 := by
      unfold unruhTemperature
      positivity
    have hβne : β ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hT
      exact hTne hT.symm
    have hβeq : β = 1 / unruhTemperature ħ κ := by
      rw [div_eq_iff hβne] at hT
      rw [eq_div_iff hTne]
      linarith
    rw [hβeq]
    unfold unruhTemperature
    field_simp [hω.ne', hκ.ne', hħ.ne', Real.pi_ne_zero]

/-- The squared amplitudes of a mode reading equal the Gibbs weights at
`β = 1 / T_U`. -/
theorem one_temperature (κ ħ : ℝ) (hħ : 0 < ħ) {ω : ℝ} (R : RindlerModeReading ω κ) :
    ∀ n : ℕ, R.reducedAmplitude n ^ 2 =
      gibbsWeight (1 / unruhTemperature ħ κ) ħ ω n :=
  (gibbs_iff_unruhTemperature ω κ ħ (1 / unruhTemperature ħ κ) hħ R).mpr
    (one_div_one_div (unruhTemperature ħ κ))

/-- The squared amplitudes equal the Gibbs weights for every mode reading at
the common inverse temperature `β = 1 / T_U = 2π / (ℏ κ)`, which is unique. -/
theorem temperature_unique (κ ħ β : ℝ) (hκ : 0 < κ) (hħ : 0 < ħ) :
    (∀ ω : ℝ, 0 < ω → ∀ R : RindlerModeReading ω κ, ∀ n : ℕ,
        R.reducedAmplitude n ^ 2 = gibbsWeight β ħ ω n) ↔
      β = 1 / unruhTemperature ħ κ := by
  constructor
  · intro h
    let Rκ : RindlerModeReading κ κ := RindlerModeReading.ofPurePower κ κ hκ hκ
    have hT := (gibbs_iff_unruhTemperature κ κ ħ β hħ Rκ).mp (h κ hκ Rκ)
    have hTne : unruhTemperature ħ κ ≠ 0 := by
      unfold unruhTemperature
      positivity
    have hβne : β ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hT
      exact hTne hT.symm
    rw [div_eq_iff hβne] at hT
    rw [eq_div_iff hTne]
    linarith
  · intro hβ ω _hω R
    have hT : 1 / β = unruhTemperature ħ κ := by
      rw [hβ, one_div_one_div (unruhTemperature ħ κ)]
    exact (gibbs_iff_unruhTemperature ω κ ħ β hħ R).mpr hT

/-! ### 4. Entanglement entropy -/

/-- Mean occupation `n̄ = q / (1 - q)` of the geometric state. -/
noncomputable def meanOccupation (q : ℝ) : ℝ :=
  q / (1 - q)

/-- Bose entropy `(n̄ + 1) log(n̄ + 1) - n̄ log n̄`. -/
noncomputable def boseEntropy (nbar : ℝ) : ℝ :=
  (nbar + 1) * Real.log (nbar + 1) - nbar * Real.log nbar

/-- Entanglement entropy `S = -∑ cₙ log cₙ` computed from the geometric
squared Schmidt coefficients. -/
noncomputable def entanglementEntropy (q : ℝ) : ℝ :=
  -∑' n : ℕ, schmidtCoeffSq q n * Real.log (schmidtCoeffSq q n)

theorem meanOccupation_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < meanOccupation q := by
  unfold meanOccupation
  exact div_pos hq0 (sub_pos.mpr hq1)

theorem meanOccupation_succ (q : ℝ) (hq1 : q < 1) :
    meanOccupation q + 1 = 1 / (1 - q) := by
  unfold meanOccupation
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1).symm
  calc
    q / (1 - q) + 1 = q / (1 - q) + (1 - q) / (1 - q) := by rw [div_self hne]
    _ = (q + (1 - q)) / (1 - q) := by rw [← add_div]
    _ = 1 / (1 - q) := by
      congr 1
      ring

theorem boseEntropy_alt (x : ℝ) (hx : 0 < x) :
    boseEntropy x = Real.log (x + 1) + x * Real.log (1 + 1 / x) := by
  unfold boseEntropy
  have hx1 : 0 < x + 1 := by linarith
  have hdiv : (x + 1) / x = 1 + 1 / x := by field_simp
  calc
    (x + 1) * Real.log (x + 1) - x * Real.log x
        = Real.log (x + 1) + x * (Real.log (x + 1) - Real.log x) := by ring
    _ = Real.log (x + 1) + x * Real.log ((x + 1) / x) := by
          rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hx)]
    _ = Real.log (x + 1) + x * Real.log (1 + 1 / x) := by rw [hdiv]

theorem boseEntropy_pos (x : ℝ) (hx : 0 < x) : 0 < boseEntropy x := by
  rw [boseEntropy_alt x hx]
  have h1 : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have hrec : 0 < 1 / x := div_pos one_pos hx
  have h2 : 0 < Real.log (1 + 1 / x) := Real.log_pos (by linarith)
  positivity

theorem boseEntropy_eq_logForm (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    boseEntropy (meanOccupation q) =
      -Real.log (1 - q) - meanOccupation q * Real.log q := by
  set x : ℝ := meanOccupation q
  have hx : 0 < x := meanOccupation_pos q hq0 hq1
  have hsum : x + 1 = 1 / (1 - q) := meanOccupation_succ q hq1
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1).symm
  have hxlog : Real.log x = Real.log q - Real.log (1 - q) := by
    rw [show x = q / (1 - q) by rfl, Real.log_div hq0.ne' hne]
  have hlog1 : Real.log (x + 1) = -Real.log (1 - q) := by
    rw [hsum, Real.log_div one_ne_zero hne, Real.log_one, zero_sub]
  calc
    boseEntropy x
        = (x + 1) * Real.log (x + 1) - x * Real.log x := rfl
    _ = (x + 1) * (-Real.log (1 - q)) - x * (Real.log q - Real.log (1 - q)) := by
          rw [hlog1, hxlog]
    _ = -Real.log (1 - q) - x * Real.log q := by ring

theorem schmidt_log (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Real.log (schmidtCoeffSq q n) = Real.log (1 - q) + n * Real.log q := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1).symm
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0.ne'
  unfold schmidtCoeffSq
  rw [Real.log_mul hne hqn, Real.log_pow]

theorem hasSum_schmidt_log (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => schmidtCoeffSq q n * Real.log (schmidtCoeffSq q n))
      (Real.log (1 - q) + meanOccupation q * Real.log q) := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1).symm
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hsplit : ∀ n : ℕ,
      schmidtCoeffSq q n * Real.log (schmidtCoeffSq q n) =
        ((1 - q) * Real.log (1 - q)) * q ^ n +
          ((1 - q) * Real.log q) * (n * q ^ n) := by
    intro n
    rw [schmidt_log q hq0 hq1 n]
    unfold schmidtCoeffSq
    rw [mul_add]
    ring
  have h1 := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left ((1 - q) * Real.log (1 - q))
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := q) hnorm).mul_left
    ((1 - q) * Real.log q)
  have hgot := (h1.add h2).congr_fun hsplit
  have hval :
      ((1 - q) * Real.log (1 - q)) * (1 - q)⁻¹ +
          ((1 - q) * Real.log q) * (q / (1 - q) ^ 2) =
        Real.log (1 - q) + meanOccupation q * Real.log q := by
    unfold meanOccupation
    field_simp [hne]
  rw [hval] at hgot
  exact hgot

theorem summable_entanglement (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ => schmidtCoeffSq q n * Real.log (schmidtCoeffSq q n)) :=
  (hasSum_schmidt_log q hq0 hq1).summable

theorem entanglementEntropy_eq_bose (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    entanglementEntropy q = boseEntropy (meanOccupation q) := by
  unfold entanglementEntropy
  rw [(hasSum_schmidt_log q hq0 hq1).tsum_eq, boseEntropy_eq_logForm q hq0 hq1]
  ring

theorem entanglementEntropy_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < entanglementEntropy q := by
  rw [entanglementEntropy_eq_bose q hq0 hq1]
  exact boseEntropy_pos _ (meanOccupation_pos q hq0 hq1)

end Unification.Unruh

namespace Unification.Jacobson

open Matrix Unification.Unruh

/-- Build a `HorizonThermo` whose `TU` is the quotient `unruhTemperature ħ κ`.

The field `unruh_temp` follows by `rfl` from the definition of `TU` as
`ħ κ / (2π)`. Under `RindlerModeReading`, `gibbs_iff_unruhTemperature`
characterizes this temperature by equality of squared amplitudes and Gibbs
weights at every level. `ofUnruh_temperature` gives that equality at `TU`.
See `Geometry.Pencils.ofUnruh` in `Unification.Geometry` for the corresponding
smart constructor on coordinate pencils. -/
noncomputable def HorizonThermo.ofUnruh {d : ℕ}
    (T R : Matrix (Fin d) (Fin d) ℝ)
    (T_symm : T.IsSymm) (R_symm : R.IsSymm)
    (η : ℝ) (η_pos : 0 < η)
    (ħ : ℝ) (ħ_pos : 0 < ħ)
    (κ : ℝ) (κ_pos : 0 < κ)
    (c : ℝ) (c_pos : 0 < c)
    (deltaQ deltaA : (Fin d → ℝ) → ℝ)
    (heat_flux : ∀ k, IsNull k → deltaQ k = (κ * c) * (k ⬝ᵥ (T *ᵥ k)))
    (raychaudhuri_area : ∀ k, IsNull k → deltaA k = c * (k ⬝ᵥ (R *ᵥ k)))
    (clausius : ∀ k, IsNull k →
      deltaQ k = unruhTemperature ħ κ * η * deltaA k) :
    HorizonThermo d where
  T := T
  R := R
  T_symm := T_symm
  R_symm := R_symm
  η := η
  η_pos := η_pos
  ħ := ħ
  ħ_pos := ħ_pos
  κ := κ
  κ_pos := κ_pos
  c := c
  c_pos := c_pos
  deltaQ := deltaQ
  deltaA := deltaA
  TU := unruhTemperature ħ κ
  heat_flux := heat_flux
  unruh_temp := by
    unfold unruhTemperature
    rfl
  raychaudhuri_area := raychaudhuri_area
  clausius := clausius

/-- `ofUnruh` sets `TU` by `rfl`. Under a mode reading, the squared amplitudes
equal the Gibbs weights at inverse temperature `1 / TU`. -/
theorem HorizonThermo.ofUnruh_temperature {d : ℕ}
    (T R : Matrix (Fin d) (Fin d) ℝ)
    (T_symm : T.IsSymm) (R_symm : R.IsSymm)
    (η : ℝ) (η_pos : 0 < η)
    (ħ : ℝ) (ħ_pos : 0 < ħ)
    (κ : ℝ) (κ_pos : 0 < κ)
    (c : ℝ) (c_pos : 0 < c)
    (deltaQ deltaA : (Fin d → ℝ) → ℝ)
    (heat_flux : ∀ k, IsNull k → deltaQ k = (κ * c) * (k ⬝ᵥ (T *ᵥ k)))
    (raychaudhuri_area : ∀ k, IsNull k → deltaA k = c * (k ⬝ᵥ (R *ᵥ k)))
    (clausius : ∀ k, IsNull k →
      deltaQ k = unruhTemperature ħ κ * η * deltaA k)
    {ω : ℝ} (reading : RindlerModeReading ω κ) :
    (HorizonThermo.ofUnruh T R T_symm R_symm η η_pos ħ ħ_pos κ κ_pos c c_pos
        deltaQ deltaA heat_flux raychaudhuri_area clausius).TU =
      unruhTemperature ħ κ ∧
      ∀ n : ℕ, reading.reducedAmplitude n ^ 2 =
        gibbsWeight (1 / unruhTemperature ħ κ) ħ ω n :=
  ⟨rfl, one_temperature κ ħ ħ_pos reading⟩

end Unification.Jacobson

#print axioms Unification.Unruh.arg_neg_real_of_pos
#print axioms Unification.Unruh.neg_cpow_I
#print axioms Unification.Unruh.wedgeContinuation_eq
#print axioms Unification.Unruh.bogoliubovRatio_eq
#print axioms Unification.Unruh.bogoliubovRatio_frequency
#print axioms Unification.Unruh.hasSum_schmidt
#print axioms Unification.Unruh.schmidt_ratio
#print axioms Unification.Unruh.squeezeAmplitude_sq
#print axioms Unification.Unruh.hasSum_squeezeAmplitude_sq
#print axioms Unification.Unruh.bogoliubov_solved
#print axioms Unification.Unruh.rindlerBase_eq_continuation
#print axioms Unification.Unruh.rindlerBase_eq_tanh_sq
#print axioms Unification.Unruh.gibbs_iff_exponent
#print axioms Unification.Unruh.gibbs_iff_unruhTemperature
#print axioms Unification.Unruh.one_temperature
#print axioms Unification.Unruh.temperature_unique
#print axioms Unification.Unruh.hasSum_schmidt_log
#print axioms Unification.Unruh.summable_entanglement
#print axioms Unification.Unruh.entanglementEntropy_eq_bose
#print axioms Unification.Unruh.entanglementEntropy_pos
#print axioms Unification.Jacobson.HorizonThermo.ofUnruh_temperature
