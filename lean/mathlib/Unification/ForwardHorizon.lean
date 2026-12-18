import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Unification.SlowCombinations

/-!
# Forward prediction horizon from high dimension

For `N > 0` free oscillators with frequencies in `[0, F]` (`F > 0`) and any phase tolerance
`η > 0`, some nonzero signed combination with coefficients in `{-1, 0, 1}` stays within `η`
of its starting value over the horizon `H(N, F, η) = η * (2 ^ N - 1) / (2 * π * N * F)`.

This module establishes five results:

1. **Slow-combination horizon.** Reusing `Unification.SlowCombinations.exists_slow_collective_phase`
   and `Unification.SlowCombinations.exists_slow_combination`, a nonzero signed combination of `N`
   free oscillators with frequencies in `[0, F]` has collective phase displacement at most `η` on
   `[0, H(N, F, η)]` (and over any forward window of length at most `H(N, F, η)`).
2. **Unbounded growth with dimension.** For fixed `F > 0` and `η > 0`, `H(N, F, η)` is strictly
   increasing for `N ≥ 1`, grows by at least a factor of `4 / 3` at each step `N → N + 1`
   (`N ≥ 1`), and diverges to `∞` as `N → ∞`.
3. **Single-oscillator contrast.** A single free oscillator of frequency `f > 0` has exact phase
   horizon `η / (2 * π * f)` at tolerance `η`: displacement is at most `η` on `[0, η / (2 * π * f)]`
   and strictly exceeds `η` for every `t > η / (2 * π * f)`. By contrast, `N` coordinates achieve
   a horizon at least `(4 / 3) ^ (N - 1)` times `η / (2 * π * F)`.
4. **Quadratic gradient flow never finishes.** Along the diagonal gradient flow
   `xᵢ(t) = xᵢ(0) * exp (-λᵢ * t)` for `V(x) = (1 / 2) * ∑ λᵢ xᵢ²` with all `λᵢ > 0`,
   `V` is strictly decreasing whenever `x(0) ≠ 0`, never reaches its minimum `0` in finite time,
   stays at least `(1 / 2) * λⱼ xⱼ(0)² * exp (-2 * λⱼ * t)` for every mode `j`, requires time at
   least `(1 / (2 * λⱼ)) * log (λⱼ xⱼ(0)² / (2 * ε))` to reach target `ε > 0`, and has this time
   bound strictly lengthened when a strictly slower mode is added (either with at least as much
   initial mode energy above `ε`, or at the same amplitude when the new mode starts at least
   `e * ε` in energy).
5. **Combined statement.** Side by side, quadratic gradient descent on `d` modes lasts at least as
   long as its slowest mode requires and never terminates in finite time, while `N` free
   oscillators possess a collective coordinate with prediction horizon at least `H(N, F, η)`.

THESIS: learning is descent on a high-dimensional landscape whose structure comes from the world;
more dimensions give slower coordinates; a slow coordinate is predictive; so a higher-dimensional
representation looks further forward.

What is NOT shown: these theorems prove the existence of slow collective phase combinations and
exact lower bounds on diagonal quadratic gradient flow. They do not show that any particular
physical, biological, or learned system discovers, selects, or uses these coordinates.
-/

namespace Unification.ForwardHorizon

open scoped BigOperators
open Filter Unification.SlowCombinations

/-! ## 1. Prediction horizon from a slow combination -/

/-- The collective phase formed by a signed integer combination `k` of `N` free oscillators. -/
noncomputable def collectivePhase {N : ℕ} (k : Fin N → ℤ) (f θ₀ : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (k i : ℝ) * freePhase f θ₀ i t

/-- The forward prediction horizon `η * (2 ^ N - 1) / (2 * π * N * F)` for `N` free oscillators
with frequencies in `[0, F]` at phase tolerance `η`. -/
noncomputable def horizon (N : ℕ) (F η : ℝ) : ℝ :=
  η * ((2 : ℝ) ^ N - 1) / (2 * Real.pi * (N : ℝ) * F)

/-- For `N ≥ 1`, `2 ^ N - 1` is strictly positive as a real number. -/
theorem two_pow_sub_one_pos {N : ℕ} (hN : 0 < N) : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
  have hpow : (1 : ℝ) < (2 : ℝ) ^ N := one_lt_pow₀ (by norm_num) hN.ne'
  linarith

/-- The prediction horizon is strictly positive whenever `N > 0`, `F > 0`, and `η > 0`. -/
theorem horizon_pos {N : ℕ} (hN : 0 < N) {F η : ℝ} (hF : 0 < F) (hη : 0 < η) :
    0 < horizon N F η := by
  unfold horizon
  have hnum : 0 < η * ((2 : ℝ) ^ N - 1) := mul_pos hη (two_pow_sub_one_pos hN)
  have hden : 0 < 2 * Real.pi * (N : ℝ) * F := by
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    positivity
  exact div_pos hnum hden

/-- For `N > 0` free oscillators with frequencies in `[0, F]` (`F > 0`) and tolerance `η > 0`,
there is a nonzero signed combination `k` with entries in `{-1, 0, 1}` whose collective phase
stays within `η` of its time-zero value for every `t` in `[0, horizon N F η]`. -/
theorem exists_slow_collective_horizon {N : ℕ} (hN : 0 < N) {F η : ℝ}
    (hF : 0 < F) (hη : 0 < η) (f θ₀ : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ∃ k : Fin N → ℤ, k ≠ 0 ∧
      (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ horizon N F η →
        |collectivePhase k f θ₀ t - collectivePhase k f θ₀ 0| ≤ η := by
  obtain ⟨k, hk, hcoeff, hmove⟩ := exists_slow_collective_phase hN f θ₀ hf
  refine ⟨k, hk, hcoeff, fun t ht htH => ?_⟩
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N - 1 := two_pow_sub_one_pos hN
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrate : 0 ≤ (N : ℝ) * F / ((2 : ℝ) ^ N - 1) := by positivity
  have hcancel :
      2 * Real.pi * horizon N F η * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) = η := by
    unfold horizon
    field_simp [hN'.ne', hpow.ne', hpi.ne', hF.ne']
  calc
    |collectivePhase k f θ₀ t - collectivePhase k f θ₀ 0|
      ≤ 2 * Real.pi * t * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) := hmove t ht
    _ ≤ 2 * Real.pi * horizon N F η * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) := by
      have h1 : 2 * Real.pi * t ≤ 2 * Real.pi * horizon N F η :=
        mul_le_mul_of_nonneg_left htH (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hrate
    _ = η := hcancel

/-- The same nonzero signed combination predicts its collective phase from any present time `t₀`
over every forward step `Δt ∈ [0, horizon N F η]` to within `η`. -/
theorem exists_slow_collective_horizon_from {N : ℕ} (hN : 0 < N) {F η : ℝ}
    (hF : 0 < F) (hη : 0 < η) (f θ₀ : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ∃ k : Fin N → ℤ, k ≠ 0 ∧
      (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
      ∀ t₀ Δt : ℝ, 0 ≤ Δt → Δt ≤ horizon N F η →
        |collectivePhase k f θ₀ (t₀ + Δt) - collectivePhase k f θ₀ t₀| ≤ η := by
  obtain ⟨k, hk, hcoeff, hfreq⟩ := exists_slow_combination hN f hf
  refine ⟨k, hk, hcoeff, fun t₀ Δt hΔt hΔtH => ?_⟩
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N - 1 := two_pow_sub_one_pos hN
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdiff :
      collectivePhase k f θ₀ (t₀ + Δt) - collectivePhase k f θ₀ t₀ =
        (2 * Real.pi * Δt) * ∑ i, (k i : ℝ) * f i := by
    unfold collectivePhase
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold freePhase
    ring
  have hposΔ : 0 ≤ 2 * Real.pi * Δt := by positivity
  have hrate : 0 ≤ (N : ℝ) * F / ((2 : ℝ) ^ N - 1) := by positivity
  have hcancel :
      2 * Real.pi * horizon N F η * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) = η := by
    unfold horizon
    field_simp [hN'.ne', hpow.ne', hpi.ne', hF.ne']
  rw [hdiff, abs_mul, abs_of_nonneg hposΔ]
  calc
    2 * Real.pi * Δt * |∑ i, (k i : ℝ) * f i|
      ≤ 2 * Real.pi * Δt * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) :=
      mul_le_mul_of_nonneg_left hfreq hposΔ
    _ ≤ 2 * Real.pi * horizon N F η * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) := by
      have h1 : 2 * Real.pi * Δt ≤ 2 * Real.pi * horizon N F η :=
        mul_le_mul_of_nonneg_left hΔtH (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hrate
    _ = η := hcancel

/-! ## 2. Unbounded and strictly increasing horizon in dimension `N` -/

/-- The dimensionless dimension-dependent factor `(2 ^ N - 1) / N` in the prediction horizon. -/
noncomputable def horizonFactor (N : ℕ) : ℝ :=
  ((2 : ℝ) ^ N - 1) / (N : ℝ)

/-- The horizon factors into the single-oscillator scale `η / (2 * π * F)` times `(2 ^ N - 1) / N`. -/
theorem horizon_eq_mul_factor (N : ℕ) (F η : ℝ) :
    horizon N F η = (η / (2 * Real.pi * F)) * horizonFactor N := by
  unfold horizon horizonFactor
  ring

/-- For every `N ≥ 1`, `(2 ^ (N + 1) - 1) / (N + 1) > (2 ^ N - 1) / N`. -/
theorem horizonFactor_lt_succ {N : ℕ} (hN : 1 ≤ N) :
    horizonFactor N < horizonFactor (N + 1) := by
  unfold horizonFactor
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ hNpos hN1pos]
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hdiff :
      ((2 : ℝ) ^ (N + 1) - 1) * (N : ℝ) - ((2 : ℝ) ^ N - 1) * ((N + 1 : ℕ) : ℝ) =
        ((N : ℝ) - 1) * (2 : ℝ) ^ N + 1 := by
    push_cast
    rw [pow_succ]
    ring
  have hnonneg : (0 : ℝ) ≤ ((N : ℝ) - 1) * (2 : ℝ) ^ N :=
    mul_nonneg (sub_nonneg.mpr hNge) hpow.le
  linarith

/-- For fixed `F > 0` and `η > 0`, adding one oscillator strictly increases the horizon
for every `N ≥ 1`. -/
theorem horizon_lt_succ {N : ℕ} (hN : 1 ≤ N) {F η : ℝ} (hF : 0 < F) (hη : 0 < η) :
    horizon N F η < horizon (N + 1) F η := by
  rw [horizon_eq_mul_factor, horizon_eq_mul_factor]
  have hscale : 0 < η / (2 * Real.pi * F) := by positivity
  exact mul_lt_mul_of_pos_left (horizonFactor_lt_succ hN) hscale

/-- For fixed `F > 0` and `η > 0`, `horizon N F η` is strictly increasing on `{N | 1 ≤ N}`. -/
theorem horizon_strictMonoOn {F η : ℝ} (hF : 0 < F) (hη : 0 < η) :
    StrictMonoOn (fun N : ℕ => horizon N F η) {N : ℕ | 1 ≤ N} := by
  intro m hm n hn hmn
  change 1 ≤ m at hm
  have hle : m + 1 ≤ n := hmn
  clear hn hmn
  induction n, hle using Nat.le_induction with
  | base => exact horizon_lt_succ hm hF hη
  | succ k hk ih => exact lt_trans ih (horizon_lt_succ (by omega) hF hη)

/-- For every `N ≥ 1`, `(2 ^ (N + 1) - 1) / (N + 1) ≥ (4 / 3) * (2 ^ N - 1) / N`. -/
theorem horizonFactor_succ_ge_four_thirds {N : ℕ} (hN : 1 ≤ N) :
    (4 / 3 : ℝ) * horizonFactor N ≤ horizonFactor (N + 1) := by
  by_cases h1 : N = 1
  · subst h1
    unfold horizonFactor
    norm_num
  · have h2 : 2 ≤ N := by omega
    unfold horizonFactor
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (4 / 3 : ℝ) * (((2 : ℝ) ^ N - 1) / (N : ℝ)) =
        (4 * ((2 : ℝ) ^ N - 1)) / (3 * (N : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) hN1pos]
    have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hdiff :
        ((2 : ℝ) ^ (N + 1) - 1) * (3 * (N : ℝ)) -
          4 * ((2 : ℝ) ^ N - 1) * ((N + 1 : ℕ) : ℝ) =
        (2 * (N : ℝ) - 4) * (2 : ℝ) ^ N + (N : ℝ) + 4 := by
      push_cast
      rw [pow_succ]
      ring
    have hnonneg : (0 : ℝ) ≤ (2 * (N : ℝ) - 4) * (2 : ℝ) ^ N :=
      mul_nonneg (by linarith) hpow.le
    linarith

/-- For fixed `F > 0` and `η > 0`, adding one oscillator multiplies the horizon by at least `4 / 3`
for every `N ≥ 1` (and in particular for every `N ≥ 2`). -/
theorem horizon_succ_ge_four_thirds {N : ℕ} (hN : 1 ≤ N) {F η : ℝ} (hF : 0 < F) (hη : 0 < η) :
    (4 / 3 : ℝ) * horizon N F η ≤ horizon (N + 1) F η := by
  rw [horizon_eq_mul_factor, horizon_eq_mul_factor]
  have hscale : 0 ≤ η / (2 * Real.pi * F) := by positivity
  calc
    (4 / 3 : ℝ) * (η / (2 * Real.pi * F) * horizonFactor N)
      = (η / (2 * Real.pi * F)) * ((4 / 3 : ℝ) * horizonFactor N) := by ring
    _ ≤ (η / (2 * Real.pi * F)) * horizonFactor (N + 1) :=
      mul_le_mul_of_nonneg_left (horizonFactor_succ_ge_four_thirds hN) hscale

/-- Iterating the `4 / 3` step bound gives exponential growth `horizon N F η ≥ (4 / 3) ^ (N - 1) * horizon 1 F η`
for all `N ≥ 1`. -/
theorem horizon_ge_four_thirds_pow {N : ℕ} (hN : 1 ≤ N) {F η : ℝ} (hF : 0 < F) (hη : 0 < η) :
    (4 / 3 : ℝ) ^ (N - 1) * horizon 1 F η ≤ horizon N F η := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ']
    calc
      (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k - 1) * horizon 1 F η
        = (4 / 3 : ℝ) * ((4 / 3 : ℝ) ^ (k - 1) * horizon 1 F η) := by ring
      _ ≤ (4 / 3 : ℝ) * horizon k F η := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ horizon (k + 1) F η := horizon_succ_ge_four_thirds hk hF hη

private theorem two_pow_ge_sq_add_one {N : ℕ} (hN : 5 ≤ N) :
    (N : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ 2 k
    push_cast
    nlinarith

/-- For `N ≥ 5`, `(2 ^ N - 1) / N ≥ N`. -/
theorem horizonFactor_ge_self {N : ℕ} (hN : 5 ≤ N) :
    (N : ℝ) ≤ horizonFactor N := by
  unfold horizonFactor
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hNpos]
  have hpow := two_pow_ge_sq_add_one hN
  nlinarith

/-- For fixed `F > 0` and `η > 0`, the prediction horizon diverges to `∞` as `N → ∞`. -/
theorem horizon_tendsto_atTop {F η : ℝ} (hF : 0 < F) (hη : 0 < η) :
    Tendsto (fun N : ℕ => horizon N F η) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let c : ℝ := η / (2 * Real.pi * F)
  have hc : 0 < c := by positivity
  refine ⟨max 5 ⌈M / c⌉₊, fun N hN => ?_⟩
  have hN5 : 5 ≤ N := le_trans (le_max_left _ _) hN
  have hNM : ⌈M / c⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hMle : M / c ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNM)
  have hfac : (N : ℝ) ≤ horizonFactor N := horizonFactor_ge_self hN5
  calc
    M = c * (M / c) := by field_simp [hc.ne']
    _ ≤ c * (N : ℝ) := mul_le_mul_of_nonneg_left hMle hc.le
    _ ≤ c * horizonFactor N := mul_le_mul_of_nonneg_left hfac hc.le
    _ = horizon N F η := (horizon_eq_mul_factor N F η).symm

/-! ## 3. Single-oscillator horizon and contrast with `N` coordinates -/

/-- The real-valued phase of a single free oscillator with frequency `f` and initial phase `θ₀`. -/
noncomputable def singlePhase (f θ₀ t : ℝ) : ℝ :=
  θ₀ + 2 * Real.pi * t * f

/-- The exact forward prediction horizon `η / (2 * π * f)` of a single free oscillator
of frequency `f` at phase tolerance `η`. -/
noncomputable def singleHorizon (f η : ℝ) : ℝ :=
  η / (2 * Real.pi * f)

/-- `singlePhase` agrees with `SlowCombinations.freePhase` on a one-oscillator family. -/
theorem singlePhase_eq_freePhase (f θ₀ t : ℝ) :
    singlePhase f θ₀ t = freePhase (fun _ : Fin 1 => f) (fun _ : Fin 1 => θ₀) 0 t := by
  unfold singlePhase freePhase
  ring

/-- For `f ≥ 0` and `t ≥ 0`, the absolute phase displacement of a single oscillator from time zero
is `2 * π * t * f`. -/
theorem singlePhase_displacement {f : ℝ} (hf : 0 ≤ f) (θ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |singlePhase f θ₀ t - singlePhase f θ₀ 0| = 2 * Real.pi * t * f := by
  have hsub : singlePhase f θ₀ t - singlePhase f θ₀ 0 = 2 * Real.pi * t * f := by
    unfold singlePhase
    ring
  rw [hsub, abs_of_nonneg (by positivity)]

/-- Up to `singleHorizon f η`, a single oscillator of frequency `f > 0` stays within `η`
of its starting phase. -/
theorem singleOscillator_within_horizon {f η : ℝ} (hf : 0 < f) (θ₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ singleHorizon f η) :
    |singlePhase f θ₀ t - singlePhase f θ₀ 0| ≤ η := by
  rw [singlePhase_displacement hf.le θ₀ ht]
  have hden : 0 < 2 * Real.pi * f := by positivity
  have hle : t * (2 * Real.pi * f) ≤ η := (le_div_iff₀ hden).mp htH
  linarith

/-- Strictly past `singleHorizon f η`, a single oscillator of frequency `f > 0` has phase
displacement strictly exceeding `η`. -/
theorem singleOscillator_exceeds_horizon {f η : ℝ} (hf : 0 < f) (hη : 0 < η) (θ₀ : ℝ)
    {t : ℝ} (htH : singleHorizon f η < t) :
    η < |singlePhase f θ₀ t - singlePhase f θ₀ 0| := by
  have hden : 0 < 2 * Real.pi * f := by positivity
  have hHpos : 0 < singleHorizon f η := div_pos hη hden
  have ht : 0 ≤ t := (lt_trans hHpos htH).le
  rw [singlePhase_displacement hf.le θ₀ ht]
  have hlt : η < t * (2 * Real.pi * f) := (div_lt_iff₀ hden).mp htH
  linarith

/-- Exact horizon characterization for a single oscillator of frequency `f > 0`: for `t ≥ 0`,
its phase displacement stays within `η` if and only if `t ≤ singleHorizon f η`. -/
theorem singleOscillator_horizon_iff {f η : ℝ} (hf : 0 < f) (hη : 0 < η) (θ₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    |singlePhase f θ₀ t - singlePhase f θ₀ 0| ≤ η ↔ t ≤ singleHorizon f η := by
  constructor
  · intro hle
    by_contra hgt
    exact (not_lt_of_ge hle) (singleOscillator_exceeds_horizon hf hη θ₀ (lt_of_not_ge hgt))
  · exact singleOscillator_within_horizon hf θ₀ ht

/-- For `N = 1`, the multi-oscillator horizon reduces to the single-oscillator horizon at `F`. -/
theorem horizon_one_eq_singleHorizon (F η : ℝ) :
    horizon 1 F η = singleHorizon F η := by
  unfold horizon singleHorizon
  norm_num

/-- `N` oscillators achieve a collective horizon at least `(4 / 3) ^ (N - 1)` times the
single-oscillator horizon at the top frequency `F`. -/
theorem horizon_ge_singleHorizon_exp {N : ℕ} (hN : 1 ≤ N) {F η : ℝ} (hF : 0 < F) (hη : 0 < η) :
    (4 / 3 : ℝ) ^ (N - 1) * singleHorizon F η ≤ horizon N F η := by
  rw [← horizon_one_eq_singleHorizon F η]
  exact horizon_ge_four_thirds_pow hN hF hη

/-! ## 4. Quadratic gradient flow never finishes in high dimension -/

/-- The diagonal quadratic potential `V(x) = (1 / 2) * ∑ i, lam i * (x i) ^ 2`. -/
noncomputable def quadPotential {d : ℕ} (lam x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, lam i * (x i) ^ 2

/-- The gradient flow `xᵢ(t) = xᵢ(0) * exp (-lamᵢ * t)` for `quadPotential lam`. -/
noncomputable def gradFlow {d : ℕ} (lam x₀ : Fin d → ℝ) (t : ℝ) (i : Fin d) : ℝ :=
  x₀ i * Real.exp (-(lam i) * t)

/-- The time required for a single mode with rate `r` and initial amplitude `a` to reduce its
quadratic energy `(1 / 2) * r * a ^ 2 * exp (-2 * r * t)` to threshold `ε`. -/
noncomputable def modeDescentTime (r a ε : ℝ) : ℝ :=
  (1 / (2 * r)) * Real.log (r * a ^ 2 / (2 * ε))

/-- The quadratic potential with positive rates is nonnegative everywhere. -/
theorem quadPotential_nonneg {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (x : Fin d → ℝ) :
    0 ≤ quadPotential lam x := by
  unfold quadPotential
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (sq_nonneg _)

/-- With all rates positive, `x = 0` is the unique global minimum of `quadPotential lam`,
attaining value `0`. -/
theorem quadPotential_eq_zero_iff {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    (x : Fin d → ℝ) :
    quadPotential lam x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold quadPotential at h
    have hsum : ∑ i : Fin d, lam i * (x i) ^ 2 = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hlam i).le (sq_nonneg (x i))).mp hsum
    ext i
    have hi : lam i * (x i) ^ 2 = 0 := hall i (Finset.mem_univ i)
    have hsq : (x i) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (hlam i).ne'
    exact sq_eq_zero_iff.mp hsq
  · intro hx
    subst hx
    simp [quadPotential]

/-- Exact mode-sum formula for the potential along the diagonal gradient flow. -/
theorem quadPotential_gradFlow_eq {d : ℕ} (lam x₀ : Fin d → ℝ) (t : ℝ) :
    quadPotential lam (gradFlow lam x₀ t) =
      (1 / 2 : ℝ) * ∑ i, lam i * (x₀ i) ^ 2 * Real.exp (-(2 * lam i * t)) := by
  unfold quadPotential gradFlow
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hexp : (Real.exp (-(lam i) * t)) ^ 2 = Real.exp (-(2 * lam i * t)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc
    lam i * (x₀ i * Real.exp (-(lam i) * t)) ^ 2
      = lam i * (x₀ i) ^ 2 * (Real.exp (-(lam i) * t)) ^ 2 := by ring
    _ = lam i * (x₀ i) ^ 2 * Real.exp (-(2 * lam i * t)) := by rw [hexp]

/-- Starting at the minimum `x₀ = 0`, the potential stays identically `0` along the flow. -/
theorem quadPotential_along_flow_zero {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    quadPotential lam (gradFlow lam 0 t) = 0 := by
  simp [quadPotential, gradFlow]

/-- (a) Along the diagonal gradient flow with all `lam i > 0`, `quadPotential` is strictly
decreasing in time whenever `x₀ ≠ 0`. -/
theorem quadPotential_strictAnti_along_flow {d : ℕ} {lam x₀ : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hx₀ : x₀ ≠ 0) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    quadPotential lam (gradFlow lam x₀ t₂) < quadPotential lam (gradFlow lam x₀ t₁) := by
  have hex : ∃ j : Fin d, x₀ j ≠ 0 := by
    by_contra hall
    apply hx₀
    ext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨j, hxj⟩ := hex
  rw [quadPotential_gradFlow_eq, quadPotential_gradFlow_eq]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, ?_⟩
  · intro i _
    have hexp : Real.exp (-(2 * lam i * t₂)) ≤ Real.exp (-(2 * lam i * t₁)) :=
      Real.exp_le_exp.mpr (by nlinarith [hlam i])
    exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (hlam i).le (sq_nonneg _))
  · have hexp : Real.exp (-(2 * lam j * t₂)) < Real.exp (-(2 * lam j * t₁)) :=
      Real.exp_lt_exp.mpr (by nlinarith [hlam j])
    have hcoeff : 0 < lam j * (x₀ j) ^ 2 := mul_pos (hlam j) (sq_pos_of_ne_zero hxj)
    exact mul_lt_mul_of_pos_left hexp hcoeff

/-- (b) For `x₀ ≠ 0` and all `lam i > 0`, the gradient flow never reaches the minimum `0`
in finite time: both the potential remains strictly positive and the state remains nonzero. -/
theorem gradFlow_never_reaches_minimum {d : ℕ} {lam x₀ : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hx₀ : x₀ ≠ 0) (t : ℝ) :
    0 < quadPotential lam (gradFlow lam x₀ t) ∧ gradFlow lam x₀ t ≠ 0 := by
  have hex : ∃ j : Fin d, x₀ j ≠ 0 := by
    by_contra hall
    apply hx₀
    ext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨j, hxj⟩ := hex
  have hne : gradFlow lam x₀ t ≠ 0 := by
    intro hzero
    have hj := congrFun hzero j
    have hmul : x₀ j * Real.exp (-(lam j) * t) = 0 := hj
    exact (mul_ne_zero hxj (Real.exp_pos _).ne') hmul
  have hpos : 0 < quadPotential lam (gradFlow lam x₀ t) := by
    have hnn := quadPotential_nonneg hlam (gradFlow lam x₀ t)
    have hne0 : quadPotential lam (gradFlow lam x₀ t) ≠ 0 :=
      mt (quadPotential_eq_zero_iff hlam _).mp hne
    exact lt_of_le_of_ne hnn hne0.symm
  exact ⟨hpos, hne⟩

/-- (c1) At every time `t`, the remaining potential is at least the energy of any single mode `j`. -/
theorem quadPotential_gradFlow_ge_mode {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (x₀ : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    (1 / 2 : ℝ) * lam j * (x₀ j) ^ 2 * Real.exp (-(2 * lam j * t)) ≤
      quadPotential lam (gradFlow lam x₀ t) := by
  rw [quadPotential_gradFlow_eq]
  have hterm :
      lam j * (x₀ j) ^ 2 * Real.exp (-(2 * lam j * t)) ≤
        ∑ i : Fin d, lam i * (x₀ i) ^ 2 * Real.exp (-(2 * lam i * t)) :=
    Finset.single_le_sum
      (f := fun i => lam i * (x₀ i) ^ 2 * Real.exp (-(2 * lam i * t)))
      (fun i _ => mul_nonneg (mul_nonneg (hlam i).le (sq_nonneg _)) (Real.exp_pos _).le)
      (Finset.mem_univ j)
  linarith

/-- (c2) Reaching potential target `ε > 0` requires time at least `modeDescentTime (lam j) (x₀ j) ε`
for every mode `j` with `x₀ j ≠ 0`. -/
theorem descent_time_ge_modeDescentTime {d : ℕ} {lam x₀ : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {j : Fin d} (hxj : x₀ j ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : quadPotential lam (gradFlow lam x₀ t) ≤ ε) :
    modeDescentTime (lam j) (x₀ j) ε ≤ t := by
  have hmode : (1 / 2 : ℝ) * lam j * (x₀ j) ^ 2 * Real.exp (-(2 * lam j * t)) ≤ ε :=
    le_trans (quadPotential_gradFlow_ge_mode hlam x₀ j t) ht
  have hexp_pos : 0 < Real.exp (2 * lam j * t) := Real.exp_pos _
  have hprod : Real.exp (-(2 * lam j * t)) * Real.exp (2 * lam j * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hmul : (1 / 2 : ℝ) * lam j * (x₀ j) ^ 2 ≤ ε * Real.exp (2 * lam j * t) := by
    have h1 := mul_le_mul_of_nonneg_right hmode hexp_pos.le
    calc
      (1 / 2 : ℝ) * lam j * (x₀ j) ^ 2
        = (1 / 2 : ℝ) * lam j * (x₀ j) ^ 2 *
            (Real.exp (-(2 * lam j * t)) * Real.exp (2 * lam j * t)) := by
          rw [hprod]; ring
      _ = (1 / 2 : ℝ) * lam j * (x₀ j) ^ 2 * Real.exp (-(2 * lam j * t)) *
            Real.exp (2 * lam j * t) := by ring
      _ ≤ ε * Real.exp (2 * lam j * t) := h1
  have hratio_le : lam j * (x₀ j) ^ 2 / (2 * ε) ≤ Real.exp (2 * lam j * t) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hratio_pos : 0 < lam j * (x₀ j) ^ 2 / (2 * ε) := by
    have hsq : 0 < (x₀ j) ^ 2 := sq_pos_of_ne_zero hxj
    have hj : 0 < lam j := hlam j
    positivity
  have hlog : Real.log (lam j * (x₀ j) ^ 2 / (2 * ε)) ≤ 2 * lam j * t := by
    have h1 := Real.log_le_log hratio_pos hratio_le
    rwa [Real.log_exp] at h1
  unfold modeDescentTime
  have h2lam : 0 < 2 * lam j := by linarith [hlam j]
  calc
    1 / (2 * lam j) * Real.log (lam j * (x₀ j) ^ 2 / (2 * ε))
      ≤ 1 / (2 * lam j) * (2 * lam j * t) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = t := by
      have hlamj : lam j ≠ 0 := (hlam j).ne'
      field_simp [hlamj]

/-- (d1) Pairwise rate comparison at equal or larger initial mode energy above `ε`:
a strictly smaller rate `r₂ < r₁` with initial energy `(1 / 2) * r₂ * a₂ ^ 2` above `ε` and at
least `(1 / 2) * r₁ * a₁ ^ 2` gives a strictly larger descent-time lower bound. -/
theorem modeDescentTime_lt_of_rate_lt_of_energy_le {r₁ r₂ a₁ a₂ ε : ℝ}
    (hr₂ : 0 < r₂) (hrr : r₂ < r₁) (hε : 0 < ε)
    (hE₂ : ε < (1 / 2 : ℝ) * r₂ * a₂ ^ 2)
    (hE : (1 / 2 : ℝ) * r₁ * a₁ ^ 2 ≤ (1 / 2 : ℝ) * r₂ * a₂ ^ 2) :
    modeDescentTime r₁ a₁ ε < modeDescentTime r₂ a₂ ε := by
  have hr₁ : 0 < r₁ := lt_trans hr₂ hrr
  have hratio₂ : 1 < r₂ * a₂ ^ 2 / (2 * ε) := by
    rw [one_lt_div (by positivity)]
    linarith
  have hlog₂ : 0 < Real.log (r₂ * a₂ ^ 2 / (2 * ε)) := Real.log_pos hratio₂
  have hT₂ : 0 < modeDescentTime r₂ a₂ ε := by
    unfold modeDescentTime
    exact mul_pos (by positivity) hlog₂
  by_cases hE₁ : (1 / 2 : ℝ) * r₁ * a₁ ^ 2 ≤ ε
  · have hlog₁ : Real.log (r₁ * a₁ ^ 2 / (2 * ε)) ≤ 0 := by
      by_cases ha₁ : a₁ = 0
      · subst ha₁
        simp
      · have hpos₁ : 0 < r₁ * a₁ ^ 2 / (2 * ε) := by
          have hsq : 0 < a₁ ^ 2 := sq_pos_of_ne_zero ha₁
          positivity
        have hle1 : r₁ * a₁ ^ 2 / (2 * ε) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        exact Real.log_nonpos hpos₁.le hle1
    have hT₁ : modeDescentTime r₁ a₁ ε ≤ 0 := by
      unfold modeDescentTime
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog₁
    exact lt_of_le_of_lt hT₁ hT₂
  · have hE₁' : ε < (1 / 2 : ℝ) * r₁ * a₁ ^ 2 := lt_of_not_ge hE₁
    have hratio₁ : 1 < r₁ * a₁ ^ 2 / (2 * ε) := by
      rw [one_lt_div (by positivity)]
      linarith
    have hratio_le : r₁ * a₁ ^ 2 / (2 * ε) ≤ r₂ * a₂ ^ 2 / (2 * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlog_pos₁ : 0 < Real.log (r₁ * a₁ ^ 2 / (2 * ε)) := Real.log_pos hratio₁
    have hlog_le : Real.log (r₁ * a₁ ^ 2 / (2 * ε)) ≤ Real.log (r₂ * a₂ ^ 2 / (2 * ε)) :=
      Real.log_le_log (by linarith) hratio_le
    have hinv_lt : 1 / (2 * r₁) < 1 / (2 * r₂) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    unfold modeDescentTime
    calc
      1 / (2 * r₁) * Real.log (r₁ * a₁ ^ 2 / (2 * ε))
        < 1 / (2 * r₂) * Real.log (r₁ * a₁ ^ 2 / (2 * ε)) :=
          mul_lt_mul_of_pos_right hinv_lt hlog_pos₁
      _ ≤ 1 / (2 * r₂) * Real.log (r₂ * a₂ ^ 2 / (2 * ε)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)

/-- (d2) Pairwise rate comparison at equal amplitude `a ≠ 0`: as long as the slower mode's
initial energy `(1 / 2) * r₂ * a ^ 2` is at least `exp 1 * ε` (so the factor `1 / r` dominates the
logarithm of `r`), lowering the rate from `r₁` to `r₂ < r₁` strictly lengthens `modeDescentTime`. -/
theorem modeDescentTime_lt_of_rate_lt_same_amp {r₁ r₂ a ε : ℝ}
    (hr₂ : 0 < r₂) (hrr : r₂ < r₁) (ha : a ≠ 0) (hε : 0 < ε)
    (hE₂ : Real.exp 1 * ε ≤ (1 / 2 : ℝ) * r₂ * a ^ 2) :
    modeDescentTime r₁ a ε < modeDescentTime r₂ a ε := by
  let u₁ : ℝ := r₁ * a ^ 2 / (2 * ε)
  let u₂ : ℝ := r₂ * a ^ 2 / (2 * ε)
  have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hr₁ : 0 < r₁ := lt_trans hr₂ hrr
  have hu₂_ge : Real.exp 1 ≤ u₂ := by
    change Real.exp 1 ≤ r₂ * a ^ 2 / (2 * ε)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le (Real.exp_pos 1) hu₂_ge
  have hu_lt : u₂ < u₁ := by
    change r₂ * a ^ 2 / (2 * ε) < r₁ * a ^ 2 / (2 * ε)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hrr hsq) (by positivity)
  have hu₁_pos : 0 < u₁ := lt_trans hu₂_pos hu_lt
  have hq_gt : 1 < u₁ / u₂ := (one_lt_div hu₂_pos).mpr hu_lt
  have hq_pos : 0 < u₁ / u₂ := lt_trans zero_lt_one hq_gt
  have hlog_q_lt : Real.log (u₁ / u₂) < u₁ / u₂ - 1 :=
    Real.log_lt_sub_one_of_pos hq_pos hq_gt.ne'
  have hlog_u₂_ge : 1 ≤ Real.log u₂ := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hu₂_ge
    rwa [Real.log_exp] at h1
  have hlog_q_mul : Real.log (u₁ / u₂) < (u₁ / u₂ - 1) * Real.log u₂ := by
    have hsub_pos : 0 < u₁ / u₂ - 1 := sub_pos.mpr hq_gt
    have h1 : u₁ / u₂ - 1 ≤ (u₁ / u₂ - 1) * Real.log u₂ := by
      nlinarith
    exact lt_of_lt_of_le hlog_q_lt h1
  have hcross : u₂ * Real.log u₁ < u₁ * Real.log u₂ := by
    have hmul := mul_lt_mul_of_pos_left hlog_q_mul hu₂_pos
    rw [Real.log_div hu₁_pos.ne' hu₂_pos.ne'] at hmul
    have hsimp : u₂ * ((u₁ / u₂ - 1) * Real.log u₂) = (u₁ - u₂) * Real.log u₂ := by
      field_simp [hu₂_pos.ne']
    rw [hsimp] at hmul
    linarith
  have hdiv : Real.log u₁ / u₁ < Real.log u₂ / u₂ := by
    rw [div_lt_div_iff₀ hu₁_pos hu₂_pos]
    linarith
  have hscale : 0 < a ^ 2 / (4 * ε) := by positivity
  have hT₁ : modeDescentTime r₁ a ε = (a ^ 2 / (4 * ε)) * (Real.log u₁ / u₁) := by
    unfold modeDescentTime
    change 1 / (2 * r₁) * Real.log u₁ = a ^ 2 / (4 * ε) * (Real.log u₁ / (r₁ * a ^ 2 / (2 * ε)))
    field_simp [hr₁.ne', hsq.ne', hε.ne']
    ring
  have hT₂ : modeDescentTime r₂ a ε = (a ^ 2 / (4 * ε)) * (Real.log u₂ / u₂) := by
    unfold modeDescentTime
    change 1 / (2 * r₂) * Real.log u₂ = a ^ 2 / (4 * ε) * (Real.log u₂ / (r₂ * a ^ 2 / (2 * ε)))
    field_simp [hr₂.ne', hsq.ne', hε.ne']
    ring
  rw [hT₁, hT₂]
  exact mul_lt_mul_of_pos_left hdiv hscale

/-- (d3) Adding a `(d + 1)`-th mode with a strictly smaller rate `r_new < lam i` (for all `i`)
and initial mode energy above `ε` and at least each existing mode's initial energy strictly
lengthens the mode descent-time bound over every existing mode, and forces the augmented gradient
flow to take at least `modeDescentTime r_new a_new ε` to reach `ε`. -/
theorem append_slower_mode_lengthens_time {d : ℕ} {lam x₀ : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {r_new a_new ε : ℝ}
    (hr_new : 0 < r_new) (hsmaller : ∀ i, r_new < lam i) (hε : 0 < ε)
    (hE_new : ε < (1 / 2 : ℝ) * r_new * a_new ^ 2)
    (hE_ge : ∀ i, (1 / 2 : ℝ) * lam i * (x₀ i) ^ 2 ≤ (1 / 2 : ℝ) * r_new * a_new ^ 2) :
    (∀ i : Fin d, modeDescentTime (lam i) (x₀ i) ε < modeDescentTime r_new a_new ε) ∧
    (∀ t : ℝ,
      quadPotential (Fin.snoc (α := fun _ => ℝ) lam r_new)
        (gradFlow (Fin.snoc (α := fun _ => ℝ) lam r_new)
          (Fin.snoc (α := fun _ => ℝ) x₀ a_new) t) ≤ ε →
      modeDescentTime r_new a_new ε ≤ t) := by
  have hlam' : ∀ k : Fin (d + 1), 0 < Fin.snoc (α := fun _ => ℝ) lam r_new k := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · simpa using hr_new
    · intro i
      simpa using hlam i
  have ha_new : a_new ≠ 0 := by
    intro h0
    subst h0
    linarith
  refine ⟨fun i => modeDescentTime_lt_of_rate_lt_of_energy_le hr_new (hsmaller i) hε hE_new (hE_ge i),
    fun t ht => ?_⟩
  have hlast := descent_time_ge_modeDescentTime hlam' (j := Fin.last d)
    (by simpa using ha_new) hε ht
  simpa using hlast

/-- (d4) Adding a `(d + 1)`-th mode with strictly smaller rate `r_new < lam i` at the same
nonzero amplitude `a` (with initial energy at least `exp 1 * ε`) strictly lengthens the
mode descent-time bound over every existing mode and bounds the augmented flow. -/
theorem append_slower_mode_same_amp_lengthens_time {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {r_new a ε : ℝ}
    (hr_new : 0 < r_new) (hsmaller : ∀ i, r_new < lam i) (ha : a ≠ 0) (hε : 0 < ε)
    (hE_new : Real.exp 1 * ε ≤ (1 / 2 : ℝ) * r_new * a ^ 2) :
    (∀ i : Fin d, modeDescentTime (lam i) a ε < modeDescentTime r_new a ε) ∧
    (∀ t : ℝ,
      quadPotential (Fin.snoc (α := fun _ => ℝ) lam r_new)
        (gradFlow (Fin.snoc (α := fun _ => ℝ) lam r_new)
          (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin d => a) a) t) ≤ ε →
      modeDescentTime r_new a ε ≤ t) := by
  have hlam' : ∀ k : Fin (d + 1), 0 < Fin.snoc (α := fun _ => ℝ) lam r_new k := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · simpa using hr_new
    · intro i
      simpa using hlam i
  refine ⟨fun i => modeDescentTime_lt_of_rate_lt_same_amp hr_new (hsmaller i) ha hε hE_new,
    fun t ht => ?_⟩
  have hlast := descent_time_ge_modeDescentTime hlam' (j := Fin.last d)
    (by simpa using ha) hε ht
  simpa using hlast

/-! ## 5. Combined statement: unfinished descent and growing forward horizon -/

/-- Side-by-side summary:
(i) Quadratic gradient descent on `d` positive-rate modes with nonzero start `x₀` is strictly
decreasing, never reaches the minimum in finite time, and takes at least
`modeDescentTime (lam j) (x₀ j) ε` to reach any target `ε > 0` for every excited mode `j`
(in particular, the slowest excited mode).
(ii) Among `N > 0` free oscillators with frequencies in `[0, F]` (`F > 0`), some nonzero signed
combination with coefficients in `{-1, 0, 1}` stays within tolerance `η > 0` of its initial
collective phase over `[0, η * (2 ^ N - 1) / (2 * π * N * F)]`, a horizon at least
`(4 / 3) ^ (N - 1)` times the single-oscillator horizon `η / (2 * π * F)`. -/
theorem descent_and_forward_horizon
    {d : ℕ} {lam x₀ : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hx₀ : x₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 0 < N) {F η : ℝ} (hF : 0 < F) (hη : 0 < η)
    (f θ₀ : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ((∀ t₁ t₂ : ℝ, t₁ < t₂ →
        quadPotential lam (gradFlow lam x₀ t₂) < quadPotential lam (gradFlow lam x₀ t₁)) ∧
      (∀ t : ℝ, 0 < quadPotential lam (gradFlow lam x₀ t) ∧ gradFlow lam x₀ t ≠ 0) ∧
      (∀ j : Fin d, x₀ j ≠ 0 → ∀ t : ℝ,
        quadPotential lam (gradFlow lam x₀ t) ≤ ε →
        modeDescentTime (lam j) (x₀ j) ε ≤ t)) ∧
    ((∃ k : Fin N → ℤ, k ≠ 0 ∧
        (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ η * ((2 : ℝ) ^ N - 1) / (2 * Real.pi * (N : ℝ) * F) →
          |collectivePhase k f θ₀ t - collectivePhase k f θ₀ 0| ≤ η) ∧
      (4 / 3 : ℝ) ^ (N - 1) * singleHorizon F η ≤ horizon N F η) := by
  refine ⟨⟨fun _ _ ht => quadPotential_strictAnti_along_flow hlam hx₀ ht,
    fun t => gradFlow_never_reaches_minimum hlam hx₀ t,
    fun _ hxj _ ht => descent_time_ge_modeDescentTime hlam hxj hε ht⟩,
    ⟨exists_slow_collective_horizon hN hF hη f θ₀ hf,
      horizon_ge_singleHorizon_exp hN hF hη⟩⟩

end Unification.ForwardHorizon
