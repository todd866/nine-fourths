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

end Unification.ForwardHorizon
