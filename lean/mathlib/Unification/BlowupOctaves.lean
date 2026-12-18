import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blow-Up Octaves and Registration-Clock Dichotomy

This module isolates the minimal PDE input needed for the registration-clock analysis of a
finite-time blow-up.

**THESIS.** The only PDE fact the clock argument needs from a finite-time blow-up theorem is
that some continuous scalar observable blows up at a finite coordinate time `T`; everything else
is general real analysis and discrete accounting. Nothing here disputes or modifies any external
PDE blow-up proof; the results concern what an emergent clock counting octave registrations sees
along the resulting sequence of scale doublings.

## Main Definitions and Results

1. **Minimal blow-up interface (`FiniteTimeBlowup`):**
   A finite coordinate time `T > 0` and a scalar function `f : ℝ → ℝ` that is continuous on
   `[0, T)` and satisfies `f t → +∞` as `t → T⁻`. No self-similarity, power-law profile,
   monotonicity, or PDE structure is assumed.

2. **Octave crossing times (`octaveTime`, `octaveStep`):**
   For any `B : FiniteTimeBlowup` and any `k₀ : ℕ` with `B.f 0 < 2 ^ k₀` (in particular, the
   canonical `B.baseOctave := ⌈max 0 (B.f 0)⌉₊`), define
   `tₙ := sInf {t ∈ [0, T) | 2 ^ n ≤ f t}`.
   We prove:
   - well-definedness (`octaveSet_nonempty`, `octaveSet_bddBelow`, `octaveTime_mem_octaveSet`);
   - monotonicity (`octaveTime_mono`) and strict monotonicity from `k₀` onward
     (`octaveTime_strictMono_from`);
   - interior bounds `0 < tₙ < T` for `n ≥ k₀` (`octaveTime_pos`, `octaveTime_lt_T`);
   - exact octave crossing values `f tₙ = 2 ^ n` for `n ≥ k₀` (`octaveTime_value`);
   - convergence `tₙ → T` (`octaveTime_tendsto_T`);
   - finite telescoping model-time sum
     `HasSum (fun k => t_{k₀ + k + 1} - t_{k₀ + k}) (T - t_{k₀})`
     (`octaveStep_hasSum`, `octaveStep_summable`, `octaveStep_tsum`) and vanishing model-time
     steps `t_{k₀ + k + 1} - t_{k₀ + k} → 0` (`octaveStep_tendsto_zero`).
   Thus infinitely many octave crossings occur within finite coordinate time `T - t_{k₀}`.

3. **Fixed- or parameterised-stability registration (`OctaveRegistrar`):**
   An explicit premise structure for a clock that registers each octave crossing with a
   registered duration bounded below by a positive floor `minTick stability > 0` determined by a
   finite stability parameter `stability : S` (specialising both to a constant floor `δ > 0` via
   `OctaveRegistrar.ofFixed` and to an inverse-square resolution floor `(σ₀ / Δ)^2` via
   `OctaveRegistrar.ofResolutionStability`). We prove that the registered time of the first `N`
   octaves is at least `N * minTick stability → +∞`, so no `OctaveRegistrar` registers the
   blow-up within finite registered time (`OctaveRegistrar.no_finite_registered_blowup`,
   `OctaveRegistrar.no_finite_monotone_clock_reaches_blowup`).

4. **Registration-clock dichotomy (`DimensionGatedRegistrar`, `blowup_clock_dichotomy`):**
   For any `FiniteTimeBlowup` and any registrar whose per-octave registered duration is bounded
   below by a strictly positive function `dimFloor (activeDim k)` of its active dimension
   `activeDim k : ℕ` (a phase-front gating premise: per-tick registered duration can shrink to
   zero only if active dimension grows), either:
   - registered time diverges to `+∞` before the blow-up `T`, or
   - the active dimension diverges to `+∞` (in particular, is unbounded) along the octaves.

5. **Non-vacuity witnesses (`reciprocalBlowup`, `fixedDimRegistrar`, `growingDimRegistrar`):**
   Concrete inhabitants show that `FiniteTimeBlowup` and both horns of the dichotomy are
   genuinely non-vacuous.

## Companion-Workspace Plan

`lean/mathlib` intentionally carries no external PDE repository import. A companion bridge
workspace imports both `Unification.BlowupOctaves` and an external Navier–Stokes (or other PDE)
formalization, constructs a `FiniteTimeBlowup` value from the external blow-up theorem (setting
`f t` to a continuous scalar norm or peak velocity amplitude diverging as `t → T⁻`), and
immediately inherits all octave, registration, and dichotomy theorems proved here.
-/

namespace Unification.BlowupOctaves

open Filter Set
open scoped BigOperators Topology

noncomputable section

/-! ## 1. Minimal PDE-Facing Interface and Octave Crossing Times -/

/-- Minimal interface for a finite-time blow-up: a finite coordinate time `T > 0` and a
real-valued observable `f` that is continuous on `[0, T)` and diverges to `+∞` as `t → T⁻`.

Companion-workspace plan: `lean/mathlib` carries no external PDE import. A companion bridge
workspace imports `Unification.BlowupOctaves` alongside an external Navier–Stokes formalization
and instantiates `FiniteTimeBlowup` directly from the external blow-up theorem, without editing
or disputing the external proof. -/
structure FiniteTimeBlowup where
  /-- Finite blow-up coordinate time. -/
  T : ℝ
  /-- The blow-up time is strictly positive. -/
  T_pos : 0 < T
  /-- Scalar observable that diverges at `T`. -/
  f : ℝ → ℝ
  /-- Continuity of `f` on `[0, T)`. -/
  continuousOn : ContinuousOn f (Ico 0 T)
  /-- Divergence of `f` to `+∞` as `t → T⁻`. -/
  tendsto_atTop : Tendsto f (𝓝[<] T) atTop

namespace FiniteTimeBlowup

/-- Canonical initial octave index `k₀ := ⌈max 0 (f 0)⌉₊` strictly above `f 0`. -/
def baseOctave (B : FiniteTimeBlowup) : ℕ :=
  ⌈max (0 : ℝ) (B.f 0)⌉₊

/-- For every `FiniteTimeBlowup`, `f 0 < 2 ^ B.baseOctave`. -/
theorem f_zero_lt_two_pow_baseOctave (B : FiniteTimeBlowup) :
    B.f 0 < (2 : ℝ) ^ B.baseOctave := by
  have h1 : B.f 0 ≤ (B.baseOctave : ℝ) :=
    (le_max_right (0 : ℝ) (B.f 0)).trans (Nat.le_ceil _)
  have h2 : (B.baseOctave : ℝ) < (2 : ℝ) ^ B.baseOctave := by
    exact_mod_cast Nat.lt_two_pow_self (n := B.baseOctave)
  exact lt_of_le_of_lt h1 h2

/-- The set of coordinate times in `[0, T)` at which `f` reaches at least the `n`-th octave
`2 ^ n`. -/
def octaveSet (B : FiniteTimeBlowup) (n : ℕ) : Set ℝ :=
  {t ∈ Ico 0 B.T | (2 : ℝ) ^ n ≤ B.f t}

/-- First crossing time `tₙ := sInf {t ∈ [0, T) | 2 ^ n ≤ f t}` of octave level `2 ^ n`. -/
def octaveTime (B : FiniteTimeBlowup) (n : ℕ) : ℝ :=
  sInf (B.octaveSet n)

/-- Model-time duration between consecutive octaves `k₀ + k` and `k₀ + k + 1`. -/
def octaveStep (B : FiniteTimeBlowup) (k₀ k : ℕ) : ℝ :=
  B.octaveTime (k₀ + k + 1) - B.octaveTime (k₀ + k)

/-- Every octave crossing set is bounded below by `0`. -/
theorem octaveSet_bddBelow (B : FiniteTimeBlowup) (n : ℕ) :
    BddBelow (B.octaveSet n) :=
  ⟨0, fun _ ht => ht.1.1⟩

/-- Every octave crossing set is nonempty because `f t → +∞` as `t → T⁻`. -/
theorem octaveSet_nonempty (B : FiniteTimeBlowup) (n : ℕ) :
    (B.octaveSet n).Nonempty := by
  obtain ⟨t, ht_ge, ht_Ioo⟩ :=
    ((B.tendsto_atTop.eventually (eventually_ge_atTop ((2 : ℝ) ^ n))).and
      (Ioo_mem_nhdsLT B.T_pos)).exists
  exact ⟨t, ⟨ht_Ioo.1.le, ht_Ioo.2⟩, ht_ge⟩

/-- Every octave crossing time is nonnegative. -/
theorem octaveTime_nonneg (B : FiniteTimeBlowup) (n : ℕ) :
    0 ≤ B.octaveTime n :=
  le_csInf (B.octaveSet_nonempty n) (fun _ ht => ht.1.1)

/-- Every octave crossing time occurs strictly before the blow-up time `T`. -/
theorem octaveTime_lt_T (B : FiniteTimeBlowup) (n : ℕ) :
    B.octaveTime n < B.T := by
  obtain ⟨s, hs⟩ := B.octaveSet_nonempty n
  exact lt_of_le_of_lt (csInf_le (B.octaveSet_bddBelow n) hs) hs.1.2

/-- Every octave crossing time lies in `[0, T)`. -/
theorem octaveTime_mem_Ico (B : FiniteTimeBlowup) (n : ℕ) :
    B.octaveTime n ∈ Ico 0 B.T :=
  ⟨B.octaveTime_nonneg n, B.octaveTime_lt_T n⟩

/-- The infimum `tₙ` belongs to `octaveSet B n`, i.e. `2 ^ n ≤ f tₙ`. -/
theorem two_pow_le_f_octaveTime (B : FiniteTimeBlowup) (n : ℕ) :
    (2 : ℝ) ^ n ≤ B.f (B.octaveTime n) := by
  by_contra hlt
  push Not at hlt
  have hmem : B.octaveTime n ∈ Ico 0 B.T := B.octaveTime_mem_Ico n
  have hcont : ContinuousWithinAt B.f (Ico 0 B.T) (B.octaveTime n) :=
    B.continuousOn (B.octaveTime n) hmem
  have hε_pos : 0 < (2 : ℝ) ^ n - B.f (B.octaveTime n) := sub_pos.mpr hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont _ hε_pos
  have hlb : ∀ x ∈ B.octaveSet n, B.octaveTime n + δ ≤ x := by
    intro x hx
    have hle : B.octaveTime n ≤ x := csInf_le (B.octaveSet_bddBelow n) hx
    by_contra hxlt
    push Not at hxlt
    have hdist : dist x (B.octaveTime n) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    have hfdist : dist (B.f x) (B.f (B.octaveTime n)) < (2 : ℝ) ^ n - B.f (B.octaveTime n) :=
      hδ hx.1 hdist
    rw [Real.dist_eq] at hfdist
    have hfx_lt : B.f x < (2 : ℝ) ^ n := by
      linarith [(abs_lt.mp hfdist).2]
    exact not_lt_of_ge hx.2 hfx_lt
  have hinf_ge : B.octaveTime n + δ ≤ B.octaveTime n :=
    le_csInf (B.octaveSet_nonempty n) hlb
  linarith

/-- `tₙ` belongs to its defining crossing set `{t ∈ [0, T) | 2 ^ n ≤ f t}`. -/
theorem octaveTime_mem_octaveSet (B : FiniteTimeBlowup) (n : ℕ) :
    B.octaveTime n ∈ B.octaveSet n :=
  ⟨B.octaveTime_mem_Ico n, B.two_pow_le_f_octaveTime n⟩

/-- Octave crossing times are monotone in the octave index. -/
theorem octaveTime_mono (B : FiniteTimeBlowup) :
    Monotone B.octaveTime := by
  intro m n hmn
  refine csInf_le_csInf (B.octaveSet_bddBelow m) (B.octaveSet_nonempty n) ?_
  intro t ht
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn
  exact ⟨ht.1, hpow.trans ht.2⟩

/-- For any octave `n ≥ k₀` strictly above `f 0`, the first crossing occurs at `tₙ > 0`. -/
theorem octaveTime_pos (B : FiniteTimeBlowup) {k₀ n : ℕ}
    (hk₀ : B.f 0 < (2 : ℝ) ^ k₀) (hn : k₀ ≤ n) :
    0 < B.octaveTime n := by
  have hpow : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have h0lt : B.f 0 < (2 : ℝ) ^ n := lt_of_lt_of_le hk₀ hpow
  have hne : B.octaveTime n ≠ 0 := by
    intro h0
    have hge : (2 : ℝ) ^ n ≤ B.f 0 := by
      simpa [h0] using B.two_pow_le_f_octaveTime n
    linarith
  exact lt_of_le_of_ne (B.octaveTime_nonneg n) (Ne.symm hne)

/-- By continuity and minimality, `f tₙ = 2 ^ n` for every octave `n ≥ k₀` with `f 0 < 2 ^ k₀`. -/
theorem octaveTime_value (B : FiniteTimeBlowup) {k₀ n : ℕ}
    (hk₀ : B.f 0 < (2 : ℝ) ^ k₀) (hn : k₀ ≤ n) :
    B.f (B.octaveTime n) = (2 : ℝ) ^ n := by
  apply le_antisymm _ (B.two_pow_le_f_octaveTime n)
  by_contra hgt
  push Not at hgt
  have hpos : 0 < B.octaveTime n := B.octaveTime_pos hk₀ hn
  have hmem : B.octaveTime n ∈ Ico 0 B.T := B.octaveTime_mem_Ico n
  have hcont : ContinuousWithinAt B.f (Ico 0 B.T) (B.octaveTime n) :=
    B.continuousOn (B.octaveTime n) hmem
  have hε_pos : 0 < B.f (B.octaveTime n) - (2 : ℝ) ^ n := sub_pos.mpr hgt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont _ hε_pos
  let x : ℝ := max 0 (B.octaveTime n - δ / 2)
  have hx_nonneg : 0 ≤ x := le_max_left _ _
  have hx_lt : x < B.octaveTime n := max_lt hpos (by linarith)
  have hx_mem : x ∈ Ico 0 B.T := ⟨hx_nonneg, hx_lt.trans hmem.2⟩
  have hx_dist : dist x (B.octaveTime n) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
    have hge : B.octaveTime n - δ / 2 ≤ x := le_max_right _ _
    linarith
  have hfdist : dist (B.f x) (B.f (B.octaveTime n)) < B.f (B.octaveTime n) - (2 : ℝ) ^ n :=
    hδ hx_mem hx_dist
  rw [Real.dist_eq] at hfdist
  have hfx_ge : (2 : ℝ) ^ n ≤ B.f x := by
    linarith [(abs_lt.mp hfdist).1]
  have hx_in : x ∈ B.octaveSet n := ⟨hx_mem, hfx_ge⟩
  have hinf_le : B.octaveTime n ≤ x := csInf_le (B.octaveSet_bddBelow n) hx_in
  linarith

/-- Octave crossing times are strictly increasing from `k₀` onward. -/
theorem octaveTime_strictMono_from (B : FiniteTimeBlowup) {k₀ m n : ℕ}
    (hk₀ : B.f 0 < (2 : ℝ) ^ k₀) (hm : k₀ ≤ m) (hmn : m < n) :
    B.octaveTime m < B.octaveTime n := by
  have hle : B.octaveTime m ≤ B.octaveTime n := B.octaveTime_mono hmn.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hvm : B.f (B.octaveTime m) = (2 : ℝ) ^ m := B.octaveTime_value hk₀ hm
  have hvn : B.f (B.octaveTime n) = (2 : ℝ) ^ n := B.octaveTime_value hk₀ (hm.trans hmn.le)
  have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ n :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hmn
  rw [heq] at hvm
  linarith

/-- The octave crossing times converge to the blow-up time `T`. -/
theorem octaveTime_tendsto_T (B : FiniteTimeBlowup) :
    Tendsto B.octaveTime atTop (𝓝 B.T) := by
  have hbdd : BddAbove (range B.octaveTime) :=
    ⟨B.T, by rintro _ ⟨n, rfl⟩; exact (B.octaveTime_lt_T n).le⟩
  have hlim : Tendsto B.octaveTime atTop (𝓝 (⨆ n, B.octaveTime n)) :=
    tendsto_atTop_ciSup B.octaveTime_mono hbdd
  have hsup_le : (⨆ n, B.octaveTime n) ≤ B.T :=
    ciSup_le fun n => (B.octaveTime_lt_T n).le
  have hsup_eq : (⨆ n, B.octaveTime n) = B.T := by
    refine le_antisymm hsup_le ?_
    by_contra hlt
    push Not at hlt
    have hL_nonneg : 0 ≤ ⨆ n, B.octaveTime n :=
      (B.octaveTime_nonneg 0).trans (le_ciSup hbdd 0)
    have hsub : Icc 0 (⨆ n, B.octaveTime n) ⊆ Ico 0 B.T :=
      fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hlt⟩
    have hcomp : IsCompact (B.f '' Icc 0 (⨆ n, B.octaveTime n)) :=
      isCompact_Icc.image_of_continuousOn (B.continuousOn.mono hsub)
    obtain ⟨M, hM⟩ := hcomp.bddAbove
    let n : ℕ := ⌈max (0 : ℝ) M⌉₊
    have hM_lt : M < (2 : ℝ) ^ n := by
      have h1 : M ≤ (n : ℝ) := (le_max_right (0 : ℝ) M).trans (Nat.le_ceil _)
      have h2 : (n : ℝ) < (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      exact lt_of_le_of_lt h1 h2
    have htn_mem : B.octaveTime n ∈ Icc 0 (⨆ k, B.octaveTime k) :=
      ⟨B.octaveTime_nonneg n, le_ciSup hbdd n⟩
    have hf_le : B.f (B.octaveTime n) ≤ M := hM ⟨B.octaveTime n, htn_mem, rfl⟩
    have hf_ge : (2 : ℝ) ^ n ≤ B.f (B.octaveTime n) := B.two_pow_le_f_octaveTime n
    linarith
  simpa [hsup_eq] using hlim

/-- Model-time intervals between consecutive octaves are nonnegative. -/
theorem octaveStep_nonneg (B : FiniteTimeBlowup) (k₀ k : ℕ) :
    0 ≤ B.octaveStep k₀ k :=
  sub_nonneg.mpr (B.octaveTime_mono (Nat.le_succ (k₀ + k)))

/-- Model-time intervals between consecutive octaves from `k₀` onward are strictly positive. -/
theorem octaveStep_pos (B : FiniteTimeBlowup) {k₀ : ℕ}
    (hk₀ : B.f 0 < (2 : ℝ) ^ k₀) (k : ℕ) :
    0 < B.octaveStep k₀ k :=
  sub_pos.mpr (B.octaveTime_strictMono_from hk₀ (Nat.le_add_right k₀ k) (Nat.lt_succ_self _))

/-- Partial sums of consecutive octave intervals telescope to `t_{k₀ + N} - t_{k₀}`. -/
theorem octaveStep_partial_sum (B : FiniteTimeBlowup) (k₀ N : ℕ) :
    ∑ k ∈ Finset.range N, B.octaveStep k₀ k = B.octaveTime (k₀ + N) - B.octaveTime k₀ := by
  simpa [octaveStep, Nat.add_assoc] using
    Finset.sum_range_sub (fun k => B.octaveTime (k₀ + k)) N

/-- The infinite series of model-time intervals between consecutive octaves sums to the finite
remaining coordinate time `T - t_{k₀}`. -/
theorem octaveStep_hasSum (B : FiniteTimeBlowup) (k₀ : ℕ) :
    HasSum (B.octaveStep k₀) (B.T - B.octaveTime k₀) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (B.octaveStep_nonneg k₀)]
  have hshift : Tendsto (fun N : ℕ => B.octaveTime (k₀ + N)) atTop (𝓝 B.T) :=
    (B.octaveTime_tendsto_T.comp (tendsto_add_atTop_nat k₀)).congr fun N => by
      simp [Nat.add_comm]
  have hsub : Tendsto (fun N : ℕ => B.octaveTime (k₀ + N) - B.octaveTime k₀) atTop
      (𝓝 (B.T - B.octaveTime k₀)) :=
    hshift.sub tendsto_const_nhds
  exact hsub.congr fun N => (B.octaveStep_partial_sum k₀ N).symm

/-- The model-time intervals between consecutive octaves are summable. -/
theorem octaveStep_summable (B : FiniteTimeBlowup) (k₀ : ℕ) :
    Summable (B.octaveStep k₀) :=
  (B.octaveStep_hasSum k₀).summable

/-- Exact value of the infinite sum `∑' k, (t_{k₀ + k + 1} - t_{k₀ + k}) = T - t_{k₀}`. -/
theorem octaveStep_tsum (B : FiniteTimeBlowup) (k₀ : ℕ) :
    ∑' k, B.octaveStep k₀ k = B.T - B.octaveTime k₀ :=
  (B.octaveStep_hasSum k₀).tsum_eq

/-- Model-time intervals between consecutive octaves vanish as `k → ∞`. -/
theorem octaveStep_tendsto_zero (B : FiniteTimeBlowup) (k₀ : ℕ) :
    Tendsto (B.octaveStep k₀) atTop (𝓝 0) :=
  (B.octaveStep_summable k₀).tendsto_atTop_zero

/-- Any fixed positive model-time resolution threshold `δ > 0` eventually exceeds the octave
interval `t_{k₀ + k + 1} - t_{k₀ + k}`: no self-similarity hypothesis is needed. -/
theorem octaveStep_eventually_lt (B : FiniteTimeBlowup) (k₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, B.octaveStep k₀ k < δ :=
  (B.octaveStep_tendsto_zero k₀).eventually (gt_mem_nhds hδ)

end FiniteTimeBlowup

/-! ## 2. Registration Premise: Fixed- or Parameterised-Stability Octave Registrar -/

/-- Registration premise for an octave clock with a finite stability parameter `stability : S`:
each octave crossing `k = 0, 1, 2, …` registers a tick whose registered duration is bounded
below by `minTick stability > 0`.

Specialisations:
- Fixed stability floor `δ > 0`: `OctaveRegistrar.ofFixed` (`S := ℝ`, `minTick := id`).
- Inverse-square rate-resolution stability `(σ₀ / Δ) ^ 2`: `OctaveRegistrar.ofResolutionStability`.

**THESIS.** Identifying physical elapsed time with the cumulative registered duration of an
`OctaveRegistrar` turns infinitely many blow-up octaves into infinite registered time. The
theorems below prove the mathematical consequence of this structure; whether a concrete physical
clock obeys the floor is an explicit premise, not a derived theorem. -/
structure OctaveRegistrar (S : Type*) where
  /-- Finite stability parameter characterizing the clock. -/
  stability : S
  /-- Lower bound on per-octave registered duration as a function of stability. -/
  minTick : S → ℝ
  /-- The clock's stability parameter enforces a strictly positive per-tick duration floor. -/
  minTick_pos : 0 < minTick stability
  /-- Registered duration attributed to the `k`-th octave crossing. -/
  tickDuration : ℕ → ℝ
  /-- Every octave crossing takes at least `minTick stability` of registered time. -/
  tick_ge : ∀ k : ℕ, minTick stability ≤ tickDuration k

namespace OctaveRegistrar

/-- The positive per-octave duration floor enforced by `R.stability`. -/
def floor {S : Type*} (R : OctaveRegistrar S) : ℝ :=
  R.minTick R.stability

theorem floor_pos {S : Type*} (R : OctaveRegistrar S) : 0 < R.floor :=
  R.minTick_pos

/-- Construct an `OctaveRegistrar` with a constant per-octave floor `δ > 0`. -/
def ofFixed (δ : ℝ) (hδ : 0 < δ) (tickDuration : ℕ → ℝ)
    (htick : ∀ k : ℕ, δ ≤ tickDuration k) : OctaveRegistrar ℝ where
  stability := δ
  minTick := id
  minTick_pos := hδ
  tickDuration := tickDuration
  tick_ge := htick

/-- Construct an `OctaveRegistrar` from an inverse-square resolution floor `(σ₀ / Δ) ^ 2`. -/
def ofResolutionStability (σ₀ Δ : ℝ) (hσ : σ₀ ≠ 0) (hΔ : Δ ≠ 0)
    (tickDuration : ℕ → ℝ) (htick : ∀ k : ℕ, (σ₀ / Δ) ^ 2 ≤ tickDuration k) :
    OctaveRegistrar ℝ where
  stability := σ₀
  minTick := fun σ => (σ / Δ) ^ 2
  minTick_pos := sq_pos_of_ne_zero (div_ne_zero hσ hΔ)
  tickDuration := tickDuration
  tick_ge := htick

/-- Cumulative registered time elapsed across the first `N` octave crossings. -/
def registeredTime {S : Type*} (R : OctaveRegistrar S) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, R.tickDuration k

/-- Registered time is nonnegative. -/
theorem registeredTime_nonneg {S : Type*} (R : OctaveRegistrar S) (N : ℕ) :
    0 ≤ R.registeredTime N :=
  Finset.sum_nonneg fun k _ => R.floor_pos.le.trans (R.tick_ge k)

/-- Registered time is strictly monotone in the octave count `N`. -/
theorem registeredTime_strictMono {S : Type*} (R : OctaveRegistrar S) :
    StrictMono R.registeredTime := by
  refine strictMono_nat_of_lt_succ fun N => ?_
  rw [registeredTime, registeredTime, Finset.sum_range_succ]
  have hpos : 0 < R.tickDuration N := lt_of_lt_of_le R.minTick_pos (R.tick_ge N)
  linarith

/-- The first `N` octave crossings consume at least `N * R.floor` of registered time. -/
theorem registeredTime_ge {S : Type*} (R : OctaveRegistrar S) (N : ℕ) :
    (N : ℝ) * R.floor ≤ R.registeredTime N := by
  calc
    (N : ℝ) * R.floor = ∑ _k ∈ Finset.range N, R.floor := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range N, R.tickDuration k :=
      Finset.sum_le_sum fun k _ => R.tick_ge k
    _ = R.registeredTime N := rfl

/-- Registered time diverges to `+∞` as the octave count grows. -/
theorem registeredTime_tendsto_atTop {S : Type*} (R : OctaveRegistrar S) :
    Tendsto R.registeredTime atTop atTop :=
  tendsto_atTop_mono R.registeredTime_ge
    (tendsto_natCast_atTop_atTop.atTop_mul_const R.floor_pos)

/-- No finite upper bound contains the registered time of all octaves. -/
theorem not_bddAbove_registeredTime {S : Type*} (R : OctaveRegistrar S) :
    ¬ BddAbove (range R.registeredTime) := by
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := (R.registeredTime_tendsto_atTop.eventually (eventually_gt_atTop M)).exists
  exact not_lt_of_ge (hM ⟨N, rfl⟩) hN

/-- No `OctaveRegistrar` registers a `FiniteTimeBlowup` within finite registered time: for every
finite registered-time horizon `τ`, some octave `k₀ + N` occurs strictly inside `(0, T)` with
registered time already exceeding `τ`. -/
theorem no_finite_registered_blowup {S : Type*} (B : FiniteTimeBlowup) {k₀ : ℕ}
    (hk₀ : B.f 0 < (2 : ℝ) ^ k₀) (R : OctaveRegistrar S) (τ : ℝ) :
    ∃ N : ℕ, 0 < B.octaveTime (k₀ + N) ∧ B.octaveTime (k₀ + N) < B.T ∧
      τ < R.registeredTime N := by
  obtain ⟨N, hN⟩ := (R.registeredTime_tendsto_atTop.eventually (eventually_gt_atTop τ)).exists
  exact ⟨N, B.octaveTime_pos hk₀ (Nat.le_add_right k₀ N), B.octaveTime_lt_T (k₀ + N), hN⟩

/-- Any monotone clock function `clock : ℝ → ℝ` on `[0, T)` that keeps up with an
`OctaveRegistrar` at the octave crossing times (`R.registeredTime N ≤ clock t_{k₀ + N}`)
diverges to `+∞` as `t → T⁻` and is unbounded on `[0, T)`. -/
theorem no_finite_monotone_clock_reaches_blowup {S : Type*} (B : FiniteTimeBlowup) {k₀ : ℕ}
    (R : OctaveRegistrar S) {clock : ℝ → ℝ}
    (hmono : MonotoneOn clock (Ico 0 B.T))
    (hge : ∀ N : ℕ, R.registeredTime N ≤ clock (B.octaveTime (k₀ + N))) :
    Tendsto clock (𝓝[<] B.T) atTop ∧ ¬ BddAbove (clock '' Ico 0 B.T) := by
  have hdiv : Tendsto clock (𝓝[<] B.T) atTop := by
    rw [tendsto_atTop]
    intro τ
    obtain ⟨N, hN⟩ := (R.registeredTime_tendsto_atTop.eventually (eventually_ge_atTop τ)).exists
    have ht_lt : B.octaveTime (k₀ + N) < B.T := B.octaveTime_lt_T (k₀ + N)
    filter_upwards [Ioo_mem_nhdsLT ht_lt] with t ht
    have ht_mem : t ∈ Ico 0 B.T :=
      ⟨(B.octaveTime_nonneg (k₀ + N)).trans ht.1.le, ht.2⟩
    exact hN.trans ((hge N).trans (hmono (B.octaveTime_mem_Ico (k₀ + N)) ht_mem ht.1.le))
  refine ⟨hdiv, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := (R.registeredTime_tendsto_atTop.eventually (eventually_gt_atTop M)).exists
  have hle : clock (B.octaveTime (k₀ + N)) ≤ M :=
    hM ⟨B.octaveTime (k₀ + N), B.octaveTime_mem_Ico (k₀ + N), rfl⟩
  linarith [hge N]

end OctaveRegistrar

/-! ## 3. Dimension-Gated Registrars and the Dichotomy Theorem -/

/-- A registrar whose per-octave registered duration is bounded below by a strictly positive
function `dimFloor` of its active dimension `activeDim k` (phase-front gating premise).

In a phase-front / joint-commit model, holding a finite active dimension `d` forces every tick
to take at least a positive registered duration `dimFloor d > 0` (for example `(1 / 4) ^ (d + 1)`
in reduced-contrast phase products); per-tick registered duration can shrink to zero only if
`activeDim` grows without bound.

**THESIS.** Reading `activeDim k` as the number of jointly participating degrees of freedom
needed to register octave `k`, the dichotomy below shows that reaching a finite-time blow-up in
finite registered time requires unboundedly growing active dimension along the octaves. -/
structure DimensionGatedRegistrar where
  /-- Active dimension of the registrar at octave `k`. -/
  activeDim : ℕ → ℕ
  /-- Registered duration attributed to octave `k`. -/
  tickDuration : ℕ → ℝ
  /-- Positive per-tick registered-duration floor at each finite active dimension `d`. -/
  dimFloor : ℕ → ℝ
  /-- Every finite active dimension enforces a strictly positive per-tick floor. -/
  dimFloor_pos : ∀ d : ℕ, 0 < dimFloor d
  /-- Phase-front gating premise: octave `k` registers at least `dimFloor (activeDim k)`. -/
  tick_ge_dimFloor : ∀ k : ℕ, dimFloor (activeDim k) ≤ tickDuration k

namespace DimensionGatedRegistrar

/-- Cumulative registered time across the first `N` octave crossings. -/
def registeredTime (R : DimensionGatedRegistrar) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, R.tickDuration k

private lemma range_succ_nonempty (D : ℕ) : (Finset.range (D + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos D)⟩

/-- Minimum per-tick floor over all active dimensions `d ≤ D`. -/
def minFloorUpTo (R : DimensionGatedRegistrar) (D : ℕ) : ℝ :=
  (Finset.range (D + 1)).inf' (range_succ_nonempty D) R.dimFloor

theorem minFloorUpTo_pos (R : DimensionGatedRegistrar) (D : ℕ) :
    0 < R.minFloorUpTo D := by
  unfold minFloorUpTo
  rw [Finset.lt_inf'_iff]
  intro d _
  exact R.dimFloor_pos d

theorem minFloorUpTo_le (R : DimensionGatedRegistrar) {d D : ℕ} (hd : d ≤ D) :
    R.minFloorUpTo D ≤ R.dimFloor d := by
  unfold minFloorUpTo
  exact Finset.inf'_le R.dimFloor (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

/-- Every `DimensionGatedRegistrar` whose active dimension is bounded by `D` induces an
`OctaveRegistrar ℕ` with stability parameter `D` and floor `R.minFloorUpTo D > 0`. -/
def toOctaveRegistrarOfBdd (R : DimensionGatedRegistrar) (D : ℕ)
    (hD : ∀ k : ℕ, R.activeDim k ≤ D) : OctaveRegistrar ℕ where
  stability := D
  minTick := R.minFloorUpTo
  minTick_pos := R.minFloorUpTo_pos D
  tickDuration := R.tickDuration
  tick_ge k := (R.minFloorUpTo_le (hD k)).trans (R.tick_ge_dimFloor k)

theorem tickDuration_pos (R : DimensionGatedRegistrar) (k : ℕ) :
    0 < R.tickDuration k :=
  lt_of_lt_of_le (R.dimFloor_pos (R.activeDim k)) (R.tick_ge_dimFloor k)

theorem tickDuration_nonneg (R : DimensionGatedRegistrar) (k : ℕ) :
    0 ≤ R.tickDuration k :=
  (R.tickDuration_pos k).le

theorem registeredTime_mono (R : DimensionGatedRegistrar) :
    Monotone R.registeredTime := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [registeredTime, registeredTime, Finset.sum_range_succ]
  linarith [R.tickDuration_nonneg N]

/-- If active dimension is bounded along the octaves, registered time diverges to `+∞`. -/
theorem registeredTime_tendsto_atTop_of_bddDim (R : DimensionGatedRegistrar)
    (hbdd : BddAbove (range R.activeDim)) :
    Tendsto R.registeredTime atTop atTop := by
  obtain ⟨D, hD⟩ := hbdd
  have hle : ∀ k, R.activeDim k ≤ D := fun k => hD ⟨k, rfl⟩
  exact (R.toOctaveRegistrarOfBdd D hle).registeredTime_tendsto_atTop

/-- If total registered time along the octaves is bounded above, then per-octave durations
vanish and active dimension diverges to `+∞` along the octaves. -/
theorem activeDim_tendsto_atTop_of_bddTime (R : DimensionGatedRegistrar)
    (hbdd : BddAbove (range R.registeredTime)) :
    Tendsto R.tickDuration atTop (𝓝 0) ∧ Tendsto R.activeDim atTop atTop := by
  obtain ⟨M, hM⟩ := hbdd
  have hsum : Summable R.tickDuration :=
    summable_of_sum_range_le R.tickDuration_nonneg fun N => hM ⟨N, rfl⟩
  have htick0 : Tendsto R.tickDuration atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hfloor0 : Tendsto (fun k => R.dimFloor (R.activeDim k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htick0
      (fun k => (R.dimFloor_pos (R.activeDim k)).le) R.tick_ge_dimFloor
  refine ⟨htick0, ?_⟩
  rw [tendsto_atTop]
  intro D
  have hδ : 0 < R.minFloorUpTo D := R.minFloorUpTo_pos D
  filter_upwards [hfloor0.eventually (gt_mem_nhds hδ)] with k hk
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge (R.minFloorUpTo_le hlt.le) hk

end DimensionGatedRegistrar

/-- **Strong Blow-Up Clock Dichotomy:** For any `FiniteTimeBlowup`, any initial octave `k₀`
with `f 0 < 2 ^ k₀`, and any `DimensionGatedRegistrar`:
- either registered time diverges to `+∞` before the blow-up `T` (so every finite registered
  time horizon `τ` is exceeded at some interior octave `0 < t_{k₀ + N} < T`),
- or the active dimension diverges to `+∞` (and is unbounded) along the octaves. -/
theorem blowup_clock_dichotomy (B : FiniteTimeBlowup) {k₀ : ℕ}
    (hk₀ : B.f 0 < (2 : ℝ) ^ k₀) (R : DimensionGatedRegistrar) :
    (Tendsto R.registeredTime atTop atTop ∧
      ∀ τ : ℝ, ∃ N : ℕ, 0 < B.octaveTime (k₀ + N) ∧ B.octaveTime (k₀ + N) < B.T ∧
        τ < R.registeredTime N) ∨
    (Tendsto R.activeDim atTop atTop ∧ ¬ BddAbove (range R.activeDim)) := by
  by_cases hbdd : BddAbove (range R.registeredTime)
  · right
    have hdim : Tendsto R.activeDim atTop atTop :=
      (R.activeDim_tendsto_atTop_of_bddTime hbdd).2
    refine ⟨hdim, ?_⟩
    rintro ⟨D, hD⟩
    obtain ⟨k, hk⟩ := (hdim.eventually (eventually_gt_atTop D)).exists
    exact not_lt_of_ge (hD ⟨k, rfl⟩) hk
  · left
    have hdiv : Tendsto R.registeredTime atTop atTop := by
      rw [tendsto_atTop]
      intro M
      have hnot : ¬ ∀ N, R.registeredTime N ≤ M := fun h => hbdd ⟨M, by rintro _ ⟨N, rfl⟩; exact h N⟩
      push Not at hnot
      obtain ⟨N₀, hN₀⟩ := hnot
      exact eventually_atTop.mpr ⟨N₀, fun N hN => hN₀.le.trans (R.registeredTime_mono hN)⟩
    refine ⟨hdiv, fun τ => ?_⟩
    obtain ⟨N, hN⟩ := (hdiv.eventually (eventually_gt_atTop τ)).exists
    exact ⟨N, B.octaveTime_pos hk₀ (Nat.le_add_right k₀ N), B.octaveTime_lt_T (k₀ + N), hN⟩

/-- Compact blow-up-coupled dichotomy: for any finite-time blow-up, any initial octave `k₀` with
`f 0 < 2 ^ k₀`, and any dimension-gated registrar, either every finite registered time `τ` is
exceeded at some interior octave `0 < t_{k₀ + N} < T` before the blow-up, or the active
dimension is unbounded along the octaves. -/
theorem blowup_octave_dichotomy (B : FiniteTimeBlowup) {k₀ : ℕ}
    (hk₀ : B.f 0 < (2 : ℝ) ^ k₀) (R : DimensionGatedRegistrar) :
    (∀ τ : ℝ, ∃ N : ℕ, 0 < B.octaveTime (k₀ + N) ∧ B.octaveTime (k₀ + N) < B.T ∧
      τ < R.registeredTime N) ∨
    ¬ BddAbove (range R.activeDim) :=
  (blowup_clock_dichotomy B hk₀ R).imp And.right And.right

/-! ## 4. Non-Vacuity Witnesses (Both Horns Inhabited) -/

/-- Explicit `FiniteTimeBlowup` witness: `f t = (1 - t)⁻¹` on `[0, 1)`. -/
def reciprocalBlowup : FiniteTimeBlowup where
  T := 1
  T_pos := zero_lt_one
  f := fun t => (1 - t)⁻¹
  continuousOn := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.sub continuousAt_id).inv₀ (sub_ne_zero.mpr (ne_of_gt ht.2))
  tendsto_atTop := by
    have hrem : Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousWithinAt (fun t : ℝ => (1 : ℝ) - t) (Iio (1 : ℝ)) (1 : ℝ) :=
          (continuous_const.sub continuous_id).continuousWithinAt
        simpa [sub_self] using hc.tendsto
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
        exact sub_pos.mpr ht
    exact tendsto_inv_nhdsGT_zero.comp hrem

theorem reciprocalBlowup_f_zero_lt : reciprocalBlowup.f 0 < (2 : ℝ) ^ (1 : ℕ) := by
  simp [reciprocalBlowup]

/-- Horn 1 witness: a fixed-dimension registrar (`activeDim k = D`) with reduced-contrast floor
`(1 / 4) ^ (D + 1)` has divergent registered time. -/
def fixedDimRegistrar (D : ℕ) : DimensionGatedRegistrar where
  activeDim := fun _ => D
  tickDuration := fun _ => (1 / 4 : ℝ) ^ (D + 1)
  dimFloor := fun d => (1 / 4 : ℝ) ^ (d + 1)
  dimFloor_pos d := by positivity
  tick_ge_dimFloor _ := le_rfl

theorem fixedDimRegistrar_diverges (D : ℕ) :
    Tendsto (fixedDimRegistrar D).registeredTime atTop atTop :=
  (fixedDimRegistrar D).registeredTime_tendsto_atTop_of_bddDim
    ⟨D, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Horn 2 witness (phase-front envelope): growing active dimension `activeDim k = k` with
reduced-contrast floor `(1 / 4) ^ (d + 1)` and per-octave duration `(3 / 4) ^ (k + 1)` has
finite total registered time bounded by `3` and unbounded active dimension. -/
def growingDimRegistrar : DimensionGatedRegistrar where
  activeDim := fun k => k
  tickDuration := fun k => (3 / 4 : ℝ) ^ (k + 1)
  dimFloor := fun d => (1 / 4 : ℝ) ^ (d + 1)
  dimFloor_pos d := by positivity
  tick_ge_dimFloor k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 1)

theorem growingDimRegistrar_finite_time_and_unbounded_dim :
    (∀ N : ℕ, growingDimRegistrar.registeredTime N ≤ 3) ∧
      Tendsto growingDimRegistrar.activeDim atTop atTop := by
  refine ⟨fun N => ?_, tendsto_id⟩
  have hclosed : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (3 / 4 : ℝ) ^ (k + 1) = 3 * (1 - (3 / 4 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hpow : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N := by positivity
  change ∑ k ∈ Finset.range N, (3 / 4 : ℝ) ^ (k + 1) ≤ 3
  rw [hclosed N]
  linarith

end

end Unification.BlowupOctaves

#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.f_zero_lt_two_pow_baseOctave
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveSet_nonempty
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveSet_bddBelow
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveTime_nonneg
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveTime_lt_T
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.two_pow_le_f_octaveTime
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveTime_mem_octaveSet
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveTime_mono
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveTime_pos
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveTime_value
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveTime_strictMono_from
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveTime_tendsto_T
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveStep_hasSum
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveStep_summable
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveStep_tsum
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveStep_tendsto_zero
#print axioms Unification.BlowupOctaves.FiniteTimeBlowup.octaveStep_eventually_lt
#print axioms Unification.BlowupOctaves.OctaveRegistrar.registeredTime_ge
#print axioms Unification.BlowupOctaves.OctaveRegistrar.registeredTime_tendsto_atTop
#print axioms Unification.BlowupOctaves.OctaveRegistrar.not_bddAbove_registeredTime
#print axioms Unification.BlowupOctaves.OctaveRegistrar.no_finite_registered_blowup
#print axioms Unification.BlowupOctaves.OctaveRegistrar.no_finite_monotone_clock_reaches_blowup
#print axioms Unification.BlowupOctaves.DimensionGatedRegistrar.registeredTime_tendsto_atTop_of_bddDim
#print axioms Unification.BlowupOctaves.DimensionGatedRegistrar.activeDim_tendsto_atTop_of_bddTime
#print axioms Unification.BlowupOctaves.blowup_clock_dichotomy
#print axioms Unification.BlowupOctaves.blowup_octave_dichotomy
#print axioms Unification.BlowupOctaves.fixedDimRegistrar_diverges
#print axioms Unification.BlowupOctaves.growingDimRegistrar_finite_time_and_unbounded_dim
