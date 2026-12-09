import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Signalling.Classical

/-!
# Bandwidth Saturation, Apparent Irrationality, Condensation, and Costly Display

When upstream load `N` must pass through `m` capacity-limited channels (total capacity `C`)
together with one unbounded overflow channel, conservation forces the overflow channel to
carry at least `max(0, N - C)`. Above the threshold `N = C`, the overflow share approaches `1`
as `N → ∞`, and the minimum forced load exhibits a piecewise-linear kink (slope `0` below `C`,
slope `1` above `C`, non-differentiable at `C`).

## Main Results

1. **General saturation lemma (`ChannelLoad`, `forcedLoad`):**
   - `overflow_ge_sub_totalCap`, `overflow_ge_forcedLoad`: `x_k ≥ N - C` and `x_k ≥ max(0, N - C)`.
   - `overflow_pos_of_gt_totalCap`, `overflow_share_ge`: for `N > C`, `x_k > 0` and
     `x_k / N ≥ 1 - C / N`.
   - `tendsto_shareLowerBound_one`, `tendsto_overflow_share_one`: both `1 - C / N` and the
     actual overflow share `x_k(N) / N` tend to `1` as `N → ∞`.
   - `overflow_eq_sub_totalCap_iff`: equality `x_k = N - C` holds iff every bounded channel is
     full. `exists_attaining_forcedLoad` confirms the minimum `max(0, N - C)` is attained.
   - `forcedLoad_hasDerivAt_lt`, `forcedLoad_hasDerivAt_gt`, `forcedLoad_not_differentiableAt`:
     slope `0` below `C`, slope `1` above `C`, and a genuine non-differentiable kink at `N = C`.
2. **Proportional-observer inference error (`ProportionalObserver`):**
   - `inferred_value_ratio_ge`: an observer reading load as proportional to marginal value
     infers `v_k / v_i ≥ (N - C) / c_i` whenever bounded channel `i` carries positive load.
   - `tendsto_inferred_ratio_bound_atTop`: the lower bound `(N - C) / c_i` diverges to `+∞` as
     `N → ∞`.
   - `equalTrueValues_consistent_with_any_load`: equal true marginal values are globally
     consistent with every capacity-feasible allocation.
   - `seems_irrational`: for any positive bounded channel `i`, any equal true marginal values
     (`v_k / v_i = 1`), and any ratio bound `B`, there exists a load `N > C` and a
     capacity-saturated allocation consistent with those equal true values on which every
     proportional observer infers a value ratio strictly greater than `B`.
3. **Bose–Einstein condensation reading (`IdealBoseGas3D`):**
   - `IdealBoseGas3D` enters the 3D ideal Bose gas excited-state bound
     `N_ex ≤ N (T / T_c)^(3/2)` (`excited_cap_bound`) and `N_ex + N_0 = N`
     (`particle_conservation`) explicitly as **NAMED PREMISE** structure fields.
   - `IdealBoseGas3D.toChannelLoad` is a **DEFINITION** embedding the gas into `ChannelLoad 1`.
   - `bose_ground_occupancy_ge`, `bose_condensate_pos`, `bose_condensate_fraction_ge`, and
     `bose_condensate_eq_iff_excited_saturated` are **CONDITIONAL** on `excited_cap_bound` and
     `particle_conservation` (derived from Section 1; equilibrium equality
     `N_0 / N = 1 - (T / T_c)^(3/2)` holds iff `N_ex = N_c(T)`).
   - `tendsto_bose_fraction_bound_one` is **PROVED** for the bound expression
     `1 - (T / Tc)^(3/2) → 1` as `T → 0⁺`.
4. **Costly-signalling reading (`SaturationSignaller`, `HandicapSpenceModel`, `ContinuousHandicap`):**
   - Imports `Unification.Signalling.Classical` (`SenderType`, `SpenceGrafen`,
     `DifferentialCost`, `separating_of_differential`, `witnessPaid`).
   - Proves threshold-linearity and the kink at `N = C` for saturation-driven display
     investment (`SaturationSignaller.displayInvestment_threshold_linear`,
     `SaturationSignaller.displayInvestment_kink`); quality-independence at fixed `N`
     (`SaturationSignaller.displayInvestment_indep_quality`) is **DEFINITION** (`rfl`).
   - Contrasts saturation against classical Spence–Grafen quality separation
     (`HandicapSpenceModel.displayInvestment_varies_with_quality`,
     `saturation_vs_handicap_signature`; `HandicapSpenceModel.displayInvestment_no_kink` is
     merely **DEFINITION** for the static embedding, not a handicap prediction) and against a
     stipulated quadratic differential-cost **ILLUSTRATION** (`ContinuousHandicap`,
     `saturation_vs_continuousHandicap_signature`, with quality separation for `N ≥ 0`).
   - Separates the two contradiction axes into `quality_indep_disjoint_separating` and
     `kink_disjoint_differentiable`.
-/

namespace Unification.Saturation

open Filter Topology
open scoped BigOperators

/-! ## Section 1: General Saturation Lemma -/

/-- Minimum load forced into the unbounded overflow channel when total load is `N`
and the bounded channels have combined capacity `C`. -/
def forcedLoad (C N : ℝ) : ℝ := max 0 (N - C)

/-- Lower bound `1 - C / N` on the overflow channel's share of total load `N`. -/
noncomputable def shareLowerBound (C N : ℝ) : ℝ := 1 - C / N

/-- A distribution of non-negative total load `total` across `m + 1` channels:
the first `m` channels (`Fin m`, embedded via `Fin.castSucc`) are capacity-limited
by `cap`, and the final channel (`Fin.last m`) is unbounded. -/
structure ChannelLoad (m : ℕ) where
  load : Fin (m + 1) → ℝ
  cap : Fin m → ℝ
  total : ℝ
  load_nonneg : ∀ j, 0 ≤ load j
  cap_nonneg : ∀ i, 0 ≤ cap i
  sum_load : ∑ j : Fin (m + 1), load j = total
  bounded_le_cap : ∀ i : Fin m, load i.castSucc ≤ cap i

namespace ChannelLoad

variable {m : ℕ}

/-- Combined capacity `C = ∑_{i < k} c_i` of all bounded channels. -/
def totalCap (s : ChannelLoad m) : ℝ := ∑ i : Fin m, s.cap i

/-- Combined load carried by the bounded channels. -/
def boundedSum (s : ChannelLoad m) : ℝ := ∑ i : Fin m, s.load i.castSucc

/-- Load carried by the unbounded overflow channel `x_k`. -/
def overflow (s : ChannelLoad m) : ℝ := s.load (Fin.last m)

theorem totalCap_nonneg (s : ChannelLoad m) : 0 ≤ s.totalCap :=
  Finset.sum_nonneg fun i _ => s.cap_nonneg i

theorem boundedSum_nonneg (s : ChannelLoad m) : 0 ≤ s.boundedSum :=
  Finset.sum_nonneg fun i _ => s.load_nonneg i.castSucc

theorem overflow_nonneg (s : ChannelLoad m) : 0 ≤ s.overflow :=
  s.load_nonneg (Fin.last m)

theorem boundedSum_add_overflow (s : ChannelLoad m) :
    s.boundedSum + s.overflow = s.total := by
  unfold boundedSum overflow
  rw [← Fin.sum_univ_castSucc]
  exact s.sum_load

theorem boundedSum_le_totalCap (s : ChannelLoad m) : s.boundedSum ≤ s.totalCap :=
  Finset.sum_le_sum fun i _ => s.bounded_le_cap i

theorem overflow_le_total (s : ChannelLoad m) : s.overflow ≤ s.total := by
  linarith [s.boundedSum_nonneg, s.boundedSum_add_overflow]

theorem total_nonneg (s : ChannelLoad m) : 0 ≤ s.total := by
  linarith [s.boundedSum_nonneg, s.overflow_nonneg, s.boundedSum_add_overflow]

/-- **Saturation bound:** the overflow channel carries at least `N - C`. -/
theorem overflow_ge_sub_totalCap (s : ChannelLoad m) :
    s.total - s.totalCap ≤ s.overflow := by
  linarith [s.boundedSum_le_totalCap, s.boundedSum_add_overflow]

/-- The overflow channel carries at least the minimum forced load `max(0, N - C)`. -/
theorem overflow_ge_forcedLoad (s : ChannelLoad m) :
    forcedLoad s.totalCap s.total ≤ s.overflow :=
  max_le s.overflow_nonneg s.overflow_ge_sub_totalCap

/-- Whenever total load exceeds combined bounded capacity (`N > C`), the overflow
channel carries strictly positive load (`x_k > 0`). -/
theorem overflow_pos_of_gt_totalCap (s : ChannelLoad m) (hgt : s.totalCap < s.total) :
    0 < s.overflow := by
  linarith [s.overflow_ge_sub_totalCap]

/-- Whenever `N > C`, the overflow channel's share satisfies `x_k / N ≥ 1 - C / N`. -/
theorem overflow_share_ge (s : ChannelLoad m) (hgt : s.totalCap < s.total) :
    shareLowerBound s.totalCap s.total ≤ s.overflow / s.total := by
  have hN : 0 < s.total := lt_of_le_of_lt s.totalCap_nonneg hgt
  unfold shareLowerBound
  rw [sub_le_iff_le_add, ← add_div]
  have hbound : s.total - s.totalCap ≤ s.overflow := s.overflow_ge_sub_totalCap
  have hnum : s.total ≤ s.overflow + s.totalCap := by linarith
  have hdiv : s.total / s.total ≤ (s.overflow + s.totalCap) / s.total :=
    div_le_div_of_nonneg_right hnum (le_of_lt hN)
  simpa [div_self (ne_of_gt hN)] using hdiv

/-- The overflow share is at most `1` whenever total load is positive. -/
theorem overflow_share_le_one (s : ChannelLoad m) (hN : 0 < s.total) :
    s.overflow / s.total ≤ 1 := by
  rw [div_le_one hN]
  exact s.overflow_le_total

/-- **Exact attainment:** the lower bound `x_k = N - C` is attained if and only if
every bounded channel is filled to capacity. -/
theorem overflow_eq_sub_totalCap_iff (s : ChannelLoad m) :
    s.overflow = s.total - s.totalCap ↔ ∀ i : Fin m, s.load i.castSucc = s.cap i := by
  constructor
  · intro heq
    have hsum : ∑ i : Fin m, s.load i.castSucc = ∑ i : Fin m, s.cap i := by
      have h1 := s.boundedSum_add_overflow
      unfold boundedSum totalCap at *
      linarith
    have hiff := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin m)))
      (f := fun i => s.load i.castSucc) (g := s.cap) (fun i _ => s.bounded_le_cap i)
    intro i
    exact (hiff.mp hsum) i (Finset.mem_univ i)
  · intro hfull
    have hsum : s.boundedSum = s.totalCap := by
      unfold boundedSum totalCap
      exact Finset.sum_congr rfl fun i _ => hfull i
    linarith [s.boundedSum_add_overflow]

end ChannelLoad

/-- The share lower bound `1 - C / N` tends to `1` as `N → ∞`. -/
theorem tendsto_shareLowerBound_one (C : ℝ) :
    Tendsto (shareLowerBound C) atTop (𝓝 1) := by
  unfold shareLowerBound
  have hinv : Tendsto (fun N : ℝ => C / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul C)
  simpa using tendsto_const_nhds.sub hinv

/-- For any family of channel allocations with fixed total bounded capacity `C`
and growing total load `N → ∞`, the actual overflow share `x_k(N) / N` tends to `1`. -/
theorem tendsto_overflow_share_one {m : ℕ} (C : ℝ) (alloc : ℝ → ChannelLoad m)
    (hC : ∀ N, (alloc N).totalCap = C) (hN : ∀ N, (alloc N).total = N) :
    Tendsto (fun N : ℝ => (alloc N).overflow / N) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_shareLowerBound_one C)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop C] with N hgt
    have hgt' : (alloc N).totalCap < (alloc N).total := by rwa [hC N, hN N]
    have hsh := (alloc N).overflow_share_ge hgt'
    simpa [hC N, hN N] using hsh
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hpos
    have hpos' : 0 < (alloc N).total := by rwa [hN N]
    have hle := (alloc N).overflow_share_le_one hpos'
    simpa [hN N] using hle

/-- The minimum forced load `max(0, N - C)` is always attainable for any non-negative
capacity profile `cap` and any non-negative total load `N`. -/
theorem exists_attaining_forcedLoad {m : ℕ} (cap : Fin m → ℝ) (hcap : ∀ i, 0 ≤ cap i)
    {N : ℝ} (hN : 0 ≤ N) :
    ∃ s : ChannelLoad m,
      s.cap = cap ∧ s.total = N ∧ s.overflow = forcedLoad (∑ i : Fin m, cap i) N := by
  set C : ℝ := ∑ i : Fin m, cap i
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ => hcap i
  by_cases hle : N ≤ C
  · by_cases hC0 : C = 0
    · have hN0 : N = 0 := le_antisymm (hC0 ▸ hle) hN
      refine ⟨{
        load := fun _ => 0
        cap := cap
        total := N
        load_nonneg := fun _ => le_rfl
        cap_nonneg := hcap
        sum_load := by simp [hN0]
        bounded_le_cap := fun i => hcap i
      }, rfl, rfl, ?_⟩
      unfold ChannelLoad.overflow forcedLoad
      have : N - C ≤ 0 := by linarith
      simp [max_eq_left this]
    · have hCpos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
      let f : Fin (m + 1) → ℝ := Fin.lastCases 0 (fun i => (N / C) * cap i)
      refine ⟨{
        load := f
        cap := cap
        total := N
        load_nonneg := by
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [f]
          · intro i
            simp only [f, Fin.lastCases_castSucc]
            exact mul_nonneg (div_nonneg hN (le_of_lt hCpos)) (hcap i)
        cap_nonneg := hcap
        sum_load := by
          rw [Fin.sum_univ_castSucc]
          simp only [f, Fin.lastCases_castSucc, Fin.lastCases_last, add_zero]
          rw [← Finset.mul_sum]
          change (N / C) * C = N
          exact div_mul_cancel₀ N (ne_of_gt hCpos)
        bounded_le_cap := by
          intro i
          simp only [f, Fin.lastCases_castSucc]
          have hfrac : N / C ≤ 1 := (div_le_one hCpos).mpr hle
          nlinarith [hcap i]
      }, rfl, rfl, ?_⟩
      unfold ChannelLoad.overflow forcedLoad
      have : N - C ≤ 0 := by linarith
      simp [f, max_eq_left this]
  · push Not at hle
    let f : Fin (m + 1) → ℝ := Fin.lastCases (N - C) cap
    refine ⟨{
      load := f
      cap := cap
      total := N
      load_nonneg := by
        intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [f, Fin.lastCases_last]
          linarith
        · intro i
          simp only [f, Fin.lastCases_castSucc]
          exact hcap i
      cap_nonneg := hcap
      sum_load := by
        rw [Fin.sum_univ_castSucc]
        simp only [f, Fin.lastCases_castSucc, Fin.lastCases_last]
        change C + (N - C) = N
        ring
      bounded_le_cap := by
        intro i
        simp [f]
    }, rfl, rfl, ?_⟩
    unfold ChannelLoad.overflow forcedLoad
    have : 0 ≤ N - C := by linarith
    simp [f, max_eq_right this]

/-! ### Kink geometry of `forcedLoad` -/

theorem forcedLoad_eq_zero_of_le {C N : ℝ} (h : N ≤ C) : forcedLoad C N = 0 := by
  unfold forcedLoad
  exact max_eq_left (by linarith)

theorem forcedLoad_eq_sub_of_ge {C N : ℝ} (h : C ≤ N) : forcedLoad C N = N - C := by
  unfold forcedLoad
  exact max_eq_right (by linarith)

theorem forcedLoad_slope_above {C N₁ N₂ : ℝ} (h₁ : C ≤ N₁) (h₂ : C ≤ N₂) :
    forcedLoad C N₂ - forcedLoad C N₁ = N₂ - N₁ := by
  rw [forcedLoad_eq_sub_of_ge h₁, forcedLoad_eq_sub_of_ge h₂]
  ring

/-- Below capacity `C`, the minimum forced load is identically zero and has derivative `0`. -/
theorem forcedLoad_hasDerivAt_lt {C N : ℝ} (h : N < C) :
    HasDerivAt (forcedLoad C) 0 N := by
  have hev : forcedLoad C =ᶠ[𝓝 N] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with x hx
    exact forcedLoad_eq_zero_of_le (le_of_lt hx)
  exact (hasDerivAt_const N (0 : ℝ)).congr_of_eventuallyEq hev

/-- Above capacity `C`, the minimum forced load equals `N - C` and has slope `1`. -/
theorem forcedLoad_hasDerivAt_gt {C N : ℝ} (h : C < N) :
    HasDerivAt (forcedLoad C) 1 N := by
  have hev : forcedLoad C =ᶠ[𝓝 N] fun x => x - C := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact forcedLoad_eq_sub_of_ge (le_of_lt hx)
  have hd : HasDerivAt (fun x : ℝ => x - C) 1 N := by
    simpa using (hasDerivAt_id N).sub_const C
  exact hd.congr_of_eventuallyEq hev

/-- **The kink:** `forcedLoad C` is not differentiable at the saturation threshold `N = C`. -/
theorem forcedLoad_not_differentiableAt (C : ℝ) :
    ¬ DifferentiableAt ℝ (forcedLoad C) C := by
  intro hdiff
  have hd : HasDerivAt (forcedLoad C) (deriv (forcedLoad C) C) C := hdiff.hasDerivAt
  have hslope : Tendsto (slope (forcedLoad C) C) (𝓝[≠] C) (𝓝 (deriv (forcedLoad C) C)) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hright : Tendsto (slope (forcedLoad C) C) (𝓝[>] C) (𝓝 1) := by
    have heq : slope (forcedLoad C) C =ᶠ[𝓝[>] C] fun _ => (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : C < x)
      rw [slope_def_field, forcedLoad_eq_sub_of_ge (le_of_lt hx),
        forcedLoad_eq_zero_of_le le_rfl, sub_zero, div_self (sub_ne_zero.mpr (ne_of_gt hx))]
    exact tendsto_const_nhds.congr' heq.symm
  have hleft : Tendsto (slope (forcedLoad C) C) (𝓝[<] C) (𝓝 0) := by
    have heq : slope (forcedLoad C) C =ᶠ[𝓝[<] C] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < C)
      rw [slope_def_field, forcedLoad_eq_zero_of_le (le_of_lt hx),
        forcedLoad_eq_zero_of_le le_rfl, sub_self, zero_div]
    exact tendsto_const_nhds.congr' heq.symm
  have hd1 : deriv (forcedLoad C) C = 1 :=
    tendsto_nhds_unique
      (hslope.mono_left (nhdsWithin_mono C fun x (hx : x ∈ Set.Ioi C) => ne_of_gt hx))
      hright
  have hd0 : deriv (forcedLoad C) C = 0 :=
    tendsto_nhds_unique
      (hslope.mono_left (nhdsWithin_mono C fun x (hx : x ∈ Set.Iio C) => ne_of_lt hx))
      hleft
  linarith

/-! ## Section 2: Proportional-Observer Inference Error ("Seems Irrational") -/

/-- A simple proportional-allocation observer: reads each channel's load as
`load j = scale * inferredValue j` with a positive proportionality constant `scale`. -/
structure ProportionalObserver (m : ℕ) where
  scale : ℝ
  scale_pos : 0 < scale
  inferredValue : Fin (m + 1) → ℝ

/-- The observer's inferred marginal values reproduce the observed channel loads
proportionally (`load j = scale * inferredValue j`). -/
def ProportionalObserver.explains {m : ℕ} (obs : ProportionalObserver m)
    (s : ChannelLoad m) : Prop :=
  ∀ j : Fin (m + 1), s.load j = obs.scale * obs.inferredValue j

/-- Canonical proportional observer with unit scale (`inferredValue = load`). -/
def ProportionalObserver.canonical {m : ℕ} (s : ChannelLoad m) : ProportionalObserver m where
  scale := 1
  scale_pos := one_pos
  inferredValue := s.load

theorem ProportionalObserver.canonical_explains {m : ℕ} (s : ChannelLoad m) :
    (ProportionalObserver.canonical s).explains s := by
  intro j
  simp [ProportionalObserver.canonical]

/-- Under a proportional observer, the inferred value ratio equals the observed load ratio. -/
theorem ProportionalObserver.inferred_ratio_eq_load_ratio {m : ℕ}
    (obs : ProportionalObserver m) (s : ChannelLoad m) (hexp : obs.explains s)
    (i : Fin m) :
    obs.inferredValue (Fin.last m) / obs.inferredValue i.castSucc =
      s.overflow / s.load i.castSucc := by
  unfold ChannelLoad.overflow
  rw [hexp (Fin.last m), hexp i.castSucc]
  exact (mul_div_mul_left _ _ (ne_of_gt obs.scale_pos)).symm

/-- **Inference error bound:** whenever bounded channel `i` carries positive load, a
proportional-allocation observer infers a value ratio at least `(N - C) / c_i` for the
condensed channel over channel `i`. -/
theorem inferred_value_ratio_ge {m : ℕ} (s : ChannelLoad m)
    (obs : ProportionalObserver m) (hexp : obs.explains s)
    (i : Fin m) (hi : 0 < s.load i.castSucc) :
    (s.total - s.totalCap) / s.cap i ≤
      obs.inferredValue (Fin.last m) / obs.inferredValue i.castSucc := by
  rw [obs.inferred_ratio_eq_load_ratio s hexp i]
  have hcap_pos : 0 < s.cap i := lt_of_lt_of_le hi (s.bounded_le_cap i)
  by_cases hNC : 0 ≤ s.total - s.totalCap
  · calc
      (s.total - s.totalCap) / s.cap i
          ≤ (s.total - s.totalCap) / s.load i.castSucc :=
        div_le_div_of_nonneg_left hNC hi (s.bounded_le_cap i)
      _ ≤ s.overflow / s.load i.castSucc :=
        div_le_div_of_nonneg_right s.overflow_ge_sub_totalCap (le_of_lt hi)
  · push Not at hNC
    have hneg : (s.total - s.totalCap) / s.cap i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_lt hNC) (le_of_lt hcap_pos)
    have hnonneg : 0 ≤ s.overflow / s.load i.castSucc :=
      div_nonneg s.overflow_nonneg (le_of_lt hi)
    linarith

/-- The inferred ratio lower bound `(N - C) / c_i` diverges to `+∞` as `N → ∞`. -/
theorem tendsto_inferred_ratio_bound_atTop {C c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℝ => (N - C) / c) atTop atTop := by
  have hsub : Tendsto (fun N : ℝ => N - C) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-C) tendsto_id
  simpa [div_eq_mul_inv] using hsub.atTop_mul_const (inv_pos.mpr hc)

/-- Total true value of an allocation under per-channel marginal values `v`. -/
def totalTrueValue {m : ℕ} (v : Fin (m + 1) → ℝ) (s : ChannelLoad m) : ℝ :=
  ∑ j : Fin (m + 1), v j * s.load j

/-- All channels have the same positive true marginal value. -/
def EqualTrueValues {m : ℕ} (v : Fin (m + 1) → ℝ) : Prop :=
  ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ j : Fin (m + 1), v j = v₀

/-- An allocation `s` is consistent with true marginal values `v` if it maximizes
`totalTrueValue v` among all feasible allocations with the same total load. -/
def ValueConsistent {m : ℕ} (v : Fin (m + 1) → ℝ) (s : ChannelLoad m) : Prop :=
  ∀ s' : ChannelLoad m, s'.total = s.total → totalTrueValue v s' ≤ totalTrueValue v s

/-- **Consistency of equal true values:** when every channel has the same true marginal value,
every feasible allocation — including every load pattern forced by saturation — achieves the
exact same global maximum total value. -/
theorem equalTrueValues_consistent_with_any_load {m : ℕ}
    {v : Fin (m + 1) → ℝ} (hv : EqualTrueValues v) (s : ChannelLoad m) :
    ValueConsistent v s := by
  obtain ⟨v₀, _, hv₀⟩ := hv
  intro s' htot
  unfold totalTrueValue
  have h1 : ∑ j : Fin (m + 1), v j * s'.load j = v₀ * s'.total := by
    calc
      ∑ j : Fin (m + 1), v j * s'.load j = ∑ j : Fin (m + 1), v₀ * s'.load j :=
        Finset.sum_congr rfl fun j _ => by rw [hv₀ j]
      _ = v₀ * ∑ j : Fin (m + 1), s'.load j := (Finset.mul_sum _ _ _).symm
      _ = v₀ * s'.total := by rw [s'.sum_load]
  have h2 : ∑ j : Fin (m + 1), v j * s.load j = v₀ * s.total := by
    calc
      ∑ j : Fin (m + 1), v j * s.load j = ∑ j : Fin (m + 1), v₀ * s.load j :=
        Finset.sum_congr rfl fun j _ => by rw [hv₀ j]
      _ = v₀ * ∑ j : Fin (m + 1), s.load j := (Finset.mul_sum _ _ _).symm
      _ = v₀ * s.total := by rw [s.sum_load]
  rw [h1, h2, htot]

/-- **The "seems irrational" theorem:** for any capacity profile with at least one positive
bounded channel `i`, any equal true marginal values `v` (`v_k / v_i = 1`), and any ratio
bound `B`, there exists a total load `N > C` and a capacity-saturated allocation `s` that is
globally value-consistent with `v`, yet every proportional-allocation observer explaining `s`
infers a value ratio strictly greater than `B`. -/
theorem seems_irrational {m : ℕ} (cap : Fin m → ℝ) (hcap : ∀ j, 0 ≤ cap j)
    (i : Fin m) (hci : 0 < cap i) {v : Fin (m + 1) → ℝ} (hv : EqualTrueValues v) (B : ℝ) :
    ∃ (N : ℝ) (s : ChannelLoad m),
      ∑ j : Fin m, cap j < N ∧
      s.cap = cap ∧
      s.total = N ∧
      v (Fin.last m) / v i.castSucc = 1 ∧
      ValueConsistent v s ∧
      0 < s.load i.castSucc ∧
      ∀ obs : ProportionalObserver m, obs.explains s →
        B < obs.inferredValue (Fin.last m) / obs.inferredValue i.castSucc := by
  set C : ℝ := ∑ j : Fin m, cap j
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ => hcap j
  set N : ℝ := C + max 1 ((B + 1) * cap i)
  have hNC_pos : 0 < N - C := by
    have : (1 : ℝ) ≤ max 1 ((B + 1) * cap i) := le_max_left _ _
    linarith
  have hC_lt_N : C < N := by linarith
  have hN_nonneg : 0 ≤ N := by linarith
  obtain ⟨s, hscap, hstot, hsover⟩ := exists_attaining_forcedLoad cap hcap hN_nonneg
  have hsCap_eq : s.totalCap = C := by
    unfold ChannelLoad.totalCap
    rw [hscap]
  have hsOver_eq : s.overflow = s.total - s.totalCap := by
    rw [hsover, hstot, hsCap_eq, forcedLoad_eq_sub_of_ge (le_of_lt hC_lt_N)]
  have hfull : ∀ j : Fin m, s.load j.castSucc = s.cap j :=
    (s.overflow_eq_sub_totalCap_iff).mp hsOver_eq
  have hload_i : s.load i.castSucc = cap i := by rw [hfull i, hscap]
  have hload_i_pos : 0 < s.load i.castSucc := by rwa [hload_i]
  obtain ⟨v₀, hv₀_pos, hv₀⟩ := hv
  refine ⟨N, s, hC_lt_N, hscap, hstot, ?_,
    equalTrueValues_consistent_with_any_load ⟨v₀, hv₀_pos, hv₀⟩ s, hload_i_pos, ?_⟩
  · rw [hv₀ (Fin.last m), hv₀ i.castSucc, div_self (ne_of_gt hv₀_pos)]
  · intro obs hexp
    have hge := inferred_value_ratio_ge s obs hexp i hload_i_pos
    have hB1 : (B + 1) * cap i ≤ N - C := by
      have : (B + 1) * cap i ≤ max 1 ((B + 1) * cap i) := le_max_right _ _
      linarith
    have hdiv : B + 1 ≤ (N - C) / cap i := (le_div_iff₀ hci).mpr hB1
    rw [hstot, hsCap_eq, hscap] at hge
    linarith

/-! ## Section 3: Bose–Einstein Condensation Reading -/

/-- **NAMED PREMISE:** Ideal 3D Bose gas below the critical temperature `T_c`.
The 3D Bose integral bound `N_ex ≤ N (T / T_c)^(3/2)` (`excited_cap_bound`) and particle
conservation `N_ex + N_0 = N` (`particle_conservation`) are entered explicitly as named
structure fields rather than proved from statistical mechanics. The ground-state
condensation theorems below are **CONDITIONAL** on these named premises (derived from
Section 1); equilibrium equality `N_0 / N = 1 - (T / T_c)^(3/2)` holds iff `N_ex = N_c(T)`. -/
structure IdealBoseGas3D where
  N : ℝ
  T : ℝ
  Tc : ℝ
  N_ex : ℝ
  N_0 : ℝ
  N_pos : 0 < N
  T_nonneg : 0 ≤ T
  T_lt_Tc : T < Tc
  N_ex_nonneg : 0 ≤ N_ex
  N_0_nonneg : 0 ≤ N_0
  particle_conservation : N_ex + N_0 = N
  excited_cap_bound : N_ex ≤ N * (T / Tc) ^ ((3 : ℝ) / 2)

namespace IdealBoseGas3D

/-- Critical excited-state capacity `N_c(T) = N (T / T_c)^(3/2)`. -/
noncomputable def criticalNumber (g : IdealBoseGas3D) : ℝ :=
  g.N * (g.T / g.Tc) ^ ((3 : ℝ) / 2)

theorem Tc_pos (g : IdealBoseGas3D) : 0 < g.Tc :=
  lt_of_le_of_lt g.T_nonneg g.T_lt_Tc

theorem ratio_nonneg (g : IdealBoseGas3D) : 0 ≤ g.T / g.Tc :=
  div_nonneg g.T_nonneg (le_of_lt g.Tc_pos)

theorem ratio_lt_one (g : IdealBoseGas3D) : g.T / g.Tc < 1 :=
  (div_lt_one g.Tc_pos).mpr g.T_lt_Tc

theorem criticalNumber_nonneg (g : IdealBoseGas3D) : 0 ≤ g.criticalNumber :=
  mul_nonneg (le_of_lt g.N_pos) (Real.rpow_nonneg g.ratio_nonneg _)

theorem criticalNumber_lt_N (g : IdealBoseGas3D) : g.criticalNumber < g.N := by
  unfold criticalNumber
  have hpow : (g.T / g.Tc) ^ ((3 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one g.ratio_nonneg g.ratio_lt_one (by norm_num)
  nlinarith [g.N_pos]

/-- **DEFINITION:** Embed the ideal 3D Bose gas as a 2-channel (`m = 1`) `ChannelLoad`:
channel `0` is the aggregate excited manifold with capacity `N_c(T)`, and
channel `1` (`Fin.last 1`) is the unbounded ground state `N_0`. -/
noncomputable def toChannelLoad (g : IdealBoseGas3D) : ChannelLoad 1 where
  load := fun j => if j = 0 then g.N_ex else g.N_0
  cap := fun _ => g.criticalNumber
  total := g.N
  load_nonneg := by
    intro j
    fin_cases j
    · simpa using g.N_ex_nonneg
    · simpa using g.N_0_nonneg
  cap_nonneg := fun _ => g.criticalNumber_nonneg
  sum_load := by
    rw [Fin.sum_univ_two]
    simpa using g.particle_conservation
  bounded_le_cap := by
    intro i
    fin_cases i
    simpa [criticalNumber] using g.excited_cap_bound

theorem toChannelLoad_totalCap (g : IdealBoseGas3D) :
    g.toChannelLoad.totalCap = g.criticalNumber := by
  simp [ChannelLoad.totalCap, toChannelLoad]

theorem toChannelLoad_overflow (g : IdealBoseGas3D) :
    g.toChannelLoad.overflow = g.N_0 := by
  simp [ChannelLoad.overflow, toChannelLoad]

/-- **CONDITIONAL** (on `IdealBoseGas3D.excited_cap_bound` and `particle_conservation`,
via `ChannelLoad.overflow_ge_sub_totalCap`): below `T_c`, ground-state occupancy is at
least `N (1 - (T / T_c)^(3/2))`. -/
theorem bose_ground_occupancy_ge (g : IdealBoseGas3D) :
    g.N * (1 - (g.T / g.Tc) ^ ((3 : ℝ) / 2)) ≤ g.N_0 := by
  have h := g.toChannelLoad.overflow_ge_sub_totalCap
  rw [g.toChannelLoad_overflow, g.toChannelLoad_totalCap] at h
  change g.N - g.N * (g.T / g.Tc) ^ ((3 : ℝ) / 2) ≤ g.N_0 at h
  linarith

/-- **CONDITIONAL** (on `IdealBoseGas3D.excited_cap_bound` and `particle_conservation`,
via `ChannelLoad.overflow_pos_of_gt_totalCap`): below `T_c`, the ground state carries
strictly positive occupancy (`N_0 > 0`). -/
theorem bose_condensate_pos (g : IdealBoseGas3D) : 0 < g.N_0 := by
  have hgt : g.toChannelLoad.totalCap < g.toChannelLoad.total := by
    rw [g.toChannelLoad_totalCap]
    exact g.criticalNumber_lt_N
  simpa [g.toChannelLoad_overflow] using g.toChannelLoad.overflow_pos_of_gt_totalCap hgt

/-- **CONDITIONAL** (on `IdealBoseGas3D.excited_cap_bound` and `particle_conservation`,
via `ChannelLoad.overflow_share_ge`): below `T_c`, the condensate fraction satisfies
`N_0 / N ≥ 1 - (T / T_c)^(3/2)`. -/
theorem bose_condensate_fraction_ge (g : IdealBoseGas3D) :
    1 - (g.T / g.Tc) ^ ((3 : ℝ) / 2) ≤ g.N_0 / g.N := by
  have hgt : g.toChannelLoad.totalCap < g.toChannelLoad.total := by
    rw [g.toChannelLoad_totalCap]
    exact g.criticalNumber_lt_N
  have hsh := g.toChannelLoad.overflow_share_ge hgt
  rw [g.toChannelLoad_overflow, g.toChannelLoad_totalCap] at hsh
  change shareLowerBound g.criticalNumber g.N ≤ g.N_0 / g.N at hsh
  unfold shareLowerBound criticalNumber at hsh
  have hNne : g.N ≠ 0 := ne_of_gt g.N_pos
  have hcancel : g.N * (g.T / g.Tc) ^ ((3 : ℝ) / 2) / g.N = (g.T / g.Tc) ^ ((3 : ℝ) / 2) := by
    field_simp [hNne]
  simpa [hcancel] using hsh

/-- **CONDITIONAL** (on `IdealBoseGas3D.excited_cap_bound` and `particle_conservation`,
via `ChannelLoad.overflow_eq_sub_totalCap_iff`): the condensate fraction attains
`1 - (T / T_c)^(3/2)` if and only if the excited manifold saturates `N_c(T)`. -/
theorem bose_condensate_eq_iff_excited_saturated (g : IdealBoseGas3D) :
    g.N_0 = g.N * (1 - (g.T / g.Tc) ^ ((3 : ℝ) / 2)) ↔ g.N_ex = g.criticalNumber := by
  have hiff := g.toChannelLoad.overflow_eq_sub_totalCap_iff
  rw [g.toChannelLoad_overflow, g.toChannelLoad_totalCap] at hiff
  change g.N_0 = g.N - g.criticalNumber ↔ _ at hiff
  have hrew : g.N * (1 - (g.T / g.Tc) ^ ((3 : ℝ) / 2)) = g.N - g.criticalNumber := by
    unfold criticalNumber; ring
  rw [hrew]
  refine hiff.trans ?_
  constructor
  · intro h; simpa [toChannelLoad] using h 0
  · intro h i; fin_cases i; simpa [toChannelLoad] using h

end IdealBoseGas3D

/-- **PROVED** (on the lower-bound expression, not directly on `N_0 / N`): as `T → 0⁺`,
the expression `1 - (T / Tc)^(3/2)` tends to `1`. -/
theorem tendsto_bose_fraction_bound_one (Tc : ℝ) :
    Tendsto (fun T : ℝ => 1 - (T / Tc) ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : Tendsto (fun T : ℝ => T / Tc) (𝓝[>] 0) (𝓝 0) :=
    (by simpa [zero_div] using (continuous_id.div_const Tc).tendsto 0 :
      Tendsto (fun T : ℝ => T / Tc) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun T : ℝ => (T / Tc) ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => x ^ ((3 : ℝ) / 2)) :=
      Real.continuous_rpow_const (by norm_num)
    have hcomp : Tendsto ((fun x : ℝ => x ^ ((3 : ℝ) / 2)) ∘ fun T => T / Tc) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ ((3 : ℝ) / 2))) :=
      (hcont.tendsto 0).comp hdiv
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)] using hcomp
  simpa using tendsto_const_nhds.sub hpow

/-! ## Section 4: Costly-Signalling Reading vs. Handicap Signature -/

open Unification.Signalling.Classical

/-- A saturation signaller routes upstream demand `N` through `m` capacity-limited
low-dimensional channels (`cap`) and one unbounded costly display channel (`unitCost > 0`).
The reading of real displays as bandwidth overflow is **THESIS**; the floor, threshold-linear,
and kink theorems below are **PROVED** from Section 1, while quality-independence of
`displayInvestment` is **DEFINITION** (`rfl`). -/
structure SaturationSignaller (m : ℕ) where
  cap : Fin m → ℝ
  cap_nonneg : ∀ i, 0 ≤ cap i
  unitCost : ℝ
  unitCost_pos : 0 < unitCost

namespace SaturationSignaller

variable {m : ℕ}

/-- Combined capacity `C` of the low-dimensional bounded display channels. -/
def totalCap (S : SaturationSignaller m) : ℝ := ∑ i : Fin m, S.cap i

theorem totalCap_nonneg (S : SaturationSignaller m) : 0 ≤ S.totalCap :=
  Finset.sum_nonneg fun i _ => S.cap_nonneg i

/-- Minimum display investment routed into the unbounded costly channel for a sender
of quality `q` with upstream demand `N`: independent of `q` and equal to `max(0, N - C)`. -/
def displayInvestment (S : SaturationSignaller m) (_q : SenderType) (N : ℝ) : ℝ :=
  forcedLoad S.totalCap N

/-- Any feasible allocation of upstream demand `N` across `S`'s channels incurs at least
`displayInvestment S q N` in the unbounded display channel and at least
`S.unitCost * displayInvestment S q N` in display cost, and this floor is attained. -/
theorem displayInvestment_is_exact_floor (S : SaturationSignaller m) (q : SenderType)
    {N : ℝ} (hN : 0 ≤ N) :
    (∀ s : ChannelLoad m, s.cap = S.cap → s.total = N →
        S.displayInvestment q N ≤ s.overflow ∧
        S.unitCost * S.displayInvestment q N ≤ S.unitCost * s.overflow) ∧
    (∃ s : ChannelLoad m, s.cap = S.cap ∧ s.total = N ∧
        s.overflow = S.displayInvestment q N) := by
  constructor
  · intro s hcap htot
    have hge : S.displayInvestment q N ≤ s.overflow := by
      unfold displayInvestment totalCap
      rw [← hcap, ← htot]
      exact s.overflow_ge_forcedLoad
    exact ⟨hge, mul_le_mul_of_nonneg_left hge (le_of_lt S.unitCost_pos)⟩
  · exact exists_attaining_forcedLoad S.cap S.cap_nonneg hN

/-- Saturation display investment is threshold-linear in `N`: zero below `C`,
slope `1` above `C`. -/
theorem displayInvestment_threshold_linear (S : SaturationSignaller m) (q : SenderType) :
    (∀ N, N ≤ S.totalCap → S.displayInvestment q N = 0) ∧
    (∀ N, S.totalCap ≤ N → S.displayInvestment q N = N - S.totalCap) ∧
    (∀ N, N < S.totalCap → HasDerivAt (S.displayInvestment q) 0 N) ∧
    (∀ N, S.totalCap < N → HasDerivAt (S.displayInvestment q) 1 N) := by
  refine ⟨fun _ h => forcedLoad_eq_zero_of_le h,
    fun _ h => forcedLoad_eq_sub_of_ge h,
    fun _ h => forcedLoad_hasDerivAt_lt h,
    fun _ h => forcedLoad_hasDerivAt_gt h⟩

/-- Under saturation, display investment has a non-differentiable kink at `N = C`. -/
theorem displayInvestment_kink (S : SaturationSignaller m) (q : SenderType) :
    ¬ DifferentiableAt ℝ (S.displayInvestment q) S.totalCap :=
  forcedLoad_not_differentiableAt S.totalCap

/-- **DEFINITION** (`rfl`): `displayInvestment` ignores sender quality `q` by definition,
so investment at fixed `N` is identical for `.low` and `.high`. -/
theorem displayInvestment_indep_quality (S : SaturationSignaller m) (N : ℝ) :
    S.displayInvestment .low N = S.displayInvestment .high N :=
  rfl

end SaturationSignaller

/-- Spence–Grafen separating handicap model importing `Unification.Signalling.Classical`.
Under `DifferentialCost`, `SpenceGrafen.separatingSend` is a strict separating equilibrium
in which the low type sends `.quiet` (investment `0`) and the high type sends `.ornate`
(investment `ornateDisplay > 0`). -/
structure HandicapSpenceModel where
  game : SpenceGrafen
  differential : game.DifferentialCost
  ornateDisplay : ℝ
  ornateDisplay_pos : 0 < ornateDisplay

namespace HandicapSpenceModel

/-- Equilibrium display investment of quality `q` at demand `N` in the separating
Spence–Grafen handicap equilibrium. -/
def displayInvestment (H : HandicapSpenceModel) (q : SenderType) (_N : ℝ) : ℝ :=
  match SpenceGrafen.separatingSend q with
  | .quiet => 0
  | .ornate => H.ornateDisplay

/-- Concrete paid-handicap witness built directly from
`Unification.Signalling.Classical.witnessPaid`, with ornate investment equal to the high
type's on-path cost `1/2`. -/
def paidWitness : HandicapSpenceModel where
  game := witnessPaid
  differential := witnessPaid_differential
  ornateDisplay := ((witnessPaid.cost .high .ornate : ℚ) : ℝ)
  ornateDisplay_pos := by
    have h : witnessPaid.cost .high .ornate = (1 : ℚ) / 2 := witnessPaid_high_pays.2
    rw [h]
    norm_num

/-- Separating equilibrium guarantee inherited from `Unification.Signalling.Classical`. -/
theorem equilibrium_separates (H : HandicapSpenceModel) :
    H.game.StrictIC SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ∧
      SpenceGrafen.Separating SpenceGrafen.separatingSend ∧
        ∀ t, SpenceGrafen.separatingBelief (SpenceGrafen.separatingSend t) = t :=
  SpenceGrafen.separating_of_differential H.game H.differential

/-- Differential marginal cost (single crossing) inherited from `Classical`. -/
theorem single_crossing (H : HandicapSpenceModel) :
    H.game.cost .high .ornate - H.game.cost .high .quiet <
      H.game.cost .low .ornate - H.game.cost .low .quiet :=
  SpenceGrafen.differential_single_crossing H.game H.differential

/-- Under the Spence–Grafen handicap, display investment rises strictly with quality at
every fixed `N`. -/
theorem displayInvestment_varies_with_quality (H : HandicapSpenceModel) (N : ℝ) :
    H.displayInvestment .low N < H.displayInvestment .high N := by
  simp [displayInvestment, SpenceGrafen.separatingSend, H.ornateDisplay_pos]

/-- **DEFINITION** (`differentiableAt_const`): because the static Spence–Grafen embedding
`displayInvestment` discards `N`, it is constant — hence differentiable — in `N`. This is an
artifact of embedding a static two-type game, not a prediction of handicap theory. -/
theorem displayInvestment_no_kink (H : HandicapSpenceModel) (q : SenderType) (C : ℝ) :
    DifferentiableAt ℝ (H.displayInvestment q) C := by
  unfold displayInvestment
  exact differentiableAt_const _

end HandicapSpenceModel

/-- **ILLUSTRATION:** Stipulated quadratic differential-cost payoff
`(b₀ + b₁ * N) * I - (1/2) * mc q * I^2` with `0 < mc .high < mc .low`, `b₀ > 0`, and `b₁ ≥ 0`
(not a formalisation of Grafen 1990 or of handicap theory in general). Maximising this payoff
yields optimal investment `(b₀ + b₁ * N) / mc q`, which rises strictly with quality at every
fixed `N ≥ 0` and is differentiable in `N`. -/
structure ContinuousHandicap where
  mc : SenderType → ℝ
  mc_high_pos : 0 < mc .high
  mc_differential : mc .high < mc .low
  benefitBase : ℝ
  benefitSlope : ℝ
  benefitBase_pos : 0 < benefitBase
  benefitSlope_nonneg : 0 ≤ benefitSlope

namespace ContinuousHandicap

theorem mc_low_pos (H : ContinuousHandicap) : 0 < H.mc .low :=
  lt_trans H.mc_high_pos H.mc_differential

theorem mc_pos (H : ContinuousHandicap) (q : SenderType) : 0 < H.mc q := by
  cases q with
  | low => exact H.mc_low_pos
  | high => exact H.mc_high_pos

/-- Net payoff of choosing display investment `I` for quality `q` at upstream demand `N`. -/
noncomputable def payoff (H : ContinuousHandicap) (q : SenderType) (N I : ℝ) : ℝ :=
  (H.benefitBase + H.benefitSlope * N) * I - (1 / 2) * H.mc q * I ^ 2

/-- Optimal display investment under quadratic differential marginal cost. -/
noncomputable def displayInvestment (H : ContinuousHandicap) (q : SenderType) (N : ℝ) : ℝ :=
  (H.benefitBase + H.benefitSlope * N) / H.mc q

/-- `displayInvestment H q N` is the unique global maximizer of `payoff H q N`. -/
theorem displayInvestment_maximizes (H : ContinuousHandicap) (q : SenderType) (N I : ℝ) :
    H.payoff q N I ≤ H.payoff q N (H.displayInvestment q N) := by
  unfold payoff displayInvestment
  have hmc : 0 < H.mc q := H.mc_pos q
  have hmc_ne : H.mc q ≠ 0 := ne_of_gt hmc
  have hdiff :
      ((H.benefitBase + H.benefitSlope * N) * ((H.benefitBase + H.benefitSlope * N) / H.mc q) -
        1 / 2 * H.mc q * ((H.benefitBase + H.benefitSlope * N) / H.mc q) ^ 2) -
      ((H.benefitBase + H.benefitSlope * N) * I - 1 / 2 * H.mc q * I ^ 2) =
      (1 / 2) * H.mc q * (I - (H.benefitBase + H.benefitSlope * N) / H.mc q) ^ 2 := by
    field_simp [hmc_ne]
    ring
  have hsq : 0 ≤ (1 / 2) * H.mc q * (I - (H.benefitBase + H.benefitSlope * N) / H.mc q) ^ 2 := by
    positivity
  linarith

/-- At every fixed `N ≥ 0`, higher quality invests strictly more because its marginal
display cost is strictly lower. -/
theorem displayInvestment_varies_with_quality (H : ContinuousHandicap) {N : ℝ} (hN : 0 ≤ N) :
    H.displayInvestment .low N < H.displayInvestment .high N := by
  unfold displayInvestment
  have hben : 0 < H.benefitBase + H.benefitSlope * N := by
    nlinarith [H.benefitBase_pos, H.benefitSlope_nonneg]
  exact div_lt_div_of_pos_left hben H.mc_high_pos H.mc_differential

/-- At every `C`, optimal investment under the stipulated quadratic payoff is differentiable
with constant slope `benefitSlope / mc q` (no kink at `N = C`). -/
theorem displayInvestment_hasDerivAt (H : ContinuousHandicap) (q : SenderType) (C : ℝ) :
    HasDerivAt (H.displayInvestment q) (H.benefitSlope / H.mc q) C := by
  unfold displayInvestment
  have hlin : HasDerivAt (fun N : ℝ => H.benefitSlope * N) H.benefitSlope C := by
    simpa using (hasDerivAt_id C).const_mul H.benefitSlope
  have h1 : HasDerivAt (fun N : ℝ => H.benefitBase + H.benefitSlope * N) H.benefitSlope C :=
    hlin.const_add H.benefitBase
  exact h1.div_const (H.mc q)

theorem displayInvestment_no_kink (H : ContinuousHandicap) (q : SenderType) (C : ℝ) :
    DifferentiableAt ℝ (H.displayInvestment q) C :=
  (H.displayInvestment_hasDerivAt q C).differentiableAt

end ContinuousHandicap

/-- **Distinguishing signature (bandwidth saturation vs. classical Spence–Grafen handicap):**
1. Under `SaturationSignaller`, display investment is independent of quality at every fixed `N`
   (by definition, `SaturationSignaller.displayInvestment_indep_quality`) and is
   non-differentiable at `N = S.totalCap` (`SaturationSignaller.displayInvestment_kink`; for
   the slopes `0` below `C` and `1` above `C`, see
   `SaturationSignaller.displayInvestment_threshold_linear`).
2. Under `HandicapSpenceModel`, the classical separating equilibrium predicts strict quality
   separation at fixed `N` (`HandicapSpenceModel.displayInvestment_varies_with_quality`).
   Classical handicap models make no prediction of smoothness in an exogenous demand `N`. -/
theorem saturation_vs_handicap_signature {m : ℕ} (S : SaturationSignaller m)
    (H : HandicapSpenceModel) :
    ((∀ N, S.displayInvestment .low N = S.displayInvestment .high N) ∧
      ∀ q, ¬ DifferentiableAt ℝ (S.displayInvestment q) S.totalCap) ∧
    (∀ N, H.displayInvestment .low N < H.displayInvestment .high N) :=
  ⟨⟨S.displayInvestment_indep_quality, S.displayInvestment_kink⟩,
   H.displayInvestment_varies_with_quality⟩

/-- **Model contrast (bandwidth saturation vs. stipulated quadratic payoff `ContinuousHandicap`):**
for the specific quadratic payoff `(b₀ + b₁ * N) * I - (1/2) * mc q * I^2` (**ILLUSTRATION**,
not a general claim about handicap theory), optimal investment rises strictly with quality at
every fixed `N ≥ 0` and is differentiable at `N = S.totalCap`, whereas `SaturationSignaller`
is quality-independent by definition and non-differentiable at `N = S.totalCap` (with slopes
`0` below `C` and `1` above `C` by `SaturationSignaller.displayInvestment_threshold_linear`). -/
theorem saturation_vs_continuousHandicap_signature {m : ℕ} (S : SaturationSignaller m)
    (H : ContinuousHandicap) :
    ((∀ N, S.displayInvestment .low N = S.displayInvestment .high N) ∧
      ∀ q, ¬ DifferentiableAt ℝ (S.displayInvestment q) S.totalCap) ∧
    ((∀ N, 0 ≤ N → H.displayInvestment .low N < H.displayInvestment .high N) ∧
      ∀ q, DifferentiableAt ℝ (H.displayInvestment q) S.totalCap) :=
  ⟨⟨S.displayInvestment_indep_quality, S.displayInvestment_kink⟩,
   ⟨fun _ hN => H.displayInvestment_varies_with_quality hN,
    fun q => H.displayInvestment_no_kink q S.totalCap⟩⟩

/-- **Quality-axis disjointness:** no display-investment schedule `I : SenderType → ℝ → ℝ` can
be simultaneously quality-independent (`I .low N = I .high N`) and strictly quality-separating
(`I .low N < I .high N`) at a given demand `N`. -/
theorem quality_indep_disjoint_separating (I : SenderType → ℝ → ℝ) (N : ℝ)
    (hIndep : I .low N = I .high N)
    (hSep : I .low N < I .high N) : False :=
  ne_of_lt hSep hIndep

/-- **Kink-axis disjointness:** no univariate display schedule `f : ℝ → ℝ` can be
simultaneously non-differentiable and differentiable at `C`. This uses only differentiability
at `C` (not quality hypotheses) and contrasts a kinked schedule against a differentiable
schedule such as the stipulated quadratic payoff `ContinuousHandicap`. -/
theorem kink_disjoint_differentiable (f : ℝ → ℝ) (C : ℝ)
    (hKink : ¬ DifferentiableAt ℝ f C)
    (hDiff : DifferentiableAt ℝ f C) : False :=
  hKink hDiff

end Unification.Saturation

#print axioms Unification.Saturation.ChannelLoad.totalCap_nonneg
#print axioms Unification.Saturation.ChannelLoad.boundedSum_nonneg
#print axioms Unification.Saturation.ChannelLoad.overflow_nonneg
#print axioms Unification.Saturation.ChannelLoad.boundedSum_add_overflow
#print axioms Unification.Saturation.ChannelLoad.boundedSum_le_totalCap
#print axioms Unification.Saturation.ChannelLoad.overflow_le_total
#print axioms Unification.Saturation.ChannelLoad.total_nonneg
#print axioms Unification.Saturation.ChannelLoad.overflow_ge_sub_totalCap
#print axioms Unification.Saturation.ChannelLoad.overflow_ge_forcedLoad
#print axioms Unification.Saturation.ChannelLoad.overflow_pos_of_gt_totalCap
#print axioms Unification.Saturation.ChannelLoad.overflow_share_ge
#print axioms Unification.Saturation.ChannelLoad.overflow_share_le_one
#print axioms Unification.Saturation.ChannelLoad.overflow_eq_sub_totalCap_iff
#print axioms Unification.Saturation.tendsto_shareLowerBound_one
#print axioms Unification.Saturation.tendsto_overflow_share_one
#print axioms Unification.Saturation.exists_attaining_forcedLoad
#print axioms Unification.Saturation.forcedLoad_eq_zero_of_le
#print axioms Unification.Saturation.forcedLoad_eq_sub_of_ge
#print axioms Unification.Saturation.forcedLoad_slope_above
#print axioms Unification.Saturation.forcedLoad_hasDerivAt_lt
#print axioms Unification.Saturation.forcedLoad_hasDerivAt_gt
#print axioms Unification.Saturation.forcedLoad_not_differentiableAt
#print axioms Unification.Saturation.ProportionalObserver.canonical_explains
#print axioms Unification.Saturation.ProportionalObserver.inferred_ratio_eq_load_ratio
#print axioms Unification.Saturation.inferred_value_ratio_ge
#print axioms Unification.Saturation.tendsto_inferred_ratio_bound_atTop
#print axioms Unification.Saturation.equalTrueValues_consistent_with_any_load
#print axioms Unification.Saturation.seems_irrational
#print axioms Unification.Saturation.IdealBoseGas3D.Tc_pos
#print axioms Unification.Saturation.IdealBoseGas3D.ratio_nonneg
#print axioms Unification.Saturation.IdealBoseGas3D.ratio_lt_one
#print axioms Unification.Saturation.IdealBoseGas3D.criticalNumber_nonneg
#print axioms Unification.Saturation.IdealBoseGas3D.criticalNumber_lt_N
#print axioms Unification.Saturation.IdealBoseGas3D.toChannelLoad_totalCap
#print axioms Unification.Saturation.IdealBoseGas3D.toChannelLoad_overflow
#print axioms Unification.Saturation.IdealBoseGas3D.bose_ground_occupancy_ge
#print axioms Unification.Saturation.IdealBoseGas3D.bose_condensate_pos
#print axioms Unification.Saturation.IdealBoseGas3D.bose_condensate_fraction_ge
#print axioms Unification.Saturation.IdealBoseGas3D.bose_condensate_eq_iff_excited_saturated
#print axioms Unification.Saturation.tendsto_bose_fraction_bound_one
#print axioms Unification.Saturation.SaturationSignaller.totalCap_nonneg
#print axioms Unification.Saturation.SaturationSignaller.displayInvestment_is_exact_floor
#print axioms Unification.Saturation.SaturationSignaller.displayInvestment_threshold_linear
#print axioms Unification.Saturation.SaturationSignaller.displayInvestment_kink
#print axioms Unification.Saturation.SaturationSignaller.displayInvestment_indep_quality
#print axioms Unification.Saturation.HandicapSpenceModel.equilibrium_separates
#print axioms Unification.Saturation.HandicapSpenceModel.single_crossing
#print axioms Unification.Saturation.HandicapSpenceModel.displayInvestment_varies_with_quality
#print axioms Unification.Saturation.HandicapSpenceModel.displayInvestment_no_kink
#print axioms Unification.Saturation.ContinuousHandicap.mc_low_pos
#print axioms Unification.Saturation.ContinuousHandicap.mc_pos
#print axioms Unification.Saturation.ContinuousHandicap.displayInvestment_maximizes
#print axioms Unification.Saturation.ContinuousHandicap.displayInvestment_varies_with_quality
#print axioms Unification.Saturation.ContinuousHandicap.displayInvestment_hasDerivAt
#print axioms Unification.Saturation.ContinuousHandicap.displayInvestment_no_kink
#print axioms Unification.Saturation.saturation_vs_handicap_signature
#print axioms Unification.Saturation.saturation_vs_continuousHandicap_signature
#print axioms Unification.Saturation.quality_indep_disjoint_separating
#print axioms Unification.Saturation.kink_disjoint_differentiable
