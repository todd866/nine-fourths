import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Antichain
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.CertaintyFront
import Unification.Turbulence

/-!
# Packing versus unfolding: three spatial arms against one time arm

## THESIS

The whole is infinite-dimensional. Packed into three spatial dimensions, it concentrates and
becomes locatable and lawful. Unfolded along a single time dimension, it does not concentrate, so
what happens next stays open.

The asymmetry is three spatial arms against one time arm. The proposed mechanism is
concentration of measure. Flat systems (diffusion, pairwise coupling) pin down time as well;
high-dimensional ones do not.

This header is a thesis, not a theorem. Nothing in this module shows that a physical whole, a
tissue or an agent meets the premises of any statement below, and nothing here confirms the
thesis. The mathematics is about finite partial orders, real powers, exponential growth and
independent bounded random variables.

## Status of each claim

- **PROVED** `Unification.SpaceTimeSplit.card_le_height_mul_width` (Mirsky): a finite partial
  order has at most `height * width` elements, partitioned by level into antichains.
- **PROVED** `Unification.SpaceTimeSplit.variance_armMean_eq`: the mean of `n` independent
  real variables of variance `σ²` has variance `σ² / n` (Mathlib
  `ProbabilityTheory.IndepFun.variance_sum`), so its fluctuation falls as `n^(-1/2)`
  (`Unification.SpaceTimeSplit.sqrt_variance_armMean`).
- **PROVED** `Unification.SpaceTimeSplit.fluct_ratio_k41` and
  `Unification.SpaceTimeSplit.fluct_ratio_k41_arms`: the exponent arithmetic giving the
  fluctuation ratio `Re^(7/8)` of the time arm against the space slice.
- **BRIDGE** (effective dimension): reading a physical arm as `d` *independent* cells, with
  `d = Re^(1/2)` on the time arm and `d = Re^(9/4)` on the space slice. Correlations lower the
  counts; the independence is assumed there, not proved.
- **PROVED** the dynamic-exponent statements:
  `Unification.SpaceTimeSplit.rpow_gt_base_iff` (`(η / L)^z > η / L ↔ z < 1`), and the arm
  exponents `Re^(9/4 + (3/4) • z)` for `z = 2/3`, `z = 1` and `z = 2`. The exponent `z` of a
  system is an input.
- **NAMED PREMISE** (exponential error growth): three-body errors grow as `δ • exp (Λ • t)`
  with `Λ > 0`. The precision law `Unification.SpaceTimeSplit.keeps_error_iff` derived from
  it is **PROVED**; non-integrability is not.
- **PROVED** `Unification.SpaceTimeSplit.hoeffding_armMean`, the single-coordinate bound
  `Unification.SpaceTimeSplit.coordinate_deviation_le`, and the fair-coin witness
  `Unification.SpaceTimeSplit.coins_character_eventually_below_thread`.
- **THESIS** the reading of the last section as "who someone is" against "what they do next".

## Vocabulary

Thermal fluctuations are never called anything else. No regularity question is posed.
-/

namespace Unification.SpaceTimeSplit

open MeasureTheory ProbabilityTheory
open Unification.Turbulence Unification.CertaintyFront

/-! ## Section 1: Packing versus unfolding (Mirsky) -/

section Mirsky

open scoped Classical

variable {α : Type*} [PartialOrder α]

/-- The chains of a finite partial order `s`, each a finite subset of `s`. -/
noncomputable def chainSet (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter fun c => IsChain (· ≤ ·) (c : Set α)

/-- The antichains of a finite partial order `s`, each a finite subset of `s`. -/
noncomputable def antichainSet (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter fun a => IsAntichain (· ≤ ·) (a : Set α)

/-- **DEFINITION** (height). The length of the longest chain in `s`. -/
noncomputable def height (s : Finset α) : ℕ :=
  (chainSet s).sup (·.card)

/-- **DEFINITION** (width). The size of the largest antichain in `s`. -/
noncomputable def width (s : Finset α) : ℕ :=
  (antichainSet s).sup (·.card)

/-- The chains of `s` that end at `x`: `x` is their greatest element. -/
noncomputable def chainsEndingAt (s : Finset α) (x : α) : Finset (Finset α) :=
  (chainSet s).filter fun c => x ∈ c ∧ ∀ z ∈ c, z ≤ x

/-- **DEFINITION** (level). The length of the longest chain in `s` that ends at `x`. -/
noncomputable def level (s : Finset α) (x : α) : ℕ :=
  (chainsEndingAt s x).sup (·.card)

/-- **DEFINITION** (level set). The elements of `s` whose longest ending chain has length `k`. -/
noncomputable def levelSet (s : Finset α) (k : ℕ) : Finset α :=
  s.filter (fun x => level s x = k)

theorem mem_chainSet_iff {s : Finset α} {c : Finset α} :
    c ∈ chainSet s ↔ c ⊆ s ∧ IsChain (· ≤ ·) (c : Set α) := by
  classical
  simp [chainSet, Finset.mem_filter, Finset.mem_powerset]

theorem mem_chainsEndingAt_iff {s : Finset α} {x : α} {c : Finset α} :
    c ∈ chainsEndingAt s x ↔
      c ⊆ s ∧ IsChain (· ≤ ·) (c : Set α) ∧ x ∈ c ∧ ∀ z ∈ c, z ≤ x := by
  classical
  simp only [chainsEndingAt, Finset.mem_filter, mem_chainSet_iff, and_assoc]

theorem mem_antichainSet_iff {s : Finset α} {a : Finset α} :
    a ∈ antichainSet s ↔ a ⊆ s ∧ IsAntichain (· ≤ ·) (a : Set α) := by
  classical
  simp [antichainSet, Finset.mem_filter, Finset.mem_powerset]

theorem mem_levelSet_iff {s : Finset α} {k : ℕ} {x : α} :
    x ∈ levelSet s k ↔ x ∈ s ∧ level s x = k := by
  classical
  simp [levelSet]

/-- Every element carries a chain of length one ending at it. -/
theorem one_le_level_of_mem {s : Finset α} {x : α} (hx : x ∈ s) : 1 ≤ level s x := by
  classical
  have hmem : ({x} : Finset α) ∈ chainsEndingAt s x := by
    rw [mem_chainsEndingAt_iff]
    exact ⟨by simpa using hx, by simp, by simp, by simp⟩
  have hle := Finset.le_sup (f := fun c => c.card) hmem
  exact_mod_cast hle

/-- A chain ending at `x` is a chain, so it is no longer than the longest chain. -/
theorem level_le_height (s : Finset α) (x : α) : level s x ≤ height s :=
  Finset.sup_mono (Finset.filter_subset _ _)

/-- Levels strictly increase along a strict comparison. -/
theorem level_lt_level_of_le {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hne : x ≠ y) (hxy : x ≤ y) : level s x < level s y := by
  classical
  have hsing : ({x} : Finset α) ∈ chainsEndingAt s x := by
    rw [mem_chainsEndingAt_iff]
    exact ⟨by simpa using hx, by simp, by simp, by simp⟩
  have hne' : (chainsEndingAt s x).Nonempty := ⟨{x}, hsing⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun c => c.card) hne'
  obtain ⟨hcs, hchain, hxc, htop⟩ := mem_chainsEndingAt_iff.mp hc
  -- `y` is not on a chain that ends at `x`, since `x ≠ y`
  have hyc : y ∉ c := fun hmem => hne (le_antisymm hxy (htop y hmem))
  have hx_eq : level s x = c.card :=
    le_antisymm (Finset.sup_le fun d hd => hmax d hd) (Finset.le_sup hc)
  -- adding `y` to that chain gives a longer chain ending at `y`
  have hchain' : IsChain (· ≤ ·) ((c ∪ {y} : Finset α) : Set α) := by
    intro a ha b hb hab
    simp only [Finset.coe_union, Set.mem_union, Finset.coe_singleton, Set.mem_singleton_iff,
      Finset.mem_coe] at ha hb
    rcases ha with ha | rfl
    · rcases hb with hb | rfl
      · exact hchain ha hb hab
      · exact Or.inl ((htop a ha).trans hxy)
    · rcases hb with hb | rfl
      · exact Or.inr ((htop b hb).trans hxy)
      · exact absurd rfl hab
  have hmem : c ∪ {y} ∈ chainsEndingAt s y := by
    rw [mem_chainsEndingAt_iff]
    refine ⟨Finset.union_subset hcs (Finset.singleton_subset_iff.mpr hy), hchain',
      Finset.mem_union_right _ (Finset.mem_singleton_self y), ?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (htop z hz).trans hxy
    · rw [Finset.mem_singleton.mp hz]
  have hcard : (c ∪ {y}).card = c.card + 1 := by
    rw [Finset.card_union_of_disjoint]
    · simp
    · simp [hyc]
  have hle : (c ∪ {y}).card ≤ (chainsEndingAt s y).sup fun d => d.card :=
    Finset.le_sup hmem
  rw [hcard, ← hx_eq] at hle
  exact Nat.lt_of_succ_le hle

/-- Each level set is an antichain: two of its elements are never comparable. -/
theorem isAntichain_levelSet (s : Finset α) (k : ℕ) :
    IsAntichain (· ≤ ·) (levelSet s k : Set α) := by
  classical
  intro x hx y hy hxy hle
  rw [Finset.mem_coe, mem_levelSet_iff] at hx hy
  have := level_lt_level_of_le hx.1 hy.1 hxy hle
  omega

/-- A level set is an antichain, so it has at most `width s` elements. -/
theorem card_levelSet_le_width (s : Finset α) (k : ℕ) : (levelSet s k).card ≤ width s := by
  classical
  have hmem : levelSet s k ∈ antichainSet s := by
    rw [mem_antichainSet_iff]
    exact ⟨Finset.filter_subset _ _, isAntichain_levelSet s k⟩
  exact Finset.le_sup hmem

/-- **PROVED** (Mirsky, partition form). A finite partial order has at most
`height * width` elements: the height is the longest chain and the width the largest antichain.

Width is what space registers in parallel; height is what time must unroll. -/
theorem card_le_height_mul_width (s : Finset α) : s.card ≤ height s * width s := by
  classical
  -- every level of an element of `s` is one of `1, …, height s`
  have hlevel : ∀ x ∈ s, level s x ∈ (Finset.range (height s + 1)).erase 0 := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨fun h => by omega (one_le_level_of_mem hx), Nat.lt_succ_of_le (level_le_height s x)⟩
  rw [Finset.card_eq_sum_card_fiberwise hlevel]
  calc ∑ b ∈ (Finset.range (height s + 1)).erase 0,
        (Finset.filter (fun a => level s a = b) s).card
      ≤ ∑ _b ∈ (Finset.range (height s + 1)).erase 0, width s :=
        Finset.sum_le_sum fun b _ => card_levelSet_le_width s b
    _ = height s * width s := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (by simp), Finset.card_range,
          Nat.add_sub_cancel]

/-- **PROVED** (Mirsky, finite-type form). A finite partially ordered type has at most
`height * width` elements. -/
theorem fintype_card_le_height_mul_width (α : Type*) [PartialOrder α]
    [Fintype α] : Fintype.card α ≤ height (Finset.univ : Finset α) * width (Finset.univ : Finset α) :=
  card_le_height_mul_width _

end Mirsky

/-! ## Section 2: Concentration (the one-arm versus three-arm gap) -/

section Concentration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **DEFINITION** (arm mean). The average of `n` real readings along an arm. -/
noncomputable def armMean {n : ℕ} (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => (∑ i, X i ω) / (n : ℝ)

/-- **DEFINITION** (fluctuation scale). The relative fluctuation `d ^ (-1/2)` of an average
whose effective dimension is `d`. -/
noncomputable def fluct (d : ℝ) : ℝ := d ^ (-(1 / 2 : ℝ))

omit [IsProbabilityMeasure μ] in
/-- **PROVED** (concentration). The mean of `n` independent real variables, each of variance
`σ²`, has variance `σ² / n`. Built on Mathlib `ProbabilityTheory.IndepFun.variance_sum`. -/
theorem variance_armMean_eq {n : ℕ} {σ : ℝ} {X : Fin n → Ω → ℝ}
    (hLp : ∀ i, MemLp (X i) 2 μ) (hvar : ∀ i, variance (X i) μ = σ ^ 2)
    (hIndep : iIndepFun X μ) : variance (armMean X) μ = σ ^ 2 / n := by
  have hfun : armMean X = (n : ℝ)⁻¹ • ∑ i, X i := by
    funext ω
    simp [armMean, Finset.sum_apply, div_eq_mul_inv, mul_comm]
  have hsum : variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => hLp i)
      (fun i _ j _ hij => hIndep.indepFun hij)
  have hsumvar : ∑ i, variance (X i) μ = (n : ℝ) * σ ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => hvar i), Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
  rw [hfun, variance_smul, hsum, hsumvar]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp

omit [IsProbabilityMeasure μ] in
/-- **PROVED** (fluctuation form of the concentration law). The standard deviation of the arm
mean of `n` independent readings of variance `σ²` is `|σ| • n ^ (-1/2)`: the fluctuation falls
as the inverse square root of the number of independent readings. -/
theorem sqrt_variance_armMean {n : ℕ} {σ : ℝ} {X : Fin n → Ω → ℝ}
    (hLp : ∀ i, MemLp (X i) 2 μ) (hvar : ∀ i, variance (X i) μ = σ ^ 2)
    (hIndep : iIndepFun X μ) :
    Real.sqrt (variance (armMean X) μ) = |σ| * fluct (n : ℝ) := by
  have hvar' := variance_armMean_eq hLp hvar hIndep
  have hfluct : fluct (n : ℝ) ^ 2 = (n : ℝ)⁻¹ := by
    by_cases hn : n = 0
    · simp [hn, fluct]
    · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [fluct, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      have he : (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = (-1 : ℝ) := by push_cast; ring
      rw [he, Real.rpow_neg_one]
  have hsq : variance (armMean X) μ = σ ^ 2 * fluct (n : ℝ) ^ 2 := by
    rw [hvar', div_eq_mul_inv, ← hfluct]
  rw [hsq, Real.sqrt_mul (sq_nonneg σ),
    Real.sqrt_sq (show 0 ≤ fluct (n : ℝ) from Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.sqrt_sq_eq_abs σ]

/-- **PROVED** (exponent arithmetic). The ratio of the fluctuations of two arms with exponents
`dTime` and `dSpace` is `Re ^ ((dSpace - dTime) / 2)`. -/
theorem fluct_ratio {Re : ℝ} (hRe : 0 < Re) (dTime dSpace : ℝ) :
    fluct (Re ^ dTime) / fluct (Re ^ dSpace) = Re ^ ((dSpace - dTime) / 2) := by
  have h1 : Re ^ (dTime * (-(1 / 2 : ℝ))) = fluct (Re ^ dTime) :=
    (Real.rpow_mul hRe.le _ _).trans (by rw [fluct])
  have h2 : Re ^ (dSpace * (-(1 / 2 : ℝ))) = fluct (Re ^ dSpace) :=
    (Real.rpow_mul hRe.le _ _).trans (by rw [fluct])
  have h3 : (Re ^ (dSpace * (-(1 / 2 : ℝ))))⁻¹ = Re ^ (-(dSpace * (-(1 / 2 : ℝ)))) :=
    (Real.rpow_neg hRe.le _).symm
  rw [← h1, ← h2, div_eq_mul_inv, h3, ← Real.rpow_add hRe]
  congr 1
  ring

/-- **BRIDGE** (effective dimension). The step from the proved variance law to a physical arm:
an arm whose independent readings number `d` fluctuates as `fluct d`. Applied to K41 the time
arm is read as `d = Re^(1/2)` and the space slice as `d = Re^(9/4)`, which is where the
independence is assumed, not proved: correlations lower the counts.

**PROVED** as arithmetic: the ratio of the two fluctuations is `Re^(7/8)`. -/
theorem fluct_ratio_k41 {Re : ℝ} (hRe : 0 < Re) :
    fluct (Re ^ ((1 / 2 : ℝ))) / fluct (Re ^ ((9 / 4 : ℝ))) = Re ^ ((7 / 8 : ℝ)) := by
  rw [fluct_ratio hRe]
  norm_num

end Concentration

/-! ## Section 3: Dynamic exponent -/

section DynamicExponent

/-- **PROVED** (dynamic exponent). For a base strictly between `0` and `1`, the relative timing
uncertainty `x ^ z` exceeds the relative spatial uncertainty `x` exactly when `z < 1`.
Holds for every real `z`; the physical exponents are positive. -/
theorem rpow_gt_base_iff {x z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : x < x ^ z ↔ z < 1 := by
  have h : (x < x ^ z) ↔ (x ^ (1 : ℝ) < x ^ z) := by rw [Real.rpow_one]
  rw [h]
  exact Real.rpow_lt_rpow_left_iff_of_base_lt_one hx0 hx1

/-- **PROVED**. A positive base other than `1` gives an injective exponent map. -/
theorem rpow_left_injective {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    Function.Injective (fun y : ℝ => x ^ y) := by
  intro y z h
  have hlog : Real.log x ≠ 0 := by
    intro hl
    apply hx1
    have h := (Real.exp_log hx0).symm
    rw [hl, Real.exp_zero] at h
    exact h
  apply mul_right_cancel₀ hlog
  have h' := congrArg Real.log h
  rwa [Real.log_rpow hx0, Real.log_rpow hx0] at h'

/-- **PROVED**. A positive base other than `1` returns to itself under one exponent only:
`x ^ z = x ↔ z = 1`. -/
theorem rpow_eq_base_iff {x z : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) : x ^ z = x ↔ z = 1 := by
  have h1 : x ^ (1 : ℝ) = x := Real.rpow_one x
  constructor
  · intro h
    refine (rpow_left_injective hx0 hx1).eq_iff.mp ?_
    rw [h1]
    exact h
  · rintro rfl
    exact Real.rpow_one x

/-- **DEFINITION** (time arm). The number of cells along the time arm when the relative time
uncertainty is `(η / L) ^ z`: `(L / η) ^ z`. -/
noncomputable def timeArm (k : KolmogorovScaling) (z : ℝ) : ℝ := (k.L / k.η) ^ z

/-- **DEFINITION** (arms). The cells of the space slice, `Re^(9/4)`, times the cells of the
time arm. -/
noncomputable def arms (k : KolmogorovScaling) (z : ℝ) : ℝ := k.recordCells * timeArm k z

theorem eta_div_L_pos (k : KolmogorovScaling) : 0 < k.η / k.L :=
  div_pos k.hη k.hL

/-- The relative spatial uncertainty `η / L` is `Re^(-3/4)`. -/
theorem eta_div_L_eq (k : KolmogorovScaling) : k.η / k.L = k.Re ^ (-(3 / 4 : ℝ)) := by
  rw [← inv_div, k.k41_scale, Real.rpow_neg k.hRe.le]

/-- The time arm holds `Re^((3/4) • z)` cells. -/
theorem timeArm_eq (k : KolmogorovScaling) (z : ℝ) :
    timeArm k z = k.Re ^ ((3 / 4 : ℝ) * z) := by
  rw [timeArm, k.k41_scale, Real.rpow_mul k.hRe.le]

/-- **PROVED** (arm exponent). The two arms together hold `Re^(9/4 + (3/4) • z)` cells. -/
theorem arms_eq (k : KolmogorovScaling) (z : ℝ) :
    arms k z = k.Re ^ ((9 / 4 : ℝ) + (3 / 4 : ℝ) * z) := by
  rw [arms, k.recordCells_eq_rpow, timeArm_eq, ← Real.rpow_add k.hRe]

/-- **PROVED** (K41, `z = 2/3`). The time arm is `Re^(1/2)`. -/
theorem timeArm_k41 (k : KolmogorovScaling) : timeArm k ((2 / 3 : ℝ)) = k.Re ^ ((1 / 2 : ℝ)) := by
  rw [timeArm_eq]
  norm_num

/-- **PROVED** (K41, `z = 2/3`). The arms hold `Re^(11/4)` cells: three spatial arms of
exponent `3/4` each against one time arm of exponent `1/2`. -/
theorem arms_k41 (k : KolmogorovScaling) :
    arms k ((2 / 3 : ℝ)) = k.Re ^ ((11 / 4 : ℝ)) := by
  rw [arms_eq]
  norm_num

/-- **PROVED** (diffusion, `z = 2`). A diffusive whole gives its time arm exponent `3/2` and
its arms `Re^(15/4)`, above the `Re^3` of the sweeping frame: the flat case, where time is
over-constrained. -/
theorem arms_diffusion (k : KolmogorovScaling) :
    arms k ((2 : ℝ)) = k.Re ^ ((15 / 4 : ℝ)) := by
  rw [arms_eq]
  norm_num

/-- **PROVED** (fixed-probe sweeping frame, `z = 1`). A frame that sweeps a fixed probe with
the flow has effective exponent `1`, and the arms hold exactly `Re^3` cells: no gap. An external
clock imports spatial structure into the timeline. -/
theorem arms_sweeping (k : KolmogorovScaling) :
    arms k ((1 : ℝ)) = k.Re ^ ((3 : ℝ)) := by
  rw [arms_eq]
  norm_num

/-- **PROVED** (the gap is the exponent). The total arm exponent equals `3` exactly when
`z = 1`; it is below `3` exactly when `z < 1`. -/
theorem armExponent_eq_three_iff (z : ℝ) :
    (9 / 4 : ℝ) + (3 / 4 : ℝ) * z = 3 ↔ z = 1 := by
  constructor <;> intro h <;> linarith

theorem armExponent_lt_three_iff (z : ℝ) :
    (9 / 4 : ℝ) + (3 / 4 : ℝ) * z < 3 ↔ z < 1 := by
  constructor <;> intro h <;> linarith

/-- **PROVED** (`Re ≠ 1`). The arms equal the sweeping frame's for one exponent only: `z = 1`. -/
theorem arms_eq_sweeping_iff (k : KolmogorovScaling) (hRe : k.Re ≠ 1) (z : ℝ) :
    arms k z = arms k 1 ↔ z = 1 := by
  rw [arms_eq, arms_eq, (rpow_left_injective k.hRe hRe).eq_iff]
  constructor <;> intro h <;> linarith

/-- **PROVED** (`Re > 1`). The arms are short of the sweeping frame exactly when `z < 1`. -/
theorem arms_lt_sweeping_iff (k : KolmogorovScaling) (hRe : 1 < k.Re) (z : ℝ) :
    arms k z < arms k 1 ↔ z < 1 := by
  rw [arms_eq, arms_eq, Real.rpow_lt_rpow_left_iff hRe]
  constructor <;> intro h <;> linarith

/-- **PROVED** (`Re < 1`). Below `Re = 1` the comparison turns over: the arms exceed the
sweeping frame exactly when `z < 1`. -/
theorem arms_gt_sweeping_iff (k : KolmogorovScaling) (hRe : k.Re < 1) (z : ℝ) :
    arms k 1 < arms k z ↔ z < 1 := by
  rw [arms_eq, arms_eq, Real.rpow_lt_rpow_left_iff_of_base_lt_one k.hRe hRe]
  constructor <;> intro h <;> linarith

/-- **PROVED** (time against space, `Re > 1`). The relative timing uncertainty `(η / L)^z`
exceeds the relative spatial uncertainty `η / L` exactly when `z < 1`. -/
theorem timing_gt_spatial_iff (k : KolmogorovScaling) (hRe : 1 < k.Re) (z : ℝ) :
    k.η / k.L < (k.η / k.L) ^ z ↔ z < 1 := by
  have hx0 : 0 < k.η / k.L := eta_div_L_pos k
  have hx1 : k.η / k.L < 1 := by
    rw [eta_div_L_eq]
    exact Real.rpow_lt_one_of_one_lt_of_neg hRe (by norm_num)
  exact rpow_gt_base_iff hx0 hx1

/-- **PROVED** (time against space, `Re ≠ 1`). Timing and spatial uncertainty agree for one
exponent only: `z = 1`. -/
theorem timing_eq_spatial_iff (k : KolmogorovScaling) (hRe : k.Re ≠ 1) (z : ℝ) :
    (k.η / k.L) ^ z = k.η / k.L ↔ z = 1 := by
  have hx1 : k.η / k.L ≠ 1 := by
    intro h
    have heta : k.η = k.L := (div_eq_one_iff_eq k.hL.ne').mp h
    have hpow : k.Re ^ ((3 / 4 : ℝ)) = 1 := by
      rw [← k.k41_scale, heta]
      exact div_self k.hL.ne'
    apply hRe
    calc k.Re = k.Re ^ ((3 / 4 : ℝ) * ((4 / 3 : ℝ))) := by
          rw [show ((3 / 4 : ℝ) * (4 / 3 : ℝ)) = 1 from by norm_num, Real.rpow_one]
      _ = (k.Re ^ ((3 / 4 : ℝ))) ^ ((4 / 3 : ℝ)) := Real.rpow_mul k.hRe.le _ _
      _ = 1 := by rw [hpow, Real.one_rpow]
  exact rpow_eq_base_iff (eta_div_L_pos k) hx1

/-- **PROVED** (K41, `z = 2/3`). The time-to-space uncertainty ratio is `Re^(1/4)`. -/
theorem timing_ratio_k41 (k : KolmogorovScaling) :
    (k.η / k.L) ^ ((2 / 3 : ℝ)) / (k.η / k.L) = k.Re ^ ((1 / 4 : ℝ)) := by
  rw [eta_div_L_eq, ← Real.rpow_mul k.hRe.le, ← Real.rpow_sub k.hRe]
  congr 1
  norm_num

/-- **PROVED** (fluctuation ratio of the arms). The time arm at exponent `z` fluctuates
`Re^(9/8 - (3/8) • z)` times more than the space slice. -/
theorem fluct_ratio_arms (k : KolmogorovScaling) (z : ℝ) :
    fluct (timeArm k z) / fluct k.recordCells = k.Re ^ ((9 / 8 : ℝ) - (3 / 8 : ℝ) * z) := by
  rw [timeArm_eq, k.recordCells_eq_rpow, fluct_ratio k.hRe]
  congr 1
  ring

/-- **BRIDGE** (effective dimension), with its **PROVED** arithmetic. Under K41 (`z = 2/3`)
the time arm counts `Re^(1/2)` cells and the space slice `Re^(9/4)`, so the time arm's
fluctuation exceeds the space slice's by the factor `Re^(7/8)`. Counting the cells as
independent readings is the bridge: correlations lower the counts. -/
theorem fluct_ratio_k41_arms (k : KolmogorovScaling) :
    fluct (timeArm k ((2 / 3 : ℝ))) / fluct k.recordCells = k.Re ^ ((7 / 8 : ℝ)) := by
  rw [fluct_ratio_arms]
  norm_num

end DynamicExponent

/-! ## Section 4: Three-body information demand

**NAMED PREMISE**: errors in a reconstruction grow as `δ • exp (Λ • t)` with `Λ > 0`.

**PROVED** from that premise: keeping the error at or below `ε` up to horizon `T` requires
`log (1/δ) ≥ log (1/ε) + Λ • T`, so the precision a record must carry grows linearly in the
horizon, while a three-body snapshot stays a fixed `18` numbers.

Background, not proved here: two bodies couple pairwise and are integrable, the flat case.
Three-way coupling is not (Poincaré; Bruns). Sundman's series for the three-body problem is
exact but unusably slow: the whole is determined, yet no finite record reaches it. This module
proves the precision law above and nothing about integrability. -/

section ThreeBody

/-- **NAMED PREMISE** (exponential error growth, `Λ > 0`). A reconstruction started with error
`δ` drifts as `δ • exp (Λ • t)`. This law is an input, not a result of this module. -/
noncomputable def errorGrowth (Λ δ : ℝ) (t : ℝ) : ℝ := δ * Real.exp (Λ * t)

/-- **DEFINITION** (required precision). The natural-log precision `log (1 / δ)` an initial
record needs to hold the error below `ε` up to horizon `T`. -/
noncomputable def requiredPrecision (ε : ℝ) (Λ T : ℝ) : ℝ := Real.log (1 / ε) + Λ * T

/-- **DEFINITION** (three-body snapshot). Three bodies, each with a position and a momentum of
three components: `3 • (3 + 3) = 18` numbers, whatever the horizon. This is a definition, not a
result. -/
def threeBodySnapshotCount : ℕ := 3 * (3 + 3)

/-- **DEFINITION** (three-body snapshot count): `3 • (3 + 3) = 18`. -/
theorem threeBodySnapshotCount_eq : threeBodySnapshotCount = 18 := rfl

/-- **PROVED** (precision law). Errors growing as `δ • exp (Λ • t)` stay at or below `ε` up to
horizon `T` exactly when `log (1/δ) ≥ log (1/ε) + Λ • T`. -/
theorem keeps_error_iff {Λ δ ε T : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ) (hε : 0 < ε) (hT : 0 ≤ T) :
    (∀ t ∈ Set.Icc 0 T, errorGrowth Λ δ t ≤ ε) ↔
      Real.log (1 / δ) ≥ requiredPrecision ε Λ T := by
  have hmono : (∀ t ∈ Set.Icc 0 T, errorGrowth Λ δ t ≤ ε) ↔ errorGrowth Λ δ T ≤ ε := by
    constructor
    · intro h
      exact h T (Set.mem_Icc.mpr ⟨hT, le_rfl⟩)
    · intro h t ht
      have hexp : Real.exp (Λ * t) ≤ Real.exp (Λ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hΛ))
      exact le_trans (mul_le_mul_of_nonneg_left hexp (le_of_lt hδ)) h
  rw [hmono]
  have hpos : 0 < δ * Real.exp (Λ * T) := mul_pos hδ (Real.exp_pos _)
  have key : errorGrowth Λ δ T ≤ ε ↔ Real.log δ + Λ * T ≤ Real.log ε := by
    unfold errorGrowth
    rw [← Real.log_le_log_iff hpos hε, Real.log_mul hδ.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [key]
  unfold requiredPrecision
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

/-- **PROVED** (not vacuous). For every horizon there is an initial error that keeps the error
at `ε` on the whole horizon: `δ = ε • exp (-Λ • T)`. -/
theorem errorGrowth_meets_horizon (Λ ε T : ℝ) (hΛ : 0 < Λ) (hε : 0 < ε) :
    ∀ t ∈ Set.Icc 0 T, errorGrowth Λ (ε * Real.exp (-(Λ * T))) t ≤ ε := by
  intro t ht
  have heq : errorGrowth Λ (ε * Real.exp (-(Λ * T))) t = ε * Real.exp (Λ * t - Λ * T) := by
    unfold errorGrowth
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hle : Λ * t - Λ * T ≤ (0 : ℝ) :=
    sub_nonpos.mpr (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hΛ))
  calc errorGrowth Λ (ε * Real.exp (-(Λ * T))) t = ε * Real.exp (Λ * t - Λ * T) := heq
    _ ≤ ε * Real.exp (0 : ℝ) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (le_of_lt hε)
    _ = ε := by simp

/-- **PROVED** (linear demand). From horizon `T₁` to horizon `T₂` the required precision grows
by `Λ • (T₂ - T₁)`: linearly in the horizon, while the snapshot stays at
`threeBodySnapshotCount` numbers. -/
theorem requiredPrecision_growth (ε Λ T₁ T₂ : ℝ) :
    requiredPrecision ε Λ T₂ - requiredPrecision ε Λ T₁ = Λ * (T₂ - T₁) := by
  unfold requiredPrecision
  ring

/-- **PROVED** (linear demand). With `Λ > 0` the required precision is strictly increasing in
the horizon. -/
theorem requiredPrecision_strictMono (ε : ℝ) (hΛ : 0 < Λ) :
    StrictMono (requiredPrecision ε Λ) := by
  intro T₁ T₂ h
  unfold requiredPrecision
  linarith [mul_lt_mul_of_pos_left h hΛ]

end ThreeBody

/-! ## Section 5: Who versus what next: stable character, open next step

Take `n` independent bounded couplings `X₁, …, Xₙ` in `[0, 1]`.

**PROVED**: their mean, the character, concentrates (`hoeffding_armMean`), while a single
coupling, the next step, has a deviation bound that does not depend on `n`
(`coordinate_deviation_le`), and that bound cannot be improved with `n`
(`coins_thread_deviation_eq_one`, `coins_character_eventually_below_thread`).

**THESIS**, a reading and not a theorem: more couplings make an identity more stable
(concentration); the single time-thread gets none of that; so who someone is becomes
predictable while what they do next stays open. Each extra coupling ties the one-dimensional
thread to more of the whole. -/

section Character

open Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The expectation of an arm mean is the mean of the expectations. -/
theorem integral_armMean {n : ℕ} {X : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (X i) μ) :
    μ[armMean X] = (∑ i, μ[X i]) / (n : ℝ) := by
  show (∫ ω, armMean X ω ∂μ) = _
  simp only [armMean]
  have hid : (∫ ω, (∑ i, X i ω) / (n : ℝ) ∂μ) = (∫ ω, ∑ i, X i ω ∂μ) / (n : ℝ) :=
    integral_div _ _
  rw [hid, integral_finsetSum _ fun i _ => hint i]

/-- **PROVED** (Hoeffding, two-sided). The mean of `n` independent couplings in `[0, 1]`
concentrates: its deviation from its expectation by at least `t` has probability at most
`2 • exp (-2 • n • t²)`. Built on Mathlib's Hoeffding lemma
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` and
`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`. -/
theorem hoeffding_armMean {n : ℕ} {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X μ)
    (hMeas : ∀ i, AEMeasurable (X i) μ) (hBound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |armMean X ω - μ[armMean X]|} ≤ 2 * Real.exp (-2 * n * t ^ 2) := by
  classical
  have hint : ∀ i, Integrable (X i) μ := fun i => Integrable.of_mem_Icc 0 1 (hMeas i) (hBound i)
  have hmean := integral_armMean hint
  -- centred coordinates, and their negatives
  have hIndepZ : iIndepFun (fun i ω => X i ω - μ[X i]) μ :=
    hIndep.comp (g := fun (i : Fin n) (x : ℝ) => x - ∫ y, X i y ∂μ)
      (fun i => measurable_id.sub_const _)
  have hIndepW : iIndepFun (fun i ω => -(X i ω - μ[X i])) μ :=
    hIndepZ.comp (g := fun (_ : Fin n) (x : ℝ) => -x) (fun i => measurable_id.neg)
  have hSubG : ∀ i, HasSubgaussianMGF (fun ω => X i ω - ∫ y, X i y ∂μ) (1 / 4 : NNReal) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (hMeas i) (hBound i)
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = (1 / 4 : NNReal) := by
      ext
      simp
      norm_num
    rwa [hc] at h
  have hε : (0 : ℝ) ≤ (n : ℝ) * t := by positivity
  have hTail : μ.real {ω | (n : ℝ) * t ≤ ∑ i, (X i ω - ∫ y, X i y ∂μ)} ≤
      Real.exp (-(n * t) ^ 2 / (2 * ∑ i, (fun _ => (1 / 4 : NNReal)) i)) :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndepZ
      (s := Finset.univ) (c := fun _ => (1 / 4 : NNReal)) (fun i _ => hSubG i) hε
  have hTailW : μ.real {ω | (n : ℝ) * t ≤ ∑ i, -(X i ω - ∫ y, X i y ∂μ)} ≤
      Real.exp (-(n * t) ^ 2 / (2 * ∑ i, (fun _ => (1 / 4 : NNReal)) i)) :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndepW
      (s := Finset.univ) (c := fun _ => (1 / 4 : NNReal)) (fun i _ => (hSubG i).neg) hε
  -- the two tails cover the event
  have hsumZ : ∀ ω, (n : ℝ) * (armMean X ω - μ[armMean X]) = ∑ i, (X i ω - μ[X i]) := by
    intro ω
    by_cases hn : n = 0
    · simp [hn]
    · rw [hmean]
      simp only [armMean]
      rw [← sub_div, Finset.sum_sub_distrib,
        mul_div_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]
  have hsub : {ω | t ≤ |armMean X ω - μ[armMean X]|} ⊆
      {ω | (n : ℝ) * t ≤ ∑ i, (X i ω - μ[X i])} ∪
        {ω | (n : ℝ) * t ≤ ∑ i, -(X i ω - μ[X i])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases h : μ[armMean X] ≤ armMean X ω
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hω
      have hle := mul_le_mul_of_nonneg_left hω (show 0 ≤ (n : ℝ) by positivity)
      rwa [hsumZ ω] at hle
    · right
      simp only [Set.mem_ofPred_eq]
      have h' : armMean X ω < μ[armMean X] := lt_of_not_ge h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h'.le)] at hω
      have hle := mul_le_mul_of_nonneg_left hω (show 0 ≤ (n : ℝ) by positivity)
      have hneg : (n : ℝ) * (μ[armMean X] - armMean X ω) = -(∑ i, (X i ω - μ[X i])) := by
        rw [← hsumZ ω]
        ring
      rw [Finset.sum_neg_distrib]
      linarith
  have hE : Real.exp (-(n * t) ^ 2 / (2 * ∑ i : Fin n, (fun _ => (1 / 4 : NNReal)) i)) =
      Real.exp (-2 * n * t ^ 2) := by
    congr 1
    simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat, Finset.card_univ, Fintype.card_fin]
    by_cases hn : n = 0
    · simp [hn]
    · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hpos : ((n : ℝ) * t) ^ 2 / ((n : ℝ) / 2) = 2 * (n : ℝ) * t ^ 2 := by
        rw [div_eq_mul_inv, inv_div, div_eq_mul_inv]
        calc ((n : ℝ) * t) ^ 2 * (2 * ((n : ℝ))⁻¹)
            = ((n : ℝ) * ((n : ℝ))⁻¹) * (2 * (n : ℝ) * t ^ 2) := by ring
          _ = 2 * (n : ℝ) * t ^ 2 := by rw [mul_inv_cancel₀ (ne_of_gt hnR), one_mul]
      rw [show (2 * ((n : ℝ) * (1 / 4)) : ℝ) = (n : ℝ) / 2 from by ring, neg_div, hpos]
      ring
  calc μ.real {ω | t ≤ |armMean X ω - μ[armMean X]|}
      ≤ μ.real {ω | (n : ℝ) * t ≤ ∑ i, (X i ω - μ[X i])} +
          μ.real {ω | (n : ℝ) * t ≤ ∑ i, -(X i ω - μ[X i])} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-2 * n * t ^ 2) := by
        rw [hE] at hTail hTailW
        linarith

/-- **PROVED** (a single coupling: no dependence on `n`). A single coordinate of any family of
couplings in `[0, 1]` obeys the Chebyshev bound `1 / (4 • t²)`, from Mathlib's Popoviciu
inequality. No `n` appears: averaging over more couplings does not tighten it. -/
theorem coordinate_deviation_le {n : ℕ} {X : Fin n → Ω → ℝ} (i : Fin n)
    (hMeas : AEMeasurable (X i) μ) (hBound : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |X i ω - μ[X i]|} ≤ 1 / (4 * t ^ 2) := by
  have hLp : MemLp (X i) 2 μ := memLp_of_bounded hBound hMeas.aestronglyMeasurable 2
  have hpop : variance (X i) μ ≤ (1 / 4 : ℝ) := by
    have h := variance_le_sq_of_bounded hBound hMeas
    convert h using 1
    ring_nf
  have hle : variance (X i) μ / t ^ 2 ≤ 1 / (4 * t ^ 2) := by
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero ht.ne') (by positivity)]
    calc variance (X i) μ * (4 * t ^ 2) ≤ (1 / 4 : ℝ) * (4 * t ^ 2) :=
          mul_le_mul_of_nonneg_right hpop (by positivity)
      _ = 1 * t ^ 2 := by ring
  have h := (meas_ge_le_variance_div_sq hLp ht).trans (ENNReal.ofReal_le_ofReal hle)
  have h2 := ENNReal.toReal_mono (by simp) h
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

/-! ### The witness: fair coins -/

/-- `trueIndicator` takes values in `[0, 1]`. -/
theorem trueIndicator_mem_Icc (b : Bool) : trueIndicator b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp [trueIndicator]

/-- The fair-coin couplings of `Unification.CertaintyFront` are mutually independent. -/
theorem coins_iIndepFun (n : ℕ) :
    iIndepFun (fun i (ω : Fin n → Bool) => trueIndicator (ω i)) (fairCoinProductMeasure n) := by
  have h := (countermodel_fair_coin_no_concentration n).2.2.1 true |>.1
  have hEq : (fun (i : Fin n) (ω : Fin n → Bool) => trueIndicator (ω i)) =
      fun i ω => agreementIndicator true (ω i) :=
    funext fun i => funext fun _ => trueIndicator_eq_agreementIndicator_true _
  rw [hEq]
  exact h

theorem trueIndicator_integral (n : ℕ) (i : Fin n) :
    ∫ ω, trueIndicator (ω i) ∂fairCoinProductMeasure n = 1 / 2 := by
  have h := (countermodel_fair_coin_no_concentration n).2.2.1 true |>.2 i
  have hEq : (fun (ω : Fin n → Bool) => trueIndicator (ω i)) =
      fun ω => agreementIndicator true (ω i) :=
    funext fun _ => trueIndicator_eq_agreementIndicator_true _
  rw [hEq]
  exact h

/-- The character of the fair-coin couplings has expectation `1 / 2`. -/
theorem coins_mean_integral (n : ℕ) (hn : n ≠ 0) :
    ∫ ω, armMean (fun j ω => trueIndicator (ω j)) ω ∂fairCoinProductMeasure n = 1 / 2 := by
  rw [integral_armMean (fun i => Integrable.of_finite), Finset.sum_div]
  simp only [trueIndicator_integral, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_univ, Fintype.card_fin]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- **PROVED** (the character concentrates). For the fair-coin couplings the deviation of the
mean from `1 / 2` by `t` has probability at most `2 • exp (-2 • n • t²)`. -/
theorem coins_character_bound (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (fairCoinProductMeasure n).real
      {ω | t ≤ |armMean (fun j ω => trueIndicator (ω j)) ω - 1 / 2|} ≤
      2 * Real.exp (-2 * n * t ^ 2) := by
  rw [← coins_mean_integral n hn.ne']
  exact hoeffding_armMean (coins_iIndepFun n)
    (fun i => (measurable_of_countable _).aemeasurable)
    (fun i => by
      filter_upwards with ω
      exact trueIndicator_mem_Icc (ω i))
    ht

/-- **PROVED** (the next step does not concentrate). For every `n` and every coordinate, a fair
coin lands at distance at least `t` from `1 / 2` with probability `1` whenever `t ≤ 1 / 2`.
Nothing here improves with `n`. -/
theorem coins_thread_deviation_eq_one (n : ℕ) (i : Fin n) {t : ℝ} (ht : t ≤ 1 / 2) :
    (fairCoinProductMeasure n).real {ω | t ≤ |trueIndicator (ω i) - 1 / 2|} = 1 := by
  have hv : ∀ ω : Fin n → Bool, |trueIndicator (ω i) - (1 / 2 : ℝ)| = 1 / 2 := by
    intro ω
    cases h : ω i <;> norm_num [trueIndicator, h]
  have hset : {ω : Fin n → Bool | t ≤ |trueIndicator (ω i) - 1 / 2|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hv ω]
    exact ht
  rw [hset, Measure.real, (inferInstance : IsProbabilityMeasure (fairCoinProductMeasure n)).measure_univ]
  rfl

/-- **PROVED** (the gap in the limit). The probability that the character of `n` fair-coin
couplings deviates from `1 / 2` by at least `t` tends to `0` as `n` grows, for every fixed
`t > 0`; by `coins_thread_deviation_eq_one` the same probability for a single coordinate is `1`
for every `n` whenever `t ≤ 1 / 2`. -/
theorem coins_character_deviation_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (fairCoinProductMeasure n).real
      {ω | t ≤ |armMean (fun j ω => trueIndicator (ω j)) ω - 1 / 2|}) atTop (nhds (0 : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ => (-2 * t ^ 2 : ℝ) * (n : ℝ)) atTop atBot := by
    refine (tendsto_const_mul_atBot_of_neg (f := fun n : ℕ => (n : ℝ)) ?_).mpr
      tendsto_natCast_atTop_atTop
    nlinarith [sq_nonneg t]
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) * Real.exp ((-2 * t ^ 2 : ℝ) * (n : ℝ))) atTop
      (nhds (0 : ℝ)) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 : ℝ)
  have hbound : Tendsto (fun n : ℕ => (2 : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2)) atTop
      (nhds (0 : ℝ)) :=
    h2.congr' (Eventually.of_forall fun n => by
      simp only []
      rw [show (-2 * (n : ℝ) * t ^ 2 : ℝ) = (-2 * t ^ 2) * (n : ℝ) by ring])
  have hle : ∀ᶠ n in (atTop : Filter ℕ), (fairCoinProductMeasure n).real
      {ω | t ≤ |armMean (fun j ω => trueIndicator (ω j)) ω - 1 / 2|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => coins_character_bound n (by omega) (le_of_lt ht)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hbound
    (Eventually.of_forall fun n =>
      (measureReal_nonneg (μ := fairCoinProductMeasure n)
        (s := {ω | t ≤ |armMean (fun j ω => trueIndicator (ω j)) ω - 1 / 2|}) :
        0 ≤ (fairCoinProductMeasure n).real
          {ω | t ≤ |armMean (fun j ω => trueIndicator (ω j)) ω - 1 / 2|})) hle

/-- **PROVED** (the thread gets none of it). For every fixed `0 < t ≤ 1 / 2`, from some `n` on
the probability that the character of `n` fair-coin couplings deviates by `t` is strictly below
the probability that a single coupling does, which is `1` for every `n`. -/
theorem coins_character_eventually_below_thread {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    ∀ᶠ n in (atTop : Filter ℕ), ∀ i : Fin n,
      (fairCoinProductMeasure n).real
          {ω | t ≤ |armMean (fun j ω => trueIndicator (ω j)) ω - 1 / 2|} <
        (fairCoinProductMeasure n).real {ω | t ≤ |trueIndicator (ω i) - 1 / 2|} := by
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log 2) / (2 * t ^ 2))
  refine ⟨N + 1, fun n hn i => ?_⟩
  rw [coins_thread_deviation_eq_one n i ht]
  refine lt_of_le_of_lt (coins_character_bound n (by omega) (le_of_lt ht0)) ?_
  -- `2 • exp (-2 • n • t²) < 1` once `log 2 < 2 • n • t²`
  have hnR : ((N : ℕ) : ℝ) ≤ (n : ℝ) := by
    have : N ≤ n := by omega
    exact_mod_cast this
  have hlt : (Real.log 2) / (2 * t ^ 2) < (n : ℝ) := by linarith
  have hlog : Real.log 2 < 2 * (n : ℝ) * t ^ 2 := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * t ^ 2)).1 hlt
    nlinarith
  have hexp : (2 : ℝ) < Real.exp (2 * (n : ℝ) * t ^ 2) := by
    have h3 : Real.exp (Real.log 2) < Real.exp (2 * (n : ℝ) * t ^ 2) := Real.exp_lt_exp.2 hlog
    rw [Real.exp_log (by norm_num)] at h3
    exact h3
  have hneg : (-2 * (n : ℝ) * t ^ 2 : ℝ) = -(2 * (n : ℝ) * t ^ 2) := by ring
  rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_lt_one₀ (Real.exp_pos _)]
  exact hexp

end Character

#print axioms Unification.SpaceTimeSplit.card_le_height_mul_width
#print axioms Unification.SpaceTimeSplit.fintype_card_le_height_mul_width
#print axioms Unification.SpaceTimeSplit.variance_armMean_eq
#print axioms Unification.SpaceTimeSplit.sqrt_variance_armMean
#print axioms Unification.SpaceTimeSplit.fluct_ratio
#print axioms Unification.SpaceTimeSplit.fluct_ratio_k41
#print axioms Unification.SpaceTimeSplit.rpow_gt_base_iff
#print axioms Unification.SpaceTimeSplit.rpow_left_injective
#print axioms Unification.SpaceTimeSplit.rpow_eq_base_iff
#print axioms Unification.SpaceTimeSplit.timeArm_eq
#print axioms Unification.SpaceTimeSplit.arms_eq
#print axioms Unification.SpaceTimeSplit.timeArm_k41
#print axioms Unification.SpaceTimeSplit.arms_k41
#print axioms Unification.SpaceTimeSplit.arms_diffusion
#print axioms Unification.SpaceTimeSplit.arms_sweeping
#print axioms Unification.SpaceTimeSplit.armExponent_eq_three_iff
#print axioms Unification.SpaceTimeSplit.armExponent_lt_three_iff
#print axioms Unification.SpaceTimeSplit.arms_eq_sweeping_iff
#print axioms Unification.SpaceTimeSplit.arms_lt_sweeping_iff
#print axioms Unification.SpaceTimeSplit.arms_gt_sweeping_iff
#print axioms Unification.SpaceTimeSplit.timing_gt_spatial_iff
#print axioms Unification.SpaceTimeSplit.timing_eq_spatial_iff
#print axioms Unification.SpaceTimeSplit.timing_ratio_k41
#print axioms Unification.SpaceTimeSplit.fluct_ratio_arms
#print axioms Unification.SpaceTimeSplit.fluct_ratio_k41_arms
#print axioms Unification.SpaceTimeSplit.keeps_error_iff
#print axioms Unification.SpaceTimeSplit.errorGrowth_meets_horizon
#print axioms Unification.SpaceTimeSplit.requiredPrecision_growth
#print axioms Unification.SpaceTimeSplit.requiredPrecision_strictMono
#print axioms Unification.SpaceTimeSplit.integral_armMean
#print axioms Unification.SpaceTimeSplit.hoeffding_armMean
#print axioms Unification.SpaceTimeSplit.coordinate_deviation_le
#print axioms Unification.SpaceTimeSplit.coins_iIndepFun
#print axioms Unification.SpaceTimeSplit.trueIndicator_integral
#print axioms Unification.SpaceTimeSplit.coins_mean_integral
#print axioms Unification.SpaceTimeSplit.coins_character_bound
#print axioms Unification.SpaceTimeSplit.coins_thread_deviation_eq_one
#print axioms Unification.SpaceTimeSplit.coins_character_deviation_tendsto_zero
#print axioms Unification.SpaceTimeSplit.coins_character_eventually_below_thread

end Unification.SpaceTimeSplit
