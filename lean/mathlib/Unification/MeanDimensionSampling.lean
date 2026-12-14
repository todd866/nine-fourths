import Mathlib.NumberTheory.Real.Irrational
import Unification.MeanDimensionFiberBound

/-!
# Sampling characterization, countable union theorem, and record regimes for mean dimension

Formalises Sections 8 and 9 ("Zero-dimensional maps and sampling" and "Mean dimension of a
countable union") of "Mean dimension and finite-to-one maps" (2026), together with a combined
three-regime summary for `d`-channel orbit records:

1. **Restriction openness (Lemma 8.2):** For any closed subset `F` of a compact metric space `Y`,
   restriction `C(Y, [0, 1]^d) → C(F, [0, 1]^d)` (and the scalar case `C(Y, [0, 1]) → C(F, [0, 1])`)
   is a continuous open surjection in the uniform topology.
2. **Sampling characterization of mean dimension (Theorem C):** For every compact metric
   homeomorphism `(X, T)`, `mdim T` equals the infimum of sampling rates `a > 0` admitting a
   continuous scalar observable on `UnitSuspension T` whose sampled record `sampledRecord T a f`
   has finite degree, equals the infimum over rates at which a generic observable has finite degree
   (indeed a uniform dense `G_δ` fibre bound), and is unchanged if only finiteness (or
   countability) of each individual fibre is required.
3. **Countable union theorem (Theorem D):** If a compact metric homeomorphism `(X, T)` is covered
   by countably many closed `T`-invariant subsystems `A i`, then
   `mdim T = ⨆ i, mdim (T|_{A i})`.
4. **Generic injectivity and three-regime summary (`record_regimes`):** For a marker system
   `(X, T)` and channel count `d : ℕ`: below the rate (`d < mdim T`) no continuous equivariant
   countable-to-one `d`-channel record exists; above the rate (`mdim T < d`) a generic `d`-channel
   observable has fibres of at most `⌊d / (d - mdim T)⌋` points; and above twice the rate
   (`2 * mdim T < d`) a generic `d`-channel observable has an injective orbit record.

## Classical hypothesis structure

Reuses `Unification.MeanDimensionCoords.CountableClosedSumDim` (the classical countable closed sum
theorem for covering dimension on compact metric spaces, 1978, Theorem 1.5.3 / 3.1.8) via
`Unification.MeanDimensionFiberBound.dense_isGδ_orbitRecord_fiber_le`. No new external hypotheses
are introduced.

## Definitions

- `scalarCubeHomeomorph`: canonical homeomorphism `C(Y, unitInterval) ≃ₜ C(Y, Fin 1 → unitInterval)`.
- `HasFiniteDegree`: uniform natural upper bound on fibre cardinalities of a map.
- `restrictHomeomorph`: restriction of a homeomorphism `T : X ≃ₜ X` to a two-sided invariant subset.
- `suspIncl`: continuous injective flow-equivariant inclusion of `UnitSuspension (T|_A)` into
  `UnitSuspension T`.

## Proved results

- `continuous_restrict_cube`, `surjective_restrict_cube`, `isOpenMap_restrict_cube`,
  `restrict_cube_continuous_open_surjection`, `restrict_unitInterval_continuous_open_surjection`
  (Lemma 8.2): openness, continuity, and surjectivity of restriction on cube observables.
- `dense_isGδ_sampledRecord_fiber_le`: dense `G_δ` multiplicity bound `⌊a / (a - mdim T)⌋` for
  irrational sampling rates `a > mdim T` on nonempty systems.
- `mdim_eq_iInf_countable_to_one_sampledRecord`, `mdim_eq_iInf_finite_to_one_sampledRecord`,
  `mdim_eq_iInf_finite_to_one_sampledRecord_raw`, `mdim_eq_iInf_finiteDegree_sampledRecord`,
  `mdim_eq_iInf_generic_finiteDegree_sampledRecord`, `mdim_eq_iInf_generic_bound_sampledRecord`,
  `theoremC_sampling_characterization` (Theorem C): full sampling characterization of mean
  dimension.
- `mdim_eq_iSup_of_countable_closed_union`, `mdim_eq_iSup_of_closed_union_nat` (Theorem D):
  mean dimension of a countable union of closed invariant subsystems equals the supremum of theirs.
- `dense_isGδ_orbitRecord_injective`, `record_regimes`: generic injectivity for `2 * mdim T < d`
  and the combined three-regime summary theorem.

**THESIS.** Mean topological dimension is the exact threshold sampling rate for finite-to-one
single-channel suspension records, commutes with countable unions of closed invariant subsystems,
and separates `d`-channel orbit records into three sharp regimes: uncountable fibres below the
rate, bounded finite multiplicity above the rate, and generic injectivity above twice the rate.
-/

namespace Unification.MeanDimensionSampling

open scoped ENNReal
open Unification.MeanDimension Unification.MeanDimensionMaps
open Unification.MeanDimensionFlow Unification.MeanDimensionCoords
open Unification.MeanDimensionFiberBound

noncomputable section

/-! ### 1. Scalar/one-channel equivalence and Lemma 8.2 (openness of restriction) -/

/-- Canonical isometric homeomorphism `C(Y, unitInterval) ≃ₜ C(Y, Fin 1 → unitInterval)`
identifying a scalar observable with a one-channel vector observable. -/
def scalarCubeHomeomorph (Y : Type*) [MetricSpace Y] [CompactSpace Y] :
    C(Y, unitInterval) ≃ₜ C(Y, Fin 1 → unitInterval) where
  toFun f := ⟨fun y _ => f y, continuous_pi fun _ => f.continuous⟩
  invFun g := ⟨fun y => g y 0, (continuous_apply 0).comp g.continuous⟩
  left_inv f := by ext y; rfl
  right_inv g := by
    ext y i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  continuous_toFun := by
    refine LipschitzWith.continuous (K := 1) fun f₁ f₂ => ?_
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ContinuousMap.dist_le dist_nonneg]
    intro y
    rw [dist_pi_le_iff dist_nonneg]
    intro _
    exact ContinuousMap.dist_apply_le_dist y
  continuous_invFun := by
    refine LipschitzWith.continuous (K := 1) fun g₁ g₂ => ?_
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ContinuousMap.dist_le dist_nonneg]
    intro y
    exact (dist_le_pi_dist (g₁ y) (g₂ y) 0).trans (ContinuousMap.dist_apply_le_dist y)

/-- Clamping `a + δ` to `[0, 1]` when `a ∈ [0, 1]` moves `a` by at most `|δ|`. -/
private lemma abs_clamp_sub_le {a δ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |max 0 (min 1 (a + δ)) - a| ≤ |δ| := by
  by_cases h1 : a + δ ≤ 1
  · rw [min_eq_right h1]
    by_cases h0 : 0 ≤ a + δ
    · rw [max_eq_right h0]; simp
    · push Not at h0
      rw [max_eq_left h0.le, abs_le]
      have habs : |δ| = -δ := abs_of_neg (by linarith [ha.1])
      rw [habs]
      constructor <;> linarith [ha.1]
  · push Not at h1
    rw [min_eq_left h1.le, max_eq_right zero_le_one]
    have habs : |δ| = δ := abs_of_pos (by linarith [ha.2])
    rw [habs, abs_of_nonneg (by linarith [ha.2])]
    linarith

/-- Restriction `C(Y, [0, 1]^d) → C(F, [0, 1]^d)` to a closed subset `F` of a compact metric space
is continuous in the uniform topology. -/
theorem continuous_restrict_cube {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {F : Set Y} (hF : IsClosed F) (d : ℕ) :
    Continuous (fun f : C(Y, Fin d → unitInterval) => f.restrict F) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  refine LipschitzWith.continuous (K := 1) fun f₁ f₂ => ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ContinuousMap.dist_le dist_nonneg]
  intro y
  exact ContinuousMap.dist_apply_le_dist y.1

/-- Restriction `C(Y, [0, 1]^d) → C(F, [0, 1]^d)` to a closed subset `F` of a compact metric space
is surjective. -/
theorem surjective_restrict_cube {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {F : Set Y} (hF : IsClosed F) (d : ℕ) :
    Function.Surjective (fun f : C(Y, Fin d → unitInterval) => f.restrict F) := by
  intro u
  have hext : ∀ i : Fin d, ∃ g : C(Y, ℝ), (∀ y : Y, g y ∈ Set.Icc (0 : ℝ) 1) ∧
      g.restrict F = ⟨fun y : F => (u y i : ℝ),
        continuous_subtype_val.comp ((continuous_apply i).comp u.continuous)⟩ := fun i =>
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed
      ⟨fun y : F => (u y i : ℝ),
        continuous_subtype_val.comp ((continuous_apply i).comp u.continuous)⟩
      (fun y => (u y i).2)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      hF
  choose g hg_mem hg_res using hext
  refine ⟨⟨fun y i => ⟨g i y, hg_mem i y⟩,
      continuous_pi fun i => (g i).continuous.subtype_mk (hg_mem i)⟩, ?_⟩
  ext y i
  exact congrFun (congrArg DFunLike.coe (hg_res i)) y

/-- Restriction `C(Y, [0, 1]^d) → C(F, [0, 1]^d)` to a closed subset `F` of a compact metric space
is an open map in the uniform topology. -/
theorem isOpenMap_restrict_cube {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {F : Set Y} (hF : IsClosed F) (d : ℕ) :
    IsOpenMap (fun f : C(Y, Fin d → unitInterval) => f.restrict F) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨f, hfU, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU f hfU
  refine ⟨ε, hε, fun u hu => ?_⟩
  have hdist_u : dist u (f.restrict F) < ε := Metric.mem_ball.mp hu
  have hext : ∀ i : Fin d, ∃ δ : C(Y, ℝ), (∀ y : Y, δ y ∈ Set.Ioo (-ε) ε) ∧
      δ.restrict F = ⟨fun y : F => (u y i : ℝ) - (f y.1 i : ℝ),
        (continuous_subtype_val.comp ((continuous_apply i).comp u.continuous)).sub
          (continuous_subtype_val.comp
            ((continuous_apply i).comp (f.continuous.comp continuous_subtype_val)))⟩ := by
    intro i
    refine ContinuousMap.exists_restrict_eq_forall_mem_of_closed
      ⟨fun y : F => (u y i : ℝ) - (f y.1 i : ℝ),
        (continuous_subtype_val.comp ((continuous_apply i).comp u.continuous)).sub
          (continuous_subtype_val.comp
            ((continuous_apply i).comp (f.continuous.comp continuous_subtype_val)))⟩
      ?_ ⟨0, by constructor <;> linarith⟩ hF
    intro y
    rw [Set.mem_Ioo, ← abs_lt]
    change |(u y i : ℝ) - (f y.1 i : ℝ)| < ε
    have h1 : |(u y i : ℝ) - (f y.1 i : ℝ)| = dist (u y i) (f y.1 i) := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [h1]
    exact lt_of_le_of_lt
      ((dist_le_pi_dist (u y) ((f.restrict F) y) i).trans (ContinuousMap.dist_apply_le_dist y))
      hdist_u
  choose δ hδ_mem hδ_res using hext
  let gFun : Y → Fin d → unitInterval := fun y i =>
    ⟨max 0 (min 1 ((f y i : ℝ) + δ i y)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hg_cont : Continuous gFun := by
    refine continuous_pi fun i => ?_
    exact (continuous_const.max (continuous_const.min
      ((continuous_subtype_val.comp ((continuous_apply i).comp f.continuous)).add
        (δ i).continuous))).subtype_mk _
  let g : C(Y, Fin d → unitInterval) := ⟨gFun, hg_cont⟩
  have hg_ball : g ∈ Metric.ball f ε := by
    rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hε]
    intro y
    rw [dist_pi_lt_iff hε]
    intro i
    change dist (gFun y i) (f y i) < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    have hclamp : |max 0 (min 1 ((f y i : ℝ) + δ i y)) - (f y i : ℝ)| ≤ |δ i y| :=
      abs_clamp_sub_le (f y i).2
    have hδ_lt : |δ i y| < ε := abs_lt.mpr (hδ_mem i y)
    exact lt_of_le_of_lt hclamp hδ_lt
  refine ⟨g, hball hg_ball, ?_⟩
  ext y i
  have hres_y : δ i y.1 = (u y i : ℝ) - (f y.1 i : ℝ) :=
    congrFun (congrArg DFunLike.coe (hδ_res i)) y
  change max 0 (min 1 ((f y.1 i : ℝ) + δ i y.1)) = (u y i : ℝ)
  rw [hres_y, add_sub_cancel, min_eq_right (u y i).2.2, max_eq_right (u y i).2.1]

/-- **Lemma 8.2 (vector form):** If `F` is a closed subset of a compact metric space `Y`, then
restriction `C(Y, [0, 1]^d) → C(F, [0, 1]^d)` is a continuous open surjection. -/
theorem restrict_cube_continuous_open_surjection {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {F : Set Y} (hF : IsClosed F) (d : ℕ) :
    Continuous (fun f : C(Y, Fin d → unitInterval) => f.restrict F) ∧
    IsOpenMap (fun f : C(Y, Fin d → unitInterval) => f.restrict F) ∧
    Function.Surjective (fun f : C(Y, Fin d → unitInterval) => f.restrict F) :=
  ⟨continuous_restrict_cube hF d, isOpenMap_restrict_cube hF d, surjective_restrict_cube hF d⟩

/-- **Lemma 8.2 (scalar form):** If `F` is a closed subset of a compact metric space `Y`, then
restriction `C(Y, [0, 1]) → C(F, [0, 1])` is a continuous open surjection. -/
theorem restrict_unitInterval_continuous_open_surjection {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] {F : Set Y} (hF : IsClosed F) :
    Continuous (fun f : C(Y, unitInterval) => f.restrict F) ∧
    IsOpenMap (fun f : C(Y, unitInterval) => f.restrict F) ∧
    Function.Surjective (fun f : C(Y, unitInterval) => f.restrict F) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let eY := scalarCubeHomeomorph Y
  let eF := scalarCubeHomeomorph F
  have hfac : (fun f : C(Y, unitInterval) => f.restrict F) =
      eF.symm ∘ (fun g : C(Y, Fin 1 → unitInterval) => g.restrict F) ∘ eY := by
    funext f
    ext y
    rfl
  rw [hfac]
  exact ⟨eF.symm.continuous.comp ((continuous_restrict_cube hF 1).comp eY.continuous),
    eF.symm.isOpenMap.comp ((isOpenMap_restrict_cube hF 1).comp eY.isOpenMap),
    eF.symm.surjective.comp ((surjective_restrict_cube hF 1).comp eY.surjective)⟩

/-! ### 2. Sampling characterization of mean dimension (Theorem C) -/

/-- A map `π : α → β` has finite degree (is uniformly finite-to-one) if there exists a uniform
natural upper bound on all its fibre cardinalities. -/
def HasFiniteDegree {α β : Type*} (π : α → β) : Prop :=
  ∃ N : ℕ, ∀ z : β, (π ⁻¹' {z}).encard ≤ N

lemma HasFiniteDegree.finite_fiber {α β : Type*} {π : α → β} (h : HasFiniteDegree π) (z : β) :
    (π ⁻¹' {z}).Finite := by
  rcases h with ⟨N, hN⟩
  exact Set.finite_of_encard_le_coe (hN z)

lemma HasFiniteDegree.countable_fiber {α β : Type*} {π : α → β} (h : HasFiniteDegree π) (z : β) :
    (π ⁻¹' {z}).Countable :=
  (h.finite_fiber z).countable

/-- If `x ≤ ENNReal.ofReal a` for every irrational `a > k` (`k ≥ 0`), then `x ≤ ENNReal.ofReal k`. -/
private lemma ennreal_le_ofReal_of_forall_irrational_gt {x : ℝ≥0∞} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ a : ℝ, Irrational a → k < a → x ≤ ENNReal.ofReal a) :
    x ≤ ENNReal.ofReal k := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  obtain ⟨a, ha_irr, hka, hab⟩ := exists_irrational_btwn (lt_add_of_pos_right k hε_pos)
  calc
    x ≤ ENNReal.ofReal a := h a ha_irr hka
    _ ≤ ENNReal.ofReal (k + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hab.le
    _ = ENNReal.ofReal k + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add hk (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

/-- **Generic sampled fibre bound at irrational rates above `mdim T`:**
If `X` is a nonempty compact metric space, `T : X ≃ₜ X`, `a : ℝ` is irrational with
`mdim T < ENNReal.ofReal a`, then the scalar observables `f : C(UnitSuspension T, unitInterval)`
whose rate-`a` sampled record has at most `⌊a / (a - (mdim T).toReal)⌋` points in every fibre form
a dense `G_δ` subset of `C(UnitSuspension T, unitInterval)`. -/
theorem dense_isGδ_sampledRecord_fiber_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (T : X ≃ₜ X) {a : ℝ} (ha_irr : Irrational a)
    (hmdim_lt : mdim (T : X → X) < ENNReal.ofReal a)
    (hsum : CountableClosedSumDim.{0}) :
    let N : ℕ := Nat.floor (a / (a - (mdim (T : X → X)).toReal))
    let S : Set C(UnitSuspension T, unitInterval) :=
      {f | ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).encard ≤ N}
    Dense S ∧ IsGδ S := by
  intro N S
  have ha_pos : 0 < a := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hmdim_lt
    exact not_lt_bot hmdim_lt
  have h1a_pos : 0 < 1 / a := one_div_pos.mpr ha_pos
  have hmdim_ne_top : mdim (T : X → X) ≠ ⊤ := ne_top_of_lt hmdim_lt
  let k : ℝ := (mdim (T : X → X)).toReal
  have hk_nn : 0 ≤ k := ENNReal.toReal_nonneg
  have hk_lt_a : k < a := by
    have h := (ENNReal.toReal_lt_toReal hmdim_ne_top ENNReal.ofReal_ne_top).mpr hmdim_lt
    rwa [ENNReal.toReal_ofReal ha_pos.le] at h
  have hmdim_eq : mdim ((suspensionFlow T).act (1 / a)) = ENNReal.ofReal (k / a) := by
    rw [mdim_suspension_timeMap_eq T h1a_pos.ne', abs_of_pos h1a_pos,
      ← ENNReal.ofReal_toReal hmdim_ne_top, ← ENNReal.ofReal_mul h1a_pos.le, one_div_mul_eq_div]
  have hmdim_susp_lt : mdim (((suspensionFlow T).timeHomeomorph (1 / a) :
      UnitSuspension T → UnitSuspension T)) < (1 : ℕ) := by
    change mdim ((suspensionFlow T).act (1 / a)) < 1
    rw [hmdim_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((div_lt_one ha_pos).mpr hk_lt_a)
  have hmark : HasMarkerProperty ((suspensionFlow T).timeHomeomorph (1 / a)) :=
    hasMarkerProperty_suspension_irrational T ha_irr
  have hA := dense_isGδ_orbitRecord_fiber_le
    ((suspensionFlow T).timeHomeomorph (1 / a)) hmark hmdim_susp_lt hsum
  have hN_eq :
      Nat.floor (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) -
        (mdim (((suspensionFlow T).timeHomeomorph (1 / a) :
          UnitSuspension T → UnitSuspension T))).toReal)) = N := by
    have htoReal : (mdim (((suspensionFlow T).timeHomeomorph (1 / a) :
        UnitSuspension T → UnitSuspension T))).toReal = k / a := by
      change (mdim ((suspensionFlow T).act (1 / a))).toReal = k / a
      rw [hmdim_eq, ENNReal.toReal_ofReal (div_nonneg hk_nn ha_pos.le)]
    rw [htoReal, Nat.cast_one]
    have hfrac : (1 : ℝ) / (1 - k / a) = a / (a - k) := by
      have hak : a - k ≠ 0 := (sub_pos.mpr hk_lt_a).ne'
      field_simp [ha_pos.ne', hak]
    rw [hfrac]
  let e := scalarCubeHomeomorph (UnitSuspension T)
  have hpre : S = e ⁻¹'
      {g : C(UnitSuspension T, Fin 1 → unitInterval) |
        ∀ z : CubeShift 1,
          (orbitRecord ((suspensionFlow T).timeHomeomorph (1 / a)) g ⁻¹' {z}).encard ≤
            Nat.floor (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) -
              (mdim (((suspensionFlow T).timeHomeomorph (1 / a) :
                UnitSuspension T → UnitSuspension T))).toReal))} := by
    ext f
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hN_eq]
    rfl
  rw [hpre]
  exact ⟨hA.1.preimage e.isOpenMap, hA.2.preimage e.continuous⟩

/-- Upper bound half of Theorem C: the infimum of sampling rates `a > 0` carrying a dense `G_δ`
uniform fibre-cardinality bound is at most `mdim T`. -/
private theorem iInf_generic_bound_sampledRecord_le_mdim {X : Type*} [MetricSpace X]
    [CompactSpace X] (T : X ≃ₜ X) (hsum : CountableClosedSumDim.{0}) :
    (⨅ (a : ℝ) (_ : 0 < a)
      (_ : ∃ N : ℕ,
        let S : Set C(UnitSuspension T, unitInterval) :=
          {f | ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).encard ≤ N}
        Dense S ∧ IsGδ S),
      ENNReal.ofReal a) ≤ mdim (T : X → X) := by
  by_cases htop : mdim (T : X → X) = ⊤
  · rw [htop]; exact le_top
  rcases isEmpty_or_nonempty X with hE | hN
  · have hsuspEmpty : IsEmpty (UnitSuspension T) := ⟨fun z => by
      obtain ⟨⟨x, _⟩, _⟩ := UnitSuspension.ofProd_surjective T z
      exact hE.elim x⟩
    have hzero : mdim (T : X → X) = 0 := mdim_eq_zero_of_finite (T : X → X)
    rw [hzero, ← ENNReal.ofReal_zero]
    refine ennreal_le_ofReal_of_forall_irrational_gt le_rfl fun a _ ha_pos => ?_
    refine iInf_le_of_le a (iInf_le_of_le ha_pos (iInf_le_of_le ⟨0, ?_⟩ le_rfl))
    have huniv :
        {f : C(UnitSuspension T, unitInterval) |
          ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).encard ≤ (0 : ℕ)} = Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro z
      have hempty : sampledRecord T a f ⁻¹' {z} = ∅ := Set.eq_empty_of_isEmpty _
      simp [hempty]
    rw [huniv]
    exact ⟨dense_univ, IsGδ.univ⟩
  · let k : ℝ := (mdim (T : X → X)).toReal
    have hk_nn : 0 ≤ k := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal htop]
    refine ennreal_le_ofReal_of_forall_irrational_gt hk_nn fun a ha_irr hka => ?_
    have ha_pos : 0 < a := lt_of_le_of_lt hk_nn hka
    have hmdim_lt : mdim (T : X → X) < ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hka
    have hgen := dense_isGδ_sampledRecord_fiber_le T ha_irr hmdim_lt hsum
    exact iInf_le_of_le a (iInf_le_of_le ha_pos
      (iInf_le_of_le ⟨Nat.floor (a / (a - (mdim (T : X → X)).toReal)), hgen⟩ le_rfl))

/-- Lower bound for countable-to-one sampled records in `C(UnitSuspension T, unitInterval)`. -/
private theorem mdim_le_iInf_countable_to_one_sampledRecord {X : Type*} [MetricSpace X]
    [CompactSpace X] (T : X ≃ₜ X) :
    mdim (T : X → X) ≤
      ⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ f : C(UnitSuspension T, unitInterval),
          ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Countable),
        ENNReal.ofReal a :=
  le_iInf fun _ => le_iInf fun ha => le_iInf fun ⟨f, hcnt⟩ =>
    mdim_le_of_countable_to_one_sampledRecord T ha f.continuous hcnt

/-- **Theorem C (countable-to-one existence form):** `mdim T` equals the infimum of sampling rates
`a > 0` admitting a continuous one-channel observable on `UnitSuspension T` with countable sampled
record fibres. -/
theorem mdim_eq_iInf_countable_to_one_sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) =
      ⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ f : C(UnitSuspension T, unitInterval),
          ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Countable),
        ENNReal.ofReal a := by
  refine le_antisymm (mdim_le_iInf_countable_to_one_sampledRecord T) ?_
  refine le_trans ?_ (iInf_generic_bound_sampledRecord_le_mdim T hsum)
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨N, hdense, _⟩ => ?_
  have : Nonempty C(UnitSuspension T, unitInterval) :=
    ⟨ContinuousMap.const (UnitSuspension T) (0 : unitInterval)⟩
  obtain ⟨f, hf⟩ := hdense.nonempty
  exact iInf_le_of_le a (iInf_le_of_le ha
    (iInf_le_of_le ⟨f, fun z => (Set.finite_of_encard_le_coe (hf z)).countable⟩ le_rfl))

/-- **Theorem C (individual-fibre finite-to-one form):** `mdim T` equals the infimum of sampling
rates `a > 0` admitting a continuous one-channel observable on `UnitSuspension T` whose sampled
record has every fibre finite. -/
theorem mdim_eq_iInf_finite_to_one_sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) =
      ⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ f : C(UnitSuspension T, unitInterval),
          ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Finite),
        ENNReal.ofReal a := by
  refine le_antisymm ?_ ?_
  · rw [mdim_eq_iInf_countable_to_one_sampledRecord T hsum]
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨f, hfin⟩ => ?_
    exact iInf_le_of_le a (iInf_le_of_le ha
      (iInf_le_of_le ⟨f, fun z => (hfin z).countable⟩ le_rfl))
  · refine le_trans ?_ (iInf_generic_bound_sampledRecord_le_mdim T hsum)
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨N, hdense, _⟩ => ?_
    have : Nonempty C(UnitSuspension T, unitInterval) :=
      ⟨ContinuousMap.const (UnitSuspension T) (0 : unitInterval)⟩
    obtain ⟨f, hf⟩ := hdense.nonempty
    exact iInf_le_of_le a (iInf_le_of_le ha
      (iInf_le_of_le ⟨f, fun z => Set.finite_of_encard_le_coe (hf z)⟩ le_rfl))

/-- Equality sharpening `MeanDimensionFlow.mdim_le_iInf_finite_to_one_sampledRecord` with raw
continuous functions `UnitSuspension T → unitInterval`. -/
theorem mdim_eq_iInf_finite_to_one_sampledRecord_raw {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) =
      ⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ f : UnitSuspension T → unitInterval,
          Continuous f ∧ ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Finite),
        ENNReal.ofReal a := by
  refine le_antisymm (mdim_le_iInf_finite_to_one_sampledRecord T) ?_
  rw [mdim_eq_iInf_finite_to_one_sampledRecord T hsum]
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨f, hfin⟩ => ?_
  exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le ⟨f, f.continuous, hfin⟩ le_rfl))

/-- **Theorem C (uniform finite-degree existence form):** `mdim T` equals the infimum of sampling
rates `a > 0` admitting a continuous one-channel observable on `UnitSuspension T` whose sampled
record has finite degree (`HasFiniteDegree (sampledRecord T a f)`). -/
theorem mdim_eq_iInf_finiteDegree_sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) =
      ⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ f : C(UnitSuspension T, unitInterval),
          HasFiniteDegree (sampledRecord T a f)),
        ENNReal.ofReal a := by
  refine le_antisymm ?_ ?_
  · rw [mdim_eq_iInf_finite_to_one_sampledRecord T hsum]
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨f, hdeg⟩ => ?_
    exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le ⟨f, hdeg.finite_fiber⟩ le_rfl))
  · refine le_trans ?_ (iInf_generic_bound_sampledRecord_le_mdim T hsum)
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨N, hdense, _⟩ => ?_
    have : Nonempty C(UnitSuspension T, unitInterval) :=
      ⟨ContinuousMap.const (UnitSuspension T) (0 : unitInterval)⟩
    obtain ⟨f, hf⟩ := hdense.nonempty
    exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le ⟨f, N, hf⟩ le_rfl))

/-- **Theorem C (generic finite-degree form):** `mdim T` equals the infimum of sampling rates
`a > 0` at which `{f | HasFiniteDegree (sampledRecord T a f)}` is residual (contains a dense `G_δ`
subset of `C(UnitSuspension T, unitInterval)`). -/
theorem mdim_eq_iInf_generic_finiteDegree_sampledRecord {X : Type*} [MetricSpace X]
    [CompactSpace X] (T : X ≃ₜ X) (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) =
      ⨅ (a : ℝ) (_ : 0 < a)
        (_ : {f : C(UnitSuspension T, unitInterval) |
          HasFiniteDegree (sampledRecord T a f)} ∈ residual C(UnitSuspension T, unitInterval)),
        ENNReal.ofReal a := by
  refine le_antisymm ?_ ?_
  · rw [mdim_eq_iInf_finiteDegree_sampledRecord T hsum]
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun hres => ?_
    have : Nonempty C(UnitSuspension T, unitInterval) :=
      ⟨ContinuousMap.const (UnitSuspension T) (0 : unitInterval)⟩
    obtain ⟨f, hf⟩ := (dense_of_mem_residual hres).nonempty
    exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le ⟨f, hf⟩ le_rfl))
  · refine le_trans ?_ (iInf_generic_bound_sampledRecord_le_mdim T hsum)
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨N, hdense, hgd⟩ => ?_
    have hres : {f : C(UnitSuspension T, unitInterval) |
        HasFiniteDegree (sampledRecord T a f)} ∈ residual C(UnitSuspension T, unitInterval) :=
      mem_residual.mpr ⟨_, fun f hf => ⟨N, hf⟩, hgd, hdense⟩
    exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le hres le_rfl))

/-- **Theorem C (generic uniform-bound form):** `mdim T` equals the infimum of sampling rates
`a > 0` admitting `N : ℕ` for which `{f | ∀ z, (sampledRecord T a f ⁻¹' {z}).encard ≤ N}` is a
dense `G_δ` subset of `C(UnitSuspension T, unitInterval)`. -/
theorem mdim_eq_iInf_generic_bound_sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) =
      ⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ N : ℕ,
          let S : Set C(UnitSuspension T, unitInterval) :=
            {f | ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).encard ≤ N}
          Dense S ∧ IsGδ S),
        ENNReal.ofReal a := by
  refine le_antisymm ?_ (iInf_generic_bound_sampledRecord_le_mdim T hsum)
  rw [mdim_eq_iInf_generic_finiteDegree_sampledRecord T hsum]
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨N, hdense, hgd⟩ => ?_
  have hres : {f : C(UnitSuspension T, unitInterval) |
      HasFiniteDegree (sampledRecord T a f)} ∈ residual C(UnitSuspension T, unitInterval) :=
    mem_residual.mpr ⟨_, fun f hf => ⟨N, hf⟩, hgd, hdense⟩
  exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le hres le_rfl))

/-- **Theorem C (full sampling characterization):** For every compact metric homeomorphism
`(X, T)`, `mdim T` equals:
1. the infimum of sampling rates `a > 0` admitting a continuous scalar observable on
   `UnitSuspension T` with finite degree (`HasFiniteDegree`),
2. the infimum of sampling rates `a > 0` at which finite degree holds generically (on a residual
   set, and indeed with a uniform dense `G_δ` fibre bound),
3. the infimum of sampling rates `a > 0` admitting a continuous scalar observable with every
   individual fibre finite.
In `ℝ≥0∞`, the infimum over an empty set of rates is `⊤`. -/
theorem theoremC_sampling_characterization {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) =
      (⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ f : C(UnitSuspension T, unitInterval),
          HasFiniteDegree (sampledRecord T a f)),
        ENNReal.ofReal a) ∧
    mdim (T : X → X) =
      (⨅ (a : ℝ) (_ : 0 < a)
        (_ : {f : C(UnitSuspension T, unitInterval) |
          HasFiniteDegree (sampledRecord T a f)} ∈ residual C(UnitSuspension T, unitInterval)),
        ENNReal.ofReal a) ∧
    mdim (T : X → X) =
      (⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ f : C(UnitSuspension T, unitInterval),
          ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Finite),
        ENNReal.ofReal a) :=
  ⟨mdim_eq_iInf_finiteDegree_sampledRecord T hsum,
   mdim_eq_iInf_generic_finiteDegree_sampledRecord T hsum,
   mdim_eq_iInf_finite_to_one_sampledRecord T hsum⟩

/-! ### 3. Countable union of closed invariant subsystems (Theorem D) -/

/-- Restriction of a homeomorphism `T : X ≃ₜ X` to a two-sided `T`-invariant subset `A`
(`∀ x, T x ∈ A ↔ x ∈ A`). -/
def restrictHomeomorph {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    {A : Set X} (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A) : A ≃ₜ A where
  toFun x := ⟨T x.1, (hinv x.1).mpr x.2⟩
  invFun x := ⟨T.symm x.1, (hinv (T.symm x.1)).mp (by simp [x.2])⟩
  left_inv x := Subtype.ext (T.left_inv x.1)
  right_inv x := Subtype.ext (T.right_inv x.1)
  continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma restrictHomeomorph_zpow_val {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    {A : Set X} (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A) (k : ℤ) (x : A) :
    (((restrictHomeomorph T hinv ^ k) x : A) : X) = (T ^ k) x.1 := by
  induction k using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
    rfl

/-- Continuous injective flow-equivariant inclusion of the unit suspension of a two-sided
invariant subsystem `(A, T|_A)` into `UnitSuspension T`. -/
def suspIncl {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    {A : Set X} (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A) :
    UnitSuspension (restrictHomeomorph T hinv) → UnitSuspension T :=
  fun w => Quotient.lift (fun p : A × ℝ => UnitSuspension.ofProd T (p.1.1, p.2))
    (fun p q (h : (suspSetoid (restrictHomeomorph T hinv)).r p q) => by
      rcases h with ⟨n, ht, hx⟩
      refine (UnitSuspension.ofProd_eq_iff T).mpr ⟨n, ht, ?_⟩
      rw [← restrictHomeomorph_zpow_val T hinv n p.1, hx])
    w.toQuot

@[simp]
lemma suspIncl_ofProd {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    {A : Set X} (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A) (x : A) (t : ℝ) :
    suspIncl T hinv (UnitSuspension.ofProd (restrictHomeomorph T hinv) (x, t)) =
      UnitSuspension.ofProd T (x.1, t) := rfl

lemma suspIncl_injective {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    {A : Set X} (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A) :
    Function.Injective (suspIncl T hinv) := by
  intro w₁ w₂ heq
  obtain ⟨⟨x₁, t₁⟩, rfl⟩ := UnitSuspension.ofProd_surjective (restrictHomeomorph T hinv) w₁
  obtain ⟨⟨x₂, t₂⟩, rfl⟩ := UnitSuspension.ofProd_surjective (restrictHomeomorph T hinv) w₂
  rw [suspIncl_ofProd, suspIncl_ofProd, UnitSuspension.ofProd_eq_iff] at heq
  rcases heq with ⟨n, ht, hx⟩
  refine (UnitSuspension.ofProd_eq_iff (restrictHomeomorph T hinv)).mpr ⟨n, ht, ?_⟩
  apply Subtype.ext
  rw [restrictHomeomorph_zpow_val T hinv n x₁]
  exact hx

lemma continuous_suspIncl {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {A : Set X} [CompactSpace A] (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A) :
    Continuous (suspIncl T hinv) := by
  refine UnitSuspension.continuous_lift (restrictHomeomorph T hinv) ?_
  have heq : suspIncl T hinv ∘ UnitSuspension.ofProd (restrictHomeomorph T hinv) =
      fun p : A × ℝ => UnitSuspension.ofProd T (p.1.1, p.2) := rfl
  rw [heq]
  exact (UnitSuspension.continuous_ofProd T).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

lemma isClosed_range_suspIncl {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {A : Set X} [CompactSpace A] (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A) :
    IsClosed (Set.range (suspIncl T hinv)) := by
  simpa only [Set.image_univ] using
    (isCompact_univ.image (continuous_suspIncl T hinv)).isClosed

lemma suspIncl_flowAct {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {A : Set X} [CompactSpace A] (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A)
    (u : ℝ) (w : UnitSuspension (restrictHomeomorph T hinv)) :
    suspIncl T hinv ((suspensionFlow (restrictHomeomorph T hinv)).act u w) =
      (suspensionFlow T).act u (suspIncl T hinv w) := by
  obtain ⟨⟨x, t⟩, rfl⟩ := UnitSuspension.ofProd_surjective (restrictHomeomorph T hinv) w
  rfl

lemma sampledRecord_comp_suspIncl {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {A : Set X} [CompactSpace A] (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A)
    (a : ℝ) (f : UnitSuspension T → unitInterval)
    (w : UnitSuspension (restrictHomeomorph T hinv)) :
    sampledRecord (restrictHomeomorph T hinv) a (f ∘ suspIncl T hinv) w =
      sampledRecord T a f (suspIncl T hinv w) := by
  apply CubeShift.ext
  funext j c
  rw [sampledRecord_apply, sampledRecord_apply]
  change f (suspIncl T hinv ((suspensionFlow (restrictHomeomorph T hinv)).act ((j : ℝ) / a) w)) =
    f ((suspensionFlow T).act ((j : ℝ) / a) (suspIncl T hinv w))
  rw [suspIncl_flowAct T hinv]

/-- Precomposition of scalar continuous observables by a homeomorphism between compact metric
spaces is a homeomorphism in the uniform topology. -/
private def precompHomeomorph {Y₁ Y₂ : Type*} [MetricSpace Y₁] [CompactSpace Y₁]
    [MetricSpace Y₂] [CompactSpace Y₂] (e : Y₁ ≃ₜ Y₂) :
    C(Y₂, unitInterval) ≃ₜ C(Y₁, unitInterval) where
  toFun g := g.comp ⟨e, e.continuous⟩
  invFun h := h.comp ⟨e.symm, e.symm.continuous⟩
  left_inv g := by ext y; simp
  right_inv h := by ext y; simp
  continuous_toFun := by
    refine LipschitzWith.continuous (K := 1) fun g₁ g₂ => ?_
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ContinuousMap.dist_le dist_nonneg]
    intro y
    exact ContinuousMap.dist_apply_le_dist (e y)
  continuous_invFun := by
    refine LipschitzWith.continuous (K := 1) fun h₁ h₂ => ?_
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ContinuousMap.dist_le dist_nonneg]
    intro y
    exact ContinuousMap.dist_apply_le_dist (e.symm y)

/-- Pullback of continuous scalar observables along `suspIncl` from `UnitSuspension T` to
`UnitSuspension (T|_A)` is a continuous open surjection. -/
theorem suspPullback_continuous_open_surjection {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {A : Set X} [CompactSpace A] (hinv : ∀ x : X, T x ∈ A ↔ x ∈ A) :
    let pull : C(UnitSuspension T, unitInterval) →
        C(UnitSuspension (restrictHomeomorph T hinv), unitInterval) :=
      fun f => f.comp ⟨suspIncl T hinv, continuous_suspIncl T hinv⟩
    Continuous pull ∧ IsOpenMap pull ∧ Function.Surjective pull := by
  intro pull
  let F : Set (UnitSuspension T) := Set.range (suspIncl T hinv)
  have hF_closed : IsClosed F := isClosed_range_suspIncl T hinv
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF_closed.isCompact
  let eEquiv : UnitSuspension (restrictHomeomorph T hinv) ≃ F :=
    Equiv.ofInjective (suspIncl T hinv) (suspIncl_injective T hinv)
  have he_cont : Continuous eEquiv :=
    (continuous_suspIncl T hinv).subtype_mk fun w => Set.mem_range_self w
  let e : UnitSuspension (restrictHomeomorph T hinv) ≃ₜ F :=
    he_cont.homeoOfEquivCompactToT2
  let hpre := precompHomeomorph e
  have hfac : pull = hpre ∘ (fun f : C(UnitSuspension T, unitInterval) => f.restrict F) := by
    funext f
    ext w
    rfl
  obtain ⟨hrc, hro, hrs⟩ := restrict_unitInterval_continuous_open_surjection hF_closed
  rw [hfac]
  exact ⟨hpre.continuous.comp hrc, hpre.isOpenMap.comp hro, hpre.surjective.comp hrs⟩

/-- **Theorem D (countable union of closed invariant subsystems):**
If a compact metric homeomorphism `(X, T)` is a countable union of closed two-sided `T`-invariant
subsystems `A i`, then its mean topological dimension equals the supremum of theirs:
`mdim T = ⨆ i, mdim (T|_{A i})`. -/
theorem mdim_eq_iSup_of_countable_closed_union {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {ι : Type*} [Countable ι]
    (A : ι → Set X) (hclosed : ∀ i, IsClosed (A i))
    (hinv : ∀ i x, T x ∈ A i ↔ x ∈ A i)
    (hcover : (⋃ i, A i) = Set.univ)
    (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) = ⨆ i : ι, mdim (restrictHomeomorph T (hinv i) : A i → A i) := by
  let k0 : ℝ≥0∞ := ⨆ i : ι, mdim (restrictHomeomorph T (hinv i) : A i → A i)
  have hge : k0 ≤ mdim (T : X → X) := by
    refine iSup_le fun i => ?_
    have hmaps : Set.MapsTo (T : X → X) (A i) (A i) := fun x hx => (hinv i x).mpr hx
    exact mdim_restrict_le T.continuous hmaps
  refine le_antisymm ?_ hge
  change mdim (T : X → X) ≤ k0
  by_cases htop : k0 = ⊤
  · rw [htop]; exact le_top
  let k : ℝ := k0.toReal
  have hk_nn : 0 ≤ k := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal htop]
  refine ennreal_le_ofReal_of_forall_irrational_gt hk_nn fun a ha_irr hka => ?_
  have ha_pos : 0 < a := lt_of_le_of_lt hk_nn hka
  -- For each i : ι, construct a dense G_δ set G i of observables on UnitSuspension T
  -- whose pullback to UnitSuspension (T|_{A i}) has finite sampled-record fibres.
  have hGi_exists : ∀ i : ι, ∃ G : Set C(UnitSuspension T, unitInterval),
      Dense G ∧ IsGδ G ∧
      ∀ f ∈ G, ∀ z : CubeShift 1,
        (sampledRecord T a f ⁻¹' {z} ∩ Set.range (suspIncl T (hinv i))).Finite := by
    intro i
    have : CompactSpace (A i) := isCompact_iff_compactSpace.mp (hclosed i).isCompact
    by_cases hne : (A i).Nonempty
    · have : Nonempty (A i) := hne.to_subtype
      let Ti := restrictHomeomorph T (hinv i)
      have hmdim_i_lt : mdim (Ti : A i → A i) < ENNReal.ofReal a := by
        have hle : mdim (Ti : A i → A i) ≤ k0 := le_iSup (fun j =>
          mdim (restrictHomeomorph T (hinv j) : A j → A j)) i
        have hk0_lt : k0 < ENNReal.ofReal a := by
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hka
        exact lt_of_le_of_lt hle hk0_lt
      let N : ℕ := Nat.floor (a / (a - (mdim (Ti : A i → A i)).toReal))
      let Ri : Set C(UnitSuspension Ti, unitInterval) :=
        {g | ∀ z : CubeShift 1, (sampledRecord Ti a g ⁻¹' {z}).encard ≤ N}
      have hRi : Dense Ri ∧ IsGδ Ri :=
        dense_isGδ_sampledRecord_fiber_le Ti ha_irr hmdim_i_lt hsum
      let pull : C(UnitSuspension T, unitInterval) → C(UnitSuspension Ti, unitInterval) :=
        fun f => f.comp ⟨suspIncl T (hinv i), continuous_suspIncl T (hinv i)⟩
      obtain ⟨hpull_cont, hpull_open, _⟩ :=
        suspPullback_continuous_open_surjection T (hinv i)
      refine ⟨pull ⁻¹' Ri, hRi.1.preimage hpull_open, hRi.2.preimage hpull_cont, ?_⟩
      intro f hf z
      have hsub_eq :
          sampledRecord T a f ⁻¹' {z} ∩ Set.range (suspIncl T (hinv i)) =
            suspIncl T (hinv i) '' (sampledRecord Ti a (pull f) ⁻¹' {z}) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range,
          Set.mem_image]
        constructor
        · rintro ⟨hyz, ⟨w, rfl⟩⟩
          refine ⟨w, ?_, rfl⟩
          have heq := sampledRecord_comp_suspIncl T (hinv i) a f w
          exact heq.trans hyz
        · rintro ⟨w, hwz, rfl⟩
          have heq := sampledRecord_comp_suspIncl T (hinv i) a f w
          exact ⟨heq.symm.trans hwz, ⟨w, rfl⟩⟩
      rw [hsub_eq]
      exact (Set.finite_of_encard_le_coe (hf z)).image _
    · refine ⟨Set.univ, dense_univ, IsGδ.univ, fun _ _ z => ?_⟩
      have hempty : Set.range (suspIncl T (hinv i)) = ∅ := by
        ext y
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro w _
        obtain ⟨⟨x, _⟩, _⟩ := UnitSuspension.ofProd_surjective (restrictHomeomorph T (hinv i)) w
        exact hne ⟨x.1, x.2⟩
      simp [hempty]
  choose G hG_dense hG_gd hG_fin using hGi_exists
  -- Category theorem supplies f ∈ ⋂ i, G i.
  have hInter_dense : Dense (⋂ i : ι, G i) := dense_iInter_of_Gδ hG_gd hG_dense
  have : Nonempty C(UnitSuspension T, unitInterval) :=
    ⟨ContinuousMap.const (UnitSuspension T) (0 : unitInterval)⟩
  obtain ⟨f, hf⟩ := hInter_dense.nonempty
  have hf_mem : ∀ i : ι, f ∈ G i := Set.mem_iInter.mp hf
  -- Every fibre of sampledRecord T a f is a countable union of finite sets, hence countable.
  have hsusp_cover : (⋃ i : ι, Set.range (suspIncl T (hinv i))) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨⟨x, t⟩, rfl⟩ := UnitSuspension.ofProd_surjective T y
    have hx : x ∈ ⋃ i : ι, A i := hcover.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    exact ⟨i, UnitSuspension.ofProd (restrictHomeomorph T (hinv i)) (⟨x, hxi⟩, t), rfl⟩
  have hcnt : ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Countable := by
    intro z
    have hsplit : sampledRecord T a f ⁻¹' {z} =
        ⋃ i : ι, (sampledRecord T a f ⁻¹' {z} ∩ Set.range (suspIncl T (hinv i))) := by
      rw [← Set.inter_iUnion, hsusp_cover, Set.inter_univ]
    rw [hsplit]
    exact Set.countable_iUnion fun i => (hG_fin i f (hf_mem i) z).countable
  exact mdim_le_of_countable_to_one_sampledRecord T ha_pos f.continuous hcnt

/-- `ℕ`-indexed specialization of Theorem D. -/
theorem mdim_eq_iSup_of_closed_union_nat {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (A : ℕ → Set X) (hclosed : ∀ n, IsClosed (A n))
    (hinv : ∀ n x, T x ∈ A n ↔ x ∈ A n)
    (hcover : (⋃ n, A n) = Set.univ)
    (hsum : CountableClosedSumDim.{0}) :
    mdim (T : X → X) = ⨆ n : ℕ, mdim (restrictHomeomorph T (hinv n) : A n → A n) :=
  mdim_eq_iSup_of_countable_closed_union T A hclosed hinv hcover hsum

/-! ### 4. Generic injectivity and three-regime summary (`record_regimes`) -/

/-- **Generic injectivity for `2 * mdim T < d`:**
If `(X, T)` has the marker property and `2 * mdim T < d`, then the continuous `d`-channel
observables whose two-sided orbit record is injective form a dense `G_δ` subset of
`C(X, Fin d → unitInterval)`. -/
theorem dense_isGδ_orbitRecord_injective {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T) {d : ℕ}
    (h2mdim : 2 * mdim (T : X → X) < (d : ℝ≥0∞))
    (hsum : CountableClosedSumDim.{0}) :
    let S : Set C(X, Fin d → unitInterval) :=
      {f | Function.Injective (orbitRecord T f)}
    Dense S ∧ IsGδ S := by
  intro S
  have hmdim_ne_top : mdim (T : X → X) ≠ ⊤ := by
    intro htop
    rw [htop] at h2mdim
    have h2top : (2 : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.mul_top (by norm_num)
    rw [h2top] at h2mdim
    exact not_top_lt h2mdim
  have h2_ne_top : 2 * mdim (T : X → X) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hmdim_ne_top
  let k : ℝ := (mdim (T : X → X)).toReal
  have hk_nn : 0 ≤ k := ENNReal.toReal_nonneg
  have h2k_lt_d : 2 * k < (d : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal h2_ne_top (ENNReal.natCast_ne_top d)).mpr h2mdim
    rw [ENNReal.toReal_mul] at h
    simpa [k] using h
  have hk_lt_d : k < (d : ℝ) := by linarith
  have hmdim_lt_d : mdim (T : X → X) < (d : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hmdim_ne_top, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hk_lt_d
  have hfloor_eq_one : Nat.floor ((d : ℝ) / ((d : ℝ) - k)) = 1 := by
    have hdk_pos : 0 < (d : ℝ) - k := sub_pos.mpr hk_lt_d
    have hge1 : (1 : ℝ) ≤ (d : ℝ) / ((d : ℝ) - k) := (one_le_div hdk_pos).mpr (by linarith)
    have hlt2 : (d : ℝ) / ((d : ℝ) - k) < 2 := (div_lt_iff₀ hdk_pos).mpr (by linarith)
    have h1 : 1 ≤ Nat.floor ((d : ℝ) / ((d : ℝ) - k)) := Nat.le_floor hge1
    have h2 : Nat.floor ((d : ℝ) / ((d : ℝ) - k)) < 2 :=
      (Nat.floor_lt (by linarith)).mpr (by norm_num; exact hlt2)
    omega
  have hA := dense_isGδ_orbitRecord_fiber_le T hmark hmdim_lt_d hsum
  have hEq : S = {f : C(X, Fin d → unitInterval) |
      ∀ z : CubeShift d, (orbitRecord T f ⁻¹' {z}).encard ≤
        Nat.floor ((d : ℝ) / ((d : ℝ) - (mdim (T : X → X)).toReal))} := by
    change S = {f : C(X, Fin d → unitInterval) |
      ∀ z : CubeShift d, (orbitRecord T f ⁻¹' {z}).encard ≤
        Nat.floor ((d : ℝ) / ((d : ℝ) - k))}
    rw [hfloor_eq_one]
    ext f
    simp only [S, Set.mem_ofPred_eq, Nat.cast_one, Set.encard_le_one_iff]
    constructor
    · intro hinj z x₁ x₂ hx₁ hx₂
      exact hinj (hx₁.trans hx₂.symm)
    · intro hsub x₁ x₂ heq
      exact hsub (orbitRecord T f x₁) x₁ x₂ rfl heq.symm
  rwa [hEq]

/-- **Three-regime summary for `d`-channel orbit records (`record_regimes`):**
For a compact metric homeomorphism `(X, T)` with the marker property and any channel count `d : ℕ`:
1. **Below the rate (`d < mdim T`):** No continuous equivariant countable-to-one `d`-channel map
   `X → CubeShift d` exists (and in particular no continuous `d`-channel observable yields a
   countable-to-one two-sided orbit record).
2. **Above the rate (`mdim T < d`):** A generic continuous `d`-channel observable has every orbit
   record fibre finite of cardinality at most `⌊d / (d - mdim T)⌋`.
3. **Above twice the rate (`2 * mdim T < d`):** A generic continuous `d`-channel observable has an
   injective orbit record. -/
theorem record_regimes {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T)
    (hsum : CountableClosedSumDim.{0}) (d : ℕ) :
    ((d : ℝ≥0∞) < mdim (T : X → X) →
      ¬ ∃ π : X → CubeShift d, Continuous π ∧ π ∘ (T : X → X) = cubeShift d ∘ π ∧
          ∀ z : CubeShift d, (π ⁻¹' {z}).Countable) ∧
    (mdim (T : X → X) < (d : ℝ≥0∞) →
      let N : ℕ := Nat.floor ((d : ℝ) / ((d : ℝ) - (mdim (T : X → X)).toReal))
      let S : Set C(X, Fin d → unitInterval) :=
        {f | ∀ z : CubeShift d,
          (orbitRecord T f ⁻¹' {z}).Finite ∧ (orbitRecord T f ⁻¹' {z}).ncard ≤ N}
      Dense S ∧ IsGδ S) ∧
    (2 * mdim (T : X → X) < (d : ℝ≥0∞) →
      let S : Set C(X, Fin d → unitInterval) :=
        {f | Function.Injective (orbitRecord T f)}
      Dense S ∧ IsGδ S) :=
  ⟨fun hgt => not_exists_countable_to_one_cubeShift T.continuous hgt,
   fun hlt => dense_isGδ_orbitRecord_fiber_finite_ncard_le T hmark hlt hsum,
   fun h2lt => dense_isGδ_orbitRecord_injective T hmark h2lt hsum⟩

end

end Unification.MeanDimensionSampling
