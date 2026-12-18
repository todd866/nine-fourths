import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Mean topological dimension of a compact dynamical system

Defines the mean topological dimension `mdim T : ℝ≥0∞` of a continuous self-map `T : X → X` on a
compact metric space `X` via finite open covers and dynamical cover order, and proves its first
structural properties: existence of admissible dynamical covers, monotonicity in horizon and
antitonicity in scale, vanishing on finite spaces and on spaces of finite covering dimension,
monotonicity under restriction to invariant subsystems, and invariance under topological conjugacy.

## Definitions

- `IsFiniteOpenCover U`: `U : Finset (Set X)` consists of open sets whose union is `Set.univ`.
- `coverOrd U : ℕ`: the supremum over `x : X` of `Set.ncard {s : Set X | s ∈ U ∧ x ∈ s}`, minus
  one.
- `IsDynAdmissible T n δ U`: every `s ∈ U` satisfies `Metric.diam (T^[j] '' s) < δ` for all
  `j < n`.
- `dynOrd T n δ : ℕ`: the infimum of `coverOrd U` over all finite open covers `U` satisfying
  `IsDynAdmissible T n δ U`.
- `mdimAt T δ : ℝ≥0∞`: the infimum over `n ≥ 1` of `(dynOrd T n δ : ℝ≥0∞) / n`.
- `mdim T : ℝ≥0∞`: the supremum over `δ > 0` of `mdimAt T δ`.
- `HasCoverDimLE X m`: for every `δ > 0`, there is a finite open cover of `X` whose members all
  have diameter strictly below `δ` and whose cover order is at most `m`.

## Proved results

- **A (Existence):** For every `n : ℕ` and `δ > 0`, a continuous map `T` on a compact metric
  space has a finite open cover satisfying `IsDynAdmissible T n δ`
  (`exists_dynAdmissible_cover`), so `dynOrd T n δ` is attained (`exists_dynOrd_eq`).
- **B (Monotonicity):** `dynOrd T n δ` is antitone in `δ > 0` (`dynOrd_anti_diam`,
  `dynOrd_antitoneOn_diam`) and monotone in `n` (`dynOrd_mono_time`, `dynOrd_monotone_time`).
- **C (Finite systems):** If `X` is finite then `dynOrd T n δ = 0` for all `n` and `δ > 0`
  (`dynOrd_eq_zero_of_finite`), hence `mdim T = 0` (`mdim_eq_zero_of_finite`).
- **D (Finite covering dimension):** Under `HasCoverDimLE X m`, uniform continuity of the iterates
  `T^[j]` for `j < n` gives `dynOrd T n δ ≤ m` for all `n` and `δ > 0`
  (`dynOrd_le_of_hasCoverDimLE`), hence `mdim T = 0` (`mdim_eq_zero_of_hasCoverDimLE`).
- **E (Subsystems):** If `Y : Set X` is `T`-invariant (`Set.MapsTo T Y Y`), restricting covers
  along `Subtype.val` neither increases cover order nor orbit diameters, giving
  `dynOrd (hinv.restrict T Y Y) n δ ≤ dynOrd T n δ` (`dynOrd_restrict_le`) and
  `mdim (hinv.restrict T Y Y) ≤ mdim T` (`mdim_restrict_le`). In particular, every closed
  `T`-invariant subset `Y` is a compact subsystem (`IsClosed.isCompact`) with mean dimension at
  most `mdim T`.
- **F (Conjugacy):** If `h : X ≃ₜ X'` is a homeomorphism with `h ∘ T = T' ∘ h`, then
  `mdim T = mdim T'` (`mdim_eq_of_homeomorph`). More generally, any continuous injective
  equivariant map `f : X → X'` between compact metric spaces satisfies `mdim T ≤ mdim T'`
  (`mdim_le_of_continuous_injective`).

## Scope and omissions

Taking the supremum over `δ > 0` of the infimum over `n ≥ 1` of `dynOrd T n δ / n` matches the
classical definition once subadditivity is known, while avoiding the subadditive limit here.
Subadditivity of `dynOrd` and the exact value of `mdim` on cubical shifts are not proved in this
file and are left for subsequent stages.

**THESIS.** A system has a positive rate only if it supplies new directions per unit time without
limit; by `mdim_eq_zero_of_hasCoverDimLE`, no system of finite covering dimension does, so every
finite model of a fluid or a brain has rate zero.
-/

namespace Unification.MeanDimension

open scoped ENNReal

noncomputable section

/-! ### 1. Finite open covers and cover order -/

/-- A finite open cover of `X`: a finite set of open subsets whose union is `Set.univ`. -/
def IsFiniteOpenCover {X : Type*} [TopologicalSpace X] (U : Finset (Set X)) : Prop :=
  (∀ s ∈ U, IsOpen s) ∧ (⋃ s ∈ U, s) = Set.univ

lemma IsFiniteOpenCover.exists_mem {X : Type*} [TopologicalSpace X] {U : Finset (Set X)}
    (hU : IsFiniteOpenCover U) (x : X) : ∃ s ∈ U, x ∈ s := by
  have hx : x ∈ (⋃ s ∈ U, s) := by
    rw [hU.2]
    exact Set.mem_univ x
  simpa only [Set.mem_iUnion, exists_prop] using hx

/-- The order of a finite family of subsets `U`: the largest number of members containing a common
point, minus one (in `ℕ`, so `0` when every point belongs to at most one member). -/
def coverOrd {X : Type*} (U : Finset (Set X)) : ℕ :=
  (⨆ x : X, Set.ncard {s : Set X | s ∈ U ∧ x ∈ s}) - 1

lemma pointMult_eq_filter_card {X : Type*} (U : Finset (Set X)) (x : X) :
    Set.ncard {s : Set X | s ∈ U ∧ x ∈ s} =
      (by classical exact (U.filter (fun s => x ∈ s)).card) := by
  classical
  have hset : {s : Set X | s ∈ U ∧ x ∈ s} = ↑(U.filter (fun s => x ∈ s)) := by
    ext s
    simp
  rw [hset, Set.ncard_coe_finset]

lemma pointMult_le_card {X : Type*} (U : Finset (Set X)) (x : X) :
    Set.ncard {s : Set X | s ∈ U ∧ x ∈ s} ≤ U.card := by
  classical
  rw [pointMult_eq_filter_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma bddAbove_range_pointMult {X : Type*} (U : Finset (Set X)) :
    BddAbove (Set.range fun x : X => Set.ncard {s : Set X | s ∈ U ∧ x ∈ s}) :=
  ⟨U.card, by rintro _ ⟨x, rfl⟩; exact pointMult_le_card U x⟩

lemma coverOrd_le_iff {X : Type*} (U : Finset (Set X)) (m : ℕ) :
    coverOrd U ≤ m ↔ ∀ x : X, Set.ncard {s : Set X | s ∈ U ∧ x ∈ s} ≤ m + 1 := by
  unfold coverOrd
  rw [Nat.sub_le_iff_le_add]
  rcases isEmpty_or_nonempty X with hE | hN
  · simp only [ciSup_of_empty, Nat.bot_eq_zero, zero_le, true_iff]
    intro x
    exact hE.elim x
  · exact ciSup_le_iff (bddAbove_range_pointMult U)

lemma pointMult_le_coverOrd_add_one {X : Type*} (U : Finset (Set X)) (x : X) :
    Set.ncard {s : Set X | s ∈ U ∧ x ∈ s} ≤ coverOrd U + 1 :=
  (coverOrd_le_iff U (coverOrd U)).mp le_rfl x

lemma isFiniteOpenCover_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : Y → X} (hg : Continuous g) {U : Finset (Set X)} (hU : IsFiniteOpenCover U) :
    IsFiniteOpenCover (by classical exact U.image (fun s => g ⁻¹' s)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    exact (hU.1 s hs).preimage hg
  · ext y
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨s, hs, hys⟩ := hU.exists_mem (g y)
    exact ⟨g ⁻¹' s, Finset.mem_image_of_mem _ hs, hys⟩

lemma coverOrd_preimage_le {X Y : Type*} (g : Y → X) (U : Finset (Set X)) :
    coverOrd (by classical exact U.image (fun s => g ⁻¹' s)) ≤ coverOrd U := by
  classical
  rw [coverOrd_le_iff]
  intro y
  rw [pointMult_eq_filter_card]
  have hsub :
      (U.image (fun s => g ⁻¹' s)).filter (fun t => y ∈ t) ⊆
        (U.filter (fun s => g y ∈ s)).image (fun s => g ⁻¹' s) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rcases Finset.mem_image.mp ht.1 with ⟨s, hs, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, ht.2⟩)
  calc
    ((U.image (fun s => g ⁻¹' s)).filter (fun t => y ∈ t)).card
        ≤ ((U.filter (fun s => g y ∈ s)).image (fun s => g ⁻¹' s)).card :=
          Finset.card_le_card hsub
    _ ≤ (U.filter (fun s => g y ∈ s)).card := Finset.card_image_le
    _ = Set.ncard {s : Set X | s ∈ U ∧ g y ∈ s} := (pointMult_eq_filter_card U (g y)).symm
    _ ≤ coverOrd U + 1 := pointMult_le_coverOrd_add_one U (g y)

/-! ### 2. Dynamical admissibility, dynamical order, and mean dimension -/

/-- A finite family `U` is dynamically admissible at horizon `n` and tolerance `δ` if every iterate
`T^[j] '' s` for `s ∈ U` and `j < n` has diameter strictly less than `δ`. -/
def IsDynAdmissible {X : Type*} [MetricSpace X] (T : X → X) (n : ℕ) (δ : ℝ)
    (U : Finset (Set X)) : Prop :=
  ∀ s ∈ U, ∀ j < n, Metric.diam (T^[j] '' s) < δ

/-- The least cover order over all finite open covers of `X` that are dynamically admissible at
`(n, δ)`. -/
def dynOrd {X : Type*} [MetricSpace X] (T : X → X) (n : ℕ) (δ : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset (Set X), IsFiniteOpenCover U ∧ IsDynAdmissible T n δ U ∧ coverOrd U = k}

/-- The scale-`δ` mean dimension rate: infimum over `n ≥ 1` of `dynOrd T n δ / n`. -/
def mdimAt {X : Type*} [MetricSpace X] (T : X → X) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n), (dynOrd T n δ : ℝ≥0∞) / (n : ℝ≥0∞)

/-- The mean topological dimension of `(X, T)`: supremum over `δ > 0` of `mdimAt T δ`. -/
def mdim {X : Type*} [MetricSpace X] (T : X → X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), mdimAt T δ

lemma dynOrd_le_coverOrd {X : Type*} [MetricSpace X] {T : X → X} {n : ℕ} {δ : ℝ}
    {U : Finset (Set X)} (hcov : IsFiniteOpenCover U) (hadm : IsDynAdmissible T n δ U) :
    dynOrd T n δ ≤ coverOrd U :=
  Nat.sInf_le ⟨U, hcov, hadm, rfl⟩

lemma mdimAt_le_div {X : Type*} [MetricSpace X] (T : X → X) (δ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    mdimAt T δ ≤ (dynOrd T n δ : ℝ≥0∞) / (n : ℝ≥0∞) :=
  iInf₂_le n hn

lemma mdimAt_le_mdim {X : Type*} [MetricSpace X] (T : X → X) {δ : ℝ} (hδ : 0 < δ) :
    mdimAt T δ ≤ mdim T :=
  le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ) => mdimAt T δ) δ hδ

/-! ### 3. Existence of admissible dynamical covers (A) -/

/-- **Existence (A):** On a compact metric space, every continuous self-map `T` has a finite open
cover dynamically admissible at `(n, δ)` for every `n : ℕ` and `δ > 0`. -/
theorem exists_dynAdmissible_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Set X), IsFiniteOpenCover U ∧ IsDynAdmissible T n δ U := by
  classical
  have hδ3 : 0 < δ / 3 := by positivity
  let V : X → Set X := fun x => ⋂ j : Fin n, (T^[j.val]) ⁻¹' Metric.ball (T^[j.val] x) (δ / 3)
  have hV_open : ∀ x : X, IsOpen (V x) := fun x =>
    isOpen_iInter_of_finite fun j => Metric.isOpen_ball.preimage (hT.iterate j.val)
  have hV_mem : ∀ x : X, x ∈ V x := fun x =>
    Set.mem_iInter.mpr fun j => Metric.mem_ball_self hδ3
  have hV_cover : (Set.univ : Set X) ⊆ ⋃ x : X, V x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, hV_mem x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open hV_cover
  refine ⟨t.image V, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact hV_open x
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x hx
    have hx' := ht hx
    simp only [Set.mem_iUnion, exists_prop] at hx' ⊢
    rcases hx' with ⟨y, hy, hxy⟩
    exact ⟨V y, Finset.mem_image_of_mem V hy, hxy⟩
  · intro s hs j hj
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    have hsub : T^[j] '' V x ⊆ Metric.ball (T^[j] x) (δ / 3) := by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_iInter.mp hy ⟨j, hj⟩
    have hle : Metric.diam (T^[j] '' V x) ≤ Metric.diam (Metric.ball (T^[j] x) (δ / 3)) :=
      Metric.diam_mono hsub Metric.isBounded_ball
    have hball : Metric.diam (Metric.ball (T^[j] x) (δ / 3)) ≤ 2 * (δ / 3) :=
      Metric.diam_ball (div_nonneg (le_of_lt hδ) (by norm_num))
    linarith

/-- On a compact metric space, the set of cover orders of admissible covers at `(n, δ)` is nonempty
for every `n : ℕ` and `δ > 0`, so `dynOrd T n δ` is achieved by an explicit admissible cover. -/
theorem exists_dynOrd_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Set X), IsFiniteOpenCover U ∧ IsDynAdmissible T n δ U ∧
      coverOrd U = dynOrd T n δ := by
  obtain ⟨U₀, hcov₀, hadm₀⟩ := exists_dynAdmissible_cover hT n hδ
  have hne :
      {k : ℕ | ∃ U : Finset (Set X),
          IsFiniteOpenCover U ∧ IsDynAdmissible T n δ U ∧ coverOrd U = k}.Nonempty :=
    ⟨coverOrd U₀, U₀, hcov₀, hadm₀, rfl⟩
  exact Nat.sInf_mem hne

/-! ### 4. Monotonicity of `dynOrd` (B) -/

/-- **Antitonicity in scale (B1):** Larger tolerance yields a smaller or equal dynamical order. -/
theorem dynOrd_anti_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {n : ℕ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    dynOrd T n δ₂ ≤ dynOrd T n δ₁ := by
  obtain ⟨U, hcov, hadm, hord⟩ := exists_dynOrd_eq hT n hδ₁
  rw [← hord]
  exact dynOrd_le_coverOrd hcov fun s hs j hj => lt_of_lt_of_le (hadm s hs j hj) hδ

/-- `dynOrd T n` is antitone on `(0, ∞)`. -/
theorem dynOrd_antitoneOn_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (n : ℕ) :
    AntitoneOn (dynOrd T n) (Set.Ioi 0) :=
  fun _ hδ₁ _ _ hδ => dynOrd_anti_diam hT hδ₁ hδ

/-- **Monotonicity in horizon (B2):** Longer time horizon yields a larger or equal dynamical
order. -/
theorem dynOrd_mono_time {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {δ : ℝ} (hδ : 0 < δ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    dynOrd T n₁ δ ≤ dynOrd T n₂ δ := by
  obtain ⟨U, hcov, hadm, hord⟩ := exists_dynOrd_eq hT n₂ hδ
  rw [← hord]
  exact dynOrd_le_coverOrd hcov fun s hs j hj => hadm s hs j (lt_of_lt_of_le hj hn)

/-- `dynOrd T · δ` is monotone in the horizon `n` for every `δ > 0`. -/
theorem dynOrd_monotone_time {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {δ : ℝ} (hδ : 0 < δ) :
    Monotone (fun n => dynOrd T n δ) :=
  fun _ _ hn => dynOrd_mono_time hT hδ hn

/-- `mdimAt T δ` is antitone in `δ > 0`. -/
theorem mdimAt_anti_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    mdimAt T δ₂ ≤ mdimAt T δ₁ := by
  refine iInf₂_mono fun n _ => ?_
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (dynOrd_anti_diam hT hδ₁ hδ)) _

/-! ### 5. Finite systems (C) -/

/-- **Finite systems (C):** If `X` is finite, every point singleton is open and has zero orbit
diameter, so `dynOrd T n δ = 0` for all `n` and `δ > 0`. -/
theorem dynOrd_eq_zero_of_finite {X : Type*} [MetricSpace X] [Finite X]
    (T : X → X) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    dynOrd T n δ = 0 := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let U : Finset (Set X) := Finset.univ.image (fun x : X => ({x} : Set X))
  have hcov : IsFiniteOpenCover U := by
    refine ⟨?_, ?_⟩
    · intro s _
      exact isOpen_discrete s
    · ext x
      simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
      exact ⟨{x}, Finset.mem_image_of_mem _ (Finset.mem_univ x), Set.mem_singleton x⟩
  have hadm : IsDynAdmissible T n δ U := by
    intro s hs j _
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    rw [Set.image_singleton, Metric.diam_singleton]
    exact hδ
  have hord : coverOrd U ≤ 0 := by
    rw [coverOrd_le_iff]
    intro x
    have hsub : {s : Set X | s ∈ U ∧ x ∈ s} ⊆ {{x}} := by
      rintro s ⟨hs, hxs⟩
      rcases Finset.mem_image.mp hs with ⟨y, _, rfl⟩
      have hxy : x = y := Set.mem_singleton_iff.mp hxs
      rw [hxy]
      exact Set.mem_singleton ({y} : Set X)
    calc
      Set.ncard {s : Set X | s ∈ U ∧ x ∈ s} ≤ Set.ncard ({{x}} : Set (Set X)) :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  exact Nat.eq_zero_of_le_zero ((dynOrd_le_coverOrd hcov hadm).trans hord)

/-- Every dynamical system on a finite metric space has mean dimension `0`. -/
theorem mdim_eq_zero_of_finite {X : Type*} [MetricSpace X] [Finite X] (T : X → X) :
    mdim T = 0 := by
  unfold mdim
  refine iSup₂_eq_bot.mpr fun δ hδ => ?_
  refine le_antisymm ?_ bot_le
  calc
    mdimAt T δ ≤ (dynOrd T 1 δ : ℝ≥0∞) / (1 : ℕ) := mdimAt_le_div T δ le_rfl
    _ = 0 := by simp [dynOrd_eq_zero_of_finite T 1 hδ]

/-! ### 6. Finite covering dimension implies zero mean dimension (D) -/

/-- `X` has covering dimension at most `m` if every tolerance `δ > 0` has a finite open cover whose
members all have diameter strictly below `δ` and whose cover order is at most `m`. -/
def HasCoverDimLE (X : Type*) [MetricSpace X] (m : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ U : Finset (Set X),
    IsFiniteOpenCover U ∧ (∀ s ∈ U, Metric.diam s < δ) ∧ coverOrd U ≤ m

/-- Uniform continuity of finitely many iterates `T^[j]` (`j < n`) on a compact metric space gives
a single mesh `η > 0` controlling all of them simultaneously. -/
private lemma exists_mesh_for_iterates {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ j < n, ∀ x y : X, dist x y < η → dist (T^[j] x) (T^[j] y) < δ := by
  induction n with
  | zero =>
    exact ⟨1, one_pos, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨η₁, hη₁, h₁⟩ := ih
    have huc : UniformContinuous (T^[k]) :=
      CompactSpace.uniformContinuous_of_continuous (hT.iterate k)
    obtain ⟨η₂, hη₂, h₂⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun j hj x y hxy => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h₁ j hlt x y (lt_of_lt_of_le hxy (min_le_left _ _))
    · exact h₂ (lt_of_lt_of_le hxy (min_le_right _ _))

/-- If `x : ℝ≥0∞` satisfies `x ≤ m / n` for all `n ≥ 1`, then `x = 0`. -/
private lemma ennreal_eq_zero_of_le_nat_div {x : ℝ≥0∞} {m : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → x ≤ (m : ℝ≥0∞) / (n : ℝ≥0∞)) : x = 0 := by
  by_contra hx
  have hx_ne_top : x ≠ ⊤ := by
    have h1 := h 1 le_rfl
    simp only [Nat.cast_one, div_one] at h1
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) h1
  have hx_pos : 0 < x.toReal := ENNReal.toReal_pos hx hx_ne_top
  obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) / x.toReal)
  have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hle : x ≤ (m : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) := h (k + 1) hn1
  have hreal : x.toReal ≤ (m : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have htop : ((m : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top m) (by positivity)
    have hmono := ENNReal.toReal_mono htop hle
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hmono
    exact hmono
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hmul : x.toReal * ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hk_pos).mp hreal
  have hgt : (m : ℝ) < x.toReal * ((k + 1 : ℕ) : ℝ) := by
    have h1 : (m : ℝ) / x.toReal < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have := (div_lt_iff₀ hx_pos).mp h1
    linarith
  linarith

/-- **Finite covering dimension bound (D1):** If `X` has covering dimension at most `m`, then
`dynOrd T n δ ≤ m` for every `n : ℕ` and `δ > 0`. -/
theorem dynOrd_le_of_hasCoverDimLE {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {m : ℕ} (hdim : HasCoverDimLE X m)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    dynOrd T n δ ≤ m := by
  obtain ⟨η, hη, hmesh⟩ := exists_mesh_for_iterates hT n (half_pos hδ)
  obtain ⟨U, hcov, hdiam, hord⟩ := hdim η hη
  have hadm : IsDynAdmissible T n δ U := by
    intro s hs j hj
    have hle : Metric.diam (T^[j] '' s) ≤ δ / 2 := by
      refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hδ)) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hsb : Bornology.IsBounded s := isCompact_univ.isBounded.subset (Set.subset_univ s)
      have hxy : dist x y < η := lt_of_le_of_lt (Metric.dist_le_diam_of_mem hsb hx hy) (hdiam s hs)
      exact le_of_lt (hmesh j hj x y hxy)
    linarith
  exact (dynOrd_le_coverOrd hcov hadm).trans hord

/-- **Finite-dimensional systems have rate zero (D2):** Every continuous dynamical system on a
compact metric space of finite covering dimension has mean topological dimension `0`. -/
theorem mdim_eq_zero_of_hasCoverDimLE {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {m : ℕ} (hdim : HasCoverDimLE X m) :
    mdim T = 0 := by
  unfold mdim
  refine iSup₂_eq_bot.mpr fun δ hδ => ?_
  exact ennreal_eq_zero_of_le_nat_div fun n hn =>
    (mdimAt_le_div T δ hn).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (dynOrd_le_of_hasCoverDimLE hT hdim n hδ)) _)

/-! ### 7. Subsystems (E) -/

/-- Restricting a continuous system to an invariant subset `Y` does not increase dynamical order. -/
theorem dynOrd_restrict_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {Y : Set X} (hinv : Set.MapsTo T Y Y)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    dynOrd (hinv.restrict T Y Y) n δ ≤ dynOrd T n δ := by
  classical
  obtain ⟨U, hcov, hadm, hord⟩ := exists_dynOrd_eq hT n hδ
  let V : Finset (Set Y) := U.image (fun s => ((↑) : Y → X) ⁻¹' s)
  have hVcov : IsFiniteOpenCover V := isFiniteOpenCover_preimage continuous_subtype_val hcov
  have hsem : Function.Semiconj ((↑) : Y → X) (hinv.restrict T Y Y) T :=
    fun y => hinv.val_restrict_apply y
  have hVadm : IsDynAdmissible (hinv.restrict T Y Y) n δ V := by
    intro t ht j hj
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rw [← isometry_subtype_coe.diam_image]
    have hsub : ((↑) : Y → X) '' ((hinv.restrict T Y Y)^[j] '' (((↑) : Y → X) ⁻¹' s)) ⊆
        T^[j] '' s := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y.1, hy, ?_⟩
      exact ((hsem.iterate_right j) y).symm
    have hbd : Bornology.IsBounded (T^[j] '' s) :=
      isCompact_univ.isBounded.subset (Set.subset_univ _)
    exact lt_of_le_of_lt (Metric.diam_mono hsub hbd) (hadm s hs j hj)
  calc
    dynOrd (hinv.restrict T Y Y) n δ ≤ coverOrd V := dynOrd_le_coverOrd hVcov hVadm
    _ ≤ coverOrd U := coverOrd_preimage_le ((↑) : Y → X) U
    _ = dynOrd T n δ := hord

/-- **Subsystems (E):** If `Y : Set X` is `T`-invariant, the restricted system has mean dimension
at most `mdim T`. In particular, this holds for every closed `T`-invariant subset `Y`, which is
itself a compact metric space (`IsClosed.isCompact`). -/
theorem mdim_restrict_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {Y : Set X} (hinv : Set.MapsTo T Y Y) :
    mdim (hinv.restrict T Y Y) ≤ mdim T := by
  refine iSup₂_le fun δ hδ => ?_
  refine le_trans ?_ (mdimAt_le_mdim T hδ)
  refine iInf₂_mono fun n _ => ?_
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (dynOrd_restrict_le hT hinv n hδ)) _

/-! ### 8. Topological conjugacy and embeddings (F) -/

/-- One-sided conjugacy inequality: if `h : X ≃ₜ X'` satisfies `Function.Semiconj h T T'`, then
`mdim T ≤ mdim T'`. -/
theorem mdim_le_of_homeomorph {X X' : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace X'] [CompactSpace X']
    {T : X → X} {T' : X' → X'} (hT' : Continuous T')
    (h : X ≃ₜ X') (hsem : Function.Semiconj h T T') :
    mdim T ≤ mdim T' := by
  classical
  have huc : UniformContinuous h.symm :=
    CompactSpace.uniformContinuous_of_continuous h.symm.continuous
  refine iSup₂_le fun δ hδ => ?_
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.mp huc (δ / 2) (half_pos hδ)
  refine le_trans ?_ (mdimAt_le_mdim T' hη)
  refine iInf₂_mono fun n _ => ?_
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  obtain ⟨V, hVcov, hVadm, hVord⟩ := exists_dynOrd_eq hT' n hη
  let U : Finset (Set X) := V.image (fun s => h ⁻¹' s)
  have hUcov : IsFiniteOpenCover U := isFiniteOpenCover_preimage h.continuous hVcov
  have hUadm : IsDynAdmissible T n δ U := by
    intro t ht j hj
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    have hle : Metric.diam (T^[j] '' (h ⁻¹' s)) ≤ δ / 2 := by
      refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hδ)) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hx' : h (T^[j] x) ∈ T'^[j] '' s := ⟨h x, hx, ((hsem.iterate_right j) x).symm⟩
      have hy' : h (T^[j] y) ∈ T'^[j] '' s := ⟨h y, hy, ((hsem.iterate_right j) y).symm⟩
      have hbd : Bornology.IsBounded (T'^[j] '' s) :=
        isCompact_univ.isBounded.subset (Set.subset_univ _)
      have hdist : dist (h (T^[j] x)) (h (T^[j] y)) < η :=
        lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hx' hy') (hVadm s hs j hj)
      have hback := hη_uc hdist
      simpa only [Homeomorph.symm_apply_apply] using le_of_lt hback
    linarith
  calc
    dynOrd T n δ ≤ coverOrd U := dynOrd_le_coverOrd hUcov hUadm
    _ ≤ coverOrd V := coverOrd_preimage_le h V
    _ = dynOrd T' n η := hVord

/-- **Conjugacy invariance (F):** If `h : X ≃ₜ X'` is a topological conjugacy between compact
metric dynamical systems (`h ∘ T = T' ∘ h`), then `mdim T = mdim T'`. -/
theorem mdim_eq_of_homeomorph {X X' : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace X'] [CompactSpace X']
    {T : X → X} {T' : X' → X'} (hT : Continuous T) (hT' : Continuous T')
    (h : X ≃ₜ X') (hconj : h ∘ T = T' ∘ h) :
    mdim T = mdim T' := by
  have hsem : Function.Semiconj h T T' := fun x => congrFun hconj x
  have hsem' : Function.Semiconj h.symm T' T := by
    intro y
    apply h.injective
    rw [h.apply_symm_apply, hsem (h.symm y), h.apply_symm_apply]
  exact le_antisymm
    (mdim_le_of_homeomorph hT' h hsem)
    (mdim_le_of_homeomorph hT h.symm hsem')

/-- **Embedding monotonicity:** Any continuous injective equivariant map `f : X → X'` between
compact metric dynamical systems satisfies `mdim T ≤ mdim T'`. -/
theorem mdim_le_of_continuous_injective {X X' : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace X'] [CompactSpace X']
    {T : X → X} {T' : X' → X'} (hT' : Continuous T')
    {f : X → X'} (hf : Continuous f) (hinj : Function.Injective f) (hconj : f ∘ T = T' ∘ f) :
    mdim T ≤ mdim T' := by
  have hinv : Set.MapsTo T' (Set.range f) (Set.range f) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, congrFun hconj x⟩
  have hclosed : IsClosed (Set.range f) := by
    simpa only [Set.image_univ] using (isCompact_univ.image hf).isClosed
  have : CompactSpace (Set.range f) := isCompact_iff_compactSpace.mp hclosed.isCompact
  let e : X ≃ Set.range f := Equiv.ofInjective f hinj
  have he_cont : Continuous e := hf.subtype_mk (fun x => Set.mem_range_self x)
  let h : X ≃ₜ Set.range f := he_cont.homeoOfEquivCompactToT2
  have hsem : Function.Semiconj h T (hinv.restrict T' (Set.range f) (Set.range f)) := by
    intro x
    apply Subtype.ext
    change f (T x) = T' (f x)
    exact congrFun hconj x
  have hT'_res : Continuous (hinv.restrict T' (Set.range f) (Set.range f)) :=
    hT'.restrict hinv
  exact (mdim_le_of_homeomorph hT'_res h hsem).trans (mdim_restrict_le hT' hinv)

end

end Unification.MeanDimension
