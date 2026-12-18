import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Unification.MeanDimension
import Unification.MeanDimensionMaps

/-!
# Mean dimension of continuous flows, unit suspensions, sampled records, and the marker property

Extends `Unification.MeanDimension` and `Unification.MeanDimensionMaps` to continuous-time flows
and unit suspensions of compact metric homeomorphisms:

1. **Pointwise cover refinement and subadditivity:** Given finitely many finite open covers
   `U 0, ..., U (m - 1)` of a metric space `X`, there exists a common finite open refinement `V`
   whose pointwise order satisfies `pointOrd V x ≤ ∑ i, pointOrd (U i) x` for every `x : X`,
   proved directly by a cumulative-sum staircase construction on distance-based partitions of unity.
   As consequences, dynamical cover order `dynOrd` is subadditive in horizon and invariant under
   time reversal for homeomorphisms.
2. **Continuous flows, flow mean dimension, and time-scaling:** Defines continuous `ℝ`-actions
   (`Flow Y`) on compact metric spaces, flow dynamical cover order `flowDynOrd S q δ`, and flow
   mean dimension `flowMdim S = ⨆ (δ > 0), ⨅ (q > 0), flowDynOrd S q δ / q`. Proves subadditivity,
   tail-infimum and limit characterizations of `flowMdimAt`, and the time-scaling identity
   `mdim (S.act h) = ENNReal.ofReal |h| * flowMdim S` for every `h ≠ 0` (in particular,
   `flowMdim S = mdim (S.act 1)`).
3. **Unit suspension flow:** Constructs the unit suspension `UnitSuspension T` of a homeomorphism
   `T : X ≃ₜ X` on a compact metric space `X` as the quotient `(X × ℝ) / ((x, t + 1) ~ (T x, t))`
   equipped with a compatible metric induced by a continuous embedding into
   `UnitAddCircle × C(X, ℝ) × C(X, ℝ)`, establishes compactness and the quotient universal property,
   and defines the jointly continuous suspension flow `suspensionFlow T`.
4. **Suspension mean dimension invariance:** Proves that the unit suspension flow of `(X, T)` has
   the same mean dimension as `(X, T)`: `flowMdim (suspensionFlow T) = mdim (T : X → X)`.
5. **Sampled one-channel record bound:** For any sampling rate `a > 0` and continuous observable
   `f : UnitSuspension T → unitInterval`, if the one-channel sampled record
   `y ↦ (f (S_{j/a} y))_{j ∈ ℤ}` has all fibres finite (or countable), then
   `mdim (T : X → X) ≤ ENNReal.ofReal a`.
6. **The marker property:** Defines open sweep-out sets, `N`-towers, and `HasMarkerProperty T`, and
   proves that every infinite minimal homeomorphism on a Hausdorff space has the marker property,
   that the marker property lifts along continuous surjective equivariant factor maps, that every
   irrational rotation of `UnitAddCircle` has the marker property, and consequently that the
   time-`1/a` map of the unit suspension has the marker property whenever `X` is nonempty and `a`
   is irrational.

## Definitions

- `pointOrd U x : ℕ`: `Set.ncard {s : Set X | s ∈ U ∧ x ∈ s} - 1`.
- `IsRefinement V U`: every `s ∈ V` is contained in some `t ∈ U`.
- `Flow Y`: a jointly continuous `ℝ`-action `act : ℝ → Y → Y` satisfying `act 0 y = y` and
  `act (t₁ + t₂) y = act t₂ (act t₁ y)`.
- `IsFlowAdmissible S q δ U`, `flowDynOrd S q δ`, `flowMdimAt S δ`, `flowMdim S`: continuous-time
  dynamical cover order and flow mean dimension.
- `UnitSuspension T`, `suspensionFlow T`, `UnitSuspension.zeroSection T`, `UnitSuspension.phase T`:
  the unit suspension compact metric space, its flow, zero section, and circle phase projection.
- `sampledRecord T a f`: the one-channel sampled orbit record `UnitSuspension T → CubeShift 1` at
  sampling rate `a`.
- `IsSweepOut T U`, `IsNTower T N U`, `HasMarkerProperty T`, `IsMinimalHomeomorph T`,
  `circleRotation α`: markers, minimality, and rotations of `UnitAddCircle`.

## Proved results

- `exists_pointwise_refinement_two`, `exists_pointwise_refinement`: pointwise-order common
  refinement of finite open covers on any metric space.
- `dynOrd_add_le`, `dynOrd_mul_le`, `dynOrd_symm_eq`, `mdim_symm_eq`: subadditivity and
  time-reversal invariance of discrete dynamical order and mean dimension.
- `exists_flowAdmissible_cover`, `exists_flowDynOrd_eq`, `flowDynOrd_add_le`, `flowDynOrd_mul_le`,
  `flowMdimAt_eq_iInf_ge`, `tendsto_flowDynOrd_div`: foundational properties and subadditive limit
  of flow mean dimension.
- `mdim_timeMap_eq_mul_flowMdim`, `flowMdim_eq_mdim_timeOne`: time-scaling identity
  `mdim (S.act h) = ENNReal.ofReal |h| * flowMdim S` (`h ≠ 0`) and time-one equality.
- `UnitSuspension.isQuotientMap_ofProd`, `suspensionFlow`: compact metric and flow structure on the
  unit suspension.
- `flowMdim_suspension_eq`, `mdim_suspension_timeMap_eq`: `flowMdim (suspensionFlow T) = mdim T`
  and `mdim ((suspensionFlow T).act h) = ENNReal.ofReal |h| * mdim T` (`h ≠ 0`).
- `mdim_le_of_countable_to_one_sampledRecord`, `mdim_le_of_finite_to_one_sampledRecord`,
  `mdim_le_iInf_finite_to_one_sampledRecord`: rate lower bound for finite-to-one (or
  countable-to-one) one-channel sampled records of the suspension flow.
- `hasMarkerProperty_of_infinite_minimal`, `hasMarkerProperty_of_factor`,
  `isMinimalHomeomorph_circleRotation`, `hasMarkerProperty_circleRotation`,
  `hasMarkerProperty_suspension_irrational`: marker property for infinite minimal systems,
  extensions of marker systems, irrational circle rotations, and irrational-rate suspension maps.

**THESIS.** Continuous-time mean dimension is an exact rate per unit time: sampling a flow at
step `1/a` scales mean dimension by `1/a`, suspending a discrete system preserves its rate, and
any finite-to-one single-channel sampling of the suspension forces the sampling rate `a` to be at
least `mdim T`.
-/

namespace Unification.MeanDimensionFlow

open scoped ENNReal
open Unification.MeanDimension Unification.MeanDimensionMaps

noncomputable section

/-! ### 1. Pointwise cover refinement and subadditivity of dynamical order -/

/-- The local cover order of a finite family `U` at a point `x`: the number of members of `U`
containing `x`, minus one. -/
def pointOrd {X : Type*} (U : Finset (Set X)) (x : X) : ℕ :=
  Set.ncard {s : Set X | s ∈ U ∧ x ∈ s} - 1

/-- `V` refines `U` if every member of `V` is a subset of some member of `U`. -/
def IsRefinement {X : Type*} (V U : Finset (Set X)) : Prop :=
  ∀ s ∈ V, ∃ t ∈ U, s ⊆ t

lemma IsRefinement.trans {X : Type*} {W V U : Finset (Set X)}
    (hWV : IsRefinement W V) (hVU : IsRefinement V U) :
    IsRefinement W U := by
  intro s hs
  obtain ⟨t, htV, hst⟩ := hWV s hs
  obtain ⟨u, huU, htu⟩ := hVU t htV
  exact ⟨u, huU, hst.trans htu⟩

lemma coverOrd_le_iff_pointOrd {X : Type*} (U : Finset (Set X)) (m : ℕ) :
    coverOrd U ≤ m ↔ ∀ x : X, pointOrd U x ≤ m := by
  rw [coverOrd_le_iff]
  constructor
  · intro h x
    exact Nat.sub_le_iff_le_add.mpr (h x)
  · intro h x
    exact Nat.sub_le_iff_le_add.mp (h x)

lemma pointOrd_le_coverOrd {X : Type*} (U : Finset (Set X)) (x : X) :
    pointOrd U x ≤ coverOrd U :=
  (coverOrd_le_iff_pointOrd U (coverOrd U)).mp le_rfl x

lemma pointOrd_preimage_le {X Y : Type*} (g : Y → X) (U : Finset (Set X)) (y : Y) :
    pointOrd (by classical exact U.image (fun s => g ⁻¹' s)) y ≤ pointOrd U (g y) := by
  classical
  unfold pointOrd
  refine Nat.sub_le_sub_right ?_ 1
  rw [pointMult_eq_filter_card, pointMult_eq_filter_card]
  have hsub :
      (U.image (fun s => g ⁻¹' s)).filter (fun t => y ∈ t) ⊆
        (U.filter (fun s => g y ∈ s)).image (fun s => g ⁻¹' s) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rcases Finset.mem_image.mp ht.1 with ⟨s, hs, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, ht.2⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma pointMult_pos_of_cover {X : Type*} [TopologicalSpace X] {U : Finset (Set X)}
    (hU : IsFiniteOpenCover U) (x : X) :
    1 ≤ Set.ncard {s : Set X | s ∈ U ∧ x ∈ s} := by
  classical
  rw [pointMult_eq_filter_card]
  obtain ⟨s, hsU, hxs⟩ := hU.exists_mem x
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsU, hxs⟩⟩

/-- Continuous nonnegative weight function on a metric space strictly positive exactly on an open
set `s`. -/
private def openWeight {X : Type*} [MetricSpace X] (s : Set X) : X → ℝ := by
  classical
  exact if sᶜ.Nonempty then fun x => Metric.infDist x sᶜ else fun _ => 1

private lemma continuous_openWeight {X : Type*} [MetricSpace X] (s : Set X) :
    Continuous (openWeight s) := by
  classical
  unfold openWeight
  split_ifs
  · exact Metric.continuous_infDist_pt sᶜ
  · exact continuous_const

private lemma openWeight_nonneg {X : Type*} [MetricSpace X] (s : Set X) (x : X) :
    0 ≤ openWeight s x := by
  classical
  unfold openWeight
  split_ifs
  · exact Metric.infDist_nonneg
  · exact zero_le_one

private lemma openWeight_pos_iff {X : Type*} [MetricSpace X] {s : Set X} (hs : IsOpen s) (x : X) :
    0 < openWeight s x ↔ x ∈ s := by
  classical
  unfold openWeight
  split_ifs with hne
  · dsimp only
    rw [← hs.isClosed_compl.notMem_iff_infDist_pos hne, Set.mem_compl_iff, not_not]
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    simp [hne]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact continuous_add.comp (hfa.prodMk hfs)

/-- **Pointwise refinement for two covers:** Given two finite open covers `U₁` and `U₂` of a metric
space `X`, there exists a finite open cover `V` refining both `U₁` and `U₂` such that
`pointOrd V x ≤ pointOrd U₁ x + pointOrd U₂ x` for every `x : X`.

Construction: normalize distance weights `openWeight` into partitions of unity `f` and `g`
subordinate to `U₁` and `U₂`, form their cumulative-sum intervals `(F i, F (i + 1))` and
`(G j, G (j + 1))`, and take the open overlap sets
`W (i, j) = {x | max (F i x) (G j x) < min (F (i+1) x) (G (j+1) x)}`.
At any `x : X`, the active pairs `(i, j)` form a chain in the product order on the supports of
`f x` and `g x`, hence have cardinality at most `|supp (f x)| + |supp (g x)| - 1`. -/
theorem exists_pointwise_refinement_two {X : Type*} [MetricSpace X]
    {U₁ U₂ : Finset (Set X)} (hU₁ : IsFiniteOpenCover U₁) (hU₂ : IsFiniteOpenCover U₂) :
    ∃ V : Finset (Set X), IsFiniteOpenCover V ∧ IsRefinement V U₁ ∧ IsRefinement V U₂ ∧
      ∀ x : X, pointOrd V x ≤ pointOrd U₁ x + pointOrd U₂ x := by
  classical
  let p : ℕ := U₁.card
  let q : ℕ := U₂.card
  let e₁ : Fin p ≃ {s : Set X // s ∈ U₁} := U₁.equivFin.symm
  let e₂ : Fin q ≃ {s : Set X // s ∈ U₂} := U₂.equivFin.symm
  let A : Fin p → Set X := fun i => (e₁ i).1
  let B : Fin q → Set X := fun j => (e₂ j).1
  let φ : Fin p → X → ℝ := fun i => openWeight (A i)
  let ψ : Fin q → X → ℝ := fun j => openWeight (B j)
  let sumφ : X → ℝ := fun x => ∑ i : Fin p, φ i x
  let sumψ : X → ℝ := fun x => ∑ j : Fin q, ψ j x
  have hsumφ_pos : ∀ x : X, 0 < sumφ x := by
    intro x
    obtain ⟨s, hsU, hxs⟩ := hU₁.exists_mem x
    let i₀ : Fin p := e₁.symm ⟨s, hsU⟩
    have hi₀ : 0 < φ i₀ x := by
      have hAi₀ : A i₀ = s := by simp [A, i₀]
      rw [show φ i₀ x = openWeight (A i₀) x from rfl,
        openWeight_pos_iff (hU₁.1 _ (e₁ i₀).2)]
      change x ∈ A i₀
      rw [hAi₀]
      exact hxs
    exact Finset.sum_pos' (fun i _ => openWeight_nonneg _ x) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hsumψ_pos : ∀ x : X, 0 < sumψ x := by
    intro x
    obtain ⟨t, htU, hxt⟩ := hU₂.exists_mem x
    let j₀ : Fin q := e₂.symm ⟨t, htU⟩
    have hj₀ : 0 < ψ j₀ x := by
      have hBj₀ : B j₀ = t := by simp [B, j₀]
      rw [show ψ j₀ x = openWeight (B j₀) x from rfl,
        openWeight_pos_iff (hU₂.1 _ (e₂ j₀).2)]
      change x ∈ B j₀
      rw [hBj₀]
      exact hxt
    exact Finset.sum_pos' (fun j _ => openWeight_nonneg _ x) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
  let f : Fin p → X → ℝ := fun i x => φ i x / sumφ x
  let g : Fin q → X → ℝ := fun j x => ψ j x / sumψ x
  have hf_cont : ∀ i : Fin p, Continuous (f i) := fun i =>
    (continuous_openWeight (A i)).div
      (continuous_sum_finset _ _ fun k _ => continuous_openWeight (A k))
      fun x => (hsumφ_pos x).ne'
  have hg_cont : ∀ j : Fin q, Continuous (g j) := fun j =>
    (continuous_openWeight (B j)).div
      (continuous_sum_finset _ _ fun k _ => continuous_openWeight (B k))
      fun x => (hsumψ_pos x).ne'
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x =>
    div_nonneg (openWeight_nonneg _ x) (le_of_lt (hsumφ_pos x))
  have hg_nn : ∀ j x, 0 ≤ g j x := fun j x =>
    div_nonneg (openWeight_nonneg _ x) (le_of_lt (hsumψ_pos x))
  have hf_pos : ∀ i x, 0 < f i x ↔ x ∈ A i := by
    intro i x
    rw [show f i x = φ i x / sumφ x from rfl, div_pos_iff_of_pos_right (hsumφ_pos x),
      show φ i x = openWeight (A i) x from rfl, openWeight_pos_iff (hU₁.1 _ (e₁ i).2)]
  have hg_pos : ∀ j x, 0 < g j x ↔ x ∈ B j := by
    intro j x
    rw [show g j x = ψ j x / sumψ x from rfl, div_pos_iff_of_pos_right (hsumψ_pos x),
      show ψ j x = openWeight (B j) x from rfl, openWeight_pos_iff (hU₂.1 _ (e₂ j).2)]
  let F : ℕ → X → ℝ := fun k x => ∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < k), f i x
  let G : ℕ → X → ℝ := fun l x => ∑ j ∈ Finset.univ.filter (fun j : Fin q => j.val < l), g j x
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k =>
    continuous_sum_finset _ _ fun i _ => hf_cont i
  have hG_cont : ∀ l : ℕ, Continuous (G l) := fun l =>
    continuous_sum_finset _ _ fun j _ => hg_cont j
  have hF_mono : ∀ x : X, Monotone (fun k => F k x) := by
    intro x k₁ k₂ hk
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf_nn i x)
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hk⟩
  have hG_mono : ∀ x : X, Monotone (fun l => G l x) := by
    intro x l₁ l₂ hl
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hg_nn j x)
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hj.2 hl⟩
  have hF_succ : ∀ (i : Fin p) (x : X), F (i.val + 1) x = F i.val x + f i x := by
    intro i x
    have hset :
        Finset.univ.filter (fun i' : Fin p => i'.val < i.val + 1) =
          insert i (Finset.univ.filter (fun i' : Fin p => i'.val < i.val)) := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt hlt
    have hnot : i ∉ Finset.univ.filter (fun i' : Fin p => i'.val < i.val) := by
      simp
    dsimp only [F]
    rw [hset, Finset.sum_insert hnot, add_comm]
  have hG_succ : ∀ (j : Fin q) (x : X), G (j.val + 1) x = G j.val x + g j x := by
    intro j x
    have hset :
        Finset.univ.filter (fun j' : Fin q => j'.val < j.val + 1) =
          insert j (Finset.univ.filter (fun j' : Fin q => j'.val < j.val)) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt hlt
    have hnot : j ∉ Finset.univ.filter (fun j' : Fin q => j'.val < j.val) := by
      simp
    dsimp only [G]
    rw [hset, Finset.sum_insert hnot, add_comm]
  let W : Fin p × Fin q → Set X := fun ij =>
    {x : X |
      F ij.1.val x < F (ij.1.val + 1) x ∧
      G ij.2.val x < G (ij.2.val + 1) x ∧
      F ij.1.val x < G (ij.2.val + 1) x ∧
      G ij.2.val x < F (ij.1.val + 1) x}
  let V : Finset (Set X) := Finset.univ.image W
  refine ⟨V, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨i, j⟩, _, rfl⟩
    have ho1 : IsOpen {x : X | F i.val x < F (i.val + 1) x} :=
      isOpen_lt (hF_cont i.val) (hF_cont (i.val + 1))
    have ho2 : IsOpen {x : X | G j.val x < G (j.val + 1) x} :=
      isOpen_lt (hG_cont j.val) (hG_cont (j.val + 1))
    have ho3 : IsOpen {x : X | F i.val x < G (j.val + 1) x} :=
      isOpen_lt (hF_cont i.val) (hG_cont (j.val + 1))
    have ho4 : IsOpen {x : X | G j.val x < F (i.val + 1) x} :=
      isOpen_lt (hG_cont j.val) (hF_cont (i.val + 1))
    exact ho1.inter (ho2.inter (ho3.inter ho4))
  · ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    have hex₁ : ∃ k : ℕ, ∃ hk : k < p, 0 < f ⟨k, hk⟩ x := by
      obtain ⟨s, hsU, hxs⟩ := hU₁.exists_mem x
      let i := e₁.symm ⟨s, hsU⟩
      refine ⟨i.val, i.isLt, (hf_pos i x).mpr ?_⟩
      simpa [A, i] using hxs
    have hex₂ : ∃ l : ℕ, ∃ hl : l < q, 0 < g ⟨l, hl⟩ x := by
      obtain ⟨t, htU, hxt⟩ := hU₂.exists_mem x
      let j := e₂.symm ⟨t, htU⟩
      refine ⟨j.val, j.isLt, (hg_pos j x).mpr ?_⟩
      simpa [B, j] using hxt
    let k₀ : ℕ := Nat.find hex₁
    obtain ⟨hk₀, hf₀⟩ := Nat.find_spec hex₁
    let i₀ : Fin p := ⟨k₀, hk₀⟩
    let l₀ : ℕ := Nat.find hex₂
    obtain ⟨hl₀, hg₀⟩ := Nat.find_spec hex₂
    let j₀ : Fin q := ⟨l₀, hl₀⟩
    have hFk₀ : F k₀ x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      have hle : f i x ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact Nat.find_min hex₁ hi.2 ⟨i.isLt, hpos⟩
      exact le_antisymm hle (hf_nn i x)
    have hGl₀ : G l₀ x = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hle : g j x ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact Nat.find_min hex₂ hj.2 ⟨j.isLt, hpos⟩
      exact le_antisymm hle (hg_nn j x)
    have hFk₁ : 0 < F (k₀ + 1) x := by
      have := hF_succ i₀ x
      change F (k₀ + 1) x = F k₀ x + f i₀ x at this
      linarith
    have hGl₁ : 0 < G (l₀ + 1) x := by
      have := hG_succ j₀ x
      change G (l₀ + 1) x = G l₀ x + g j₀ x at this
      linarith
    refine ⟨W (i₀, j₀), Finset.mem_image_of_mem W (Finset.mem_univ (i₀, j₀)), ?_, ?_, ?_, ?_⟩
    · change F k₀ x < F (k₀ + 1) x; linarith
    · change G l₀ x < G (l₀ + 1) x; linarith
    · change F k₀ x < G (l₀ + 1) x; linarith
    · change G l₀ x < F (k₀ + 1) x; linarith
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨i, j⟩, _, rfl⟩
    refine ⟨A i, (e₁ i).2, fun x hx => ?_⟩
    have hlt : F i.val x < F (i.val + 1) x := hx.1
    rw [hF_succ i x] at hlt
    exact (hf_pos i x).mp (by linarith)
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨i, j⟩, _, rfl⟩
    refine ⟨B j, (e₂ j).2, fun x hx => ?_⟩
    have hlt : G j.val x < G (j.val + 1) x := hx.2.1
    rw [hG_succ j x] at hlt
    exact (hg_pos j x).mp (by linarith)
  · intro x
    let Sx : Finset (Fin p × Fin q) := Finset.univ.filter fun ij => x ∈ W ij
    let suppA : Finset (Fin p) := Finset.univ.filter fun i => x ∈ A i
    let suppB : Finset (Fin q) := Finset.univ.filter fun j => x ∈ B j
    have hcardA : suppA.card = Set.ncard {s : Set X | s ∈ U₁ ∧ x ∈ s} := by
      rw [pointMult_eq_filter_card]
      refine Finset.card_bij (fun i _ => A i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨(e₁ i).2, hi.2⟩
      · intro i₁ _ i₂ _ heq
        exact e₁.injective (Subtype.ext heq)
      · intro s hs
        rw [Finset.mem_filter] at hs
        refine ⟨e₁.symm ⟨s, hs.1⟩, ?_, by simp [A]⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [A] using hs.2⟩
    have hcardB : suppB.card = Set.ncard {t : Set X | t ∈ U₂ ∧ x ∈ t} := by
      rw [pointMult_eq_filter_card]
      refine Finset.card_bij (fun j _ => B j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨(e₂ j).2, hj.2⟩
      · intro j₁ _ j₂ _ heq
        exact e₂.injective (Subtype.ext heq)
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨e₂.symm ⟨t, ht.1⟩, ?_, by simp [B]⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [B] using ht.2⟩
    have ha_pos : 1 ≤ suppA.card := by
      rw [hcardA]; exact pointMult_pos_of_cover hU₁ x
    have hb_pos : 1 ≤ suppB.card := by
      rw [hcardB]; exact pointMult_pos_of_cover hU₂ x
    have hmem_supp : ∀ ij ∈ Sx, ij.1 ∈ suppA ∧ ij.2 ∈ suppB := by
      intro ⟨i, j⟩ hij
      have hx : x ∈ W (i, j) := (Finset.mem_filter.mp hij).2
      have h1 : 0 < f i x := by have := hx.1; rw [hF_succ i x] at this; linarith
      have h2 : 0 < g j x := by have := hx.2.1; rw [hG_succ j x] at this; linarith
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hf_pos i x).mp h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hg_pos j x).mp h2⟩⟩
    have hchain : ∀ u ∈ Sx, ∀ v ∈ Sx,
        (u.1.val ≤ v.1.val ∧ u.2.val ≤ v.2.val) ∨ (v.1.val ≤ u.1.val ∧ v.2.val ≤ u.2.val) := by
      intro ⟨i₁, j₁⟩ hu ⟨i₂, j₂⟩ hv
      have hx₁ : x ∈ W (i₁, j₁) := (Finset.mem_filter.mp hu).2
      have hx₂ : x ∈ W (i₂, j₂) := (Finset.mem_filter.mp hv).2
      by_cases hi : i₁.val ≤ i₂.val
      · by_cases hj : j₁.val ≤ j₂.val
        · exact Or.inl ⟨hi, hj⟩
        · push Not at hj
          by_cases heq : i₁.val = i₂.val
          · exact Or.inr ⟨le_of_eq heq.symm, le_of_lt hj⟩
          · have hi_lt : i₁.val < i₂.val := lt_of_le_of_ne hi heq
            have h1 : G j₁.val x < F (i₁.val + 1) x := hx₁.2.2.2
            have h2 : F (i₁.val + 1) x ≤ F i₂.val x := hF_mono x hi_lt
            have h3 : F i₂.val x < G (j₂.val + 1) x := hx₂.2.2.1
            have h4 : G (j₂.val + 1) x ≤ G j₁.val x := hG_mono x hj
            linarith
      · push Not at hi
        by_cases hj : j₂.val ≤ j₁.val
        · exact Or.inr ⟨le_of_lt hi, hj⟩
        · push Not at hj
          have h1 : G j₂.val x < F (i₂.val + 1) x := hx₂.2.2.2
          have h2 : F (i₂.val + 1) x ≤ F i₁.val x := hF_mono x hi
          have h3 : F i₁.val x < G (j₁.val + 1) x := hx₁.2.2.1
          have h4 : G (j₁.val + 1) x ≤ G j₂.val x := hG_mono x hj
          linarith
    let Φ : Fin p × Fin q → ℕ := fun ij =>
      (suppA.filter fun i' => i'.val < ij.1.val).card +
      (suppB.filter fun j' => j'.val < ij.2.val).card
    have hΦ_maps : Set.MapsTo Φ (Sx : Set (Fin p × Fin q))
        (Finset.range (suppA.card + suppB.card - 1) : Set ℕ) := by
      intro ⟨i, j⟩ hij
      rw [Finset.mem_coe, Finset.mem_range]
      obtain ⟨hiA, hjB⟩ := hmem_supp (i, j) hij
      have hA_lt : (suppA.filter fun i' => i'.val < i.val).card < suppA.card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
        intro hsub
        have := Finset.mem_filter.mp (hsub hiA)
        exact lt_irrefl _ this.2
      have hB_lt : (suppB.filter fun j' => j'.val < j.val).card < suppB.card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
        intro hsub
        have := Finset.mem_filter.mp (hsub hjB)
        exact lt_irrefl _ this.2
      change (suppA.filter fun i' => i'.val < i.val).card +
        (suppB.filter fun j' => j'.val < j.val).card < suppA.card + suppB.card - 1
      omega
    have hΦ_mono_strict : ∀ u ∈ Sx, ∀ v ∈ Sx,
        u.1.val ≤ v.1.val → u.2.val ≤ v.2.val → u ≠ v → Φ u < Φ v := by
      intro ⟨i₁, j₁⟩ hu ⟨i₂, j₂⟩ hv hi hj hne
      obtain ⟨hi₁A, hj₁B⟩ := hmem_supp (i₁, j₁) hu
      have hA_le : (suppA.filter fun i' => i'.val < i₁.val).card ≤
          (suppA.filter fun i' => i'.val < i₂.val).card := by
        refine Finset.card_le_card fun i' hi' => ?_
        rw [Finset.mem_filter] at hi' ⊢
        exact ⟨hi'.1, lt_of_lt_of_le hi'.2 hi⟩
      have hB_le : (suppB.filter fun j' => j'.val < j₁.val).card ≤
          (suppB.filter fun j' => j'.val < j₂.val).card := by
        refine Finset.card_le_card fun j' hj' => ?_
        rw [Finset.mem_filter] at hj' ⊢
        exact ⟨hj'.1, lt_of_lt_of_le hj'.2 hj⟩
      by_cases hi_eq : i₁ = i₂
      · have hj_ne : j₁ ≠ j₂ := fun h => hne (Prod.ext hi_eq h)
        have hj_lt : j₁.val < j₂.val := lt_of_le_of_ne hj (fun h => hj_ne (Fin.ext h))
        have hB_lt : (suppB.filter fun j' => j'.val < j₁.val).card <
            (suppB.filter fun j' => j'.val < j₂.val).card := by
          refine Finset.card_lt_card ⟨fun j' hj' => ?_, fun hsub => ?_⟩
          · rw [Finset.mem_filter] at hj' ⊢
            exact ⟨hj'.1, lt_of_lt_of_le hj'.2 hj⟩
          · have hmem : j₁ ∈ suppB.filter fun j' => j'.val < j₂.val :=
              Finset.mem_filter.mpr ⟨hj₁B, hj_lt⟩
            have := Finset.mem_filter.mp (hsub hmem)
            exact lt_irrefl _ this.2
        dsimp only [Φ]
        omega
      · have hi_lt : i₁.val < i₂.val := lt_of_le_of_ne hi (fun h => hi_eq (Fin.ext h))
        have hA_lt : (suppA.filter fun i' => i'.val < i₁.val).card <
            (suppA.filter fun i' => i'.val < i₂.val).card := by
          refine Finset.card_lt_card ⟨fun i' hi' => ?_, fun hsub => ?_⟩
          · rw [Finset.mem_filter] at hi' ⊢
            exact ⟨hi'.1, lt_of_lt_of_le hi'.2 hi⟩
          · have hmem : i₁ ∈ suppA.filter fun i' => i'.val < i₂.val :=
              Finset.mem_filter.mpr ⟨hi₁A, hi_lt⟩
            have := Finset.mem_filter.mp (hsub hmem)
            exact lt_irrefl _ this.2
        dsimp only [Φ]
        omega
    have hΦ_inj : Set.InjOn Φ (Sx : Set (Fin p × Fin q)) := by
      intro u hu v hv heq
      by_contra hne
      rcases hchain u hu v hv with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact ne_of_lt (hΦ_mono_strict u hu v hv hi hj hne) heq
      · exact ne_of_gt (hΦ_mono_strict v hv u hu hi hj (Ne.symm hne)) heq
    have hSx_le : Sx.card ≤ suppA.card + suppB.card - 1 := by
      calc
        Sx.card ≤ (Finset.range (suppA.card + suppB.card - 1)).card :=
          Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
        _ = suppA.card + suppB.card - 1 := Finset.card_range _
    have hV_sub : V.filter (fun s => x ∈ s) ⊆ Sx.image W := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_image.mp hs.1 with ⟨ij, _, rfl⟩
      exact Finset.mem_image_of_mem W (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hs.2⟩)
    have hV_le : Set.ncard {s : Set X | s ∈ V ∧ x ∈ s} ≤ suppA.card + suppB.card - 1 := by
      rw [pointMult_eq_filter_card]
      calc
        (V.filter (fun s => x ∈ s)).card ≤ (Sx.image W).card := Finset.card_le_card hV_sub
        _ ≤ Sx.card := Finset.card_image_le
        _ ≤ suppA.card + suppB.card - 1 := hSx_le
    unfold pointOrd
    rw [← hcardA, ← hcardB]
    omega

/-- **Pointwise refinement for finitely many covers:** Given finite open covers `U 0, ..., U (m - 1)`
of a metric space `X`, there exists a finite open cover `V` refining each `U i` such that
`pointOrd V x ≤ ∑ i : Fin m, pointOrd (U i) x` for every `x : X`. -/
theorem exists_pointwise_refinement {X : Type*} [MetricSpace X] :
    ∀ (m : ℕ) (U : Fin m → Finset (Set X)),
      (∀ i : Fin m, IsFiniteOpenCover (U i)) →
      ∃ V : Finset (Set X), IsFiniteOpenCover V ∧
        (∀ i : Fin m, IsRefinement V (U i)) ∧
        ∀ x : X, pointOrd V x ≤ ∑ i : Fin m, pointOrd (U i) x := by
  intro m
  induction m with
  | zero =>
    intro U _
    refine ⟨{Set.univ}, ⟨?_, ?_⟩, fun i => Fin.elim0 i, ?_⟩
    · intro s hs
      rw [Finset.mem_singleton.mp hs]
      exact isOpen_univ
    · simp
    · intro x
      classical
      unfold pointOrd
      rw [pointMult_eq_filter_card]
      simp [Finset.filter_singleton]
  | succ m ih =>
    intro U hU
    obtain ⟨V', hV'cov, hV'ref, hV'ord⟩ :=
      ih (fun i : Fin m => U i.castSucc) (fun i => hU i.castSucc)
    obtain ⟨V, hVcov, hVref1, hVref2, hVord⟩ :=
      exists_pointwise_refinement_two hV'cov (hU (Fin.last m))
    refine ⟨V, hVcov, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => hVref1.trans (hV'ref j)) i
      exact hVref2
    · intro x
      rw [Fin.sum_univ_castSucc]
      exact (hVord x).trans (Nat.add_le_add_right (hV'ord x) _)

/-- **Subadditivity of discrete dynamical cover order:** For any continuous map `T` on a compact
metric space, `dynOrd T (n₁ + n₂) δ ≤ dynOrd T n₁ δ + dynOrd T n₂ δ`. -/
theorem dynOrd_add_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (n₁ n₂ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    dynOrd T (n₁ + n₂) δ ≤ dynOrd T n₁ δ + dynOrd T n₂ δ := by
  classical
  obtain ⟨U₁, hcov₁, hadm₁, hord₁⟩ := exists_dynOrd_eq hT n₁ hδ
  obtain ⟨U₂, hcov₂, hadm₂, hord₂⟩ := exists_dynOrd_eq hT n₂ hδ
  let U₂' : Finset (Set X) := U₂.image fun s => (T^[n₁]) ⁻¹' s
  have hcov₂' : IsFiniteOpenCover U₂' := isFiniteOpenCover_preimage (hT.iterate n₁) hcov₂
  obtain ⟨V, hVcov, hVref₁, hVref₂, hVord⟩ := exists_pointwise_refinement_two hcov₁ hcov₂'
  have hVadm : IsDynAdmissible T (n₁ + n₂) δ V := by
    intro s hs j hj
    have hbd : ∀ t : Set X, Bornology.IsBounded t := fun t =>
      isCompact_univ.isBounded.subset (Set.subset_univ t)
    by_cases hj1 : j < n₁
    · obtain ⟨u, huU₁, hsu⟩ := hVref₁ s hs
      exact lt_of_le_of_lt (Metric.diam_mono (Set.image_mono hsu) (hbd _)) (hadm₁ u huU₁ j hj1)
    · obtain ⟨w, hwU₂', hsw⟩ := hVref₂ s hs
      rcases Finset.mem_image.mp hwU₂' with ⟨u, huU₂, rfl⟩
      have hsub : T^[j] '' s ⊆ T^[j - n₁] '' u := by
        rintro _ ⟨x, hx, rfl⟩
        have hmem : T^[n₁] x ∈ u := hsw hx
        have heq : T^[j] x = T^[j - n₁] (T^[n₁] x) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_not_lt hj1)]
        exact ⟨T^[n₁] x, hmem, heq.symm⟩
      exact lt_of_le_of_lt (Metric.diam_mono hsub (hbd _)) (hadm₂ u huU₂ (j - n₁) (by omega))
  have hVord_le : coverOrd V ≤ dynOrd T n₁ δ + dynOrd T n₂ δ := by
    rw [coverOrd_le_iff_pointOrd]
    intro x
    calc
      pointOrd V x ≤ pointOrd U₁ x + pointOrd U₂' x := hVord x
      _ ≤ coverOrd U₁ + coverOrd U₂' :=
        add_le_add (pointOrd_le_coverOrd U₁ x) (pointOrd_le_coverOrd U₂' x)
      _ ≤ coverOrd U₁ + coverOrd U₂ := add_le_add le_rfl (coverOrd_preimage_le (T^[n₁]) U₂)
      _ = dynOrd T n₁ δ + dynOrd T n₂ δ := by rw [hord₁, hord₂]
  exact (dynOrd_le_coverOrd hVcov hVadm).trans hVord_le

/-- Iterated subadditivity of discrete dynamical cover order:
`dynOrd T (m * n) δ ≤ m * dynOrd T n δ`. -/
theorem dynOrd_mul_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) (m n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    dynOrd T (m * n) δ ≤ m * dynOrd T n δ := by
  induction m with
  | zero =>
    have h0 : dynOrd T 0 δ = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      have hcov : IsFiniteOpenCover ({Set.univ} : Finset (Set X)) :=
        ⟨fun s hs => by rw [Finset.mem_singleton.mp hs]; exact isOpen_univ, by simp⟩
      have hadm : IsDynAdmissible T 0 δ {Set.univ} := fun _ _ j hj => (Nat.not_lt_zero j hj).elim
      have hord : coverOrd ({Set.univ} : Finset (Set X)) ≤ 0 := by
        rw [coverOrd_le_iff_pointOrd]
        intro x
        classical
        unfold pointOrd
        rw [pointMult_eq_filter_card]
        simp [Finset.filter_singleton]
      exact (dynOrd_le_coverOrd hcov hadm).trans hord
    simp [h0]
  | succ m ih =>
    rw [Nat.succ_mul]
    calc
      dynOrd T (m * n + n) δ ≤ dynOrd T (m * n) δ + dynOrd T n δ := dynOrd_add_le hT (m * n) n hδ
      _ ≤ m * dynOrd T n δ + dynOrd T n δ := Nat.add_le_add_right ih _
      _ = (m + 1) * dynOrd T n δ := by ring

/-- Time-reversal inequality for discrete dynamical cover order of a homeomorphism. -/
theorem dynOrd_symm_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    dynOrd (T.symm : X → X) n δ ≤ dynOrd (T : X → X) n δ := by
  classical
  cases n with
  | zero =>
    have hcov : IsFiniteOpenCover ({Set.univ} : Finset (Set X)) :=
      ⟨fun s hs => by rw [Finset.mem_singleton.mp hs]; exact isOpen_univ, by simp⟩
    have hadm : IsDynAdmissible (T.symm : X → X) 0 δ {Set.univ} :=
      fun _ _ j hj => (Nat.not_lt_zero j hj).elim
    have hord : coverOrd ({Set.univ} : Finset (Set X)) ≤ 0 := by
      rw [coverOrd_le_iff_pointOrd]
      intro x
      unfold pointOrd
      rw [pointMult_eq_filter_card]
      simp [Finset.filter_singleton]
    exact ((dynOrd_le_coverOrd hcov hadm).trans hord).trans (Nat.zero_le _)
  | succ k =>
    obtain ⟨U, hcov, hadm, hord⟩ := exists_dynOrd_eq T.continuous (k + 1) hδ
    let g : X → X := (T.symm : X → X)^[k]
    have hg_cont : Continuous g := T.symm.continuous.iterate k
    let V : Finset (Set X) := U.image fun s => g ⁻¹' s
    have hVcov : IsFiniteOpenCover V := isFiniteOpenCover_preimage hg_cont hcov
    have hVadm : IsDynAdmissible (T.symm : X → X) (k + 1) δ V := by
      intro t ht j hj
      rcases Finset.mem_image.mp ht with ⟨s, hsU, rfl⟩
      have hsub : (T.symm : X → X)^[j] '' (g ⁻¹' s) ⊆ (T : X → X)^[k - j] '' s := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨g x, hx, ?_⟩
        have hcomp : ∀ (a : ℕ) (y : X), (T : X → X)^[a] ((T.symm : X → X)^[a] y) = y := by
          intro a
          induction a with
          | zero => intro y; rfl
          | succ a iha =>
            intro y
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply, iha, T.apply_symm_apply]
        have hjle : j ≤ k := Nat.lt_succ_iff.mp hj
        have hsplit : g x = (T.symm : X → X)^[k - j] ((T.symm : X → X)^[j] x) := by
          dsimp only [g]
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjle]
        rw [hsplit, hcomp (k - j)]
      have hbd : Bornology.IsBounded ((T : X → X)^[k - j] '' s) :=
        isCompact_univ.isBounded.subset (Set.subset_univ _)
      exact lt_of_le_of_lt (Metric.diam_mono hsub hbd) (hadm s hsU (k - j) (by omega))
    calc
      dynOrd (T.symm : X → X) (k + 1) δ ≤ coverOrd V := dynOrd_le_coverOrd hVcov hVadm
      _ ≤ coverOrd U := coverOrd_preimage_le g U
      _ = dynOrd (T : X → X) (k + 1) δ := hord

theorem dynOrd_symm_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    dynOrd (T.symm : X → X) n δ = dynOrd (T : X → X) n δ :=
  le_antisymm (dynOrd_symm_le T n hδ) (by simpa using dynOrd_symm_le T.symm n hδ)

/-- Inverting a homeomorphism preserves mean topological dimension. -/
theorem mdim_symm_eq {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    mdim (T.symm : X → X) = mdim (T : X → X) := by
  unfold mdim mdimAt
  refine iSup_congr fun δ => iSup_congr fun hδ => iInf_congr fun n => iInf_congr fun _ => ?_
  rw [dynOrd_symm_eq T n hδ]

/-! ### 2. Continuous flows, flow mean dimension, and time-scaling -/

/-- A continuous flow on a topological space `Y`: a jointly continuous `ℝ`-action. -/
structure Flow (Y : Type*) [TopologicalSpace Y] where
  /-- The time-`t` map `act t : Y → Y`. -/
  act : ℝ → Y → Y
  /-- Zero time acts as the identity. -/
  map_zero : ∀ y : Y, act 0 y = y
  /-- Additive action law `S_{t₁ + t₂} y = S_{t₂} (S_{t₁} y)`. -/
  map_add : ∀ (t₁ t₂ : ℝ) (y : Y), act (t₁ + t₂) y = act t₂ (act t₁ y)
  /-- Joint continuity in time and state. -/
  continuous_act : Continuous (fun p : ℝ × Y => act p.1 p.2)

namespace Flow

variable {Y : Type*} [TopologicalSpace Y]

lemma continuous_time (S : Flow Y) (t : ℝ) : Continuous (S.act t) :=
  S.continuous_act.comp (continuous_const.prodMk continuous_id)

/-- The time-`t` homeomorphism of a flow `S`, with inverse `S.act (-t)`. -/
def timeHomeomorph (S : Flow Y) (t : ℝ) : Y ≃ₜ Y where
  toFun := S.act t
  invFun := S.act (-t)
  left_inv y := by rw [← S.map_add, add_neg_cancel, S.map_zero]
  right_inv y := by rw [← S.map_add, neg_add_cancel, S.map_zero]
  continuous_toFun := S.continuous_time t
  continuous_invFun := S.continuous_time (-t)

@[simp]
lemma coe_timeHomeomorph (S : Flow Y) (t : ℝ) :
    (S.timeHomeomorph t : Y → Y) = S.act t := rfl

@[simp]
lemma coe_timeHomeomorph_symm (S : Flow Y) (t : ℝ) :
    ((S.timeHomeomorph t).symm : Y → Y) = S.act (-t) := rfl

lemma act_nat_mul (S : Flow Y) (t : ℝ) (n : ℕ) (y : Y) :
    (S.act t)^[n] y = S.act ((n : ℝ) * t) y := by
  induction n generalizing y with
  | zero => simp [S.map_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, ← S.map_add]
    congr 1
    push_cast
    ring

lemma act_int_mul (S : Flow Y) (t : ℝ) (k : ℤ) (y : Y) :
    ((S.timeHomeomorph t ^ k : Y ≃ₜ Y) : Y → Y) y = S.act ((k : ℝ) * t) y := by
  induction k using Int.induction_on generalizing y with
  | zero => simp [S.map_zero]
  | succ n ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, coe_timeHomeomorph, ih (S.act t y), ← S.map_add]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply]
    change ((S.timeHomeomorph t ^ (-(n : ℤ)) : Y ≃ₜ Y) : Y → Y) (S.act (-t) y) = _
    rw [ih (S.act (-t) y), ← S.map_add]
    congr 1
    push_cast
    ring

end Flow

/-- A finite family `U` of subsets of `Y` is flow-admissible at horizon `q` and tolerance `δ` if
every `S.act t '' s` for `s ∈ U` and `t ∈ [0, q]` has diameter strictly below `δ`. -/
def IsFlowAdmissible {Y : Type*} [MetricSpace Y] (S : Flow Y) (q δ : ℝ)
    (U : Finset (Set Y)) : Prop :=
  ∀ s ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) q, Metric.diam (S.act t '' s) < δ

/-- The least cover order over all finite open covers of `Y` that are flow-admissible at `(q, δ)`. -/
def flowDynOrd {Y : Type*} [MetricSpace Y] (S : Flow Y) (q δ : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset (Set Y), IsFiniteOpenCover U ∧ IsFlowAdmissible S q δ U ∧ coverOrd U = k}

/-- The scale-`δ` flow mean dimension rate: infimum over `q > 0` of `flowDynOrd S q δ / q`. -/
def flowMdimAt {Y : Type*} [MetricSpace Y] (S : Flow Y) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (q : ℝ) (_ : 0 < q), (flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q

/-- The mean topological dimension of a flow `(Y, S)`: supremum over `δ > 0` of `flowMdimAt S δ`. -/
def flowMdim {Y : Type*} [MetricSpace Y] (S : Flow Y) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), flowMdimAt S δ

lemma flowDynOrd_le_coverOrd {Y : Type*} [MetricSpace Y] {S : Flow Y} {q δ : ℝ}
    {U : Finset (Set Y)} (hcov : IsFiniteOpenCover U) (hadm : IsFlowAdmissible S q δ U) :
    flowDynOrd S q δ ≤ coverOrd U :=
  Nat.sInf_le ⟨U, hcov, hadm, rfl⟩

lemma flowMdimAt_le_div {Y : Type*} [MetricSpace Y] (S : Flow Y) (δ : ℝ) {q : ℝ} (hq : 0 < q) :
    flowMdimAt S δ ≤ (flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q :=
  iInf₂_le q hq

lemma flowMdimAt_le_flowMdim {Y : Type*} [MetricSpace Y] (S : Flow Y) {δ : ℝ} (hδ : 0 < δ) :
    flowMdimAt S δ ≤ flowMdim S :=
  le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ) => flowMdimAt S δ) δ hδ

/-- Uniform modulus of continuity of a flow `S` on a compact time interval `[a, b]` across compact
state space `Y`. -/
lemma Flow.exists_spatial_modulus {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Icc a b, ∀ x y : Y,
      dist x y < η → dist (S.act t x) (S.act t y) < ε := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have huc : UniformContinuousOn (fun p : ℝ × Y => S.act p.1 p.2) (Set.Icc a b ×ˢ Set.univ) :=
    hcomp.uniformContinuousOn_of_continuous S.continuous_act.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hmod⟩ := huc ε hε
  refine ⟨η, hη, fun t ht x y hxy => ?_⟩
  have hdist : dist (t, x) (t, y) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hxy
  exact hmod (t, x) ⟨ht, Set.mem_univ x⟩ (t, y) ⟨ht, Set.mem_univ y⟩ hdist

/-- Uniform modulus of continuity of a flow `S` in small time shifts across compact `Y`. -/
lemma Flow.exists_time_modulus {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ u : ℝ, |u| < δ₁ → ∀ y : Y,
      dist y (S.act u y) < ε := by
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set Y)) :=
    isCompact_Icc.prod isCompact_univ
  have huc : UniformContinuousOn (fun p : ℝ × Y => S.act p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) :=
    hcomp.uniformContinuousOn_of_continuous S.continuous_act.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hmod⟩ := huc ε hε
  refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun u hu y => ?_⟩
  have hu1 : |u| < 1 := lt_of_lt_of_le hu (min_le_right _ _)
  have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [abs_lt] at hu1
    exact ⟨le_of_lt hu1.1, le_of_lt hu1.2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdist : dist (0, y) (u, y) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, zero_sub, abs_neg]
    exact lt_of_lt_of_le hu (min_le_left _ _)
  simpa only [S.map_zero] using
    hmod (0, y) ⟨h0_mem, Set.mem_univ y⟩ (u, y) ⟨hu_mem, Set.mem_univ y⟩ hdist

/-- Existence of a flow-admissible finite open cover at any horizon `q` and tolerance `δ > 0`. -/
theorem exists_flowAdmissible_cover {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Set Y), IsFiniteOpenCover U ∧ IsFlowAdmissible S q δ U := by
  classical
  obtain ⟨η, hη, hmod⟩ := S.exists_spatial_modulus 0 q (half_pos hδ)
  have hcov_univ : (Set.univ : Set Y) ⊆ ⋃ y : Y, Metric.ball y (η / 3) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Metric.ball y (η / 3))
    (fun _ => Metric.isOpen_ball) hcov_univ
  refine ⟨t.image (fun y => Metric.ball y (η / 3)), ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨y, _, rfl⟩
    exact Metric.isOpen_ball
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro y hy
    have hy' := ht hy
    simp only [Set.mem_iUnion, exists_prop] at hy' ⊢
    rcases hy' with ⟨z, hz, hyz⟩
    exact ⟨Metric.ball z (η / 3), Finset.mem_image_of_mem _ hz, hyz⟩
  · intro s hs r hr
    rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
    have hle : Metric.diam (S.act r '' Metric.ball z (η / 3)) ≤ δ / 2 := by
      refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hδ)) ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have hx₁z : dist x₁ z < η / 3 := hx₁
      have hzx₂ : dist z x₂ < η / 3 := by rw [dist_comm]; exact hx₂
      have hxy : dist x₁ x₂ < η := by linarith [dist_triangle x₁ z x₂]
      exact le_of_lt (hmod r hr x₁ x₂ hxy)
    linarith

/-- On a compact metric space, `flowDynOrd S q δ` is achieved by an explicit admissible cover. -/
theorem exists_flowDynOrd_eq {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Set Y), IsFiniteOpenCover U ∧ IsFlowAdmissible S q δ U ∧
      coverOrd U = flowDynOrd S q δ := by
  obtain ⟨U₀, hcov₀, hadm₀⟩ := exists_flowAdmissible_cover S q hδ
  have hne :
      {k : ℕ | ∃ U : Finset (Set Y),
          IsFiniteOpenCover U ∧ IsFlowAdmissible S q δ U ∧ coverOrd U = k}.Nonempty :=
    ⟨coverOrd U₀, U₀, hcov₀, hadm₀, rfl⟩
  exact Nat.sInf_mem hne

theorem flowDynOrd_anti_diam {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) (q : ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    flowDynOrd S q δ₂ ≤ flowDynOrd S q δ₁ := by
  obtain ⟨U, hcov, hadm, hord⟩ := exists_flowDynOrd_eq S q hδ₁
  rw [← hord]
  exact flowDynOrd_le_coverOrd hcov fun s hs t ht => lt_of_lt_of_le (hadm s hs t ht) hδ

theorem flowDynOrd_mono_time {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {δ : ℝ} (hδ : 0 < δ) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    flowDynOrd S q₁ δ ≤ flowDynOrd S q₂ δ := by
  obtain ⟨U, hcov, hadm, hord⟩ := exists_flowDynOrd_eq S q₂ hδ
  rw [← hord]
  exact flowDynOrd_le_coverOrd hcov fun s hs t ht => hadm s hs t ⟨ht.1, ht.2.trans hq⟩

/-- **Subadditivity of flow dynamical cover order:** For `q₁, q₂ ≥ 0` and `δ > 0`,
`flowDynOrd S (q₁ + q₂) δ ≤ flowDynOrd S q₁ δ + flowDynOrd S q₂ δ`. -/
theorem flowDynOrd_add_le {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {q₁ q₂ : ℝ} (_hq₁ : 0 ≤ q₁) (_hq₂ : 0 ≤ q₂) {δ : ℝ} (hδ : 0 < δ) :
    flowDynOrd S (q₁ + q₂) δ ≤ flowDynOrd S q₁ δ + flowDynOrd S q₂ δ := by
  classical
  obtain ⟨U₁, hcov₁, hadm₁, hord₁⟩ := exists_flowDynOrd_eq S q₁ hδ
  obtain ⟨U₂, hcov₂, hadm₂, hord₂⟩ := exists_flowDynOrd_eq S q₂ hδ
  let U₂' : Finset (Set Y) := U₂.image fun s => S.act q₁ ⁻¹' s
  have hcov₂' : IsFiniteOpenCover U₂' := isFiniteOpenCover_preimage (S.continuous_time q₁) hcov₂
  obtain ⟨V, hVcov, hVref₁, hVref₂, hVord⟩ := exists_pointwise_refinement_two hcov₁ hcov₂'
  have hVadm : IsFlowAdmissible S (q₁ + q₂) δ V := by
    intro s hs t ht
    have hbd : ∀ w : Set Y, Bornology.IsBounded w := fun w =>
      isCompact_univ.isBounded.subset (Set.subset_univ w)
    by_cases ht1 : t ≤ q₁
    · obtain ⟨u, huU₁, hsu⟩ := hVref₁ s hs
      exact lt_of_le_of_lt (Metric.diam_mono (Set.image_mono hsu) (hbd _))
        (hadm₁ u huU₁ t ⟨ht.1, ht1⟩)
    · push Not at ht1
      obtain ⟨w, hwU₂', hsw⟩ := hVref₂ s hs
      rcases Finset.mem_image.mp hwU₂' with ⟨u, huU₂, rfl⟩
      have hsub : S.act t '' s ⊆ S.act (t - q₁) '' u := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨S.act q₁ y, hsw hy, ?_⟩
        rw [← S.map_add, add_sub_cancel]
      have htr : t - q₁ ∈ Set.Icc (0 : ℝ) q₂ := ⟨by linarith, by linarith [ht.2]⟩
      exact lt_of_le_of_lt (Metric.diam_mono hsub (hbd _)) (hadm₂ u huU₂ (t - q₁) htr)
  have hVord_le : coverOrd V ≤ flowDynOrd S q₁ δ + flowDynOrd S q₂ δ := by
    rw [coverOrd_le_iff_pointOrd]
    intro y
    calc
      pointOrd V y ≤ pointOrd U₁ y + pointOrd U₂' y := hVord y
      _ ≤ coverOrd U₁ + coverOrd U₂' :=
        add_le_add (pointOrd_le_coverOrd U₁ y) (pointOrd_le_coverOrd U₂' y)
      _ ≤ coverOrd U₁ + coverOrd U₂ := add_le_add le_rfl (coverOrd_preimage_le (S.act q₁) U₂)
      _ = flowDynOrd S q₁ δ + flowDynOrd S q₂ δ := by rw [hord₁, hord₂]
  exact (flowDynOrd_le_coverOrd hVcov hVadm).trans hVord_le

/-- Iterated subadditivity of flow dynamical cover order:
`flowDynOrd S (m * q) δ ≤ m * flowDynOrd S q δ` for `m ≥ 1` and `q ≥ 0`. -/
theorem flowDynOrd_mul_le {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    flowDynOrd S ((m : ℝ) * q) δ ≤ m * flowDynOrd S q δ := by
  refine Nat.le_induction ?_ ?_ m hm
  · simp
  · intro k hk ih
    have hmul : (((k + 1 : ℕ) : ℝ) * q) = (k : ℝ) * q + q := by push_cast; ring
    rw [hmul]
    calc
      flowDynOrd S ((k : ℝ) * q + q) δ
          ≤ flowDynOrd S ((k : ℝ) * q) δ + flowDynOrd S q δ :=
            flowDynOrd_add_le S (mul_nonneg (Nat.cast_nonneg k) hq) hq hδ
      _ ≤ k * flowDynOrd S q δ + flowDynOrd S q δ := Nat.add_le_add_right ih _
      _ = (k + 1) * flowDynOrd S q δ := by ring

/-- Tail-infimum characterization: for any `q₀ > 0`, `flowMdimAt S δ` equals the infimum of
`flowDynOrd S q δ / q` over `q ≥ q₀`. -/
theorem flowMdimAt_eq_iInf_ge {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {δ : ℝ} (hδ : 0 < δ) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    flowMdimAt S δ = ⨅ (q : ℝ) (_ : q₀ ≤ q), (flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun q hq => ?_
    exact flowMdimAt_le_div S δ (lt_of_lt_of_le hq₀ hq)
  · refine le_iInf₂ fun q hq => ?_
    let m : ℕ := max 1 (Nat.ceil (q₀ / q))
    have hm1 : 1 ≤ m := le_max_left 1 _
    have hmq_ge : q₀ ≤ (m : ℝ) * q := by
      have hceil : q₀ / q ≤ (m : ℝ) :=
        (Nat.le_ceil (q₀ / q)).trans (Nat.cast_le.mpr (le_max_right 1 _))
      exact (div_le_iff₀ hq).mp hceil
    have hm_ne : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hofReal_mul : ENNReal.ofReal ((m : ℝ) * q) = (m : ℝ≥0∞) * ENNReal.ofReal q := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    calc
      (⨅ (r : ℝ) (_ : q₀ ≤ r), (flowDynOrd S r δ : ℝ≥0∞) / ENNReal.ofReal r)
          ≤ (flowDynOrd S ((m : ℝ) * q) δ : ℝ≥0∞) / ENNReal.ofReal ((m : ℝ) * q) :=
            iInf₂_le ((m : ℝ) * q) hmq_ge
      _ ≤ ((m * flowDynOrd S q δ : ℕ) : ℝ≥0∞) / ((m : ℝ≥0∞) * ENNReal.ofReal q) := by
            rw [hofReal_mul]
            exact ENNReal.div_le_div_right (Nat.cast_le.mpr (flowDynOrd_mul_le S hm1 (le_of_lt hq) hδ)) _
      _ = ((m : ℝ≥0∞) * (flowDynOrd S q δ : ℝ≥0∞)) / ((m : ℝ≥0∞) * ENNReal.ofReal q) := by
            rw [Nat.cast_mul]
      _ = (flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q :=
            ENNReal.mul_div_mul_left _ _ hm_ne (ENNReal.natCast_ne_top m)

/-- Subadditive limit for flow dynamical cover order:
`flowDynOrd S q δ / q → flowMdimAt S δ` as `q → ∞`. -/
theorem tendsto_flowDynOrd_div {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun q : ℝ => (flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q)
      Filter.atTop (nhds (flowMdimAt S δ)) := by
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro a ha
    refine Filter.eventually_atTop.mpr ⟨1, fun q hq => ?_⟩
    exact lt_of_lt_of_le ha (flowMdimAt_le_div S δ (lt_of_lt_of_le one_pos hq))
  · intro b hb
    have hlt : ∃ q₀ : ℝ, 0 < q₀ ∧ (flowDynOrd S q₀ δ : ℝ≥0∞) / ENNReal.ofReal q₀ < b := by
      have := iInf_lt_iff.mp hb
      rcases this with ⟨q₀, hq₀_lt⟩
      rcases iInf_lt_iff.mp hq₀_lt with ⟨hq₀, hlt⟩
      exact ⟨q₀, hq₀, hlt⟩
    rcases hlt with ⟨q₀, hq₀, hq₀_lt⟩
    let D : ℕ := flowDynOrd S q₀ δ
    have hD_lt : (D : ℝ≥0∞) / ENNReal.ofReal q₀ < b := hq₀_lt
    -- If D = 0, then flowDynOrd S q δ = 0 for all q ≥ q₀ (actually for all q ≥ 0!).
    by_cases hD0 : D = 0
    · refine Filter.eventually_atTop.mpr ⟨q₀, fun q hq => ?_⟩
      let m : ℕ := max 1 (Nat.ceil (q / q₀))
      have hm1 : 1 ≤ m := le_max_left 1 _
      have hqm : q ≤ (m : ℝ) * q₀ := by
        have hceil : q / q₀ ≤ (m : ℝ) :=
          (Nat.le_ceil (q / q₀)).trans (Nat.cast_le.mpr (le_max_right 1 _))
        exact (div_le_iff₀ hq₀).mp hceil
      have hzero : flowDynOrd S q δ = 0 := by
        have hle := (flowDynOrd_mono_time S hδ hqm).trans
          (flowDynOrd_mul_le S hm1 (le_of_lt hq₀) hδ)
        change flowDynOrd S q δ ≤ m * D at hle
        rw [hD0, mul_zero] at hle
        exact Nat.eq_zero_of_le_zero hle
      rw [hzero, Nat.cast_zero, ENNReal.zero_div]
      exact lt_of_le_of_lt zero_le hb
    · -- D > 0, so (D / q₀ : ℝ≥0∞) is finite and strictly below b.
      have hlhs_ne_top : (D : ℝ≥0∞) / ENNReal.ofReal q₀ ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.natCast_ne_top D) (ENNReal.ofReal_pos.mpr hq₀).ne'
      have hratio_pos : (0 : ℝ) < (D : ℝ) / q₀ := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)) hq₀
      -- Pick a finite upper bound b' with (D / q₀) < b' ≤ b.
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ((D : ℝ) / q₀ + ε) < b := by
        by_cases hb_top : b = ⊤
        · subst hb_top
          exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
        · have hreal_lt : (D : ℝ) / q₀ < b.toReal := by
            have := (ENNReal.toReal_lt_toReal hlhs_ne_top hb_top).mpr hD_lt
            rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (le_of_lt hq₀)] at this
          refine ⟨(b.toReal - (D : ℝ) / q₀) / 2, by linarith, ?_⟩
          have hsum_lt : (D : ℝ) / q₀ + (b.toReal - (D : ℝ) / q₀) / 2 < b.toReal := by linarith
          calc
            ENNReal.ofReal ((D : ℝ) / q₀ + (b.toReal - (D : ℝ) / q₀) / 2)
                < ENNReal.ofReal b.toReal :=
                  (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hsum_lt
            _ = b := ENNReal.ofReal_toReal hb_top
      rcases hex_eps with ⟨ε, hε, hε_lt⟩
      obtain ⟨M, hM⟩ := exists_nat_gt ((D : ℝ) / (q₀ * ε))
      refine Filter.eventually_atTop.mpr ⟨((M + 1 : ℕ) : ℝ) * q₀, fun q hq => ?_⟩
      have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq
      let k : ℕ := Nat.floor (q / q₀)
      have hk_ge : M + 1 ≤ k := by
        refine Nat.le_floor ?_
        exact (le_div_iff₀ hq₀).mpr hq
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact Nat.cast_pos.mpr (by omega)
      have hq_le : q ≤ ((k + 1 : ℕ) : ℝ) * q₀ := by
        have hlt : q / q₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one (q / q₀)
        have hle : q / q₀ ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact (div_le_iff₀ hq₀).mp hle
      have hq_ge : (k : ℝ) * q₀ ≤ q := (le_div_iff₀ hq₀).mp (Nat.floor_le (div_nonneg (le_of_lt hq_pos) (le_of_lt hq₀)))
      have hord_le : flowDynOrd S q δ ≤ (k + 1) * D :=
        (flowDynOrd_mono_time S hδ hq_le).trans
          (flowDynOrd_mul_le S (Nat.succ_le_succ (Nat.zero_le k)) (le_of_lt hq₀) hδ)
      have hdiv_real : (((k + 1) * D : ℕ) : ℝ) / q ≤ (D : ℝ) / q₀ + ε := by
        have h1 : (((k + 1) * D : ℕ) : ℝ) / q ≤ (((k + 1) * D : ℕ) : ℝ) / ((k : ℝ) * q₀) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hk_pos hq₀) hq_ge
        have h2 : (((k + 1) * D : ℕ) : ℝ) / ((k : ℝ) * q₀) = (D : ℝ) / q₀ + (D : ℝ) / ((k : ℝ) * q₀) := by
          push_cast
          field_simp
        have h3 : (D : ℝ) / ((k : ℝ) * q₀) ≤ ε := by
          have hkM : (D : ℝ) / (q₀ * ε) < (k : ℝ) := by
            have : (M : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (by omega)
            linarith
          have hmul : (D : ℝ) < (k : ℝ) * (q₀ * ε) := (div_lt_iff₀ (mul_pos hq₀ hε)).mp hkM
          exact (div_le_iff₀ (mul_pos hk_pos hq₀)).mpr (by linarith)
        linarith
      calc
        (flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q
            ≤ (((k + 1) * D : ℕ) : ℝ≥0∞) / ENNReal.ofReal q :=
              ENNReal.div_le_div_right (Nat.cast_le.mpr hord_le) _
        _ = ENNReal.ofReal ((((k + 1) * D : ℕ) : ℝ) / q) := by
              rw [ENNReal.ofReal_div_of_pos hq_pos, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((D : ℝ) / q₀ + ε) := ENNReal.ofReal_le_ofReal hdiv_real
        _ < b := hε_lt

/-- Helper: if `x ≤ a + b / n` for all `n ≥ 1` with `a, b < ⊤`, then `x ≤ a`. -/
private lemma ennreal_le_of_forall_le_add_div_ennreal {x a b : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : ∀ n : ℕ, 1 ≤ n → x ≤ a + b / (n : ℝ≥0∞)) :
    x ≤ a := by
  by_contra hgt
  push Not at hgt
  have hx_ne_top : x ≠ ⊤ := by
    have h1 := h 1 le_rfl
    simp only [Nat.cast_one, div_one] at h1
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) h1
  have hreal_lt : a.toReal < x.toReal := (ENNReal.toReal_lt_toReal ha hx_ne_top).mpr hgt
  let η : ℝ := x.toReal - a.toReal
  have hη : 0 < η := sub_pos.mpr hreal_lt
  obtain ⟨k, hk⟩ := exists_nat_gt (b.toReal / η)
  have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hle := h (k + 1) hn1
  have hrhs_ne_top : a + b / ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ha, ENNReal.div_ne_top hb (by positivity)⟩
  have hmono := ENNReal.toReal_mono hrhs_ne_top hle
  rw [ENNReal.toReal_add ha (ENNReal.div_ne_top hb (by positivity)),
    ENNReal.toReal_div, ENNReal.toReal_natCast] at hmono
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hη_le : η ≤ b.toReal / ((k + 1 : ℕ) : ℝ) := by dsimp [η]; linarith
  have hmul : η * ((k + 1 : ℕ) : ℝ) ≤ b.toReal := (le_div_iff₀ hk_pos).mp hη_le
  have hlt_k1 : b.toReal / η < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hgt_mul : b.toReal < η * ((k + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hη).mp hlt_k1
    linarith
  linarith

/-- Positive time-scaling identity: for `h > 0`, `mdim (S.act h) = ENNReal.ofReal h * flowMdim S`. -/
private theorem mdim_timeMap_eq_mul_flowMdim_of_pos {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {h : ℝ} (hh : 0 < h) :
    mdim (S.act h) = ENNReal.ofReal h * flowMdim S := by
  have hh_ne : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  have hh_top : ENNReal.ofReal h ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · -- Direction 1: mdim (S.act h) ≤ h * flowMdim S
    refine iSup₂_le fun δ hδ => ?_
    suffices hinv : (ENNReal.ofReal h)⁻¹ * mdimAt (S.act h) δ ≤ flowMdim S by
      calc
        mdimAt (S.act h) δ = ENNReal.ofReal h * ((ENNReal.ofReal h)⁻¹ * mdimAt (S.act h) δ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hh_ne hh_top, one_mul]
        _ ≤ ENNReal.ofReal h * flowMdim S := by gcongr
    refine le_trans ?_ (flowMdimAt_le_flowMdim S hδ)
    refine le_iInf₂ fun q hq => ?_
    suffices hmul : mdimAt (S.act h) δ ≤
        ENNReal.ofReal h * ((flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q) by
      calc
        (ENNReal.ofReal h)⁻¹ * mdimAt (S.act h) δ
            ≤ (ENNReal.ofReal h)⁻¹ *
                (ENNReal.ofReal h * ((flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q)) := by gcongr
        _ = (flowDynOrd S q δ : ℝ≥0∞) / ENNReal.ofReal q := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hh_ne hh_top, one_mul]
    let D : ℕ := flowDynOrd S q δ
    have ha_top : ENNReal.ofReal h * ((D : ℝ≥0∞) / ENNReal.ofReal q) ≠ ⊤ :=
      ENNReal.mul_ne_top hh_top
        (ENNReal.div_ne_top (ENNReal.natCast_ne_top D) (ENNReal.ofReal_pos.mpr hq).ne')
    refine ennreal_le_of_forall_le_add_div_ennreal ha_top (ENNReal.natCast_ne_top D) fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let m : ℕ := Nat.ceil ((n : ℝ) * h / q)
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    have hnh_le : (n : ℝ) * h ≤ (m : ℝ) * q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
    have hm_lt : (m : ℝ) < (n : ℝ) * h / q + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hh)) (le_of_lt hq))
    have hd_le : dynOrd (S.act h) n δ ≤ flowDynOrd S ((m : ℝ) * q) δ := by
      obtain ⟨U, hcov, hadm, hord⟩ := exists_flowDynOrd_eq S ((m : ℝ) * q) hδ
      rw [← hord]
      refine dynOrd_le_coverOrd hcov fun s hs j hj => ?_
      have hset : (S.act h)^[j] '' s = S.act ((j : ℝ) * h) '' s := by
        ext y
        simp only [Set.mem_image, Flow.act_nat_mul]
      rw [hset]
      have hjt : (j : ℝ) * h ∈ Set.Icc (0 : ℝ) ((m : ℝ) * q) := by
        refine ⟨mul_nonneg (Nat.cast_nonneg j) (le_of_lt hh), ?_⟩
        have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt hj)
        exact (mul_le_mul_of_nonneg_right hjn (le_of_lt hh)).trans hnh_le
      exact hadm s hs ((j : ℝ) * h) hjt
    have hord_le : dynOrd (S.act h) n δ ≤ m * D :=
      hd_le.trans (flowDynOrd_mul_le S hm1 (le_of_lt hq) hδ)
    have hm_enn : (m : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) * h / q) + 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hh)) (le_of_lt hq))
          zero_le_one]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hm_lt)
    have hterm :
        (ENNReal.ofReal ((n : ℝ) * h / q) * (D : ℝ≥0∞)) / (n : ℝ≥0∞) =
          ENNReal.ofReal h * ((D : ℝ≥0∞) / ENNReal.ofReal q) := by
      have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
      rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ENNReal.ofReal_natCast]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      calc
        (n : ℝ≥0∞)⁻¹ * (((ENNReal.ofReal q)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal h)) * (D : ℝ≥0∞))
            = ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)) * (ENNReal.ofReal h * ((ENNReal.ofReal q)⁻¹ * (D : ℝ≥0∞))) := by
              ring
        _ = ENNReal.ofReal h * ((ENNReal.ofReal q)⁻¹ * (D : ℝ≥0∞)) := by
              rw [ENNReal.inv_mul_cancel hn_ne (ENNReal.natCast_ne_top n), one_mul]
    calc
      mdimAt (S.act h) δ ≤ (dynOrd (S.act h) n δ : ℝ≥0∞) / (n : ℝ≥0∞) :=
        mdimAt_le_div (S.act h) δ hn
      _ ≤ ((m * D : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) :=
        ENNReal.div_le_div_right (Nat.cast_le.mpr hord_le) _
      _ = ((m : ℝ≥0∞) * (D : ℝ≥0∞)) / (n : ℝ≥0∞) := by rw [Nat.cast_mul]
      _ ≤ ((ENNReal.ofReal ((n : ℝ) * h / q) + 1) * (D : ℝ≥0∞)) / (n : ℝ≥0∞) := by gcongr
      _ = (ENNReal.ofReal ((n : ℝ) * h / q) * (D : ℝ≥0∞)) / (n : ℝ≥0∞) + (D : ℝ≥0∞) / (n : ℝ≥0∞) := by
        rw [add_mul, one_mul, ENNReal.add_div]
      _ = ENNReal.ofReal h * ((D : ℝ≥0∞) / ENNReal.ofReal q) + (D : ℝ≥0∞) / (n : ℝ≥0∞) := by
        rw [hterm]
  · -- Direction 2: h * flowMdim S ≤ mdim (S.act h)
    suffices hinv : flowMdim S ≤ (ENNReal.ofReal h)⁻¹ * mdim (S.act h) by
      calc
        ENNReal.ofReal h * flowMdim S
            ≤ ENNReal.ofReal h * ((ENNReal.ofReal h)⁻¹ * mdim (S.act h)) := by gcongr
        _ = mdim (S.act h) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hh_ne hh_top, one_mul]
    refine iSup₂_le fun δ hδ => ?_
    obtain ⟨η, hη, hmod⟩ := S.exists_spatial_modulus 0 h (half_pos hδ)
    suffices hmul : ENNReal.ofReal h * flowMdimAt S δ ≤ mdimAt (S.act h) η by
      calc
        flowMdimAt S δ = (ENNReal.ofReal h)⁻¹ * (ENNReal.ofReal h * flowMdimAt S δ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hh_ne hh_top, one_mul]
        _ ≤ (ENNReal.ofReal h)⁻¹ * mdimAt (S.act h) η := by gcongr
        _ ≤ (ENNReal.ofReal h)⁻¹ * mdim (S.act h) := by
          have := mdimAt_le_mdim (S.act h) hη
          gcongr
    refine le_iInf₂ fun n hn => ?_
    have hnh_pos : 0 < (n : ℝ) * h := mul_pos (Nat.cast_pos.mpr (by omega)) hh
    have hord_le : flowDynOrd S ((n : ℝ) * h) δ ≤ dynOrd (S.act h) n η := by
      obtain ⟨U, hcov, hadm, hord⟩ := exists_dynOrd_eq (S.continuous_time h) n hη
      rw [← hord]
      refine flowDynOrd_le_coverOrd hcov fun s hs t ht => ?_
      -- Write t = j * h + r with j < n and r ∈ [0, h].
      have hdecomp : ∃ j : ℕ, j < n ∧ ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) h ∧ t = (j : ℝ) * h + r := by
        by_cases ht_eq : t = (n : ℝ) * h
        · refine ⟨n - 1, by omega, h, ⟨le_of_lt hh, le_rfl⟩, ?_⟩
          rw [ht_eq, Nat.cast_sub hn, Nat.cast_one]
          ring
        · have ht_lt : t < (n : ℝ) * h := lt_of_le_of_ne ht.2 ht_eq
          let j : ℕ := Nat.floor (t / h)
          have hj_lt : j < n := by
            have hlt_real : (j : ℝ) < (n : ℝ) :=
              lt_of_le_of_lt (Nat.floor_le (div_nonneg ht.1 (le_of_lt hh)))
                ((div_lt_iff₀ hh).mpr ht_lt)
            exact Nat.cast_lt.mp hlt_real
          have h1 : (j : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht.1 (le_of_lt hh)))
          have h2 : t < ((j : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
          exact ⟨j, hj_lt, t - (j : ℝ) * h, ⟨by linarith, by linarith⟩, by ring⟩
      rcases hdecomp with ⟨j, hj, r, hr, rfl⟩
      have hdiam_le : Metric.diam (S.act ((j : ℝ) * h + r) '' s) ≤ δ / 2 := by
        refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hδ)) ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [S.map_add, S.map_add]
        have hx' : S.act ((j : ℝ) * h) x ∈ (S.act h)^[j] '' s :=
          ⟨x, hx, S.act_nat_mul h j x⟩
        have hy' : S.act ((j : ℝ) * h) y ∈ (S.act h)^[j] '' s :=
          ⟨y, hy, S.act_nat_mul h j y⟩
        have hbd : Bornology.IsBounded ((S.act h)^[j] '' s) :=
          isCompact_univ.isBounded.subset (Set.subset_univ _)
        have hdist : dist (S.act ((j : ℝ) * h) x) (S.act ((j : ℝ) * h) y) < η :=
          lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hx' hy') (hadm s hs j hj)
        exact le_of_lt (hmod r hr _ _ hdist)
      linarith
    have hmul_div :
        ENNReal.ofReal h * ((flowDynOrd S ((n : ℝ) * h) δ : ℝ≥0∞) / ENNReal.ofReal ((n : ℝ) * h)) =
          (flowDynOrd S ((n : ℝ) * h) δ : ℝ≥0∞) / (n : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega))) (Or.inl (ENNReal.natCast_ne_top n))]
      calc
        ENNReal.ofReal h * (((n : ℝ≥0∞)⁻¹ * (ENNReal.ofReal h)⁻¹) * (flowDynOrd S ((n : ℝ) * h) δ : ℝ≥0∞))
            = (ENNReal.ofReal h * (ENNReal.ofReal h)⁻¹) * ((n : ℝ≥0∞)⁻¹ * (flowDynOrd S ((n : ℝ) * h) δ : ℝ≥0∞)) := by
              ring
        _ = (n : ℝ≥0∞)⁻¹ * (flowDynOrd S ((n : ℝ) * h) δ : ℝ≥0∞) := by
              rw [ENNReal.mul_inv_cancel hh_ne hh_top, one_mul]
    calc
      ENNReal.ofReal h * flowMdimAt S δ
          ≤ ENNReal.ofReal h *
              ((flowDynOrd S ((n : ℝ) * h) δ : ℝ≥0∞) / ENNReal.ofReal ((n : ℝ) * h)) := by
            have := flowMdimAt_le_div S δ hnh_pos
            gcongr
      _ = (flowDynOrd S ((n : ℝ) * h) δ : ℝ≥0∞) / (n : ℝ≥0∞) := hmul_div
      _ ≤ (dynOrd (S.act h) n η : ℝ≥0∞) / (n : ℝ≥0∞) :=
            ENNReal.div_le_div_right (Nat.cast_le.mpr hord_le) _

/-- **Time-scaling identity:** For every nonzero `h : ℝ`, the discrete time-`h` map of a
continuous flow `S` on a compact metric space has mean dimension `|h| * flowMdim S`. -/
theorem mdim_timeMap_eq_mul_flowMdim {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {h : ℝ} (hh : h ≠ 0) :
    mdim (S.act h) = ENNReal.ofReal |h| * flowMdim S := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have hpos' : 0 < -h := neg_pos.mpr hneg
    have hsymm : mdim (S.act h) = mdim (S.act (-h)) := by
      simpa only [Flow.coe_timeHomeomorph, Flow.coe_timeHomeomorph_symm] using
        (mdim_symm_eq (S.timeHomeomorph h)).symm
    rw [hsymm, abs_of_neg hneg]
    exact mdim_timeMap_eq_mul_flowMdim_of_pos S hpos'
  · rw [abs_of_pos hpos]
    exact mdim_timeMap_eq_mul_flowMdim_of_pos S hpos

/-- **Time-one equality:** The mean dimension of a continuous flow on a compact metric space equals
the mean dimension of its time-one map. -/
theorem flowMdim_eq_mdim_timeOne {Y : Type*} [MetricSpace Y] [CompactSpace Y] (S : Flow Y) :
    flowMdim S = mdim (S.act 1) := by
  have h := mdim_timeMap_eq_mul_flowMdim S one_ne_zero
  simp only [abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h.symm

/-! ### 3. Unit suspension of `(X, T)` as a compact metric space with its flow -/

/-- The equivalence relation `(x, t + n) ~ (T^n x, t)` on `X × ℝ` defining the unit suspension
(mapping torus) of a homeomorphism `T : X ≃ₜ X`. -/
def suspSetoid {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) : Setoid (X × ℝ) where
  r p q := ∃ n : ℤ, p.2 = q.2 + (n : ℝ) ∧ (T ^ n) p.1 = q.1
  iseqv :=
    { refl := fun p => ⟨0, by simp, by simp⟩
      symm := by
        rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ⟨n, ht, hx⟩
        refine ⟨-n, by push_cast; linarith, ?_⟩
        rw [← hx, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
        rfl
      trans := by
        rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ⟨x₃, t₃⟩ ⟨n, ht₁, hx₁⟩ ⟨m, ht₂, hx₂⟩
        refine ⟨m + n, by push_cast; linarith, ?_⟩
        rw [zpow_add, Homeomorph.mul_apply, hx₁, hx₂] }

/-- The unit suspension `(X × ℝ) / ((x, t + 1) ~ (T x, t))` of a homeomorphism `T : X ≃ₜ X`. -/
@[ext]
structure UnitSuspension {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) : Type _ where
  /-- Underlying equivalence class in `Quotient (suspSetoid T)`. -/
  toQuot : Quotient (suspSetoid T)

namespace UnitSuspension

/-- Quotient projection `X × ℝ → UnitSuspension T`. -/
def ofProd {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (p : X × ℝ) : UnitSuspension T :=
  ⟨Quotient.mk (suspSetoid T) p⟩

lemma ofProd_surjective {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    Function.Surjective (ofProd T) := fun ⟨q⟩ => by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  exact ⟨p, rfl⟩

lemma ofProd_eq_iff {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) {x₁ x₂ : X} {t₁ t₂ : ℝ} :
    ofProd T (x₁, t₁) = ofProd T (x₂, t₂) ↔ ∃ n : ℤ, t₁ = t₂ + (n : ℝ) ∧ (T ^ n) x₁ = x₂ := by
  constructor
  · intro h
    exact Quotient.exact (congrArg UnitSuspension.toQuot h)
  · intro h
    exact UnitSuspension.ext (Quotient.sound h)

lemma ofProd_add_int {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (x : X) (t : ℝ) (n : ℤ) :
    ofProd T (x, t + (n : ℝ)) = ofProd T ((T ^ n) x, t) :=
  (ofProd_eq_iff T).mpr ⟨n, rfl, rfl⟩

lemma ofProd_add_one {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (x : X) (t : ℝ) :
    ofProd T (x, t + 1) = ofProd T (T x, t) := by
  simpa using ofProd_add_int T x t 1

lemma ofProd_floor_fract {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (x : X) (t : ℝ) :
    ofProd T (x, t) = ofProd T ((T ^ ⌊t⌋) x, Int.fract t) :=
  (ofProd_eq_iff T).mpr ⟨⌊t⌋, by rw [Int.fract]; ring, rfl⟩

lemma exists_rep_Ico {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (z : UnitSuspension T) :
    ∃ x : X, ∃ τ : ℝ, τ ∈ Set.Ico (0 : ℝ) 1 ∧ z = ofProd T (x, τ) := by
  obtain ⟨⟨x, t⟩, rfl⟩ := ofProd_surjective T z
  exact ⟨(T ^ ⌊t⌋) x, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ofProd_floor_fract T x t⟩

/-- Isometric distance map `x ↦ (z ↦ dist x z)` from a compact metric space `X` into `C(X, ℝ)`. -/
private def distMap {X : Type*} [MetricSpace X] (x : X) : C(X, ℝ) :=
  ⟨fun z => dist x z, continuous_const.dist continuous_id⟩

private lemma continuous_distMap {X : Type*} [MetricSpace X] [CompactSpace X] :
    Continuous (distMap (X := X)) := by
  refine LipschitzWith.continuous (K := 1) fun x y => ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ContinuousMap.dist_le dist_nonneg]
  intro z
  change |dist x z - dist y z| ≤ dist x y
  exact abs_dist_sub_le x y z

private lemma distMap_injective {X : Type*} [MetricSpace X] :
    Function.Injective (distMap (X := X)) := by
  intro x y hxy
  have hval : dist x y = dist y y := congrFun (congrArg DFunLike.coe hxy) y
  rw [dist_self] at hval
  exact dist_eq_zero.mp hval

/-- Continuous embedding formula on a single fundamental slab `X × [n, n + 1]`. -/
private def slabEmbed {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (n : ℤ) (p : X × ℝ) : UnitAddCircle × C(X, ℝ) × C(X, ℝ) :=
  let τ : ℝ := p.2 - (n : ℝ)
  let y : X := (T ^ n) p.1
  ((p.2 : UnitAddCircle),
    min τ (1 - τ) • distMap y,
    max 0 (1 / 2 - τ) • distMap y + max 0 (τ - 1 / 2) • distMap (T y))

private lemma continuous_slabEmbed {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (n : ℤ) :
    Continuous (slabEmbed T n) := by
  have hτ : Continuous (fun p : X × ℝ => p.2 - (n : ℝ)) := continuous_snd.sub continuous_const
  have hy : Continuous (fun p : X × ℝ => (T ^ n) p.1) := (T ^ n).continuous.comp continuous_fst
  have hky : Continuous (fun p : X × ℝ => distMap ((T ^ n) p.1)) :=
    continuous_distMap.comp hy
  have hkTy : Continuous (fun p : X × ℝ => distMap (T ((T ^ n) p.1))) :=
    continuous_distMap.comp (T.continuous.comp hy)
  have h1 : Continuous (fun p : X × ℝ => (p.2 : UnitAddCircle)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd
  have h2 : Continuous (fun p : X × ℝ => min (p.2 - (n : ℝ)) (1 - (p.2 - (n : ℝ))) •
      distMap ((T ^ n) p.1)) :=
    (hτ.min (continuous_const.sub hτ)).smul hky
  have h3 : Continuous (fun p : X × ℝ =>
      max (0 : ℝ) (1 / 2 - (p.2 - (n : ℝ))) • distMap ((T ^ n) p.1) +
      max (0 : ℝ) ((p.2 - (n : ℝ)) - 1 / 2) • distMap (T ((T ^ n) p.1))) :=
    ((continuous_const.max (continuous_const.sub hτ)).smul hky).add
      ((continuous_const.max (hτ.sub continuous_const)).smul hkTy)
  exact h1.prodMk (h2.prodMk h3)

/-- Raw embedding map `X × ℝ → UnitAddCircle × C(X, ℝ) × C(X, ℝ)` descending to `UnitSuspension T`. -/
private def embedRaw {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (p : X × ℝ) : UnitAddCircle × C(X, ℝ) × C(X, ℝ) :=
  slabEmbed T ⌊p.2⌋ p

private lemma embedRaw_eq_of_rel {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {p q : X × ℝ} (h : (suspSetoid T).r p q) :
    embedRaw T p = embedRaw T q := by
  rcases h with ⟨n, ht, hx⟩
  have hfloor : ⌊p.2⌋ = ⌊q.2⌋ + n := by
    rw [ht, Int.floor_add_intCast]
  have hτ : p.2 - (⌊p.2⌋ : ℝ) = q.2 - (⌊q.2⌋ : ℝ) := by
    rw [ht, Int.floor_add_intCast]
    push_cast
    ring
  have hy : (T ^ ⌊p.2⌋) p.1 = (T ^ ⌊q.2⌋) q.1 := by
    rw [hfloor, zpow_add, Homeomorph.mul_apply, hx]
  have hcirc : (p.2 : UnitAddCircle) = (q.2 : UnitAddCircle) := by
    rw [ht, QuotientAddGroup.eq]
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    ring
  unfold embedRaw slabEmbed
  dsimp only
  rw [hcirc, hτ, hy]

/-- Continuous injective embedding of `UnitSuspension T` into `UnitAddCircle × C(X, ℝ) × C(X, ℝ)`. -/
def embed {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    UnitSuspension T → UnitAddCircle × C(X, ℝ) × C(X, ℝ) :=
  fun z => Quotient.lift (embedRaw T) (fun _ _ h => embedRaw_eq_of_rel T h) z.toQuot

lemma embed_ofProd {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) (p : X × ℝ) :
    embed T (ofProd T p) = embedRaw T p := rfl

lemma embedRaw_eq_slabEmbed_on_Icc {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (n : ℤ) {p : X × ℝ} (hp : p.2 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    embedRaw T p = slabEmbed T n p := by
  rcases eq_or_lt_of_le hp.2 with htop | hlt
  · have hfloor : ⌊p.2⌋ = n + 1 := by
      rw [htop]
      have : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; rfl
      rw [this, Int.floor_intCast]
    have hpow : (T ^ (n + 1)) p.1 = T ((T ^ n) p.1) := by
      rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
    unfold embedRaw slabEmbed
    dsimp only
    rw [hfloor, htop, hpow]
    push_cast
    have h1 : (n : ℝ) + 1 - ((n : ℝ) + 1) = 0 := by ring
    have h2 : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
    rw [h1, h2]
    norm_num
  · have hfloor : ⌊p.2⌋ = n := Int.floor_eq_iff.mpr ⟨hp.1, hlt⟩
    unfold embedRaw
    rw [hfloor]

private lemma continuous_embedRaw {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Continuous (embedRaw T) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, t₀⟩
  let n : ℤ := ⌊t₀⌋
  let S₁ : Set (X × ℝ) := Set.univ ×ˢ Set.Icc ((n - 1 : ℤ) : ℝ) (n : ℝ)
  let S₂ : Set (X × ℝ) := Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)
  have hclosed₁ : IsClosed S₁ := isClosed_univ.prod isClosed_Icc
  have hclosed₂ : IsClosed S₂ := isClosed_univ.prod isClosed_Icc
  have hcont₁ : ContinuousOn (embedRaw T) S₁ := by
    refine (continuous_slabEmbed T (n - 1)).continuousOn.congr fun p hp => ?_
    refine embedRaw_eq_slabEmbed_on_Icc T (n - 1) ?_
    refine ⟨hp.2.1, ?_⟩
    have : ((n - 1 : ℤ) : ℝ) + 1 = (n : ℝ) := by push_cast; ring
    linarith [hp.2.2]
  have hcont₂ : ContinuousOn (embedRaw T) S₂ := by
    refine (continuous_slabEmbed T n).continuousOn.congr fun p hp => ?_
    exact embedRaw_eq_slabEmbed_on_Icc T n hp.2
  have hcontU : ContinuousOn (embedRaw T) (S₁ ∪ S₂) :=
    hcont₁.union_of_isClosed hcont₂ hclosed₁ hclosed₂
  have hnhds : S₁ ∪ S₂ ∈ nhds (x₀, t₀) := by
    have hopen : IsOpen ((Set.univ : Set X) ×ˢ Set.Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1)) :=
      isOpen_univ.prod isOpen_Ioo
    have hmem : (x₀, t₀) ∈ (Set.univ : Set X) ×ˢ Set.Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1) := by
      refine ⟨Set.mem_univ x₀, ?_, ?_⟩
      · have hle : (n : ℝ) ≤ t₀ := Int.floor_le t₀
        push_cast
        linarith
      · exact Int.lt_floor_add_one t₀
    have hsub : (Set.univ : Set X) ×ˢ Set.Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1) ⊆ S₁ ∪ S₂ := by
      rintro ⟨x, t⟩ ⟨_, ht1, ht2⟩
      by_cases htn : t ≤ (n : ℝ)
      · exact Or.inl ⟨Set.mem_univ x, le_of_lt ht1, htn⟩
      · exact Or.inr ⟨Set.mem_univ x, le_of_not_ge htn, le_of_lt ht2⟩
    exact Filter.mem_of_superset (hopen.mem_nhds hmem) hsub
  exact hcontU.continuousAt hnhds

theorem embed_injective {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Function.Injective (embed T) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  intro z₁ z₂ heq
  obtain ⟨y₁, τ₁, hτ₁, rfl⟩ := exists_rep_Ico T z₁
  obtain ⟨y₂, τ₂, hτ₂, rfl⟩ := exists_rep_Ico T z₂
  rw [embed_ofProd, embed_ofProd] at heq
  have hf₁ : ⌊τ₁⌋ = 0 := Int.floor_eq_zero_iff.mpr hτ₁
  have hf₂ : ⌊τ₂⌋ = 0 := Int.floor_eq_zero_iff.mpr hτ₂
  unfold embedRaw slabEmbed at heq
  simp only [hf₁, hf₂, Int.cast_zero, sub_zero, zpow_zero, Homeomorph.one_apply] at heq
  have h1 : (τ₁ : UnitAddCircle) = (τ₂ : UnitAddCircle) := congrArg Prod.fst heq
  have h2 : min τ₁ (1 - τ₁) • distMap y₁ = min τ₂ (1 - τ₂) • distMap y₂ :=
    congrArg (fun v => v.2.1) heq
  have h3 :
      max 0 (1 / 2 - τ₁) • distMap y₁ + max 0 (τ₁ - 1 / 2) • distMap (T y₁) =
        max 0 (1 / 2 - τ₂) • distMap y₂ + max 0 (τ₂ - 1 / 2) • distMap (T y₂) :=
    congrArg (fun v => v.2.2) heq
  have hτ_eq : τ₁ = τ₂ := by
    have hIco₁ : τ₁ ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hτ₁
    have hIco₂ : τ₂ ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hτ₂
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hIco₁ hIco₂).mp h1
  subst hτ_eq
  have hy_eq : y₁ = y₂ := by
    rcases eq_or_lt_of_le hτ₁.1 with rfl | hpos
    · norm_num at h3
      exact distMap_injective h3
    · have hmin_pos : 0 < min τ₁ (1 - τ₁) := lt_min hpos (sub_pos.mpr hτ₁.2)
      have hk : distMap y₁ = distMap y₂ := smul_right_injective _ hmin_pos.ne' h2
      exact distMap_injective hk
  subst hy_eq
  rfl

/-- Metric space structure on `UnitSuspension T` induced by the embedding `embed T`. -/
instance instMetricSpace {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    MetricSpace (UnitSuspension T) :=
  MetricSpace.induced (embed T) (embed_injective T) inferInstance

lemma isInducing_embed {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Topology.IsInducing (embed T) := ⟨rfl⟩

lemma continuous_ofProd {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Continuous (ofProd T) := by
  rw [(isInducing_embed T).continuous_iff]
  exact continuous_embedRaw T

instance instCompactSpace {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    CompactSpace (UnitSuspension T) := by
  rw [← isCompact_univ_iff]
  have huniv : ofProd T '' ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro z _
    obtain ⟨x, τ, hτ, rfl⟩ := exists_rep_Ico T z
    exact ⟨(x, τ), ⟨Set.mem_univ x, hτ.1, le_of_lt hτ.2⟩, rfl⟩
  rw [← huniv]
  exact (isCompact_univ.prod isCompact_Icc).image (continuous_ofProd T)

/-- `ofProd T : X × ℝ → UnitSuspension T` is a topological quotient map. -/
theorem isQuotientMap_ofProd {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Topology.IsQuotientMap (ofProd T) := by
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨ofProd_surjective T, fun s => ⟨fun hs => hs.preimage (continuous_ofProd T), fun hpre => ?_⟩⟩
  have heq : s = ofProd T '' (ofProd T ⁻¹' s ∩ ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, τ, hτ, rfl⟩ := exists_rep_Ico T z
      exact ⟨(x, τ), ⟨hz, Set.mem_univ x, hτ.1, le_of_lt hτ.2⟩, rfl⟩
    · rintro ⟨p, ⟨hp, _⟩, rfl⟩
      exact hp
  rw [heq]
  have hcomp : IsCompact (ofProd T ⁻¹' s ∩ ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ.prod isCompact_Icc).inter_left hpre
  exact (hcomp.image (continuous_ofProd T)).isClosed

lemma continuous_lift {X Y : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y]
    (T : X ≃ₜ X) {f : UnitSuspension T → Y} (hf : Continuous (f ∘ ofProd T)) :
    Continuous f :=
  (isQuotientMap_ofProd T).continuous_iff.mpr hf

/-- The zero section `x ↦ [x, 0]` embedding `X` into `UnitSuspension T`. -/
def zeroSection {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (x : X) : UnitSuspension T :=
  ofProd T (x, 0)

lemma continuous_zeroSection {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Continuous (zeroSection T) :=
  (continuous_ofProd T).comp (continuous_id.prodMk continuous_const)

lemma zeroSection_injective {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    Function.Injective (zeroSection T) := by
  intro x₁ x₂ h
  rcases (ofProd_eq_iff T).mp h with ⟨n, ht, hx⟩
  have hn : n = 0 := by
    have : (n : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp this
  subst hn
  simpa using hx

/-- The circle phase projection `[x, t] ↦ t mod 1` from `UnitSuspension T` to `UnitAddCircle`. -/
def phase {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) : UnitSuspension T → UnitAddCircle :=
  fun z => Quotient.lift (fun p : X × ℝ => (p.2 : UnitAddCircle))
    (fun p q (h : (suspSetoid T).r p q) => by
      rcases h with ⟨n, ht, _⟩
      rw [ht, QuotientAddGroup.eq]
      refine ⟨-n, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      ring) z.toQuot

@[simp]
lemma phase_ofProd {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (x : X) (t : ℝ) :
    phase T (ofProd T (x, t)) = (t : UnitAddCircle) := rfl

lemma continuous_phase {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Continuous (phase T) :=
  continuous_lift T ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

lemma phase_surjective {X : Type*} [TopologicalSpace X] [Nonempty X] (T : X ≃ₜ X) :
    Function.Surjective (phase T) := by
  intro θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨ofProd T (Classical.arbitrary X, t), rfl⟩

/-- Time-`u` shift `[x, t] ↦ [x, t + u]` on `UnitSuspension T`. -/
def flowAct {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (u : ℝ) :
    UnitSuspension T → UnitSuspension T :=
  fun z => Quotient.lift (fun p : X × ℝ => ofProd T (p.1, p.2 + u))
    (fun p q (h : (suspSetoid T).r p q) => by
      rcases h with ⟨n, ht, hx⟩
      exact (ofProd_eq_iff T).mpr ⟨n, by linarith, hx⟩) z.toQuot

@[simp]
lemma flowAct_ofProd {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (u : ℝ) (x : X) (t : ℝ) :
    flowAct T u (ofProd T (x, t)) = ofProd T (x, t + u) := rfl

lemma continuous_flowAct {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Continuous (fun p : ℝ × UnitSuspension T => flowAct T p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨u₀, z₀⟩
  let R : ℝ := |u₀| + 1
  let K : Set (ℝ × UnitSuspension T) := Set.Icc (-R) R ×ˢ (Set.univ : Set (UnitSuspension T))
  let D : Set (ℝ × (X × ℝ)) := Set.Icc (-R) R ×ˢ ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1)
  have hD_comp : IsCompact D := isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)
  let q : D → K := fun p => ⟨(p.1.1, ofProd T p.1.2), ⟨p.2.1, Set.mem_univ _⟩⟩
  have hq_cont : Continuous q :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_ofProd T).comp (continuous_snd.comp continuous_subtype_val)) |>.subtype_mk _
  have hq_surj : Function.Surjective q := by
    rintro ⟨⟨u, z⟩, ⟨hu, _⟩⟩
    obtain ⟨x, τ, hτ, rfl⟩ := exists_rep_Ico T z
    exact ⟨⟨(u, (x, τ)), hu, Set.mem_univ x, hτ.1, le_of_lt hτ.2⟩, rfl⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
  have hq_quot : Topology.IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  let g : K → UnitSuspension T := fun p => flowAct T p.1.1 p.1.2
  have hgq_cont : Continuous (g ∘ q) := by
    have heq : (g ∘ q) = fun p : D => ofProd T (p.1.2.1, p.1.2.2 + p.1.1) := by
      funext p
      exact flowAct_ofProd T p.1.1 p.1.2.1 p.1.2.2
    rw [heq]
    exact (continuous_ofProd T).comp
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).add
          (continuous_fst.comp continuous_subtype_val)))
  have hg_cont : Continuous g := hq_quot.continuous_iff.mpr hgq_cont
  have hcontOn : ContinuousOn (fun p : ℝ × UnitSuspension T => flowAct T p.1 p.2) K :=
    continuousOn_iff_continuous_domRestrict.mpr hg_cont
  have hK_nhds : K ∈ nhds (u₀, z₀) := by
    have hopen : IsOpen (Set.Ioo (-R) R ×ˢ (Set.univ : Set (UnitSuspension T))) :=
      isOpen_Ioo.prod isOpen_univ
    have hmem : (u₀, z₀) ∈ Set.Ioo (-R) R ×ˢ (Set.univ : Set (UnitSuspension T)) := by
      refine ⟨⟨?_, ?_⟩, Set.mem_univ z₀⟩
      · dsimp [R]; linarith [neg_abs_le u₀]
      · dsimp [R]; linarith [le_abs_self u₀]
    exact Filter.mem_of_superset (hopen.mem_nhds hmem)
      (Set.prod_mono Set.Ioo_subset_Icc_self (Set.Subset.refl _))
  exact hcontOn.continuousAt hK_nhds

end UnitSuspension

/-- The unit suspension flow `S_u [x, t] = [x, t + u]` on `UnitSuspension T`. -/
def suspensionFlow {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    Flow (UnitSuspension T) where
  act := UnitSuspension.flowAct T
  map_zero z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := UnitSuspension.ofProd_surjective T z
    simp
  map_add t₁ t₂ z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := UnitSuspension.ofProd_surjective T z
    simp [add_assoc]
  continuous_act := UnitSuspension.continuous_flowAct T

@[simp]
lemma suspensionFlow_act_ofProd {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    (u : ℝ) (x : X) (t : ℝ) :
    (suspensionFlow T).act u (UnitSuspension.ofProd T (x, t)) = UnitSuspension.ofProd T (x, t + u) := rfl

lemma zeroSection_equivariant {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    UnitSuspension.zeroSection T ∘ (T : X → X) =
      (suspensionFlow T).act 1 ∘ UnitSuspension.zeroSection T := by
  funext x
  change UnitSuspension.ofProd T (T x, 0) = UnitSuspension.ofProd T (x, 0 + 1)
  rw [UnitSuspension.ofProd_add_one]

/-! ### 4. Mean dimension of the unit suspension flow -/

/-- Lower bound for suspension mean dimension: `mdim T ≤ flowMdim (suspensionFlow T)`, via the zero section. -/
theorem mdim_le_flowMdim_suspension {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    mdim (T : X → X) ≤ flowMdim (suspensionFlow T) := by
  rw [flowMdim_eq_mdim_timeOne]
  exact mdim_le_of_continuous_injective ((suspensionFlow T).continuous_time 1)
    (UnitSuspension.continuous_zeroSection T)
    (UnitSuspension.zeroSection_injective T)
    (zeroSection_equivariant T)

/-- Uniqueness of Euclidean decomposition `i + k * N = m` with `i : Fin N` and `k : ℤ`. -/
private lemma susp_interval_unique_index {N : ℕ} (i₁ i₂ : Fin N) (k₁ k₂ : ℤ)
    (h : (i₁.val : ℤ) + k₁ * (N : ℤ) = (i₂.val : ℤ) + k₂ * (N : ℤ)) :
    i₁ = i₂ ∧ k₁ = k₂ := by
  have hdiff : (i₁.val : ℤ) - (i₂.val : ℤ) = (k₂ - k₁) * (N : ℤ) := by linarith
  have hi1 : (i₁.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr i₁.isLt
  have hi2 : (i₂.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr i₂.isLt
  have hk : k₂ = k₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : k₂ - k₁ ≤ -1 := by omega
      nlinarith
    · have hge : 1 ≤ k₂ - k₁ := by omega
      nlinarith
  subst hk
  have hi_val : i₁.val = i₂.val := by omega
  exact ⟨Fin.ext hi_val, rfl⟩

/-- Two shifted phase intervals at `m₀ - 1` and `m₀ + 1` cannot both contain `t` when `N ≥ 2`. -/
private lemma susp_interval_not_both {N : ℕ} (hN_ge2 : 2 ≤ N) (t : ℝ) (m₀ : ℤ)
    (i₁ i₂ : Fin N) (k₁ k₂ : ℤ)
    (heq₁ : (i₁.val : ℤ) + k₁ * (N : ℤ) = m₀ - 1)
    (heq₂ : (i₂.val : ℤ) + k₂ * (N : ℤ) = m₀ + 1)
    (hI₁ : t - (k₁ : ℝ) < ((i₁.val + 1 : ℕ) : ℝ) / (N : ℝ) + 1 / (10 * (N : ℝ) ^ 2))
    (hI₂ : (i₂.val : ℝ) / (N : ℝ) - 1 / (10 * (N : ℝ) ^ 2) < t - (k₂ : ℝ)) : False := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
  have hmargin : (1 : ℝ) / (10 * (N : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlt₁ : (N : ℝ) * t < (m₀ : ℝ) + 1 / (10 * (N : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left hI₁ hN_pos
    have hsimp : (N : ℝ) * (((i₁.val + 1 : ℕ) : ℝ) / (N : ℝ) + 1 / (10 * (N : ℝ) ^ 2)) =
        (i₁.val : ℝ) + 1 + 1 / (10 * (N : ℝ)) := by push_cast; field_simp
    have hc : (i₁.val : ℝ) + (k₁ : ℝ) * (N : ℝ) = (m₀ : ℝ) - 1 := by
      have hcast : ((i₁.val : ℤ) + k₁ * (N : ℤ) : ℝ) = ((m₀ - 1 : ℤ) : ℝ) := by exact_mod_cast heq₁
      push_cast at hcast
      linarith
    rw [hsimp] at hmul
    linarith
  have hgt₂ : (m₀ : ℝ) + 1 - 1 / (10 * (N : ℝ)) < (N : ℝ) * t := by
    have hmul := mul_lt_mul_of_pos_left hI₂ hN_pos
    have hsimp : (N : ℝ) * ((i₂.val : ℝ) / (N : ℝ) - 1 / (10 * (N : ℝ) ^ 2)) =
        (i₂.val : ℝ) - 1 / (10 * (N : ℝ)) := by field_simp
    have hc : (i₂.val : ℝ) + (k₂ : ℝ) * (N : ℝ) = (m₀ : ℝ) + 1 := by
      have hcast : ((i₂.val : ℤ) + k₂ * (N : ℤ) : ℝ) = ((m₀ + 1 : ℤ) : ℝ) := by exact_mod_cast heq₂
      push_cast at hcast
      linarith
    rw [hsimp] at hmul
    linarith
  linarith

/-- Disjointness of shifted thin boundary zones: for any `t : ℝ`, at most one `j : Fin N` satisfies
`t + j * n - j / (2 * N²) ∈ K_N`. -/
private lemma susp_shift_KN_unique {N n : ℕ} (hN_ge2 : 2 ≤ N) (t : ℝ) (j₁ j₂ : Fin N)
    (m₁ m₂ : ℤ)
    (hm₁ : |(N : ℝ) * (t + ((j₁.val : ℝ) * (n : ℝ) - (j₁.val : ℝ) / (2 * (N : ℝ) ^ 2))) - (m₁ : ℝ)| <
      1 / (10 * (N : ℝ)))
    (hm₂ : |(N : ℝ) * (t + ((j₂.val : ℝ) * (n : ℝ) - (j₂.val : ℝ) / (2 * (N : ℝ) ^ 2))) - (m₂ : ℝ)| <
      1 / (10 * (N : ℝ))) :
    j₁ = j₂ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let shift : Fin N → ℝ := fun j => (j.val : ℝ) * (n : ℝ) - (j.val : ℝ) / (2 * (N : ℝ) ^ 2)
  have hdiff : |(N : ℝ) * (shift j₁ - shift j₂) - ((m₁ - m₂ : ℤ) : ℝ)| < 2 / (10 * (N : ℝ)) := by
    have heq : (N : ℝ) * (shift j₁ - shift j₂) - ((m₁ - m₂ : ℤ) : ℝ) =
        ((N : ℝ) * (t + shift j₁) - (m₁ : ℝ)) - ((N : ℝ) * (t + shift j₂) - (m₂ : ℝ)) := by
      push_cast; ring
    rw [heq]
    calc
      |((N : ℝ) * (t + shift j₁) - (m₁ : ℝ)) - ((N : ℝ) * (t + shift j₂) - (m₂ : ℝ))|
          ≤ |(N : ℝ) * (t + shift j₁) - (m₁ : ℝ)| + |(N : ℝ) * (t + shift j₂) - (m₂ : ℝ)| :=
            abs_sub _ _
      _ < 1 / (10 * (N : ℝ)) + 1 / (10 * (N : ℝ)) := add_lt_add hm₁ hm₂
      _ = 2 / (10 * (N : ℝ)) := by ring
  let K_int : ℤ :=
    2 * (N : ℤ) * ((N : ℤ) * ((j₁.val : ℤ) - (j₂.val : ℤ)) * (n : ℤ) - (m₁ - m₂)) -
      ((j₁.val : ℤ) - (j₂.val : ℤ))
  have hK_eq : (K_int : ℝ) =
      (2 * (N : ℝ)) * ((N : ℝ) * (shift j₁ - shift j₂) - ((m₁ - m₂ : ℤ) : ℝ)) := by
    dsimp only [K_int, shift]
    push_cast
    field_simp
    ring
  have hK_lt : |(K_int : ℝ)| < 1 := by
    rw [hK_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    have hmul := mul_lt_mul_of_pos_left hdiff (by positivity : (0 : ℝ) < 2 * (N : ℝ))
    have hsimp : 2 * (N : ℝ) * (2 / (10 * (N : ℝ))) = 2 / 5 := by field_simp; ring
    rw [hsimp] at hmul
    linarith
  have hK_zero : K_int = 0 := by
    have h2 := abs_lt.mp hK_lt
    have hlo : (-1 : ℤ) < K_int := Int.cast_lt.mp (by exact_mod_cast h2.1)
    have hhi : K_int < (1 : ℤ) := Int.cast_lt.mp (by exact_mod_cast h2.2)
    omega
  have hq_eq : (j₁.val : ℤ) - (j₂.val : ℤ) =
      2 * (N : ℤ) * ((N : ℤ) * ((j₁.val : ℤ) - (j₂.val : ℤ)) * (n : ℤ) - (m₁ - m₂)) := by
    dsimp only [K_int] at hK_zero
    omega
  set q : ℤ := (N : ℤ) * ((j₁.val : ℤ) - (j₂.val : ℤ)) * (n : ℤ) - (m₁ - m₂)
  have hj1 : (j₁.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr j₁.isLt
  have hj2 : (j₂.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr j₂.isLt
  have hq0 : q = 0 := by
    by_contra hqne
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have hle : q ≤ -1 := by omega
      nlinarith
    · have hge : 1 ≤ q := by omega
      nlinarith
  have hj_val : j₁.val = j₂.val := by rw [hq0, mul_zero] at hq_eq; omega
  exact Fin.ext hj_val

/-- Upper bound for suspension mean dimension: `flowMdim (suspensionFlow T) ≤ mdim T`. -/
theorem flowMdim_suspension_le_mdim {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    flowMdim (suspensionFlow T) ≤ mdim (T : X → X) := by
  classical
  by_cases htop : mdim (T : X → X) = ⊤
  · rw [htop]; exact le_top
  let m₀ : ℝ := (mdim (T : X → X)).toReal
  have hm₀_eq : ENNReal.ofReal m₀ = mdim (T : X → X) := ENNReal.ofReal_toReal htop
  -- It suffices to prove flowMdimAt (suspensionFlow T) δ ≤ ENNReal.ofReal d for all d > m₀ and δ > 0.
  refine iSup₂_le fun δ hδ => ?_
  rw [← hm₀_eq]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  suffices hreal : ∀ d : ℝ, m₀ < d → flowMdimAt (suspensionFlow T) δ ≤ ENNReal.ofReal d by
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hd := hreal (m₀ + (ε : ℝ)) (by linarith)
    have hadd : ENNReal.ofReal (m₀ + (ε : ℝ)) = ENNReal.ofReal m₀ + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (le_of_lt hε_pos), ENNReal.ofReal_coe_nnreal]
    rwa [hadd] at hd
  intro d hd
  let η : ℝ := (d - m₀) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hd_sub_pos : 0 < d - η := by
    have hm₀_nn : 0 ≤ m₀ := ENNReal.toReal_nonneg
    dsimp [η]; linarith
  -- Step 1: Uniform spatial modulus κ > 0 for mk T on X × [0, 1].
  have hmk_uc : UniformContinuousOn (UnitSuspension.ofProd T)
      ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (UnitSuspension.continuous_ofProd T).continuousOn
  obtain ⟨κ, hκ, hκ_mod⟩ := Metric.uniformContinuousOn_iff.mp hmk_uc (δ / 4) (by positivity)
  have hphase_close : ∀ x₁ x₂ : X, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      dist x₁ x₂ < κ →
        dist (UnitSuspension.ofProd T (x₁, τ)) (UnitSuspension.ofProd T (x₂, τ)) < δ / 4 := by
    intro x₁ x₂ τ hτ hdist
    refine hκ_mod (x₁, τ) ⟨Set.mem_univ x₁, hτ⟩ (x₂, τ) ⟨Set.mem_univ x₂, hτ⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hdist
  -- Step 2: Uniform small-time displacement modulus δ₁ > 0 for suspensionFlow T.
  obtain ⟨δ₁, hδ₁, _, htime_mod⟩ := (suspensionFlow T).exists_time_modulus (ε := δ / 4) (by positivity)
  -- Step 3: Find n ≥ 1 and a finite open cover U of X with coverOrd U < (d - η) * n
  -- and diam ((T ^ k) '' u) < κ for all k ∈ [-2, n + 3].
  have hmdimAt_lt : mdimAt (T : X → X) κ < ENNReal.ofReal (d - η) := by
    calc
      mdimAt (T : X → X) κ ≤ mdim (T : X → X) := mdimAt_le_mdim (T : X → X) hκ
      _ = ENNReal.ofReal m₀ := hm₀_eq.symm
      _ < ENNReal.ofReal (d - η) := (ENNReal.ofReal_lt_ofReal_iff hd_sub_pos).mpr (by dsimp [η]; linarith)
  have hex_m₁ : ∃ m₁ : ℕ, 1 ≤ m₁ ∧
      (dynOrd (T : X → X) m₁ κ : ℝ≥0∞) / (m₁ : ℝ≥0∞) < ENNReal.ofReal (d - η) := by
    rcases iInf_lt_iff.mp hmdimAt_lt with ⟨m₁, hm₁_lt⟩
    rcases iInf_lt_iff.mp hm₁_lt with ⟨hm₁, hlt⟩
    exact ⟨m₁, hm₁, hlt⟩
  rcases hex_m₁ with ⟨m₁, hm₁, hm₁_lt⟩
  let γ : ℝ := (dynOrd (T : X → X) m₁ κ : ℝ) / (m₁ : ℝ)
  have hγ_lt : γ < d - η := by
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlhs_top : (dynOrd (T : X → X) m₁ κ : ℝ≥0∞) / (m₁ : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (by omega))
    have := (ENNReal.toReal_lt_toReal hlhs_top ENNReal.ofReal_ne_top).mpr hm₁_lt
    rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (le_of_lt hd_sub_pos)] at this
  have hgap : 0 < (d - η) - γ := sub_pos.mpr hγ_lt
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (6 * (d - η) / ((d - η) - γ))
  let r : ℕ := max 7 (r₀ + 1)
  let M : ℕ := r * m₁
  have hM_ge : 7 ≤ M := by
    have : 7 ≤ r := le_max_left 7 _
    exact le_trans this (Nat.le_mul_of_pos_right r (by omega))
  let n : ℕ := M - 6
  have hn_pos : 1 ≤ n := by omega
  have hM_eq : n + 6 = M := by omega
  have hord_M_lt : (dynOrd (T : X → X) M κ : ℝ) < (d - η) * (n : ℝ) := by
    have hmul_ord : dynOrd (T : X → X) M κ ≤ r * dynOrd (T : X → X) m₁ κ :=
      dynOrd_mul_le T.continuous r m₁ hκ
    have hM_real : (r : ℝ) * (dynOrd (T : X → X) m₁ κ : ℝ) = γ * (M : ℝ) := by
      have hm₁_ne : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [γ, M]
      push_cast
      field_simp
    have hr_gt : 6 * (d - η) / ((d - η) - γ) < (M : ℝ) := by
      have h1 : (r₀ : ℝ) < (r : ℝ) := by
        have : r₀ + 1 ≤ r := le_max_right 7 _
        have : (r₀ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (r : ℝ) ≤ (M : ℝ) := by
        have : r ≤ M := Nat.le_mul_of_pos_right r (by omega)
        exact_mod_cast this
      linarith
    have hmul_gap : 6 * (d - η) < (M : ℝ) * ((d - η) - γ) := (div_lt_iff₀ hgap).mp hr_gt
    have hn_cast : (n : ℝ) = (M : ℝ) - 6 := by
      have : (n : ℝ) + 6 = (M : ℝ) := by exact_mod_cast hM_eq
      linarith
    have hcast_le : (dynOrd (T : X → X) M κ : ℝ) ≤ (r : ℝ) * (dynOrd (T : X → X) m₁ κ : ℝ) := by
      exact_mod_cast hmul_ord
    nlinarith
  obtain ⟨U₀, hU₀cov, hU₀adm, hU₀ord⟩ := exists_dynOrd_eq T.continuous M hκ
  -- Shift U₀ by T^2 so U is κ-small on [-2, n + 3].
  let U : Finset (Set X) := U₀.image fun u => ((T ^ (-2 : ℤ) : X ≃ₜ X) : X → X) ⁻¹' u
  have hUcov : IsFiniteOpenCover U := isFiniteOpenCover_preimage (T ^ (-2 : ℤ)).continuous hU₀cov
  let v : ℕ := coverOrd U
  have hv_lt : (v : ℝ) < (d - η) * (n : ℝ) := by
    have hv_le : v ≤ dynOrd (T : X → X) M κ := by
      rw [← hU₀ord]
      exact coverOrd_preimage_le _ U₀
    have hv_le_real : (v : ℝ) ≤ (dynOrd (T : X → X) M κ : ℝ) := Nat.cast_le.mpr hv_le
    linarith
  have hU_diam : ∀ u ∈ U, ∀ k : ℤ, -2 ≤ k → k ≤ (n : ℤ) + 3 →
      Metric.diam (((T ^ k : X ≃ₜ X) : X → X) '' u) < κ := by
    intro u hu k hk1 hk2
    rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
    let j : ℕ := (k + 2).toNat
    have hj_lt : j < M := by omega
    have hj_eq : (j : ℤ) = k + 2 := Int.toNat_of_nonneg (by omega)
    have hsub : ((T ^ k : X ≃ₜ X) : X → X) '' (((T ^ (-2 : ℤ) : X ≃ₜ X) : X → X) ⁻¹' u₀) ⊆
        (T : X → X)^[j] '' u₀ := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(T ^ (-2 : ℤ)) x, hx, ?_⟩
      have hpow_nat : ∀ (a : ℕ) (y : X), (T : X → X)^[a] y = (T ^ (a : ℤ)) y := by
        intro a
        induction a with
        | zero => intro y; rfl
        | succ a iha =>
          intro y
          rw [Function.iterate_succ_apply, iha, Nat.cast_add, Nat.cast_one,
            zpow_add_one, Homeomorph.mul_apply]
      rw [hpow_nat, hj_eq, ← Homeomorph.mul_apply, ← zpow_add]
      have : k + 2 + (-2 : ℤ) = k := by ring
      rw [this]
    have hbd : Bornology.IsBounded ((T : X → X)^[j] '' u₀) :=
      isCompact_univ.isBounded.subset (Set.subset_univ _)
    exact lt_of_le_of_lt (Metric.diam_mono hsub hbd) (hU₀adm u₀ hu₀ j hj_lt)
  -- Step 4: Choose N ≥ 2 large enough that 2 / N < δ₁ and v + 1 < η * n * N.
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / δ₁)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (((v + 1 : ℕ) : ℝ) / (η * (n : ℝ)))
  let N : ℕ := max 2 (max (N₁ + 1) (N₂ + 1))
  have hN_ge2 : 2 ≤ N := le_max_left 2 _
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2N_lt : (2 : ℝ) / (N : ℝ) < δ₁ := by
    have h1 : 2 / δ₁ < (N : ℝ) := by
      have hle : N₁ + 1 ≤ N := (le_max_left _ _).trans (le_max_right 2 _)
      have : (N₁ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
    have := (div_lt_iff₀ hδ₁).mp h1
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  have hv1_lt : ((v + 1 : ℕ) : ℝ) < η * (n : ℝ) * (N : ℝ) := by
    have hηn_pos : 0 < η * (n : ℝ) := mul_pos hη (Nat.cast_pos.mpr (by omega))
    have h1 : ((v + 1 : ℕ) : ℝ) / (η * (n : ℝ)) < (N : ℝ) := by
      have hle : N₂ + 1 ≤ N := (le_max_right _ _).trans (le_max_right 2 _)
      have : (N₂ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
    have := (div_lt_iff₀ hηn_pos).mp h1
    linarith
  -- Define phase intervals I i = (i/N - 1/(10*N²), (i+1)/N + 1/(10*N²)) and base cover V₀.
  let I : Fin N → Set ℝ := fun i =>
    Set.Ioo ((i.val : ℝ) / (N : ℝ) - 1 / (10 * (N : ℝ) ^ 2))
            (((i.val + 1 : ℕ) : ℝ) / (N : ℝ) + 1 / (10 * (N : ℝ) ^ 2))
  let W : Set X × Fin N → Set (UnitSuspension T) := fun ui =>
    UnitSuspension.ofProd T '' (ui.1 ×ˢ I ui.2)
  let V₀ : Finset (Set (UnitSuspension T)) := (U ×ˢ (Finset.univ : Finset (Fin N))).image W
  have hV₀_cov : IsFiniteOpenCover V₀ := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨u, i⟩, hui, rfl⟩
      have huU : u ∈ U := (Finset.mem_product.mp hui).1
      rw [(UnitSuspension.isQuotientMap_ofProd T).isOpen_preimage.symm]
      have hpre_eq : UnitSuspension.ofProd T ⁻¹' W (u, i) =
          ⋃ k : ℤ, (((T ^ k : X ≃ₜ X) : X → X) ⁻¹' u) ×ˢ ((fun t : ℝ => t - (k : ℝ)) ⁻¹' I i) := by
        ext ⟨x, t⟩
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_iUnion, W]
        constructor
        · rintro ⟨⟨x', τ'⟩, ⟨hx', hτ'⟩, heq⟩
          rcases (UnitSuspension.ofProd_eq_iff T).mp heq.symm with ⟨k, ht, hx⟩
          refine ⟨k, ?_, ?_⟩
          · rwa [hx]
          · have : t - (k : ℝ) = τ' := by linarith
            rwa [this]
        · rintro ⟨k, hxk, htk⟩
          refine ⟨((T ^ k) x, t - (k : ℝ)), ⟨hxk, htk⟩, ?_⟩
          exact ((UnitSuspension.ofProd_eq_iff T).mpr ⟨k, by ring, rfl⟩).symm
      rw [hpre_eq]
      refine isOpen_iUnion fun k => ?_
      exact ((hUcov.1 u huU).preimage (T ^ k).continuous).prod
        (isOpen_Ioo.preimage (continuous_id.sub continuous_const))
    · ext z
      simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
      obtain ⟨x, τ, hτ, rfl⟩ := UnitSuspension.exists_rep_Ico T z
      obtain ⟨u, huU, hxu⟩ := hUcov.exists_mem x
      let idx : ℕ := Nat.floor ((N : ℝ) * τ)
      have hidx_lt : idx < N := by
        have hlt : (N : ℝ) * τ < (N : ℝ) := by nlinarith [hτ.2]
        have : (idx : ℝ) < (N : ℝ) := lt_of_le_of_lt (Nat.floor_le (mul_nonneg (le_of_lt hN_pos) hτ.1)) hlt
        exact Nat.cast_lt.mp this
      let i : Fin N := ⟨idx, hidx_lt⟩
      have hτI : τ ∈ I i := by
        have h1 : (idx : ℝ) ≤ (N : ℝ) * τ := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) hτ.1)
        have h2 : (N : ℝ) * τ < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1' : (idx : ℝ) / (N : ℝ) ≤ τ := (div_le_iff₀ hN_pos).mpr (by linarith)
        have h2' : τ < ((idx + 1 : ℕ) : ℝ) / (N : ℝ) := by
          push_cast
          exact (lt_div_iff₀ hN_pos).mpr (by linarith)
        have hmargin : 0 < 1 / (10 * (N : ℝ) ^ 2) := by positivity
        exact ⟨by dsimp [i]; linarith, by dsimp [i]; linarith⟩
      exact ⟨W (u, i), Finset.mem_image_of_mem W (Finset.mem_product.mpr ⟨huU, Finset.mem_univ i⟩),
        ⟨(x, τ), ⟨hxu, hτI⟩, rfl⟩⟩
  -- Diameter bound for V₀ on t ∈ [0, n + 1].
  have hV₀_diam : ∀ s ∈ V₀, ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1),
      Metric.diam ((suspensionFlow T).act t '' s) < δ := by
    intro s hs t ht
    rcases Finset.mem_image.mp hs with ⟨⟨u, i⟩, hui, rfl⟩
    have huU : u ∈ U := (Finset.mem_product.mp hui).1
    have hle : Metric.diam ((suspensionFlow T).act t '' W (u, i)) ≤ δ / 2 := by
      refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hδ)) ?_
      rintro _ ⟨_, ⟨⟨x₁, τ₁⟩, ⟨hx₁, hτ₁⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨⟨x₂, τ₂⟩, ⟨hx₂, hτ₂⟩, rfl⟩, rfl⟩
      dsimp only [I] at hτ₁ hτ₂
      rw [suspensionFlow_act_ofProd, suspensionFlow_act_ofProd]
      let mid := UnitSuspension.ofProd T (x₂, τ₁ + t)
      have hpart1 : dist (UnitSuspension.ofProd T (x₁, τ₁ + t)) mid < δ / 4 := by
        rw [UnitSuspension.ofProd_floor_fract T x₁ (τ₁ + t),
          show mid = UnitSuspension.ofProd T ((T ^ ⌊τ₁ + t⌋) x₂, Int.fract (τ₁ + t)) from
            UnitSuspension.ofProd_floor_fract T x₂ (τ₁ + t)]
        have hk_lo : -2 ≤ ⌊τ₁ + t⌋ := by
          have h1 : -(1 : ℝ) < τ₁ := by
            have hmargin : 1 / (10 * (N : ℝ) ^ 2) < 1 := by
              rw [div_lt_one (by positivity)]
              nlinarith only [hN2_real]
            have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) / (N : ℝ) := by positivity
            linarith only [hτ₁.1, hmargin, hi_nn]
          have h2 : (-2 : ℤ) ≤ ⌊τ₁ + t⌋ := Int.le_floor.mpr (by push_cast; linarith only [h1, ht.1])
          exact h2
        have hk_hi : ⌊τ₁ + t⌋ ≤ (n : ℤ) + 3 := by
          have h1 : τ₁ < 2 := by
            have hmargin : 1 / (10 * (N : ℝ) ^ 2) < 1 := by
              rw [div_lt_one (by positivity)]
              nlinarith only [hN2_real]
            have hi_le : ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
              rw [div_le_one hN_pos]
              have : i.val + 1 ≤ N := i.isLt
              exact_mod_cast this
            linarith only [hτ₁.2, hmargin, hi_le]
          have hlt : τ₁ + t < ((n : ℤ) + 4 : ℝ) := by push_cast; linarith only [h1, ht.2]
          have : ⌊τ₁ + t⌋ < (n : ℤ) + 4 := Int.floor_lt.mpr (by exact_mod_cast hlt)
          omega
        have hx_dist : dist ((T ^ ⌊τ₁ + t⌋) x₁) ((T ^ ⌊τ₁ + t⌋) x₂) < κ := by
          have hbd : Bornology.IsBounded (((T ^ ⌊τ₁ + t⌋ : X ≃ₜ X) : X → X) '' u) :=
            isCompact_univ.isBounded.subset (Set.subset_univ _)
          exact lt_of_le_of_lt
            (Metric.dist_le_diam_of_mem hbd ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩)
            (hU_diam u huU ⌊τ₁ + t⌋ hk_lo hk_hi)
        exact hphase_close _ _ (Int.fract (τ₁ + t))
          ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩ hx_dist
      have hpart2 : dist mid (UnitSuspension.ofProd T (x₂, τ₂ + t)) < δ / 4 := by
        have hact : UnitSuspension.ofProd T (x₂, τ₂ + t) = (suspensionFlow T).act (τ₂ - τ₁) mid := by
          dsimp [mid]
          congr 2
          ring
        rw [hact]
        have hdiff_lt : |τ₂ - τ₁| < δ₁ := by
          have hlen : 1 / (N : ℝ) + 2 / (10 * (N : ℝ) ^ 2) < 2 / (N : ℝ) := by
            have h1 : 2 / (10 * (N : ℝ) ^ 2) < 1 / (N : ℝ) := by
              rw [div_lt_div_iff₀ (by positivity) hN_pos]
              nlinarith only [hN2_real]
            have h2N : (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
            linarith only [h1, h2N]
          have habs : |τ₂ - τ₁| < 1 / (N : ℝ) + 2 / (10 * (N : ℝ) ^ 2) := by
            rw [abs_lt]
            have h1 : ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) - (i.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
              push_cast
              ring
            have h2 : (2 : ℝ) / (10 * (N : ℝ) ^ 2) =
                1 / (10 * (N : ℝ) ^ 2) + 1 / (10 * (N : ℝ) ^ 2) := by ring
            constructor <;> linarith only [hτ₁.1, hτ₁.2, hτ₂.1, hτ₂.2, h1, h2]
          linarith only [habs, hlen, h2N_lt]
        exact htime_mod (τ₂ - τ₁) hdiff_lt mid
      linarith [dist_triangle (UnitSuspension.ofProd T (x₁, τ₁ + t)) mid (UnitSuspension.ofProd T (x₂, τ₂ + t))]
    linarith
  -- Step 5: Pointwise order bound on V₀ using the boundary zone K_N.
  let KN : Set ℝ := {t : ℝ | ∃ m : ℤ, |(N : ℝ) * t - (m : ℝ)| < 1 / (10 * (N : ℝ))}
  have hV₀_pointOrd : ∀ x : X, ∀ t : ℝ,
      (t ∉ KN → pointOrd V₀ (UnitSuspension.ofProd T (x, t)) ≤ v) ∧
      (pointOrd V₀ (UnitSuspension.ofProd T (x, t)) ≤ 2 * v + 1) := by
    intro x t
    -- Every pair (i, k) with t - k ∈ I i corresponds to an integer m = i + k * N
    -- satisfying m - 1/(10*N) < N * t < m + 1 + 1/(10*N).
    let m₀ : ℤ := ⌊(N : ℝ) * t⌋
    have hm₀_le : (m₀ : ℝ) ≤ (N : ℝ) * t := Int.floor_le _
    have hm₀_lt : (N : ℝ) * t < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmargin_lt : (1 : ℝ) / (10 * (N : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
      linarith
    -- Classify integers m = i + k * N with t - k ∈ I i.
    have hcond : ∀ (i : Fin N) (k : ℤ), t - (k : ℝ) ∈ I i →
        ((i.val : ℤ) + k * (N : ℤ) = m₀) ∨
        ((i.val : ℤ) + k * (N : ℤ) = m₀ - 1 ∧ t ∈ KN) ∨
        ((i.val : ℤ) + k * (N : ℤ) = m₀ + 1 ∧ t ∈ KN) := by
      intro i k hmem
      set m : ℤ := (i.val : ℤ) + k * (N : ℤ)
      have hm_lo : (m : ℝ) - 1 / (10 * (N : ℝ)) < (N : ℝ) * t := by
        have h := hmem.1
        have hmul := mul_lt_mul_of_pos_left h hN_pos
        have hsimp : (N : ℝ) * ((i.val : ℝ) / (N : ℝ) - 1 / (10 * (N : ℝ) ^ 2)) =
            (i.val : ℝ) - 1 / (10 * (N : ℝ)) := by field_simp
        have hm_cast : (m : ℝ) = (i.val : ℝ) + (k : ℝ) * (N : ℝ) := by dsimp [m]; push_cast; ring
        rw [hsimp] at hmul
        linarith
      have hm_hi : (N : ℝ) * t < (m : ℝ) + 1 + 1 / (10 * (N : ℝ)) := by
        have h := hmem.2
        have hmul := mul_lt_mul_of_pos_left h hN_pos
        have hsimp : (N : ℝ) * (((i.val + 1 : ℕ) : ℝ) / (N : ℝ) + 1 / (10 * (N : ℝ) ^ 2)) =
            (i.val : ℝ) + 1 + 1 / (10 * (N : ℝ)) := by push_cast; field_simp
        have hm_cast : (m : ℝ) = (i.val : ℝ) + (k : ℝ) * (N : ℝ) := by dsimp [m]; push_cast; ring
        rw [hsimp] at hmul
        linarith
      have hm_gt : m₀ - 2 < m := by
        have : ((m₀ - 2 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
        exact Int.cast_lt.mp this
      have hm_lt : m < m₀ + 2 := by
        have : (m : ℝ) < ((m₀ + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_lt.mp this
      have hcases : m = m₀ ∨ m = m₀ - 1 ∨ m = m₀ + 1 := by omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl h0
      · refine Or.inr (Or.inl ⟨h1, ⟨m₀, ?_⟩⟩)
        have h1' : (m : ℝ) = (m₀ : ℝ) - 1 := by rw [h1]; push_cast; ring
        rw [abs_lt]
        constructor <;> linarith
      · refine Or.inr (Or.inr ⟨h2, ⟨m₀ + 1, ?_⟩⟩)
        have h2' : (m : ℝ) = (m₀ : ℝ) + 1 := by rw [h2]; push_cast; ring
        rw [abs_lt]
        push_cast
        constructor <;> linarith
    -- For any fixed m : ℤ, at most one pair (i, k) has i + k * N = m, and thus at most v + 1 sets.
    let activeFor (m : ℤ) : Finset (Set (UnitSuspension T)) :=
      (U ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun ui => ∃ k : ℤ, (ui.2.val : ℤ) + k * (N : ℤ) = m ∧ (T ^ k) x ∈ ui.1 ∧ t - (k : ℝ) ∈ I ui.2)
      |>.image W
    have hcard_activeFor : ∀ m : ℤ, (activeFor m).card ≤ v + 1 := by
      intro m
      let S := (U ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun ui => ∃ k : ℤ, (ui.2.val : ℤ) + k * (N : ℤ) = m ∧ (T ^ k) x ∈ ui.1 ∧ t - (k : ℝ) ∈ I ui.2)
      by_cases hS : S.Nonempty
      · rcases hS with ⟨⟨u₀, i₀⟩, hmem₀⟩
        rcases (Finset.mem_filter.mp hmem₀).2 with ⟨k₀, hm₀_eq, _, _⟩
        have hS_sub : S ⊆ (U.filter fun u => (T ^ k₀) x ∈ u).image fun u => (u, i₀) := by
          intro ⟨u, i⟩ hui
          rcases Finset.mem_filter.mp hui with ⟨hprod, ⟨k, hm_eq, hux, _⟩⟩
          have huU : u ∈ U := (Finset.mem_product.mp hprod).1
          obtain ⟨hi_eq, hk_eq⟩ := susp_interval_unique_index i i₀ k k₀ (hm_eq.trans hm₀_eq.symm)
          subst hi_eq; subst hk_eq
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨huU, hux⟩)
        calc
          (activeFor m).card ≤ S.card := Finset.card_image_le
          _ ≤ ((U.filter fun u => (T ^ k₀) x ∈ u).image fun u => (u, i₀)).card := Finset.card_le_card hS_sub
          _ ≤ (U.filter fun u => (T ^ k₀) x ∈ u).card := Finset.card_image_le
          _ = Set.ncard {u : Set X | u ∈ U ∧ (T ^ k₀) x ∈ u} := (pointMult_eq_filter_card U _).symm
          _ ≤ v + 1 := pointMult_le_coverOrd_add_one U _
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        change (S.image W).card ≤ v + 1
        rw [hS]
        simp
    -- Also m₀ - 1 and m₀ + 1 cannot BOTH be active!
    have hnot_both : ¬ ((activeFor (m₀ - 1)).Nonempty ∧ (activeFor (m₀ + 1)).Nonempty) := by
      rintro ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1.choose_spec with ⟨⟨u₁, i₁⟩, hm₁, _⟩
      rcases (Finset.mem_filter.mp hm₁).2 with ⟨k₁, heq₁, _, hI₁⟩
      rcases Finset.mem_image.mp h2.choose_spec with ⟨⟨u₂, i₂⟩, hm₂, _⟩
      rcases (Finset.mem_filter.mp hm₂).2 with ⟨k₂, heq₂, _, hI₂⟩
      exact susp_interval_not_both hN_ge2 t m₀ i₁ i₂ k₁ k₂ heq₁ heq₂ hI₁.2 hI₂.1
    -- Every s ∈ V₀ containing [x, t] lies in activeFor m₀ ∪ activeFor (m₀ - 1) ∪ activeFor (m₀ + 1).
    have hmem_decomp : ∀ s ∈ V₀.filter (fun s => UnitSuspension.ofProd T (x, t) ∈ s),
        s ∈ activeFor m₀ ∨
        (s ∈ activeFor (m₀ - 1) ∧ t ∈ KN) ∨
        (s ∈ activeFor (m₀ + 1) ∧ t ∈ KN) := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_image.mp hs.1 with ⟨⟨u, i⟩, hui, rfl⟩
      rcases hs.2 with ⟨⟨x', τ'⟩, ⟨hx', hτ'⟩, heq⟩
      rcases (UnitSuspension.ofProd_eq_iff T).mp heq.symm with ⟨k, ht_eq, hx_eq⟩
      have htk : t - (k : ℝ) ∈ I i := by
        have : t - (k : ℝ) = τ' := by linarith
        rwa [this]
      have hxk : (T ^ k) x ∈ u := by rwa [hx_eq]
      rcases hcond i k htk with h0 | ⟨h1, hKN⟩ | ⟨h2, hKN⟩
      · exact Or.inl (Finset.mem_image_of_mem W (Finset.mem_filter.mpr ⟨hui, ⟨k, h0, hxk, htk⟩⟩))
      · exact Or.inr (Or.inl ⟨Finset.mem_image_of_mem W (Finset.mem_filter.mpr ⟨hui, ⟨k, h1, hxk, htk⟩⟩), hKN⟩)
      · exact Or.inr (Or.inr ⟨Finset.mem_image_of_mem W (Finset.mem_filter.mpr ⟨hui, ⟨k, h2, hxk, htk⟩⟩), hKN⟩)
    constructor
    · intro hnotKN
      have hsub : V₀.filter (fun s => UnitSuspension.ofProd T (x, t) ∈ s) ⊆ activeFor m₀ := by
        intro s hs
        rcases hmem_decomp s hs with h0 | ⟨_, hKN⟩ | ⟨_, hKN⟩
        · exact h0
        · exact (hnotKN hKN).elim
        · exact (hnotKN hKN).elim
      unfold pointOrd
      rw [pointMult_eq_filter_card]
      have hle := (Finset.card_le_card hsub).trans (hcard_activeFor m₀)
      omega
    · by_cases h1 : (activeFor (m₀ - 1)).Nonempty
      · have h2empty : activeFor (m₀ + 1) = ∅ := by
          rw [← Finset.not_nonempty_iff_eq_empty]
          intro h2
          exact hnot_both ⟨h1, h2⟩
        have hsub : V₀.filter (fun s => UnitSuspension.ofProd T (x, t) ∈ s) ⊆
            activeFor m₀ ∪ activeFor (m₀ - 1) := by
          intro s hs
          rcases hmem_decomp s hs with h0 | ⟨hm1, _⟩ | ⟨hm2, _⟩
          · exact Finset.mem_union_left _ h0
          · exact Finset.mem_union_right _ hm1
          · rw [h2empty] at hm2; exact (Finset.notMem_empty s hm2).elim
        unfold pointOrd
        rw [pointMult_eq_filter_card]
        have hle : (V₀.filter (fun s => UnitSuspension.ofProd T (x, t) ∈ s)).card ≤
            (activeFor m₀).card + (activeFor (m₀ - 1)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h1' := hcard_activeFor m₀
        have h2' := hcard_activeFor (m₀ - 1)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h1
        have hsub : V₀.filter (fun s => UnitSuspension.ofProd T (x, t) ∈ s) ⊆
            activeFor m₀ ∪ activeFor (m₀ + 1) := by
          intro s hs
          rcases hmem_decomp s hs with h0 | ⟨hm1, _⟩ | ⟨hm2, _⟩
          · exact Finset.mem_union_left _ h0
          · rw [h1] at hm1; exact (Finset.notMem_empty s hm1).elim
          · exact Finset.mem_union_right _ hm2
        unfold pointOrd
        rw [pointMult_eq_filter_card]
        have hle : (V₀.filter (fun s => UnitSuspension.ofProd T (x, t) ∈ s)).card ≤
            (activeFor m₀).card + (activeFor (m₀ + 1)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h1' := hcard_activeFor m₀
        have h2' := hcard_activeFor (m₀ + 1)
        omega
  -- Step 6: Shifted covers V_j = (S_{s_j})⁻¹(V₀) for j : Fin N, where s_j = j*n - j/(2*N²).
  let shift : Fin N → ℝ := fun j => (j.val : ℝ) * (n : ℝ) - (j.val : ℝ) / (2 * (N : ℝ) ^ 2)
  let Vfam : Fin N → Finset (Set (UnitSuspension T)) :=
    fun j => V₀.image fun w => (suspensionFlow T).act (shift j) ⁻¹' w
  have hVfam_cov : ∀ j : Fin N, IsFiniteOpenCover (Vfam j) := fun j =>
    isFiniteOpenCover_preimage ((suspensionFlow T).continuous_time (shift j)) hV₀_cov
  -- Disjointness: for any t, at most one j : Fin N has t + shift j ∈ KN.
  have hKN_unique : ∀ t : ℝ, ∀ j₁ j₂ : Fin N,
      t + shift j₁ ∈ KN → t + shift j₂ ∈ KN → j₁ = j₂ := fun t j₁ j₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ =>
    susp_shift_KN_unique hN_ge2 t j₁ j₂ m₁ m₂ hm₁ hm₂
  -- Step 7: Apply pointwise refinement to Vfam 0, ..., Vfam (N - 1).
  obtain ⟨V, hVcov, hVref, hVord⟩ := exists_pointwise_refinement N Vfam hVfam_cov
  have hV_adm : IsFlowAdmissible (suspensionFlow T) ((n : ℝ) * (N : ℝ)) δ V := by
    intro s hs t ht
    -- Find j : Fin N such that t ∈ [j * n, (j + 1) * n].
    have hex_j : ∃ j : Fin N, (j.val : ℝ) * (n : ℝ) ≤ t ∧ t ≤ ((j.val + 1 : ℕ) : ℝ) * (n : ℝ) := by
      have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases ht_top : t = (n : ℝ) * (N : ℝ)
      · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
        · have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
          rw [ht_top, mul_comm (n : ℝ)]
          exact mul_le_mul_of_nonneg_right hle (le_of_lt hn_real_pos)
        · have hN1 : N - 1 + 1 = N := by omega
          rw [ht_top, hN1, mul_comm]
      · have ht_lt : t < (n : ℝ) * (N : ℝ) := lt_of_le_of_ne ht.2 ht_top
        let idx : ℕ := Nat.floor (t / (n : ℝ))
        have hidx_lt : idx < N := by
          have h1 : (idx : ℝ) ≤ t / (n : ℝ) := Nat.floor_le (div_nonneg ht.1 (le_of_lt hn_real_pos))
          have h2 : t / (n : ℝ) < (N : ℝ) := (div_lt_iff₀ hn_real_pos).mpr (by rw [mul_comm]; exact ht_lt)
          exact Nat.cast_lt.mp (lt_of_le_of_lt h1 h2)
        refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
        · exact (le_div_iff₀ hn_real_pos).mp (Nat.floor_le (div_nonneg ht.1 (le_of_lt hn_real_pos)))
        · have hlt := Nat.lt_floor_add_one (t / (n : ℝ))
          have hle : t / (n : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) := by push_cast; linarith only [hlt]
          exact (div_le_iff₀ hn_real_pos).mp hle
    rcases hex_j with ⟨j, hj1, hj2⟩
    obtain ⟨w, hwVfam, hsw⟩ := hVref j s hs
    rcases Finset.mem_image.mp hwVfam with ⟨w₀, hw₀V₀, rfl⟩
    have hsub : (suspensionFlow T).act t '' s ⊆ (suspensionFlow T).act (t - shift j) '' w₀ := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(suspensionFlow T).act (shift j) z, hsw hz, ?_⟩
      rw [← (suspensionFlow T).map_add, add_sub_cancel]
    have htr : t - shift j ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) := by
      have hterm_nn : 0 ≤ (j.val : ℝ) / (2 * (N : ℝ) ^ 2) := by positivity
      have hterm_le : (j.val : ℝ) / (2 * (N : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hjN : (j.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt j.isLt)
        nlinarith only [hjN, hN2_real]
      have hstep : ((j.val + 1 : ℕ) : ℝ) * (n : ℝ) = (j.val : ℝ) * (n : ℝ) + (n : ℝ) := by
        push_cast; ring
      dsimp only [shift]
      constructor <;> linarith only [hj1, hj2, hterm_nn, hterm_le, hstep]
    have hbd : Bornology.IsBounded ((suspensionFlow T).act (t - shift j) '' w₀) :=
      isCompact_univ.isBounded.subset (Set.subset_univ _)
    exact lt_of_le_of_lt (Metric.diam_mono hsub hbd) (hV₀_diam w₀ hw₀V₀ (t - shift j) htr)
  have hV_ord_le : coverOrd V ≤ N * v + (v + 1) := by
    rw [coverOrd_le_iff_pointOrd]
    intro z
    obtain ⟨⟨x, t⟩, rfl⟩ := UnitSuspension.ofProd_surjective T z
    have hterm_le : ∀ j : Fin N, pointOrd (Vfam j) (UnitSuspension.ofProd T (x, t)) ≤
        if t + shift j ∈ KN then 2 * v + 1 else v := by
      intro j
      have hpull := pointOrd_preimage_le ((suspensionFlow T).act (shift j)) V₀ (UnitSuspension.ofProd T (x, t))
      rw [suspensionFlow_act_ofProd] at hpull
      have hbounds := hV₀_pointOrd x (t + shift j)
      split_ifs with hKN
      · exact hpull.trans hbounds.2
      · exact hpull.trans (hbounds.1 hKN)
    have hsum_le : ∑ j : Fin N, pointOrd (Vfam j) (UnitSuspension.ofProd T (x, t)) ≤ N * v + (v + 1) := by
      by_cases hex : ∃ j₀ : Fin N, t + shift j₀ ∈ KN
      · rcases hex with ⟨j₀, hj₀⟩
        calc
          ∑ j : Fin N, pointOrd (Vfam j) (UnitSuspension.ofProd T (x, t))
              ≤ ∑ j : Fin N, (if j = j₀ then 2 * v + 1 else v) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h := hterm_le j
                by_cases hKN : t + shift j ∈ KN
                · have hj : j = j₀ := hKN_unique t j j₀ hKN hj₀
                  simpa [hj, hj₀] using h
                · by_cases hj : j = j₀
                  · subst hj; exact (hKN hj₀).elim
                  · simpa [hKN, hj] using h
          _ = ∑ j : Fin N, (v + if j = j₀ then v + 1 else 0) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> omega
          _ = (∑ _j : Fin N, v) + (∑ j : Fin N, if j = j₀ then v + 1 else 0) :=
                Finset.sum_add_distrib
          _ = N * v + (v + 1) := by simp
      · push Not at hex
        calc
          ∑ j : Fin N, pointOrd (Vfam j) (UnitSuspension.ofProd T (x, t))
              ≤ ∑ _j : Fin N, v := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h := hterm_le j
                simpa [hex j] using h
          _ = N * v := by simp
          _ ≤ N * v + (v + 1) := Nat.le_add_right _ _
    exact (hVord (UnitSuspension.ofProd T (x, t))).trans hsum_le
  have hfinal_real : ((N * v + (v + 1) : ℕ) : ℝ) ≤ d * ((n : ℝ) * (N : ℝ)) := by
    have h1 : (N : ℝ) * (v : ℝ) < (N : ℝ) * ((d - η) * (n : ℝ)) :=
      mul_lt_mul_of_pos_left hv_lt hN_pos
    have hcast : ((N * v + (v + 1) : ℕ) : ℝ) = (N : ℝ) * (v : ℝ) + ((v + 1 : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  have hnN_pos : 0 < (n : ℝ) * (N : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega)) hN_pos
  calc
    flowMdimAt (suspensionFlow T) δ
        ≤ (flowDynOrd (suspensionFlow T) ((n : ℝ) * (N : ℝ)) δ : ℝ≥0∞) /
            ENNReal.ofReal ((n : ℝ) * (N : ℝ)) :=
          flowMdimAt_le_div (suspensionFlow T) δ hnN_pos
    _ ≤ ((N * v + (v + 1) : ℕ) : ℝ≥0∞) / ENNReal.ofReal ((n : ℝ) * (N : ℝ)) :=
          ENNReal.div_le_div_right (Nat.cast_le.mpr ((flowDynOrd_le_coverOrd hVcov hV_adm).trans hV_ord_le)) _
    _ = ENNReal.ofReal (((N * v + (v + 1) : ℕ) : ℝ) / ((n : ℝ) * (N : ℝ))) := by
          rw [ENNReal.ofReal_div_of_pos hnN_pos, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal d :=
          ENNReal.ofReal_le_ofReal ((div_le_iff₀ hnN_pos).mpr hfinal_real)

/-- **Suspension mean dimension invariance:** For every compact metric homeomorphism `(X, T)`,
its unit suspension flow has the same mean topological dimension as `(X, T)`. -/
theorem flowMdim_suspension_eq {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) :
    flowMdim (suspensionFlow T) = mdim (T : X → X) :=
  le_antisymm (flowMdim_suspension_le_mdim T) (mdim_le_flowMdim_suspension T)

/-- Time-`h` map of the unit suspension flow has mean dimension `|h| * mdim T` for every `h ≠ 0`. -/
theorem mdim_suspension_timeMap_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {h : ℝ} (hh : h ≠ 0) :
    mdim ((suspensionFlow T).act h) = ENNReal.ofReal |h| * mdim (T : X → X) := by
  rw [mdim_timeMap_eq_mul_flowMdim (suspensionFlow T) hh, flowMdim_suspension_eq]

/-! ### 5. Sampled one-channel records: rate lower bound -/

/-- The one-channel orbit record `y ↦ (f (S_{j/a} y))_{j ∈ ℤ}` of the unit suspension flow sampled
at rate `a` along a scalar observable `f : UnitSuspension T → unitInterval`. -/
def sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (a : ℝ) (f : UnitSuspension T → unitInterval) :
    UnitSuspension T → CubeShift 1 :=
  orbitRecord ((suspensionFlow T).timeHomeomorph (1 / a)) (fun y _ => f y)

lemma sampledRecord_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (a : ℝ) (f : UnitSuspension T → unitInterval)
    (y : UnitSuspension T) (j : ℤ) (c : Fin 1) :
    (sampledRecord T a f y).val j c = f ((suspensionFlow T).act ((j : ℝ) / a) y) := by
  change f ((((suspensionFlow T).timeHomeomorph (1 / a) ^ j : _ ≃ₜ _) : _ → _) y) = _
  rw [Flow.act_int_mul, mul_one_div]

lemma continuous_sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (a : ℝ) {f : UnitSuspension T → unitInterval} (hf : Continuous f) :
    Continuous (sampledRecord T a f) :=
  continuous_orbitRecord _ (continuous_pi fun _ => hf)

lemma sampledRecord_equivariant {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (a : ℝ) (f : UnitSuspension T → unitInterval) :
    sampledRecord T a f ∘ (suspensionFlow T).act (1 / a) =
      cubeShift 1 ∘ sampledRecord T a f :=
  orbitRecord_equivariant ((suspensionFlow T).timeHomeomorph (1 / a)) (fun y _ => f y)

/-- **Sampled record lower bound (countable-to-one form):** If `a > 0` and a continuous one-channel
observable `f : UnitSuspension T → unitInterval` produces a countable-to-one sampled record at
rate `a`, then `mdim T ≤ ENNReal.ofReal a`. -/
theorem mdim_le_of_countable_to_one_sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {a : ℝ} (ha : 0 < a) {f : UnitSuspension T → unitInterval} (hf : Continuous f)
    (hcnt : ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Countable) :
    mdim (T : X → X) ≤ ENNReal.ofReal a := by
  have h1a_pos : 0 < 1 / a := one_div_pos.mpr ha
  have hle1 : mdim ((suspensionFlow T).act (1 / a)) ≤ 1 := by
    have h := mdim_le_of_countable_to_one_cubeShift
      ((suspensionFlow T).continuous_time (1 / a))
      (continuous_sampledRecord T a hf)
      (sampledRecord_equivariant T a f)
      hcnt
    simpa only [Nat.cast_one] using h
  rw [mdim_suspension_timeMap_eq T h1a_pos.ne', abs_of_pos h1a_pos] at hle1
  calc
    mdim (T : X → X) = ENNReal.ofReal a * (ENNReal.ofReal (1 / a) * mdim (T : X → X)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt ha), mul_one_div_cancel ha.ne',
        ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal a * 1 := by gcongr
    _ = ENNReal.ofReal a := mul_one _

/-- **Sampled record lower bound (finite-to-one form):** If `a > 0` and a continuous one-channel
observable `f : UnitSuspension T → unitInterval` produces a sampled record at rate `a` whose
fibres are all finite, then `mdim T ≤ ENNReal.ofReal a`. -/
theorem mdim_le_of_finite_to_one_sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {a : ℝ} (ha : 0 < a) {f : UnitSuspension T → unitInterval} (hf : Continuous f)
    (hfin : ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Finite) :
    mdim (T : X → X) ≤ ENNReal.ofReal a :=
  mdim_le_of_countable_to_one_sampledRecord T ha hf fun z => (hfin z).countable

/-- Infimum form of the sampled record lower bound: `mdim T` is bounded above by the infimum of all
sampling rates `a > 0` carrying a finite-to-one one-channel sampled record of the suspension. -/
theorem mdim_le_iInf_finite_to_one_sampledRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) :
    mdim (T : X → X) ≤
      ⨅ (a : ℝ) (_ : 0 < a)
        (_ : ∃ f : UnitSuspension T → unitInterval,
          Continuous f ∧ ∀ z : CubeShift 1, (sampledRecord T a f ⁻¹' {z}).Finite),
        ENNReal.ofReal a := by
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun ⟨f, hf, hfin⟩ => ?_
  exact mdim_le_of_finite_to_one_sampledRecord T ha hf hfin

/-! ### 6. The marker property -/

/-- A subset `U` is a sweep-out set for a homeomorphism `T` if its two-sided translates cover `X`. -/
def IsSweepOut {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (U : Set X) : Prop :=
  (⋃ j : ℤ, ((T ^ j : X ≃ₜ X) : X → X) '' U) = Set.univ

/-- A subset `U` is disjoint from its first `N` positive translates (`U ∩ T^[j] U = ∅` for
`1 ≤ j ≤ N`, equivalently an `(N + 1)`-tower). -/
def IsNTower {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (N : ℕ) (U : Set X) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ N → Disjoint U ((T : X → X)^[j] '' U)

/-- A homeomorphism `(X, T)` has the **marker property** if for every `N : ℕ` there exists a
nonempty open sweep-out set `U` disjoint from `T^[j] '' U` for all `1 ≤ j ≤ N`. -/
def HasMarkerProperty {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) : Prop :=
  ∀ N : ℕ, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsNTower T N U ∧ IsSweepOut T U

/-- A homeomorphism `(X, T)` is **minimal** if every two-sided orbit `{(T^j) x : j ∈ ℤ}` is dense
in `X`. -/
def IsMinimalHomeomorph {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) : Prop :=
  ∀ x : X, Dense (Set.range fun j : ℤ => (T ^ j) x)

lemma zpow_apply_iterate {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (n : ℕ) (x : X) :
    (T ^ (n : ℤ)) x = (T : X → X)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, zpow_add_one, Homeomorph.mul_apply,
      Function.iterate_succ_apply, ih]

/-- In an infinite minimal Hausdorff system, `T` has no periodic points. -/
theorem not_periodic_of_infinite_minimal {X : Type*} [TopologicalSpace X] [T2Space X] [Infinite X]
    {T : X ≃ₜ X} (hmin : IsMinimalHomeomorph T) (x : X) {j : ℕ} (hj : 1 ≤ j) :
    (T : X → X)^[j] x ≠ x := by
  intro hper
  have hj_pow : (T ^ (j : ℤ)) x = x := by rw [zpow_apply_iterate]; exact hper
  have hmul : ∀ q : ℤ, (T ^ (q * (j : ℤ))) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have : ((m + 1 : ℤ) * (j : ℤ)) = (m : ℤ) * (j : ℤ) + (j : ℤ) := by ring
      rw [this, zpow_add, Homeomorph.mul_apply, hj_pow, ih]
    | pred m ih =>
      have : ((-(m : ℤ) - 1) * (j : ℤ)) = (-(m : ℤ)) * (j : ℤ) - (j : ℤ) := by ring
      rw [this, zpow_sub, Homeomorph.mul_apply]
      have hinv : (T ^ (j : ℤ))⁻¹ x = x := by
        apply (T ^ (j : ℤ)).injective
        rw [← Homeomorph.mul_apply, mul_inv_cancel]
        exact hj_pow.symm
      rw [show ((T ^ (j : ℤ))⁻¹ : X ≃ₜ X) x = x from hinv, ih]
  have hsub : (Set.range fun k : ℤ => (T ^ k) x) ⊆
      Set.range (fun r : Fin j => (T : X → X)^[r.val] x) := by
    rintro _ ⟨k, rfl⟩
    have hj_pos : (0 : ℤ) < (j : ℤ) := Int.natCast_pos.mpr (by omega)
    let r : ℕ := (k % (j : ℤ)).toNat
    have hr_nn : 0 ≤ k % (j : ℤ) := Int.emod_nonneg k hj_pos.ne'
    have hr_lt : r < j := by
      have hlt : k % (j : ℤ) < (j : ℤ) := Int.emod_lt_of_pos k hj_pos
      omega
    have hr_cast : (r : ℤ) = k % (j : ℤ) := Int.toNat_of_nonneg hr_nn
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    dsimp only
    rw [← zpow_apply_iterate, hr_cast]
    have hdiv : k = k % (j : ℤ) + (k / (j : ℤ)) * (j : ℤ) := by
      have := Int.emod_add_mul_ediv k (j : ℤ)
      linarith [mul_comm (k / (j : ℤ)) (j : ℤ)]
    conv_rhs => rw [hdiv]
    rw [zpow_add, Homeomorph.mul_apply, hmul (k / (j : ℤ))]
  have hfin : (Set.range fun k : ℤ => (T ^ k) x).Finite :=
    (Set.finite_range _).subset hsub
  have huniv : (Set.range fun k : ℤ => (T ^ k) x) = Set.univ := by
    rw [← hfin.isClosed.closure_eq]
    exact (hmin x).closure_eq
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- **Infinite minimal systems have the marker property:** Every minimal homeomorphism on an
infinite Hausdorff space satisfies `HasMarkerProperty T`. -/
theorem hasMarkerProperty_of_infinite_minimal {X : Type*} [TopologicalSpace X] [T2Space X]
    [Infinite X] {T : X ≃ₜ X} (hmin : IsMinimalHomeomorph T) :
    HasMarkerProperty T := by
  intro N
  let x₀ : X := Classical.arbitrary X
  have hsep : ∀ j : ℕ, 1 ≤ j →
      ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ x₀ ∈ A ∧ (T : X → X)^[j] x₀ ∈ B ∧ Disjoint A B := by
    intro j hj
    exact t2_separation (not_periodic_of_infinite_minimal hmin x₀ hj).symm
  have hnbhd : ∀ j : Fin N, ∃ Uj : Set X,
      IsOpen Uj ∧ x₀ ∈ Uj ∧ Disjoint Uj ((T : X → X)^[j.val + 1] '' Uj) := by
    intro j
    obtain ⟨A, B, hAo, hBo, hxA, hTxB, hAB⟩ := hsep (j.val + 1) (Nat.succ_pos j.val)
    refine ⟨A ∩ (T : X → X)^[j.val + 1] ⁻¹' B,
      hAo.inter (hBo.preimage (T.continuous.iterate (j.val + 1))), ⟨hxA, hTxB⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro y ⟨hyA, _⟩ ⟨z, ⟨_, hzB⟩, rfl⟩
    exact Set.disjoint_left.mp hAB hyA hzB
  choose Uj hUj_open hxUj hUj_disj using hnbhd
  let U : Set X := ⋂ j : Fin N, Uj j
  have hU_open : IsOpen U := isOpen_iInter_of_finite hUj_open
  have hU_ne : U.Nonempty := ⟨x₀, Set.mem_iInter.mpr hxUj⟩
  refine ⟨U, hU_open, hU_ne, ?_, ?_⟩
  · intro j hj1 hjN
    let j' : Fin N := ⟨j - 1, by omega⟩
    have hj_eq : j'.val + 1 = j := by dsimp [j']; omega
    have hU_sub : U ⊆ Uj j' := Set.iInter_subset Uj j'
    rw [← hj_eq]
    exact (hUj_disj j').mono hU_sub (Set.image_mono hU_sub)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨_, ⟨k, rfl⟩, hkU⟩ := (hmin x).exists_mem_open hU_open hU_ne
    refine ⟨-k, (T ^ k) x, hkU, ?_⟩
    rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
    rfl

/-- **Factor lift of the marker property:** If `π : Y → X` is a continuous surjective equivariant
map (`π ∘ S = T ∘ π`) and `(X, T)` has the marker property, then `(Y, S)` has the marker property. -/
theorem hasMarkerProperty_of_factor {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {S : Y ≃ₜ Y} {T : X ≃ₜ X} {π : Y → X}
    (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hconj : π ∘ (S : Y → Y) = (T : X → X) ∘ π)
    (hmark : HasMarkerProperty T) :
    HasMarkerProperty S := by
  have hsem : Function.Semiconj π (S : Y → Y) (T : X → X) := fun y => congrFun hconj y
  have hsem_inv : Function.Semiconj π (S.symm : Y → Y) (T.symm : X → X) := by
    intro y
    apply T.injective
    rw [T.apply_symm_apply, ← hsem (S.symm y), S.apply_symm_apply]
  have hsem_zpow : ∀ (j : ℤ) (y : Y), π ((S ^ j) y) = (T ^ j) (π y) := by
    intro j
    induction j using Int.induction_on with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply,
        ih (S y), hsem y]
    | pred n ih =>
      intro y
      rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
      change π ((S ^ (-(n : ℤ))) (S.symm y)) = (T ^ (-(n : ℤ))) (T.symm (π y))
      rw [ih (S.symm y), hsem_inv y]
  intro N
  obtain ⟨U, hU_open, ⟨x₀, hx₀⟩, hU_tower, hU_sweep⟩ := hmark N
  obtain ⟨y₀, hy₀⟩ := hsurj x₀
  refine ⟨π ⁻¹' U, hU_open.preimage hπ, ⟨y₀, by simp [hy₀, hx₀]⟩, ?_, ?_⟩
  · intro j hj1 hjN
    rw [Set.disjoint_left]
    rintro y hyU ⟨z, hzU, rfl⟩
    have hπz : (T : X → X)^[j] (π z) ∈ (T : X → X)^[j] '' U := ⟨π z, hzU, rfl⟩
    have hπy : (T : X → X)^[j] (π z) ∈ U := by
      rw [← hsem.iterate_right j z]
      exact hyU
    exact Set.disjoint_left.mp (hU_tower j hj1 hjN) hπy hπz
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmem : π y ∈ ⋃ j : ℤ, ((T ^ j : X ≃ₜ X) : X → X) '' U := by
      rw [hU_sweep]; exact Set.mem_univ _
    rcases Set.mem_iUnion.mp hmem with ⟨j, u, huU, hju⟩
    refine ⟨j, (S ^ (-j)) y, ?_, ?_⟩
    · change π ((S ^ (-j)) y) ∈ U
      rw [hsem_zpow (-j) y, ← hju, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      exact huU
    · rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
      rfl

/-- Rotation by `α : ℝ` on the unit circle `UnitAddCircle = ℝ ⧸ ℤ`. -/
def circleRotation (α : ℝ) : UnitAddCircle ≃ₜ UnitAddCircle where
  toFun θ := θ + (α : UnitAddCircle)
  invFun θ := θ - (α : UnitAddCircle)
  left_inv θ := add_sub_cancel_right θ (α : UnitAddCircle)
  right_inv θ := sub_add_cancel θ (α : UnitAddCircle)
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

@[simp]
lemma circleRotation_apply (α : ℝ) (θ : UnitAddCircle) :
    circleRotation α θ = θ + (α : UnitAddCircle) := rfl

lemma circleRotation_zpow (α : ℝ) (k : ℤ) (θ : UnitAddCircle) :
    (circleRotation α ^ k) θ = θ + ((k • α : ℝ) : UnitAddCircle) := by
  induction k using Int.induction_on generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, circleRotation_apply, ih]
    simp only [add_zsmul, one_zsmul, QuotientAddGroup.mk_add]
    abel
  | pred n ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply]
    change (circleRotation α ^ (-(n : ℤ))) (θ - (α : UnitAddCircle)) = _
    rw [ih]
    have hmk : (((-(n : ℤ) - 1) • α : ℝ) : UnitAddCircle) =
        (((-(n : ℤ)) • α : ℝ) : UnitAddCircle) - (α : UnitAddCircle) := by
      rw [sub_zsmul, one_zsmul]
      exact map_sub (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
    rw [hmk]
    abel

/-- `UnitAddCircle` is infinite (every `1 / (n + 2) mod 1` is distinct). -/
instance instInfinite_unitAddCircle : Infinite UnitAddCircle := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine Infinite.of_injective (fun n : ℕ => ((1 / ((n : ℝ) + 2) : ℝ) : UnitAddCircle)) ?_
  intro n m heq
  have hn : (1 / ((n : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have hm : (1 / ((m : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have hreal : 1 / ((n : ℝ) + 2) = 1 / ((m : ℝ) + 2) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hn hm).mp heq
  have hden : (n : ℝ) + 2 = (m : ℝ) + 2 :=
    inv_inj.mp (by simpa only [one_div] using hreal)
  exact Nat.cast_injective (by linarith : (n : ℝ) = (m : ℝ))

/-- Every irrational rotation of `UnitAddCircle` is minimal. -/
theorem isMinimalHomeomorph_circleRotation {α : ℝ} (hα : Irrational α) :
    IsMinimalHomeomorph (circleRotation α) := by
  intro θ
  have hdense0 : DenseRange (fun k : ℤ => ((k • α : ℝ) : UnitAddCircle)) := by
    have h := (AddCircle.denseRange_zsmul_coe_iff (a := α) (p := 1)).mpr (by simpa using hα)
    simpa [QuotientAddGroup.mk_zsmul] using h
  rw [dense_iff_inter_open]
  intro U hUo hUne
  have hpre_ne : ((Homeomorph.addLeft θ) ⁻¹' U).Nonempty := by
    rcases hUne with ⟨y, hy⟩
    exact ⟨y - θ, by simpa [Homeomorph.addLeft] using hy⟩
  obtain ⟨k, hk⟩ :=
    hdense0.exists_mem_open (hUo.preimage (Homeomorph.addLeft θ).continuous) hpre_ne
  refine ⟨(circleRotation α ^ k) θ, ?_, ⟨k, rfl⟩⟩
  rw [circleRotation_zpow]
  exact hk

/-- **Irrational circle rotations have the marker property.** -/
theorem hasMarkerProperty_circleRotation {α : ℝ} (hα : Irrational α) :
    HasMarkerProperty (circleRotation α) :=
  hasMarkerProperty_of_infinite_minimal (isMinimalHomeomorph_circleRotation hα)

lemma phase_equivariant {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (h : ℝ) :
    UnitSuspension.phase T ∘ ((suspensionFlow T).timeHomeomorph h : UnitSuspension T → UnitSuspension T) =
      (circleRotation h : UnitAddCircle → UnitAddCircle) ∘ UnitSuspension.phase T := by
  funext z
  obtain ⟨⟨x, t⟩, rfl⟩ := UnitSuspension.ofProd_surjective T z
  change UnitSuspension.phase T (UnitSuspension.ofProd T (x, t + h)) =
    (t : UnitAddCircle) + (h : UnitAddCircle)
  rw [UnitSuspension.phase_ofProd, QuotientAddGroup.mk_add]

/-- **Suspension irrational-rate marker property:** If `X` is a nonempty compact metric space and
`a : ℝ` is irrational, then the time-`(1 / a)` map of the unit suspension flow of `(X, T)` has the
marker property, pulled back along the circle phase projection `UnitSuspension.phase T`. -/
theorem hasMarkerProperty_suspension_irrational {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (T : X ≃ₜ X) {a : ℝ} (ha : Irrational a) :
    HasMarkerProperty ((suspensionFlow T).timeHomeomorph (1 / a)) :=
  hasMarkerProperty_of_factor
    (UnitSuspension.continuous_phase T)
    (UnitSuspension.phase_surjective T)
    (phase_equivariant T (1 / a))
    (hasMarkerProperty_circleRotation (by simpa [one_div] using ha.inv))

end

end Unification.MeanDimensionFlow
