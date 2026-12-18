import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.UnitInterval
import Unification.MeanDimension

/-!
# Mean dimension under zero-dimensional maps and the cube shift

Extends `Unification.MeanDimension` with three core results:

1. **Zero-dimensional and countable-to-one factor monotonicity:** For compact metric dynamical
   systems `(Y, S)` and `(X, T)` and a continuous equivariant map `π : Y → X` whose fibres are
   zero-dimensional (each fibre has arbitrarily fine partitions into finitely many pairwise
   disjoint relatively clopen pieces), `mdim S ≤ mdim T`. In particular, the inequality holds
   whenever `π` is countable-to-one or finite-to-one.
2. **Covering dimension of unit cubes and the cube shift:** For every `m : ℕ`, the `m`-cube
   `Fin m → unitInterval` has covering dimension at most `m` (`HasCoverDimLE (Fin m → unitInterval)
   m`), proved directly by an explicit lattice open-star cover of order at most `m`. Consequently,
   for every `d : ℕ`, the two-sided `d`-channel cube shift on `(Fin d → unitInterval)^ℤ` with the
   product topology and compatible countable-product metric satisfies `mdim (cubeShift d) ≤ d`.
3. **Record-channel obstruction:** If a compact metric dynamical system `(X, T)` has a
   continuous equivariant countable-to-one map into the `d`-channel cube shift, then `mdim T ≤ d`.
   Equivalently, whenever `d < mdim T`, no continuous equivariant countable-to-one (or
   finite-to-one) `d`-channel record into the cube shift exists, and for a homeomorphism `T` no
   continuous `d`-channel observable yields a countable-to-one two-sided orbit record.

## Definitions

- `IsZeroDimPartition F`: for every `ε > 0`, `F` is a finite union of pairwise disjoint closed
  subsets of the ambient metric space, each of diameter strictly below `ε` (automatically
  relatively clopen when `F` is closed).
- `CubeShift d`: the `d`-channel two-sided cube shift space `ℤ → (Fin d → unitInterval)`, carrying
  the product topology and compatible metric `PiCountable.metricSpace`.
- `cubeShift d`: the left shift `fun x k => x (k + 1)` on `CubeShift d`.
- `orbitRecord T g`: for a homeomorphism `T : X ≃ₜ X` and observable `g : X → Fin d → unitInterval`,
  the two-sided `d`-channel trajectory record `fun x k => g ((T ^ k) x)`.

## Proved results

- `hasCoverDimLE_zero_iff_partition`: for a compact subset `F` of a metric space,
  `HasCoverDimLE F 0 ↔ IsZeroDimPartition F`.
- `hasCoverDimLE_zero_of_countable`: every countable compact metric space satisfies
  `HasCoverDimLE K 0`.
- `exists_scale_dynOrd_le_of_zeroDim_fibres`, `mdim_le_of_zeroDim_fibres`,
  `mdim_le_of_zeroDim_partition`, `mdim_le_of_countable_to_one`, `mdim_le_of_finite_to_one`:
  monotonicity of dynamical cover order and mean dimension under continuous equivariant maps with
  zero-dimensional, countable, or finite fibres.
- `hasCoverDimLE_unitInterval_cube`: `HasCoverDimLE (Fin m → unitInterval) m` for every `m : ℕ`.
- `exists_radius_dynOrd_cubeShift_le`, `mdim_cubeShift_le`: `mdim (cubeShift d) ≤ d`.
- `mdim_le_of_countable_to_one_cubeShift`, `mdim_le_of_finite_to_one_cubeShift`,
  `not_exists_countable_to_one_cubeShift`, `not_exists_finite_to_one_cubeShift`,
  `not_countable_to_one_orbitRecord`: the channel-count obstruction for countable-to-one and
  finite-to-one `d`-channel cube-shift records.

**THESIS.** Any continuous equivariant `d`-channel record whose fibres are at most countable
preserves an upper bound `d` on mean topological dimension; a system with `mdim T > d` therefore
forces uncountably many distinct states to share the same `d`-channel record history.
-/

namespace Unification.MeanDimensionMaps

open scoped ENNReal
open Unification.MeanDimension

noncomputable section

/-! ### 1. Zero-dimensional subsets and countable compact metric spaces -/

/-- A subset `F` of a metric space has arbitrarily fine finite closed partitions if for every
`ε > 0`, `F` is a union of finitely many pairwise disjoint closed sets of diameter strictly less
than `ε`. When `F` is closed, each piece is automatically relatively clopen in `F`. -/
def IsZeroDimPartition {Y : Type*} [MetricSpace Y] (F : Set Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (C : Fin m → Set Y),
    (∀ i, IsClosed (C i)) ∧
    Pairwise (Function.onFun Disjoint C) ∧
    (⋃ i, C i) = F ∧
    (∀ i, Metric.diam (C i) < ε)

/-- For a compact subset `F` of a metric space, having covering dimension `0` (`HasCoverDimLE F 0`)
is equivalent to having arbitrarily fine finite pairwise-disjoint closed (hence relatively
clopen) partitions. -/
theorem hasCoverDimLE_zero_iff_partition {Y : Type*} [MetricSpace Y] {F : Set Y}
    (hF : IsCompact F) :
    HasCoverDimLE F 0 ↔ IsZeroDimPartition F := by
  classical
  constructor
  · intro hdim ε hε
    obtain ⟨U, hcov, hdiam, hord⟩ := hdim ε hε
    let e : Fin U.card ≃ {s : Set F // s ∈ U} := U.equivFin.symm
    let C : Fin U.card → Set Y := fun i => ((↑) : F → Y) '' (e i).1
    have hdisj_sub : Pairwise (Function.onFun Disjoint fun i : Fin U.card => (e i).1) := by
      intro i j hij
      change Disjoint (e i).1 (e j).1
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      have hcard_le : Set.ncard {s : Set F | s ∈ U ∧ x ∈ s} ≤ 1 :=
        (coverOrd_le_iff U 0).mp hord x
      have hsub : ({(e i).1, (e j).1} : Set (Set F)) ⊆ {s : Set F | s ∈ U ∧ x ∈ s} := by
        intro s hs
        rcases hs with rfl | rfl
        · exact ⟨(e i).2, hxi⟩
        · exact ⟨(e j).2, hxj⟩
      have htwo : Set.ncard ({(e i).1, (e j).1} : Set (Set F)) = 2 := Set.ncard_pair hne
      have hfin : {s : Set F | s ∈ U ∧ x ∈ s}.Finite := by
        refine U.finite_toSet.subset ?_
        intro s hs
        exact hs.1
      have hle := Set.ncard_le_ncard hsub hfin
      omega
    refine ⟨U.card, C, ?_, ?_, ?_, ?_⟩
    · intro i
      have hclosed_in_F : IsClosed (e i).1 := by
        rw [← isOpen_compl_iff]
        have hcompl : ((e i).1)ᶜ = ⋃ j : {j : Fin U.card // j ≠ i}, (e j.1).1 := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists]
          constructor
          · intro hxi
            obtain ⟨s, hsU, hxs⟩ := hcov.exists_mem x
            let j : Fin U.card := e.symm ⟨s, hsU⟩
            have hej : (e j).1 = s := by simp [j]
            refine ⟨j, ?_, ?_⟩
            · intro hji
              subst hji
              exact hxi (hej ▸ hxs)
            · rwa [hej]
          · rintro ⟨j, hji, hxj⟩ hxi
            exact Set.disjoint_left.mp (hdisj_sub hji) hxj hxi
        rw [hcompl]
        exact isOpen_iUnion fun j => hcov.1 (e j.1).1 (e j.1).2
      have : CompactSpace F := isCompact_iff_compactSpace.mp hF
      exact (hclosed_in_F.isCompact.image continuous_subtype_val).isClosed
    · intro i j hij
      change Disjoint (C i) (C j)
      rw [Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hx : x₁ = x₂ := Subtype.ext heq.symm
      subst hx
      exact Set.disjoint_left.mp (hdisj_sub hij) hx₁ hx₂
    · ext y
      simp only [Set.mem_iUnion, C, Set.mem_image]
      constructor
      · rintro ⟨i, x, _, rfl⟩
        exact x.2
      · intro hy
        obtain ⟨s, hsU, hys⟩ := hcov.exists_mem ⟨y, hy⟩
        refine ⟨e.symm ⟨s, hsU⟩, ⟨y, hy⟩, ?_, rfl⟩
        simpa using hys
    · intro i
      dsimp only [C]
      rw [isometry_subtype_coe.diam_image]
      exact hdiam (e i).1 (e i).2
  · intro hpart δ hδ
    obtain ⟨m, C, hclosed, hdisj, hunion, hdiam⟩ := hpart δ hδ
    let D : Fin m → Set F := fun i => ((↑) : F → Y) ⁻¹' C i
    let U : Finset (Set F) := Finset.univ.image D
    have hD_disj : Pairwise (Function.onFun Disjoint D) := by
      intro i j hij
      exact (hdisj hij).preimage ((↑) : F → Y)
    have hD_cover : (⋃ i, D i) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, D, Set.mem_preimage, Set.mem_univ, iff_true]
      have hx : (x : Y) ∈ ⋃ i, C i := hunion.symm ▸ x.2
      simpa only [Set.mem_iUnion] using hx
    refine ⟨U, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      have hcompl : (D i)ᶜ = ⋃ j : {j : Fin m // j ≠ i}, D j.1 := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists]
        constructor
        · intro hxi
          have hx : x ∈ ⋃ j, D j := hD_cover.symm ▸ Set.mem_univ x
          rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
          refine ⟨j, ?_, hxj⟩
          intro hji
          subst hji
          exact hxi hxj
        · rintro ⟨j, hji, hxj⟩ hxi
          exact Set.disjoint_left.mp (hD_disj hji) hxj hxi
      rw [← isClosed_compl_iff, hcompl]
      exact isClosed_iUnion_of_finite fun j => (hclosed j.1).preimage continuous_subtype_val
    · ext x
      simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i, D i := hD_cover.symm ▸ Set.mem_univ x
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      exact ⟨D i, Finset.mem_image_of_mem D (Finset.mem_univ i), hxi⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      rw [← isometry_subtype_coe.diam_image]
      have hsub : ((↑) : F → Y) '' D i ⊆ C i := Set.image_preimage_subset _ _
      have hCi_sub : C i ⊆ F := hunion ▸ Set.subset_iUnion C i
      have hbd : Bornology.IsBounded (C i) := hF.isBounded.subset hCi_sub
      exact lt_of_le_of_lt (Metric.diam_mono hsub hbd) (hdiam i)
    · rw [coverOrd_le_iff]
      intro x
      rw [pointMult_eq_filter_card]
      refine Finset.card_le_one.mpr ?_
      intro s hs t ht
      rw [Finset.mem_filter] at hs ht
      rcases Finset.mem_image.mp hs.1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp ht.1 with ⟨j, _, rfl⟩
      by_contra hne
      have hij : i ≠ j := fun h => hne (by subst h; rfl)
      exact Set.disjoint_left.mp (hD_disj hij) hs.2 ht.2

/-- Every countable compact metric space has covering dimension zero (`HasCoverDimLE K 0`). -/
theorem hasCoverDimLE_zero_of_countable {K : Type*} [MetricSpace K] [CompactSpace K] [Countable K] :
    HasCoverDimLE K 0 := by
  classical
  intro δ hδ
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ r < δ / 2 ∧ ∀ y : K, dist x y ≠ r := by
    intro x
    have hcnt : (Set.range fun y : K => dist x y).Countable := Set.countable_range _
    have huncnt : ¬ (Set.Ioo (0 : ℝ) (δ / 2)).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (half_pos hδ), not_le]
      exact Cardinal.aleph0_lt_continuum
    have hne : (Set.Ioo (0 : ℝ) (δ / 2) \ Set.range fun y : K => dist x y).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact huncnt (hcnt.mono hempty)
    rcases hne with ⟨r, ⟨hr0, hr1⟩, hrnot⟩
    refine ⟨r, hr0, hr1, fun y hy => hrnot ⟨y, hy⟩⟩
  choose r hr0 hr1 hrne using hrad
  let B : K → Set K := fun x => Metric.ball x (r x)
  have hB_eq : ∀ x : K, B x = Metric.closedBall x (r x) := by
    intro x
    apply Set.Subset.antisymm Metric.ball_subset_closedBall
    intro y hy
    have hle : dist y x ≤ r x := hy
    have hne : dist y x ≠ r x := by
      rw [dist_comm]
      exact hrne x y
    exact lt_of_le_of_ne hle hne
  have hB_clopen : ∀ x : K, IsClopen (B x) := fun x =>
    ⟨by rw [hB_eq x]; exact Metric.isClosed_closedBall, Metric.isOpen_ball⟩
  have hB_cover : (Set.univ : Set K) ⊆ ⋃ x : K, B x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr0 x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover B (fun x => (hB_clopen x).isOpen) hB_cover
  let e : Fin t.card ≃ {x : K // x ∈ t} := t.equivFin.symm
  let C : Fin t.card → Set K := fun i =>
    B (e i).1 \ ⋃ j : {j : Fin t.card // j < i}, B (e j.1).1
  have hC_open : ∀ i : Fin t.card, IsOpen (C i) := by
    intro i
    refine (hB_clopen (e i).1).isOpen.sdiff ?_
    exact isClosed_iUnion_of_finite fun j => (hB_clopen (e j.1).1).isClosed
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    change Disjoint (C i) (C j)
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hyj.2 (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, hyi.1⟩)
    · exact hyi.2 (Set.mem_iUnion.mpr ⟨⟨j, hgt⟩, hyj.1⟩)
  have hC_cover : ∀ y : K, ∃ i : Fin t.card, y ∈ C i := by
    intro y
    have hy : ∃ i : Fin t.card, y ∈ B (e i).1 := by
      have hy' := ht (Set.mem_univ y)
      simp only [Set.mem_iUnion, exists_prop] at hy'
      rcases hy' with ⟨x, hxt, hxy⟩
      refine ⟨e.symm ⟨x, hxt⟩, ?_⟩
      simpa using hxy
    have hnat : ∃ k : ℕ, ∃ hk : k < t.card, y ∈ B (e ⟨k, hk⟩).1 := by
      rcases hy with ⟨⟨k, hk⟩, hky⟩
      exact ⟨k, hk, hky⟩
    let k := Nat.find hnat
    obtain ⟨hk, hky⟩ := Nat.find_spec hnat
    refine ⟨⟨k, hk⟩, hky, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    rintro ⟨⟨j, hj⟩, hjk⟩ hjy
    have hlt : j < k := hjk
    exact Nat.find_min hnat hlt ⟨hj, hjy⟩
  let U : Finset (Set K) := Finset.univ.image C
  refine ⟨U, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact hC_open i
  · ext y
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨i, hyi⟩ := hC_cover y
    exact ⟨C i, Finset.mem_image_of_mem C (Finset.mem_univ i), hyi⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    have hle : Metric.diam (C i) ≤ Metric.diam (B (e i).1) :=
      Metric.diam_mono Set.sdiff_subset Metric.isBounded_ball
    have hball : Metric.diam (B (e i).1) ≤ 2 * r (e i).1 :=
      Metric.diam_ball (le_of_lt (hr0 (e i).1))
    linarith [hr1 (e i).1]
  · rw [coverOrd_le_iff]
    intro y
    rw [pointMult_eq_filter_card]
    refine Finset.card_le_one.mpr ?_
    intro s hs t' ht'
    rw [Finset.mem_filter] at hs ht'
    rcases Finset.mem_image.mp hs.1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ht'.1 with ⟨j, _, rfl⟩
    by_contra hne
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    exact Set.disjoint_left.mp (hC_disj hij) hs.2 ht'.2

/-- Every closed countable subset of a compact metric space has covering dimension zero. -/
theorem hasCoverDimLE_zero_of_countable_closed {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {F : Set Y} (hF : IsClosed F) (hcnt : F.Countable) :
    HasCoverDimLE F 0 := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  have : Countable F := hcnt.to_subtype
  exact hasCoverDimLE_zero_of_countable

/-- Every closed finite subset of a compact metric space has covering dimension zero. -/
theorem hasCoverDimLE_zero_of_finite_closed {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {F : Set Y} (hF : IsClosed F) (hfin : F.Finite) :
    HasCoverDimLE F 0 :=
  hasCoverDimLE_zero_of_countable_closed hF hfin.countable

/-! ### 2. Zero-dimensional factor monotonicity -/

/-- Two disjoint compact subsets of a metric space are separated by a positive distance. -/
private lemma exists_pos_dist_of_disjoint_isCompact {Y : Type*} [MetricSpace Y]
    {A B : Set Y} (hA : IsCompact A) (hB : IsCompact B) (hdisj : Disjoint A B) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ A, ∀ b ∈ B, d ≤ dist a b := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨1, one_pos, fun _ ha => ha.elim⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨1, one_pos, fun _ _ _ hb => hb.elim⟩
  have hcomp : IsCompact (A ×ˢ B) := hA.prod hB
  have hne : (A ×ˢ B).Nonempty := hAne.prod hBne
  have hcont : ContinuousOn (fun p : Y × Y => dist p.1 p.2) (A ×ˢ B) :=
    continuous_dist.continuousOn
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hab_ne : a₀ ≠ b₀ := fun h => Set.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
  refine ⟨dist a₀ b₀, dist_pos.mpr hab_ne, fun a ha b hb => ?_⟩
  exact hmin (Set.mk_mem_prod ha hb)

/-- Given finitely many pairwise disjoint closed sets of diameter `< ε / 2` in a compact metric
space, there exist pairwise disjoint open neighborhoods of diameter `< ε`. -/
private lemma exists_disjoint_open_nbhds_of_closed_partition {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] {m : ℕ} {C : Fin m → Set Y} {ε : ℝ} (hε : 0 < ε)
    (hclosed : ∀ i, IsClosed (C i)) (hdisj : Pairwise (Function.onFun Disjoint C))
    (hdiam : ∀ i, Metric.diam (C i) < ε / 2) :
    ∃ O : Fin m → Set Y,
      (∀ i, IsOpen (O i)) ∧
      (∀ i, C i ⊆ O i) ∧
      Pairwise (Function.onFun Disjoint O) ∧
      (∀ i, Metric.diam (O i) < ε) := by
  classical
  have hsep : ∀ p : {p : Fin m × Fin m // p.1 ≠ p.2},
      ∃ d : ℝ, 0 < d ∧ ∀ a ∈ C p.1.1, ∀ b ∈ C p.1.2, d ≤ dist a b := fun p =>
    exists_pos_dist_of_disjoint_isCompact (hclosed p.1.1).isCompact (hclosed p.1.2).isCompact
      (hdisj p.2)
  choose d hd_pos hd_le using hsep
  let pairs : Finset {p : Fin m × Fin m // p.1 ≠ p.2} := Finset.univ
  have hex_r : ∃ r : ℝ, 0 < r ∧ r ≤ ε / 8 ∧ ∀ p : {p : Fin m × Fin m // p.1 ≠ p.2}, 2 * r ≤ d p := by
    let S : Finset ℝ := insert (ε / 8) (pairs.image fun p => d p / 2)
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    let r : ℝ := S.min' hSne
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · positivity
      · rcases Finset.mem_image.mp hv' with ⟨p, _, rfl⟩
        exact half_pos (hd_pos p)
    · exact Finset.min'_le S (ε / 8) (Finset.mem_insert_self _ _)
    · intro p
      have hle : r ≤ d p / 2 :=
        Finset.min'_le S (d p / 2) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      linarith
  obtain ⟨r, hr_pos, hr_eps, hr_sep⟩ := hex_r
  let O : Fin m → Set Y := fun i => ⋃ z ∈ C i, Metric.ball z r
  refine ⟨O, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isOpen_biUnion fun z _ => Metric.isOpen_ball
  · intro i z hz
    exact Set.mem_biUnion hz (Metric.mem_ball_self hr_pos)
  · intro i j hij
    change Disjoint (O i) (O j)
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases Set.mem_iUnion₂.mp hyi with ⟨a, ha, hya⟩
    rcases Set.mem_iUnion₂.mp hyj with ⟨b, hb, hyb⟩
    have hab_le : d ⟨(i, j), hij⟩ ≤ dist a b := hd_le ⟨(i, j), hij⟩ a ha b hb
    have htri : dist a b ≤ dist a y + dist y b := dist_triangle a y b
    have hya' : dist a y < r := by rw [dist_comm]; exact hya
    have hyb' : dist y b < r := hyb
    have h2r : 2 * r ≤ d ⟨(i, j), hij⟩ := hr_sep ⟨(i, j), hij⟩
    linarith
  · intro i
    have hle : Metric.diam (O i) ≤ 3 * ε / 4 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      intro y₁ hy₁ y₂ hy₂
      rcases Set.mem_iUnion₂.mp hy₁ with ⟨a, ha, hya⟩
      rcases Set.mem_iUnion₂.mp hy₂ with ⟨b, hb, hyb⟩
      have hbd : Bornology.IsBounded (C i) :=
        isCompact_univ.isBounded.subset (Set.subset_univ _)
      have hab : dist a b ≤ Metric.diam (C i) := Metric.dist_le_diam_of_mem hbd ha hb
      have htri : dist y₁ y₂ ≤ dist y₁ a + dist a b + dist b y₂ := by
        linarith [dist_triangle y₁ b y₂, dist_triangle y₁ a b]
      have hyb' : dist b y₂ < r := by rw [dist_comm]; exact hyb
      have hdi : Metric.diam (C i) < ε / 2 := hdiam i
      have hya' : dist y₁ a < r := hya
      linarith
    linarith

/-- For a continuous map `π : Y → X` from a compact space `Y` to a Hausdorff space `X`, any open
neighborhood `W` of the fibre `π ⁻¹' {x}` contains `π ⁻¹' V` for some open neighborhood `V` of
`x`. -/
private lemma exists_open_nbhd_preimage_subset {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace X] [T2Space X] {π : Y → X} (hπ : Continuous π) {x : X} {W : Set Y}
    (hW : IsOpen W) (hsub : π ⁻¹' {x} ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ π ⁻¹' V ⊆ W := by
  let V : Set X := (π '' Wᶜ)ᶜ
  have hclosed : IsClosed (π '' Wᶜ) := (hW.isClosed_compl.isCompact.image hπ).isClosed
  refine ⟨V, hclosed.isOpen_compl, ?_, ?_⟩
  · intro hx
    rcases hx with ⟨y, hyWc, hyx⟩
    exact hyWc (hsub hyx)
  · intro y hy
    by_contra hyW
    exact hy ⟨y, hyW, rfl⟩

/-- **Scale-uniform dynamical order bound (finite-horizon form):** If
`π : (Y, S) → (X, T)` is a continuous equivariant map between compact metric systems whose fibres
all have covering dimension zero, then for every `ε > 0` there exists `δ > 0` such that
`dynOrd S n ε ≤ dynOrd T n δ` for every `n : ℕ`. -/
theorem exists_scale_dynOrd_le_of_zeroDim_fibres {Y X : Type*}
    [MetricSpace Y] [CompactSpace Y] [MetricSpace X] [CompactSpace X]
    {S : Y → Y} {T : X → X} (hS : Continuous S) (hT : Continuous T)
    {π : Y → X} (hπ : Continuous π) (hconj : π ∘ S = T ∘ π)
    (hfib : ∀ x : X, HasCoverDimLE (π ⁻¹' {x}) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, dynOrd S n ε ≤ dynOrd T n δ := by
  classical
  rcases isEmpty_or_nonempty X with hE | hN
  · have : IsEmpty Y := ⟨fun y => hE.elim (π y)⟩
    have : Finite Y := inferInstance
    exact ⟨1, one_pos, fun n => by rw [dynOrd_eq_zero_of_finite S n hε]; exact Nat.zero_le _⟩
  have hsem : Function.Semiconj π S T := fun y => congrFun hconj y
  -- Step 1: For each x ∈ X, cover π⁻¹(x) by pairwise disjoint open sets O_{x,i} of diam < ε,
  -- and choose open V_x ∋ x with π⁻¹(V_x) ⊆ ⋃ i, O_{x,i}.
  have hlocal : ∀ x : X, ∃ (m : ℕ) (O : Fin m → Set Y) (V : Set X),
      (∀ i, IsOpen (O i)) ∧
      Pairwise (Function.onFun Disjoint O) ∧
      (∀ i, Metric.diam (O i) < ε) ∧
      IsOpen V ∧ x ∈ V ∧ π ⁻¹' V ⊆ ⋃ i, O i := by
    intro x
    have hFcompact : IsCompact (π ⁻¹' {x}) := (isClosed_singleton.preimage hπ).isCompact
    have hpart : IsZeroDimPartition (π ⁻¹' {x}) :=
      (hasCoverDimLE_zero_iff_partition hFcompact).mp (hfib x)
    obtain ⟨m, C, hCclosed, hCdisj, hCunion, hCdiam⟩ := hpart (ε / 2) (half_pos hε)
    obtain ⟨O, hOopen, hCO, hOdisj, hOdiam⟩ :=
      exists_disjoint_open_nbhds_of_closed_partition hε hCclosed hCdisj hCdiam
    have hWopen : IsOpen (⋃ i, O i) := isOpen_iUnion hOopen
    have hFsub : π ⁻¹' {x} ⊆ ⋃ i, O i := by
      rw [← hCunion]
      exact Set.iUnion_mono hCO
    obtain ⟨V, hVopen, hxV, hpreV⟩ := exists_open_nbhd_preimage_subset hπ hWopen hFsub
    exact ⟨m, O, V, hOopen, hOdisj, hOdiam, hVopen, hxV, hpreV⟩
  choose m O V hOopen hOdisj hOdiam hVopen hxV hpreV using hlocal
  -- Step 2: Lebesgue number δ > 0 for the open cover {V x | x ∈ X} of compact X.
  have hVcover : (Set.univ : Set X) ⊆ ⋃ x : X, V x := fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hVopen hVcover
  have hdiam_sub_V : ∀ s : Set X, Metric.diam s < δ → ∃ c : X, s ⊆ V c := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨Classical.arbitrary X, Set.empty_subset _⟩
    · obtain ⟨c, hc⟩ := hleb x₀ (Set.mem_univ x₀)
      refine ⟨c, fun x hx => hc ?_⟩
      have hbd : Bornology.IsBounded s := isCompact_univ.isBounded.subset (Set.subset_univ _)
      exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hx hx₀) hs
  -- Step 3: Pull back any (n, δ)-admissible cover of (X, T) to an (n, ε)-admissible cover of (Y, S).
  refine ⟨δ, hδ, fun n => ?_⟩
  obtain ⟨U, hUcov, hUadm, hUord⟩ := exists_dynOrd_eq hT n hδ
  -- Choose for each u ∈ U and j : Fin n a centre c u j with T^[j] '' u ⊆ V (c u j).
  have hchoose_c : ∀ (u : Set X) (j : Fin n),
      ∃ c : X, u ∈ U → T^[j.val] '' u ⊆ V c := by
    intro u j
    by_cases hu : u ∈ U
    · obtain ⟨c, hc⟩ := hdiam_sub_V (T^[j.val] '' u) (hUadm u hu j.val j.isLt)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨Classical.arbitrary X, fun h => (hu h).elim⟩
  choose c hc using hchoose_c
  let W : (u : Set X) → ((j : Fin n) → Fin (m (c u j))) → Set Y :=
    fun u α => π ⁻¹' u ∩ ⋂ j : Fin n, (S^[j.val]) ⁻¹' O (c u j) (α j)
  let Utilde : Finset (Set Y) := U.biUnion fun u => Finset.univ.image (W u)
  have hW_disj : ∀ (u : Set X) (α β : (j : Fin n) → Fin (m (c u j))),
      α ≠ β → Disjoint (W u α) (W u β) := by
    intro u α β hne
    rw [Set.disjoint_left]
    intro y hyα hyβ
    have hj : ∃ j : Fin n, α j ≠ β j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hj with ⟨j, hjne⟩
    have h1 : S^[j.val] y ∈ O (c u j) (α j) := Set.mem_iInter.mp hyα.2 j
    have h2 : S^[j.val] y ∈ O (c u j) (β j) := Set.mem_iInter.mp hyβ.2 j
    exact Set.disjoint_left.mp (hOdisj (c u j) hjne) h1 h2
  have hcov : IsFiniteOpenCover Utilde := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨u, huU, ht'⟩
      rcases Finset.mem_image.mp ht' with ⟨α, _, rfl⟩
      refine ((hUcov.1 u huU).preimage hπ).inter ?_
      exact isOpen_iInter_of_finite fun j => (hOopen (c u j) (α j)).preimage (hS.iterate j.val)
    · ext y
      simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
      obtain ⟨u, huU, hyu⟩ := hUcov.exists_mem (π y)
      have hmemO : ∀ j : Fin n, ∃ i : Fin (m (c u j)), S^[j.val] y ∈ O (c u j) i := by
        intro j
        have hTj : π (S^[j.val] y) ∈ V (c u j) := by
          rw [hsem.iterate_right j.val y]
          exact hc u j huU ⟨π y, hyu, rfl⟩
        have hpre : S^[j.val] y ∈ ⋃ i, O (c u j) i := hpreV (c u j) hTj
        exact Set.mem_iUnion.mp hpre
      choose α hα using hmemO
      refine ⟨W u α, Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_image_of_mem _ (Finset.mem_univ α)⟩,
        hyu, Set.mem_iInter.mpr hα⟩
  have hadm : IsDynAdmissible S n ε Utilde := by
    intro t ht j hj
    rcases Finset.mem_biUnion.mp ht with ⟨u, _, ht'⟩
    rcases Finset.mem_image.mp ht' with ⟨α, _, rfl⟩
    have hsub : S^[j] '' W u α ⊆ O (c u ⟨j, hj⟩) (α ⟨j, hj⟩) := by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_iInter.mp hy.2 ⟨j, hj⟩
    have hbd : Bornology.IsBounded (O (c u ⟨j, hj⟩) (α ⟨j, hj⟩)) :=
      isCompact_univ.isBounded.subset (Set.subset_univ _)
    exact lt_of_le_of_lt (Metric.diam_mono hsub hbd) (hOdiam (c u ⟨j, hj⟩) (α ⟨j, hj⟩))
  have hord : coverOrd Utilde ≤ coverOrd U := by
    rw [coverOrd_le_iff]
    intro y
    rw [pointMult_eq_filter_card]
    have hsub :
        Utilde.filter (fun t => y ∈ t) ⊆
          (U.filter (fun u => π y ∈ u)).biUnion fun u =>
            (Finset.univ.image (W u)).filter (fun t => y ∈ t) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rcases Finset.mem_biUnion.mp ht.1 with ⟨u, huU, ht'⟩
      rcases Finset.mem_image.mp ht' with ⟨α, _, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, ht.2.1⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ α), ht.2⟩
    have hcard_each : ∀ u ∈ U.filter (fun u => π y ∈ u),
        ((Finset.univ.image (W u)).filter (fun t => y ∈ t)).card ≤ 1 := by
      intro u _
      refine Finset.card_le_one.mpr ?_
      intro t₁ ht₁ t₂ ht₂
      rw [Finset.mem_filter] at ht₁ ht₂
      rcases Finset.mem_image.mp ht₁.1 with ⟨α, _, rfl⟩
      rcases Finset.mem_image.mp ht₂.1 with ⟨β, _, rfl⟩
      by_contra hne
      have hαβ : α ≠ β := fun h => hne (by subst h; rfl)
      exact Set.disjoint_left.mp (hW_disj u α β hαβ) ht₁.2 ht₂.2
    calc
      (Utilde.filter (fun t => y ∈ t)).card
          ≤ ((U.filter (fun u => π y ∈ u)).biUnion fun u =>
              (Finset.univ.image (W u)).filter (fun t => y ∈ t)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ u ∈ U.filter (fun u => π y ∈ u),
            ((Finset.univ.image (W u)).filter (fun t => y ∈ t)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U.filter (fun u => π y ∈ u), 1 := Finset.sum_le_sum hcard_each
      _ = (U.filter (fun u => π y ∈ u)).card := by simp
      _ = Set.ncard {u : Set X | u ∈ U ∧ π y ∈ u} := (pointMult_eq_filter_card U (π y)).symm
      _ ≤ coverOrd U + 1 := pointMult_le_coverOrd_add_one U (π y)
  calc
    dynOrd S n ε ≤ coverOrd Utilde := dynOrd_le_coverOrd hcov hadm
    _ ≤ coverOrd U := hord
    _ = dynOrd T n δ := hUord

/-- **Zero-dimensional fibre monotonicity:** If `π : (Y, S) → (X, T)` is a continuous
equivariant map between compact metric systems whose fibres all satisfy `HasCoverDimLE · 0`, then
`mdim S ≤ mdim T`. -/
theorem mdim_le_of_zeroDim_fibres {Y X : Type*}
    [MetricSpace Y] [CompactSpace Y] [MetricSpace X] [CompactSpace X]
    {S : Y → Y} {T : X → X} (hS : Continuous S) (hT : Continuous T)
    {π : Y → X} (hπ : Continuous π) (hconj : π ∘ S = T ∘ π)
    (hfib : ∀ x : X, HasCoverDimLE (π ⁻¹' {x}) 0) :
    mdim S ≤ mdim T := by
  refine iSup₂_le fun ε hε => ?_
  obtain ⟨δ, hδ, hle⟩ := exists_scale_dynOrd_le_of_zeroDim_fibres hS hT hπ hconj hfib hε
  refine le_trans ?_ (mdimAt_le_mdim T hδ)
  refine iInf₂_mono fun n _ => ?_
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hle n)) _

/-- **Zero-dimensional fibre monotonicity (clopen-partition form):** Same bound when zero-dimensionality of
each fibre is supplied via finite pairwise-disjoint closed (hence relatively clopen) partitions of
arbitrarily small diameter. -/
theorem mdim_le_of_zeroDim_partition {Y X : Type*}
    [MetricSpace Y] [CompactSpace Y] [MetricSpace X] [CompactSpace X]
    {S : Y → Y} {T : X → X} (hS : Continuous S) (hT : Continuous T)
    {π : Y → X} (hπ : Continuous π) (hconj : π ∘ S = T ∘ π)
    (hfib : ∀ x : X, IsZeroDimPartition (π ⁻¹' {x})) :
    mdim S ≤ mdim T :=
  mdim_le_of_zeroDim_fibres hS hT hπ hconj fun x =>
    (hasCoverDimLE_zero_iff_partition (isClosed_singleton.preimage hπ).isCompact).mpr (hfib x)

/-- **Countable-to-one factor monotonicity:** Any continuous equivariant countable-to-one map
between compact metric systems satisfies `mdim S ≤ mdim T`. -/
theorem mdim_le_of_countable_to_one {Y X : Type*}
    [MetricSpace Y] [CompactSpace Y] [MetricSpace X] [CompactSpace X]
    {S : Y → Y} {T : X → X} (hS : Continuous S) (hT : Continuous T)
    {π : Y → X} (hπ : Continuous π) (hconj : π ∘ S = T ∘ π)
    (hcnt : ∀ x : X, (π ⁻¹' {x}).Countable) :
    mdim S ≤ mdim T :=
  mdim_le_of_zeroDim_fibres hS hT hπ hconj fun x =>
    hasCoverDimLE_zero_of_countable_closed (isClosed_singleton.preimage hπ) (hcnt x)

/-- **Finite-to-one factor monotonicity:** Any continuous equivariant finite-to-one map between
compact metric systems satisfies `mdim S ≤ mdim T`. -/
theorem mdim_le_of_finite_to_one {Y X : Type*}
    [MetricSpace Y] [CompactSpace Y] [MetricSpace X] [CompactSpace X]
    {S : Y → Y} {T : X → X} (hS : Continuous S) (hT : Continuous T)
    {π : Y → X} (hπ : Continuous π) (hconj : π ∘ S = T ∘ π)
    (hfin : ∀ x : X, (π ⁻¹' {x}).Finite) :
    mdim S ≤ mdim T :=
  mdim_le_of_countable_to_one hS hT hπ hconj fun x => (hfin x).countable

/-! ### 3. Covering dimension of the `m`-dimensional unit cube -/

/-- **Cube covering dimension:** For every `m : ℕ`, the `m`-dimensional unit cube
`Fin m → unitInterval` (with the standard product/supremum metric) has covering dimension at most
`m`.

Proof: scale `[0, 1]^m` by a sufficiently large integer `N` with `2 / N < δ` and take the lattice
open-star sets `U v = {x | ∀ i, |N x_i - v_i| < 1 ∧ ∀ i j, (N x_i - v_i) - (N x_j - v_j) < 1}`
for `v : Fin m → Fin (N + 1)`. Every point belongs to `U ⌊N x⌋`, each `U v` has diameter at most
`2 / N < δ`, and for any fixed `x` the upper-coordinate sets `{i | v_i = ⌊N x_i⌋ + 1}` of vertices
`v` with `x ∈ U v` are totally ordered by inclusion, forcing at most `m + 1` vertices to cover `x`.
-/
theorem hasCoverDimLE_unitInterval_cube (m : ℕ) :
    HasCoverDimLE (Fin m → unitInterval) m := by
  classical
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2N : (2 : ℝ) / (N : ℝ) < δ := by
    have hgt : 2 / δ < (N : ℝ) := by
      have : (N₀ : ℝ) < (N : ℝ) := by
        dsimp [N]
        push_cast
        linarith
      linarith
    exact (div_lt_iff₀ hN_pos).mpr (by have := (div_lt_iff₀ hδ).mp hgt; linarith)
  let star : (Fin m → Fin (N + 1)) → Set (Fin m → unitInterval) := fun v =>
    {x | (∀ i : Fin m, |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| < 1) ∧
         (∀ i j : Fin m,
           ((N : ℝ) * (x i : ℝ) - (v i : ℝ)) - ((N : ℝ) * (x j : ℝ) - (v j : ℝ)) < 1)}
  let U : Finset (Set (Fin m → unitInterval)) := Finset.univ.image star
  refine ⟨U, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Openness of every star set
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨v, _, rfl⟩
    have hcoord : ∀ i : Fin m, Continuous (fun x : Fin m → unitInterval =>
        (N : ℝ) * (x i : ℝ) - (v i : ℝ)) := fun i =>
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
    have h1 : IsOpen {x : Fin m → unitInterval | ∀ i : Fin m,
        |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| < 1} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_abs.comp (hcoord i)) continuous_const
    have h2 : IsOpen {x : Fin m → unitInterval | ∀ i j : Fin m,
        ((N : ℝ) * (x i : ℝ) - (v i : ℝ)) - ((N : ℝ) * (x j : ℝ) - (v j : ℝ)) < 1} := by
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => ?_
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt ((hcoord i).sub (hcoord j)) continuous_const
    exact h1.inter h2
  · -- Covering of the cube: x ∈ star (fun i => ⌊N * x i⌋₊)
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    have hltN : ∀ i : Fin m, ⌊(N : ℝ) * (x i : ℝ)⌋₊ < N + 1 := by
      intro i
      have hle : (N : ℝ) * (x i : ℝ) ≤ (N : ℝ) := by
        have hx1 : (x i : ℝ) ≤ 1 := (x i).2.2
        nlinarith
      have hfl : ⌊(N : ℝ) * (x i : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le hle
      omega
    let v : Fin m → Fin (N + 1) := fun i => ⟨⌊(N : ℝ) * (x i : ℝ)⌋₊, hltN i⟩
    have hdiff_bounds : ∀ i : Fin m,
        0 ≤ (N : ℝ) * (x i : ℝ) - (v i : ℝ) ∧ (N : ℝ) * (x i : ℝ) - (v i : ℝ) < 1 := by
      intro i
      have hnn : 0 ≤ (N : ℝ) * (x i : ℝ) := mul_nonneg (le_of_lt hN_pos) (x i).2.1
      have hge : (⌊(N : ℝ) * (x i : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) * (x i : ℝ) := Nat.floor_le hnn
      have hlt : (N : ℝ) * (x i : ℝ) < (⌊(N : ℝ) * (x i : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      change 0 ≤ (N : ℝ) * (x i : ℝ) - (⌊(N : ℝ) * (x i : ℝ)⌋₊ : ℝ) ∧
        (N : ℝ) * (x i : ℝ) - (⌊(N : ℝ) * (x i : ℝ)⌋₊ : ℝ) < 1
      constructor <;> linarith
    refine ⟨star v, Finset.mem_image_of_mem star (Finset.mem_univ v), ?_, ?_⟩
    · intro i
      rw [abs_of_nonneg (hdiff_bounds i).1]
      exact (hdiff_bounds i).2
    · intro i j
      linarith [(hdiff_bounds i).2, (hdiff_bounds j).1]
  · -- Diameter bound: diam (star v) ≤ 2 / N < δ
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨v, _, rfl⟩
    have hle : Metric.diam (star v) ≤ (2 : ℝ) / (N : ℝ) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      intro x hx y hy
      rw [dist_pi_le_iff (by positivity)]
      intro i
      have hxi : |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| < 1 := hx.1 i
      have hyi : |(N : ℝ) * (y i : ℝ) - (v i : ℝ)| < 1 := hy.1 i
      have hsub : |(N : ℝ) * ((x i : ℝ) - (y i : ℝ))| < 2 := by
        have heq : (N : ℝ) * ((x i : ℝ) - (y i : ℝ)) =
            ((N : ℝ) * (x i : ℝ) - (v i : ℝ)) - ((N : ℝ) * (y i : ℝ) - (v i : ℝ)) := by ring
        rw [heq]
        calc
          |((N : ℝ) * (x i : ℝ) - (v i : ℝ)) - ((N : ℝ) * (y i : ℝ) - (v i : ℝ))|
              ≤ |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| + |(N : ℝ) * (y i : ℝ) - (v i : ℝ)| :=
                abs_sub _ _
          _ < 1 + 1 := add_lt_add hxi hyi
          _ = 2 := by norm_num
      rw [abs_mul, abs_of_pos hN_pos] at hsub
      change |(x i : ℝ) - (y i : ℝ)| ≤ (2 : ℝ) / (N : ℝ)
      exact (le_div_iff₀' hN_pos).mpr (le_of_lt hsub)
    exact lt_of_le_of_lt hle h2N
  · -- Order bound: at most m + 1 stars contain any given point x
    rw [coverOrd_le_iff]
    intro x
    rw [pointMult_eq_filter_card]
    let Sx : Finset (Fin m → Fin (N + 1)) := Finset.univ.filter (fun v => x ∈ star v)
    have hsub_img : U.filter (fun s => x ∈ s) ⊆ Sx.image star := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_image.mp hs.1 with ⟨v, _, rfl⟩
      exact Finset.mem_image_of_mem star (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs.2⟩)
    let k : Fin m → ℕ := fun i => ⌊(N : ℝ) * (x i : ℝ)⌋₊
    let f : Fin m → ℝ := fun i => (N : ℝ) * (x i : ℝ) - (k i : ℝ)
    have hf_nn : ∀ i : Fin m, 0 ≤ f i := fun i => by
      dsimp [f, k]
      linarith [Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (x i).2.1)]
    have hf_lt : ∀ i : Fin m, f i < 1 := fun i => by
      dsimp [f, k]
      linarith [Nat.lt_floor_add_one ((N : ℝ) * (x i : ℝ))]
    have hv_cases : ∀ v ∈ Sx, ∀ i : Fin m, (v i : ℕ) = k i ∨ (v i : ℕ) = k i + 1 := by
      intro v hv i
      have hmem : x ∈ star v := (Finset.mem_filter.mp hv).2
      have habs : |(N : ℝ) * (x i : ℝ) - (v i : ℝ)| < 1 := hmem.1 i
      rw [abs_lt] at habs
      have hval : (N : ℝ) * (x i : ℝ) = f i + (k i : ℝ) := by dsimp [f]; ring
      have hlow : (k i : ℝ) < (v i : ℝ) + 1 := by linarith [hf_nn i]
      have hhigh : (v i : ℝ) < (k i : ℝ) + 2 := by linarith [hf_lt i]
      have hlow_nat : k i ≤ (v i : ℕ) := by
        have : k i < (v i : ℕ) + 1 := by exact_mod_cast hlow
        omega
      have hhigh_nat : (v i : ℕ) < k i + 2 := by exact_mod_cast hhigh
      omega
    let A : (Fin m → Fin (N + 1)) → Finset (Fin m) :=
      fun v => Finset.univ.filter (fun i => (v i : ℕ) = k i + 1)
    have hupper : ∀ v ∈ Sx, ∀ i j : Fin m, i ∉ A v → j ∈ A v → f i < f j := by
      intro v hv i j hi hj
      have hmem : x ∈ star v := (Finset.mem_filter.mp hv).2
      have hvj : (v j : ℕ) = k j + 1 := (Finset.mem_filter.mp hj).2
      have hvi_ne : (v i : ℕ) ≠ k i + 1 := by
        intro h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hvi : (v i : ℕ) = k i := by
        rcases hv_cases v hv i with h | h
        · exact h
        · exact (hvi_ne h).elim
      have hdiff := hmem.2 i j
      have hdi : (N : ℝ) * (x i : ℝ) - (v i : ℝ) = f i := by
        dsimp [f]
        rw [show (v i : ℝ) = ((v i : ℕ) : ℝ) from rfl, hvi]
      have hdj : (N : ℝ) * (x j : ℝ) - (v j : ℝ) = f j - 1 := by
        dsimp [f]
        rw [show (v j : ℝ) = ((v j : ℕ) : ℝ) from rfl, hvj]
        push_cast
        ring
      rw [hdi, hdj] at hdiff
      linarith
    have hchain : ∀ v₁ ∈ Sx, ∀ v₂ ∈ Sx, A v₁ ⊆ A v₂ ∨ A v₂ ⊆ A v₁ := by
      intro v₁ hv₁ v₂ hv₂
      by_contra hnot
      push Not at hnot
      obtain ⟨i, hi₁, hi₂⟩ := Finset.not_subset.mp hnot.1
      obtain ⟨j, hj₂, hj₁⟩ := Finset.not_subset.mp hnot.2
      have h1 : f j < f i := hupper v₁ hv₁ j i hj₁ hi₁
      have h2 : f i < f j := hupper v₂ hv₂ i j hi₂ hj₂
      linarith
    have hinj : Set.InjOn (fun v => (A v).card) (Sx : Set (Fin m → Fin (N + 1))) := by
      intro v₁ hv₁ v₂ hv₂ hcard
      have hv₁' : v₁ ∈ Sx := hv₁
      have hv₂' : v₂ ∈ Sx := hv₂
      have hAeq : A v₁ = A v₂ := by
        rcases hchain v₁ hv₁' v₂ hv₂' with hsub | hsub
        · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
        · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
      funext i
      apply Fin.ext
      have hiff : (v₁ i : ℕ) = k i + 1 ↔ (v₂ i : ℕ) = k i + 1 := by
        have := Finset.ext_iff.mp hAeq i
        simpa [A] using this
      rcases hv_cases v₁ hv₁' i with h1 | h1 <;> rcases hv_cases v₂ hv₂' i with h2 | h2
      · omega
      · have := hiff.mpr h2; omega
      · have := hiff.mp h1; omega
      · omega
    have hmaps : Set.MapsTo (fun v => (A v).card) (Sx : Set (Fin m → Fin (N + 1)))
        (Finset.range (m + 1) : Set ℕ) := by
      intro v _
      rw [Finset.mem_coe, Finset.mem_range]
      have hle : (A v).card ≤ m := by
        calc
          (A v).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = m := by simp
      change (A v).card < m + 1
      omega
    calc
      (U.filter (fun s => x ∈ s)).card
          ≤ (Sx.image star).card := Finset.card_le_card hsub_img
      _ ≤ Sx.card := Finset.card_image_le
      _ ≤ (Finset.range (m + 1)).card := Finset.card_le_card_of_injOn (fun v => (A v).card) hmaps hinj
      _ = m + 1 := Finset.card_range (m + 1)

/-! ### 4. The `d`-channel cube shift -/

/-- The `d`-channel two-sided cube shift space `([0, 1]^d)^ℤ`, carrying the product topology and
the compatible countable-product metric `PiCountable.metricSpace`. -/
@[ext]
structure CubeShift (d : ℕ) : Type where
  /-- The `ℤ`-indexed sequence of `d`-channel cube coordinates. -/
  val : ℤ → (Fin d → unitInterval)

namespace CubeShift

/-- Equivalence between `CubeShift d` and the raw product `ℤ → Fin d → unitInterval`. -/
def equivPi (d : ℕ) : CubeShift d ≃ (ℤ → Fin d → unitInterval) where
  toFun := CubeShift.val
  invFun := CubeShift.mk
  left_inv _ := rfl
  right_inv _ := rfl

lemma val_injective (d : ℕ) : Function.Injective (CubeShift.val (d := d)) :=
  (equivPi d).injective

end CubeShift

instance (d : ℕ) : MetricSpace (CubeShift d) :=
  MetricSpace.induced CubeShift.val (CubeShift.val_injective d)
    (PiCountable.metricSpace (ι := ℤ) (F := fun _ => Fin d → unitInterval))

/-- Homeomorphism between `CubeShift d` and `ℤ → Fin d → unitInterval` with the product topology. -/
def CubeShift.homeomorphPi (d : ℕ) : CubeShift d ≃ₜ (ℤ → Fin d → unitInterval) :=
  (CubeShift.equivPi d).toHomeomorphOfIsInducing ⟨rfl⟩

instance (d : ℕ) : CompactSpace (CubeShift d) :=
  (CubeShift.homeomorphPi d).symm.compactSpace

/-- Continuity of a map into `CubeShift d` is equivalent to continuity of all its time-channel
coordinates. -/
theorem CubeShift.continuous_iff {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : X → CubeShift d} :
    Continuous f ↔ ∀ (k : ℤ) (c : Fin d), Continuous (fun x => (f x).val k c) := by
  rw [(CubeShift.homeomorphPi d).isInducing.continuous_iff]
  change Continuous (fun x : X => (f x).val) ↔ _
  rw [continuous_pi_iff]
  constructor
  · intro h k c
    exact (continuous_apply c).comp (h k)
  · intro h k
    exact continuous_pi (h k)

theorem CubeShift.continuous_eval (d : ℕ) (k : ℤ) (c : Fin d) :
    Continuous (fun x : CubeShift d => x.val k c) :=
  (CubeShift.continuous_iff.mp continuous_id) k c

/-- The left shift on `CubeShift d`: `(cubeShift d x).val k = x.val (k + 1)`. -/
def cubeShift (d : ℕ) (x : CubeShift d) : CubeShift d :=
  ⟨fun k => x.val (k + 1)⟩

/-- The left shift on `CubeShift d` is a homeomorphism. -/
def cubeShiftHomeomorph (d : ℕ) : CubeShift d ≃ₜ CubeShift d where
  toFun := cubeShift d
  invFun x := ⟨fun k => x.val (k - 1)⟩
  left_inv x := by
    ext k c
    simp [cubeShift]
  right_inv x := by
    ext k c
    simp [cubeShift]
  continuous_toFun := by
    rw [CubeShift.continuous_iff]
    intro k c
    exact CubeShift.continuous_eval d (k + 1) c
  continuous_invFun := by
    rw [CubeShift.continuous_iff]
    intro k c
    exact CubeShift.continuous_eval d (k - 1) c

theorem continuous_cubeShift (d : ℕ) : Continuous (cubeShift d) :=
  (cubeShiftHomeomorph d).continuous

theorem cubeShift_iterate (d : ℕ) (j : ℕ) (x : CubeShift d) (k : ℤ) :
    ((cubeShift d)^[j] x).val k = x.val (k + j) := by
  induction j generalizing x k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [cubeShift, add_assoc]

/-- If `x : ℝ≥0∞` satisfies `x ≤ d + C / n` for all `n ≥ 1`, then `x ≤ d`. -/
private lemma ennreal_le_of_forall_le_add_div {x : ℝ≥0∞} {d C : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → x ≤ (d : ℝ≥0∞) + (C : ℝ≥0∞) / (n : ℝ≥0∞)) :
    x ≤ (d : ℝ≥0∞) := by
  by_contra hgt
  push Not at hgt
  have hx_ne_top : x ≠ ⊤ := by
    have h1 := h 1 le_rfl
    simp only [Nat.cast_one, div_one] at h1
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top d, ENNReal.natCast_ne_top C⟩) h1
  have hreal_lt : (d : ℝ) < x.toReal := by
    have := (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top d) hx_ne_top).mpr hgt
    simpa only [ENNReal.toReal_natCast] using this
  let η : ℝ := x.toReal - (d : ℝ)
  have hη : 0 < η := sub_pos.mpr hreal_lt
  obtain ⟨k, hk⟩ := exists_nat_gt ((C : ℝ) / η)
  have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hle : x ≤ (d : ℝ≥0∞) + (C : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) := h (k + 1) hn1
  have hrhs_ne_top : (d : ℝ≥0∞) + (C : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.natCast_ne_top d, ENNReal.div_ne_top (ENNReal.natCast_ne_top C) (by positivity)⟩
  have hmono := ENNReal.toReal_mono hrhs_ne_top hle
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top d)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top C) (by positivity)),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hmono
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hη_le : η ≤ (C : ℝ) / ((k + 1 : ℕ) : ℝ) := by dsimp [η]; linarith
  have hmul : η * ((k + 1 : ℕ) : ℝ) ≤ (C : ℝ) := (le_div_iff₀ hk_pos).mp hη_le
  have hlt_k1 : (C : ℝ) / η < ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hgt_mul : (C : ℝ) < η * ((k + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hη).mp hlt_k1
    linarith
  linarith

/-- **Finite-horizon dynamical order bound on the cube shift:** For every `d : ℕ` and `δ > 0`,
there exists a window radius `R : ℕ` such that `dynOrd (cubeShift d) n δ ≤ (n + 2 * R) * d` for
all `n : ℕ`. -/
theorem exists_radius_dynOrd_cubeShift_le (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ n : ℕ, dynOrd (cubeShift d) n δ ≤ (n + 2 * R) * d := by
  classical
  -- Step 1: Choose R so the tail of ∑ 2⁻¹ ^ encode k outside [-R, R] is < ENNReal.ofReal (δ / 4).
  let ε : ℝ≥0∞ := ENNReal.ofReal (δ / 2)
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mpr (half_pos hδ)
  have hε2_pos : 0 < ε / 2 := ENNReal.div_pos hε_pos.ne' (by norm_num)
  have htend := ENNReal.tendsto_tsum_compl_atTop_zero
    (tsum_geometric_encode_lt_top (ι := ℤ) ENNReal.one_half_lt_one).ne
  have hev := (tendsto_order.mp htend).2 (ε / 2) hε2_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  let R : ℕ := K₀.sup Int.natAbs
  let BR : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hK₀_sub : K₀ ⊆ BR := by
    intro k hk
    rw [Finset.mem_Icc]
    have habs : k.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hk
    have habsZ : (k.natAbs : ℤ) ≤ (R : ℤ) := Int.ofNat_le.mpr habs
    have h1 : -(k.natAbs : ℤ) ≤ k := neg_le.mp (by omega)
    have h2 : k ≤ (k.natAbs : ℤ) := by omega
    omega
  have htail : (∑' k : ↥(BR : Set ℤ)ᶜ, (2⁻¹ : ℝ≥0∞) ^ Encodable.encode (k : ℤ)) < ε / 2 :=
    hK₀ BR hK₀_sub
  -- Step 2: Choose coordinate tolerance η > 0 so that BR.card * η ≤ δ / 4.
  have hBR_card_pos : (0 : ℝ) < (BR.card : ℝ) := by
    have hmem : (0 : ℤ) ∈ BR := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, hmem⟩)
  let η : ℝ := δ / (4 * (BR.card : ℝ))
  have hη_pos : 0 < η := by positivity
  -- Step 3: For any n, pull back an η-fine cover of [0, 1]^((n + 2*R) * d) of order ≤ (n + 2*R)*d.
  refine ⟨R, fun n => ?_⟩
  obtain ⟨V, hVcov, hVdiam, hVord⟩ := hasCoverDimLE_unitInterval_cube ((n + 2 * R) * d) η hη_pos
  let proj : CubeShift d → (Fin ((n + 2 * R) * d) → unitInterval) :=
    fun x idx =>
      let p := finProdFinEquiv.symm idx
      x.val ((p.1.val : ℤ) - (R : ℤ)) p.2
  have hproj_cont : Continuous proj := by
    refine continuous_pi fun idx => ?_
    let p := finProdFinEquiv.symm idx
    exact CubeShift.continuous_eval d ((p.1.val : ℤ) - (R : ℤ)) p.2
  let U : Finset (Set (CubeShift d)) := V.image fun s => proj ⁻¹' s
  have hUcov : IsFiniteOpenCover U := isFiniteOpenCover_preimage hproj_cont hVcov
  have hUadm : IsDynAdmissible (cubeShift d) n δ U := by
    intro t ht j hj
    rcases Finset.mem_image.mp ht with ⟨s, hsV, rfl⟩
    have hdiam_le : Metric.diam ((cubeShift d)^[j] '' (proj ⁻¹' s)) ≤ δ / 2 := by
      refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hδ)) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      -- Bound edist ((cubeShift d)^[j] x) ((cubeShift d)^[j] y) ≤ ε = ENNReal.ofReal (δ / 2).
      have hcoord : ∀ k ∈ BR,
          dist (((cubeShift d)^[j] x).val k) (((cubeShift d)^[j] y).val k) ≤ η := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [dist_pi_le_iff (le_of_lt hη_pos)]
        intro c
        rw [cubeShift_iterate, cubeShift_iterate]
        have ht_lt : (k + j + R).toNat < n + 2 * R := by omega
        have ht_eq : (((k + j + R).toNat : ℤ) - (R : ℤ)) = k + j := by omega
        let idx : Fin ((n + 2 * R) * d) := finProdFinEquiv (⟨(k + j + R).toNat, ht_lt⟩, c)
        have hpx : proj x idx = x.val (k + j) c := by
          dsimp only [proj, idx]
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [ht_eq]
        have hpy : proj y idx = y.val (k + j) c := by
          dsimp only [proj, idx]
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [ht_eq]
        rw [← hpx, ← hpy]
        have hbd_s : Bornology.IsBounded s :=
          isCompact_univ.isBounded.subset (Set.subset_univ _)
        calc
          dist (proj x idx) (proj y idx) ≤ dist (proj x) (proj y) := dist_le_pi_dist (proj x) (proj y) idx
          _ ≤ Metric.diam s := Metric.dist_le_diam_of_mem hbd_s hx hy
          _ ≤ η := le_of_lt (hVdiam s hsV)
      have hedist_le : edist ((cubeShift d)^[j] x) ((cubeShift d)^[j] y) ≤ ε := by
        have hsplit :
            edist ((cubeShift d)^[j] x) ((cubeShift d)^[j] y) =
              (∑ k ∈ BR, min ((2⁻¹ : ℝ≥0∞) ^ Encodable.encode k)
                  (edist (((cubeShift d)^[j] x).val k) (((cubeShift d)^[j] y).val k))) +
              (∑' k : ↥(BR : Set ℤ)ᶜ, min ((2⁻¹ : ℝ≥0∞) ^ Encodable.encode (k : ℤ))
                  (edist (((cubeShift d)^[j] x).val (k : ℤ)) (((cubeShift d)^[j] y).val (k : ℤ)))) := by
          change (∑' k : ℤ, min ((2⁻¹ : ℝ≥0∞) ^ Encodable.encode k)
              (edist (((cubeShift d)^[j] x).val k) (((cubeShift d)^[j] y).val k))) = _
          exact (sum_add_tsum_compl BR _).symm
        rw [hsplit]
        have hsum_le :
            (∑ k ∈ BR, min ((2⁻¹ : ℝ≥0∞) ^ Encodable.encode k)
                (edist (((cubeShift d)^[j] x).val k) (((cubeShift d)^[j] y).val k))) ≤ ε / 2 := by
          calc
            (∑ k ∈ BR, min ((2⁻¹ : ℝ≥0∞) ^ Encodable.encode k)
                (edist (((cubeShift d)^[j] x).val k) (((cubeShift d)^[j] y).val k)))
                ≤ ∑ k ∈ BR, edist (((cubeShift d)^[j] x).val k) (((cubeShift d)^[j] y).val k) := by
                  gcongr
                  exact min_le_right _ _
            _ ≤ ∑ _k ∈ BR, ENNReal.ofReal η := by
                  gcongr with k hk
                  rw [edist_dist]
                  exact ENNReal.ofReal_le_ofReal (hcoord k hk)
            _ = (BR.card : ℝ≥0∞) * ENNReal.ofReal η := by simp
            _ = ENNReal.ofReal ((BR.card : ℝ) * η) := by
                  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ = ENNReal.ofReal (δ / 4) := by
                  congr 1
                  dsimp [η]
                  field_simp
            _ = ε / 2 := by
                  dsimp [ε]
                  rw [show δ / 4 = (δ / 2) / 2 by ring,
                    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
                  simp
        have htail_le :
            (∑' k : ↥(BR : Set ℤ)ᶜ, min ((2⁻¹ : ℝ≥0∞) ^ Encodable.encode (k : ℤ))
                (edist (((cubeShift d)^[j] x).val (k : ℤ)) (((cubeShift d)^[j] y).val (k : ℤ)))) ≤ ε / 2 := by
          calc
            (∑' k : ↥(BR : Set ℤ)ᶜ, min ((2⁻¹ : ℝ≥0∞) ^ Encodable.encode (k : ℤ))
                (edist (((cubeShift d)^[j] x).val (k : ℤ)) (((cubeShift d)^[j] y).val (k : ℤ))))
                ≤ ∑' k : ↥(BR : Set ℤ)ᶜ, (2⁻¹ : ℝ≥0∞) ^ Encodable.encode (k : ℤ) := by
                  gcongr
                  exact min_le_left _ _
            _ ≤ ε / 2 := le_of_lt htail
        calc
          _ ≤ ε / 2 + ε / 2 := add_le_add hsum_le htail_le
          _ = ε := ENNReal.add_halves ε
      rw [← ENNReal.ofReal_le_ofReal_iff (le_of_lt (half_pos hδ)), ← edist_dist]
      exact hedist_le
    linarith
  calc
    dynOrd (cubeShift d) n δ ≤ coverOrd U := dynOrd_le_coverOrd hUcov hUadm
    _ ≤ coverOrd V := coverOrd_preimage_le proj V
    _ ≤ (n + 2 * R) * d := hVord

/-- **Cube shift upper bound:** The mean topological dimension of the `d`-channel cube shift is at
most `d`. -/
theorem mdim_cubeShift_le (d : ℕ) :
    mdim (cubeShift d) ≤ (d : ℝ≥0∞) := by
  refine iSup₂_le fun δ hδ => ?_
  obtain ⟨R, hR⟩ := exists_radius_dynOrd_cubeShift_le d hδ
  refine ennreal_le_of_forall_le_add_div (C := 2 * R * d) fun n hn => ?_
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((n + 2 * R) * d : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) =
      (d : ℝ≥0∞) + ((2 * R * d : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) := by
    have hnat : (n + 2 * R) * d = d * n + 2 * R * d := by ring
    rw [hnat, Nat.cast_add, Nat.cast_mul, ENNReal.add_div,
      ENNReal.mul_div_cancel_right hn_ne (ENNReal.natCast_ne_top n)]
  calc
    mdimAt (cubeShift d) δ ≤ (dynOrd (cubeShift d) n δ : ℝ≥0∞) / (n : ℝ≥0∞) :=
      mdimAt_le_div (cubeShift d) δ hn
    _ ≤ (((n + 2 * R) * d : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) :=
      ENNReal.div_le_div_right (Nat.cast_le.mpr (hR n)) _
    _ = (d : ℝ≥0∞) + ((2 * R * d : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) := hcast

/-! ### 5. Deliverable: channel obstruction for countable-to-one cube-shift records -/

/-- If a compact metric dynamical system `(X, T)` has a continuous equivariant countable-to-one
map into the `d`-channel cube shift, then `mdim T ≤ d`. -/
theorem mdim_le_of_countable_to_one_cubeShift {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : ℕ}
    {π : X → CubeShift d} (hπ : Continuous π) (hconj : π ∘ T = cubeShift d ∘ π)
    (hcnt : ∀ z : CubeShift d, (π ⁻¹' {z}).Countable) :
    mdim T ≤ (d : ℝ≥0∞) :=
  (mdim_le_of_countable_to_one hT (continuous_cubeShift d) hπ hconj hcnt).trans
    (mdim_cubeShift_le d)

/-- If a compact metric dynamical system `(X, T)` has a continuous equivariant finite-to-one map
into the `d`-channel cube shift, then `mdim T ≤ d`. -/
theorem mdim_le_of_finite_to_one_cubeShift {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : ℕ}
    {π : X → CubeShift d} (hπ : Continuous π) (hconj : π ∘ T = cubeShift d ∘ π)
    (hfin : ∀ z : CubeShift d, (π ⁻¹' {z}).Finite) :
    mdim T ≤ (d : ℝ≥0∞) :=
  mdim_le_of_countable_to_one_cubeShift hT hπ hconj fun z => (hfin z).countable

/-- **Channel obstruction (countable-to-one):** If `d < mdim T`, then `(X, T)` has no
continuous equivariant countable-to-one map into the `d`-channel cube shift. -/
theorem not_exists_countable_to_one_cubeShift {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : ℕ} (hgt : (d : ℝ≥0∞) < mdim T) :
    ¬ ∃ π : X → CubeShift d, Continuous π ∧ π ∘ T = cubeShift d ∘ π ∧
        ∀ z : CubeShift d, (π ⁻¹' {z}).Countable := by
  rintro ⟨π, hπ, hconj, hcnt⟩
  exact not_le_of_gt hgt (mdim_le_of_countable_to_one_cubeShift hT hπ hconj hcnt)

/-- **Channel obstruction (finite-to-one):** If `d < mdim T`, then `(X, T)` has no continuous
equivariant finite-to-one map into the `d`-channel cube shift. -/
theorem not_exists_finite_to_one_cubeShift {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : ℕ} (hgt : (d : ℝ≥0∞) < mdim T) :
    ¬ ∃ π : X → CubeShift d, Continuous π ∧ π ∘ T = cubeShift d ∘ π ∧
        ∀ z : CubeShift d, (π ⁻¹' {z}).Finite := by
  rintro ⟨π, hπ, hconj, hfin⟩
  exact not_le_of_gt hgt (mdim_le_of_finite_to_one_cubeShift hT hπ hconj hfin)

/-- The two-sided `d`-channel orbit record of a homeomorphism `T : X ≃ₜ X` along an observable
`g : X → Fin d → unitInterval`. -/
def orbitRecord {X : Type*} [TopologicalSpace X] {d : ℕ}
    (T : X ≃ₜ X) (g : X → Fin d → unitInterval) : X → CubeShift d :=
  fun x => ⟨fun k => g ((T ^ k) x)⟩

theorem continuous_orbitRecord {X : Type*} [TopologicalSpace X] {d : ℕ}
    (T : X ≃ₜ X) {g : X → Fin d → unitInterval} (hg : Continuous g) :
    Continuous (orbitRecord T g) := by
  rw [CubeShift.continuous_iff]
  intro k c
  exact (continuous_apply c).comp (hg.comp (T ^ k).continuous)

theorem orbitRecord_equivariant {X : Type*} [TopologicalSpace X] {d : ℕ}
    (T : X ≃ₜ X) (g : X → Fin d → unitInterval) :
    orbitRecord T g ∘ T = cubeShift d ∘ orbitRecord T g := by
  funext x
  apply CubeShift.ext
  funext k
  change g ((T ^ k) (T x)) = g ((T ^ (k + 1)) x)
  rw [zpow_add_one, Homeomorph.mul_apply]

/-- **Observable obstruction:** For a homeomorphism `T : X ≃ₜ X` of a compact metric space with
`d < mdim T`, no continuous `d`-channel observable `g : X → Fin d → unitInterval` yields a
countable-to-one two-sided orbit record. -/
theorem not_countable_to_one_orbitRecord {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {d : ℕ} (hgt : (d : ℝ≥0∞) < mdim (T : X → X))
    {g : X → Fin d → unitInterval} (hg : Continuous g) :
    ¬ ∀ z : CubeShift d, (orbitRecord T g ⁻¹' {z}).Countable := fun hcnt =>
  not_exists_countable_to_one_cubeShift T.continuous hgt
    ⟨orbitRecord T g, continuous_orbitRecord T hg, orbitRecord_equivariant T g, hcnt⟩

end

end Unification.MeanDimensionMaps
