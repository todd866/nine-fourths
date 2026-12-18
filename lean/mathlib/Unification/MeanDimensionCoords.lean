import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma
import Unification.MeanDimensionFamilies

/-!
# Finite orbit coordinates, low-dimensional suspension quotients, and image markers

Formalises Section 4 ("Finite coordinates and image markers") of
"Mean dimension and finite-to-one maps" (2026):

1. **Compact convex polytopes and covering dimension:** Defines compact convex polytopes of
   dimension at most `m` (`IsPolytopeOfDimLE m P`) and subsets contained in finite unions of such
   polytopes (`InFiniteUnionPolytopes m S`). Proves compactness, invariance under affine maps and
   products, the unit-cube bound, and `HasCoverDimLE P m` for every single polytope directly from
   `hasCoverDimLE_unitInterval_cube`. Isolates the classical countable closed sum theorem for
   covering dimension on compact metric spaces (1978, Theorem 1.5.3 / 3.1.8) in the single named
   hypothesis structure `CountableClosedSumDim`.
2. **Linear interpolation on the unit suspension:** Defines the continuous linear interpolation
   `linInterp T u : UnitSuspension T → (Fin D → ℝ)` (and scalar version `linInterpScalar T f`)
   satisfying `[x, r] ↦ (1 - r) • u x + r • u (T x)` for `r ∈ [0, 1]`.
3. **Finite-coordinate quotients (Lemma 4.1):** For continuous maps `u j : X → Fin (D j) → ℝ` and
   integer intervals `[a j, b j]` (`a j < b j`), constructs the compact metrizable glued quotient
   `CoordQuotient T u a b`, the continuous surjection `CoordQuotient.proj : UnitSuspension T →
   CoordQuotient T u a b`, and proves `HasCoverDimLE (CoordQuotient T u a b) (max (mE + 1) mEm)`
   (in particular `≤ m + 1` when the full-word image lies in a finite union of polytopes of
   dimension at most `m`) under `CountableClosedSumDim`.
4. **Finite coordinates and image markers (Proposition 4.2):** Given a nonempty compact metric
   system `(X, T)` with the marker property and a finite-coordinate observable `A` whose length-`t`
   orbit words lie in finite unions of polytopes of dimension at most `s * t + C₀` (`0 ≤ s < a < d`),
   constructs a constant `prop42Const s C₀ d` (depending only on `s, C₀, d`) and, for every `n ≥ 2`,
   an augmented observable `w` containing `A` as a coordinate block, with polytope dimension growth
   at most `a * t + prop42Const s C₀ d`, such that every `H₀ ∈ C(A(X), [0, 1]^d)` and `τ > 0`
   admits `G ∈ C(w(X), [0, 1]^d)` with `g = G ∘ w` within `τ` of `H₀ ∘ A` and `(g^ℤ(X), σ)`
   admitting a nonempty open `n`-marker.

## Classical hypothesis structure

- `CountableClosedSumDim`: the countable closed sum theorem for covering dimension on compact
  metric spaces (1978, Theorem 1.5.3 / 3.1.8), used in `InFiniteUnionPolytopes.hasCoverDimLE`,
  Lemma 4.1 (`CoordQuotient.hasCoverDimLE`), and Proposition 4.2
  (`exists_finite_coords_image_marker`).

## Definitions

- `CountableClosedSumDim`: classical countable closed sum theorem for `HasCoverDimLE`.
- `IsPolytopeOfDimLE m P`, `InFiniteUnionPolytopes m S`: compact convex polytopes and finite
  unions thereof in finite-dimensional coordinate spaces.
- `linInterp T u`, `linInterpScalar T f`: continuous linear interpolation on `UnitSuspension T`.
- `BlockIdx D a b`, `ShortBlockIdx D a b`, `fullWord T u a b`, `shortWord T u a b`, `dropLast`,
  `dropFirst`, `CoordQuotient T u a b`, `CoordQuotient.proj`: finite-coordinate words and
  glued suspension quotient (Lemma 4.1).
- `orbitImageShift T g`: the restricted shift homeomorphism on `Set.range (orbitRecord T g)`.
- `prop42Const s C₀ d`: explicit constant `C_*` depending only on `s, C₀, d`.

## Proved results

- `hasCoverDimLE_mono`, `hasCoverDimLE_of_homeomorph`, `hasCoverDimLE_subset`,
  `hasCoverDimLE_prod_Icc`: functorial and product properties of covering dimension.
- `IsPolytopeOfDimLE.isCompact`, `IsPolytopeOfDimLE.hasCoverDimLE`,
  `IsPolytopeOfDimLE.image_affine`, `isPolytopeOfDimLE_unitCube`,
  `InFiniteUnionPolytopes.image_affine`, `InFiniteUnionPolytopes.prod`,
  `InFiniteUnionPolytopes.hasCoverDimLE`: polytope geometry and covering dimension.
- `CoordQuotient.continuous_proj`, `CoordQuotient.proj_surjective`,
  `CoordQuotient.hasCoverDimLE`, `CoordQuotient.hasCoverDimLE_of_polytopes` (Lemma 4.1).
- `exists_finite_coords_image_marker` (Proposition 4.2).

**THESIS.** Finite orbit-coordinate words of linear polytope dimension growth induce
low-dimensional compact metrizable quotients of the unit suspension, allowing arbitrarily small
perturbations of a `d`-channel observable to create `n`-markers in the orbit image while adding
arbitrarily little linear dimension growth.
-/

namespace Unification.MeanDimensionCoords

open scoped ENNReal
open Unification.MeanDimension Unification.MeanDimensionMaps
open Unification.MeanDimensionFlow Unification.MeanDimensionFamilies

noncomputable section

/-! ### 1. Covering dimension helpers and the countable closed sum hypothesis -/

/-- **Classical hypothesis (countable closed sum theorem for covering dimension):**
If a compact metric space `Y` is a countable union of closed subsets `F n` (`n : ℕ`), each of
covering dimension at most `m` (`HasCoverDimLE (F n) m`), then `Y` has covering dimension at most
`m`. This is the classical countable closed sum theorem for covering dimension of compact
metrizable spaces (1978, Theorem 1.5.3 / 3.1.8). -/
structure CountableClosedSumDim.{u} : Prop where
  /-- A compact metric space covered by countably many closed sets of covering dimension `≤ m`
  has covering dimension `≤ m`. -/
  countable_closed_union :
    ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y] {m : ℕ} (F : ℕ → Set Y),
      (∀ n, IsClosed (F n)) →
      (⋃ n, F n) = Set.univ →
      (∀ n, HasCoverDimLE (F n) m) →
      HasCoverDimLE Y m

lemma hasCoverDimLE_mono {X : Type*} [MetricSpace X] {m n : ℕ} (hmn : m ≤ n)
    (h : HasCoverDimLE X m) : HasCoverDimLE X n := fun δ hδ => by
  obtain ⟨U, hcov, hdiam, hord⟩ := h δ hδ
  exact ⟨U, hcov, hdiam, hord.trans hmn⟩

lemma hasCoverDimLE_of_isEmpty {X : Type*} [MetricSpace X] [IsEmpty X] (m : ℕ) :
    HasCoverDimLE X m := fun _ _ => by
  refine ⟨∅, ⟨fun _ hs => (Finset.notMem_empty _ hs).elim, ?_⟩,
    fun _ hs => (Finset.notMem_empty _ hs).elim, ?_⟩
  · ext x; exact IsEmpty.elim ‹IsEmpty X› x
  · rw [coverOrd_le_iff]; intro x; exact IsEmpty.elim ‹IsEmpty X› x

lemma hasCoverDimLE_of_homeomorph {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (h : X ≃ₜ Y) {m : ℕ} (hY : HasCoverDimLE Y m) :
    HasCoverDimLE X m := by
  classical
  have huc : UniformContinuous h.symm :=
    CompactSpace.uniformContinuous_of_continuous h.symm.continuous
  intro δ hδ
  obtain ⟨η, hη, hη_mod⟩ := Metric.uniformContinuous_iff.mp huc (δ / 2) (half_pos hδ)
  obtain ⟨V, hVcov, hVdiam, hVord⟩ := hY η hη
  let U : Finset (Set X) := V.image fun s => h ⁻¹' s
  refine ⟨U, isFiniteOpenCover_preimage h.continuous hVcov, ?_, (coverOrd_preimage_le h V).trans hVord⟩
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨s, hsV, rfl⟩
  have hle : Metric.diam (h ⁻¹' s) ≤ δ / 2 := by
    refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hδ)) ?_
    intro x₁ hx₁ x₂ hx₂
    have hbd : Bornology.IsBounded s := isCompact_univ.isBounded.subset (Set.subset_univ _)
    have hdist : dist (h x₁) (h x₂) < η :=
      lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hx₁ hx₂) (hVdiam s hsV)
    have hback := hη_mod hdist
    simpa only [Homeomorph.symm_apply_apply] using le_of_lt hback
  linarith

lemma hasCoverDimLE_subset {X : Type*} [MetricSpace X] [CompactSpace X] {m : ℕ}
    (hX : HasCoverDimLE X m) (F : Set X) : HasCoverDimLE F m := by
  classical
  intro δ hδ
  obtain ⟨U, hUcov, hUdiam, hUord⟩ := hX δ hδ
  let V : Finset (Set F) := U.image fun s => ((↑) : F → X) ⁻¹' s
  refine ⟨V, isFiniteOpenCover_preimage continuous_subtype_val hUcov, ?_,
    (coverOrd_preimage_le ((↑) : F → X) U).trans hUord⟩
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨s, hsU, rfl⟩
  rw [← isometry_subtype_coe.diam_image]
  have hbd : Bornology.IsBounded s := isCompact_univ.isBounded.subset (Set.subset_univ _)
  exact lt_of_le_of_lt (Metric.diam_mono (Set.image_preimage_subset _ _) hbd) (hUdiam s hsU)

/-- Covering dimension of a compact real interval `[a, b]` is at most `1`. -/
lemma hasCoverDimLE_Icc {a b : ℝ} (hab : a ≤ b) : HasCoverDimLE (Set.Icc a b) 1 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have : Finite (Set.Icc a a) := by
      have hsub : Subsingleton (Set.Icc a a) := ⟨fun x y => Subtype.ext (by linarith [x.2.1, x.2.2, y.2.1, y.2.2])⟩
      exact Finite.of_subsingleton
    intro δ hδ
    have h0 : HasCoverDimLE (Set.Icc a a) 0 := hasCoverDimLE_zero_of_countable
    exact hasCoverDimLE_mono (Nat.zero_le 1) h0 δ hδ
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    let h : Set.Icc a b ≃ₜ (Fin 1 → unitInterval) :=
      { toFun := fun x _ => ⟨(x.1 - a) / (b - a),
          div_nonneg (sub_nonneg.mpr x.2.1) (le_of_lt hpos),
          (div_le_one hpos).mpr (sub_le_sub_right x.2.2 a)⟩
        invFun := fun y => ⟨a + (y 0 : ℝ) * (b - a),
          by nlinarith [(y 0).2.1], by nlinarith [(y 0).2.2]⟩
        left_inv := fun x => Subtype.ext (by dsimp; field_simp; ring)
        right_inv := fun y => funext fun i => Subtype.ext (by
          have hi : i = 0 := Fin.ext (by omega)
          subst hi
          dsimp
          field_simp
          ring)
        continuous_toFun := continuous_pi fun _ =>
          ((continuous_subtype_val.sub continuous_const).div_const _).subtype_mk _
        continuous_invFun :=
          (continuous_const.add ((continuous_subtype_val.comp (continuous_apply 0)).mul continuous_const)).subtype_mk _ }
    exact hasCoverDimLE_of_homeomorph h (hasCoverDimLE_unitInterval_cube 1)

/-- Product covering dimension bound with a compact interval `[a, b]`, proved directly via
`exists_pointwise_refinement_two`. -/
theorem hasCoverDimLE_prod_Icc {E : Type*} [MetricSpace E] [CompactSpace E] {m : ℕ}
    (hE : HasCoverDimLE E m) {a b : ℝ} (hab : a ≤ b) :
    HasCoverDimLE (E × Set.Icc a b) (m + 1) := by
  classical
  intro δ hδ
  obtain ⟨U₁, hU₁cov, hU₁diam, hU₁ord⟩ := hE (δ / 2) (half_pos hδ)
  obtain ⟨U₂, hU₂cov, hU₂diam, hU₂ord⟩ := hasCoverDimLE_Icc hab (δ / 2) (half_pos hδ)
  let V₁ : Finset (Set (E × Set.Icc a b)) := U₁.image fun s => Prod.fst ⁻¹' s
  let V₂ : Finset (Set (E × Set.Icc a b)) := U₂.image fun t => Prod.snd ⁻¹' t
  have hV₁cov : IsFiniteOpenCover V₁ := isFiniteOpenCover_preimage continuous_fst hU₁cov
  have hV₂cov : IsFiniteOpenCover V₂ := isFiniteOpenCover_preimage continuous_snd hU₂cov
  obtain ⟨W, hWcov, hWref₁, hWref₂, hWord⟩ := exists_pointwise_refinement_two hV₁cov hV₂cov
  refine ⟨W, hWcov, ?_, ?_⟩
  · intro w hw
    obtain ⟨v₁, hv₁, hw₁⟩ := hWref₁ w hw
    obtain ⟨v₂, hv₂, hw₂⟩ := hWref₂ w hw
    rcases Finset.mem_image.mp hv₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨s₂, hs₂, rfl⟩
    have hle : Metric.diam w ≤ δ / 2 := by
      refine Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hδ)) ?_
      intro p hp q hq
      rw [Prod.dist_eq, max_le_iff]
      have hbd₁ : Bornology.IsBounded s₁ := isCompact_univ.isBounded.subset (Set.subset_univ _)
      have hbd₂ : Bornology.IsBounded s₂ := isCompact_univ.isBounded.subset (Set.subset_univ _)
      exact ⟨le_of_lt (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd₁ (hw₁ hp) (hw₁ hq)) (hU₁diam s₁ hs₁)),
        le_of_lt (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd₂ (hw₂ hp) (hw₂ hq)) (hU₂diam s₂ hs₂))⟩
    linarith
  · rw [coverOrd_le_iff_pointOrd]
    intro p
    calc
      pointOrd W p ≤ pointOrd V₁ p + pointOrd V₂ p := hWord p
      _ ≤ coverOrd V₁ + coverOrd V₂ := add_le_add (pointOrd_le_coverOrd _ _) (pointOrd_le_coverOrd _ _)
      _ ≤ coverOrd U₁ + coverOrd U₂ := add_le_add (coverOrd_preimage_le _ _) (coverOrd_preimage_le _ _)
      _ ≤ m + 1 := add_le_add hU₁ord hU₂ord

/-! ### 2. Compact convex polytopes and finite unions -/

/-- A compact convex polytope of dimension at most `m` in `ι → ℝ`: the convex hull of a finite set
of vertices whose affine direction `vectorSpan ℝ P` has dimension at most `m`. -/
def IsPolytopeOfDimLE {ι : Type*} [Fintype ι] (m : ℕ) (P : Set (ι → ℝ)) : Prop :=
  ∃ V : Finset (ι → ℝ), P = convexHull ℝ (V : Set (ι → ℝ)) ∧
    Module.finrank ℝ (vectorSpan ℝ P) ≤ m

/-- A subset of `ι → ℝ` is contained in a finite union of compact convex polytopes of dimension at
most `m`. -/
def InFiniteUnionPolytopes {ι : Type*} [Fintype ι] (m : ℕ) (S : Set (ι → ℝ)) : Prop :=
  ∃ F : Finset (Set (ι → ℝ)), (∀ P ∈ F, IsPolytopeOfDimLE m P) ∧ S ⊆ ⋃ P ∈ F, P

lemma IsPolytopeOfDimLE.mono {ι : Type*} [Fintype ι] {m n : ℕ} {P : Set (ι → ℝ)}
    (hmn : m ≤ n) (h : IsPolytopeOfDimLE m P) : IsPolytopeOfDimLE n P := by
  rcases h with ⟨V, hV, hdim⟩
  exact ⟨V, hV, hdim.trans hmn⟩

lemma IsPolytopeOfDimLE.isCompact {ι : Type*} [Fintype ι] {m : ℕ} {P : Set (ι → ℝ)}
    (h : IsPolytopeOfDimLE m P) : IsCompact P := by
  rcases h with ⟨V, rfl, _⟩
  exact V.finite_toSet.isCompact_convexHull ℝ

lemma IsPolytopeOfDimLE.isClosed {ι : Type*} [Fintype ι] {m : ℕ} {P : Set (ι → ℝ)}
    (h : IsPolytopeOfDimLE m P) : IsClosed P :=
  h.isCompact.isClosed

/-- Every affine image of a polytope of dimension `≤ m` is a polytope of dimension `≤ m`. -/
lemma IsPolytopeOfDimLE.image_affine {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {m : ℕ} {P : Set (ι₁ → ℝ)} (hP : IsPolytopeOfDimLE m P)
    (f : (ι₁ → ℝ) →ᵃ[ℝ] (ι₂ → ℝ)) : IsPolytopeOfDimLE m (f '' P) := by
  classical
  rcases hP with ⟨V, rfl, hdim⟩
  refine ⟨V.image f, ?_, ?_⟩
  · rw [Finset.coe_image, f.image_convexHull]
  · have hsub : vectorSpan ℝ (f '' convexHull ℝ (V : Set (ι₁ → ℝ))) ≤
        Submodule.map f.linear (vectorSpan ℝ (convexHull ℝ (V : Set (ι₁ → ℝ)))) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨x -ᵥ y, vsub_mem_vectorSpan ℝ hx hy, ?_⟩
      exact f.linear_apply_vsub x y
    calc
      Module.finrank ℝ (vectorSpan ℝ (f '' convexHull ℝ (V : Set (ι₁ → ℝ))))
          ≤ Module.finrank ℝ (Submodule.map f.linear (vectorSpan ℝ (convexHull ℝ (V : Set (ι₁ → ℝ))))) :=
            Submodule.finrank_mono hsub
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (V : Set (ι₁ → ℝ)))) :=
            Submodule.finrank_map_le _ _
      _ ≤ m := hdim

/-- Every compact convex polytope of dimension `≤ m` has covering dimension `≤ m`, proved directly
by embedding its affine direction into a unit cube `[0, 1]^d` (`d ≤ m`). -/
theorem IsPolytopeOfDimLE.hasCoverDimLE {ι : Type*} [Fintype ι] {m : ℕ} {P : Set (ι → ℝ)}
    (hP : IsPolytopeOfDimLE m P) : HasCoverDimLE P m := by
  have hcomp : IsCompact P := hP.isCompact
  have : CompactSpace P := isCompact_iff_compactSpace.mp hcomp
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · have : IsEmpty (∅ : Set (ι → ℝ)) := ⟨fun x => x.2⟩
    exact hasCoverDimLE_of_isEmpty m
  · rcases hP with ⟨V, hV, hdim⟩
    let W := vectorSpan ℝ P
    let d : ℕ := Module.finrank ℝ W
    have hd_le : d ≤ m := hdim
    let e : W ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
    let φ : P → (Fin d → ℝ) := fun p => e ⟨p.1 - p₀, vsub_mem_vectorSpan ℝ p.2 hp₀⟩
    have hφ_cont : Continuous φ := by
      refine e.continuous.comp ?_
      exact (continuous_subtype_val.sub continuous_const).subtype_mk _
    have hφ_inj : Function.Injective φ := by
      intro p₁ p₂ hEq
      have h1 : (⟨p₁.1 - p₀, vsub_mem_vectorSpan ℝ p₁.2 hp₀⟩ : W) =
          ⟨p₂.1 - p₀, vsub_mem_vectorSpan ℝ p₂.2 hp₀⟩ := e.injective hEq
      have h2 : p₁.1 - p₀ = p₂.1 - p₀ := congrArg Subtype.val h1
      exact Subtype.ext (sub_left_injective h2)
    -- Bound φ on compact P so it scales into [0, 1]^d.
    have hφ_bdd : ∃ R : ℝ, 0 < R ∧ ∀ p : P, ∀ j : Fin d, |φ p j| ≤ R := by
      have hbd := (isCompact_univ.image hφ_cont).isBounded
      rw [Metric.isBounded_iff_subset_closedBall 0] at hbd
      rcases hbd with ⟨R₀, hR₀⟩
      refine ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun p j => ?_⟩
      have hp_mem : φ p ∈ Metric.closedBall (0 : Fin d → ℝ) R₀ :=
        hR₀ ⟨p, Set.mem_univ p, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hp_mem
      have hj : |φ p j| ≤ ‖φ p‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (φ p) j
      exact hj.trans (hp_mem.trans (le_max_left _ _))
    obtain ⟨R, hR_pos, hR_le⟩ := hφ_bdd
    let ψ : P → (Fin d → unitInterval) := fun p j =>
      ⟨(φ p j + R) / (2 * R),
        div_nonneg (by linarith [(abs_le.mp (hR_le p j)).1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp (hR_le p j)).2])⟩
    have hψ_cont : Continuous ψ := continuous_pi fun j =>
      ((((continuous_apply j).comp hφ_cont).add continuous_const).div_const _).subtype_mk _
    have hψ_inj : Function.Injective ψ := by
      intro p₁ p₂ hEq
      apply hφ_inj
      funext j
      have hj := congrArg Subtype.val (congrFun hEq j)
      dsimp only [ψ] at hj
      have h2R : (2 * R : ℝ) ≠ 0 := by positivity
      have := (div_left_inj₀ h2R).mp hj
      linarith
    have hrange_comp : IsCompact (Set.range ψ) := by
      simpa only [Set.image_univ] using isCompact_univ.image hψ_cont
    have : CompactSpace (Set.range ψ) := isCompact_iff_compactSpace.mp hrange_comp
    let hhomeo : P ≃ₜ Set.range ψ :=
      (hψ_cont.subtype_mk (fun p => Set.mem_range_self p)).homeoOfEquivCompactToT2
        (f := Equiv.ofInjective ψ hψ_inj)
    have hdim_range : HasCoverDimLE (Set.range ψ) d :=
      hasCoverDimLE_subset (hasCoverDimLE_unitInterval_cube d) (Set.range ψ)
    exact hasCoverDimLE_mono hd_le (hasCoverDimLE_of_homeomorph hhomeo hdim_range)

lemma InFiniteUnionPolytopes.mono {ι : Type*} [Fintype ι] {m n : ℕ} {S : Set (ι → ℝ)}
    (hmn : m ≤ n) (h : InFiniteUnionPolytopes m S) : InFiniteUnionPolytopes n S := by
  rcases h with ⟨F, hF, hS⟩
  exact ⟨F, fun P hP => (hF P hP).mono hmn, hS⟩

lemma InFiniteUnionPolytopes.subset {ι : Type*} [Fintype ι] {m : ℕ} {S₁ S₂ : Set (ι → ℝ)}
    (hsub : S₁ ⊆ S₂) (h : InFiniteUnionPolytopes m S₂) : InFiniteUnionPolytopes m S₁ := by
  rcases h with ⟨F, hF, hS⟩
  exact ⟨F, hF, hsub.trans hS⟩

lemma InFiniteUnionPolytopes.image_affine {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {m : ℕ} {S : Set (ι₁ → ℝ)} (hS : InFiniteUnionPolytopes m S)
    (f : (ι₁ → ℝ) →ᵃ[ℝ] (ι₂ → ℝ)) : InFiniteUnionPolytopes m (f '' S) := by
  classical
  rcases hS with ⟨F, hF, hSF⟩
  refine ⟨F.image (fun P => f '' P), ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
    exact (hF P hP).image_affine f
  · rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp (hSF hx) with ⟨P, hPF, hxP⟩
    exact Set.mem_iUnion₂.mpr ⟨f '' P, Finset.mem_image_of_mem _ hPF, ⟨x, hxP, rfl⟩⟩

/-- Product of two polytopes transferred along `Sum.elim : (ι₁ → ℝ) × (ι₂ → ℝ) ≃ₗ[ℝ] (ι₁ ⊕ ι₂ → ℝ)`. -/
lemma IsPolytopeOfDimLE.prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {m₁ m₂ : ℕ} {P₁ : Set (ι₁ → ℝ)} {P₂ : Set (ι₂ → ℝ)}
    (h₁ : IsPolytopeOfDimLE m₁ P₁) (h₂ : IsPolytopeOfDimLE m₂ P₂) :
    IsPolytopeOfDimLE (m₁ + m₂)
      ((fun p : (ι₁ → ℝ) × (ι₂ → ℝ) => Sum.elim p.1 p.2) '' (P₁ ×ˢ P₂)) := by
  classical
  rcases h₁ with ⟨V₁, rfl, hdim₁⟩
  rcases h₂ with ⟨V₂, rfl, hdim₂⟩
  let e : (ι₁ → ℝ) × (ι₂ → ℝ) →ₗ[ℝ] (ι₁ ⊕ ι₂ → ℝ) :=
    { toFun := fun p => Sum.elim p.1 p.2
      map_add' := fun p q => by funext x; cases x <;> rfl
      map_smul' := fun c p => by funext x; cases x <;> rfl }
  refine ⟨(V₁ ×ˢ V₂).image e, ?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_product, ← convexHull_prod]
    exact e.image_convexHull _
  · let W₁ := vectorSpan ℝ (convexHull ℝ (V₁ : Set (ι₁ → ℝ)))
    let W₂ := vectorSpan ℝ (convexHull ℝ (V₂ : Set (ι₂ → ℝ)))
    have hsub : vectorSpan ℝ (e '' (convexHull ℝ (V₁ : Set (ι₁ → ℝ)) ×ˢ convexHull ℝ (V₂ : Set (ι₂ → ℝ)))) ≤
        Submodule.map e (W₁.prod W₂) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨p - q, ⟨vsub_mem_vectorSpan ℝ hp.1 hq.1, vsub_mem_vectorSpan ℝ hp.2 hq.2⟩, ?_⟩
      exact map_sub e p q
    let eW : ↥(W₁.prod W₂) ≃ₗ[ℝ] (↥W₁ × ↥W₂) :=
      { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    calc
      Module.finrank ℝ (vectorSpan ℝ (e '' (convexHull ℝ (V₁ : Set (ι₁ → ℝ)) ×ˢ convexHull ℝ (V₂ : Set (ι₂ → ℝ)))))
          ≤ Module.finrank ℝ (Submodule.map e (W₁.prod W₂)) := Submodule.finrank_mono hsub
      _ ≤ Module.finrank ℝ (W₁.prod W₂) := Submodule.finrank_map_le _ _
      _ = Module.finrank ℝ (↥W₁ × ↥W₂) := eW.finrank_eq
      _ = Module.finrank ℝ W₁ + Module.finrank ℝ W₂ := Module.finrank_prod
      _ ≤ m₁ + m₂ := add_le_add hdim₁ hdim₂

lemma InFiniteUnionPolytopes.prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {m₁ m₂ : ℕ} {S₁ : Set (ι₁ → ℝ)} {S₂ : Set (ι₂ → ℝ)}
    (h₁ : InFiniteUnionPolytopes m₁ S₁) (h₂ : InFiniteUnionPolytopes m₂ S₂) :
    InFiniteUnionPolytopes (m₁ + m₂)
      ((fun p : (ι₁ → ℝ) × (ι₂ → ℝ) => Sum.elim p.1 p.2) '' (S₁ ×ˢ S₂)) := by
  classical
  rcases h₁ with ⟨F₁, hF₁, hS₁⟩
  rcases h₂ with ⟨F₂, hF₂, hS₂⟩
  let f : (ι₁ → ℝ) × (ι₂ → ℝ) → (ι₁ ⊕ ι₂ → ℝ) := fun p => Sum.elim p.1 p.2
  refine ⟨(F₁ ×ˢ F₂).image fun Q => f '' (Q.1 ×ˢ Q.2), ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨⟨P₁, P₂⟩, hmem, rfl⟩
    rw [Finset.mem_product] at hmem
    exact (hF₁ P₁ hmem.1).prod (hF₂ P₂ hmem.2)
  · rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
    rcases Set.mem_iUnion₂.mp (hS₁ hx₁) with ⟨P₁, hP₁, hx₁P⟩
    rcases Set.mem_iUnion₂.mp (hS₂ hx₂) with ⟨P₂, hP₂, hx₂P⟩
    exact Set.mem_iUnion₂.mpr ⟨f '' (P₁ ×ˢ P₂),
      Finset.mem_image.mpr ⟨(P₁, P₂), Finset.mem_product.mpr ⟨hP₁, hP₂⟩, rfl⟩,
      ⟨(x₁, x₂), ⟨hx₁P, hx₂P⟩, rfl⟩⟩

/-- The unit cube `[0, 1]^k` in `Fin k → ℝ` is a compact convex polytope of dimension at most `k`. -/
lemma isPolytopeOfDimLE_unitCube (k : ℕ) :
    IsPolytopeOfDimLE k {x : Fin k → ℝ | ∀ i : Fin k, x i ∈ Set.Icc (0 : ℝ) 1} := by
  classical
  induction k with
  | zero =>
    refine ⟨{Fin.elim0}, ?_, ?_⟩
    · ext x
      simp only [Set.mem_ofPred_eq, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
    · have hle : Module.finrank ℝ (vectorSpan ℝ {x : Fin 0 → ℝ | ∀ i : Fin 0, x i ∈ Set.Icc (0 : ℝ) 1}) ≤
          Module.finrank ℝ (Fin 0 → ℝ) := Submodule.finrank_le _
      simpa using hle
  | succ k ih =>
    -- Identify [0, 1]^(k+1) with the linear image of [0, 1]^k × [0, 1].
    have hIcc : Set.Icc (0 : ℝ) 1 = convexHull ℝ ({0, 1} : Set ℝ) := by
      rw [convexHull_pair, segment_eq_Icc zero_le_one]
    have h1 : IsPolytopeOfDimLE 1 {y : Fin 1 → ℝ | ∀ i : Fin 1, y i ∈ Set.Icc (0 : ℝ) 1} := by
      refine ⟨{fun _ => 0, fun _ => 1}, ?_, ?_⟩
      · have hlin : (fun r : ℝ => fun _ : Fin 1 => r) '' Set.Icc (0 : ℝ) 1 =
            {y : Fin 1 → ℝ | ∀ i : Fin 1, y i ∈ Set.Icc (0 : ℝ) 1} := by
          ext y
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨r, hr, rfl⟩ _; exact hr
          · intro hy
            refine ⟨y 0, hy 0, funext fun i => ?_⟩
            have hi : i = 0 := Fin.ext (by omega)
            rw [hi]
        let L : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
          { toFun := fun r _ => r
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hLimg : L '' ({0, 1} : Set ℝ) = ({fun _ => 0, fun _ => 1} : Set (Fin 1 → ℝ)) := by
          ext y; simp [L]
        rw [← hlin, hIcc]
        change L '' convexHull ℝ ({0, 1} : Set ℝ) = _
        rw [L.image_convexHull, hLimg]
        simp
      · calc
          Module.finrank ℝ (vectorSpan ℝ {y : Fin 1 → ℝ | ∀ i : Fin 1, y i ∈ Set.Icc (0 : ℝ) 1})
              ≤ Module.finrank ℝ (Fin 1 → ℝ) := Submodule.finrank_le _
          _ = 1 := Module.finrank_fin_fun ℝ
    have hprod := ih.prod h1
    let g : (Fin k ⊕ Fin 1 → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      { toFun := fun z i => if h : i.val < k then z (Sum.inl ⟨i.val, h⟩) else z (Sum.inr 0)
        map_add' := fun x y => by funext i; dsimp; split_ifs <;> rfl
        map_smul' := fun c x => by funext i; dsimp; split_ifs <;> rfl }
    have himg := hprod.image_affine g.toAffineMap
    have hEq : g.toAffineMap '' ((fun p : (Fin k → ℝ) × (Fin 1 → ℝ) => Sum.elim p.1 p.2) ''
        ({x : Fin k → ℝ | ∀ i : Fin k, x i ∈ Set.Icc (0 : ℝ) 1} ×ˢ
         {y : Fin 1 → ℝ | ∀ i : Fin 1, y i ∈ Set.Icc (0 : ℝ) 1})) =
        {x : Fin (k + 1) → ℝ | ∀ i : Fin (k + 1), x i ∈ Set.Icc (0 : ℝ) 1} := by
      ext z
      simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, LinearMap.coe_toAffineMap]
      constructor
      · rintro ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩ i
        dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hi
        · exact hx ⟨i.val, hi⟩
        · exact hy 0
      · intro hz
        refine ⟨Sum.elim (fun i : Fin k => z i.castSucc) (fun _ : Fin 1 => z (Fin.last k)),
          ⟨(fun i : Fin k => z i.castSucc, fun _ : Fin 1 => z (Fin.last k)),
            ⟨fun i => hz i.castSucc, fun _ => hz (Fin.last k)⟩, rfl⟩, ?_⟩
        funext i
        dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hi
        · rfl
        · dsimp only [Sum.elim_inr]
          congr 1; apply Fin.ext; dsimp [Fin.last]; omega
    rwa [hEq] at himg

/-- Under `CountableClosedSumDim`, any compact subset of `ι → ℝ` contained in a finite union of
polytopes of dimension `≤ m` has covering dimension `≤ m`. -/
theorem InFiniteUnionPolytopes.hasCoverDimLE {ι : Type} [Fintype ι] {m : ℕ}
    (hsum : CountableClosedSumDim.{0}) {E : Set (ι → ℝ)} (hE_comp : IsCompact E)
    (hpoly : InFiniteUnionPolytopes m E) : HasCoverDimLE E m := by
  classical
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE_comp
  rcases hpoly with ⟨F, hF_poly, hE_sub⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · have hE_empty : E = ∅ := Set.eq_empty_of_subset hE_sub (by simp)
    subst hE_empty
    have : IsEmpty (∅ : Set (ι → ℝ)) := ⟨fun x => x.2⟩
    exact hasCoverDimLE_of_isEmpty m
  · let eF : Fin F.card ≃ {P : Set (ι → ℝ) // P ∈ F} := F.equivFin.symm
    have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
    let G : ℕ → Set E := fun n =>
      ((↑) : E → (ι → ℝ)) ⁻¹' (eF ⟨n % F.card, Nat.mod_lt n hFpos⟩).1
    refine hsum.countable_closed_union G ?_ ?_ ?_
    · intro n
      exact (hF_poly _ (eF _).2).isClosed.preimage continuous_subtype_val
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, G, Set.mem_preimage]
      rcases Set.mem_iUnion₂.mp (hE_sub x.2) with ⟨P, hPF, hxP⟩
      let i : Fin F.card := eF.symm ⟨P, hPF⟩
      refine ⟨i.val, ?_⟩
      have hidx : (⟨i.val % F.card, Nat.mod_lt i.val hFpos⟩ : Fin F.card) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hidx]
      simpa [i] using hxP
    · intro n
      let P : Set (ι → ℝ) := (eF ⟨n % F.card, Nat.mod_lt n hFpos⟩).1
      have hP_poly : IsPolytopeOfDimLE m P := hF_poly P (eF _).2
      have hP_comp : IsCompact P := hP_poly.isCompact
      have : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
      have hG_comp : IsCompact (G n) := (hP_poly.isClosed.preimage continuous_subtype_val).isCompact
      have : CompactSpace (G n) := isCompact_iff_compactSpace.mp hG_comp
      let incl : G n → P := fun x => ⟨x.1.1, x.2⟩
      have hincl_cont : Continuous incl :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have hincl_inj : Function.Injective incl := fun x y hEq =>
        Subtype.ext (Subtype.ext (congrArg (fun p : P => p.1) hEq))
      have hrange_comp : IsCompact (Set.range incl) := by
        simpa only [Set.image_univ] using isCompact_univ.image hincl_cont
      have : CompactSpace (Set.range incl) := isCompact_iff_compactSpace.mp hrange_comp
      let hhomeo : G n ≃ₜ Set.range incl :=
        (hincl_cont.subtype_mk (fun x => Set.mem_range_self x)).homeoOfEquivCompactToT2
          (f := Equiv.ofInjective incl hincl_inj)
      exact hasCoverDimLE_of_homeomorph hhomeo
        (hasCoverDimLE_subset hP_poly.hasCoverDimLE (Set.range incl))

/-! ### 3. Linear interpolation on the unit suspension -/

/-- Raw slab formula for linear interpolation of `u : X → Fin D → ℝ` on `X × ℝ`. -/
private def linInterpSlab {X : Type*} [TopologicalSpace X] {D : ℕ}
    (T : X ≃ₜ X) (u : X → Fin D → ℝ) (n : ℤ) (p : X × ℝ) : Fin D → ℝ :=
  let τ : ℝ := p.2 - (n : ℝ)
  (1 - τ) • u ((T ^ n) p.1) + τ • u ((T ^ (n + 1)) p.1)

private def linInterpRaw {X : Type*} [TopologicalSpace X] {D : ℕ}
    (T : X ≃ₜ X) (u : X → Fin D → ℝ) (p : X × ℝ) : Fin D → ℝ :=
  linInterpSlab T u ⌊p.2⌋ p

private lemma linInterpRaw_eq_of_rel {X : Type*} [TopologicalSpace X] {D : ℕ}
    (T : X ≃ₜ X) (u : X → Fin D → ℝ) {p q : X × ℝ} (h : (suspSetoid T).r p q) :
    linInterpRaw T u p = linInterpRaw T u q := by
  rcases h with ⟨n, ht, hx⟩
  have hfloor : ⌊p.2⌋ = ⌊q.2⌋ + n := by rw [ht, Int.floor_add_intCast]
  have hτ : p.2 - (⌊p.2⌋ : ℝ) = q.2 - (⌊q.2⌋ : ℝ) := by
    rw [ht, Int.floor_add_intCast]; push_cast; ring
  have hy : (T ^ ⌊p.2⌋) p.1 = (T ^ ⌊q.2⌋) q.1 := by
    rw [hfloor, zpow_add, Homeomorph.mul_apply, hx]
  have hy1 : (T ^ (⌊p.2⌋ + 1)) p.1 = (T ^ (⌊q.2⌋ + 1)) q.1 := by
    have h1 : ⌊p.2⌋ + 1 = (⌊q.2⌋ + 1) + n := by omega
    rw [h1, zpow_add, Homeomorph.mul_apply, hx]
  unfold linInterpRaw linInterpSlab
  dsimp only
  rw [hτ, hy, hy1]

/-- Linear interpolation `ū : UnitSuspension T → (Fin D → ℝ)` of `u : X → Fin D → ℝ`,
satisfying `ū [x, r] = (1 - r) • u x + r • u (T x)` for `0 ≤ r ≤ 1`. -/
def linInterp {X : Type*} [TopologicalSpace X] {D : ℕ}
    (T : X ≃ₜ X) (u : X → Fin D → ℝ) : UnitSuspension T → (Fin D → ℝ) :=
  fun z => Quotient.lift (linInterpRaw T u) (fun _ _ h => linInterpRaw_eq_of_rel T u h) z.toQuot

lemma linInterp_ofProd_Icc {X : Type*} [TopologicalSpace X] {D : ℕ}
    (T : X ≃ₜ X) (u : X → Fin D → ℝ) (x : X) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    linInterp T u (UnitSuspension.ofProd T (x, r)) = (1 - r) • u x + r • u (T x) := by
  change linInterpRaw T u (x, r) = _
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hf : ⌊(1 : ℝ)⌋ = 1 := Int.floor_one
    unfold linInterpRaw linInterpSlab
    simp [hf]
  · have hf : ⌊r⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hr.1, hlt⟩
    unfold linInterpRaw linInterpSlab
    simp [hf]

lemma linInterp_zeroSection {X : Type*} [TopologicalSpace X] {D : ℕ}
    (T : X ≃ₜ X) (u : X → Fin D → ℝ) (x : X) :
    linInterp T u (UnitSuspension.zeroSection T x) = u x := by
  unfold UnitSuspension.zeroSection
  simpa using linInterp_ofProd_Icc T u x ⟨le_rfl, zero_le_one⟩

theorem continuous_linInterp {X : Type*} [MetricSpace X] [CompactSpace X] {D : ℕ}
    (T : X ≃ₜ X) {u : X → Fin D → ℝ} (hu : Continuous u) :
    Continuous (linInterp T u) := by
  refine UnitSuspension.continuous_lift T ?_
  change Continuous (linInterpRaw T u)
  have hslab_cont : ∀ n : ℤ, Continuous (linInterpSlab T u n) := fun n => by
    unfold linInterpSlab
    have hτ : Continuous (fun p : X × ℝ => p.2 - (n : ℝ)) := continuous_snd.sub continuous_const
    exact ((continuous_const.sub hτ).smul (hu.comp ((T ^ n).continuous.comp continuous_fst))).add
      (hτ.smul (hu.comp ((T ^ (n + 1)).continuous.comp continuous_fst)))
  have hslab_eq : ∀ (n : ℤ) (p : X × ℝ), p.2 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) →
      linInterpRaw T u p = linInterpSlab T u n p := by
    intro n p hp
    rcases eq_or_lt_of_le hp.2 with htop | hlt
    · have hf : ⌊p.2⌋ = n + 1 := by
        rw [htop]
        have : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; rfl
        rw [this, Int.floor_intCast]
      unfold linInterpRaw linInterpSlab
      dsimp only
      rw [hf, htop]
      push_cast
      have h1 : (n : ℝ) + 1 - ((n : ℝ) + 1) = 0 := by ring
      have h2 : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
      rw [h1, h2]
      norm_num
    · have hf : ⌊p.2⌋ = n := Int.floor_eq_iff.mpr ⟨hp.1, hlt⟩
      unfold linInterpRaw
      rw [hf]
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, t₀⟩
  let n : ℤ := ⌊t₀⌋
  let S₁ : Set (X × ℝ) := Set.univ ×ˢ Set.Icc ((n - 1 : ℤ) : ℝ) (n : ℝ)
  let S₂ : Set (X × ℝ) := Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)
  have hcont₁ : ContinuousOn (linInterpRaw T u) S₁ :=
    (hslab_cont (n - 1)).continuousOn.congr fun p hp =>
      hslab_eq (n - 1) p ⟨hp.2.1, by push_cast; linarith [hp.2.2]⟩
  have hcont₂ : ContinuousOn (linInterpRaw T u) S₂ :=
    (hslab_cont n).continuousOn.congr fun p hp => hslab_eq n p hp.2
  have hcontU : ContinuousOn (linInterpRaw T u) (S₁ ∪ S₂) :=
    hcont₁.union_of_isClosed hcont₂ (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  have hnhds : S₁ ∪ S₂ ∈ nhds (x₀, t₀) := by
    have hopen : IsOpen ((Set.univ : Set X) ×ˢ Set.Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1)) :=
      isOpen_univ.prod isOpen_Ioo
    have hmem : (x₀, t₀) ∈ (Set.univ : Set X) ×ˢ Set.Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1) := by
      refine ⟨Set.mem_univ x₀, ?_, Int.lt_floor_add_one t₀⟩
      have hle : (n : ℝ) ≤ t₀ := Int.floor_le t₀
      push_cast; linarith
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    rintro ⟨x, t⟩ ⟨_, ht1, ht2⟩
    by_cases htn : t ≤ (n : ℝ)
    · exact Or.inl ⟨Set.mem_univ x, le_of_lt ht1, htn⟩
    · exact Or.inr ⟨Set.mem_univ x, le_of_not_ge htn, le_of_lt ht2⟩
  exact hcontU.continuousAt hnhds

/-- Scalar linear interpolation `f̄ : UnitSuspension T → ℝ` of `f : X → ℝ`. -/
def linInterpScalar {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (f : X → ℝ) :
    UnitSuspension T → ℝ :=
  fun z => linInterp T (fun x (_ : Fin 1) => f x) z 0

lemma linInterpScalar_ofProd_Icc {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (f : X → ℝ)
    (x : X) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    linInterpScalar T f (UnitSuspension.ofProd T (x, r)) = (1 - r) * f x + r * f (T x) := by
  unfold linInterpScalar
  rw [linInterp_ofProd_Icc T _ x hr]
  simp [smul_eq_mul]

lemma linInterpScalar_zeroSection {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (f : X → ℝ)
    (x : X) : linInterpScalar T f (UnitSuspension.zeroSection T x) = f x := by
  unfold UnitSuspension.zeroSection
  simpa using linInterpScalar_ofProd_Icc T f x ⟨le_rfl, zero_le_one⟩

theorem continuous_linInterpScalar {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {f : X → ℝ} (hf : Continuous f) : Continuous (linInterpScalar T f) :=
  (continuous_apply 0).comp (continuous_linInterp T (continuous_pi fun _ => hf))

/-! ### 4. Finite-coordinate suspension quotients (Lemma 4.1) -/

/-- Index type for full finite orbit-coordinate words `(u_j^{[a_j, b_j]})_j`. -/
abbrev BlockIdx {N : ℕ} (D : Fin N → ℕ) (a b : Fin N → ℤ) : Type :=
  (j : Fin N) × Fin ((b j - a j).toNat + 1) × Fin (D j)

/-- Index type for shortened finite orbit-coordinate words `(u_j^{[a_j, b_j - 1]})_j`. -/
abbrev ShortBlockIdx {N : ℕ} (D : Fin N → ℕ) (a b : Fin N → ℤ) : Type :=
  (j : Fin N) × Fin (b j - a j).toNat × Fin (D j)

/-- Full finite orbit word `e(x) = (u_j(T^{a_j + k} x))_{j, k ≤ b_j - a_j}`. -/
def fullWord {X : Type*} [TopologicalSpace X] {N : ℕ} {D : Fin N → ℕ}
    (T : X ≃ₜ X) (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ)
    (x : X) : BlockIdx D a b → ℝ :=
  fun ⟨j, k, c⟩ => u j ((T ^ (a j + (k.val : ℤ))) x) c

/-- Shortened finite orbit word `e⁻(x) = (u_j(T^{a_j + k} x))_{j, k < b_j - a_j}`. -/
def shortWord {X : Type*} [TopologicalSpace X] {N : ℕ} {D : Fin N → ℕ}
    (T : X ≃ₜ X) (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ)
    (x : X) : ShortBlockIdx D a b → ℝ :=
  fun ⟨j, k, c⟩ => u j ((T ^ (a j + (k.val : ℤ))) x) c

/-- Linear projection `p₀` deleting the last time coordinate of each block. -/
def dropLast {N : ℕ} (D : Fin N → ℕ) (a b : Fin N → ℤ) :
    (BlockIdx D a b → ℝ) →ₗ[ℝ] (ShortBlockIdx D a b → ℝ) where
  toFun e := fun ⟨j, k, c⟩ => e ⟨j, k.castSucc, c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear projection `p₁` deleting the first time coordinate of each block. -/
def dropFirst {N : ℕ} (D : Fin N → ℕ) (a b : Fin N → ℤ) :
    (BlockIdx D a b → ℝ) →ₗ[ℝ] (ShortBlockIdx D a b → ℝ) where
  toFun e := fun ⟨j, k, c⟩ => e ⟨j, k.succ, c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma continuous_fullWord {X : Type*} [TopologicalSpace X] {N : ℕ} {D : Fin N → ℕ}
    (T : X ≃ₜ X) {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j))
    (a b : Fin N → ℤ) : Continuous (fullWord T u a b) :=
  continuous_pi fun ⟨j, k, c⟩ =>
    (continuous_apply c).comp ((hu j).comp (T ^ (a j + (k.val : ℤ))).continuous)

lemma continuous_shortWord {X : Type*} [TopologicalSpace X] {N : ℕ} {D : Fin N → ℕ}
    (T : X ≃ₜ X) {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j))
    (a b : Fin N → ℤ) : Continuous (shortWord T u a b) :=
  continuous_pi fun ⟨j, k, c⟩ =>
    (continuous_apply c).comp ((hu j).comp (T ^ (a j + (k.val : ℤ))).continuous)

lemma dropLast_fullWord {X : Type*} [TopologicalSpace X] {N : ℕ} {D : Fin N → ℕ}
    (T : X ≃ₜ X) (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) (x : X) :
    dropLast D a b (fullWord T u a b x) = shortWord T u a b x :=
  rfl

lemma dropFirst_fullWord {X : Type*} [TopologicalSpace X] {N : ℕ} {D : Fin N → ℕ}
    (T : X ≃ₜ X) (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) (x : X) :
    dropFirst D a b (fullWord T u a b x) = shortWord T u a b (T x) := by
  funext ⟨j, k, c⟩
  dsimp only [dropFirst, LinearMap.coe_mk, AddHom.coe_mk, fullWord, shortWord]
  congr 1
  change (T ^ (a j + ((k.val + 1 : ℕ) : ℤ))) x = (T ^ (a j + (k.val : ℤ))) ((T ^ (1 : ℤ)) x)
  rw [← Homeomorph.mul_apply, ← zpow_add]
  congr 2
  push_cast
  ring

/-- The ambient embedding formula for the glued quotient `Q_I = ((E × [0, 1]) ⊔ E⁻) / ~`:
`(e, r) ↦ ((r : UnitAddCircle), min r (1 - r) • e, (1 - r) • p₀(e) + r • p₁(e))`. -/
def coordQuotEmbed {N : ℕ} (D : Fin N → ℕ) (a b : Fin N → ℤ)
    (p : (BlockIdx D a b → ℝ) × Set.Icc (0 : ℝ) 1) :
    UnitAddCircle × (BlockIdx D a b → ℝ) × (ShortBlockIdx D a b → ℝ) :=
  ((p.2.1 : UnitAddCircle),
    min p.2.1 (1 - p.2.1) • p.1,
    (1 - p.2.1) • dropLast D a b p.1 + p.2.1 • dropFirst D a b p.1)

lemma continuous_coordQuotEmbed {N : ℕ} (D : Fin N → ℕ) (a b : Fin N → ℤ) :
    Continuous (coordQuotEmbed D a b) := by
  have hr : Continuous (fun p : (BlockIdx D a b → ℝ) × Set.Icc (0 : ℝ) 1 => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have h1 : Continuous (fun p : (BlockIdx D a b → ℝ) × Set.Icc (0 : ℝ) 1 => (p.2.1 : UnitAddCircle)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp hr
  have h2 : Continuous (fun p : (BlockIdx D a b → ℝ) × Set.Icc (0 : ℝ) 1 =>
      min p.2.1 (1 - p.2.1) • p.1) :=
    (hr.min (continuous_const.sub hr)).smul continuous_fst
  have h3 : Continuous (fun p : (BlockIdx D a b → ℝ) × Set.Icc (0 : ℝ) 1 =>
      (1 - p.2.1) • dropLast D a b p.1 + p.2.1 • dropFirst D a b p.1) :=
    ((continuous_const.sub hr).smul ((dropLast D a b).continuous_of_finiteDimensional.comp continuous_fst)).add
      (hr.smul ((dropFirst D a b).continuous_of_finiteDimensional.comp continuous_fst))
  exact h1.prodMk (h2.prodMk h3)

/-- The glued quotient `Q_I = ((E × [0, 1]) ⊔ E⁻) / ((e, 0) ~ p₀(e), (e, 1) ~ p₁(e))` realized
as a compact metric subspace of `UnitAddCircle × (BlockIdx D a b → ℝ) × (ShortBlockIdx D a b → ℝ)`. -/
def CoordQuotient {X : Type*} [TopologicalSpace X] {N : ℕ} {D : Fin N → ℕ}
    (T : X ≃ₜ X) (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) : Type :=
  Set.range fun p : Set.range (fullWord T u a b) × Set.Icc (0 : ℝ) 1 =>
    coordQuotEmbed D a b (p.1.1, p.2)

namespace CoordQuotient

variable {X : Type*} {N : ℕ} {D : Fin N → ℕ}

instance instMetricSpace [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) :
    MetricSpace (CoordQuotient T u a b) :=
  Subtype.metricSpace

/-- Quotient projection `(e, r) ↦ [e, r]` from `E × [0, 1]` onto `CoordQuotient T u a b`. -/
def ofPair [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ)
    (e : Set.range (fullWord T u a b)) (r : Set.Icc (0 : ℝ) 1) :
    CoordQuotient T u a b :=
  ⟨coordQuotEmbed D a b (e.1, r), ⟨(e, r), rfl⟩⟩

lemma continuous_ofPair [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) :
    Continuous (fun p : Set.range (fullWord T u a b) × Set.Icc (0 : ℝ) 1 =>
      ofPair T u a b p.1 p.2) :=
  ((continuous_coordQuotEmbed D a b).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

lemma ofPair_surjective [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) :
    Function.Surjective (fun p : Set.range (fullWord T u a b) × Set.Icc (0 : ℝ) 1 =>
      ofPair T u a b p.1 p.2) := fun ⟨_, ⟨p, hp⟩⟩ => ⟨p, Subtype.ext hp⟩

lemma ofPair_eq_iff [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ)
    (e₁ e₂ : Set.range (fullWord T u a b)) (r₁ r₂ : Set.Icc (0 : ℝ) 1) :
    ofPair T u a b e₁ r₁ = ofPair T u a b e₂ r₂ ↔
      ((r₁.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ r₁ = r₂ ∧ e₁ = e₂) ∨
       ((r₁.1 = 0 ∨ r₁.1 = 1) ∧ (r₂.1 = 0 ∨ r₂.1 = 1) ∧
        (if r₁.1 = 0 then dropLast D a b e₁.1 else dropFirst D a b e₁.1) =
        (if r₂.1 = 0 then dropLast D a b e₂.1 else dropFirst D a b e₂.1))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    dsimp only [ofPair, coordQuotEmbed] at hval
    have h1 : (r₁.1 : UnitAddCircle) = (r₂.1 : UnitAddCircle) := congrArg Prod.fst hval
    have h2 : min r₁.1 (1 - r₁.1) • e₁.1 = min r₂.1 (1 - r₂.1) • e₂.1 :=
      congrArg (fun v => v.2.1) hval
    have h3 : (1 - r₁.1) • dropLast D a b e₁.1 + r₁.1 • dropFirst D a b e₁.1 =
        (1 - r₂.1) • dropLast D a b e₂.1 + r₂.1 • dropFirst D a b e₂.1 :=
      congrArg (fun v => v.2.2) hval
    by_cases hr₁ : r₁.1 = 0 ∨ r₁.1 = 1
    · have hc₁ : (r₁.1 : UnitAddCircle) = 0 := by
        rcases hr₁ with h0 | h1'
        · rw [h0]; simp
        · rw [h1']; exact AddCircle.coe_period 1
      rw [hc₁] at h1
      have hr₂ : r₂.1 = 0 ∨ r₂.1 = 1 := by
        rcases eq_or_lt_of_le r₂.2.2 with h1' | hlt
        · exact Or.inr h1'
        · refine Or.inl ?_
          have hIco₀ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by norm_num
          have hIco₂ : r₂.1 ∈ Set.Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ⟨r₂.2.1, hlt⟩
          exact ((AddCircle.coe_eq_coe_iff_of_mem_Ico hIco₀ hIco₂).mp h1).symm
      refine Or.inr ⟨hr₁, hr₂, ?_⟩
      rcases hr₁ with h0₁ | h1₁ <;> rcases hr₂ with h0₂ | h1₂
      · simp only [h0₁, h0₂, sub_zero, one_smul, zero_smul, add_zero, ↓reduceIte] at h3 ⊢; exact h3
      · simp only [h0₁, h1₂, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add, ↓reduceIte,
          one_ne_zero] at h3 ⊢; exact h3
      · simp only [h1₁, h0₂, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add, ↓reduceIte,
          one_ne_zero] at h3 ⊢; exact h3
      · simp only [h1₁, h1₂, sub_self, one_smul, zero_smul, zero_add, one_ne_zero, ↓reduceIte] at h3 ⊢; exact h3
    · push Not at hr₁
      have hr₁_Ioo : r₁.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne r₁.2.1 (Ne.symm hr₁.1), lt_of_le_of_ne r₁.2.2 hr₁.2⟩
      have hr₂_lt1 : r₂.1 < 1 := by
        by_contra hge
        have hr₂1 : r₂.1 = 1 := le_antisymm r₂.2.2 (le_of_not_gt hge)
        rw [hr₂1, AddCircle.coe_period 1] at h1
        have hIco₀ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by norm_num
        have hIco₁ : r₁.1 ∈ Set.Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ⟨r₁.2.1, hr₁_Ioo.2⟩
        exact hr₁.1 ((AddCircle.coe_eq_coe_iff_of_mem_Ico hIco₁ hIco₀).mp h1)
      have hr_eq : r₁ = r₂ := by
        apply Subtype.ext
        have hIco₁ : r₁.1 ∈ Set.Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ⟨r₁.2.1, hr₁_Ioo.2⟩
        have hIco₂ : r₂.1 ∈ Set.Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ⟨r₂.2.1, hr₂_lt1⟩
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hIco₁ hIco₂).mp h1
      subst hr_eq
      have hmin_pos : 0 < min r₁.1 (1 - r₁.1) := lt_min hr₁_Ioo.1 (sub_pos.mpr hr₁_Ioo.2)
      have he_eq : e₁ = e₂ := Subtype.ext (smul_right_injective _ hmin_pos.ne' h2)
      exact Or.inl ⟨hr₁_Ioo, rfl, he_eq⟩
  · rintro (⟨_, rfl, rfl⟩ | ⟨hr₁, hr₂, hglue⟩)
    · rfl
    · apply Subtype.ext
      dsimp only [ofPair, coordQuotEmbed]
      rcases hr₁ with h0₁ | h1₁ <;> rcases hr₂ with h0₂ | h1₂
      · simp only [h0₁, h0₂, ↓reduceIte] at hglue
        simp [h0₁, h0₂, hglue]
      · simp only [h0₁, h1₂, one_ne_zero, ↓reduceIte] at hglue
        simp [h0₁, h1₂, hglue, AddCircle.coe_period (1 : ℝ)]
      · simp only [h1₁, h0₂, one_ne_zero, ↓reduceIte] at hglue
        simp [h1₁, h0₂, hglue, AddCircle.coe_period (1 : ℝ)]
      · simp only [h1₁, h1₂, one_ne_zero, ↓reduceIte] at hglue
        simp [h1₁, h1₂, hglue]

lemma isCompact_fullWord_range [TopologicalSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j)) (a b : Fin N → ℤ) :
    IsCompact (Set.range (fullWord T u a b)) := by
  simpa only [Set.image_univ] using isCompact_univ.image (continuous_fullWord T hu a b)

lemma isCompact_shortWord_range [TopologicalSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j)) (a b : Fin N → ℤ) :
    IsCompact (Set.range (shortWord T u a b)) := by
  simpa only [Set.image_univ] using isCompact_univ.image (continuous_shortWord T hu a b)

/-- `CoordQuotient T u a b` is compact when `X` is compact and all `u j` are continuous. -/
theorem compactSpace [TopologicalSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j)) (a b : Fin N → ℤ) :
    CompactSpace (CoordQuotient T u a b) := by
  have : CompactSpace (Set.range (fullWord T u a b)) :=
    isCompact_iff_compactSpace.mp (isCompact_fullWord_range T hu a b)
  rw [← isCompact_univ_iff]
  have huniv : (fun p : Set.range (fullWord T u a b) × Set.Icc (0 : ℝ) 1 =>
      ofPair T u a b p.1 p.2) '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective (ofPair_surjective T u a b)
  rw [← huniv]
  exact isCompact_univ.image (continuous_ofPair T u a b)

/-- Raw slab formula for `π_I : UnitSuspension T → CoordQuotient T u a b`. -/
private def projSlab [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) (n : ℤ) (p : X × ℝ) :
    CoordQuotient T u a b :=
  let τ : ℝ := max 0 (min 1 (p.2 - (n : ℝ)))
  ofPair T u a b ⟨fullWord T u a b ((T ^ n) p.1), ⟨_, rfl⟩⟩
    ⟨τ, le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private def projRaw [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) (p : X × ℝ) :
    CoordQuotient T u a b :=
  projSlab T u a b ⌊p.2⌋ p

private lemma projRaw_eq_of_rel [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ)
    {p q : X × ℝ} (h : (suspSetoid T).r p q) :
    projRaw T u a b p = projRaw T u a b q := by
  rcases h with ⟨n, ht, hx⟩
  have hfloor : ⌊p.2⌋ = ⌊q.2⌋ + n := by rw [ht, Int.floor_add_intCast]
  have hτ : p.2 - (⌊p.2⌋ : ℝ) = q.2 - (⌊q.2⌋ : ℝ) := by
    rw [ht, Int.floor_add_intCast]; push_cast; ring
  have hy : (T ^ ⌊p.2⌋) p.1 = (T ^ ⌊q.2⌋) q.1 := by
    rw [hfloor, zpow_add, Homeomorph.mul_apply, hx]
  unfold projRaw projSlab
  dsimp only
  simp_rw [hτ, hy]

/-- **Lemma 4.1 quotient map `π_I : UnitSuspension T → CoordQuotient T u a b`**,
sending `[x, r]` (`0 ≤ r ≤ 1`) to `[e(x), r]`. -/
def proj [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) :
    UnitSuspension T → CoordQuotient T u a b :=
  fun z => Quotient.lift (projRaw T u a b) (fun _ _ h => projRaw_eq_of_rel T u a b h) z.toQuot

lemma proj_ofProd_Icc [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ)
    (x : X) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    proj T u a b (UnitSuspension.ofProd T (x, r)) =
      ofPair T u a b ⟨fullWord T u a b x, ⟨x, rfl⟩⟩ ⟨r, hr⟩ := by
  change projRaw T u a b (x, r) = _
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hf : ⌊(1 : ℝ)⌋ = 1 := Int.floor_one
    unfold projRaw projSlab
    dsimp only
    rw [hf]
    simp only [Int.cast_one, sub_self, min_eq_right zero_le_one, max_eq_right le_rfl,
      zpow_one]
    rw [ofPair_eq_iff]
    refine Or.inr ⟨Or.inl rfl, Or.inr rfl, ?_⟩
    simp only [↓reduceIte, one_ne_zero]
    rw [dropLast_fullWord, dropFirst_fullWord]
  · have hf : ⌊r⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hr.1, hlt⟩
    unfold projRaw projSlab
    dsimp only
    rw [hf]
    simp only [Int.cast_zero, sub_zero, min_eq_right hr.2, max_eq_right hr.1,
      zpow_zero, Homeomorph.one_apply]

lemma proj_surjective [TopologicalSpace X] (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ) :
    Function.Surjective (proj T u a b) := by
  intro q
  obtain ⟨⟨⟨e, ⟨x, rfl⟩⟩, ⟨r, hr⟩⟩, rfl⟩ := ofPair_surjective T u a b q
  exact ⟨UnitSuspension.ofProd T (x, r), proj_ofProd_Icc T u a b x hr⟩

theorem continuous_proj [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j)) (a b : Fin N → ℤ) :
    Continuous (proj T u a b) := by
  refine UnitSuspension.continuous_lift T ?_
  change Continuous (projRaw T u a b)
  have hslab_cont : ∀ n : ℤ, Continuous (projSlab T u a b n) := fun n => by
    have h1 : Continuous (fun p : X × ℝ =>
        (⟨fullWord T u a b ((T ^ n) p.1), ⟨_, rfl⟩⟩ : Set.range (fullWord T u a b))) :=
      ((continuous_fullWord T hu a b).comp ((T ^ n).continuous.comp continuous_fst)).subtype_mk _
    have h2 : Continuous (fun p : X × ℝ =>
        (⟨max 0 (min 1 (p.2 - (n : ℝ))),
          le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩ : Set.Icc (0 : ℝ) 1)) :=
      (continuous_const.max (continuous_const.min (continuous_snd.sub continuous_const))).subtype_mk _
    exact (continuous_ofPair T u a b).comp (h1.prodMk h2)
  have hslab_eq : ∀ (n : ℤ) (p : X × ℝ), p.2 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) →
      projRaw T u a b p = projSlab T u a b n p := by
    intro n p hp
    rcases eq_or_lt_of_le hp.2 with htop | hlt
    · have hf : ⌊p.2⌋ = n + 1 := by
        rw [htop]
        have : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; rfl
        rw [this, Int.floor_intCast]
      unfold projRaw projSlab
      dsimp only
      rw [hf]
      rw [ofPair_eq_iff]
      have h1 : p.2 - ((n + 1 : ℤ) : ℝ) = 0 := by rw [htop]; push_cast; ring
      have h2 : p.2 - (n : ℝ) = 1 := by rw [htop]; ring
      refine Or.inr ⟨Or.inl (by dsimp only; rw [h1]; norm_num), Or.inr (by dsimp only; rw [h2]; norm_num), ?_⟩
      simp only [h1, h2, min_eq_right zero_le_one, max_eq_right le_rfl,
        min_eq_left le_rfl, max_eq_right zero_le_one, ↓reduceIte, one_ne_zero]
      have hpow : (T ^ (n + 1)) p.1 = T ((T ^ n) p.1) := by
        rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
      rw [hpow, dropLast_fullWord, dropFirst_fullWord]
    · have hf : ⌊p.2⌋ = n := Int.floor_eq_iff.mpr ⟨hp.1, hlt⟩
      unfold projRaw
      rw [hf]
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, t₀⟩
  let n : ℤ := ⌊t₀⌋
  let S₁ : Set (X × ℝ) := Set.univ ×ˢ Set.Icc ((n - 1 : ℤ) : ℝ) (n : ℝ)
  let S₂ : Set (X × ℝ) := Set.univ ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)
  have hcont₁ : ContinuousOn (projRaw T u a b) S₁ :=
    (hslab_cont (n - 1)).continuousOn.congr fun p hp =>
      hslab_eq (n - 1) p ⟨hp.2.1, by push_cast; linarith [hp.2.2]⟩
  have hcont₂ : ContinuousOn (projRaw T u a b) S₂ :=
    (hslab_cont n).continuousOn.congr fun p hp => hslab_eq n p hp.2
  have hcontU : ContinuousOn (projRaw T u a b) (S₁ ∪ S₂) :=
    hcont₁.union_of_isClosed hcont₂ (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  have hnhds : S₁ ∪ S₂ ∈ nhds (x₀, t₀) := by
    have hopen : IsOpen ((Set.univ : Set X) ×ˢ Set.Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1)) :=
      isOpen_univ.prod isOpen_Ioo
    have hmem : (x₀, t₀) ∈ (Set.univ : Set X) ×ˢ Set.Ioo (((n - 1 : ℤ) : ℝ)) ((n : ℝ) + 1) := by
      refine ⟨Set.mem_univ x₀, ?_, Int.lt_floor_add_one t₀⟩
      have hle : (n : ℝ) ≤ t₀ := Int.floor_le t₀
      push_cast; linarith
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    rintro ⟨x, t⟩ ⟨_, ht1, ht2⟩
    by_cases htn : t ≤ (n : ℝ)
    · exact Or.inl ⟨Set.mem_univ x, le_of_lt ht1, htn⟩
    · exact Or.inr ⟨Set.mem_univ x, le_of_not_ge htn, le_of_lt ht2⟩
  exact hcontU.continuousAt hnhds

/-- **Lemma 4.1 (dimension bound):** Under `CountableClosedSumDim`,
`dim Q_I ≤ max (dim E + 1) (dim E⁻)`. -/
theorem hasCoverDimLE [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j)) (a b : Fin N → ℤ)
    (hsum : CountableClosedSumDim.{0}) {mE mEm : ℕ}
    (hE : HasCoverDimLE (Set.range (fullWord T u a b)) mE)
    (hEm : HasCoverDimLE (Set.range (shortWord T u a b)) mEm) :
    HasCoverDimLE (CoordQuotient T u a b) (max (mE + 1) mEm) := by
  have : CompactSpace (CoordQuotient T u a b) := compactSpace T hu a b
  have : CompactSpace (Set.range (fullWord T u a b)) :=
    isCompact_iff_compactSpace.mp (isCompact_fullWord_range T hu a b)
  have : CompactSpace (Set.range (shortWord T u a b)) :=
    isCompact_iff_compactSpace.mp (isCompact_shortWord_range T hu a b)
  -- Piece 0: the gluing locus (homeomorphic to E⁻).
  let glueMap : Set.range (shortWord T u a b) → CoordQuotient T u a b := fun em =>
    ⟨(((0 : ℝ) : UnitAddCircle), 0, em.1), by
      rcases em.2 with ⟨x, hx⟩
      refine ⟨(⟨fullWord T u a b x, ⟨x, rfl⟩⟩, ⟨0, le_rfl, zero_le_one⟩), ?_⟩
      dsimp only [coordQuotEmbed]
      simp [dropLast_fullWord, hx]⟩
  have hglue_cont : Continuous glueMap :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have hglue_inj : Function.Injective glueMap := fun x y hEq =>
    Subtype.ext (congrArg (fun v => v.1.2.2) hEq)
  let G0 : Set (CoordQuotient T u a b) := Set.range glueMap
  have hG0_closed : IsClosed G0 := by
    simpa only [G0, Set.image_univ] using (isCompact_univ.image hglue_cont).isClosed
  have hG0_dim : HasCoverDimLE G0 (max (mE + 1) mEm) := by
    have : CompactSpace G0 := isCompact_iff_compactSpace.mp hG0_closed.isCompact
    let h0 : Set.range (shortWord T u a b) ≃ₜ G0 :=
      (hglue_cont.subtype_mk (fun y => Set.mem_range_self y)).homeoOfEquivCompactToT2
        (f := Equiv.ofInjective glueMap hglue_inj)
    exact hasCoverDimLE_mono (le_max_right _ _) (hasCoverDimLE_of_homeomorph h0.symm hEm)
  -- Pieces s + 1: closed slabs E × [1/(s+3), 1 - 1/(s+3)] (s : ℕ).
  let slabLo : ℕ → ℝ := fun s => 1 / ((s : ℝ) + 3)
  let slabHi : ℕ → ℝ := fun s => 1 - 1 / ((s : ℝ) + 3)
  have hslab_le : ∀ s : ℕ, slabLo s ≤ slabHi s := fun s => by
    dsimp only [slabLo, slabHi]
    have h1 : 1 / ((s : ℝ) + 3) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    linarith
  let slabMap (s : ℕ) :
      Set.range (fullWord T u a b) × Set.Icc (slabLo s) (slabHi s) → CoordQuotient T u a b :=
    fun p => ofPair T u a b p.1 ⟨p.2.1,
      le_trans (by dsimp [slabLo]; positivity) p.2.2.1,
      le_trans p.2.2.2 (by dsimp [slabHi]; linarith [show (0 : ℝ) < 1 / ((s : ℝ) + 3) by positivity])⟩
  have hslab_cont : ∀ s : ℕ, Continuous (slabMap s) := fun s =>
    (continuous_ofPair T u a b).comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hslab_inj : ∀ s : ℕ, Function.Injective (slabMap s) := fun s p₁ p₂ hEq => by
    have hr₁_Ioo : p₁.2.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by dsimp [slabLo]; positivity) p₁.2.2.1,
       lt_of_le_of_lt p₁.2.2.2 (by dsimp [slabHi]; linarith [show (0 : ℝ) < 1 / ((s : ℝ) + 3) by positivity])⟩
    rcases (ofPair_eq_iff T u a b _ _ _ _).mp hEq with ⟨_, hr, he⟩ | ⟨hr01, _, _⟩
    · exact Prod.ext he (Subtype.ext (congrArg (fun r : Set.Icc (0 : ℝ) 1 => r.1) hr))
    · rcases hr01 with h0 | h1 <;> linarith [hr₁_Ioo.1, hr₁_Ioo.2]
  let F : ℕ → Set (CoordQuotient T u a b) := fun n =>
    match n with
    | 0 => G0
    | s + 1 => Set.range (slabMap s)
  refine hsum.countable_closed_union F ?_ ?_ ?_
  · intro n
    cases n with
    | zero => exact hG0_closed
    | succ s =>
      simpa only [F, Set.image_univ] using (isCompact_univ.image (hslab_cont s)).isClosed
  · ext q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨⟨e, ⟨r, hr⟩⟩, rfl⟩ := ofPair_surjective T u a b q
    by_cases hr0 : r = 0 ∨ r = 1
    · refine ⟨0, ?_⟩
      rcases e.2 with ⟨x, hx⟩
      rcases hr0 with rfl | rfl
      · refine ⟨⟨shortWord T u a b x, ⟨x, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        dsimp only [glueMap, ofPair, coordQuotEmbed]
        simp [← hx, dropLast_fullWord]
      · refine ⟨⟨shortWord T u a b (T x), ⟨T x, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        dsimp only [glueMap, ofPair, coordQuotEmbed]
        simp [← hx, dropFirst_fullWord, AddCircle.coe_period (1 : ℝ)]
    · push Not at hr0
      have hpos : 0 < min r (1 - r) :=
        lt_min (lt_of_le_of_ne hr.1 (Ne.symm hr0.1)) (sub_pos.mpr (lt_of_le_of_ne hr.2 hr0.2))
      obtain ⟨s, hs⟩ := exists_nat_one_div_lt hpos
      refine ⟨s + 1, ?_⟩
      have h1 : slabLo s ≤ r := by
        dsimp only [slabLo]
        have hle : 1 / ((s : ℝ) + 3) ≤ 1 / ((s : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith [min_le_left r (1 - r)]
      have h2 : r ≤ slabHi s := by
        dsimp only [slabHi]
        have hle : 1 / ((s : ℝ) + 3) ≤ 1 / ((s : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith [min_le_right r (1 - r)]
      exact ⟨(e, ⟨r, h1, h2⟩), rfl⟩
  · intro n
    cases n with
    | zero => exact hG0_dim
    | succ s =>
      have hcl : IsClosed (Set.range (slabMap s)) := by
        simpa only [Set.image_univ] using (isCompact_univ.image (hslab_cont s)).isClosed
      have : CompactSpace (Set.range (slabMap s)) := isCompact_iff_compactSpace.mp hcl.isCompact
      let hs : Set.range (fullWord T u a b) × Set.Icc (slabLo s) (slabHi s) ≃ₜ Set.range (slabMap s) :=
        ((hslab_cont s).subtype_mk (fun p => Set.mem_range_self p)).homeoOfEquivCompactToT2
          (f := Equiv.ofInjective (slabMap s) (hslab_inj s))
      exact hasCoverDimLE_mono (le_max_left _ _)
        (hasCoverDimLE_of_homeomorph hs.symm (hasCoverDimLE_prod_Icc hE (hslab_le s)))

/-- **Lemma 4.1 (polytope corollary):** If the full-word image `E` is contained in a finite union
of polytopes of dimension at most `m`, then `HasCoverDimLE (CoordQuotient T u a b) (m + 1)`. -/
theorem hasCoverDimLE_of_polytopes [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j)) (a b : Fin N → ℤ)
    (hsum : CountableClosedSumDim.{0}) {m : ℕ}
    (hpoly : InFiniteUnionPolytopes m (Set.range (fullWord T u a b))) :
    HasCoverDimLE (CoordQuotient T u a b) (m + 1) := by
  have hE : HasCoverDimLE (Set.range (fullWord T u a b)) m :=
    hpoly.hasCoverDimLE hsum (isCompact_fullWord_range T hu a b)
  have hEm_poly : InFiniteUnionPolytopes m (Set.range (shortWord T u a b)) := by
    have hEq : Set.range (shortWord T u a b) =
        (dropLast D a b).toAffineMap '' Set.range (fullWord T u a b) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, LinearMap.coe_toAffineMap]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨fullWord T u a b x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    rw [hEq]
    exact hpoly.image_affine (dropLast D a b).toAffineMap
  have hEm : HasCoverDimLE (Set.range (shortWord T u a b)) m :=
    hEm_poly.hasCoverDimLE hsum (isCompact_shortWord_range T hu a b)
  have hmax : max (m + 1) m = m + 1 := Nat.max_eq_left (Nat.le_succ m)
  rw [← hmax]
  exact hasCoverDimLE T hu a b hsum hE hEm

end CoordQuotient

/-! ### 5. Finite coordinates and image markers (Proposition 4.2) -/

/-- Polytope bound for words of a `[0, 1]`-valued observable whose nonzero visits are `L`-separated. -/
private lemma inFiniteUnionPolytopes_separated_word {X : Type*} [TopologicalSpace X]
    {T : X ≃ₜ X} {U : Set X} {L : ℕ} (hL : 1 ≤ L) (hU : IsTower T L U)
    {b : X → ℝ} (hb_Icc : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hb_supp : ∀ x, b x ≠ 0 → x ∈ U)
    (a : ℤ) (t : ℕ) :
    InFiniteUnionPolytopes (Nat.ceil ((t : ℝ) / (L : ℝ)))
      (Set.range fun x : X => fun k : Fin t => b ((T ^ (a + (k.val : ℤ))) x)) := by
  classical
  let m : ℕ := Nat.ceil ((t : ℝ) / (L : ℝ))
  let GoodSub : Finset (Finset (Fin t)) := Finset.univ.filter fun S => S.card ≤ m
  -- For each S with |S| ≤ m, the coordinate cube supported on S is an affine image of [0, 1]^|S|.
  let cubeOf : Finset (Fin t) → Set (Fin t → ℝ) := fun S =>
    {v : Fin t → ℝ | (∀ k, v k ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, k ∉ S → v k = 0}
  have hcube_poly : ∀ S ∈ GoodSub, IsPolytopeOfDimLE m (cubeOf S) := by
    intro S hS
    have hcard : S.card ≤ m := (Finset.mem_filter.mp hS).2
    let eS : Fin S.card ≃ {k : Fin t // k ∈ S} := S.equivFin.symm
    let f : (Fin S.card → ℝ) →ₗ[ℝ] (Fin t → ℝ) :=
      { toFun := fun y k => if hk : k ∈ S then y (eS.symm ⟨k, hk⟩) else 0
        map_add' := fun y₁ y₂ => by funext k; dsimp; split_ifs <;> simp
        map_smul' := fun c y => by funext k; dsimp; split_ifs <;> simp }
    have hEq : f.toAffineMap '' {y : Fin S.card → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} = cubeOf S := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_toAffineMap, cubeOf]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun k => ?_, fun k hk => ?_⟩
        · dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs; exact hy _; exact ⟨le_rfl, zero_le_one⟩
        · dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
          simp [hk]
      · rintro ⟨hvIcc, hv0⟩
        refine ⟨fun i => v (eS i).1, fun i => hvIcc (eS i).1, ?_⟩
        funext k
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hk
        · simp
        · exact (hv0 k hk).symm
    rw [← hEq]
    exact ((isPolytopeOfDimLE_unitCube S.card).image_affine f.toAffineMap).mono hcard
  refine ⟨GoodSub.image cubeOf, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨S, hS, rfl⟩
    exact hcube_poly S hS
  · rintro _ ⟨x, rfl⟩
    let Sx : Finset (Fin t) := Finset.univ.filter fun k : Fin t => b ((T ^ (a + (k.val : ℤ))) x) ≠ 0
    -- Distinct elements of Sx are at least L apart, so Sx.card ≤ ceil(t / L).
    have hsep : ∀ k₁ ∈ Sx, ∀ k₂ ∈ Sx, k₁.val < k₂.val → L ≤ k₂.val - k₁.val := by
      intro k₁ hk₁ k₂ hk₂ hlt
      by_contra hltL
      push Not at hltL
      have hm₁ : (T ^ (a + (k₁.val : ℤ))) x ∈ U := hb_supp _ (Finset.mem_filter.mp hk₁).2
      have hm₂ : (T ^ (a + (k₂.val : ℤ))) x ∈ U := hb_supp _ (Finset.mem_filter.mp hk₂).2
      have hEq : (T : X → X)^[k₂.val - k₁.val] ((T ^ (a + (k₁.val : ℤ))) x) =
          (T ^ (a + (k₂.val : ℤ))) x := by
        rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
        congr 2
        omega
      exact Set.disjoint_left.mp (hU (k₂.val - k₁.val) (by omega) hltL) hm₂ ⟨_, hm₁, hEq⟩
    -- Partition Fin t into buckets k.val / L; each bucket contains at most one element of Sx!
    have hcard_Sx : Sx.card ≤ m := by
      have hinj : Set.InjOn (fun k : Fin t => k.val / L) (Sx : Set (Fin t)) := by
        intro k₁ hk₁ k₂ hk₂ hdiv
        dsimp only at hdiv
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hgap := hsep k₁ hk₁ k₂ hk₂ hlt
          have h1 : k₁.val / L < k₂.val / L := by
            have := Nat.div_le_div_right (c := L) (show k₁.val + L ≤ k₂.val by omega)
            rw [Nat.add_div_right _ (by omega)] at this
            omega
          omega
        · have hgap := hsep k₂ hk₂ k₁ hk₁ hlt
          have h1 : k₂.val / L < k₁.val / L := by
            have := Nat.div_le_div_right (c := L) (show k₂.val + L ≤ k₁.val by omega)
            rw [Nat.add_div_right _ (by omega)] at this
            omega
          omega
      have hmaps : Set.MapsTo (fun k : Fin t => k.val / L) (Sx : Set (Fin t))
          ((Finset.range m) : Set ℕ) := by
        intro k _
        rw [Finset.mem_coe, Finset.mem_range]
        have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : ((k.val / L : ℕ) : ℝ) < (t : ℝ) / (L : ℝ) := by
          have hdiv : (k.val / L) * L ≤ k.val := Nat.div_mul_le_self k.val L
          have hlt_t : ((k.val / L : ℕ) : ℝ) * (L : ℝ) < (t : ℝ) := by
            have : (k.val / L) * L < t := lt_of_le_of_lt hdiv k.isLt
            exact_mod_cast this
          exact (lt_div_iff₀ hL_pos).mpr hlt_t
        have h2 : (t : ℝ) / (L : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
        exact Nat.cast_lt.mp (lt_of_lt_of_le h1 h2)
      calc
        Sx.card ≤ (Finset.range m).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = m := Finset.card_range m
    have hSx_mem : Sx ∈ GoodSub := Finset.mem_filter.mpr ⟨Finset.mem_univ Sx, hcard_Sx⟩
    refine Set.mem_iUnion₂.mpr ⟨cubeOf Sx, Finset.mem_image_of_mem cubeOf hSx_mem, ?_⟩
    refine ⟨fun k => hb_Icc _, fun k hk => ?_⟩
    by_contra hne
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)

/-- Polytope bound for length-`t` words of a level function `ξ` driven by an `L_c`-tower `V = {c > 0}`. -/
private lemma inFiniteUnionPolytopes_level_word {X : Type*} [TopologicalSpace X]
    {T : X ≃ₜ X} {c ξ : X → ℝ} {L_c : ℕ} (hLc : 1 ≤ L_c)
    (hV_tower : IsTower T L_c {x : X | 0 < c x})
    (hc_nn : ∀ x, 0 ≤ c x)
    {R : ℝ} (hR : 0 < R) (hξ_bdd : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) R)
    (hξ_rec : ∀ x, ξ (T x) = (1 - c (T x)) * (ξ x + 1))
    {t : ℕ} (ht : 1 ≤ t) :
    InFiniteUnionPolytopes (1 + Nat.ceil (((t - 1 : ℕ) : ℝ) / (L_c : ℝ)))
      (Set.range fun x : X => fun k : Fin t => ξ ((T ^ (k.val : ℤ)) x)) := by
  classical
  let m : ℕ := Nat.ceil (((t - 1 : ℕ) : ℝ) / (L_c : ℝ))
  let GoodSub : Finset (Finset (Fin t)) :=
    Finset.univ.filter fun S => (⟨0, by omega⟩ : Fin t) ∈ S ∧ S.card ≤ 1 + m
  -- For each S ∈ GoodSub, define the affine map sending initial/reset values y : Fin S.card → [0, 1]
  -- to the length-t trajectory where ξ increases by +1 between consecutive elements of S.
  let anchorOf (S : Finset (Fin t)) (h0 : (⟨0, by omega⟩ : Fin t) ∈ S) (k : Fin t) : Fin t :=
    (S.filter fun i => i.val ≤ k.val).max' ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨h0, Nat.zero_le _⟩⟩
  have hanchor_mem : ∀ S h0 k, anchorOf S h0 k ∈ S := fun S h0 k =>
    (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
  have hanchor_le : ∀ S h0 k, (anchorOf S h0 k).val ≤ k.val := fun S h0 k =>
    (Finset.mem_filter.mp (Finset.max'_mem (S.filter fun i => i.val ≤ k.val)
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨h0, Nat.zero_le _⟩⟩)).2
  let affOf (S : Finset (Fin t)) (h0 : (⟨0, by omega⟩ : Fin t) ∈ S) :
      (Fin S.card → ℝ) →ᵃ[ℝ] (Fin t → ℝ) :=
    let eS : Fin S.card ≃ {i : Fin t // i ∈ S} := S.equivFin.symm
    { toFun := fun y k =>
        R * y (eS.symm ⟨anchorOf S h0 k, hanchor_mem S h0 k⟩) +
          ((k.val - (anchorOf S h0 k).val : ℕ) : ℝ)
      linear :=
        { toFun := fun y k => R * y (eS.symm ⟨anchorOf S h0 k, hanchor_mem S h0 k⟩)
          map_add' := fun y₁ y₂ => by funext k; dsimp; ring
          map_smul' := fun r y => by funext k; dsimp; ring }
      map_vadd' := fun y₁ y₂ => by funext k; dsimp; ring }
  let polyOf : Finset (Fin t) → Set (Fin t → ℝ) := fun S =>
    if h0 : (⟨0, by omega⟩ : Fin t) ∈ S then
      affOf S h0 '' {y : Fin S.card → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}
    else ∅
  refine ⟨GoodSub.image polyOf, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨S, hS, rfl⟩
    obtain ⟨h0, hcard⟩ := (Finset.mem_filter.mp hS).2
    dsimp only [polyOf]
    simp only [h0, ↓reduceDIte]
    exact ((isPolytopeOfDimLE_unitCube S.card).image_affine (affOf S h0)).mono hcard
  · rintro _ ⟨x, rfl⟩
    let Spos : Finset (Fin t) := Finset.univ.filter fun k : Fin t =>
      0 < k.val ∧ 0 < c ((T ^ (k.val : ℤ)) x)
    let Sx : Finset (Fin t) := insert ⟨0, by omega⟩ Spos
    -- Distinct elements of Spos are at least L_c apart, so Spos.card ≤ ceil((t - 1) / L_c).
    have hsep : ∀ k₁ ∈ Spos, ∀ k₂ ∈ Spos, k₁.val < k₂.val → L_c ≤ k₂.val - k₁.val := by
      intro k₁ hk₁ k₂ hk₂ hlt
      by_contra hltL
      push Not at hltL
      have hm₁ : (T ^ (k₁.val : ℤ)) x ∈ {z : X | 0 < c z} := (Finset.mem_filter.mp hk₁).2.2
      have hm₂ : (T ^ (k₂.val : ℤ)) x ∈ {z : X | 0 < c z} := (Finset.mem_filter.mp hk₂).2.2
      have hEq : (T : X → X)^[k₂.val - k₁.val] ((T ^ (k₁.val : ℤ)) x) = (T ^ (k₂.val : ℤ)) x := by
        rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
        congr 2; omega
      exact Set.disjoint_left.mp (hV_tower (k₂.val - k₁.val) (by omega) hltL) hm₂ ⟨_, hm₁, hEq⟩
    have hcard_Spos : Spos.card ≤ m := by
      have hinj : Set.InjOn (fun k : Fin t => (k.val - 1) / L_c) (Spos : Set (Fin t)) := by
        intro k₁ hk₁ k₂ hk₂ hdiv
        dsimp only at hdiv
        have hk₁_pos : 0 < k₁.val := (Finset.mem_filter.mp hk₁).2.1
        have hk₂_pos : 0 < k₂.val := (Finset.mem_filter.mp hk₂).2.1
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hgap := hsep k₁ hk₁ k₂ hk₂ hlt
          have h1 : (k₁.val - 1) / L_c < (k₂.val - 1) / L_c := by
            have := Nat.div_le_div_right (c := L_c) (show (k₁.val - 1) + L_c ≤ k₂.val - 1 by omega)
            rw [Nat.add_div_right _ (by omega)] at this
            omega
          omega
        · have hgap := hsep k₂ hk₂ k₁ hk₁ hlt
          have h1 : (k₂.val - 1) / L_c < (k₁.val - 1) / L_c := by
            have := Nat.div_le_div_right (c := L_c) (show (k₂.val - 1) + L_c ≤ k₁.val - 1 by omega)
            rw [Nat.add_div_right _ (by omega)] at this
            omega
          omega
      have hmaps : Set.MapsTo (fun k : Fin t => (k.val - 1) / L_c) (Spos : Set (Fin t))
          ((Finset.range m) : Set ℕ) := by
        intro k hk
        have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2.1
        rw [Finset.mem_coe, Finset.mem_range]
        have hLc_pos : (0 : ℝ) < (L_c : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (((k.val - 1) / L_c : ℕ) : ℝ) < ((t - 1 : ℕ) : ℝ) / (L_c : ℝ) := by
          have hdiv : ((k.val - 1) / L_c) * L_c ≤ k.val - 1 := Nat.div_mul_le_self _ _
          have hlt_t : (((k.val - 1) / L_c : ℕ) : ℝ) * (L_c : ℝ) < ((t - 1 : ℕ) : ℝ) := by
            have : ((k.val - 1) / L_c) * L_c < t - 1 := by omega
            exact_mod_cast this
          exact (lt_div_iff₀ hLc_pos).mpr hlt_t
        have h2 : ((t - 1 : ℕ) : ℝ) / (L_c : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
        exact Nat.cast_lt.mp (lt_of_lt_of_le h1 h2)
      calc
        Spos.card ≤ (Finset.range m).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = m := Finset.card_range m
    have h0Sx : (⟨0, by omega⟩ : Fin t) ∈ Sx := Finset.mem_insert_self _ _
    have hSx_card : Sx.card ≤ 1 + m := by
      have hle : Sx.card ≤ Spos.card + 1 := Finset.card_insert_le _ Spos
      omega
    have hSx_mem : Sx ∈ GoodSub := Finset.mem_filter.mpr ⟨Finset.mem_univ Sx, h0Sx, hSx_card⟩
    refine Set.mem_iUnion₂.mpr ⟨polyOf Sx, Finset.mem_image_of_mem polyOf hSx_mem, ?_⟩
    dsimp only [polyOf]
    simp only [h0Sx, ↓reduceDIte]
    let eS : Fin Sx.card ≃ {i : Fin t // i ∈ Sx} := Sx.equivFin.symm
    let y : Fin Sx.card → ℝ := fun i => ξ ((T ^ ((eS i).1.val : ℤ)) x) / R
    refine ⟨y, fun i => ⟨div_nonneg (hξ_bdd _).1 (le_of_lt hR), (div_le_one hR).mpr (hξ_bdd _).2⟩, ?_⟩
    -- Prove by induction on d = k.val - (anchorOf Sx h0Sx k).val that ξ(T^k x) = ξ(T^anchor x) + d.
    have hstep_add : ∀ (a₀ d : ℕ) (h : a₀ + d < t),
        (∀ j : ℕ, a₀ < j → j ≤ a₀ + d → c ((T ^ (j : ℤ)) x) = 0) →
        ξ ((T ^ ((a₀ + d : ℕ) : ℤ)) x) = ξ ((T ^ (a₀ : ℤ)) x) + (d : ℝ) := by
      intro a₀ d
      induction d with
      | zero => intro _ _; simp
      | succ d ih =>
        intro h hzero
        have hstep : (T ^ ((a₀ + (d + 1) : ℕ) : ℤ)) x = T ((T ^ ((a₀ + d : ℕ) : ℤ)) x) := by
          change _ = (T ^ (1 : ℤ)) ((T ^ ((a₀ + d : ℕ) : ℤ)) x)
          rw [← Homeomorph.mul_apply, ← zpow_add]
          congr 2; push_cast; ring
        have hc0 : c (T ((T ^ ((a₀ + d : ℕ) : ℤ)) x)) = 0 := by
          rw [← hstep]
          exact hzero (a₀ + d + 1) (by omega) (by omega)
        rw [hstep, hξ_rec, hc0, sub_zero, one_mul, ih (by omega) (fun j h1 h2 => hzero j h1 (by omega))]
        push_cast; ring
    funext k
    dsimp only [affOf, AffineMap.coe_mk, y]
    have heval : R * (ξ ((T ^ ((eS (eS.symm ⟨anchorOf Sx h0Sx k, hanchor_mem Sx h0Sx k⟩)).1.val : ℤ)) x) / R) =
        ξ ((T ^ ((anchorOf Sx h0Sx k).val : ℤ)) x) := by
      simp only [Equiv.apply_symm_apply]
      field_simp
    rw [heval]
    let a₀ : ℕ := (anchorOf Sx h0Sx k).val
    have ha₀_le : a₀ ≤ k.val := hanchor_le Sx h0Sx k
    have hzero : ∀ j : ℕ, a₀ < j → j ≤ k.val → c ((T ^ (j : ℤ)) x) = 0 := by
      intro j hj1 hj2
      have hnot_pos : ¬ (0 < c ((T ^ (j : ℤ)) x)) := by
        intro hpos
        have hj_lt : j < t := by omega
        have hj_Sx : (⟨j, hj_lt⟩ : Fin t) ∈ Sx :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_of_le_of_lt (Nat.zero_le a₀) hj1, hpos⟩)
        have hj_filt : (⟨j, hj_lt⟩ : Fin t) ∈ Sx.filter fun i => i.val ≤ k.val :=
          Finset.mem_filter.mpr ⟨hj_Sx, hj2⟩
        have hle_max : (⟨j, hj_lt⟩ : Fin t) ≤ anchorOf Sx h0Sx k := Finset.le_max' _ _ hj_filt
        have : j ≤ a₀ := hle_max
        omega
      exact le_antisymm (le_of_not_gt hnot_pos) (hc_nn _)
    have hsum_eq : a₀ + (k.val - a₀) = k.val := by omega
    have hres := hstep_add a₀ (k.val - a₀) (by omega) (fun j h1 h2 => hzero j h1 (by omega))
    rw [hsum_eq] at hres
    exact hres.symm

/-- The restricted shift homeomorphism `σ_Z` on the compact orbit image `Set.range (orbitRecord T g)`. -/
def orbitImageShift {X : Type*} [TopologicalSpace X] {d : ℕ}
    (T : X ≃ₜ X) (g : X → Fin d → unitInterval) :
    Set.range (orbitRecord T g) ≃ₜ Set.range (orbitRecord T g) where
  toFun z := ⟨cubeShift d z.1, by
    rcases z.2 with ⟨x, hx⟩
    refine ⟨T x, ?_⟩
    rw [← hx]
    exact congrFun (orbitRecord_equivariant T g) x⟩
  invFun z := ⟨(cubeShiftHomeomorph d).symm z.1, by
    rcases z.2 with ⟨x, hx⟩
    refine ⟨T.symm x, ?_⟩
    apply (cubeShiftHomeomorph d).injective
    rw [Homeomorph.apply_symm_apply, ← hx]
    have heq := congrFun (orbitRecord_equivariant T g) (T.symm x)
    dsimp only [Function.comp_apply] at heq
    change cubeShift d (orbitRecord T g (T.symm x)) = orbitRecord T g x
    rw [← heq, T.apply_symm_apply]⟩
  left_inv z := Subtype.ext ((cubeShiftHomeomorph d).left_inv z.1)
  right_inv z := Subtype.ext ((cubeShiftHomeomorph d).right_inv z.1)
  continuous_toFun := ((continuous_cubeShift d).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((cubeShiftHomeomorph d).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Scaled product metric space `((Fin d → ℝ) × (Fin J → ℝ))` with metric
`d_Φ((u, b), (u', b')) = max ((100 / τ) * dist u u') (4 * dist b b')`. -/
private structure ScaledProd (τ : ℝ) (d J : ℕ) : Type where
  fst : Fin d → ℝ
  snd : Fin J → ℝ

private def scaledProdMap {τ : ℝ} (d J : ℕ) (p : ScaledProd τ d J) :
    (Fin d → ℝ) × (Fin J → ℝ) :=
  ((100 / τ) • p.fst, (4 : ℝ) • p.snd)

private lemma scaledProdMap_injective {τ : ℝ} (hτ : 0 < τ) (d J : ℕ) :
    Function.Injective (scaledProdMap (τ := τ) d J) := by
  intro p q hEq
  have h1 : (100 / τ) • p.fst = (100 / τ) • q.fst := congrArg Prod.fst hEq
  have h2 : (4 : ℝ) • p.snd = (4 : ℝ) • q.snd := congrArg Prod.snd hEq
  have hf : p.fst = q.fst := smul_right_injective _ (by positivity : (100 / τ : ℝ) ≠ 0) h1
  have hs : p.snd = q.snd := smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0) h2
  cases p; cases q; congr

@[instance_reducible]
private def scaledProdMetricSpace {τ : ℝ} (hτ : 0 < τ) (d J : ℕ) :
    MetricSpace (ScaledProd τ d J) :=
  MetricSpace.induced (scaledProdMap d J) (scaledProdMap_injective hτ d J) inferInstance

/-- Explicit helper constants `q`, `H`, `C_*` for Proposition 4.2, depending only on `s, C₀, d`. -/
def prop42Q (s C₀ : ℝ) (d : ℕ) : ℕ :=
  max 3 (Nat.ceil ((7 * s + C₀ + 3 + 3 * (d : ℝ)) / (((d : ℝ) - s) / 2)) + 1)

def prop42H (s C₀ : ℝ) (d : ℕ) : ℕ :=
  prop42Q s C₀ d + 4

/-- The constant `C_* = C₀ + 2 * s * H + 4` of Proposition 4.2, depending only on `s, C₀, d`. -/
def prop42Const (s C₀ : ℝ) (d : ℕ) : ℝ :=
  C₀ + 2 * s * (prop42H s C₀ d : ℝ) + 4

set_option maxHeartbeats 800000 in
/-- **Proposition 4.2 (finite coordinates and image markers):**
Let `(X, T)` be a nonempty compact metric homeomorphism with the marker property, let `d ≥ 1`,
`D : ℕ`, `0 ≤ s < a < d`, `0 ≤ C₀`, and let `A : X → Fin D → unitInterval` be continuous such that
for every `t ≥ 1`, the length-`t` orbit-word image `A^{[0, t-1]}(X)` is contained in a finite
union of polytopes of dimension at most `s * t + C₀`.
Under `CountableClosedSumDim`, for `C_* = prop42Const s C₀ d` (depending only on `s, C₀, d`) and
every integer `n ≥ 2`, there exist `Dn : ℕ`, an embedding `emb : Fin D ↪ Fin Dn`, and continuous
`w : X → Fin Dn → unitInterval` satisfying:
(i) `A` is a coordinate block of `w` (`∀ x i, w x (emb i) = A x i`);
(ii) for every `t ≥ 1`, `w^{[0, t-1]}(X)` is contained in a finite union of polytopes of dimension
     at most `a * t + C_*`;
(iii) for every continuous `H₀ : Set.range A → Fin d → unitInterval` and every `τ > 0`, there
      exists continuous `G : Set.range w → Fin d → unitInterval` such that `g = G ∘ w` satisfies
      `|(g x j : ℝ) - (H₀ ⟨A x, _⟩ j : ℝ)| < τ` everywhere and the compact orbit image
      `(g^ℤ(X), σ)` admits a nonempty open `n`-marker. -/
theorem exists_finite_coords_image_marker {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T)
    {d D : ℕ} (hd : 1 ≤ d) {s a C₀ : ℝ}
    (hs0 : 0 ≤ s) (hsa : s < a) (had : a < (d : ℝ)) (hC₀ : 0 ≤ C₀)
    {A : X → Fin D → unitInterval} (hA_cont : Continuous A)
    (hA_poly : ∀ t : ℕ, 1 ≤ t → ∃ m : ℕ, (m : ℝ) ≤ s * (t : ℝ) + C₀ ∧
      InFiniteUnionPolytopes m
        (Set.range fun x : X => fun p : Fin t × Fin D => (A ((T : X → X)^[p.1.val] x) p.2 : ℝ)))
    (hsum : CountableClosedSumDim.{0})
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Dn : ℕ) (emb : Fin D ↪ Fin Dn) (w : X → Fin Dn → unitInterval),
      Continuous w ∧
      (∀ (x : X) (i : Fin D), w x (emb i) = A x i) ∧
      (∀ t : ℕ, 1 ≤ t → ∃ m : ℕ, (m : ℝ) ≤ a * (t : ℝ) + prop42Const s C₀ d ∧
        InFiniteUnionPolytopes m
          (Set.range fun x : X => fun p : Fin t × Fin Dn => (w ((T : X → X)^[p.1.val] x) p.2 : ℝ))) ∧
      (∀ (H₀ : Set.range A → Fin d → unitInterval), Continuous H₀ →
        ∀ τ : ℝ, 0 < τ →
          ∃ (G : Set.range w → Fin d → unitInterval), Continuous G ∧
            let g : X → Fin d → unitInterval := fun x => G ⟨w x, ⟨x, rfl⟩⟩
            (∀ (x : X) (j : Fin d), |(g x j : ℝ) - (H₀ ⟨A x, ⟨x, rfl⟩⟩ j : ℝ)| < τ) ∧
            ∃ W : Set (Set.range (orbitRecord T g)),
              W.Nonempty ∧ IsMarker (orbitImageShift T g) n W) := by
  classical
  -- Step 1: Constants q, v, α, M, H, C_*.
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hds_pos : 0 < (d : ℝ) - s := by linarith
  let α : ℝ := ((d : ℝ) - s) / (2 * (d : ℝ))
  have hα_pos : 0 < α := by positivity
  let q : ℕ := prop42Q s C₀ d
  have hq3 : 3 ≤ q := le_max_left 3 _
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let v : ℕ := Nat.ceil (s * ((q : ℝ) + 7) + C₀) + 2
  have hqv : α * (q : ℝ) * (d : ℝ) ≤ (q : ℝ) * (d : ℝ) - (v : ℝ) - 3 * (d : ℝ) := by
    have hq_ge : (7 * s + C₀ + 3 + 3 * (d : ℝ)) / (((d : ℝ) - s) / 2) < (q : ℝ) := by
      have h1 : Nat.ceil ((7 * s + C₀ + 3 + 3 * (d : ℝ)) / (((d : ℝ) - s) / 2)) + 1 ≤ q :=
        le_max_right 3 _
      have h2 : (7 * s + C₀ + 3 + 3 * (d : ℝ)) / (((d : ℝ) - s) / 2) ≤
          (Nat.ceil ((7 * s + C₀ + 3 + 3 * (d : ℝ)) / (((d : ℝ) - s) / 2)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((7 * s + C₀ + 3 + 3 * (d : ℝ)) / (((d : ℝ) - s) / 2)) : ℝ) + 1 ≤ (q : ℝ) := by
        exact_mod_cast h1
      linarith
    have hmul : 7 * s + C₀ + 3 + 3 * (d : ℝ) < (q : ℝ) * (((d : ℝ) - s) / 2) :=
      (div_lt_iff₀ (half_pos hds_pos)).mp hq_ge
    have hv_lt : (v : ℝ) < s * ((q : ℝ) + 7) + C₀ + 3 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ s * ((q : ℝ) + 7) + C₀ by positivity)
      dsimp only [v]
      push_cast
      linarith
    have hαqd : α * (q : ℝ) * (d : ℝ) = (q : ℝ) * (((d : ℝ) - s) / 2) := by
      dsimp only [α]; field_simp
    linarith
  let M : ℕ := Nat.floor (2 / α) + 1
  have hM_gt : 2 / α < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (2 / α)
  have hM_pos : 1 ≤ M := by dsimp only [M]; omega
  let H : ℕ := prop42H s C₀ d
  have hH_eq : H = q + 4 := rfl
  -- Step 2: Choose J, L_b, U_b, K_b, b, K, and N.
  let J : ℕ := M * (4 ^ (M - 1) * n - 1) + 1
  have hJ_gt : M * (4 ^ (M - 1) * n - 1) < J := Nat.lt_succ_self _
  have hJ_pos : 1 ≤ J := Nat.succ_pos _
  let Lb : ℕ := max (J + 2 * H + 3) (Nat.ceil (2 / (a - s)) + 1)
  have hLb_gt1 : J + 2 * H + 2 < Lb := by
    have : J + 2 * H + 3 ≤ Lb := le_max_left _ _; omega
  have hLb_pos : 1 ≤ Lb := by omega
  have hLb_inv : (1 : ℝ) / (Lb : ℝ) < (a - s) / 2 := by
    have has : 0 < a - s := sub_pos.mpr hsa
    have h1 : 2 / (a - s) < (Lb : ℝ) := by
      have hle : Nat.ceil (2 / (a - s)) + 1 ≤ Lb := le_max_right _ _
      have hle' : (Nat.ceil (2 / (a - s)) : ℝ) + 1 ≤ (Lb : ℝ) := by exact_mod_cast hle
      linarith [Nat.le_ceil (2 / (a - s))]
    have h2 : 2 < (Lb : ℝ) * (a - s) := (div_lt_iff₀ has).mp h1
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by linarith)
  obtain ⟨Ub, _, hUb_o, hUb_sw, hUb_tower⟩ := hasMarkerProperty_exists_marker hmark Lb
  obtain ⟨Ub', Nb, _, hKb_sub_Ub, hUb'_cov, _⟩ := exists_open_closure_subset_sweepOut hUb_o hUb_sw
  let Kb : Set X := closure Ub'
  have hKb_cl : IsClosed Kb := isClosed_closure
  have hKb_cov : (⋃ j ∈ Finset.Icc (-(Nb : ℤ)) (Nb : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' Kb) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (hUb'_cov ▸ Set.iUnion₂_mono fun _ _ => Set.image_mono subset_closure)
  -- Continuous bump b : X → [0, 1] with b = 1 on Kb and b = 0 outside Ub.
  obtain ⟨b_raw, hb_Ub_compl, hb_Kb, hb_range⟩ :=
    exists_continuous_zero_one_of_isClosed hUb_o.isClosed_compl hKb_cl
      (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (hKb_sub_Ub hx2))
  let b : X → ℝ := b_raw
  have hb_cont : Continuous b := b_raw.continuous
  have hb_Icc : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1 := fun x => hb_range x
  have hb_one : ∀ x ∈ Kb, b x = 1 := fun x hx => hb_Kb hx
  have hb_zero : ∀ x, x ∉ Ub → b x = 0 := fun x hx => hb_Ub_compl hx
  have hb_supp : ∀ x, b x ≠ 0 → x ∈ Ub := fun x hne => by
    by_contra hnot; exact hne (hb_zero x hnot)
  let K : Set X := {x : X | b x = 1}
  have hK_cl : IsClosed K := isClosed_eq hb_cont continuous_const
  have hKb_sub_K : Kb ⊆ K := fun x hx => hb_one x hx
  have hK_sub_Ub : K ⊆ Ub := fun x hx => hb_supp x (by rw [hx]; exact one_ne_zero)
  -- Step 3: Choose A_cut, L_c, U_c, K_c, c, V, and level function ξ.
  let N : ℕ := max 1 Nb
  have hK_cov_N : ∀ x : X, ∃ j : ℤ, |j| ≤ (N : ℤ) ∧ (T ^ j) x ∈ K := by
    intro x
    have hx : x ∈ ⋃ j ∈ Finset.Icc (-(Nb : ℤ)) (Nb : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' Kb := by
      rw [hKb_cov]; exact Set.mem_univ x
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_image] at hx
    rcases hx with ⟨j, ⟨hj1, hj2⟩, y, hyKb, hyEq⟩
    refine ⟨-j, ?_, ?_⟩
    · rw [abs_neg, abs_le]; have : Nb ≤ N := le_max_right 1 Nb; omega
    · have : (T ^ (-j)) x = y := by
        apply (T ^ j).injective
        rw [hyEq, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
      rw [this]
      exact hKb_sub_K hyKb
  let Acut : ℕ := q + J
  let Lc : ℕ := max (2 * Acut + 2 * N + 4) (Nat.ceil (2 / (a - s)) + 1)
  have hLc_gt1 : 2 * Acut + 2 * N + 3 < Lc := by
    have : 2 * Acut + 2 * N + 4 ≤ Lc := le_max_left _ _; omega
  have hLc_pos : 1 ≤ Lc := by omega
  have hLc_inv : (1 : ℝ) / (Lc : ℝ) < (a - s) / 2 := by
    have has : 0 < a - s := sub_pos.mpr hsa
    have h1 : 2 / (a - s) < (Lc : ℝ) := by
      have hle : Nat.ceil (2 / (a - s)) + 1 ≤ Lc := le_max_right _ _
      have hle' : (Nat.ceil (2 / (a - s)) : ℝ) + 1 ≤ (Lc : ℝ) := by exact_mod_cast hle
      linarith [Nat.le_ceil (2 / (a - s))]
    have h2 : 2 < (Lc : ℝ) * (a - s) := (div_lt_iff₀ has).mp h1
    exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by linarith)
  obtain ⟨Uc, _, hUc_o, hUc_sw, hUc_tower⟩ := hasMarkerProperty_exists_marker hmark Lc
  obtain ⟨Uc', Nc, _, hKc_sub_Uc, hUc'_cov, _⟩ := exists_open_closure_subset_sweepOut hUc_o hUc_sw
  let Kc : Set X := closure Uc'
  have hKc_cl : IsClosed Kc := isClosed_closure
  have hKc_cov : (⋃ j ∈ Finset.Icc (-(Nc : ℤ)) (Nc : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' Kc) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (hUc'_cov ▸ Set.iUnion₂_mono fun _ _ => Set.image_mono subset_closure)
  obtain ⟨c_raw, hc_Uc_compl, hc_Kc, hc_range⟩ :=
    exists_continuous_zero_one_of_isClosed hUc_o.isClosed_compl hKc_cl
      (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (hKc_sub_Uc hx2))
  let c : X → ℝ := c_raw
  have hc_cont : Continuous c := c_raw.continuous
  have hc_Icc : ∀ x, c x ∈ Set.Icc (0 : ℝ) 1 := fun x => hc_range x
  have hc_one : ∀ x ∈ Kc, c x = 1 := fun x hx => hc_Kc hx
  have hc_zero : ∀ x, x ∉ Uc → c x = 0 := fun x hx => hc_Uc_compl hx
  let V : Set X := {x : X | 0 < c x}
  have hV_open : IsOpen V := isOpen_lt continuous_const hc_cont
  have hKc_sub_V : Kc ⊆ V := fun x hx => by change 0 < c x; rw [hc_one x hx]; exact one_pos
  have hV_sub_Uc : V ⊆ Uc := fun x hx => by
    by_contra hnot; have := hc_zero x hnot; linarith [show 0 < c x from hx]
  have hV_tower : IsTower T Lc V := isTower_mono le_rfl hV_sub_Uc hUc_tower
  have h1mc_cont : Continuous (fun x => 1 - c x) := continuous_const.sub hc_cont
  obtain ⟨ξ, hξ_cont, ⟨Bξ, hBξ⟩, hξ_rec, hξ_lin⟩ := exists_levelFunction (T := T) (K := Kc) (W := V)
    ⟨Nc, hKc_cov⟩ h1mc_cont
    (fun x => ⟨sub_nonneg.mpr (hc_Icc x).2, by linarith [(hc_Icc x).1]⟩)
    (fun x hx => by rw [hc_one x hx, sub_self])
    (fun x hx => by
      have hc0 : c x = 0 := le_antisymm (le_of_not_gt hx) (hc_Icc x).1
      rw [hc0, sub_zero])
  let R : ℝ := max 1 Bξ
  have hR_ge1 : 1 ≤ R := le_max_left 1 Bξ
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have hξ_R : ∀ x, ξ x ∈ Set.Icc (0 : ℝ) R := fun x =>
    ⟨(hBξ x).1, (hBξ x).2.trans (le_max_right 1 Bξ)⟩
  -- Step 4: Pack w(x) = (A^{[-H, H]}(x), b^{[-H, J + H]}(x), R⁻¹ * ξ(x)) into Fin Dn → unitInterval.
  let lenA : ℕ := 2 * H + 1
  let lenB : ℕ := J + 2 * H + 1
  let WIdx : Type := (Fin lenA × Fin D) ⊕ Fin lenB ⊕ Fin 1
  let eW : WIdx ≃ Fin (Fintype.card WIdx) := Fintype.equivFin WIdx
  let Dn : ℕ := Fintype.card WIdx
  let wRaw : X → WIdx → unitInterval := fun x idx =>
    match idx with
    | Sum.inl (k, i) => A ((T ^ ((k.val : ℤ) - (H : ℤ))) x) i
    | Sum.inr (Sum.inl k) => ⟨b ((T ^ ((k.val : ℤ) - (H : ℤ))) x), hb_Icc _⟩
    | Sum.inr (Sum.inr _) => ⟨ξ x / R, div_nonneg (hξ_R x).1 (le_of_lt hR_pos), (div_le_one hR_pos).mpr (hξ_R x).2⟩
  let w : X → Fin Dn → unitInterval := fun x j => wRaw x (eW.symm j)
  let emb : Fin D ↪ Fin Dn :=
    { toFun := fun i => eW (Sum.inl (⟨H, by dsimp [lenA]; omega⟩, i))
      inj' := fun i₁ i₂ hEq => by
        have h1 := eW.injective hEq
        cases h1
        rfl }
  have hw_cont : Continuous w := by
    refine continuous_pi fun j => ?_
    dsimp only [w]
    cases hidx : eW.symm j with
    | inl ki =>
      exact (continuous_apply ki.2).comp (hA_cont.comp (T ^ ((ki.1.val : ℤ) - (H : ℤ))).continuous)
    | inr r =>
      cases r with
      | inl k => exact (hb_cont.comp (T ^ ((k.val : ℤ) - (H : ℤ))).continuous).subtype_mk _
      | inr _ => exact (hξ_cont.div_const R).subtype_mk _
  have hw_emb : ∀ (x : X) (i : Fin D), w x (emb i) = A x i := by
    intro x i
    show wRaw x (eW.symm (eW (Sum.inl (⟨H, by dsimp [lenA]; omega⟩, i)))) = A x i
    rw [Equiv.symm_apply_apply]
    dsimp only [wRaw]
    have h0 : ((H : ℤ) - (H : ℤ)) = 0 := sub_self _
    rw [h0, zpow_zero, Homeomorph.one_apply]
  refine ⟨Dn, emb, w, hw_cont, hw_emb, ?_, ?_⟩
  · -- Step 5: Polytope dimension growth bound (ii) for w^{[0, t-1]}(X).
    intro t ht
    -- A-word of length t + 2*H (shifted by T^(-H), same image since T is surjective).
    obtain ⟨mA, hmA_le, hmA_poly⟩ := hA_poly (t + 2 * H) (by omega)
    have hA_shifted : InFiniteUnionPolytopes mA
        (Set.range fun x : X => fun p : Fin (t + 2 * H) × Fin D =>
          (A ((T ^ ((p.1.val : ℤ) - (H : ℤ))) x) p.2 : ℝ)) := by
      have hEq : (Set.range fun x : X => fun p : Fin (t + 2 * H) × Fin D =>
          (A ((T ^ ((p.1.val : ℤ) - (H : ℤ))) x) p.2 : ℝ)) =
          Set.range fun x : X => fun p : Fin (t + 2 * H) × Fin D =>
            (A ((T : X → X)^[p.1.val] x) p.2 : ℝ) := by
        ext f
        simp only [Set.mem_range]
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨(T ^ (-(H : ℤ))) x, funext fun ⟨k, i⟩ => ?_⟩
          refine congrArg (fun z => (A z i : ℝ)) ?_
          rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
          exact congrArg (fun m : ℤ => (T ^ m) x) (by ring)
        · rintro ⟨x, rfl⟩
          refine ⟨(T ^ (H : ℤ)) x, funext fun ⟨k, i⟩ => ?_⟩
          refine congrArg (fun z => (A z i : ℝ)) ?_
          rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
          exact congrArg (fun m : ℤ => (T ^ m) x) (by ring)
      rwa [hEq]
    -- b-word of length t + J + 2*H.
    let mB : ℕ := Nat.ceil (((t + J + 2 * H : ℕ) : ℝ) / (Lb : ℝ))
    have hB_poly := inFiniteUnionPolytopes_separated_word hLb_pos hUb_tower hb_Icc hb_supp
      (-(H : ℤ)) (t + J + 2 * H)
    -- ξ-word of length t.
    let mξ : ℕ := 1 + Nat.ceil (((t - 1 : ℕ) : ℝ) / (Lc : ℝ))
    have hξ_poly := inFiniteUnionPolytopes_level_word hLc_pos hV_tower (fun x => (hc_Icc x).1)
      hR_pos hξ_R hξ_rec ht
    -- Product of the three blocks.
    have hprod_all := (hA_shifted.prod (hB_poly.prod hξ_poly))
    -- Linear map from the 3-block product into Fin t × Fin Dn → ℝ (repetition + R⁻¹ rescaling).
    let SrcIdx : Type := (Fin (t + 2 * H) × Fin D) ⊕ (Fin (t + J + 2 * H) ⊕ Fin t)
    let L : (SrcIdx → ℝ) →ₗ[ℝ] (Fin t × Fin Dn → ℝ) :=
      { toFun := fun z ⟨j, idx⟩ =>
          match eW.symm idx with
          | Sum.inl (k, i) => z (Sum.inl (⟨j.val + k.val, by dsimp [lenA] at k; omega⟩, i))
          | Sum.inr (Sum.inl k) => z (Sum.inr (Sum.inl ⟨j.val + k.val, by dsimp [lenB] at k; omega⟩))
          | Sum.inr (Sum.inr _) => R⁻¹ * z (Sum.inr (Sum.inr j))
        map_add' := fun z₁ z₂ => by
          funext ⟨j, idx⟩; dsimp
          cases eW.symm idx with
          | inl _ => rfl
          | inr r => cases r with | inl _ => rfl | inr _ => ring
        map_smul' := fun r z => by
          funext ⟨j, idx⟩; dsimp
          cases eW.symm idx with
          | inl _ => rfl
          | inr r' => cases r' with | inl _ => rfl | inr _ => ring }
    have hsub_img :
        (Set.range fun x : X => fun p : Fin t × Fin Dn => (w ((T : X → X)^[p.1.val] x) p.2 : ℝ)) ⊆
        L.toAffineMap ''
          ((fun p => Sum.elim p.1 p.2) ''
            ((Set.range fun x : X => fun p : Fin (t + 2 * H) × Fin D =>
                (A ((T ^ ((p.1.val : ℤ) - (H : ℤ))) x) p.2 : ℝ)) ×ˢ
             ((fun p => Sum.elim p.1 p.2) ''
               ((Set.range fun x : X => fun k : Fin (t + J + 2 * H) =>
                   b ((T ^ (-(H : ℤ) + (k.val : ℤ))) x)) ×ˢ
                (Set.range fun x : X => fun k : Fin t => ξ ((T ^ (k.val : ℤ)) x)))))) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨Sum.elim
        (fun p : Fin (t + 2 * H) × Fin D => (A ((T ^ ((p.1.val : ℤ) - (H : ℤ))) x) p.2 : ℝ))
        (Sum.elim
          (fun k : Fin (t + J + 2 * H) => b ((T ^ (-(H : ℤ) + (k.val : ℤ))) x))
          (fun k : Fin t => ξ ((T ^ (k.val : ℤ)) x))),
        ⟨(_, _), ⟨⟨x, rfl⟩, ⟨(_, _), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩⟩, rfl⟩, ?_⟩
      funext ⟨j, idx⟩
      dsimp only [LinearMap.coe_toAffineMap, L, LinearMap.coe_mk, AddHom.coe_mk, w]
      cases hidx : eW.symm idx with
      | inl ki =>
        dsimp only [wRaw, Sum.elim_inl]
        refine congrArg (fun z => (A z ki.2 : ℝ)) ?_
        rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
        congr 2; push_cast; ring
      | inr r =>
        cases r with
        | inl k =>
          dsimp only [wRaw, Sum.elim_inr, Sum.elim_inl]
          refine congrArg b ?_
          rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
          congr 2; push_cast; ring
        | inr u =>
          dsimp only [wRaw, Sum.elim_inr]
          rw [← zpow_apply_iterate, div_eq_inv_mul]
    refine ⟨mA + (mB + mξ), ?_, (hprod_all.image_affine L.toAffineMap).subset hsub_img⟩
    -- Check dimension bound: mA + mB + mξ ≤ a * t + C_*.
    have hmB_lt : (mB : ℝ) < ((t + J + 2 * H : ℕ) : ℝ) / (Lb : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmξ_lt : (mξ : ℝ) < 1 + ((t - 1 : ℕ) : ℝ) / (Lc : ℝ) + 1 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ ((t - 1 : ℕ) : ℝ) / (Lc : ℝ) by positivity)
      dsimp only [mξ]; push_cast; linarith
    have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
    have hJH_lt : ((J + 2 * H : ℕ) : ℝ) / (Lb : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (by omega : J + 2 * H < Lb)
    have hsplitB : ((t + J + 2 * H : ℕ) : ℝ) / (Lb : ℝ) =
        (t : ℝ) / (Lb : ℝ) + ((J + 2 * H : ℕ) : ℝ) / (Lb : ℝ) := by
      push_cast; ring
    have hLbt : (t : ℝ) / (Lb : ℝ) ≤ ((a - s) / 2) * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hLb_inv) (Nat.cast_nonneg t)
      simpa [div_eq_mul_inv, mul_comm] using this
    have hLct : ((t - 1 : ℕ) : ℝ) / (Lc : ℝ) ≤ ((a - s) / 2) * (t : ℝ) := by
      have h1 : ((t - 1 : ℕ) : ℝ) / (Lc : ℝ) ≤ (t : ℝ) / (Lc : ℝ) :=
        div_le_div_of_nonneg_right ht1_le (Nat.cast_nonneg Lc)
      have h2 := mul_le_mul_of_nonneg_right (le_of_lt hLc_inv) (Nat.cast_nonneg t)
      have h2' : (t : ℝ) / (Lc : ℝ) ≤ ((a - s) / 2) * (t : ℝ) := by
        simpa [div_eq_mul_inv, mul_comm] using h2
      linarith
    have hmA_cast : (mA : ℝ) ≤ s * (t : ℝ) + 2 * s * (H : ℝ) + C₀ := by
      have : s * ((t + 2 * H : ℕ) : ℝ) + C₀ = s * (t : ℝ) + 2 * s * (H : ℝ) + C₀ := by push_cast; ring
      linarith
    dsimp only [prop42Const]
    push_cast
    linarith
  · -- Step 6: Given H₀ ∈ C(A(X), [0, 1]^d) and τ > 0, build G ∈ C(w(X), [0, 1]^d) with marker!
    intro H₀ hH₀_cont τ hτ
    let h₀ : X → Fin d → ℝ := fun x j => (H₀ ⟨A x, ⟨x, rfl⟩⟩ j : ℝ)
    have hh₀_cont : Continuous h₀ := continuous_pi fun j =>
      continuous_subtype_val.comp ((continuous_apply j).comp
        (hH₀_cont.comp (hA_cont.subtype_mk (fun x => ⟨x, rfl⟩))))
    let BJ : X → Fin J → ℝ := fun x k => b ((T ^ (k.val : ℤ)) x)
    have hBJ_cont : Continuous BJ := continuous_pi fun k =>
      hb_cont.comp (T ^ (k.val : ℤ)).continuous
    -- Apply Lemma 4.1 to u₀ = A (on [-3, q + 3]) and u₁ = b (on [-3, J + q + 3]).
    let D₂ : Fin 2 → ℕ := ![D, 1]
    let u₂ : (j : Fin 2) → X → Fin (D₂ j) → ℝ := fun j =>
      match j with
      | ⟨0, _⟩ => fun x i => (A x i : ℝ)
      | ⟨1, _⟩ => fun x _ => b x
    have hu₂_cont : ∀ j : Fin 2, Continuous (u₂ j) := fun j => by
      fin_cases j
      · exact continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp hA_cont)
      · exact continuous_pi fun _ => hb_cont
    let a₂ : Fin 2 → ℤ := ![-3, -3]
    let b₂ : Fin 2 → ℤ := ![(q : ℤ) + 3, (J : ℤ) + (q : ℤ) + 3]
    let QI := CoordQuotient T u₂ a₂ b₂
    have : CompactSpace QI := CoordQuotient.compactSpace T hu₂_cont a₂ b₂
    let π : UnitSuspension T → QI := CoordQuotient.proj T u₂ a₂ b₂
    have hπ_cont : Continuous π := CoordQuotient.continuous_proj T hu₂_cont a₂ b₂
    have hπ_surj : Function.Surjective π := CoordQuotient.proj_surjective T u₂ a₂ b₂
    -- Bound dim Q_I ≤ v via Lemma 4.1.
    have hQI_dim : HasCoverDimLE QI v := by
      obtain ⟨mA₀, hmA₀_le, hmA₀_poly⟩ := hA_poly (q + 7) (by omega)
      have hA₀_shifted : InFiniteUnionPolytopes mA₀
          (Set.range fun x : X => fun p : Fin (q + 7) × Fin D =>
            (A ((T ^ (-3 + (p.1.val : ℤ))) x) p.2 : ℝ)) := by
        have hEq : (Set.range fun x : X => fun p : Fin (q + 7) × Fin D =>
            (A ((T ^ (-3 + (p.1.val : ℤ))) x) p.2 : ℝ)) =
            Set.range fun x : X => fun p : Fin (q + 7) × Fin D =>
              (A ((T : X → X)^[p.1.val] x) p.2 : ℝ) := by
          ext f
          simp only [Set.mem_range]
          constructor
          · rintro ⟨x, rfl⟩
            refine ⟨(T ^ (-3 : ℤ)) x, funext fun ⟨k, i⟩ => ?_⟩
            refine congrArg (fun z => (A z i : ℝ)) ?_
            rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
            exact congrArg (fun m : ℤ => (T ^ m) x) (by ring)
          · rintro ⟨x, rfl⟩
            refine ⟨(T ^ (3 : ℤ)) x, funext fun ⟨k, i⟩ => ?_⟩
            refine congrArg (fun z => (A z i : ℝ)) ?_
            rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
            exact congrArg (fun m : ℤ => (T ^ m) x) (by ring)
        rwa [hEq]
      have hB₀_poly : InFiniteUnionPolytopes 1
          (Set.range fun x : X => fun k : Fin (J + q + 7) => b ((T ^ (-3 + (k.val : ℤ))) x)) := by
        have hceil1 : Nat.ceil (((J + q + 7 : ℕ) : ℝ) / (Lb : ℝ)) ≤ 1 := by
          refine Nat.ceil_le.mpr ?_
          rw [Nat.cast_one, div_le_one (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast (by omega : J + q + 7 ≤ Lb)
        exact (inFiniteUnionPolytopes_separated_word hLb_pos hUb_tower hb_Icc hb_supp (-3) (J + q + 7)).mono hceil1
      have hprod₀ := hA₀_shifted.prod hB₀_poly
      let L₀ : ((Fin (q + 7) × Fin D) ⊕ Fin (J + q + 7) → ℝ) →ₗ[ℝ] (BlockIdx D₂ a₂ b₂ → ℝ) :=
        { toFun := fun z ⟨j, k, i⟩ =>
            match j with
            | ⟨0, _⟩ => z (Sum.inl (⟨k.val, by have := k.isLt; dsimp [a₂, b₂] at this; omega⟩, i))
            | ⟨1, _⟩ => z (Sum.inr ⟨k.val, by have := k.isLt; dsimp [a₂, b₂] at this; omega⟩)
          map_add' := fun _ _ => by funext ⟨j, k, i⟩; fin_cases j <;> rfl
          map_smul' := fun _ _ => by funext ⟨j, k, i⟩; fin_cases j <;> rfl }
      have hE_sub : Set.range (fullWord T u₂ a₂ b₂) ⊆
          L₀.toAffineMap ''
            ((fun p => Sum.elim p.1 p.2) ''
              ((Set.range fun x : X => fun p : Fin (q + 7) × Fin D =>
                  (A ((T ^ (-3 + (p.1.val : ℤ))) x) p.2 : ℝ)) ×ˢ
               (Set.range fun x : X => fun k : Fin (J + q + 7) =>
                  b ((T ^ (-3 + (k.val : ℤ))) x)))) := by
        rintro _ ⟨x, rfl⟩
        refine ⟨Sum.elim _ _, ⟨(_, _), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩, ?_⟩
        funext ⟨j, k, i⟩
        fin_cases j
        · rfl
        · rfl
      have hE_poly : InFiniteUnionPolytopes (mA₀ + 1) (Set.range (fullWord T u₂ a₂ b₂)) :=
        (hprod₀.image_affine L₀.toAffineMap).subset hE_sub
      have hdim_le : mA₀ + 1 + 1 ≤ v := by
        have hmA₀_ceil : mA₀ ≤ Nat.ceil (s * ((q : ℝ) + 7) + C₀) := by
          refine Nat.cast_le (α := ℝ).mp (hmA₀_le.trans ?_)
          have h1 : s * ((q + 7 : ℕ) : ℝ) + C₀ = s * ((q : ℝ) + 7) + C₀ := by push_cast; ring
          rw [h1]
          exact Nat.le_ceil _
        dsimp only [v]
        omega
      exact hasCoverDimLE_mono hdim_le (CoordQuotient.hasCoverDimLE_of_polytopes T hu₂_cont a₂ b₂ hsum hE_poly)
    -- Step 7: Build Φ = (h̄₀, B̄_J) into ScaledProd τ d J and show u ↦ Φ(S_u y) factors through π.
    let : MetricSpace (ScaledProd τ d J) := scaledProdMetricSpace hτ d J
    let Φ : UnitSuspension T → ScaledProd τ d J := fun y =>
      ⟨linInterp T h₀ y, linInterp T BJ y⟩
    have hΦ_cont : Continuous Φ := by
      have : Topology.IsInducing (scaledProdMap (τ := τ) d J) := ⟨rfl⟩
      rw [this.continuous_iff]
      exact ((continuous_linInterp T hh₀_cont).const_smul (100 / τ)).prodMk
        ((continuous_linInterp T hBJ_cont).const_smul (4 : ℝ))
    -- Show that for y₁, y₂ ∈ UnitSuspension T, π y₁ = π y₂ implies Φ(S_u y₁) = Φ(S_u y₂) for u ∈ [-1, q + 2].
    have hΦ_factors : ∀ y₁ y₂ : UnitSuspension T, π y₁ = π y₂ →
        ∀ u ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2),
          Φ ((suspensionFlow T).act u y₁) = Φ ((suspensionFlow T).act u y₂) := by
      intro y₁ y₂ hπeq u hu
      obtain ⟨x₁, r₁, hr₁, rfl⟩ := UnitSuspension.exists_rep_Ico T y₁
      obtain ⟨x₂, r₂, hr₂, rfl⟩ := UnitSuspension.exists_rep_Ico T y₂
      have hr₁_Icc : r₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₁.1, le_of_lt hr₁.2⟩
      have hr₂_Icc : r₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₂.1, le_of_lt hr₂.2⟩
      dsimp only [π] at hπeq
      rw [CoordQuotient.proj_ofProd_Icc T u₂ a₂ b₂ x₁ hr₁_Icc,
          CoordQuotient.proj_ofProd_Icc T u₂ a₂ b₂ x₂ hr₂_Icc,
          CoordQuotient.ofPair_eq_iff] at hπeq
      -- In both cases (interior or gluing locus r₁ = r₂ = 0), r₁ = r₂ and shortWord x₁ = shortWord x₂!
      have hreq_and_short : r₁ = r₂ ∧ shortWord T u₂ a₂ b₂ x₁ = shortWord T u₂ a₂ b₂ x₂ := by
        rcases hπeq with ⟨_, hr_eq, he_eq⟩ | ⟨h01₁, h01₂, hglue⟩
        · refine ⟨congrArg Subtype.val hr_eq, ?_⟩
          have he := congrArg Subtype.val he_eq
          dsimp only at he
          rw [← dropLast_fullWord, ← dropLast_fullWord, he]
        · have h1 : r₁ = 0 := h01₁.resolve_right (ne_of_lt hr₁.2)
          have h2 : r₂ = 0 := h01₂.resolve_right (ne_of_lt hr₂.2)
          simp only [h1, h2, ↓reduceIte, dropLast_fullWord] at hglue
          exact ⟨by rw [h1, h2], hglue⟩
      obtain ⟨rfl, hshort⟩ := hreq_and_short
      -- Extract equality of A(T^m x₁) = A(T^m x₂) for -3 ≤ m ≤ q + 2 (and q + 3 if r₁ > 0),
      -- and b(T^m x₁) = b(T^m x₂) for -3 ≤ m ≤ J + q + 2 (and J + q + 3 if r₁ > 0).
      have hA_eq_short : ∀ m : ℤ, -3 ≤ m → m ≤ (q : ℤ) + 2 → A ((T ^ m) x₁) = A ((T ^ m) x₂) := by
        intro m hm1 hm2
        funext i
        apply Subtype.ext
        let k : Fin (b₂ 0 - a₂ 0).toNat := ⟨(m + 3).toNat, by dsimp [a₂, b₂]; omega⟩
        have hkm : a₂ 0 + (k.val : ℤ) = m := by dsimp [a₂, k]; omega
        have heq := congrFun hshort ⟨0, k, i⟩
        dsimp only [shortWord, u₂] at heq
        rwa [hkm] at heq
      have hb_eq_short : ∀ m : ℤ, -3 ≤ m → m ≤ (J : ℤ) + (q : ℤ) + 2 →
          b ((T ^ m) x₁) = b ((T ^ m) x₂) := by
        intro m hm1 hm2
        let k : Fin (b₂ 1 - a₂ 1).toNat := ⟨(m + 3).toNat, by dsimp [a₂, b₂]; omega⟩
        have hkm : a₂ 1 + (k.val : ℤ) = m := by dsimp [a₂, k]; omega
        have heq := congrFun hshort ⟨1, k, ⟨0, by dsimp [D₂]; omega⟩⟩
        dsimp only [shortWord, u₂] at heq
        rwa [hkm] at heq
      -- Also if r₁ > 0, fullWord x₁ = fullWord x₂, giving m = q + 3 for A and m = J + q + 3 for b.
      have hfull_of_pos : 0 < r₁ → fullWord T u₂ a₂ b₂ x₁ = fullWord T u₂ a₂ b₂ x₂ := by
        intro hrpos
        rcases hπeq with ⟨_, _, he_eq⟩ | ⟨h01₁, _, _⟩
        · exact congrArg Subtype.val he_eq
        · rcases h01₁ with h0 | h1 <;> linarith [hr₁.2]
      have hA_eq_all : ∀ m : ℤ, -3 ≤ m → (m ≤ (q : ℤ) + 2 ∨ (m = (q : ℤ) + 3 ∧ 0 < r₁)) →
          A ((T ^ m) x₁) = A ((T ^ m) x₂) := by
        intro m hm1 hcase
        rcases hcase with hm2 | ⟨rfl, hrpos⟩
        · exact hA_eq_short m hm1 hm2
        · funext i
          apply Subtype.ext
          let k : Fin ((b₂ 0 - a₂ 0).toNat + 1) := ⟨q + 6, by dsimp [a₂, b₂]; omega⟩
          have hkm : a₂ 0 + (k.val : ℤ) = (q : ℤ) + 3 := by dsimp [a₂, k]; omega
          have heq := congrFun (hfull_of_pos hrpos) ⟨0, k, i⟩
          dsimp only [fullWord, u₂] at heq
          rwa [hkm] at heq
      have hb_eq_all : ∀ m : ℤ, -3 ≤ m → (m ≤ (J : ℤ) + (q : ℤ) + 2 ∨ (m = (J : ℤ) + (q : ℤ) + 3 ∧ 0 < r₁)) →
          b ((T ^ m) x₁) = b ((T ^ m) x₂) := by
        intro m hm1 hcase
        rcases hcase with hm2 | ⟨rfl, hrpos⟩
        · exact hb_eq_short m hm1 hm2
        · let k : Fin ((b₂ 1 - a₂ 1).toNat + 1) := ⟨J + q + 6, by dsimp [a₂, b₂]; omega⟩
          have hkm : a₂ 1 + (k.val : ℤ) = (J : ℤ) + (q : ℤ) + 3 := by dsimp [a₂, k]; omega
          have heq := congrFun (hfull_of_pos hrpos) ⟨1, k, ⟨0, by dsimp [D₂]; omega⟩⟩
          dsimp only [fullWord, u₂] at heq
          rwa [hkm] at heq
      -- Rewrite S_u [x, r₁] = [T^m x, f] where m = ⌊r₁ + u⌋ and f = fract(r₁ + u) ∈ [0, 1).
      let m : ℤ := ⌊r₁ + u⌋
      let f : ℝ := Int.fract (r₁ + u)
      have hf_Icc : f ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
      have hm_lo : -1 ≤ m := Int.le_floor.mpr (by push_cast; linarith [hr₁.1, hu.1])
      have hm_hi : m ≤ (q : ℤ) + 2 := by
        have hlt : r₁ + u < ((q : ℤ) + 3 : ℝ) := by push_cast; linarith [hr₁.2, hu.2]
        have : m < (q : ℤ) + 3 := Int.floor_lt.mpr (by exact_mod_cast hlt)
        omega
      have hf_zero_or : f = 0 ∨ m + 1 ≤ (q : ℤ) + 2 ∨ (m + 1 = (q : ℤ) + 3 ∧ 0 < r₁) := by
        by_cases hm_top : m = (q : ℤ) + 2
        · by_cases hrpos : 0 < r₁
          · exact Or.inr (Or.inr ⟨by omega, hrpos⟩)
          · have hr0 : r₁ = 0 := le_antisymm (le_of_not_gt hrpos) hr₁.1
            have hu_eq : r₁ + u = (m : ℝ) := by
              have h1 : (m : ℝ) ≤ r₁ + u := Int.floor_le _
              rw [hr0, zero_add] at h1 ⊢
              rw [hm_top] at h1 ⊢
              push_cast at h1 ⊢
              linarith [hu.2]
            exact Or.inl (by change r₁ + u - (m : ℝ) = 0; linarith)
        · exact Or.inr (Or.inl (by omega))
      have hact₁ : (suspensionFlow T).act u (UnitSuspension.ofProd T (x₁, r₁)) =
          UnitSuspension.ofProd T ((T ^ m) x₁, f) := by
        rw [suspensionFlow_act_ofProd, UnitSuspension.ofProd_floor_fract]
      have hact₂ : (suspensionFlow T).act u (UnitSuspension.ofProd T (x₂, r₁)) =
          UnitSuspension.ofProd T ((T ^ m) x₂, f) := by
        rw [suspensionFlow_act_ofProd, UnitSuspension.ofProd_floor_fract]
      have hTm1 : ∀ x : X, T ((T ^ m) x) = (T ^ (m + 1)) x := fun x => by
        rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
      have hh₀_m : h₀ ((T ^ m) x₁) = h₀ ((T ^ m) x₂) := by
        funext j
        dsimp only [h₀]
        have hAeq := hA_eq_short m (by omega) hm_hi
        congr 2
        exact Subtype.ext hAeq
      have hBJ_m : BJ ((T ^ m) x₁) = BJ ((T ^ m) x₂) := by
        funext k
        dsimp only [BJ]
        rw [← Homeomorph.mul_apply, ← zpow_add, ← Homeomorph.mul_apply, ← zpow_add]
        exact hb_eq_short ((k.val : ℤ) + m) (by omega) (by omega)
      dsimp only [Φ]
      rw [hact₁, hact₂, linInterp_ofProd_Icc T h₀ _ hf_Icc, linInterp_ofProd_Icc T h₀ _ hf_Icc,
          linInterp_ofProd_Icc T BJ _ hf_Icc, linInterp_ofProd_Icc T BJ _ hf_Icc, hTm1, hTm1]
      congr 1
      · rcases hf_zero_or with hf0 | hm1_ok
        · rw [hf0, zero_smul, zero_smul, add_zero, add_zero, hh₀_m]
        · have hh₀_m1 : h₀ ((T ^ (m + 1)) x₁) = h₀ ((T ^ (m + 1)) x₂) := by
            funext j; dsimp only [h₀]
            congr 2; exact Subtype.ext (hA_eq_all (m + 1) (by omega) hm1_ok)
          rw [hh₀_m, hh₀_m1]
      · rcases hf_zero_or with hf0 | hm1_ok
        · rw [hf0, zero_smul, zero_smul, add_zero, add_zero, hBJ_m]
        · have hBJ_m1 : BJ ((T ^ (m + 1)) x₁) = BJ ((T ^ (m + 1)) x₂) := by
            funext k; dsimp only [BJ]
            rw [← Homeomorph.mul_apply, ← zpow_add, ← Homeomorph.mul_apply, ← zpow_add]
            have hk_ok : (k.val : ℤ) + (m + 1) ≤ (J : ℤ) + (q : ℤ) + 2 ∨
                ((k.val : ℤ) + (m + 1) = (J : ℤ) + (q : ℤ) + 3 ∧ 0 < r₁) := by
              rcases hm1_ok with h1 | ⟨h1, hrp⟩
              · exact Or.inl (by omega)
              · by_cases htop : (k.val : ℤ) + (m + 1) = (J : ℤ) + (q : ℤ) + 3
                · exact Or.inr ⟨htop, hrp⟩
                · exact Or.inl (by omega)
            exact hb_eq_all ((k.val : ℤ) + (m + 1)) (by omega) hk_ok
          rw [hBJ_m, hBJ_m1]
    -- Produce a finite open cover U_Q of QI of order ≤ v whose π-pullbacks have Φ-diameter < 1/4 on [-1, q + 2].
    have hex_cover_Q : ∃ UQ : Finset (Set QI), IsFiniteOpenCover UQ ∧ coverOrd UQ ≤ v ∧
        ∀ s ∈ UQ, ∀ u ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2),
          Metric.diam (Φ '' ((suspensionFlow T).act u '' (π ⁻¹' s))) < 1 / 4 := by
      let Iu := Set.Icc (-1 : ℝ) ((q : ℝ) + 2)
      have : CompactSpace Iu := isCompact_iff_compactSpace.mp isCompact_Icc
      let F : QI × Iu → ScaledProd τ d J := fun p =>
        Φ ((suspensionFlow T).act p.2.1 (Classical.choose (hπ_surj p.1)))
      have hF_eq : ∀ (y : UnitSuspension T) (u : Iu), F (π y, u) = Φ ((suspensionFlow T).act u.1 y) :=
        fun y u => hΦ_factors _ y (Classical.choose_spec (hπ_surj (π y))) u.1 u.2
      let πProd : UnitSuspension T × Iu → QI × Iu := fun p => (π p.1, p.2)
      have hπProd_cont : Continuous πProd := (hπ_cont.comp continuous_fst).prodMk continuous_snd
      have hπProd_surj : Function.Surjective πProd := fun ⟨q₀, u⟩ => by
        obtain ⟨y, hy⟩ := hπ_surj q₀
        exact ⟨(y, u), Prod.ext hy rfl⟩
      have hπProd_quot : Topology.IsQuotientMap πProd :=
        hπProd_cont.isClosedMap.isQuotientMap hπProd_cont hπProd_surj
      have hF_comp_cont : Continuous (F ∘ πProd) := by
        have hEq : F ∘ πProd = fun p : UnitSuspension T × Iu => Φ ((suspensionFlow T).act p.2.1 p.1) :=
          funext fun ⟨y, u⟩ => hF_eq y u
        rw [hEq]
        exact hΦ_cont.comp ((suspensionFlow T).continuous_act.comp
          ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
      have hF_cont : Continuous F := hπProd_quot.continuous_iff.mpr hF_comp_cont
      have hF_uc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF_cont
      obtain ⟨δQ, hδQ, hmodQ⟩ := Metric.uniformContinuous_iff.mp hF_uc (1 / 8) (by norm_num)
      obtain ⟨UQ, hUQ_cov, hUQ_diam, hUQ_ord⟩ := hQI_dim δQ hδQ
      refine ⟨UQ, hUQ_cov, hUQ_ord, fun s hs u hu => ?_⟩
      have hle : Metric.diam (Φ '' ((suspensionFlow T).act u '' (π ⁻¹' s))) ≤ 1 / 8 := by
        refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
        rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, rfl⟩ _ ⟨_, ⟨y₂, hy₂, rfl⟩, rfl⟩
        have hbd : Bornology.IsBounded s := isCompact_univ.isBounded.subset (Set.subset_univ _)
        have hdistQ : dist (π y₁) (π y₂) < δQ :=
          lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hy₁ hy₂) (hUQ_diam s hs)
        have hdistProd : dist ((π y₁, (⟨u, hu⟩ : Iu)) : QI × Iu) (π y₂, ⟨u, hu⟩) < δQ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hdistQ
        have hdistF : dist (F (π y₁, ⟨u, hu⟩)) (F (π y₂, ⟨u, hu⟩)) < 1 / 8 := hmodQ hdistProd
        rw [hF_eq y₁ ⟨u, hu⟩, hF_eq y₂ ⟨u, hu⟩] at hdistF
        exact le_of_lt hdistF
      linarith
    obtain ⟨UQ, hUQ_cov, hUQ_ord, hUQ_diam⟩ := hex_cover_Q
    -- Step 8: Apply Lemma 2.1 on QI with q * d families and pull back along π.
    obtain ⟨CQ_flat, hCQ_dis, hCQ_ref, hCQ_cov⟩ :=
      exists_disclosed_families_ind_ge hUQ_cov (q * d)
    let Cfam : Fin q → Fin d → Finset (Set (UnitSuspension T)) := fun p j =>
      (CQ_flat (finProdFinEquiv (p, j))).image fun s => π ⁻¹' s
    have hCfam_dis : ∀ p j, IsDisclosedFamily (Cfam p j) := fun p j =>
      isDisclosedFamily_preimage hπ_cont hπ_surj (hCQ_dis _)
    have hCfam_cov : ∀ y : UnitSuspension T,
        q * d ≤ v + ∑ p : Fin q, ∑ j : Fin d, disclosedInd (Cfam p j) y := by
      intro y
      have h1 := hCQ_cov (π y)
      have hsum_eq : ∑ p : Fin q, ∑ j : Fin d, disclosedInd (Cfam p j) y =
          ∑ idx : Fin (q * d), disclosedInd (CQ_flat idx) (π y) := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv finProdFinEquiv _ _ fun pj => ?_
        exact disclosedInd_preimage π (CQ_flat (finProdFinEquiv pj)) y
      rw [hsum_eq]
      omega
    have hCfam_diam : ∀ p j, ∀ c ∈ Cfam p j, ∀ u ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2),
        Metric.diam (Φ '' ((suspensionFlow T).act u '' c)) < 1 / 4 := by
      intro p j c hc u hu
      rcases Finset.mem_image.mp hc with ⟨s, hs, rfl⟩
      obtain ⟨sU, hsU, hssU⟩ := hCQ_ref _ s hs
      have hbd : Bornology.IsBounded (Φ '' ((suspensionFlow T).act u '' (π ⁻¹' sU))) :=
        (isCompact_univ.image hΦ_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
      exact lt_of_le_of_lt
        (Metric.diam_mono (Set.image_mono (Set.image_mono (Set.preimage_mono hssU))) hbd)
        (hUQ_diam sU hsU u hu)
    -- Step 9: Apply Lemma 3.2 to Cfam with φ = linInterpScalar T ξ and ε = 1.
    let φ : UnitSuspension T → ℝ := linInterpScalar T ξ
    have hφ_cont : Continuous φ := continuous_linInterpScalar T hξ_cont
    obtain ⟨_, _, D_susp, _, _, _, hD_susp_dis, _, hD_susp_diam, hD_susp_visit, hD_susp_inv, _⟩ :=
      exists_flow_disclosed_families (suspensionFlow T) hq3 hd v (ε := 1) (σ := 1)
        one_pos one_pos Cfam hCfam_dis hCfam_cov hΦ_cont hCfam_diam hφ_cont
    -- Intersect D_susp with the zero section X.
    let zSec : X → UnitSuspension T := UnitSuspension.zeroSection T
    have hzSec_cont : Continuous zSec := UnitSuspension.continuous_zeroSection T
    let DX : Fin d → Finset (Set X) := fun j =>
      ((D_susp j).image fun D => zSec ⁻¹' D).filter fun s => s.Nonempty
    have hDX_dis : ∀ j : Fin d, IsDisclosedFamily (DX j) := fun j => by
      refine ⟨?_, ?_⟩
      · intro s hs
        rw [Finset.mem_filter] at hs
        rcases Finset.mem_image.mp hs.1 with ⟨D, hD, rfl⟩
        exact ⟨((hD_susp_dis j).1 D hD).1.preimage hzSec_cont, hs.2⟩
      · intro s₁ hs₁ s₂ hs₂ hne
        rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
        rcases Finset.mem_image.mp hs₁.1 with ⟨D₁, hD₁, rfl⟩
        rcases Finset.mem_image.mp hs₂.1 with ⟨D₂, hD₂, rfl⟩
        exact ((hD_susp_dis j).2 hD₁ hD₂ fun h => hne (by rw [h])).preimage zSec
    -- Show w determines φ and π ∘ S_{-t} for 0 ≤ t < q on the zero section!
    have hw_det : ∀ x y : X, w x = w y →
        φ (zSec x) = φ (zSec y) ∧
        ∀ t ∈ Set.Ico (0 : ℝ) (q : ℝ),
          π ((suspensionFlow T).act (-t) (zSec x)) = π ((suspensionFlow T).act (-t) (zSec y)) := by
      intro x y hwEq
      have hwRaw_eq : ∀ idx : WIdx, wRaw x idx = wRaw y idx := fun idx => by
        have := congrFun hwEq (eW idx)
        simpa only [w, Equiv.symm_apply_apply] using this
      have hξ_eq : ξ x = ξ y := by
        have h1 := congrArg Subtype.val (hwRaw_eq (Sum.inr (Sum.inr 0)))
        dsimp only [wRaw] at h1
        exact (div_left_inj₀ hR_pos.ne').mp h1
      refine ⟨by dsimp only [φ, zSec]; rw [linInterpScalar_zeroSection, linInterpScalar_zeroSection, hξ_eq], fun t ht => ?_⟩
      let m : ℤ := ⌊-t⌋
      let r : ℝ := Int.fract (-t)
      have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
      have hm_lo : -(q : ℤ) ≤ m := Int.le_floor.mpr (by push_cast; linarith [ht.2])
      have hm_hi : m ≤ 0 := by
        have : -t < 1 := by linarith [ht.1]
        have : m < 1 := Int.floor_lt.mpr (by exact_mod_cast this)
        omega
      have hact_eq : ∀ z : X, (suspensionFlow T).act (-t) (zSec z) =
          UnitSuspension.ofProd T ((T ^ m) z, r) := fun z => by
        change UnitSuspension.ofProd T (z, 0 + (-t)) = _
        rw [zero_add, UnitSuspension.ofProd_floor_fract]
      dsimp only [π]
      rw [hact_eq x, hact_eq y,
          CoordQuotient.proj_ofProd_Icc T u₂ a₂ b₂ _ hr_Icc,
          CoordQuotient.proj_ofProd_Icc T u₂ a₂ b₂ _ hr_Icc]
      -- Show fullWord ((T ^ m) x) = fullWord ((T ^ m) y).
      have hfw : fullWord T u₂ a₂ b₂ ((T ^ m) x) = fullWord T u₂ a₂ b₂ ((T ^ m) y) := by
        funext ⟨j, k, i⟩
        fin_cases j
        · -- A coordinate at time a₂ 0 + k.val + m ∈ [-H, H].
          dsimp only [fullWord, u₂]
          rw [← Homeomorph.mul_apply, ← zpow_add, ← Homeomorph.mul_apply, ← zpow_add]
          have hlo : -(H : ℤ) ≤ a₂ 0 + (k.val : ℤ) + m := by dsimp [a₂, H, prop42H]; omega
          have hhi : a₂ 0 + (k.val : ℤ) + m ≤ (H : ℤ) := by
            have hk := k.isLt; dsimp [a₂, b₂, H, prop42H] at hk ⊢; omega
          let k' : Fin lenA := ⟨(a₂ 0 + (k.val : ℤ) + m + (H : ℤ)).toNat, by dsimp [lenA]; omega⟩
          have hk'_eq : (k'.val : ℤ) - (H : ℤ) = a₂ 0 + (k.val : ℤ) + m := by dsimp [k']; omega
          have hAeq := congrArg Subtype.val (hwRaw_eq (Sum.inl (k', i)))
          dsimp only [wRaw] at hAeq
          rwa [hk'_eq] at hAeq
        · -- b coordinate at time a₂ 1 + k.val + m ∈ [-H, J + H].
          dsimp only [fullWord, u₂]
          rw [← Homeomorph.mul_apply, ← zpow_add, ← Homeomorph.mul_apply, ← zpow_add]
          have hlo : -(H : ℤ) ≤ a₂ 1 + (k.val : ℤ) + m := by dsimp [a₂, H, prop42H]; omega
          have hhi : a₂ 1 + (k.val : ℤ) + m ≤ (J : ℤ) + (H : ℤ) := by
            have hk := k.isLt; dsimp [a₂, b₂, H, prop42H] at hk ⊢; omega
          let k' : Fin lenB := ⟨(a₂ 1 + (k.val : ℤ) + m + (H : ℤ)).toNat, by dsimp [lenB]; omega⟩
          have hk'_eq : (k'.val : ℤ) - (H : ℤ) = a₂ 1 + (k.val : ℤ) + m := by dsimp [k']; omega
          have hbeq := congrArg Subtype.val (hwRaw_eq (Sum.inr (Sum.inl k')))
          dsimp only [wRaw] at hbeq
          rwa [hk'_eq] at hbeq
      congr 1
      exact Subtype.ext hfw
    -- Every D ∈ DX j is w-saturated: D = w ⁻¹' (w '' D).
    have hDX_sat : ∀ j : Fin d, ∀ s ∈ DX j, s = w ⁻¹' (w '' s) := by
      intro j s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_image.mp hs.1 with ⟨D, hD, rfl⟩
      let Xset : Set (UnitSuspension T) := Set.range zSec
      let wX : Xset → Fin Dn → unitInterval := fun z => w (Classical.choose z.2)
      have hwX_eq : ∀ x : X, wX ⟨zSec x, ⟨x, rfl⟩⟩ = w x := fun x => by
        dsimp only [wX]
        rw [UnitSuspension.zeroSection_injective T (Classical.choose_spec (show ∃ x', zSec x' = zSec x from ⟨x, rfl⟩))]
      have hC_sat : ∀ p j', ∀ c ∈ Cfam p j', c = π ⁻¹' (π '' c) := by
        intro p j' c hc
        rcases Finset.mem_image.mp hc with ⟨sQ, _, rfl⟩
        rw [Set.image_preimage_eq sQ hπ_surj]
      have hinv := hD_susp_inv Xset (Fin Dn → unitInterval) QI wX π hC_sat (fun z₁ z₂ hz => by
        let x₁ := Classical.choose z₁.2
        let x₂ := Classical.choose z₂.2
        have hx₁ : zSec x₁ = z₁.1 := Classical.choose_spec z₁.2
        have hx₂ : zSec x₂ = z₂.1 := Classical.choose_spec z₂.2
        rw [← hx₁, ← hx₂]
        exact hw_det x₁ x₂ hz) j D hD
      apply Set.Subset.antisymm (Set.subset_preimage_image w _)
      rintro x ⟨y, hyD, hwy⟩
      have hmem : (⟨zSec x, ⟨x, rfl⟩⟩ : Xset) ∈ wX ⁻¹' (wX '' (((↑) : Xset → UnitSuspension T) ⁻¹' D)) :=
        ⟨⟨zSec y, ⟨y, rfl⟩⟩, hyD, by rw [hwX_eq y, hwX_eq x, hwy]⟩
      rw [← hinv] at hmem
      exact hmem
    -- Orbitwise diameter bounds for DX j: diam (h₀ '' s) < τ / 100 and (4.4) for B_J.
    have hDX_diam_h₀ : ∀ j : Fin d, ∀ s ∈ DX j, Metric.diam ((fun x => h₀ x j) '' s) < τ / 50 := by
      intro j s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_image.mp hs.1 with ⟨D, hD, rfl⟩
      rcases hs.2 with ⟨x₀, hx₀D⟩
      -- Pick k : Fin q and m : ℤ so φ (zSec x₀) - m * q ∈ [k, k + 1).
      let m₀ : ℤ := ⌊φ (zSec x₀) / (q : ℝ)⌋
      let rem₀ : ℝ := φ (zSec x₀) - (m₀ : ℝ) * (q : ℝ)
      have hq_pos' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrem_Ico : rem₀ ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
        dsimp only [rem₀, m₀]
        have h1 := (le_div_iff₀ hq_pos').mp (Int.floor_le (φ (zSec x₀) / (q : ℝ)))
        have h2 := (div_lt_iff₀ hq_pos').mp (Int.lt_floor_add_one (φ (zSec x₀) / (q : ℝ)))
        constructor <;> linarith
      let k : Fin q := ⟨Nat.floor rem₀, Nat.cast_lt.mp
        (lt_of_le_of_lt (Nat.floor_le hrem_Ico.1) hrem_Ico.2)⟩
      have hk_mem : φ (zSec x₀) - (m₀ : ℝ) * (q : ℝ) ∈ Set.Ico (k.val : ℝ) ((k.val : ℝ) + 1) :=
        ⟨Nat.floor_le hrem_Ico.1, Nat.lt_floor_add_one rem₀⟩
      have hdΦ : Metric.diam (Φ '' ((suspensionFlow T).act 0 '' D)) < 1 :=
        hD_susp_diam j D hD k ⟨zSec x₀, hx₀D, m₀, hk_mem⟩ 0 ⟨by linarith [Nat.cast_nonneg (α := ℝ) k.val], by
          have : (k.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt k.isLt
          linarith⟩
      have hle : Metric.diam ((fun x => h₀ x j) '' (zSec ⁻¹' D)) ≤ τ / 100 := by
        refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
        rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
        have hbd : Bornology.IsBounded (Φ '' ((suspensionFlow T).act 0 '' D)) :=
          (isCompact_univ.image hΦ_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
        have hd1 : dist (Φ (zSec x₁)) (Φ (zSec x₂)) < 1 := by
          have h1 := Metric.dist_le_diam_of_mem hbd
            ⟨zSec x₁, ⟨zSec x₁, hx₁, (suspensionFlow T).map_zero _⟩, rfl⟩
            ⟨zSec x₂, ⟨zSec x₂, hx₂, (suspensionFlow T).map_zero _⟩, rfl⟩
          exact lt_of_le_of_lt h1 hdΦ
        change dist (scaledProdMap d J (Φ (zSec x₁))) (scaledProdMap d J (Φ (zSec x₂))) < 1 at hd1
        have h100 : dist ((100 / τ) • h₀ x₁) ((100 / τ) • h₀ x₂) < 1 := by
          dsimp only [scaledProdMap, Φ, zSec] at hd1
          simp only [linInterp_zeroSection, Prod.dist_eq] at hd1
          exact lt_of_le_of_lt (le_max_left _ _) hd1
        have hcoord : |(100 / τ) * (h₀ x₁ j - h₀ x₂ j)| < 1 := by
          have hle_pi := dist_le_pi_dist ((100 / τ) • h₀ x₁) ((100 / τ) • h₀ x₂) j
          have hlt_pi := lt_of_le_of_lt hle_pi h100
          simpa [Real.dist_eq, Pi.smul_apply, smul_eq_mul, mul_sub] using hlt_pi
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 100 / τ)] at hcoord
        change |h₀ x₁ j - h₀ x₂ j| ≤ τ / 100
        have hmul : (100 / τ) * |h₀ x₁ j - h₀ x₂ j| ≤ 1 := le_of_lt hcoord
        have hpos100 : (0 : ℝ) < 100 / τ := by positivity
        have hdiv : |h₀ x₁ j - h₀ x₂ j| ≤ 1 / (100 / τ) := (le_div_iff₀' hpos100).mpr hmul
        simpa [one_div_div] using hdiv
      linarith
    -- Step 10: Apply Lemma 3.1 (quotient form) to each coordinate j : Fin d with π = w : X → range w!
    have hw_range_comp : IsCompact (Set.range w) := by
      simpa only [Set.image_univ] using isCompact_univ.image hw_cont
    have : CompactSpace (Set.range w) := isCompact_iff_compactSpace.mp hw_range_comp
    let wProj : X → Set.range w := fun x => ⟨w x, ⟨x, rfl⟩⟩
    have hwProj_cont : Continuous wProj := hw_cont.subtype_mk _
    have hwProj_surj : Function.Surjective wProj := fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩
    -- Factor h₀ through wProj via the coordinate block emb.
    let h₀_tilde : Fin d → Set.range w → ℝ := fun j y =>
      (H₀ ⟨fun i => y.1 (emb i), by
        rcases y.2 with ⟨x, hx⟩
        exact ⟨x, funext fun i => by rw [← hx, hw_emb x i]⟩⟩ j : ℝ)
    have hh₀_tilde_cont : ∀ j : Fin d, Continuous (h₀_tilde j) := fun j => by
      have hproj : Continuous (fun y : Set.range w => fun i : Fin D => y.1 (emb i)) :=
        continuous_pi fun i => (continuous_apply (emb i)).comp continuous_subtype_val
      exact continuous_subtype_val.comp ((continuous_apply j).comp (hH₀_cont.comp (hproj.subtype_mk _)))
    have hh₀_tilde_eq : ∀ (j : Fin d) (x : X), (h₀_tilde j ∘ wProj) x = h₀ x j := fun j x => by
      dsimp only [Function.comp_apply, h₀_tilde, wProj, h₀]
      congr 2
      exact Subtype.ext (funext fun i => hw_emb x i)
    have hex_G : ∀ j : Fin d, ∃ Gj : Set.range w → ℝ, Continuous Gj ∧
        (∀ y, Gj y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x, |(Gj ∘ wProj) x - h₀ x j| < τ) ∧
        Labels (Gj ∘ wProj) (DX j) := by
      intro j
      obtain ⟨Gj, hGj_cont, hGj_Icc, hGj_near, _, hGj_lab⟩ :=
        exists_separating_labeling_approx_quotient hwProj_cont hwProj_surj
          isDisclosedFamily_empty (hDX_dis j)
          (fun _ _ _ ha => (Finset.notMem_empty _ ha.1).elim)
          (hh₀_tilde_cont j) (fun y => (H₀ _ j).2) hτ
          (fun C hC => by
            have hCD : C ∈ DX j := by simpa using hC
            have hsat := hDX_sat j C hCD
            apply Set.Subset.antisymm (Set.subset_preimage_image wProj _)
            rintro x ⟨y, hyC, hwy⟩
            rw [hsat]
            exact ⟨y, hyC, congrArg Subtype.val hwy⟩)
          (fun C hC => by
            have hCD : C ∈ DX j := by simpa using hC
            have heq : (h₀_tilde j ∘ wProj) = fun x => h₀ x j := funext (hh₀_tilde_eq j)
            rw [heq]
            exact hDX_diam_h₀ j C hCD)
      exact ⟨Gj, hGj_cont, hGj_Icc, fun x => by
        have h := hGj_near x; rw [hh₀_tilde_eq j x] at h; exact h, hGj_lab⟩
    choose G_raw hG_cont hG_Icc hG_near hG_lab using hex_G
    let G : Set.range w → Fin d → unitInterval := fun y j => ⟨G_raw j y, hG_Icc j y⟩
    have hG_cont' : Continuous G := continuous_pi fun j => (hG_cont j).subtype_mk _
    let g : X → Fin d → unitInterval := fun x => G ⟨w x, ⟨x, rfl⟩⟩
    refine ⟨G, hG_cont', fun x j => hG_near j x, ?_⟩
    -- Step 11: Fiber separation bound (4.5): any finite E₀ in a single g^ℤ-fiber disjoint from V^[q]
    -- with pairwise B_J-distance ≥ 1/2 has E₀.card < M.
    have hfiber_bound : ∀ E₀ : Finset X,
        (∀ x ∈ E₀, ∀ y ∈ E₀, orbitRecord T g x = orbitRecord T g y) →
        (∀ x ∈ E₀, x ∉ orbitThickening T V q) →
        (∀ x ∈ E₀, ∀ y ∈ E₀, x ≠ y → (1 / 2 : ℝ) ≤ dist (BJ x) (BJ y)) →
        E₀.card < M := by
      intro E₀ hfib hnotV hsepBJ
      -- For each x ∈ E₀, let m_x, k_x, r_x decompose ξ x = k_x + r_x + q * m_x.
      let mx : X → ℤ := fun x => ⌊ξ x / (q : ℝ)⌋
      let remx : X → ℝ := fun x => ξ x - (q : ℝ) * (mx x : ℝ)
      have hremx_Ico : ∀ x : X, remx x ∈ Set.Ico (0 : ℝ) (q : ℝ) := fun x => by
        dsimp only [remx, mx]
        have h1 := (le_div_iff₀ hq_pos).mp (Int.floor_le (ξ x / (q : ℝ)))
        have h2 := (div_lt_iff₀ hq_pos).mp (Int.lt_floor_add_one (ξ x / (q : ℝ)))
        constructor <;> linarith
      let kx : X → Fin q := fun x => ⟨Nat.floor (remx x),
        Nat.cast_lt.mp (lt_of_le_of_lt (Nat.floor_le (hremx_Ico x).1) (hremx_Ico x).2)⟩
      let rx : X → ℝ := fun x => remx x - ((kx x).val : ℝ)
      have hrx_Ico : ∀ x : X, rx x ∈ Set.Ico (0 : ℝ) 1 := fun x =>
        ⟨sub_nonneg.mpr (Nat.floor_le (hremx_Ico x).1),
         by dsimp only [rx, kx]; linarith [Nat.lt_floor_add_one (remx x)]⟩
      let Lset : Finset ℤ := Finset.Icc (-((q : ℤ) - 1)) ((q : ℤ) - 1)
      let Pairs : X → Finset (ℤ × Fin d) := fun x =>
        (Lset ×ˢ Finset.univ).filter fun pj =>
          (0 ≤ (kx x).val + pj.1 ∧ (kx x).val + pj.1 < (q : ℤ)) ∧
          (T ^ pj.1) x ∈ disclosedUnion (DX pj.2)
      -- Each x ∈ E₀ has (Pairs x).card ≥ α * q * d.
      have hPairs_card : ∀ x ∈ E₀, α * (q : ℝ) * (d : ℝ) ≤ ((Pairs x).card : ℝ) := by
        intro x hxE
        have hlin_x : ∀ ℓ ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
            φ ((suspensionFlow T).act (ℓ : ℝ) (zSec x)) = φ (zSec x) + (ℓ : ℝ) := by
          intro ℓ hℓ
          rw [Finset.mem_Icc] at hℓ
          have hact : (suspensionFlow T).act (ℓ : ℝ) (zSec x) = zSec ((T ^ ℓ) x) := by
            change UnitSuspension.ofProd T (x, 0 + (ℓ : ℝ)) = UnitSuspension.ofProd T ((T ^ ℓ) x, 0)
            rw [UnitSuspension.ofProd_add_int]
          rw [hact]
          dsimp only [φ, zSec]
          rw [linInterpScalar_zeroSection, linInterpScalar_zeroSection]
          exact hξ_lin q x (hnotV x hxE) ℓ (abs_le.mpr hℓ)
        have hφ_eq : φ (zSec x) = ((kx x).val : ℝ) + rx x + (q : ℝ) * (mx x : ℝ) := by
          dsimp only [φ, zSec]
          rw [linInterpScalar_zeroSection]; dsimp only [rx, remx]; ring
        have hvis := hD_susp_visit (zSec x) (kx x) (rx x) (mx x) (hrx_Ico x) hφ_eq hlin_x
        -- Map each hit (j, ℓ) with 0 ≤ ℓ < q to (ℓ - kx x, j) ∈ Pairs x.
        let Hits : Finset (Fin d × Fin q) := Finset.univ.filter fun jℓ =>
          disclosedInd (D_susp jℓ.1) ((suspensionFlow T).act ((jℓ.2.val : ℝ) - ((kx x).val : ℝ)) (zSec x)) = 1
        have hHits_card : Hits.card = ∑ j : Fin d, ∑ ℓ : Fin q,
            disclosedInd (D_susp j) ((suspensionFlow T).act ((ℓ.val : ℝ) - ((kx x).val : ℝ)) (zSec x)) := by
          rw [← Fintype.sum_prod_type']
          have h1 : ∀ p : Fin d × Fin q,
              disclosedInd (D_susp p.1) ((suspensionFlow T).act ((p.2.val : ℝ) - ((kx x).val : ℝ)) (zSec x)) =
              if p ∈ Hits then 1 else 0 := by
            intro p
            unfold disclosedInd
            by_cases h : (suspensionFlow T).act ((p.2.val : ℝ) - ((kx x).val : ℝ)) (zSec x) ∈
                disclosedUnion (D_susp p.1)
            · have hpH : p ∈ Hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [disclosedInd, h]⟩
              simp [h, hpH]
            · have hpH : p ∉ Hits := by simp [Hits, disclosedInd, h]
              simp [h, hpH]
          simp_rw [h1]
          simp
        have hHits_le : Hits.card ≤ (Pairs x).card := by
          let fMap : Fin d × Fin q → ℤ × Fin d := fun jℓ => ((jℓ.2.val : ℤ) - ((kx x).val : ℤ), jℓ.1)
          refine Finset.card_le_card_of_injOn fMap ?_ ?_
          · intro ⟨j, ℓ⟩ hjℓ
            have hhit := (Finset.mem_filter.mp hjℓ).2
            rw [disclosedInd_eq_one_iff] at hhit
            rcases Set.mem_iUnion₂.mp hhit with ⟨D, hD, hmemD⟩
            have hact : (suspensionFlow T).act ((ℓ.val : ℝ) - ((kx x).val : ℝ)) (zSec x) =
                zSec ((T ^ ((ℓ.val : ℤ) - ((kx x).val : ℤ))) x) := by
              have hcast : ((ℓ.val : ℝ) - ((kx x).val : ℝ)) = (((ℓ.val : ℤ) - ((kx x).val : ℤ) : ℤ) : ℝ) := by
                push_cast; ring
              rw [hcast]
              change UnitSuspension.ofProd T (x, 0 + (((ℓ.val : ℤ) - ((kx x).val : ℤ) : ℤ) : ℝ)) = _
              rw [UnitSuspension.ofProd_add_int]
              rfl
            rw [hact] at hmemD
            have hsDX : zSec ⁻¹' D ∈ DX j := Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem _ hD, ⟨_, hmemD⟩⟩
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
            dsimp only [fMap]
            refine ⟨⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ j⟩,
              ⟨by omega, by omega⟩, Set.mem_iUnion₂.mpr ⟨zSec ⁻¹' D, hsDX, hmemD⟩⟩
          · intro ⟨j₁, ℓ₁⟩ _ ⟨j₂, ℓ₂⟩ _ hEq
            have h1 : (ℓ₁.val : ℤ) - ((kx x).val : ℤ) = (ℓ₂.val : ℤ) - ((kx x).val : ℤ) :=
              congrArg Prod.fst hEq
            have h2 : j₁ = j₂ := congrArg Prod.snd hEq
            have hℓ : ℓ₁ = ℓ₂ := Fin.ext (by omega)
            exact Prod.ext h2 hℓ
        have hnat : q * d ≤ v + 3 * d + (Pairs x).card := by omega
        have hreal : (q : ℝ) * (d : ℝ) - (v : ℝ) - 3 * (d : ℝ) ≤ ((Pairs x).card : ℝ) := by
          have : ((q * d : ℕ) : ℝ) ≤ ((v + 3 * d + (Pairs x).card : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this; linarith
        linarith
      -- Pairs x and Pairs y are disjoint for distinct x, y ∈ E₀!
      have hPairs_disj : ∀ x ∈ E₀, ∀ y ∈ E₀, x ≠ y → Disjoint (Pairs x) (Pairs y) := by
        intro x hxE y hyE hxy
        rw [Finset.disjoint_left]
        rintro ⟨ℓ, j⟩ hpx hpy
        have hfx := (Finset.mem_filter.mp hpx).2
        have hfy := (Finset.mem_filter.mp hpy).2
        rcases Set.mem_iUnion₂.mp hfx.2 with ⟨s₁, hs₁, hxs₁⟩
        rcases Set.mem_iUnion₂.mp hfy.2 with ⟨s₂, hs₂, hys₂⟩
        -- Same orbitRecord g implies g_j (T^ℓ x) = g_j (T^ℓ y), so s₁ = s₂ by labeling!
        have hg_eq : (G_raw j ∘ wProj) ((T ^ ℓ) x) = (G_raw j ∘ wProj) ((T ^ ℓ) y) := by
          have horb := hfib x hxE y hyE
          have hval := congrArg (fun z : CubeShift d => (z.val ℓ j : ℝ)) horb
          exact hval
        have hs_eq : s₁ = s₂ := by
          by_contra hsne
          exact Set.disjoint_left.mp ((hG_lab j).1 s₁ hs₁ s₂ hs₂ hsne)
            ⟨(T ^ ℓ) x, hxs₁, rfl⟩ ⟨(T ^ ℓ) y, hys₂, hg_eq.symm⟩
        subst hs_eq
        -- Recover D ∈ D_susp j with s₁ = zSec ⁻¹' D, and apply (4.4) at time -ℓ!
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hs₁).1 with ⟨D, hD, hs₁_eq⟩
        rw [← hs₁_eq] at hxs₁ hys₂
        let k' : Fin q := ⟨((kx x).val + ℓ).toNat, by omega⟩
        have hk'_eq : (k'.val : ℤ) = (kx x).val + ℓ := Int.toNat_of_nonneg hfx.1.1
        have hℓ_le_q : |ℓ| ≤ (q : ℤ) := by
          have hℓL := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpx).1).1
          rw [abs_le]; omega
        have hφ_Tℓ : φ (zSec ((T ^ ℓ) x)) = (k'.val : ℝ) + rx x + (q : ℝ) * (mx x : ℝ) := by
          dsimp only [φ, zSec]
          rw [linInterpScalar_zeroSection, hξ_lin q x (hnotV x hxE) ℓ hℓ_le_q]
          have hcast : (k'.val : ℝ) = ((kx x).val : ℝ) + (ℓ : ℝ) := by exact_mod_cast hk'_eq
          dsimp only [rx, remx]
          linarith
        have hmeet_k' : ∃ y₀ ∈ D, ∃ m : ℤ,
            φ y₀ - (m : ℝ) * (q : ℝ) ∈ Set.Ico (k'.val : ℝ) ((k'.val : ℝ) + 1) :=
          ⟨zSec ((T ^ ℓ) x), hxs₁, mx x, by
            rw [hφ_Tℓ]
            have : (k'.val : ℝ) + rx x + (q : ℝ) * (mx x : ℝ) - (mx x : ℝ) * (q : ℝ) = (k'.val : ℝ) + rx x := by ring
            rw [this]
            exact ⟨by linarith [(hrx_Ico x).1], by linarith [(hrx_Ico x).2]⟩⟩
        have hu_mem : -(ℓ : ℝ) ∈ Set.Icc (-(k'.val : ℝ)) ((q : ℝ) - (k'.val : ℝ)) := by
          have hcast : (k'.val : ℝ) = ((kx x).val : ℝ) + (ℓ : ℝ) := by exact_mod_cast hk'_eq
          have hkx_lt : ((kx x).val : ℝ) < (q : ℝ) := by exact_mod_cast (kx x).isLt
          have hkx_nn : (0 : ℝ) ≤ ((kx x).val : ℝ) := Nat.cast_nonneg _
          constructor <;> linarith
        have hdiamΦ : Metric.diam (Φ '' ((suspensionFlow T).act (-(ℓ : ℝ)) '' D)) < 1 :=
          hD_susp_diam j D hD k' hmeet_k' (-(ℓ : ℝ)) hu_mem
        have hact_back : ∀ z : X, (suspensionFlow T).act (-(ℓ : ℝ)) (zSec ((T ^ ℓ) z)) = zSec z := fun z => by
          have hcast : -(ℓ : ℝ) = ((-ℓ : ℤ) : ℝ) := by push_cast; rfl
          rw [hcast]
          change UnitSuspension.ofProd T ((T ^ ℓ) z, 0 + ((-ℓ : ℤ) : ℝ)) = UnitSuspension.ofProd T (z, 0)
          rw [UnitSuspension.ofProd_add_int, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
          rfl
        have hbd : Bornology.IsBounded (Φ '' ((suspensionFlow T).act (-(ℓ : ℝ)) '' D)) :=
          (isCompact_univ.image hΦ_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
        have hd_xy : dist (Φ (zSec x)) (Φ (zSec y)) < 1 := by
          have h1 := Metric.dist_le_diam_of_mem hbd
            ⟨zSec x, ⟨zSec ((T ^ ℓ) x), hxs₁, hact_back x⟩, rfl⟩
            ⟨zSec y, ⟨zSec ((T ^ ℓ) y), hys₂, hact_back y⟩, rfl⟩
          exact lt_of_le_of_lt h1 hdiamΦ
        change dist (scaledProdMap d J (Φ (zSec x))) (scaledProdMap d J (Φ (zSec y))) < 1 at hd_xy
        dsimp only [scaledProdMap, Φ, zSec] at hd_xy
        simp only [linInterp_zeroSection, Prod.dist_eq] at hd_xy
        have h4BJ : dist ((4 : ℝ) • BJ x) ((4 : ℝ) • BJ y) < 1 :=
          lt_of_le_of_lt (le_max_right _ _) hd_xy
        have hBJ_lt : dist (BJ x) (BJ y) < 1 / 4 := by
          rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              ← dist_eq_norm] at h4BJ
          linarith
        linarith [hsepBJ x hxE y hyE hxy]
      -- Double counting: |E₀| * α * q * d ≤ ∑_{x ∈ E₀} |Pairs x| = |⋃ Pairs x| ≤ (2q - 1) * d < 2 * q * d.
      have hdisj_union : (E₀.biUnion Pairs).card = ∑ x ∈ E₀, (Pairs x).card :=
        Finset.card_biUnion hPairs_disj
      have hbiUnion_sub : E₀.biUnion Pairs ⊆ Lset ×ˢ Finset.univ := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨x, _, hpx⟩
        exact (Finset.mem_filter.mp hpx).1
      have hLset_card : Lset.card = 2 * q - 1 := by
        dsimp only [Lset]
        rw [Int.card_Icc]
        omega
      have hsum_le : ∑ x ∈ E₀, (Pairs x).card ≤ (2 * q - 1) * d := by
        rw [← hdisj_union]
        calc
          (E₀.biUnion Pairs).card ≤ (Lset ×ˢ (Finset.univ : Finset (Fin d))).card :=
            Finset.card_le_card hbiUnion_sub
          _ = Lset.card * d := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          _ = (2 * q - 1) * d := by rw [hLset_card]
      have hlower : (E₀.card : ℝ) * (α * (q : ℝ) * (d : ℝ)) ≤ ∑ x ∈ E₀, ((Pairs x).card : ℝ) := by
        calc
          (E₀.card : ℝ) * (α * (q : ℝ) * (d : ℝ)) = ∑ _x ∈ E₀, (α * (q : ℝ) * (d : ℝ)) := by simp
          _ ≤ ∑ x ∈ E₀, ((Pairs x).card : ℝ) := Finset.sum_le_sum hPairs_card
      have hupper : ∑ x ∈ E₀, ((Pairs x).card : ℝ) < 2 * (q : ℝ) * (d : ℝ) := by
        have h1 : (∑ x ∈ E₀, ((Pairs x).card : ℝ)) = ((∑ x ∈ E₀, (Pairs x).card : ℕ) : ℝ) := by push_cast; rfl
        rw [h1]
        have h2 : ((∑ x ∈ E₀, (Pairs x).card : ℕ) : ℝ) ≤ (((2 * q - 1) * d : ℕ) : ℝ) := by exact_mod_cast hsum_le
        have h3 : (((2 * q - 1) * d : ℕ) : ℝ) < 2 * (q : ℝ) * (d : ℝ) := by
          have : (2 * q - 1 : ℕ) < 2 * q := by omega
          have : ((2 * q - 1 : ℕ) : ℝ) < (2 * q : ℝ) := by exact_mod_cast this
          rw [Nat.cast_mul]
          nlinarith
        linarith
      have hlt_real : (E₀.card : ℝ) < 2 / α := by
        have hαqd_pos : 0 < α * (q : ℝ) * (d : ℝ) := by positivity
        have h1 : (E₀.card : ℝ) * (α * (q : ℝ) * (d : ℝ)) < (2 / α) * (α * (q : ℝ) * (d : ℝ)) := by
          have : (2 / α) * (α * (q : ℝ) * (d : ℝ)) = 2 * (q : ℝ) * (d : ℝ) := by
            have hα_ne : α ≠ 0 := hα_pos.ne'
            field_simp
          linarith
        exact lt_of_mul_lt_mul_right h1 (le_of_lt hαqd_pos)
      exact Nat.cast_lt.mp (lt_trans hlt_real hM_gt)
    -- Step 12: Define K' = K \ V^[Acut], push to C = g^ℤ(K') in Z = g^ℤ(X), and apply Lemma 2.6!
    let K' : Set X := K \ orbitThickening T V Acut
    have hK'_comp : IsCompact K' := (hK_cl.sdiff (isOpen_orbitThickening T hV_open Acut)).isCompact
    have hK'_orbit : ∀ x : X, ∃ r : ℤ, (T ^ r) x ∈ K' := by
      intro x
      have hx : x ∈ ⋃ j ∈ Finset.Icc (-(Nc : ℤ)) (Nc : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' Kc := by
        rw [hKc_cov]; exact Set.mem_univ x
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_image] at hx
      rcases hx with ⟨j₀, _, y₀, hy₀Kc, hy₀Eq⟩
      let m : ℤ := -j₀
      have hTm : (T ^ m) x ∈ V := by
        have : (T ^ m) x = y₀ := by
          apply (T ^ j₀).injective
          rw [hy₀Eq, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
        rw [this]
        exact hKc_sub_V hy₀Kc
      let h : ℤ := m + (Acut : ℤ) + (N : ℤ) + 1
      obtain ⟨j, hjN, hjK⟩ := hK_cov_N ((T ^ h) x)
      refine ⟨j + h, ?_, ?_⟩
      · rwa [zpow_add, Homeomorph.mul_apply]
      · rw [mem_orbitThickening_iff]
        rintro ⟨i, hi, hiV⟩
        -- (T ^ (i + j + h)) x ∈ V and (T ^ m) x ∈ V, with 1 ≤ i + j + h - m < Lc!
        have hgap1 : 1 ≤ i + j + h - m := by
          rw [abs_le] at hjN hi; dsimp only [h]; omega
        have hgap2 : i + j + h - m < (Lc : ℤ) := by
          rw [abs_le] at hjN hi; dsimp only [h]; omega
        have hdiff_ne : i + j + h - m ≠ 0 := by omega
        have hdiff_abs : |i + j + h - m| < (Lc : ℤ) := by rw [abs_of_pos (by omega)]; exact hgap2
        have hshift : (T ^ (i + j + h - m)) ((T ^ m) x) = (T ^ i) ((T ^ (j + h)) x) := by
          rw [← Homeomorph.mul_apply, ← zpow_add, ← Homeomorph.mul_apply, ← zpow_add]
          congr 2; ring
        exact Set.disjoint_left.mp (isTower_zpow_disjoint hV_tower hdiff_ne hdiff_abs)
          hiV ⟨(T ^ m) x, hTm, hshift⟩
    -- Compact orbit image Z and C = orb '' K'.
    let Z := Set.range (orbitRecord T g)
    have hg_cont : Continuous g := hG_cont'.comp (hw_cont.subtype_mk _)
    have hZ_comp : IsCompact Z := by
      simpa only [Z, Set.image_univ] using isCompact_univ.image (continuous_orbitRecord T hg_cont)
    have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_comp
    let orb : X → Z := fun x => ⟨orbitRecord T g x, ⟨x, rfl⟩⟩
    have horb_cont : Continuous orb := (continuous_orbitRecord T hg_cont).subtype_mk _
    let σZ : Z ≃ₜ Z := orbitImageShift T g
    have horb_zpow : ∀ (k : ℤ) (x : X), (σZ ^ k) (orb x) = orb ((T ^ k) x) := by
      have h1 : ∀ x : X, σZ (orb x) = orb (T x) := fun x =>
        Subtype.ext (congrFun (orbitRecord_equivariant T g) x).symm
      have h1_inv : ∀ x : X, σZ.symm (orb x) = orb (T.symm x) := fun x => by
        apply σZ.injective; rw [σZ.apply_symm_apply, h1, T.apply_symm_apply]
      intro k
      induction k using Int.induction_on with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, h1, ih]
      | pred n ih =>
        intro x
        rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
        change (σZ ^ (-(n : ℤ))) (σZ.symm (orb x)) = orb ((T ^ (-(n : ℤ))) (T.symm x))
        rw [h1_inv, ih]
    let C : Set Z := orb '' K'
    have hC_comp : IsCompact C := hK'_comp.image horb_cont
    have hC_orbit : ∀ z : Z, ∃ k : ℤ, (σZ ^ k) z ∈ C := fun z => by
      rcases z.2 with ⟨x, hx⟩
      obtain ⟨k, hkK'⟩ := hK'_orbit x
      refine ⟨k, (T ^ k) x, hkK', ?_⟩
      have hz : z = orb x := Subtype.ext hx.symm
      rw [hz, horb_zpow]
    -- Visit bound: for every z ∈ Z, #{0 ≤ t < J : σZ^[t] z ∈ C} ≤ M.
    have hvisit : ∀ z : Z,
        (by classical exact ((Finset.range J).filter fun t => (σZ : Z → Z)^[t] z ∈ C).card) ≤ M := by
      intro z
      let Tz : Finset ℕ := (Finset.range J).filter fun t => (σZ : Z → Z)^[t] z ∈ C
      have hex_k : ∀ t : ℕ, t ∈ Tz → ∃ kt ∈ K', orb kt = (σZ : Z → Z)^[t] z := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨kt, hkt, hEq⟩
        exact ⟨kt, hkt, hEq⟩
      let ktFn : ℕ → X := fun t => if h : t ∈ Tz then Classical.choose (hex_k t h) else Classical.arbitrary X
      let xtFn : ℕ → X := fun t => (T ^ (-(t : ℤ))) (ktFn t)
      have hkt_spec : ∀ t (ht : t ∈ Tz), ktFn t ∈ K' ∧ orb (ktFn t) = (σZ : Z → Z)^[t] z := by
        intro t ht; dsimp only [ktFn]; simp only [ht, ↓reduceDIte]; exact Classical.choose_spec (hex_k t ht)
      have hxt_orb : ∀ t ∈ Tz, orbitRecord T g (xtFn t) = z.1 := by
        intro t ht
        have h1 : orb (xtFn t) = z := by
          dsimp only [xtFn]
          rw [← horb_zpow, (hkt_spec t ht).2, ← zpow_apply_iterate, ← Homeomorph.mul_apply,
              ← zpow_add, neg_add_cancel, zpow_zero]
          rfl
        exact congrArg Subtype.val h1
      have hxt_notV : ∀ t ∈ Tz, xtFn t ∉ orbitThickening T V q := by
        intro t ht hmem
        have htJ : t < J := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        rw [mem_orbitThickening_iff] at hmem
        rcases hmem with ⟨i, hi, hiV⟩
        have hkt_mem : ktFn t ∈ orbitThickening T V Acut := by
          rw [mem_orbitThickening_iff]
          refine ⟨i - (t : ℤ), ?_, ?_⟩
          · rw [abs_le] at hi ⊢; dsimp only [Acut]; omega
          · dsimp only [xtFn] at hiV
            rw [← Homeomorph.mul_apply, ← zpow_add] at hiV
            rwa [show i + -(t : ℤ) = i - (t : ℤ) by ring] at hiV
        exact (hkt_spec t ht).1.2 hkt_mem
      have hxt_sep : ∀ t₁ ∈ Tz, ∀ t₂ ∈ Tz, t₁ ≠ t₂ → (1 : ℝ) ≤ dist (BJ (xtFn t₁)) (BJ (xtFn t₂)) := by
        intro t₁ ht₁ t₂ ht₂ hne
        have ht₁J : t₁ < J := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
        have ht₂J : t₂ < J := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
        let idx : Fin J := ⟨t₁, ht₁J⟩
        have hval1 : BJ (xtFn t₁) idx = 1 := by
          dsimp only [BJ, xtFn, idx]
          rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
          exact (hkt_spec t₁ ht₁).1.1
        have hval2 : BJ (xtFn t₂) idx = 0 := by
          dsimp only [BJ, xtFn, idx]
          rw [← Homeomorph.mul_apply, ← zpow_add]
          apply hb_zero
          intro hmemUb
          have hkt₂_Ub : ktFn t₂ ∈ Ub := hK_sub_Ub (hkt_spec t₂ ht₂).1.1
          have hdiff_ne : (t₁ : ℤ) + -(t₂ : ℤ) ≠ 0 := by omega
          have hdiff_abs : |(t₁ : ℤ) + -(t₂ : ℤ)| < (Lb : ℤ) := by
            rw [abs_lt]; constructor <;> omega
          exact Set.disjoint_left.mp (isTower_zpow_disjoint hUb_tower hdiff_ne hdiff_abs)
            hmemUb ⟨ktFn t₂, hkt₂_Ub, rfl⟩
        have hle := dist_le_pi_dist (BJ (xtFn t₁)) (BJ (xtFn t₂)) idx
        rw [hval1, hval2, Real.dist_eq, sub_zero, abs_one] at hle
        exact hle
      have hxt_inj : Set.InjOn xtFn (Tz : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ hEq
        by_contra hne
        have h1 := hxt_sep t₁ ht₁ t₂ ht₂ hne
        rw [hEq, dist_self] at h1
        linarith
      let E₀ : Finset X := Tz.image xtFn
      have hE₀_lt : E₀.card < M := hfiber_bound E₀
        (fun x hx y hy => by
          rcases Finset.mem_image.mp hx with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨t₂, ht₂, rfl⟩
          rw [hxt_orb t₁ ht₁, hxt_orb t₂ ht₂])
        (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          exact hxt_notV t ht)
        (fun x hx y hy hne => by
          rcases Finset.mem_image.mp hx with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨t₂, ht₂, rfl⟩
          have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
          linarith [hxt_sep t₁ ht₁ t₂ ht₂ htne])
      have hcard_eq : E₀.card = Tz.card := Finset.card_image_of_injOn hxt_inj
      have hle : Tz.card ≤ M := by omega
      convert hle
    obtain ⟨W, hW_marker⟩ := exists_marker_of_bounded_visits σZ hC_comp hC_orbit hM_pos (by omega : 1 ≤ n)
      hvisit hJ_gt
    -- Since X is nonempty, Z is nonempty, and any sweep-out set on a nonempty space is nonempty.
    have hW_ne : W.Nonempty := by
      let z₀ : Z := orb (Classical.arbitrary X)
      have hz₀ : z₀ ∈ ⋃ j : ℤ, ((σZ ^ j : Z ≃ₜ Z) : Z → Z) '' W := by
        rw [hW_marker.2.1]; exact Set.mem_univ z₀
      rcases Set.mem_iUnion.mp hz₀ with ⟨_, w₀, hw₀, _⟩
      exact ⟨w₀, hw₀⟩
    exact ⟨W, hW_ne, hW_marker⟩

end

end Unification.MeanDimensionCoords
