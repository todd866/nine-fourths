import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic
import Unification.MeanDimensionCoords

/-!
# Sharp discrete fiber bound for generic observables of marker systems

Formalises Sections 5 and 6 ("Adapted families and the synchronized fiber estimates" and "The sharp
discrete fiber bound") of "Mean dimension and finite-to-one maps" (2026), culminating in Theorem A:
for a compact metric homeomorphism `(X, T)` with the marker property and `k = mdim T < d`, the
continuous observables `f : X → [0, 1]^d` whose two-sided orbit record has at most
`⌊d / (d - k)⌋` points in every fibre form a dense `G_δ` subset in the uniform topology.

## Classical hypothesis structure

Reuses `Unification.MeanDimensionCoords.CountableClosedSumDim` (the classical countable closed sum
theorem for covering dimension on compact metric spaces, 1978, Theorem 1.5.3 / 3.1.8) for Lemma 4.1,
Proposition 4.2, and the covering dimension of finite unions of polytopes. No additional external
hypotheses are introduced: the uniform tower with small remainder and the polytope approximation
result (Lemma 6.1) are proved directly from the marker property and mean dimension.

## Definitions

- `flowThickening S σ F`: the symmetric `σ`-thickening `⋃ s ∈ [-σ, σ], S.act s '' F`.
- `ordinaryPieces`: the ordinary disclosed families `D(F, J, I) ∩ (X \ W^{[Q]})` built from
  disclosed suspension families `F_{p, j}` and interval families `J_fam`, `I_fam`.
- `exceptionalPieces`: the exceptional disclosed families `T^i C ∩ T^{z Q + i} B` (`z ∈ {-2, -1, 0, 1}`).

## Proved results

- `exists_gap_cover_of_disclosed_families` (Lemma 5.1): finite-coordinate open gap cover `G`
  separating thickened suspension families along flow translates `t ∈ [0, q]`.
- `ordinary_and_exceptional_adapted` (Lemma 5.2): ordinary and exceptional families are disclosed
  and the exceptional family is adapted to the ordinary family.
- `sync_fiber_count_ordinary`, `sync_fiber_count_exceptional` (Lemma 5.3): synchronized double-
  counting fiber bounds away from the thickened marker and inside a marker translate.
- `exists_tower_small_remainder`: single-tower construction with arbitrarily small orbit remainder
  density from the marker property.
- `exists_polytope_approx_of_mdim_lt` (Lemma 6.1): uniform approximation by observables whose
  orbit-word images lie in finite unions of polytopes of linear dimension growth `s * t + C₀`.
- `exists_openCover_diam_preimage_lt`, `exists_refined_cover_of_hasCoverDimLE` (Lemma 6.2):
  fibre-diameter open covers and finite-order refinements on compact metric quotients.
- `exists_approx_no_separated_fiber_tuple` (Proposition 6.3): arbitrarily close observables with no
  `η`-separated `r`-tuple in any orbit fibre whenever `mdim T < d - d / r`.
- `dense_isGδ_orbitRecord_fiber_le`, `dense_isGδ_orbitRecord_fiber_finite_ncard_le` (Theorem A):
  generic sharp discrete fiber bound `⌊d / (d - mdim T)⌋` in the uniform topology.

**THESIS.** On any compact metric system with the marker property and `mdim T < d`, synchronized
ordinary and exceptional disclosed families enforce the sharp multiplicity ceiling
`⌊d / (d - mdim T)⌋` on a dense `G_δ` set of continuous `d`-channel observables.
-/

namespace Unification.MeanDimensionFiberBound

open scoped ENNReal
open Unification.MeanDimension Unification.MeanDimensionMaps
open Unification.MeanDimensionFlow Unification.MeanDimensionFamilies
open Unification.MeanDimensionCoords

noncomputable section

/-! ### 1. Finite-coordinate separation (Lemma 5.1) -/

/-- Symmetric `σ`-thickening `F^[σ] = ⋃_{s ∈ [-σ, σ]} S_s F` along a continuous flow `S`. -/
def flowThickening {Y : Type*} [TopologicalSpace Y] (S : Flow Y) (σ : ℝ) (F : Set Y) : Set Y :=
  ⋃ s ∈ Set.Icc (-σ) σ, S.act s '' F

lemma subset_flowThickening {Y : Type*} [TopologicalSpace Y] (S : Flow Y) {σ : ℝ} (hσ : 0 ≤ σ)
    (F : Set Y) : F ⊆ flowThickening S σ F := by
  intro y hy
  refine Set.mem_iUnion₂.mpr ⟨0, ⟨by linarith, hσ⟩, y, hy, S.map_zero y⟩

lemma isCompact_flowThickening {Y : Type*} [MetricSpace Y] [CompactSpace Y] (S : Flow Y)
    {σ : ℝ} {F : Set Y} (hF : IsClosed F) : IsCompact (flowThickening S σ F) := by
  have hEq : flowThickening S σ F =
      (fun p : ℝ × Y => S.act p.1 p.2) '' (Set.Icc (-σ) σ ×ˢ F) := by
    ext y
    simp only [flowThickening, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨s, hs, z, hz, rfl⟩; exact ⟨s, z, ⟨hs, hz⟩, rfl⟩
    · rintro ⟨s, z, ⟨hs, hz⟩, rfl⟩; exact ⟨s, hs, z, hz, rfl⟩
  rw [hEq]
  exact (isCompact_Icc.prod hF.isCompact).image S.continuous_act

lemma flowAct_zeroSection_int {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (k : ℤ) (x : X) :
    (suspensionFlow T).act (k : ℝ) (UnitSuspension.zeroSection T x) =
      UnitSuspension.zeroSection T ((T ^ k) x) := by
  change UnitSuspension.ofProd T (x, 0 + (k : ℝ)) = UnitSuspension.ofProd T ((T ^ k) x, 0)
  rw [zero_add, UnitSuspension.ofProd_eq_iff]
  exact ⟨k, by ring, rfl⟩

/-- If `λ(x₁) = λ(x₂)` on the widened window `[a_j - q - 2, b_j + 2]`, then for every
`s ∈ [-q - 1, 1]`, the Lemma 4.1 quotient projections of `S_s [x₁, 0]` and `S_s [x₂, 0]` coincide. -/
private lemma coordQuotient_proj_eq_of_wideWord_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {N : ℕ} {D : Fin N → ℕ} (T : X ≃ₜ X)
    (u : (j : Fin N) → X → Fin (D j) → ℝ) (a b : Fin N → ℤ)
    (hab : ∀ j, a j ≤ b j) (q : ℕ)
    {x₁ x₂ : X}
    (hlam : fullWord T u (fun j => a j - (q : ℤ) - 2) (fun j => b j + 2) x₁ =
            fullWord T u (fun j => a j - (q : ℤ) - 2) (fun j => b j + 2) x₂)
    {s : ℝ} (hs : s ∈ Set.Icc (-(q : ℝ) - 1) 1) :
    CoordQuotient.proj T u a b ((suspensionFlow T).act s (UnitSuspension.zeroSection T x₁)) =
      CoordQuotient.proj T u a b ((suspensionFlow T).act s (UnitSuspension.zeroSection T x₂)) := by
  let m : ℤ := ⌊s⌋
  let r : ℝ := s - (m : ℝ)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s),
    le_of_lt (by linarith [Int.lt_floor_add_one s])⟩
  have hm_lo : -(q : ℤ) - 1 ≤ m := by
    have : ((-(q : ℤ) - 1 : ℤ) : ℝ) ≤ s := by push_cast; exact hs.1
    exact Int.le_floor.mpr this
  have hm_hi : m ≤ 1 := by
    have : m < 2 := by
      have h1 : (m : ℝ) ≤ s := Int.floor_le s
      have h2 : (m : ℝ) < (2 : ℤ) := by push_cast; linarith [hs.2]
      exact Int.cast_lt.mp h2
    omega
  have hrep : ∀ x : X,
      (suspensionFlow T).act s (UnitSuspension.zeroSection T x) =
        UnitSuspension.ofProd T ((T ^ m) x, r) := fun x => by
    change UnitSuspension.ofProd T (x, 0 + s) = UnitSuspension.ofProd T ((T ^ m) x, r)
    rw [zero_add, UnitSuspension.ofProd_eq_iff]
    exact ⟨m, by dsimp [r]; ring, rfl⟩
  rw [hrep x₁, hrep x₂, CoordQuotient.proj_ofProd_Icc T u a b _ hr,
      CoordQuotient.proj_ofProd_Icc T u a b _ hr]
  congr 1
  apply Subtype.ext
  funext ⟨j, k, c⟩
  dsimp only [fullWord]
  have hle : a j ≤ b j := hab j
  have hk_lt : k.val < (b j - a j).toNat + 1 := k.isLt
  have hk_le : (k.val : ℤ) ≤ b j - a j := by omega
  let idx : ℕ := ((m + (q : ℤ) + 2) + (k.val : ℤ)).toNat
  have hidx_cast : (idx : ℤ) = m + (q : ℤ) + 2 + (k.val : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have hidx_lt : idx < ((b j + 2) - (a j - (q : ℤ) - 2)).toNat + 1 := by omega
  have hEq := congrFun hlam ⟨j, ⟨idx, hidx_lt⟩, c⟩
  dsimp only [fullWord] at hEq
  have hexp : (a j - (q : ℤ) - 2) + (idx : ℤ) = a j + (k.val : ℤ) + m := by
    rw [hidx_cast]; ring
  rw [hexp] at hEq
  have hpow : ∀ x : X, (T ^ (a j + (k.val : ℤ))) ((T ^ m) x) = (T ^ (a j + (k.val : ℤ) + m)) x :=
    fun x => by rw [← Homeomorph.mul_apply, ← zpow_add]
  rw [hpow x₁, hpow x₂]
  exact hEq

/-- **Lemma 5.1 (finite-coordinate separation):** Given finitely many disclosed families `Ffam i`
on `UnitSuspension T` whose members are pullbacks `π_I⁻¹(C_F)` of closed sets in
`CoordQuotient T u a b`, such that the `σ`-thickenings `F^[σ]` (`0 < σ ≤ 1`) remain pairwise
disjoint within each family, there exists a finite open cover `G` of `X` consisting of pullbacks
under the widened word map `λ(x) = fullWord T u (a - q - 2) (b + 2) x` such that for every
`G ∈ G`, every `t ∈ [0, q]`, and every family `i`, `zeroSection '' G` meets at most one
`S_t '' F^[σ]` (`F ∈ Ffam i`). -/
theorem exists_gap_cover_of_disclosed_families {X : Type*} [MetricSpace X] [CompactSpace X]
    {N : ℕ} {D : Fin N → ℕ} (T : X ≃ₜ X)
    {u : (j : Fin N) → X → Fin (D j) → ℝ} (hu : ∀ j, Continuous (u j))
    (a b : Fin N → ℤ) (hab : ∀ j, a j ≤ b j)
    (q : ℕ) {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le1 : σ ≤ 1)
    {M : ℕ} (Ffam : Fin M → Finset (Set (UnitSuspension T)))
    (hF_dis : ∀ i, IsDisclosedFamily (Ffam i))
    (hF_pull : ∀ i, ∀ F ∈ Ffam i, ∃ C : Set (CoordQuotient T u a b),
      IsClosed C ∧ F = CoordQuotient.proj T u a b ⁻¹' C)
    (hF_thick_disj : ∀ i, ∀ F₁ ∈ Ffam i, ∀ F₂ ∈ Ffam i, F₁ ≠ F₂ →
      Disjoint (flowThickening (suspensionFlow T) σ F₁)
        (flowThickening (suspensionFlow T) σ F₂)) :
    let a' : Fin N → ℤ := fun j => a j - (q : ℤ) - 2
    let b' : Fin N → ℤ := fun j => b j + 2
    let lam : X → BlockIdx D a' b' → ℝ := fullWord T u a' b'
    ∃ H : Finset (Set (Set.range lam)),
      IsFiniteOpenCover H ∧
      ∀ h ∈ H, ∀ t ∈ Set.Icc (0 : ℝ) (q : ℝ), ∀ i : Fin M,
        ∀ F₁ ∈ Ffam i, ∀ F₂ ∈ Ffam i,
          (∃ x₁ : X, (⟨lam x₁, ⟨x₁, rfl⟩⟩ : Set.range lam) ∈ h ∧
            UnitSuspension.zeroSection T x₁ ∈ (suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F₁) →
          (∃ x₂ : X, (⟨lam x₂, ⟨x₂, rfl⟩⟩ : Set.range lam) ∈ h ∧
            UnitSuspension.zeroSection T x₂ ∈ (suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F₂) →
          F₁ = F₂ := by
  classical
  intro a' b' lam
  have hlam_cont : Continuous lam := continuous_fullWord T hu a' b'
  let lamR : X → Set.range lam := fun x => ⟨lam x, ⟨x, rfl⟩⟩
  have hlamR_cont : Continuous lamR := hlam_cont.subtype_mk _
  have hrange_comp : IsCompact (Set.range lam) := CoordQuotient.isCompact_fullWord_range T hu a' b'
  have : CompactSpace (Set.range lam) := isCompact_iff_compactSpace.mp hrange_comp
  have hπ_cont : Continuous (CoordQuotient.proj T u a b) := CoordQuotient.continuous_proj T hu a b
  -- For each F, define R(F) ⊆ Set.range lam × [0, q] as the compact projection of the thickening.
  let Rset : Set (UnitSuspension T) → Set (Set.range lam × Set.Icc (0 : ℝ) (q : ℝ)) := fun F =>
    (fun p : (X × Set.Icc (0 : ℝ) (q : ℝ)) × Set.Icc (-σ) σ => (lamR p.1.1, p.1.2)) ''
      {p : (X × Set.Icc (0 : ℝ) (q : ℝ)) × Set.Icc (-σ) σ |
        (suspensionFlow T).act (-p.1.2.1 - p.2.1) (UnitSuspension.zeroSection T p.1.1) ∈ F}
  have hR_comp : ∀ i, ∀ F ∈ Ffam i, IsCompact (Rset F) := by
    intro i F hF
    have hcl : IsClosed {p : (X × Set.Icc (0 : ℝ) (q : ℝ)) × Set.Icc (-σ) σ |
        (suspensionFlow T).act (-p.1.2.1 - p.2.1) (UnitSuspension.zeroSection T p.1.1) ∈ F} := by
      refine (hF_dis i |>.1 F hF).1.preimage ?_
      have ht : Continuous (fun p : (X × Set.Icc (0 : ℝ) (q : ℝ)) × Set.Icc (-σ) σ =>
          -p.1.2.1 - p.2.1) :=
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).neg.sub
          (continuous_subtype_val.comp continuous_snd)
      have hx : Continuous (fun p : (X × Set.Icc (0 : ℝ) (q : ℝ)) × Set.Icc (-σ) σ =>
          UnitSuspension.zeroSection T p.1.1) :=
        (UnitSuspension.continuous_zeroSection T).comp (continuous_fst.comp continuous_fst)
      exact (suspensionFlow T).continuous_act.comp (ht.prodMk hx)
    have hmap : Continuous (fun p : (X × Set.Icc (0 : ℝ) (q : ℝ)) × Set.Icc (-σ) σ =>
        (lamR p.1.1, p.1.2)) :=
      (hlamR_cont.comp (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)
    exact hcl.isCompact.image hmap
  have hR_iff : ∀ i, ∀ F ∈ Ffam i, ∀ (x : X) (t : Set.Icc (0 : ℝ) (q : ℝ)),
      UnitSuspension.zeroSection T x ∈
        (suspensionFlow T).act t.1 '' flowThickening (suspensionFlow T) σ F ↔
      (lamR x, t) ∈ Rset F := by
    intro i F hF x t
    obtain ⟨CF, _, hCF_eq⟩ := hF_pull i F hF
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨v, hv, z, hzF, rfl⟩
      refine ⟨((x, t), ⟨v, hv⟩), ?_, rfl⟩
      change (suspensionFlow T).act (-t.1 - v) (UnitSuspension.zeroSection T x) ∈ F
      have hback : (suspensionFlow T).act (-t.1 - v) (UnitSuspension.zeroSection T x) = z := by
        rw [← hxy, ← (suspensionFlow T).map_add, ← (suspensionFlow T).map_add]
        have hzero : v + (t.1 + (-t.1 - v)) = 0 := by ring
        rw [hzero, (suspensionFlow T).map_zero]
      rwa [hback]
    · rintro ⟨⟨⟨x', t'⟩, ⟨v, hv⟩⟩, hmem, hEq⟩
      have hlam_eq : lam x' = lam x := congrArg Subtype.val (congrArg Prod.fst hEq)
      have ht_eq : t' = t := congrArg Prod.snd hEq
      subst t'
      have hs_Icc : -t.1 - v ∈ Set.Icc (-(q : ℝ) - 1) 1 := by
        constructor <;> linarith [t.2.1, t.2.2, hv.1, hv.2, hσ_le1]
      have hproj_eq :
          CoordQuotient.proj T u a b ((suspensionFlow T).act (-t.1 - v) (UnitSuspension.zeroSection T x')) =
          CoordQuotient.proj T u a b ((suspensionFlow T).act (-t.1 - v) (UnitSuspension.zeroSection T x)) :=
        coordQuotient_proj_eq_of_wideWord_eq T u a b hab q hlam_eq hs_Icc
      have hx_in_F : (suspensionFlow T).act (-t.1 - v) (UnitSuspension.zeroSection T x) ∈ F := by
        rw [hCF_eq] at hmem ⊢
        change CoordQuotient.proj T u a b ((suspensionFlow T).act (-t.1 - v) (UnitSuspension.zeroSection T x')) ∈ CF at hmem
        change CoordQuotient.proj T u a b ((suspensionFlow T).act (-t.1 - v) (UnitSuspension.zeroSection T x)) ∈ CF
        rwa [← hproj_eq]
      refine ⟨(suspensionFlow T).act v ((suspensionFlow T).act (-t.1 - v) (UnitSuspension.zeroSection T x)),
        Set.mem_iUnion₂.mpr ⟨v, hv, _, hx_in_F, rfl⟩, ?_⟩
      rw [← (suspensionFlow T).map_add, ← (suspensionFlow T).map_add]
      have hzero : -t.1 - v + (v + t.1) = 0 := by ring
      rw [hzero, (suspensionFlow T).map_zero]
  -- For each family i and distinct F₁, F₂ ∈ Ffam i, find positive z-separation δ(i, F₁, F₂) > 0.
  have hpair_sep : ∀ (i : Fin M) (F₁ F₂ : Set (UnitSuspension T)),
      F₁ ∈ Ffam i → F₂ ∈ Ffam i → F₁ ≠ F₂ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : Set.range lam) (t : Set.Icc (0 : ℝ) (q : ℝ)),
        (z₁, t) ∈ Rset F₁ → (z₂, t) ∈ Rset F₂ → δ ≤ dist z₁ z₂ := by
    intro i F₁ F₂ hF₁ hF₂ hne
    let K : Set (Set.range lam × Set.range lam × Set.Icc (0 : ℝ) (q : ℝ)) :=
      {p | (p.1, p.2.2) ∈ Rset F₁ ∧ (p.2.1, p.2.2) ∈ Rset F₂}
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {p : Set.range lam × Set.range lam × Set.Icc (0 : ℝ) (q : ℝ) |
          (p.1, p.2.2) ∈ Rset F₁} :=
        (hR_comp i F₁ hF₁).isClosed.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have h2 : IsClosed {p : Set.range lam × Set.range lam × Set.Icc (0 : ℝ) (q : ℝ) |
          (p.2.1, p.2.2) ∈ Rset F₂} :=
        (hR_comp i F₂ hF₂).isClosed.preimage ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
      exact h1.inter h2
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, one_pos, fun z₁ z₂ t h1 h2 => ?_⟩
      exfalso
      have : (z₁, z₂, t) ∈ K := ⟨h1, h2⟩
      rw [hKe] at this
      exact this
    · let fdist : Set.range lam × Set.range lam × Set.Icc (0 : ℝ) (q : ℝ) → ℝ :=
        fun p => dist p.1 p.2.1
      have hfdist_cont : Continuous fdist :=
        continuous_dist.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      obtain ⟨⟨z₁₀, z₂₀, t₀⟩, hmem₀, hmin⟩ := hK_closed.isCompact.exists_isMinOn hKne hfdist_cont.continuousOn
      have hne_z : z₁₀ ≠ z₂₀ := by
        intro hEq
        subst hEq
        rcases z₁₀.2 with ⟨x, hx⟩
        have hz_eq : z₁₀ = lamR x := Subtype.ext hx.symm
        rw [hz_eq] at hmem₀
        have h1 := (hR_iff i F₁ hF₁ x t₀).mpr hmem₀.1
        have h2 := (hR_iff i F₂ hF₂ x t₀).mpr hmem₀.2
        rcases h1 with ⟨y₁, hy₁, hEq₁⟩
        rcases h2 with ⟨y₂, hy₂, hEq₂⟩
        have hy_eq : y₁ = y₂ := ((suspensionFlow T).timeHomeomorph t₀.1).injective (hEq₁.trans hEq₂.symm)
        subst hy_eq
        exact Set.disjoint_left.mp (hF_thick_disj i F₁ hF₁ F₂ hF₂ hne) hy₁ hy₂
      refine ⟨dist z₁₀ z₂₀, dist_pos.mpr hne_z, fun z₁ z₂ t h1 h2 => ?_⟩
      change fdist (z₁₀, z₂₀, t₀) ≤ fdist (z₁, z₂, t)
      exact hmin (show (z₁, z₂, t) ∈ K from ⟨h1, h2⟩)
  -- Take a single positive δ below all pair separations.
  let Triples := Finset.univ.sigma fun i : Fin M =>
    (Ffam i ×ˢ Ffam i).filter fun p => p.1 ≠ p.2
  have hTriples_sep : ∀ tr ∈ Triples, ∃ δ : ℝ, 0 < δ ∧
      ∀ (z₁ z₂ : Set.range lam) (t : Set.Icc (0 : ℝ) (q : ℝ)),
        (z₁, t) ∈ Rset tr.2.1 → (z₂, t) ∈ Rset tr.2.2 → δ ≤ dist z₁ z₂ := by
    intro tr htr
    rcases Finset.mem_sigma.mp htr with ⟨_, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hp', hne⟩
    rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
    exact hpair_sep tr.1 tr.2.1 tr.2.2 h1 h2 hne
  let δOf : (Σ _i : Fin M, Set (UnitSuspension T) × Set (UnitSuspension T)) → ℝ := fun tr =>
    if h : tr ∈ Triples then Classical.choose (hTriples_sep tr h) else 1
  let Sδ : Finset ℝ := insert 1 (Triples.image δOf)
  let δ : ℝ := Sδ.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact one_pos
    · rcases Finset.mem_image.mp hv' with ⟨tr, htr, rfl⟩
      dsimp only [δOf]; rw [dif_pos htr]
      exact (Classical.choose_spec (hTriples_sep tr htr)).1
  have hδ_le : ∀ (i : Fin M) (F₁ F₂ : Set (UnitSuspension T)),
      F₁ ∈ Ffam i → F₂ ∈ Ffam i → F₁ ≠ F₂ →
      ∀ (z₁ z₂ : Set.range lam) (t : Set.Icc (0 : ℝ) (q : ℝ)),
        (z₁, t) ∈ Rset F₁ → (z₂, t) ∈ Rset F₂ → δ ≤ dist z₁ z₂ := by
    intro i F₁ F₂ hF₁ hF₂ hne z₁ z₂ t h1 h2
    let tr : Σ _i : Fin M, Set (UnitSuspension T) × Set (UnitSuspension T) := ⟨i, (F₁, F₂)⟩
    have htr : tr ∈ Triples := Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF₁, hF₂⟩, hne⟩⟩
    have hle1 : δ ≤ δOf tr := Finset.min'_le Sδ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htr))
    have hspec := (Classical.choose_spec (hTriples_sep tr htr)).2 z₁ z₂ t h1 h2
    dsimp only [δOf] at hle1
    rw [dif_pos htr] at hle1
    exact hle1.trans hspec
  -- Cover Set.range lam by finitely many open balls of radius δ / 3 (diameter < δ).
  have hcover : (Set.univ : Set (Set.range lam)) ⊆ ⋃ z : Set.range lam, Metric.ball z (δ / 3) :=
    fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨pts, hpts⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Set.range lam => Metric.ball z (δ / 3)) (fun _ => Metric.isOpen_ball) hcover
  let H : Finset (Set (Set.range lam)) := pts.image fun z => Metric.ball z (δ / 3)
  refine ⟨H, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
    exact Metric.isOpen_ball
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro z hz
    have hz' := hpts hz
    simp only [Set.mem_iUnion, exists_prop] at hz' ⊢
    rcases hz' with ⟨z₀, hz₀, hzz₀⟩
    exact ⟨Metric.ball z₀ (δ / 3), Finset.mem_image_of_mem _ hz₀, hzz₀⟩
  · intro h hh t ht i F₁ hF₁ F₂ hF₂ ⟨x₁, hx₁h, hx₁F⟩ ⟨x₂, hx₂h, hx₂F⟩
    by_contra hne
    rcases Finset.mem_image.mp hh with ⟨z₀, _, rfl⟩
    have h1 := (hR_iff i F₁ hF₁ x₁ ⟨t, ht⟩).mp hx₁F
    have h2 := (hR_iff i F₂ hF₂ x₂ ⟨t, ht⟩).mp hx₂F
    have hsep := hδ_le i F₁ F₂ hF₁ hF₂ hne (lamR x₁) (lamR x₂) ⟨t, ht⟩ h1 h2
    have hball1 : dist (lamR x₁) z₀ < δ / 3 := hx₁h
    have hball2 : dist (lamR x₂) z₀ < δ / 3 := hx₂h
    have htri : dist (lamR x₁) (lamR x₂) ≤ dist (lamR x₁) z₀ + dist z₀ (lamR x₂) := dist_triangle _ _ _
    rw [dist_comm z₀ (lamR x₂)] at htri
    linarith

/-! ### 2. Adapted families and synchronized fiber estimates (Lemmas 5.2–5.3) -/

/-- The basic flow piece `D(F, J, I)` on `UnitSuspension T` for a suspension set `F`, time interval
`J ⊆ [0, q)`, and level interval `I ⊆ ℝ`. -/
def suspPiece {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) (q : ℕ)
    (φ : UnitSuspension T → ℝ)
    (F : Set (UnitSuspension T)) (J I : Set ℝ) : Set (UnitSuspension T) :=
  {y : UnitSuspension T | ∃ z ∈ F, ∃ t ∈ J, y = (suspensionFlow T).act t z ∧
    (∃ m : ℤ, φ y - t = (m : ℝ) * (q : ℝ)) ∧ φ y ∈ I}

/-- The ordinary piece on `X`: restriction of `suspPiece` to the zero section outside `W^{[Q]}`. -/
def ordinaryPiece {X : Type*} [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X) (q Q : ℕ)
    (W : Set X) (φ : UnitSuspension T → ℝ)
    (F : Set (UnitSuspension T)) (J I : Set ℝ) : Set X :=
  (UnitSuspension.zeroSection T ⁻¹' suspPiece T q φ F J I) ∩ (orbitThickening T W Q)ᶜ

/-- The exceptional piece `E(C, i, z) = T^i C ∩ T^{z Q + i} B` on `X`. -/
def exceptionalPiece {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (Q : ℕ) (B : Set X)
    (C : Set X) (i : Fin Q) (z : ℤ) : Set X :=
  (((T ^ (i.val : ℤ) : X ≃ₜ X) : X → X) '' C) ∩
    (((T ^ (z * (Q : ℤ) + (i.val : ℤ)) : X ≃ₜ X) : X → X) '' B)

/-- The four marker shifts `{-2, -1, 0, 1}` used for exceptional pieces. -/
def markerShiftFinset : Finset ℤ := {-2, -1, 0, 1}

lemma mem_markerShiftFinset (z : ℤ) :
    z ∈ markerShiftFinset ↔ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 := by
  simp [markerShiftFinset]

/-- Auxiliary: positive minimum distance between distinct compact closed sets in a disclosed family. -/
private lemma exists_pos_gap_disclosed {Y : Type*} [MetricSpace Y]
    {A : Finset (Set Y)} (hA : IsDisclosedFamily A) (hcomp : ∀ s ∈ A, IsCompact s) :
    ∃ η : ℝ, 0 < η ∧ ∀ s₁ ∈ A, ∀ s₂ ∈ A, s₁ ≠ s₂ →
      ∀ x ∈ s₁, ∀ y ∈ s₂, η ≤ dist x y := by
  classical
  have hpair : ∀ s₁ ∈ A, ∀ s₂ ∈ A, s₁ ≠ s₂ →
      ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s₁, ∀ y ∈ s₂, d ≤ dist x y := by
    intro s₁ hs₁ s₂ hs₂ hne
    have hdisj : Disjoint s₁ s₂ := hA.2 hs₁ hs₂ hne
    have hprod : IsCompact (s₁ ×ˢ s₂) := (hcomp s₁ hs₁).prod (hcomp s₂ hs₂)
    have hne_prod : (s₁ ×ˢ s₂).Nonempty := (hA.1 s₁ hs₁).2.prod (hA.1 s₂ hs₂).2
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
      hprod.exists_isMinOn hne_prod continuous_dist.continuousOn
    have hxy : x₀ ≠ y₀ := fun h => Set.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
    exact ⟨dist x₀ y₀, dist_pos.mpr hxy, fun x hx y hy => hmin (Set.mk_mem_prod hx hy)⟩
  let Pairs := (A ×ˢ A).filter fun p => p.1 ≠ p.2
  have hPairs : ∀ p ∈ Pairs, ∃ d : ℝ, 0 < d ∧ ∀ x ∈ p.1, ∀ y ∈ p.2, d ≤ dist x y := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hprod, hne⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    exact hpair p.1 h1 p.2 h2 hne
  let dOf : Set Y × Set Y → ℝ := fun p => if h : p ∈ Pairs then Classical.choose (hPairs p h) else 1
  let S : Finset ℝ := insert 1 (Pairs.image dOf)
  let η : ℝ := S.min' (Finset.insert_nonempty _ _)
  refine ⟨η, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact one_pos
    · rcases Finset.mem_image.mp hv' with ⟨p, hp, rfl⟩
      dsimp only [dOf]; rw [dif_pos hp]
      exact (Classical.choose_spec (hPairs p hp)).1
  · intro s₁ hs₁ s₂ hs₂ hne x hx y hy
    have hp : (s₁, s₂) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁, hs₂⟩, hne⟩
    have hle : η ≤ dOf (s₁, s₂) := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
    dsimp only [dOf] at hle
    rw [dif_pos hp] at hle
    exact hle.trans ((Classical.choose_spec (hPairs (s₁, s₂) hp)).2 x hx y hy)

/-- Closedness of `suspPiece T q φ F J I` when `F` is closed, `J ⊆ [0, q)` and `I` are closed
intervals, and `φ` is continuous. -/
private lemma isClosed_suspPiece {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {q : ℕ} (hq : 1 ≤ q) {φ : UnitSuspension T → ℝ} (hφ : Continuous φ)
    {F : Set (UnitSuspension T)} (hF : IsClosed F)
    {J I : Set ℝ} (hJ : IsClosedInterval J) (hJsub : J ⊆ Set.Ico (0 : ℝ) (q : ℝ))
    (hI : IsClosed I) :
    IsClosed (suspPiece T q φ F J I) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφ_bdd : ∃ M : ℝ, 0 < M ∧ ∀ y : UnitSuspension T, |φ y| < M := by
    rcases isEmpty_or_nonempty (UnitSuspension T) with hE | hN
    · exact ⟨1, one_pos, fun y => hE.elim y⟩
    · obtain ⟨y₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_abs.comp hφ).continuousOn
      refine ⟨|φ y₀| + 1, by positivity, fun y => ?_⟩
      have hle : |φ y| ≤ |φ y₀| := hmax (Set.mem_univ y)
      linarith
  obtain ⟨M, _, hM_bound⟩ := hφ_bdd
  let mBound : ℕ := Nat.ceil ((M + (q : ℝ)) / (q : ℝ)) + 1
  let mRange : Finset ℤ := Finset.Icc (-(mBound : ℤ)) (mBound : ℤ)
  let K : Set (UnitSuspension T × ℝ) :=
    (F ×ˢ J) ∩ {p | (∃ m ∈ mRange, φ ((suspensionFlow T).act p.2 p.1) - p.2 = (m : ℝ) * (q : ℝ)) ∧
      φ ((suspensionFlow T).act p.2 p.1) ∈ I}
  have hJ_comp : IsCompact J :=
    isCompact_Icc.of_isClosed_subset hJ.isClosed (hJsub.trans Set.Ico_subset_Icc_self)
  have hK_closed : IsClosed K := by
    refine (hF.prod hJ.isClosed).inter ?_
    have hact : Continuous (fun p : UnitSuspension T × ℝ => (suspensionFlow T).act p.2 p.1) :=
      (suspensionFlow T).continuous_act.comp (continuous_snd.prodMk continuous_fst)
    have h1 : IsClosed {p : UnitSuspension T × ℝ |
        ∃ m ∈ mRange, φ ((suspensionFlow T).act p.2 p.1) - p.2 = (m : ℝ) * (q : ℝ)} := by
      have hEq : {p : UnitSuspension T × ℝ |
          ∃ m ∈ mRange, φ ((suspensionFlow T).act p.2 p.1) - p.2 = (m : ℝ) * (q : ℝ)} =
          ⋃ m ∈ mRange, {p : UnitSuspension T × ℝ |
            φ ((suspensionFlow T).act p.2 p.1) - p.2 = (m : ℝ) * (q : ℝ)} := by ext p; simp
      rw [hEq]
      exact isClosed_biUnion_finset fun m _ =>
        isClosed_eq ((hφ.comp hact).sub continuous_snd) continuous_const
    exact h1.inter (hI.preimage (hφ.comp hact))
  have hK_comp : IsCompact K := (hF.isCompact.prod hJ_comp).of_isClosed_subset hK_closed Set.inter_subset_left
  have himg : (fun p : UnitSuspension T × ℝ => (suspensionFlow T).act p.2 p.1) '' K =
      suspPiece T q φ F J I := by
    ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨⟨hzF, htJ⟩, ⟨m, _, hm⟩, hφI⟩, rfl⟩
      exact ⟨z, hzF, t, htJ, rfl, ⟨m, hm⟩, hφI⟩
    · rintro ⟨z, hzF, t, htJ, rfl, ⟨m, hm⟩, hφI⟩
      refine ⟨(z, t), ⟨⟨hzF, htJ⟩, ⟨m, ?_, hm⟩, hφI⟩, rfl⟩
      rw [Finset.mem_Icc]
      have hφb := hM_bound ((suspensionFlow T).act t z)
      have ht_b := hJsub htJ
      have hm_abs : |(m : ℝ)| * (q : ℝ) < M + (q : ℝ) := by
        have h1 : |(m : ℝ) * (q : ℝ)| = |φ ((suspensionFlow T).act t z) - t| := by rw [← hm]
        rw [abs_mul, abs_of_pos hq_pos] at h1
        have h2 : |φ ((suspensionFlow T).act t z) - t| ≤ |φ ((suspensionFlow T).act t z)| + |t| :=
          abs_sub _ _
        have h3 : |t| < (q : ℝ) := by rw [abs_of_nonneg ht_b.1]; exact ht_b.2
        linarith
      have hm_lt : |(m : ℝ)| < (mBound : ℝ) := by
        have h1 : |(m : ℝ)| < (M + (q : ℝ)) / (q : ℝ) := (lt_div_iff₀ hq_pos).mpr hm_abs
        have h2 := Nat.le_ceil ((M + (q : ℝ)) / (q : ℝ))
        dsimp only [mBound]; push_cast; linarith
      have h2 := abs_lt.mp hm_lt
      have hlo : -(mBound : ℤ) < m := Int.cast_lt.mp (by push_cast; exact h2.1)
      have hhi : m < (mBound : ℤ) := Int.cast_lt.mp (by exact_mod_cast h2.2)
      omega
  rw [← himg]
  exact (hK_comp.image ((suspensionFlow T).continuous_act.comp (continuous_snd.prodMk continuous_fst))).isClosed

/-- Uniqueness of the remainder `t ∈ [0, q)` with `φ y - t ∈ qℤ`. -/
private lemma rem_unique_of_Ico {q : ℕ} (hq : 1 ≤ q) {val t₁ t₂ : ℝ} {m₁ m₂ : ℤ}
    (ht₁ : t₁ ∈ Set.Ico (0 : ℝ) (q : ℝ)) (ht₂ : t₂ ∈ Set.Ico (0 : ℝ) (q : ℝ))
    (h₁ : val - t₁ = (m₁ : ℝ) * (q : ℝ)) (h₂ : val - t₂ = (m₂ : ℝ) * (q : ℝ)) :
    t₁ = t₂ ∧ m₁ = m₂ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : ((m₁ - m₂ : ℤ) : ℝ) * (q : ℝ) = t₂ - t₁ := by push_cast; linarith
  have habs : |((m₁ - m₂ : ℤ) : ℝ)| < 1 := by
    have h1 : |t₂ - t₁| < (q : ℝ) := by
      rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    rw [← hdiff, abs_mul, abs_of_pos hq_pos] at h1
    exact (mul_lt_iff_lt_one_left hq_pos).mp (by linarith)
  have hzero : m₁ - m₂ = 0 := by
    have h := abs_lt.mp habs
    have hlo : (-1 : ℤ) < m₁ - m₂ := Int.cast_lt.mp (by exact_mod_cast h.1)
    have hhi : m₁ - m₂ < (1 : ℤ) := Int.cast_lt.mp (by exact_mod_cast h.2)
    omega
  have hm : m₁ = m₂ := by omega
  exact ⟨by rw [hm] at h₁; linarith, hm⟩

/-- **Section 5 core construction + Lemma 5.2 (Adaptedness):**
Given the Section 5 parameters (`q ≥ 3`, `Q ≥ 2q`, `d ≥ 1`, `0 < σ ≤ 1`, open `W ⊆ B` closed with
`B` a `(4Q + 1)`-tower, bounded continuous `ξ` satisfying (5.1) with `|ξ| < M`, suspension disclosed
families `Ffam p j` whose `σ`-thickenings are disjoint within each family):
1. Constructs interval families `Jall`, `J_fam : Fin q → Finset (Set ℝ)`, `I_fam : Finset (Set ℝ)`,
   gap threshold `γ > 0`, and ordinary disclosed families `D_fam : Fin d → Finset (Set X)`.
2. For any open gap cover `G` satisfying Lemma 5.1's property and any root disclosed families
   `C_fam : Fin Q → Fin d → Finset (Set X)` satisfying (5.3) (`diam(ξ '' C) < γ` and
   `T^i '' C ⊆ G` for some `G ∈ G`), the exceptional families `E_fam j` are disclosed and
   adapted to `D_fam j`. -/
theorem exists_ordinary_pieces_and_gap {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {q Q d : ℕ} (hq : 3 ≤ q) (hQ : 2 * q ≤ Q) (_hd : 1 ≤ d)
    {σ M : ℝ} (hσ_pos : 0 < σ) (_hσ_le1 : σ ≤ 1) (hM_pos : 0 < M)
    {W : Set X} (hW_open : IsOpen W)
    {ξ : X → ℝ} (hξ_cont : Continuous ξ) (hξ_bdd : ∀ x, |ξ x| < M)
    (Ffam : Fin q → Fin d → Finset (Set (UnitSuspension T)))
    (hF_dis : ∀ p j, IsDisclosedFamily (Ffam p j)) :
    ∃ (Jall : Finset (Set ℝ)) (J_fam : Fin q → Finset (Set ℝ)) (I_fam : Finset (Set ℝ))
      (γ : ℝ) (D_fam : Fin d → Finset (Set X)),
      0 < γ ∧
      IsDisclosedFamily Jall ∧
      (∀ J ∈ Jall, IsClosedInterval J ∧ J ⊆ Set.Ico (0 : ℝ) (q : ℝ) ∧ Metric.diam J < σ) ∧
      Pairwise (Function.onFun Disjoint J_fam) ∧
      (Finset.univ.biUnion J_fam = Jall) ∧
      (∀ p, IsDisclosedFamily (J_fam p)) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1,
        q - 2 ≤ (by classical exact (Finset.univ.filter fun p : Fin q =>
          ∃ ℓ : Fin q, r + (ℓ.val : ℝ) ∈ disclosedUnion (J_fam p)).card)) ∧
      IsDisclosedFamily I_fam ∧
      (∀ I ∈ I_fam, IsClosedInterval I ∧ I ⊆ Set.Ico (-M) M ∧ Metric.diam I < σ) ∧
      (∀ t : ℝ, Set.Subsingleton
        ((Set.range (fun n : ℤ => t + (n : ℝ))) ∩ (Set.Icc (-M) M \ disclosedUnion I_fam))) ∧
      -- Periodic interval gap γ for Jall and I_fam
      (∀ I₁ ∈ I_fam, ∀ I₂ ∈ I_fam, I₁ ≠ I₂ → ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, γ ≤ |u₁ - u₂|) ∧
      (∀ J₁ ∈ Jall, ∀ J₂ ∈ Jall, ∀ m₁ m₂ : ℤ, (J₁ ≠ J₂ ∨ m₁ ≠ m₂) →
        ∀ u₁ ∈ J₁, ∀ u₂ ∈ J₂, γ ≤ |(u₁ + (m₁ : ℝ) * (q : ℝ)) - (u₂ + (m₂ : ℝ) * (q : ℝ))|) ∧
      -- Ordinary families D_fam j are disclosed and explicitly characterized
      (∀ j, IsDisclosedFamily (D_fam j)) ∧
      (∀ j D, D ∈ D_fam j ↔ D.Nonempty ∧
        ∃ (p : Fin q) (F : Set (UnitSuspension T)) (J I : Set ℝ),
          F ∈ Ffam p j ∧ J ∈ J_fam p ∧ I ∈ I_fam ∧
          D = ordinaryPiece T q Q W (linInterpScalar T ξ) F J I) ∧
      -- Thickening containment for every ordinary piece
      (∀ j p F J I, F ∈ Ffam p j → J ∈ J_fam p → I ∈ I_fam →
        ∀ t₀ ∈ J, ∀ x ∈ ordinaryPiece T q Q W (linInterpScalar T ξ) F J I,
          UnitSuspension.zeroSection T x ∈
            (suspensionFlow T).act t₀ '' flowThickening (suspensionFlow T) σ F) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ : UnitSuspension T → ℝ := linInterpScalar T ξ
  have hφ_cont : Continuous φ := continuous_linInterpScalar T hξ_cont
  obtain ⟨Jall, J_fam, hJall_dis, hJall_props, hJfam_disj, hJfam_union, hJfam_dis, hJfam_hit⟩ :=
    exists_disclosed_intervals_partition (by omega : 2 ≤ q) hσ_pos
  obtain ⟨I_fam, hIfam_dis, hIfam_props, hIfam_coset⟩ :=
    exists_disclosed_intervals_coset hσ_pos (by linarith : -M < M)
  -- Compute gap γ > 0 for I_fam and periodic translates {J + q*m : J ∈ Jall, m ∈ ℤ}.
  have hJall_comp : ∀ J ∈ Jall, IsCompact J := fun J hJ =>
    isCompact_Icc.of_isClosed_subset (hJall_props J hJ).1.isClosed
      ((hJall_props J hJ).2.1.trans Set.Ico_subset_Icc_self)
  have hIfam_comp : ∀ I ∈ I_fam, IsCompact I := fun I hI =>
    isCompact_Icc.of_isClosed_subset (hIfam_props I hI).1.isClosed
      ((hIfam_props I hI).2.1.trans Set.Ico_subset_Icc_self)
  obtain ⟨η₁, hη₁_pos, hη₁_gap⟩ := exists_pos_gap_disclosed hJall_dis hJall_comp
  obtain ⟨η₃, hη₃_pos, hη₃_gap⟩ := exists_pos_gap_disclosed hIfam_dis hIfam_comp
  -- Upper margin η₂ > 0 so every J ∈ Jall satisfies J ⊆ [0, q - η₂].
  have hJ_margin : ∀ J ∈ Jall, ∃ mJ : ℝ, 0 < mJ ∧ ∀ u ∈ J, u ≤ (q : ℝ) - mJ := by
    intro J hJ
    rcases (hJall_props J hJ).1 with ⟨cJ, dJ, hcd, rfl⟩
    have hd_lt : dJ < (q : ℝ) := ((hJall_props (Set.Icc cJ dJ) hJ).2.1 (Set.right_mem_Icc.mpr hcd)).2
    exact ⟨(q : ℝ) - dJ, sub_pos.mpr hd_lt, fun u hu => by linarith [hu.2]⟩
  let mOf : Set ℝ → ℝ := fun J => if h : J ∈ Jall then Classical.choose (hJ_margin J h) else 1
  let Sm : Finset ℝ := insert 1 (Jall.image mOf)
  let η₂ : ℝ := Sm.min' (Finset.insert_nonempty _ _)
  have hη₂_pos : 0 < η₂ := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact one_pos
    · rcases Finset.mem_image.mp hv' with ⟨J, hJ, rfl⟩
      dsimp only [mOf]; rw [dif_pos hJ]
      exact (Classical.choose_spec (hJ_margin J hJ)).1
  have hη₂_ub : ∀ J ∈ Jall, ∀ u ∈ J, u ≤ (q : ℝ) - η₂ := by
    intro J hJ u hu
    have hle : η₂ ≤ mOf J := Finset.min'_le Sm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hJ))
    dsimp only [mOf] at hle; rw [dif_pos hJ] at hle
    linarith [(Classical.choose_spec (hJ_margin J hJ)).2 u hu]
  let γ : ℝ := min (min η₁ η₂) η₃
  have hγ_pos : 0 < γ := lt_min (lt_min hη₁_pos hη₂_pos) hη₃_pos
  have hγ_I : ∀ I₁ ∈ I_fam, ∀ I₂ ∈ I_fam, I₁ ≠ I₂ → ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, γ ≤ |u₁ - u₂| := by
    intro I₁ hI₁ I₂ hI₂ hne u₁ hu₁ u₂ hu₂
    have h1 := hη₃_gap I₁ hI₁ I₂ hI₂ hne u₁ hu₁ u₂ hu₂
    rw [Real.dist_eq] at h1
    exact (min_le_right _ _).trans h1
  have hγ_J : ∀ J₁ ∈ Jall, ∀ J₂ ∈ Jall, ∀ m₁ m₂ : ℤ, (J₁ ≠ J₂ ∨ m₁ ≠ m₂) →
      ∀ u₁ ∈ J₁, ∀ u₂ ∈ J₂, γ ≤ |(u₁ + (m₁ : ℝ) * (q : ℝ)) - (u₂ + (m₂ : ℝ) * (q : ℝ))| := by
    intro J₁ hJ₁ J₂ hJ₂ m₁ m₂ hne u₁ hu₁ u₂ hu₂
    have hu₁_Ico := (hJall_props J₁ hJ₁).2.1 hu₁
    have hu₂_Ico := (hJall_props J₂ hJ₂).2.1 hu₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hm_le : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (show m₁ + 1 ≤ m₂ by omega)
      have hub : u₁ ≤ (q : ℝ) - η₂ := hη₂_ub J₁ hJ₁ u₁ hu₁
      have hdiff : η₂ ≤ (u₂ + (m₂ : ℝ) * (q : ℝ)) - (u₁ + (m₁ : ℝ) * (q : ℝ)) := by
        nlinarith [hu₁_Ico.1, hu₂_Ico.1, hq_pos]
      have hγ_le : γ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
      have habs : η₂ ≤ |(u₁ + (m₁ : ℝ) * (q : ℝ)) - (u₂ + (m₂ : ℝ) * (q : ℝ))| := by
        rw [abs_sub_comm]; exact le_trans hdiff (le_abs_self _)
      exact hγ_le.trans habs
    · rcases hne with hJne | hmne
      · have h1 := hη₁_gap J₁ hJ₁ J₂ hJ₂ hJne u₁ hu₁ u₂ hu₂
        rw [Real.dist_eq] at h1
        have hγ_le : γ ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
        have hsub : (u₁ + (m₁ : ℝ) * (q : ℝ)) - (u₂ + (m₁ : ℝ) * (q : ℝ)) = u₁ - u₂ := by ring
        rw [hsub]
        exact hγ_le.trans h1
      · exact (hmne rfl).elim
    · have hm_le : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (show m₂ + 1 ≤ m₁ by omega)
      have hub : u₂ ≤ (q : ℝ) - η₂ := hη₂_ub J₂ hJ₂ u₂ hu₂
      have hdiff : η₂ ≤ (u₁ + (m₁ : ℝ) * (q : ℝ)) - (u₂ + (m₂ : ℝ) * (q : ℝ)) := by
        nlinarith [hu₁_Ico.1, hu₂_Ico.1, hq_pos]
      have hγ_le : γ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
      exact hγ_le.trans (le_trans hdiff (le_abs_self _))
  -- Build ordinary families D_fam j on X.
  let D_fam : Fin d → Finset (Set X) := fun j =>
    (Finset.univ.biUnion fun p : Fin q =>
      (Ffam p j).biUnion fun F =>
        (J_fam p).biUnion fun J =>
          I_fam.image fun I => ordinaryPiece T q Q W φ F J I).filter fun D => D.Nonempty
  have hD_mem_iff : ∀ j D, D ∈ D_fam j ↔ D.Nonempty ∧
      ∃ (p : Fin q) (F : Set (UnitSuspension T)) (J I : Set ℝ),
        F ∈ Ffam p j ∧ J ∈ J_fam p ∧ I ∈ I_fam ∧
        D = ordinaryPiece T q Q W φ F J I := by
    intro j D
    simp only [D_fam, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, F, hF, J, hJ, I, hI, rfl⟩, hne⟩; exact ⟨hne, p, F, J, I, hF, hJ, hI, rfl⟩
    · rintro ⟨hne, p, F, J, I, hF, hJ, hI, rfl⟩; exact ⟨⟨p, F, hF, J, hJ, I, hI, rfl⟩, hne⟩
  have hD_dis : ∀ j : Fin d, IsDisclosedFamily (D_fam j) := by
    intro j
    refine ⟨?_, ?_⟩
    · intro D hD
      obtain ⟨hne, p, F, J, I, hF, hJ, hI, rfl⟩ := (hD_mem_iff j D).mp hD
      have hJall_mem : J ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩
      have hJp := hJall_props J hJall_mem
      have hcl_susp := isClosed_suspPiece T (by omega) hφ_cont (hF_dis p j |>.1 F hF).1
        hJp.1 hJp.2.1 (hIfam_dis.1 I hI).1
      have hcl_W : IsClosed (orbitThickening T W Q)ᶜ := (isOpen_orbitThickening T hW_open Q).isClosed_compl
      exact ⟨(hcl_susp.preimage (UnitSuspension.continuous_zeroSection T)).inter hcl_W, hne⟩
    · intro D₁ hD₁ D₂ hD₂ hne
      obtain ⟨_, p₁, F₁, J₁, I₁, hF₁, hJ₁, hI₁, rfl⟩ := (hD_mem_iff j D₁).mp hD₁
      obtain ⟨_, p₂, F₂, J₂, I₂, hF₂, hJ₂, hI₂, rfl⟩ := (hD_mem_iff j D₂).mp hD₂
      have hJ₁_all : J₁ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, hJ₁⟩
      have hJ₂_all : J₂ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, hJ₂⟩
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases hx₁.1 with ⟨z₁, hz₁F, t₁, ht₁J, hy₁, ⟨m₁, hm₁⟩, hφ₁⟩
      rcases hx₂.1 with ⟨z₂, hz₂F, t₂, ht₂J, hy₂, ⟨m₂, hm₂⟩, hφ₂⟩
      have ht_eq := (rem_unique_of_Ico (by omega) ((hJall_props J₁ hJ₁_all).2.1 ht₁J)
        ((hJall_props J₂ hJ₂_all).2.1 ht₂J) hm₁ hm₂).1
      subst ht_eq
      have hJ_eq : J₁ = J₂ := by
        by_contra hJne
        exact Set.disjoint_left.mp (hJall_dis.2 hJ₁_all hJ₂_all hJne) ht₁J ht₂J
      subst hJ_eq
      have hp_eq : p₁ = p₂ := by
        by_contra hpne
        exact Finset.disjoint_left.mp (hJfam_disj hpne) hJ₁ hJ₂
      subst hp_eq
      have hI_eq : I₁ = I₂ := by
        by_contra hIne
        exact Set.disjoint_left.mp (hIfam_dis.2 hI₁ hI₂ hIne) hφ₁ hφ₂
      subst hI_eq
      have hz_eq : z₁ = z₂ := ((suspensionFlow T).timeHomeomorph t₁).injective (hy₁.symm.trans hy₂)
      subst hz_eq
      have hF_eq : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp ((hF_dis p₁ j).2 hF₁ hF₂ hFne) hz₁F hz₂F
      subst hF_eq
      exact hne rfl
  refine ⟨Jall, J_fam, I_fam, γ, D_fam, hγ_pos, hJall_dis, hJall_props, hJfam_disj, hJfam_union,
    hJfam_dis, hJfam_hit, hIfam_dis, hIfam_props, hIfam_coset, hγ_I, hγ_J, hD_dis, hD_mem_iff, ?_⟩
  -- Thickening containment
  intro j p F J I _ hJ _ t₀ ht₀ x hx
  have hJall_mem : J ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩
  have hJp := hJall_props J hJall_mem
  rcases hx.1 with ⟨z, hzF, s, hsJ, hEq, _, _⟩
  have hJ_bd : Bornology.IsBounded J := by
    rcases hJp.1 with ⟨cJ, dJ, _, rfl⟩; exact Metric.isBounded_Icc cJ dJ
  have hst : |s - t₀| ≤ σ := by
    have h1 : dist s t₀ < σ := lt_of_le_of_lt (Metric.dist_le_diam_of_mem hJ_bd hsJ ht₀) hJp.2.2
    rw [Real.dist_eq] at h1; exact le_of_lt h1
  refine ⟨(suspensionFlow T).act (s - t₀) z,
    Set.mem_iUnion₂.mpr ⟨s - t₀, abs_le.mp hst, z, hzF, rfl⟩, ?_⟩
  rw [← (suspensionFlow T).map_add, sub_add_cancel, ← hEq]

/-- **Lemma 5.2 (Adaptedness):** Given the ordinary families `D_fam` from
`exists_ordinary_pieces_and_gap`, an open gap cover `G` satisfying Lemma 5.1's separation property,
and disclosed root families `C_fam i j` satisfying (5.3), the exceptional families
`E_fam j = {E(C, i, z) ≠ ∅ : i : Fin Q, C ∈ C_fam i j, z ∈ {-2, -1, 0, 1}}` are disclosed and
adapted to `D_fam j`. -/
theorem ordinary_and_exceptional_adapted {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) {q Q d : ℕ} (hq : 3 ≤ q) (hQ : 2 * q ≤ Q)
    {σ γ : ℝ} (hσ_pos : 0 < σ) (hγ_pos : 0 < γ)
    {W B : Set X} (hB_closed : IsClosed B) (hB_tower : IsTower T (4 * Q + 1) B)
    {ξ : X → ℝ} (hξ_cont : Continuous ξ)
    (hξ_linQ : ∀ x : X, x ∉ orbitThickening T W Q → ∀ i : ℤ, |i| ≤ (Q : ℤ) →
      ξ ((T ^ i) x) = ξ x + (i : ℝ))
    {Ffam : Fin q → Fin d → Finset (Set (UnitSuspension T))}
    {Jall : Finset (Set ℝ)} {J_fam : Fin q → Finset (Set ℝ)} {I_fam : Finset (Set ℝ)}
    {D_fam : Fin d → Finset (Set X)}
    (hJall_props : ∀ J ∈ Jall, IsClosedInterval J ∧ J ⊆ Set.Ico (0 : ℝ) (q : ℝ) ∧ Metric.diam J < σ)
    (hJfam_disj : Pairwise (Function.onFun Disjoint J_fam))
    (hJfam_union : Finset.univ.biUnion J_fam = Jall)
    (hγ_I : ∀ I₁ ∈ I_fam, ∀ I₂ ∈ I_fam, I₁ ≠ I₂ → ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, γ ≤ |u₁ - u₂|)
    (hγ_J : ∀ J₁ ∈ Jall, ∀ J₂ ∈ Jall, ∀ m₁ m₂ : ℤ, (J₁ ≠ J₂ ∨ m₁ ≠ m₂) →
      ∀ u₁ ∈ J₁, ∀ u₂ ∈ J₂, γ ≤ |(u₁ + (m₁ : ℝ) * (q : ℝ)) - (u₂ + (m₂ : ℝ) * (q : ℝ))|)
    (hD_mem : ∀ j D, D ∈ D_fam j →
      ∃ (p : Fin q) (F : Set (UnitSuspension T)) (J I : Set ℝ),
        F ∈ Ffam p j ∧ J ∈ J_fam p ∧ I ∈ I_fam ∧
        D = ordinaryPiece T q Q W (linInterpScalar T ξ) F J I)
    (hD_thick : ∀ j p F J I, F ∈ Ffam p j → J ∈ J_fam p → I ∈ I_fam →
      ∀ t₀ ∈ J, ∀ x ∈ ordinaryPiece T q Q W (linInterpScalar T ξ) F J I,
        UnitSuspension.zeroSection T x ∈
          (suspensionFlow T).act t₀ '' flowThickening (suspensionFlow T) σ F)
    {Gcov : Finset (Set X)}
    (hG_gap : ∀ G ∈ Gcov, ∀ t ∈ Set.Icc (0 : ℝ) (q : ℝ), ∀ (p : Fin q) (j : Fin d),
      ∀ F₁ ∈ Ffam p j, ∀ F₂ ∈ Ffam p j,
        (∃ x₁ ∈ G, UnitSuspension.zeroSection T x₁ ∈
          (suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F₁) →
        (∃ x₂ ∈ G, UnitSuspension.zeroSection T x₂ ∈
          (suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F₂) →
        F₁ = F₂)
    (C_fam : Fin Q → Fin d → Finset (Set X))
    (hC_dis : ∀ i j, IsDisclosedFamily (C_fam i j))
    (hC_ξ : ∀ i j, ∀ C ∈ C_fam i j, Metric.diam (ξ '' C) < γ)
    (hC_G : ∀ i j, ∀ C ∈ C_fam i j, ∃ G ∈ Gcov, (((T ^ (i.val : ℤ) : X ≃ₜ X) : X → X) '' C) ⊆ G) :
    let E_fam : Fin d → Finset (Set X) := fun j => by
      classical
      exact (Finset.univ.biUnion fun i : Fin Q =>
        (C_fam i j).biUnion fun C =>
          markerShiftFinset.image fun z => exceptionalPiece T Q B C i z).filter fun E => E.Nonempty
    (∀ j, IsDisclosedFamily (E_fam j)) ∧
    (∀ j, IsAdaptedTo (E_fam j) (D_fam j)) := by
  classical
  intro E_fam
  have hE_mem_iff : ∀ j E, E ∈ E_fam j ↔ E.Nonempty ∧
      ∃ (i : Fin Q) (C : Set X) (z : ℤ), C ∈ C_fam i j ∧ z ∈ markerShiftFinset ∧
        E = exceptionalPiece T Q B C i z := by
    intro j E
    simp only [E_fam, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, C, hC, z, hz, rfl⟩, hne⟩; exact ⟨hne, i, C, z, hC, hz, rfl⟩
    · rintro ⟨hne, i, C, z, hC, hz, rfl⟩; exact ⟨⟨i, C, hC, z, hz, rfl⟩, hne⟩
  have hQ_pos : 0 < Q := by omega
  -- Helper: z₁ * Q + i₁ = z₂ * Q + i₂ with i₁, i₂ < Q forces z₁ = z₂ ∧ i₁ = i₂.
  have hidx_inj : ∀ (i₁ i₂ : Fin Q) (z₁ z₂ : ℤ),
      z₁ * (Q : ℤ) + (i₁.val : ℤ) = z₂ * (Q : ℤ) + (i₂.val : ℤ) → i₁ = i₂ ∧ z₁ = z₂ := by
    intro i₁ i₂ z₁ z₂ hEq
    have hdiff : (z₁ - z₂) * (Q : ℤ) = (i₂.val : ℤ) - (i₁.val : ℤ) := by linarith
    have hz : z₁ = z₂ := by
      by_contra hne
      have h1 : (Q : ℤ) ≤ |(z₁ - z₂) * (Q : ℤ)| := by
        rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hQ_pos)]
        have hge1 : (1 : ℤ) ≤ |z₁ - z₂| := Int.one_le_abs (sub_ne_zero.mpr hne)
        nlinarith
      rw [hdiff] at h1
      have hlt : |(i₂.val : ℤ) - (i₁.val : ℤ)| < (Q : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      omega
    subst hz
    exact ⟨Fin.ext (by omega), rfl⟩
  refine ⟨?_, ?_⟩
  · -- Disclosedness of E_fam j
    intro j
    refine ⟨?_, ?_⟩
    · intro E hE
      obtain ⟨hne, i, C, z, hC, _, rfl⟩ := (hE_mem_iff j E).mp hE
      have h1 : IsClosed (((T ^ (i.val : ℤ) : X ≃ₜ X) : X → X) '' C) :=
        ((T ^ (i.val : ℤ)).isClosedMap) C (hC_dis i j |>.1 C hC).1
      have h2 : IsClosed (((T ^ (z * (Q : ℤ) + (i.val : ℤ)) : X ≃ₜ X) : X → X) '' B) :=
        ((T ^ (z * (Q : ℤ) + (i.val : ℤ))).isClosedMap) B hB_closed
      exact ⟨h1.inter h2, hne⟩
    · intro E₁ hE₁ E₂ hE₂ hne
      obtain ⟨_, i₁, C₁, z₁, hC₁, hz₁, rfl⟩ := (hE_mem_iff j E₁).mp hE₁
      obtain ⟨_, i₂, C₂, z₂, hC₂, hz₂, rfl⟩ := (hE_mem_iff j E₂).mp hE₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      let k₁ : ℤ := z₁ * (Q : ℤ) + (i₁.val : ℤ)
      let k₂ : ℤ := z₂ * (Q : ℤ) + (i₂.val : ℤ)
      have hk₁_bd : -2 * (Q : ℤ) ≤ k₁ ∧ k₁ < 2 * (Q : ℤ) := by
        rw [mem_markerShiftFinset] at hz₁; dsimp [k₁]; rcases hz₁ with rfl | rfl | rfl | rfl <;> omega
      have hk₂_bd : -2 * (Q : ℤ) ≤ k₂ ∧ k₂ < 2 * (Q : ℤ) := by
        rw [mem_markerShiftFinset] at hz₂; dsimp [k₂]; rcases hz₂ with rfl | rfl | rfl | rfl <;> omega
      have hk_eq : k₁ = k₂ := by
        by_contra hkne
        have hdiff_ne : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hkne
        have hdiff_abs : |k₁ - k₂| < ((4 * Q + 1 : ℕ) : ℤ) := by
          rw [abs_lt]; push_cast; omega
        rcases hx₁.2 with ⟨b₁, hb₁, rfl⟩
        rcases hx₂.2 with ⟨b₂, hb₂, hbEq⟩
        have hb₂_eq : (T ^ (k₁ - k₂)) b₁ = b₂ := by
          apply (T ^ k₂).injective
          rw [← Homeomorph.mul_apply, ← zpow_add, show k₂ + (k₁ - k₂) = k₁ by ring]
          exact hbEq.symm
        exact Set.disjoint_left.mp (isTower_zpow_disjoint hB_tower hdiff_ne hdiff_abs)
          hb₂ ⟨b₁, hb₁, hb₂_eq⟩
      obtain ⟨rfl, rfl⟩ := hidx_inj i₁ i₂ z₁ z₂ hk_eq
      rcases hx₁.1 with ⟨c₁, hc₁, rfl⟩
      rcases hx₂.1 with ⟨c₂, hc₂, hcEq⟩
      have hc_eq : c₁ = c₂ := (T ^ (i₁.val : ℤ)).injective hcEq.symm
      subst hc_eq
      have hC_eq : C₁ = C₂ := by
        by_contra hCne
        exact Set.disjoint_left.mp ((hC_dis i₁ j).2 hC₁ hC₂ hCne) hc₁ hc₂
      subst hC_eq
      exact hne rfl
  · -- Adaptedness: every E ∈ E_fam j meets at most one D ∈ D_fam j
    intro j E hE D₁ hD₁ D₂ hD₂
    obtain ⟨_, i, C, z, hC, _, rfl⟩ := (hE_mem_iff j E).mp hE
    obtain ⟨p₁, F₁, J₁, I₁, hF₁, hJ₁, hI₁, hD₁_eq⟩ := hD_mem j D₁ hD₁.1
    obtain ⟨p₂, F₂, J₂, I₂, hF₂, hJ₂, hI₂, hD₂_eq⟩ := hD_mem j D₂ hD₂.1
    rcases hD₁.2 with ⟨x₁, hx₁E, hx₁D⟩
    rcases hD₂.2 with ⟨x₂, hx₂E, hx₂D⟩
    rw [hD₁_eq] at hx₁D ⊢
    rw [hD₂_eq] at hx₂D ⊢
    rcases hx₁E.1 with ⟨c₁, hc₁, rfl⟩
    rcases hx₂E.1 with ⟨c₂, hc₂, rfl⟩
    -- Backwards level-function identity: ξ(T^i c) = ξ(c) + i
    have hξ₁ : ξ ((T ^ (i.val : ℤ)) c₁) = ξ c₁ + (i.val : ℝ) := by
      have hback := hξ_linQ ((T ^ (i.val : ℤ)) c₁) hx₁D.2 (-(i.val : ℤ))
        (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_le.mpr (le_of_lt i.isLt))
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply] at hback
      push_cast at hback; linarith
    have hξ₂ : ξ ((T ^ (i.val : ℤ)) c₂) = ξ c₂ + (i.val : ℝ) := by
      have hback := hξ_linQ ((T ^ (i.val : ℤ)) c₂) hx₂D.2 (-(i.val : ℤ))
        (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_le.mpr (le_of_lt i.isLt))
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply] at hback
      push_cast at hback; linarith
    have hξ_close : |ξ ((T ^ (i.val : ℤ)) c₁) - ξ ((T ^ (i.val : ℤ)) c₂)| < γ := by
      rw [hξ₁, hξ₂, add_sub_add_right_eq_sub]
      have hbd : Bornology.IsBounded (ξ '' C) :=
        ((hC_dis i j |>.1 C hC).1.isCompact.image hξ_cont).isBounded
      exact lt_of_le_of_lt (by simpa [Real.dist_eq] using
        Metric.dist_le_diam_of_mem hbd ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩) (hC_ξ i j C hC)
    -- Extract labels from hx₁D.1, hx₂D.1
    rcases hx₁D.1 with ⟨_, _, t₁, ht₁J, _, ⟨m₁, hm₁⟩, hφ₁I⟩
    rcases hx₂D.1 with ⟨_, _, t₂, ht₂J, _, ⟨m₂, hm₂⟩, hφ₂I⟩
    rw [linInterpScalar_zeroSection] at hm₁ hφ₁I hm₂ hφ₂I
    have hI_eq : I₁ = I₂ := by
      by_contra hIne
      have hgap := hγ_I I₁ hI₁ I₂ hI₂ hIne _ hφ₁I _ hφ₂I
      linarith
    subst hI_eq
    have hJ₁_all : J₁ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, hJ₁⟩
    have hJ₂_all : J₂ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, hJ₂⟩
    have hJm_eq : J₁ = J₂ ∧ m₁ = m₂ := by
      by_contra hne
      have hne' : J₁ ≠ J₂ ∨ m₁ ≠ m₂ := by tauto
      have hgap := hγ_J J₁ hJ₁_all J₂ hJ₂_all m₁ m₂ hne' t₁ ht₁J t₂ ht₂J
      have heq1 : ξ ((T ^ (i.val : ℤ)) c₁) = t₁ + (m₁ : ℝ) * (q : ℝ) := by linarith
      have heq2 : ξ ((T ^ (i.val : ℤ)) c₂) = t₂ + (m₂ : ℝ) * (q : ℝ) := by linarith
      rw [heq1, heq2] at hξ_close
      linarith
    rcases hJm_eq with ⟨rfl, _⟩
    have hp_eq : p₁ = p₂ := by
      by_contra hpne
      exact Finset.disjoint_left.mp (hJfam_disj hpne) hJ₁ hJ₂
    subst hp_eq
    -- Fix t₀ ∈ J₁ and apply the gap cover property of Gcov.
    obtain ⟨t₀, ht₀J⟩ := (hJall_props J₁ hJ₁_all).1.nonempty
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) (q : ℝ) :=
      Set.Ico_subset_Icc_self ((hJall_props J₁ hJ₁_all).2.1 ht₀J)
    obtain ⟨G, hGmem, hCG⟩ := hC_G i j C hC
    have hF_eq : F₁ = F₂ := hG_gap G hGmem t₀ ht₀_Icc p₁ j F₁ hF₁ F₂ hF₂
      ⟨(T ^ (i.val : ℤ)) c₁, hCG ⟨c₁, hc₁, rfl⟩, hD_thick j p₁ F₁ J₁ I₁ hF₁ hJ₁ hI₁ t₀ ht₀J _ hx₁D⟩
      ⟨(T ^ (i.val : ℤ)) c₂, hCG ⟨c₂, hc₂, rfl⟩, hD_thick j p₁ F₂ J₁ I₁ hF₂ hJ₁ hI₁ t₀ ht₀J _ hx₂D⟩
    subst hF_eq
    rfl

/-- **Lemma 5.3(i) (Sharp synchronized count away from `W^{[2Q]}`):**
If `g : X → Fin d → ℝ` separates the ordinary families `D_fam j` in each coordinate, every
thickened translate `S_t F^[σ]` (`-1 ≤ t ≤ q + 2`) has `Φ`-diameter `< ε`, and `Γ ⊆ X \ W^{[2Q]}`
is a finite subset of one `g^ℤ`-fibre whose distinct points are `ε`-separated under `Φ` and have
`|ξ x - ξ y| < 1`, then `|Γ| * (q * d) ≤ |Γ| * (v + 3 * d) + (q + 1) * d`. -/
theorem sync_fiber_count_ordinary {X Z : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Z]
    (T : X ≃ₜ X) {q Q d v : ℕ} (hq : 3 ≤ q) (hQ : 2 * q ≤ Q) (_hd : 1 ≤ d)
    {σ M ε : ℝ} (hσ_pos : 0 < σ) (hM_pos : 0 < M) (hε : 0 < ε)
    {W : Set X} {ξ : X → ℝ} (hξ_bdd : ∀ x, |ξ x| < M)
    (hξ_lin2Q : ∀ x : X, x ∉ orbitThickening T W (2 * Q) → ∀ i : ℤ, |i| ≤ (2 * Q : ℤ) →
      ξ ((T ^ i) x) = ξ x + (i : ℝ))
    {Ffam : Fin q → Fin d → Finset (Set (UnitSuspension T))}
    (hF_dis : ∀ p j, IsDisclosedFamily (Ffam p j))
    (hF_cov : ∀ z : UnitSuspension T,
      q * d ≤ v + ∑ p : Fin q, ∑ j : Fin d, disclosedInd (Ffam p j) z)
    {Jall : Finset (Set ℝ)} {J_fam : Fin q → Finset (Set ℝ)} {I_fam : Finset (Set ℝ)}
    {D_fam : Fin d → Finset (Set X)}
    (hJall_dis : IsDisclosedFamily Jall)
    (hJall_props : ∀ J ∈ Jall, IsClosedInterval J ∧ J ⊆ Set.Ico (0 : ℝ) (q : ℝ) ∧ Metric.diam J < σ)
    (hJfam_disj : Pairwise (Function.onFun Disjoint J_fam))
    (hJfam_union : Finset.univ.biUnion J_fam = Jall)
    (hJfam_hit : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      q - 2 ≤ (by classical exact (Finset.univ.filter fun p : Fin q =>
        ∃ ℓ : Fin q, r + (ℓ.val : ℝ) ∈ disclosedUnion (J_fam p)).card))
    (hIfam_dis : IsDisclosedFamily I_fam)
    (hIfam_coset : ∀ t : ℝ, Set.Subsingleton
      ((Set.range (fun n : ℤ => t + (n : ℝ))) ∩ (Set.Icc (-M) M \ disclosedUnion I_fam)))
    (hD_mem_iff : ∀ j D, D ∈ D_fam j ↔ D.Nonempty ∧
      ∃ (p : Fin q) (F : Set (UnitSuspension T)) (J I : Set ℝ),
        F ∈ Ffam p j ∧ J ∈ J_fam p ∧ I ∈ I_fam ∧
        D = ordinaryPiece T q Q W (linInterpScalar T ξ) F J I)
    {g : X → Fin d → ℝ}
    (hg_sep : ∀ j : Fin d, Separates (fun x => g x j) (D_fam j))
    {Φ : UnitSuspension T → Z} (hΦ : Continuous Φ)
    (hΦ_diam : ∀ p j, ∀ F ∈ Ffam p j, ∀ t ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2),
      Metric.diam (Φ '' ((suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F)) < ε)
    {Γ : Finset X}
    (hΓ_fib : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ k : ℤ, g ((T ^ k) x) = g ((T ^ k) y))
    (hΓ_sep : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y →
      ε ≤ dist (Φ (UnitSuspension.zeroSection T x)) (Φ (UnitSuspension.zeroSection T y)))
    (hΓ_out : ∀ x ∈ Γ, x ∉ orbitThickening T W (2 * Q))
    (hΓ_ξ : ∀ x ∈ Γ, ∀ y ∈ Γ, |ξ x - ξ y| < 1) :
    Γ.card * (q * d) ≤ Γ.card * (v + 3 * d) + (q + 1) * d := by
  classical
  rcases Γ.eq_empty_or_nonempty with rfl | hΓ_ne
  · simp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ : UnitSuspension T → ℝ := linInterpScalar T ξ
  -- Common integer quotient m = ⌊ξ(x₀) / q⌋ and β_x = ξ(x) - q*m ∈ (-1, q + 1).
  let x₀ : X := hΓ_ne.choose
  have hx₀ : x₀ ∈ Γ := hΓ_ne.choose_spec
  let m : ℤ := ⌊ξ x₀ / (q : ℝ)⌋
  let β : X → ℝ := fun x => ξ x - (q : ℝ) * (m : ℝ)
  have hβ_x₀ : 0 ≤ β x₀ ∧ β x₀ < (q : ℝ) := by
    dsimp only [β, m]
    have h1 : (⌊ξ x₀ / (q : ℝ)⌋ : ℝ) ≤ ξ x₀ / (q : ℝ) := Int.floor_le _
    have h2 : ξ x₀ / (q : ℝ) < (⌊ξ x₀ / (q : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1' : (⌊ξ x₀ / (q : ℝ)⌋ : ℝ) * (q : ℝ) ≤ ξ x₀ := (le_div_iff₀ hq_pos).mp h1
    have h2' : ξ x₀ < ((⌊ξ x₀ / (q : ℝ)⌋ : ℝ) + 1) * (q : ℝ) := (div_lt_iff₀ hq_pos).mp h2
    constructor <;> linarith
  have hβ_range : ∀ x ∈ Γ, -1 < β x ∧ β x < (q : ℝ) + 1 := by
    intro x hx
    have hdiff : |β x - β x₀| < 1 := by
      have : β x - β x₀ = ξ x - ξ x₀ := by dsimp [β]; ring
      rw [this]; exact hΓ_ξ x hx x₀ hx₀
    rw [abs_lt] at hdiff
    constructor <;> linarith [hβ_x₀.1, hβ_x₀.2]
  -- Min and max of β on Γ; all assigned times lie in [tLo, tLo + q].
  obtain ⟨xMin, hxMin, hβ_min⟩ := Γ.exists_min_image β hΓ_ne
  obtain ⟨xMax, hxMax, hβ_max⟩ := Γ.exists_max_image β hΓ_ne
  have hβ_spread : β xMax - β xMin < 1 := by
    have h1 : |β xMax - β xMin| < 1 := by
      have : β xMax - β xMin = ξ xMax - ξ xMin := by dsimp [β]; ring
      rw [this]; exact hΓ_ξ xMax hxMax xMin hxMin
    exact (abs_lt.mp h1).2
  let tLo : ℤ := ⌈-β xMax⌉
  let Tset : Finset ℤ := Finset.Icc tLo (tLo + (q : ℤ))
  have hTset_card : Tset.card = q + 1 := by
    dsimp only [Tset]; rw [Int.card_Icc]; omega
  -- For each x ∈ Γ, pick good columns p and assigned pairs (t, j) ∈ Tset × Fin d.
  let Pgood (x : X) : Finset (Fin q) := Finset.univ.filter fun p : Fin q =>
    ∃ ℓ : Fin q, Int.fract (β x) + (ℓ.val : ℝ) ∈ disclosedUnion (J_fam p)
  have hPgood_card : ∀ x ∈ Γ, q - 2 ≤ (Pgood x).card := fun x _ =>
    hJfam_hit (Int.fract (β x)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hex_ℓ : ∀ (x : X) (p : Fin q), p ∈ Pgood x →
      ∃ ℓ : Fin q, ∃ J ∈ J_fam p, Int.fract (β x) + (ℓ.val : ℝ) ∈ J := by
    intro x p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨ℓ, hmem⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨J, hJ, hmemJ⟩
    exact ⟨ℓ, J, hJ, hmemJ⟩
  let ℓOf (x : X) (p : Fin q) : Fin q :=
    if h : p ∈ Pgood x then Classical.choose (hex_ℓ x p h) else ⟨0, by omega⟩
  have hℓOf_spec : ∀ (x : X) (p : Fin q) (hp : p ∈ Pgood x),
      ∃ J ∈ J_fam p, Int.fract (β x) + ((ℓOf x p).val : ℝ) ∈ J := by
    intro x p hp; dsimp only [ℓOf]; rw [dif_pos hp]; exact Classical.choose_spec (hex_ℓ x p hp)
  let tOf (x : X) (p : Fin q) : ℤ := ((ℓOf x p).val : ℤ) - ⌊β x⌋
  have hs_eq : ∀ (x : X) (p : Fin q),
      Int.fract (β x) + ((ℓOf x p).val : ℝ) = β x + (tOf x p : ℝ) := by
    intro x p
    dsimp only [tOf]
    push_cast
    have := Int.fract_add_floor (β x)
    linarith
  have htOf_inj : ∀ x : X, Set.InjOn (tOf x) (Pgood x : Set (Fin q)) := by
    intro x p₁ hp₁ p₂ hp₂ hEq
    obtain ⟨J₁, hJ₁, hmem₁⟩ := hℓOf_spec x p₁ hp₁
    obtain ⟨J₂, hJ₂, hmem₂⟩ := hℓOf_spec x p₂ hp₂
    rw [hs_eq x p₁] at hmem₁
    rw [hs_eq x p₂, ← hEq] at hmem₂
    have hJ₁_all : J₁ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, hJ₁⟩
    have hJ₂_all : J₂ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, hJ₂⟩
    have hJ_eq : J₁ = J₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hJall_dis.2 hJ₁_all hJ₂_all hne) hmem₁ hmem₂
    subst hJ_eq
    by_contra hpne
    exact Finset.disjoint_left.mp (hJfam_disj hpne) hJ₁ hJ₂
  have htOf_mem_Tset : ∀ x ∈ Γ, ∀ p ∈ Pgood x, tOf x p ∈ Tset := by
    intro x hx p hp
    obtain ⟨J, hJ, hmemJ⟩ := hℓOf_spec x p hp
    have hJ_all : J ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩
    have hs_Ico := (hJall_props J hJ_all).2.1 hmemJ
    rw [hs_eq x p] at hs_Ico
    have hlo_real : -β xMax ≤ (tOf x p : ℝ) := by linarith [hβ_max x hx, hs_Ico.1]
    have hlo_int : tLo ≤ tOf x p := Int.ceil_le.mpr hlo_real
    have hhi_real : (tOf x p : ℝ) < (q : ℝ) - β xMin := by linarith [hβ_min x hx, hs_Ico.2]
    have htLo_ge : -β xMax ≤ (tLo : ℝ) := Int.le_ceil (-β xMax)
    have hhi_lt : (tOf x p : ℝ) < ((tLo + (q : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hhi_int : tOf x p < tLo + (q : ℤ) + 1 := Int.cast_lt.mp hhi_lt
    exact Finset.mem_Icc.mpr ⟨hlo_int, by omega⟩
  have htOf_abs_le_q : ∀ x ∈ Γ, ∀ p ∈ Pgood x, |tOf x p| ≤ (q : ℤ) := by
    intro x hx p hp
    obtain ⟨J, hJ, hmemJ⟩ := hℓOf_spec x p hp
    have hJ_all : J ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩
    have hs_Ico := (hJall_props J hJ_all).2.1 hmemJ
    rw [hs_eq x p] at hs_Ico
    have hβx := hβ_range x hx
    have hlo : -(q : ℝ) - 1 < (tOf x p : ℝ) := by linarith [hs_Ico.1, hβx.2]
    have hhi : (tOf x p : ℝ) < (q : ℝ) + 1 := by linarith [hs_Ico.2, hβx.1]
    have hlo' : -(q : ℤ) - 1 < tOf x p := Int.cast_lt.mp (by push_cast; exact hlo)
    have hhi' : tOf x p < (q : ℤ) + 1 := Int.cast_lt.mp (by push_cast; exact hhi)
    rw [abs_le]; omega
  -- For each x ∈ Γ, define zx = S_{-β x} (zeroSection x) and Pairs x ⊆ Tset × Fin d.
  let zx (x : X) : UnitSuspension T := (suspensionFlow T).act (-β x) (UnitSuspension.zeroSection T x)
  let Pairs (x : X) : Finset (ℤ × Fin d) :=
    (Tset ×ˢ (Finset.univ : Finset (Fin d))).filter fun tj =>
      ∃ p ∈ Pgood x, tOf x p = tj.1 ∧
        zx x ∈ disclosedUnion (Ffam p tj.2) ∧
        ξ ((T ^ tj.1) x) ∈ disclosedUnion I_fam
  -- Lower bound on (Pairs x).card for each x ∈ Γ.
  have hPairs_card : ∀ x ∈ Γ, q * d ≤ v + 3 * d + (Pairs x).card := by
    intro x hx
    let Pmiss : Finset (Fin q) := (Pgood x).filter fun p => ξ ((T ^ (tOf x p)) x) ∉ disclosedUnion I_fam
    have hPmiss_le : Pmiss.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      have hlin : ∀ p ∈ Pgood x, ξ ((T ^ (tOf x p)) x) = ξ x + (tOf x p : ℝ) := fun p hp => by
        have habs := htOf_abs_le_q x hx p hp
        exact hξ_lin2Q x (hΓ_out x hx) (tOf x p) (by omega)
      have hmem : ∀ p ∈ Pgood x, ξ ((T ^ (tOf x p)) x) ∉ disclosedUnion I_fam →
          ξ ((T ^ (tOf x p)) x) ∈ Set.range (fun n : ℤ => ξ x + (n : ℝ)) ∩
            (Set.Icc (-M) M \ disclosedUnion I_fam) := by
        intro p hp hnot
        have hbd := abs_lt.mp (hξ_bdd ((T ^ (tOf x p)) x))
        exact ⟨⟨tOf x p, (hlin p hp).symm⟩, ⟨le_of_lt hbd.1, le_of_lt hbd.2⟩, hnot⟩
      have hEq := hIfam_coset (ξ x) (hmem p₁ hp₁.1 hp₁.2) (hmem p₂ hp₂.1 hp₂.2)
      rw [hlin p₁ hp₁.1, hlin p₂ hp₂.1] at hEq
      have htEq_real : (tOf x p₁ : ℝ) = (tOf x p₂ : ℝ) := by linarith
      have htEq : tOf x p₁ = tOf x p₂ := Int.cast_injective htEq_real
      exact htOf_inj x hp₁.1 hp₂.1 htEq
    let Pok : Finset (Fin q) := Pgood x \ Pmiss
    have hPok_card : q - 3 ≤ Pok.card := by
      have hsub : Pmiss ⊆ Pgood x := Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have := hPgood_card x hx
      omega
    have hbad_sum : ∑ p ∈ (Finset.univ \ Pok), ∑ j : Fin d, disclosedInd (Ffam p j) (zx x) ≤ 3 * d := by
      have hcard_bad : (Finset.univ \ Pok).card ≤ 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Pok),
            Finset.card_univ, Fintype.card_fin]
        omega
      calc
        ∑ p ∈ (Finset.univ \ Pok), ∑ j : Fin d, disclosedInd (Ffam p j) (zx x)
            ≤ ∑ _p ∈ (Finset.univ \ Pok), ∑ _j : Fin d, 1 := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ => ?_
              unfold disclosedInd; split_ifs <;> omega
        _ = (Finset.univ \ Pok).card * d := by simp
        _ ≤ 3 * d := Nat.mul_le_mul_right d hcard_bad
    -- Map (p, j) with p ∈ Pok and zx x ∈ ⋃ Ffam p j injectively into Pairs x.
    let GoodPJ : Finset (Fin q × Fin d) :=
      (Pok ×ˢ (Finset.univ : Finset (Fin d))).filter fun pj => zx x ∈ disclosedUnion (Ffam pj.1 pj.2)
    have hGoodPJ_card : ∑ p ∈ Pok, ∑ j : Fin d, disclosedInd (Ffam p j) (zx x) = GoodPJ.card := by
      rw [← Finset.sum_product']
      have h1 : ∀ pj : Fin q × Fin d,
          disclosedInd (Ffam pj.1 pj.2) (zx x) = if zx x ∈ disclosedUnion (Ffam pj.1 pj.2) then 1 else 0 :=
        fun _ => rfl
      simp_rw [h1, Finset.sum_boole]
      rfl
    have hmaps : Set.MapsTo (fun pj : Fin q × Fin d => (tOf x pj.1, pj.2))
        (GoodPJ : Set (Fin q × Fin d)) (Pairs x : Set (ℤ × Fin d)) := by
      intro pj hpj
      rw [Finset.mem_coe] at hpj ⊢
      rcases Finset.mem_filter.mp hpj with ⟨hprod, hmemF⟩
      rcases Finset.mem_product.mp hprod with ⟨hpPok, _⟩
      rcases Finset.mem_sdiff.mp hpPok with ⟨hpGood, hpNotMiss⟩
      have hmemI : ξ ((T ^ (tOf x pj.1)) x) ∈ disclosedUnion I_fam := by
        by_contra hnot
        exact hpNotMiss (Finset.mem_filter.mpr ⟨hpGood, hnot⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htOf_mem_Tset x hx pj.1 hpGood, Finset.mem_univ _⟩,
        pj.1, hpGood, rfl, hmemF, hmemI⟩
    have hinj : Set.InjOn (fun pj : Fin q × Fin d => (tOf x pj.1, pj.2)) (GoodPJ : Set (Fin q × Fin d)) := by
      intro pj₁ hpj₁ pj₂ hpj₂ hEq
      have htEq : tOf x pj₁.1 = tOf x pj₂.1 := congrArg (Prod.fst : ℤ × Fin d → ℤ) hEq
      have hjEq : pj₁.2 = pj₂.2 := congrArg (Prod.snd : ℤ × Fin d → Fin d) hEq
      have hp₁ : pj₁.1 ∈ Pgood x := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpj₁).1).1).1
      have hp₂ : pj₂.1 ∈ Pgood x := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpj₂).1).1).1
      exact Prod.ext (htOf_inj x hp₁ hp₂ htEq) hjEq
    have hle_pairs : GoodPJ.card ≤ (Pairs x).card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hsplit : ∑ p : Fin q, ∑ j : Fin d, disclosedInd (Ffam p j) (zx x) =
        (∑ p ∈ Pok, ∑ j : Fin d, disclosedInd (Ffam p j) (zx x)) +
        (∑ p ∈ (Finset.univ \ Pok), ∑ j : Fin d, disclosedInd (Ffam p j) (zx x)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ Pok)]
    have hcov := hF_cov (zx x)
    omega
  -- Key step: distinct x, y ∈ Γ receive disjoint pair sets.
  have hPairs_disj : Set.PairwiseDisjoint (Γ : Set X) Pairs := by
    intro x hx y hy hxy
    change Disjoint (Pairs x) (Pairs y)
    rw [Finset.disjoint_left]
    rintro ⟨t, j⟩ htx hty
    rcases (Finset.mem_filter.mp htx).2 with ⟨p₁, hp₁, ht₁, hF₁_mem, hI₁_mem⟩
    rcases (Finset.mem_filter.mp hty).2 with ⟨p₂, hp₂, ht₂, hF₂_mem, hI₂_mem⟩
    dsimp only at ht₁ ht₂
    -- Build the ordinary pieces containing T^t x and T^t y.
    obtain ⟨J₁, hJ₁, hs₁J⟩ := hℓOf_spec x p₁ hp₁
    obtain ⟨J₂, hJ₂, hs₂J⟩ := hℓOf_spec y p₂ hp₂
    rcases Set.mem_iUnion₂.mp hF₁_mem with ⟨F₁, hF₁, hz₁F⟩
    rcases Set.mem_iUnion₂.mp hF₂_mem with ⟨F₂, hF₂, hz₂F⟩
    rcases Set.mem_iUnion₂.mp hI₁_mem with ⟨I₁, hI₁, hξ₁I⟩
    rcases Set.mem_iUnion₂.mp hI₂_mem with ⟨I₂, hI₂, hξ₂I⟩
    have hpiece : ∀ (u : X) (hu : u ∈ Γ) (p : Fin q) (hp : p ∈ Pgood u) (ht_eq : tOf u p = t)
        (F : Set (UnitSuspension T)) (hF : F ∈ Ffam p j) (hzF : zx u ∈ F)
        (J : Set ℝ) (hJ : J ∈ J_fam p) (hsJ : Int.fract (β u) + ((ℓOf u p).val : ℝ) ∈ J)
        (I : Set ℝ) (hI : I ∈ I_fam) (hξI : ξ ((T ^ t) u) ∈ I),
        ordinaryPiece T q Q W φ F J I ∈ D_fam j ∧ (T ^ t) u ∈ ordinaryPiece T q Q W φ F J I := by
      intro u hu p hp ht_eq F hF hzF J hJ hsJ I hI hξI
      have habs : |t| ≤ (q : ℤ) := ht_eq ▸ htOf_abs_le_q u hu p hp
      have hnotWQ : (T ^ t) u ∉ orbitThickening T W Q := by
        rw [mem_orbitThickening_iff]
        rintro ⟨k, hk, hkW⟩
        apply hΓ_out u hu
        rw [mem_orbitThickening_iff]
        refine ⟨k + t, ?_, ?_⟩
        · rw [abs_le] at hk habs ⊢; omega
        · rwa [zpow_add, Homeomorph.mul_apply]
      have hξ_step : ξ ((T ^ t) u) = ξ u + (t : ℝ) :=
        hξ_lin2Q u (hΓ_out u hu) t (by rw [abs_le] at habs ⊢; omega)
      have hs_val : Int.fract (β u) + ((ℓOf u p).val : ℝ) = β u + (t : ℝ) := by
        rw [hs_eq u p, ht_eq]
      have hact : UnitSuspension.zeroSection T ((T ^ t) u) =
          (suspensionFlow T).act (β u + (t : ℝ)) (zx u) := by
        dsimp only [zx]
        rw [← (suspensionFlow T).map_add, ← flowAct_zeroSection_int T t u]
        congr 1; ring
      have hmem_piece : (T ^ t) u ∈ ordinaryPiece T q Q W φ F J I := by
        refine ⟨⟨zx u, hzF, β u + (t : ℝ), hs_val ▸ hsJ, hact, ⟨m, ?_⟩, ?_⟩, hnotWQ⟩
        · rw [show φ (UnitSuspension.zeroSection T ((T ^ t) u)) = ξ ((T ^ t) u) from
            linInterpScalar_zeroSection T ξ ((T ^ t) u), hξ_step]
          dsimp only [β]; ring
        · rw [show φ (UnitSuspension.zeroSection T ((T ^ t) u)) = ξ ((T ^ t) u) from
            linInterpScalar_zeroSection T ξ ((T ^ t) u)]
          exact hξI
      exact ⟨(hD_mem_iff j _).mpr ⟨⟨(T ^ t) u, hmem_piece⟩, p, F, J, I, hF, hJ, hI, rfl⟩, hmem_piece⟩
    obtain ⟨hD₁_mem, hxD₁⟩ := hpiece x hx p₁ hp₁ ht₁ F₁ hF₁ hz₁F J₁ hJ₁ hs₁J I₁ hI₁ hξ₁I
    obtain ⟨hD₂_mem, hyD₂⟩ := hpiece y hy p₂ hp₂ ht₂ F₂ hF₂ hz₂F J₂ hJ₂ hs₂J I₂ hI₂ hξ₂I
    -- Since g · j separates D_fam j and g (T^t x) j = g (T^t y) j, the two pieces coincide!
    have hD_eq : ordinaryPiece T q Q W φ F₁ J₁ I₁ = ordinaryPiece T q Q W φ F₂ J₂ I₂ := by
      by_contra hDne
      have hge := congrFun (hΓ_fib x hx y hy t) j
      exact Set.disjoint_left.mp (hg_sep j _ hD₁_mem _ hD₂_mem hDne)
        ⟨(T ^ t) x, hxD₁, rfl⟩ ⟨(T ^ t) y, hyD₂, hge.symm⟩
    -- Since ordinary pieces for distinct labels are disjoint, (p₁, F₁, J₁, I₁) = (p₂, F₂, J₂, I₂).
    have hyD₁ : (T ^ t) y ∈ ordinaryPiece T q Q W φ F₁ J₁ I₁ := hD_eq ▸ hyD₂
    rcases hyD₁.1 with ⟨zy, hzyF₁, sy, hsyJ₁, hy_act, _, _⟩
    have hJ₁_all : J₁ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, hJ₁⟩
    have hJ₁_props := hJall_props J₁ hJ₁_all
    have hJ₁_bd : Bornology.IsBounded J₁ := by
      rcases hJ₁_props.1 with ⟨cJ, dJ, _, rfl⟩; exact Metric.isBounded_Icc cJ dJ
    have hs₁_val : β x + (t : ℝ) ∈ J₁ := by rw [← ht₁, ← hs_eq x p₁]; exact hs₁J
    have hdiff_s : |sy - (β x + (t : ℝ))| ≤ σ := by
      have h1 : dist sy (β x + (t : ℝ)) < σ :=
        lt_of_le_of_lt (Metric.dist_le_diam_of_mem hJ₁_bd hsyJ₁ hs₁_val) hJ₁_props.2.2
      rw [Real.dist_eq] at h1; exact le_of_lt h1
    -- Both zeroSection x and zeroSection y lie in S_{β x} '' flowThickening σ F₁!
    have hx_in : UnitSuspension.zeroSection T x ∈
        (suspensionFlow T).act (β x) '' flowThickening (suspensionFlow T) σ F₁ := by
      refine ⟨zx x, subset_flowThickening (suspensionFlow T) (le_of_lt hσ_pos) F₁ hz₁F, ?_⟩
      dsimp only [zx]; rw [← (suspensionFlow T).map_add, neg_add_cancel, (suspensionFlow T).map_zero]
    have hy_in : UnitSuspension.zeroSection T y ∈
        (suspensionFlow T).act (β x) '' flowThickening (suspensionFlow T) σ F₁ := by
      refine ⟨(suspensionFlow T).act (sy - (β x + (t : ℝ))) zy,
        Set.mem_iUnion₂.mpr ⟨sy - (β x + (t : ℝ)), abs_le.mp hdiff_s, zy, hzyF₁, rfl⟩, ?_⟩
      rw [← (suspensionFlow T).map_add]
      have h1 : sy - (β x + (t : ℝ)) + β x = sy - (t : ℝ) := by ring
      rw [h1]
      have h2 : UnitSuspension.zeroSection T y =
          (suspensionFlow T).act (-(t : ℝ)) (UnitSuspension.zeroSection T ((T ^ t) y)) := by
        rw [← flowAct_zeroSection_int T t y, ← (suspensionFlow T).map_add, add_neg_cancel,
            (suspensionFlow T).map_zero]
      rw [h2, hy_act, ← (suspensionFlow T).map_add]
      congr 1
    have hβx_Icc : β x ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2) := by
      have hr := hβ_range x hx
      exact ⟨le_of_lt hr.1, by linarith [hr.2]⟩
    have hbd : Bornology.IsBounded
        (Φ '' ((suspensionFlow T).act (β x) '' flowThickening (suspensionFlow T) σ F₁)) :=
      (isCompact_univ.image hΦ).isBounded.subset (Set.image_mono (Set.subset_univ _))
    have hdist_lt : dist (Φ (UnitSuspension.zeroSection T x)) (Φ (UnitSuspension.zeroSection T y)) < ε :=
      lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd ⟨_, hx_in, rfl⟩ ⟨_, hy_in, rfl⟩)
        (hΦ_diam p₁ j F₁ hF₁ (β x) hβx_Icc)
    linarith [hΓ_sep x hx y hy hxy]
  -- Double counting over Γ and Tset × Fin d.
  have hbiUnion_sub : Γ.biUnion Pairs ⊆ Tset ×ˢ (Finset.univ : Finset (Fin d)) := by
    intro tj htj
    rcases Finset.mem_biUnion.mp htj with ⟨x, _, hx⟩
    exact (Finset.mem_filter.mp hx).1
  have hsum_le : ∑ x ∈ Γ, (Pairs x).card ≤ (q + 1) * d := by
    rw [← Finset.card_biUnion hPairs_disj]
    calc
      (Γ.biUnion Pairs).card ≤ (Tset ×ˢ (Finset.univ : Finset (Fin d))).card :=
        Finset.card_le_card hbiUnion_sub
      _ = Tset.card * d := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ = (q + 1) * d := by rw [hTset_card]
  have hsum_lo : Γ.card * (q * d) ≤ Γ.card * (v + 3 * d) + ∑ x ∈ Γ, (Pairs x).card := by
    have h1 : ∑ _x ∈ Γ, (q * d) ≤ ∑ x ∈ Γ, (v + 3 * d + (Pairs x).card) :=
      Finset.sum_le_sum hPairs_card
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    exact h1
  omega

/-- **Lemma 5.3(ii) (Sharp synchronized count inside `T^u B`):**
If `g : X → Fin d → ℝ` separates the exceptional families `E_fam j` in each coordinate, every
translate `T^b C` (`0 ≤ b ≤ Q`, `C ∈ C_fam i j`) has `Φ`-diameter `< ε` on the zero section, and
`Γ ⊆ T^u '' B` (`|u| ≤ 2 * Q`) is a finite subset of one `g^ℤ`-fibre whose distinct points are
`ε`-separated under `Φ`, then `|Γ| * (Q * d) ≤ |Γ| * v_W + Q * d`. -/
theorem sync_fiber_count_exceptional {X Z : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Z]
    (T : X ≃ₜ X) {Q d vW : ℕ} (hQ : 1 ≤ Q) (_hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {B : Set X}
    {C_fam : Fin Q → Fin d → Finset (Set X)}
    (hC_dis : ∀ i j, IsDisclosedFamily (C_fam i j))
    (hC_cov : ∀ x : X, Q * d ≤ vW + ∑ i : Fin Q, ∑ j : Fin d, disclosedInd (C_fam i j) x)
    {E_fam : Fin d → Finset (Set X)}
    (hE_mem_iff : ∀ j E, E ∈ E_fam j ↔ E.Nonempty ∧
      ∃ (i : Fin Q) (C : Set X) (z : ℤ), C ∈ C_fam i j ∧ z ∈ markerShiftFinset ∧
        E = exceptionalPiece T Q B C i z)
    {g : X → Fin d → ℝ}
    (hg_sep : ∀ j : Fin d, Separates (fun x => g x j) (E_fam j))
    {Φ : UnitSuspension T → Z} (hΦ : Continuous Φ)
    (hΦ_diam : ∀ i j, ∀ C ∈ C_fam i j, ∀ b : Fin (Q + 1),
      Metric.diam (Φ '' (UnitSuspension.zeroSection T '' (((T ^ (b.val : ℤ) : X ≃ₜ X) : X → X) '' C))) < ε)
    {u : ℤ} (hu : |u| ≤ (2 * Q : ℤ))
    {Γ : Finset X}
    (hΓ_fib : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ k : ℤ, g ((T ^ k) x) = g ((T ^ k) y))
    (hΓ_sep : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y →
      ε ≤ dist (Φ (UnitSuspension.zeroSection T x)) (Φ (UnitSuspension.zeroSection T y)))
    (hΓ_in : ∀ x ∈ Γ, x ∈ (((T ^ u : X ≃ₜ X) : X → X) '' B)) :
    Γ.card * (Q * d) ≤ Γ.card * vW + Q * d := by
  classical
  -- Decompose u = z * Q + b with z ∈ {-2, -1, 0, 1} and 0 ≤ b ≤ Q.
  have hdecomp : ∃ (z : ℤ) (b : Fin (Q + 1)), z ∈ markerShiftFinset ∧ u = z * (Q : ℤ) + (b.val : ℤ) := by
    by_cases hu_top : u = (2 * Q : ℤ)
    · refine ⟨1, ⟨Q, Nat.lt_succ_self Q⟩, by simp [markerShiftFinset], ?_⟩
      dsimp; omega
    · have hu_lt : u < (2 * Q : ℤ) := by rw [abs_le] at hu; omega
      have hu_ge : -(2 * (Q : ℤ)) ≤ u := by rw [abs_le] at hu; omega
      have hQ_pos : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr (by omega)
      let z : ℤ := u / (Q : ℤ)
      let bNat : ℕ := (u % (Q : ℤ)).toNat
      have hmod_nn : 0 ≤ u % (Q : ℤ) := Int.emod_nonneg u hQ_pos.ne'
      have hmod_lt : u % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos u hQ_pos
      have hb_cast : (bNat : ℤ) = u % (Q : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hdiv_eq : u = z * (Q : ℤ) + (bNat : ℤ) := by
        rw [hb_cast]; have := Int.emod_add_mul_ediv u (Q : ℤ); linarith [mul_comm (Q : ℤ) z]
      have hz_range : -2 ≤ z ∧ z ≤ 1 := by
        constructor
        · by_contra hlt; push Not at hlt
          have : z ≤ -3 := by omega
          have : z * (Q : ℤ) ≤ -3 * (Q : ℤ) := by nlinarith
          omega
        · by_contra hgt; push Not at hgt
          have : 2 ≤ z := by omega
          have : 2 * (Q : ℤ) ≤ z * (Q : ℤ) := by nlinarith
          omega
      refine ⟨z, ⟨bNat, by omega⟩, ?_, hdiv_eq⟩
      rw [mem_markerShiftFinset]; omega
  obtain ⟨z, b, hz_mem, hu_eq⟩ := hdecomp
  -- For each x ∈ Γ, x* = T^{-b} x ∈ T^{z*Q} '' B; assign pairs (i, j) whenever x* ∈ ⋃ C_fam i j.
  let xStar (x : X) : X := (T ^ (-(b.val : ℤ))) x
  let Pairs (x : X) : Finset (Fin Q × Fin d) :=
    (Finset.univ : Finset (Fin Q × Fin d)).filter fun ij =>
      xStar x ∈ disclosedUnion (C_fam ij.1 ij.2)
  have hPairs_card : ∀ x ∈ Γ, Q * d ≤ vW + (Pairs x).card := by
    intro x _
    have hsum : (Pairs x).card = ∑ i : Fin Q, ∑ j : Fin d, disclosedInd (C_fam i j) (xStar x) := by
      rw [← Finset.sum_product']
      have h1 : ∀ ij : Fin Q × Fin d,
          disclosedInd (C_fam ij.1 ij.2) (xStar x) =
            if xStar x ∈ disclosedUnion (C_fam ij.1 ij.2) then 1 else 0 := fun _ => rfl
      simp_rw [h1, Finset.sum_boole]
      rfl
    rw [hsum]
    exact hC_cov (xStar x)
  have hPairs_disj : Set.PairwiseDisjoint (Γ : Set X) Pairs := by
    intro x hx y hy hxy
    change Disjoint (Pairs x) (Pairs y)
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hix hiy
    rcases Set.mem_iUnion₂.mp (Finset.mem_filter.mp hix).2 with ⟨C₁, hC₁, hxC₁⟩
    rcases Set.mem_iUnion₂.mp (Finset.mem_filter.mp hiy).2 with ⟨C₂, hC₂, hyC₂⟩
    let t : ℤ := (i.val : ℤ) - (b.val : ℤ)
    -- Show T^t x ∈ E(C₁, i, z) and T^t y ∈ E(C₂, i, z).
    have hmemE : ∀ (w : X) (hw : w ∈ Γ) (C : Set X) (hC : C ∈ C_fam i j) (hwC : xStar w ∈ C),
        exceptionalPiece T Q B C i z ∈ E_fam j ∧ (T ^ t) w ∈ exceptionalPiece T Q B C i z := by
      intro w hw C hC hwC
      have h1 : (T ^ t) w ∈ (((T ^ (i.val : ℤ) : X ≃ₜ X) : X → X) '' C) := by
        refine ⟨xStar w, hwC, ?_⟩
        dsimp only [xStar, t]
        rw [← Homeomorph.mul_apply, ← zpow_add]
        congr 2
      have h2 : (T ^ t) w ∈ (((T ^ (z * (Q : ℤ) + (i.val : ℤ)) : X ≃ₜ X) : X → X) '' B) := by
        rcases hΓ_in w hw with ⟨b₀, hb₀, rfl⟩
        refine ⟨b₀, hb₀, ?_⟩
        rw [← Homeomorph.mul_apply, ← zpow_add, hu_eq]
        congr 2; dsimp only [t]; ring
      exact ⟨(hE_mem_iff j _).mpr ⟨⟨(T ^ t) w, h1, h2⟩, i, C, z, hC, hz_mem, rfl⟩, h1, h2⟩
    obtain ⟨hE₁_mem, hxE₁⟩ := hmemE x hx C₁ hC₁ hxC₁
    obtain ⟨hE₂_mem, hyE₂⟩ := hmemE y hy C₂ hC₂ hyC₂
    have hE_eq : exceptionalPiece T Q B C₁ i z = exceptionalPiece T Q B C₂ i z := by
      by_contra hEne
      have hge := congrFun (hΓ_fib x hx y hy t) j
      exact Set.disjoint_left.mp (hg_sep j _ hE₁_mem _ hE₂_mem hEne)
        ⟨(T ^ t) x, hxE₁, rfl⟩ ⟨(T ^ t) y, hyE₂, hge.symm⟩
    -- Since C₁, C₂ ∈ C_fam i j are disjoint if distinct, equality of nonempty pieces forces C₁ = C₂.
    have hyE₁ : (T ^ t) y ∈ exceptionalPiece T Q B C₁ i z := hE_eq ▸ hyE₂
    rcases hyE₁.1 with ⟨c₁, hc₁, hc₁Eq⟩
    have hEq_yStar : xStar y = c₁ := by
      apply (T ^ (i.val : ℤ)).injective
      rw [hc₁Eq]
      dsimp only [xStar, t]
      rw [← Homeomorph.mul_apply, ← zpow_add]
      congr 2
    have hC_eq : C₁ = C₂ := by
      by_contra hCne
      exact Set.disjoint_left.mp ((hC_dis i j).2 hC₁ hC₂ hCne) (hEq_yStar ▸ hc₁) hyC₂
    subst hC_eq
    -- Hence x, y ∈ T^b '' C₁, contradicting Φ-separation!
    have hx_in : x ∈ (((T ^ (b.val : ℤ) : X ≃ₜ X) : X → X) '' C₁) := by
      refine ⟨xStar x, hxC₁, ?_⟩
      dsimp only [xStar]; rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
    have hy_in : y ∈ (((T ^ (b.val : ℤ) : X ≃ₜ X) : X → X) '' C₁) := by
      refine ⟨xStar y, hyC₂, ?_⟩
      dsimp only [xStar]; rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
    have hbd : Bornology.IsBounded
        (Φ '' (UnitSuspension.zeroSection T '' (((T ^ (b.val : ℤ) : X ≃ₜ X) : X → X) '' C₁))) :=
      (isCompact_univ.image hΦ).isBounded.subset (Set.image_mono (Set.subset_univ _))
    have hdist_lt : dist (Φ (UnitSuspension.zeroSection T x)) (Φ (UnitSuspension.zeroSection T y)) < ε :=
      lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd
        ⟨UnitSuspension.zeroSection T x, ⟨x, hx_in, rfl⟩, rfl⟩
        ⟨UnitSuspension.zeroSection T y, ⟨y, hy_in, rfl⟩, rfl⟩)
        (hΦ_diam i j C₁ hC₁ b)
    linarith [hΓ_sep x hx y hy hxy]
  -- Double counting over Γ and Fin Q × Fin d.
  have hsum_le : ∑ x ∈ Γ, (Pairs x).card ≤ Q * d := by
    rw [← Finset.card_biUnion hPairs_disj]
    calc
      (Γ.biUnion Pairs).card ≤ (Finset.univ : Finset (Fin Q × Fin d)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = Q * d := by simp
  have hsum_lo : Γ.card * (Q * d) ≤ Γ.card * vW + ∑ x ∈ Γ, (Pairs x).card := by
    have h1 : ∑ _x ∈ Γ, (Q * d) ≤ ∑ x ∈ Γ, (vW + (Pairs x).card) :=
      Finset.sum_le_sum hPairs_card
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    exact h1
  omega

/-! ### 3. Uniform towers with small remainder, polytope approximation (Lemma 6.1), and cover pullbacks (Lemma 6.2) -/

/-- Continuity of a finite sum of continuous real-valued functions. -/
private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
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

/-- A finite union of `InFiniteUnionPolytopes m` sets is again `InFiniteUnionPolytopes m`. -/
private lemma inFiniteUnionPolytopes_biUnion {ι α : Type*} [Fintype ι] {m : ℕ}
    (I : Finset α) (S : α → Set (ι → ℝ))
    (hS : ∀ a ∈ I, InFiniteUnionPolytopes m (S a)) :
    InFiniteUnionPolytopes m (⋃ a ∈ I, S a) := by
  classical
  let Fof : α → Finset (Set (ι → ℝ)) := fun a =>
    if h : a ∈ I then Classical.choose (hS a h) else ∅
  refine ⟨I.biUnion Fof, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_biUnion.mp hP with ⟨a, ha, hPa⟩
    dsimp only [Fof] at hPa; rw [dif_pos ha] at hPa
    exact (Classical.choose_spec (hS a ha)).1 P hPa
  · intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨a, ha, hya⟩
    have hsub := (Classical.choose_spec (hS a ha)).2 hya
    rcases Set.mem_iUnion₂.mp hsub with ⟨P, hP, hyP⟩
    exact Set.mem_iUnion₂.mpr ⟨P, Finset.mem_biUnion.mpr ⟨a, ha, by dsimp [Fof]; rw [dif_pos ha]; exact hP⟩, hyP⟩

/-- The convex hull of at most `v + 1` points in `ι → ℝ` is a polytope of dimension at most `v`. -/
private lemma isPolytopeOfDimLE_convexHull_finset {ι : Type*} [Fintype ι] {v : ℕ}
    (V : Finset (ι → ℝ)) (hV : V.card ≤ v + 1) :
    IsPolytopeOfDimLE v (convexHull ℝ (V : Set (ι → ℝ))) := by
  classical
  refine ⟨V, rfl, ?_⟩
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · rw [Finset.coe_empty, convexHull_empty, vectorSpan_empty]; simp
  · have hsub1 : convexHull ℝ (V : Set (ι → ℝ)) ⊆ (affineSpan ℝ (V : Set (ι → ℝ)) : Set (ι → ℝ)) :=
      convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
    have hsub2 : vectorSpan ℝ (convexHull ℝ (V : Set (ι → ℝ))) ≤ vectorSpan ℝ (V : Set (ι → ℝ)) := by
      rw [← direction_affineSpan (k := ℝ) (s := (V : Set (ι → ℝ)))]
      rw [vectorSpan_def, Submodule.span_le]
      rintro x ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      exact AffineSubspace.vsub_mem_direction (hsub1 hy₁) (hsub1 hy₂)
    have hsub3 : vectorSpan ℝ (V : Set (ι → ℝ)) ≤
        Submodule.span ℝ (((V.erase v₀).image fun w => w - v₀) : Set (ι → ℝ)) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro x ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      have hmem : ∀ w ∈ V, w - v₀ ∈ Submodule.span ℝ (((V.erase v₀).image fun w => w - v₀) : Set (ι → ℝ)) := by
        intro w hw
        by_cases hEq : w = v₀
        · subst hEq; simp
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hEq, hw⟩)))
      change w₁ -ᵥ w₂ ∈ _
      rw [vsub_eq_sub, show w₁ - w₂ = (w₁ - v₀) - (w₂ - v₀) by abel]
      exact Submodule.sub_mem _ (hmem w₁ hw₁) (hmem w₂ hw₂)
    calc
      Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (V : Set (ι → ℝ))))
          ≤ Module.finrank ℝ (Submodule.span ℝ (((V.erase v₀).image fun w => w - v₀) : Set (ι → ℝ))) :=
            Submodule.finrank_mono (hsub2.trans hsub3)
      _ ≤ ((V.erase v₀).image fun w => w - v₀).card :=
            (finrank_span_le_card _).trans (by simp [Finset.sdiff_singleton_eq_erase])
      _ ≤ (V.erase v₀).card := Finset.card_image_le
      _ = V.card - 1 := Finset.card_erase_of_mem hv₀
      _ ≤ v := by omega

/-- `k`-fold product of a finite union of polytopes of dimension `≤ m` lies in a finite union of
polytopes of dimension `≤ k * m`. -/
private lemma inFiniteUnionPolytopes_fin_pow {ι : Type*} [Fintype ι] {m : ℕ}
    {S : Set (ι → ℝ)} (hS : InFiniteUnionPolytopes m S) (k : ℕ) :
    InFiniteUnionPolytopes (k * m) {f : Fin k × ι → ℝ | ∀ i : Fin k, (fun j => f (i, j)) ∈ S} := by
  classical
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    have hEq : {f : Fin 0 × ι → ℝ | ∀ i : Fin 0, (fun j => f (i, j)) ∈ S} = {fun p => Fin.elim0 p.1} := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun _ => funext fun p => Fin.elim0 p.1, fun _ i => Fin.elim0 i⟩
    rw [hEq]
    refine ⟨{{fun p => Fin.elim0 p.1}}, ?_,
      fun f hf => Set.mem_iUnion₂.mpr ⟨_, Finset.mem_singleton_self _, hf⟩⟩
    intro P hP
    rw [Finset.mem_singleton.mp hP]
    refine ⟨{fun p => Fin.elim0 p.1}, by simp [convexHull_singleton], ?_⟩
    simp
  | succ k ih =>
    have hprod := ih.prod hS
    let e : ((Fin k × ι) ⊕ ι → ℝ) →ₗ[ℝ] (Fin (k + 1) × ι → ℝ) :=
      { toFun := fun g p => Fin.lastCases (g (Sum.inr p.2)) (fun i => g (Sum.inl (i, p.2))) p.1
        map_add' := fun g₁ g₂ => by
          funext ⟨i, j⟩; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
        map_smul' := fun c g => by
          funext ⟨i, j⟩; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp }
    have himg : {f : Fin (k + 1) × ι → ℝ | ∀ i : Fin (k + 1), (fun j => f (i, j)) ∈ S} ⊆
        e.toAffineMap '' ((fun p : (Fin k × ι → ℝ) × (ι → ℝ) => Sum.elim p.1 p.2) ''
          ({f : Fin k × ι → ℝ | ∀ i : Fin k, (fun j => f (i, j)) ∈ S} ×ˢ S)) := by
      intro f hf
      let f₁ : Fin k × ι → ℝ := fun p => f (p.1.castSucc, p.2)
      let f₂ : ι → ℝ := fun j => f (Fin.last k, j)
      refine ⟨Sum.elim f₁ f₂, ⟨(f₁, f₂), ⟨fun i => hf i.castSucc, hf (Fin.last k)⟩, rfl⟩, ?_⟩
      funext ⟨i, j⟩
      change Fin.lastCases (Sum.elim f₁ f₂ (Sum.inr j)) (fun i' => Sum.elim f₁ f₂ (Sum.inl (i', j))) i = f (i, j)
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [f₁, f₂]
    have hdim : k * m + m = (k + 1) * m := by ring
    rw [← hdim]
    exact (hprod.image_affine e.toAffineMap).subset himg

set_option maxHeartbeats 1200000 in
/-- **Single uniform tower with small remainder from the marker property:**
If `(X, T)` has the marker property, then for every `L ≥ 2`, `m ≥ 2`, `N ≥ 1`, there exist a
closed set `K_B`, open sets `B₀, B`, and a constant `C₁ ≥ 0` such that:
- `K_B ⊆ B₀ ⊆ closure B₀ ⊆ B`;
- `B` is an `L`-tower for `T`;
- for every `t ≥ 1` and `x : X`, the number of `j ∈ {0, ..., t - 1}` with
  `T^[j] x ∉ ⋃_{r < L} T^[r] '' K_B` is at most `(1/L + 2/m + (7*L + 6)/N) * t + C₁`. -/
theorem exists_tower_small_remainder {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T) {L m N : ℕ} (hL : 2 ≤ L) (hm : 2 ≤ m) (hN : 1 ≤ N) :
    ∃ (K_B B₀ B : Set X) (C₁ : ℝ),
      IsClosed K_B ∧ IsOpen B₀ ∧ IsOpen B ∧
      K_B ⊆ B₀ ∧ closure B₀ ⊆ B ∧ IsTower T L B ∧ 0 ≤ C₁ ∧
      ∀ (t : ℕ) (x : X),
        (((by classical exact ((Finset.range t).filter fun j : ℕ =>
            (T : X → X)^[j] x ∉ ⋃ r : Fin L, (T : X → X)^[r.val] '' K_B).card) : ℕ) : ℝ) ≤
          ((1 : ℝ) / (L : ℝ) + (2 : ℝ) / (m : ℝ) + ((7 * L + 6 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ) + C₁ := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Take an open N-marker U, shrink to compact K₀ ⊂ W₀ ⊂ W_{1/2} ⊂ W₁ ⊂ U.
  obtain ⟨U, _, hU_o, hU_sw, hU_tower⟩ := hasMarkerProperty_exists_marker hmark N
  obtain ⟨U₀, M₀, _, hK₀_sub_U, hU₀_cov, _⟩ := exists_open_closure_subset_sweepOut hU_o hU_sw
  let K₀ : Set X := closure U₀
  have hK₀_cl : IsClosed K₀ := isClosed_closure
  have hK₀_cov : (⋃ j ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' K₀) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (hU₀_cov ▸ Set.iUnion₂_mono fun _ _ => Set.image_mono subset_closure)
  obtain ⟨hBump, hh_compl, hh_K₀, hh_range⟩ :=
    exists_continuous_zero_one_of_isClosed hU_o.isClosed_compl hK₀_cl
      (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (hK₀_sub_U hx2))
  let W₀ : Set X := {x : X | (3 : ℝ) / 4 < hBump x}
  let W₀c : Set X := {x : X | (3 : ℝ) / 4 ≤ hBump x}
  let Wh : Set X := {x : X | (2 : ℝ) / 4 < hBump x}
  let Whc : Set X := {x : X | (2 : ℝ) / 4 ≤ hBump x}
  let W₁ : Set X := {x : X | (1 : ℝ) / 4 < hBump x}
  have hW₀_o : IsOpen W₀ := isOpen_lt continuous_const hBump.continuous
  have hW₀c_cl : IsClosed W₀c := isClosed_le continuous_const hBump.continuous
  have hWh_o : IsOpen Wh := isOpen_lt continuous_const hBump.continuous
  have hWhc_cl : IsClosed Whc := isClosed_le continuous_const hBump.continuous
  have hW₁_o : IsOpen W₁ := isOpen_lt continuous_const hBump.continuous
  have hW₀_sub_W₀c : W₀ ⊆ W₀c := fun x hx => by change (3 : ℝ) / 4 ≤ hBump x; exact le_of_lt hx
  have hW₀c_sub_Wh : W₀c ⊆ Wh := fun x hx => by change (2 : ℝ) / 4 < hBump x; linarith [show (3 : ℝ) / 4 ≤ hBump x from hx]
  have hWh_sub_Whc : Wh ⊆ Whc := fun x hx => by change (2 : ℝ) / 4 ≤ hBump x; exact le_of_lt hx
  have hWhc_sub_W₁ : Whc ⊆ W₁ := fun x hx => by change (1 : ℝ) / 4 < hBump x; linarith [show (2 : ℝ) / 4 ≤ hBump x from hx]
  have hW₁_sub_U : W₁ ⊆ U := fun x hx => by
    by_contra hnot
    have h0 : hBump x = 0 := hh_compl hnot
    linarith [show (1 : ℝ) / 4 < hBump x from hx]
  have hW₁_tower : IsTower T N W₁ := isTower_mono le_rfl hW₁_sub_U hU_tower
  -- Step 2: Build level function ξ for K₀ ⊆ W₀ via Lemma 2.3.
  let c : X → ℝ := fun x => max 0 (min 1 (4 - 4 * hBump x))
  have hc_cont : Continuous c :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul hBump.continuous)))
  have hc_Icc : ∀ x, c x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc_K₀ : ∀ x ∈ K₀, c x = 0 := fun x hx => by
    dsimp only [c]; rw [hh_K₀ hx]; norm_num
  have hc_W₀ : ∀ x, x ∉ W₀ → c x = 1 := fun x hx => by
    have hle : hBump x ≤ 3 / 4 := le_of_not_gt hx
    dsimp only [c]
    have hge : (1 : ℝ) ≤ 4 - 4 * hBump x := by linarith
    rw [min_eq_left hge, max_eq_right zero_le_one]
  obtain ⟨ξ, hξ_cont, ⟨Bξ, hBξ⟩, _, hξ_lin⟩ :=
    exists_levelFunction ⟨M₀, hK₀_cov⟩ hc_cont hc_Icc hc_K₀ hc_W₀
  have hBξ_nn : 0 ≤ Bξ := by
    let x₀ := Classical.arbitrary X
    linarith [(hBξ x₀).1, (hBξ x₀).2]
  -- Step 3: Quasi-periodic slicing with period P = L + 1/m and margin δ = 1/(4m).
  let P : ℝ := (L : ℝ) + 1 / (m : ℝ)
  have hP_pos : 0 < P := by positivity
  have hP_gt_L : (L : ℝ) < P := by dsimp [P]; linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  let δ : ℝ := 1 / (4 * (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let Kidx : ℕ := Nat.ceil (Bξ / P) + 2
  have isClosed_thick : ∀ {S : Set X}, IsClosed S → ∀ r : ℕ, IsClosed (orbitThickening T S r) := by
    intro S hS r
    exact isClosed_biUnion_finset fun u _ => ((T ^ u).isClosedMap) S hS
  let B : Set X := (orbitThickening T W₀c L)ᶜ ∩
    ⋃ k : Fin Kidx, ξ ⁻¹' Set.Ioo ((k.val : ℝ) * P) ((k.val : ℝ) * P + 1)
  let B₀ : Set X := (orbitThickening T Whc L)ᶜ ∩
    ⋃ k : Fin Kidx, ξ ⁻¹' Set.Ioo ((k.val : ℝ) * P + δ / 2) ((k.val : ℝ) * P + 1 - δ / 2)
  let K_B : Set X := (orbitThickening T W₁ L)ᶜ ∩
    ⋃ k : Fin Kidx, ξ ⁻¹' Set.Icc ((k.val : ℝ) * P + δ) ((k.val : ℝ) * P + 1 - δ)
  have hB_open : IsOpen B :=
    (isClosed_thick hW₀c_cl L).isOpen_compl.inter
      (isOpen_iUnion fun k => isOpen_Ioo.preimage hξ_cont)
  have hB₀_open : IsOpen B₀ :=
    (isClosed_thick hWhc_cl L).isOpen_compl.inter
      (isOpen_iUnion fun k => isOpen_Ioo.preimage hξ_cont)
  have hKB_closed : IsClosed K_B :=
    (isOpen_orbitThickening T hW₁_o L).isClosed_compl.inter
      (isClosed_iUnion_of_finite fun k => isClosed_Icc.preimage hξ_cont)
  have hthick_mono : ∀ {S₁ S₂ : Set X}, S₁ ⊆ S₂ → ∀ r : ℕ, orbitThickening T S₁ r ⊆ orbitThickening T S₂ r :=
    fun h r => Set.iUnion₂_mono fun _ _ => Set.image_mono h
  have hKB_sub_B₀ : K_B ⊆ B₀ := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨fun h => hx1 (hthick_mono hWhc_sub_W₁ L h), ?_⟩
    rcases Set.mem_iUnion.mp hx2 with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, by linarith [hk.1], by linarith [hk.2]⟩
  have hclB₀_sub_B : closure B₀ ⊆ B := by
    let B₀_cl : Set X := (orbitThickening T Wh L)ᶜ ∩
      ⋃ k : Fin Kidx, ξ ⁻¹' Set.Icc ((k.val : ℝ) * P + δ / 2) ((k.val : ℝ) * P + 1 - δ / 2)
    have hcl : IsClosed B₀_cl :=
      (isOpen_orbitThickening T hWh_o L).isClosed_compl.inter
        (isClosed_iUnion_of_finite fun k => isClosed_Icc.preimage hξ_cont)
    have hsub1 : B₀ ⊆ B₀_cl := by
      rintro x ⟨hx1, hx2⟩
      refine ⟨fun h => hx1 (hthick_mono hWh_sub_Whc L h), ?_⟩
      rcases Set.mem_iUnion.mp hx2 with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, le_of_lt hk.1, le_of_lt hk.2⟩
    have hsub2 : B₀_cl ⊆ B := by
      rintro x ⟨hx1, hx2⟩
      refine ⟨fun h => hx1 (hthick_mono hW₀c_sub_Wh L h), ?_⟩
      rcases Set.mem_iUnion.mp hx2 with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, by linarith [hk.1], by linarith [hk.2]⟩
    exact (closure_minimal hsub1 hcl).trans hsub2
  -- Step 4: Verify that B is an L-tower.
  have hB_tower : IsTower T L B := by
    intro r hr1 hrL
    rw [Set.disjoint_left]
    rintro y hyB ⟨x, hxB, rfl⟩
    have hx_notW₀ : x ∉ orbitThickening T W₀ L := fun h => hxB.1 (hthick_mono hW₀_sub_W₀c L h)
    have hξ_step : ξ ((T : X → X)^[r] x) = ξ x + (r : ℝ) := by
      rw [← zpow_apply_iterate]
      have := hξ_lin L x hx_notW₀ (r : ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
      simpa using this
    rcases Set.mem_iUnion.mp hxB.2 with ⟨k₁, hk₁⟩
    rcases Set.mem_iUnion.mp hyB.2 with ⟨k₂, hk₂⟩
    rw [Set.mem_preimage] at hk₁ hk₂
    rw [hξ_step] at hk₂
    rcases lt_trichotomy k₁.val k₂.val with hlt | hEq | hgt
    · have hk_le : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast (show k₁.val + 1 ≤ k₂.val by omega)
      have hr_le : (r : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show r + 1 ≤ L by omega)
      nlinarith [hk₁.2, hk₂.1]
    · rw [hEq] at hk₁
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith [hk₁.1, hk₂.2]
    · have hk_le : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast (show k₂.val + 1 ≤ k₁.val by omega)
      have hP_gt1 : (1 : ℝ) < P := by
        have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      nlinarith [hk₁.1, hk₂.2, show (0 : ℝ) ≤ (r : ℝ) by positivity]
  -- Step 5: Remainder visit bound for every t : ℕ and x : X.
  let C₁ : ℝ := (4 * (L : ℝ) * ((7 * L + 6 : ℕ) : ℝ)) / (N : ℝ) + 2 * ((7 * L + 6 : ℕ) : ℝ)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  refine ⟨K_B, B₀, B, C₁, hKB_closed, hB₀_open, hB_open, hKB_sub_B₀, hclB₀_sub_B, hB_tower, hC₁_nn, ?_⟩
  intro t x
  let Miss : Finset ℕ := (Finset.range t).filter fun j : ℕ =>
    (T : X → X)^[j] x ∉ ⋃ r : Fin L, (T : X → X)^[r.val] '' K_B
  let Shit : Finset ℤ := (Finset.Icc (-(2 * (L : ℤ))) ((t : ℤ) + 2 * (L : ℤ))).filter fun u : ℤ =>
    (T ^ u) x ∈ W₁
  -- Distinct elements of Shit are at least N apart, so Shit.card ≤ (t + 4*L)/N + 1.
  have hShit_card : (Shit.card : ℝ) ≤ ((t : ℝ) + 4 * (L : ℝ)) / (N : ℝ) + 1 := by
    let shiftIdx : ℤ → ℕ := fun u => (u + 2 * (L : ℤ)).toNat / N
    have hinj : Set.InjOn shiftIdx (Shit : Set ℤ) := by
      intro u₁ hu₁ u₂ hu₂ hdiv
      dsimp only [shiftIdx] at hdiv
      have h1_mem := Finset.mem_filter.mp hu₁
      have h2_mem := Finset.mem_filter.mp hu₂
      have hb1 := Finset.mem_Icc.mp h1_mem.1
      have hb2 := Finset.mem_Icc.mp h2_mem.1
      by_contra hne
      have hsep : (N : ℤ) ≤ |u₁ - u₂| := by
        by_contra hlt; push Not at hlt
        have hEq : (T ^ (u₁ - u₂)) ((T ^ u₂) x) = (T ^ u₁) x := by
          rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel]
        exact Set.disjoint_left.mp (isTower_zpow_disjoint hW₁_tower (sub_ne_zero.mpr hne) hlt)
          h1_mem.2 ⟨(T ^ u₂) x, h2_mem.2, hEq⟩
      have hnat1 : ((u₁ + 2 * (L : ℤ)).toNat : ℤ) = u₁ + 2 * (L : ℤ) := Int.toNat_of_nonneg (by omega)
      have hnat2 : ((u₂ + 2 * (L : ℤ)).toNat : ℤ) = u₂ + 2 * (L : ℤ) := Int.toNat_of_nonneg (by omega)
      have hdiff_nat : (u₁ + 2 * (L : ℤ)).toNat + N ≤ (u₂ + 2 * (L : ℤ)).toNat ∨
          (u₂ + 2 * (L : ℤ)).toNat + N ≤ (u₁ + 2 * (L : ℤ)).toNat := by
        rcases le_abs.mp hsep with h1 | h2 <;> omega
      rcases hdiff_nat with hle | hle
      · have := Nat.div_le_div_right (c := N) hle
        rw [Nat.add_div_right _ (by omega)] at this; omega
      · have := Nat.div_le_div_right (c := N) hle
        rw [Nat.add_div_right _ (by omega)] at this; omega
    let Mmax : ℕ := (t + 4 * L) / N + 1
    have hmaps : Set.MapsTo shiftIdx (Shit : Set ℤ) (Finset.range Mmax : Set ℕ) := by
      intro u hu
      have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      rw [Finset.mem_coe, Finset.mem_range]
      have hle : (u + 2 * (L : ℤ)).toNat ≤ t + 4 * L := by omega
      have hdiv := Nat.div_le_div_right (c := N) hle
      dsimp [shiftIdx, Mmax]; omega
    have hcard_le : Shit.card ≤ Mmax := (Finset.card_le_card_of_injOn _ hmaps hinj).trans (le_of_eq (Finset.card_range Mmax))
    have hdiv_real : (((t + 4 * L) / N : ℕ) : ℝ) ≤ ((t : ℝ) + 4 * (L : ℝ)) / (N : ℝ) := by
      have h1 : ((t + 4 * L) / N) * N ≤ t + 4 * L := Nat.div_mul_le_self _ _
      have h2 : (((t + 4 * L) / N : ℕ) : ℝ) * (N : ℝ) ≤ (t : ℝ) + 4 * (L : ℝ) := by exact_mod_cast h1
      exact (le_div_iff₀ hN_pos).mpr h2
    have hcast : (Shit.card : ℝ) ≤ (((t + 4 * L) / N : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  -- Split Miss into Sbad (hits of W₁^{[2L]}) and Sgood (outside W₁^{[2L]}).
  let Sbad : Finset ℕ := Miss.filter fun j : ℕ => (T : X → X)^[j] x ∈ orbitThickening T W₁ (2 * L)
  let Sgood : Finset ℕ := Miss.filter fun j : ℕ => (T : X → X)^[j] x ∉ orbitThickening T W₁ (2 * L)
  have hMiss_split : Miss.card = Sbad.card + Sgood.card := (Finset.card_filter_add_card_filter_not _).symm
  have hSbad_le : Sbad.card ≤ (4 * L + 1) * Shit.card := by
    let coverBad : Finset ℕ := Shit.biUnion fun u =>
      ((Finset.Icc (u - 2 * (L : ℤ)) (u + 2 * (L : ℤ))).filter fun v => 0 ≤ v).image Int.toNat
    have hsub : Sbad ⊆ coverBad := by
      intro j hj
      have hj_range : j < t := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hj_thick : (T ^ (j : ℤ)) x ∈ orbitThickening T W₁ (2 * L) := by
        rw [zpow_apply_iterate]; exact (Finset.mem_filter.mp hj).2
      rw [mem_orbitThickening_iff] at hj_thick
      rcases hj_thick with ⟨w, hw, hwW₁⟩
      let u : ℤ := w + (j : ℤ)
      have hu_mem : u ∈ Shit := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
        · rw [abs_le] at hw; dsimp [u]; omega
        · rwa [zpow_add, Homeomorph.mul_apply]
      refine Finset.mem_biUnion.mpr ⟨u, hu_mem, Finset.mem_image.mpr ⟨(j : ℤ), ?_, Int.toNat_natCast j⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, Int.natCast_nonneg j⟩
      rw [abs_le] at hw; dsimp [u]; omega
    calc
      Sbad.card ≤ coverBad.card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Shit, (((Finset.Icc (u - 2 * (L : ℤ)) (u + 2 * (L : ℤ))).filter fun v => 0 ≤ v).image Int.toNat).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Shit, (4 * L + 1) := by
          refine Finset.sum_le_sum fun u _ => ?_
          calc
            (((Finset.Icc (u - 2 * (L : ℤ)) (u + 2 * (L : ℤ))).filter fun v => 0 ≤ v).image Int.toNat).card
                ≤ ((Finset.Icc (u - 2 * (L : ℤ)) (u + 2 * (L : ℤ))).filter fun v => 0 ≤ v).card := Finset.card_image_le
            _ ≤ (Finset.Icc (u - 2 * (L : ℤ)) (u + 2 * (L : ℤ))).card := Finset.card_filter_le _ _
            _ = 4 * L + 1 := by rw [Int.card_Icc]; omega
      _ = Shit.card * (4 * L + 1) := by simp
      _ = (4 * L + 1) * Shit.card := mul_comm _ _
  -- Group Sgood by component anchor a ∈ Astart = {0} ∪ {(u + 2L + 1).toNat : u ∈ Shit}.
  let Astart : Finset ℕ := insert 0 (Shit.image fun u => (u + 2 * (L : ℤ) + 1).toNat)
  have hAstart_card : Astart.card ≤ Shit.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  let anchor (j : ℕ) : ℕ :=
    (Astart.filter fun a => a ≤ j).max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Nat.zero_le j⟩⟩
  have hanchor_mem : ∀ j, anchor j ∈ Astart := fun j =>
    (Finset.mem_filter.mp (Finset.max'_mem (Astart.filter fun a => a ≤ j) _)).1
  have hanchor_le : ∀ j, anchor j ≤ j := fun j =>
    (Finset.mem_filter.mp (Finset.max'_mem (Astart.filter fun a => a ≤ j) _)).2
  -- Key: for j ∈ Sgood, every i ∈ [anchor j, j] satisfies T^i x ∉ W₁^{[2L]}.
  have hrun_clean : ∀ j ∈ Sgood, ∀ i : ℕ, anchor j ≤ i → i ≤ j →
      (T : X → X)^[i] x ∉ orbitThickening T W₁ (2 * L) := by
    intro j hj i hai hij hi_thick
    have hj_range : j < t := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hj_clean : (T : X → X)^[j] x ∉ orbitThickening T W₁ (2 * L) := (Finset.mem_filter.mp hj).2
    rw [← zpow_apply_iterate, mem_orbitThickening_iff] at hi_thick
    rcases hi_thick with ⟨w, hw, hwW₁⟩
    let u : ℤ := w + (i : ℤ)
    have hu_mem : u ∈ Shit := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
      · rw [abs_le] at hw; dsimp [u]; omega
      · rwa [zpow_add, Homeomorph.mul_apply]
    let a' : ℕ := (u + 2 * (L : ℤ) + 1).toNat
    have ha'_cast : (a' : ℤ) = u + 2 * (L : ℤ) + 1 := Int.toNat_of_nonneg (by rw [abs_le] at hw; dsimp [u]; omega)
    have ha'_mem : a' ∈ Astart := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_mem)
    by_cases ha'_le : a' ≤ j
    · have hle_max : a' ≤ anchor j := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha'_mem, ha'_le⟩)
      rw [abs_le] at hw; dsimp [u] at ha'_cast; omega
    · -- Then j < a', so u - 2L ≤ i ≤ j ≤ u + 2L, hence T^j x ∈ W₁^{[2L]}, contradiction!
      apply hj_clean
      rw [← zpow_apply_iterate, mem_orbitThickening_iff]
      refine ⟨u - (j : ℤ), ?_, ?_⟩
      · rw [abs_le] at hw ⊢; dsimp [u] at ha'_cast ⊢; omega
      · rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel]
        rwa [show u = w + (i : ℤ) from rfl, zpow_add, Homeomorph.mul_apply]
  -- Bound each anchor group Ja = Sgood.filter (fun j => anchor j = a).
  let Ja (a : ℕ) : Finset ℕ := Sgood.filter fun j => anchor j = a
  let AllRun (a : ℕ) : Finset ℕ := (Finset.range t).filter fun j =>
    (T : X → X)^[j] x ∉ orbitThickening T W₁ (2 * L) ∧ anchor j = a
  have hJa_sub : ∀ a, Ja a ⊆ AllRun a := fun a j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hjS, hanch⟩
    rcases Finset.mem_filter.mp hjS with ⟨hjM, hjC⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjM).1, hjC, hanch⟩
  have hJa_bound : ∀ a ∈ Astart,
      ((Ja a).card : ℝ) ≤ ((AllRun a).card : ℝ) / (L : ℝ) + 2 +
        (2 / (m : ℝ)) * ((AllRun a).card : ℝ) + 3 * (L : ℝ) + 3 := by
    intro a _
    rcases (Ja a).eq_empty_or_nonempty with hEmpty | hNe
    · rw [hEmpty, Finset.card_empty, Nat.cast_zero]; positivity
    -- On Ja a, ξ(T^j x) = ξ₀ + j where ξ₀ = ξ(T^a x) - a.
    let ξ₀ : ℝ := ξ ((T : X → X)^[a] x) - (a : ℝ)
    have hξ_on_Ja : ∀ j ∈ Ja a, ξ ((T : X → X)^[j] x) = ξ₀ + (j : ℝ) := by
      intro j hj
      have hjS : j ∈ Sgood := (Finset.mem_filter.mp hj).1
      have ha_eq : anchor j = a := (Finset.mem_filter.mp hj).2
      have haj : a ≤ j := ha_eq ▸ hanchor_le j
      have hstep : ∀ d : ℕ, a + d ≤ j → ξ ((T : X → X)^[a + d] x) = ξ ((T : X → X)^[a] x) + (d : ℝ) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hclean : (T : X → X)^[a + d] x ∉ orbitThickening T W₀ 1 := by
            intro h
            rw [mem_orbitThickening_iff] at h
            rcases h with ⟨u, hu, huW₀⟩
            apply hrun_clean j hjS (a + d) (by omega) (by omega)
            rw [mem_orbitThickening_iff]
            exact ⟨u, by rw [abs_le] at hu ⊢; omega,
              (hW₀_sub_W₀c.trans (hW₀c_sub_Wh.trans (hWh_sub_Whc.trans hWhc_sub_W₁))) huW₀⟩
          have h1 := hξ_lin 1 ((T : X → X)^[a + d] x) hclean 1 (by simp)
          rw [zpow_one] at h1
          have hiter : (T : X → X)^[a + (d + 1)] x = T ((T : X → X)^[a + d] x) := by
            rw [← add_assoc, Function.iterate_succ_apply']
          rw [hiter, h1, ih (by omega)]
          push_cast; ring
      have hres := hstep (j - a) (by omega)
      rw [Nat.add_sub_of_le haj] at hres
      rw [hres]; dsimp [ξ₀]; rw [Nat.cast_sub haj]; ring
    -- Every j ∈ Ja a fails to lie in ⋃_{r < L} T^r K_B, so either tail or near-integer k.
    let kOf (j : ℕ) : ℕ := Nat.floor ((ξ₀ + (j : ℝ)) / P)
    have hkOf_lt : ∀ j ∈ Ja a, kOf j < Kidx := by
      intro j hj
      have hval : ξ₀ + (j : ℝ) = ξ ((T : X → X)^[j] x) := (hξ_on_Ja j hj).symm
      have hbd := hBξ ((T : X → X)^[j] x)
      have h1 : (kOf j : ℝ) ≤ (ξ₀ + (j : ℝ)) / P := Nat.floor_le (div_nonneg (hval ▸ hbd.1) (le_of_lt hP_pos))
      have h2 : (ξ₀ + (j : ℝ)) / P ≤ Bξ / P := div_le_div_of_nonneg_right (hval ▸ hbd.2) (le_of_lt hP_pos)
      have h3 : Bξ / P ≤ (Nat.ceil (Bξ / P) : ℝ) := Nat.le_ceil _
      have hlt : (kOf j : ℝ) < (Kidx : ℝ) := by dsimp [Kidx]; push_cast; linarith
      exact Nat.cast_lt.mp hlt
    have hkOf_rem : ∀ j ∈ Ja a, 0 ≤ (ξ₀ + (j : ℝ)) - (kOf j : ℝ) * P ∧
        (ξ₀ + (j : ℝ)) - (kOf j : ℝ) * P < P := by
      intro j hj
      have hval : ξ₀ + (j : ℝ) = ξ ((T : X → X)^[j] x) := (hξ_on_Ja j hj).symm
      have hnn : 0 ≤ (ξ₀ + (j : ℝ)) / P := div_nonneg (hval ▸ (hBξ _).1) (le_of_lt hP_pos)
      have h1 := (le_div_iff₀ hP_pos).mp (Nat.floor_le hnn)
      have h2 := (div_lt_iff₀ hP_pos).mp (Nat.lt_floor_add_one ((ξ₀ + (j : ℝ)) / P))
      constructor <;> linarith
    let JaTail : Finset ℕ := (Ja a).filter fun j => (L : ℝ) ≤ (ξ₀ + (j : ℝ)) - (kOf j : ℝ) * P
    let JaNear : Finset ℕ := (Ja a).filter fun j =>
      Int.fract ((ξ₀ + (j : ℝ)) - (kOf j : ℝ) * P) < δ ∨
      1 - δ < Int.fract ((ξ₀ + (j : ℝ)) - (kOf j : ℝ) * P)
    have hJa_cover : Ja a ⊆ JaTail ∪ JaNear := by
      intro j hj
      by_cases htail : (L : ℝ) ≤ (ξ₀ + (j : ℝ)) - (kOf j : ℝ) * P
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, htail⟩)
      · push Not at htail
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, ?_⟩)
        by_contra hmid
        push Not at hmid
        -- Then T^j x ∈ T^r K_B for r = ⌊u⌋ < L, contradicting j ∈ Miss!
        let u : ℝ := (ξ₀ + (j : ℝ)) - (kOf j : ℝ) * P
        have hu_nn : 0 ≤ u := (hkOf_rem j hj).1
        have hu_lt_L : u < (L : ℝ) := htail
        let r : ℕ := Nat.floor u
        have hr_lt : r < L := Nat.cast_lt.mp (lt_of_le_of_lt (Nat.floor_le hu_nn) hu_lt_L)
        have hfract_eq : Int.fract u = u - (r : ℝ) := by
          rw [Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hu_nn,
            by exact_mod_cast Nat.lt_floor_add_one u⟩]
          push_cast; rfl
        have hj_miss := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2
        have hj_clean := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        apply hj_miss
        refine Set.mem_iUnion.mpr ⟨⟨r, hr_lt⟩, (T ^ (-(r : ℤ))) ((T : X → X)^[j] x), ⟨?_, ?_⟩, ?_⟩
        · -- T^{-r} (T^j x) ∉ W₁^{[L]}
          intro hmem
          rw [mem_orbitThickening_iff] at hmem
          rcases hmem with ⟨w, hw, hwW₁⟩
          apply hj_clean
          rw [mem_orbitThickening_iff]
          refine ⟨w - (r : ℤ), ?_, ?_⟩
          · rw [abs_le] at hw ⊢; omega
          · rwa [sub_eq_add_neg, zpow_add, Homeomorph.mul_apply]
        · -- ξ(T^{-r} (T^j x)) ∈ [kOf j * P + δ, kOf j * P + 1 - δ]
          have hnotW₀ : (T : X → X)^[j] x ∉ orbitThickening T W₀ (2 * L) := fun h =>
            hj_clean (hthick_mono (hW₀_sub_W₀c.trans (hW₀c_sub_Wh.trans (hWh_sub_Whc.trans hWhc_sub_W₁))) (2 * L) h)
          have hξ_back := hξ_lin (2 * L) ((T : X → X)^[j] x) hnotW₀ (-(r : ℤ))
            (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; omega)
          refine Set.mem_iUnion.mpr ⟨⟨kOf j, hkOf_lt j hj⟩, ?_⟩
          rw [Set.mem_preimage, hξ_back, hξ_on_Ja j hj]
          have hEq : ξ₀ + (j : ℝ) + ((-(r : ℤ) : ℤ) : ℝ) = (kOf j : ℝ) * P + Int.fract u := by
            rw [hfract_eq]; dsimp [u]; push_cast; ring
          rw [hEq]
          exact ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
        · rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
          rfl
    -- Span of Ja a is at most (AllRun a).card - 1 because every integer between min and max of Ja a
    -- is in AllRun a!
    obtain ⟨jMin, hjMin, hjMin_le⟩ := (Ja a).exists_min_image id hNe
    obtain ⟨jMax, hjMax, hjMax_ge⟩ := (Ja a).exists_max_image id hNe
    have hspan_le : jMax - jMin + 1 ≤ (AllRun a).card := by
      have hsub : Finset.Icc jMin jMax ⊆ AllRun a := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
        have hjMax_S : jMax ∈ Sgood := (Finset.mem_filter.mp hjMax).1
        have hjMax_a : anchor jMax = a := (Finset.mem_filter.mp hjMax).2
        have hjMin_a : anchor jMin = a := (Finset.mem_filter.mp hjMin).2
        have hai : a ≤ i := le_trans (hjMin_a ▸ hanchor_le jMin) h1
        have hi_lt : i < t := lt_of_le_of_lt h2 (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hjMax_S).1).1)
        have hi_anch : anchor i = a := by
          apply le_antisymm
          · have hmem := hanchor_mem i
            have hle_jMax : anchor i ≤ jMax := le_trans (hanchor_le i) h2
            rw [← hjMax_a]
            exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hmem, hle_jMax⟩)
          · have ha_mem : a ∈ Astart := hjMin_a ▸ hanchor_mem jMin
            exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha_mem, hai⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hrun_clean jMax hjMax_S i (hjMax_a.symm ▸ hai) h2, hi_anch⟩
      have hjm : jMin ≤ jMax := hjMin_le jMax hjMax
      calc
        jMax - jMin + 1 = (Finset.Icc jMin jMax).card := by rw [Nat.card_Icc]; omega
        _ ≤ (AllRun a).card := Finset.card_le_card hsub
    have hk_range : ∀ j ∈ Ja a, kOf jMin ≤ kOf j ∧ kOf j ≤ kOf jMax := fun j hj => by
      have h1 := hjMin_le j hj
      have h2 := hjMax_ge j hj
      exact ⟨Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [show (jMin : ℝ) ≤ (j : ℝ) by exact_mod_cast h1]) (le_of_lt hP_pos)),
             Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [show (j : ℝ) ≤ (jMax : ℝ) by exact_mod_cast h2]) (le_of_lt hP_pos))⟩
    have hk_span : ((kOf jMax - kOf jMin : ℕ) : ℝ) ≤ ((AllRun a).card : ℝ) / (L : ℝ) + 1 := by
      have h1 := hkOf_rem jMin hjMin
      have h2 := hkOf_rem jMax hjMax
      have hdiffP : ((kOf jMax : ℝ) - (kOf jMin : ℝ)) * P ≤ ((jMax : ℝ) - (jMin : ℝ)) + P := by linarith
      have hle_span : (jMax : ℝ) - (jMin : ℝ) ≤ ((AllRun a).card : ℝ) := by
        have hjm : jMin ≤ jMax := hjMin_le jMax hjMax
        have : (jMax - jMin : ℕ) ≤ (AllRun a).card := by omega
        rw [← Nat.cast_sub hjm]; exact_mod_cast this
      have hk_le : kOf jMin ≤ kOf jMax := (hk_range jMax hjMax).1
      rw [Nat.cast_sub hk_le]
      have hdiv1 : (kOf jMax : ℝ) - (kOf jMin : ℝ) ≤ ((AllRun a).card : ℝ) / P + 1 := by
        rw [div_add_one hP_pos.ne']
        exact (le_div_iff₀ hP_pos).mpr (by linarith)
      have hdiv2 : ((AllRun a).card : ℝ) / P ≤ ((AllRun a).card : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL_pos (le_of_lt hP_gt_L)
      linarith
    -- Bound JaTail.card: kOf is injective on JaTail!
    have hTail_card : (JaTail.card : ℝ) ≤ ((AllRun a).card : ℝ) / (L : ℝ) + 2 := by
      have hinj : Set.InjOn kOf (JaTail : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ hEq
        have h1_Ja := (Finset.mem_filter.mp hj₁).1
        have h2_Ja := (Finset.mem_filter.mp hj₂).1
        have h1_lo : (L : ℝ) ≤ (ξ₀ + (j₁ : ℝ)) - (kOf j₁ : ℝ) * P := (Finset.mem_filter.mp hj₁).2
        have h2_lo : (L : ℝ) ≤ (ξ₀ + (j₂ : ℝ)) - (kOf j₂ : ℝ) * P := (Finset.mem_filter.mp hj₂).2
        have h1_hi : (ξ₀ + (j₁ : ℝ)) - (kOf j₁ : ℝ) * P < P := (hkOf_rem j₁ h1_Ja).2
        have h2_hi : (ξ₀ + (j₂ : ℝ)) - (kOf j₂ : ℝ) * P < P := (hkOf_rem j₂ h2_Ja).2
        rw [hEq] at h1_lo h1_hi
        have h1m : (1 : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast (show 1 < m by omega))
        have hdiff_lt : |(j₁ : ℝ) - (j₂ : ℝ)| < 1 := by
          rw [abs_lt]; constructor <;> linarith [show P = (L : ℝ) + 1 / (m : ℝ) from rfl]
        have hdiff_z : |((j₁ : ℤ) - (j₂ : ℤ) : ℝ)| < 1 := by push_cast; exact hdiff_lt
        have hz0 : (j₁ : ℤ) - (j₂ : ℤ) = 0 := by
          have := abs_lt.mp hdiff_z
          have h1' : (-1 : ℤ) < (j₁ : ℤ) - (j₂ : ℤ) := Int.cast_lt.mp (by exact_mod_cast this.1)
          have h2' : (j₁ : ℤ) - (j₂ : ℤ) < (1 : ℤ) := Int.cast_lt.mp (by exact_mod_cast this.2)
          omega
        omega
      have hmaps : Set.MapsTo kOf (JaTail : Set ℕ) (Finset.Icc (kOf jMin) (kOf jMax) : Set ℕ) :=
        fun j hj => Finset.mem_coe.mpr (Finset.mem_Icc.mpr (hk_range j (Finset.mem_filter.mp hj).1))
      have hle := Finset.card_le_card_of_injOn kOf hmaps hinj
      rw [Nat.card_Icc] at hle
      have hk_le : kOf jMin ≤ kOf jMax := (hk_range jMax hjMax).1
      have hle' : JaTail.card ≤ (kOf jMax - kOf jMin) + 1 := by omega
      have hcast : (JaTail.card : ℝ) ≤ ((kOf jMax - kOf jMin : ℕ) : ℝ) + 1 := by exact_mod_cast hle'
      linarith
    -- Bound JaNear.card: map j ↦ (kOf j / m, j - j_first(kOf j)) or fiber over Kbad = JaNear.image kOf!
    let Kbad : Finset ℕ := JaNear.image kOf
    have hKbad_card : (Kbad.card : ℝ) ≤ ((AllRun a).card : ℝ) / ((m : ℝ) * (L : ℝ)) + 3 := by
      -- Map k ∈ Kbad to bucket k / m: injective on Kbad!
      have hinj : Set.InjOn (fun k => k / m) (Kbad : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ hdiv
        dsimp only at hdiv
        by_contra hne
        rcases Finset.mem_image.mp hk₁ with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp hk₂ with ⟨j₂, hj₂, rfl⟩
        have hnear_int : ∀ j ∈ JaNear, ∃ n : ℤ, |ξ₀ - (kOf j : ℝ) / (m : ℝ) - (n : ℝ)| < δ := by
          intro j hj
          have hdisj := (Finset.mem_filter.mp hj).2
          have hu_eq : (ξ₀ + (j : ℝ)) - (kOf j : ℝ) * P =
              (ξ₀ - (kOf j : ℝ) / (m : ℝ)) + (((j : ℤ) - (kOf j : ℤ) * (L : ℤ) : ℤ) : ℝ) := by
            dsimp [P]; push_cast; ring
          rw [hu_eq, Int.fract_add_intCast] at hdisj
          let r0 := ξ₀ - (kOf j : ℝ) / (m : ℝ)
          rcases hdisj with hlo | hhi
          · refine ⟨⌊r0⌋, ?_⟩
            rw [Int.fract] at hlo
            have hnn : 0 ≤ ξ₀ - (kOf j : ℝ) / (m : ℝ) - (⌊r0⌋ : ℝ) := Int.fract_nonneg r0
            rw [abs_of_nonneg hnn]; exact hlo
          · refine ⟨⌊r0⌋ + 1, ?_⟩
            rw [Int.fract] at hhi
            have hlt1 : r0 - (⌊r0⌋ : ℝ) < 1 := Int.fract_lt_one r0
            have hneg : r0 - ((⌊r0⌋ + 1 : ℤ) : ℝ) < 0 := by push_cast; linarith
            rw [abs_of_neg hneg]; push_cast; linarith
        obtain ⟨n₁, hn₁⟩ := hnear_int j₁ hj₁
        obtain ⟨n₂, hn₂⟩ := hnear_int j₂ hj₂
        have htri : |((kOf j₂ : ℝ) - (kOf j₁ : ℝ)) / (m : ℝ) + ((n₂ : ℝ) - (n₁ : ℝ))| < 2 * δ := by
          have hEq : ((kOf j₂ : ℝ) - (kOf j₁ : ℝ)) / (m : ℝ) + ((n₂ : ℝ) - (n₁ : ℝ)) =
              (ξ₀ - (kOf j₁ : ℝ) / (m : ℝ) - (n₁ : ℝ)) - (ξ₀ - (kOf j₂ : ℝ) / (m : ℝ) - (n₂ : ℝ)) := by ring
          rw [hEq]
          exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
        have hmul_lt : |((kOf j₂ : ℝ) - (kOf j₁ : ℝ)) + (m : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ))| < 1 / 2 := by
          have h1 : |((kOf j₂ : ℝ) - (kOf j₁ : ℝ)) + (m : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ))| =
              (m : ℝ) * |((kOf j₂ : ℝ) - (kOf j₁ : ℝ)) / (m : ℝ) + ((n₂ : ℝ) - (n₁ : ℝ))| := by
            have h2 : ((kOf j₂ : ℝ) - (kOf j₁ : ℝ)) + (m : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) =
                (m : ℝ) * (((kOf j₂ : ℝ) - (kOf j₁ : ℝ)) / (m : ℝ) + ((n₂ : ℝ) - (n₁ : ℝ))) := by
              field_simp
            rw [h2, abs_mul, abs_of_pos hm_pos]
          rw [h1]
          have h2 : (m : ℝ) * (2 * δ) = 1 / 2 := by dsimp [δ]; field_simp; ring
          nlinarith
        have hzero : ((kOf j₂ : ℤ) - (kOf j₁ : ℤ)) + (m : ℤ) * (n₂ - n₁) = 0 := by
          have h1 : |(((kOf j₂ : ℤ) - (kOf j₁ : ℤ) + (m : ℤ) * (n₂ - n₁) : ℤ) : ℝ)| < (1 : ℝ) := by
            push_cast; linarith
          have h2 := abs_lt.mp h1
          have hlo : (-1 : ℤ) < (kOf j₂ : ℤ) - (kOf j₁ : ℤ) + (m : ℤ) * (n₂ - n₁) :=
            Int.cast_lt.mp (by exact_mod_cast h2.1)
          have hhi : (kOf j₂ : ℤ) - (kOf j₁ : ℤ) + (m : ℤ) * (n₂ - n₁) < (1 : ℤ) :=
            Int.cast_lt.mp (by exact_mod_cast h2.2)
          omega
        -- Same quotient k₁/m = k₂/m and m ∣ (k₂ - k₁) forces k₁ = k₂!
        have hm1 := Nat.mod_lt (kOf j₁) (by omega : 0 < m)
        have hm2 := Nat.mod_lt (kOf j₂) (by omega : 0 < m)
        have hdiff_mod : ((kOf j₂ % m : ℕ) : ℤ) - ((kOf j₁ % m : ℕ) : ℤ) = (m : ℤ) * (n₁ - n₂) := by
          have hd1 : (kOf j₁ : ℤ) = (m : ℤ) * ((kOf j₁ / m : ℕ) : ℤ) + ((kOf j₁ % m : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod (kOf j₁) m).symm
          have hd2 : (kOf j₂ : ℤ) = (m : ℤ) * ((kOf j₂ / m : ℕ) : ℤ) + ((kOf j₂ % m : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod (kOf j₂) m).symm
          have hq : kOf j₁ / m = kOf j₂ / m := hdiv
          rw [hq] at hd1
          linarith
        have hn_eq : n₁ - n₂ = 0 := by
          by_contra hnz
          have h1 : (m : ℤ) ≤ |(m : ℤ) * (n₁ - n₂)| := by
            rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr (by omega))]
            have hge1 : (1 : ℤ) ≤ |n₁ - n₂| := Int.one_le_abs hnz
            nlinarith
          rw [← hdiff_mod] at h1
          have hlt : |((kOf j₂ % m : ℕ) : ℤ) - ((kOf j₁ % m : ℕ) : ℤ)| < (m : ℤ) := by
            rw [abs_lt]; constructor <;> omega
          omega
        have hn21 : n₂ - n₁ = 0 := by omega
        rw [hn21, mul_zero, add_zero] at hzero
        exact hne (by omega)
      have hmaps : Set.MapsTo (fun k => k / m) (Kbad : Set ℕ)
          (Finset.Icc (kOf jMin / m) (kOf jMax / m) : Set ℕ) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        have hr := hk_range j (Finset.mem_filter.mp hj).1
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hr.1, Nat.div_le_div_right hr.2⟩)
      have hle := Finset.card_le_card_of_injOn _ hmaps hinj
      rw [Nat.card_Icc] at hle
      have hk_le : kOf jMin ≤ kOf jMax := (hk_range jMax hjMax).1
      have hq_le : kOf jMin / m ≤ kOf jMax / m := Nat.div_le_div_right hk_le
      have hdiv_diff : ((kOf jMax / m - kOf jMin / m : ℕ) : ℝ) ≤ ((kOf jMax - kOf jMin : ℕ) : ℝ) / (m : ℝ) + 1 := by
        have hd1 : (kOf jMax / m) * m ≤ kOf jMax := Nat.div_mul_le_self _ _
        have hd2 : kOf jMin < (kOf jMin / m) * m + m := by
          have hdm := Nat.div_add_mod (kOf jMin) m
          have hml := Nat.mod_lt (kOf jMin) (by omega : 0 < m)
          rw [mul_comm] at hdm
          omega
        have hmul : ((kOf jMax / m - kOf jMin / m : ℕ) : ℝ) * (m : ℝ) ≤ ((kOf jMax - kOf jMin : ℕ) : ℝ) + (m : ℝ) := by
          have hnat : (kOf jMax / m - kOf jMin / m) * m ≤ (kOf jMax - kOf jMin) + m := by
            have : (kOf jMax / m - kOf jMin / m) * m + (kOf jMin / m) * m = (kOf jMax / m) * m := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hq_le]
            omega
          exact_mod_cast hnat
        rw [div_add_one hm_pos.ne']
        exact (le_div_iff₀ hm_pos).mpr hmul
      have hle' : Kbad.card ≤ (kOf jMax / m - kOf jMin / m) + 1 := by omega
      have hcast : (Kbad.card : ℝ) ≤ ((kOf jMax / m - kOf jMin / m : ℕ) : ℝ) + 1 := by exact_mod_cast hle'
      have hdiv_step : ((kOf jMax - kOf jMin : ℕ) : ℝ) / (m : ℝ) ≤
          ((AllRun a).card : ℝ) / ((m : ℝ) * (L : ℝ)) + 1 / (m : ℝ) := by
        have := div_le_div_of_nonneg_right hk_span (le_of_lt hm_pos)
        rw [add_div, div_div, mul_comm (L : ℝ) (m : ℝ)] at this
        exact this
      have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast (show 1 ≤ m by omega)
      linarith
    -- Each fibre of kOf in JaNear has cardinality at most L + 1.
    have hfiber_le : ∀ k ∈ Kbad, (JaNear.filter fun j => kOf j = k).card ≤ L + 1 := by
      intro k _
      rcases (JaNear.filter fun j => kOf j = k).eq_empty_or_nonempty with hE | hFne
      · rw [hE, Finset.card_empty]; omega
      obtain ⟨j₀, hj₀, hj₀_min⟩ := (JaNear.filter fun j => kOf j = k).exists_min_image id hFne
      have hsub : JaNear.filter (fun j => kOf j = k) ⊆ Finset.Icc j₀ (j₀ + L) := by
        intro j hj
        have hj_ge : j₀ ≤ j := hj₀_min j hj
        have hj₀_Ja := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀).1).1
        have hj_Ja := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
        have hk₀ : kOf j₀ = k := (Finset.mem_filter.mp hj₀).2
        have hk₁ : kOf j = k := (Finset.mem_filter.mp hj).2
        have hr₀ := hkOf_rem j₀ hj₀_Ja
        have hr₁ := hkOf_rem j hj_Ja
        rw [hk₀] at hr₀; rw [hk₁] at hr₁
        have hdiff_lt : (j : ℝ) - (j₀ : ℝ) < (L : ℝ) + 1 := by
          have h1m : 1 / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast (show 1 < m by omega))
          linarith [show P = (L : ℝ) + 1 / (m : ℝ) from rfl]
        have hlt : j < j₀ + L + 1 := by
          have : (j : ℝ) < ((j₀ + L + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact Nat.cast_lt.mp this
        exact Finset.mem_Icc.mpr ⟨hj_ge, by omega⟩
      calc
        (JaNear.filter fun j => kOf j = k).card ≤ (Finset.Icc j₀ (j₀ + L)).card := Finset.card_le_card hsub
        _ = L + 1 := by rw [Nat.card_Icc]; omega
    have hNear_card : (JaNear.card : ℝ) ≤ (2 / (m : ℝ)) * ((AllRun a).card : ℝ) + 3 * (L : ℝ) + 3 := by
      have hcard_eq : JaNear.card = ∑ k ∈ Kbad, (JaNear.filter fun j => kOf j = k).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := kOf) (t := Kbad) (fun j hj => Finset.mem_image_of_mem kOf hj)]
      have hle1 : JaNear.card ≤ Kbad.card * (L + 1) := by
        rw [hcard_eq]
        calc
          ∑ k ∈ Kbad, (JaNear.filter fun j => kOf j = k).card ≤ ∑ _k ∈ Kbad, (L + 1) :=
            Finset.sum_le_sum hfiber_le
          _ = Kbad.card * (L + 1) := by simp
      have hle2 : (JaNear.card : ℝ) ≤ (Kbad.card : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast hle1
      have hL1_div : ((L : ℝ) + 1) / ((m : ℝ) * (L : ℝ)) ≤ 2 / (m : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hm_pos hL_pos) hm_pos]
        nlinarith [show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast (show 1 ≤ L by omega)]
      have hmul : (((AllRun a).card : ℝ) / ((m : ℝ) * (L : ℝ)) + 3) * ((L : ℝ) + 1) ≤
          (2 / (m : ℝ)) * ((AllRun a).card : ℝ) + 3 * (L : ℝ) + 3 := by
        have hstep1 : (((AllRun a).card : ℝ) / ((m : ℝ) * (L : ℝ))) * ((L : ℝ) + 1) =
            ((AllRun a).card : ℝ) * (((L : ℝ) + 1) / ((m : ℝ) * (L : ℝ))) := by ring
        have hstep2 : ((AllRun a).card : ℝ) * (((L : ℝ) + 1) / ((m : ℝ) * (L : ℝ))) ≤
            ((AllRun a).card : ℝ) * (2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hL1_div (Nat.cast_nonneg _)
        linarith
      exact hle2.trans ((mul_le_mul_of_nonneg_right hKbad_card (by positivity)).trans hmul)
    have hJa_le : (Ja a).card ≤ JaTail.card + JaNear.card :=
      (Finset.card_le_card hJa_cover).trans (Finset.card_union_le _ _)
    have hcast : ((Ja a).card : ℝ) ≤ (JaTail.card : ℝ) + (JaNear.card : ℝ) := by exact_mod_cast hJa_le
    linarith
  -- Sum over a ∈ Astart!
  have hSgood_eq : Sgood.card = ∑ a ∈ Astart, (Ja a).card :=
    Finset.card_eq_sum_card_fiberwise (f := anchor) (t := Astart) (fun j _ => hanchor_mem j)
  have hAllRun_sum : ∑ a ∈ Astart, (AllRun a).card ≤ t := by
    have hdisj : Set.PairwiseDisjoint (Astart : Set ℕ) AllRun := by
      intro a₁ _ a₂ _ hne
      change Disjoint (AllRun a₁) (AllRun a₂)
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [← Finset.card_biUnion hdisj]
    have hsub : Astart.biUnion AllRun ⊆ Finset.range t := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨a, _, hja⟩
      exact (Finset.mem_filter.mp hja).1
    exact (Finset.card_le_card hsub).trans (by simp)
  have hSgood_real : (Sgood.card : ℝ) ≤
      (1 / (L : ℝ) + 2 / (m : ℝ)) * (t : ℝ) + (3 * (L : ℝ) + 5) * (Astart.card : ℝ) := by
    have h1 : (Sgood.card : ℝ) = ∑ a ∈ Astart, ((Ja a).card : ℝ) := by
      rw [hSgood_eq, Nat.cast_sum]
    have h2 : ∑ a ∈ Astart, ((Ja a).card : ℝ) ≤
        ∑ a ∈ Astart, (((AllRun a).card : ℝ) / (L : ℝ) + 2 +
          (2 / (m : ℝ)) * ((AllRun a).card : ℝ) + 3 * (L : ℝ) + 3) :=
      Finset.sum_le_sum hJa_bound
    have h3 : ∑ a ∈ Astart, (((AllRun a).card : ℝ) / (L : ℝ) + 2 +
          (2 / (m : ℝ)) * ((AllRun a).card : ℝ) + 3 * (L : ℝ) + 3) =
        (1 / (L : ℝ) + 2 / (m : ℝ)) * (∑ a ∈ Astart, ((AllRun a).card : ℝ)) +
          (3 * (L : ℝ) + 5) * (Astart.card : ℝ) := by
      have hlin : ∀ a : ℕ, ((AllRun a).card : ℝ) / (L : ℝ) + 2 +
          (2 / (m : ℝ)) * ((AllRun a).card : ℝ) + 3 * (L : ℝ) + 3 =
          (1 / (L : ℝ) + 2 / (m : ℝ)) * ((AllRun a).card : ℝ) + (3 * (L : ℝ) + 5) := fun _ => by ring
      simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum_cast : ∑ a ∈ Astart, ((AllRun a).card : ℝ) ≤ (t : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hAllRun_sum
    have hcoeff_nn : (0 : ℝ) ≤ 1 / (L : ℝ) + 2 / (m : ℝ) :=
      add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    have h4 : (1 / (L : ℝ) + 2 / (m : ℝ)) * (∑ a ∈ Astart, ((AllRun a).card : ℝ)) ≤
        (1 / (L : ℝ) + 2 / (m : ℝ)) * (t : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_cast hcoeff_nn
    linarith only [h1, h2, h3, h4]
  have hSbad_real : (Sbad.card : ℝ) ≤ (4 * (L : ℝ) + 1) * (Shit.card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hSbad_le
    push_cast at h
    exact h
  have hAstart_real : (Astart.card : ℝ) ≤ (Shit.card : ℝ) + 1 := by
    have h := Nat.cast_le (α := ℝ).mpr hAstart_card
    push_cast at h
    exact h
  have hMiss_real : (Miss.card : ℝ) = (Sbad.card : ℝ) + (Sgood.card : ℝ) := by
    rw [hMiss_split, Nat.cast_add]
  have h7L6 : ((7 * L + 6 : ℕ) : ℝ) = (4 * (L : ℝ) + 1) + (3 * (L : ℝ) + 5) := by push_cast; ring
  have hcomb : (4 * (L : ℝ) + 1) * (Shit.card : ℝ) + (3 * (L : ℝ) + 5) * (Astart.card : ℝ) ≤
      ((7 * L + 6 : ℕ) : ℝ) * (((t : ℝ) + 4 * (L : ℝ)) / (N : ℝ) + 2) := by
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h1 : (4 * (L : ℝ) + 1) * (Shit.card : ℝ) + (3 * (L : ℝ) + 5) * (Astart.card : ℝ) ≤
        ((7 * L + 6 : ℕ) : ℝ) * ((Shit.card : ℝ) + 1) := by
      have ha : (3 * (L : ℝ) + 5) * (Astart.card : ℝ) ≤ (3 * (L : ℝ) + 5) * ((Shit.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hAstart_real (by linarith only [hLnn])
      have hb : (4 * (L : ℝ) + 1) * (Shit.card : ℝ) ≤ (4 * (L : ℝ) + 1) * ((Shit.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only []) (by linarith only [hLnn])
      rw [h7L6, add_mul]; linarith only [ha, hb]
    have h2 : (Shit.card : ℝ) + 1 ≤ ((t : ℝ) + 4 * (L : ℝ)) / (N : ℝ) + 2 := by
      linarith only [hShit_card]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hexpand : ((7 * L + 6 : ℕ) : ℝ) * (((t : ℝ) + 4 * (L : ℝ)) / (N : ℝ) + 2) =
      (((7 * L + 6 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ) + C₁ := by
    dsimp only [C₁]; ring
  have hfinal : (Miss.card : ℝ) ≤
      (1 / (L : ℝ) + 2 / (m : ℝ) + ((7 * L + 6 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ) + C₁ := by
    have hdistrib : (1 / (L : ℝ) + 2 / (m : ℝ) + ((7 * L + 6 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ) =
        (1 / (L : ℝ) + 2 / (m : ℝ)) * (t : ℝ) + (((7 * L + 6 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ) := by ring
    linarith only [hMiss_real, hSbad_real, hSgood_real, hcomb, hexpand, hdistrib]
  exact hfinal

/-- **Lemma 6.1 (polytope approximation from mean dimension and marker property):**
Suppose `(X, T)` has the marker property and `mdim T < s` (`s > 0`). Given `D : ℕ`, continuous
`A₀ : X → Fin D → unitInterval`, and `ε > 0`, there exist continuous `A : X → Fin D → unitInterval`
and `C₀ ≥ 0` such that `|A x i - A₀ x i| < ε` everywhere and, for every `t ≥ 1`, the length-`t`
orbit-word image `A^{[0, t-1]}(X)` is contained in a finite union of polytopes of dimension at
most `s * t + C₀`. Proved directly from `exists_tower_small_remainder` and
`exists_dynAdmissible_cover_of_mdim_lt` with no external hypotheses. -/
theorem exists_polytope_approx_of_mdim_lt {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T)
    {s : ℝ} (hs : mdim (T : X → X) < ENNReal.ofReal s) (hs0 : 0 < s)
    {D : ℕ} (A₀ : X → Fin D → unitInterval) (hA₀ : Continuous A₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : X → Fin D → unitInterval) (C₀ : ℝ),
      Continuous A ∧ 0 ≤ C₀ ∧
      (∀ (x : X) (i : Fin D), |(A x i : ℝ) - (A₀ x i : ℝ)| < ε) ∧
      (∀ t : ℕ, 1 ≤ t → ∃ m : ℕ, (m : ℝ) ≤ s * (t : ℝ) + C₀ ∧
        InFiniteUnionPolytopes m
          (Set.range fun x : X => fun p : Fin t × Fin D =>
            (A ((T : X → X)^[p.1.val] x) p.2 : ℝ))) := by
  classical
  -- Handle D = 0 trivially.
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨A₀, 0, hA₀, le_rfl, fun _ i => Fin.elim0 i, fun t _ => ⟨0, by positivity, ?_⟩⟩
    have hEq : (Set.range fun x : X => fun p : Fin t × Fin 0 => (A₀ ((T : X → X)^[p.1.val] x) p.2 : ℝ)) =
        {fun p => Fin.elim0 p.2} := by
      ext f; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun _ => funext fun p => Fin.elim0 p.2, fun h => ⟨Classical.arbitrary X, funext fun p => Fin.elim0 p.2⟩⟩
    rw [hEq]
    refine ⟨{{fun p => Fin.elim0 p.2}}, ?_,
      fun f hf => Set.mem_iUnion₂.mpr ⟨_, Finset.mem_singleton_self _, hf⟩⟩
    intro P hP; rw [Finset.mem_singleton.mp hP]
    exact ⟨{fun p => Fin.elim0 p.2}, by simp [convexHull_singleton], by simp⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Choose s₁ ∈ (mdim T, s) and uniform continuity modulus η₀ for A₀ at ε / 2.
  have hmdim_ne_top : mdim (T : X → X) ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hs le_top)
  have hk_lt_s : (mdim (T : X → X)).toReal < s := by
    have := (ENNReal.toReal_lt_toReal hmdim_ne_top ENNReal.ofReal_ne_top).mpr hs
    rwa [ENNReal.toReal_ofReal (le_of_lt hs0)] at this
  let s₁ : ℝ := ((mdim (T : X → X)).toReal + s) / 2
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith [ENNReal.toReal_nonneg (a := mdim (T : X → X))]
  have hs₁_lt_s : s₁ < s := by dsimp [s₁]; linarith
  have hmdim_lt_s₁ : mdim (T : X → X) < ENNReal.ofReal s₁ := by
    rw [← ENNReal.ofReal_toReal hmdim_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hs₁_pos).mpr (by dsimp [s₁]; linarith)
  have hA₀_uc : UniformContinuous A₀ := CompactSpace.uniformContinuous_of_continuous hA₀
  obtain ⟨η₀, hη₀_pos, hη₀_mod⟩ := Metric.uniformContinuous_iff.mp hA₀_uc (ε / 2) (half_pos hε)
  -- Step 2: Choose L, m, N so that U is (L, η₀)-admissible with coverOrd U < s₁ * L and D * α < s - s₁.
  obtain ⟨n₀, _, hn₀⟩ := exists_dynAdmissible_cover_of_mdim_lt T.continuous hs₁_pos hmdim_lt_s₁ hη₀_pos
  let gap : ℝ := (s - s₁) / (D : ℝ)
  have hgap_pos : 0 < gap := div_pos (sub_pos.mpr hs₁_lt_s) hD_pos
  let L : ℕ := max (max 2 n₀) (Nat.ceil (3 / gap) + 1)
  have hL2 : 2 ≤ L := le_trans (le_max_left 2 n₀) (le_max_left _ _)
  have hLn₀ : n₀ ≤ L := le_trans (le_max_right 2 n₀) (le_max_left _ _)
  let m : ℕ := max 2 (Nat.ceil (6 / gap) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  let N : ℕ := max 1 (Nat.ceil (3 * ((7 * L + 6 : ℕ) : ℝ) / gap) + 1)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hα_lt : (1 : ℝ) / (L : ℝ) + (2 : ℝ) / (m : ℝ) + ((7 * L + 6 : ℕ) : ℝ) / (N : ℝ) < gap := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 1 / (L : ℝ) < gap / 3 := by
      have hge : 3 / gap < (L : ℝ) := by
        have hle : Nat.ceil (3 / gap) + 1 ≤ L := le_max_right _ _
        have hle' : (Nat.ceil (3 / gap) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hle
        linarith [Nat.le_ceil (3 / gap)]
      have hmul : 3 < (L : ℝ) * gap := (div_lt_iff₀ hgap_pos).mp hge
      exact (div_lt_iff₀ hL_pos).mpr (by linarith)
    have h2 : 2 / (m : ℝ) < gap / 3 := by
      have hge : 6 / gap < (m : ℝ) := by
        have hle : Nat.ceil (6 / gap) + 1 ≤ m := le_max_right _ _
        have hle' : (Nat.ceil (6 / gap) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hle
        linarith [Nat.le_ceil (6 / gap)]
      have hmul : 6 < (m : ℝ) * gap := (div_lt_iff₀ hgap_pos).mp hge
      exact (div_lt_iff₀ hm_pos).mpr (by linarith)
    have h3 : ((7 * L + 6 : ℕ) : ℝ) / (N : ℝ) < gap / 3 := by
      have hge : 3 * ((7 * L + 6 : ℕ) : ℝ) / gap < (N : ℝ) := by
        have hle : Nat.ceil (3 * ((7 * L + 6 : ℕ) : ℝ) / gap) + 1 ≤ N := le_max_right _ _
        have hle' : (Nat.ceil (3 * ((7 * L + 6 : ℕ) : ℝ) / gap) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle
        linarith [Nat.le_ceil (3 * ((7 * L + 6 : ℕ) : ℝ) / gap)]
      have hmul : 3 * ((7 * L + 6 : ℕ) : ℝ) < (N : ℝ) * gap := (div_lt_iff₀ hgap_pos).mp hge
      exact (div_lt_iff₀ hN_pos).mpr (by linarith)
    linarith
  obtain ⟨U, hUcov, hUadm, hUord⟩ := hn₀ L hLn₀
  let v : ℕ := coverOrd U
  have hv_lt : (v : ℝ) < s₁ * (L : ℝ) := hUord
  -- Step 3: Build simplicial nerve map Φ : X → (Fin L × Fin D → ℝ) from U.
  let Une : Finset (Set X) := U.filter fun u => u.Nonempty
  have hUne_cov : IsFiniteOpenCover Une := by
    refine ⟨fun u hu => hUcov.1 u (Finset.mem_filter.mp hu).1, ?_⟩
    ext x; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨u, huU, hxu⟩ := hUcov.exists_mem x
    exact ⟨u, Finset.mem_filter.mpr ⟨huU, ⟨x, hxu⟩⟩, hxu⟩
  have hUne_ord : coverOrd Une ≤ v := by
    rw [coverOrd_le_iff]
    intro x
    calc
      Set.ncard {u : Set X | u ∈ Une ∧ x ∈ u} ≤ Set.ncard {u : Set X | u ∈ U ∧ x ∈ u} :=
        Set.ncard_le_ncard (fun u hu => ⟨(Finset.mem_filter.mp hu.1).1, hu.2⟩)
          (U.finite_toSet.subset fun u hu => hu.1)
      _ ≤ v + 1 := pointMult_le_coverOrd_add_one U x
  -- Partition of unity pU subordinate to Une using infDist from complement.
  let wU (u : Set X) : X → ℝ := if uᶜ.Nonempty then fun x => Metric.infDist x uᶜ else fun _ => 1
  have hwU_cont : ∀ u : Set X, Continuous (wU u) := fun u => by
    dsimp [wU]; split_ifs; exact Metric.continuous_infDist_pt uᶜ; exact continuous_const
  have hwU_nn : ∀ u x, 0 ≤ wU u x := fun u x => by
    dsimp [wU]; split_ifs; exact Metric.infDist_nonneg; exact zero_le_one
  have hwU_pos : ∀ {u : Set X}, IsOpen u → ∀ x, 0 < wU u x ↔ x ∈ u := fun hu x => by
    dsimp [wU]; split_ifs with hne
    · rw [← hu.isClosed_compl.notMem_iff_infDist_pos hne, Set.mem_compl_iff, not_not]
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne; simp [hne]
  let sumW : X → ℝ := fun x => ∑ u ∈ Une, wU u x
  have hsumW_cont : Continuous sumW := by
    dsimp [sumW]; exact continuous_finset_sum' Une wU fun u _ => hwU_cont u
  have hsumW_pos : ∀ x : X, 0 < sumW x := fun x => by
    obtain ⟨u, hu, hxu⟩ := hUne_cov.exists_mem x
    exact Finset.sum_pos' (fun s _ => hwU_nn s x) ⟨u, hu, (hwU_pos (hUne_cov.1 u hu) x).mpr hxu⟩
  let pU (u : Set X) (x : X) : ℝ := wU u x / sumW x
  have hpU_cont : ∀ u : Set X, Continuous (pU u) := fun u =>
    (hwU_cont u).div hsumW_cont fun x => (hsumW_pos x).ne'
  have hpU_nn : ∀ u x, 0 ≤ pU u x := fun u x => div_nonneg (hwU_nn u x) (le_of_lt (hsumW_pos x))
  have hpU_sum : ∀ x, ∑ u ∈ Une, pU u x = 1 := fun x => by
    dsimp [pU]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ (hsumW_pos x).ne'
  have hpU_supp : ∀ u ∈ Une, ∀ x, 0 < pU u x → x ∈ u := fun u hu x hpos =>
    (hwU_pos (hUne_cov.1 u hu) x).mp ((div_pos_iff_of_pos_right (hsumW_pos x)).mp hpos)
  let repU (u : Set X) : X := if h : u.Nonempty then h.choose else Classical.arbitrary X
  have hrepU_mem : ∀ u ∈ Une, repU u ∈ u := fun u hu => by
    have hne := (Finset.mem_filter.mp hu).2
    dsimp only [repU]; rw [dif_pos hne]; exact hne.choose_spec
  let vertU (u : Set X) : Fin L × Fin D → ℝ := fun p => (A₀ ((T : X → X)^[p.1.val] (repU u)) p.2 : ℝ)
  let Φ : X → (Fin L × Fin D → ℝ) := fun x p => ∑ u ∈ Une, pU u x * vertU u p
  have hΦ_cont : Continuous Φ := continuous_pi fun p =>
    continuous_finset_sum' Une (fun u x => pU u x * vertU u p) fun u _ => (hpU_cont u).mul continuous_const
  have hΦ_Icc : ∀ x p, Φ x p ∈ Set.Icc (0 : ℝ) 1 := fun x p => by
    constructor
    · exact Finset.sum_nonneg fun u _ => mul_nonneg (hpU_nn u x) (A₀ _ _).2.1
    · calc
        ∑ u ∈ Une, pU u x * vertU u p ≤ ∑ u ∈ Une, pU u x * 1 :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (A₀ _ _).2.2 (hpU_nn u x)
        _ = 1 := by simp [hpU_sum x]
  have hΦ_near : ∀ (x : X) (r : Fin L) (i : Fin D),
      |Φ x (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ)| < ε / 2 := by
    intro x r i
    have hEq : Φ x (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ) =
        ∑ u ∈ Une, pU u x * (vertU u (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ)) := by
      dsimp only [Φ]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpU_sum x, one_mul]
    rw [hEq]
    have hterm : ∀ u ∈ Une, pU u x * |vertU u (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ)| ≤
        pU u x * (ε / 2) := by
      intro u hu
      by_cases hp : 0 < pU u x
      · have hxu : x ∈ u := hpU_supp u hu x hp
        have hru : repU u ∈ u := hrepU_mem u hu
        have hbd : Bornology.IsBounded ((T : X → X)^[r.val] '' u) :=
          isCompact_univ.isBounded.subset (Set.subset_univ _)
        have hdist_x : dist ((T : X → X)^[r.val] (repU u)) ((T : X → X)^[r.val] x) < η₀ :=
          lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd ⟨repU u, hru, rfl⟩ ⟨x, hxu, rfl⟩)
            (hUadm u (Finset.mem_filter.mp hu).1 r.val r.isLt)
        have hA_dist := hη₀_mod hdist_x
        have hi_dist : |vertU u (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ)| < ε / 2 := by
          have h1 := dist_le_pi_dist (A₀ ((T : X → X)^[r.val] (repU u))) (A₀ ((T : X → X)^[r.val] x)) i
          exact lt_of_le_of_lt (by simpa [vertU, Subtype.dist_eq, Real.dist_eq] using h1) hA_dist
        exact mul_le_mul_of_nonneg_left (le_of_lt hi_dist) (hpU_nn u x)
      · have hp0 : pU u x = 0 := le_antisymm (le_of_not_gt hp) (hpU_nn u x)
        rw [hp0, zero_mul, zero_mul]
    have hstrict : ∃ u ∈ Une, pU u x * |vertU u (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ)| <
        pU u x * (ε / 2) := by
      obtain ⟨u, hu, hxu⟩ := hUne_cov.exists_mem x
      have hp : 0 < pU u x := div_pos ((hwU_pos (hUne_cov.1 u hu) x).mpr hxu) (hsumW_pos x)
      have hru : repU u ∈ u := hrepU_mem u hu
      have hbd : Bornology.IsBounded ((T : X → X)^[r.val] '' u) :=
        isCompact_univ.isBounded.subset (Set.subset_univ _)
      have hdist_x : dist ((T : X → X)^[r.val] (repU u)) ((T : X → X)^[r.val] x) < η₀ :=
        lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd ⟨repU u, hru, rfl⟩ ⟨x, hxu, rfl⟩)
          (hUadm u (Finset.mem_filter.mp hu).1 r.val r.isLt)
      have hA_dist := hη₀_mod hdist_x
      have hi_dist : |vertU u (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ)| < ε / 2 := by
        have h1 := dist_le_pi_dist (A₀ ((T : X → X)^[r.val] (repU u))) (A₀ ((T : X → X)^[r.val] x)) i
        exact lt_of_le_of_lt (by simpa [vertU, Subtype.dist_eq, Real.dist_eq] using h1) hA_dist
      exact ⟨u, hu, mul_lt_mul_of_pos_left hi_dist hp⟩
    calc
      |∑ u ∈ Une, pU u x * (vertU u (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ))|
          ≤ ∑ u ∈ Une, |pU u x * (vertU u (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ Une, pU u x * |vertU u (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ)| := by
            refine Finset.sum_congr rfl fun u _ => ?_; rw [abs_mul, abs_of_nonneg (hpU_nn u x)]
      _ < ∑ u ∈ Une, pU u x * (ε / 2) := Finset.sum_lt_sum hterm hstrict
      _ = ε / 2 := by rw [← Finset.sum_mul, hpU_sum x, one_mul]
  -- Φ(X) lies in a finite union of simplices of dimension ≤ v.
  have hΦ_poly : InFiniteUnionPolytopes v (Set.range Φ) := by
    let GoodSub : Finset (Finset (Set X)) := Une.powerset.filter fun S => S.card ≤ v + 1
    refine ⟨GoodSub.image fun S => convexHull ℝ ((S.image vertU : Finset _) : Set _), ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_image.mp hP with ⟨S, hS, rfl⟩
      have hcard : (S.image vertU).card ≤ v + 1 :=
        Finset.card_image_le.trans (Finset.mem_filter.mp hS).2
      exact isPolytopeOfDimLE_convexHull_finset (S.image vertU) hcard
    · rintro _ ⟨x, rfl⟩
      let Sx : Finset (Set X) := Une.filter fun u => 0 < pU u x
      have hSx_card : Sx.card ≤ v + 1 := by
        have hsub : Sx ⊆ Une.filter fun u => x ∈ u := fun u hu => by
          rcases Finset.mem_filter.mp hu with ⟨huU, hpos⟩
          exact Finset.mem_filter.mpr ⟨huU, hpU_supp u huU x hpos⟩
        calc
          Sx.card ≤ (Une.filter fun u => x ∈ u).card := Finset.card_le_card hsub
          _ = Set.ncard {u : Set X | u ∈ Une ∧ x ∈ u} := (pointMult_eq_filter_card Une x).symm
          _ ≤ coverOrd Une + 1 := pointMult_le_coverOrd_add_one Une x
          _ ≤ v + 1 := Nat.add_le_add_right hUne_ord 1
      have hSx_mem : Sx ∈ GoodSub := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hSx_card⟩
      refine Set.mem_iUnion₂.mpr ⟨convexHull ℝ ((Sx.image vertU : Finset _) : Set _),
        Finset.mem_image_of_mem _ hSx_mem, ?_⟩
      have hΦ_eq : Φ x = Sx.centerMass (fun u => pU u x) vertU := by
        have hsum1 : ∑ u ∈ Sx, pU u x = 1 := by
          rw [← hpU_sum x]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
          have hle : ¬ 0 < pU u x := fun hp => hnot (Finset.mem_filter.mpr ⟨hu, hp⟩)
          exact le_antisymm (le_of_not_gt hle) (hpU_nn u x)
        rw [Sx.centerMass_eq_of_sum_1 vertU hsum1]
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Φ]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
        have hle : ¬ 0 < pU u x := fun hp => hnot (Finset.mem_filter.mpr ⟨hu, hp⟩)
        have hp0 : pU u x = 0 := le_antisymm (le_of_not_gt hle) (hpU_nn u x)
        rw [hp0, zero_mul]
      rw [hΦ_eq]
      refine Finset.centerMass_mem_convexHull _ (fun u _ => hpU_nn u x) ?_ (fun u hu => ?_)
      · have hsum1 : ∑ u ∈ Sx, pU u x = 1 := by
          rw [← hpU_sum x]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
          have hle : ¬ 0 < pU u x := fun hp => hnot (Finset.mem_filter.mpr ⟨hu, hp⟩)
          exact le_antisymm (le_of_not_gt hle) (hpU_nn u x)
        linarith
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem vertU hu)
  -- Step 4: Build the uniform tower K_B ⊂ B₀ ⊂ closure B₀ ⊂ B and blend A with a bump φB.
  obtain ⟨K_B, B₀, B, C₁, hKB_cl, hB₀_o, hB_o, hKB_sub_B₀, hclB₀_sub_B, hB_tower, hC₁_nn, hrem_bound⟩ :=
    exists_tower_small_remainder T hmark hL2 hm2 hN1
  obtain ⟨φB, hφB_compl, hφB_KB, hφB_range⟩ :=
    exists_continuous_zero_one_of_isClosed hB₀_o.isClosed_compl hKB_cl
      (Set.disjoint_left.mpr fun x hx1 hx2 => hx1 (hKB_sub_B₀ hx2))
  -- Define A on ⋃_{r < L} T^r B and equal to A₀ outside ⋃_{r < L} T^r (closure B₀).
  have hB_disj : ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
      Disjoint ((T : X → X)^[r₁.val] '' B) ((T : X → X)^[r₂.val] '' B) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hshift : (T : X → X)^[r₂.val - r₁.val] x₂ = x₁ := by
        apply (T ^ (r₁.val : ℤ)).injective
        rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
        have hexp : (r₁.val : ℤ) + ((r₂.val - r₁.val : ℕ) : ℤ) = (r₂.val : ℤ) := by omega
        rw [hexp, zpow_apply_iterate, zpow_apply_iterate]; exact hEq
      exact Set.disjoint_left.mp (hB_tower (r₂.val - r₁.val) (by omega) (by omega)) hx₁ ⟨x₂, hx₂, hshift⟩
    · have hshift : (T : X → X)^[r₁.val - r₂.val] x₁ = x₂ := by
        apply (T ^ (r₂.val : ℤ)).injective
        rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
        have hexp : (r₂.val : ℤ) + ((r₁.val - r₂.val : ℕ) : ℤ) = (r₁.val : ℤ) := by omega
        rw [hexp, zpow_apply_iterate, zpow_apply_iterate]; exact hEq.symm
      exact Set.disjoint_left.mp (hB_tower (r₁.val - r₂.val) (by omega) (by omega)) hx₂ ⟨x₁, hx₁, hshift⟩
  let A_raw : X → Fin D → ℝ := fun y i =>
    if h : ∃ r : Fin L, y ∈ (T : X → X)^[r.val] '' B then
      let r := Classical.choose h
      let x := (T ^ (-(r.val : ℤ))) y
      (φB x : ℝ) * Φ x (r, i) + (1 - (φB x : ℝ)) * (A₀ y i : ℝ)
    else (A₀ y i : ℝ)
  have hA_on_tower : ∀ (r : Fin L) (x : X), x ∈ B → ∀ i : Fin D,
      A_raw ((T : X → X)^[r.val] x) i =
        (φB x : ℝ) * Φ x (r, i) + (1 - (φB x : ℝ)) * (A₀ ((T : X → X)^[r.val] x) i : ℝ) := by
    intro r x hxB i
    have hex : ∃ r' : Fin L, (T : X → X)^[r.val] x ∈ (T : X → X)^[r'.val] '' B := ⟨r, x, hxB, rfl⟩
    dsimp only [A_raw]
    rw [dif_pos hex]
    have hr_eq : Classical.choose hex = r := by
      by_contra hne
      exact Set.disjoint_left.mp (hB_disj (Classical.choose hex) r hne) (Classical.choose_spec hex) ⟨x, hxB, rfl⟩
    rw [hr_eq]
    have hx_back : (T ^ (-(r.val : ℤ))) ((T : X → X)^[r.val] x) = x := by
      rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
    rw [hx_back]
  have hA_on_KB : ∀ (r : Fin L) (x : X), x ∈ K_B → ∀ i : Fin D,
      A_raw ((T : X → X)^[r.val] x) i = Φ x (r, i) := by
    intro r x hxK i
    rw [hA_on_tower r x (hclB₀_sub_B (subset_closure (hKB_sub_B₀ hxK))) i]
    have h1 : φB x = 1 := hφB_KB hxK
    rw [h1]; ring
  have hA_outside : ∀ y : X, y ∉ ⋃ r : Fin L, (T : X → X)^[r.val] '' closure B₀ → ∀ i : Fin D,
      A_raw y i = (A₀ y i : ℝ) := by
    intro y hy i
    dsimp only [A_raw]
    split_ifs with hex
    · let r := Classical.choose hex
      let x := (T ^ (-(r.val : ℤ))) y
      have hx_not : x ∉ B₀ := by
        intro hxB₀
        apply hy
        refine Set.mem_iUnion.mpr ⟨r, x, subset_closure hxB₀, ?_⟩
        dsimp only [x]; rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
      have h0 : φB x = 0 := hφB_compl hx_not
      change (φB x : ℝ) * Φ x (r, i) + (1 - (φB x : ℝ)) * (A₀ y i : ℝ) = (A₀ y i : ℝ)
      rw [h0]; ring
    · rfl
  have hA_Icc : ∀ y i, A_raw y i ∈ Set.Icc (0 : ℝ) 1 := by
    intro y i
    dsimp only [A_raw]
    split_ifs with hex
    · let r := Classical.choose hex
      let x := (T ^ (-(r.val : ℤ))) y
      have hφ : (φB x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := hφB_range x
      have hΦ := hΦ_Icc x (r, i)
      have hA := (A₀ y i).2
      change (φB x : ℝ) * Φ x (r, i) + (1 - (φB x : ℝ)) * (A₀ y i : ℝ) ∈ Set.Icc (0 : ℝ) 1
      exact ⟨by nlinarith [hφ.1, hφ.2, hΦ.1, hΦ.2, hA.1, hA.2],
             by nlinarith [hφ.1, hφ.2, hΦ.1, hΦ.2, hA.1, hA.2]⟩
    · exact (A₀ y i).2
  have hA_cont_raw : Continuous A_raw := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : ∃ r : Fin L, y₀ ∈ (T : X → X)^[r.val] '' B
    · rcases hy₀ with ⟨r, x₀, hx₀B, rfl⟩
      have hopen : IsOpen ((T : X → X)^[r.val] '' B) := by
        have hEq : (T : X → X)^[r.val] '' B = ((T ^ (r.val : ℤ) : X ≃ₜ X) : X → X) '' B := by
          ext z; simp only [Set.mem_image, zpow_apply_iterate]
        rw [hEq]; exact (T ^ (r.val : ℤ)).isOpenMap B hB_o
      let g_loc : X → Fin D → ℝ := fun y i =>
        let x := (T ^ (-(r.val : ℤ))) y
        (φB x : ℝ) * Φ x (r, i) + (1 - (φB x : ℝ)) * (A₀ y i : ℝ)
      have hg_cont : Continuous g_loc := continuous_pi fun i => by
        have hback : Continuous (fun y : X => (T ^ (-(r.val : ℤ))) y) := (T ^ (-(r.val : ℤ))).continuous
        exact ((φB.continuous.comp hback).mul ((continuous_apply (r, i)).comp (hΦ_cont.comp hback))).add
          ((continuous_const.sub (φB.continuous.comp hback)).mul
            (continuous_subtype_val.comp ((continuous_apply i).comp hA₀)))
      refine hg_cont.continuousAt.congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨x₀, hx₀B, rfl⟩) ?_)
      rintro _ ⟨x, hxB, rfl⟩
      funext i
      rw [hA_on_tower r x hxB i]
      dsimp only [g_loc]
      have hx_back : (T ^ (-(r.val : ℤ))) ((T : X → X)^[r.val] x) = x := by
        rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
      rw [hx_back]
    · have hnot_cl : y₀ ∉ ⋃ r : Fin L, (T : X → X)^[r.val] '' closure B₀ := by
        intro hmem
        rcases Set.mem_iUnion.mp hmem with ⟨r, x, hxcl, rfl⟩
        exact hy₀ ⟨r, x, hclB₀_sub_B hxcl, rfl⟩
      have hopen : IsOpen (⋃ r : Fin L, (T : X → X)^[r.val] '' closure B₀)ᶜ := by
        refine (isClosed_iUnion_of_finite fun r => ?_).isOpen_compl
        have hEq : (T : X → X)^[r.val] '' closure B₀ = ((T ^ (r.val : ℤ) : X ≃ₜ X) : X → X) '' closure B₀ := by
          ext z; simp only [Set.mem_image, zpow_apply_iterate]
        rw [hEq]; exact (T ^ (r.val : ℤ)).isClosedMap _ isClosed_closure
      have hA₀_raw_cont : Continuous (fun y i => (A₀ y i : ℝ)) :=
        continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp hA₀)
      refine hA₀_raw_cont.continuousAt.congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hnot_cl) ?_)
      intro y hy
      funext i
      exact (hA_outside y hy i).symm
  let A : X → Fin D → unitInterval := fun y i => ⟨A_raw y i, hA_Icc y i⟩
  have hA_cont : Continuous A := continuous_pi fun i =>
    ((continuous_apply i).comp hA_cont_raw).subtype_mk _
  have hA_near : ∀ (y : X) (i : Fin D), |(A y i : ℝ) - (A₀ y i : ℝ)| < ε := by
    intro y i
    change |A_raw y i - (A₀ y i : ℝ)| < ε
    by_cases hy : ∃ r : Fin L, y ∈ (T : X → X)^[r.val] '' B
    · rcases hy with ⟨r, x, hxB, rfl⟩
      rw [hA_on_tower r x hxB i]
      have hEq : (φB x : ℝ) * Φ x (r, i) + (1 - (φB x : ℝ)) * (A₀ ((T : X → X)^[r.val] x) i : ℝ) -
          (A₀ ((T : X → X)^[r.val] x) i : ℝ) =
          (φB x : ℝ) * (Φ x (r, i) - (A₀ ((T : X → X)^[r.val] x) i : ℝ)) := by ring
      rw [hEq, abs_mul, abs_of_nonneg (hφB_range x).1]
      have h1 := hΦ_near x r i
      nlinarith [(hφB_range x).1, (hφB_range x).2]
    · have hEq : A_raw y i = (A₀ y i : ℝ) := by dsimp [A_raw]; rw [dif_neg hy]
      rw [hEq, sub_self, abs_zero]; exact hε
  -- Step 5: Polytope dimension bound for A^{[0, t-1]}(X) for every t ≥ 1!
  let C₀ : ℝ := (D : ℝ) * (C₁ + 2 * (L : ℝ))
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨A, C₀, hA_cont, hC₀_nn, hA_near, ?_⟩
  intro t ht
  let α : ℝ := (1 : ℝ) / (L : ℝ) + (2 : ℝ) / (m : ℝ) + ((7 * L + 6 : ℕ) : ℝ) / (N : ℝ)
  let Rbound : ℕ := Nat.floor (α * (t : ℝ) + C₁ + 2 * (L : ℝ))
  let mTarget : ℕ := (t / L) * v + Rbound * D
  have hmTarget_le : (mTarget : ℝ) ≤ s * (t : ℝ) + C₀ := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_le : ((t / L : ℕ) : ℝ) ≤ (t : ℝ) / (L : ℝ) := by
      have h1 : (t / L) * L ≤ t := Nat.div_mul_le_self t L
      have h2 : ((t / L : ℕ) : ℝ) * (L : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
      exact (le_div_iff₀ hL_pos).mpr h2
    have hR_le : (Rbound : ℝ) ≤ α * (t : ℝ) + C₁ + 2 * (L : ℝ) :=
      Nat.floor_le (by positivity)
    have hvL : ((t / L : ℕ) : ℝ) * (v : ℝ) ≤ s₁ * (t : ℝ) := by
      have h1 : ((t / L : ℕ) : ℝ) * (v : ℝ) ≤ ((t : ℝ) / (L : ℝ)) * (s₁ * (L : ℝ)) := by
        nlinarith [hv_lt, hdiv_le, Nat.cast_nonneg (α := ℝ) v]
      have h2 : ((t : ℝ) / (L : ℝ)) * (s₁ * (L : ℝ)) = s₁ * (t : ℝ) := by field_simp
      linarith
    have hDα : (D : ℝ) * α < s - s₁ := by
      have h1 : α < (s - s₁) / (D : ℝ) := hα_lt
      have h2 := (lt_div_iff₀ hD_pos).mp h1
      linarith
    have hcast : (mTarget : ℝ) = ((t / L : ℕ) : ℝ) * (v : ℝ) + (Rbound : ℝ) * (D : ℝ) := by
      dsimp [mTarget]; push_cast; rfl
    rw [hcast]
    dsimp only [C₀]
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  refine ⟨mTarget, hmTarget_le, ?_⟩
  -- For each valid full-block start set F ⊆ Fin t, cover words with full-block set F by a
  -- finite union of polytopes of dimension ≤ F.card * v + R(F).card * D ≤ mTarget.
  let covered (F : Finset (Fin t)) : Finset (Fin t) :=
    F.biUnion fun a => (Finset.univ : Finset (Fin L)).filterMap
      (fun r => if h : a.val + r.val < t then some ⟨a.val + r.val, h⟩ else none)
      (by intro r₁ r₂ j h₁ h₂; split_ifs at h₁ h₂ <;> simp_all [Fin.ext_iff]; omega)
  let remSet (F : Finset (Fin t)) : Finset (Fin t) := Finset.univ \ covered F
  let ValidF : Finset (Finset (Fin t)) := Finset.univ.filter fun F =>
    (∀ a ∈ F, a.val + L ≤ t) ∧
    (∀ a₁ ∈ F, ∀ a₂ ∈ F, a₁ ≠ a₂ → L ≤ a₁.val - a₂.val ∨ L ≤ a₂.val - a₁.val) ∧
    F.card ≤ t / L ∧
    (remSet F).card ≤ Rbound
  let sliceSet (F : Finset (Fin t)) : Set (Fin t × Fin D → ℝ) :=
    {w : Fin t × Fin D → ℝ |
      (∀ a ∈ F, ∀ ha : a.val + L ≤ t,
        (fun p : Fin L × Fin D => w (⟨a.val + p.1.val, by omega⟩, p.2)) ∈ Set.range Φ) ∧
      (∀ j ∈ remSet F, ∀ i : Fin D, w (j, i) ∈ Set.Icc (0 : ℝ) 1)}
  have hslice_poly : ∀ F ∈ ValidF, InFiniteUnionPolytopes mTarget (sliceSet F) := by
    intro F hF
    obtain ⟨hF_lt, hF_sep, hF_card, hR_card⟩ := (Finset.mem_filter.mp hF).2
    let eF : Fin F.card ≃ {a : Fin t // a ∈ F} := F.equivFin.symm
    let R := remSet F
    let eR : Fin R.card ≃ {j : Fin t // j ∈ R} := R.equivFin.symm
    -- Product of F.card copies of Set.range Φ and R.card * D copies of [0, 1].
    have hP1 : InFiniteUnionPolytopes (F.card * v)
        {g : Fin F.card × (Fin L × Fin D) → ℝ | ∀ k : Fin F.card, (fun p => g (k, p)) ∈ Set.range Φ} :=
      inFiniteUnionPolytopes_fin_pow hΦ_poly F.card
    have hP2 : InFiniteUnionPolytopes (R.card * D)
        {g : Fin (R.card * D) → ℝ | ∀ k, g k ∈ Set.Icc (0 : ℝ) 1} :=
      ⟨{{g : Fin (R.card * D) → ℝ | ∀ k, g k ∈ Set.Icc (0 : ℝ) 1}},
        fun P hP => by rw [Finset.mem_singleton.mp hP]; exact isPolytopeOfDimLE_unitCube _,
        fun g hg => Set.mem_iUnion₂.mpr ⟨_, Finset.mem_singleton_self _, hg⟩⟩
    have hProd := hP1.prod hP2
    -- Disjointness of blocks in F.
    have hblock_uniq : ∀ j : Fin t, j ∈ covered F →
        ∃! ar : {a : Fin t // a ∈ F} × Fin L, (ar.1.1.val + ar.2.val : ℕ) = j.val := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨a, haF, hja⟩
      rw [Finset.mem_filterMap] at hja
      rcases hja with ⟨r, _, hEq⟩
      split_ifs at hEq with hlt
      have hval : a.val + r.val = j.val := by
        have := Option.some.inj hEq; exact congrArg Fin.val this
      refine ⟨(⟨a, haF⟩, r), hval, ?_⟩
      rintro ⟨⟨a', ha'F⟩, r'⟩ hval'
      dsimp only at hval'
      have ha_eq : a' = a := by
        by_contra hne
        rcases hF_sep a' ha'F a haF hne with h1 | h2 <;> omega
      subst ha_eq
      have hr_eq : r' = r := Fin.ext (by omega)
      subst hr_eq
      rfl
    -- Linear reassembly map from (Fin F.card × (Fin L × Fin D)) ⊕ Fin (R.card * D) → (Fin t × Fin D).
    let reasm : ((Fin F.card × (Fin L × Fin D)) ⊕ Fin (R.card * D) → ℝ) →ₗ[ℝ] (Fin t × Fin D → ℝ) :=
      { toFun := fun g p =>
          if hj : p.1 ∈ covered F then
            let ar := Classical.choose (hblock_uniq p.1 hj)
            g (Sum.inl (eF.symm ar.1, (ar.2, p.2)))
          else
            have hjR : p.1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
            let idx : Fin (R.card * D) := ⟨(eR.symm ⟨p.1, hjR⟩).val * D + p.2.val, by
              have h1 := (eR.symm ⟨p.1, hjR⟩).isLt
              have h2 := p.2.isLt
              calc
                (eR.symm ⟨p.1, hjR⟩).val * D + p.2.val < (eR.symm ⟨p.1, hjR⟩).val * D + D := by omega
                _ = ((eR.symm ⟨p.1, hjR⟩).val + 1) * D := by ring
                _ ≤ R.card * D := Nat.mul_le_mul_right D (by omega)⟩
            g (Sum.inr idx)
        map_add' := fun g₁ g₂ => by funext p; dsimp; split_ifs <;> rfl
        map_smul' := fun c g => by funext p; dsimp; split_ifs <;> rfl }
    have hsub_img : sliceSet F ⊆
        reasm.toAffineMap '' ((fun p => Sum.elim p.1 p.2) ''
          ({g : Fin F.card × (Fin L × Fin D) → ℝ | ∀ k : Fin F.card, (fun p => g (k, p)) ∈ Set.range Φ} ×ˢ
           {g : Fin (R.card * D) → ℝ | ∀ k, g k ∈ Set.Icc (0 : ℝ) 1})) := by
      rintro w ⟨hwF, hwR⟩
      let g₁ : Fin F.card × (Fin L × Fin D) → ℝ := fun ⟨k, r, i⟩ =>
        have hk := hF_lt (eF k).1 (eF k).2
        w (⟨(eF k).1.val + r.val, by omega⟩, i)
      let g₂ : Fin (R.card * D) → ℝ := fun idx =>
        have hq : idx.val / D < R.card := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm R.card D))
        have hr : idx.val % D < D := Nat.mod_lt _ (by omega)
        w ((eR ⟨idx.val / D, hq⟩).1, ⟨idx.val % D, hr⟩)
      refine ⟨Sum.elim g₁ g₂, ⟨(g₁, g₂), ⟨fun k => hwF (eF k).1 (eF k).2 (hF_lt _ (eF k).2),
        fun idx => hwR (eR _).1 (eR _).2 _⟩, rfl⟩, ?_⟩
      funext ⟨j, i⟩
      change reasm (Sum.elim g₁ g₂) (j, i) = w (j, i)
      dsimp only [reasm, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hj
      · dsimp only [Sum.elim_inl, g₁]
        simp only [Equiv.apply_symm_apply]
        congr 1
        exact Prod.ext (Fin.ext (Classical.choose_spec (hblock_uniq j hj)).1) rfl
      · dsimp only [Sum.elim_inr, g₂]
        have hdiv : ((eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).val * D + i.val) / D =
            (eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).val := by
          rw [mul_comm, Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt i.isLt, add_zero]
        have hmod : ((eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).val * D + i.val) % D = i.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have hlt_idx : (eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).val * D + i.val < R.card * D := by
          have h1 := (eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).isLt
          have h2 := i.isLt
          calc
            (eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).val * D + i.val
                < (eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).val * D + D := by omega
            _ = ((eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).val + 1) * D := by ring
            _ ≤ R.card * D := Nat.mul_le_mul_right D (by omega)
        have hidx_eq : (⟨((eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).val * D + i.val) / D,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt_idx (mul_comm R.card D))⟩ : Fin R.card) =
            eR.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ := Fin.ext hdiv
        congr 1
        exact Prod.ext (by rw [hidx_eq, Equiv.apply_symm_apply]) (Fin.ext hmod)
    have hdim_le : F.card * v + R.card * D ≤ mTarget :=
      add_le_add (Nat.mul_le_mul_right v hF_card) (Nat.mul_le_mul_right D hR_card)
    exact ((hProd.image_affine reasm.toAffineMap).subset hsub_img).mono hdim_le
  -- Show the orbit word of every x ∈ X lies in sliceSet (Fx x) for a valid Fx x ∈ ValidF!
  refine (inFiniteUnionPolytopes_biUnion ValidF sliceSet hslice_poly).subset ?_
  rintro _ ⟨x, rfl⟩
  let Fx : Finset (Fin t) := Finset.univ.filter fun a : Fin t => a.val + L ≤ t ∧ (T : X → X)^[a.val] x ∈ K_B
  have hFx_sep : ∀ a₁ ∈ Fx, ∀ a₂ ∈ Fx, a₁ ≠ a₂ → L ≤ a₁.val - a₂.val ∨ L ≤ a₂.val - a₁.val := by
    intro a₁ ha₁ a₂ ha₂ hne
    have h1 := (Finset.mem_filter.mp ha₁).2.2
    have h2 := (Finset.mem_filter.mp ha₂).2.2
    have hKB_sub_B : K_B ⊆ B := hKB_sub_B₀.trans (subset_closure.trans hclB₀_sub_B)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · right; by_contra hltL; push Not at hltL
      have hEq : (T : X → X)^[a₂.val - a₁.val] ((T : X → X)^[a₁.val] x) = (T : X → X)^[a₂.val] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact Set.disjoint_left.mp (hB_tower (a₂.val - a₁.val) (by omega) hltL)
        (hKB_sub_B h2) ⟨_, hKB_sub_B h1, hEq⟩
    · left; by_contra hltL; push Not at hltL
      have hEq : (T : X → X)^[a₁.val - a₂.val] ((T : X → X)^[a₂.val] x) = (T : X → X)^[a₁.val] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact Set.disjoint_left.mp (hB_tower (a₁.val - a₂.val) (by omega) hltL)
        (hKB_sub_B h1) ⟨_, hKB_sub_B h2, hEq⟩
  have hFx_card : Fx.card ≤ t / L := by
    have hmul : Fx.card * L ≤ t := by
      have hdisj : Set.PairwiseDisjoint (Fx : Set (Fin t)) (fun a => Finset.Ico a.val (a.val + L)) := by
        intro a₁ ha₁ a₂ ha₂ hne
        change Disjoint (Finset.Ico a₁.val (a₁.val + L)) (Finset.Ico a₂.val (a₂.val + L))
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_Ico] at h1 h2
        rcases hFx_sep a₁ ha₁ a₂ ha₂ hne with h | h <;> omega
      have hsub : Fx.biUnion (fun a => Finset.Ico a.val (a.val + L)) ⊆ Finset.range t := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨a, ha, hja⟩
        rw [Finset.mem_Ico] at hja
        have hlt := (Finset.mem_filter.mp ha).2.1
        exact Finset.mem_range.mpr (by omega)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj, Finset.card_range] at hcard
      have hsum : ∑ a ∈ Fx, (Finset.Ico a.val (a.val + L)).card = Fx.card * L := by
        simp [Nat.card_Ico]
      linarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hRx_card : (remSet Fx).card ≤ Rbound := by
    let MissX : Finset ℕ := (Finset.range t).filter fun j : ℕ =>
      (T : X → X)^[j] x ∉ ⋃ r : Fin L, (T : X → X)^[r.val] '' K_B
    let EdgeL : Finset ℕ := Finset.range L
    let EdgeR : Finset ℕ := Finset.Ico (t - L) t
    have hsub : (remSet Fx).image Fin.val ⊆ MissX ∪ EdgeL ∪ EdgeR := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨jf, hjf, rfl⟩
      have hj_notcov : jf ∉ covered Fx := (Finset.mem_sdiff.mp hjf).2
      by_cases hjL : jf.val < L
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr hjL))
      · by_cases hjR : t - L ≤ jf.val
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hjR, jf.isLt⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jf.isLt, ?_⟩))
          intro hmem
          rcases Set.mem_iUnion.mp hmem with ⟨r, y, hyK, hyEq⟩
          let a : Fin t := ⟨jf.val - r.val, by omega⟩
          have ha_KB : (T : X → X)^[a.val] x ∈ K_B := by
            have hEq : (T : X → X)^[a.val] x = y := by
              apply (T ^ (r.val : ℤ)).injective
              rw [zpow_apply_iterate, zpow_apply_iterate, ← Function.iterate_add_apply, hyEq]
              congr 1; dsimp [a]; omega
            rwa [hEq]
          have ha_Fx : a ∈ Fx := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by dsimp [a]; omega, ha_KB⟩
          apply hj_notcov
          refine Finset.mem_biUnion.mpr ⟨a, ha_Fx, ?_⟩
          rw [Finset.mem_filterMap]
          refine ⟨r, Finset.mem_univ r, ?_⟩
          have hlt : a.val + r.val < t := by dsimp [a]; omega
          simp only [hlt, ↓reduceDIte, Option.some.injEq]
          exact Fin.ext (by dsimp [a]; omega)
    have hcard_le : (remSet Fx).card ≤ MissX.card + L + L := by
      have h1 : (remSet Fx).card = ((remSet Fx).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [h1]
      calc
        ((remSet Fx).image Fin.val).card ≤ (MissX ∪ EdgeL ∪ EdgeR).card := Finset.card_le_card hsub
        _ ≤ (MissX ∪ EdgeL).card + EdgeR.card := Finset.card_union_le _ _
        _ ≤ MissX.card + EdgeL.card + EdgeR.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ MissX.card + L + L := by
          have hEL : EdgeL.card = L := Finset.card_range L
          have hER : EdgeR.card ≤ L := by dsimp [EdgeR]; rw [Nat.card_Ico]; omega
          omega
    have hreal : ((remSet Fx).card : ℝ) ≤ α * (t : ℝ) + C₁ + 2 * (L : ℝ) := by
      have hcast : ((remSet Fx).card : ℝ) ≤ (MissX.card : ℝ) + (L : ℝ) + (L : ℝ) := by exact_mod_cast hcard_le
      have hb := hrem_bound t x
      dsimp only [α, MissX] at *
      linarith
    exact Nat.le_floor hreal
  have hFx_valid : Fx ∈ ValidF :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ Fx, fun a ha => (Finset.mem_filter.mp ha).2.1,
      hFx_sep, hFx_card, hRx_card⟩
  refine Set.mem_iUnion₂.mpr ⟨Fx, hFx_valid, ?_, ?_⟩
  · intro a ha ha_le
    refine ⟨(T : X → X)^[a.val] x, ?_⟩
    funext ⟨r, i⟩
    have haK : (T : X → X)^[a.val] x ∈ K_B := (Finset.mem_filter.mp ha).2.2
    change Φ ((T : X → X)^[a.val] x) (r, i) = A_raw ((T : X → X)^[a.val + r.val] x) i
    rw [show a.val + r.val = r.val + a.val by omega, Function.iterate_add_apply]
    exact (hA_on_KB r ((T : X → X)^[a.val] x) haK i).symm
  · intro j _ i
    exact (A _ i).2

/-- **Lemma 6.2 (open cover from fibre diameter bound):**
Let `π : Z → P` be a continuous surjection between compact metric spaces and `F : Z → M` be
continuous into a metric space `M`. If `ε > 0` and `diam (F '' (π ⁻¹' {p})) < ε` for every
`p : P`, then `P` has a finite open cover `U` such that `diam (F '' (π ⁻¹' u)) < ε` for all
`u ∈ U`. -/
theorem exists_openCover_diam_preimage_lt {Z P M : Type*}
    [MetricSpace Z] [CompactSpace Z] [MetricSpace P] [CompactSpace P] [MetricSpace M]
    {π : Z → P} (hπ : Continuous π) (_hsurj : Function.Surjective π)
    {F : Z → M} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε)
    (hfib : ∀ p : P, Metric.diam (F '' (π ⁻¹' {p})) < ε) :
    ∃ U : Finset (Set P), IsFiniteOpenCover U ∧
      ∀ u ∈ U, Metric.diam (F '' (π ⁻¹' u)) < ε := by
  classical
  -- For each p ∈ P, thicken F(π⁻¹{p}) to an open neighbourhood O_p of π⁻¹{p} with diam F(O_p) < ε.
  have hnbhd : ∀ p : P, ∃ U_p : Set P, IsOpen U_p ∧ p ∈ U_p ∧
      Metric.diam (F '' (π ⁻¹' U_p)) < ε := by
    intro p
    let Kp : Set Z := π ⁻¹' {p}
    let dp : ℝ := Metric.diam (F '' Kp)
    have hdp_lt : dp < ε := hfib p
    have hdp_nn : 0 ≤ dp := Metric.diam_nonneg
    let rp : ℝ := (ε - dp) / 4
    have hrp_pos : 0 < rp := by dsimp [rp]; linarith
    let Op : Set Z := F ⁻¹' (⋃ z ∈ Kp, Metric.ball (F z) rp)
    have hOp_open : IsOpen Op := (isOpen_biUnion fun z _ => Metric.isOpen_ball).preimage hF
    have hKp_sub : Kp ⊆ Op := fun z hz => Set.mem_biUnion hz (Metric.mem_ball_self hrp_pos)
    let Up : Set P := (π '' Opᶜ)ᶜ
    have hUp_open : IsOpen Up := (hπ.isClosedMap Opᶜ hOp_open.isClosed_compl).isOpen_compl
    have hp_mem : p ∈ Up := by
      rintro ⟨z, hzNot, rfl⟩
      exact hzNot (hKp_sub rfl)
    have hpre_sub : π ⁻¹' Up ⊆ Op := fun z hz => by
      by_contra hnot
      exact hz ⟨z, hnot, rfl⟩
    have hdiam_le : Metric.diam (F '' Op) ≤ dp + 2 * rp := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      rcases Set.mem_iUnion₂.mp hz₁ with ⟨w₁, hw₁, hd₁⟩
      rcases Set.mem_iUnion₂.mp hz₂ with ⟨w₂, hw₂, hd₂⟩
      have hbd : Bornology.IsBounded (F '' Kp) :=
        (isCompact_univ.image hF).isBounded.subset (Set.image_mono (Set.subset_univ _))
      have hdw : dist (F w₁) (F w₂) ≤ dp := Metric.dist_le_diam_of_mem hbd ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
      have htri : dist (F z₁) (F z₂) ≤ dist (F z₁) (F w₁) + dist (F w₁) (F w₂) + dist (F w₂) (F z₂) := by
        linarith [dist_triangle (F z₁) (F w₂) (F z₂), dist_triangle (F z₁) (F w₁) (F w₂)]
      rw [dist_comm (F w₂) (F z₂)] at htri
      linarith [show dist (F z₁) (F w₁) < rp from hd₁, show dist (F z₂) (F w₂) < rp from hd₂]
    have hbd_Op : Bornology.IsBounded (F '' Op) :=
      (isCompact_univ.image hF).isBounded.subset (Set.image_mono (Set.subset_univ _))
    have hdiam_Up : Metric.diam (F '' (π ⁻¹' Up)) < ε := by
      have h1 : Metric.diam (F '' (π ⁻¹' Up)) ≤ Metric.diam (F '' Op) :=
        Metric.diam_mono (Set.image_mono hpre_sub) hbd_Op
      dsimp only [rp] at hdiam_le
      linarith
    exact ⟨Up, hUp_open, hp_mem, hdiam_Up⟩
  choose Up hUp_o hUp_mem hUp_diam using hnbhd
  have hcov : (Set.univ : Set P) ⊆ ⋃ p : P, Up p := fun p _ => Set.mem_iUnion.mpr ⟨p, hUp_mem p⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Up hUp_o hcov
  refine ⟨t.image Up, ⟨?_, ?_⟩, ?_⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩; exact hUp_o p
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro p hp
    have hp' := ht hp
    simp only [Set.mem_iUnion, exists_prop] at hp' ⊢
    rcases hp' with ⟨q, hqt, hpq⟩
    exact ⟨Up q, Finset.mem_image_of_mem Up hqt, hpq⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩; exact hUp_diam p

/-- Refining finitely many finite open covers of a compact metric space `P` with `HasCoverDimLE P m`
to a single finite open cover of order at most `m`. -/
theorem exists_refined_cover_of_hasCoverDimLE {P : Type*} [MetricSpace P] [CompactSpace P]
    {m : ℕ} (hdim : HasCoverDimLE P m) {K : ℕ} (Ufam : Fin K → Finset (Set P))
    (hcov : ∀ k : Fin K, IsFiniteOpenCover (Ufam k)) :
    ∃ V : Finset (Set P), IsFiniteOpenCover V ∧ coverOrd V ≤ m ∧
      ∀ k : Fin K, IsRefinement V (Ufam k) := by
  classical
  have hleb : ∀ k : Fin K, ∃ δ : ℝ, 0 < δ ∧
      ∀ S : Set P, S.Nonempty → Metric.diam S ≤ δ → ∃ u ∈ Ufam k, S ⊆ u := by
    intro k
    let e : Fin (Ufam k).card ≃ {u : Set P // u ∈ Ufam k} := (Ufam k).equivFin.symm
    have hU_o : ∀ i : Fin (Ufam k).card, IsOpen (e i).1 := fun i => (hcov k).1 (e i).1 (e i).2
    have hU_uni : ⋃ i : Fin (Ufam k).card, (e i).1 = Set.univ := by
      ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨u, hu, hpu⟩ := (hcov k).exists_mem p
      exact ⟨e.symm ⟨u, hu⟩, by simpa using hpu⟩
    obtain ⟨δ, hδ, hδ'⟩ := CompactSpace.lebesgue_number_lemma (fun i => (e i).1) hU_o hU_uni
    exact ⟨δ, hδ, fun S hSne hSdiam => by
      obtain ⟨i, hi⟩ := hδ' S hSne hSdiam
      exact ⟨(e i).1, (e i).2, hi⟩⟩
  choose δ hδ_pos hδ_ref using hleb
  let Sδ : Finset ℝ := insert 1 (Finset.univ.image δ)
  let δ₀ : ℝ := Sδ.min' (Finset.insert_nonempty _ _)
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact one_pos
    · rcases Finset.mem_image.mp hv' with ⟨k, _, rfl⟩; exact hδ_pos k
  obtain ⟨Vraw, hVraw_cov, hVraw_diam, hVraw_ord⟩ := hdim δ₀ hδ₀_pos
  let V : Finset (Set P) := Vraw.filter fun s => s.Nonempty
  have hV_cov : IsFiniteOpenCover V := by
    refine ⟨fun s hs => hVraw_cov.1 s (Finset.mem_filter.mp hs).1, ?_⟩
    ext p; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨s, hs, hps⟩ := hVraw_cov.exists_mem p
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, ⟨p, hps⟩⟩, hps⟩
  have hV_ord : coverOrd V ≤ m := by
    rw [coverOrd_le_iff]
    intro p
    calc
      Set.ncard {s : Set P | s ∈ V ∧ p ∈ s} ≤ Set.ncard {s : Set P | s ∈ Vraw ∧ p ∈ s} :=
        Set.ncard_le_ncard (fun s hs => ⟨(Finset.mem_filter.mp hs.1).1, hs.2⟩)
          (Vraw.finite_toSet.subset fun s hs => hs.1)
      _ ≤ coverOrd Vraw + 1 := pointMult_le_coverOrd_add_one Vraw p
      _ ≤ m + 1 := Nat.add_le_add_right hVraw_ord 1
  refine ⟨V, hV_cov, hV_ord, fun k s hs => ?_⟩
  rcases Finset.mem_filter.mp hs with ⟨hsraw, hsne⟩
  have hle : δ₀ ≤ δ k := Finset.min'_le Sδ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  exact hδ_ref k s hsne (le_trans (le_of_lt (hVraw_diam s hsraw)) hle)

/-! ### 4. The sharp discrete fiber bound (Proposition 6.3 and Theorem A) -/

/-- Pullback of a disclosed family along a continuous surjection is disclosed and preserves
disclosed indicators. -/
private lemma isDisclosedFamily_preimage_surj {Y Q : Type*} [TopologicalSpace Y] [TopologicalSpace Q]
    {π : Y → Q} (hπ : Continuous π) (hsurj : Function.Surjective π)
    {A : Finset (Set Q)} (hA : IsDisclosedFamily A) :
    let B : Finset (Set Y) := by classical exact A.image fun C => π ⁻¹' C
    IsDisclosedFamily B ∧
    (∀ F ∈ B, ∃ C ∈ A, IsClosed C ∧ F = π ⁻¹' C) ∧
    (∀ y : Y, disclosedInd B y = disclosedInd A (π y)) := by
  classical
  intro B
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro F hF
    rcases Finset.mem_image.mp hF with ⟨C, hC, rfl⟩
    obtain ⟨hC_cl, q, hqC⟩ := hA.1 C hC
    obtain ⟨y, rfl⟩ := hsurj q
    exact ⟨hC_cl.preimage hπ, ⟨y, hqC⟩⟩
  · intro F₁ hF₁ F₂ hF₂ hne
    rcases Finset.mem_image.mp hF₁ with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp hF₂ with ⟨C₂, hC₂, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    exact (hA.2 hC₁ hC₂ hCne).preimage π
  · intro F hF
    rcases Finset.mem_image.mp hF with ⟨C, hC, rfl⟩
    exact ⟨C, hC, (hA.1 C hC).1, rfl⟩
  · intro y
    unfold disclosedInd disclosedUnion
    have hiff : (y ∈ ⋃ F ∈ B, F) ↔ (π y ∈ ⋃ C ∈ A, C) := by
      simp only [Set.mem_iUnion, B, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨C, hC, rfl⟩, hy⟩; exact ⟨C, hC, hy⟩
      · rintro ⟨C, hC, hy⟩; exact ⟨π ⁻¹' C, ⟨C, hC, rfl⟩, hy⟩
    by_cases h : π y ∈ ⋃ C ∈ A, C
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]

/-- Uniform coordinate proximity on `CubeShift d` forces proximity in the compatible metric on
`CubeShift d` (proved via finite intersection of compact sets). -/
private lemma exists_coord_tol_cubeShift (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z₁ z₂ : CubeShift d,
      (∀ (k : ℤ) (j : Fin d), |(z₁.val k j : ℝ) - (z₂.val k j : ℝ)| < δ) →
      dist z₁ z₂ < ρ := by
  let S : ℕ → Set (CubeShift d × CubeShift d) := fun n =>
    {p | (∀ (k : ℤ) (j : Fin d), |(p.1.val k j : ℝ) - (p.2.val k j : ℝ)| ≤ 1 / ((n : ℝ) + 1)) ∧
         ρ ≤ dist p.1 p.2}
  have hS_closed : ∀ n : ℕ, IsClosed (S n) := fun n => by
    have h1 : IsClosed {p : CubeShift d × CubeShift d |
        ∀ (k : ℤ) (j : Fin d), |(p.1.val k j : ℝ) - (p.2.val k j : ℝ)| ≤ 1 / ((n : ℝ) + 1)} := by
      have hEq : {p : CubeShift d × CubeShift d |
          ∀ (k : ℤ) (j : Fin d), |(p.1.val k j : ℝ) - (p.2.val k j : ℝ)| ≤ 1 / ((n : ℝ) + 1)} =
          ⋂ k : ℤ, ⋂ j : Fin d, {p : CubeShift d × CubeShift d |
            |(p.1.val k j : ℝ) - (p.2.val k j : ℝ)| ≤ 1 / ((n : ℝ) + 1)} := by
        ext p; simp
      rw [hEq]
      refine isClosed_iInter fun k => isClosed_iInter fun j => isClosed_le ?_ continuous_const
      exact continuous_abs.comp
        ((continuous_subtype_val.comp ((CubeShift.continuous_eval d k j).comp continuous_fst)).sub
         (continuous_subtype_val.comp ((CubeShift.continuous_eval d k j).comp continuous_snd)))
    exact h1.inter (isClosed_le continuous_const continuous_dist)
  have hS_anti : Antitone S := fun m n hmn p hp => by
    refine ⟨fun k j => le_trans (hp.1 k j) ?_, hp.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hS_inter_empty : (⋂ n : ℕ, S n) = ∅ := by
    ext ⟨z₁, z₂⟩
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have hEq : z₁ = z₂ := by
      apply CubeShift.val_injective d
      funext k j
      apply Subtype.ext
      by_contra hne
      have hpos : 0 < |(z₁.val k j : ℝ) - (z₂.val k j : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hle := (hall n).1 k j
      linarith
    have hge := (hall 0).2
    rw [hEq, dist_self] at hge
    linarith
  have hex_empty : ∃ n : ℕ, S n = ∅ := by
    by_contra hne
    push Not at hne
    have hne_inter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S (fun n => hS_anti (Nat.le_succ n)) hne (hS_closed 0).isCompact hS_closed
    rw [hS_inter_empty] at hne_inter
    exact Set.not_nonempty_empty hne_inter
  obtain ⟨n, hn⟩ := hex_empty
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun z₁ z₂ hclose => ?_⟩
  by_contra hge
  push Not at hge
  have hmem : (z₁, z₂) ∈ S n := ⟨fun k j => le_of_lt (hclose k j), hge⟩
  rw [hn] at hmem
  exact hmem

/-- Continuity of the path map `y ↦ (t ↦ F (S_t y))` from a compact flow space `Y` into
`C([a, b], M)`. -/
private lemma continuous_flowPathMap {Y M : Type*} [MetricSpace Y] [CompactSpace Y] [MetricSpace M]
    (S : Flow Y) {a b : ℝ} {F : Y → M} (hF : Continuous F) :
    Continuous (fun y : Y =>
      (⟨fun t : Set.Icc a b => F (S.act t.1 y),
        hF.comp (S.continuous_act.comp ((continuous_subtype_val).prodMk continuous_const))⟩ :
        C(Set.Icc a b, M))) := by
  let g : Set.Icc a b × Y → M := fun p => F (S.act p.1.1 p.2)
  have hg_cont : Continuous g :=
    hF.comp (S.continuous_act.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg_cont
  rw [Metric.continuous_iff]
  intro y₀ r hr
  obtain ⟨δ, hδ_pos, hδ_mod⟩ := Metric.uniformContinuous_iff.mp hg_uc (r / 2) (half_pos hr)
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  rw [ContinuousMap.dist_lt_iff hr]
  intro t
  have hp : dist (t, y) (t, y₀) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hy
  exact lt_trans (hδ_mod hp) (half_lt_self hr)

set_option maxHeartbeats 2400000 in
/-- **Proposition 6.3 (density of observables avoiding separated `r`-tuples in fibres):**
Let `(X, T)` be a compact metric homeomorphism with the marker property, let `d ≥ 1` and `r ≥ 2`
be integers with `mdim T < d - d / r`. Under `CountableClosedSumDim`, for every continuous
`f₀ : X → Fin d → unitInterval` and every `τ > 0`, `η > 0`, there exists continuous
`g : X → Fin d → unitInterval` with `|g x j - f₀ x j| < τ` everywhere such that no
`orbitRecord T g`-fibre contains `r` pairwise `η`-separated points. -/
theorem exists_approx_no_separated_fiber_tuple {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hmdim : mdim (T : X → X) < ENNReal.ofReal ((d : ℝ) - (d : ℝ) / (r : ℝ)))
    (hsum : CountableClosedSumDim.{0})
    (f₀ : X → Fin d → unitInterval) (hf₀ : Continuous f₀)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    ∃ g : X → Fin d → unitInterval, Continuous g ∧
      (∀ (x : X) (j : Fin d), |(g x j : ℝ) - (f₀ x j : ℝ)| < τ) ∧
      ¬ ∃ x : Fin r → X,
        (∀ i j : Fin r, orbitRecord T g (x i) = orbitRecord T g (x j)) ∧
        (∀ i j : Fin r, i ≠ j → η ≤ dist (x i) (x j)) := by
  classical
  have hNonempty : Nonempty X := by
    obtain ⟨U, _, ⟨x₀, _⟩, _, _⟩ := hmark 0
    exact ⟨x₀⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound_pos : 0 < (d : ℝ) - (d : ℝ) / (r : ℝ) := by
    have h1 : (d : ℝ) / (r : ℝ) < (d : ℝ) := (div_lt_iff₀ hr_pos).mpr (by nlinarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr])
    linarith
  -- Step 1: Choose mdim T < s < a < d - d / r, plus metric tolerances η₀, ε, θ.
  have hmdim_ne_top : mdim (T : X → X) ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hmdim le_top)
  let kReal : ℝ := (mdim (T : X → X)).toReal
  have hk_nn : 0 ≤ kReal := ENNReal.toReal_nonneg
  have hk_lt : kReal < (d : ℝ) - (d : ℝ) / (r : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal hmdim_ne_top ENNReal.ofReal_ne_top).mpr hmdim
    rwa [ENNReal.toReal_ofReal (le_of_lt hbound_pos)] at h
  let s : ℝ := kReal + ((d : ℝ) - (d : ℝ) / (r : ℝ) - kReal) / 3
  let a : ℝ := kReal + 2 * ((d : ℝ) - (d : ℝ) / (r : ℝ) - kReal) / 3
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hsa : s < a := by dsimp [s, a]; linarith
  have ha_lt_bound : a < (d : ℝ) - (d : ℝ) / (r : ℝ) := by dsimp [a]; linarith
  have had : a < (d : ℝ) := by linarith [show (0 : ℝ) < (d : ℝ) / (r : ℝ) by positivity]
  have hmdim_lt_s : mdim (T : X → X) < ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal hmdim_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp [s, kReal]; linarith)
  -- Zero-section inverse modulus η₀ > 0: dist (zeroSection x) (zeroSection y) < η₀ → dist x y < η.
  have hη₀_ex : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ x y : X,
      dist (UnitSuspension.zeroSection T x) (UnitSuspension.zeroSection T y) < η₀ → dist x y < η := by
    let e0 : X ≃ₜ Set.range (UnitSuspension.zeroSection T) :=
      ((UnitSuspension.continuous_zeroSection T).subtype_mk (fun x => Set.mem_range_self x)).homeoOfEquivCompactToT2
        (f := Equiv.ofInjective (UnitSuspension.zeroSection T) (UnitSuspension.zeroSection_injective T))
    have : CompactSpace (Set.range (UnitSuspension.zeroSection T)) :=
      isCompact_iff_compactSpace.mp (by
        simpa only [Set.image_univ] using isCompact_univ.image (UnitSuspension.continuous_zeroSection T))
    have huc := CompactSpace.uniformContinuous_of_continuous e0.symm.continuous
    obtain ⟨η₀, hη₀_pos, hη₀_mod⟩ := Metric.uniformContinuous_iff.mp huc η hη
    refine ⟨η₀, hη₀_pos, fun x y hdist => ?_⟩
    have he0_val : ∀ z : X, (e0 z : UnitSuspension T) = UnitSuspension.zeroSection T z := fun _ => rfl
    have hdist' : dist (e0 x) (e0 y) < η₀ := by
      rw [Subtype.dist_eq, he0_val, he0_val]; exact hdist
    have h1 := hη₀_mod hdist'
    simpa only [Homeomorph.symm_apply_apply] using h1
  obtain ⟨η₀, hη₀_pos, hη₀_mod⟩ := hη₀_ex
  let ε : ℝ := η₀ / 3
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : ε < η₀ := by dsimp [ε]; linarith
  -- Suspension uniform modulus θ > 0: dist x y < θ → ∀ t ∈ [0, 1], dist [x, t] [y, t] < ε / 16.
  have hθ_ex : ∃ θ : ℝ, 0 < θ ∧ ∀ x y : X, dist x y < θ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (UnitSuspension.ofProd T (x, t)) (UnitSuspension.ofProd T (y, t)) < ε / 16 := by
    have huc : UniformContinuous (fun p : X × Set.Icc (0 : ℝ) 1 => UnitSuspension.ofProd T (p.1, p.2.1)) :=
      CompactSpace.uniformContinuous_of_continuous
        ((UnitSuspension.continuous_ofProd T).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    obtain ⟨θ, hθ_pos, hθ_mod⟩ := Metric.uniformContinuous_iff.mp huc (ε / 16) (by positivity)
    refine ⟨θ, hθ_pos, fun x y hxy t ht => ?_⟩
    exact hθ_mod (a := (x, ⟨t, ht⟩)) (b := (y, ⟨t, ht⟩)) (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxy)
  obtain ⟨θ, hθ_pos, hθ_mod⟩ := hθ_ex
  -- Step 2: Partition of unity ψ : X → Fin e → unitInterval subordinate to a mesh-< θ cover, and Lemma 6.1.
  have hball_cov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (θ / 3) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨ptsθ, hptsθ⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x (θ / 3)) (fun _ => Metric.isOpen_ball) hball_cov
  let e : ℕ := ptsθ.card
  let eEquiv : Fin e ≃ {x : X // x ∈ ptsθ} := ptsθ.equivFin.symm
  let wBall (i : Fin e) : X → ℝ :=
    let s := Metric.ball (eEquiv i).1 (θ / 3)
    if sᶜ.Nonempty then fun x => Metric.infDist x sᶜ else fun _ => 1
  have hwBall_cont : ∀ i : Fin e, Continuous (wBall i) := fun i => by
    dsimp [wBall]; split_ifs; exact Metric.continuous_infDist_pt _; exact continuous_const
  have hwBall_nn : ∀ i x, 0 ≤ wBall i x := fun i x => by
    dsimp [wBall]; split_ifs; exact Metric.infDist_nonneg; exact zero_le_one
  have hwBall_pos : ∀ i x, 0 < wBall i x ↔ x ∈ Metric.ball (eEquiv i).1 (θ / 3) := fun i x => by
    dsimp [wBall]; split_ifs with hne
    · rw [← Metric.isOpen_ball.isClosed_compl.notMem_iff_infDist_pos hne, Set.mem_compl_iff, not_not]
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne; simp [hne]
  have hsumB_pos : ∀ x : X, 0 < ∑ i : Fin e, wBall i x := fun x => by
    have hx := hptsθ (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨y, hy, hxy⟩
    let i₀ : Fin e := eEquiv.symm ⟨y, hy⟩
    refine Finset.sum_pos' (fun i _ => hwBall_nn i x) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [hwBall_pos i₀ x]; simpa [i₀] using hxy
  let ψ : X → Fin e → unitInterval := fun x i =>
    ⟨wBall i x / ∑ k : Fin e, wBall k x,
      div_nonneg (hwBall_nn i x) (le_of_lt (hsumB_pos x)),
      (div_le_one (hsumB_pos x)).mpr
        (Finset.single_le_sum (fun k _ => hwBall_nn k x) (Finset.mem_univ i))⟩
  have hψ_cont : Continuous ψ := continuous_pi fun i =>
    ((hwBall_cont i).div (continuous_finset_sum' Finset.univ wBall fun k _ => hwBall_cont k)
      fun x => (hsumB_pos x).ne').subtype_mk _
  -- Positive c > 0 such that ∀ i, |ψ x i - ψ y i| < c → dist x y < θ.
  have hc_ex : ∃ c : ℝ, 0 < c ∧ ∀ x y : X,
      (∀ i : Fin e, |(ψ x i : ℝ) - (ψ y i : ℝ)| < c) → dist x y < θ := by
    let Far : Set (X × X) := {p | θ ≤ dist p.1 p.2}
    have hFar_cl : IsClosed Far := isClosed_le continuous_const continuous_dist
    rcases Far.eq_empty_or_nonempty with hFe | hFne
    · refine ⟨1, one_pos, fun x y _ => ?_⟩
      by_contra hge; push Not at hge
      have : (x, y) ∈ Far := hge; rw [hFe] at this; exact this
    · let fψ : X × X → ℝ := fun p => dist (ψ p.1) (ψ p.2)
      have hfψ_cont : Continuous fψ :=
        continuous_dist.comp ((hψ_cont.comp continuous_fst).prodMk (hψ_cont.comp continuous_snd))
      obtain ⟨⟨x₁, y₁⟩, hxy₁, hmin⟩ := hFar_cl.isCompact.exists_isMinOn hFne hfψ_cont.continuousOn
      have hψ_ne : ψ x₁ ≠ ψ y₁ := by
        intro hEq
        have hx := hptsθ (Set.mem_univ x₁)
        simp only [Set.mem_iUnion, exists_prop] at hx
        rcases hx with ⟨z, hz, hxz⟩
        let i₀ : Fin e := eEquiv.symm ⟨z, hz⟩
        have hpos1 : 0 < (ψ x₁ i₀ : ℝ) := div_pos ((hwBall_pos i₀ x₁).mpr (by simpa [i₀] using hxz)) (hsumB_pos x₁)
        have hpos2 : 0 < (ψ y₁ i₀ : ℝ) := by rw [← hEq]; exact hpos1
        have hyz : dist y₁ (eEquiv i₀).1 < θ / 3 :=
          (hwBall_pos i₀ y₁).mp ((div_pos_iff_of_pos_right (hsumB_pos y₁)).mp hpos2)
        have hxz' : dist x₁ (eEquiv i₀).1 < θ / 3 := by simpa [i₀] using hxz
        have htri := dist_triangle x₁ (eEquiv i₀).1 y₁
        rw [dist_comm (eEquiv i₀).1 y₁] at htri
        have hge : θ ≤ dist x₁ y₁ := hxy₁
        linarith
      refine ⟨dist (ψ x₁) (ψ y₁), dist_pos.mpr hψ_ne, fun x y hclose => ?_⟩
      by_contra hge; push Not at hge
      have hle : fψ (x₁, y₁) ≤ fψ (x, y) := hmin (show (x, y) ∈ Far from hge)
      change dist (ψ x₁) (ψ y₁) ≤ dist (ψ x) (ψ y) at hle
      have hlt : dist (ψ x) (ψ y) < dist (ψ x₁) (ψ y₁) := by
        rw [dist_pi_lt_iff (dist_pos.mpr hψ_ne)]
        intro i; simpa [Subtype.dist_eq, Real.dist_eq] using hclose i
      linarith
  obtain ⟨c, hc_pos, hc_sep⟩ := hc_ex
  let A₀ : X → Fin (d + e) → unitInterval := fun x i =>
    if h : i.val < d then f₀ x ⟨i.val, h⟩ else ψ x ⟨i.val - d, by omega⟩
  have hA₀_cont : Continuous A₀ := continuous_pi fun i => by
    dsimp [A₀]; split_ifs
    · exact (continuous_apply _).comp hf₀
    · exact (continuous_apply _).comp hψ_cont
  obtain ⟨A, C₀, hA_cont, hC₀_nn, hA_near, hA_poly⟩ :=
    exists_polytope_approx_of_mdim_lt T hmark hmdim_lt_s hs_pos A₀ hA₀_cont
      (lt_min (by positivity : 0 < τ / 4) (by positivity : 0 < c / 8))
  let h₀ : X → Fin d → unitInterval := fun x j => A x ⟨j.val, by omega⟩
  have hh₀_near : ∀ (x : X) (j : Fin d), |(h₀ x j : ℝ) - (f₀ x j : ℝ)| < τ / 4 := fun x j => by
    have h1 := hA_near x ⟨j.val, by omega⟩
    have h2 : A₀ x ⟨j.val, by omega⟩ = f₀ x j := by dsimp [A₀]; simp [j.isLt]
    rw [h2] at h1
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hA_sep_θ : ∀ x y : X, A x = A y → dist x y < θ := by
    intro x y hEq
    refine hc_sep x y fun i => ?_
    let idx : Fin (d + e) := ⟨d + i.val, by omega⟩
    have hidx : A₀ x idx = ψ x i ∧ A₀ y idx = ψ y i := by
      constructor <;> (dsimp [A₀, idx]; rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp; omega)
    have h1 : |(A x idx : ℝ) - (ψ x i : ℝ)| < c / 8 :=
      hidx.1 ▸ lt_of_lt_of_le (hA_near x idx) (min_le_right _ _)
    have h2 : |(A y idx : ℝ) - (ψ y i : ℝ)| < c / 8 :=
      hidx.2 ▸ lt_of_lt_of_le (hA_near y idx) (min_le_right _ _)
    have hAeq : (A x idx : ℝ) = (A y idx : ℝ) := by rw [hEq]
    have htri : |(ψ x i : ℝ) - (ψ y i : ℝ)| ≤ |(ψ x i : ℝ) - (A x idx : ℝ)| + |(A y idx : ℝ) - (ψ y i : ℝ)| := by
      rw [← hAeq]; simpa [sub_add_sub_cancel] using abs_add_le ((ψ x i : ℝ) - (A x idx : ℝ)) ((A x idx : ℝ) - (ψ y i : ℝ))
    rw [abs_sub_comm (ψ x i : ℝ) (A x idx : ℝ)] at htri
    linarith
  -- Step 3: Choose q, Q, n before Proposition 4.2.
  let Cstar : ℝ := prop42Const s C₀ d
  have hCstar_nn : 0 ≤ Cstar := by dsimp [Cstar, prop42Const]; positivity
  have hslope_pos : 0 < (r : ℝ) * ((d : ℝ) - a) - (d : ℝ) := by
    have h1 : (d : ℝ) / (r : ℝ) < (d : ℝ) - a := by linarith
    have h2 : (d : ℝ) < ((d : ℝ) - a) * (r : ℝ) := (div_lt_iff₀ hr_pos).mp h1
    linarith
  let numq : ℝ := ((r : ℝ) * (9 * a + Cstar + 2 + 3 * (d : ℝ)) + (d : ℝ)) /
    ((r : ℝ) * ((d : ℝ) - a) - (d : ℝ))
  let q : ℕ := max 3 (Nat.ceil numq + 1)
  have hq3 : 3 ≤ q := le_max_left _ _
  let vq : ℕ := Nat.ceil (a * ((q : ℝ) + 9) + Cstar) + 1
  have hq_strict : r * (vq + 3 * d) + (q + 1) * d < r * (q * d) := by
    have hq_gt : numq < (q : ℝ) := by
      have hle : Nat.ceil numq + 1 ≤ q := le_max_right _ _
      have hle' : (Nat.ceil numq : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hle
      linarith [Nat.le_ceil numq]
    have hmul := (div_lt_iff₀ hslope_pos).mp hq_gt
    have hvq_lt : (vq : ℝ) < a * ((q : ℝ) + 9) + Cstar + 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ a * ((q : ℝ) + 9) + Cstar by positivity)
      dsimp [vq]; push_cast; linarith
    have hreal : ((r * (vq + 3 * d) + (q + 1) * d : ℕ) : ℝ) < ((r * (q * d) : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact Nat.cast_lt.mp hreal
  let numQ : ℝ := ((r : ℝ) * (a * (2 * (q : ℝ) + 13) + Cstar + 2)) /
    ((r : ℝ) * ((d : ℝ) - a) - (d : ℝ))
  let Q : ℕ := max (2 * q) (Nat.ceil numQ + 1)
  have hQ_ge : 2 * q ≤ Q := le_max_left _ _
  let vW : ℕ := Nat.ceil (a * ((Q : ℝ) + 2 * (q : ℝ) + 13) + Cstar) + 1
  have hQ_strict : r * vW + Q * d < r * (Q * d) := by
    have hQ_gt : numQ < (Q : ℝ) := by
      have hle : Nat.ceil numQ + 1 ≤ Q := le_max_right _ _
      have hle' : (Nat.ceil numQ : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hle
      linarith [Nat.le_ceil numQ]
    have hmul := (div_lt_iff₀ hslope_pos).mp hQ_gt
    have hvW_lt : (vW : ℝ) < a * ((Q : ℝ) + 2 * (q : ℝ) + 13) + Cstar + 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ a * ((Q : ℝ) + 2 * (q : ℝ) + 13) + Cstar by positivity)
      dsimp [vW]; push_cast; linarith
    have hreal : ((r * vW + Q * d : ℕ) : ℝ) < ((r * (Q * d) : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact Nat.cast_lt.mp hreal
  -- Step 4: Apply Proposition 4.2 with n = 8 * Q + 5.
  let n : ℕ := 8 * Q + 5
  obtain ⟨Dn, emb, w, hw_cont, hw_emb, hw_poly, hprop42⟩ :=
    exists_finite_coords_image_marker T hmark hd (le_of_lt hs_pos) hsa had hC₀_nn
      hA_cont hA_poly hsum (by omega : 2 ≤ n)
  let H₀ : Set.range A → Fin d → unitInterval := fun v j => v.1 ⟨j.val, by omega⟩
  have hH₀_cont : Continuous H₀ := continuous_pi fun j =>
    (continuous_apply (⟨j.val, by omega⟩ : Fin (d + e))).comp continuous_subtype_val
  obtain ⟨Gstar, hGstar_cont, hfstar_near, V₁, _, hV₁_marker⟩ :=
    hprop42 H₀ hH₀_cont (τ / 4) (by positivity)
  let fstar : X → Fin d → unitInterval := fun x => Gstar ⟨w x, ⟨x, rfl⟩⟩
  have hfstar_cont : Continuous fstar := hGstar_cont.comp (hw_cont.subtype_mk _)
  have hw_sep_θ : ∀ x y : X, w x = w y → dist x y < θ := fun x y hEq => by
    apply hA_sep_θ
    funext i
    rw [← hw_emb x i, ← hw_emb y i, hEq]
  -- Build marker level function ξ_* on Z_* = Set.range (orbitRecord T fstar) and pull back to X.
  let Zstar := Set.range (orbitRecord T fstar)
  have hZstar_comp : IsCompact Zstar := by
    simpa only [Zstar, Set.image_univ] using isCompact_univ.image (continuous_orbitRecord T hfstar_cont)
  have : CompactSpace Zstar := isCompact_iff_compactSpace.mp hZstar_comp
  let orbStar : X → Zstar := fun x => ⟨orbitRecord T fstar x, ⟨x, rfl⟩⟩
  have horbStar_cont : Continuous orbStar := (continuous_orbitRecord T hfstar_cont).subtype_mk _
  let σZ : Zstar ≃ₜ Zstar := orbitImageShift T fstar
  have horbStar_zpow : ∀ (k : ℤ) (x : X), (σZ ^ k) (orbStar x) = orbStar ((T ^ k) x) := by
    have h1 : ∀ x : X, σZ (orbStar x) = orbStar (T x) := fun x =>
      Subtype.ext (congrFun (orbitRecord_equivariant T fstar) x).symm
    have h1_inv : ∀ x : X, σZ.symm (orbStar x) = orbStar (T.symm x) := fun x => by
      apply σZ.injective; rw [σZ.apply_symm_apply, h1, T.apply_symm_apply]
    intro k
    induction k using Int.induction_on with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, h1, ih]
    | pred m ih =>
      intro x; rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
      change (σZ ^ (-(m : ℤ))) (σZ.symm (orbStar x)) = orbStar ((T ^ (-(m : ℤ))) (T.symm x))
      rw [h1_inv, ih]
  obtain ⟨Ua, Na, _, hUa_cl_sub, hUa_cov, _⟩ :=
    exists_open_closure_subset_sweepOut hV₁_marker.1 hV₁_marker.2.1
  let Kstar : Set Zstar := closure Ua
  have hKstar_cov : (⋃ j ∈ Finset.Icc (-(Na : ℤ)) (Na : ℤ), ((σZ ^ j : Zstar ≃ₜ Zstar) : Zstar → Zstar) '' Kstar) =
      Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (hUa_cov ▸ Set.iUnion₂_mono fun _ _ => Set.image_mono subset_closure)
  obtain ⟨ψV, hψV_compl, hψV_K, hψV_range⟩ :=
    exists_continuous_zero_one_of_isClosed hV₁_marker.1.isClosed_compl isClosed_closure
      (Set.disjoint_left.mpr fun z hz1 hz2 => hz1 (hUa_cl_sub hz2))
  let V₀ : Set Zstar := {z : Zstar | (2 : ℝ) / 3 < ψV z}
  let Bstar : Set Zstar := {z : Zstar | (1 : ℝ) / 3 ≤ ψV z}
  have hV₀_open : IsOpen V₀ := isOpen_lt continuous_const ψV.continuous
  have hBstar_closed : IsClosed Bstar := isClosed_le continuous_const ψV.continuous
  have hBstar_sub_V₁ : Bstar ⊆ V₁ := fun z hz => by
    by_contra hnot; have h0 : ψV z = 0 := hψV_compl hnot; linarith [show (1 : ℝ) / 3 ≤ ψV z from hz]
  have hBstar_tower : IsTower σZ (4 * Q + 1) Bstar :=
    isTower_mono (by dsimp [n]; omega) hBstar_sub_V₁ hV₁_marker.2.2
  let cStar : Zstar → ℝ := fun z => max 0 (min 1 (3 - 3 * ψV z))
  have hcStar_cont : Continuous cStar :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul ψV.continuous)))
  obtain ⟨ξstar, hξstar_cont, ⟨M₀, hM₀⟩, _, hξstar_lin⟩ :=
    exists_levelFunction (T := σZ) (K := Kstar) (W := V₀) ⟨Na, hKstar_cov⟩ hcStar_cont
      (fun z => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
      (fun z hz => by dsimp [cStar]; rw [hψV_K hz]; norm_num)
      (fun z hz => by
        have hle : ψV z ≤ 2 / 3 := le_of_not_gt hz
        dsimp [cStar]; rw [min_eq_left (by linarith), max_eq_right zero_le_one])
  let M : ℝ := max 1 (M₀ + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  let ξ : X → ℝ := fun x => ξstar (orbStar x)
  have hξ_cont : Continuous ξ := hξstar_cont.comp horbStar_cont
  have hξ_bdd : ∀ x : X, |ξ x| < M := fun x => by
    have h1 := hM₀ (orbStar x)
    rw [abs_of_nonneg h1.1]; exact lt_of_le_of_lt h1.2 (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  let W : Set X := orbStar ⁻¹' V₀
  let B : Set X := orbStar ⁻¹' Bstar
  have hW_open : IsOpen W := hV₀_open.preimage horbStar_cont
  have hB_closed : IsClosed B := hBstar_closed.preimage horbStar_cont
  have hB_tower : IsTower T (4 * Q + 1) B := by
    intro j hj1 hj2
    rw [Set.disjoint_left]
    rintro x hxB ⟨y, hyB, rfl⟩
    have h1 : (σZ : Zstar → Zstar)^[j] (orbStar y) = orbStar ((T : X → X)^[j] y) := by
      rw [← zpow_apply_iterate, ← zpow_apply_iterate, horbStar_zpow]
    exact Set.disjoint_left.mp (hBstar_tower j hj1 hj2) hxB ⟨orbStar y, hyB, h1⟩
  have hξ_lin : ∀ (m₀ : ℕ) (x : X), x ∉ orbitThickening T W m₀ →
      ∀ i : ℤ, |i| ≤ (m₀ : ℤ) → ξ ((T ^ i) x) = ξ x + (i : ℝ) := by
    intro m₀ x hx i hi
    have hnotV₀ : orbStar x ∉ orbitThickening σZ V₀ m₀ := by
      rw [mem_orbitThickening_iff]
      rintro ⟨u, hu, huV₀⟩
      apply hx
      rw [mem_orbitThickening_iff]
      exact ⟨u, hu, by change orbStar ((T ^ u) x) ∈ V₀; rwa [← horbStar_zpow]⟩
    have h1 := hξstar_lin m₀ (orbStar x) hnotV₀ i hi
    rwa [horbStar_zpow] at h1
  -- Step 5: Synchronization tolerance 0 < δ < τ / 2 (6.2).
  have hρ_sync : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z₁ z₂ : Zstar, dist z₁ z₂ < ρ →
      |ξstar z₁ - ξstar z₂| < 1 / 4 ∧ (z₁ ∈ V₀ → z₂ ∈ Bstar) := by
    have huc := CompactSpace.uniformContinuous_of_continuous hξstar_cont
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_mod⟩ := Metric.uniformContinuous_iff.mp huc (1 / 4) (by norm_num)
    -- Positive separation between {z | 2/3 ≤ ψV z} and Bstarᶜ = {z | ψV z < 1/3}.
    have hucψ := CompactSpace.uniformContinuous_of_continuous ψV.continuous
    obtain ⟨ρ₂, hρ₂_pos, hρ₂_mod⟩ := Metric.uniformContinuous_iff.mp hucψ (1 / 3) (by norm_num)
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, fun z₁ z₂ hd => ⟨?_, ?_⟩⟩
    · simpa [Real.dist_eq] using hρ₁_mod (lt_of_lt_of_le hd (min_le_left _ _))
    · intro hz₁
      have hψd : |ψV z₁ - ψV z₂| < 1 / 3 := by
        simpa [Real.dist_eq] using hρ₂_mod (lt_of_lt_of_le hd (min_le_right _ _))
      have h1 : (2 : ℝ) / 3 < ψV z₁ := hz₁
      change (1 : ℝ) / 3 ≤ ψV z₂
      linarith [(abs_lt.mp hψd).2]
  obtain ⟨ρ_sync, hρ_sync_pos, hρ_sync_prop⟩ := hρ_sync
  obtain ⟨δ_cs, hδ_cs_pos, hδ_cs_prop⟩ := exists_coord_tol_cubeShift d hρ_sync_pos
  let δ : ℝ := min (τ / 3) (δ_cs / 3)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_τ2 : δ < τ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsync : ∀ (g : X → Fin d → unitInterval),
      (∀ (x : X) (j : Fin d), |(g x j : ℝ) - (fstar x j : ℝ)| < δ) →
      ∀ (x y : X), orbitRecord T g x = orbitRecord T g y →
      ∀ u : ℤ, |ξ ((T ^ u) x) - ξ ((T ^ u) y)| < 1 / 4 ∧
        ((T ^ u) x ∈ W → (T ^ u) y ∈ B) := by
    intro g hg_near x y hfib u
    have hdist_lt : dist (orbStar ((T ^ u) x)) (orbStar ((T ^ u) y)) < ρ_sync := by
      refine hδ_cs_prop (orbitRecord T fstar ((T ^ u) x)) (orbitRecord T fstar ((T ^ u) y)) ?_
      intro k j
      change |(fstar ((T ^ k) ((T ^ u) x)) j : ℝ) - (fstar ((T ^ k) ((T ^ u) y)) j : ℝ)| < δ_cs
      have hg_eq : g ((T ^ k) ((T ^ u) x)) j = g ((T ^ k) ((T ^ u) y)) j := by
        have h1 := congrFun (congrFun (congrArg CubeShift.val hfib) (k + u)) j
        dsimp only [orbitRecord] at h1
        simpa only [zpow_add, Homeomorph.mul_apply] using h1
      have h1 := hg_near ((T ^ k) ((T ^ u) x)) j
      have h2 := hg_near ((T ^ k) ((T ^ u) y)) j
      have htri : |(fstar ((T ^ k) ((T ^ u) x)) j : ℝ) - (fstar ((T ^ k) ((T ^ u) y)) j : ℝ)| ≤
          |(fstar ((T ^ k) ((T ^ u) x)) j : ℝ) - (g ((T ^ k) ((T ^ u) x)) j : ℝ)| +
          |(g ((T ^ k) ((T ^ u) y)) j : ℝ) - (fstar ((T ^ k) ((T ^ u) y)) j : ℝ)| := by
        rw [← hg_eq]
        simpa [sub_add_sub_cancel] using abs_add_le
          ((fstar ((T ^ k) ((T ^ u) x)) j : ℝ) - (g ((T ^ k) ((T ^ u) x)) j : ℝ))
          ((g ((T ^ k) ((T ^ u) x)) j : ℝ) - (fstar ((T ^ k) ((T ^ u) y)) j : ℝ))
      rw [abs_sub_comm (fstar _ j : ℝ) (g _ j : ℝ)] at htri
      have hδ_le : δ ≤ δ_cs / 3 := min_le_right _ _
      linarith
    exact hρ_sync_prop _ _ hdist_lt
  -- Step 6: Ordinary families from Lemma 4.1 on H_q = [-4, q + 4].
  let Dblk : Fin 1 → ℕ := fun _ => Dn
  let ublk : (j : Fin 1) → X → Fin (Dblk j) → ℝ := fun _ x c => (w x c : ℝ)
  have hublk_cont : ∀ j : Fin 1, Continuous (ublk j) := fun _ =>
    continuous_pi fun c => continuous_subtype_val.comp ((continuous_apply c).comp hw_cont)
  let ablk : Fin 1 → ℤ := fun _ => -4
  let bblk : Fin 1 → ℤ := fun _ => (q : ℤ) + 4
  have hablk : ∀ j : Fin 1, ablk j ≤ bblk j := fun _ => by dsimp [ablk, bblk]; omega
  let QH := CoordQuotient T ublk ablk bblk
  have : CompactSpace QH := CoordQuotient.compactSpace T hublk_cont ablk bblk
  let πH : UnitSuspension T → QH := CoordQuotient.proj T ublk ablk bblk
  have hπH_cont : Continuous πH := CoordQuotient.continuous_proj T hublk_cont ablk bblk
  have hπH_surj : Function.Surjective πH := CoordQuotient.proj_surjective T ublk ablk bblk
  -- HasCoverDimLE QH vq from Lemma 4.1 + Proposition 4.2(ii) at t = q + 9.
  have hQH_dim : HasCoverDimLE QH vq := by
    obtain ⟨mq, hmq_le, hmq_poly⟩ := hw_poly (q + 9) (by omega)
    let fLin : (Fin (q + 9) × Fin Dn → ℝ) →ₗ[ℝ] (BlockIdx Dblk ablk bblk → ℝ) :=
      { toFun := fun v ⟨j, k, c⟩ => v (⟨k.val, by
          have hk := k.isLt; dsimp [ablk, bblk] at hk; omega⟩, c)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange_eq : Set.range (fullWord T ublk ablk bblk) =
        fLin.toAffineMap '' Set.range (fun x : X => fun p : Fin (q + 9) × Fin Dn =>
          (w ((T : X → X)^[p.1.val] x) p.2 : ℝ)) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, LinearMap.coe_toAffineMap]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨_, ⟨(T ^ (-4 : ℤ)) x, rfl⟩, ?_⟩
        funext ⟨j, k, c⟩
        dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, fullWord, ublk, ablk]
        have hstep : (T ^ ((-4 : ℤ) + (k.val : ℤ))) x = (T : X → X)^[k.val] ((T ^ (-4 : ℤ)) x) := by
          rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add, add_comm]
        rw [hstep]
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨(T ^ (4 : ℤ)) x, ?_⟩
        funext ⟨j, k, c⟩
        dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, fullWord, ublk, ablk]
        have hstep : (T ^ ((-4 : ℤ) + (k.val : ℤ))) ((T ^ (4 : ℤ)) x) = (T : X → X)^[k.val] x := by
          rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
          have hexp : (-4 : ℤ) + (k.val : ℤ) + 4 = (k.val : ℤ) := by ring
          rw [hexp]
        rw [hstep]
    have hfull_poly : InFiniteUnionPolytopes mq (Set.range (fullWord T ublk ablk bblk)) := by
      rw [hrange_eq]; exact hmq_poly.image_affine fLin.toAffineMap
    have hdim1 : HasCoverDimLE QH (mq + 1) :=
      CoordQuotient.hasCoverDimLE_of_polytopes T hublk_cont ablk bblk hsum hfull_poly
    have hmq_le_vq : mq + 1 ≤ vq := by
      have h1 : mq ≤ Nat.ceil (a * ((q : ℝ) + 9) + Cstar) := by
        exact Nat.le_ceil _ |> fun h => Nat.cast_le.mp (le_trans (by exact_mod_cast hmq_le) h)
      dsimp [vq]; omega
    exact hasCoverDimLE_mono hmq_le_vq hdim1
  -- Linear interpolation of fstar on UnitSuspension T, and path maps on [-1, q + 2].
  let fstarRaw : X → Fin d → ℝ := fun x j => (fstar x j : ℝ)
  have hfstarRaw_cont : Continuous fstarRaw :=
    continuous_pi fun j => continuous_subtype_val.comp ((continuous_apply j).comp hfstar_cont)
  have hfstarRaw_eq : ∀ x y : X, w x = w y → fstarRaw x = fstarRaw y := fun x y h => by
    funext j; dsimp only [fstarRaw, fstar]
    exact congrArg (fun v => (Gstar v j : ℝ)) (Subtype.ext h)
  let fstarBar : UnitSuspension T → Fin d → ℝ := linInterp T fstarRaw
  have hfstarBar_cont : Continuous fstarBar := continuous_linInterp T hfstarRaw_cont
  let Itime := Set.Icc (-1 : ℝ) ((q : ℝ) + 2)
  let pathS : UnitSuspension T → C(Itime, UnitSuspension T) := fun y =>
    ⟨fun t => (suspensionFlow T).act t.1 y,
      (suspensionFlow T).continuous_act.comp (continuous_subtype_val.prodMk continuous_const)⟩
  let pathF : UnitSuspension T → C(Itime, Fin d → ℝ) := fun y =>
    ⟨fun t => fstarBar ((suspensionFlow T).act t.1 y),
      hfstarBar_cont.comp ((suspensionFlow T).continuous_act.comp (continuous_subtype_val.prodMk continuous_const))⟩
  have hpathS_cont : Continuous pathS := continuous_flowPathMap (suspensionFlow T) continuous_id
  have hpathF_cont : Continuous pathF := continuous_flowPathMap (suspensionFlow T) hfstarBar_cont
  -- Fibre diameter bounds for pathS (< ε / 8) and pathF (< δ / 200) on every πH-fibre!
  have hπH_fib : ∀ z₁ z₂ : UnitSuspension T, πH z₁ = πH z₂ →
      ∀ t : Itime, dist ((suspensionFlow T).act t.1 z₁) ((suspensionFlow T).act t.1 z₂) < ε / 16 ∧
        fstarBar ((suspensionFlow T).act t.1 z₁) = fstarBar ((suspensionFlow T).act t.1 z₂) := by
    intro z₁ z₂ hEq t
    obtain ⟨x₁, r₁, hr₁, rfl⟩ := UnitSuspension.exists_rep_Ico T z₁
    obtain ⟨x₂, r₂, hr₂, rfl⟩ := UnitSuspension.exists_rep_Ico T z₂
    have hr₁_Icc : r₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₁.1, le_of_lt hr₁.2⟩
    have hr₂_Icc : r₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₂.1, le_of_lt hr₂.2⟩
    dsimp only [πH] at hEq
    rw [CoordQuotient.proj_ofProd_Icc T ublk ablk bblk x₁ hr₁_Icc,
        CoordQuotient.proj_ofProd_Icc T ublk ablk bblk x₂ hr₂_Icc,
        CoordQuotient.ofPair_eq_iff] at hEq
    rcases hEq with ⟨_, hr_sub, he_sub⟩ | ⟨hr₁01, hr₂01, hglue⟩
    · have hr_eq : r₁ = r₂ := congrArg Subtype.val hr_sub
      subst hr_eq
      have hfull_eq : fullWord T ublk ablk bblk x₁ = fullWord T ublk ablk bblk x₂ := congrArg Subtype.val he_sub
      have hw_eq : ∀ j : ℤ, -4 ≤ j → j ≤ (q : ℤ) + 4 → w ((T ^ j) x₁) = w ((T ^ j) x₂) := by
        intro j hj1 hj2
        funext c
        apply Subtype.ext
        let k : ℕ := (j + 4).toNat
        have hk_cast : (k : ℤ) = j + 4 := Int.toNat_of_nonneg (by omega)
        have hk_lt : k < (bblk 0 - ablk 0).toNat + 1 := by dsimp [ablk, bblk]; omega
        have h1 := congrFun hfull_eq ⟨0, ⟨k, hk_lt⟩, c⟩
        dsimp only [fullWord, ublk, ablk] at h1
        rwa [show (-4 : ℤ) + (k : ℤ) = j by omega] at h1
      let m_t : ℤ := ⌊r₁ + t.1⌋
      let τ_t : ℝ := (r₁ + t.1) - (m_t : ℝ)
      have hτ_Icc : τ_t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (by linarith [Int.lt_floor_add_one (r₁ + t.1)])⟩
      have hm_lo : -1 ≤ m_t := Int.le_floor.mpr (by push_cast; linarith [hr₁.1, t.2.1])
      have hm_hi : m_t ≤ (q : ℤ) + 2 := by
        have h1 : (m_t : ℝ) < ((q : ℤ) + 3 : ℤ) := by
          push_cast; linarith [Int.floor_le (r₁ + t.1), hr₁.2, t.2.2]
        have h2 := Int.cast_lt.mp h1; omega
      have hact_eq : ∀ x : X, (suspensionFlow T).act t.1 (UnitSuspension.ofProd T (x, r₁)) =
          UnitSuspension.ofProd T ((T ^ m_t) x, τ_t) := fun x => by
        change UnitSuspension.ofProd T (x, r₁ + t.1) = UnitSuspension.ofProd T ((T ^ m_t) x, τ_t)
        rw [UnitSuspension.ofProd_eq_iff]; exact ⟨m_t, by dsimp [τ_t]; ring, rfl⟩
      rw [hact_eq x₁, hact_eq x₂]
      refine ⟨hθ_mod _ _ (hw_sep_θ _ _ (hw_eq m_t (by omega) (by omega))) τ_t hτ_Icc, ?_⟩
      dsimp only [fstarBar]
      rw [linInterp_ofProd_Icc T fstarRaw _ hτ_Icc, linInterp_ofProd_Icc T fstarRaw _ hτ_Icc]
      have h0 : fstarRaw ((T ^ m_t) x₁) = fstarRaw ((T ^ m_t) x₂) :=
        hfstarRaw_eq _ _ (hw_eq m_t (by omega) (by omega))
      have h1 : fstarRaw (T ((T ^ m_t) x₁)) = fstarRaw (T ((T ^ m_t) x₂)) := by
        have hstep : ∀ x : X, T ((T ^ m_t) x) = (T ^ (m_t + 1)) x := fun x => by
          rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
        rw [hstep, hstep]
        exact hfstarRaw_eq _ _ (hw_eq (m_t + 1) (by omega) (by omega))
      rw [h0, h1]
    · have hr₁0 : r₁ = 0 := hr₁01.resolve_right (ne_of_lt hr₁.2)
      have hr₂0 : r₂ = 0 := hr₂01.resolve_right (ne_of_lt hr₂.2)
      subst hr₁0; subst hr₂0
      simp only [↓reduceIte, dropLast_fullWord] at hglue
      have hw_eq : ∀ j : ℤ, -4 ≤ j → j ≤ (q : ℤ) + 3 → w ((T ^ j) x₁) = w ((T ^ j) x₂) := by
        intro j hj1 hj2
        funext c
        apply Subtype.ext
        let k : ℕ := (j + 4).toNat
        have hk_cast : (k : ℤ) = j + 4 := Int.toNat_of_nonneg (by omega)
        have hk_lt : k < (bblk 0 - ablk 0).toNat := by dsimp [ablk, bblk]; omega
        have h1 := congrFun hglue ⟨0, ⟨k, hk_lt⟩, c⟩
        dsimp only [shortWord, ublk, ablk] at h1
        rwa [show (-4 : ℤ) + (k : ℤ) = j by omega] at h1
      let m_t : ℤ := ⌊t.1⌋
      let τ_t : ℝ := t.1 - (m_t : ℝ)
      have hτ_Icc : τ_t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (by linarith [Int.lt_floor_add_one t.1])⟩
      have hm_lo : -1 ≤ m_t := Int.le_floor.mpr (by push_cast; exact t.2.1)
      have hm_hi : m_t ≤ (q : ℤ) + 2 := by
        have h1 : (m_t : ℝ) ≤ ((q : ℤ) + 2 : ℤ) := by push_cast; linarith [Int.floor_le t.1, t.2.2]
        exact Int.cast_le.mp h1
      have hact_eq : ∀ x : X, (suspensionFlow T).act t.1 (UnitSuspension.ofProd T (x, 0)) =
          UnitSuspension.ofProd T ((T ^ m_t) x, τ_t) := fun x => by
        change UnitSuspension.ofProd T (x, 0 + t.1) = UnitSuspension.ofProd T ((T ^ m_t) x, τ_t)
        rw [zero_add, UnitSuspension.ofProd_eq_iff]; exact ⟨m_t, by dsimp [τ_t]; ring, rfl⟩
      rw [hact_eq x₁, hact_eq x₂]
      refine ⟨hθ_mod _ _ (hw_sep_θ _ _ (hw_eq m_t (by omega) (by omega))) τ_t hτ_Icc, ?_⟩
      dsimp only [fstarBar]
      rw [linInterp_ofProd_Icc T fstarRaw _ hτ_Icc, linInterp_ofProd_Icc T fstarRaw _ hτ_Icc]
      have h0 : fstarRaw ((T ^ m_t) x₁) = fstarRaw ((T ^ m_t) x₂) :=
        hfstarRaw_eq _ _ (hw_eq m_t (by omega) (by omega))
      by_cases htop : m_t = (q : ℤ) + 2
      · have hτ0 : τ_t = 0 := by
          dsimp [τ_t]; rw [htop]; push_cast; linarith [Int.floor_le t.1, t.2.2, show (m_t : ℝ) = (q : ℝ) + 2 by rw [htop]; push_cast; rfl]
        simp [hτ0, h0]
      · have h1 : fstarRaw (T ((T ^ m_t) x₁)) = fstarRaw (T ((T ^ m_t) x₂)) := by
          have hstep : ∀ x : X, T ((T ^ m_t) x) = (T ^ (m_t + 1)) x := fun x => by
            rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
          rw [hstep, hstep]
          exact hfstarRaw_eq _ _ (hw_eq (m_t + 1) (by omega) (by omega))
        rw [h0, h1]
  -- Apply Lemma 6.2 to pathS (< ε / 8) and pathF (< δ / 200) and refine to order ≤ vq.
  obtain ⟨U_S, hUS_cov, hUS_diam⟩ := exists_openCover_diam_preimage_lt hπH_cont hπH_surj hpathS_cont
    (by positivity : 0 < ε / 8) fun p => by
      have hle : Metric.diam (pathS '' (πH ⁻¹' {p})) ≤ ε / 16 := by
        refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
        rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
        rw [ContinuousMap.dist_le (by positivity)]
        intro t; exact le_of_lt (hπH_fib z₁ z₂ (hz₁.trans hz₂.symm) t).1
      linarith
  obtain ⟨U_F, hUF_cov, hUF_diam⟩ := exists_openCover_diam_preimage_lt hπH_cont hπH_surj hpathF_cont
    (by positivity : 0 < δ / 200) fun p => by
      have hle : Metric.diam (pathF '' (πH ⁻¹' {p})) ≤ 0 := by
        refine Metric.diam_le_of_forall_dist_le le_rfl ?_
        rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
        rw [ContinuousMap.dist_le le_rfl]
        intro t
        dsimp only [pathF, ContinuousMap.coe_mk]
        rw [(hπH_fib z₁ z₂ (hz₁.trans hz₂.symm) t).2, dist_self]
      linarith
  obtain ⟨UH, hUH_cov, hUH_ord, hUH_ref⟩ := exists_refined_cover_of_hasCoverDimLE hQH_dim
    (fun k : Fin 2 => if k.val = 0 then U_S else U_F)
    (fun k => by fin_cases k <;> [exact hUS_cov; exact hUF_cov])
  -- Apply Lemma 2.1 on QH with q * d families and pull back to UnitSuspension T.
  obtain ⟨CF_raw, hCF_dis, hCF_ref, hCF_cov⟩ := exists_disclosed_families_ind_ge hUH_cov (q * d)
  let eQD : Fin q × Fin d ≃ Fin (q * d) := finProdFinEquiv
  let Ffam : Fin q → Fin d → Finset (Set (UnitSuspension T)) := fun p j =>
    (CF_raw (eQD (p, j))).image fun C => πH ⁻¹' C
  have hF_props : ∀ p j, IsDisclosedFamily (Ffam p j) ∧
      (∀ F ∈ Ffam p j, ∃ C ∈ CF_raw (eQD (p, j)), IsClosed C ∧ F = πH ⁻¹' C) ∧
      (∀ y : UnitSuspension T, disclosedInd (Ffam p j) y = disclosedInd (CF_raw (eQD (p, j))) (πH y)) :=
    fun p j => isDisclosedFamily_preimage_surj hπH_cont hπH_surj (hCF_dis (eQD (p, j)))
  have hF_cov : ∀ y : UnitSuspension T,
      q * d ≤ vq + ∑ p : Fin q, ∑ j : Fin d, disclosedInd (Ffam p j) y := fun y => by
    have hsum : ∑ p : Fin q, ∑ j : Fin d, disclosedInd (Ffam p j) y =
        ∑ k : Fin (q * d), disclosedInd (CF_raw k) (πH y) := by
      simp_rw [fun p j => (hF_props p j).2.2 y]
      rw [← Finset.sum_product']
      exact Fintype.sum_equiv eQD _ _ fun _ => rfl
    rw [hsum]
    exact (hCF_cov (πH y)).trans (Nat.add_le_add_right hUH_ord _)
  -- Base diameter bounds on F ∈ Ffam p j.
  have hF_diam_base : ∀ p j, ∀ F ∈ Ffam p j, ∀ t ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2),
      Metric.diam ((suspensionFlow T).act t '' F) < ε / 8 ∧
      Metric.diam (fstarBar '' ((suspensionFlow T).act t '' F)) < δ / 200 := by
    intro p j F hF t ht
    obtain ⟨C, hC, _, rfl⟩ := (hF_props p j).2.1 F hF
    obtain ⟨uH, huH, hCuH⟩ := hCF_ref (eQD (p, j)) C hC
    obtain ⟨uS, huS, huHS⟩ := hUH_ref ⟨0, by omega⟩ uH huH
    obtain ⟨uF, huF, huHF⟩ := hUH_ref ⟨1, by omega⟩ uH huH
    have hbdS : Bornology.IsBounded (pathS '' (πH ⁻¹' uS)) :=
      (isCompact_univ.image hpathS_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
    have hbdF : Bornology.IsBounded (pathF '' (πH ⁻¹' uF)) :=
      (isCompact_univ.image hpathF_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
    constructor
    · refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_) (hUS_diam uS huS)
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      have h1 : dist (pathS z₁) (pathS z₂) ≤ Metric.diam (pathS '' (πH ⁻¹' uS)) :=
        Metric.dist_le_diam_of_mem hbdS ⟨z₁, huHS (hCuH hz₁), rfl⟩ ⟨z₂, huHS (hCuH hz₂), rfl⟩
      exact (ContinuousMap.dist_le Metric.diam_nonneg).mp h1 ⟨t, ht⟩
    · refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_) (hUF_diam uF huF)
      rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ _ ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩
      have h1 : dist (pathF z₁) (pathF z₂) ≤ Metric.diam (pathF '' (πH ⁻¹' uF)) :=
        Metric.dist_le_diam_of_mem hbdF ⟨z₁, huHF (hCuH hz₁), rfl⟩ ⟨z₂, huHF (hCuH hz₂), rfl⟩
      exact (ContinuousMap.dist_le Metric.diam_nonneg).mp h1 ⟨t, ht⟩
  -- Choose 0 < σ ≤ 1 so thickenings remain disjoint and satisfy (6.3).
  have hgap_F : ∃ dF : ℝ, 0 < dF ∧ ∀ (p : Fin q) (j : Fin d),
      ∀ F₁ ∈ Ffam p j, ∀ F₂ ∈ Ffam p j, F₁ ≠ F₂ → ∀ z₁ ∈ F₁, ∀ z₂ ∈ F₂, dF ≤ dist z₁ z₂ := by
    have h1 : ∀ pj : Fin q × Fin d, ∃ d0 : ℝ, 0 < d0 ∧
        ∀ F₁ ∈ Ffam pj.1 pj.2, ∀ F₂ ∈ Ffam pj.1 pj.2, F₁ ≠ F₂ → ∀ z₁ ∈ F₁, ∀ z₂ ∈ F₂, d0 ≤ dist z₁ z₂ :=
      fun pj => exists_pos_gap_disclosed (hF_props pj.1 pj.2).1
        (fun F hF => ((hF_props pj.1 pj.2).1.1 F hF).1.isCompact)
    choose d0 hd0_pos hd0_le using h1
    let Sd : Finset ℝ := insert 1 (Finset.univ.image d0)
    let dF : ℝ := Sd.min' (Finset.insert_nonempty _ _)
    refine ⟨dF, ?_, fun p j F₁ hF₁ F₂ hF₂ hne z₁ hz₁ z₂ hz₂ => ?_⟩
    · rw [Finset.lt_min'_iff]; intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact one_pos
      · rcases Finset.mem_image.mp hv' with ⟨pj, _, rfl⟩; exact hd0_pos pj
    · exact (Finset.min'_le Sd _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (p, j))))).trans
        (hd0_le (p, j) F₁ hF₁ F₂ hF₂ hne z₁ hz₁ z₂ hz₂)
  obtain ⟨dF, hdF_pos, hdF_le⟩ := hgap_F
  have hfBar_uc := CompactSpace.uniformContinuous_of_continuous hfstarBar_cont
  obtain ⟨ρ_fBar, hρ_fBar_pos, hρ_fBar_mod⟩ := Metric.uniformContinuous_iff.mp hfBar_uc (δ / 200) (by positivity)
  obtain ⟨σ₀, hσ₀_pos, _, hσ₀_mod⟩ := (suspensionFlow T).exists_time_modulus
    (lt_min (lt_min (by positivity : 0 < dF / 3) (by positivity : 0 < ε / 4)) hρ_fBar_pos)
  let σ : ℝ := min 1 (σ₀ / 2)
  have hσ_pos : 0 < σ := lt_min one_pos (half_pos hσ₀_pos)
  have hσ_le1 : σ ≤ 1 := min_le_left _ _
  have hσ_lt_σ₀ : σ < σ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hσ₀_pos)
  have hF_thick_disj : ∀ (p : Fin q) (j : Fin d), ∀ F₁ ∈ Ffam p j, ∀ F₂ ∈ Ffam p j, F₁ ≠ F₂ →
      Disjoint (flowThickening (suspensionFlow T) σ F₁) (flowThickening (suspensionFlow T) σ F₂) := by
    intro p j F₁ hF₁ F₂ hF₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases Set.mem_iUnion₂.mp hy₁ with ⟨s₁, hs₁, z₁, hz₁, rfl⟩
    rcases Set.mem_iUnion₂.mp hy₂ with ⟨s₂, hs₂, z₂, hz₂, hEq⟩
    have hd1 : dist z₁ ((suspensionFlow T).act s₁ z₁) < dF / 3 :=
      lt_of_lt_of_le (hσ₀_mod s₁ (lt_of_le_of_lt (abs_le.mpr hs₁) hσ_lt_σ₀) z₁)
        ((min_le_left _ _).trans (min_le_left _ _))
    have hd2 : dist z₂ ((suspensionFlow T).act s₂ z₂) < dF / 3 :=
      lt_of_lt_of_le (hσ₀_mod s₂ (lt_of_le_of_lt (abs_le.mpr hs₂) hσ_lt_σ₀) z₂)
        ((min_le_left _ _).trans (min_le_left _ _))
    rw [hEq, dist_comm] at hd2
    have htri := dist_triangle z₁ ((suspensionFlow T).act s₁ z₁) z₂
    have hsep := hdF_le p j F₁ hF₁ F₂ hF₂ hne z₁ hz₁ z₂ hz₂
    linarith only [hd1, hd2, htri, hsep, hdF_pos]
  have hF_thick_diam : ∀ p j, ∀ F ∈ Ffam p j, ∀ t ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2),
      Metric.diam ((suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F) < ε ∧
      Metric.diam (fstarBar '' ((suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F)) < δ / 50 := by
    intro p j F hF t ht
    obtain ⟨hbaseS, hbaseF⟩ := hF_diam_base p j F hF t ht
    have hbdS : Bornology.IsBounded ((suspensionFlow T).act t '' F) :=
      isCompact_univ.isBounded.subset (Set.subset_univ _)
    have hbdF : Bornology.IsBounded (fstarBar '' ((suspensionFlow T).act t '' F)) :=
      (isCompact_univ.image hfstarBar_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
    have hcomm : ∀ (s : ℝ) (z : UnitSuspension T),
        (suspensionFlow T).act t ((suspensionFlow T).act s z) =
          (suspensionFlow T).act s ((suspensionFlow T).act t z) := fun s z => by
      rw [← (suspensionFlow T).map_add, ← (suspensionFlow T).map_add, add_comm]
    constructor
    · have hle : Metric.diam ((suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F) ≤
          5 * ε / 8 := by
        refine Metric.diam_le_of_forall_dist_le (by linarith only [hε_pos]) ?_
        rintro _ ⟨_, hy₁, rfl⟩ _ ⟨_, hy₂, rfl⟩
        rcases Set.mem_iUnion₂.mp hy₁ with ⟨s₁, hs₁, z₁, hz₁, rfl⟩
        rcases Set.mem_iUnion₂.mp hy₂ with ⟨s₂, hs₂, z₂, hz₂, rfl⟩
        rw [hcomm s₁ z₁, hcomm s₂ z₂]
        have hd1 : dist ((suspensionFlow T).act t z₁) ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁)) < ε / 4 :=
          lt_of_lt_of_le (hσ₀_mod s₁ (lt_of_le_of_lt (abs_le.mpr hs₁) hσ_lt_σ₀) _)
            ((min_le_left _ _).trans (min_le_right _ _))
        have hd2 : dist ((suspensionFlow T).act t z₂) ((suspensionFlow T).act s₂ ((suspensionFlow T).act t z₂)) < ε / 4 :=
          lt_of_lt_of_le (hσ₀_mod s₂ (lt_of_le_of_lt (abs_le.mpr hs₂) hσ_lt_σ₀) _)
            ((min_le_left _ _).trans (min_le_right _ _))
        have hd12 : dist ((suspensionFlow T).act t z₁) ((suspensionFlow T).act t z₂) < ε / 8 :=
          lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbdS ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩) hbaseS
        have htri : dist ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁))
            ((suspensionFlow T).act s₂ ((suspensionFlow T).act t z₂)) ≤
            dist ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁)) ((suspensionFlow T).act t z₁) +
            dist ((suspensionFlow T).act t z₁) ((suspensionFlow T).act t z₂) +
            dist ((suspensionFlow T).act t z₂) ((suspensionFlow T).act s₂ ((suspensionFlow T).act t z₂)) := by
          linarith only [dist_triangle ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁))
            ((suspensionFlow T).act t z₂) ((suspensionFlow T).act s₂ ((suspensionFlow T).act t z₂)),
            dist_triangle ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁))
            ((suspensionFlow T).act t z₁) ((suspensionFlow T).act t z₂)]
        rw [dist_comm] at hd1
        linarith only [hd1, hd2, hd12, htri]
      linarith only [hle, hε_pos]
    · have hle : Metric.diam (fstarBar '' ((suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F)) ≤
          3 * δ / 200 := by
        refine Metric.diam_le_of_forall_dist_le (by linarith only [hδ_pos]) ?_
        rintro _ ⟨_, ⟨_, hy₁, rfl⟩, rfl⟩ _ ⟨_, ⟨_, hy₂, rfl⟩, rfl⟩
        rcases Set.mem_iUnion₂.mp hy₁ with ⟨s₁, hs₁, z₁, hz₁, rfl⟩
        rcases Set.mem_iUnion₂.mp hy₂ with ⟨s₂, hs₂, z₂, hz₂, rfl⟩
        rw [hcomm s₁ z₁, hcomm s₂ z₂]
        have hd1 : dist (fstarBar ((suspensionFlow T).act t z₁))
            (fstarBar ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁))) < δ / 200 :=
          hρ_fBar_mod (lt_of_lt_of_le (hσ₀_mod s₁ (lt_of_le_of_lt (abs_le.mpr hs₁) hσ_lt_σ₀) _) (min_le_right _ _))
        have hd2 : dist (fstarBar ((suspensionFlow T).act t z₂))
            (fstarBar ((suspensionFlow T).act s₂ ((suspensionFlow T).act t z₂))) < δ / 200 :=
          hρ_fBar_mod (lt_of_lt_of_le (hσ₀_mod s₂ (lt_of_le_of_lt (abs_le.mpr hs₂) hσ_lt_σ₀) _) (min_le_right _ _))
        have hd12 : dist (fstarBar ((suspensionFlow T).act t z₁)) (fstarBar ((suspensionFlow T).act t z₂)) < δ / 200 :=
          lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbdF ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩) hbaseF
        have htri : dist (fstarBar ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁)))
            (fstarBar ((suspensionFlow T).act s₂ ((suspensionFlow T).act t z₂))) ≤
            dist (fstarBar ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁))) (fstarBar ((suspensionFlow T).act t z₁)) +
            dist (fstarBar ((suspensionFlow T).act t z₁)) (fstarBar ((suspensionFlow T).act t z₂)) +
            dist (fstarBar ((suspensionFlow T).act t z₂)) (fstarBar ((suspensionFlow T).act s₂ ((suspensionFlow T).act t z₂))) := by
          linarith only [dist_triangle (fstarBar ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁)))
            (fstarBar ((suspensionFlow T).act t z₂)) (fstarBar ((suspensionFlow T).act s₂ ((suspensionFlow T).act t z₂))),
            dist_triangle (fstarBar ((suspensionFlow T).act s₁ ((suspensionFlow T).act t z₁)))
            (fstarBar ((suspensionFlow T).act t z₁)) (fstarBar ((suspensionFlow T).act t z₂))]
        rw [dist_comm] at hd1
        linarith only [hd1, hd2, hd12, htri]
      linarith only [hle, hδ_pos]
  -- Instantiate Section 5 ordinary pieces and Lemma 5.1 gap cover!
  obtain ⟨Jall, J_fam, I_fam, γ, D_fam, hγ_pos, hJall_dis, hJall_props, hJfam_disj, hJfam_union,
      _, hJfam_hit, hIfam_dis, _, hIfam_coset, hγ_I, hγ_J, hD_dis, hD_mem_iff, hD_thick⟩ :=
    exists_ordinary_pieces_and_gap T hq3 hQ_ge hd hσ_pos hσ_le1 hM_pos hW_open hξ_cont hξ_bdd
      Ffam (fun p j => (hF_props p j).1)
  obtain ⟨Hgap, hHgap_cov, hHgap_sep⟩ :=
    exists_gap_cover_of_disclosed_families T hublk_cont ablk bblk hablk q hσ_pos hσ_le1
      (fun k : Fin (q * d) => Ffam (eQD.symm k).1 (eQD.symm k).2)
      (fun k => (hF_props _ _).1)
      (fun k F hF => by
        obtain ⟨C, _, hCcl, hEq⟩ := (hF_props _ _).2.1 F hF
        exact ⟨C, hCcl, hEq⟩)
      (fun k F₁ hF₁ F₂ hF₂ hne => hF_thick_disj _ _ F₁ hF₁ F₂ hF₂ hne)
  let aGap : Fin 1 → ℤ := fun j => ablk j - (q : ℤ) - 2
  let bGap : Fin 1 → ℤ := fun j => bblk j + 2
  let lam : X → BlockIdx Dblk aGap bGap → ℝ := fullWord T ublk aGap bGap
  have hlam_cont : Continuous lam := continuous_fullWord T hublk_cont aGap bGap
  let lamR : X → Set.range lam := fun x => ⟨lam x, ⟨x, rfl⟩⟩
  let Gcov : Finset (Set X) := Hgap.image fun h => lamR ⁻¹' h
  have hGcov_gap : ∀ G ∈ Gcov, ∀ t ∈ Set.Icc (0 : ℝ) (q : ℝ), ∀ (p : Fin q) (j : Fin d),
      ∀ F₁ ∈ Ffam p j, ∀ F₂ ∈ Ffam p j,
        (∃ x₁ ∈ G, UnitSuspension.zeroSection T x₁ ∈
          (suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F₁) →
        (∃ x₂ ∈ G, UnitSuspension.zeroSection T x₂ ∈
          (suspensionFlow T).act t '' flowThickening (suspensionFlow T) σ F₂) →
        F₁ = F₂ := by
    intro G hG t ht p j F₁ hF₁ F₂ hF₂ h1 h2
    rcases Finset.mem_image.mp hG with ⟨h, hh, rfl⟩
    let k : Fin (q * d) := eQD (p, j)
    have hF₁' : F₁ ∈ Ffam (eQD.symm k).1 (eQD.symm k).2 := by simpa [k] using hF₁
    have hF₂' : F₂ ∈ Ffam (eQD.symm k).1 (eQD.symm k).2 := by simpa [k] using hF₂
    exact hHgap_sep h hh t ht k F₁ hF₁' F₂ hF₂' h1 h2
  -- Step 7: Exceptional families via Λ(x) = (w^{[-q - 6, Q + q + 6]}(x), ξ(x)).
  let Llen : ℕ := Q + 2 * q + 13
  let Λword : X → Fin Llen × Fin Dn → ℝ := fun x p =>
    (w ((T ^ (-(q : ℤ) - 6 + (p.1.val : ℤ))) x) p.2 : ℝ)
  have hΛword_cont : Continuous Λword := continuous_pi fun p =>
    continuous_subtype_val.comp ((continuous_apply p.2).comp (hw_cont.comp (T ^ _).continuous))
  let Λ : X → (Fin Llen × Fin Dn → ℝ) × ℝ := fun x => (Λword x, ξ x)
  have hΛ_cont : Continuous Λ := hΛword_cont.prodMk hξ_cont
  let PΛ := Set.range Λ
  have hPΛ_comp : IsCompact PΛ := by simpa only [PΛ, Set.image_univ] using isCompact_univ.image hΛ_cont
  have : CompactSpace PΛ := isCompact_iff_compactSpace.mp hPΛ_comp
  let πΛ : X → PΛ := fun x => ⟨Λ x, ⟨x, rfl⟩⟩
  have hπΛ_cont : Continuous πΛ := hΛ_cont.subtype_mk _
  have hπΛ_surj : Function.Surjective πΛ := fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩
  -- Covering dimension HasCoverDimLE PΛ vW.
  have hPΛ_dim : HasCoverDimLE PΛ vW := by
    obtain ⟨mW, hmW_le, hmW_poly⟩ := hw_poly Llen (by dsimp [Llen]; omega)
    have hrange_w : Set.range Λword = Set.range (fun x : X => fun p : Fin Llen × Fin Dn =>
        (w ((T : X → X)^[p.1.val] x) p.2 : ℝ)) := by
      ext y; simp only [Set.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨(T ^ (-(q : ℤ) - 6)) x, ?_⟩
        funext p; dsimp only [Λword]
        have hstep : (T ^ (-(q : ℤ) - 6 + (p.1.val : ℤ))) x = (T : X → X)^[p.1.val] ((T ^ (-(q : ℤ) - 6)) x) := by
          rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add, add_comm]
        rw [hstep]
      · rintro ⟨x, rfl⟩
        refine ⟨(T ^ ((q : ℤ) + 6)) x, ?_⟩
        funext p; dsimp only [Λword]
        have hstep : (T ^ (-(q : ℤ) - 6 + (p.1.val : ℤ))) ((T ^ ((q : ℤ) + 6)) x) = (T : X → X)^[p.1.val] x := by
          rw [← zpow_apply_iterate, ← Homeomorph.mul_apply, ← zpow_add]
          have hexp : -(q : ℤ) - 6 + (p.1.val : ℤ) + ((q : ℤ) + 6) = (p.1.val : ℤ) := by ring
          rw [hexp]
        rw [hstep]
    have hW_comp : IsCompact (Set.range Λword) := by
      simpa only [Set.image_univ] using isCompact_univ.image hΛword_cont
    have : CompactSpace (Set.range Λword) := isCompact_iff_compactSpace.mp hW_comp
    have hW_dim : HasCoverDimLE (Set.range Λword) mW :=
      (hrange_w ▸ hmW_poly).hasCoverDimLE hsum hW_comp
    have hProd_dim : HasCoverDimLE (Set.range Λword × Set.Icc (-M) M) (mW + 1) :=
      hasCoverDimLE_prod_Icc hW_dim (by linarith)
    let embΛ : PΛ → Set.range Λword × Set.Icc (-M) M := fun p =>
      (⟨p.1.1, by rcases p.2 with ⟨x, hx⟩; exact ⟨x, congrArg Prod.fst hx⟩⟩,
       ⟨p.1.2, by
          rcases p.2 with ⟨x, hx⟩
          have h2 : p.1.2 = ξ x := (congrArg Prod.snd hx).symm
          rw [h2]; have hb := abs_lt.mp (hξ_bdd x); exact ⟨le_of_lt hb.1, le_of_lt hb.2⟩⟩)
    have hembΛ_cont : Continuous embΛ :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hembΛ_inj : Function.Injective embΛ := fun p₁ p₂ hEq => by
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hEq))
        (congrArg Subtype.val (congrArg Prod.snd hEq))
    have hImg_cl : IsClosed (Set.range embΛ) := by
      simpa only [Set.image_univ] using (isCompact_univ.image hembΛ_cont).isClosed
    have : CompactSpace (Set.range embΛ) := isCompact_iff_compactSpace.mp hImg_cl.isCompact
    let hHomeo : PΛ ≃ₜ Set.range embΛ :=
      (hembΛ_cont.subtype_mk (fun p => Set.mem_range_self p)).homeoOfEquivCompactToT2
        (f := Equiv.ofInjective embΛ hembΛ_inj)
    have hdim_sub : HasCoverDimLE PΛ (mW + 1) :=
      hasCoverDimLE_of_homeomorph hHomeo (hasCoverDimLE_subset hProd_dim (Set.range embΛ))
    have hmW_le_vW : mW + 1 ≤ vW := by
      have h1 : mW ≤ Nat.ceil (a * ((Q : ℝ) + 2 * (q : ℝ) + 13) + Cstar) := by
        have hcast : (Llen : ℝ) = (Q : ℝ) + 2 * (q : ℝ) + 13 := by dsimp [Llen]; push_cast; ring
        rw [hcast] at hmW_le
        exact Nat.cast_le.mp (le_trans hmW_le (Nat.le_ceil _))
      dsimp [vW]; omega
    exact hasCoverDimLE_mono hmW_le_vW hdim_sub
  -- On every πΛ-fibre: ξ is constant, w(T^b ·) is constant (0 ≤ b ≤ Q), and lam(T^i ·) is constant (0 ≤ i < Q).
  have hπΛ_w : ∀ {x₁ x₂ : X}, πΛ x₁ = πΛ x₂ → ∀ j : ℤ, -(q : ℤ) - 6 ≤ j → j ≤ (Q : ℤ) + (q : ℤ) + 6 →
      w ((T ^ j) x₁) = w ((T ^ j) x₂) := by
    intro x₁ x₂ hEq j hj1 hj2
    have h1 : Λword x₁ = Λword x₂ := congrArg Prod.fst (congrArg Subtype.val hEq)
    funext c; apply Subtype.ext
    let k : ℕ := (j + (q : ℤ) + 6).toNat
    have hk_cast : (k : ℤ) = j + (q : ℤ) + 6 := Int.toNat_of_nonneg (by omega)
    have hk_lt : k < Llen := by dsimp [Llen]; omega
    have h2 := congrFun h1 (⟨k, hk_lt⟩, c)
    dsimp only [Λword] at h2
    rwa [show -(q : ℤ) - 6 + (k : ℤ) = j by omega] at h2
  -- Build open covers on PΛ via Lemma 6.2 (for zeroSection∘T^b, fstarRaw∘T^b, ξ) and gap pullbacks!
  have hcov_zSec : ∀ b : Fin (Q + 1), ∃ U : Finset (Set PΛ), IsFiniteOpenCover U ∧
      ∀ u ∈ U, Metric.diam ((fun x => UnitSuspension.zeroSection T ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' u)) < ε := by
    intro b
    refine exists_openCover_diam_preimage_lt hπΛ_cont hπΛ_surj
      ((UnitSuspension.continuous_zeroSection T).comp (T ^ (b.val : ℤ)).continuous) hε_pos fun p => ?_
    change Metric.diam ((fun x => UnitSuspension.zeroSection T ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' {p})) < ε
    have hle : Metric.diam ((fun x => UnitSuspension.zeroSection T ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' {p})) ≤ ε / 16 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have hwEq : w ((T ^ (b.val : ℤ)) x₁) = w ((T ^ (b.val : ℤ)) x₂) :=
        hπΛ_w (hx₁.trans hx₂.symm) (b.val : ℤ) (by omega) (by omega)
      exact le_of_lt (hθ_mod _ _ (hw_sep_θ _ _ hwEq) 0 ⟨le_rfl, zero_le_one⟩)
    linarith
  have hcov_fstar : ∀ b : Fin (Q + 1), ∃ U : Finset (Set PΛ), IsFiniteOpenCover U ∧
      ∀ u ∈ U, Metric.diam ((fun x => fstarRaw ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' u)) < δ / 50 := by
    intro b
    refine exists_openCover_diam_preimage_lt hπΛ_cont hπΛ_surj
      (hfstarRaw_cont.comp (T ^ (b.val : ℤ)).continuous) (by positivity) fun p => ?_
    change Metric.diam ((fun x => fstarRaw ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' {p})) < δ / 50
    have hle : Metric.diam ((fun x => fstarRaw ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' {p})) ≤ 0 := by
      refine Metric.diam_le_of_forall_dist_le le_rfl ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have hwEq : w ((T ^ (b.val : ℤ)) x₁) = w ((T ^ (b.val : ℤ)) x₂) :=
        hπΛ_w (hx₁.trans hx₂.symm) (b.val : ℤ) (by omega) (by omega)
      have hfEq : fstarRaw ((T ^ (b.val : ℤ)) x₁) = fstarRaw ((T ^ (b.val : ℤ)) x₂) :=
        hfstarRaw_eq _ _ hwEq
      dsimp only
      rw [hfEq, dist_self]
    linarith
  obtain ⟨Uξ, hUξ_cov, hUξ_diam⟩ := exists_openCover_diam_preimage_lt hπΛ_cont hπΛ_surj hξ_cont hγ_pos fun p => by
    have hle : Metric.diam (ξ '' (πΛ ⁻¹' {p})) ≤ 0 := by
      refine Metric.diam_le_of_forall_dist_le le_rfl ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have hξEq : ξ x₁ = ξ x₂ := congrArg Prod.snd (congrArg Subtype.val (hx₁.trans hx₂.symm))
      rw [hξEq, dist_self]
    linarith
  -- Continuous projection projLam i : PΛ → Set.range lam satisfying projLam i (πΛ x) = lamR (T^i x).
  have hcov_gap : ∀ i : Fin Q, ∃ U : Finset (Set PΛ), IsFiniteOpenCover U ∧
      ∀ u ∈ U, ∃ G ∈ Gcov, (((T ^ (i.val : ℤ) : X ≃ₜ X) : X → X) '' (πΛ ⁻¹' u)) ⊆ G := by
    intro i
    let extract : (Fin Llen × Fin Dn → ℝ) → (BlockIdx Dblk aGap bGap → ℝ) := fun v ⟨_, k, c⟩ =>
      v (⟨k.val + i.val, by
        have hk := k.isLt; dsimp [aGap, bGap, ablk, bblk, Llen] at hk ⊢; omega⟩, c)
    have hextract_cont : Continuous extract := continuous_pi fun ⟨_, k, c⟩ => continuous_apply _
    have hextract_eq : ∀ x : X, extract (Λword x) = lam ((T ^ (i.val : ℤ)) x) := fun x => by
      funext ⟨_, k, c⟩
      dsimp only [extract, Λword, lam, fullWord, ublk, aGap, ablk]
      have hstep : (T ^ (-(q : ℤ) - 6 + ((k.val + i.val : ℕ) : ℤ))) x =
          (T ^ ((-4 : ℤ) - (q : ℤ) - 2 + (k.val : ℤ))) ((T ^ (i.val : ℤ)) x) := by
        rw [← Homeomorph.mul_apply, ← zpow_add]
        have hexp : -(q : ℤ) - 6 + ((k.val + i.val : ℕ) : ℤ) = (-4 : ℤ) - (q : ℤ) - 2 + (k.val : ℤ) + (i.val : ℤ) := by
          push_cast; ring
        rw [hexp]
      rw [hstep]
    let pLam : PΛ → Set.range lam := fun p =>
      ⟨extract p.1.1, by rcases p.2 with ⟨x, hx⟩; exact ⟨(T ^ (i.val : ℤ)) x, by rw [← hextract_eq x, ← hx]⟩⟩
    have hpLam_cont : Continuous pLam := (hextract_cont.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
    have hpLam_eq : ∀ x : X, pLam (πΛ x) = lamR ((T ^ (i.val : ℤ)) x) := fun x => Subtype.ext (hextract_eq x)
    let U : Finset (Set PΛ) := Hgap.image fun h => pLam ⁻¹' h
    refine ⟨U, isFiniteOpenCover_preimage hpLam_cont hHgap_cov, fun u hu => ?_⟩
    rcases Finset.mem_image.mp hu with ⟨h, hh, rfl⟩
    refine ⟨lamR ⁻¹' h, Finset.mem_image_of_mem _ hh, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change lamR ((T ^ (i.val : ℤ)) x) ∈ h
    rw [← hpLam_eq x]; exact hx
  choose Uz hUz_cov hUz_diam using hcov_zSec
  choose Uf hUf_cov hUf_diam using hcov_fstar
  choose Ug hUg_cov hUg_sub using hcov_gap
  -- Combine all (Q + 1) + (Q + 1) + 1 + Q finite open covers on PΛ into one cover UΛ of order ≤ vW!
  let Ktot : ℕ := (Q + 1) + (Q + 1) + 1 + Q
  let allCov : Fin Ktot → Finset (Set PΛ) := fun k =>
    if h1 : k.val < Q + 1 then Uz ⟨k.val, h1⟩
    else if h2 : k.val < 2 * (Q + 1) then Uf ⟨k.val - (Q + 1), by omega⟩
    else if h3 : k.val = 2 * (Q + 1) then Uξ
    else Ug ⟨k.val - (2 * (Q + 1) + 1), by dsimp [Ktot] at *; omega⟩
  have hallCov_cov : ∀ k : Fin Ktot, IsFiniteOpenCover (allCov k) := fun k => by
    dsimp [allCov]; split_ifs
    · exact hUz_cov _
    · exact hUf_cov _
    · exact hUξ_cov
    · exact hUg_cov _
  obtain ⟨UΛ, hUΛ_cov, hUΛ_ord, hUΛ_ref⟩ := exists_refined_cover_of_hasCoverDimLE hPΛ_dim allCov hallCov_cov
  -- Apply Lemma 2.1 on PΛ with Q * d families and pull back to X!
  obtain ⟨CC_raw, hCC_dis, hCC_ref, hCC_cov⟩ := exists_disclosed_families_ind_ge hUΛ_cov (Q * d)
  let eQd : Fin Q × Fin d ≃ Fin (Q * d) := finProdFinEquiv
  let C_fam : Fin Q → Fin d → Finset (Set X) := fun i j =>
    (CC_raw (eQd (i, j))).image fun C => πΛ ⁻¹' C
  have hC_props : ∀ i j, IsDisclosedFamily (C_fam i j) ∧
      (∀ C ∈ C_fam i j, ∃ C0 ∈ CC_raw (eQd (i, j)), IsClosed C0 ∧ C = πΛ ⁻¹' C0) ∧
      (∀ x : X, disclosedInd (C_fam i j) x = disclosedInd (CC_raw (eQd (i, j))) (πΛ x)) :=
    fun i j => isDisclosedFamily_preimage_surj hπΛ_cont hπΛ_surj (hCC_dis (eQd (i, j)))
  have hC_cov : ∀ x : X, Q * d ≤ vW + ∑ i : Fin Q, ∑ j : Fin d, disclosedInd (C_fam i j) x := fun x => by
    have hsum : ∑ i : Fin Q, ∑ j : Fin d, disclosedInd (C_fam i j) x =
        ∑ k : Fin (Q * d), disclosedInd (CC_raw k) (πΛ x) := by
      simp_rw [fun i j => (hC_props i j).2.2 x]
      rw [← Finset.sum_product']
      exact Fintype.sum_equiv eQd _ _ fun _ => rfl
    rw [hsum]
    exact (hCC_cov (πΛ x)).trans (Nat.add_le_add_right hUΛ_ord _)
  have hC_ξ : ∀ i j, ∀ C ∈ C_fam i j, Metric.diam (ξ '' C) < γ := by
    intro i j C hC
    obtain ⟨C0, hC0, _, rfl⟩ := (hC_props i j).2.1 C hC
    obtain ⟨uΛ, huΛ, hC0u⟩ := hCC_ref (eQd (i, j)) C0 hC0
    let k : Fin Ktot := ⟨2 * (Q + 1), by dsimp [Ktot]; omega⟩
    obtain ⟨uξ, huξ, huΛξ⟩ := hUΛ_ref k uΛ huΛ
    have hall_k : allCov k = Uξ := by
      dsimp only [allCov, k]; split_ifs <;> first | rfl | omega
    rw [hall_k] at huξ
    have hbd : Bornology.IsBounded (ξ '' (πΛ ⁻¹' uξ)) :=
      (isCompact_univ.image hξ_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
    exact lt_of_le_of_lt (Metric.diam_mono (Set.image_mono (Set.preimage_mono (hC0u.trans huΛξ))) hbd) (hUξ_diam uξ huξ)
  have hC_G : ∀ i j, ∀ C ∈ C_fam i j, ∃ G ∈ Gcov, (((T ^ (i.val : ℤ) : X ≃ₜ X) : X → X) '' C) ⊆ G := by
    intro i j C hC
    obtain ⟨C0, hC0, _, rfl⟩ := (hC_props i j).2.1 C hC
    obtain ⟨uΛ, huΛ, hC0u⟩ := hCC_ref (eQd (i, j)) C0 hC0
    let k : Fin Ktot := ⟨2 * (Q + 1) + 1 + i.val, by dsimp [Ktot]; omega⟩
    obtain ⟨ug, hug, huΛg⟩ := hUΛ_ref k uΛ huΛ
    have hall_k : allCov k = Ug i := by
      dsimp only [allCov, k]
      split_ifs
      · omega
      · omega
      · omega
      · congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hall_k] at hug
    obtain ⟨G, hG, hsub⟩ := hUg_sub i ug hug
    exact ⟨G, hG, (Set.image_mono (Set.preimage_mono (hC0u.trans huΛg))).trans hsub⟩
  have hC_zSec : ∀ i j, ∀ C ∈ C_fam i j, ∀ b : Fin (Q + 1),
      Metric.diam (UnitSuspension.zeroSection T '' (((T ^ (b.val : ℤ) : X ≃ₜ X) : X → X) '' C)) < ε := by
    intro i j C hC b
    obtain ⟨C0, hC0, _, rfl⟩ := (hC_props i j).2.1 C hC
    obtain ⟨uΛ, huΛ, hC0u⟩ := hCC_ref (eQd (i, j)) C0 hC0
    let k : Fin Ktot := ⟨b.val, by dsimp [Ktot]; omega⟩
    obtain ⟨uz, huz, huΛz⟩ := hUΛ_ref k uΛ huΛ
    have hall_k : allCov k = Uz b := by
      dsimp only [allCov, k]; split_ifs <;> first | rfl | omega
    rw [hall_k] at huz
    have hbd : Bornology.IsBounded ((fun x => UnitSuspension.zeroSection T ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' uz)) :=
      isCompact_univ.isBounded.subset (Set.subset_univ _)
    have hEq : UnitSuspension.zeroSection T '' (((T ^ (b.val : ℤ) : X ≃ₜ X) : X → X) '' (πΛ ⁻¹' C0)) =
        (fun x => UnitSuspension.zeroSection T ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' C0) := by
      ext y; simp [Set.image_image]
    rw [hEq]
    exact lt_of_le_of_lt (Metric.diam_mono (Set.image_mono (Set.preimage_mono (hC0u.trans huΛz))) hbd) (hUz_diam b uz huz)
  have hC_fstar : ∀ i j, ∀ C ∈ C_fam i j, ∀ b : Fin (Q + 1),
      Metric.diam (fstarRaw '' (((T ^ (b.val : ℤ) : X ≃ₜ X) : X → X) '' C)) < δ / 50 := by
    intro i j C hC b
    obtain ⟨C0, hC0, _, rfl⟩ := (hC_props i j).2.1 C hC
    obtain ⟨uΛ, huΛ, hC0u⟩ := hCC_ref (eQd (i, j)) C0 hC0
    let k : Fin Ktot := ⟨Q + 1 + b.val, by dsimp [Ktot]; omega⟩
    obtain ⟨uf, huf, huΛf⟩ := hUΛ_ref k uΛ huΛ
    have hall_k : allCov k = Uf b := by
      dsimp only [allCov, k]
      split_ifs
      · omega
      · congr 1; exact Fin.ext (by dsimp only; omega)
      · omega
      · omega
    rw [hall_k] at huf
    have hbd : Bornology.IsBounded ((fun x => fstarRaw ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' uf)) :=
      (isCompact_univ.image (hfstarRaw_cont.comp (T ^ (b.val : ℤ)).continuous)).isBounded.subset
        (Set.image_mono (Set.subset_univ _))
    have hEq : fstarRaw '' (((T ^ (b.val : ℤ) : X ≃ₜ X) : X → X) '' (πΛ ⁻¹' C0)) =
        (fun x => fstarRaw ((T ^ (b.val : ℤ)) x)) '' (πΛ ⁻¹' C0) := by
      ext y; simp [Set.image_image]
    rw [hEq]
    exact lt_of_le_of_lt (Metric.diam_mono (Set.image_mono (Set.preimage_mono (hC0u.trans huΛf))) hbd) (hUf_diam b uf huf)
  -- Form exceptional pieces E_fam and apply Lemma 5.2!
  let E_fam : Fin d → Finset (Set X) := fun j =>
    (Finset.univ.biUnion fun i : Fin Q =>
      (C_fam i j).biUnion fun C =>
        markerShiftFinset.image fun z => exceptionalPiece T Q B C i z).filter fun E => E.Nonempty
  have hE_mem_iff : ∀ j E, E ∈ E_fam j ↔ E.Nonempty ∧
      ∃ (i : Fin Q) (C : Set X) (z : ℤ), C ∈ C_fam i j ∧ z ∈ markerShiftFinset ∧
        E = exceptionalPiece T Q B C i z := by
    intro j E
    simp only [E_fam, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, C, hC, z, hz, rfl⟩, hne⟩; exact ⟨hne, i, C, z, hC, hz, rfl⟩
    · rintro ⟨hne, i, C, z, hC, hz, rfl⟩; exact ⟨⟨i, C, hC, z, hz, rfl⟩, hne⟩
  obtain ⟨hE_dis, hE_adapt⟩ := ordinary_and_exceptional_adapted T hq3 hQ_ge hσ_pos hγ_pos hB_closed
    hB_tower hξ_cont (hξ_lin Q) hJall_props hJfam_disj hJfam_union hγ_I hγ_J
    (fun j D hD => ((hD_mem_iff j D).mp hD).2) hD_thick hGcov_gap C_fam (fun i j => (hC_props i j).1)
    hC_ξ hC_G
  -- Step 8: Apply Lemma 3.1 coordinatewise to fstar to obtain g separating D_fam j and E_fam j.
  have hcoord_sep : ∀ j : Fin d, ∃ gj : X → ℝ, Continuous gj ∧ (∀ x, gj x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, |gj x - fstarRaw x j| < δ) ∧ Separates gj (D_fam j) ∧ Separates gj (E_fam j) := by
    intro j
    have hdiam : ∀ S ∈ D_fam j ∪ E_fam j, Metric.diam ((fun x => fstarRaw x j) '' S) < δ / 50 := by
      intro S hS
      rcases Finset.mem_union.mp hS with hSD | hSE
      · obtain ⟨_, p, F, J, I, hF, hJ, hI, rfl⟩ := (hD_mem_iff j S).mp hSD
        have hJall_mem : J ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩
        obtain ⟨t₀, ht₀⟩ := (hJall_props J hJall_mem).1.nonempty
        have ht₀_Icc : t₀ ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2) := by
          have h1 := (hJall_props J hJall_mem).2.1 ht₀
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        have hdiam_bar := (hF_thick_diam p j F hF t₀ ht₀_Icc).2
        have hbd : Bornology.IsBounded (fstarBar '' ((suspensionFlow T).act t₀ '' flowThickening (suspensionFlow T) σ F)) :=
          (isCompact_univ.image hfstarBar_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
        refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_) hdiam_bar
        rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
        have h1 : dist (fstarRaw x₁ j) (fstarRaw x₂ j) ≤
            dist (fstarBar (UnitSuspension.zeroSection T x₁))
              (fstarBar (UnitSuspension.zeroSection T x₂)) := by
          simpa only [fstarBar, linInterp_zeroSection] using
            dist_le_pi_dist (fstarRaw x₁) (fstarRaw x₂) j
        exact h1.trans (Metric.dist_le_diam_of_mem hbd
          ⟨_, hD_thick j p F J I hF hJ hI t₀ ht₀ x₁ hx₁, rfl⟩
          ⟨_, hD_thick j p F J I hF hJ hI t₀ ht₀ x₂ hx₂, rfl⟩)
      · obtain ⟨_, i, C, z, hC, _, rfl⟩ := (hE_mem_iff j S).mp hSE
        have hdiam_C := hC_fstar i j C hC ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        have hbd : Bornology.IsBounded (fstarRaw '' (((T ^ (i.val : ℤ) : X ≃ₜ X) : X → X) '' C)) :=
          (isCompact_univ.image hfstarRaw_cont).isBounded.subset (Set.image_mono (Set.subset_univ _))
        refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_) hdiam_C
        rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
        exact (dist_le_pi_dist _ _ j).trans (Metric.dist_le_diam_of_mem hbd
          ⟨x₁, hx₁.1, rfl⟩ ⟨x₂, hx₂.1, rfl⟩)
    obtain ⟨gj, hgj_c, hgj_Icc, hgj_near, hgj_sepD, hgj_labE⟩ :=
      exists_separating_labeling_approx (hD_dis j) (hE_dis j) (hE_adapt j)
        ((continuous_apply j).comp hfstarRaw_cont) (fun x => (fstar x j).2) hδ_pos hdiam
    exact ⟨gj, hgj_c, hgj_Icc, hgj_near, hgj_sepD, hgj_labE.1⟩
  choose gRaw hgRaw_cont hgRaw_Icc hgRaw_near hg_sepD hg_sepE using hcoord_sep
  let g : X → Fin d → unitInterval := fun x j => ⟨gRaw j x, hgRaw_Icc j x⟩
  have hg_cont : Continuous g := continuous_pi fun j => (hgRaw_cont j).subtype_mk _
  have hg_near_fstar : ∀ (x : X) (j : Fin d), |(g x j : ℝ) - (fstar x j : ℝ)| < δ :=
    fun x j => hgRaw_near j x
  have hg_near_f0 : ∀ (x : X) (j : Fin d), |(g x j : ℝ) - (f₀ x j : ℝ)| < τ := fun x j => by
    have h1 := hg_near_fstar x j
    have h2 : |(fstar x j : ℝ) - (h₀ x j : ℝ)| < τ / 4 := hfstar_near x j
    have h3 := hh₀_near x j
    have htri : |(g x j : ℝ) - (f₀ x j : ℝ)| ≤
        |(g x j : ℝ) - (fstar x j : ℝ)| + |(fstar x j : ℝ) - (h₀ x j : ℝ)| + |(h₀ x j : ℝ) - (f₀ x j : ℝ)| := by
      have t1 := abs_add_le ((g x j : ℝ) - (fstar x j : ℝ)) ((fstar x j : ℝ) - (f₀ x j : ℝ))
      have t2 := abs_add_le ((fstar x j : ℝ) - (h₀ x j : ℝ)) ((h₀ x j : ℝ) - (f₀ x j : ℝ))
      simp only [sub_add_sub_cancel] at t1 t2
      linarith
    linarith
  -- Step 9: Final fiber estimate via Lemma 5.3 with Φ = id!
  refine ⟨g, hg_cont, hg_near_f0, ?_⟩
  rintro ⟨xTuple, hfib, hsep⟩
  have hx_inj : Function.Injective xTuple := by
    intro i₁ i₂ hEq
    by_contra hne
    have h1 := hsep i₁ i₂ hne
    rw [hEq, dist_self] at h1
    linarith
  let Γ : Finset X := Finset.univ.image xTuple
  have hΓ_card : Γ.card = r := by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have hΓ_fib_raw : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ k : ℤ, (fun z j => (g z j : ℝ)) ((T ^ k) x) =
      (fun z j => (g z j : ℝ)) ((T ^ k) y) := by
    intro x hx y hy k
    rcases Finset.mem_image.mp hx with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨i₂, _, rfl⟩
    funext j
    have h1 := congrFun (congrFun (congrArg CubeShift.val (hfib i₁ i₂)) k) j
    exact congrArg Subtype.val h1
  have hΓ_sep_ε : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y →
      ε ≤ dist (UnitSuspension.zeroSection T x) (UnitSuspension.zeroSection T y) := by
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨i₂, _, rfl⟩
    have hine : i₁ ≠ i₂ := fun h => hne (by rw [h])
    have hge : η ≤ dist (xTuple i₁) (xTuple i₂) := hsep i₁ i₂ hine
    have hge0 : η₀ ≤ dist (UnitSuspension.zeroSection T (xTuple i₁)) (UnitSuspension.zeroSection T (xTuple i₂)) := by
      by_contra hlt; push Not at hlt
      linarith [hη₀_mod _ _ hlt]
    linarith
  by_cases hAllOut : ∀ x ∈ Γ, x ∉ orbitThickening T W (2 * Q)
  · -- Case 1: Γ ⊆ X \ W^{[2Q]} -> apply Lemma 5.3(i).
    have hΓ_ξ : ∀ x ∈ Γ, ∀ y ∈ Γ, |ξ x - ξ y| < 1 := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨i₂, _, rfl⟩
      have h1 := (hsync g hg_near_fstar (xTuple i₁) (xTuple i₂) (hfib i₁ i₂) 0).1
      simp only [zpow_zero, Homeomorph.one_apply] at h1
      linarith
    have hcnt := sync_fiber_count_ordinary (Φ := id) T hq3 hQ_ge hd hσ_pos hM_pos hε_pos
      hξ_bdd (hξ_lin (2 * Q)) (fun p j => (hF_props p j).1) hF_cov hJall_dis hJall_props
      hJfam_disj hJfam_union hJfam_hit hIfam_dis hIfam_coset hD_mem_iff
      (fun j => hg_sepD j) continuous_id
      (fun p j F hF t ht => by simpa only [Set.image_id] using (hF_thick_diam p j F hF t ht).1)
      hΓ_fib_raw hΓ_sep_ε hAllOut hΓ_ξ
    rw [hΓ_card] at hcnt
    omega
  · -- Case 2: Some x₀ ∈ Γ lies in W^{[2Q]} -> synchronization forces Γ ⊆ T^u '' B -> Lemma 5.3(ii).
    push Not at hAllOut
    rcases hAllOut with ⟨x₀, hx₀Γ, hx₀W⟩
    rw [mem_orbitThickening_iff] at hx₀W
    rcases hx₀W with ⟨w₀, hw₀, hw₀W⟩
    let u : ℤ := -w₀
    have hu : |u| ≤ (2 * Q : ℤ) := by dsimp [u]; rwa [abs_neg]
    have hΓ_in : ∀ y ∈ Γ, y ∈ (((T ^ u : X ≃ₜ X) : X → X) '' B) := by
      intro y hyΓ
      rcases Finset.mem_image.mp hx₀Γ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hyΓ with ⟨i₂, _, rfl⟩
      have hbuf := (hsync g hg_near_fstar (xTuple i₁) (xTuple i₂) (hfib i₁ i₂) w₀).2 hw₀W
      refine ⟨(T ^ w₀) (xTuple i₂), hbuf, ?_⟩
      dsimp only [u]
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
    have hcnt := sync_fiber_count_exceptional (Φ := id) T (by omega : 1 ≤ Q) hd hε_pos
      (fun i j => (hC_props i j).1) hC_cov hE_mem_iff (fun j => hg_sepE j) continuous_id
      (fun i j C hC b => by simpa only [Set.image_id] using hC_zSec i j C hC b)
      hu hΓ_fib_raw hΓ_sep_ε hΓ_in
    rw [hΓ_card] at hcnt
    omega

/-- **Theorem A (sharp discrete fiber bound for generic observables):**
Let `(X, T)` be a compact metric homeomorphism with the marker property, let `d : ℕ`, and suppose
`k = mdim T < d`. Set `N = ⌊d / (d - k)⌋`. Then the set of continuous observables
`f : C(X, Fin d → unitInterval)` whose two-sided orbit record `orbitRecord T f` has at most `N`
points in every fibre is a dense `G_δ` subset of `C(X, Fin d → unitInterval)` in the uniform
topology. -/
theorem dense_isGδ_orbitRecord_fiber_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T) {d : ℕ}
    (hmdim : mdim (T : X → X) < (d : ℝ≥0∞))
    (hsum : CountableClosedSumDim.{0}) :
    let N : ℕ := Nat.floor ((d : ℝ) / ((d : ℝ) - (mdim (T : X → X)).toReal))
    let S : Set C(X, Fin d → unitInterval) :=
      {f | ∀ z : CubeShift d, (orbitRecord T f ⁻¹' {z}).encard ≤ N}
    Dense S ∧ IsGδ S := by
  intro N S
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0; simp at hmdim
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmdim_ne_top : mdim (T : X → X) ≠ ⊤ := ne_top_of_lt hmdim
  let k : ℝ := (mdim (T : X → X)).toReal
  have hk_nn : 0 ≤ k := ENNReal.toReal_nonneg
  have hk_lt_d : k < (d : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal hmdim_ne_top (ENNReal.natCast_ne_top d)).mpr hmdim
    simpa [k] using h
  have hdk_pos : 0 < (d : ℝ) - k := sub_pos.mpr hk_lt_d
  have hN_ge1 : 1 ≤ N := by
    have hge1 : (1 : ℝ) ≤ (d : ℝ) / ((d : ℝ) - k) :=
      (one_le_div hdk_pos).mpr (by linarith)
    exact Nat.le_floor hge1
  let r : ℕ := N + 1
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_lt_bound : k < (d : ℝ) - (d : ℝ) / (r : ℝ) := by
    have hlt : (d : ℝ) / ((d : ℝ) - k) < (r : ℝ) := by
      dsimp only [r, N]; push_cast; exact Nat.lt_floor_add_one _
    have hmul : (d : ℝ) < (r : ℝ) * ((d : ℝ) - k) := (div_lt_iff₀ hdk_pos).mp hlt
    have hdiv : (d : ℝ) / (r : ℝ) < (d : ℝ) - k := (div_lt_iff₀ hr_pos).mpr (by linarith)
    linarith
  have hmdim_lt_bound : mdim (T : X → X) < ENNReal.ofReal ((d : ℝ) - (d : ℝ) / (r : ℝ)) := by
    rw [← ENNReal.ofReal_toReal hmdim_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hk_lt_bound
  -- Define U η = observables whose orbit fibres contain no η-separated r-tuple.
  let U (η : ℝ) : Set C(X, Fin d → unitInterval) :=
    {f | ¬ ∃ x : Fin r → X,
      (∀ i j : Fin r, orbitRecord T f (x i) = orbitRecord T f (x j)) ∧
      (∀ i j : Fin r, i ≠ j → η ≤ dist (x i) (x j))}
  -- Step 1: Each U η (η > 0) is open (its complement is sequentially closed by compactness of X^r).
  have hU_open : ∀ η : ℝ, IsOpen (U η) := by
    intro η
    rw [← isClosed_compl_iff]
    refine IsSeqClosed.isClosed ?_
    intro fSeq f hfSeq hLim
    have htuple : ∀ m : ℕ, ∃ x : Fin r → X,
        (∀ i j : Fin r, orbitRecord T (fSeq m) (x i) = orbitRecord T (fSeq m) (x j)) ∧
        (∀ i j : Fin r, i ≠ j → η ≤ dist (x i) (x j)) := fun m => by
      have hm := hfSeq m
      simp only [U, Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hm
      exact hm
    choose xSeq hxFib hxSep using htuple
    obtain ⟨xLim, φ, hφ_mono, hxLim⟩ := CompactSpace.tendsto_subseq xSeq
    simp only [U, Set.mem_compl_iff, Set.mem_setOf_eq, not_not]
    refine ⟨xLim, ?_, ?_⟩
    · intro i j
      apply CubeShift.val_injective d
      funext t c
      have heval : ∀ (idx : Fin r), Filter.Tendsto (fun m : ℕ => fSeq (φ m) ((T ^ t) (xSeq (φ m) idx)) c)
          Filter.atTop (nhds (f ((T ^ t) (xLim idx)) c)) := by
        intro idx
        have hfx : Filter.Tendsto (fun m : ℕ => f ((T ^ t) (xSeq (φ m) idx))) Filter.atTop
            (nhds (f ((T ^ t) (xLim idx)))) :=
          (f.continuous.comp (T ^ t).continuous).continuousAt.tendsto.comp
            ((continuous_apply idx).continuousAt.tendsto.comp hxLim)
        have hLim_sub : Filter.Tendsto (fSeq ∘ φ) Filter.atTop (nhds f) := hLim.comp hφ_mono.tendsto_atTop
        have hcomb : Filter.Tendsto (fun m : ℕ => fSeq (φ m) ((T ^ t) (xSeq (φ m) idx))) Filter.atTop
            (nhds (f ((T ^ t) (xLim idx)))) := by
          rw [Metric.tendsto_atTop] at hfx hLim_sub ⊢
          intro ε hε
          obtain ⟨M₁, hM₁⟩ := hfx (ε / 2) (half_pos hε)
          obtain ⟨M₂, hM₂⟩ := hLim_sub (ε / 2) (half_pos hε)
          refine ⟨max M₁ M₂, fun m hm => ?_⟩
          have h1 : dist (fSeq (φ m) ((T ^ t) (xSeq (φ m) idx))) (f ((T ^ t) (xSeq (φ m) idx))) < ε / 2 :=
            lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) (hM₂ m (le_trans (le_max_right _ _) hm))
          have h2 : dist (f ((T ^ t) (xSeq (φ m) idx))) (f ((T ^ t) (xLim idx))) < ε / 2 :=
            hM₁ m (le_trans (le_max_left _ _) hm)
          linarith [dist_triangle (fSeq (φ m) ((T ^ t) (xSeq (φ m) idx)))
            (f ((T ^ t) (xSeq (φ m) idx))) (f ((T ^ t) (xLim idx)))]
        exact (continuous_apply c).continuousAt.tendsto.comp hcomb
      have heq_seq : (fun m : ℕ => fSeq (φ m) ((T ^ t) (xSeq (φ m) i)) c) =
          (fun m : ℕ => fSeq (φ m) ((T ^ t) (xSeq (φ m) j)) c) := by
        funext m
        exact congrFun (congrFun (congrArg CubeShift.val (hxFib (φ m) i j)) t) c
      exact tendsto_nhds_unique (heval i) (heq_seq ▸ heval j)
    · intro i j hij
      have hdist_lim : Filter.Tendsto (fun m : ℕ => dist (xSeq (φ m) i) (xSeq (φ m) j))
          Filter.atTop (nhds (dist (xLim i) (xLim j))) :=
        continuous_dist.continuousAt.tendsto.comp
          (((continuous_apply i).continuousAt.tendsto.comp hxLim).prodMk_nhds
           ((continuous_apply j).continuousAt.tendsto.comp hxLim))
      exact ge_of_tendsto' hdist_lim fun m => hxSep (φ m) i j hij
  -- Step 2: Each U η (η > 0) is dense by Proposition 6.3.
  have hU_dense : ∀ η : ℝ, 0 < η → Dense (U η) := by
    intro η hη
    rw [Metric.dense_iff]
    intro f₀ τ hτ
    obtain ⟨g, hg_cont, hg_near, hg_no⟩ :=
      exists_approx_no_separated_fiber_tuple T hmark hd hr2 hmdim_lt_bound hsum f₀ f₀.continuous
        (half_pos hτ) hη
    refine ⟨⟨g, hg_cont⟩, ?_, hg_no⟩
    rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hτ]
    intro x
    rw [dist_pi_lt_iff hτ]
    intro j
    have h1 := hg_near x j
    change dist (g x j) (f₀ x j) < τ
    rw [Subtype.dist_eq, Real.dist_eq]
    exact lt_trans h1 (half_lt_self hτ)
  -- Step 3: S = ⋂ m : ℕ, U (1 / (m + 1)).
  have hS_eq : S = ⋂ m : ℕ, U (1 / ((m : ℝ) + 1)) := by
    ext f
    simp only [S, Set.mem_setOf_eq, Set.mem_iInter, U]
    constructor
    · intro hf m ⟨x, hxfib, hxsep⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hxinj : Function.Injective x := by
        intro i j hEq
        by_contra hne
        have h1 := hxsep i j hne
        rw [hEq, dist_self] at h1; linarith
      let z₀ : CubeShift d := orbitRecord T f (x ⟨0, by omega⟩)
      have hsub : Set.range x ⊆ orbitRecord T f ⁻¹' {z₀} := by
        rintro _ ⟨i, rfl⟩; exact hxfib i ⟨0, by omega⟩
      have hcard1 : (r : ℕ∞) = (Set.range x).encard := by
        rw [hxinj.encard_range]; simp
      have hle : (r : ℕ∞) ≤ (N : ℕ∞) := hcard1.le.trans ((Set.encard_le_encard hsub).trans (hf z₀))
      have hnat : r ≤ N := Nat.cast_le.mp hle
      dsimp [r] at hnat; omega
    · intro hall z
      by_contra hgt
      push Not at hgt
      have hr_le : (r : ℕ∞) ≤ (orbitRecord T f ⁻¹' {z}).encard := by
        dsimp only [r]; exact Order.add_one_le_of_lt hgt
      obtain ⟨x, hx_mem, hx_inj⟩ := (Set.le_encard_iff_exists_fin_injective _ r).mp hr_le
      -- Positive minimum pairwise distance among the finitely many distinct points x i.
      let Pairs := ((Finset.univ : Finset (Fin r)) ×ˢ Finset.univ).filter fun p => p.1 ≠ p.2
      have hPairs_ne : Pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩⟩
      let dMin : ℝ := (Pairs.image fun p => dist (x p.1) (x p.2)).min' (hPairs_ne.image _)
      have hdMin_pos : 0 < dMin := by
        rw [Finset.lt_min'_iff]
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        exact dist_pos.mpr fun hEq => (Finset.mem_filter.mp hp).2 (hx_inj hEq)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hdMin_pos
      refine hall m ⟨x, fun i j => (hx_mem i).trans (hx_mem j).symm, fun i j hij => ?_⟩
      have hp : (i, j) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
      have hle : dMin ≤ dist (x i) (x j) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
      linarith
  -- Step 4: Category theorem in the complete metric space C(X, Fin d → unitInterval).
  rw [hS_eq]
  exact ⟨dense_iInter_of_isOpen_nat (fun m => hU_open _) (fun m => hU_dense _ (by positivity)),
         IsGδ.iInter_of_isOpen (fun m => hU_open _)⟩

/-- Explicit `Finite ∧ Set.ncard ≤ N` corollary of Theorem A. -/
theorem dense_isGδ_orbitRecord_fiber_finite_ncard_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T) {d : ℕ}
    (hmdim : mdim (T : X → X) < (d : ℝ≥0∞))
    (hsum : CountableClosedSumDim.{0}) :
    let N : ℕ := Nat.floor ((d : ℝ) / ((d : ℝ) - (mdim (T : X → X)).toReal))
    let S : Set C(X, Fin d → unitInterval) :=
      {f | ∀ z : CubeShift d, (orbitRecord T f ⁻¹' {z}).Finite ∧ (orbitRecord T f ⁻¹' {z}).ncard ≤ N}
    Dense S ∧ IsGδ S := by
  have hmain := dense_isGδ_orbitRecord_fiber_le T hmark hmdim hsum
  have hEq : {f : C(X, Fin d → unitInterval) |
      ∀ z : CubeShift d, (orbitRecord T f ⁻¹' {z}).Finite ∧
        (orbitRecord T f ⁻¹' {z}).ncard ≤ Nat.floor ((d : ℝ) / ((d : ℝ) - (mdim (T : X → X)).toReal))} =
      {f : C(X, Fin d → unitInterval) |
        ∀ z : CubeShift d, (orbitRecord T f ⁻¹' {z}).encard ≤
          Nat.floor ((d : ℝ) / ((d : ℝ) - (mdim (T : X → X)).toReal))} := by
    ext f
    simp only [Set.mem_setOf_eq, Set.encard_le_coe_iff_finite_ncard_le]
  simpa only [hEq] using hmain

end

end Unification.MeanDimensionFiberBound
