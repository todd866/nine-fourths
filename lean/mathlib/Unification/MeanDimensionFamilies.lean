import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.TietzeExtension
import Unification.MeanDimensionFlow

/-!
# Disclosed families, marker constructions, and flow separation

Formalises the auxiliary results of Section 2 and the separating/labeling machinery of Section 3
from "Mean dimension and finite-to-one maps" (2026):

1. **Asymptotic cover bounds (Section 2.1):** Subadditive limit `dynOrd T n δ / n → mdimAt T δ`
   and the resulting asymptotic finite open covers of order strictly below `β * n` (and `β * q`
   for continuous flows) whenever mean dimension is strictly below `β`.
2. **Disclosed families and covering multiplicity (Lemma 2.1):** Defines disclosed families
   (finite collections of pairwise disjoint nonempty closed sets) and proves from first principles
   that for every finite open cover `U` of a metric space and every `k : ℕ`, there exist `k`
   disclosed families refining `U` such that every point misses at most `coverOrd U` of them.
3. **Markers, sweep-out shrinking, and level functions (Section 2.2, Lemmas 2.2–2.3):** Defines
   `n`-towers (`IsTower`), `n`-markers (`IsMarker`), and orbit thickenings (`orbitThickening`),
   proves compact shrinking of open sweep-out sets (Lemma 2.2), and constructs bounded continuous
   nonnegative discrete level functions (Lemma 2.3).
4. **Disclosed interval families (Section 2.3, Lemmas 2.4–2.5):** Constructs fine disclosed
   families of closed intervals in `[a, b)` whose complement in `[a, b]` meets every integer coset
   `t + ℤ` in at most one point (Lemma 2.4), and `q`-part partitions of fine disclosed intervals
   in `[0, q)` met in at least `q - 2` parts by every progression `t + {0, ..., q - 1}` (Lemma 2.5).
5. **Markers from bounded visits (Section 2.4, Lemma 2.6):** Proves that any compact set meeting
   every orbit of a compact metric homeomorphism with at most `B` visits in every block of length
   `J > B * (4 ^ (B - 1) * n - 1)` yields an open `n`-marker.
6. **Separating and labeling disclosed families (Section 3, Lemmas 3.1–3.2):** Proves the
   perturbation lemma separating one disclosed family and labeling an adapted disclosed family
   (including its quotient form, Lemma 3.1) and the flow-orbit disclosed-family construction with
   orbitwise diameter control, visit-count lower bounds, factor invariance, and small-interval
   thickening control (Lemma 3.2).

## Definitions

- `IsDisclosedFamily C`: `C : Finset (Set Y)` consists of pairwise disjoint nonempty closed sets.
- `disclosedUnion C`, `disclosedInd C y`, `disclosedMiss C y`: union and indicator functions.
- `IsTower T n K`, `IsMarker T n U`, `orbitThickening T W m`: `n`-towers, `n`-markers, and
  symmetric `m`-step orbit thickenings.
- `IsClosedInterval I`: `I = Set.Icc c d` for some `c ≤ d`.
- `Separates g A`, `Labels g A`, `IsAdaptedTo B A`: separation, labeling, and adaptedness for
  disclosed families.

## Proved results

- `tendsto_dynOrd_div`, `exists_dynAdmissible_cover_of_mdim_lt`,
  `exists_flowAdmissible_cover_of_flowMdim_lt`: asymptotic cover bounds.
- `exists_disclosed_families_of_openCover` (Lemma 2.1): `k` disclosed refinements missing at most
  `coverOrd U` families at every point.
- `exists_open_closure_subset_sweepOut` (Lemma 2.2): shrinking an open sweep-out set to a compact
  subset whose finitely many translates cover `X`.
- `exists_levelFunction` (Lemma 2.3): bounded continuous nonnegative discrete level function.
- `exists_disclosed_intervals_coset` (Lemma 2.4), `exists_disclosed_intervals_partition`
  (Lemma 2.5): fine disclosed families of real intervals.
- `exists_marker_of_bounded_visits` (Lemma 2.6): open `n`-marker from bounded-visit compact sets.
- `exists_separating_labeling_approx`, `exists_separating_labeling_approx_quotient` (Lemma 3.1):
  continuous separation and labeling perturbations, including quotient factorisation.
- `exists_flow_disclosed_families` (Lemma 3.2): disclosed families along flow orbits with diameter,
  visit-count, factor-invariance, and thickening bounds.

**THESIS.** Every finite open cover of order `m` can be converted into arbitrarily many disclosed
refinements missing at most `m` families pointwise, transported along a continuous flow with
quantitative visit bounds, and separated and labeled by arbitrarily small continuous perturbations.
-/

namespace Unification.MeanDimensionFamilies

open scoped ENNReal
open Unification.MeanDimension Unification.MeanDimensionMaps Unification.MeanDimensionFlow

noncomputable section

/-! ### 1. Asymptotic cover bounds from mean dimension (Section 2.1) -/

/-- Subadditive limit for discrete dynamical cover order:
`dynOrd T n δ / n → mdimAt T δ` as `n → ∞`. -/
theorem tendsto_dynOrd_div {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun n : ℕ => (dynOrd T n δ : ℝ≥0∞) / (n : ℝ≥0∞))
      Filter.atTop (nhds (mdimAt T δ)) := by
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro a ha
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    exact lt_of_lt_of_le ha (mdimAt_le_div T δ hn)
  · intro b hb
    have hlt : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ (dynOrd T n₀ δ : ℝ≥0∞) / (n₀ : ℝ≥0∞) < b := by
      rcases iInf_lt_iff.mp hb with ⟨n₀, hn₀_lt⟩
      rcases iInf_lt_iff.mp hn₀_lt with ⟨hn₀, hlt⟩
      exact ⟨n₀, hn₀, hlt⟩
    rcases hlt with ⟨n₀, hn₀, hn₀_lt⟩
    let D : ℕ := dynOrd T n₀ δ
    by_cases hD0 : D = 0
    · refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn => ?_⟩
      let m : ℕ := n / n₀ + 1
      have hnm : n ≤ m * n₀ := by
        have h1 : n < (n / n₀ + 1) * n₀ := by
          have := Nat.lt_div_mul_add (a := n) (b := n₀) (by omega)
          linarith
        exact le_of_lt h1
      have hzero : dynOrd T n δ = 0 := by
        have hle := (dynOrd_mono_time hT hδ hnm).trans (dynOrd_mul_le hT m n₀ hδ)
        change dynOrd T n δ ≤ m * D at hle
        rw [hD0, mul_zero] at hle
        exact Nat.eq_zero_of_le_zero hle
      rw [hzero, Nat.cast_zero, ENNReal.zero_div]
      exact lt_of_le_of_lt zero_le hb
    · have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlhs_ne_top : (D : ℝ≥0∞) / (n₀ : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.natCast_ne_top D) (Nat.cast_ne_zero.mpr (by omega))
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ((D : ℝ) / (n₀ : ℝ) + ε) < b := by
        by_cases hb_top : b = ⊤
        · subst hb_top
          exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
        · have hreal_lt : (D : ℝ) / (n₀ : ℝ) < b.toReal := by
            have := (ENNReal.toReal_lt_toReal hlhs_ne_top hb_top).mpr hn₀_lt
            rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
          refine ⟨(b.toReal - (D : ℝ) / (n₀ : ℝ)) / 2, by linarith, ?_⟩
          have hsum_lt : (D : ℝ) / (n₀ : ℝ) + (b.toReal - (D : ℝ) / (n₀ : ℝ)) / 2 < b.toReal := by
            linarith
          have hpos : 0 < b.toReal := by
            have hnn : 0 ≤ (D : ℝ) / (n₀ : ℝ) := by positivity
            linarith
          calc
            ENNReal.ofReal ((D : ℝ) / (n₀ : ℝ) + (b.toReal - (D : ℝ) / (n₀ : ℝ)) / 2)
                < ENNReal.ofReal b.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hsum_lt
            _ = b := ENNReal.ofReal_toReal hb_top
      rcases hex_eps with ⟨ε, hε, hε_lt⟩
      obtain ⟨M, hM⟩ := exists_nat_gt ((D : ℝ) / ((n₀ : ℝ) * ε))
      refine Filter.eventually_atTop.mpr ⟨(M + 1) * n₀, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by
        have : 1 ≤ (M + 1) * n₀ := Nat.mul_pos (Nat.succ_pos M) (by omega)
        omega)
      let k : ℕ := n / n₀
      have hk_ge : M + 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr hn
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_le : n ≤ (k + 1) * n₀ := by
        have hlt := Nat.lt_div_mul_add (a := n) (b := n₀) (by omega)
        dsimp only [k]
        linarith
      have hn_ge : (k : ℝ) * (n₀ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n n₀
      have hord_le : dynOrd T n δ ≤ (k + 1) * D :=
        (dynOrd_mono_time hT hδ hn_le).trans (dynOrd_mul_le hT (k + 1) n₀ hδ)
      have hdiv_real : (((k + 1) * D : ℕ) : ℝ) / (n : ℝ) ≤ (D : ℝ) / (n₀ : ℝ) + ε := by
        have h1 : (((k + 1) * D : ℕ) : ℝ) / (n : ℝ) ≤
            (((k + 1) * D : ℕ) : ℝ) / ((k : ℝ) * (n₀ : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hk_pos hn₀_pos) hn_ge
        have h2 : (((k + 1) * D : ℕ) : ℝ) / ((k : ℝ) * (n₀ : ℝ)) =
            (D : ℝ) / (n₀ : ℝ) + (D : ℝ) / ((k : ℝ) * (n₀ : ℝ)) := by
          push_cast
          field_simp
        have h3 : (D : ℝ) / ((k : ℝ) * (n₀ : ℝ)) ≤ ε := by
          have hkM : (D : ℝ) / ((n₀ : ℝ) * ε) < (k : ℝ) := by
            have : (M : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (by omega)
            linarith
          have hmul : (D : ℝ) < (k : ℝ) * ((n₀ : ℝ) * ε) :=
            (div_lt_iff₀ (mul_pos hn₀_pos hε)).mp hkM
          exact (div_le_iff₀ (mul_pos hk_pos hn₀_pos)).mpr (by linarith)
        linarith
      calc
        (dynOrd T n δ : ℝ≥0∞) / (n : ℝ≥0∞)
            ≤ (((k + 1) * D : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) :=
              ENNReal.div_le_div_right (Nat.cast_le.mpr hord_le) _
        _ = ENNReal.ofReal ((((k + 1) * D : ℕ) : ℝ) / (n : ℝ)) := by
              rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((D : ℝ) / (n₀ : ℝ) + ε) := ENNReal.ofReal_le_ofReal hdiv_real
        _ < b := hε_lt

/-- If `mdim T < β` (`β > 0`), then for every `δ > 0` there exists `n₀ ≥ 1` such that every
horizon `n ≥ n₀` admits a `(n, δ)`-admissible finite open cover of order strictly below `β * n`. -/
theorem exists_dynAdmissible_cover_of_mdim_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {β : ℝ} (hβ : 0 < β)
    (hmdim : mdim T < ENNReal.ofReal β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ U : Finset (Set X), IsFiniteOpenCover U ∧ IsDynAdmissible T n δ U ∧
        (coverOrd U : ℝ) < β * (n : ℝ) := by
  have hlt : mdimAt T δ < ENNReal.ofReal β := lt_of_le_of_lt (mdimAt_le_mdim T hδ) hmdim
  have hev := (tendsto_order.mp (tendsto_dynOrd_div hT hδ)).2 (ENNReal.ofReal β) hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max 1 N, le_max_left 1 N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  have hnN : N ≤ n := le_trans (le_max_right 1 N) hn
  obtain ⟨U, hcov, hadm, hord⟩ := exists_dynOrd_eq hT n hδ
  refine ⟨U, hcov, hadm, ?_⟩
  have hdiv := hN n hnN
  rw [← hord] at hdiv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : (coverOrd U : ℝ) / (n : ℝ) < β := by
    have htop : (coverOrd U : ℝ≥0∞) / (n : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (by omega))
    have := (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mpr hdiv
    rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (le_of_lt hβ)] at this
  exact (div_lt_iff₀ hn_pos).mp hreal

/-- If `flowMdim S < β` (`β > 0`), then for every `δ > 0` there exists `q₀ > 0` such that every
horizon `q ≥ q₀` admits a `(q, δ)`-admissible finite open cover of order strictly below `β * q`. -/
theorem exists_flowAdmissible_cover_of_flowMdim_lt {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : Flow Y) {β : ℝ} (hβ : 0 < β)
    (hmdim : flowMdim S < ENNReal.ofReal β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, q₀ ≤ q →
      ∃ U : Finset (Set Y), IsFiniteOpenCover U ∧ IsFlowAdmissible S q δ U ∧
        (coverOrd U : ℝ) < β * q := by
  have hlt : flowMdimAt S δ < ENNReal.ofReal β := lt_of_le_of_lt (flowMdimAt_le_flowMdim S hδ) hmdim
  have hev := (tendsto_order.mp (tendsto_flowDynOrd_div S hδ)).2 (ENNReal.ofReal β) hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨Q, hQ⟩ := hev
  refine ⟨max 1 Q, lt_of_lt_of_le one_pos (le_max_left 1 Q), fun q hq => ?_⟩
  have hq_pos : 0 < q := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left 1 Q)) hq
  have hqQ : Q ≤ q := le_trans (le_max_right 1 Q) hq
  obtain ⟨U, hcov, hadm, hord⟩ := exists_flowDynOrd_eq S q hδ
  refine ⟨U, hcov, hadm, ?_⟩
  have hdiv := hQ q hqQ
  rw [← hord] at hdiv
  have hreal : (coverOrd U : ℝ) / q < β := by
    have htop : (coverOrd U : ℝ≥0∞) / ENNReal.ofReal q ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have := (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mpr hdiv
    rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (le_of_lt hq_pos),
      ENNReal.toReal_ofReal (le_of_lt hβ)] at this
  exact (div_lt_iff₀ hq_pos).mp hreal

/-! ### 2. Disclosed families and Lemma 2.1 -/

/-- A disclosed family is a finite collection of pairwise disjoint nonempty closed subsets. -/
def IsDisclosedFamily {Y : Type*} [TopologicalSpace Y] (C : Finset (Set Y)) : Prop :=
  (∀ s ∈ C, IsClosed s ∧ s.Nonempty) ∧ (C : Set (Set Y)).Pairwise Disjoint

/-- The union of all members of a finite family of subsets. -/
def disclosedUnion {Y : Type*} (C : Finset (Set Y)) : Set Y :=
  ⋃ s ∈ C, s

/-- Indicator `1_C(y) ∈ {0, 1}` of membership in `⋃ C`. -/
def disclosedInd {Y : Type*} (C : Finset (Set Y)) (y : Y) : ℕ := by
  classical
  exact if y ∈ disclosedUnion C then 1 else 0

/-- Complementary indicator `1 - 1_C(y) ∈ {0, 1}` of non-membership in `⋃ C`. -/
def disclosedMiss {Y : Type*} (C : Finset (Set Y)) (y : Y) : ℕ := by
  classical
  exact if y ∈ disclosedUnion C then 0 else 1

lemma disclosedInd_add_disclosedMiss {Y : Type*} (C : Finset (Set Y)) (y : Y) :
    disclosedInd C y + disclosedMiss C y = 1 := by
  classical
  unfold disclosedInd disclosedMiss
  split_ifs <;> rfl

lemma disclosedInd_eq_one_iff {Y : Type*} (C : Finset (Set Y)) (y : Y) :
    disclosedInd C y = 1 ↔ y ∈ disclosedUnion C := by
  classical
  unfold disclosedInd
  split_ifs with h <;> simp [h]

lemma disclosedMiss_eq_one_iff {Y : Type*} (C : Finset (Set Y)) (y : Y) :
    disclosedMiss C y = 1 ↔ y ∉ disclosedUnion C := by
  classical
  unfold disclosedMiss
  split_ifs with h <;> simp [h]

lemma isDisclosedFamily_empty {Y : Type*} [TopologicalSpace Y] :
    IsDisclosedFamily (∅ : Finset (Set Y)) :=
  ⟨fun _ hs => (Finset.notMem_empty _ hs).elim, by simp⟩

lemma isClosed_disclosedUnion {Y : Type*} [TopologicalSpace Y] {C : Finset (Set Y)}
    (hC : IsDisclosedFamily C) : IsClosed (disclosedUnion C) := by
  unfold disclosedUnion
  exact isClosed_biUnion_finset fun s hs => (hC.1 s hs).1

lemma isDisclosedFamily_preimage {Y Q : Type*} [TopologicalSpace Y] [TopologicalSpace Q]
    {π : Y → Q} (hπ : Continuous π) (hsurj : Function.Surjective π)
    {C : Finset (Set Q)} (hC : IsDisclosedFamily C) :
    IsDisclosedFamily (by classical exact C.image fun s => π ⁻¹' s) := by
  classical
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    obtain ⟨hclosed, ⟨q, hq⟩⟩ := hC.1 s hs
    obtain ⟨y, rfl⟩ := hsurj q
    exact ⟨hclosed.preimage hπ, ⟨y, hq⟩⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_image.mp ht₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨s₂, hs₂, rfl⟩
    have hsne : s₁ ≠ s₂ := fun h => hne (by rw [h])
    exact (hC.2 hs₁ hs₂ hsne).preimage π

lemma disclosedUnion_preimage {Y Q : Type*} (π : Y → Q) (C : Finset (Set Q)) :
    disclosedUnion (by classical exact C.image fun s => π ⁻¹' s) = π ⁻¹' disclosedUnion C := by
  classical
  ext y
  simp [disclosedUnion]

lemma disclosedInd_preimage {Y Q : Type*} (π : Y → Q) (C : Finset (Set Q)) (y : Y) :
    disclosedInd (by classical exact C.image fun s => π ⁻¹' s) y = disclosedInd C (π y) := by
  classical
  unfold disclosedInd
  rw [disclosedUnion_preimage, Set.mem_preimage]

/-- Any nonempty finite sum of `± 3^n` over distinct exponents `n` is nonzero. -/
private lemma sum_signed_pow_three_ne_zero {F : Finset ℕ} (hF : F.Nonempty) (c : ℕ → ℤ)
    (hc : ∀ n ∈ F, c n = 1 ∨ c n = -1) :
    ∑ n ∈ F, c n * (3 : ℤ) ^ n ≠ 0 := by
  classical
  let M : ℕ := F.max' hF
  have hM : M ∈ F := Finset.max'_mem F hF
  have hsplit : ∑ n ∈ F, c n * (3 : ℤ) ^ n =
      c M * (3 : ℤ) ^ M + ∑ n ∈ F.erase M, c n * (3 : ℤ) ^ n :=
    (Finset.add_sum_erase F (fun n => c n * (3 : ℤ) ^ n) hM).symm
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, (3 : ℤ) ^ k) * 2 + 1 = (3 : ℤ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, pow_succ]
      linarith
  have hrest_abs : |∑ n ∈ F.erase M, c n * (3 : ℤ) ^ n| < (3 : ℤ) ^ M := by
    have hsub : F.erase M ⊆ Finset.range M := by
      intro n hn
      rw [Finset.mem_erase] at hn
      rw [Finset.mem_range]
      exact lt_of_le_of_ne (Finset.le_max' F n hn.2) hn.1
    have h1 : |∑ n ∈ F.erase M, c n * (3 : ℤ) ^ n| ≤ ∑ n ∈ F.erase M, |c n * (3 : ℤ) ^ n| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ n ∈ F.erase M, |c n * (3 : ℤ) ^ n| = ∑ n ∈ F.erase M, (3 : ℤ) ^ n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hc1 : |c n| = 1 := by
        rcases hc n (Finset.mem_of_mem_erase hn) with h | h <;> simp [h]
      rw [abs_mul, hc1, one_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ n)]
    have h3 : ∑ n ∈ F.erase M, (3 : ℤ) ^ n ≤ ∑ n ∈ Finset.range M, (3 : ℤ) ^ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h4 : ∑ n ∈ Finset.range M, (3 : ℤ) ^ n < (3 : ℤ) ^ M := by
      have hg := hgeom M
      have hpos : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
      linarith
    linarith
  intro hzero
  rw [hsplit] at hzero
  have heq : c M * (3 : ℤ) ^ M = -(∑ n ∈ F.erase M, c n * (3 : ℤ) ^ n) := by linarith
  have habs_lhs : |c M * (3 : ℤ) ^ M| = (3 : ℤ) ^ M := by
    have hcM : |c M| = 1 := by rcases hc M hM with h | h <;> simp [h]
    rw [abs_mul, hcM, one_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ M)]
  rw [heq, abs_neg] at habs_lhs
  linarith

/-- Any finite loopless multigraph with `|E| ≥ |V|` and `|E| ≥ 1` contains a simple cycle of
length `r ≥ 2` using pairwise distinct edges. -/
private lemma exists_cycle_of_card_le {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : E → V) :
    ∀ (N : ℕ) (Vs : Finset V) (Es : Finset E),
      Vs.card + Es.card ≤ N →
      (∀ e ∈ Es, u e ∈ Vs) →
      (∀ e ∈ Es, v e ∈ Vs) →
      (∀ e ∈ Es, u e ≠ v e) →
      Vs.card ≤ Es.card →
      Es.Nonempty →
      ∃ (r : ℕ) (_ : 2 ≤ r) (es : Fin r → E) (zs : Fin r → V),
        Function.Injective es ∧
        (∀ t, es t ∈ Es) ∧
        (∀ t, zs t ∈ Vs) ∧
        (∀ t : Fin r,
          let t' : Fin r := ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩
          (u (es t) = zs t ∧ v (es t) = zs t') ∨ (u (es t) = zs t' ∧ v (es t) = zs t)) := by
  intro N
  induction N with
  | zero =>
    intro Vs Es hN _ _ _ _ hEne
    have hpos : 0 < Es.card := Finset.card_pos.mpr hEne
    omega
  | succ N ih =>
    intro Vs Es hN hu hv huv hcard hEne
    let inc : V → Finset E := fun w => Es.filter fun e => u e = w ∨ v e = w
    by_cases hdeg0 : ∃ w ∈ Vs, (inc w).card = 0
    · rcases hdeg0 with ⟨w, hwVs, hw0⟩
      have hnotinc : ∀ e ∈ Es, u e ≠ w ∧ v e ≠ w := by
        intro e he
        have hnot : e ∉ inc w := by
          rw [Finset.card_eq_zero.mp hw0]
          exact Finset.notMem_empty e
        simp only [inc, Finset.mem_filter, he, true_and, not_or] at hnot
        exact hnot
      have hcard' : (Vs.erase w).card ≤ Es.card := by
        rw [Finset.card_erase_of_mem hwVs]
        omega
      have hN' : (Vs.erase w).card + Es.card ≤ N := by
        rw [Finset.card_erase_of_mem hwVs]
        have hpos : 1 ≤ Vs.card := Finset.card_pos.mpr ⟨w, hwVs⟩
        omega
      obtain ⟨r, hr, es, zs, hinj, hes, hzs, hmatch⟩ := ih (Vs.erase w) Es hN'
        (fun e he => Finset.mem_erase.mpr ⟨(hnotinc e he).1, hu e he⟩)
        (fun e he => Finset.mem_erase.mpr ⟨(hnotinc e he).2, hv e he⟩)
        huv hcard' hEne
      exact ⟨r, hr, es, zs, hinj, hes, fun t => Finset.mem_of_mem_erase (hzs t), hmatch⟩
    · by_cases hdeg1 : ∃ w ∈ Vs, (inc w).card = 1
      · rcases hdeg1 with ⟨w, hwVs, hw1⟩
        rcases Finset.card_eq_one.mp hw1 with ⟨e₀, he₀eq⟩
        have he₀_inc : e₀ ∈ inc w := by rw [he₀eq]; exact Finset.mem_singleton_self e₀
        have he₀Es : e₀ ∈ Es := (Finset.mem_filter.mp he₀_inc).1
        have hnotinc : ∀ e ∈ Es.erase e₀, u e ≠ w ∧ v e ≠ w := by
          intro e he
          rw [Finset.mem_erase] at he
          have hnot : e ∉ inc w := by
            rw [he₀eq]
            exact Finset.notMem_singleton.mpr he.1
          simp only [inc, Finset.mem_filter, he.2, true_and, not_or] at hnot
          exact hnot
        have hEs'_ne : (Es.erase e₀).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hE1 : Es.card = 1 := by
            have := Finset.card_erase_add_one he₀Es
            rw [hempty, Finset.card_empty] at this
            omega
          have hV2 : 2 ≤ Vs.card := by
            have hpair : ({u e₀, v e₀} : Finset V) ⊆ Vs := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hu e₀ he₀Es
              · rw [Finset.mem_singleton.mp hx']; exact hv e₀ he₀Es
            have h2 : ({u e₀, v e₀} : Finset V).card = 2 := Finset.card_pair (huv e₀ he₀Es)
            have := Finset.card_le_card hpair
            omega
          omega
        have hcard' : (Vs.erase w).card ≤ (Es.erase e₀).card := by
          rw [Finset.card_erase_of_mem hwVs, Finset.card_erase_of_mem he₀Es]
          omega
        have hN' : (Vs.erase w).card + (Es.erase e₀).card ≤ N := by
          rw [Finset.card_erase_of_mem hwVs, Finset.card_erase_of_mem he₀Es]
          have h1 : 1 ≤ Vs.card := Finset.card_pos.mpr ⟨w, hwVs⟩
          have h2 : 1 ≤ Es.card := Finset.card_pos.mpr ⟨e₀, he₀Es⟩
          omega
        obtain ⟨r, hr, es, zs, hinj, hes, hzs, hmatch⟩ := ih (Vs.erase w) (Es.erase e₀) hN'
          (fun e he => Finset.mem_erase.mpr ⟨(hnotinc e he).1, hu e (Finset.mem_of_mem_erase he)⟩)
          (fun e he => Finset.mem_erase.mpr ⟨(hnotinc e he).2, hv e (Finset.mem_of_mem_erase he)⟩)
          (fun e he => huv e (Finset.mem_of_mem_erase he)) hcard' hEs'_ne
        exact ⟨r, hr, es, zs, hinj, fun t => Finset.mem_of_mem_erase (hes t),
          fun t => Finset.mem_of_mem_erase (hzs t), hmatch⟩
      · -- Every vertex in Vs has degree ≥ 2: build a non-backtracking walk.
        have hdeg2 : ∀ w ∈ Vs, 2 ≤ (inc w).card := by
          intro w hw
          have h0 : (inc w).card ≠ 0 := fun h => hdeg0 ⟨w, hw, h⟩
          have h1 : (inc w).card ≠ 1 := fun h => hdeg1 ⟨w, hw, h⟩
          omega
        let other : V → E → V := fun w e => if u e = w then v e else u e
        have hnext : ∀ (w : V) (e : E), w ∈ Vs → e ∈ Es →
            ∃ e' ∈ Es, e' ≠ e ∧ (u e' = w ∨ v e' = w) := by
          intro w e hw _
          have hcard2 : 2 ≤ (inc w).card := hdeg2 w hw
          have hex : ((inc w).erase e).Nonempty := by
            have hle : (inc w).card - 1 ≤ ((inc w).erase e).card := Finset.pred_card_le_card_erase
            exact Finset.card_pos.mp (by omega)
          rcases hex with ⟨e', he'⟩
          rw [Finset.mem_erase] at he'
          have hfilt := Finset.mem_filter.mp he'.2
          exact ⟨e', hfilt.1, he'.1, hfilt.2⟩
        rcases hEne with ⟨e₀, he₀⟩
        -- Build the walk (z t, e t) by recursion on t : ℕ.
        let stepData : ℕ → {p : V × E // p.1 ∈ Vs ∧ p.2 ∈ Es ∧ (u p.2 = p.1 ∨ v p.2 = p.1)} :=
          Nat.rec
            ⟨(u e₀, e₀), hu e₀ he₀, he₀, Or.inl rfl⟩
            (fun _ cur =>
              let w' : V := other cur.1.1 cur.1.2
              have hw' : w' ∈ Vs := by
                dsimp only [w', other]
                split_ifs
                · exact hv cur.1.2 cur.2.2.1
                · exact hu cur.1.2 cur.2.2.1
              let hex := hnext w' cur.1.2 hw' cur.2.2.1
              ⟨(w', Classical.choose hex), hw',
                (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2⟩)
        let z : ℕ → V := fun t => (stepData t).1.1
        let e : ℕ → E := fun t => (stepData t).1.2
        have hz_mem : ∀ t, z t ∈ Vs := fun t => (stepData t).2.1
        have he_mem : ∀ t, e t ∈ Es := fun t => (stepData t).2.2.1
        have hinc_t : ∀ t, u (e t) = z t ∨ v (e t) = z t := fun t => (stepData t).2.2.2
        have hstep_other : ∀ t, z (t + 1) = other (z t) (e t) := fun _ => rfl
        have hstep_ne : ∀ t, e (t + 1) ≠ e t := fun t =>
          (Classical.choose_spec (hnext (other (z t) (e t)) (e t)
            (by dsimp only [other]; split_ifs; exact hv _ (he_mem t); exact hu _ (he_mem t))
            (he_mem t))).2.1
        have hstep_match : ∀ t,
            (u (e t) = z t ∧ v (e t) = z (t + 1)) ∨ (u (e t) = z (t + 1) ∧ v (e t) = z t) := by
          intro t
          rw [hstep_other t]
          dsimp only [other]
          rcases hinc_t t with h | h
          · rw [if_pos h]
            exact Or.inl ⟨h, rfl⟩
          · by_cases huw : u (e t) = z t
            · rw [if_pos huw]; exact Or.inl ⟨huw, rfl⟩
            · rw [if_neg huw]; exact Or.inr ⟨rfl, h⟩
        have hstep_z_ne : ∀ t, z t ≠ z (t + 1) := by
          intro t
          rcases hstep_match t with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact huv (e t) (he_mem t)
          · rw [← h1, ← h2]; exact (huv (e t) (he_mem t)).symm
        -- Pigeonhole on z 0, ..., z (Vs.card) finds a revisit.
        have hrevisit : ∃ b : ℕ, ∃ a < b, z a = z b := by
          by_contra hno
          push Not at hno
          have hinj_z : Set.InjOn z (Finset.range (Vs.card + 1) : Set ℕ) := by
            intro i _ j _ hij
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · exact (hno j i hlt hij).elim
            · rfl
            · exact (hno i j hgt hij.symm).elim
          have hmaps : Set.MapsTo z (Finset.range (Vs.card + 1) : Set ℕ) (Vs : Set V) :=
            fun i _ => hz_mem i
          have hle := Finset.card_le_card_of_injOn z hmaps hinj_z
          rw [Finset.card_range] at hle
          omega
        classical
        let b : ℕ := Nat.find hrevisit
        obtain ⟨a, hab, hzab⟩ := Nat.find_spec hrevisit
        have hdistinct : ∀ i j : ℕ, i < j → j < b → z i ≠ z j := by
          intro i j hij hjb hEq
          exact Nat.find_min hrevisit hjb ⟨i, hij, hEq⟩
        have hr_ge : 2 ≤ b - a := by
          by_contra hlt
          have h1 : b = a + 1 := by omega
          have hzab' : z a = z b := hzab
          rw [h1] at hzab'
          exact hstep_z_ne a hzab'
        let r : ℕ := b - a
        let es : Fin r → E := fun t => e (a + t.val)
        let zs : Fin r → V := fun t => z (a + t.val)
        refine ⟨r, hr_ge, es, zs, ?_, fun t => he_mem _, fun t => hz_mem _, ?_⟩
        · suffices hlt_ne : ∀ t₁ t₂ : Fin r, t₁.val < t₂.val → es t₁ ≠ es t₂ by
            intro t₁ t₂ heq
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · exact hlt_ne t₁ t₂ hlt heq
            · exact hlt_ne t₂ t₁ hlt heq.symm
          intro t₁ t₂ hlt heq
          have hne_succ : t₂.val ≠ t₁.val + 1 := by
            intro hs
            have : e (a + t₁.val + 1) = e (a + t₁.val) := by
              have hidx : a + t₂.val = a + t₁.val + 1 := by omega
              rw [← hidx]
              exact heq.symm
            exact hstep_ne (a + t₁.val) this
          -- Equal edges have equal unordered endpoint sets.
          have hpair : ({z (a + t₁.val), z (a + t₁.val + 1)} : Set V) =
              {z (a + t₂.val), z (a + t₂.val + 1)} := by
            have h1 : ({u (e (a + t₁.val)), v (e (a + t₁.val))} : Set V) =
                {z (a + t₁.val), z (a + t₁.val + 1)} := by
              rcases hstep_match (a + t₁.val) with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
              · rw [hu1, hv1]
              · rw [hu1, hv1, Set.pair_comm]
            have h2 : ({u (e (a + t₂.val)), v (e (a + t₂.val))} : Set V) =
                {z (a + t₂.val), z (a + t₂.val + 1)} := by
              rcases hstep_match (a + t₂.val) with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
              · rw [hu2, hv2]
              · rw [hu2, hv2, Set.pair_comm]
            rw [← h1, ← h2]
            change ({u (es t₁), v (es t₁)} : Set V) = {u (es t₂), v (es t₂)}
            rw [heq]
          have hmem : z (a + t₂.val) ∈ ({z (a + t₁.val), z (a + t₁.val + 1)} : Set V) := by
            rw [hpair]; exact Set.mem_insert _ _
          rcases hmem with hEq1 | hEq2
          · exact hdistinct (a + t₁.val) (a + t₂.val) (by omega) (by omega) hEq1.symm
          · exact hdistinct (a + t₁.val + 1) (a + t₂.val) (by omega) (by omega) hEq2.symm
        · intro t
          dsimp only [es, zs]
          by_cases hlast : t.val + 1 < r
          · have hmod : (t.val + 1) % r = t.val + 1 := Nat.mod_eq_of_lt hlast
            simpa only [hmod, add_assoc] using hstep_match (a + t.val)
          · have hlast_eq : t.val + 1 = r := by omega
            have hmod : (t.val + 1) % r = 0 := by rw [hlast_eq, Nat.mod_self]
            have hab_eq : a + t.val + 1 = b := by omega
            have hzm : z (a + t.val + 1) = z (a + 0) := by rw [hab_eq, add_zero, hzab]
            simpa only [hmod, ← hzm] using hstep_match (a + t.val)

/-- Continuous nonnegative distance weight strictly positive on an open set `s`. -/
private def openWeight' {Y : Type*} [MetricSpace Y] (s : Set Y) : Y → ℝ := by
  classical
  exact if sᶜ.Nonempty then fun y => Metric.infDist y sᶜ else fun _ => 1

private lemma continuous_openWeight' {Y : Type*} [MetricSpace Y] (s : Set Y) :
    Continuous (openWeight' s) := by
  classical
  unfold openWeight'
  split_ifs
  · exact Metric.continuous_infDist_pt sᶜ
  · exact continuous_const

private lemma openWeight'_nonneg {Y : Type*} [MetricSpace Y] (s : Set Y) (y : Y) :
    0 ≤ openWeight' s y := by
  classical
  unfold openWeight'
  split_ifs
  · exact Metric.infDist_nonneg
  · exact zero_le_one

private lemma openWeight'_pos_iff {Y : Type*} [MetricSpace Y] {s : Set Y} (hs : IsOpen s) (y : Y) :
    0 < openWeight' s y ↔ y ∈ s := by
  classical
  unfold openWeight'
  split_ifs with hne
  · dsimp only
    rw [← hs.isClosed_compl.notMem_iff_infDist_pos hne, Set.mem_compl_iff, not_not]
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    simp [hne]

private lemma continuous_sum_finset' {Y ι : Type*} [TopologicalSpace Y]
    (s : Finset ι) (f : ι → Y → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun y => ∑ i ∈ s, f i y) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hfa.add hfs

private lemma continuous_prod_finset' {Y ι : Type*} [TopologicalSpace Y]
    (s : Finset ι) (f : ι → Y → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun y => ∏ i ∈ s, f i y) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.prod_insert ha]
    exact hfa.mul hfs

/-- **Lemma 2.1 (disclosed-family covering lemma):** For every finite open cover `U` of a metric
space `Y` and every `k : ℕ`, there exist `k` disclosed families `C 0, ..., C (k - 1)`, each
refining `U`, such that every point `y : Y` misses at most `coverOrd U` of them. -/
theorem exists_disclosed_families_of_openCover {Y : Type*} [MetricSpace Y]
    {U : Finset (Set Y)} (hU : IsFiniteOpenCover U) (k : ℕ) :
    ∃ C : Fin k → Finset (Set Y),
      (∀ j : Fin k, IsDisclosedFamily (C j)) ∧
      (∀ j : Fin k, IsRefinement (C j) U) ∧
      (∀ y : Y, ∑ j : Fin k, disclosedMiss (C j) y ≤ coverOrd U) := by
  classical
  let p : ℕ := U.card
  let e : Fin p ≃ {s : Set Y // s ∈ U} := U.equivFin.symm
  let A : Fin p → Set Y := fun i => (e i).1
  let φ : Fin p → Y → ℝ := fun i => openWeight' (A i)
  let sumφ : Y → ℝ := fun y => ∑ i : Fin p, φ i y
  have hsumφ_pos : ∀ y : Y, 0 < sumφ y := by
    intro y
    obtain ⟨s, hsU, hys⟩ := hU.exists_mem y
    let i₀ : Fin p := e.symm ⟨s, hsU⟩
    have hi₀ : 0 < φ i₀ y := by
      have hAi₀ : A i₀ = s := by simp [A, i₀]
      rw [show φ i₀ y = openWeight' (A i₀) y from rfl,
        openWeight'_pos_iff (hU.1 _ (e i₀).2)]
      change y ∈ A i₀
      rw [hAi₀]
      exact hys
    exact Finset.sum_pos' (fun i _ => openWeight'_nonneg _ y) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  let f : Fin p → Y → ℝ := fun i y => φ i y / sumφ y
  have hf_cont : ∀ i : Fin p, Continuous (f i) := by
    intro i
    have hsum_cont : Continuous sumφ := continuous_sum_finset' _ _ fun l _ => continuous_openWeight' (A l)
    exact (continuous_openWeight' (A i)).div hsum_cont fun y => (hsumφ_pos y).ne'
  have hf_nn : ∀ i y, 0 ≤ f i y := fun i y =>
    div_nonneg (openWeight'_nonneg _ y) (le_of_lt (hsumφ_pos y))
  have hf_pos : ∀ i y, 0 < f i y ↔ y ∈ A i := by
    intro i y
    rw [show f i y = φ i y / sumφ y from rfl, div_pos_iff_of_pos_right (hsumφ_pos y),
      show φ i y = openWeight' (A i) y from rfl, openWeight'_pos_iff (hU.1 _ (e i).2)]
  -- Exponential weights with ternary-independent exponents a j i = 3 ^ (j * p + i).
  let a : Fin k → Fin p → ℕ := fun j i => 3 ^ (j.val * p + i.val)
  let w : Fin k → Fin p → ℝ := fun j i => Real.exp (a j i : ℝ)
  have hw_pos : ∀ j i, 0 < w j i := fun j i => Real.exp_pos _
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  let B : Fin k → Fin p → Set Y := fun j i =>
    {y : Y | ∀ i' : Fin p, i' ≠ i → Real.exp ε * (w j i' * f i' y) ≤ w j i * f i y}
  have hB_closed : ∀ j i, IsClosed (B j i) := by
    intro j i
    have heq : B j i = ⋂ i' : {i' : Fin p // i' ≠ i},
        {y : Y | Real.exp ε * (w j i'.1 * f i'.1 y) ≤ w j i * f i y} := by
      ext y
      simp [B]
    rw [heq]
    refine isClosed_iInter fun i' => isClosed_le ?_ ?_
    · exact continuous_const.mul (continuous_const.mul (hf_cont i'.1))
    · exact continuous_const.mul (hf_cont i)
  have hB_sub : ∀ j i, B j i ⊆ A i := by
    intro j i y hy
    rw [← hf_pos i y]
    by_contra hnot
    have hfi0 : f i y = 0 := le_antisymm (le_of_not_gt hnot) (hf_nn i y)
    obtain ⟨s, hsU, hys⟩ := hU.exists_mem y
    let i' : Fin p := e.symm ⟨s, hsU⟩
    have hfi'_pos : 0 < f i' y := (hf_pos i' y).mpr (by simpa [A, i'] using hys)
    have hne : i' ≠ i := fun h => by rw [h, hfi0] at hfi'_pos; exact lt_irrefl _ hfi'_pos
    have hle := hy i' hne
    rw [hfi0, mul_zero] at hle
    have hpos : 0 < Real.exp ε * (w j i' * f i' y) :=
      mul_pos (Real.exp_pos ε) (mul_pos (hw_pos j i') hfi'_pos)
    linarith
  have hB_disj : ∀ j : Fin k, ∀ i₁ i₂ : Fin p, i₁ ≠ i₂ → Disjoint (B j i₁) (B j i₂) := by
    intro j i₁ i₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have h1 : Real.exp ε * (w j i₂ * f i₂ y) ≤ w j i₁ * f i₁ y := hy₁ i₂ hne.symm
    have h2 : Real.exp ε * (w j i₁ * f i₁ y) ≤ w j i₂ * f i₂ y := hy₂ i₁ hne
    have hpos : 0 < w j i₁ * f i₁ y := mul_pos (hw_pos j i₁) ((hf_pos i₁ y).mpr (hB_sub j i₁ hy₁))
    have hgt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε_pos
    have hcomb : Real.exp ε * (Real.exp ε * (w j i₁ * f i₁ y)) ≤ w j i₁ * f i₁ y :=
      le_trans (mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos ε))) h1
    have hsq : 1 < Real.exp ε * Real.exp ε := by nlinarith
    nlinarith
  let C : Fin k → Finset (Set Y) := fun j =>
    (Finset.univ.image (B j)).filter fun s => s.Nonempty
  refine ⟨C, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_image.mp hs.1 with ⟨i, _, rfl⟩
      exact ⟨hB_closed j i, hs.2⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
      rcases Finset.mem_image.mp hs₁.1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hs₂.1 with ⟨i₂, _, rfl⟩
      exact hB_disj j i₁ i₂ fun h => hne (by rw [h])
  · intro j s hs
    rw [Finset.mem_filter] at hs
    rcases Finset.mem_image.mp hs.1 with ⟨i, _, rfl⟩
    exact ⟨A i, (e i).2, hB_sub j i⟩
  · intro y
    let S : Finset (Fin p) := Finset.univ.filter fun i => y ∈ A i
    have hS_ne : S.Nonempty := by
      obtain ⟨s, hsU, hys⟩ := hU.exists_mem y
      exact ⟨e.symm ⟨s, hsU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [A] using hys⟩⟩
    have hS_card : S.card ≤ coverOrd U + 1 := by
      have hcardA : S.card = Set.ncard {s : Set Y | s ∈ U ∧ y ∈ s} := by
        rw [pointMult_eq_filter_card]
        refine Finset.card_bij (fun i _ => A i) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨(e i).2, hi.2⟩
        · intro i₁ _ i₂ _ heq
          exact e.injective (Subtype.ext heq)
        · intro s hs
          rw [Finset.mem_filter] at hs
          refine ⟨e.symm ⟨s, hs.1⟩, ?_, by simp [A]⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [A] using hs.2⟩
      rw [hcardA]
      exact pointMult_le_coverOrd_add_one U y
    let J : Finset (Fin k) := Finset.univ.filter fun j => y ∉ disclosedUnion (C j)
    have hsum_eq : ∑ j : Fin k, disclosedMiss (C j) y = J.card := by
      have h1 : ∀ j : Fin k, disclosedMiss (C j) y = if j ∈ J then 1 else 0 := by
        intro j
        unfold disclosedMiss
        by_cases h : y ∈ disclosedUnion (C j)
        · simp [J, h]
        · simp [J, h]
      simp_rw [h1]
      simp [Finset.sum_boole]
    rw [hsum_eq]
    by_contra hgt
    push Not at hgt
    have hS_le_J : S.card ≤ J.card := by omega
    have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
    -- For each j ∈ J, pick a maximizer u(j) ∈ S and a near-tie competitor v(j) ∈ S.
    have hpair_ex : ∀ j : Fin k, j ∈ J →
        ∃ u v : Fin p, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧
          |(Real.log (f u y) - Real.log (f v y)) - ((a j v : ℝ) - (a j u : ℝ))| < ε := by
      intro j hjJ
      have hj_miss : y ∉ disclosedUnion (C j) := (Finset.mem_filter.mp hjJ).2
      obtain ⟨u, huS, hu_max⟩ := S.exists_max_image (fun i => w j i * f i y) hS_ne
      have hy_not_Bu : y ∉ B j u := by
        intro hyBu
        have hBu_mem : B j u ∈ C j := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem (B j) (Finset.mem_univ u), ⟨y, hyBu⟩⟩
        exact hj_miss (Set.mem_iUnion₂.mpr ⟨B j u, hBu_mem, hyBu⟩)
      simp only [B, Set.mem_setOf_eq, not_forall, not_le] at hy_not_Bu
      rcases hy_not_Bu with ⟨v, hvu, hlt⟩
      have hfu_pos : 0 < f u y := (hf_pos u y).mpr (Finset.mem_filter.mp huS).2
      have hfv_pos : 0 < f v y := by
        by_contra hnot
        have hfv0 : f v y = 0 := le_antisymm (le_of_not_gt hnot) (hf_nn v y)
        rw [hfv0, mul_zero, mul_zero] at hlt
        linarith [mul_pos (hw_pos j u) hfu_pos]
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hf_pos v y).mp hfv_pos⟩
      have hle_max : w j v * f v y ≤ w j u * f u y := hu_max v hvS
      have hlog1 : (a j v : ℝ) + Real.log (f v y) ≤ (a j u : ℝ) + Real.log (f u y) := by
        have h := Real.log_le_log (mul_pos (hw_pos j v) hfv_pos) hle_max
        rw [Real.log_mul (hw_pos j v).ne' hfv_pos.ne',
            Real.log_mul (hw_pos j u).ne' hfu_pos.ne',
            Real.log_exp, Real.log_exp] at h
        exact h
      have hlog2 : (a j u : ℝ) + Real.log (f u y) < ε + ((a j v : ℝ) + Real.log (f v y)) := by
        have h := Real.log_lt_log (mul_pos (hw_pos j u) hfu_pos) hlt
        rw [Real.log_mul (hw_pos j u).ne' hfu_pos.ne',
            Real.log_mul (Real.exp_pos ε).ne' (mul_pos (hw_pos j v) hfv_pos).ne',
            Real.log_mul (hw_pos j v).ne' hfv_pos.ne',
            Real.log_exp, Real.log_exp, Real.log_exp] at h
        exact h
      refine ⟨u, v, huS, hvS, hvu.symm, ?_⟩
      rw [abs_lt]
      constructor <;> linarith
    let uFn : Fin k → Fin p := fun j =>
      if h : j ∈ J then Classical.choose (hpair_ex j h) else hS_ne.choose
    let vFn : Fin k → Fin p := fun j =>
      if h : j ∈ J then Classical.choose (Classical.choose_spec (hpair_ex j h)) else hS_ne.choose
    have hspec : ∀ j (hj : j ∈ J), uFn j ∈ S ∧ vFn j ∈ S ∧ uFn j ≠ vFn j ∧
        |(Real.log (f (uFn j) y) - Real.log (f (vFn j) y)) - ((a j (vFn j) : ℝ) - (a j (uFn j) : ℝ))| < ε := by
      intro j hj
      dsimp only [uFn, vFn]
      rw [dif_pos hj, dif_pos hj]
      exact Classical.choose_spec (Classical.choose_spec (hpair_ex j hj))
    -- Extract a simple cycle in (S, J) with pairwise distinct edges.
    obtain ⟨r, hr, es, zs, hinj_es, hesJ, _, hmatch⟩ :=
      exists_cycle_of_card_le uFn vFn (S.card + J.card) S J le_rfl
        (fun j hj => (hspec j hj).1)
        (fun j hj => (hspec j hj).2.1)
        (fun j hj => (hspec j hj).2.2.1)
        hS_le_J hJ_ne
    -- Sum the near-tie inequalities around the cycle: log terms telescope to 0.
    let nxt : Fin r → Fin r := fun t => ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩
    have hstep_bound : ∀ t : Fin r,
        |(Real.log (f (zs t) y) - Real.log (f (zs (nxt t)) y)) -
          ((a (es t) (zs (nxt t)) : ℝ) - (a (es t) (zs t) : ℝ))| < ε := by
      intro t
      have hsp := (hspec (es t) (hesJ t)).2.2.2
      rcases hmatch t with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
      · rwa [hu1, hv1] at hsp
      · rw [hu1, hv1] at hsp
        have hneg :
            (Real.log (f (zs t) y) - Real.log (f (zs (nxt t)) y)) -
              ((a (es t) (zs (nxt t)) : ℝ) - (a (es t) (zs t) : ℝ)) =
            -((Real.log (f (zs (nxt t)) y) - Real.log (f (zs t) y)) -
              ((a (es t) (zs t) : ℝ) - (a (es t) (zs (nxt t)) : ℝ))) := by ring
        rw [hneg, abs_neg]
        exact hsp
    have htelescope : ∑ t : Fin r, (Real.log (f (zs t) y) - Real.log (f (zs (nxt t)) y)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hbij : ∑ t : Fin r, Real.log (f (zs (nxt t)) y) = ∑ t : Fin r, Real.log (f (zs t) y) := by
        refine Fintype.sum_equiv
          { toFun := nxt
            invFun := fun t => ⟨(t.val + r - 1) % r, Nat.mod_lt _ (by omega)⟩
            left_inv := fun t => Fin.ext (by
              dsimp [nxt]
              have ht := t.isLt
              by_cases h : t.val + 1 < r
              · rw [Nat.mod_eq_of_lt h]
                have : t.val + 1 + r - 1 = t.val + r := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
              · have heq : t.val + 1 = r := by omega
                rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
                omega)
            right_inv := fun t => Fin.ext (by
              dsimp [nxt]
              have ht := t.isLt
              by_cases h : t.val = 0
              · have hm : (t.val + r - 1) % r = r - 1 := by
                  rw [h, zero_add]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [hm]
                have hadd : r - 1 + 1 = r := by omega
                rw [hadd, Nat.mod_self, h]
              · have hm : (t.val + r - 1) % r = t.val - 1 := by
                  have h1 : t.val + r - 1 = (t.val - 1) + r := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hm]
                have hadd : t.val - 1 + 1 = t.val := by omega
                rw [hadd, Nat.mod_eq_of_lt ht]) }
          _ _ fun _ => rfl
      rw [hbij, sub_self]
    let intSum : ℤ := ∑ t : Fin r, ((a (es t) (zs (nxt t)) : ℤ) - (a (es t) (zs t) : ℤ))
    have hsum_small : |(intSum : ℝ)| < (r : ℝ) * ε := by
      have hcast : (intSum : ℝ) =
          -∑ t : Fin r, ((Real.log (f (zs t) y) - Real.log (f (zs (nxt t)) y)) -
            ((a (es t) (zs (nxt t)) : ℝ) - (a (es t) (zs t) : ℝ))) := by
        rw [Finset.sum_sub_distrib, htelescope, zero_sub, neg_neg]
        dsimp only [intSum]
        push_cast
        rfl
      rw [hcast, abs_neg]
      calc
        |∑ t : Fin r, ((Real.log (f (zs t) y) - Real.log (f (zs (nxt t)) y)) -
              ((a (es t) (zs (nxt t)) : ℝ) - (a (es t) (zs t) : ℝ)))|
            ≤ ∑ t : Fin r, |(Real.log (f (zs t) y) - Real.log (f (zs (nxt t)) y)) -
              ((a (es t) (zs (nxt t)) : ℝ) - (a (es t) (zs t) : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _t : Fin r, ε := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) ?_
            intro t _
            exact hstep_bound t
        _ = (r : ℝ) * ε := by simp
    -- On the other hand, intSum is a nonempty sum of ±3^n over distinct exponents, hence |intSum| ≥ 1.
    have hr_le_k : r ≤ k := by
      have := Fintype.card_le_of_injective es hinj_es
      simpa using this
    have hlt_one : (r : ℝ) * ε < 1 := by
      dsimp only [ε]
      have h1 : (r : ℝ) < (k : ℝ) + 1 := by
        have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le_k
        linarith
      rw [mul_one_div, div_lt_one (by positivity)]
      exact h1
    have hintSum_ne : intSum ≠ 0 := by
      let idxPos : Fin r → ℕ := fun t => (es t).val * p + (zs (nxt t)).val
      let idxNeg : Fin r → ℕ := fun t => (es t).val * p + (zs t).val
      have hzs_ne : ∀ t : Fin r, zs t ≠ zs (nxt t) := by
        intro t
        rcases hmatch t with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · rw [← hu1, ← hv1]; exact (hspec (es t) (hesJ t)).2.2.1
        · rw [← hu1, ← hv1]; exact (hspec (es t) (hesJ t)).2.2.1.symm
      have hdiv_unique : ∀ (j₁ j₂ : Fin k) (i₁ i₂ : Fin p),
          j₁.val * p + i₁.val = j₂.val * p + i₂.val → j₁ = j₂ ∧ i₁ = i₂ := by
        intro j₁ j₂ i₁ i₂ h
        have hj : j₁.val = j₂.val := by
          have h1 : (j₁.val * p + i₁.val) / p = j₁.val := by
            rw [mul_comm j₁.val p, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt i₁.isLt, add_zero]
          have h2 : (j₂.val * p + i₂.val) / p = j₂.val := by
            rw [mul_comm j₂.val p, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt i₂.isLt, add_zero]
          rw [← h1, h, h2]
        have hi : i₁.val = i₂.val := by rw [hj] at h; omega
        exact ⟨Fin.ext hj, Fin.ext hi⟩
      have hinj_pos : Function.Injective idxPos := fun t₁ t₂ h =>
        hinj_es (hdiv_unique _ _ _ _ h).1
      have hinj_neg : Function.Injective idxNeg := fun t₁ t₂ h =>
        hinj_es (hdiv_unique _ _ _ _ h).1
      have hdisj_pn : Disjoint (Finset.univ.image idxPos) (Finset.univ.image idxNeg) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨t₂, _, hEq⟩
        obtain ⟨hes_eq, hzs_eq⟩ := hdiv_unique _ _ _ _ hEq.symm
        have ht : t₁ = t₂ := hinj_es hes_eq
        subst ht
        exact hzs_ne t₁ hzs_eq.symm
      let F : Finset ℕ := Finset.univ.image idxPos ∪ Finset.univ.image idxNeg
      let c : ℕ → ℤ := fun n => if n ∈ Finset.univ.image idxPos then 1 else -1
      have hint_eq : intSum = ∑ n ∈ F, c n * (3 : ℤ) ^ n := by
        rw [Finset.sum_union hdisj_pn]
        have hpos_sum : ∑ n ∈ Finset.univ.image idxPos, c n * (3 : ℤ) ^ n =
            ∑ t : Fin r, (a (es t) (zs (nxt t)) : ℤ) := by
          rw [Finset.sum_image (fun x _ y _ h => hinj_pos h)]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hmem : idxPos t ∈ Finset.univ.image idxPos :=
            Finset.mem_image_of_mem idxPos (Finset.mem_univ t)
          simp only [c, if_pos hmem, one_mul, a, idxPos, Nat.cast_pow, Nat.cast_ofNat]
        have hneg_sum : ∑ n ∈ Finset.univ.image idxNeg, c n * (3 : ℤ) ^ n =
            -∑ t : Fin r, (a (es t) (zs t) : ℤ) := by
          rw [Finset.sum_image (fun x _ y _ h => hinj_neg h), ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hnot : idxNeg t ∉ Finset.univ.image idxPos :=
            Finset.disjoint_right.mp hdisj_pn (Finset.mem_image_of_mem idxNeg (Finset.mem_univ t))
          simp only [c, if_neg hnot, neg_one_mul, a, idxNeg, Nat.cast_pow, Nat.cast_ofNat]
        rw [hpos_sum, hneg_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      rw [hint_eq]
      refine sum_signed_pow_three_ne_zero ?_ c ?_
      · exact ⟨idxPos ⟨0, by omega⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      · intro n _; dsimp [c]; split_ifs <;> simp
    have hge_one : (1 : ℝ) ≤ |(intSum : ℝ)| := by
      have : (1 : ℤ) ≤ |intSum| := Int.one_le_abs hintSum_ne
      exact_mod_cast this
    linarith

/-- Corollary of Lemma 2.1 in indicator-sum form. -/
theorem exists_disclosed_families_ind_ge {Y : Type*} [MetricSpace Y]
    {U : Finset (Set Y)} (hU : IsFiniteOpenCover U) (k : ℕ) :
    ∃ C : Fin k → Finset (Set Y),
      (∀ j : Fin k, IsDisclosedFamily (C j)) ∧
      (∀ j : Fin k, IsRefinement (C j) U) ∧
      (∀ y : Y, k ≤ coverOrd U + ∑ j : Fin k, disclosedInd (C j) y) := by
  obtain ⟨C, hdis, href, hmiss⟩ := exists_disclosed_families_of_openCover hU k
  refine ⟨C, hdis, href, fun y => ?_⟩
  have hsum : ∑ j : Fin k, disclosedInd (C j) y + ∑ j : Fin k, disclosedMiss (C j) y = k := by
    rw [← Finset.sum_add_distrib]
    simp [disclosedInd_add_disclosedMiss]
  have := hmiss y
  omega

/-! ### 3. Markers, sweep-out shrinking, and discrete level functions (Section 2.2) -/

/-- A subset `K` is an `n`-tower for `T` if `K, T K, ..., T^{n - 1} K` are pairwise disjoint
(equivalently `K ∩ T^[j] K = ∅` for all `1 ≤ j < n`). -/
def IsTower {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (n : ℕ) (K : Set X) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < n → Disjoint K ((T : X → X)^[j] '' K)

lemma isTower_succ_iff_isNTower {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (n : ℕ) (K : Set X) :
    IsTower T (n + 1) K ↔ IsNTower T n K := by
  unfold IsTower IsNTower
  constructor <;> intro h j hj1 hj2 <;> exact h j hj1 (by omega)

lemma isTower_mono {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X} {n m : ℕ} {K L : Set X}
    (hnm : m ≤ n) (hLK : L ⊆ K) (hK : IsTower T n K) : IsTower T m L :=
  fun j hj1 hjm => (hK j hj1 (lt_of_lt_of_le hjm hnm)).mono hLK (Set.image_mono hLK)

lemma isTower_zpow_disjoint {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X} {n : ℕ} {K : Set X}
    (hK : IsTower T n K) {j : ℤ} (hj0 : j ≠ 0) (hj : |j| < (n : ℤ)) :
    Disjoint K (((T ^ j : X ≃ₜ X) : X → X) '' K) := by
  rcases lt_or_gt_of_ne hj0 with hneg | hpos
  · let k : ℕ := (-j).toNat
    have hk_eq : (k : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    have hk1 : 1 ≤ k := by omega
    have hkn : k < n := by
      have : -j < (n : ℤ) := by rw [abs_of_neg hneg] at hj; exact hj
      omega
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have hx' : (T : X → X)^[k] ((T ^ j) y) = y := by
      rw [← zpow_apply_iterate, hk_eq, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    exact Set.disjoint_left.mp (hK k hk1 hkn) hy ⟨(T ^ j) y, hx, hx'⟩
  · let k : ℕ := j.toNat
    have hk_eq : (k : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have hk1 : 1 ≤ k := by omega
    have hkn : k < n := by
      have : j < (n : ℤ) := by rw [abs_of_pos hpos] at hj; exact hj
      omega
    have hEq : (((T ^ j : X ≃ₜ X) : X → X) '' K) = (T : X → X)^[k] '' K := by
      ext x
      simp only [Set.mem_image, ← zpow_apply_iterate, hk_eq]
    rw [hEq]
    exact hK k hk1 hkn

/-- An `n`-marker is an open sweep-out set that is an `n`-tower. -/
def IsMarker {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (n : ℕ) (U : Set X) : Prop :=
  IsOpen U ∧ IsSweepOut T U ∧ IsTower T n U

lemma hasMarkerProperty_exists_marker {X : Type*} [TopologicalSpace X] {T : X ≃ₜ X}
    (hmark : HasMarkerProperty T) (n : ℕ) :
    ∃ U : Set X, U.Nonempty ∧ IsMarker T n U := by
  obtain ⟨U, hUo, hUne, hNt, hSw⟩ := hmark n
  exact ⟨U, hUne, hUo, hSw, isTower_mono (Nat.le_succ n) Set.Subset.rfl ((isTower_succ_iff_isNTower T n U).mpr hNt)⟩

/-- Symmetric `m`-step orbit thickening `W^[m] = ⋃_{|u| ≤ m} T^u W`. -/
def orbitThickening {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (W : Set X) (m : ℕ) : Set X :=
  ⋃ u ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ((T ^ u : X ≃ₜ X) : X → X) '' W

lemma mem_orbitThickening_iff {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (W : Set X)
    (m : ℕ) (x : X) :
    x ∈ orbitThickening T W m ↔ ∃ u : ℤ, |u| ≤ (m : ℤ) ∧ (T ^ u) x ∈ W := by
  simp only [orbitThickening, Set.mem_iUnion, Finset.mem_Icc, Set.mem_image]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, y, hyW, rfl⟩
    refine ⟨-u, ?_, ?_⟩
    · rw [abs_neg, abs_le]; exact ⟨hu1, hu2⟩
    · rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      exact hyW
  · rintro ⟨u, hu, hux⟩
    rw [abs_le] at hu
    refine ⟨-u, ⟨by omega, by omega⟩, (T ^ u) x, hux, ?_⟩
    rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
    rfl

lemma isOpen_orbitThickening {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) {W : Set X}
    (hW : IsOpen W) (m : ℕ) : IsOpen (orbitThickening T W m) := by
  refine isOpen_biUnion fun u _ => ?_
  exact (T ^ u).isOpenMap W hW

/-- **Lemma 2.2:** If `U` is an open sweep-out set on a compact metric space `(X, T)`, there exist
an open set `U'` with `closure U' ⊆ U` and `N : ℕ` whose symmetric translates `T^j U'` (`|j| ≤ N`)
cover `X`. Consequently `K = closure U'` is compact, contained in `U`, and every backward segment
`x, T⁻¹ x, ..., T^{-2N} x` meets `K`. -/
theorem exists_open_closure_subset_sweepOut {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X ≃ₜ X} {U : Set X} (hU : IsOpen U) (hSw : IsSweepOut T U) :
    ∃ (U' : Set X) (N : ℕ),
      IsOpen U' ∧
      closure U' ⊆ U ∧
      (⋃ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' U') = Set.univ ∧
      (∀ x : X, ∃ j : ℕ, j ≤ 2 * N ∧ (T ^ (-(j : ℤ))) x ∈ closure U') := by
  classical
  have hcover_U : (Set.univ : Set X) ⊆ ⋃ j : ℤ, ((T ^ j : X ≃ₜ X) : X → X) '' U := by
    rw [hSw]
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun j : ℤ => ((T ^ j : X ≃ₜ X) : X → X) '' U)
    (fun j => (T ^ j).isOpenMap U hU) hcover_U
  let N : ℕ := F.sup Int.natAbs
  have hN_cover : (⋃ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' U) =
      Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x hx
    have hx' := hF hx
    simp only [Set.mem_iUnion, exists_prop] at hx' ⊢
    rcases hx' with ⟨j, hjF, hxj⟩
    have hjN : j.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hjF
    have hj_mem : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      have : (j.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hjN
      omega
    exact ⟨j, hj_mem, hxj⟩
  have hseg : ∀ (U' : Set X),
      (⋃ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' U') = Set.univ →
      ∀ x : X, ∃ j : ℕ, j ≤ 2 * N ∧ (T ^ (-(j : ℤ))) x ∈ closure U' := by
    intro U' hU'cov x
    have hx : (T ^ (-(N : ℤ))) x ∈
        ⋃ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' U' := by
      rw [hU'cov]; exact Set.mem_univ _
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_image] at hx
    rcases hx with ⟨k, ⟨hk1, hk2⟩, y, hyU', hyEq⟩
    let j : ℕ := (N + k).toNat
    have hj_eq : (j : ℤ) = (N : ℤ) + k := Int.toNat_of_nonneg (by omega)
    refine ⟨j, by omega, ?_⟩
    have hEq : (T ^ (-(j : ℤ))) x = y := by
      apply (T ^ k).injective
      rw [hyEq, ← Homeomorph.mul_apply, ← zpow_add]
      have hexp : k + -(j : ℤ) = -(N : ℤ) := by omega
      rw [hexp]
    rw [hEq]
    exact subset_closure hyU'
  by_cases hUc : Uᶜ.Nonempty
  · let Um : ℕ → Set X := fun m => {x : X | 1 / ((m : ℝ) + 1) < Metric.infDist x Uᶜ}
    have hUm_open : ∀ m : ℕ, IsOpen (Um m) := fun m =>
      isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hUm_cl : ∀ m : ℕ, closure (Um m) ⊆ U := by
      intro m
      have hsub : Um m ⊆ {x : X | 1 / ((m : ℝ) + 1) ≤ Metric.infDist x Uᶜ} :=
        fun x hx => le_of_lt (show 1 / ((m : ℝ) + 1) < Metric.infDist x Uᶜ from hx)
      have hcl : IsClosed {x : X | 1 / ((m : ℝ) + 1) ≤ Metric.infDist x Uᶜ} :=
        isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
      refine (closure_minimal hsub hcl).trans fun x hx => ?_
      have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (by positivity) hx
      have hnot : x ∉ Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mpr hpos
      simpa using hnot
    have hUm_mono : Monotone Um := by
      intro m₁ m₂ hm x hx
      have hle : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact lt_of_le_of_lt hle hx
    let Wm : ℕ → Set X := fun m =>
      ⋃ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' Um m
    have hWm_open : ∀ m : ℕ, IsOpen (Wm m) := fun m =>
      isOpen_biUnion fun j _ => (T ^ j).isOpenMap (Um m) (hUm_open m)
    have hWm_cover : (Set.univ : Set X) ⊆ ⋃ m : ℕ, Wm m := by
      intro x _
      have hx : x ∈ ⋃ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' U := by
        rw [hN_cover]; exact Set.mem_univ x
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_image] at hx
      rcases hx with ⟨j, hj, y, hyU, rfl⟩
      have hpos : 0 < Metric.infDist y Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (by simpa using hyU)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      simp only [Wm, Set.mem_iUnion, Finset.mem_Icc, Set.mem_image]
      exact ⟨j, hj, y, hm, rfl⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Wm hWm_open hWm_cover
    let m₀ : ℕ := t.sup id
    have hWm₀_cov : Wm m₀ = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro x hx
      have hx' := ht hx
      simp only [Set.mem_iUnion, exists_prop] at hx'
      rcases hx' with ⟨m, hmt, hxm⟩
      have hle : m ≤ m₀ := Finset.le_sup (f := id) hmt
      simp only [Wm, Set.mem_iUnion, Finset.mem_Icc, Set.mem_image] at hxm ⊢
      rcases hxm with ⟨j, hj, y, hym, rfl⟩
      exact ⟨j, hj, y, hUm_mono hle hym, rfl⟩
    exact ⟨Um m₀, N, hUm_open m₀, hUm_cl m₀, hWm₀_cov, hseg (Um m₀) hWm₀_cov⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
    subst hUc
    exact ⟨Set.univ, N, isOpen_univ, by simp, hN_cover, hseg Set.univ hN_cover⟩

/-- **Lemma 2.3 (discrete level-function construction):** Suppose `K ⊆ W ⊆ X` where `K` is compact,
finitely many translates of `K` cover `X`, and `W` is open. Given continuous `c : X → [0, 1]` with
`c = 0` on `K` and `c = 1` outside `W`, there exists a bounded continuous nonnegative `ξ : X → ℝ`
satisfying `ξ (T x) = c (T x) * (ξ x + 1)` for all `x : X`, and consequently
`ξ ((T ^ i) x) = ξ x + i` for all `|i| ≤ m` whenever `x ∉ orbitThickening T W m`. -/
theorem exists_levelFunction {X : Type*} [TopologicalSpace X]
    {T : X ≃ₜ X} {K W : Set X}
    (hcov : ∃ M : ℕ, (⋃ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' K) =
      Set.univ)
    {c : X → ℝ} (hc_cont : Continuous c)
    (hc_range : ∀ x : X, c x ∈ Set.Icc (0 : ℝ) 1)
    (hc_K : ∀ x ∈ K, c x = 0)
    (hc_W : ∀ x, x ∉ W → c x = 1) :
    ∃ ξ : X → ℝ,
      Continuous ξ ∧
      (∃ B : ℝ, ∀ x : X, 0 ≤ ξ x ∧ ξ x ≤ B) ∧
      (∀ x : X, ξ (T x) = c (T x) * (ξ x + 1)) ∧
      (∀ (m : ℕ) (x : X), x ∉ orbitThickening T W m →
        ∀ i : ℤ, |i| ≤ (m : ℤ) → ξ ((T ^ i) x) = ξ x + (i : ℝ)) := by
  obtain ⟨M, hM⟩ := hcov
  have hhit : ∀ x : X, ∃ k : ℕ, k ≤ 2 * M ∧ (T ^ (-(k : ℤ))) x ∈ K := by
    intro x
    have hx : (T ^ (-(M : ℤ))) x ∈
        ⋃ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((T ^ j : X ≃ₜ X) : X → X) '' K := by
      rw [hM]; exact Set.mem_univ _
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_image] at hx
    rcases hx with ⟨j, ⟨hj1, hj2⟩, y, hyK, hyEq⟩
    let k : ℕ := (M + j).toNat
    have hk_eq : (k : ℤ) = (M : ℤ) + j := Int.toNat_of_nonneg (by omega)
    refine ⟨k, by omega, ?_⟩
    have hEq : (T ^ (-(k : ℤ))) x = y := by
      apply (T ^ j).injective
      rw [hyEq, ← Homeomorph.mul_apply, ← zpow_add]
      have hexp : j + -(k : ℤ) = -(M : ℤ) := by omega
      rw [hexp]
    rwa [hEq]
  let P : ℕ → X → ℝ := fun j x => ∏ r ∈ Finset.range (j + 1), c ((T ^ (-(r : ℤ))) x)
  have hP_cont : ∀ j : ℕ, Continuous (P j) := fun j =>
    continuous_prod_finset' _ _ fun r _ => hc_cont.comp (T ^ (-(r : ℤ))).continuous
  have hP_range : ∀ j x, 0 ≤ P j x ∧ P j x ≤ 1 := by
    intro j x
    dsimp only [P]
    induction (j + 1) with
    | zero => simp
    | succ n ihn =>
      rw [Finset.prod_range_succ]
      have hc := hc_range ((T ^ (-(n : ℤ))) x)
      exact ⟨mul_nonneg ihn.1 hc.1, by nlinarith [hc.1, hc.2, ihn.1, ihn.2]⟩
  have hP_zero : ∀ x : X, P (2 * M) x = 0 := by
    intro x
    obtain ⟨k, hk_le, hkK⟩ := hhit x
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k < 2 * M + 1)) ?_
    exact hc_K _ hkK
  have hP_shift : ∀ (j : ℕ) (x : X), c (T x) * P j x = P (j + 1) (T x) := by
    intro j x
    dsimp only [P]
    symm
    rw [Finset.prod_range_succ', mul_comm]
    have h0 : (T ^ (-((0 : ℕ) : ℤ))) (T x) = T x := by simp
    rw [h0]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    have h1 : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by push_cast; ring
    change (T ^ (-((r + 1 : ℕ) : ℤ))) ((T ^ (1 : ℤ)) x) = (T ^ (-(r : ℤ))) x
    rw [← Homeomorph.mul_apply, ← zpow_add, h1]
  let ξ : X → ℝ := fun x => ∑ j ∈ Finset.range (2 * M), P j x
  have hξ_rec : ∀ x : X, ξ (T x) = c (T x) * (ξ x + 1) := by
    intro x
    dsimp only [ξ]
    rw [mul_add, mul_one, Finset.mul_sum]
    have hsum_shift : ∑ j ∈ Finset.range (2 * M), c (T x) * P j x =
        ∑ j ∈ Finset.range (2 * M), P (j + 1) (T x) :=
      Finset.sum_congr rfl fun j _ => hP_shift j x
    rw [hsum_shift]
    have hP0 : P 0 (T x) = c (T x) := by
      dsimp only [P]
      rw [Finset.prod_range_one]
      have h0 : (T ^ (-((0 : ℕ) : ℤ))) (T x) = T x := by simp
      rw [h0]
    have h1 : (∑ j ∈ Finset.range (2 * M), P (j + 1) (T x)) + c (T x) =
        ∑ j ∈ Finset.range (2 * M + 1), P j (T x) := by
      rw [Finset.sum_range_succ', hP0]
    rw [h1, Finset.sum_range_succ, hP_zero (T x), add_zero]
  refine ⟨ξ, continuous_sum_finset' _ _ fun j _ => hP_cont j, ⟨(2 * M : ℝ), fun x => ?_⟩, hξ_rec, ?_⟩
  · constructor
    · exact Finset.sum_nonneg fun j _ => (hP_range j x).1
    · calc
        ∑ j ∈ Finset.range (2 * M), P j x ≤ ∑ _j ∈ Finset.range (2 * M), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (hP_range j x).2
        _ = (2 * M : ℝ) := by simp
  · intro m x hx
    have hnotW : ∀ u : ℤ, |u| ≤ (m : ℤ) → (T ^ u) x ∉ W := by
      intro u hu hmem
      exact hx ((mem_orbitThickening_iff T W m x).mpr ⟨u, hu, hmem⟩)
    have hpos_step : ∀ k : ℕ, k ≤ m → ξ ((T ^ (k : ℤ)) x) = ξ x + (k : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep : (T ^ ((k + 1 : ℕ) : ℤ)) x = T ((T ^ (k : ℤ)) x) := by
          rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
        rw [hstep, hξ_rec]
        have hc1 : c (T ((T ^ (k : ℤ)) x)) = 1 := by
          rw [← hstep]
          exact hc_W _ (hnotW (k + 1 : ℕ) (by
            rw [abs_of_nonneg (Int.natCast_nonneg _)]
            exact Int.ofNat_le.mpr hk))
        rw [hc1, one_mul, ih (by omega)]
        push_cast
        ring
    have hneg_step : ∀ k : ℕ, k ≤ m → ξ ((T ^ (-(k : ℤ))) x) = ξ x - (k : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep : T ((T ^ (-((k + 1 : ℕ) : ℤ))) x) = (T ^ (-(k : ℤ))) x := by
          change (T ^ (1 : ℤ)) ((T ^ (-((k + 1 : ℕ) : ℤ))) x) = _
          rw [← Homeomorph.mul_apply, ← zpow_add]
          have hexp : (1 : ℤ) + -((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
          rw [hexp]
        have hrec := hξ_rec ((T ^ (-((k + 1 : ℕ) : ℤ))) x)
        rw [hstep] at hrec
        have hc1 : c ((T ^ (-(k : ℤ))) x) = 1 :=
          hc_W _ (hnotW (-(k : ℤ)) (by
            rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
            exact Int.ofNat_le.mpr (by omega)))
        rw [hc1, one_mul, ih (by omega)] at hrec
        push_cast at hrec ⊢
        linarith
    intro i hi
    rcases le_or_gt 0 i with hnn | hneg
    · let k : ℕ := i.toNat
      have hk_eq : (k : ℤ) = i := Int.toNat_of_nonneg hnn
      have hk_le : k ≤ m := by
        rw [abs_of_nonneg hnn] at hi
        omega
      rw [← hk_eq, hpos_step k hk_le]
      push_cast
      rfl
    · let k : ℕ := (-i).toNat
      have hk_eq : -(k : ℤ) = i := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ -i)
        omega
      have hk_le : k ≤ m := by
        rw [abs_of_neg hneg] at hi
        omega
      rw [← hk_eq, hneg_step k hk_le]
      push_cast
      ring

/-! ### 4. Disclosed intervals (Section 2.3, Lemmas 2.4–2.5) -/

/-- A subset of `ℝ` is a (nonempty) closed interval if it has the form `[c, d]` with `c ≤ d`. -/
def IsClosedInterval (I : Set ℝ) : Prop :=
  ∃ c d : ℝ, c ≤ d ∧ I = Set.Icc c d

lemma IsClosedInterval.isClosed {I : Set ℝ} (h : IsClosedInterval I) : IsClosed I := by
  rcases h with ⟨c, d, _, rfl⟩
  exact isClosed_Icc

lemma IsClosedInterval.nonempty {I : Set ℝ} (h : IsClosedInterval I) : I.Nonempty := by
  rcases h with ⟨c, d, hcd, rfl⟩
  exact ⟨c, Set.left_mem_Icc.mpr hcd⟩

lemma IsClosedInterval.inter {I₁ I₂ : Set ℝ} (h₁ : IsClosedInterval I₁) (h₂ : IsClosedInterval I₂)
    (hne : (I₁ ∩ I₂).Nonempty) : IsClosedInterval (I₁ ∩ I₂) := by
  rcases h₁ with ⟨c₁, d₁, _, rfl⟩
  rcases h₂ with ⟨c₂, d₂, _, rfl⟩
  rcases hne with ⟨x, ⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩
  refine ⟨max c₁ c₂, min d₁ d₂, le_trans (max_le hx1 hx3) (le_min hx2 hx4), ?_⟩
  exact Set.Icc_inter_Icc

/-- In any open interval `(u, v)` (`u < v`), there exists a point avoiding any finite set of
fractional parts (modulo `1`). -/
private lemma exists_mem_Ioo_fract_notMem {u v : ℝ} (huv : u < v) (F : Finset ℝ) :
    ∃ r ∈ Set.Ioo u v, ∀ f ∈ F, Int.fract r ≠ Int.fract f := by
  have hcnt : (⋃ f ∈ (F : Set ℝ), Set.range (fun n : ℤ => Int.fract f + (n : ℝ))).Countable :=
    F.countable_toSet.biUnion fun _ _ => Set.countable_range _
  have huncnt : ¬ (Set.Ioo u v).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real huv, not_le]
    exact Cardinal.aleph0_lt_continuum
  have hne : (Set.Ioo u v \ ⋃ f ∈ (F : Set ℝ), Set.range (fun n : ℤ => Int.fract f + (n : ℝ))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact huncnt (hcnt.mono hempty)
  rcases hne with ⟨r, hrIoo, hrNot⟩
  refine ⟨r, hrIoo, fun f hf hfr => hrNot ?_⟩
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨f, hf, ⌊r⌋, ?_⟩
  rw [← hfr]
  linarith [Int.fract_add_floor r]

/-- **Lemma 2.4:** For every `η > 0` and `a < b`, there exists a finite disclosed family `I` of
closed intervals in `[a, b)`, each of diameter `< η`, such that every integer coset `t + ℤ` meets
`[a, b] \ ⋃ I` in at most one point. -/
theorem exists_disclosed_intervals_coset {η a b : ℝ} (hη : 0 < η) (hab : a < b) :
    ∃ I : Finset (Set ℝ),
      IsDisclosedFamily I ∧
      (∀ s ∈ I, IsClosedInterval s ∧ s ⊆ Set.Ico a b ∧ Metric.diam s < η) ∧
      (∀ t : ℝ, Set.Subsingleton
        ((Set.range (fun n : ℤ => t + (n : ℝ))) ∩ (Set.Icc a b \ disclosedUnion I))) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (b - a) / η)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep : (b - a) / (N : ℝ) < η / 2 := by
    have h1 : 2 * (b - a) / η < (N : ℝ) := by
      have : (N₀ : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
      linarith
    have h2 : 2 * (b - a) < (N : ℝ) * η := (div_lt_iff₀ hη).mp h1
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  -- Choose a = r 0 < r 1 < ... < r N = b with consecutive gaps < η and r 1, ..., r N having
  -- pairwise distinct fractional parts.
  let δ₀ : ℝ := (b - a) / (4 * (N : ℝ))
  have hδ₀ : 0 < δ₀ := by positivity
  have hgrid : ∀ k : ℕ, k ≤ N →
      ∃ r : Fin (k + 1) → ℝ,
        r ⟨0, Nat.zero_lt_succ k⟩ = a ∧
        (∀ i : Fin (k + 1), i.val = N → r i = b) ∧
        (∀ i : Fin (k + 1), 0 < i.val → i.val < N →
          a + (i.val : ℝ) * ((b - a) / (N : ℝ)) - δ₀ < r i ∧
          r i < a + (i.val : ℝ) * ((b - a) / (N : ℝ)) + δ₀) ∧
        (∀ i : Fin (k + 1), 0 < i.val → i.val < N → Int.fract (r i) ≠ Int.fract b) ∧
        (∀ i j : Fin (k + 1), 0 < i.val → 0 < j.val → i ≠ j →
          Int.fract (r i) ≠ Int.fract (r j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => a, rfl, fun i hi => by omega, fun i h1 _ => by omega,
        fun i h1 _ => by omega, fun i j _ _ hne => (hne (Fin.ext (by omega))).elim⟩
    | succ k ih =>
      intro hkN
      obtain ⟨r, hr0, hrN, hbounds, hneb, hdist⟩ := ih (by omega)
      by_cases hlast : k + 1 = N
      · let r' : Fin (k + 2) → ℝ := fun i =>
          if h : i.val < k + 1 then r ⟨i.val, h⟩ else b
        refine ⟨r', ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [r']; split_ifs <;> [exact hr0; omega]
        · intro i hi
          dsimp only [r']; split_ifs <;> [omega; rfl]
        · intro i h1 h2
          dsimp only [r']; split_ifs with hlt
          · exact hbounds ⟨i.val, hlt⟩ h1 h2
          · omega
        · intro i h1 h2
          dsimp only [r']; split_ifs with hlt
          · exact hneb ⟨i.val, hlt⟩ h1 h2
          · omega
        · intro i j hi hj hne
          dsimp only [r']; split_ifs with hi' hj' hj'
          · exact hdist ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ hi hj (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
          · exact hneb ⟨i.val, hi'⟩ hi (by omega)
          · exact (hneb ⟨j.val, hj'⟩ hj (by omega)).symm
          · exact (hne (Fin.ext (by omega))).elim
      · let F : Finset ℝ := insert b (Finset.univ.image r)
        let center : ℝ := a + ((k + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ))
        obtain ⟨rk, hrkIoo, hrkNot⟩ := exists_mem_Ioo_fract_notMem (by linarith : center - δ₀ < center + δ₀) F
        let r' : Fin (k + 2) → ℝ := fun i =>
          if h : i.val < k + 1 then r ⟨i.val, h⟩ else rk
        refine ⟨r', ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [r']; split_ifs <;> [exact hr0; omega]
        · intro i hi; omega
        · intro i h1 h2
          dsimp only [r']; split_ifs with hi'
          · exact hbounds ⟨i.val, hi'⟩ h1 h2
          · have heq : i.val = k + 1 := by omega
            rw [heq]; exact hrkIoo
        · intro i h1 h2
          dsimp only [r']; split_ifs with hi'
          · exact hneb ⟨i.val, hi'⟩ h1 h2
          · exact hrkNot b (Finset.mem_insert_self _ _)
        · intro i j hi hj hne
          dsimp only [r']; split_ifs with hi' hj' hj'
          · exact hdist ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ hi hj (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
          · exact (hrkNot (r ⟨i.val, hi'⟩) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).symm
          · exact hrkNot (r ⟨j.val, hj'⟩) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · exact (hne (Fin.ext (by omega))).elim
  obtain ⟨r, hr0, hrN, hbounds, _, hdist⟩ := hgrid N le_rfl
  have hr_last : r ⟨N, Nat.lt_succ_self N⟩ = b := hrN ⟨N, Nat.lt_succ_self N⟩ rfl
  have hr_bounds_all : ∀ i : Fin (N + 1),
      a + (i.val : ℝ) * ((b - a) / (N : ℝ)) - δ₀ ≤ r i ∧
      r i ≤ a + (i.val : ℝ) * ((b - a) / (N : ℝ)) + δ₀ := by
    intro i
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext h0
      rw [hi0, hr0]; simp; constructor <;> linarith
    · by_cases hN' : i.val = N
      · rw [hrN i hN', hN']
        have : a + (N : ℝ) * ((b - a) / (N : ℝ)) = b := by field_simp; ring
        rw [this]; constructor <;> linarith
      · have hb := hbounds i (by omega) (by omega)
        exact ⟨le_of_lt hb.1, le_of_lt hb.2⟩
  have hr_gap_pos : ∀ i : Fin N, 2 * δ₀ ≤ r i.succ - r i.castSucc := by
    intro i
    have h1 := (hr_bounds_all i.castSucc).2
    have h2 := (hr_bounds_all i.succ).1
    have h4 : (b - a) / (N : ℝ) = 4 * δ₀ := by dsimp [δ₀]; field_simp
    have hdiff : a + (i.succ.val : ℝ) * ((b - a) / (N : ℝ)) -
        (a + (i.castSucc.val : ℝ) * ((b - a) / (N : ℝ))) = (b - a) / (N : ℝ) := by
      simp [Fin.val_succ, add_mul]
    linarith
  have hr_gap_lt : ∀ i : Fin N, r i.succ - r i.castSucc < η := by
    intro i
    have h1 := (hr_bounds_all i.castSucc).1
    have h2 := (hr_bounds_all i.succ).2
    have h4 : (b - a) / (N : ℝ) = 4 * δ₀ := by dsimp [δ₀]; field_simp
    have hdiff : a + (i.succ.val : ℝ) * ((b - a) / (N : ℝ)) -
        (a + (i.castSucc.val : ℝ) * ((b - a) / (N : ℝ))) = (b - a) / (N : ℝ) := by
      simp [Fin.val_succ, add_mul]
    linarith
  -- Minimum circle distance between distinct r i, r j (1 ≤ i, j ≤ N).
  let dCircle : Fin N → Fin N → ℝ := fun i j =>
    dist ((r i.succ : ℝ) : UnitAddCircle) ((r j.succ : ℝ) : UnitAddCircle)
  have hmod_dist : ∀ i j : Fin N, i ≠ j → 0 < dCircle i j := by
    intro i j hne
    dsimp only [dCircle]
    rw [dist_pos]
    intro hEq
    have hfr : Int.fract (r i.succ) = Int.fract (r j.succ) := by
      have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
      have h1 : ((Int.fract (r i.succ) : ℝ) : UnitAddCircle) = ((r i.succ : ℝ) : UnitAddCircle) := by
        rw [QuotientAddGroup.eq]
        refine ⟨⌊r i.succ⌋, ?_⟩
        simp only [zsmul_eq_mul, mul_one]
        have := Int.fract_add_floor (r i.succ)
        linarith
      have h2 : ((Int.fract (r j.succ) : ℝ) : UnitAddCircle) = ((r j.succ : ℝ) : UnitAddCircle) := by
        rw [QuotientAddGroup.eq]
        refine ⟨⌊r j.succ⌋, ?_⟩
        simp only [zsmul_eq_mul, mul_one]
        have := Int.fract_add_floor (r j.succ)
        linarith
      rw [← h1, ← h2] at hEq
      have hIco₁ : Int.fract (r i.succ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hIco₂ : Int.fract (r j.succ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hIco₁ hIco₂).mp hEq
    exact hdist i.succ j.succ (Nat.succ_pos _) (Nat.succ_pos _)
      (fun h => hne (Fin.succ_injective _ h)) hfr
  -- Choose ε > 0 smaller than δ₀ / 2, 1 / 4, and one-third the circle distance between distinct r i.succ.
  let pairs : Finset {p : Fin N × Fin N // p.1 ≠ p.2} := Finset.univ
  let Sε : Finset ℝ := insert (min (δ₀ / 2) (1 / 4))
    (pairs.image fun p => dCircle p.1.1 p.1.2 / 3)
  let ε : ℝ := Sε.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact lt_min (half_pos hδ₀) (by norm_num)
    · rcases Finset.mem_image.mp hv' with ⟨p, _, rfl⟩
      exact div_pos (hmod_dist p.1.1 p.1.2 p.2) (by norm_num)
  have hε_δ₀ : ε ≤ δ₀ / 2 :=
    (Finset.min'_le Sε _ (Finset.mem_insert_self _ _)).trans (min_le_left _ _)
  have hε_quarter : ε ≤ 1 / 4 :=
    (Finset.min'_le Sε _ (Finset.mem_insert_self _ _)).trans (min_le_right _ _)
  have hε_mod : ∀ i j : Fin N, i ≠ j → 3 * ε ≤ dCircle i j := by
    intro i j hne
    have hmem : dCircle i j / 3 ∈ Sε :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨(i, j), hne⟩, Finset.mem_univ _, rfl⟩)
    have hle : ε ≤ dCircle i j / 3 := Finset.min'_le Sε _ hmem
    linarith
  -- Define the N closed intervals left after removing (r_i - ε, r_i + ε) (1 ≤ i < N) and (b - ε, b].
  let leftEnd : Fin N → ℝ := fun i => if i.val = 0 then a else r i.castSucc + ε
  let rightEnd : Fin N → ℝ := fun i => r i.succ - ε
  let seg : Fin N → Set ℝ := fun i => Set.Icc (leftEnd i) (rightEnd i)
  have hle_ends : ∀ i : Fin N, leftEnd i < rightEnd i := by
    intro i
    have hgap := hr_gap_pos i
    dsimp only [leftEnd, rightEnd]
    split_ifs with h0
    · have hi0 : i.castSucc = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext h0
      rw [hi0, hr0] at hgap
      linarith
    · linarith
  have hr_mono : Monotone r := by
    intro i j hij
    induction j using Fin.inductionOn with
    | zero =>
      rw [Fin.le_zero_iff.mp hij]
    | succ j ih =>
      by_cases hEq : i = j.succ
      · rw [hEq]
      · have hle : i ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by
          have h1 : i.val ≤ j.val + 1 := hij
          have h2 : i.val ≠ j.val + 1 := fun h => hEq (Fin.ext h)
          simp [Fin.val_castSucc]; omega)
        have h1 := ih hle
        have h2 := hr_gap_pos j
        linarith
  have hseg_disj : Pairwise (Function.onFun Disjoint seg) := by
    suffices hlt_disj : ∀ i j : Fin N, i.val < j.val → Disjoint (seg i) (seg j) by
      intro i j hne
      change Disjoint (seg i) (seg j)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hlt_disj i j hlt
      · exact (hlt_disj j i hlt).symm
    intro i j hlt
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hj0 : j.val ≠ 0 := by omega
    have h1 : x ≤ r i.succ - ε := hxi.2
    have h2 : r j.castSucc + ε ≤ x := by
      have hxj1 := hxj.1
      dsimp only [leftEnd] at hxj1
      split_ifs at hxj1
      · omega
      · exact hxj1
    have h3 : r i.succ ≤ r j.castSucc := hr_mono (Fin.le_iff_val_le_val.mpr (by simp; omega))
    linarith
  let I : Finset (Set ℝ) := Finset.univ.image seg
  refine ⟨I, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact ⟨isClosed_Icc, ⟨leftEnd i, Set.left_mem_Icc.mpr (le_of_lt (hle_ends i))⟩⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_image.mp hs₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨i₂, _, rfl⟩
    exact hseg_disj fun h => hne (by rw [h])
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    refine ⟨⟨leftEnd i, rightEnd i, le_of_lt (hle_ends i), rfl⟩, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, ?_⟩
      · have h1 : a ≤ leftEnd i := by
          dsimp only [leftEnd]
          split_ifs
          · exact le_rfl
          · have := hr_mono (Fin.zero_le i.castSucc)
            rw [show r 0 = a from hr0] at this
            linarith
        exact le_trans h1 hx.1
      · have h2 : rightEnd i < b := by
          have := hr_mono (show i.succ ≤ ⟨N, Nat.lt_succ_self N⟩ from
            Fin.le_iff_val_le_val.mpr (by dsimp [Fin.val_succ]; omega))
          rw [hr_last] at this
          dsimp only [rightEnd]
          linarith
        exact lt_of_le_of_lt hx.2 h2
    · rw [Real.diam_Icc (le_of_lt (hle_ends i))]
      have hgap := hr_gap_lt i
      dsimp only [leftEnd, rightEnd]
      split_ifs with h0
      · have hi0 : i.castSucc = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext h0
        rw [hi0, hr0] at hgap
        linarith
      · linarith
  · intro t x hx y hy
    -- Any point z ∈ [a, b] \ ⋃ I lies in (r i.succ - ε, r i.succ + ε) for some i : Fin N.
    have hgap_mem : ∀ z : ℝ, z ∈ Set.Icc a b \ disclosedUnion I →
        ∃ i : Fin N, |z - r i.succ| < ε := by
      intro z ⟨⟨hza, hzb⟩, hznot⟩
      -- Find the first i : Fin N with z ≤ r i.succ.
      have hex : ∃ k : ℕ, ∃ hk : k < N, z ≤ r ⟨k + 1, Nat.succ_lt_succ hk⟩ :=
        ⟨N - 1, by omega, by
          have hidx : (⟨N - 1 + 1, Nat.succ_lt_succ (by omega : N - 1 < N)⟩ : Fin (N + 1)) =
              ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, hr_last]; exact hzb⟩
      let k := Nat.find hex
      obtain ⟨hk, hzk⟩ := Nat.find_spec hex
      let i : Fin N := ⟨k, hk⟩
      have hzk_i : z ≤ r i.succ := hzk
      have hz_gt_prev : k = 0 ∨ r i.castSucc < z := by
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · refine Or.inr ?_
          by_contra hle
          push Not at hle
          have hprev : r ⟨(k - 1) + 1, Nat.succ_lt_succ (by omega : k - 1 < N)⟩ = r i.castSucc := by
            congr 1; apply Fin.ext; dsimp [i]; omega
          exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, by rwa [hprev]⟩
      -- Since z ∉ seg i, either z < leftEnd i or rightEnd i < z.
      have hnot_segi : z ∉ seg i := fun h =>
        hznot (Set.mem_iUnion₂.mpr ⟨seg i, Finset.mem_image_of_mem seg (Finset.mem_univ i), h⟩)
      by_cases hright : rightEnd i < z
      · refine ⟨i, abs_lt.mpr ⟨?_, ?_⟩⟩
        · dsimp only [rightEnd] at hright; linarith
        · linarith
      · push Not at hright
        have hleft : z < leftEnd i := by
          by_contra hge
          exact hnot_segi ⟨le_of_not_gt hge, hright⟩
        have hk_ne0 : k ≠ 0 := by
          intro hk0
          dsimp only [leftEnd, i] at hleft
          simp only [hk0, ↓reduceIte] at hleft
          linarith
        have hprev_lt : r i.castSucc < z := hz_gt_prev.resolve_left hk_ne0
        dsimp only [leftEnd, i] at hleft
        simp only [hk_ne0, ↓reduceIte] at hleft
        let i' : Fin N := ⟨k - 1, by omega⟩
        have hi'_succ : i'.succ = i.castSucc := Fin.ext (by dsimp [i', i]; omega)
        refine ⟨i', abs_lt.mpr ⟨?_, ?_⟩⟩
        · rw [hi'_succ]; linarith
        · rw [hi'_succ]; linarith
    obtain ⟨i, hi⟩ := hgap_mem x hx.2
    obtain ⟨j, hj⟩ := hgap_mem y hy.2
    -- Since x, y ∈ t + ℤ, their projections to UnitAddCircle are equal!
    have hcirc_xy : (x : UnitAddCircle) = (y : UnitAddCircle) := by
      rcases hx.1 with ⟨n₁, rfl⟩
      rcases hy.1 with ⟨n₂, rfl⟩
      rw [QuotientAddGroup.eq]
      refine ⟨n₂ - n₁, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_sub]
      ring
    -- Use the 1-Lipschitz circle projection to show i = j.
    have hdist_ri_x : dist ((x : ℝ) : UnitAddCircle) ((r i.succ : ℝ) : UnitAddCircle) ≤ |x - r i.succ| := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      exact QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)
    have hdist_rj_y : dist ((y : ℝ) : UnitAddCircle) ((r j.succ : ℝ) : UnitAddCircle) ≤ |y - r j.succ| := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      exact QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)
    have hij : i = j := by
      by_contra hne
      have h3ε : 3 * ε ≤ dist ((r i.succ : ℝ) : UnitAddCircle) ((r j.succ : ℝ) : UnitAddCircle) :=
        hε_mod i j hne
      have htri : dist ((r i.succ : ℝ) : UnitAddCircle) ((r j.succ : ℝ) : UnitAddCircle) ≤
          dist ((r i.succ : ℝ) : UnitAddCircle) ((x : ℝ) : UnitAddCircle) +
          dist ((y : ℝ) : UnitAddCircle) ((r j.succ : ℝ) : UnitAddCircle) := by
        rw [hcirc_xy]
        exact dist_triangle _ _ _
      rw [dist_comm ((r i.succ : ℝ) : UnitAddCircle) ((x : ℝ) : UnitAddCircle)] at htri
      linarith
    subst hij
    -- Now |x - y| < 2 * ε ≤ 1 / 2, and x - y ∈ ℤ, so x = y!
    rcases hx.1 with ⟨n₁, rfl⟩
    rcases hy.1 with ⟨n₂, rfl⟩
    have hdiff : |((n₁ - n₂ : ℤ) : ℝ)| < 1 := by
      have heq : ((n₁ - n₂ : ℤ) : ℝ) = (t + (n₁ : ℝ) - r i.succ) - (t + (n₂ : ℝ) - r i.succ) := by
        push_cast; ring
      rw [heq]
      have htri := abs_sub (t + (n₁ : ℝ) - r i.succ) (t + (n₂ : ℝ) - r i.succ)
      linarith
    have hn_eq : n₁ = n₂ := by
      have h2 := abs_lt.mp hdiff
      have hlo : (-1 : ℤ) < n₁ - n₂ := Int.cast_lt.mp (by exact_mod_cast h2.1)
      have hhi : n₁ - n₂ < (1 : ℤ) := Int.cast_lt.mp (by exact_mod_cast h2.2)
      omega
    rw [hn_eq]

/-- **Lemma 2.5:** For every integer `q ≥ 2` and `η > 0`, there exists a disclosed family `J` of
closed intervals in `[0, q)` of diameter `< η` and a partition `J_fam : Fin q → Finset (Set ℝ)` of
`J` into `q` disclosed subfamilies such that for every `t ∈ [0, 1)`, the progression
`t + {0, ..., q - 1}` intersects at least `q - 2` of the subfamilies `J_fam j`. -/
theorem exists_disclosed_intervals_partition {q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) :
    ∃ (J : Finset (Set ℝ)) (J_fam : Fin q → Finset (Set ℝ)),
      IsDisclosedFamily J ∧
      (∀ s ∈ J, IsClosedInterval s ∧ s ⊆ Set.Ico (0 : ℝ) (q : ℝ) ∧ Metric.diam s < η) ∧
      Pairwise (Function.onFun Disjoint J_fam) ∧
      Finset.univ.biUnion J_fam = J ∧
      (∀ j : Fin q, IsDisclosedFamily (J_fam j)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1,
        q - 2 ≤ (by classical exact (Finset.univ.filter fun j : Fin q =>
          ∃ k : Fin q, t + (k.val : ℝ) ∈ disclosedUnion (J_fam j)).card)) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨I, hI_dis, hI_props, hI_coset⟩ := exists_disclosed_intervals_coset hη hq_pos
  -- Choose q - 1 pairwise disjoint closed intervals E 1, ..., E (q - 1) in [0, q) of length > 1.
  let L : ℝ := 1 + 1 / (2 * (q : ℝ))
  let g : ℝ := 1 / (4 * (q : ℝ) ^ 2)
  have hL_gt1 : 1 < L := by dsimp [L]; linarith [show (0 : ℝ) < 1 / (2 * (q : ℝ)) by positivity]
  have hg_pos : 0 < g := by positivity
  let E : Fin q → Set ℝ := fun j =>
    if j.val = 0 then ∅
    else Set.Icc (((j.val - 1 : ℕ) : ℝ) * (L + g)) (((j.val - 1 : ℕ) : ℝ) * (L + g) + L)
  have hE_closed : ∀ j : Fin q, j.val ≠ 0 → IsClosedInterval (E j) := by
    intro j hj
    dsimp only [E]
    rw [if_neg hj]
    exact ⟨_, _, by linarith, rfl⟩
  have hE_sub : ∀ j : Fin q, E j ⊆ Set.Ico (0 : ℝ) (q : ℝ) := by
    intro j x hx
    dsimp only [E] at hx
    split_ifs at hx with hj
    · exact hx.elim
    · refine ⟨le_trans (by positivity) hx.1, ?_⟩
      have hqm1 : ((j.val - 1 : ℕ) : ℝ) ≤ (q : ℝ) - 2 := by
        have : j.val - 1 + 2 ≤ q := by omega
        have : ((j.val - 1 : ℕ) : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hbound : ((j.val - 1 : ℕ) : ℝ) * (L + g) + L < (q : ℝ) := by
        have hstep1 : ((j.val - 1 : ℕ) : ℝ) * (L + g) + L ≤ ((q : ℝ) - 2) * (L + g) + L := by
          have : 0 ≤ L + g := by positivity
          nlinarith
        have hstep2 : ((q : ℝ) - 2) * (L + g) + L =
            (q : ℝ) - 1 + ((q : ℝ) - 1) / (2 * (q : ℝ)) + ((q : ℝ) - 2) / (4 * (q : ℝ) ^ 2) := by
          dsimp only [L, g]
          field_simp
          ring
        have hterm1 : ((q : ℝ) - 1) / (2 * (q : ℝ)) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hterm2 : ((q : ℝ) - 2) / (4 * (q : ℝ) ^ 2) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          nlinarith
        linarith
      exact lt_of_le_of_lt hx.2 hbound
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    suffices hlt_disj : ∀ i j : Fin q, i.val < j.val → Disjoint (E i) (E j) by
      intro i j hne
      change Disjoint (E i) (E j)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hlt_disj i j hlt
      · exact (hlt_disj j i hlt).symm
    intro i j hlt
    by_cases hi0 : i.val = 0
    · simp [E, hi0]
    · have hj0 : j.val ≠ 0 := by omega
      dsimp only [E]
      split_ifs
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hle : ((i.val - 1 : ℕ) : ℝ) + 1 ≤ ((j.val - 1 : ℕ) : ℝ) := by
        have : i.val - 1 + 1 ≤ j.val - 1 := by omega
        exact_mod_cast this
      have hpos : 0 ≤ L + g := by positivity
      nlinarith [hxi.2, hxj.1]
  -- Define J_fam j = {s ∩ E j | s ∈ I, (s ∩ E j).Nonempty} (empty when j = 0).
  let J_fam : Fin q → Finset (Set ℝ) := fun j =>
    (I.image fun s => s ∩ E j).filter fun u => u.Nonempty
  let J : Finset (Set ℝ) := Finset.univ.biUnion J_fam
  have hJfam_props : ∀ j : Fin q, ∀ u ∈ J_fam j,
      IsClosedInterval u ∧ u ⊆ E j ∧ u ⊆ Set.Ico (0 : ℝ) (q : ℝ) ∧ Metric.diam u < η := by
    intro j u hu
    rw [Finset.mem_filter] at hu
    rcases Finset.mem_image.mp hu.1 with ⟨s, hsI, rfl⟩
    have hj0 : j.val ≠ 0 := by
      intro h0
      rcases hu.2 with ⟨x, _, hxE⟩
      simp [E, h0] at hxE
    obtain ⟨hIs, hIsub, hIdiam⟩ := hI_props s hsI
    refine ⟨hIs.inter (hE_closed j hj0) hu.2, Set.inter_subset_right,
      Set.inter_subset_left.trans hIsub, ?_⟩
    have hbd : Bornology.IsBounded s := by
      rcases hIs with ⟨c, d, _, rfl⟩
      exact Metric.isBounded_Icc c d
    exact lt_of_le_of_lt (Metric.diam_mono Set.inter_subset_left hbd) hIdiam
  have hJ_dis : IsDisclosedFamily J := by
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨j, _, huj⟩
      have hp := (hJfam_props j u huj).1
      exact ⟨hp.isClosed, hp.nonempty⟩
    · intro u₁ hu₁ u₂ hu₂ hne
      rcases Finset.mem_biUnion.mp hu₁ with ⟨j₁, _, huj₁⟩
      rcases Finset.mem_biUnion.mp hu₂ with ⟨j₂, _, huj₂⟩
      by_cases hj : j₁ = j₂
      · subst hj
        rw [Finset.mem_filter] at huj₁ huj₂
        rcases Finset.mem_image.mp huj₁.1 with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp huj₂.1 with ⟨s₂, hs₂, rfl⟩
        have hsne : s₁ ≠ s₂ := fun h => hne (by rw [h])
        exact (hI_dis.2 hs₁ hs₂ hsne).mono Set.inter_subset_left Set.inter_subset_left
      · exact (hE_disj hj).mono (hJfam_props j₁ u₁ huj₁).2.1 (hJfam_props j₂ u₂ huj₂).2.1
  have hJfam_disj : Pairwise (Function.onFun Disjoint J_fam) := by
    intro j₁ j₂ hne
    change Disjoint (J_fam j₁) (J_fam j₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases (hJfam_props j₁ u hu₁).1.nonempty with ⟨x, hxu⟩
    exact Set.disjoint_left.mp (hE_disj hne) ((hJfam_props j₁ u hu₁).2.1 hxu)
      ((hJfam_props j₂ u hu₂).2.1 hxu)
  refine ⟨J, J_fam, hJ_dis, ?_, hJfam_disj, rfl, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨j, _, huj⟩
    obtain ⟨h1, _, h3, h4⟩ := hJfam_props j u huj
    exact ⟨h1, h3, h4⟩
  · intro j
    refine ⟨fun u hu => hJ_dis.1 u (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hu⟩), ?_⟩
    exact hJ_dis.2.mono (fun u hu => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hu⟩)
  · intro t ht
    -- For each j with 1 ≤ j < q, find k : Fin q with t + k ∈ E j.
    have hhit_E : ∀ j : Fin q, j.val ≠ 0 → ∃ k : Fin q, t + (k.val : ℝ) ∈ E j := by
      intro j hj
      let a_j : ℝ := ((j.val - 1 : ℕ) : ℝ) * (L + g)
      have ha_nn : 0 ≤ a_j := by positivity
      by_cases hle : a_j ≤ t
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only [E]
        rw [if_neg hj]
        simp only [Nat.cast_zero, add_zero]
        exact ⟨hle, by linarith [ht.2, hL_gt1]⟩
      · push Not at hle
        let k : ℕ := Nat.ceil (a_j - t)
        have hk_ge : a_j - t ≤ (k : ℝ) := Nat.le_ceil (a_j - t)
        have hk_lt : (k : ℝ) < a_j - t + 1 := Nat.ceil_lt_add_one (by linarith)
        have hmem_E : t + (k : ℝ) ∈ E j := by
          dsimp only [E]
          rw [if_neg hj]
          exact ⟨by linarith, by linarith [hL_gt1]⟩
        have hlt_q : t + (k : ℝ) < (q : ℝ) := (hE_sub j hmem_E).2
        have hk_lt_q : k < q := by
          have : (k : ℝ) < (q : ℝ) := by linarith [ht.1]
          exact Nat.cast_lt.mp this
        exact ⟨⟨k, hk_lt_q⟩, hmem_E⟩
    let nz : Finset (Fin q) := Finset.univ.filter fun j : Fin q => j.val ≠ 0
    have hnz_card : nz.card = q - 1 := by
      have hcompl : nz = Finset.univ.erase ⟨0, by omega⟩ := by
        ext j
        simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun h => ⟨Fin.ne_of_val_ne h, trivial⟩, fun h => Fin.val_ne_of_ne h.1⟩
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    let good : Finset (Fin q) := Finset.univ.filter fun j : Fin q =>
      ∃ k : Fin q, t + (k.val : ℝ) ∈ disclosedUnion (J_fam j)
    let bad : Finset (Fin q) := nz \ good
    have hbad_le : bad.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro j₁ hj₁ j₂ hj₂
      rw [Finset.mem_sdiff] at hj₁ hj₂
      have hj₁0 : j₁.val ≠ 0 := (Finset.mem_filter.mp hj₁.1).2
      have hj₂0 : j₂.val ≠ 0 := (Finset.mem_filter.mp hj₂.1).2
      obtain ⟨k₁, hk₁⟩ := hhit_E j₁ hj₁0
      obtain ⟨k₂, hk₂⟩ := hhit_E j₂ hj₂0
      have hmiss : ∀ (j : Fin q) (k : Fin q), j ∉ good → t + (k.val : ℝ) ∈ E j →
          t + (k.val : ℝ) ∈ Set.range (fun n : ℤ => t + (n : ℝ)) ∩
            (Set.Icc (0 : ℝ) (q : ℝ) \ disclosedUnion I) := by
        intro j k hjnot htkE
        have hsub := hE_sub j htkE
        refine ⟨⟨(k.val : ℤ), by simp⟩, ⟨hsub.1, le_of_lt hsub.2⟩, fun hmemI => hjnot ?_⟩
        rcases Set.mem_iUnion₂.mp hmemI with ⟨s, hsI, htks⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, k, ?_⟩
        have hmemJ : s ∩ E j ∈ J_fam j := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hsI, ⟨t + (k.val : ℝ), htks, htkE⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨s ∩ E j, hmemJ, htks, htkE⟩
      have hEq := hI_coset t (hmiss j₁ k₁ hj₁.2 hk₁) (hmiss j₂ k₂ hj₂.2 hk₂)
      by_contra hne
      exact Set.disjoint_left.mp (hE_disj hne) hk₁ (hEq ▸ hk₂)
    have hsub_union : nz ⊆ good ∪ bad := fun j hj => by
      by_cases hg : j ∈ good
      · exact Finset.mem_union_left _ hg
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hg⟩)
    have hle := (Finset.card_le_card hsub_union).trans (Finset.card_union_le good bad)
    rw [hnz_card] at hle
    have hgood_ge : q - 2 ≤ good.card := by omega
    convert hgood_ge

/-! ### 5. A marker from bounded visits (Section 2.4, Lemma 2.6) -/

/-- Any compact `L`-tower in a compact metric space has an open neighborhood whose closure is still
an `L`-tower. -/
private lemma exists_open_nbhd_closure_isTower {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    {T : Z ≃ₜ Z} {L : ℕ} {K : Set Z} (hK_comp : IsCompact K) (hK_tower : IsTower T L K) :
    ∃ U : Set Z, IsOpen U ∧ K ⊆ U ∧ IsTower T L (closure U) := by
  classical
  -- For each 1 ≤ j < L, K and T^[j] '' K are disjoint compact sets, hence separated by d j > 0.
  let idx : Finset ℕ := Finset.Ico 1 L
  have hsep : ∀ j : ℕ, j ∈ idx → ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ x' y' : Z, dist x' x ≤ r → dist y' y ≤ r →
        (T : Z → Z)^[j] y' ≠ x' := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hdisj : Disjoint K ((T : Z → Z)^[j] '' K) := hK_tower j hj.1 hj.2
    have hTj_comp : IsCompact ((T : Z → Z)^[j] '' K) := hK_comp.image (T.continuous.iterate j)
    -- Minimum distance between K and T^[j] '' K.
    have hex_d : ∃ d : ℝ, 0 < d ∧ ∀ a ∈ K, ∀ b ∈ (T : Z → Z)^[j] '' K, d ≤ dist a b := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨1, one_pos, fun _ ha => ha.elim⟩
      · have hprod : IsCompact (K ×ˢ ((T : Z → Z)^[j] '' K)) := hK_comp.prod hTj_comp
        obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
          hprod.exists_isMinOn (hKne.prod (hKne.image _)) continuous_dist.continuousOn
        have hne : a₀ ≠ b₀ := fun h => Set.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
        exact ⟨dist a₀ b₀, dist_pos.mpr hne, fun a ha b hb => by
          change dist a₀ b₀ ≤ dist a b
          exact hmin (Set.mk_mem_prod ha hb)⟩
    obtain ⟨d, hd_pos, hd_le⟩ := hex_d
    have huc : UniformContinuous ((T : Z → Z)^[j]) :=
      CompactSpace.uniformContinuous_of_continuous (T.continuous.iterate j)
    obtain ⟨η, hη, hη_mod⟩ := Metric.uniformContinuous_iff.mp huc (d / 3) (by positivity)
    refine ⟨min (η / 2) (d / 3), lt_min (half_pos hη) (by positivity), fun x hx y hy x' y' hx' hy' hEq => ?_⟩
    have hy'y : dist y' y < η := lt_of_le_of_lt (le_trans hy' (min_le_left _ _)) (by linarith)
    have hTdist : dist ((T : Z → Z)^[j] y') ((T : Z → Z)^[j] y) < d / 3 := hη_mod hy'y
    have hx'x : dist x' x ≤ d / 3 := le_trans hx' (min_le_right _ _)
    have hmain : d ≤ dist x ((T : Z → Z)^[j] y) := hd_le x hx _ ⟨y, hy, rfl⟩
    rw [← hEq] at hx'x
    have htri : dist x ((T : Z → Z)^[j] y) ≤ dist x ((T : Z → Z)^[j] y') + dist ((T : Z → Z)^[j] y') ((T : Z → Z)^[j] y) :=
      dist_triangle _ _ _
    rw [dist_comm x ((T : Z → Z)^[j] y')] at htri
    linarith
  choose r hr_pos hr_sep using hsep
  let S : Finset ℝ := insert 1 (idx.attach.image fun j => r j.1 j.2)
  let r₀ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hr₀_pos : 0 < r₀ := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact one_pos
    · rcases Finset.mem_image.mp hv' with ⟨j, _, rfl⟩
      exact hr_pos j.1 j.2
  have hr₀_le : ∀ j (hj : j ∈ idx), r₀ ≤ r j hj := fun j hj =>
    Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨j, hj⟩)))
  let U : Set Z := ⋃ x ∈ K, Metric.ball x (r₀ / 2)
  refine ⟨U, isOpen_biUnion fun _ _ => Metric.isOpen_ball,
    fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (half_pos hr₀_pos)), ?_⟩
  -- Every point of closure U is within distance r₀ of some point of K.
  have hcl_close : ∀ z ∈ closure U, ∃ x ∈ K, dist z x ≤ r₀ := by
    intro z hz
    rcases Metric.mem_closure_iff.mp hz (r₀ / 2) (half_pos hr₀_pos) with ⟨w, hwU, hzw⟩
    rcases Set.mem_iUnion₂.mp hwU with ⟨x, hxK, hwx⟩
    exact ⟨x, hxK, by linarith [dist_triangle z w x, show dist w x < r₀ / 2 from hwx]⟩
  intro j hj1 hjL
  rw [Set.disjoint_left]
  rintro x' hx' ⟨y', hy', hEq⟩
  obtain ⟨x, hxK, hx'x⟩ := hcl_close x' hx'
  obtain ⟨y, hyK, hy'y⟩ := hcl_close y' hy'
  have hj_idx : j ∈ idx := Finset.mem_Ico.mpr ⟨hj1, hjL⟩
  exact hr_sep j hj_idx x hxK y hyK x' y' (hx'x.trans (hr₀_le j hj_idx))
    (hy'y.trans (hr₀_le j hj_idx)) hEq

/-- Merging step for Lemma 2.6: given open sets `U, V` whose closures are `4 * r`-towers (`r ≥ 1`),
there exists an open set `W` whose closure is an `r`-tower with `U ⊆ W` and
`V ⊆ W ∪ (T ^ (-(2 * r : ℤ))) '' W`. -/
private lemma merge_towers {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    {T : Z ≃ₜ Z} {r : ℕ} (hr : 1 ≤ r) {U V : Set Z}
    (hUo : IsOpen U) (hVo : IsOpen V)
    (hU_tower : IsTower T (4 * r) (closure U))
    (hV_tower : IsTower T (4 * r) (closure V)) :
    ∃ W : Set Z, IsOpen W ∧ IsTower T r (closure W) ∧
      U ⊆ W ∧ V ⊆ W ∪ ((T ^ (-(2 * r : ℤ)) : Z ≃ₜ Z) : Z → Z) '' W := by
  -- Choose open O' ⊇ closure U whose closure O = closure O' is still a 4r-tower.
  obtain ⟨O', hO'o, hU_sub_O', hO_tower⟩ :=
    exists_open_nbhd_closure_isTower isClosed_closure.isCompact hU_tower
  let O : Set Z := closure O'
  have hO_cl : IsClosed O := isClosed_closure
  let Ir : Finset ℤ := Finset.Icc (-((r : ℤ) - 1)) ((r : ℤ) - 1)
  let forbid : ℤ → Set Z := fun a => ⋃ i ∈ Ir, ((T ^ (i - a) : Z ≃ₜ Z) : Z → Z) '' O
  have hforbid_cl : ∀ a : ℤ, IsClosed (forbid a) := fun a =>
    isClosed_biUnion_finset fun i _ => ((T ^ (i - a)).isClosedMap O hO_cl)
  let V0 : Set Z := V \ forbid 0
  let V2 : Set Z := V \ forbid (2 * r : ℤ)
  have hV0o : IsOpen V0 := hVo.sdiff (hforbid_cl 0)
  have hV2o : IsOpen V2 := hVo.sdiff (hforbid_cl (2 * r : ℤ))
  -- forbid 0 and forbid (2r) are disjoint because O is a 4r-tower.
  have hforbid_disj : Disjoint (forbid 0) (forbid (2 * r : ℤ)) := by
    rw [Set.disjoint_left]
    intro z hz0 hz2
    simp only [forbid, Ir, Set.mem_iUnion, Set.mem_image, Finset.mem_Icc] at hz0 hz2
    rcases hz0 with ⟨i₁, hi₁, y₁, hy₁O, hEq₁⟩
    rcases hz2 with ⟨i₂, hi₂, y₂, hy₂O, hEq₂⟩
    have hdiff : i₂ - (2 * r : ℤ) - (i₁ - 0) ≠ 0 ∧ |i₂ - (2 * r : ℤ) - (i₁ - 0)| < (4 * r : ℤ) := by
      constructor
      · omega
      · rw [abs_lt]; constructor <;> omega
    have hEq : y₁ = (T ^ (i₂ - (2 * r : ℤ) - (i₁ - 0))) y₂ := by
      apply (T ^ (i₁ - 0)).injective
      rw [hEq₁, ← hEq₂, ← Homeomorph.mul_apply, ← zpow_add]
      have hexp : i₁ - 0 + (i₂ - (2 * r : ℤ) - (i₁ - 0)) = i₂ - (2 * r : ℤ) := by ring
      rw [hexp]
    exact Set.disjoint_left.mp (isTower_zpow_disjoint hO_tower hdiff.1 hdiff.2) hy₁O ⟨y₂, hy₂O, hEq.symm⟩
  let W : Set Z := U ∪ V0 ∪ ((T ^ (2 * r : ℤ) : Z ≃ₜ Z) : Z → Z) '' V2
  have hWo : IsOpen W := (hUo.union hV0o).union ((T ^ (2 * r : ℤ)).isOpenMap V2 hV2o)
  refine ⟨W, hWo, ?_, fun z hz => Or.inl (Or.inl hz), ?_⟩
  · -- Prove closure W is an r-tower.
    have hclW : closure W = closure U ∪ closure V0 ∪ ((T ^ (2 * r : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure V2 := by
      rw [closure_union, closure_union, Homeomorph.image_closure]
    -- Helper: closure (V \ forbid a) is disjoint from T^(j - a) '' O' for |j| < r.
    have hcl_Va_disj_U : ∀ (a : ℤ) (j : ℤ), |j| < (r : ℤ) →
        Disjoint (((T ^ a : Z ≃ₜ Z) : Z → Z) '' closure (V \ forbid a))
          (((T ^ j : Z ≃ₜ Z) : Z → Z) '' closure U) := by
      intro a j hj
      rw [Set.disjoint_left]
      rintro z ⟨v, hv, rfl⟩ ⟨u, hu, hEq⟩
      have hjIr : j ∈ Ir := by
        rw [Finset.mem_Icc]
        rw [abs_lt] at hj
        omega
      have hopen_sub : ((T ^ (j - a) : Z ≃ₜ Z) : Z → Z) '' O' ⊆ forbid a := by
        intro w hw
        exact Set.mem_iUnion₂.mpr ⟨j, hjIr, Set.image_mono subset_closure hw⟩
      have hVa_sub : V \ forbid a ⊆ (((T ^ (j - a) : Z ≃ₜ Z) : Z → Z) '' O')ᶜ :=
        fun w hw hmem => hw.2 (hopen_sub hmem)
      have hcl_sub : closure (V \ forbid a) ⊆ (((T ^ (j - a) : Z ≃ₜ Z) : Z → Z) '' O')ᶜ :=
        closure_minimal hVa_sub (((T ^ (j - a)).isOpenMap O' hO'o).isClosed_compl)
      have hv_in : v ∈ ((T ^ (j - a) : Z ≃ₜ Z) : Z → Z) '' O' := by
        refine ⟨u, hU_sub_O' hu, ?_⟩
        apply (T ^ a).injective
        rw [← Homeomorph.mul_apply, ← zpow_add, add_sub_cancel]
        exact hEq
      exact hcl_sub hv hv_in
    -- Helper: T^a (closure V_a) and T^(j+b) (closure V_b) are disjoint for a, b ∈ {0, 2r} and 0 < |j| < r.
    have hcl_Va_disj_Vb : ∀ (a b j : ℤ), (a = 0 ∨ a = (2 * r : ℤ)) → (b = 0 ∨ b = (2 * r : ℤ)) →
        j ≠ 0 → |j| < (r : ℤ) →
        Disjoint (((T ^ a : Z ≃ₜ Z) : Z → Z) '' closure (V \ forbid a))
          (((T ^ (j + b) : Z ≃ₜ Z) : Z → Z) '' closure (V \ forbid b)) := by
      intro a b j ha hb hj0 hj
      have hsubA : closure (V \ forbid a) ⊆ closure V := closure_mono Set.diff_subset
      have hsubB : closure (V \ forbid b) ⊆ closure V := closure_mono Set.diff_subset
      rw [Set.disjoint_left]
      rintro z ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hEq⟩
      have hdiff : j + b - a ≠ 0 ∧ |j + b - a| < (4 * r : ℤ) := by
        rw [abs_lt] at hj ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> constructor <;> omega
      have hEq' : v₁ = (T ^ (j + b - a)) v₂ := by
        apply (T ^ a).injective
        rw [← Homeomorph.mul_apply, ← zpow_add, add_sub_cancel]
        exact hEq.symm
      exact Set.disjoint_left.mp (isTower_zpow_disjoint hV_tower hdiff.1 hdiff.2)
        (hsubA hv₁) ⟨v₂, hsubB hv₂, hEq'.symm⟩
    intro j hj1 hjr
    rw [hclW, Set.disjoint_left]
    rintro z hz ⟨w, hw, rfl⟩
    have hj_lt : |(j : ℤ)| < (r : ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg j)]; omega
    have hnj_lt : |(-(j : ℤ))| < (r : ℤ) := by rw [abs_neg]; exact hj_lt
    have hj_ne : (j : ℤ) ≠ 0 := by omega
    have hzw : ((T : Z → Z)^[j] w) = (T ^ (j : ℤ)) w := (zpow_apply_iterate T j w).symm
    have hmem0 : ∀ s : Set Z, s = ((T ^ (0 : ℤ) : Z ≃ₜ Z) : Z → Z) '' s := by
      intro s; ext x; simp
    have hmem_shift : ∀ (c : ℤ) (s : Set Z) (x : Z),
        x ∈ ((T ^ c : Z ≃ₜ Z) : Z → Z) '' s →
        (T ^ (j : ℤ)) x ∈ ((T ^ ((j : ℤ) + c) : Z ≃ₜ Z) : Z → Z) '' s := by
      rintro c s _ ⟨y, hy, rfl⟩
      exact ⟨y, hy, by rw [← Homeomorph.mul_apply, ← zpow_add]⟩
    -- 9 cases from (closure U ∪ closure V0 ∪ T^{2r} closure V2) × itself.
    rcases hz with (hzU | hzV0) | hzV2 <;> rcases hw with (hwU | hwV0) | hwV2
    · exact Set.disjoint_left.mp (isTower_mono (by omega : r ≤ 4 * r) Set.Subset.rfl hU_tower j hj1 hjr)
        hzU ⟨w, hwU, rfl⟩
    · have hz' : ((T : Z → Z)^[j] w) ∈ ((T ^ (0 : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure U := by
        simpa [← hmem0] using hzU
      have hw' : ((T : Z → Z)^[j] w) ∈ ((T ^ (j : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure V0 :=
        ⟨w, hwV0, hzw.symm⟩
      -- Shift by T^(-j): w ∈ closure V0 ∩ T^(-j) (closure U).
      have h1 : w ∈ ((T ^ (0 : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure V0 := by simpa [← hmem0] using hwV0
      have h2 : w ∈ ((T ^ (-(j : ℤ)) : Z ≃ₜ Z) : Z → Z) '' closure U :=
        ⟨(T : Z → Z)^[j] w, hzU, by
          rw [hzw, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
      exact Set.disjoint_left.mp (hcl_Va_disj_U 0 (-(j : ℤ)) hnj_lt) h1 h2
    · -- z ∈ closure U, w ∈ T^{2r} closure V2, z = T^j w.
      have h1 : w ∈ ((T ^ (2 * r : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure V2 := hwV2
      have h2 : w ∈ ((T ^ (-(j : ℤ)) : Z ≃ₜ Z) : Z → Z) '' closure U :=
        ⟨(T : Z → Z)^[j] w, hzU, by
          rw [hzw, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
      exact Set.disjoint_left.mp (hcl_Va_disj_U (2 * r : ℤ) (-(j : ℤ)) hnj_lt) h1 h2
    · -- z ∈ closure V0, w ∈ closure U, z = T^j w.
      have h1 : (T : Z → Z)^[j] w ∈ ((T ^ (0 : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure V0 := by
        simpa [← hmem0] using hzV0
      have h2 : (T : Z → Z)^[j] w ∈ ((T ^ (j : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure U :=
        ⟨w, hwU, hzw.symm⟩
      exact Set.disjoint_left.mp (hcl_Va_disj_U 0 (j : ℤ) hj_lt) h1 h2
    · -- z ∈ closure V0, w ∈ closure V0.
      have h1 : (T : Z → Z)^[j] w ∈ ((T ^ (0 : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure V0 := by
        simpa [← hmem0] using hzV0
      have h2 : (T : Z → Z)^[j] w ∈ ((T ^ ((j : ℤ) + 0) : Z ≃ₜ Z) : Z → Z) '' closure V0 := by
        rw [add_zero]; exact ⟨w, hwV0, hzw.symm⟩
      exact Set.disjoint_left.mp
        (hcl_Va_disj_Vb 0 0 (j : ℤ) (Or.inl rfl) (Or.inl rfl) hj_ne hj_lt) h1 h2
    · -- z ∈ closure V0, w ∈ T^{2r} closure V2.
      have h1 : (T : Z → Z)^[j] w ∈ ((T ^ (0 : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure V0 := by
        simpa [← hmem0] using hzV0
      have h2 : (T : Z → Z)^[j] w ∈ ((T ^ ((j : ℤ) + (2 * r : ℤ)) : Z ≃ₜ Z) : Z → Z) '' closure V2 := by
        rw [hzw]; exact hmem_shift (2 * r : ℤ) (closure V2) w hwV2
      exact Set.disjoint_left.mp
        (hcl_Va_disj_Vb 0 (2 * r : ℤ) (j : ℤ) (Or.inl rfl) (Or.inr rfl) hj_ne hj_lt) h1 h2
    · -- z ∈ T^{2r} closure V2, w ∈ closure U.
      have h2 : (T : Z → Z)^[j] w ∈ ((T ^ (j : ℤ) : Z ≃ₜ Z) : Z → Z) '' closure U :=
        ⟨w, hwU, hzw.symm⟩
      exact Set.disjoint_left.mp (hcl_Va_disj_U (2 * r : ℤ) (j : ℤ) hj_lt) hzV2 h2
    · -- z ∈ T^{2r} closure V2, w ∈ closure V0.
      have h2 : (T : Z → Z)^[j] w ∈ ((T ^ ((j : ℤ) + 0) : Z ≃ₜ Z) : Z → Z) '' closure V0 := by
        rw [add_zero]; exact ⟨w, hwV0, hzw.symm⟩
      exact Set.disjoint_left.mp
        (hcl_Va_disj_Vb (2 * r : ℤ) 0 (j : ℤ) (Or.inr rfl) (Or.inl rfl) hj_ne hj_lt) hzV2 h2
    · -- z ∈ T^{2r} closure V2, w ∈ T^{2r} closure V2.
      have h2 : (T : Z → Z)^[j] w ∈ ((T ^ ((j : ℤ) + (2 * r : ℤ)) : Z ≃ₜ Z) : Z → Z) '' closure V2 := by
        rw [hzw]; exact hmem_shift (2 * r : ℤ) (closure V2) w hwV2
      exact Set.disjoint_left.mp
        (hcl_Va_disj_Vb (2 * r : ℤ) (2 * r : ℤ) (j : ℤ) (Or.inr rfl) (Or.inr rfl) hj_ne hj_lt) hzV2 h2
  · intro z hzV
    by_cases h0 : z ∈ forbid 0
    · have hnot2 : z ∉ forbid (2 * r : ℤ) := Set.disjoint_left.mp hforbid_disj h0
      refine Or.inr ⟨(T ^ (2 * r : ℤ)) z, Or.inr ⟨z, ⟨hzV, hnot2⟩, rfl⟩, ?_⟩
      rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    · exact Or.inl (Or.inl (Or.inr ⟨hzV, h0⟩))

/-- **Lemma 2.6 (marker from bounded visits):** Let `T : Z ≃ₜ Z` be a homeomorphism of a compact
metric space `Z`, and let `C ⊆ Z` be compact and meet every `T`-orbit. If `B, J, n ≥ 1` satisfy
`#{0 ≤ j < J : T^[j] z ∈ C} ≤ B` for every `z : Z` and `J > B * (4^(B - 1) * n - 1)`, then
there exists an open `n`-marker `W ⊆ Z`. -/
theorem exists_marker_of_bounded_visits {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (T : Z ≃ₜ Z) {C : Set Z} (hC_comp : IsCompact C)
    (hC_orbit : ∀ z : Z, ∃ k : ℤ, (T ^ k) z ∈ C)
    {B J n : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    (hvisit : ∀ z : Z, (by classical exact ((Finset.range J).filter fun j => (T : Z → Z)^[j] z ∈ C).card) ≤ B)
    (hJ : B * (4 ^ (B - 1) * n - 1) < J) :
    ∃ W : Set Z, IsMarker T n W := by
  classical
  let L : ℕ := 4 ^ (B - 1) * n
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.pow_pos (by omega)) hn
  -- Predicate: x starts a chain of m visits in D with successive gaps in [1, L - 1].
  let HasChain : ℕ → Set Z → Z → Prop := fun m D x =>
    ∃ s : Fin m → ℕ,
      (∀ h : 0 < m, s ⟨0, h⟩ = 0) ∧
      (∀ i : Fin m, ∀ hi : i.val + 1 < m,
        1 ≤ s ⟨i.val + 1, hi⟩ - s i ∧ s ⟨i.val + 1, hi⟩ - s i < L) ∧
      (∀ i : Fin m, (T : Z → Z)^[s i] x ∈ D)
  -- Step 1: C admits no chain of B + 1 visits.
  have hno_B1 : ∀ x : Z, ¬ HasChain (B + 1) C x := by
    rintro x ⟨s, hs0, hsgap, hsmem⟩
    have hs_strict : ∀ i j : Fin (B + 1), i.val < j.val → s i < s j := by
      intro i j hij
      have hrec : ∀ d : ℕ, ∀ h : i.val + d < B + 1, 0 < d → s i < s ⟨i.val + d, h⟩ := by
        intro d
        induction d with
        | zero => intro _ hlt; omega
        | succ d ih =>
          intro h _
          have hstep := (hsgap ⟨i.val + d, by omega⟩ (by dsimp; omega)).1
          have hidx_eq : (⟨(⟨i.val + d, by omega⟩ : Fin (B + 1)).val + 1, by dsimp; omega⟩ : Fin (B + 1)) =
              ⟨i.val + (d + 1), h⟩ := Fin.ext (by dsimp; omega)
          rw [hidx_eq] at hstep
          by_cases hd0 : d = 0
          · subst hd0
            have hi_eq : (⟨i.val + 0, by omega⟩ : Fin (B + 1)) = i := Fin.ext (by simp)
            rw [hi_eq] at hstep
            omega
          · have hprev := ih (by omega) (by omega)
            omega
      have hsub_lt : i.val + (j.val - i.val) < B + 1 := by omega
      have heq : j = ⟨i.val + (j.val - i.val), hsub_lt⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      exact hrec (j.val - i.val) hsub_lt (by omega)
    have hs_bound : ∀ i : Fin (B + 1), s i ≤ i.val * (L - 1) := by
      intro i
      induction i using Fin.inductionOn with
      | zero =>
        have h0 : (0 : Fin (B + 1)) = ⟨0, Nat.succ_pos B⟩ := rfl
        rw [h0, hs0 (Nat.succ_pos B)]
        simp
      | succ i ih =>
        have hstep := (hsgap i.castSucc i.succ.isLt).2
        have hsucc_eq : (⟨i.castSucc.val + 1, i.succ.isLt⟩ : Fin (B + 1)) = i.succ := rfl
        rw [hsucc_eq] at hstep
        have h1 : s i.succ ≤ s i.castSucc + (L - 1) := by omega
        have h2 : i.succ.val * (L - 1) = i.castSucc.val * (L - 1) + (L - 1) := by
          simp [Fin.val_succ, add_mul]
        omega
    have hinj_s : Function.Injective s := fun i j h => by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (ne_of_lt (hs_strict i j hlt) h).elim
      · exact Fin.ext heq
      · exact (ne_of_gt (hs_strict j i hgt) h).elim
    have hmaps : Set.MapsTo s ((Finset.univ : Finset (Fin (B + 1))) : Set (Fin (B + 1)))
        (((Finset.range J).filter fun j => (T : Z → Z)^[j] x ∈ C) : Set ℕ) := by
      intro i _
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hle1 : s i ≤ B * (L - 1) :=
        (hs_bound i).trans (Nat.mul_le_mul_right (L - 1) (by omega : i.val ≤ B))
      exact ⟨lt_of_le_of_lt hle1 hJ, hsmem i⟩
    have hcard := Finset.card_le_card_of_injOn s hmaps (fun i _ j _ h => hinj_s h)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have := hvisit x
    omega
  -- Step 2: Inductively cover any compact D admitting no (m + 1)-chain by m open sets with L-tower closures.
  have hcover_ind : ∀ m : ℕ, ∀ D : Set Z, IsCompact D → (∀ x : Z, ¬ HasChain (m + 1) D x) →
      ∃ U : Fin m → Set Z,
        (∀ i : Fin m, IsOpen (U i) ∧ IsTower T L (closure (U i))) ∧
        D ⊆ ⋃ i : Fin m, U i := by
    intro m
    induction m with
    | zero =>
      intro D _ hno1
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun x hx => ?_⟩
      exfalso
      exact hno1 x ⟨fun _ => 0, fun _ => rfl, fun i hi => by omega, fun _ => by simpa using hx⟩
    | succ m ih =>
      intro D hD_comp hno_m2
      let Km : Set Z := {x : Z | HasChain (m + 1) D x}
      -- Km is closed (hence compact): finite union of closed sets over bounded valid sequences s.
      let Bound : ℕ := (m + 1) * L
      let ValidSeq : Finset (Fin (m + 1) → Fin Bound) :=
        Finset.univ.filter fun s =>
          (s ⟨0, Nat.succ_pos m⟩).val = 0 ∧
          (∀ i : Fin (m + 1), ∀ hi : i.val + 1 < m + 1,
            1 ≤ (s ⟨i.val + 1, hi⟩).val - (s i).val ∧ (s ⟨i.val + 1, hi⟩).val - (s i).val < L)
      have hKm_eq : Km = ⋃ s ∈ ValidSeq, ⋂ i : Fin (m + 1), ((T : Z → Z)^[(s i).val]) ⁻¹' D := by
        ext x
        simp only [Km, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, HasChain]
        constructor
        · rintro ⟨s, hs0, hsgap, hsmem⟩
          have hs_lt : ∀ i : Fin (m + 1), s i < Bound := by
            intro i
            have hle : s i ≤ i.val * L := by
              induction i using Fin.inductionOn with
              | zero =>
                have h0 : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
                rw [h0, hs0 (Nat.succ_pos m)]
                simp
              | succ i ihi =>
                have h1 := (hsgap i.castSucc i.succ.isLt).2
                have hsucc_eq : (⟨i.castSucc.val + 1, i.succ.isLt⟩ : Fin (m + 1)) = i.succ := rfl
                rw [hsucc_eq] at h1
                have h2 : i.succ.val * L = i.castSucc.val * L + L := by simp [Fin.val_succ, add_mul]
                omega
            have : i.val * L < (m + 1) * L :=
              Nat.mul_lt_mul_of_pos_right i.isLt (by omega)
            omega
          let s' : Fin (m + 1) → Fin Bound := fun i => ⟨s i, hs_lt i⟩
          refine ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 (Nat.succ_pos m), hsgap⟩, hsmem⟩
        · rintro ⟨s, hsV, hsmem⟩
          have hfilt := (Finset.mem_filter.mp hsV).2
          exact ⟨fun i => (s i).val, fun _ => hfilt.1, hfilt.2, hsmem⟩
      have hKm_comp : IsCompact Km := by
        rw [hKm_eq]
        refine (isClosed_biUnion_finset fun s _ =>
          isClosed_iInter fun i => hD_comp.isClosed.preimage (T.continuous.iterate (s i).val)).isCompact
      -- Km is an L-tower.
      have hKm_tower : IsTower T L Km := by
        intro h hh1 hhL
        rw [Set.disjoint_left]
        rintro y hy ⟨x, hx, rfl⟩
        -- x ∈ Km and T^[h] x ∈ Km with 1 ≤ h < L.
        rcases hx with ⟨sx, hsx0, _, hsxmem⟩
        rcases hy with ⟨sy, hsy0, hsygap, hsymem⟩
        have hxD : x ∈ D := by
          have hmem0 := hsxmem ⟨0, Nat.succ_pos m⟩
          rw [hsx0 (Nat.succ_pos m)] at hmem0
          exact hmem0
        -- Prepend 0 before h + sy to obtain an (m + 2)-chain starting at x.
        let s' : Fin (m + 2) → ℕ := fun i =>
          if hi : i.val = 0 then 0 else h + sy ⟨i.val - 1, by omega⟩
        have hs'_zero : ∀ i : Fin (m + 2), i.val = 0 → s' i = 0 := fun i hi0 => by
          simp only [s', hi0, ↓reduceDIte]
        have hs'_pos : ∀ (i : Fin (m + 2)) (hi0 : i.val ≠ 0),
            s' i = h + sy ⟨i.val - 1, by omega⟩ := fun i hi0 => by
          simp only [s', hi0, ↓reduceDIte]
        refine hno_m2 x ⟨s', fun _ => hs'_zero _ rfl, ?_, ?_⟩
        · intro i hi
          by_cases hi0 : i.val = 0
          · have h1 : s' i = 0 := hs'_zero i hi0
            have h2 : s' ⟨i.val + 1, hi⟩ = h := by
              rw [hs'_pos ⟨i.val + 1, hi⟩ (by dsimp; omega)]
              have h0eq : (⟨(⟨i.val + 1, hi⟩ : Fin (m + 2)).val - 1, by omega⟩ : Fin (m + 1)) =
                  ⟨0, Nat.succ_pos m⟩ := Fin.ext (by dsimp; omega)
              rw [h0eq, hsy0 (Nat.succ_pos m), add_zero]
            rw [h1, h2]
            omega
          · rw [hs'_pos i hi0, hs'_pos ⟨i.val + 1, hi⟩ (by dsimp; omega)]
            have hlt_sub : (⟨i.val - 1, by omega⟩ : Fin (m + 1)).val + 1 < m + 1 := by dsimp; omega
            have hstep := hsygap ⟨i.val - 1, by omega⟩ hlt_sub
            have hidx : (⟨(⟨i.val + 1, hi⟩ : Fin (m + 2)).val - 1, by omega⟩ : Fin (m + 1)) =
                ⟨(⟨i.val - 1, by omega⟩ : Fin (m + 1)).val + 1, hlt_sub⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
            omega
        · intro i
          by_cases hi0 : i.val = 0
          · rw [hs'_zero i hi0]
            exact hxD
          · rw [hs'_pos i hi0, add_comm, Function.iterate_add_apply]
            exact hsymem ⟨i.val - 1, by omega⟩
      obtain ⟨Um, hUm_o, hKm_Um, hUm_tower⟩ := exists_open_nbhd_closure_isTower hKm_comp hKm_tower
      let Dm : Set Z := D \ Um
      have hDm_comp : IsCompact Dm := (hD_comp.isClosed.sdiff hUm_o).isCompact
      have hDm_no : ∀ x : Z, ¬ HasChain (m + 1) Dm x := by
        rintro x ⟨s, hs0, hsgap, hsmem⟩
        have hxDm : x ∈ Dm := by
          have hmem0 := hsmem ⟨0, Nat.succ_pos m⟩
          rw [hs0 (Nat.succ_pos m)] at hmem0
          exact hmem0
        have hxKm : x ∈ Km := ⟨s, hs0, hsgap, fun i => (hsmem i).1⟩
        exact hxDm.2 (hKm_Um hxKm)
      obtain ⟨Uprev, hUprev_prop, hDm_cov⟩ := ih Dm hDm_comp hDm_no
      let U : Fin (m + 1) → Set Z := Fin.lastCases Um Uprev
      refine ⟨U, ?_, ?_⟩
      · intro i
        refine Fin.lastCases (by simpa [U] using And.intro hUm_o hUm_tower)
          (fun j => by simpa [U] using hUprev_prop j) i
      · intro x hxD
        by_cases hxUm : x ∈ Um
        · exact Set.mem_iUnion.mpr ⟨Fin.last m, by simpa [U] using hxUm⟩
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hDm_cov ⟨hxD, hxUm⟩)
          exact Set.mem_iUnion.mpr ⟨j.castSucc, by simpa [U] using hj⟩
  obtain ⟨U, hU_prop, hC_cov⟩ := hcover_ind B C hC_comp hno_B1
  -- Step 3: Iteratively merge U 0, ..., U (B - 1) using merge_towers.
  have hmerge_ind : ∀ k : ℕ, k < B →
      ∃ W : Set Z, IsOpen W ∧ IsTower T (4 ^ (B - 1 - k) * n) (closure W) ∧
        ∀ i : Fin B, i.val ≤ k → ∃ S : Finset ℤ, U i ⊆ ⋃ a ∈ S, ((T ^ a : Z ≃ₜ Z) : Z → Z) '' W := by
    intro k
    induction k with
    | zero =>
      intro hkB
      refine ⟨U ⟨0, hkB⟩, (hU_prop ⟨0, hkB⟩).1, by simpa [L] using (hU_prop ⟨0, hkB⟩).2, ?_⟩
      intro i hi
      have hi0 : i = ⟨0, hkB⟩ := Fin.ext (by change i.val = 0; omega)
      subst hi0
      exact ⟨{0}, fun z hz => by simp [hz]⟩
    | succ k ih =>
      intro hkB
      obtain ⟨Wk, hWk_o, hWk_tower, hWk_cov⟩ := ih (by omega)
      let r : ℕ := 4 ^ (B - 1 - (k + 1)) * n
      have hr_pos : 1 ≤ r := Nat.mul_pos (Nat.pow_pos (by omega)) hn
      have h4r_eq : 4 * r = 4 ^ (B - 1 - k) * n := by
        dsimp only [r]
        have hexp : B - 1 - k = (B - 1 - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have h4r_le_L : 4 * r ≤ L := by
        rw [h4r_eq]
        exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by omega) (by omega))
      have hWk_4r : IsTower T (4 * r) (closure Wk) := by rwa [h4r_eq]
      have hUk_4r : IsTower T (4 * r) (closure (U ⟨k + 1, hkB⟩)) :=
        isTower_mono h4r_le_L Set.Subset.rfl (hU_prop ⟨k + 1, hkB⟩).2
      obtain ⟨Wk1, hWk1_o, hWk1_tower, hWk_sub, hUk_sub⟩ :=
        merge_towers hr_pos hWk_o (hU_prop ⟨k + 1, hkB⟩).1 hWk_4r hUk_4r
      refine ⟨Wk1, hWk1_o, hWk1_tower, ?_⟩
      intro i hi
      by_cases hlast : i.val = k + 1
      · have hi_eq : i = ⟨k + 1, hkB⟩ := Fin.ext hlast
        rw [hi_eq]
        refine ⟨{0, -(2 * r : ℤ)}, fun z hz => ?_⟩
        rcases hUk_sub hz with hzW | hzS
        · exact Set.mem_iUnion₂.mpr ⟨0, Finset.mem_insert_self _ _, by simpa using hzW⟩
        · exact Set.mem_iUnion₂.mpr ⟨-(2 * r : ℤ), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hzS⟩
      · obtain ⟨S, hS⟩ := hWk_cov i (by omega)
        exact ⟨S, hS.trans (Set.iUnion₂_mono fun a _ => Set.image_mono hWk_sub)⟩
  obtain ⟨WB, hWB_o, hWB_tower, hWB_cov⟩ := hmerge_ind (B - 1) (by omega)
  have hWB_n : IsTower T n WB := by
    have hsub : B - 1 - (B - 1) = 0 := by omega
    rw [hsub, pow_zero, one_mul] at hWB_tower
    exact isTower_mono le_rfl subset_closure hWB_tower
  refine ⟨WB, hWB_o, ?_, hWB_n⟩
  -- WB is a sweep-out set since C meets every T-orbit and C ⊆ ⋃_i U i ⊆ ⋃_{j ∈ ℤ} T^j WB.
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro z _
  obtain ⟨k, hkC⟩ := hC_orbit z
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC_cov hkC)
  obtain ⟨S, hS⟩ := hWB_cov i (by omega)
  rcases Set.mem_iUnion₂.mp (hS hi) with ⟨a, _, w, hwWB, hwEq⟩
  refine Set.mem_iUnion.mpr ⟨a - k, w, hwWB, ?_⟩
  apply (T ^ k).injective
  rw [← Homeomorph.mul_apply, ← zpow_add, add_sub_cancel, hwEq]

/-! ### 6. Separating and labeling disclosed families (Section 3, Lemmas 3.1–3.2) -/

/-- A function `g : Y → ℝ` separates a family `A` if distinct members have disjoint images. -/
def Separates {Y : Type*} (g : Y → ℝ) (A : Finset (Set Y)) : Prop :=
  ∀ s ∈ A, ∀ t ∈ A, s ≠ t → Disjoint (g '' s) (g '' t)

/-- A function `g : Y → ℝ` labels a family `A` if it separates `A` and is constant on each member. -/
def Labels {Y : Type*} (g : Y → ℝ) (A : Finset (Set Y)) : Prop :=
  Separates g A ∧ ∀ s ∈ A, ∃ c : ℝ, ∀ y ∈ s, g y = c

/-- A disclosed family `B` is adapted to `A` if every member of `B` meets at most one member of `A`. -/
def IsAdaptedTo {Y : Type*} (B A : Finset (Set Y)) : Prop :=
  ∀ b ∈ B, Set.Subsingleton {a : Set Y | a ∈ A ∧ (b ∩ a).Nonempty}

/-- Helper: given a finite family of points `c : Fin m → [0, 1]` and radii `r > 0`, pick pairwise
distinct values `v : Fin m → [0, 1]` with `|v i - c i| < r`. -/
private lemma exists_distinct_Icc_near {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ v : Fin m → ℝ, Function.Injective v ∧ (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, |v i - c i| < r) := by
  classical
  have hstep : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ v : Fin k → ℝ, Function.Injective v ∧
        (∀ i : Fin k, v i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i : Fin k, |v i - c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩| < r) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hv_inj, hv_Icc, hv_near⟩ := ih (by omega)
      let ck : ℝ := c ⟨k, hk⟩
      have hck := hc ⟨k, hk⟩
      let lo : ℝ := max 0 (ck - r / 2)
      let hi : ℝ := min 1 (ck + r / 2)
      have hlohi : lo < hi := by
        dsimp only [lo, hi]
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        refine ⟨⟨one_pos, by linarith [hck.1]⟩, ⟨by linarith [hck.2], by linarith⟩⟩
      -- Pick a point in (lo, hi) outside the finite set Finset.univ.image v.
      have huncnt : ¬ (Set.Ioo lo hi).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hlohi, not_le]
        exact Cardinal.aleph0_lt_continuum
      have hne : (Set.Ioo lo hi \ (Finset.univ.image v : Set ℝ)).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        exact huncnt ((Finset.univ.image v).countable_toSet.mono hempty)
      rcases hne with ⟨xk, hxkIoo, hxkNot⟩
      let v' : Fin (k + 1) → ℝ := Fin.lastCases xk v
      refine ⟨v', ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
          exfalso
          simp only [v', Fin.lastCases_last, Fin.lastCases_castSucc] at h
          exact hxkNot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', h.symm⟩))
        · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
          · exfalso
            simp only [v', Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact hxkNot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', h⟩))
          · simp only [v', Fin.lastCases_castSucc] at h
            exact congrArg Fin.castSucc (hv_inj h)
      · intro i
        refine Fin.lastCases ?_ (fun i' => by simpa [v'] using hv_Icc i') i
        simp only [v', Fin.lastCases_last]
        exact ⟨le_trans (le_max_left _ _) (le_of_lt hxkIoo.1),
          le_trans (le_of_lt hxkIoo.2) (min_le_left _ _)⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' => by simpa [v'] using hv_near i') i
        simp only [v', Fin.lastCases_last, Fin.val_last]
        have h1 : ck - r / 2 < xk := lt_of_le_of_lt (le_max_right _ _) hxkIoo.1
        have h2 : xk < ck + r / 2 := lt_of_lt_of_le hxkIoo.2 (min_le_right _ _)
        rw [abs_lt]
        constructor <;> linarith
  obtain ⟨v, h1, h2, h3⟩ := hstep m le_rfl
  exact ⟨v, h1, h2, fun i => by simpa using h3 i⟩

/-- Helper: clamped continuous extension perturbation keeping values in `[0, 1]`. Given a
disclosed family `E`, continuous `h : Y → [0, 1]`, and target values `val : Set Y → [0, 1]` with
`|val s - h y| < r` on each `s ∈ E`, there exists continuous `g : Y → [0, 1]` with `g = val s`
on each `s ∈ E` and `|g y - h y| < r` for all `y : Y`. -/
private lemma exists_clamped_extension_const {Y : Type*} [MetricSpace Y]
    {E : Finset (Set Y)} (hE : IsDisclosedFamily E)
    {h : Y → ℝ} (hh_cont : Continuous h) (hh_Icc : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1)
    (val : Set Y → ℝ) (hval_Icc : ∀ s ∈ E, val s ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r)
    (hnear : ∀ s ∈ E, ∀ y ∈ s, |val s - h y| < r) :
    ∃ g : Y → ℝ, Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, |g y - h y| < r) ∧ (∀ s ∈ E, ∀ y ∈ s, g y = val s) := by
  classical
  let F : Set Y := disclosedUnion E
  have hF_closed : IsClosed F := isClosed_disclosedUnion hE
  -- Define δ : F → ℝ by δ y = val s - h y for the unique s ∈ E containing y.
  have hmemF : ∀ y : F, ∃ s, s ∈ E ∧ y.1 ∈ s := fun y => by
    rcases Set.mem_iUnion₂.mp (show y.1 ∈ ⋃ s ∈ E, s from y.2) with ⟨s, hs, hys⟩
    exact ⟨s, hs, hys⟩
  let δ : F → ℝ := fun y => val (Classical.choose (hmemF y)) - h y.1
  have hδ_eq : ∀ s ∈ E, ∀ (y : F), y.1 ∈ s → δ y = val s - h y.1 := by
    intro s hs y hys
    have hEq : Classical.choose (hmemF y) = s := by
      obtain ⟨hs₀E, hys₀⟩ := Classical.choose_spec (hmemF y)
      by_contra hne
      exact Set.disjoint_left.mp (hE.2 hs₀E hs hne) hys₀ hys
    dsimp only [δ]
    rw [hEq]
  have hδ_cont : Continuous δ := by
    -- On each s ∈ E, the preimage in F is clopen and δ agrees with val s - h.
    rw [continuous_iff_continuousAt]
    intro y
    rcases Set.mem_iUnion₂.mp y.2 with ⟨s, hsE, hys⟩
    let U : Set F := ((↑) : F → Y) ⁻¹' (disclosedUnion (E.erase s))ᶜ
    have hU_open : IsOpen U := by
      refine (isClosed_disclosedUnion ?_).isOpen_compl.preimage continuous_subtype_val
      exact ⟨fun t ht => hE.1 t (Finset.mem_of_mem_erase ht),
        hE.2.mono (fun t ht => Finset.mem_of_mem_erase ht)⟩
    have hyU : y ∈ U := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨t, ht, hyt⟩
      rw [Finset.mem_erase] at ht
      exact Set.disjoint_left.mp (hE.2 ht.2 hsE ht.1) hyt hys
    have hEqOn : Set.EqOn δ (fun z : F => val s - h z.1) U := by
      intro z hzU
      rcases Set.mem_iUnion₂.mp z.2 with ⟨t, htE, hzt⟩
      have hts : t = s := by
        by_contra hne
        exact hzU (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_erase.mpr ⟨hne, htE⟩, hzt⟩)
      subst hts
      exact hδ_eq t htE z hzt
    have hcont_ref : ContinuousAt (fun z : F => val s - h z.1) y :=
      (continuous_const.sub (hh_cont.comp continuous_subtype_val)).continuousAt
    exact hcont_ref.congr (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hyU) (fun z hz => (hEqOn hz).symm))
  have hδ_mem : ∀ y : F, δ y ∈ Set.Ioo (-r) r := by
    intro y
    rcases Set.mem_iUnion₂.mp y.2 with ⟨s, hsE, hys⟩
    rw [hδ_eq s hsE y hys]
    exact abs_lt.mp (hnear s hsE y.1 hys)
  obtain ⟨δ_ext, hδ_ext_mem, hδ_ext_res⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed ⟨δ, hδ_cont⟩ hδ_mem
      ⟨0, by constructor <;> linarith⟩ hF_closed
  let g : Y → ℝ := fun y => max 0 (min 1 (h y + δ_ext y))
  refine ⟨g, continuous_const.max (continuous_const.min (hh_cont.add δ_ext.continuous)),
    fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun y => ?_, fun s hs y hys => ?_⟩
  · have hhy := hh_Icc y
    have hδy := abs_lt.mpr (hδ_ext_mem y)
    have hclamp : |g y - h y| ≤ |δ_ext y| := by
      dsimp only [g]
      by_cases h1 : h y + δ_ext y ≤ 1
      · rw [min_eq_right h1]
        by_cases h0 : 0 ≤ h y + δ_ext y
        · rw [max_eq_right h0]; simp
        · push Not at h0
          rw [max_eq_left (le_of_lt h0)]
          rw [abs_le]
          have hneg : δ_ext y < -h y := by linarith
          have habs : |δ_ext y| = -δ_ext y := abs_of_neg (by linarith [hhy.1])
          rw [habs]
          constructor <;> linarith [hhy.1]
      · push Not at h1
        rw [min_eq_left (le_of_lt h1), max_eq_right zero_le_one]
        have habs : |δ_ext y| = δ_ext y := abs_of_pos (by linarith [hhy.2])
        rw [habs, abs_of_nonneg (by linarith [hhy.2])]
        linarith
    exact lt_of_le_of_lt hclamp hδy
  · have hyF : y ∈ F := Set.mem_iUnion₂.mpr ⟨s, hs, hys⟩
    have hext : δ_ext y = val s - h y := by
      have h1 : δ_ext.restrict F ⟨y, hyF⟩ = δ ⟨y, hyF⟩ := congrFun (congrArg DFunLike.coe hδ_ext_res) ⟨y, hyF⟩
      exact h1.trans (hδ_eq s hs ⟨y, hyF⟩ hys)
    dsimp only [g]
    rw [hext, add_sub_cancel]
    have hv := hval_Icc s hs
    rw [min_eq_right hv.2, max_eq_right hv.1]

/-- **Lemma 3.1 (direct form):** Given disclosed families `A, B` on a compact metric space `Y` with
`B` adapted to `A`, continuous `h : Y → [0, 1]`, and `ε > 0` such that `diam (h '' C) < ε / 50`
for all `C ∈ A ∪ B`, there exists continuous `g : Y → [0, 1]` with `|g y - h y| < ε` everywhere
such that `g` separates `A` and labels `B`. -/
theorem exists_separating_labeling_approx {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {A B : Finset (Set Y)} (hA : IsDisclosedFamily A) (hB : IsDisclosedFamily B)
    (hadapt : IsAdaptedTo B A)
    {h : Y → ℝ} (hh_cont : Continuous h) (hh_Icc : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε)
    (hdiam : ∀ C ∈ A ∪ B, Metric.diam (h '' C) < ε / 50) :
    ∃ g : Y → ℝ, Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, |g y - h y| < ε) ∧ Separates g A ∧ Labels g B := by
  classical
  -- Step 1: Build the merged disclosed family E consisting of EA (for A ∈ A) and unattached B ∈ B.
  let EA : Set Y → Set Y := fun a => a ∪ ⋃ b ∈ B.filter (fun b => (b ∩ a).Nonempty), b
  let Bfree : Finset (Set Y) := B.filter fun b => ∀ a ∈ A, ¬ (b ∩ a).Nonempty
  let E : Finset (Set Y) := A.image EA ∪ Bfree
  have hEA_disj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (EA a₁) (EA a₂) := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases hy₁ with h1 | h1 <;> rcases hy₂ with h2 | h2
    · exact Set.disjoint_left.mp (hA.2 ha₁ ha₂ hne) h1 h2
    · rcases Set.mem_iUnion₂.mp h2 with ⟨b, hb, hyb⟩
      rw [Finset.mem_filter] at hb
      exact hne (hadapt b hb.1 ⟨ha₁, ⟨y, hyb, h1⟩⟩ ⟨ha₂, hb.2⟩)
    · rcases Set.mem_iUnion₂.mp h1 with ⟨b, hb, hyb⟩
      rw [Finset.mem_filter] at hb
      exact hne (hadapt b hb.1 ⟨ha₁, hb.2⟩ ⟨ha₂, ⟨y, hyb, h2⟩⟩)
    · rcases Set.mem_iUnion₂.mp h1 with ⟨b₁, hb₁, hyb₁⟩
      rcases Set.mem_iUnion₂.mp h2 with ⟨b₂, hb₂, hyb₂⟩
      rw [Finset.mem_filter] at hb₁ hb₂
      have hb_eq : b₁ = b₂ := by
        by_contra hbne
        exact Set.disjoint_left.mp (hB.2 hb₁.1 hb₂.1 hbne) hyb₁ hyb₂
      subst hb_eq
      exact hne (hadapt b₁ hb₁.1 ⟨ha₁, hb₁.2⟩ ⟨ha₂, hb₂.2⟩)
  have hEA_disj_free : ∀ a ∈ A, ∀ b ∈ Bfree, Disjoint (EA a) b := by
    intro a ha b hb
    rw [Finset.mem_filter] at hb
    rw [Set.disjoint_left]
    intro y hyEA hyb
    rcases hyEA with hya | hyB
    · exact hb.2 a ha ⟨y, hyb, hya⟩
    · rcases Set.mem_iUnion₂.mp hyB with ⟨b', hb', hyb'⟩
      rw [Finset.mem_filter] at hb'
      have hbeq : b = b' := by
        by_contra hne
        exact Set.disjoint_left.mp (hB.2 hb.1 hb'.1 hne) hyb hyb'
      subst hbeq
      exact hb.2 a ha hb'.2
  have hE_dis : IsDisclosedFamily E := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.mp hs with hsA | hsB
      · rcases Finset.mem_image.mp hsA with ⟨a, ha, rfl⟩
        refine ⟨(hA.1 a ha).1.union (isClosed_biUnion_finset fun b hb =>
          (hB.1 b (Finset.mem_filter.mp hb).1).1), ?_⟩
        rcases (hA.1 a ha).2 with ⟨y, hya⟩
        exact ⟨y, Or.inl hya⟩
      · exact hB.1 s (Finset.mem_filter.mp hsB).1
    · intro s₁ hs₁ s₂ hs₂ hne
      rcases Finset.mem_union.mp hs₁ with hs₁A | hs₁B <;>
        rcases Finset.mem_union.mp hs₂ with hs₂A | hs₂B
      · rcases Finset.mem_image.mp hs₁A with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hs₂A with ⟨a₂, ha₂, rfl⟩
        exact hEA_disj a₁ ha₁ a₂ ha₂ fun h => hne (by rw [h])
      · rcases Finset.mem_image.mp hs₁A with ⟨a₁, ha₁, rfl⟩
        exact hEA_disj_free a₁ ha₁ s₂ hs₂B
      · rcases Finset.mem_image.mp hs₂A with ⟨a₂, ha₂, rfl⟩
        exact (hEA_disj_free a₂ ha₂ s₁ hs₁B).symm
      · exact hB.2 (Finset.mem_filter.mp hs₁B).1 (Finset.mem_filter.mp hs₂B).1 hne
  have hE_diam : ∀ s ∈ E, Metric.diam (h '' s) ≤ 3 * ε / 50 := by
    intro s hs
    have hbd_img : ∀ t : Set Y, Bornology.IsBounded (h '' t) := fun t =>
      (isCompact_univ.image hh_cont).isBounded.subset (Set.image_mono (Set.subset_univ t))
    rcases Finset.mem_union.mp hs with hsA | hsB
    · rcases Finset.mem_image.mp hsA with ⟨a, ha, rfl⟩
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      have hto_a : ∀ y ∈ EA a, ∃ z ∈ a, dist (h y) (h z) < ε / 50 := by
        intro y hy
        rcases hy with hya | hyB
        · exact ⟨y, hya, by simp; positivity⟩
        · rcases Set.mem_iUnion₂.mp hyB with ⟨b, hb, hyb⟩
          rw [Finset.mem_filter] at hb
          rcases hb.2 with ⟨z, hzb, hza⟩
          have hd := hdiam b (Finset.mem_union_right _ hb.1)
          exact ⟨z, hza, lt_of_le_of_lt (Metric.dist_le_diam_of_mem (hbd_img b) ⟨y, hyb, rfl⟩ ⟨z, hzb, rfl⟩) hd⟩
      obtain ⟨z₁, hz₁, hd₁⟩ := hto_a y₁ hy₁
      obtain ⟨z₂, hz₂, hd₂⟩ := hto_a y₂ hy₂
      have hda := hdiam a (Finset.mem_union_left _ ha)
      have hz12 : dist (h z₁) (h z₂) < ε / 50 :=
        lt_of_le_of_lt (Metric.dist_le_diam_of_mem (hbd_img a) ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩) hda
      have htri : dist (h y₁) (h y₂) ≤ dist (h y₁) (h z₁) + dist (h z₁) (h z₂) + dist (h z₂) (h y₂) := by
        linarith [dist_triangle (h y₁) (h z₂) (h y₂), dist_triangle (h y₁) (h z₁) (h z₂)]
      rw [dist_comm (h z₂) (h y₂)] at htri
      linarith
    · have hbB : s ∈ B := (Finset.mem_filter.mp hsB).1
      have hd := hdiam s (Finset.mem_union_right _ hbB)
      linarith
  -- Step 2: Choose pairwise distinct values λ_s ∈ [0, 1] for s ∈ E with |λ_s - h y| < ε / 10 on s.
  let eE : Fin E.card ≃ {s : Set Y // s ∈ E} := E.equivFin.symm
  let repE : Fin E.card → Y := fun i => (hE_dis.1 (eE i).1 (eE i).2).2.choose
  have hrepE_mem : ∀ i, repE i ∈ (eE i).1 := fun i => (hE_dis.1 (eE i).1 (eE i).2).2.choose_spec
  obtain ⟨lamv, hlam_inj, hlam_Icc, hlam_near⟩ :=
    exists_distinct_Icc_near (fun i => h (repE i)) (fun i => hh_Icc (repE i)) (r := ε / 50) (by positivity)
  let lamMap : Set Y → ℝ := fun s => if hs : s ∈ E then lamv (eE.symm ⟨s, hs⟩) else 0
  have hlamMap_Icc : ∀ s ∈ E, lamMap s ∈ Set.Icc (0 : ℝ) 1 := fun s hs => by
    dsimp only [lamMap]; split_ifs; exact hlam_Icc _
  have hlamMap_near : ∀ s ∈ E, ∀ y ∈ s, |lamMap s - h y| < ε / 10 := by
    intro s hs y hys
    let i : Fin E.card := eE.symm ⟨s, hs⟩
    have hi_eq : (eE i).1 = s := by simp [i]
    have hval : lamMap s = lamv i := by
      dsimp only [lamMap, i]; split_ifs; rfl
    rw [hval]
    have hrep_s : repE i ∈ s := hi_eq ▸ hrepE_mem i
    have hbd : Bornology.IsBounded (h '' s) :=
      (isCompact_univ.image hh_cont).isBounded.subset (Set.image_mono (Set.subset_univ s))
    have hdist : |h (repE i) - h y| ≤ 3 * ε / 50 := by
      simpa [Real.dist_eq] using
        (Metric.dist_le_diam_of_mem hbd ⟨repE i, hrep_s, rfl⟩ ⟨y, hys, rfl⟩).trans (hE_diam s hs)
    have h1 := hlam_near i
    have htri : |lamv i - h y| ≤ |lamv i - h (repE i)| + |h (repE i) - h y| := by
      simpa [sub_add_sub_cancel] using abs_add_le (lamv i - h (repE i)) (h (repE i) - h y)
    linarith
  -- First extension step: h1 = lamMap s on s ∈ E, |h1 - h| < ε / 10.
  obtain ⟨h1, hh1_cont, hh1_Icc, hh1_near, hh1_eq⟩ :=
    exists_clamped_extension_const hE_dis hh_cont hh_Icc lamMap hlamMap_Icc (r := ε / 10) (by positivity) hlamMap_near
  -- Step 3: Choose κ ∈ (0, ε / 10) so κ-neighborhoods of lam_s (s ∈ E) are pairwise disjoint.
  let dLam : Fin E.card → Fin E.card → ℝ := fun i j => |lamv i - lamv j| / 3
  let pairsE : Finset {p : Fin E.card × Fin E.card // p.1 ≠ p.2} := Finset.univ
  let Sκ : Finset ℝ := insert (ε / 10) (pairsE.image fun p => dLam p.1.1 p.1.2)
  let κ : ℝ := Sκ.min' (Finset.insert_nonempty _ _)
  have hκ_pos : 0 < κ := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · positivity
    · rcases Finset.mem_image.mp hv' with ⟨p, _, rfl⟩
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (fun h => p.2 (hlam_inj h)))) (by norm_num)
  have hκ_le_eps : κ ≤ ε / 10 := Finset.min'_le Sκ _ (Finset.mem_insert_self _ _)
  have hκ_sep : ∀ s₁ ∈ E, ∀ s₂ ∈ E, s₁ ≠ s₂ → 3 * κ ≤ |lamMap s₁ - lamMap s₂| := by
    intro s₁ hs₁ s₂ hs₂ hne
    let i₁ : Fin E.card := eE.symm ⟨s₁, hs₁⟩
    let i₂ : Fin E.card := eE.symm ⟨s₂, hs₂⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (congrArg Subtype.val (eE.symm.injective h))
    have hmem : dLam i₁ i₂ ∈ Sκ :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨(i₁, i₂), hi_ne⟩, Finset.mem_univ _, rfl⟩)
    have hle : κ ≤ |lamv i₁ - lamv i₂| / 3 := Finset.min'_le Sκ _ hmem
    have h1 : lamMap s₁ = lamv i₁ := by
      dsimp only [lamMap, i₁]; split_ifs; rfl
    have h2 : lamMap s₂ = lamv i₂ := by
      dsimp only [lamMap, i₂]; split_ifs; rfl
    rw [h1, h2]
    linarith
  -- Notice h1 is constant on every b ∈ B (each b is contained in a member of E).
  have hB_in_E : ∀ b ∈ B, ∃ s ∈ E, b ⊆ s := by
    intro b hb
    by_cases hex : ∃ a ∈ A, (b ∩ a).Nonempty
    · rcases hex with ⟨a, ha, hba⟩
      refine ⟨EA a, Finset.mem_union_left _ (Finset.mem_image_of_mem EA ha), ?_⟩
      intro y hyb
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hba⟩, hyb⟩)
    · have hex' : ∀ a ∈ A, ¬ (b ∩ a).Nonempty := fun a ha hne => hex ⟨a, ha, hne⟩
      exact ⟨b, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hex'⟩), Set.Subset.rfl⟩
  let eB : Fin B.card ≃ {b : Set Y // b ∈ B} := B.equivFin.symm
  let repB : Fin B.card → Y := fun i => (hB.1 (eB i).1 (eB i).2).2.choose
  have hrepB_mem : ∀ i, repB i ∈ (eB i).1 := fun i => (hB.1 (eB i).1 (eB i).2).2.choose_spec
  obtain ⟨cv, hc_inj, hc_Icc, hc_near⟩ :=
    exists_distinct_Icc_near (fun i => h1 (repB i)) (fun i => hh1_Icc (repB i)) hκ_pos
  let cMap : Set Y → ℝ := fun b => if hb : b ∈ B then cv (eB.symm ⟨b, hb⟩) else 0
  have hcMap_Icc : ∀ b ∈ B, cMap b ∈ Set.Icc (0 : ℝ) 1 := fun b hb => by
    dsimp only [cMap]; split_ifs; exact hc_Icc _
  have hcMap_near : ∀ b ∈ B, ∀ y ∈ b, |cMap b - h1 y| < κ := by
    intro b hb y hyb
    let i : Fin B.card := eB.symm ⟨b, hb⟩
    have hi_eq : (eB i).1 = b := by simp [i]
    have hval : cMap b = cv i := by
      dsimp only [cMap, i]; split_ifs; rfl
    rw [hval]
    obtain ⟨s, hsE, hbs⟩ := hB_in_E b hb
    have h1y : h1 y = lamMap s := hh1_eq s hsE y (hbs hyb)
    have h1r : h1 (repB i) = lamMap s := hh1_eq s hsE (repB i) (hbs (hi_eq ▸ hrepB_mem i))
    rw [h1y, ← h1r]
    exact hc_near i
  -- Second extension step: g = cMap b on b ∈ B, |g - h1| < κ.
  obtain ⟨g, hg_cont, hg_Icc, hg_near, hg_eq⟩ :=
    exists_clamped_extension_const hB hh1_cont hh1_Icc cMap hcMap_Icc hκ_pos hcMap_near
  refine ⟨g, hg_cont, hg_Icc, ?_, ?_, ?_, ?_⟩
  · intro y
    have htri : |g y - h y| ≤ |g y - h1 y| + |h1 y - h y| := by
      simpa [sub_add_sub_cancel] using abs_add_le (g y - h1 y) (h1 y - h y)
    linarith [hg_near y, hh1_near y]
  · intro a₁ ha₁ a₂ ha₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hs₁ : EA a₁ ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem EA ha₁)
    have hs₂ : EA a₂ ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem EA ha₂)
    have hs_ne : EA a₁ ≠ EA a₂ := by
      intro heq
      rcases (hA.1 a₁ ha₁).2 with ⟨z, hz⟩
      exact Set.disjoint_left.mp (hEA_disj a₁ ha₁ a₂ ha₂ hne) (Or.inl hz) (heq ▸ Or.inl hz)
    have h1y₁ : h1 y₁ = lamMap (EA a₁) := hh1_eq (EA a₁) hs₁ y₁ (Or.inl hy₁)
    have h1y₂ : h1 y₂ = lamMap (EA a₂) := hh1_eq (EA a₂) hs₂ y₂ (Or.inl hy₂)
    have hg1 : |g y₁ - lamMap (EA a₁)| < κ := h1y₁ ▸ hg_near y₁
    have hg2 : |g y₂ - lamMap (EA a₂)| < κ := h1y₂ ▸ hg_near y₂
    have hsep := hκ_sep (EA a₁) hs₁ (EA a₂) hs₂ hs_ne
    have htri : |lamMap (EA a₁) - lamMap (EA a₂)| ≤ |lamMap (EA a₁) - g y₁| + |g y₂ - lamMap (EA a₂)| := by
      rw [hEq]
      simpa [sub_add_sub_cancel] using abs_add_le (lamMap (EA a₁) - g y₁) (g y₁ - lamMap (EA a₂))
    rw [abs_sub_comm (lamMap (EA a₁)) (g y₁)] at htri
    linarith
  · intro b₁ hb₁ b₂ hb₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    rw [hg_eq b₁ hb₁ y₁ hy₁, hg_eq b₂ hb₂ y₂ hy₂] at hEq
    dsimp only [cMap] at hEq
    split_ifs at hEq
    exact hne (congrArg Subtype.val (eB.symm.injective (hc_inj hEq))).symm
  · intro b hb
    exact ⟨cMap b, hg_eq b hb⟩

/-- **Lemma 3.1 (quotient form):** Under the hypotheses of Lemma 3.1, if `π : Y → Q` is a
continuous surjection onto a compact metric space `Q`, `h = h_tilde ∘ π`, and every member `C` of
`A ∪ B` is `π`-saturated (`C = π ⁻¹' (π '' C)`), then `g` can be chosen in the form `g_tilde ∘ π`
for a continuous `g_tilde : Q → [0, 1]`. -/
theorem exists_separating_labeling_approx_quotient {Y Q : Type*}
    [MetricSpace Y] [CompactSpace Y] [MetricSpace Q] [CompactSpace Q]
    {π : Y → Q} (hπ : Continuous π) (_hsurj : Function.Surjective π)
    {A B : Finset (Set Y)} (hA : IsDisclosedFamily A) (hB : IsDisclosedFamily B)
    (hadapt : IsAdaptedTo B A)
    {h_tilde : Q → ℝ} (hh_cont : Continuous h_tilde) (hh_Icc : ∀ q, h_tilde q ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε)
    (hsat : ∀ C ∈ A ∪ B, C = π ⁻¹' (π '' C))
    (hdiam : ∀ C ∈ A ∪ B, Metric.diam ((h_tilde ∘ π) '' C) < ε / 50) :
    ∃ g_tilde : Q → ℝ, Continuous g_tilde ∧ (∀ q, g_tilde q ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, |(g_tilde ∘ π) y - (h_tilde ∘ π) y| < ε) ∧
      Separates (g_tilde ∘ π) A ∧ Labels (g_tilde ∘ π) B := by
  classical
  let AQ : Finset (Set Q) := A.image fun s => π '' s
  let BQ : Finset (Set Q) := B.image fun s => π '' s
  have hAQ : IsDisclosedFamily AQ := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
      obtain ⟨hcl, hne⟩ := hA.1 s hs
      exact ⟨(hcl.isCompact.image hπ).isClosed, hne.image π⟩
    · intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_image.mp ht₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨s₂, hs₂, rfl⟩
      have hsne : s₁ ≠ s₂ := fun h => hne (by rw [h])
      rw [Set.disjoint_left]
      rintro q ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
      have hy₁s₂ : y₁ ∈ s₂ := by
        rw [hsat s₂ (Finset.mem_union_left _ hs₂)]
        exact ⟨y₂, hy₂, hEq⟩
      exact Set.disjoint_left.mp (hA.2 hs₁ hs₂ hsne) hy₁ hy₁s₂
  have hBQ : IsDisclosedFamily BQ := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
      obtain ⟨hcl, hne⟩ := hB.1 s hs
      exact ⟨(hcl.isCompact.image hπ).isClosed, hne.image π⟩
    · intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_image.mp ht₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨s₂, hs₂, rfl⟩
      have hsne : s₁ ≠ s₂ := fun h => hne (by rw [h])
      rw [Set.disjoint_left]
      rintro q ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
      have hy₁s₂ : y₁ ∈ s₂ := by
        rw [hsat s₂ (Finset.mem_union_right _ hs₂)]
        exact ⟨y₂, hy₂, hEq⟩
      exact Set.disjoint_left.mp (hB.2 hs₁ hs₂ hsne) hy₁ hy₁s₂
  have hadaptQ : IsAdaptedTo BQ AQ := by
    intro bQ hbQ aQ₁ haQ₁ aQ₂ haQ₂
    rcases Finset.mem_image.mp hbQ with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp haQ₁.1 with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp haQ₂.1 with ⟨a₂, ha₂, rfl⟩
    have hmeet : ∀ a ∈ A, (π '' b ∩ π '' a).Nonempty → (b ∩ a).Nonempty := by
      rintro a ha ⟨q, ⟨y₁, hy₁b, rfl⟩, ⟨y₂, hy₂a, hEq⟩⟩
      refine ⟨y₁, hy₁b, ?_⟩
      rw [hsat a (Finset.mem_union_left _ ha)]
      exact ⟨y₂, hy₂a, hEq⟩
    have heq := hadapt b hb ⟨ha₁, hmeet a₁ ha₁ haQ₁.2⟩ ⟨ha₂, hmeet a₂ ha₂ haQ₂.2⟩
    rw [heq]
  have hdiamQ : ∀ C ∈ AQ ∪ BQ, Metric.diam (h_tilde '' C) < ε / 50 := by
    intro C hC
    rcases Finset.mem_union.mp hC with hCA | hCB
    · rcases Finset.mem_image.mp hCA with ⟨s, hs, rfl⟩
      simpa only [Set.image_comp] using hdiam s (Finset.mem_union_left _ hs)
    · rcases Finset.mem_image.mp hCB with ⟨s, hs, rfl⟩
      simpa only [Set.image_comp] using hdiam s (Finset.mem_union_right _ hs)
  obtain ⟨g_tilde, hg_cont, hg_Icc, hg_near, hg_sep, hg_lab⟩ :=
    exists_separating_labeling_approx hAQ hBQ hadaptQ hh_cont hh_Icc hε hdiamQ
  refine ⟨g_tilde, hg_cont, hg_Icc, fun y => hg_near (π y), ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    have himg_ne : π '' s₁ ≠ π '' s₂ := by
      intro hEq
      have h1 := hsat s₁ (Finset.mem_union_left _ hs₁)
      have h2 := hsat s₂ (Finset.mem_union_left _ hs₂)
      exact hne (by rw [h1, h2, hEq])
    simpa only [Set.image_comp] using
      hg_sep (π '' s₁) (Finset.mem_image_of_mem _ hs₁) (π '' s₂) (Finset.mem_image_of_mem _ hs₂) himg_ne
  · intro s₁ hs₁ s₂ hs₂ hne
    have himg_ne : π '' s₁ ≠ π '' s₂ := by
      intro hEq
      have h1 := hsat s₁ (Finset.mem_union_right _ hs₁)
      have h2 := hsat s₂ (Finset.mem_union_right _ hs₂)
      exact hne (by rw [h1, h2, hEq])
    simpa only [Set.image_comp] using
      hg_lab.1 (π '' s₁) (Finset.mem_image_of_mem _ hs₁) (π '' s₂) (Finset.mem_image_of_mem _ hs₂) himg_ne
  · intro s hs
    obtain ⟨c, hc⟩ := hg_lab.2 (π '' s) (Finset.mem_image_of_mem _ hs)
    exact ⟨c, fun y hy => hc (π y) ⟨y, hy, rfl⟩⟩

/-- **Lemma 3.2 (disclosed families along flow orbits):** Given a flow `(Y, S)` on a compact metric
space `Y`, integers `q ≥ 3`, `d ≥ 1`, `v : ℕ`, `ε > 0`, `σ > 0`, disclosed families `C p j`
(`p : Fin q`, `j : Fin d`) with covering multiplicity at least `q * d - v` and small orbitwise
`Φ`-diameters on `[-1, q + 2]`, and continuous `φ : Y → ℝ`, there exist disclosed interval families
`J_fam p` in `[0, q)` (of diameter `< σ`) and `I_fam` in `ℝ` such that the nonempty sets
`D(c, J, I) = {S_t z : z ∈ c, t ∈ J, φ(S_t z) - t ∈ qℤ} ∩ φ⁻¹(I)` form disclosed families `D_fam j`
satisfying:
(i) orbitwise `Φ`-diameter `< ε` on `[-k, q - k]` when `φ(D)` meets `[k, k + 1) + qℤ`;
(ii) visit-count lower bound `q * d - v - 3 * d` on linear segments of `φ`;
(iii) factor-invariance on any subset `X ⊆ Y` where `w` determines `φ` and `π ∘ S_{-t}` (`0 ≤ t < q`);
(iv) containment `D(c, J, I) ⊆ S_t (S_{[-σ, σ]} c)` for every `t ∈ J`. -/
theorem exists_flow_disclosed_families {Y Z : Type*} [MetricSpace Y] [CompactSpace Y] [MetricSpace Z]
    (S : Flow Y) {q d : ℕ} (hq : 3 ≤ q) (_hd : 1 ≤ d) (v : ℕ) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (C : Fin q → Fin d → Finset (Set Y))
    (hC_dis : ∀ p j, IsDisclosedFamily (C p j))
    (hC_cov : ∀ y : Y, q * d ≤ v + ∑ p : Fin q, ∑ j : Fin d, disclosedInd (C p j) y)
    {Φ : Y → Z} (hΦ : Continuous Φ)
    (hΦ_diam : ∀ p j, ∀ c ∈ C p j, ∀ u ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2),
      Metric.diam (Φ '' (S.act u '' c)) < ε / 4)
    {φ : Y → ℝ} (hφ : Continuous φ) :
    ∃ (J_fam : Fin q → Finset (Set ℝ)) (I_fam : Finset (Set ℝ)) (D_fam : Fin d → Finset (Set Y)),
      (∀ p, IsDisclosedFamily (J_fam p)) ∧
      IsDisclosedFamily I_fam ∧
      (∀ p, ∀ J ∈ J_fam p, IsClosedInterval J ∧ J ⊆ Set.Ico (0 : ℝ) (q : ℝ) ∧ Metric.diam J < σ) ∧
      (∀ j, IsDisclosedFamily (D_fam j)) ∧
      -- Explicit characterization of D_fam j
      (∀ j, ∀ D ∈ D_fam j, ∃ (p : Fin q) (c : Set Y) (J I : Set ℝ),
        c ∈ C p j ∧ J ∈ J_fam p ∧ I ∈ I_fam ∧
        D = {y : Y | ∃ z ∈ c, ∃ t ∈ J, y = S.act t z ∧
          (∃ m : ℤ, φ y - t = (m : ℝ) * (q : ℝ)) ∧ φ y ∈ I}) ∧
      -- (i) Orbitwise Φ-diameter bound
      (∀ j, ∀ D ∈ D_fam j, ∀ k : Fin q,
        (∃ y₀ ∈ D, ∃ m : ℤ, φ y₀ - (m : ℝ) * (q : ℝ) ∈ Set.Ico (k.val : ℝ) ((k.val : ℝ) + 1)) →
        ∀ u ∈ Set.Icc (-(k.val : ℝ)) ((q : ℝ) - (k.val : ℝ)),
          Metric.diam (Φ '' (S.act u '' D)) < ε) ∧
      -- (ii) Visit-count lower bound
      (∀ (x : Y) (k : Fin q) (r : ℝ) (m : ℤ),
        r ∈ Set.Ico (0 : ℝ) 1 →
        φ x = (k.val : ℝ) + r + (q : ℝ) * (m : ℝ) →
        (∀ ℓ ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), φ (S.act (ℓ : ℝ) x) = φ x + (ℓ : ℝ)) →
        q * d ≤ v + 3 * d + ∑ j : Fin d, ∑ ℓ : Fin q,
          disclosedInd (D_fam j) (S.act ((ℓ.val : ℝ) - (k.val : ℝ)) x)) ∧
      -- (iii) Factor-invariance on any subset X ⊆ Y
      (∀ (X : Set Y) (P Q : Type*) (w : X → P) (π : Y → Q),
        (∀ p j, ∀ c ∈ C p j, c = π ⁻¹' (π '' c)) →
        (∀ x y : X, w x = w y → φ x.1 = φ y.1 ∧
          ∀ t ∈ Set.Ico (0 : ℝ) (q : ℝ), π (S.act (-t) x.1) = π (S.act (-t) y.1)) →
        ∀ j, ∀ D ∈ D_fam j,
          ((↑) : X → Y) ⁻¹' D = w ⁻¹' (w '' (((↑) : X → Y) ⁻¹' D))) ∧
      -- (iv) Thickening containment
      (∀ j, ∀ D ∈ D_fam j, ∃ (p : Fin q) (c : Set Y) (J : Set ℝ),
        c ∈ C p j ∧ J ∈ J_fam p ∧
        ∀ t ∈ J, D ⊆ S.act t '' (⋃ s ∈ Set.Icc (-σ) σ, S.act s '' c)) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Choose 0 < η < min 1 σ such that |h| < η implies dist (Φ (S_h y)) (Φ y) < ε / 4.
  have hΦ_uc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous hΦ
  obtain ⟨δ_Φ, hδ_Φ, hmod_Φ⟩ := Metric.uniformContinuous_iff.mp hΦ_uc (ε / 4) (by positivity)
  obtain ⟨δ_S, hδ_S, _, hmod_S⟩ := S.exists_time_modulus hδ_Φ
  let η : ℝ := min (min δ_S 1) σ
  have hη_pos : 0 < η := lt_min (lt_min hδ_S one_pos) hσ
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_leσ : η ≤ σ := min_le_right _ _
  have hη_mod : ∀ (y : Y) (h : ℝ), |h| < η → dist (Φ (S.act h y)) (Φ y) < ε / 4 := by
    intro y h hh
    have h1 : |h| < δ_S := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := hmod_S h h1 y
    rw [dist_comm] at h2
    exact hmod_Φ h2
  -- Step 2: Choose compact interval [a, b] with φ(Y) ⊂ (a, b), and apply Lemmas 2.5 and 2.4.
  have hφ_bdd : ∃ M : ℝ, 0 < M ∧ ∀ y : Y, |φ y| < M := by
    rcases isEmpty_or_nonempty Y with hE | hN
    · exact ⟨1, one_pos, fun y => hE.elim y⟩
    · obtain ⟨y₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_abs.comp hφ).continuousOn
      refine ⟨|φ y₀| + 1, by positivity, fun y => ?_⟩
      have hle : |φ y| ≤ |φ y₀| := hmax (Set.mem_univ y)
      linarith
  obtain ⟨M, hM_pos, hM_bound⟩ := hφ_bdd
  obtain ⟨Jall, J_fam, hJall_dis, hJall_props, hJfam_disj, hJfam_union, hJfam_dis, hJfam_hit⟩ :=
    exists_disclosed_intervals_partition (by omega : 2 ≤ q) hη_pos
  obtain ⟨I_fam, hIfam_dis, hIfam_props, hIfam_coset⟩ :=
    exists_disclosed_intervals_coset hη_pos (by linarith : -M < M)
  -- Remainder t_y ∈ [0, q) with φ y - t_y ∈ qℤ.
  let rem : Y → ℝ := fun y => φ y - (q : ℝ) * (⌊φ y / (q : ℝ)⌋ : ℝ)
  have hrem_Ico : ∀ y : Y, rem y ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
    intro y
    dsimp only [rem]
    have h1 : (⌊φ y / (q : ℝ)⌋ : ℝ) ≤ φ y / (q : ℝ) := Int.floor_le _
    have h2 : φ y / (q : ℝ) < (⌊φ y / (q : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1' : (⌊φ y / (q : ℝ)⌋ : ℝ) * (q : ℝ) ≤ φ y := (le_div_iff₀ hq_pos).mp h1
    have h2' : φ y < ((⌊φ y / (q : ℝ)⌋ : ℝ) + 1) * (q : ℝ) := (div_lt_iff₀ hq_pos).mp h2
    constructor <;> linarith
  have hrem_unique : ∀ (y : Y) (t : ℝ) (m : ℤ),
      t ∈ Set.Ico (0 : ℝ) (q : ℝ) → φ y - t = (m : ℝ) * (q : ℝ) → t = rem y := by
    intro y t m ht hEq
    have hrem := hrem_Ico y
    have hdiff : ((m - ⌊φ y / (q : ℝ)⌋ : ℤ) : ℝ) * (q : ℝ) = rem y - t := by
      dsimp only [rem]; push_cast; linarith
    have habs : |((m - ⌊φ y / (q : ℝ)⌋ : ℤ) : ℝ)| < 1 := by
      have h1 : |rem y - t| < (q : ℝ) := by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hrem.1, hrem.2]
      rw [← hdiff, abs_mul, abs_of_pos hq_pos] at h1
      exact (mul_lt_iff_lt_one_left hq_pos).mp (by linarith)
    have hzero : m - ⌊φ y / (q : ℝ)⌋ = 0 := by
      have h2 := abs_lt.mp habs
      have hlo : (-1 : ℤ) < m - ⌊φ y / (q : ℝ)⌋ := Int.cast_lt.mp (by exact_mod_cast h2.1)
      have hhi : m - ⌊φ y / (q : ℝ)⌋ < (1 : ℤ) := Int.cast_lt.mp (by exact_mod_cast h2.2)
      omega
    have hm : m = ⌊φ y / (q : ℝ)⌋ := by omega
    rw [hm] at hEq
    dsimp only [rem]
    linarith
  -- Define Dset c J I.
  let Dset : Set Y → Set ℝ → Set ℝ → Set Y := fun c J I =>
    {y : Y | ∃ z ∈ c, ∃ t ∈ J, y = S.act t z ∧ (∃ m : ℤ, φ y - t = (m : ℝ) * (q : ℝ)) ∧ φ y ∈ I}
  have hDset_iff : ∀ (c : Set Y) (J I : Set ℝ), J ⊆ Set.Ico (0 : ℝ) (q : ℝ) →
      ∀ y : Y, y ∈ Dset c J I ↔ rem y ∈ J ∧ S.act (-rem y) y ∈ c ∧ φ y ∈ I := by
    intro c J I hJsub y
    constructor
    · rintro ⟨z, hzc, t, htJ, hy_eq, ⟨m, hm⟩, hφI⟩
      have ht_rem : t = rem y := hrem_unique y t m (hJsub htJ) hm
      subst ht_rem
      refine ⟨htJ, ?_, hφI⟩
      have hback : S.act (-rem y) y = z := by
        have h1 : S.act (-rem y) y = S.act (-rem y) (S.act (rem y) z) :=
          congrArg (S.act (-rem y)) hy_eq
        rw [h1, ← S.map_add, add_neg_cancel, S.map_zero]
      rw [hback]
      exact hzc
    · rintro ⟨hremJ, hzc, hφI⟩
      refine ⟨S.act (-rem y) y, hzc, rem y, hremJ, ?_, ⟨⌊φ y / (q : ℝ)⌋, ?_⟩, hφI⟩
      · rw [← S.map_add, neg_add_cancel, S.map_zero]
      · dsimp only [rem]; ring
  -- Compactness (hence closedness) of Dset c J I when c is closed and J, I are closed intervals in [0, q).
  have hDset_closed : ∀ (c : Set Y) (J I : Set ℝ),
      IsClosed c → IsClosed J → J ⊆ Set.Ico (0 : ℝ) (q : ℝ) → IsClosed I →
      IsClosed (Dset c J I) := by
    intro c J I hc hJ hJsub hI
    let mBound : ℕ := Nat.ceil ((M + (q : ℝ)) / (q : ℝ)) + 1
    let mRange : Finset ℤ := Finset.Icc (-(mBound : ℤ)) (mBound : ℤ)
    let K : Set (Y × ℝ) :=
      (c ×ˢ J) ∩ {p : Y × ℝ | (∃ m ∈ mRange, φ (S.act p.2 p.1) - p.2 = (m : ℝ) * (q : ℝ)) ∧
        φ (S.act p.2 p.1) ∈ I}
    have hJ_comp : IsCompact J :=
      isCompact_Icc.of_isClosed_subset hJ (hJsub.trans Set.Ico_subset_Icc_self)
    have hK_closed : IsClosed K := by
      refine (hc.prod hJ).inter ?_
      have h1 : IsClosed {p : Y × ℝ | ∃ m ∈ mRange, φ (S.act p.2 p.1) - p.2 = (m : ℝ) * (q : ℝ)} := by
        have hEq : {p : Y × ℝ | ∃ m ∈ mRange, φ (S.act p.2 p.1) - p.2 = (m : ℝ) * (q : ℝ)} =
            ⋃ m ∈ mRange, {p : Y × ℝ | φ (S.act p.2 p.1) - p.2 = (m : ℝ) * (q : ℝ)} := by
          ext p; simp
        rw [hEq]
        refine isClosed_biUnion_finset fun m _ => isClosed_eq ?_ continuous_const
        exact (hφ.comp (S.continuous_act.comp (continuous_snd.prodMk continuous_fst))).sub continuous_snd
      have h2 : IsClosed {p : Y × ℝ | φ (S.act p.2 p.1) ∈ I} :=
        hI.preimage (hφ.comp (S.continuous_act.comp (continuous_snd.prodMk continuous_fst)))
      exact h1.inter h2
    have hK_comp : IsCompact K := (hc.isCompact.prod hJ_comp).of_isClosed_subset hK_closed Set.inter_subset_left
    have himg : (fun p : Y × ℝ => S.act p.2 p.1) '' K = Dset c J I := by
      ext y
      constructor
      · rintro ⟨⟨z, t⟩, ⟨⟨hzc, htJ⟩, ⟨m, _, hm⟩, hφI⟩, rfl⟩
        exact ⟨z, hzc, t, htJ, rfl, ⟨m, hm⟩, hφI⟩
      · rintro ⟨z, hzc, t, htJ, rfl, ⟨m, hm⟩, hφI⟩
        refine ⟨(z, t), ⟨⟨hzc, htJ⟩, ⟨m, ?_, hm⟩, hφI⟩, rfl⟩
        rw [Finset.mem_Icc]
        have hφb := hM_bound (S.act t z)
        have ht_b := hJsub htJ
        have hm_abs : |(m : ℝ)| * (q : ℝ) < M + (q : ℝ) := by
          have h1 : |(m : ℝ) * (q : ℝ)| = |φ (S.act t z) - t| := by rw [← hm]
          rw [abs_mul, abs_of_pos hq_pos] at h1
          have h2 : |φ (S.act t z) - t| ≤ |φ (S.act t z)| + |t| := abs_sub _ _
          have h3 : |t| < (q : ℝ) := by rw [abs_of_nonneg ht_b.1]; exact ht_b.2
          linarith
        have hm_lt : |(m : ℝ)| < (mBound : ℝ) := by
          have h1 : |(m : ℝ)| < (M + (q : ℝ)) / (q : ℝ) := (lt_div_iff₀ hq_pos).mpr hm_abs
          have h2 : (M + (q : ℝ)) / (q : ℝ) ≤ (Nat.ceil ((M + (q : ℝ)) / (q : ℝ)) : ℝ) := Nat.le_ceil _
          dsimp only [mBound]
          push_cast
          linarith
        have h2 := abs_lt.mp hm_lt
        have hlo : (-(mBound : ℤ)) < m := Int.cast_lt.mp (by push_cast; exact h2.1)
        have hhi : m < (mBound : ℤ) := Int.cast_lt.mp (by exact_mod_cast h2.2)
        omega
    rw [← himg]
    exact (hK_comp.image (S.continuous_act.comp (continuous_snd.prodMk continuous_fst))).isClosed
  -- Build D_fam j as all nonempty Dset c J I for p : Fin q, c ∈ C p j, J ∈ J_fam p, I ∈ I_fam.
  let D_fam : Fin d → Finset (Set Y) := fun j =>
    (Finset.univ.biUnion fun p : Fin q =>
      (C p j).biUnion fun c =>
        (J_fam p).biUnion fun J =>
          I_fam.image fun I => Dset c J I).filter fun D => D.Nonempty
  have hD_mem_iff : ∀ j D, D ∈ D_fam j ↔
      D.Nonempty ∧ ∃ p : Fin q, ∃ c ∈ C p j, ∃ J ∈ J_fam p, ∃ I ∈ I_fam, D = Dset c J I := by
    intro j D
    simp only [D_fam, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨p, c, hc, J, hJ, I, hI, rfl⟩, hne⟩
      exact ⟨hne, p, c, hc, J, hJ, I, hI, rfl⟩
    · rintro ⟨hne, p, c, hc, J, hJ, I, hI, rfl⟩
      exact ⟨⟨p, c, hc, J, hJ, I, hI, rfl⟩, hne⟩
  have hD_dis : ∀ j : Fin d, IsDisclosedFamily (D_fam j) := by
    intro j
    refine ⟨?_, ?_⟩
    · intro D hD
      obtain ⟨hne, p, c, hc, J, hJ, I, hI, rfl⟩ := (hD_mem_iff j D).mp hD
      have hJprop := hJall_props J (hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩)
      exact ⟨hDset_closed c J I (hC_dis p j |>.1 c hc).1 hJprop.1.isClosed hJprop.2.1
        (hIfam_dis.1 I hI).1, hne⟩
    · intro D₁ hD₁ D₂ hD₂ hne
      obtain ⟨_, p₁, c₁, hc₁, J₁, hJ₁, I₁, hI₁, rfl⟩ := (hD_mem_iff j D₁).mp hD₁
      obtain ⟨_, p₂, c₂, hc₂, J₂, hJ₂, I₂, hI₂, rfl⟩ := (hD_mem_iff j D₂).mp hD₂
      have hJ₁sub := (hJall_props J₁ (hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, hJ₁⟩)).2.1
      have hJ₂sub := (hJall_props J₂ (hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, hJ₂⟩)).2.1
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      rw [hDset_iff c₁ J₁ I₁ hJ₁sub] at hy₁
      rw [hDset_iff c₂ J₂ I₂ hJ₂sub] at hy₂
      have hJ_eq : J₁ = J₂ := by
        by_contra hJne
        have hm₁ : J₁ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, hJ₁⟩
        have hm₂ : J₂ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, hJ₂⟩
        exact Set.disjoint_left.mp (hJall_dis.2 hm₁ hm₂ hJne) hy₁.1 hy₂.1
      subst hJ_eq
      have hp_eq : p₁ = p₂ := by
        by_contra hpne
        exact Finset.disjoint_left.mp (hJfam_disj hpne) hJ₁ hJ₂
      subst hp_eq
      have hI_eq : I₁ = I₂ := by
        by_contra hIne
        exact Set.disjoint_left.mp (hIfam_dis.2 hI₁ hI₂ hIne) hy₁.2.2 hy₂.2.2
      subst hI_eq
      have hc_eq : c₁ = c₂ := by
        by_contra hcne
        exact Set.disjoint_left.mp ((hC_dis p₁ j).2 hc₁ hc₂ hcne) hy₁.2.1 hy₂.2.1
      subst hc_eq
      exact hne rfl
  refine ⟨J_fam, I_fam, D_fam, hJfam_dis, hIfam_dis, ?_, hD_dis, ?_, ?_, ?_, ?_, ?_⟩
  · intro p J hJ
    have hJp := hJall_props J (hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩)
    exact ⟨hJp.1, hJp.2.1, lt_of_lt_of_le hJp.2.2 hη_leσ⟩
  · intro j D hD
    obtain ⟨_, p, c, hc, J, hJ, I, hI, rfl⟩ := (hD_mem_iff j D).mp hD
    exact ⟨p, c, J, I, hc, hJ, hI, rfl⟩
  · -- (i) Orbitwise Φ-diameter bound
    intro j D hD k ⟨y₀, hy₀D, m₀, hm₀⟩ u hu
    obtain ⟨_, p, c, hc, J, hJ, I, hI, rfl⟩ := (hD_mem_iff j D).mp hD
    have hJp := hJall_props J (hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩)
    rcases hy₀D with ⟨z₀, _, t₀, ht₀J, rfl, ⟨m₁, hm₁⟩, _⟩
    have ht₀_k : t₀ ∈ Set.Ico (k.val : ℝ) ((k.val : ℝ) + 1) := by
      have ht₀_rem : t₀ = rem (S.act t₀ z₀) := hrem_unique _ t₀ m₁ (hJp.2.1 ht₀J) hm₁
      have hm₀_Ico : φ (S.act t₀ z₀) - (m₀ : ℝ) * (q : ℝ) ∈ Set.Ico (0 : ℝ) (q : ℝ) :=
        ⟨le_trans (Nat.cast_nonneg k.val) hm₀.1, lt_of_lt_of_le hm₀.2 (by exact_mod_cast k.isLt)⟩
      have hrem_eq : φ (S.act t₀ z₀) - (m₀ : ℝ) * (q : ℝ) = rem (S.act t₀ z₀) :=
        hrem_unique _ _ m₀ hm₀_Ico (by ring)
      rw [ht₀_rem, ← hrem_eq]
      exact hm₀
    have hdiam_le : Metric.diam (Φ '' (S.act u '' Dset c J I)) ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, rfl⟩ _ ⟨_, ⟨y₂, hy₂, rfl⟩, rfl⟩
      rcases hy₁ with ⟨z₁, hz₁c, t₁, ht₁J, rfl, _, _⟩
      rcases hy₂ with ⟨z₂, hz₂c, t₂, ht₂J, rfl, _, _⟩
      have hJ_bd : Bornology.IsBounded J := by
        rcases hJp.1 with ⟨cJ, dJ, _, rfl⟩; exact Metric.isBounded_Icc cJ dJ
      have ht₁t₀ : |t₁ - t₀| < η := by
        simpa [Real.dist_eq] using lt_of_le_of_lt (Metric.dist_le_diam_of_mem hJ_bd ht₁J ht₀J) hJp.2.2
      have ht₁t₂ : |t₁ - t₂| < η := by
        simpa [Real.dist_eq] using lt_of_le_of_lt (Metric.dist_le_diam_of_mem hJ_bd ht₁J ht₂J) hJp.2.2
      have hut₁ : u + t₁ ∈ Set.Icc (-1 : ℝ) ((q : ℝ) + 2) := by
        rw [abs_lt] at ht₁t₀
        constructor <;> linarith [hu.1, hu.2, ht₀_k.1, ht₀_k.2, hη_le1]
      have h1 : dist (Φ (S.act (u + t₁) z₁)) (Φ (S.act (u + t₁) z₂)) < ε / 4 := by
        have hbd : Bornology.IsBounded (Φ '' (S.act (u + t₁) '' c)) :=
          (isCompact_univ.image hΦ).isBounded.subset (Set.image_mono (Set.subset_univ _))
        exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd
          ⟨S.act (u + t₁) z₁, ⟨z₁, hz₁c, rfl⟩, rfl⟩
          ⟨S.act (u + t₁) z₂, ⟨z₂, hz₂c, rfl⟩, rfl⟩)
          (hΦ_diam p j c hc (u + t₁) hut₁)
      have h2 : dist (Φ (S.act (u + t₁) z₂)) (Φ (S.act (u + t₂) z₂)) < ε / 4 := by
        have heq : S.act (u + t₁) z₂ = S.act (t₁ - t₂) (S.act (u + t₂) z₂) := by
          rw [← S.map_add]; congr 1; ring
        rw [heq]
        exact hη_mod (S.act (u + t₂) z₂) (t₁ - t₂) ht₁t₂
      have hact1 : S.act u (S.act t₁ z₁) = S.act (u + t₁) z₁ := by rw [← S.map_add, add_comm]
      have hact2 : S.act u (S.act t₂ z₂) = S.act (u + t₂) z₂ := by rw [← S.map_add, add_comm]
      rw [hact1, hact2]
      linarith [dist_triangle (Φ (S.act (u + t₁) z₁)) (Φ (S.act (u + t₁) z₂)) (Φ (S.act (u + t₂) z₂))]
    linarith
  · -- (ii) Visit-count lower bound
    intro x k r m hr hφx hlin
    let z : Y := S.act (-((k.val : ℝ) + r)) x
    have hcov_z := hC_cov z
    let P_good : Finset (Fin q) := Finset.univ.filter fun p : Fin q =>
      ∃ ℓ : Fin q, r + (ℓ.val : ℝ) ∈ disclosedUnion (J_fam p)
    have hPgood_card : q - 2 ≤ P_good.card := hJfam_hit r hr
    -- Choose ℓ(p) : Fin q and J(p) ∈ J_fam p for each p ∈ P_good.
    have hex_ℓ : ∀ p : Fin q, p ∈ P_good →
        ∃ ℓ : Fin q, ∃ J ∈ J_fam p, r + (ℓ.val : ℝ) ∈ J := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨ℓ, hmem⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨J, hJ, hrℓ⟩
      exact ⟨ℓ, J, hJ, hrℓ⟩
    let ℓp : Fin q → Fin q := fun p =>
      if h : p ∈ P_good then Classical.choose (hex_ℓ p h) else ⟨0, by omega⟩
    have hℓp_spec : ∀ p (hp : p ∈ P_good),
        ∃ J ∈ J_fam p, r + ((ℓp p).val : ℝ) ∈ J := by
      intro p hp
      dsimp only [ℓp]
      rw [dif_pos hp]
      exact Classical.choose_spec (hex_ℓ p hp)
    have hℓp_inj : Set.InjOn ℓp (P_good : Set (Fin q)) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      obtain ⟨J₁, hJ₁, hmem₁⟩ := hℓp_spec p₁ hp₁
      obtain ⟨J₂, hJ₂, hmem₂⟩ := hℓp_spec p₂ hp₂
      rw [hEq] at hmem₁
      have hJ_eq : J₁ = J₂ := by
        by_contra hne
        have hm₁ : J₁ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ p₁, hJ₁⟩
        have hm₂ : J₂ ∈ Jall := hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ p₂, hJ₂⟩
        exact Set.disjoint_left.mp (hJall_dis.2 hm₁ hm₂ hne) hmem₁ hmem₂
      subst hJ_eq
      by_contra hpne
      exact Finset.disjoint_left.mp (hJfam_disj hpne) hJ₁ hJ₂
    let yp : Fin q → Y := fun p => S.act (((ℓp p).val : ℝ) - (k.val : ℝ)) x
    have hyp_eq : ∀ p : Fin q, yp p = S.act (r + ((ℓp p).val : ℝ)) z := by
      intro p
      dsimp only [yp, z]
      rw [← S.map_add]
      congr 1
      ring
    have hφ_yp : ∀ p : Fin q, φ (yp p) = (q : ℝ) * (m : ℝ) + r + ((ℓp p).val : ℝ) := by
      intro p
      let diff : ℤ := ((ℓp p).val : ℤ) - (k.val : ℤ)
      have hdiff_mem : diff ∈ Finset.Icc (-(q : ℤ)) (q : ℤ) := by
        rw [Finset.mem_Icc]; dsimp [diff]; omega
      have hdiff_cast : (diff : ℝ) = ((ℓp p).val : ℝ) - (k.val : ℝ) := by
        dsimp [diff]; push_cast; ring
      have hlin_p := hlin diff hdiff_mem
      rw [hdiff_cast] at hlin_p
      change φ (S.act (((ℓp p).val : ℝ) - (k.val : ℝ)) x) = _
      rw [hlin_p, hφx]
      ring
    let P_miss : Finset (Fin q) := P_good.filter fun p => φ (yp p) ∉ disclosedUnion I_fam
    have hPmiss_le : P_miss.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      have hmem_coset : ∀ p ∈ P_good, φ (yp p) ∉ disclosedUnion I_fam →
          φ (yp p) ∈ Set.range (fun n : ℤ => ((q : ℝ) * (m : ℝ) + r) + (n : ℝ)) ∩
            (Set.Icc (-M) M \ disclosedUnion I_fam) := by
        intro p _ hnot
        have hbd := abs_lt.mp (hM_bound (yp p))
        exact ⟨⟨((ℓp p).val : ℤ), by rw [hφ_yp p]; simp⟩, ⟨le_of_lt hbd.1, le_of_lt hbd.2⟩, hnot⟩
      have hEq := hIfam_coset ((q : ℝ) * (m : ℝ) + r)
        (hmem_coset p₁ hp₁.1 hp₁.2) (hmem_coset p₂ hp₂.1 hp₂.2)
      rw [hφ_yp p₁, hφ_yp p₂] at hEq
      have hℓ_eq : ℓp p₁ = ℓp p₂ := Fin.ext (Nat.cast_injective (by linarith : ((ℓp p₁).val : ℝ) = ((ℓp p₂).val : ℝ)))
      exact hℓp_inj hp₁.1 hp₂.1 hℓ_eq
    let P_ok : Finset (Fin q) := P_good \ P_miss
    have hPok_card : q - 3 ≤ P_ok.card := by
      have hsub : P_miss ⊆ P_good := Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    -- Every (p, j) with p ∈ P_ok and z ∈ ⋃ C p j gives yp p ∈ ⋃ D_fam j.
    have hgood_hit : ∀ p ∈ P_ok, ∀ j : Fin d,
        disclosedInd (C p j) z = 1 → disclosedInd (D_fam j) (yp p) = 1 := by
      intro p hp j hCz
      rw [Finset.mem_sdiff] at hp
      have hpGood : p ∈ P_good := hp.1
      have hpI : φ (yp p) ∈ disclosedUnion I_fam := by
        by_contra hnot
        exact hp.2 (Finset.mem_filter.mpr ⟨hpGood, hnot⟩)
      rcases Set.mem_iUnion₂.mp ((disclosedInd_eq_one_iff (C p j) z).mp hCz) with ⟨c, hc, hzc⟩
      obtain ⟨J, hJ, hrℓJ⟩ := hℓp_spec p hpGood
      rcases Set.mem_iUnion₂.mp hpI with ⟨I, hI, hφI⟩
      have hypD : yp p ∈ Dset c J I :=
        ⟨z, hzc, r + ((ℓp p).val : ℝ), hrℓJ, hyp_eq p,
          ⟨m, by rw [hφ_yp p]; ring⟩, hφI⟩
      have hDmem : Dset c J I ∈ D_fam j :=
        (hD_mem_iff j (Dset c J I)).mpr ⟨⟨yp p, hypD⟩, p, c, hc, J, hJ, I, hI, rfl⟩
      exact (disclosedInd_eq_one_iff (D_fam j) (yp p)).mpr (Set.mem_iUnion₂.mpr ⟨Dset c J I, hDmem, hypD⟩)
    -- Sum comparison via injective map p ↦ ℓp p on P_ok.
    have hbad_sum : ∑ p ∈ (Finset.univ \ P_ok), ∑ j : Fin d, disclosedInd (C p j) z ≤ 3 * d := by
      have hcard_bad : (Finset.univ \ P_ok).card ≤ 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ P_ok), Finset.card_univ, Fintype.card_fin]
        omega
      calc
        ∑ p ∈ (Finset.univ \ P_ok), ∑ j : Fin d, disclosedInd (C p j) z
            ≤ ∑ _p ∈ (Finset.univ \ P_ok), ∑ _j : Fin d, 1 := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ => ?_
              unfold disclosedInd; split_ifs <;> omega
        _ = (Finset.univ \ P_ok).card * d := by simp
        _ ≤ 3 * d := Nat.mul_le_mul_right d hcard_bad
    have hsplit_C : ∑ p : Fin q, ∑ j : Fin d, disclosedInd (C p j) z =
        (∑ p ∈ P_ok, ∑ j : Fin d, disclosedInd (C p j) z) +
        (∑ p ∈ (Finset.univ \ P_ok), ∑ j : Fin d, disclosedInd (C p j) z) := by
      have hdisj : Disjoint P_ok (Finset.univ \ P_ok) := disjoint_sdiff_self_right
      have hunion : P_ok ∪ (Finset.univ \ P_ok) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ P_ok)
      rw [← Finset.sum_union hdisj, hunion]
    have hok_le_D : ∑ p ∈ P_ok, ∑ j : Fin d, disclosedInd (C p j) z ≤
        ∑ j : Fin d, ∑ ℓ : Fin q, disclosedInd (D_fam j) (S.act ((ℓ.val : ℝ) - (k.val : ℝ)) x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : ∑ p ∈ P_ok, disclosedInd (C p j) z ≤ ∑ p ∈ P_ok, disclosedInd (D_fam j) (yp p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        by_cases hC1 : disclosedInd (C p j) z = 1
        · rw [hC1, hgood_hit p hp j hC1]
        · unfold disclosedInd at hC1 ⊢
          split_ifs at hC1 ⊢ <;> omega
      have h2 : ∑ p ∈ P_ok, disclosedInd (D_fam j) (yp p) =
          ∑ ℓ ∈ P_ok.image ℓp, disclosedInd (D_fam j) (S.act ((ℓ.val : ℝ) - (k.val : ℝ)) x) := by
        rw [Finset.sum_image]
        intro p₁ hp₁ p₂ hp₂ hEq
        exact hℓp_inj (Finset.mem_sdiff.mp hp₁).1 (Finset.mem_sdiff.mp hp₂).1 hEq
      have h3 : ∑ ℓ ∈ P_ok.image ℓp, disclosedInd (D_fam j) (S.act ((ℓ.val : ℝ) - (k.val : ℝ)) x) ≤
          ∑ ℓ : Fin q, disclosedInd (D_fam j) (S.act ((ℓ.val : ℝ) - (k.val : ℝ)) x) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact (h1.trans (le_of_eq h2)).trans h3
    omega
  · -- (iii) Factor-invariance on X ⊆ Y
    intro X P Q w π hCsat hw_det j D hD
    obtain ⟨_, p, c, hc, J, hJ, I, hI, rfl⟩ := (hD_mem_iff j D).mp hD
    have hJsub := (hJall_props J (hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩)).2.1
    apply Set.Subset.antisymm (Set.subset_preimage_image w _)
    rintro x ⟨y, hyD, hwy⟩
    obtain ⟨hφ_eq, hπ_eq⟩ := hw_det y x hwy
    have hrem_eq : rem y.1 = rem x.1 := by dsimp only [rem]; rw [hφ_eq]
    rw [Set.mem_preimage, hDset_iff c J I hJsub] at hyD ⊢
    refine ⟨hrem_eq ▸ hyD.1, ?_, hφ_eq ▸ hyD.2.2⟩
    rw [hCsat p j c hc]
    have hπ_s : π (S.act (-rem x.1) x.1) = π (S.act (-rem y.1) y.1) := by
      rw [← hrem_eq]
      exact (hπ_eq (rem y.1) (hrem_Ico y.1)).symm
    rw [Set.mem_preimage, hπ_s]
    exact ⟨S.act (-rem y.1) y.1, hyD.2.1, rfl⟩
  · -- (iv) Thickening containment
    intro j D hD
    obtain ⟨_, p, c, hc, J, hJ, I, hI, rfl⟩ := (hD_mem_iff j D).mp hD
    have hJp := hJall_props J (hJfam_union ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hJ⟩)
    refine ⟨p, c, J, hc, hJ, fun t htJ y hyD => ?_⟩
    rcases hyD with ⟨z, hzc, s, hsJ, rfl, _, _⟩
    have hJ_bd : Bornology.IsBounded J := by
      rcases hJp.1 with ⟨cJ, dJ, _, rfl⟩; exact Metric.isBounded_Icc cJ dJ
    have hst : |s - t| ≤ σ := by
      have h1 : dist s t < η := lt_of_le_of_lt (Metric.dist_le_diam_of_mem hJ_bd hsJ htJ) hJp.2.2
      rw [Real.dist_eq] at h1
      linarith [hη_leσ]
    refine ⟨S.act (s - t) z, Set.mem_iUnion₂.mpr ⟨s - t, abs_le.mp hst, ⟨z, hzc, rfl⟩⟩, ?_⟩
    rw [← S.map_add, sub_add_cancel]

end

end Unification.MeanDimensionFamilies
