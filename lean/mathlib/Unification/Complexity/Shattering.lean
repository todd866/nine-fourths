/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
# Shattered Solution Sets, Overlap-Gap Obstruction, and Convex Walkability

The observable signature in a finite cut of a high-dimensional problem is a solution set
that shatters into many Hamming-separated clusters, trapping local search (Mézard, Parisi
& Zecchina 2002; Achlioptas & Coja-Oghlan 2008; Gamarnik 2021). By contrast, a convex
feasible set (linear programming) or a coordinate subcube has no such gap and is walked
by a finite procedure of arbitrary positive step radius.

## Main results

1. **Hamming metric on `Config n = Fin n → Bool` (`hDist`, `hDist_self`, `hDist_comm`,
   `hDist_eq_zero_iff`, `hDist_triangle`, `hDist_le`).**
2. **Shattered clusters and the Overlap-Gap Property (`ShatteredDecomposition`,
   `HasOverlapGap`, `shattered_has_overlap_gap`, `ogp_close_equivalence`).**
   Every shattered decomposition with diameter `diam` and inter-cluster gap `gap`
   satisfies `HasOverlapGap S diam (gap + 1)`. Conversely, `HasOverlapGap S d g` with
   `2 * d < g` partitions `S` into equivalence classes of diameter `≤ d` separated by
   at least `g`.
3. **Overlap-gap obstruction for radius-`r` local search (`local_walk_trapped_in_cluster`,
   `local_walk_cannot_cross_clusters`, `ogp_blocks_local_walk`,
   `ogp_blocks_reflTransGen`).**
   No `r`-local walk inside `S` can cross clusters separated by more than `r`, and under
   `HasOverlapGap S ν₁ ν₂` with `2 * ν₁ < ν₂` and `r < ν₂`, every `r`-local walk from
   `x ∈ S` remains within distance `ν₁` of `x`.
4. **Concrete shattered witnesses (`repCodeSet_shattered`, `repCodeSet_blocks_local_walk`,
   `antipodal_blocks_local_walk`).**
   The `m`-block repetition code in `Config (m * (r + 1))` exhibits `2 ^ m` solutions
   mutually separated by `> r`, trapping `r`-local search in its starting cluster.
5. **Contrast: convex LP feasible sets and discrete subcubes (`lpFeasible_convex`,
   `convex_walk_between_points`, `lpFeasible_walkable`, `subcube_unit_walk`).**
   Any two points of a convex feasible region (in particular any linear program
   `LPFeasible A b`) are connected by a finite feasible walk of arbitrary positive step
   radius `ε > 0`; any two points of a discrete subcube are connected by a `1`-local walk
   of length `n`.
-/

namespace Unification.Complexity.Shattering

open scoped BigOperators

/-! ### 1. Binary Configurations and Hamming Distance -/

/-- A binary configuration of `n` cut variables. -/
abbrev Config (n : ℕ) : Type := Fin n → Bool

/-- Hamming distance between two binary configurations: count of disagreeing coordinates. -/
def hDist {n : ℕ} (x y : Config n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

theorem hDist_self {n : ℕ} (x : Config n) : hDist x x = 0 := by
  simp [hDist]

theorem hDist_comm {n : ℕ} (x y : Config n) : hDist x y = hDist y x := by
  unfold hDist
  congr 1
  ext i
  simp [ne_comm]

theorem hDist_eq_zero_iff {n : ℕ} (x y : Config n) : hDist x y = 0 ↔ x = y := by
  unfold hDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · rintro rfl i _ hne
    exact hne rfl

theorem hDist_le {n : ℕ} (x y : Config n) : hDist x y ≤ n := by
  unfold hDist
  calc
    (Finset.univ.filter fun i : Fin n => x i ≠ y i).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_le _ _
    _ = n := by simp

theorem hDist_triangle {n : ℕ} (x y z : Config n) :
    hDist x z ≤ hDist x y + hDist y z := by
  unfold hDist
  have hsub :
      (Finset.univ.filter fun i : Fin n => x i ≠ z i) ⊆
        (Finset.univ.filter fun i : Fin n => x i ≠ y i) ∪
          (Finset.univ.filter fun i : Fin n => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hxy : x i = y i
    · right
      rwa [← hxy]
    · left
      exact hxy
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-! ### 2. Clusters, Shattering, and the Overlap-Gap Property (OGP) -/

/-- Two sets of configurations are separated by strictly more than `gap` in Hamming distance. -/
def Separated {n : ℕ} (A B : Set (Config n)) (gap : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, gap < hDist x y

/-- The Overlap-Gap Property (`HasOverlapGap S ν₁ ν₂`): no pair of solutions in `S` lies in
the forbidden Hamming distance band `(ν₁, ν₂)`. -/
def HasOverlapGap {n : ℕ} (S : Set (Config n)) (ν₁ ν₂ : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, hDist x y ≤ ν₁ ∨ ν₂ ≤ hDist x y

/-- A shattered decomposition of a solution set `S ⊆ Config n` into `k` nonempty clusters,
each of Hamming diameter at most `diam`, with any two distinct clusters separated by
strictly more than `gap`. -/
structure ShatteredDecomposition {n : ℕ} (S : Set (Config n)) (k diam gap : ℕ) where
  cluster : Fin k → Set (Config n)
  nonempty : ∀ i, (cluster i).Nonempty
  subset : ∀ i, cluster i ⊆ S
  cover : S ⊆ ⋃ i, cluster i
  intra_diam : ∀ i, ∀ x ∈ cluster i, ∀ y ∈ cluster i, hDist x y ≤ diam
  inter_gap : ∀ i j, i ≠ j → Separated (cluster i) (cluster j) gap

/-- Every shattered decomposition induces the Overlap-Gap Property `HasOverlapGap S diam (gap + 1)`. -/
theorem shattered_has_overlap_gap {n k diam gap : ℕ} {S : Set (Config n)}
    (D : ShatteredDecomposition S k diam gap) :
    HasOverlapGap S diam (gap + 1) := by
  intro x hx y hy
  obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := D.cover hx
  obtain ⟨_, ⟨j, rfl⟩, hyj⟩ := D.cover hy
  by_cases hij : i = j
  · subst hij
    exact Or.inl (D.intra_diam i x hxi y hyj)
  · exact Or.inr (D.inter_gap i j hij x hxi y hyj)

/-- **OGP equivalence relation:** under `HasOverlapGap S d g` with `2 * d < g`, being within
Hamming distance `d` is an equivalence relation on `S`, and any two solutions in distinct
classes have Hamming distance at least `g`. -/
theorem ogp_close_equivalence {n d g : ℕ} {S : Set (Config n)}
    (hOGP : HasOverlapGap S d g) (hSep : 2 * d < g) :
    Equivalence (fun x y : S => hDist x.1 y.1 ≤ d) ∧
    ∀ x y : S, ¬ hDist x.1 y.1 ≤ d → g ≤ hDist x.1 y.1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    simp [hDist_self]
  · intro x y hxy
    rwa [hDist_comm]
  · intro x y z hxy hyz
    have htri : hDist x.1 z.1 ≤ 2 * d :=
      (hDist_triangle x.1 y.1 z.1).trans (by omega)
    rcases hOGP x.1 x.2 z.1 z.2 with hle | hge
    · exact hle
    · omega
  · intro x y hnot
    rcases hOGP x.1 x.2 y.1 y.2 with hle | hge
    · exact absurd hle hnot
    · exact hge

/-! ### 3. Local Search with Step Radius `r` and the Overlap-Gap Obstruction -/

/-- One `r`-local step inside `S`: both endpoints lie in `S` and differ in at most `r` bits. -/
def LocalStep {n : ℕ} (S : Set (Config n)) (r : ℕ) (x y : Config n) : Prop :=
  x ∈ S ∧ y ∈ S ∧ hDist x y ≤ r

/-- A finite `r`-local walk inside `S` from `x` to `y`. -/
structure LocalWalk {n : ℕ} (S : Set (Config n)) (r : ℕ) (x y : Config n) where
  len : ℕ
  pt : Fin (len + 1) → Config n
  start_eq : pt 0 = x
  end_eq : pt (Fin.last len) = y
  mem_S : ∀ t, pt t ∈ S
  step_le : ∀ i : Fin len, hDist (pt i.castSucc) (pt i.succ) ≤ r

/-- **Cluster trapping:** if `S` has a shattered decomposition with inter-cluster gap `gap`
and step radius `r ≤ gap`, then any `r`-local walk starting in `cluster i` remains in
`cluster i` at every step. -/
theorem local_walk_trapped_in_cluster {n k diam gap r : ℕ} {S : Set (Config n)}
    (D : ShatteredDecomposition S k diam gap) (hr : r ≤ gap)
    {x y : Config n} (w : LocalWalk S r x y) {i : Fin k} (hx : x ∈ D.cluster i) :
    ∀ t : Fin (w.len + 1), w.pt t ∈ D.cluster i := by
  intro t
  induction t using Fin.induction with
  | zero =>
    rwa [w.start_eq]
  | succ j ih =>
    have hmem : w.pt j.succ ∈ S := w.mem_S j.succ
    obtain ⟨_, ⟨j', rfl⟩, hj'⟩ := D.cover hmem
    by_cases heq : i = j'
    · subst heq
      exact hj'
    · have hgt : gap < hDist (w.pt j.castSucc) (w.pt j.succ) :=
        D.inter_gap i j' heq _ ih _ hj'
      have hle : hDist (w.pt j.castSucc) (w.pt j.succ) ≤ r := w.step_le j
      omega

/-- **No crossing between separated clusters:** no `r`-local walk with `r ≤ gap` can travel
from `cluster i` to `cluster j` for `i ≠ j`. -/
theorem local_walk_cannot_cross_clusters {n k diam gap r : ℕ} {S : Set (Config n)}
    (D : ShatteredDecomposition S k diam gap) (hr : r ≤ gap)
    {i j : Fin k} (hij : i ≠ j) {x y : Config n}
    (hx : x ∈ D.cluster i) (hy : y ∈ D.cluster j) :
    ¬ Nonempty (LocalWalk S r x y) := by
  rintro ⟨w⟩
  have hEnd : w.pt (Fin.last w.len) ∈ D.cluster i :=
    local_walk_trapped_in_cluster D hr w hx (Fin.last w.len)
  rw [w.end_eq] at hEnd
  have hgt : gap < hDist y y := D.inter_gap i j hij y hEnd y hy
  rw [hDist_self] at hgt
  omega

/-- **Overlap-gap obstruction for finite walks:** under `HasOverlapGap S ν₁ ν₂` with
`2 * ν₁ < ν₂` and step radius `r < ν₂`, every `r`-local walk inside `S` starting at `x`
stays within Hamming distance `ν₁` of `x` forever; in particular it cannot reach any
solution `y ∈ S` at distance `≥ ν₂` from `x`. -/
theorem ogp_blocks_local_walk {n ν₁ ν₂ r : ℕ} {S : Set (Config n)}
    (hOGP : HasOverlapGap S ν₁ ν₂) (hGap : 2 * ν₁ < ν₂) (hr : r < ν₂)
    {x y : Config n} (w : LocalWalk S r x y) :
    (∀ t : Fin (w.len + 1), hDist x (w.pt t) ≤ ν₁) ∧ hDist x y ≤ ν₁ := by
  have hall : ∀ t : Fin (w.len + 1), hDist x (w.pt t) ≤ ν₁ := by
    intro t
    induction t using Fin.induction with
    | zero =>
      rw [w.start_eq, hDist_self]
      exact Nat.zero_le ν₁
    | succ j ih =>
      have hstep : hDist (w.pt j.castSucc) (w.pt j.succ) ≤ r := w.step_le j
      have hmemPrev : w.pt j.castSucc ∈ S := w.mem_S j.castSucc
      have hmemNext : w.pt j.succ ∈ S := w.mem_S j.succ
      -- First show the single step stays within ν₁ by OGP + r < ν₂
      have hstep_le : hDist (w.pt j.castSucc) (w.pt j.succ) ≤ ν₁ := by
        rcases hOGP _ hmemPrev _ hmemNext with hle | hge
        · exact hle
        · omega
      -- Then combine with ih via triangle inequality + OGP + 2 * ν₁ < ν₂
      have htri : hDist x (w.pt j.succ) ≤ 2 * ν₁ :=
        (hDist_triangle x (w.pt j.castSucc) (w.pt j.succ)).trans (by omega)
      have hxS : x ∈ S := w.start_eq ▸ w.mem_S 0
      rcases hOGP x hxS (w.pt j.succ) hmemNext with hle | hge
      · exact hle
      · omega
  refine ⟨hall, ?_⟩
  have hlast := hall (Fin.last w.len)
  rwa [w.end_eq] at hlast

/-- **Overlap-gap obstruction (transitive-closure form):** under `HasOverlapGap S ν₁ ν₂`
with `2 * ν₁ < ν₂` and `r < ν₂`, `Relation.ReflTransGen (LocalStep S r) x y` forces
`hDist x y ≤ ν₁`, ruling out reaching any `y ∈ S` with `ν₂ ≤ hDist x y`. -/
theorem ogp_blocks_reflTransGen {n ν₁ ν₂ r : ℕ} {S : Set (Config n)}
    (hOGP : HasOverlapGap S ν₁ ν₂) (hGap : 2 * ν₁ < ν₂) (hr : r < ν₂)
    {x y : Config n} (hpath : Relation.ReflTransGen (LocalStep S r) x y) :
    hDist x y ≤ ν₁ := by
  induction hpath with
  | refl =>
    rw [hDist_self]
    exact Nat.zero_le ν₁
  | @tail u v hxy hstep ih =>
    rcases hstep with ⟨huS, hvS, huv⟩
    have huv_le : hDist u v ≤ ν₁ := by
      rcases hOGP u huS v hvS with hle | hge
      · exact hle
      · omega
    have htri : hDist x v ≤ 2 * ν₁ :=
      (hDist_triangle x u v).trans (by omega)
    have hxS : x ∈ S := by
      rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨_, h0, _⟩
      · exact huS
      · exact h0.1
    rcases hOGP x hxS v hvS with hle | hge
    · exact hle
    · omega

/-! ### 4. Concrete Shattered Witnesses (Exponentially Many Separated Clusters) -/

/-- The `m`-block repetition codeword of block length `b`: repeats bit `c j` across block `j`. -/
def repWord (m b : ℕ) (_hb : 1 ≤ b) (c : Fin m → Bool) : Config (m * b) :=
  fun idx => c ⟨idx.val / b, Nat.div_lt_of_lt_mul (by simp [mul_comm])⟩

/-- The solution set of all `2 ^ m` repetition codewords in `Config (m * b)`. -/
def repCodeSet (m b : ℕ) (hb : 1 ≤ b) : Set (Config (m * b)) :=
  Set.range (repWord m b hb)

/-- Any two distinct repetition codewords differ on at least one full block of `b` bits,
so their Hamming distance is at least `b`. -/
theorem hDist_repWord_ge {m b : ℕ} (hb : 1 ≤ b) {c₁ c₂ : Fin m → Bool} (hne : c₁ ≠ c₂) :
    b ≤ hDist (repWord m b hb c₁) (repWord m b hb c₂) := by
  have hEx : ∃ j : Fin m, c₁ j ≠ c₂ j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hEx
  have hbpos : 0 < b := hb
  let f : Fin b → Fin (m * b) := fun t =>
    ⟨j.val * b + t.val, by
      have h1 : j.val + 1 ≤ m := j.isLt
      calc
        j.val * b + t.val < j.val * b + b := Nat.add_lt_add_left t.isLt _
        _ = (j.val + 1) * b := by ring
        _ ≤ m * b := Nat.mul_le_mul_right b h1⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ heq
    apply Fin.ext
    have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    omega
  have hf_mem : ∀ t : Fin b, f t ∈ Finset.univ.filter
      (fun idx : Fin (m * b) => repWord m b hb c₁ idx ≠ repWord m b hb c₂ idx) := by
    intro t
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdiv : (f t).val / b = j.val := by
      dsimp only [f]
      rw [mul_comm j.val b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt t.isLt, add_zero]
    have hfin : (⟨(f t).val / b,
        Nat.div_lt_of_lt_mul (by simp [mul_comm])⟩ : Fin m) = j :=
      Fin.ext hdiv
    simpa only [repWord, hfin] using hj
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter (fun idx : Fin (m * b) => repWord m b hb c₁ idx ≠ repWord m b hb c₂ idx) := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨t, _, rfl⟩
    exact hf_mem t
  calc
    b = (Finset.univ : Finset (Fin b)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ hDist (repWord m b hb c₁) (repWord m b hb c₂) := Finset.card_le_card hsub

/-- **Exponentially many separated clusters:** in `Config (m * (r + 1))`, the repetition
code `repCodeSet m (r + 1)` admits a shattered decomposition into `2 ^ m` clusters of
diameter `0`, pairwise separated by strictly more than `r`. -/
theorem repCodeSet_shattered (m r : ℕ) :
    Nonempty (ShatteredDecomposition (repCodeSet m (r + 1) (Nat.succ_pos r)) (2 ^ m) 0 r) := by
  have hcard : Fintype.card (Fin m → Bool) = Fintype.card (Fin (2 ^ m)) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  refine ⟨{
    cluster := fun i => {repWord m (r + 1) (Nat.succ_pos r) (e.symm i)}
    nonempty := fun i => ⟨_, rfl⟩
    subset := fun i x hx => by
      rw [Set.mem_singleton_iff] at hx
      exact ⟨e.symm i, hx.symm⟩
    cover := by
      rintro _ ⟨c, rfl⟩
      exact Set.mem_iUnion.mpr ⟨e c, by simp⟩
    intra_diam := fun i x hx y hy => by
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy, hDist_self]
    inter_gap := fun i j hij x hx y hy => by
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
      have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      exact hDist_repWord_ge (Nat.succ_pos r) hne
  }⟩

/-- No `r`-local walk in `repCodeSet m (r + 1)` can travel between any two distinct
codewords of the `2 ^ m` clusters. -/
theorem repCodeSet_blocks_local_walk (m r : ℕ) {c₁ c₂ : Fin m → Bool} (hne : c₁ ≠ c₂) :
    ¬ Nonempty (LocalWalk (repCodeSet m (r + 1) (Nat.succ_pos r)) r
      (repWord m (r + 1) (Nat.succ_pos r) c₁)
      (repWord m (r + 1) (Nat.succ_pos r) c₂)) := by
  have hOGP : HasOverlapGap (repCodeSet m (r + 1) (Nat.succ_pos r)) 0 (r + 1) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    by_cases hab : a = b
    · subst hab
      exact Or.inl (by simp [hDist_self])
    · exact Or.inr (hDist_repWord_ge (Nat.succ_pos r) hab)
  rintro ⟨w⟩
  have hle := (ogp_blocks_local_walk hOGP (by omega) (Nat.lt_succ_self r) w).2
  have hge := hDist_repWord_ge (Nat.succ_pos r) hne
  have hcontr : r + 1 ≤ 0 := hge.trans hle
  omega

/-- Antipodal two-cluster witness (`{allFalse, allTrue}` in `Config n`): for `r < n`,
no `r`-local walk crosses from all-false to all-true. -/
theorem antipodal_blocks_local_walk {n r : ℕ} (hr : r < n) :
    let allF : Config n := fun _ => false
    let allT : Config n := fun _ => true
    ¬ Nonempty (LocalWalk ({allF, allT} : Set (Config n)) r allF allT) := by
  intro allF allT ⟨w⟩
  have hdist : hDist allF allT = n := by
    simp [hDist, allF, allT]
  have hOGP : HasOverlapGap ({allF, allT} : Set (Config n)) 0 n := by
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (by simp [hDist_self])
    · exact Or.inr (by rw [hdist])
    · exact Or.inr (by rw [hDist_comm, hdist])
    · exact Or.inl (by simp [hDist_self])
  have hle := (ogp_blocks_local_walk hOGP (by omega) hr w).2
  omega

/-! ### 5. Contrast: Convex Feasible Sets (Linear Programming) and Discrete Subcubes -/

/-- A linear-programming feasible region in `ℝ^d`: `{x | ∀ i, ∑ j, A i j * x j ≤ b i}`. -/
def LPFeasible {m d : ℕ} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin m, ∑ j : Fin d, A i j * x j ≤ b i}

/-- Every linear-programming feasible region is convex. -/
theorem lpFeasible_convex {m d : ℕ} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ) :
    Convex ℝ (LPFeasible A b) := by
  intro x hx y hy a b' ha hb' hab i
  have hsum :
      ∑ j : Fin d, A i j * (a • x + b' • y) j =
        a * (∑ j : Fin d, A i j * x j) + b' * (∑ j : Fin d, A i j * y j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  have h1 : a * (∑ j : Fin d, A i j * x j) ≤ a * b i := mul_le_mul_of_nonneg_left (hx i) ha
  have h2 : b' * (∑ j : Fin d, A i j * y j) ≤ b' * b i := mul_le_mul_of_nonneg_left (hy i) hb'
  calc
    a * (∑ j : Fin d, A i j * x j) + b' * (∑ j : Fin d, A i j * y j)
        ≤ a * b i + b' * b i := add_le_add h1 h2
    _ = (a + b') * b i := by ring
    _ = b i := by rw [hab, one_mul]

/-- **Convex walkability:** in any convex feasible set `K ⊆ ℝ^d`, any two feasible points
`x, y ∈ K` are joined by a finite feasible walk whose coordinate steps are all at most
any prescribed positive radius `ε > 0`. No overlap gap can trap a local walk. -/
theorem convex_walk_between_points {d : ℕ} {K : Set (Fin d → ℝ)} (hK : Convex ℝ K)
    {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (w : Fin (N + 1) → (Fin d → ℝ)),
      w 0 = x ∧
      w (Fin.last N) = y ∧
      (∀ t : Fin (N + 1), w t ∈ K) ∧
      (∀ (i : Fin N) (j : Fin d), |w i.succ j - w i.castSucc j| ≤ ε) := by
  let M : ℝ := ∑ j : Fin d, |y j - x j|
  have hM_ge : ∀ j : Fin d, |y j - x j| ≤ M := fun j =>
    Finset.single_le_sum (f := fun k => |y k - x k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ε)
  let N : ℕ := max 1 n
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_le_Ne : M ≤ (N : ℝ) * ε := by
    have h1 : M / ε < (N : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast le_max_right 1 n)
    exact ((div_lt_iff₀ hε).mp h1).le
  let w : Fin (N + 1) → (Fin d → ℝ) := fun t =>
    (1 - (t.val : ℝ) / (N : ℝ)) • x + ((t.val : ℝ) / (N : ℝ)) • y
  refine ⟨N, w, ?_, ?_, ?_, ?_⟩
  · ext j
    simp [w]
  · ext j
    simp [w, hNR_pos.ne']
  · intro t
    have ht_le : (t.val : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ t.isLt
    have ha : 0 ≤ 1 - (t.val : ℝ) / (N : ℝ) := by
      have : (t.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR_pos).mpr ht_le
      linarith
    have hb : 0 ≤ (t.val : ℝ) / (N : ℝ) := by positivity
    have hab : (1 - (t.val : ℝ) / (N : ℝ)) + (t.val : ℝ) / (N : ℝ) = 1 := by ring
    exact hK hx hy ha hb hab
  · intro i j
    have hdiff : w i.succ j - w i.castSucc j = (y j - x j) / (N : ℝ) := by
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_succ, Fin.val_castSucc]
      push_cast
      field_simp [hNR_pos.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos hNR_pos, div_le_iff₀ hNR_pos]
    calc
      |y j - x j| ≤ M := hM_ge j
      _ ≤ (N : ℝ) * ε := hM_le_Ne
      _ = ε * (N : ℝ) := mul_comm _ _

/-- **Linear programming walkability:** any two feasible solutions of a linear program
`LPFeasible A b` are joined by a finite feasible walk with step size at most any `ε > 0`. -/
theorem lpFeasible_walkable {m d : ℕ} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ LPFeasible A b) (hy : y ∈ LPFeasible A b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (w : Fin (N + 1) → (Fin d → ℝ)),
      w 0 = x ∧
      w (Fin.last N) = y ∧
      (∀ t : Fin (N + 1), w t ∈ LPFeasible A b) ∧
      (∀ (i : Fin N) (j : Fin d), |w i.succ j - w i.castSucc j| ≤ ε) :=
  convex_walk_between_points (lpFeasible_convex A b) hx hy hε

/-- **Discrete connected contrast:** any two configurations in a coordinate subcube
`{z : Config n | ∀ i ∈ fixed, z i = c i}` (in particular the full cube `fixed = ∅`) are
joined by a `1`-local walk of length `n` that stays in the subcube at every step. -/
theorem subcube_unit_walk {n : ℕ} (fixed : Finset (Fin n)) (c : Fin n → Bool)
    {x y : Config n}
    (hx : ∀ i ∈ fixed, x i = c i) (hy : ∀ i ∈ fixed, y i = c i) :
    Nonempty (LocalWalk {z : Config n | ∀ i ∈ fixed, z i = c i} 1 x y) := by
  let pt : Fin (n + 1) → Config n := fun t i =>
    if i.val < t.val then y i else x i
  refine ⟨{
    len := n
    pt := pt
    start_eq := by
      funext i
      simp [pt]
    end_eq := by
      funext i
      simp [pt, i.isLt]
    mem_S := by
      intro t i hi
      dsimp only [pt]
      split_ifs
      · exact hy i hi
      · exact hx i hi
    step_le := by
      intro k
      unfold hDist
      have hsub :
          (Finset.univ.filter fun i : Fin n => pt k.castSucc i ≠ pt k.succ i) ⊆ {k} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
        by_contra hne
        have hval : i.val ≠ k.val := fun h => hne (Fin.ext h)
        apply hi
        dsimp only [pt]
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hlt : i.val < k.val
        · have hlt' : i.val < k.val + 1 := Nat.lt_succ_of_lt hlt
          rw [ite_eq_left hlt, ite_eq_left hlt']
        · have hge : ¬ i.val < k.val + 1 := by omega
          rw [ite_eq_right hlt, ite_eq_right hge]
      exact (Finset.card_le_card hsub).trans (by simp)
  }⟩

end Unification.Complexity.Shattering

#print axioms Unification.Complexity.Shattering.hDist_self
#print axioms Unification.Complexity.Shattering.hDist_comm
#print axioms Unification.Complexity.Shattering.hDist_eq_zero_iff
#print axioms Unification.Complexity.Shattering.hDist_le
#print axioms Unification.Complexity.Shattering.hDist_triangle
#print axioms Unification.Complexity.Shattering.shattered_has_overlap_gap
#print axioms Unification.Complexity.Shattering.ogp_close_equivalence
#print axioms Unification.Complexity.Shattering.local_walk_trapped_in_cluster
#print axioms Unification.Complexity.Shattering.local_walk_cannot_cross_clusters
#print axioms Unification.Complexity.Shattering.ogp_blocks_local_walk
#print axioms Unification.Complexity.Shattering.ogp_blocks_reflTransGen
#print axioms Unification.Complexity.Shattering.hDist_repWord_ge
#print axioms Unification.Complexity.Shattering.repCodeSet_shattered
#print axioms Unification.Complexity.Shattering.repCodeSet_blocks_local_walk
#print axioms Unification.Complexity.Shattering.antipodal_blocks_local_walk
#print axioms Unification.Complexity.Shattering.lpFeasible_convex
#print axioms Unification.Complexity.Shattering.convex_walk_between_points
#print axioms Unification.Complexity.Shattering.lpFeasible_walkable
#print axioms Unification.Complexity.Shattering.subcube_unit_walk
