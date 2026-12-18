-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceDeliveries
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Selecting bases and a common mixer

The total exceptional load can be made arbitrarily small. The length
parameter `k` is fixed before the group size, graph and loads. The
delay bound `s` is only imposed on core contacts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing

open Finset
open scoped Classical

/-- Quantitative bad-base estimate with loads normalized by `FB`.
The maximum base length is `2^(h-a)` and the minimum is `F = 2^k`. -/
theorem reset_bases (j s : ℕ) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ k ≥ j, ∀ (V A : Type) [Fintype V] [Fintype A] (h a : ℕ), a + k ≤ h →
    ∀ (E : V → Finset V) (d : V → V → ℕ) (ends : A → Bool → V)
      (l : V → Cell h → ℝ) (y : A → Cell h → ℝ),
    (∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2) →
    (∀ c t, ends c (!t) ∈ E (ends c t) ∧ 8 * d (ends c t) (ends c (!t)) ≤ s) →
    (∀ v, (∑ c, ∑ t : Bool, if ends c t = v then (1 : ℝ) else 0) ≤ D) →
    (∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k) →
    (∀ c x, 0 ≤ y c x ∧ y c x ≤ 1 / (2 : ℝ) ^ k) →
    (∀ v, (∑ c, ∑ t : Bool, if ends c t = v then ∑ x, y c x else 0) ≤ ∑ x, l v x) →
    let g := D * (2 : ℝ) ^ s
    ∃ (base : V → ℕ) (f : Cell h ≃ₗ[ZMod 2] Cell h),
      (∀ v, a ≤ base v ∧ base v ≤ h - k ∧ (∑ x, l v x) ≤ (2 : ℝ) ^ (base v)) ∧
      (∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u) ∧
      (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, ∑ x, l v x) ∧
      (∀ v (z : Cell (base v)),
        (∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then (1 : ℝ) else 0) ≤ g ∧
        (∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩
          then mean (y c) (contactDepth base ends c) + 1 / g else 0) ≤ 2) ∧
      badLoad E d base (contactDepth base ends) (contactEnd base ends) l y g f.toEquiv ≤
        ε * (∑ v, ∑ x, l v x) := by
  obtain ⟨k, hk, small⟩ := small_resetWeight (D * (2 : ℝ) ^ s) ε hε j
  refine ⟨k, hk, ?_⟩
  intro V A _ _ h a ha E d ends l y budget hadj degree hl hy incident g
  have hg : 0 < g := by unfold g; positivity
  have mass v : 0 ≤ ∑ x, l v x := sum_nonneg fun x _ => (hl v x).1
  have lim v : (∑ x, l v x) ≤ (2 : ℝ) ^ (h - k) := calc
    _ ≤ ∑ _x : Cell h, 1 / (2 : ℝ) ^ k := sum_le_sum (fun x _ => (hl v x).2)
    _ = _ := by
      simp only [sum_const, card_univ, card_cell, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_one_div, div_eq_iff (by positivity : (2 : ℝ) ^ k ≠ 0), ← pow_add,
        Nat.sub_add_cancel (by omega : k ≤ h)]
  obtain ⟨base, hb, drop, count⟩ := choose_bases E d budget a (h - k) (by omega)
    (fun v => ∑ x, l v x) (fun v => ⟨mass v, lim v⟩)
  have hq c : contactDepth base ends c ≤ h := by
    exact max_le ((hb _).2.1.trans (Nat.sub_le _ _)) ((hb _).2.1.trans (Nat.sub_le _ _))
  obtain ⟨f, hf⟩ := bad_bases E d base (contactDepth base ends) (contactEnd base ends) l y g
    drop budget hl hy (fun v => (hb v).2.2) hq hg
  refine ⟨base, f, hb, drop, count, ?_, hf.trans ?_⟩
  · intro v z
    have gap c t (ht : ends c t = v) : contactDepth base ends c ≤ base v + s := by
      subst v
      obtain ⟨he, hs⟩ := hadj c t
      have hdrop := (drop _ _ he).trans (Nat.add_le_add_left hs _)
      cases t <;> simp_all only [Bool.not_false, Bool.not_true, contactDepth] <;> omega
    exact ⟨reservation_count base ends v z s D gap (degree v),
      reservation_bound base ends (fun c => ∑ x, y c x) v z s D hD gap (degree v)
        ((incident v).trans (hb v).2.2)⟩
  · have total : (∑ c, ∑ x, y c x) ≤ ∑ v, ∑ x, l v x := by
      apply le_trans _ (sum_le_sum (s := univ) fun v _ => incident v)
      rw [sum_comm (s := (univ : Finset V))]
      apply sum_le_sum
      intro c _
      rw [sum_comm (s := (univ : Finset V))]
      simp only [sum_ite_eq, mem_univ, ite_true]
      exact single_le_sum (fun _ _ => sum_nonneg fun x _ => (hy c x).1) (mem_univ false)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (sum_nonneg fun v _ => mass v))
    rw [add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left total (by positivity)) _

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Subdivision of reset bases

Force all cells above each base to split. Below it, split only if the
load is above twice the normalized capacity or a neighbor forces the split.
Good bases survive unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing

open Finset
open scoped Classical

variable {V : Type} {h k : ℕ}
variable (E : V → Finset V) (d : V → V → ℕ) (base : V → ℕ)
variable (l : V → Cell h → ℝ) (π : Equiv.Perm (Cell h))

def ResetSplit (v : V) (i : ℕ) (z : Cell i) : Prop :=
  i < base v ∨ Spread E (fun v u => 8 * d v u) (fun v i z => 2 < load (l v) π i z) v i z

theorem reset_leaves (hk : k ≤ h) (hb : ∀ v, base v ≤ h - k)
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u)
    (hl : ∀ v x, l v x ≤ 1 / (2 : ℝ) ^ k) :
    let M := ResetSplit E d base l π
    (∀ v x, leafAt (M v) (π x) ∈ leaves (M v) h) ∧
    (∀ v c, c ∈ leaves (M v) h →
      base v ≤ c.1 ∧ c.1 ≤ h - k ∧ (∃ hi : c.1 ≤ h,
        ∀ x, leafAt (M v) (π x) = c ↔ ancestor hi (π x) = c.2) ∧
        2 ^ k ≤ (univ.filter fun x => leafAt (M v) (π x) = c).card ∧
        (∑ x, if leafAt (M v) (π x) = c then l v x else 0) ≤ 2) ∧
    (∀ v u, u ∈ E v → ∀ x : Cell h, leafDepth (M u) x ≤ leafDepth (M v) x + 16 * d v u) := by
  intro M
  have high v i z (hm : 2 < load (l v) π i z) : i < h - k := by
    unfold load at hm
    split_ifs at hm with hi
    · exact heavy.depth hk (hl v) ⟨hi, lt_trans (by norm_num) hm⟩
    · norm_num at hm
  have small v i z (hm : M v i z) : i < h - k := by
    rcases hm with hh | hh
    · exact hh.trans_le (hb v)
    · exact hh.depth high
  have stop v x : ¬M v h x := fun hc => (Nat.sub_le h k).not_gt (small _ _ _ hc)
  refine ⟨fun v x => leafAt_mem _ _ (stop v _), ?_, ?_⟩
  · rintro v ⟨i, z⟩ hc
    obtain ⟨hi, reached, unmarked⟩ := (mem_leaves (M v) _).mp hc
    have hj : i ≤ h - k := by
      by_contra! bad
      exact lt_irrefl _ (small _ _ _ (reached _ bad))
    have fiber (x : Cell h) : leafAt (M v) (π x) = ⟨i, z⟩ ↔ ancestor hi (π x) = z :=
      leafAt_eq_iff _ _ hi ⟨reached, unmarked⟩
    refine ⟨le_of_not_gt fun hh => unmarked (.inl hh), hj, ⟨hi, fiber⟩, ?_, ?_⟩
    · rw [card_leafAt _ _ hc]
      exact Nat.pow_le_pow_right (by decide) (by omega : k ≤ h - i)
    · have hload : load (l v) π i z ≤ 2 :=
        le_of_not_gt fun hh => unmarked (.inr (.start hh))
      simpa only [load, dite_eq_left hi, fiber] using hload
  · intro v u hu x
    rw [show 16 * d v u = 2 * (8 * d v u) by omega]
    apply leafDepth_le_add
    intro i _ c hc
    rcases hc with hh | hh
    · left
      have := drop v u hu
      omega
    · exact .inr (.move (d := fun v u => 8 * d v u) (M := fun v i z => 2 < load (l v) π i z) hu c hh)

theorem good_leaf {A : Type} (q : A → ℕ) (endpt : (Σ c, Cell (q c)) → Bool → Σ v, Cell (base v))
    (y : A → Cell h → ℝ) (g : ℝ) (v : V) (z : Cell (base v))
    (good : ¬BadBase E d base q endpt l y g π ⟨v, z⟩) :
    Leaf (ResetSplit E d base l π v) (base v) z := by
  refine ⟨fun _ hi => .inl hi, ?_⟩
  rintro (hh | hh)
  · exact lt_irrefl _ hh
  · exact good (.inl hh)

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Packing one dyadic group

Use the two host degree bounds separately. Only the core degree enters
the bound on the number of destinations of one source part.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {h k : ℕ}

/-- At depth `i`, at most `2 ^ s` destination parts meet a given
source part if they all have depth at most `i + s`. -/
theorem neighbors_le (π : Cell h → Cell h) (a b : Cell h → Σ i, Cell i)
    (c : Σ i, Cell i) (hc : c.1 ≤ h)
    (ha : ∀ x, a x = c → ancestor hc (π x) = c.2)
    (hb : ∀ x, ∃ hj : (b x).1 ≤ h, ∀ y, b y = b x ↔ ancestor hj (π y) = (b x).2)
    (s : ℕ) (hd : ∀ x, a x = c → (b x).1 ≤ c.1 + s) :
    ((univ.filter fun x => a x = c).image b).card ≤ 2 ^ s := by
  let T := (univ.filter fun x => a x = c).image b
  have rep (z : T) : ∃ x, a x = c ∧ b x = z.val := by
    simpa only [T, mem_image, mem_filter, mem_univ, true_and] using z.property
  choose p hp hq using rep
  let code (z : T) : Cell s := fun j =>
    if hj : c.1 + j.val < h then π (p z) ⟨c.1 + j.val, hj⟩ else 0
  have inj : Function.Injective code := by
    intro z w he
    obtain ⟨hj, hf⟩ := hb (p w)
    have hle := hd _ (hp w)
    apply Subtype.ext
    rw [← hq z, ← hq w, hf, ← (hf _).mp rfl]
    funext j
    by_cases hi : j.val < c.1
    · exact congrFun ((ha _ (hp z)).trans (ha _ (hp w)).symm) ⟨j.val, hi⟩
    · have hh : c.1 + (j.val - c.1) = j.val := by omega
      have e := congrFun he ⟨j.val - c.1, by omega⟩
      simpa [code, hh, j.isLt.trans_le hj, ancestor, Fin.castLE] using e
  simpa only [Fintype.card_coe, card_cell] using Fintype.card_le_of_injective code inj

private theorem weight_quarter (s : Finset V) (D m : ℕ) (hD : 0 < D)
    (hs : s.card ≤ D) (hm : 2 ≤ m) :
    (∑ v, if v ∈ s then 1 / (2 : ℝ) ^ (m * Nat.clog 2 (2 * D)) else 0) ≤ 1 / 4 := by
  let n := Nat.clog 2 (2 * D)
  have hn : 1 ≤ n := Nat.clog_pos (by decide) (by omega)
  have hp : 4 * D ≤ 2 ^ (m * n) := calc
    4 * D = (2 * D) * 2 := by omega
    _ ≤ (2 ^ n) * 2 := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ ≤ 2 ^ (m * n) := Nat.pow_le_pow_right (by decide : 0 < 2)
      ((show n + 1 ≤ 2 * n by omega).trans (Nat.mul_le_mul_right _ hm))
  have hc : (s.card : ℝ) * 4 ≤ (2 : ℝ) ^ (m * n) := by
    exact_mod_cast (show s.card * 4 ≤ 2 ^ (m * n) by omega)
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div,
    div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact hc

/-- Each of the core and tether classes consumes at most a quarter of
the incoming weight budget. -/
theorem edge_weight_sum (E C : V → Finset V) (Δ D m : ℕ) (hΔ : 0 < Δ) (hD : 0 < D)
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ) (hm : 2 ≤ m) (u : V) :
    (∑ v, if u ∈ E v then
      1 / (2 : ℝ) ^ (m * Nat.clog 2 (2 * if u ∈ C v then Δ else D)) else 0) ≤ 1 / 2 := by
  let w (n : ℕ) := 1 / (2 : ℝ) ^ (m * Nat.clog 2 (2 * n))
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  calc
    _ ≤ ∑ v, ((if v ∈ C u then w Δ else 0) + (if v ∈ E u then w D else 0)) := by
      apply sum_le_sum
      intro v _
      by_cases he : u ∈ E v
      · by_cases hc : u ∈ C v
        · simp [he, hc, cSym _ _ hc, eSym _ _ he, w]
        · have hnc : v ∉ C u := fun hx => hc (cSym _ _ hx)
          simp [he, hc, hnc, eSym _ _ he, w]
      · rw [ite_eq_right he]
        exact add_nonneg (ite_nonneg (hw _) le_rfl) (ite_nonneg (hw _) le_rfl)
    _ ≤ 1 / 4 + 1 / 4 := by
      rw [sum_add_distrib]
      exact add_le_add (weight_quarter _ _ _ hΔ (cDeg u) hm)
        (weight_quarter _ _ _ hD (eDeg u) hm)
    _ = _ := by norm_num

def delay (C : V → Finset V) (Δ D : ℕ) (v u : V) :=
  32 * Nat.clog 2 (2 * if u ∈ C v then Δ else D)

def relative (k : ℕ) (B : ℝ) (l : V → Cell h → ℝ) (v : V) (x : Cell h) :=
  l v x / ((2 : ℝ) ^ k * B)

/-- Use any minimizer of the total propagated split count. -/
def groupBy (E C : V → Finset V) (Δ D : ℕ) (hΔ : 0 < Δ) (hD : 0 < D)
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hk : 1 ≤ k) (hkh : k ≤ h) (B : ℝ) (hB : 0 < B)
    (l : V → Cell h → ℝ) (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ B)
    (pick : Fin (2 ^ h)) (opt : best E (delay C Δ D) (relative k B l) pick) :
    Grouping E C Δ D k B l := by
  let d (v u : V) := 32 * Nat.clog 2 (2 * if u ∈ C v then Δ else D)
  have hd (v u : V) (_ : u ∈ E v) : 0 < d v u := by
    apply Nat.mul_pos (by decide : 0 < 32)
    apply Nat.clog_pos (by decide)
    split_ifs <;> omega
  let b := (2 : ℝ) ^ k * B
  have hb : 0 < b := mul_pos (by positivity) hB
  have hn v x : 0 ≤ l v x / b ∧ l v x / b ≤ 1 / (2 : ℝ) ^ k := by
    refine ⟨div_nonneg (hl v x).1 hb.le, (div_le_iff₀ hb).mpr ?_⟩
    simpa [b, ← mul_assoc] using (hl v x).2
  let π := menu h pick
  let M := marks E d (fun v x => l v x / b) pick
  let parts v := leaves (M v) h
  let label v x := leafAt (M v) (π x)
  have ok := balanced_partition E d hd
    (edge_weight_sum E C Δ D 32 hΔ hD eSym cSym eDeg cDeg (by decide)) hk hkh _ hn pick opt
  have total := ok.1
  have mem := ok.2.1
  have part := ok.2.2.1
  have edge := ok.2.2.2
  have hedge v u (hu : u ∈ E v) x : (label u x).1 ≤ (label v x).1 +
      64 * Nat.clog 2 (2 * if u ∈ C v then Δ else D) := by
    simpa only [d, ← mul_assoc, Nat.reduceMul] using edge v u hu x
  refine ⟨π, parts, label, ?_, mem, ?_, hedge, ?_⟩
  · change (∑ v, ((parts v).card : ℝ)) ≤ _ at total
    simpa only [div_eq_mul_inv, ← sum_mul, mul_assoc, b] using total
  · intro v c hc
    obtain ⟨hdepth, pref, hsize, hload⟩ := part v c hc
    refine ⟨hdepth, pref, hsize, (div_le_one hb).mp ?_⟩
    change (∑ x, if label v x = c then l v x / b else 0) ≤ 1 at hload
    simpa only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul] using hload
  · intro v c hc
    obtain ⟨hi, hp⟩ := (part v c hc).2.1
    calc
      _ ≤ ∑ _u ∈ C v, 2 ^ (64 * Nat.clog 2 (2 * Δ)) := by
        refine sum_le_sum fun u hu => neighbors_le π _ _ c hi (fun x => (hp x).mp)
          (fun x => (part u _ (mem u x)).2.1) _ ?_
        intro x hx
        change label v x = c at hx
        simpa only [ite_eq_left hu, hx] using hedge v u (sub v hu) x
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (cDeg v)

theorem pack_group (E C : V → Finset V) (Δ D : ℕ) (hΔ : 0 < Δ) (hD : 0 < D)
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hk : 1 ≤ k) (hkh : k ≤ h) (B : ℝ) (hB : 0 < B)
    (l : V → Cell h → ℝ) (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ B) :
    Nonempty (Grouping E C Δ D k B l) := by
  obtain ⟨p, hp⟩ := best_exists E (delay C Δ D) (relative k B l)
  exact ⟨groupBy E C Δ D hΔ hD eSym cSym sub eDeg cDeg hk hkh B hB l hl p hp⟩

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Distributing indivisible core wire units

A unit belongs to one block and one oriented contact. Both counts of the
same units are needed: load at a contact for reserving links and load
at the endpoint occurrences for packing whole tensors.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing

open Finset
open scoped Classical

variable {V A U : Type} {h : ℕ}

structure Demands (V A U : Type) (h : ℕ) where
  ends : A → Bool → V
  contact : U → A
  ix : U → Cell h

namespace Demands

variable (T : Demands V A U h)

def point (i : U) (t : Bool) := (T.ends (T.contact i) t, T.ix i)

def edge (i : U) := (T.contact i, T.ix i)

variable [Fintype U]

def amounts (u : ℝ) (c : A) (x : Cell h) := push T.edge (fun _ => u) (c, x)

def incident (u : ℝ) (v : V) (x : Cell h) :=
  push (Function.uncurry T.point) (fun _ => u) (v, x)

theorem incident_eq [Fintype A] (u : ℝ) (v : V) (x : Cell h) :
    T.incident u v x = ∑ c, ∑ t, if T.ends c t = v then T.amounts u c x else 0 := by
  unfold incident push
  rw [Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset A))]
  apply sum_congr rfl
  intro t _
  have he := test_push T.edge (fun _ => u) (fun q => T.ends q.1 t = v ∧ q.2 = x)
  rw [Fintype.sum_prod_type] at he
  change (∑ c, ∑ z, if T.ends c t = v ∧ z = x then T.amounts u c z else 0) = _ at he
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true] at he
  refine (sum_congr rfl ?_).trans he.symm
  intro i _
  simp only [Function.uncurry_apply_pair, point, edge, Prod.mk.injEq, ite_and]
  congr! 2

theorem amount_le [Fintype A] (u : ℝ) (hu : 0 ≤ u) (c : A) (t : Bool) (x : Cell h) :
    T.amounts u c x ≤ T.incident u (T.ends c t) x := by
  let f c' t' := if T.ends c' t' = T.ends c t then T.amounts u c' x else 0
  have hf c' t' : 0 ≤ f c' t' := by
    unfold f
    split_ifs
    · exact push_nonneg _ _ (fun _ => hu) _
    · exact le_rfl
  rw [incident_eq]
  change _ ≤ ∑ c', ∑ t', f c' t'
  calc
    _ = f c t := (ite_eq_left rfl).symm
    _ ≤ ∑ t', f c t' := single_le_sum (fun t' _ => hf c t') (mem_univ t)
    _ ≤ _ := single_le_sum (fun c' _ => sum_nonneg fun t' _ => hf c' t') (mem_univ c)

theorem sum_incident [Fintype A] (u : ℝ) (v : V) :
    (∑ c, ∑ t : Bool, if T.ends c t = v then ∑ x, T.amounts u c x else 0) =
    ∑ x, T.incident u v x := by
  simp_rw [incident_eq]
  rw [sum_comm (s := (univ : Finset (Cell h)))]
  apply sum_congr rfl
  intro c _
  rw [sum_comm (s := (univ : Finset (Cell h)))]
  simp only [sum_ite_irrel, sum_const_zero]

variable (base : V → ℕ) (hb : ∀ v, base v ≤ h) (π : Equiv.Perm (Cell h))

omit [Fintype U] in
include hb in
theorem contact_le (c : A) : contactDepth base T.ends c ≤ h := max_le (hb _) (hb _)

def link (i : U) : Link base T.ends :=
  prefixSite _ (T.contact_le base hb) π (T.edge i)

omit [Fintype U] in
theorem link_end (i : U) (t : Bool) :
    contactEnd base T.ends (T.link base hb π i) t = prefixSite base hb π (T.point i t) := rfl

theorem link_load [Fintype A] (u : ℝ) (z : Link base T.ends) :
    push (T.link base hb π) (fun _ => u) z =
      load (T.amounts u z.1) π (contactDepth base T.ends z.1) z.2 := by
  change push (prefixSite _ (T.contact_le base hb) π ∘ T.edge) _ _ = _
  rw [← push_comp]
  exact push_prefix _ (T.contact_le base hb) π (T.amounts u) z.1 z.2

end Demands
end Unification.OmegaNetworks.Compression.Packing
end

/-!
# A reset schedule for individual wire units

Transfer the exceptional load bound to actual demands. A contact between
good bases fits its predetermined capacity. Assign each old occurrence
to a leaf, preserving both endpoints of every such contact.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {V A U : Type} {h a k : ℕ} [Fintype V] [Fintype U]

structure Schedule (T : Demands V A U h) (E : V → Finset V) (d : V → V → ℕ)
    (a k : ℕ) (l : V → Cell h → ℝ) (u g ε : ℝ) where
  base : V → ℕ
  π : Cell h ≃ₗ[ZMod 2] Cell h
  lo : ∀ v, a ≤ base v
  hi : ∀ v, base v ≤ h - k
  mean : ∀ v, (∑ x, l v x) ≤ (2 : ℝ) ^ (base v)
  drop : ∀ v w, w ∈ E v → base w ≤ base v + 8 * d v w
  count : (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, ∑ x, l v x)
  bad : badLoad E d base (contactDepth base T.ends) (contactEnd base T.ends)
          l (T.amounts u) g π.toEquiv ≤ ε * (∑ v, ∑ x, l v x)
  sizes : ∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k
  mass : ∀ v x, T.incident u v x ≤ l v x
  block : a + k ≤ h
  width : 0 < u
  margin : 0 < g

namespace Schedule

variable {T : Demands V A U h} {E : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ} (Z : Schedule T E d a k l u g ε)

theorem depth (v : V) : Z.base v ≤ h := (Z.hi v).trans (Nat.sub_le _ _)

abbrev baseOf := prefixSite Z.base Z.depth Z.π.toEquiv
abbrev link := T.link Z.base Z.depth Z.π.toEquiv
abbrev mark := ResetSplit E d Z.base l Z.π.toEquiv
abbrev leaf := leafSite Z.mark Z.π.toEquiv
abbrev outlet := outLeaf Z.base T.ends Z.depth

def capacity (c : A) := Packing.mean (T.amounts u c) (contactDepth Z.base T.ends c) + 1 / g
def failed := BadBase E d Z.base (contactDepth Z.base T.ends) (contactEnd Z.base T.ends)
  l (T.amounts u) g Z.π.toEquiv
def good (i : U) := ∀ t : Bool, ¬Z.failed (Z.baseOf (T.point i t))

theorem capacity_pos (c : A) : 0 < Z.capacity c := by
  have hpos x : 0 ≤ T.amounts u c x := push_nonneg _ _ (fun _ => Z.width.le) _
  exact add_pos_of_nonneg_of_pos (div_nonneg (sum_nonneg fun x _ => hpos x) (by positivity))
    (one_div_pos.mpr Z.margin)

theorem routes (i : U) (hi : Z.good i) (t : Bool) :
    Z.leaf (T.point i t) = Z.outlet (Z.link i) t := by
  have hn := hi t
  have he := good_leaf E d Z.base l Z.π.toEquiv _ _ (T.amounts u) g _ _ hn
  exact leafSite_prefix _ _ _ _ _ he

theorem at_leaf (z : Site V h) : push Z.leaf (Function.uncurry l) z ≤ 2 := by
  obtain ⟨hm, hl, _⟩ := reset_leaves E d Z.base l Z.π.toEquiv (by have := Z.block; omega)
    Z.hi Z.drop (fun v x => (Z.sizes v x).2)
  exact leafSite_mass _ _ _ hm (fun v c h => (hl v c h).2.2.2.2) z

theorem at_link [Fintype A] (z : Link Z.base T.ends) :
    push Z.link (fun i => if Z.good i then u else 0) z ≤ Z.capacity z.1 := by
  by_cases hz : ∃ i, Z.link i = z ∧ Z.good i
  · obtain ⟨i, rfl, hi⟩ := hz
    refine (push_le_push _ (m := fun _ => u) (fun j => by split_ifs <;> first | rfl | exact Z.width.le) _).trans ?_
    rw [show push Z.link _ _ = _ from T.link_load Z.base Z.depth Z.π.toEquiv u (Z.link i)]
    exact le_of_not_gt fun beyond => hi false (.inr ⟨Z.link i, false, beyond, rfl⟩)
  · have he : push Z.link (fun i => if Z.good i then u else 0) z = 0 := by
      apply sum_eq_zero
      intro i _
      dsimp only
      split_ifs with h₁ h₂
      · exact (hz ⟨i, h₁, h₂⟩).elim
      · rfl
      · rfl
    exact he.trans_le (Z.capacity_pos _).le

/-- Charge each unit using an exceptional route to at least one failed endpoint. -/
theorem exceptional :
    (∑ i, if Z.good i then 0 else u) ≤ ε * (∑ v, ∑ x, l v x) := by
  let f := Z.baseOf ∘ Function.uncurry T.point
  have hv (z : Σ v, Cell (Z.base v)) : push f (fun _ => u) z ≤
      load (l z.1) Z.π.toEquiv (Z.base z.1) z.2 := by
    rw [show push f (fun _ => u) z = _ from (push_comp _ _ _ _).symm]
    refine (push_le_push _ (m := Function.uncurry l) (fun x => Z.mass x.1 x.2) _).trans_eq ?_
    exact push_prefix Z.base Z.depth Z.π.toEquiv l z.1 z.2
  calc
    _ ≤ ∑ q : U × Bool, if Z.failed (f q) then u else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro i _
      have hp t : 0 ≤ if Z.failed (f (i, t)) then u else 0 := by
        split_ifs <;> first | exact Z.width.le | rfl
      split_ifs with hi
      · exact sum_nonneg fun t _ => hp t
      · unfold good at hi
        push Not at hi
        obtain ⟨t, ht⟩ := hi
        have := single_le_sum (fun t _ => hp t) (mem_univ t)
        exact (ite_eq_left ht).symm.trans_le this
    _ ≤ badLoad E d Z.base _ _ l (T.amounts u) g Z.π.toEquiv := by
      rw [← test_push f (fun _ => u)]
      apply sum_le_sum
      intro z _
      change (if Z.failed z then _ else 0) ≤ if Z.failed z then _ else 0
      split_ifs <;> first | exact hv z | rfl
    _ ≤ _ := Z.bad

end Schedule
end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Reset routing over all groups at once

Each old contact carries named units on specified blocks. Active terminals,
layers and the mixer are chosen using all blocks. The allowable links
between terminals use only the contact means and the relative addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

namespace Schedule

variable {V A U : Type} [Fintype V] [Fintype U] {h a k : ℕ}
variable {T : Demands V A U h} {E : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ} (Z : Schedule T E d a k l u g ε)

abbrev Plugs (Y : ℕ) :=
  ∀ x, Slots (relBase a Z.base) T.ends (relHi a Z.depth) Z.capacity Y x ↪ Fin Y

abbrev Dispatch {Y : ℕ} (o : Z.Plugs Y) (w : ℕ) :=
  Delivery Z.leaf T.point Z.good Z.link Z.outlet (fun z => Z.capacity z.1)
    Y w (liftSlots a Z.lo o) (Function.uncurry l) u

theorem dispatch [Fintype A] {Y w : ℕ} (o : Z.Plugs Y) (hY : 0 < Y) (hw : 0 < w)
    (space : Y ^ 2 * w ≤ 2 ^ k) (unit : u ≤ 1 / (2 : ℝ) ^ k) : Nonempty (Z.Dispatch o w) := by
  have hy : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have space' : (Y : ℝ) ^ 2 * w ≤ (2 : ℝ) ^ k := by exact_mod_cast space
  have uy : (Y : ℝ) ≤ (2 : ℝ) ^ k := by
    apply le_trans _ space'
    nlinarith [mul_nonneg (sq_nonneg (Y : ℝ)) (sub_nonneg.mpr hw')]
  have overhead : (Y : ℝ) ^ 2 * w * u ≤ 1 := calc
    _ ≤ (2 : ℝ) ^ k * u := mul_le_mul_of_nonneg_right space' Z.width.le
    _ ≤ _ := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp unit
  apply deliver _ _ _ _ _ _ _ _ _ _ _ hY hw Z.width overhead Z.routes Z.at_leaf
  · rintro ⟨v, x⟩
    obtain ⟨hl, hh⟩ := Z.sizes v x
    exact ⟨hl, (mul_le_mul_of_nonneg_left uy hl).trans ((le_div_iff₀ (by positivity)).mp hh)⟩
  · exact fun p => Z.mass p.1 p.2
  · exact Z.at_link

end Schedule

/-- The only delay and degree assumptions on contacts are for the core.
Tether edges enter via the geometric budget, independent of their number. -/
theorem reset_schedule (Y w s : ℕ) (D ε : ℝ) (hY : 0 < Y) (hw : 0 < w)
    (hD : 0 < D) (hε : 0 < ε) (enough : 4 * (D * (2 : ℝ) ^ s) ≤ Y) :
    ∃ k, Y ^ 2 * w ≤ 2 ^ k ∧
    ∀ (V A U : Type) [Fintype V] [Fintype A] [Fintype U] (h a : ℕ), a + k ≤ h →
    ∀ (T : Demands V A U h) (E : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ) (u : ℝ),
    (∀ t, ∑ v, (if t ∈ E v then 1 / (2 : ℝ) ^ (d v t) else 0) ≤ 1 / 2) →
    (∀ c t, T.ends c (!t) ∈ E (T.ends c t) ∧ 8 * d (T.ends c t) (T.ends c (!t)) ≤ s) →
    (∀ v, (∑ c, ∑ t : Bool, if T.ends c t = v then (1 : ℝ) else 0) ≤ D) →
    (∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k) →
    0 < u → u ≤ 1 / (2 : ℝ) ^ k → (∀ v x, T.incident u v x ≤ l v x) →
    ∃ (Z : Schedule T E d a k l u (D * (2 : ℝ) ^ s) ε) (o : Z.Plugs Y),
      Nonempty (Z.Dispatch o w) := by
  obtain ⟨k, hk, hex⟩ := reset_bases (Y ^ 2 * w) s D ε hD hε
  have space : Y ^ 2 * w ≤ 2 ^ k := hk.trans Nat.lt_two_pow_self.le
  refine ⟨k, space, ?_⟩
  intro V A U _ _ _ h a ha T E d l u budget adj degree hl hu hu' inc
  have hy c x : 0 ≤ T.amounts u c x ∧ T.amounts u c x ≤ 1 / (2 : ℝ) ^ k :=
    ⟨push_nonneg _ _ (fun _ => hu.le) _,
      ((T.amount_le u hu.le c false x).trans (inc _ x)).trans (hl _ x).2⟩
  have hm v : (∑ c, ∑ t : Bool, if T.ends c t = v then ∑ x, T.amounts u c x else 0) ≤
      ∑ x, l v x := by
    rw [T.sum_incident]
    exact sum_le_sum (fun x _ => inc v x)
  obtain ⟨base, π, hb, drop, count, _, bad⟩ :=
    hex V A h a ha E d T.ends l (T.amounts u) budget adj degree hl hy hm
  let Z : Schedule T E d a k l u (D * (2 : ℝ) ^ s) ε :=
    ⟨base, π, fun v => (hb v).1, fun v => (hb v).2.1, fun v => (hb v).2.2, drop, count,
      bad, hl, inc, ha, hu, by positivity⟩
  have gap c t : contactDepth base T.ends c ≤ base (T.ends c t) + s := by
    obtain ⟨he, hs⟩ := adj c t
    have hx := (drop _ _ he).trans (Nat.add_le_add_left hs _)
    cases t <;> simp_all only [Bool.not_false, Bool.not_true, contactDepth] <;> omega
  let o : Z.Plugs Y := fun x => Classical.choice
    (relative_slots base T.ends Z.depth s D hD (fun c => ∑ x, T.amounts u c x)
      (fun c => sum_nonneg fun x _ => (hy c x).1) gap degree (fun v => (hm v).trans (hb v).2.2)
      enough a Z.lo x)
  exact ⟨Z, o, Z.dispatch o hY hw space hu'⟩

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Applying the reset to a host graph

Count each oriented core contact separately. This costs a factor of two
in the degree, absorbed by using the tighter base-depth difference.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {V U : Type} {h : ℕ}

abbrev CoreContact (C : V → Finset V) := {p : V × V // p.2 ∈ C p.1}

def unitEnds {C : V → Finset V} (c : CoreContact C) (t : Bool) :=
  if t then c.val.2 else c.val.1

def coreDemands {src dst : U → V} (ix : U → Cell h) {C : V → Finset V}
    (edge : ∀ i, dst i ∈ C (src i)) : Demands V (CoreContact C) U h :=
  ⟨unitEnds, fun i => ⟨(src i, dst i), edge i⟩, ix⟩

def resetDelay (C : V → Finset V) (Δ D : ℕ) (v z : V) :=
  4 * Nat.clog 2 (2 * if z ∈ C v then Δ else D)

def reserveCount (Δ : ℕ) := 2 * (Δ : ℝ) * (2 : ℝ) ^ (32 * Nat.clog 2 (2 * Δ))

private theorem reserve_le (Δ : ℕ) (hΔ : 0 < Δ) : reserveCount Δ ≤ coreBins Δ := by
  have : 1 ≤ Nat.clog 2 (2 * Δ) := Nat.clog_pos (by decide) (by omega)
  unfold reserveCount coreBins
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm 2 (Δ : ℝ), mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)

private theorem unitEnds_mem {C : V → Finset V} (cs : ∀ v w, w ∈ C v → v ∈ C w)
    (c : CoreContact C) (t : Bool) :
    unitEnds c (!t) ∈ C (unitEnds c t) := by
  cases t
  · exact c.2
  · exact cs _ _ c.2

private theorem degree_core [Fintype V] (C : V → Finset V)
    (cs : ∀ v w, w ∈ C v → v ∈ C w) (v : V) :
    (∑ c : CoreContact C, ∑ t : Bool, if unitEnds c t = v then (1 : ℝ) else 0) ≤
      2 * (C v).card := by
  have one (t : Bool) : (∑ c : CoreContact C, if unitEnds c t = v then (1 : ℝ) else 0) ≤
      (C v).card := by
    let f (c : {c : CoreContact C // unitEnds c t = v}) : C v :=
      ⟨unitEnds c.val (!t), by simpa only [c.2] using unitEnds_mem cs c.val t⟩
    have inj : Function.Injective f := by
      intro c d he
      have h₁ : unitEnds c.val (!t) = unitEnds d.val (!t) := congrArg Subtype.val he
      have h₂ := c.2.trans d.2.symm
      refine Subtype.ext (Subtype.ext ?_)
      cases t
      · exact Prod.ext h₂ h₁
      · exact Prod.ext h₁ h₂
    rw [sum_boole, ← Fintype.card_subtype, Nat.cast_le, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective f inj
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) (fun t _ => one t)

theorem core_schedule (Y w Δ : ℕ) (ε : ℝ) (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (hε : 0 < ε) (enough : 4 * coreBins Δ ≤ Y) :
    ∃ k, Y ^ 2 * w ≤ 2 ^ k ∧
    ∀ (V U : Type) [Fintype V] [Fintype U] (h a D : ℕ), a + k ≤ h → Δ ≤ D →
    ∀ (N C : V → Finset V) (src dst : U → V) (ix : U → Cell h) (edge : ∀ i, dst i ∈ C (src i)),
    (∀ v z, z ∈ N v → v ∈ N z) → (∀ v z, z ∈ C v → v ∈ C z) →
    (∀ v, C v ⊆ N v) → (∀ v, (N v).card ≤ D) → (∀ v, (C v).card ≤ Δ) →
    ∀ (l : V → Cell h → ℝ) (u : ℝ), (∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k) →
    0 < u → u ≤ 1 / (2 : ℝ) ^ k → (∀ v x, (coreDemands ix edge).incident u v x ≤ l v x) →
    ∃ (Z : Schedule (coreDemands ix edge) N (resetDelay C Δ D) a k l u (reserveCount Δ) ε)
      (o : Z.Plugs Y), Nonempty (Z.Dispatch o w) := by
  have en : 4 * reserveCount Δ ≤ (Y : ℝ) :=
    (mul_le_mul_of_nonneg_left (reserve_le Δ hΔ) (by norm_num)).trans (by exact_mod_cast enough)
  obtain ⟨k, hk, exe⟩ := reset_schedule Y w (32 * Nat.clog 2 (2 * Δ)) (2 * Δ) ε
    hY hw (by positivity) hε en
  refine ⟨k, hk, ?_⟩
  intro V U _ _ h a D ha hD N C src dst ix edge ns cs sub ndeg cdeg l u hl hu hu' inc
  refine exe V _ U h a ha (coreDemands ix edge) N (resetDelay C Δ D) l u
    (edge_weight_sum N C Δ D 4 hΔ (hΔ.trans_le hD) ns cs ndeg cdeg (by decide)) ?_ ?_ hl hu hu' inc
  · intro c t
    have hm := unitEnds_mem cs c t
    exact ⟨sub _ hm, by simp only [resetDelay, coreDemands, hm, ite_true]; omega⟩
  · exact fun v => (degree_core C cs v).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cdeg v)) (by norm_num))

/-- Every schedule with the stated margin respects relative reservations,
including the schedule elected by the integer controller. -/
theorem Schedule.reserve {V U : Type} [Fintype V] [Fintype U] {h a k Δ D Y : ℕ}
    {N C : V → Finset V} {src dst : U → V} {ix : U → Cell h}
    {edge : ∀ i, dst i ∈ C (src i)} {l : V → Cell h → ℝ} {u g ε : ℝ}
    (Z : Schedule (coreDemands ix edge) N (resetDelay C Δ D) a k l u g ε)
    (cs : ∀ v z, z ∈ C v → v ∈ C z) (sub : ∀ v, C v ⊆ N v)
    (hΔ : 0 < Δ) (deg : ∀ v, (C v).card ≤ Δ) (enough : 4 * coreBins Δ ≤ Y)
    (margin : g = reserveCount Δ) (x : Site V (h - a)) :
    Nonempty (Slots (relBase a Z.base) unitEnds (relHi a Z.depth) Z.capacity Y x ↪ Fin Y) := by
  subst g
  let s := 32 * Nat.clog 2 (2 * Δ)
  let T := coreDemands ix edge
  have gap c t : contactDepth Z.base T.ends c ≤ Z.base (T.ends c t) + s := by
    have he := unitEnds_mem cs c t
    have hx := Z.drop _ _ (sub _ he)
    simp only [resetDelay, he, ite_true] at hx
    cases t <;> simp only [Bool.not_false, Bool.not_true, contactDepth, T, coreDemands, s] at * <;> omega
  have mass v : (∑ c, ∑ t : Bool, if T.ends c t = v then ∑ x, T.amounts u c x else 0) ≤
      (2 : ℝ) ^ (Z.base v) := by
    rw [T.sum_incident]
    exact (sum_le_sum (fun x _ => Z.mass v x)).trans (Z.mean v)
  have en : 4 * reserveCount Δ ≤ (Y : ℝ) :=
    (mul_le_mul_of_nonneg_left (reserve_le Δ hΔ) (by norm_num)).trans (by exact_mod_cast enough)
  exact relative_slots Z.base T.ends Z.depth s (2 * Δ) (by positivity) (fun c => ∑ x, T.amounts u c x)
    (fun c => sum_nonneg fun x _ => push_nonneg _ _ (fun _ => Z.width.le) _)
    gap (fun v => (degree_core C cs v).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (deg v)) (by norm_num))) mass en a Z.lo x

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Geometry of reset terminals

An absolute leaf address splits into a group index and a site in the
common host. Contacts within a group respect the corresponding host
adjacencies, using the smaller bound on core contacts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {V : Type} {h : ℕ}

def Site.group (a : ℕ) (p : Site V h) : Cell a :=
  if ha : a ≤ p.depth then ancestor ha p.2.2 else 0

theorem Site.group_drop {a : ℕ} {p q : Site V h} (hp : a ≤ p.depth) (hq : a ≤ q.depth)
    (e : p.group a = q.group a) (d : p.drop a = q.drop a) : p = q := by
  exact Site.drop_injective a hp hq (by simpa [Site.group, hp, hq] using e) d

variable [Fintype V] {A U : Type} [Fintype U] {a k : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}

namespace Schedule
variable (Z : Schedule T N d a k l u g ε)

theorem leaf_depth (p : V × Cell h) : a ≤ (Z.leaf p).depth := by
  obtain ⟨mem, bound, _⟩ := reset_leaves N d Z.base l Z.π.toEquiv
    (by have := Z.block; omega) Z.hi Z.drop (fun v x => (Z.sizes v x).2)
  exact (Z.lo p.1).trans (bound _ _ (mem p.1 p.2)).1

def group (x : Cell h) : Cell a := ancestor (by have := Z.block; omega) (Z.π x)

theorem leaf_group (p : V × Cell h) : (Z.leaf p).group a = Z.group p.2 := by
  rw [Site.group, dite_eq_left (Z.leaf_depth p)]
  rfl

theorem group_end (e : U) (t : Bool) :
    (Z.leaf (T.point e t)).group a = Z.group (T.ix e) := Z.leaf_group _

theorem leaf_gap {v z : V} (hz : z ∈ N v) (x : Cell h) :
    (Z.leaf (z, x)).depth ≤ (Z.leaf (v, x)).depth + 16 * d v z := by
  obtain ⟨_, _, gap⟩ := reset_leaves N d Z.base l Z.π.toEquiv
    (by have := Z.block; omega) Z.hi Z.drop (fun v x => (Z.sizes v x).2)
  exact gap v z hz (Z.π x)

theorem leaf_near {C : V → Finset V} {Δ D : ℕ}
    (Z : Schedule T N (resetDelay C Δ D) a k l u g ε)
    {P : V → Finset V} {L : ℕ} (sym : ∀ v z, z ∈ P v → v ∈ P z)
    (sub : ∀ v, P v ⊆ N v) (bound : ∀ v z, z ∈ P v → (if z ∈ C v then Δ else D) ≤ L)
    {v z : V} (hz : z ∈ P v) (x : Cell h) :
    (Z.leaf (z, x)).drop a ∈ near P L ((Z.leaf (v, x)).drop a) := by
  apply drop_near
  have gap v z (he : z ∈ P v) :
      (Z.leaf (z, x)).depth ≤ (Z.leaf (v, x)).depth + 64 * Nat.clog 2 (2 * L) := by
    have hm := Z.leaf_gap (sub v he) x
    have hs := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 (bound v z he))
    refine hm.trans (Nat.add_le_add_left ?_ _)
    unfold resetDelay
    omega
  exact (mem_near _ _ _ _).mpr (.inr ⟨hz, ⟨_, leafSite_contains _ _ _, leafSite_contains _ _ _⟩,
    gap z v (sym _ _ hz), gap v z hz⟩)

end Schedule

/-- All terminals of possible neighboring leaves are eligible. -/
def terminalNear (P : V → Finset V) (L Y : ℕ) (x : Site V h × Fin Y) :=
  near P L x.1 ×ˢ (univ : Finset (Fin Y))

theorem terminal_symm {P : V → Finset V} (sym : ∀ v z, z ∈ P v → v ∈ P z)
    (L Y : ℕ) (x y : Site V h × Fin Y) (hy : y ∈ terminalNear P L Y x) :
    x ∈ terminalNear P L Y y :=
  mem_product.mpr ⟨near_symm sym _ _ _ (mem_product.mp hy).1, mem_univ _⟩

def terminalWidth (L Y : ℕ) := (4 * L) ^ 300 * Y

theorem terminal_card (P : V → Finset V) (L Y : ℕ) (hL : 0 < L) (deg : ∀ v, (P v).card ≤ L)
    (x : Site V h × Fin Y) : (terminalNear P L Y x).card ≤ terminalWidth L Y := by
  rw [terminalNear, card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (near_card _ _ hL deg _)

end Unification.OmegaNetworks.Compression.Packing
end

section
/-!
# Balanced binary trees gathering a fixed set of ports

Heap position zero is unused. The root has room for an outside
connection and each leaf can connect to a port.
-/

namespace Unification.OmegaNetworks.Compression.Packing.Tree
open Finset

abbrev Node (w : ℕ) := Fin (2 ^ (Nat.clog 2 w + 1))

variable {w : ℕ}

def root (w : ℕ) : Node w := ⟨1, by
  have := Nat.one_le_pow (Nat.clog 2 w) 2 (by decide)
  rw [Nat.pow_succ]; omega⟩

def tip (j : Fin w) : Node w := ⟨2 ^ Nat.clog 2 w + j.val, by
  have := Nat.le_pow_clog (by decide : 1 < 2) w
  rw [Nat.pow_succ]; omega⟩

theorem tip_injective : Function.Injective (tip (w := w)) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem size (hw : 0 < w) : Fintype.card (Node w) ≤ 4 * w := by
  rw [Fintype.card_fin]
  by_cases he : w = 1
  · subst w; decide
  have h := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < w)
  rw [Nat.pred_eq_sub_one] at h
  have hp := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < w)
  rw [show Nat.clog 2 w + 1 = (Nat.clog 2 w - 1) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
  omega

def climb (j : Fin w) (k : ℕ) : Node w :=
  ⟨(tip j).val / 2 ^ k, (Nat.div_le_self _ _).trans_lt (tip j).isLt⟩

@[simp] theorem climb_zero (j : Fin w) : climb j 0 = tip j := by ext; simp [climb]

@[simp] theorem climb_top (j : Fin w) : climb j (Nat.clog 2 w) = root w := by
  apply Fin.ext
  have h := Nat.le_pow_clog (by decide : 1 < 2) w
  unfold climb tip root
  simp only
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem climb_step (j : Fin w) (k : ℕ) :
    (climb j (k + 1)).val = (climb j k).val / 2 := by
  simp only [climb, Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem below (j : Fin w) {k : ℕ} (hk : k < Nat.clog 2 w) : 1 < (climb j k).val := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hk)
  rw [Nat.pow_succ] at h
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
  simp only [tip]
  omega

theorem climb_injective (j : Fin w) :
    Function.Injective (fun k : Fin (Nat.clog 2 w + 1) => climb j k.val) := by
  apply StrictAnti.injective
  intro a b hab
  have hh := below j (by omega : a.val < Nat.clog 2 w)
  change (climb j b.val).val < (climb j a.val).val
  refine lt_of_le_of_lt (b := (climb j (a.val + 1)).val) ?_ ?_
  · exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_pos (by decide))
  · rw [climb_step]; omega

def adj (p : Node w) : Finset (Node w) := univ.filter fun q =>
  (1 < p.val ∧ q.val = p.val / 2) ∨ (1 < q.val ∧ p.val = q.val / 2)

theorem adj_symm {p q : Node w} (hq : q ∈ adj p) : p ∈ adj q := by
  simpa only [adj, mem_filter, mem_univ, true_and, or_comm] using hq

theorem climb_adj (j : Fin w) {k : ℕ} (hk : k < Nat.clog 2 w) :
    climb j (k + 1) ∈ adj (climb j k) := by
  exact mem_filter.mpr ⟨mem_univ _, .inl ⟨below j hk, climb_step j k⟩⟩

theorem degree (p : Node w) :
    (adj p).card + (if p = root w then 1 else 0) +
      (if 2 ^ Nat.clog 2 w ≤ p.val then 1 else 0) ≤ 3 := by
  let parents : Finset ℕ := if p = root w then ∅ else {p.val / 2}
  let children : Finset ℕ := if 2 ^ Nat.clog 2 w ≤ p.val then ∅ else {2 * p.val, 2 * p.val + 1}
  have sub : (adj p).image Fin.val ⊆ parents ∪ children := by
    rintro _ h
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    rcases (mem_filter.mp hq).2 with ⟨hp, he⟩ | ⟨_, he⟩
    · have hn : p ≠ root w := by intro e; simp [e, root] at hp
      exact mem_union_left _ (by simp [parents, hn, he])
    · have hb : q.val < 2 ^ Nat.clog 2 w * 2 := q.isLt
      have hn : ¬2 ^ Nat.clog 2 w ≤ p.val := by omega
      apply mem_union_right
      simp only [children, ite_eq_right hn, mem_insert, mem_singleton]
      omega
  have hc := (card_le_card sub).trans (card_union_le parents children)
  rw [card_image_of_injective _ Fin.val_injective] at hc
  unfold parents children at hc
  have hb : ({2 * p.val, 2 * p.val + 1} : Finset ℕ).card ≤ 2 := card_le_two
  split_ifs at hc ⊢ <;> simp only [card_empty, card_singleton] at hc <;> omega

end Unification.OmegaNetworks.Compression.Packing.Tree
end

/-! # A fixed contact tree at each terminal -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Detour
open Finset
open scoped Classical

abbrev Hub (X : Type) (w : ℕ) := X ⊕ (X × Tree.Node w)

structure Switch (X : Type) (w : ℕ) where
  near : X → Finset X
  sym : ∀ x y, y ∈ near x → x ∈ near y
  pin : ∀ x, ↥(near x) ↪ Fin w

variable {X : Type} {w : ℕ}

def owner : Hub X w → X := Sum.elim id Prod.fst

def switch (N : X → Finset X) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (deg : ∀ x, (N x).card ≤ w) : Switch X w where
  near := N
  sym := sym
  pin x := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using deg x))

namespace Switch
variable [Fintype X] (sw : Switch X w)

private def links (x : X) (p : Tree.Node w) : Finset (X × Tree.Node w) :=
  univ.filter fun q => ∃ h : q.1 ∈ sw.near x,
    Tree.tip (sw.pin x ⟨q.1, h⟩) = p ∧ Tree.tip (sw.pin q.1 ⟨x, sw.sym _ _ h⟩) = q.2

private theorem links_card (x : X) (p : Tree.Node w) :
    (sw.links x p).card ≤ if 2 ^ Nat.clog 2 w ≤ p.val then 1 else 0 := by
  split_ifs with h
  · apply card_le_one.mpr
    rintro ⟨y, q⟩ hy ⟨z, r⟩ hz
    obtain ⟨_, h₁, h₂⟩ := (mem_filter.mp hy).2
    obtain ⟨_, h₃, h₄⟩ := (mem_filter.mp hz).2
    have he : y = z := congrArg Subtype.val ((sw.pin x).injective
      (Tree.tip_injective (h₁.trans h₃.symm)))
    subst z
    exact Prod.ext rfl (h₂.symm.trans h₄)
  · apply Nat.le_of_eq
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨_, he, _⟩ := (mem_filter.mp hq).2
    apply h
    rw [← he]
    exact Nat.le_add_right _ _

def adj : Hub X w → Finset (Hub X w)
  | .inl x => {.inr (x, Tree.root w)}
  | .inr (x, p) =>
    ((Tree.adj p).image (fun q => .inr (x, q)) ∪ if p = Tree.root w then {.inl x} else ∅) ∪
      (sw.links x p).image Sum.inr

@[simp] theorem adj_outer (x : X) : sw.adj (.inl x) = {.inr (x, Tree.root w)} := rfl

theorem adj_inner (x : X) {p q : Tree.Node w} (h : q ∈ Tree.adj p) :
    Sum.inr (x, q) ∈ sw.adj (.inr (x, p)) :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h))

theorem adj_bridge (x y : X) (h : y ∈ sw.near x) :
    Sum.inr (y, Tree.tip (sw.pin y ⟨x, sw.sym _ _ h⟩)) ∈
      sw.adj (.inr (x, Tree.tip (sw.pin x ⟨y, h⟩))) :=
  mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h, rfl, rfl⟩))

theorem adj_symm (p q : Hub X w) (hq : q ∈ sw.adj p) : p ∈ sw.adj q := by
  rcases p with x | ⟨x, p⟩
  · have := mem_singleton.mp hq
    subst q
    simp [adj]
  rcases mem_union.mp hq with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
      exact sw.adj_inner x (Tree.adj_symm hr)
    · split_ifs at h with hp
      · rw [mem_singleton.mp h, hp]
        exact mem_singleton_self _
      · simp at h
  · obtain ⟨⟨y, r⟩, hy, rfl⟩ := mem_image.mp h
    obtain ⟨he, hp, hr⟩ := (mem_filter.mp hy).2
    change Tree.tip _ = r at hr
    rw [← hp, ← hr]
    exact sw.adj_bridge y x (sw.sym _ _ he)

theorem adj_degree (p : Hub X w) : (sw.adj p).card ≤ 3 := by
  rcases p with x | ⟨x, p⟩
  · simp
  refine le_trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le))
    (le_trans ?_ (Tree.degree p))
  refine Nat.add_le_add (Nat.add_le_add card_image_le ?_) (sw.links_card _ _)
  split_ifs <;> simp

end Switch
end Unification.OmegaNetworks.Compression.Packing.Detour
end

/-!
# Bounded-degree host for tether restoration

Give each parked frozen member a private splitting tree. Its leaves
are outlets. The outlets and the old core use a common contact switch.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Tether
open Finset
open scoped Classical

abbrev End (V : Type) (r s : ℕ) := V ⊕ ((V × Fin r) × Tree.Node s)
abbrev Host (V : Type) (r s w : ℕ) := Detour.Hub (End V r s) w

variable {V : Type} {r s w : ℕ}

def core (v : V) : Host V r s w := .inl (.inl v)
def member (x : V × Fin r) : Host V r s w := .inl (.inr (x, Tree.root s))

def near (N : V → Finset V) (r s : ℕ) : End V r s → Finset (End V r s)
  | .inl v => ((N v ×ˢ univ) ×ˢ univ).image Sum.inr
  | .inr p => (N p.1.1).image Sum.inl

theorem near_symm (N : V → Finset V) (hn : ∀ v u, u ∈ N v → v ∈ N u)
    (v u : End V r s) (h : u ∈ near N r s v) : v ∈ near N r s u := by
  rcases v with v | ⟨⟨v, i⟩, j⟩ <;> rcases u with u | ⟨⟨u, k⟩, l⟩ <;>
    simp [near] at h ⊢ <;> exact hn _ _ h

def width (D r s : ℕ) := D * (r + 1) * 2 ^ (Nat.clog 2 s + 1)

theorem near_card (N : V → Finset V) (D : ℕ) (hd : ∀ v, (N v).card ≤ D) (v : End V r s) :
    (near N r s v).card ≤ width D r s := by
  cases v with
  | inl v =>
    refine card_image_le.trans ?_
    simp only [card_product, card_univ, Fintype.card_fin, width]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hd v) (Nat.le_succ r))
  | inr v =>
    refine card_image_le.trans ((hd v.1.1).trans ?_)
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

private def branches (C : V → Finset V) : End V r s → Finset (End V r s)
  | .inl v => (C v).image Sum.inl
  | .inr (x, p) => (Tree.adj p).image fun q => .inr (x, q)

private theorem branches_symm (C : V → Finset V) (hs : ∀ v u, u ∈ C v → v ∈ C u)
    (v u : End V r s) (he : u ∈ branches C v) : v ∈ branches C u := by
  rcases v with v | ⟨x, p⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (hs _ _ hu)
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (Tree.adj_symm hq)

variable [Fintype V] (sw : Detour.Switch (End V r s) w) (C : V → Finset V)

def adj (z : Host V r s w) : Finset (Host V r s w) :=
  sw.adj z ∪ match z with
    | .inl x => (branches C x).image Sum.inl
    | .inr _ => ∅

theorem adj_symm (hs : ∀ v u, u ∈ C v → v ∈ C u) (z z' : Host V r s w)
    (h : z' ∈ adj sw C z) : z ∈ adj sw C z' := by
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (sw.adj_symm _ _ h)
  cases z with
  | inr _ => simp at h
  | inl x =>
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image_of_mem _ (branches_symm C hs _ _ hy))

theorem adj_degree (hC : ∀ v, (C v).card ≤ 3) (z : Host V r s w) :
    (adj sw C z).card ≤ 4 := by
  cases z with
  | inr v =>
    simpa only [adj, union_empty] using (sw.adj_degree (.inr v)).trans (by decide : 3 ≤ 4)
  | inl x =>
    have h : (branches C x).card ≤ 3 := by
      rcases x with v | ⟨u, p⟩
      · exact card_image_le.trans (hC v)
      · have := Tree.degree p
        exact card_image_le.trans (by omega)
    exact (card_union_le _ _).trans (Nat.add_le_add (by simp) (card_image_le.trans h))

theorem core_adj {v u : V} (hu : u ∈ C v) : core u ∈ adj sw C (core v) :=
  mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ hu))

theorem branch_adj (x : V × Fin r) {p q : Tree.Node s} (hq : q ∈ Tree.adj p) :
    Sum.inl (.inr (x, q)) ∈ adj sw C (.inl (.inr (x, p))) :=
  mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ hq))

theorem size : Fintype.card (Host V r s w) =
    Fintype.card V * (1 + r * 2 ^ (Nat.clog 2 s + 1)) * (1 + 2 ^ (Nat.clog 2 w + 1)) := by
  simp only [Host, Detour.Hub, End, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_add, Nat.mul_one, Nat.mul_assoc]

end Unification.OmegaNetworks.Compression.Packing.Tether
end

/-! # One programmable trivalent permutation network -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

/-- Exterior positions and the two ends of every internal edge. -/
abbrev RotorEnd (Y w : ℕ) (E : Type) := (Bool × Fin Y × Fin w) ⊕ E ⊕ E

/-- The graph and port locations are independent of the permutation. -/
structure Rotor (F : Type) [Field F] (Y w : ℕ) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  pos : RotorEnd Y w E → V
  degree : ∀ v, Fintype.card {q // pos q = v} ≤ 3
  packet : ∀ σ : Equiv.Perm (Fin Y), Spectral.Packet F
    (fun p : Fin Y × Fin w => (pos (.inl (false, p)), pos (.inl (true, σ p.1, p.2))))
    (fun _ : Unit => fun e : E => (pos (.inr (.inl e)), pos (.inr (.inr e))))

attribute [instance] Rotor.fv Rotor.fe

namespace Rotor
variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w)

def port (side : Bool) (i : Fin Y) (j : Fin w) : R.V := R.pos (.inl (side, i, j))

def edge (e : R.E) : R.V × R.V := (R.pos (.inr (.inl e)), R.pos (.inr (.inr e)))

/-- Fix the tags of a single permutation verifier, without adding vertices. -/
theorem of_tag {k m : ℕ}
    (h : Net F (Tagged.inputs k (word w)) .unit (Tagged.tag F k (word w)) m) :
    ∃ R : Rotor F (2 ^ k) w, Fintype.card R.V = m ∧ 2 * Fintype.card R.E ≤ 3 * m := by
  obtain ⟨G, eval, tri, size⟩ := h.compressionDiagram
  obtain ⟨p, prog⟩ := tag_program F k w
  let embed : RotorEnd (2 ^ k) w G.E → G.End
    | .inl q => .inl (.inl (p q))
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr e) => .inr (.inr e)
  have inj : Function.Injective embed := by
    rintro (q | e | e) (z | f | f) he <;> simp [embed] at he ⊢ <;> exact he
  let pos := G.station ∘ embed
  have degree (v : G.V) : Fintype.card {q // pos q = v} ≤ 3 := by
    let f : {q // pos q = v} → {e // G.station e = v} := fun q => ⟨embed q.val, q.property⟩
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (inj (congrArg Subtype.val he))
    exact (Fintype.card_le_of_injective f hi).trans ((G.degree v).le.trans (tri v))
  have packet (σ : Equiv.Perm (Fin (2 ^ k))) : Spectral.Packet F
      (fun t : Fin (2 ^ k) × Fin w => (pos (.inl (false, t)), pos (.inl (true, σ t.1, t.2))))
      (fun _ : Unit => fun e : G.E => (pos (.inr (.inl e)), pos (.inr (.inr e)))) := by
    obtain ⟨cfg, local_cfg, exact_cfg⟩ := prog σ
    refine ⟨fun _ v x y z => G.vertex (cfg x y) () z v, ?_, ?_⟩
    · intro _ v x y z x' y' z' hx hy hz
      apply G.local_weight
      · rintro (i | e) hi
        · exact local_cfg x y x' y' i (fun t ht => hx t (by simpa [pos, embed, ht, Diagram.station] using hi))
            (fun t ht => hy t (by simpa [pos, embed, ht, Diagram.station] using hi))
        · exact hz e (.inl hi)
      · rintro (i | e) hi
        · exact i.elim
        · exact hz e (.inr hi)
    · intro x y
      rw [Fintype.sum_unique]
      change _ = G.eval (cfg x y) ()
      rw [eval, exact_cfg]
  refine ⟨⟨G.V, G.E, pos, degree, packet⟩, size, ?_⟩
  have := G.cost_trivalent tri
  rw [G.cost_eq, size] at this
  change 2 * Fintype.card G.E ≤ 3 * m
  omega

end Rotor
end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Deploying simultaneous permutation layers

All copies use the same hardware. Each active port has
its own wire along the paths joining the terminals to the programmed
network. Both ends of unused port are pinned.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Rotor
open Spectral
open scoped Classical

variable {F : Type} [Field F] {Y w n : ℕ} (R : Rotor F Y w)

abbrev Hardware := R.V ⊕ (Bool × Fin Y × Tree.Node w)

def root (t : Bool) (i : Fin Y) : R.Hardware := .inr (t, i, Tree.root w)

/-- Walk from a network port to its gathering-tree root. -/
def walk (t : Bool) (i : Fin Y) (j : Fin w) : ℕ → R.Hardware
  | 0 => .inl (R.port t i j)
  | k + 1 => .inr (t, i, Tree.climb j k)

@[simp] theorem walk_top (t : Bool) (i : Fin Y) (j : Fin w) :
    R.walk t i j (Nat.clog 2 w + 1) = R.root t i := by simp [walk, root]

variable {A : Type} [Fintype A]

abbrev PathEdge (w : ℕ) (A : Type) := Fin (Nat.clog 2 w + 1) × A
abbrev LayerEdge (n : ℕ) := Σ _ : Fin n, R.E
abbrev Supply (A : Type) (n : ℕ) := PathEdge w A ⊕ R.LayerEdge n ⊕ PathEdge w A

def pathEdge (t : Bool) (p : A → Fin Y) (lane : A → Fin n × Fin w)
    (e : PathEdge w A) : R.Hardware × R.Hardware :=
  let f := R.walk t (p e.2) (lane e.2).2
  (f e.1.val, f (e.1.val + 1))

def layerEdge (e : R.LayerEdge n) : R.Hardware × R.Hardware :=
  (.inl (R.edge e.2).1, .inl (R.edge e.2).2)

def supply (p q : A → Fin Y) (lane : A → Fin n × Fin w) :
    R.Supply A n → R.Hardware × R.Hardware :=
  Sum.elim (R.pathEdge false p lane) (Sum.elim R.layerEdge (R.pathEdge true q lane))

def layerRule (p q : A → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
    (lane : A → Fin n × Fin w)
    (inj : Function.Injective (fun a => (p a, lane a)))
    (route : ∀ a, σ (lane a).1 (p a) = q a) :
    Packet.Rule F (fun a : A =>
      (R.walk false (p a) (lane a).2 0, R.walk true (q a) (lane a).2 0))
      (fun _ : Unit => R.layerEdge (n := n)) := by
  let embed (a : A) : Σ _ : Fin n, Fin Y × Fin w :=
    ⟨(lane a).1, p a, (lane a).2⟩
  have he : Function.Injective embed := by
    intro a b hab
    simp only [embed, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at hab
    exact inj (Prod.ext hab.2.1 (Prod.ext hab.1 hab.2.2))
  let h := Packet.Rule.parallel_one (fun t : Fin n => (R.packet (σ t)).rule)
  have h' := (h.select ⟨embed, he⟩).place (fun t => (Sum.inl t.2 : R.Hardware))
  refine h'.congr ?_ rfl
  funext i
  simp only [Packet.parallelDemand, Function.Embedding.coeFn_mk, embed, route, walk, port]

def treeRule (p : A → Fin Y) (lane : A → Fin n × Fin w) (t : Bool) :
    Packet.Rule F (fun a : A => (R.walk t (p a) (lane a).2 0, R.root t (p a)))
      (fun _ : Unit => R.pathEdge t p lane) := by
  let hp := Packet.Rule.path F (fun k (a : A) => R.walk t (p a) (lane a).2 k)
    (Nat.clog 2 w + 1)
  exact hp.congr (by simp only [walk_top]) rfl

/-- Each named unit is carried from its input terminal to its assigned
output terminal by an exact one-term packet. -/
def deployRule (p q : A → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
    (lane : A → Fin n × Fin w)
    (inj : Function.Injective (fun a => (p a, lane a)))
    (route : ∀ a, σ (lane a).1 (p a) = q a) :
    Packet.Rule F (fun a : A => (R.root false (p a), R.root true (q a)))
      (fun _ : Unit => R.supply p q lane) :=
  (R.treeRule p lane false).reverse.series
    ((R.layerRule p q σ lane inj route).series (R.treeRule q lane true))

end Unification.OmegaNetworks.Compression.Packing.Rotor
end

/-!
# Common support of a rotor and its gathering trees

The support leaves one free connection at every root. It does not
depend on the demand, layer count, port assignment or permutation.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Rotor
open Finset
open scoped Classical

variable {F : Type} [Field F] {Y w n : ℕ} (R : Rotor F Y w)

private def opposite : RotorEnd Y w R.E → R.Hardware
  | .inl (t, i, j) => .inr (t, i, Tree.tip j)
  | .inr (.inl e) => .inl (R.edge e).2
  | .inr (.inr e) => .inl (R.edge e).1

def support : R.Hardware → Finset R.Hardware
  | .inl v => (univ.filter fun e => R.pos e = v).image R.opposite
  | .inr (t, i, p) =>
    ((Tree.adj p).image fun q => Sum.inr (t, i, q)) ∪
    ((univ.filter fun j => Tree.tip j = p).image fun j => Sum.inl (R.port t i j))

private theorem neighbor (e : RotorEnd Y w R.E) : R.opposite e ∈ R.support (.inl (R.pos e)) :=
  mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

theorem support_symm {v u : R.Hardware} (hu : u ∈ R.support v) : v ∈ R.support u := by
  rcases v with v | ⟨t, i, p⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hu
    have h := (mem_filter.mp he).2
    subst v
    rcases e with ⟨t, i, j⟩ | e | e
    · exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
    · exact R.neighbor (.inr (.inr e))
    · exact R.neighbor (.inr (.inl e))
  · rcases mem_union.mp hu with h | h
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨p, Tree.adj_symm hq, rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      rw [← (mem_filter.mp hj).2]
      exact R.neighbor (.inl (t, i, j))

theorem support_degree (v : R.Hardware) :
    (R.support v).card + (if ∃ t i, v = R.root t i then 1 else 0) ≤ 3 := by
  rcases v with v | ⟨t, i, p⟩
  · have hn : ¬∃ t i, Sum.inl v = R.root t i := by simp [root]
    rw [ite_eq_right hn, add_zero]
    exact card_image_le.trans ((Fintype.card_subtype _).ge.trans (R.degree v))
  · have ht : (univ.filter fun j => Tree.tip j = p).card ≤
        if 2 ^ Nat.clog 2 w ≤ p.val then 1 else 0 := by
      split_ifs with h
      · exact card_le_one.mpr fun a ha b hb =>
          Tree.tip_injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      · have h' (j : Fin w) : Tree.tip j ≠ p := by
          intro e
          rw [← e] at h
          exact h (Nat.le_add_right _ _)
        simp [h']
    have hr : (∃ b j, Sum.inr (t, i, p) = R.root b j) ↔ p = Tree.root w := by simp [root]
    have hc : (R.support (.inr (t, i, p))).card ≤
        (Tree.adj p).card + (univ.filter fun j => Tree.tip j = p).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    simp only [hr]
    have := Tree.degree p
    omega

theorem size (hw : 0 < w) : Fintype.card R.Hardware ≤ Fintype.card R.V + 8 * Y * w := by
  simp only [Hardware, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have h := Tree.size hw
  rw [Fintype.card_fin] at h
  have := Nat.mul_le_mul_left (2 * Y) h
  nlinarith

variable {A : Type} (p q : A → Fin Y) (lane : A → Fin n × Fin w)

private theorem path_mem (t : Bool) (e : PathEdge w A) :
    (R.pathEdge t p lane e).2 ∈ R.support (R.pathEdge t p lane e).1 := by
  obtain ⟨⟨k, hk⟩, a⟩ := e
  cases k with
  | zero =>
    simpa [pathEdge, walk, port, opposite] using R.neighbor (.inl (t, p a, (lane a).2))
  | succ k =>
    exact mem_union_left _ (mem_image.mpr ⟨_, Tree.climb_adj (lane a).2 (by omega), rfl⟩)

theorem supply_mem (e : R.Supply A n) :
    (R.supply p q lane e).2 ∈ R.support (R.supply p q lane e).1 := by
  rcases e with e | e | e
  · exact R.path_mem p lane false e
  · exact R.neighbor (.inr (.inl e.2))
  · exact R.path_mem q lane true e

theorem supply_card [Fintype A] :
    Fintype.card (R.Supply A n) =
      n * Fintype.card R.E + 2 * (Nat.clog 2 w + 1) * Fintype.card A := by
  simp [Supply, LayerEdge, PathEdge, Fintype.card_sigma]
  ring

end Unification.OmegaNetworks.Compression.Packing.Rotor
end

/-! # Realizing the good contacts by permutation networks and direct links -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Delivery
open Spectral
open scoped Classical

variable {P U X W F : Type} [Fintype P] [Field F]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

def source (q : {i // good i}) (t : Bool) : X × R.Hardware :=
  (leaf (point q.val t), R.root false (d.terminal (point q.val t)))

def target (q : {i // good i}) (t : Bool) : X × R.Hardware :=
  ((d.plug q t).1, R.root true (d.plug q t).2)

def inputAt (x : X) (e : GoodEnd leaf point good x) := d.terminal (point e.val.1.val e.val.2)

def outputAt (x : X) (e : GoodEnd leaf point good x) :=
  out x (portOf leaf point good edge outLeaf cap Y d.agree d.slot e)

abbrev LocalWires (x : X) := R.Supply (GoodEnd leaf point good x) (d.layers x)
abbrev Wires := (Σ x, d.LocalWires R x) ⊕ {q // good q}

def inside (e : Σ x, d.LocalWires R x) : (X × R.Hardware) × (X × R.Hardware) :=
  let z := R.supply (d.inputAt e.1) (d.outputAt e.1) (d.lane e.1) e.2
  ((e.1, z.1), (e.1, z.2))

def supply : d.Wires R → (X × R.Hardware) × (X × R.Hardware) :=
  Sum.elim (d.inside R) (fun q => (d.target R q false, d.target R q true))

/-- All hardware and direct links for a group stay in that group. -/
theorem same_group {I : Type} (g : X → I)
    (h : ∀ q, good q → g (leaf (point q false)) = g (leaf (point q true)))
    (e : d.Wires R) : g (d.supply R e).1.1 = g (d.supply R e).2.1 := by
  cases e with
  | inl _ => rfl
  | inr q => exact h q.val q.property

variable [Fintype X] [Fintype U]

/-- The direct wire joins matching reserved outputs. Its internal bit
is summed exactly once, leaving equality on the two input terminals. -/
def deployRule :
    Packet.Rule F (fun q => (d.source R q false, d.source R q true))
      (fun _ : Unit => d.supply R) := by
  have each (x : X) :=
    R.deployRule (d.inputAt x) (d.outputAt x) (d.config x) (d.lane x) (d.input x) (d.routes x)
  let e : {q // good q} × Bool ≃ Σ x, GoodEnd leaf point good x :=
    (Equiv.sigmaFiberEquiv (fun q : {i // good i} × Bool => leaf (point q.1.val q.2))).symm
  have hp := ((Packet.Rule.parallel_one each).place (fun q => (q.1, q.2))).select e.toEmbedding
  have hq : Packet.Rule F (fun q : {i // good i} × Bool => (d.source R q.1 q.2, d.target R q.1 q.2))
      (fun _ : Unit => d.inside R) := hp
  exact hq.join_outputs

end Unification.OmegaNetworks.Compression.Packing.Delivery
end

/-! # Degree-three support shared by all good contacts -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {Z F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w)

namespace Rotor

/-- Attach the predetermined cross-base links at output terminals. -/
def net (p : Z × Fin Y → Z × Fin Y) (v : Z × R.Hardware) : Finset (Z × R.Hardware) :=
  ((R.support v.2).image (Prod.mk v.1)) ∪
    ((univ.filter (fun i => v.2 = R.root true i)).image (fun i =>
      ((p (v.1, i)).1, R.root true (p (v.1, i)).2)))

theorem mem_net (p : Z × Fin Y → Z × Fin Y) (v u : Z × R.Hardware) :
    u ∈ R.net p v ↔ (u.1 = v.1 ∧ u.2 ∈ R.support v.2) ∨
      ∃ i, v.2 = R.root true i ∧ u = ((p (v.1, i)).1, R.root true (p (v.1, i)).2) := by
  obtain ⟨z, a⟩ := u
  simp only [net, mem_union, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  aesop

theorem net_symm (p : Z × Fin Y → Z × Fin Y) (hp : Function.Involutive p)
    {v u : Z × R.Hardware} (he : u ∈ R.net p v) : v ∈ R.net p u := by
  rw [mem_net] at he ⊢
  rcases he with ⟨hs, he⟩ | ⟨i, hi, rfl⟩
  · exact .inl ⟨hs.symm, R.support_symm he⟩
  · refine .inr ⟨(p (v.1, i)).2, rfl, ?_⟩
    simp only [Prod.mk.eta, hp (v.1, i)]
    exact Prod.ext rfl hi

/-- One connection at every input remains available for the exceptional
contacts, even if some outputs have no active good links. -/
theorem net_degree (p : Z × Fin Y → Z × Fin Y) (v : Z × R.Hardware) :
    (R.net p v).card + (if ∃ i, v.2 = R.root false i then 1 else 0) ≤ 3 := by
  have hd := R.support_degree v.2
  have he : (R.net p v).card ≤ (R.support v.2).card +
      (univ.filter fun i => v.2 = R.root true i).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  by_cases h : ∃ t i, v.2 = R.root t i
  · rw [ite_eq_left h] at hd
    obtain ⟨t, i, hi⟩ := h
    cases t <;> simp [hi, root, filter_eq] at he hd ⊢ <;> omega
  · have hn t i : v.2 ≠ R.root t i := fun h' => h ⟨t, i, h'⟩
    simp [hn] at he hd ⊢
    exact he.trans hd

end Rotor

variable {P U X W : Type} [Fintype P]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u)

/-- Project the absolute group coordinates onto common hardware slots. -/
theorem Delivery.supply_mem (g : X → Z) (p : Z × Fin Y → Z × Fin Y)
    (links : ∀ q, p (Prod.map g id (d.plug q false)) = Prod.map g id (d.plug q true))
    (e : d.Wires R) :
    Prod.map g id (d.supply R e).2 ∈ R.net p (Prod.map g id (d.supply R e).1) := by
  rw [R.mem_net]
  rcases e with ⟨x, e⟩ | q
  · exact .inl ⟨rfl, R.supply_mem (d.inputAt x) (d.outputAt x) (d.lane x) e⟩
  · refine .inr ⟨(d.plug q false).2, rfl, ?_⟩
    exact congrArg (fun a : Z × Fin Y => (a.1, R.root true a.2)) (links q).symm

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Attaching the contact trees to the rotor

Common core support consists of three parts. Each site has one rotor
and its gathering trees. Each output terminal has at most one direct
link, and each input terminal has one contact tree for exceptional traffic.
The full support adds tether connections at the input terminals.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Rotor
open Finset
open scoped Classical

variable {F X : Type} [Field F] {Y w L : ℕ} (R : Rotor F Y w)

abbrev Host (X : Type) (L : ℕ) := (X × R.Hardware) ⊕ ((X × Fin Y) × Tree.Node L)

def input (p : X × Fin Y) : R.Host X L := .inl (p.1, R.root false p.2)

theorem input_injective : Function.Injective (R.input (X := X) (L := L)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ he
  simpa [input, root] using he

def hub : Detour.Hub (X × Fin Y) L → R.Host X L := Sum.elim R.input Sum.inr

theorem hub_injective : Function.Injective (R.hub (X := X) (L := L)) := by
  rintro (p|p) (q|q) he
  · exact congrArg Sum.inl (R.input_injective he)
  · cases he
  · cases he
  · exact congrArg Sum.inr (Sum.inr.inj he)

variable [Fintype X] (sw : Detour.Switch (X × Fin Y) L) (mate : X × Fin Y → X × Fin Y)

def links : R.Host X L → Finset (R.Host X L)
  | .inl v => (R.net mate v).image Sum.inl ∪
      ((univ.filter fun i => v.2 = R.root false i).image
        fun i => Sum.inr ((v.1, i), Tree.root L))
  | .inr v => (sw.adj (.inr v)).image R.hub

theorem links_net {v z : X × R.Hardware} (hz : z ∈ R.net mate v) :
    .inl z ∈ R.links sw mate (.inl v) := mem_union_left _ (mem_image_of_mem _ hz)

theorem links_detour {v z : Detour.Hub (X × Fin Y) L} (hz : z ∈ sw.adj v) :
    R.hub z ∈ R.links sw mate (R.hub v) := by
  cases v with
  | inl v =>
    have he := mem_singleton.mp hz
    subst z
    exact mem_union_right _ (mem_image.mpr ⟨v.2, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
  | inr v => exact mem_image_of_mem _ hz

theorem links_symm (hm : Function.Involutive mate) (v z : R.Host X L)
    (hz : z ∈ R.links sw mate v) : v ∈ R.links sw mate z := by
  cases v with
  | inl v =>
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
      exact R.links_net sw mate (R.net_symm mate hm hq)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have he : v = (v.1, R.root false i) := Prod.ext rfl (mem_filter.mp hi).2
      rw [he]
      exact R.links_detour sw mate (sw.adj_symm (.inl (v.1, i)) (.inr ((v.1, i), Tree.root L))
        (mem_singleton_self _))
  | inr v =>
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    exact R.links_detour sw mate (sw.adj_symm _ _ hq)

theorem links_degree (v : R.Host X L) : (R.links sw mate v).card ≤ 3 := by
  cases v with
  | inl v =>
    have ha : (R.links sw mate (.inl v)).card ≤ (R.net mate v).card +
        (univ.filter fun i => v.2 = R.root false i).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have hb := R.net_degree mate v
    by_cases hi : ∃ i, v.2 = R.root false i
    · rw [ite_eq_left hi] at hb
      obtain ⟨i, hi⟩ := hi
      simp [hi, root, filter_eq] at ha
      exact ha.trans hb
    · have hn i : v.2 ≠ R.root false i := fun he => hi ⟨i, he⟩
      simp [hn] at ha hb
      exact ha.trans hb
  | inr v => exact card_image_le.trans (sw.adj_degree _)

variable (N : X × Fin Y → Finset (X × Fin Y))

def full (v : R.Host X L) : Finset (R.Host X L) :=
  R.links sw mate v ∪ if hv : ∃ x, R.input x = v then (N hv.choose).image R.input else ∅

theorem links_sub (v : R.Host X L) : R.links sw mate v ⊆ R.full sw mate N v := subset_union_left

theorem input_full {x y} (hy : y ∈ N x) : R.input y ∈ R.full sw mate N (R.input x) := by
  have hv : ∃ z, R.input (L := L) z = R.input x := ⟨x, rfl⟩
  rw [full, dite_eq_left hv, R.input_injective hv.choose_spec]
  exact mem_union_right _ (mem_image_of_mem _ hy)

theorem full_symm (hm : Function.Involutive mate) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (v z : R.Host X L) (hz : z ∈ R.full sw mate N v) : v ∈ R.full sw mate N z := by
  rcases mem_union.mp hz with hh | hh
  · exact R.links_sub sw mate N z (R.links_symm sw mate hm _ _ hh)
  · split_ifs at hh with hv
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hh
      exact hv.choose_spec ▸ R.input_full sw mate N (sym _ _ hq)
    · simp at hh

theorem full_degree {D : ℕ} (bound : ∀ x, (N x).card ≤ D) (v : R.Host X L) :
    (R.full sw mate N v).card ≤ 3 + D := by
  apply (card_union_le _ _).trans (Nat.add_le_add (R.links_degree sw mate v) ?_)
  split_ifs
  · exact card_image_le.trans (bound _)
  · simp

end Unification.OmegaNetworks.Compression.Packing.Rotor
end

/-! # Wire cost of all permutation layers and their direct links -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Delivery
open Finset
open scoped Classical

variable {P U X W F : Type} [Fintype P] [Fintype U] [Field F]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

theorem card_ends (x : X) : Fintype.card (GoodEnd leaf point good x) ≤ d.layers x * Y * w := by
  simpa [mul_assoc, mul_left_comm] using Fintype.card_le_of_injective _ (d.input x)

variable [Fintype X]

/-- Charge a direct link to its first endpoint. Unused sites incur no
cost. All units are measured relative to the base budget. -/
theorem width_le (c : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w)
    (s : Finset X) (hs : ∀ q, good q → ∀ t, leaf (point q t) ∈ s) :
    (Fintype.card (d.Wires R) : ℝ) * u ≤
      10 * (c + 2 * (Nat.clog 2 w + 1) + 1) * s.card := by
  let A := GoodEnd leaf point good
  let cost (x : X) := Fintype.card (d.LocalWires R x) + Fintype.card (A x)
  have links : Fintype.card {q // good q} ≤ ∑ x, Fintype.card (A x) := by
    let e := Equiv.sigmaFiberEquiv (fun q : {i // good i} × Bool => leaf (point q.1.val q.2))
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
    omega
  have total : Fintype.card (d.Wires R) ≤ ∑ x ∈ s, cost x := by
    rw [sum_subset (subset_univ s)]
    · simp only [Wires, Fintype.card_sum, Fintype.card_sigma, cost, sum_add_distrib]
      exact Nat.add_le_add_left links _
    · intro x _ hx
      have hempty : IsEmpty (A x) := ⟨fun q => hx (q.property ▸ hs q.val.1.val q.val.1.property q.val.2)⟩
      have h0 : Fintype.card (A x) = 0 := Fintype.card_eq_zero
      simp [cost, LocalWires, R.supply_card, d.empty x hempty, A] at h0 ⊢
  have localCost (x : X) : (cost x : ℝ) * u ≤ 10 * (c + 2 * (Nat.clog 2 w + 1) + 1) := by
    have hA : (Fintype.card (A x) : ℝ) * u ≤ 10 := calc
      _ ≤ (d.layers x : ℝ) * Y * w * u := mul_le_mul_of_nonneg_right (by exact_mod_cast d.card_ends x) hu
      _ ≤ _ := d.cost x
    have hE : (d.layers x : ℝ) * Fintype.card R.E * u ≤ c * 10 := calc
      _ ≤ (d.layers x : ℝ) * (c * Y * w) * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)) hu
      _ = c * ((d.layers x : ℝ) * Y * w * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (d.cost x) hc
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * (Nat.clog 2 w + 1))
    simp only [cost, LocalWires, R.supply_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  calc
    _ ≤ (∑ x ∈ s, (cost x : ℝ)) * u := mul_le_mul_of_nonneg_right (by exact_mod_cast total) hu
    _ ≤ _ := by
      rw [sum_mul]
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum (fun x (_ : x ∈ s) => localCost x)

end Unification.OmegaNetworks.Compression.Packing.Delivery
end
