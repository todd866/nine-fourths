-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Mathlib.Order.Sigma
import Unification.OmegaNetworks.PriceSelectors
import Unification.OmegaNetworks.PriceRoundCosts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

open Unification.OmegaNetworks.Compression.Rounds

section
/-! # Subdivision preserves the contraction in every characteristic -/

namespace Unification.OmegaNetworks.Compression.Rounds.Diagram

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b) (x : Val a) (y : Val b)

private def inflate (s : G.E → Bool) : G.End → Bool :=
  Sum.elim (Sum.elim (bits a x) s) (Sum.elim (bits b y) s)

private theorem joint_one (s : G.E → Bool) (j : G.Joint) :
    G.normalized.vertex x y (G.inflate x y s) (.inr j) = 1 := by
  rcases j with i | j | e
  · change (if bits a x i = bits a x i then 1 else 0) = 1
    simp
  · change (if bits b y j = bits b y j then 1 else 0) = 1
    simp
  · change (if s e = s e then 1 else 0) = 1
    simp

private theorem product_inflate (s : G.E → Bool) :
    ∏ v, G.normalized.vertex x y (G.inflate x y s) v = ∏ v, G.vertex x y s v := by
  rw [Fintype.prod_sum_type]
  have hj : (∏ j : G.Joint, G.normalized.vertex x y (G.inflate x y s) (.inr j)) = 1 :=
    Finset.prod_eq_one (fun j _ => G.joint_one x y s j)
  rw [hj, mul_one]
  rfl

private theorem exists_inflate (z : G.End → Bool)
    (hz : ∏ v, G.normalized.vertex x y z v ≠ 0) :
    ∃ s, G.inflate x y s = z := by
  classical
  have ne (j : G.Joint) := Finset.prod_ne_zero_iff.mp hz (.inr j) (Finset.mem_univ _)
  refine ⟨fun e => z (.inl (.inr e)), funext ?_⟩
  rintro ((i|e)|(j|e))
  · have h := ne (.inl i)
    change (if bits a x i = z (.inl (.inl i)) then (1 : F) else 0) ≠ 0 at h
    simpa [inflate] using h
  · rfl
  · have h := ne (.inr (.inl j))
    change (if z (.inr (.inl j)) = bits b y j then (1 : F) else 0) ≠ 0 at h
    simpa [inflate, eq_comm] using h
  · have h := ne (.inr (.inr e))
    change (if z (.inr (.inr e)) = z (.inl (.inr e)) then (1 : F) else 0) ≠ 0 at h
    simpa [inflate, eq_comm] using h

/-- Any nonzero assignment agrees on both halves of every subdivided
edge, so it comes from a unique assignment of the original edges. -/
theorem eval_normalized : G.normalized.eval x y = G.eval x y := by
  classical
  unfold eval
  let _ : DecidableEq G.End := fun _ _ => Classical.propDecidable _
  let e : (G.E → Bool) ↪ (G.End → Bool) := ⟨G.inflate x y,
    fun _ _ h => funext (fun i => congrFun h (.inl (.inr i)))⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · exact Finset.sum_congr rfl (fun s _ => G.product_inflate x y s)
  · intro z _ h
    by_contra hn
    obtain ⟨s, rfl⟩ := G.exists_inflate x y z hn
    exact h (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end

section
/-! # Addresses in a concatenation of variable-width records -/

namespace Unification.OmegaNetworks.Compression.Processor

open Finset
variable {J : Type} [Fintype J] [LinearOrder J] (w : J → ℕ)

/-- Zero-based start position in the concatenation. -/
def start (j : J) := ∑ i ∈ univ.filter (fun i => i < j), w i

theorem start_le (j : J) (s : Finset J) (h : ∀ i ≤ j, i ∈ s) :
    start w j + w j ≤ ∑ i ∈ s, w i := by
  let t := univ.filter (fun i => i < j)
  have ht : insert j t ⊆ s := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact h _ le_rfl
    · exact h i (mem_filter.mp hi).2.le
  have hh := sum_le_sum_of_subset (f := w) ht
  rw [sum_insert (by simp [t])] at hh
  exact (Nat.add_comm _ _).le.trans hh

theorem start_left (i j : J) (h : i < j) : start w i + w i ≤ start w j :=
  start_le w i _ (fun _ hk => mem_filter.mpr ⟨mem_univ _, hk.trans_lt h⟩)

theorem serial_rank {t : ℕ} (ht : Fintype.card (Lex (Σ i, Fin (w i))) = t)
    (s : Lex (Σ i, Fin (w i))) :
    ((Fintype.orderIsoFinOfCardEq _ ht).symm s).val = start w s.1 + s.2.val := by
  let f (p : Lex (Σ i, Fin (w i))) : Fin t := ⟨start w p.1 + p.2.val, by
    have h := start_le w p.1 univ (fun _ _ => mem_univ _)
    have he : ∑ i, w i = t := by simpa using ht
    exact (Nat.add_lt_add_left p.2.isLt _).trans_le (h.trans_eq he)⟩
  have hm : StrictMono f := by
    intro p q hp
    rcases Sigma.Lex.lt_def.mp hp with hl|⟨he, hl⟩
    · exact ((Nat.add_lt_add_left p.2.isLt _).trans_le (start_left w _ _ hl)).trans_le
        (Nat.le_add_right _ _)
    · obtain ⟨i, u⟩ := p
      obtain ⟨j, v⟩ := q
      change i = j at he
      subst j
      exact Nat.add_lt_add_left hl _
  have hs := (Fintype.bijective_iff_injective_and_card f).2 ⟨hm.injective, by simpa using ht⟩
  rw [Subsingleton.elim (Fintype.orderIsoFinOfCardEq _ ht).symm
    (StrictMono.orderIsoOfSurjective f hm hs.2)]
  rfl

end Unification.OmegaNetworks.Compression.Processor
end

/-! # Matching whole items in a linear stream of bins -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing

open Finset
open scoped Classical

variable {A I D : Type} (item : A → I) (bin : A → Option D)

/-- Keep exactly those items that fit entirely in a single bin. -/
def plan (i : A) : Option D :=
  if ∀ j, item j = item i → bin j = bin i then bin i else none

/-- Charge a split item to a bin whose run ends inside it. Two distinct
items cannot be charged to the same bin. -/
theorem straddles [Fintype A] [LinearOrder A] [DecidableEq I] [DecidableEq D]
    (hitem : ∀ i j k, i ≤ j → j ≤ k → item i = item k → item j = item i)
    (hbin : ∀ i j k, i ≤ j → j ≤ k → bin i = bin k → (bin i).isSome → bin j = bin i)
    (hprefix : ∀ i j, i ≤ j → item i = item j → (bin j).isSome → (bin i).isSome)
    (b : ℕ) (bound : ∀ t, (univ.filter fun i => item i = t).card ≤ b) :
    (univ.filter fun i => (bin i).isSome).card ≤
      (univ.filter fun i => (plan item bin i).isSome).card +
        b * ((univ.filter fun i => (bin i).isSome).image bin).card := by
  let eligible := univ.filter fun i => (bin i).isSome
  let matched := univ.filter fun i => (plan item bin i).isSome
  let bad := eligible \ matched
  have witness (i : A) : ∃ l r : A, i ∈ bad →
      l ≤ r ∧ item l = item i ∧ item r = item i ∧ (bin l).isSome ∧ bin r ≠ bin l := by
    by_cases hi : i ∈ bad
    · have ha := (mem_filter.mp (mem_sdiff.mp hi).1).2
      have hn : ¬ ∀ j, item j = item i → bin j = bin i := by
        intro h
        apply (mem_sdiff.mp hi).2
        exact mem_filter.mpr ⟨mem_univ _, by simpa only [plan, ite_eq_left h] using ha⟩
      push Not at hn
      obtain ⟨j, hj, hne⟩ := hn
      rcases le_total i j with h | h
      · exact ⟨i, j, fun _ => ⟨h, rfl, hj, ha, hne⟩⟩
      · exact ⟨j, i, fun _ => ⟨h, hj, rfl, hprefix j i h hj ha, hne.symm⟩⟩
    · exact ⟨i, i, fun h => (hi h).elim⟩
  choose l r hr using witness
  have same (i j : A) (hi : i ∈ bad) (hj : j ∈ bad)
      (he : bin (l i) = bin (l j)) (hle : l i ≤ l j) : item i = item j := by
    obtain ⟨hil, hli, hri, hs, hne⟩ := hr i hi
    rcases le_total (l j) (r i) with h | h
    · have := hitem _ _ _ hle h (hli.trans hri.symm)
      exact hli.symm.trans (this.symm.trans (hr j hj).2.1)
    · exact (hne (hbin _ _ _ hil h he hs)).elim
  have maps : Set.MapsTo (fun i => bin (l i)) bad (eligible.image bin) := by
    intro i hi
    exact mem_image.mpr ⟨l i, mem_filter.mpr ⟨mem_univ _, (hr i hi).2.2.2.1⟩, rfl⟩
  have hb : bad.card ≤ b * (eligible.image bin).card := by
    rw [card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _d ∈ eligible.image bin, b := by
        apply sum_le_sum
        intro d _
        by_cases hd : (bad.filter fun i => bin (l i) = d).Nonempty
        · obtain ⟨j, hj⟩ := hd
          obtain ⟨hj, ej⟩ := mem_filter.mp hj
          refine le_trans (card_le_card ?_) (bound (item j))
          intro i hi
          obtain ⟨hi, ei⟩ := mem_filter.mp hi
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases le_total (l i) (l j) with h | h
          · exact same i j hi hj (ei.trans ej.symm) h
          · exact (same j i hj hi (ej.trans ei.symm) h).symm
        · simp only [not_nonempty_iff_eq_empty.mp hd, card_empty, Nat.zero_le]
      _ = _ := by simp [Nat.mul_comm]
  have h := card_sdiff_add_card_inter eligible matched
  have h' := card_le_card (inter_subset_right : eligible ∩ matched ⊆ matched)
  change eligible.card ≤ matched.card + b * (eligible.image bin).card
  unfold bad at hb
  omega

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Computing base depths from mean loads

Each neighbor update loses at least one level of influence. After
`b - a` updates the depths are stable. They are bounded pointwise by
every feasible choice, so the existing geometric count also applies.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

def requested (a : ℕ) (x : ℝ) := max a (Nat.clog 2 ⌈x⌉₊)

theorem requested_le (a k : ℕ) (x : ℝ) : requested a x ≤ k ↔ a ≤ k ∧ x ≤ (2 : ℝ) ^ k := by
  rw [requested, max_le_iff, Nat.clog_le_iff_le_pow (by decide), Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat]

variable {V : Type} (E : V → Finset V) (d : V → V → ℕ) (r : V → ℕ)

def iterateDepth : ℕ → V → ℕ
  | 0 => r
  | t + 1 => fun v => max (r v) ((E v).sup fun w => iterateDepth t w - 8 * d v w)

theorem depth_ge (t : ℕ) (v : V) : r v ≤ iterateDepth E d r t v := by
  cases t
  · exact le_rfl
  · exact le_max_left _ _

theorem depth_bounded (c : V → ℕ) (hc : ∀ v, r v ≤ c v)
    (h : ∀ v w, w ∈ E v → c w ≤ c v + 8 * d v w) (t : ℕ) (v : V) :
    iterateDepth E d r t v ≤ c v := by
  induction t generalizing v with
  | zero => exact hc v
  | succ t ih =>
    refine max_le (hc v) (Finset.sup_le fun w hw => ?_)
    exact Nat.sub_le_iff_le_add.mpr ((ih w).trans (h v w hw))

private theorem influence (b : ℕ) (hd : ∀ v w, w ∈ E v → 0 < d v w)
    (hr : ∀ v, r v ≤ b) (t : ℕ) (v : V) :
    iterateDepth E d r (t + 1) v ≤ max (iterateDepth E d r t v) (b - (t + 1)) := by
  induction t generalizing v with
  | zero =>
    refine max_le (le_max_left _ _) (Finset.sup_le fun w hw => le_max_of_le_right ?_)
    have h := hd _ _ hw
    have := hr w
    change r w - 8 * d v w ≤ _
    omega
  | succ t ih =>
    refine max_le ((depth_ge E d r _ v).trans (le_max_left _ _)) (Finset.sup_le fun w hw => ?_)
    have ha : iterateDepth E d r t w - 8 * d v w ≤ iterateDepth E d r (t + 1) v :=
      (le_sup (f := fun w => iterateDepth E d r t w - 8 * d v w) hw).trans (le_max_right _ _)
    have hm := ih w
    have hx := hd _ _ hw
    change iterateDepth E d r (t + 1) w - 8 * d v w ≤ _
    omega

theorem depth_drop (a b : ℕ) (hd : ∀ v w, w ∈ E v → 0 < d v w)
    (hr : ∀ v, a ≤ r v ∧ r v ≤ b) (v w : V) (hw : w ∈ E v) :
    iterateDepth E d r (b - a) w ≤ iterateDepth E d r (b - a) v + 8 * d v w := by
  have hi := influence E d r b hd (fun v => (hr v).2) (b - a) v
  have hl := (hr v).1.trans (depth_ge E d r (b - a) v)
  have hs : iterateDepth E d r (b - a) w - 8 * d v w ≤ iterateDepth E d r (b - a + 1) v :=
    (le_sup (f := fun w => iterateDepth E d r (b - a) w - 8 * d v w) hw).trans (le_max_right _ _)
  omega

def baseDepths (a b : ℕ) (l : V → ℝ) := iterateDepth E d (requested a ∘ l) (b - a)

theorem baseDepths_spec [Fintype V]
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (a b : ℕ) (hab : a ≤ b) (l : V → ℝ) (hl : ∀ v, 0 ≤ l v ∧ l v ≤ (2 : ℝ) ^ b) :
    let base := baseDepths E d a b l
    (∀ v, a ≤ base v ∧ base v ≤ b ∧ l v ≤ (2 : ℝ) ^ (base v)) ∧
    (∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u) ∧
    (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, l v) := by
  intro base
  have hd v u (hu : u ∈ E v) : 0 < d v u := by
    let cost v := if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0
    have ht : cost v ≤ 1 / 2 := (single_le_sum (fun x _ => show 0 ≤ cost x by unfold cost; positivity)
      (mem_univ v)).trans (budget u)
    by_contra! bad
    norm_num [cost, hu, show d v u = 0 by omega] at ht
  obtain ⟨c, hc, he, hs⟩ := choose_bases E d budget a b hab l hl
  have demand v : requested a (l v) ≤ c v := (requested_le _ _ _).mpr ⟨(hc v).1, (hc v).2.2⟩
  have bound v : base v ≤ c v := depth_bounded E d _ c demand he _ _
  refine ⟨fun v => ?_, depth_drop E d _ a b hd (fun v => ⟨le_max_left _ _, (demand v).trans (hc v).2.1⟩),
    (sum_le_sum (fun v _ => pow_le_pow_right₀ (by norm_num) (bound v))).trans hs⟩
  have hx := (requested_le a (base v) (l v)).mp (depth_ge E d (requested a ∘ l) (b - a) v)
  exact ⟨hx.1, (bound v).trans (hc v).2.1, hx.2⟩

end Unification.OmegaNetworks.Compression.Packing
end

/-!
# The actual local tables inserted by a matched subround

Only the basic six-site packet is chosen by existence. Its copies
are evaluated on their own selector and bit slices. Unmatched bits
are transported by equality constraints.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Grouping
open Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z)

theorem expansion_pair (i : g.Choice m P) (e : m.items) (j : Fin 6) (x y : G.E → Bool)
    (u : g.Supply m P i × Fin z → Bool) :
    (g.expansion m P s hz).entry i (.inl ⟨e, j⟩) x y u =
      (P.packet z hz).rule.entry (i e) j
        (fun p => x (s.bits.symm (m.pairEdge (e, p.1), p.2)))
        (fun p => y (s.bits.symm (m.pairEdge (e, p.1), p.2)))
        (fun p => u (.inl ⟨e, p.1, (finProdFinEquiv.symm p.2).1⟩,
          (finProdFinEquiv.symm p.2).2)) := rfl

theorem expansion_single (i : g.Choice m P) (v : V × Cell h) (x y : G.E → Bool)
    (u : g.Supply m P i × Fin z → Bool) :
    (g.expansion m P s hz).entry i (.inr v) x y u =
      Spectral.Packet.checkAt F (fun p : m.unpaired × Fin (P.b * z) => (src p.1, ix p.1)) v
        (fun p => x (s.bits.symm (p.1, p.2)))
        (fun p => u (.inr (p.1, (finProdFinEquiv.symm p.2).1), (finProdFinEquiv.symm p.2).2)) *
      Spectral.Packet.checkAt F (fun p : m.unpaired × Fin (P.b * z) => (dst p.1, ix p.1)) v
        (fun p => y (s.bits.symm (p.1, p.2)))
        (fun p => u (.inr (p.1, (finProdFinEquiv.symm p.2).1), (finProdFinEquiv.symm p.2).2)) := rfl

end Unification.OmegaNetworks.Compression.Packing.Grouping
end

/-!
# Compact initial stacks

Use one product table at each original station in each block. Keep all
old wires, including loops, and expose the copies in the original order.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.BatchDescent.Stack
open Finset Packing Transcript
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h u n : ℕ}

abbrev tensor (B : Table F) (u : ℕ) : Table F :=
  ⟨copies B.1 u, copies B.2.1 u, fun x y => ∏ i : Fin u,
    B.2.2 ((bits B.1).symm (fun k => bits (copies B.1 u) x ((Diagonal.port B.1 u).symm (i, k))))
      ((bits B.2.1).symm (fun k => bits (copies B.2.1 u) y ((Diagonal.port B.2.1 u).symm (i, k))))⟩

def pin (B : Table F) (u : ℕ) : Ports (tensor B u) ≃ Fin u × Ports B :=
  ((Diagonal.port B.1 u).sumCongr (Diagonal.port B.2.1 u)).trans
    (Equiv.prodSumDistrib _ _ _).symm

theorem sample_tensor (B : Table F) (u : ℕ) (z : Ports (tensor B u) → Bool) :
    sample (tensor B u) z = ∏ i : Fin u, sample B (fun p => z ((pin B u).symm (i, p))) := by
  unfold sample tensor
  simp only [Equiv.apply_symm_apply]
  rfl

variable (G : Diagram F a b) (c : Cell h × Fin u ≃ Fin n)

private def unpack (W : G.V → Wire) :
    (Σ v : Cell h × G.V, slots (copies (W v.2) u)) ≃
      (Σ v : (Cell h × Fin u) × G.V, slots (W v.2)) where
  toFun q :=
    let p := Diagonal.port (W q.1.2) u q.2
    ⟨((q.1.1, p.1), q.1.2), p.2⟩
  invFun q := ⟨(q.1.1.1, q.1.2), (Diagonal.port (W q.1.2) u).symm (q.1.1.2, q.2)⟩
  left_inv q := by simp
  right_inv q := by obtain ⟨⟨⟨i, t⟩, v⟩, k⟩ := q; simp

abbrev gathered : Diagram F (copies a n) (copies b n) where
  V := Cell h × G.V
  E := (G.replicate c).E
  table v := tensor (G.table v.2) u
  src := (unpack G (fun v => (G.table v).1)).trans (G.replicate c).src
  dst := (unpack G (fun v => (G.table v).2.1)).trans (G.replicate c).dst

private theorem gather_src (i : Cell h) (t : Fin u) (v : G.V) (p : slots (G.table v).1) :
    (gathered G c).src ⟨(i, v), (Diagonal.port (G.table v).1 u).symm (t, p)⟩ =
      (G.replicate c).src ⟨((i, t), v), p⟩ := by simp [gathered, unpack, Equiv.trans_apply]

private theorem gather_dst (i : Cell h) (t : Fin u) (v : G.V) (p : slots (G.table v).2.1) :
    (gathered G c).dst ⟨(i, v), (Diagonal.port (G.table v).2.1 u).symm (t, p)⟩ =
      (G.replicate c).dst ⟨((i, t), v), p⟩ := by simp [gathered, unpack, Equiv.trans_apply]

private theorem vertex_gathered (x : Val (copies a n)) (y : Val (copies b n))
    (z : (G.replicate c).E → Bool) (i : Cell h) (v : G.V) :
    (gathered G c).vertex x y z (i, v) = ∏ t, (G.replicate c).vertex x y z ((i, t), v) := by
  unfold Diagram.vertex
  dsimp only [gathered, tensor]
  simp only [Equiv.apply_symm_apply]
  refine prod_congr rfl fun t _ => ?_
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext p
  · exact congrArg _ (gather_src G c i t v p)
  · exact congrArg _ (gather_dst G c i t v p)

theorem eval_gathered : (gathered G c).eval = (G.replicate c).eval := by
  funext x y
  unfold Diagram.eval
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.prod_prod_type, vertex_gathered]
  exact prod_congr rfl fun _ _ => prod_comm

end Unification.OmegaNetworks.Compression.BatchDescent.Stack
end

/-!
# Canonical port shapes

Replace each local bundle by a word of the same length. A fixed port
order for each shape is essential because distinct nestings of pairs
and units can represent arbitrarily many trivalent table labels.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Diagram
open Finset
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private def order (a : Wire) : slots (word (wd a)) ≃ slots a :=
  Fintype.equivOfCardEq (by rw [card_slots, wd_word, card_slots])

private abbrev relabel (T : Table F) : Table F :=
  ⟨word (wd T.1), word (wd T.2.1),
    fun x y => T.2.2 (reindex (order T.1).symm x) (reindex (order T.2.1).symm y)⟩

abbrev canonical : Diagram F a b where
  V := G.V
  E := G.E
  table v := relabel (G.table v)
  src := (Equiv.sigmaCongrRight fun v => order (G.table v).1).trans G.src
  dst := (Equiv.sigmaCongrRight fun v => order (G.table v).2.1).trans G.dst

theorem source_canonical (e : G.E) : G.canonical.source e = G.source e := rfl
theorem target_canonical (e : G.E) : G.canonical.target e = G.target e := rfl

@[simp] theorem arity_canonical (v : G.V) : G.canonical.arity v = G.arity v := by
  simp only [arity, wd_word]

@[simp] theorem cost_canonical : G.canonical.cost = G.cost := by
  unfold cost
  exact sum_congr rfl fun v _ => congrArg (1 + ·) (G.arity_canonical v)

private theorem recover (a : Wire) (f : slots a → Bool) :
    reindex (order a).symm ((bits (word (wd a))).symm (f ∘ order a)) = (bits a).symm f := by
  apply (bits a).injective
  funext j
  simp [Function.comp_def]

@[simp] theorem vertex_canonical (x : Val a) (y : Val b) (z : G.E → Bool) (v : G.V) :
    G.canonical.vertex x y z v = G.vertex x y z v := by
  apply congrArg₂ (G.table v).2.2
  · exact recover _ (fun i => Sum.elim (bits a x) z (G.src ⟨v, i⟩))
  · exact recover _ (fun i => Sum.elim (bits b y) z (G.dst ⟨v, i⟩))

@[simp] theorem eval_canonical [Field F] : G.canonical.eval = G.eval := by
  funext x y
  unfold eval
  exact sum_congr rfl fun z _ => prod_congr rfl fun v _ => G.vertex_canonical x y z v

variable [Field F] [Fintype F]

private abbrev Shape := {p : Fin 4 × Fin 4 // p.1.val + p.2.val ≤ 3}

private def small (p : Shape) : Finset (Table F) :=
  univ.image (fun f : Val (word p.val.1) → Val (word p.val.2) → F =>
    ⟨word p.val.1, word p.val.2, f⟩)

private theorem small_bound (p : Shape) : (small (F := F) p).card ≤ Fintype.card F ^ 8 := by
  have hv (a : Wire) : Fintype.card (Val a) = 2 ^ wd a := by
    rw [Fintype.card_congr (bits a), Fintype.card_fun, Fintype.card_bool, card_slots]
  refine card_image_le.trans ?_
  simp only [card_univ, Fintype.card_fun, hv, wd_word, ←pow_mul, ←pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p.val.2.val + p.val.1.val ≤ 3)

/-- All trivalent tables fit in a finite dictionary. Every prescribed
wide table contributes at most one additional entry. -/
theorem canonical_palette {u : ℕ} {L : Finset (Table F)} (h : G.Respects u ↑L) :
    (univ.image G.canonical.table).card ≤ L.card + 16 * Fintype.card F ^ 8 := by
  have sub : univ.image G.canonical.table ⊆ L.image relabel ∪ univ.biUnion small := by
    rintro _ hq
    obtain ⟨v, _, rfl⟩ := mem_image.mp hq
    rcases (h v).2 with hs | hl
    · let i := wd (G.table v).1
      let j := wd (G.table v).2.1
      change i + j ≤ 3 at hs
      let p : Shape := ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hs⟩
      refine mem_union_right _ (mem_biUnion.mpr ⟨p, mem_univ _, ?_⟩)
      exact mem_image.mpr ⟨(G.canonical.table v).2.2, mem_univ _, rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ hl)
  have hc : Fintype.card Shape ≤ 16 := by
    simpa using Fintype.card_subtype_le (fun p : Fin 4 × Fin 4 => p.1.val + p.2.val ≤ 3)
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le ?_))
  calc
    _ ≤ ∑ p, (small (F := F) p).card := card_biUnion_le
    _ ≤ ∑ _ : Shape, Fintype.card F ^ 8 := sum_le_sum fun p _ => small_bound p
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (Fintype.card F ^ 8) hc

/-- Subdivide edges and relabel the resulting diagram, including the
new equality tables. The exterior positions remain unchanged. -/
theorem canonical_normalized {u : ℕ} {L : Finset (Table F)} (h : G.Respects u ↑L) :
    let H := G.normalized.canonical
    H.eval = G.eval ∧ H.cost ≤ 4 * G.cost ∧ (∀ v, H.arity v ≤ max 2 u) ∧
      (∀ e, H.source e ≠ H.target e) ∧
      (univ.image H.table).card ≤ L.card + 16 * Fintype.card F ^ 8 := by
  have hn : G.normalized.Respects (max 2 u) ↑L := G.respects_normalized (le_max_left ..)
    (fun v => ⟨(h v).1.trans (le_max_right ..), (h v).2⟩)
  exact ⟨G.normalized.eval_canonical.trans (funext fun x => funext fun y => G.eval_normalized x y),
    G.normalized.cost_canonical.le.trans G.cost_normalized,
    fun v => (G.normalized.arity_canonical v).le.trans (hn v).1,
    G.normalized_loopless, G.normalized.canonical_palette hn⟩

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end

section
/-!
# Replacing each station by a diagram

Every old wire end is attached to the corresponding exterior position
of a replacement. Internal wires of different replacements are disjoint.
-/

namespace Unification.OmegaNetworks.Compression.Rounds.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)
  (q : ∀ v, Diagram F (G.table v).1 (G.table v).2.1)

private def splice {V A E : Type} {P Q : V → Type} (e : (Σ v, P v) ≃ A ⊕ E) :
    (Σ v, P v ⊕ Q v) ≃ A ⊕ E ⊕ (Σ v, Q v) :=
  (Equiv.sigmaSumDistrib _ _).trans ((e.sumCongr (.refl _)).trans (Equiv.sumAssoc _ _ _))

abbrev plug : Diagram F a b where
  V := Σ v, (q v).V
  E := G.E ⊕ (Σ v, (q v).E)
  table t := (q t.1).table t.2
  src := (Equiv.sigmaAssoc (fun v w => slots ((q v).table w).1)).trans
    ((Equiv.sigmaCongrRight (fun v => (q v).src)).trans (splice G.src))
  dst := (Equiv.sigmaAssoc (fun v w => slots ((q v).table w).2.1)).trans
    ((Equiv.sigmaCongrRight (fun v => (q v).dst)).trans (splice G.dst))

def plugEnd : (Σ v, (q v).End) ≃ (G.plug q).End :=
  (Equiv.sigmaSumDistrib _ _).trans ((splice G.src).sumCongr (splice G.dst))

theorem plugEnd_port (v : G.V) (p : Σ w, (q v).Port w) :
    G.plugEnd q ⟨v, (q v).portEquiv p⟩ = (G.plug q).portEquiv ⟨⟨v, p.1⟩, p.2⟩ := by
  rcases p with ⟨w, i|j⟩ <;> rfl

theorem station_plugEnd (v : G.V) (e : (q v).End) :
    (G.plug q).station (G.plugEnd q ⟨v, e⟩) = ⟨v, (q v).station e⟩ := by
  obtain ⟨p, rfl⟩ := (q v).portEquiv.surjective e
  rw [plugEnd_port, station_port, station_port]

private theorem splice_eval {V A E : Type} {P Q : V → Type} (e : (Σ v, P v) ≃ A ⊕ E)
    (x : A → Bool) (z : E → Bool) (t : ∀ v, Q v → Bool) (v : V) (i : P v ⊕ Q v) :
    Sum.elim x (Sum.elim z (fun p => t p.1 p.2)) (splice e ⟨v, i⟩) =
      Sum.elim (fun j => Sum.elim x z (e ⟨v, j⟩)) (t v) i := by
  cases i with
  | inr _ => rfl
  | inl j =>
    change Sum.elim _ _ (Equiv.sumAssoc _ _ _ (.inl (e ⟨v, j⟩))) = Sum.elim x z (e ⟨v, j⟩)
    cases e ⟨v, j⟩ <;> rfl

private def inputAt (x : Val a) (z : G.E → Bool) (v : G.V) :=
  (bits (G.table v).1).symm (fun i => Sum.elim (bits a x) z (G.src ⟨v, i⟩))

private def outputAt (y : Val b) (z : G.E → Bool) (v : G.V) :=
  (bits (G.table v).2.1).symm (fun i => Sum.elim (bits b y) z (G.dst ⟨v, i⟩))

private def assignments : (G.E → Bool) × (∀ v, (q v).E → Bool) ≃ ((G.plug q).E → Bool) :=
  ((Equiv.refl _).prodCongr (Equiv.piCurry (fun v (_ : (q v).E) => Bool)).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm

private theorem vertex_plug (x : Val a) (y : Val b) (z : G.E → Bool) (t : ∀ v, (q v).E → Bool)
    (v : G.V) (w : (q v).V) :
    (G.plug q).vertex x y (assignments G q (z, t)) ⟨v, w⟩ =
      (q v).vertex (G.inputAt x z v) (G.outputAt y z v) (t v) w := by
  unfold vertex inputAt outputAt
  simp only [Equiv.apply_symm_apply]
  apply congrArg₂ ((q v).table w).2.2
  · exact congrArg (bits ((q v).table w).1).symm
      (funext fun i => splice_eval G.src (bits a x) z t v ((q v).src ⟨w, i⟩))
  · exact congrArg (bits ((q v).table w).2.1).symm
      (funext fun i => splice_eval G.dst (bits b y) z t v ((q v).dst ⟨w, i⟩))

/-- After fixing the old wire bits, all local contractions are independent. -/
theorem eval_plug [Field F] (hf : ∀ v, (q v).eval = (G.table v).2.2) :
    (G.plug q).eval = G.eval := by
  classical
  funext x y
  unfold eval
  trans ∑ u, ∏ v, (G.plug q).vertex x y (assignments G q u) v
  · symm
    refine ((assignments G q).sum_comp (fun z => ∏ v, (G.plug q).vertex x y z v)).trans ?_
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  have he (v : G.V) : G.vertex x y z v =
      ∑ t, ∏ w, (q v).vertex (G.inputAt x z v) (G.outputAt y z v) t w :=
    congrFun (congrFun (hf v).symm _) _
  simp only [he, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w _ => vertex_plug G q x y z t v w

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end
