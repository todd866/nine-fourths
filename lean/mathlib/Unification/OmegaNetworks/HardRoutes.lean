-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardMixer

/-!
# Reset splits depend on one group and a bounded neighborhood

Each propagation increases the depth by a positive amount. It never
leaves the current group. An edge with a delay at least the remaining
height can be omitted even when other neighbors can cause splits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Packing Finset
open scoped Classical

variable {h a : ℕ} (ha : a ≤ h) (π : Equiv.Perm (Cell h)) (s : Cell a)

def InGroup (x : Cell h) : Prop := ancestor ha (π x) = s

theorem load_eq {l m : Cell h → ℝ} (hl : ∀ x, InGroup ha π s x → l x = m x)
    {i : ℕ} (hi : a ≤ i) {z : Cell i} (hz : ancestor hi z = s) :
    load l π i z = load m π i z := by
  unfold load
  split
  · refine sum_congr rfl fun x _ => ?_
    split
    · rename_i he
      exact hl x ((congrArg (ancestor hi) he).trans hz)
    · rfl
  · rfl

variable {V W : Type} {N : V → Finset V} {N' : W → Finset W}
  {d : V → V → ℕ} {d' : W → W → ℕ} {l : V → Cell h → ℝ} {l' : W → Cell h → ℝ}

abbrev High (l : V → Cell h → ℝ) (π : Equiv.Perm (Cell h)) (v : V) (i : ℕ) (z : Cell i) :=
  2 < load (l v) π i z

theorem high_lt (hl : ∀ v x, l v x ≤ 1) {v : V} {i : ℕ} {z : Cell i}
    (hq : High l π v i z) : i < h := by
  unfold High load at hq
  split at hq
  · rename_i hi
    exact heavy.lt (hl v) ⟨hi, lt_trans (by norm_num) hq⟩
  · norm_num at hq

/-- Matching local rows along walks of length strictly less than the
number of remaining bits suffices. -/
structure Forward (R : ℕ → V → W → Prop) (N : V → Finset V) (N' : W → Finset W)
    (d : V → V → ℕ) (d' : W → W → ℕ) (l : V → Cell h → ℝ) (l' : W → Cell h → ℝ) : Prop where
  item : ∀ v x, l v x ≤ 1
  values : ∀ k v w, R k v w → k < h - a → ∀ x, InGroup ha π s x → l v x = l' w x
  edges : ∀ k v w, R k v w → k < h - a → ∀ t ∈ N v, 2 * d v t < h - a →
    0 < d v t ∧ ∃ t' ∈ N' w, d v t = d' w t' ∧ R (k + 1) t t'

variable {π s ha} {R : ℕ → V → W → Prop}

private theorem move {v w : W} {i k : ℕ} (he : w ∈ N' v) (hk : k = d' v w)
    (j : Cell (i + 2 * k)) (hg : Spread N' d' (High l' π) w _ j) :
    Spread N' d' (High l' π) v i (ancestor (Nat.le_add_right ..) j) := by
  subst k
  exact .move he j hg

theorem Forward.spread (hf : Forward ha π s R N N' d d' l l') {v : V} {i : ℕ} {z : Cell i}
    (hm : Spread N d (High l π) v i z) :
    ∀ {k w}, R k v w → (hi : a + k ≤ i) → ancestor (by omega : a ≤ i) z = s →
      Spread N' d' (High l' π) w i z := by
  have bound : ∀ v i z, High l π v i z → i < h := fun _ _ _ => high_lt π hf.item
  induction hm with
  | @start v i z hm =>
    intro k w hr hi hz
    have ht := bound v i z hm
    exact .start (show 2 < load (l' w) π i z by
      rw [← load_eq ha π s (hf.values k v w hr (by omega)) (by omega) hz]
      exact hm)
  | @move v t i he z hm ih =>
    intro k w hr hi hz
    have ht := hm.depth bound
    obtain ⟨hd, u, hu, heq, hR⟩ := hf.edges k v w hr (by omega) t he (by omega)
    exact move hu heq z (ih hR (by omega) hz)

variable {v : V} {w : W} {base : V → ℕ} {base' : W → ℕ}

theorem split_eq {R' : ℕ → W → V → Prop}
    (hf : Forward ha π s R N N' (fun x y => 8 * d x y) (fun x y => 8 * d' x y) l l')
    (hg : Forward ha π s R' N' N (fun x y => 8 * d' x y) (fun x y => 8 * d x y) l' l)
    (hr : R 0 v w) (hr' : R' 0 w v) (hb : a ≤ base v) (he : base v = base' w)
    (x : Cell h) (hx : InGroup ha π s x) (i : ℕ) (hi : i ≤ h) :
    ResetSplit N d base l π v i (ancestor hi (π x)) ↔
      ResetSplit N' d' base' l' π w i (ancestor hi (π x)) := by
  unfold ResetSplit
  rw [← he]
  by_cases ht : i < base v
  · exact ⟨fun _ => .inl ht, fun _ => .inl ht⟩
  simp only [ht, false_or]
  exact ⟨fun hm => hf.spread hm hr (by omega) hx, fun hm => hg.spread hm hr' (by omega) hx⟩

theorem depth_eq {M M' : (i : ℕ) → Cell i → Prop} (x : Cell h)
    (he : ∀ i (hi : i ≤ h), M i (ancestor hi x) ↔ M' i (ancestor hi x)) :
    leafDepth M x = leafDepth M' x := by
  unfold leafDepth
  congr! 2 with i
  exact forall_congr' (fun hi => not_congr (he i hi.le))

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-!
# Comparing reset neighborhoods

At a host the only names needed for switch pins and reserved links
are the positions of its neighbors. The host itself also has a
position, whether or not it is a neighbor.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Finset Packing
open scoped Classical

variable {V W A A' K : Type} {b d h Y : ℕ}

private def numbering (s : Finset K) (x : K) : ℕ :=
  if hx : x ∈ s then (Fintype.equivFin ↥s ⟨x, hx⟩).val else 0

def rank [Fintype A] (key : A ↪ K) (bound : Fintype.card A ≤ b) : A ↪ Fin b where
  toFun x := ⟨numbering (univ.map key) (key x), by
    rw [numbering, dite_eq_left (mem_map_of_mem key (mem_univ x))]
    exact (Fin.isLt _).trans_le (by simpa using bound)⟩
  inj' x y h := by
    have eq := congrArg Fin.val h
    dsimp only at eq
    rw [numbering, numbering, dite_eq_left (mem_map_of_mem key (mem_univ x)),
      dite_eq_left (mem_map_of_mem key (mem_univ y))] at eq
    exact key.injective (congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext eq)))

theorem rank_eq [Fintype A] [Fintype A'] {key : A ↪ K} {key' : A' ↪ K}
    {bound : Fintype.card A ≤ b} {bound' : Fintype.card A' ≤ b} {x : A} {y : A'}
    (sur : ∀ a, ∃ a', key a = key' a') (inv : ∀ a', ∃ a, key' a' = key a)
    (he : key x = key' y) :
    rank key bound x = rank key' bound' y := by
  have hs : univ.map key = univ.map key' := by
    ext t
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨a', he⟩ := sur a
      exact ⟨a', he.symm⟩
    · rintro ⟨a', rfl⟩
      obtain ⟨a, he⟩ := inv a'
      exact ⟨a, he.symm⟩
  exact Fin.ext (congrArg₂ numbering hs he)

structure Chart (C : V → Finset V) (d : ℕ) where
  label : V → V → Option (Fin (2 ^ d))
  self : ∀ v, label v v = none
  inj : ∀ v, Set.InjOn (label v) (↑(insert v (C v)))

namespace Chart
variable {C : V → Finset V} {D : W → Finset W} (s : Chart C d) (t : Chart D d)

def Maps (v : V) (w : W) : Prop :=
  ∀ x ∈ C v, ∃ y ∈ D w, s.label v x = t.label w y

theorem same_root {v x : V} {w y : W} (hx : x ∈ insert v (C v)) (hy : y ∈ insert w (D w))
    (he : s.label v x = t.label w y) : x = v ↔ y = w := by
  constructor
  · intro h; apply t.inj w hy (mem_insert_self _ _); rw [← he, h, s.self, t.self]
  · intro h; apply s.inj v hx (mem_insert_self _ _); rw [he, h, s.self, t.self]

variable [Fintype V] [Fintype W] {Δ : ℕ}

theorem near_host {x y : Site V h} (he : y ∈ near C Δ x) : y.1 ∈ insert x.1 (C x.1) := by
  rcases (mem_near ..).mp he with rfl | he
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem he.1

theorem Maps.near {v : V} {w : W} (hs : s.Maps t v w) (x : Schedule.Address h)
    (y : Site V h) (hy : y ∈ near C Δ (v, x)) :
    ∃ z, (z, y.2) ∈ near D Δ (w, x) ∧ s.label v y.1 = t.label w z := by
  rcases (mem_near ..).mp hy with rfl | ⟨hy, h⟩
  · exact ⟨w, near_self _ _ _, (s.self v).trans (t.self w).symm⟩
  obtain ⟨z, hz, he⟩ := hs _ hy
  exact ⟨z, (mem_near ..).mpr (.inr ⟨hz, h⟩), he⟩

def treeKey (x : Site V h × Fin Y) :
    ↥(terminalNear C Δ Y x) ↪ Option (Fin (2 ^ d)) × Schedule.Address h × Fin Y where
  toFun y := (s.label x.1.1 y.val.1.1, y.val.1.2, y.val.2)
  inj' a b h := by
    obtain ⟨hq, ht⟩ := Prod.mk.inj h
    have hu := s.inj _ (near_host (mem_product.mp a.property).1)
      (near_host (mem_product.mp b.property).1) hq
    exact Subtype.ext (Prod.ext (Prod.ext hu (Prod.mk.inj ht).1) (Prod.mk.inj ht).2)

def treePin (hΔ : 0 < Δ) (hc : ∀ v, (C v).card ≤ Δ) (x : Site V h × Fin Y) :
    ↥(terminalNear C Δ Y x) ↪ Fin (terminalWidth Δ Y) :=
  rank (s.treeKey x) (by simpa using terminal_card C Δ Y hΔ hc x)

private theorem treeKey_maps {v : V} {w : W} (hs : s.Maps t v w)
    (x : Schedule.Address h) (i : Fin Y) (q : ↥(terminalNear C Δ Y ((v, x), i))) :
    ∃ r : ↥(terminalNear D Δ Y ((w, x), i)), s.treeKey ((v, x), i) q = t.treeKey ((w, x), i) r := by
  obtain ⟨z, hz, he⟩ := Maps.near s t hs x _ (mem_product.mp q.property).1
  exact ⟨⟨((z, q.val.1.2), q.val.2), mem_product.mpr ⟨hz, mem_univ _⟩⟩, Prod.ext he rfl⟩

theorem treePin_eq {v : V} {w : W} (hs : s.Maps t v w) (ht : t.Maps s w v)
    (hΔ : 0 < Δ) (hc : ∀ v, (C v).card ≤ Δ) (hd : ∀ w, (D w).card ≤ Δ)
    (x : Schedule.Address h) (i : Fin Y) (q : ↥(terminalNear C Δ Y ((v, x), i)))
    (r : ↥(terminalNear D Δ Y ((w, x), i))) (he : s.treeKey ((v, x), i) q = t.treeKey ((w, x), i) r) :
    s.treePin hΔ hc _ q = t.treePin hΔ hd _ r :=
  rank_eq (s.treeKey_maps t hs x i) (t.treeKey_maps s ht x i) he

end Chart
end Unification.OmegaNetworks.Assembly.History.Reset
end

section
/-! # Number of child host and neighbor address bits -/

namespace Unification.OmegaNetworks.Assembly.History.Reset.Child
open Packing
variable {F : Type} [Field F] {Y l : ℕ}

noncomputable def extra (P : Rotor F Y l) (Δ n : ℕ) := n + Nat.clog 2 (resetPositions P Δ)

noncomputable def width (D Y : ℕ) (full : Bool) := if full then Nat.clog 2 (4 + terminalWidth D Y) else 2

end Unification.OmegaNetworks.Assembly.History.Reset.Child
end

/-! # Common numbering of the output terminals for all reset groups -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Chart
open Packing Finset
open scoped Classical

variable {V W : Type} {C : V → Finset V} {D : W → Finset W} {h Y d : ℕ}

theorem partner_mem (sym : ∀ v w, w ∈ C v → v ∈ C w) (q : CoreContact C) (t : Bool) :
    unitEnds q (!t) ∈ C (unitEnds q t) := by
  cases t
  · exact q.property
  · exact sym _ _ q.property

theorem contact_ext (q r : CoreContact C) (t : Bool)
    (hq : unitEnds q t = unitEnds r t) (hr : unitEnds q (!t) = unitEnds r (!t)) : q = r := by
  cases t
  · exact Subtype.ext (Prod.ext hq hr)
  · exact Subtype.ext (Prod.ext hr hq)

abbrev Address := Σ i : ℕ, Cell i
abbrev PlugKey (d : ℕ) := Bool × Option (Fin (2 ^ d)) × Address × ℕ

def address {base : V → ℕ} (z : Link base (unitEnds (C := C))) : Address := ⟨_, z.2⟩

theorem address_inj {base : V → ℕ} {p q : Link base (unitEnds (C := C))}
    (he : p.1 = q.1) (hz : address p = address q) : p = q := Sigma.ext he (Sigma.mk.inj hz).2

variable (s : Chart C d) (sym : ∀ v w, w ∈ C v → v ∈ C w) {base : V → ℕ}
    (hb : ∀ v, base v ≤ h) (cap : CoreContact C → ℝ)

abbrev Ports (Y : ℕ) (x : Site V h) := Slots base unitEnds hb cap Y x

def plugKey (x : Site V h) : Ports hb cap Y x ↪ PlugKey d where
  toFun p := (p.1.val.2, s.label x.1 (unitEnds p.1.val.1.1 (!p.1.val.2)), address p.1.val.1, p.2.val)
  inj' := by
    rintro ⟨⟨⟨i, t⟩, hi⟩, a⟩ ⟨⟨⟨j, t'⟩, hj⟩, b⟩ he
    change (t, _, _, _) = (t', _, _, _) at he
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    obtain ⟨he, h⟩ := Prod.mk.inj he
    obtain ⟨h, h'⟩ := Prod.mk.inj h
    have hv : unitEnds i.1 t = x.1 := congrArg (fun z : Site V _ => z.1) hi
    have hw : unitEnds j.1 t = x.1 := congrArg (fun z : Site V _ => z.1) hj
    have hm : unitEnds i.1 (!t) = unitEnds j.1 (!t) := s.inj _
      (mem_insert_of_mem (hv ▸ partner_mem sym i.1 t)) (mem_insert_of_mem (hw ▸ partner_mem sym j.1 t)) he
    have := address_inj (contact_ext _ _ t (hv.trans hw.symm) hm) h
    subst j
    cases Fin.ext h'
    rfl

def plugs [Fintype V] (bound : ∀ x, Nonempty (Ports hb cap Y x ↪ Fin Y)) (x : Site V h) :
    Ports hb cap Y x ↪ Fin Y :=
  rank (s.plugKey sym hb cap x) (by simpa using Fintype.card_le_of_embedding (bound x).some)

variable (s' : Chart D d) (sym' : ∀ v w, w ∈ D v → v ∈ D w) {base' : W → ℕ}
    (hb' : ∀ v, base' v ≤ h) (cap' : CoreContact D → ℝ)

def Matches (base : V → ℕ) (base' : W → ℕ) (q : CoreContact C) (r : CoreContact D) :=
  ∀ b, base (unitEnds q b) = base' (unitEnds r b)

theorem Matches.depth {q : CoreContact C} {r : CoreContact D} (hm : Matches base base' q r) :
    contactDepth base unitEnds q = contactDepth base' unitEnds r :=
  congrArg₂ max (hm false) (hm true)

private theorem prefix_eq {i j k l : ℕ} (a : Cell k) (b : Cell l)
    (hi : i ≤ k) (hj : j ≤ l) (hk : i ≤ h) (hl : j ≤ h)
    (e : i = j) (f : (⟨k, a⟩ : Address) = ⟨l, b⟩) :
    (⟨⟨i, Nat.lt_succ_of_le hk⟩, ancestor hi a⟩ : Schedule.Address h) =
      ⟨⟨j, Nat.lt_succ_of_le hl⟩, ancestor hj b⟩ := by cases e; cases f; rfl

theorem Matches.site {z : Link base (unitEnds (C := C))} {z' : Link base' (unitEnds (C := D))}
    (hm : Matches base base' z.1 z'.1) (ha : address z = address z') (t : Bool) :
    (outLeaf base unitEnds hb z t).2 = (outLeaf base' unitEnds hb' z' t).2 :=
  prefix_eq z.2 z'.2 (le_contactDepth _ _ _ _) (le_contactDepth _ _ _ _) (hb _) (hb' _) (hm t) ha

def Reserves (base : V → ℕ) (base' : W → ℕ) (v : V) (w : W) : Prop :=
  ∀ (q : CoreContact C) t, unitEnds q t = v → ∃ r : CoreContact D,
    unitEnds r t = w ∧ s.label v (unitEnds q (!t)) = s'.label w (unitEnds r (!t)) ∧
    Matches base base' q r ∧ cap q = cap' r

theorem link_exists (z : Link base (unitEnds (C := C))) (c : CoreContact D)
    (hm : Matches base base' z.1 c) :
    ∃ z' : Link base' unitEnds, z'.1 = c ∧ address z = address z' := by
  exact ⟨⟨c, cast (congrArg Cell hm.depth) z.2⟩, rfl,
    Sigma.ext hm.depth (cast_heq _ _).symm⟩

theorem key_maps {v : V} {w : W} (hs : s.Reserves cap s' cap' base base' v w)
    (x : Schedule.Address h) (p : Ports hb cap Y (v, x)) :
    ∃ q : Ports hb' cap' Y (w, x), s.plugKey sym hb cap _ p = s'.plugKey sym' hb' cap' _ q := by
  obtain ⟨⟨⟨z, t⟩, hz⟩, i⟩ := p
  obtain ⟨c, hc, he, hm, hy⟩ := hs z.1 t (congrArg (fun z : Site V h => z.1) hz)
  obtain ⟨u, rfl, ha⟩ := link_exists z c hm
  have hloc : outLeaf base' unitEnds hb' u t = (w, x) :=
    Prod.ext hc ((Matches.site hb hb' hm ha t).symm.trans (congrArg Prod.snd hz))
  have hi : i.val < ⌈cap' u.1 * Y / 8⌉₊ := hy ▸ i.isLt
  exact ⟨⟨⟨(u, t), hloc⟩, ⟨i.val, hi⟩⟩, Prod.ext rfl (Prod.ext he (Prod.ext ha rfl))⟩

theorem plugs_eq [Fintype V] [Fintype W] {v : V} {w : W}
    (hs : s.Reserves cap s' cap' base base' v w) (ht : s'.Reserves cap' s cap base' base w v)
    (bound : ∀ x, Nonempty (Ports hb cap Y x ↪ Fin Y))
    (bound' : ∀ x, Nonempty (Ports hb' cap' Y x ↪ Fin Y))
    (x : Schedule.Address h) (p : Ports hb cap Y (v, x)) (q : Ports hb' cap' Y (w, x))
    (he : s.plugKey sym hb cap _ p = s'.plugKey sym' hb' cap' _ q) :
    s.plugs sym hb cap bound _ p = s'.plugs sym' hb' cap' bound' _ q :=
  rank_eq (s.key_maps sym hb cap s' sym' hb' cap' hs x)
    (s'.key_maps sym' hb' cap' s sym hb cap ht x) he

end Unification.OmegaNetworks.Assembly.History.Reset.Chart
end

/-!
# Testing exceptional contacts with local data

Capacity depends on one total over all blocks. Given that scalar,
testing a particular base reads only the loads in its own group.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Packing
open scoped Classical

variable {h a : ℕ} {ha : a ≤ h} {s : Cell a} {π : Equiv.Perm (Cell h)}

private def overfull (π : Equiv.Perm (Cell h)) (x : Cell h) {i k : ℕ} (hi : i ≤ h)
    (hk : i ≤ k) (cap : ℝ) (m : Cell h → ℝ) : Prop :=
  ∃ z : Cell k, ancestor hk z = ancestor hi (π x) ∧ cap < load m π k z

private theorem overfull_eq {x : Cell h} (hx : InGroup ha π s x)
    {i i' k k' : ℕ} (hi : i ≤ h) (hk : i ≤ k) (hi' : i' ≤ h) (hk' : i' ≤ k')
    (hm : a ≤ i) (e : i = i') (f : k = k')
    {c c' : ℝ} (hc : c = c') {m m' : Cell h → ℝ}
    (hw : ∀ y, InGroup ha π s y → m y = m' y) :
    overfull π x hi hk c m ↔ overfull π x hi' hk' c' m' := by
  subst i'; subst k'; subst c'
  unfold overfull
  apply exists_congr
  intro z
  by_cases hz : ancestor hk z = ancestor hi (π x)
  · have hs : ancestor (hm.trans hk) z = s := (congrArg (ancestor hm) hz).trans hx
    rw [load_eq ha π s hw (hm.trans hk) hs]
  · simp [hz]

variable {V W A A' : Type} {N : V → Finset V} {N' : W → Finset W}
  {d : V → V → ℕ} {d' : W → W → ℕ} {l : V → Cell h → ℝ} {l' : W → Cell h → ℝ}
  {v : V} {w : W} {base : V → ℕ} {base' : W → ℕ}
  {ends : A → Bool → V} {ends' : A' → Bool → W}
  {y : A → Cell h → ℝ} {y' : A' → Cell h → ℝ} {g g' : ℝ}

private def pressure (N : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ)
    (π : Equiv.Perm (Cell h)) (v : V) {i : ℕ} (hi : i ≤ h) (x : Cell h) : Prop :=
  Spread N (fun p q => 8 * d p q) (High l π) v i (ancestor hi (π x))

private theorem failed_iff (hb : ∀ v, base v ≤ h) (x : Cell h) :
    BadBase N d base (contactDepth base ends) (contactEnd base ends) l y g π (prefixSite base hb π (v, x)) ↔
      pressure N d l π v (hb v) x ∨ ∃ c t, ends c t = v ∧
        overfull π x (hb (ends c t)) (le_contactDepth base ends c t)
          (mean (y c) (contactDepth base ends c) + 1 / g) (y c) := by
  unfold BadBase prefixSite pressure
  apply or_congr_right
  constructor
  · rintro ⟨⟨c, z⟩, t, hc, he⟩
    have hv : ends c t = v := congrArg Sigma.fst he
    subst v
    exact ⟨c, t, rfl, z, eq_of_heq (Sigma.mk.inj he).2, hc⟩
  · rintro ⟨c, t, rfl, z, he, hc⟩
    exact ⟨⟨c, z⟩, t, hc, congrArg (Sigma.mk (ends c t)) he⟩

/-- Match the incident contacts and their multiplicities at every block
in the group, as well as their aggregate capacities. -/
def Contacts (ha : a ≤ h) (π : Equiv.Perm (Cell h)) (s : Cell a)
    (base : V → ℕ) (ends : A → Bool → V) (y : A → Cell h → ℝ) (cap : A → ℝ)
    (base' : W → ℕ) (ends' : A' → Bool → W) (y' : A' → Cell h → ℝ) (cap' : A' → ℝ)
    (v : V) (w : W) : Prop :=
  ∀ c t, ends c t = v → ∃ c', ends' c' t = w ∧
    contactDepth base ends c = contactDepth base' ends' c' ∧ cap c = cap' c' ∧
    ∀ x, InGroup ha π s x → y c x = y' c' x

private theorem pressure_mono {R : ℕ → V → W → Prop}
    (hf : Forward ha π s R N N' (fun v w => 8 * d v w) (fun v w => 8 * d' v w) l l')
    (hr : R 0 v w) {i i' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h) (ho : a ≤ i) (he : i = i')
    {x : Cell h} (hx : InGroup ha π s x) (p : pressure N d l π v hi x) :
    pressure N' d' l' π w hi' x := by
  subst i'
  exact hf.spread p hr ho hx

theorem Forward.failed {R : ℕ → V → W → Prop}
    (hf : Forward ha π s R N N' (fun v w => 8 * d v w) (fun v w => 8 * d' v w) l l')
    (hr : R 0 v w) (ho : a ≤ base v) (he : base v = base' w) (hb : ∀ v, base v ≤ h)
    (hb' : ∀ w, base' w ≤ h) (hc : Contacts ha π s base ends y
      (fun c => mean (y c) (contactDepth base ends c) + 1 / g) base' ends' y'
      (fun c' => mean (y' c') (contactDepth base' ends' c') + 1 / g') v w)
    {x : Cell h} (hx : InGroup ha π s x) :
    BadBase N d base (contactDepth base ends) (contactEnd base ends) l y g π (prefixSite base hb π (v, x)) →
      BadBase N' d' base' (contactDepth base' ends') (contactEnd base' ends') l' y' g' π
        (prefixSite base' hb' π (w, x)) := by
  rw [failed_iff, failed_iff]
  rintro (hp|⟨c, t, rfl, hc'⟩)
  · exact .inl (pressure_mono hf hr _ _ ho he hx hp)
  · obtain ⟨c', rfl, he', hcap, hy⟩ := hc c t rfl
    exact .inr ⟨c', t, rfl, (overfull_eq hx _ _ _ _ ho he he' hcap hy).mp hc'⟩

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-!
# A reset route determined by the names at one base

The search space is independent of the ambient types of occurrences
and contacts. Relabelling those types without changing the local data
preserves the entire chosen schedule.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Dispatch

open Classical
variable {P Q A B O : Type} [Fintype P] [Fintype Q] [Fintype A] [Fintype B]
  {Y w : ℕ}

structure Route (Y w : ℕ) where
  terminal : ℕ → Fin Y
  layers : ℕ
  config : ℕ → Equiv.Perm (Fin Y)
  lane : ℕ → ℕ × Fin w

structure Site (P A : Type) (Y : ℕ) where
  occurrence : P → ℕ
  contact : A → ℕ
  load : P → ℝ
  input : A → ℕ
  output : A → Fin Y

structure RouteOK (D : Site P A Y) (u : ℝ) (s : Route Y w) : Prop where
  load : ∀ i, (∑ t, if s.terminal (D.occurrence t) = i then D.load t else 0) * Y ≤ 3
  cost : (s.layers : ℝ) * Y * w * u ≤ 10
  empty : IsEmpty A → s.layers = 0
  bound : ∀ a, (s.lane (D.contact a)).1 < s.layers
  route : ∀ a, s.config (s.lane (D.contact a)).1 (s.terminal (D.input a)) = D.output a
  input : Function.Injective (fun a => (s.terminal (D.input a), s.lane (D.contact a)))
  output : Function.Injective (fun a => (D.output a, s.lane (D.contact a)))

variable [NeZero Y] [NeZero w]

instance : Nonempty (Route Y w) := ⟨⟨fun _ => 0, 0, fun _ => .refl _, fun _ => (0, 0)⟩⟩

def route (D : Site P A Y) (w : ℕ) [NeZero w] (u : ℝ) : Route Y w :=
  epsilon (RouteOK D u)

structure Match (D : Site P A Y) (D' : Site Q B Y) (e : P ≃ Q) (f : A ≃ B) : Prop where
  occurrence : ∀ t, D'.occurrence (e t) = D.occurrence t
  contact : ∀ a, D'.contact (f a) = D.contact a
  load : ∀ t, D'.load (e t) = D.load t
  input : ∀ a, D'.input (f a) = D.input a
  output : ∀ a, D'.output (f a) = D.output a

omit [Fintype P] [Fintype Q] [Fintype A] [Fintype B] [NeZero Y] in
theorem Match.symm {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) : Match D' D e.symm f.symm := by
  constructor
  · intro t; rw [← h.occurrence, Equiv.apply_symm_apply]
  · intro t; rw [← h.contact, Equiv.apply_symm_apply]
  · intro t; rw [← h.load, Equiv.apply_symm_apply]
  · intro t; rw [← h.input, Equiv.apply_symm_apply]
  · intro t; rw [← h.output, Equiv.apply_symm_apply]

omit [NeZero Y] [NeZero w] [Fintype A] [Fintype B] in
private theorem Match.map {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) {u : ℝ} {s : Route Y w} (hs : RouteOK D' u s) : RouteOK D u s := by
  refine ⟨?_, hs.cost, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := hs.load i
    rw [← e.sum_comp] at this
    simpa only [h.occurrence, h.load] using this
  · intro he
    exact hs.empty ⟨fun b => he.false (f.symm b)⟩
  · intro a
    simpa only [h.contact] using hs.bound (f a)
  · intro a
    simpa only [h.contact, h.input, h.output] using hs.route (f a)
  · simpa only [Function.comp_def, h.contact, h.input] using hs.input.comp f.injective
  · simpa only [Function.comp_def, h.contact, h.output] using hs.output.comp f.injective

omit [Fintype A] [Fintype B] in
theorem route_eq {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) (u : ℝ) : route D w u = route D' w u := by
  unfold route
  congr 1
  exact funext fun _ => propext ⟨h.symm.map, h.map⟩

theorem route_ok (src : A → P) (dst : A → O) (out : O ↪ Fin Y) (l : P → ℝ)
    (on : P → ℕ) (en : A → ℕ) (hp : Function.Injective on) (ha : Function.Injective en)
    (u : ℝ) (hu : 0 < u) (ho : (Y : ℝ) ^ 2 * w * u ≤ 1)
    (ht : ∑ t, l t ≤ 2) (hi : ∀ t, 0 ≤ l t ∧ l t * Y ≤ 1)
    (hs : ∀ t, (∑ a, if src a = t then u else 0) ≤ l t)
    (hd : ∀ o, (∑ a, if dst a = o then u else 0) * Y ≤ 9) :
    let D := Site.mk on en l (on ∘ src) (out ∘ dst)
    RouteOK D u (route D w u) := by
  intro D
  apply epsilon_spec
  obtain ⟨p, k, σ, t, hp', hk, hσ, hin, hout⟩ :=
    route_good_base (NeZero.pos Y) (NeZero.pos w) u hu ho src dst out l ht hi hs hd
  let lane (v : Fin k × Fin w) := (v.1.val, v.2)
  have hlane : Function.Injective lane := fun _ _ h =>
    Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  let z : Route Y w := {
    terminal := Function.extend on p (fun _ => 0)
    layers := if Nonempty A then k else 0
    config := fun j => if hj : j < k then σ ⟨j, hj⟩ else .refl _
    lane := Function.extend en (lane ∘ t) (fun _ => (0, 0))
  }
  have pt v : z.terminal (on v) = p v := hp.extend_apply p (fun _ => 0) v
  have lt a : z.lane (en a) = lane (t a) := ha.extend_apply (lane ∘ t) (fun _ => (0, 0)) a
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [D, pt] using hp'
  · by_cases h : Nonempty A <;> simp [z, h, hk]
  · intro h; simp [z, not_nonempty_iff.mpr h]
  · intro a
    rw [show D.contact a = en a from rfl, lt]
    simp [z, lane, show Nonempty A from ⟨a⟩]
  · intro a
    simp only [D, Function.comp_apply, pt, lt]
    simpa [z, lane] using hσ a
  · intro a b h
    apply hin
    simpa only [D, Function.comp_apply, pt, lt, Prod.mk.injEq, hlane.eq_iff] using h
  · intro a b h
    apply hout
    simpa only [D, Function.comp_apply, lt, Prod.mk.injEq, hlane.eq_iff] using h

end Unification.OmegaNetworks.Packing.Dispatch
end

/-!
# Assigning reserved link slots by local names

Choose a function on natural numbers. Its feasibility predicate depends
only on the named units of one link and that link's capacity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Dispatch

open Finset Classical
variable {A A' U W : Type} [Fintype A] [Fintype A']

def SlotOK (name : A → ℕ) (c : ℝ) (Y : ℕ) (u : ℝ) (slots : ℕ → ℕ) : Prop :=
  (∀ a, slots (name a) < ⌈c * Y / 8⌉₊) ∧
    ∀ k, (∑ a, if slots (name a) = k then u else 0) * Y ≤ 9

def slotCode (name : A → ℕ) (c : ℝ) (Y : ℕ) (u : ℝ) : ℕ → ℕ :=
  epsilon (SlotOK name c Y u)

theorem slotCode_eq (name : A → ℕ) (name' : A' → ℕ) (c c' : ℝ) (Y : ℕ) (u : ℝ)
    (e : A ≃ A') (he : ∀ a, name' (e a) = name a) (hc : c' = c) :
    slotCode name' c' Y u = slotCode name c Y u := by
  subst c'
  unfold slotCode
  congr 1
  funext f
  apply propext
  unfold SlotOK
  rw [e.surjective.forall (p := fun a => f (name' a) < ⌈c * Y / 8⌉₊)]
  have hs (k : ℕ) : (∑ a, if f (name' a) = k then u else 0) =
      ∑ a, if f (name a) = k then u else 0 := by
    rw [← e.sum_comp]
    simp only [he]
  simp only [he, hs]

theorem slotCode_ok (name : A → ℕ) (hinj : Function.Injective name)
    {c u : ℝ} {Y : ℕ} (hY : 0 < Y) (hu : 0 < u) (he : u * Y ≤ 1)
    (h : ∑ _ : A, u ≤ c) : SlotOK name c Y u (slotCode name c Y u) := by
  apply epsilon_spec
  obtain ⟨s, hs, ht⟩ := delivery_slots (fun _ : A => ()) (fun _ => c) Y hY u hu he
    (fun _ => by simpa using h)
  refine ⟨Function.extend name s (fun _ => 0), ?_⟩
  simp only [SlotOK, hinj.extend_apply]
  exact ⟨hs, fun k => by simpa using ht () k⟩

abbrev LinkFiber (good : U → Prop) (edge : U → W) (i : W) := {a : {a // good a} // edge a.val = i}

variable [Fintype U] (good : U → Prop) (edge : U → W) (cap : W → ℝ) (Y : ℕ) (u : ℝ) (ln : U → ℕ)

def slotsAt (i : W) :=
  slotCode (fun a : LinkFiber good edge i => ln a.val.val) (cap i) Y u

theorem assign_slots (hY : 0 < Y) (hu : 0 < u) (he : u * Y ≤ 1)
    (hi : ∀ i, Function.Injective (fun a : LinkFiber good edge i => ln a.val.val))
    (hd : ∀ i, push edge (fun a => if good a then u else 0) i ≤ cap i) :
    ∃ slot : ∀ a : {a // good a}, Fin ⌈cap (edge a.val) * Y / 8⌉₊,
      (∀ a, (slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val)) ∧
      (∀ i k, (∑ a : {a // good a}, if edge a.val = i ∧ (slot a).val = k then u else 0) * Y ≤ 9) := by
  have ht (i : W) : ∑ _ : LinkFiber good edge i, u ≤ cap i := by
    apply le_trans _ (hd i)
    rw [sub_sum (fun a : {a // good a} => edge a.val = i) (fun _ => u),
      sub_sum good (fun a => if edge a = i then u else 0)]
    unfold push
    apply sum_le_sum
    intro a _
    dsimp only
    split_ifs <;> rfl
  have hs (i : W) := slotCode_ok _ (hi i) hY hu he (ht i)
  let f := slotsAt good edge cap Y u ln
  let s (a : {a // good a}) : Fin ⌈cap (edge a.val) * Y / 8⌉₊ :=
    ⟨f (edge a.val) (ln a.val), (hs (edge a.val)).1 ⟨a, rfl⟩⟩
  refine ⟨s, fun _ => rfl, fun i k => ?_⟩
  have hb := (hs i).2 k
  change (∑ a : LinkFiber good edge i, if f i (ln a.val.val) = k then u else 0) * Y ≤ 9 at hb
  rw [sub_sum (fun a : {a // good a} => edge a.val = i)
    (fun a => if f i (ln a.val) = k then u else 0)] at hb
  convert hb using 2
  apply sum_congr rfl
  intro a _
  by_cases ha : edge a.val = i <;> simp [ha, s]

end Unification.OmegaNetworks.Packing.Dispatch
end

/-! # A reset delivery determined entirely by named local data -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Dispatch

open Classical Finset
variable {P U X W : Type} [Fintype P] [Fintype U] {Y w : ℕ}
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}

abbrev Base (leaf : P → X) (x : X) := {p // leaf p = x}

private def siteData
    (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Site (Base leaf x) (GoodEnd leaf point good x) Y :=
  ⟨fun t => on t.val, fun q => en q.val.1.val q.val.2, fun t => l t.val,
   fun q => on (point q.val.1.val q.val.2),
   fun q => out x (portOf leaf point good edge outLeaf cap Y agree slot q)⟩

def site (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Site (Base leaf x) (GoodEnd leaf point good x) Y :=
  siteData m.agree m.slot out l on en x

variable [NeZero Y] [NeZero w]

def schedule (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Route Y w :=
  route (site m on en x) w u

structure Local (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ) : Prop where
  slot_eq : ∀ a, (m.slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val)
  terminal_eq : ∀ x (t : Base leaf x), m.terminal t.val = (schedule m on en x).terminal (on t.val)
  layers_eq : ∀ x, m.layers x = (schedule m on en x).layers
  config_eq : ∀ x i, m.config x i = (schedule m on en x).config i.val
  lane_eq : ∀ x q, ((m.lane x q).1.val, (m.lane x q).2) =
    (schedule m on en x).lane (en q.val.1.val q.val.2)

private theorem assemble (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ)
    (hslot : ∀ a, (slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val))
    (hs : ∀ x,
      let T := siteData agree slot out l on en x
      RouteOK T u (route T w u)) :
    ∃ m : Delivery leaf point good edge outLeaf cap Y w out l u, Local m ln on en := by
  let T := siteData agree slot out l on en
  let v x := route (T x) w u
  have hv (x) : RouteOK (T x) u (v x) := hs x
  let t (p : P) := (v (leaf p)).terminal (on p)
  let E := GoodEnd leaf point good
  let raw x (q : E x) := (v x).lane ((T x).contact q)
  let j (x : X) (q : E x) : Fin (v x).layers × Fin w :=
    (⟨(raw x q).1, (hv x).bound q⟩, (raw x q).2)
  have ht x (a : Base leaf x) : t a.val = (v x).terminal (on a.val) := by
    unfold t; rw [a.property]
  have he x (q : E x) : t (point q.val.1.val q.val.2) = (v x).terminal ((T x).input q) :=
    ht x ⟨_, q.property⟩
  let m : Delivery leaf point good edge outLeaf cap Y w out l u := {
    agree := agree
    slot := slot
    terminal := t
    layers := fun x => (v x).layers
    config := fun x i => (v x).config i.val
    lane := j
    load := by
      intro x i
      have h := (hv x).load i
      change (∑ a : Base leaf x, if (v x).terminal (on a.val) = i then l a.val else 0) * Y ≤ 3 at h
      simp_rw [← ht x] at h
      rw [sub_sum (fun p => leaf p = x) (fun p => if t p = i then l p else 0)] at h
      simpa only [push, Prod.mk.injEq, ite_and] using h
    cost := fun x => (hv x).cost
    empty := fun x => (hv x).empty
    routes := fun x q => by rw [he]; exact (hv x).route q
    input := fun x => by
      intro a b h
      apply (hv x).input
      simp only [he, Prod.mk.injEq] at h
      exact Prod.ext h.1 (congrArg (fun p : Fin (v x).layers × Fin w => (p.1.val, p.2)) h.2)
    output := fun x => by
      intro a b h
      apply (hv x).output
      obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext ha (congrArg (fun p : Fin (v x).layers × Fin w => (p.1.val, p.2)) hb)
  }
  exact ⟨m, hslot, ht, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The locations of every slot, terminal and layer are selected from
the local names and data alone. -/
theorem deliver (leaf : P → X) (point : U → Bool → P) (good : U → Prop)
    (edge : U → W) (outLeaf : W → Bool → X) (cap : W → ℝ) (Y w : ℕ) [NeZero Y] [NeZero w]
    (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ) (u : ℝ)
    (hY : 0 < Y) (hw : 0 < w) (hu : 0 < u) (overhead : (Y : ℝ) ^ 2 * w * u ≤ 1)
    (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (total : ∀ x, push leaf l x ≤ 2) (item : ∀ p, 0 ≤ l p ∧ l p * Y ≤ 1)
    (hs : ∀ p, push (Function.uncurry point) (fun _ => u) p ≤ l p)
    (hd : ∀ i, push edge (fun a => if good a then u else 0) i ≤ cap i)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ)
    (hl : ∀ i, Function.Injective (fun a : LinkFiber good edge i => ln a.val.val))
    (ho : ∀ x, Function.Injective (fun t : Base leaf x => on t.val))
    (he : ∀ x, Function.Injective (fun q : GoodEnd leaf point good x => en q.val.1.val q.val.2)) :
    ∃ m : Delivery leaf point good edge outLeaf cap Y w out l u, Local m ln on en := by
  have hunit : u * Y ≤ 1 := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right ?_ hu.le).trans overhead
    exact_mod_cast (Nat.le_pow (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_right (Y ^ 2) hw)
  obtain ⟨slot, hslot, hb⟩ := assign_slots good edge cap Y u ln hY hu hunit hl hd
  refine assemble agree slot ln on en hslot (fun x => ?_)
  let src (q : GoodEnd leaf point good x) : Base leaf x := ⟨point q.val.1.val q.val.2, q.property⟩
  let dst := portOf leaf point good edge outLeaf cap Y agree slot (x := x)
  have hbound := delivery_bound leaf point good edge outLeaf cap Y l u hu agree slot hs hb x
  exact route_ok src dst (out x) (fun t => l t.val) _ _ (ho x) (he x) u hu overhead
    ((sub_sum _ _).le.trans (total x)) (fun t => item t.val) hbound.1 hbound.2

end Unification.OmegaNetworks.Packing.Dispatch
end

/-! # Comparing the chosen slots and routes of two local deliveries -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Dispatch

open Classical
variable {P U X W Q V Z K : Type} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  {Y w : ℕ} [NeZero Y] [NeZero w] {u : ℝ}
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ}
  {leaf' : Q → Z} {point' : V → Bool → Q} {good' : V → Prop}
  {edge' : V → K} {outLeaf' : K → Bool → Z} {cap' : K → ℝ}
  {out' : ∀ x, Port outLeaf' cap' Y x ↪ Fin Y} {l' : Q → ℝ}
  {m : Delivery leaf point good edge outLeaf cap Y w out l u}
  {m' : Delivery leaf' point' good' edge' outLeaf' cap' Y w out' l' u}
  {ln : U → ℕ} {on : P → ℕ} {en : U → Bool → ℕ}
  {ln' : V → ℕ} {on' : Q → ℕ} {en' : V → Bool → ℕ}
  (hm : Local m ln on en) (hm' : Local m' ln' on' en')

include hm hm' in
theorem Local.slot_congr {i : W} {j : K} (e : LinkFiber good edge i ≃ LinkFiber good' edge' j)
    (h : ∀ a, ln' (e a).val.val = ln a.val.val) (hc : cap i = cap' j)
    (a : LinkFiber good edge i) : (m.slot a.val).val = (m'.slot (e a).val).val := by
  have he : slotsAt good' edge' cap' Y u ln' j = slotsAt good edge cap Y u ln i :=
    slotCode_eq _ _ _ _ _ _ e h hc.symm
  rw [hm.slot_eq, hm'.slot_eq, a.property, (e a).property, he, h]

variable {x : X} {y : Z} {e : Base leaf x ≃ Base leaf' y}
  {f : GoodEnd leaf point good x ≃ GoodEnd leaf' point' good' y}

structure Aligned (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (m' : Delivery leaf' point' good' edge' outLeaf' cap' Y w out' l' u)
    (e : Base leaf x ≃ Base leaf' y) (f : GoodEnd leaf point good x ≃ GoodEnd leaf' point' good' y) :
    Prop where
  terminal : ∀ p : Base leaf x, m.terminal p.val = m'.terminal (e p).val
  layers : m.layers x = m'.layers y
  config : ∀ (i : Fin (m.layers x)) (j : Fin (m'.layers y)), i.val = j.val → m.config x i = m'.config y j
  lane : ∀ q, ((m.lane x q).1.val, (m.lane x q).2) = ((m'.lane y (f q)).1.val, (m'.lane y (f q)).2)

omit [Fintype U] [Fintype V] in
theorem schedule_eq (h : Match (site m on en x) (site m' on' en' y) e f) :
    schedule m on en x = schedule m' on' en' y := route_eq h u

include hm hm' in
theorem Local.compare (h : Match (site m on en x) (site m' on' en' y) e f) :
    Aligned m m' e f := by
  have hh := schedule_eq h
  constructor
  · intro p
    have he : on' (e p).val = on p.val := h.occurrence p
    rw [hm.terminal_eq x p, hm'.terminal_eq y (e p), hh, he]
  · rw [hm.layers_eq, hm'.layers_eq, hh]
  · intro i j he
    rw [hm.config_eq, hm'.config_eq, hh, he]
  · intro q
    have he : en' (f q).val.1.val (f q).val.2 = en q.val.1.val q.val.2 := h.contact q
    rw [hm.lane_eq, hm'.lane_eq, hh, he]

/-- Identify two sets of objects by common injective keys. -/
theorem equivalent {I J T : Type} (k : I → T) (l : J → T)
    (hk : Function.Injective k) (hl : Function.Injective l)
    (fwd : ∀ i, ∃ j, k i = l j) (bwd : ∀ j, ∃ i, l j = k i) :
    ∃ e : I ≃ J, ∀ i, l (e i) = k i := by
  choose e he using fwd
  have hi : Function.Injective e := fun i j h => hk (by rw [he, he, h])
  have hs : Function.Surjective e := by
    intro j
    obtain ⟨i, h⟩ := bwd j
    exact ⟨i, hl ((he i).symm.trans h.symm)⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, fun i => (he i).symm⟩

end Unification.OmegaNetworks.Packing.Dispatch
end

/-!
# Local identifiers for the reset election

Within a single leaf the old block and stub determine the incident
unit. A reserved link can therefore use the outgoing stub to choose
the same lane at both of its endpoints.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h u a k Δ D : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj}
  (p : S.Posting r G) (hu : 0 < u)
  {l : G.V → Cell h → ℝ} {v g ε : ℝ}

abbrev demands (G : HostNet F L h u) := coreDemands G.ix G.edge

variable (Z : Schedule (demands G) G.N (resetDelay G.C Δ D) a k l v g ε)

def occName (p : G.V × Cell h) : ℕ := (cellIndex h p.2).val

def endName (i : G.E) (t : Bool) := Encodable.encode (cellIndex h (G.ix i), p.stub i t, t)

def linkName (i : G.E) := endName p i false

omit [Field F] in
theorem occName_inj (x : Site G.V h) :
    Function.Injective (fun z : {q // Z.leaf q = x} => occName (G := G) z.val) := by
  intro t r he
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : Site G.V h => z.1) (t.property.trans r.property.symm))
    ((cellIndex h).injective (Fin.ext he))

omit [Field F] in
theorem point_side (i : G.E) (t : Bool) : ((demands G).point i t).1 = Scheme.side G i t := by
  cases t <;> rfl

include hu

theorem endName_inj (x : Site G.V h) :
    Function.Injective (fun z : GoodEnd Z.leaf (demands G).point Z.good x =>
      endName p z.val.1.val z.val.2) := by
  rintro ⟨⟨⟨i, hi⟩, t⟩, h₁⟩ ⟨⟨⟨j, hj⟩, t'⟩, h₂⟩ he
  obtain ⟨hb, hs⟩ := Prod.mk.inj (Encodable.encode_injective he)
  obtain ⟨hs, rfl⟩ := Prod.mk.inj hs
  have hh : ((demands G).point i t).1 = ((demands G).point j t).1 :=
    congrArg (fun z : Site G.V h => z.1) (h₁.trans h₂.symm)
  rw [point_side, point_side] at hh
  have := p.stub_unique hu i j t hh ((cellIndex h).injective hb) hs
  subst j
  rfl

theorem linkName_inj (z : Link Z.base (demands G).ends) :
    Function.Injective (fun i : {q : {e // Z.good e} // Z.link q.val = z} => linkName p i.val.val) := by
  intro i j he
  obtain ⟨hb, hs⟩ := Prod.mk.inj (Encodable.encode_injective he)
  have hh : G.src i.val.val = G.src j.val.val :=
    congrArg (fun q => q.1.val.1) (i.property.trans j.property.symm)
  exact Subtype.ext (Subtype.ext (p.stub_unique hu _ _ false hh
    ((cellIndex h).injective hb) (Prod.mk.inj hs).1))

end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # A normalized schedule and its deterministic reset delivery -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset

open Packing Coloring
open scoped Classical

structure Setup {F : Type} [Field F] (S : Scheme F) (h u a Δ D Y w : ℕ) (B' : ℝ) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L h u
  r : S.format.obj
  post : S.Posting r G
  chart : Chart G.C S.d
  k : ℕ
  g : ℝ
  ε : ℝ
  Z : Schedule (demands G) G.N (resetDelay G.C Δ D) a k
    (fun v i => G.load v i / B') ((u : ℝ) / B') g ε
  bound : ∀ x, Nonempty (Chart.Ports (relHi a Z.depth) Z.capacity Y x ↪ Fin Y)
  hu : 0 < u
  hB : 0 < B'
  hΔ : 0 < Δ
  deg : ∀ v, (G.C v).card ≤ Δ
  space : Y ^ 2 * w ≤ 2 ^ k
  unit : (u : ℝ) / B' ≤ 1 / (2 : ℝ) ^ k

attribute [instance] Setup.finite

namespace Setup
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B')

def plugs : U.Z.Plugs Y := U.chart.plugs U.G.cs (relHi a U.Z.depth) U.Z.capacity U.bound

def pins (x : Site U.G.V (h - a) × Fin Y) := U.chart.treePin U.hΔ U.deg x

variable [NeZero Y] [NeZero w]

private theorem exists_local :
    ∃ v : U.Z.Dispatch U.plugs w, Dispatch.Local v (linkName U.post) (occName (G := U.G))
      (endName U.post) := by
  have hspace : (Y : ℝ) ^ 2 * w ≤ (2 : ℝ) ^ U.k := by exact_mod_cast U.space
  have hY : (Y : ℝ) ≤ (2 : ℝ) ^ U.k := hspace.trans' (by
    exact_mod_cast (Nat.le_pow (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_right (Y ^ 2) (NeZero.pos w)))
  have ho : (Y : ℝ) ^ 2 * w * ((u : ℝ) / B') ≤ 1 :=
    (mul_le_mul_of_nonneg_right hspace U.Z.width.le).trans
      (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp U.unit)
  apply Dispatch.deliver _ _ _ _ _ _ _ _ _ _ _ (NeZero.pos Y) (NeZero.pos w) U.Z.width ho
    U.Z.routes U.Z.at_leaf
  · rintro ⟨v, x⟩
    obtain ⟨hl, hh⟩ := U.Z.sizes v x
    exact ⟨hl, (mul_le_mul_of_nonneg_left hY hl).trans ((le_div_iff₀ (by positivity)).mp hh)⟩
  · exact fun p => U.Z.mass p.1 p.2
  · exact U.Z.at_link
  · exact linkName_inj U.post U.hu U.Z
  · exact occName_inj U.Z
  · exact endName_inj U.post U.hu U.Z

def delivery : U.Z.Dispatch U.plugs w := U.exists_local.choose

theorem local_delivery : Dispatch.Local U.delivery (linkName U.post)
    (occName (G := U.G)) (endName U.post) := U.exists_local.choose_spec

end Setup
end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Agreement of reset inputs at two hosts within one mixer group -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (σ : Cell a) (v : U.G.V) (z : V.G.V)

abbrev contact (e : U.G.E) : CoreContact U.G.C := (demands U.G).contact e

theorem ends (e : U.G.E) (t : Bool) : unitEnds (U.contact e) t = Scheme.side U.G e t :=
  point_side e t

structure Related (t : Bool) (e : U.G.E) (f : V.G.E) : Prop where
  ix : U.G.ix e = V.G.ix f
  stub : ∀ b, U.post.stub e b = V.post.stub f b
  label : U.chart.label v (Scheme.side U.G e (!t)) = V.chart.label z (Scheme.side V.G f (!t))

def Maps := ∀ e t, U.Z.good e → U.Z.group (U.G.ix e) = σ → Scheme.side U.G e t = v →
  ∃ f, V.Z.good f ∧ Scheme.side V.G f t = z ∧ Related U V v z t e f

structure Agree : Prop where
  mix : U.Z.π = V.Z.π
  leaf : ∀ j, U.Z.group j = σ → (U.Z.leaf (v, j)).2 = (V.Z.leaf (z, j)).2
  load : ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j
  reserves : U.chart.Reserves U.Z.capacity V.chart V.Z.capacity U.Z.base V.Z.base v z
  reserves' : V.chart.Reserves V.Z.capacity U.chart U.Z.capacity V.Z.base U.Z.base z v
  fwd : Maps U V σ v z
  bwd : Maps V U σ z v

variable {U V σ v z} {t : Bool} {e : U.G.E} {f : V.G.E}

theorem Related.symm (r : Related U V v z t e f) : Related V U z v t f e :=
  ⟨r.ix.symm, fun b => (r.stub b).symm, r.label.symm⟩

theorem Related.name (r : Related U V v z t e f) (b : Bool) :
    endName U.post e b = endName V.post f b := by rw [endName, endName, r.ix, r.stub]

theorem Agree.group (c : Agree U V σ v z) (j : Cell h) : U.Z.group j = V.Z.group j := by
  unfold Schedule.group
  rw [c.mix]

theorem Agree.symm (c : Agree U V σ v z) : Agree V U σ z v :=
  ⟨c.mix.symm, fun j hj => (c.leaf j ((c.group j).trans hj)).symm,
   fun j hj => (c.load j ((c.group j).trans hj)).symm, c.reserves', c.reserves, c.bwd, c.fwd⟩

theorem Agree.relative (c : Agree U V σ v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity (relBase a U.Z.base) (relBase a V.Z.base) v z := by
  intro q t ht
  obtain ⟨q', h₁, h₂, h₃, h₄⟩ := c.reserves q t ht
  exact ⟨q', h₁, h₂, fun i => congrArg (· - a) (h₃ i), h₄⟩

theorem unique_contact {x y : CoreContact U.G.C} (hx : unitEnds x t = v) (hy : unitEnds y t = v)
    (he : U.chart.label v (unitEnds x (!t)) = U.chart.label v (unitEnds y (!t))) : x = y := by
  apply Chart.contact_ext _ _ t (hx.trans hy.symm)
  exact U.chart.inj _ (Finset.mem_insert_of_mem (hx ▸ Chart.partner_mem U.G.cs x t))
    (Finset.mem_insert_of_mem (hy ▸ Chart.partner_mem U.G.cs y t)) he

theorem Agree.contact (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.Matches U.Z.base V.Z.base (U.contact e) (V.contact f) ∧
      U.Z.capacity (U.contact e) = V.Z.capacity (V.contact f) := by
  obtain ⟨q, hq, hn, hd, hc⟩ := c.reserves (U.contact e) t ((U.ends e t).trans he)
  have h : q = V.contact f := by
    apply unique_contact hq ((V.ends f t).trans hf)
    rw [← hn, U.ends, V.ends]
    exact r.label
  subst q
  exact ⟨hd, hc⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # The scheduled reset uses the local pin and delivery elections -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (c : ℝ)

structure Fits : Prop where
  upper : Δ ≤ D
  full : ∀ v, (U.G.N v).card ≤ D
  nonneg : 0 ≤ c
  cost : (Fintype.card R.E : ℝ) ≤ c * Y * w
  small : Detour.steps (terminalWidth Δ Y) * U.ε ≤ 1

variable [NeZero Y] [NeZero w] {c}

def result (fits : U.Fits R c) :
    ResetResult F a U.G.N U.G.src U.G.dst U.G.ix U.G.load u B' (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y) :=
  (U.Z.result U.delivery R (NeZero.pos Y) (NeZero.pos w) U.hΔ fits.upper U.G.ns U.G.cs U.G.sub
    fits.full U.pins c fits.nonneg fits.cost fits.small).unscale U.hB

abbrev graph (fits : U.Fits R c) := U.G.afterReset (U.result R fits)

theorem bounds (fits : U.Fits R c) {σ : ℝ} (slack : B' * (Fintype.card U.G.V * 2 ^ a : ℕ) ≤ σ) :
    let Q := U.graph R fits
    (∀ x y, Q.diagram.eval x y = U.G.diagram.eval x y) ∧
    Fintype.card Q.V ≤ resetPositions R Δ * 2 ^ (h - a) * Fintype.card U.G.V ∧
    Q.Bounded 3 (3 + terminalWidth D Y) (89 * B') ∧
    Q.X ≤ resetWidth c w * (σ + 2 * U.G.X + 2 * U.L.Z) ∧ U.G.Preserves Q ∧
    Q.mass = U.G.mass + 2 * U.G.X ∧ U.G.Tracks Q (resetPositions R Δ + 1) := by
  let q := U.result R fits
  exact ⟨q.eval_contract _, q.positions, U.G.afterReset_spec q
    (by unfold resetWidth; have := fits.nonneg; positivity) slack⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-!
# Agreement through a bounded reset neighborhood

Neighbor names and capacities are shared across groups. Occurrence
labels and unit counts are needed only inside the current group.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B')

abbrev Relation := ℕ → U.G.V → V.G.V → Prop

abbrev flip {U V : Setup S h u a Δ D Y w B'} (R : Relation U V) : Relation V U := fun k x y => R k y x

abbrev amount := (demands U.G).amounts ((u : ℝ) / B')
abbrev score (x : U.G.V) (j : Cell h) := U.G.load x j / B'
abbrev delay := resetDelay U.G.C Δ D

include U in
theorem groups : a ≤ h := (Nat.le_add_right _ _).trans U.Z.block

variable (σ : Cell a) (R : Relation U V)

def Siblings (k : ℕ) (v : U.G.V) (z : V.G.V) : Prop :=
  ∀ (c : CoreContact U.G.C) t, unitEnds c t = v → ∃ c' : CoreContact V.G.C,
    unitEnds c' t = z ∧ R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t)) ∧
    U.chart.label v (unitEnds c (!t)) = V.chart.label z (unitEnds c' (!t)) ∧
    U.Z.capacity c = V.Z.capacity c' ∧
    ∀ j, U.Z.group j = σ → U.amount c j = V.amount c' j

structure SurveySide (n : ℕ) : Prop where
  mix : U.Z.π = V.Z.π
  base : ∀ k v z, R k v z → k ≤ n → U.Z.base v = V.Z.base z
  data : ∀ k v z, R k v z → k ≤ n → ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j
  edges : ∀ k v z, R k v z → k < n → ∀ t ∈ U.G.N v, 16 * U.delay v t < h - a →
    0 < U.delay v t ∧ ∃ t' ∈ V.G.N z, U.delay v t = V.delay z t' ∧ R (k + 1) t t'
  siblings : ∀ k v z, R k v z → k < n → U.Siblings V σ R k v z
  hits : ∀ k v z, R k v z → k < n → ∀ e t, U.Z.group (U.G.ix e) = σ → Scheme.side U.G e t = v →
    ∃ f, Scheme.side V.G f t = z ∧ Related U V v z t e f ∧
      R (k + 1) (Scheme.side U.G e (!t)) (Scheme.side V.G f (!t))

structure Survey (n : ℕ) : Prop where
  fwd : SurveySide U V σ R n
  bwd : SurveySide V U σ (flip R) n

variable {U V σ R} {n k : ℕ} {v : U.G.V} {z : V.G.V}

theorem Survey.symm (p : Survey U V σ R n) : Survey V U σ (flip R) n := ⟨p.bwd, p.fwd⟩

namespace SurveySide
variable (p : SurveySide U V σ R n)
include p

theorem group (j : Cell h) : U.Z.group j = V.Z.group j := by unfold Schedule.group; rw [p.mix]

theorem spread (hk : k + (h - a) ≤ n) :
    Forward U.groups U.Z.π.toEquiv σ (fun i => R (k + i))
      U.G.N V.G.N (fun v w => 8 * U.delay v w) (fun v w => 8 * V.delay v w) U.score V.score := by
  constructor
  · intro v x
    exact (U.Z.sizes v x).2.trans (by
      apply (div_le_iff₀ (by positivity)).mpr
      simp only [one_mul]
      exact one_le_pow₀ (by norm_num))
  · intro i v z hR hi x hx
    exact congrArg (·/B') (p.data (k + i) v z hR (by omega) x hx)
  · intro i v z hR hi t ht hd
    obtain ⟨hq, t', ht', he, hr⟩ := p.edges (k + i) v z hR (by omega) t ht (by omega)
    exact ⟨by omega, t', ht', congrArg (8*·) he, hr⟩

theorem matchBase (hk : k < n) (hR : R k v z) {c : CoreContact U.G.C} {c' : CoreContact V.G.C}
    {t : Bool} (he : unitEnds c t = v) (he' : unitEnds c' t = z)
    (hp : R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t))) : Chart.Matches U.Z.base V.Z.base c c' := by
  intro b
  by_cases hb : b = t
  · rw [hb, he, he']
    exact p.base _ _ _ hR hk.le
  have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
  rw [this]
  exact p.base _ _ _ hp hk

theorem reserves (hk : k < n) (hR : R k v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity U.Z.base V.Z.base v z := by
  intro c t hc
  obtain ⟨c', hc', hp, he, hw, _⟩ := p.siblings _ _ _ hR hk c t hc
  exact ⟨c', hc', he, p.matchBase hk hR hc hc' hp, hw⟩

theorem contacts (hk : k < n) (hR : R k v z) :
    Contacts U.groups U.Z.π.toEquiv σ U.Z.base unitEnds U.amount U.Z.capacity
      V.Z.base unitEnds V.amount V.Z.capacity v z := by
  intro c t hc
  obtain ⟨c', hc', hp, _, hw, hs⟩ := p.siblings _ _ _ hR hk c t hc
  exact ⟨c', hc', (p.matchBase hk hR hc hc' hp).depth, hw, hs⟩

theorem failed (hk : k + (h - a) + 1 ≤ n) (hR : R k v z) {x : Cell h} (hx : U.Z.group x = σ) :
    U.Z.failed (U.Z.baseOf (v, x)) → V.Z.failed (V.Z.baseOf (z, x)) := by
  have hf := (p.spread (k := k) (by omega)).failed hR (U.Z.lo v) (p.base k v z hR (by omega))
    U.Z.depth V.Z.depth (p.contacts (by omega) hR) hx
  unfold Schedule.failed Schedule.baseOf
  rw [← p.mix]
  exact hf

end SurveySide

private theorem ancestor_pack {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) (e : i = j) (x : Cell h) :
    (⟨⟨i, by omega⟩, ancestor hi x⟩ : Schedule.Address h) = ⟨⟨j, by omega⟩, ancestor hj x⟩ := by cases e; rfl

namespace Survey
variable (p : Survey U V σ R n)
include p

theorem leaf (hk : k + (h - a) ≤ n) (hR : R k v z) {x : Cell h} (hx : U.Z.group x = σ) :
    (U.Z.leaf (v, x)).2 = (V.Z.leaf (z, x)).2 := by
  have hf := p.fwd.spread hk
  have hg := p.bwd.spread hk
  rw [← p.fwd.mix] at hg
  have hs := split_eq hf hg hR hR (U.Z.lo v) (p.fwd.base k v z hR (by omega)) x hx
  unfold Schedule.leaf leafSite Schedule.mark
  rw [← p.fwd.mix]
  exact ancestor_pack _ _ (depth_eq (U.Z.π x) hs) _

theorem good (hk : k + (h - a) + 2 ≤ n) {e : U.G.E} {f : V.G.E} {t : Bool} (he : U.G.ix e = V.G.ix f)
    (hR : R k (Scheme.side U.G e t) (Scheme.side V.G f t))
    (hh : R (k + 1) (Scheme.side U.G e (!t)) (Scheme.side V.G f (!t)))
    (hx : U.Z.group (U.G.ix e) = σ) : U.Z.good e ↔ V.Z.good f := by
  have hx' : V.Z.group (U.G.ix e) = σ := (p.fwd.group _).symm.trans hx
  have eq (b : Bool) : U.Z.failed (U.Z.baseOf ((demands U.G).point e b)) ↔
      V.Z.failed (V.Z.baseOf ((demands V.G).point f b)) := by
    have hm : ∃ m ≤ k + 1, R m (Scheme.side U.G e b) (Scheme.side V.G f b) := by
      by_cases hb : b = t
      · exact ⟨k, by omega, hb ▸ hR⟩
      have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
      exact ⟨k + 1, le_rfl, this ▸ hh⟩
    obtain ⟨m, hm, hr⟩ := hm
    have hh' := p.fwd.failed (k := m) (by omega) hr hx
    have hh'' := p.bwd.failed (k := m) (by omega) hr hx'
    have key {U : Setup S h u a Δ D Y w B'} (e : U.G.E) :
        (demands U.G).point e b = (Scheme.side U.G e b, U.G.ix e) := Prod.ext (point_side e b) rfl
    rw [key, key, ← he]
    exact ⟨hh', hh''⟩
  exact forall_congr' fun t => not_congr (eq t)

theorem units (hk : k + (h - a) + 2 ≤ n) (hR : R k v z) : Maps U V σ v z := by
  intro e t good hx hv
  obtain ⟨f, hz, r, hr⟩ := p.fwd.hits _ _ _ hR (by omega) e t hx hv
  refine ⟨f, ?_, hz, r⟩
  apply (p.good hk r.ix _ hr hx).mp good
  rw [hv, hz]
  exact hR

theorem agree (hk : k + (h - a) + 2 ≤ n) (hR : R k v z) : Agree U V σ v z :=
  ⟨p.fwd.mix, fun _ hx => p.leaf (by omega) hR hx, p.fwd.data _ _ _ hR (by omega),
    p.fwd.reserves (by omega) hR, p.bwd.reserves (by omega) hR, p.units hk hR, p.symm.units hk hR⟩

end Survey
end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # A common system of local host names for two reset regions -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (σ : Cell a) (R : Relation U V) (n : ℕ)

structure Region : Prop extends Survey U V σ R n where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  labels : ∀ {k v z v' z'}, k < n → R k v z → R n v' z' →
    U.chart.label v v' = V.chart.label z z'

variable {U V σ R n}

theorem Region.symm (p : Region U V σ R n) : Region V U σ (flip R) n :=
  ⟨p.toSurvey.symm, fun h r => p.widen h r, fun r s => (p.same r s).symm,
    fun h r s => (p.labels h r s).symm⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # Addressing the hardware attached to each parent host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Child
open Coloring Packing

abbrev Suffix (d k l : ℕ) :=
  Format.pair (.pair .bit .bit) (.vec l (.pair (.pair .bit .bit) (.pair (.addr (d + 1)) (.addr k))))

abbrev Input (m d k l : ℕ) := Format.pair (Neighborhood.Rows m d) (.vec (m + k) (Suffix d k l))
abbrev Graph (m l : ℕ) :=
  Format.pair (Neighborhood.Rows m l) (.vec m (.pair (.pair .bit .bit) (Group.Flags l)))

def follow {m d : ℕ} (nav : (Neighborhood.Rows m d).obj) (parent : B m) (hop : B (d + 1)) :=
  if h : hop.val < 2 ^ d then nav parent ⟨hop.val, h⟩ else parent

def build (m d k l : ℕ) (r : (Input m d k l).obj) : (Graph (m + k) l).obj :=
  (fun i j =>
    let parent := (Match.rowIndex m k i).1
    let q := ((r.2 i).2 j).2
    (Match.rowIndex m k).symm (follow r.1 parent q.1, q.2),
   fun i => ((r.2 i).1, fun j => ((r.2 i).2 j).1))

end Unification.OmegaNetworks.Assembly.History.Reset.Child
end

section
/-! # Information represented by the graph header after a reset -/

namespace Unification.OmegaNetworks.Assembly.History.Reset.Child
open Packing Coloring

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {a u m d : ℕ}

structure Describes (full : Bool) (G : HostNet F L a u) (host : G.V ↪ B m)
    (index : G.V → G.V → B d) (g : (Graph m d).obj) : Prop where
  live : ∀ i, (g.2 i).1.1 = true ↔ i ∈ Set.range host
  frozen : ∀ v, (g.2 (host v)).1.2 = true ↔ G.frozen v
  closed : ∀ v j, g.1 (host v) j ∈ Set.range host
  reciprocal : ∀ i j, g.1 i j ≠ i → ∃! l, g.1 (g.1 i j) l = i
  edge : ∀ v z, z ∈ (if full then G.N else G.C) v ↔
    ∃ j, g.1 (host v) j = host z ∧ ((g.2 (host v)).2 j).1 = true
  core : ∀ v z, z ∈ G.C v ↔ ∃ j, g.1 (host v) j = host z ∧ ((g.2 (host v)).2 j).2 = true
  hop : ∀ v z, z ∈ G.C v → g.1 (host v) (index v z) = host z

end Unification.OmegaNetworks.Assembly.History.Reset.Child
end

/-! # Certifying the graph header from the active and vacant columns -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Child
open Packing Coloring
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {a u m d : ℕ}
  (full : Bool) (G : HostNet F L a u) (host : G.V ↪ B m)
  (index : G.V → G.V → B d) (g : (Graph m d).obj)
local notation "adj" => (ite (full = true) G.N G.C)

theorem describes_of_columns
    (live : ∀ i, (g.2 i).1.1 = true ↔ i ∈ Set.range host)
    (frozen : ∀ v, (g.2 (host v)).1.2 = true ↔ G.frozen v)
    (idle : ∀ i ∉ Set.range host, ∀ j, g.1 i j = i)
    (used : ∀ v w, w ∈ adj v → g.1 (host v) (index v w) = host w ∧
      (g.2 (host v)).2 (index v w) = (true, decide (w ∈ G.C v)))
    (spare : ∀ v j, (∀ w ∈ adj v, index v w ≠ j) →
      g.1 (host v) j = host v ∧ (g.2 (host v)).2 j = (false, false)) :
    Describes full G host index g := by
  have sym : ∀ v w, w ∈ adj v → v ∈ adj w := by
    cases full
    · exact G.cs
    · exact G.ns
  have sub : ∀ v, G.C v ⊆ adj v := by
    cases full
    · exact fun _ _ h => h
    · exact G.sub
  have split (v j) :
      (∃ w ∈ adj v, index v w = j) ∨ (g.1 (host v) j = host v ∧ (g.2 (host v)).2 j = (false, false)) := by
    by_cases h : ∃ w ∈ adj v, index v w = j
    · exact .inl h
    exact .inr (spare v j (fun w hw he => h ⟨w, hw, he⟩))
  refine ⟨live, frozen, ?_, ?_, ?_, ?_, fun v w hw => (used v w (sub v hw)).1⟩
  · intro v j
    rcases split v j with ⟨w, hw, rfl⟩|⟨he, _⟩
    · exact ⟨w, (used _ _ hw).1.symm⟩
    · exact ⟨v, he.symm⟩
  · intro i j hn
    by_cases hi : i ∈ Set.range host
    swap
    · exact (hn (idle i hi j)).elim
    obtain ⟨v, rfl⟩ := hi
    rcases split v j with ⟨w, hw, rfl⟩|⟨he, _⟩
    swap
    · exact (hn he).elim
    rw [(used v w hw).1] at hn ⊢
    refine ⟨index w v, (used _ _ (sym _ _ hw)).1, fun l hl => ?_⟩
    rcases split w l with ⟨z, hz, rfl⟩|⟨he, _⟩
    · exact congrArg (index w) (host.injective ((used w z hz).1.symm.trans hl))
    · exact (hn (he.symm.trans hl)).elim
  · intro v w
    constructor
    · intro h
      exact ⟨index v w, (used v w h).1, congrArg Prod.fst (used v w h).2⟩
    rintro ⟨j, hj, h⟩
    rcases split v j with ⟨z, hz, rfl⟩|⟨_, he⟩
    · exact host.injective ((used v z hz).1.symm.trans hj) ▸ hz
    · rw [he] at h; cases h
  · intro v w
    constructor
    · intro h
      obtain ⟨he, hf⟩ := used v w (sub v h)
      exact ⟨index v w, he, by simp [hf, h]⟩
    rintro ⟨j, hj, h⟩
    rcases split v j with ⟨z, hz, rfl⟩|⟨_, he⟩
    · have : z = w := host.injective ((used v z hz).1.symm.trans hj)
      subst z
      simpa only [(used _ _ hz).2, decide_eq_true_eq] using h
    · rw [he] at h; cases h

end Unification.OmegaNetworks.Assembly.History.Reset.Child
end

/-! # Encoding the hardware at each reset host by a common suffix -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {Y w : ℕ}

namespace Child

abbrev Part (R : Rotor F Y w) (Δ n : ℕ) := R.Host (Schedule.Address n) (terminalWidth Δ Y)

def code (R : Rotor F Y w) (Δ n : ℕ) : Part R Δ n ↪ B (extra R Δ n) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  have h := Fintype.card_le_of_embedding (intervalCode n)
  rw [Fintype.card_fin, pow_succ] at h
  have ht := Nat.le_pow_clog (by decide : 1 < 2) (resetPositions R Δ)
  rw [Fintype.card_fin, extra, pow_add 2 n]
  refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
  unfold Part Rotor.Host resetPositions
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rw [mul_assoc, ← mul_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

end Child
namespace Setup

variable {S : Scheme F} {h u a Δ D : ℕ} {B' c : ℝ} [NeZero Y] [NeZero w]
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fits : U.Fits R c)

abbrev parts : (U.graph R fits).V ≃ U.G.V × Child.Part R Δ (h - a) :=
  Schedule.splitHost R a h (terminalWidth Δ Y)

abbrev neighbors (full : Bool) := if full then (U.graph R fits).N else (U.graph R fits).C

def host : (U.graph R fits).V ↪ B (S.m + Child.extra R Δ (h - a)) :=
  (U.parts R fits).toEmbedding.trans ((U.post.host.prodMap (Child.code R Δ (h - a))).trans
    (Match.rowIndex S.m (Child.extra R Δ (h - a))).symm.toEmbedding)

@[simp] theorem host_parts (i : (U.graph R fits).V) :
    Match.rowIndex S.m (Child.extra R Δ (h - a)) (U.host R fits i) =
      (U.post.host (U.parts R fits i).1, Child.code R Δ (h - a) (U.parts R fits i).2) :=
  (Match.rowIndex _ _).apply_symm_apply _

theorem frozen_parts (i : (U.graph R fits).V) :
    (U.graph R fits).frozen i = U.G.frozen (U.parts R fits i).1 := by
  rcases i with a|b <;> rfl

end Setup
end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Numbering reset neighbors from the previous header -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Packing Coloring Finset
open scoped Classical

variable {V W : Type} {C : V → Finset V} {d : ℕ}

def hops (nav : V → B d → V) (v w : V) : Finset (B d) :=
  univ.filter fun i => nav v i = w

def label (nav : V → B d → V) (v w : V) : Option (B d) :=
  if v = w then none else if h : (hops nav v w).Nonempty then some h.choose else none

theorem label_spec (nav : V → B d → V) {v w : V} (h : w = v ∨ ∃ i, nav v i = w) :
    (label nav v w).elim v (nav v) = w := by
  unfold label
  by_cases he : v = w
  · simp [he]
  obtain ⟨i, hi⟩ := h.resolve_left (Ne.symm he)
  have hh : (hops nav v w).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  rw [ite_eq_right he, dite_eq_left hh]
  exact (mem_filter.mp hh.choose_spec).2

theorem label_eq {nav : V → B d → V} {nav' : W → B d → W} {v t : V} {w z : W}
    (he : v = t ↔ w = z) (ht : ∀ j, nav v j = t ↔ nav' w j = z) :
    label nav v t = label nav' w z := by
  have hh : hops nav v t = hops nav' w z := by ext i; simp [hops, ht]
  simp only [label, he, hh]

def chart (nav : V → B d → V) (ok : ∀ v w, w ∈ C v → ∃ i, nav v i = w) : Chart C d where
  label := label nav
  self v := by simp [label]
  inj v i hi j hj he := by
    have decode (i : V) (h : i ∈ insert v (C v)) : (label nav v i).elim v (nav v) = i :=
      label_spec nav ((mem_insert.mp h).imp_right (ok v i))
    rw [← decode i hi, he, decode j hj]

end Unification.OmegaNetworks.Assembly.History.Reset

namespace Unification.OmegaNetworks.Assembly.Template.Encodes
open Packing Coloring
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)

theorem host_nav (v : G.V) (j : B D.scheme.d) :
    p.post.host (p.post.nav v j) = D.nav r (p.post.host v) j := by
  have hh : ∃ w, p.post.host w = (r.1 (p.post.host v)).1 j := p.closed v j
  rw [Scheme.Posting.nav, dite_eq_left hh]
  exact hh.choose_spec

def resetChart : History.Reset.Chart G.C D.scheme.d :=
  History.Reset.chart p.post.nav fun v w he => by
    obtain ⟨i, hi, _⟩ := (p.core v w).mp he
    exact ⟨i, p.post.host.injective ((p.host_nav v i).trans hi)⟩

end Unification.OmegaNetworks.Assembly.Template.Encodes
end

/-!
# Summing over repeated neighbor columns

All padding columns have zero demand. Their presence makes a sum
over the whole neighbor fiber independent of which column was chosen
for an unused contact.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Encodes
open Packing Coloring History.Reset Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u) (c : CoreContact G.C)

abbrev columns := hops p.post.nav c.val.1 c.val.2

theorem contact_mem : p.contactCol c ∈ p.columns c := by
  exact mem_filter.mpr ⟨mem_univ _, p.post.host.injective ((p.host_nav _ _).trans (p.nav_contact c))⟩

include hu in
private theorem no_units (j : B D.scheme.d) (hj : j ∈ p.columns c) (hn : j ≠ p.contactCol c)
    (b : Cell D.scheme.h) : p.usedCol c.val.1 b j = ∅ := by
  apply p.unused hu
  rintro ⟨c', he⟩
  obtain ⟨hv, hj'⟩ := Prod.mk.inj he
  have hs : c'.val.1 = c.val.1 := p.post.host.injective hv
  have ht : p.post.nav c'.val.1 (p.contactCol c') = c'.val.2 := (mem_filter.mp (p.contact_mem c')).2
  rw [hs, hj'] at ht
  have eq : c' = c := Subtype.ext (Prod.ext hs (ht.symm.trans (mem_filter.mp hj).2))
  exact hn (hj'.symm.trans (congrArg p.contactCol eq))

include hu in
theorem column_load (b : Cell D.scheme.h) (w : ℝ) :
    (coreDemands G.ix G.edge).amounts w c b =
      (∑ j ∈ p.columns c, (p.usedCol c.val.1 b j).card : ℕ) * w := by
  rw [p.contact_load hu, sum_eq_single_of_mem _ (p.contact_mem c)]
  exact fun j hj hn => by rw [p.no_units hu c j hj hn, card_empty]

include hu in
theorem column_total (w : ℝ) :
    (∑ b, (coreDemands G.ix G.edge).amounts w c b) =
      (∑ j ∈ p.columns c, (D.unitCount r (p.post.host c.val.1) j).val : ℕ) * w := by
  rw [p.amount_total hu, sum_eq_single_of_mem _ (p.contact_mem c)]
  intro j hj hn
  simp only [p.unit_count, p.no_units hu c j hj hn, card_empty, sum_const_zero]

end Unification.OmegaNetworks.Assembly.Template.Encodes
end

/-! # Recovering both stubs of a unit from a local posting -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B')

abbrev tag (v : U.G.V) (x : Cell h) := (U.r (U.post.host v)).2 (U.post.block x)
abbrev pat (v : U.G.V) (x : Cell h) := S.decode (U.tag v x)

theorem stub_link (i : U.G.E) (t : Bool) :
    let v := Scheme.side U.G i t
    let q := Scheme.side U.G i (!t)
    (U.pat v (U.G.ix i)).peer 0 (U.post.stub i t) = some (U.post.index v q, 0, U.post.stub i (!t)) :=
  U.post.link i t

theorem endpoint (v : U.G.V) (x : Cell h) (t : Bool) (i : B S.e)
    (hp : 0 < (U.pat v x).width 0 i) (hd : (U.pat v x).direction 0 i = t)
    (he : ((U.pat v x).peer 0 i).isSome) :
    ∃ f, Scheme.side U.G f t = v ∧ U.G.ix f = x ∧ U.post.stub f t = i := by
  let p := U.post
  let z : S.Span := ((p.host v, p.block x, 0), i)
  have used : (S.peer U.r z).isSome := by simpa [Scheme.peer, Scheme.pattern, z, p, pat, tag] using he
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨z, ⟨0, hp⟩⟩
  have hit := congrArg Sigma.fst hq
  have key (i' : U.G.E) (b : Bool) (j : Fin u)
      (hs : (p.toSeating.ends (Scheme.endBit U.G i' b j)).1 = z) :
      ∃ f, Scheme.side U.G f t = v ∧ U.G.ix f = x ∧ U.post.stub f t = i := by
    have hspan := (p.ordered i' b j).1.symm.trans hs
    have hb : b = t := (p.dir i' b).symm.trans ((congrArg (S.direction U.r) hspan).trans hd)
    subst b
    obtain ⟨ha, hi⟩ := Prod.mk.inj hspan
    exact ⟨i', p.host.injective (Prod.mk.inj ha).1, p.block.injective (Prod.mk.inj (Prod.mk.inj ha).2).1, hi⟩
  change (p.toSeating.ends q).1 = z at hit
  rcases q with (i|e)|(i|e)
  · rw [← hit, p.input] at used
    cases used
  · obtain ⟨⟨f, j⟩, rfl⟩ := U.G.units.bits.symm.surjective e
    exact key f false j hit
  · rw [← hit, p.output] at used
    cases used
  · obtain ⟨⟨f, j⟩, rfl⟩ := U.G.units.bits.symm.surjective e
    exact key f true j hit

theorem stub_nav (e : U.G.E) (t : Bool) :
    let x := Scheme.side U.G e t
    let y := Scheme.side U.G e (!t)
    U.post.nav x (U.post.index x y) = y := by
  cases t
  · exact U.post.nav_target U.hu e
  · exact U.post.return_nav U.hu e

theorem transfer {e : U.G.E} {t : Bool} {v : U.G.V} {z : V.G.V}
    (hv : Scheme.side U.G e t = v) (ht : U.tag v (U.G.ix e) = V.tag z (U.G.ix e)) :
    ∃ f : V.G.E, Scheme.side V.G f t = z ∧ U.G.ix e = V.G.ix f ∧
      (∀ b, U.post.stub e b = V.post.stub f b) ∧
      U.post.index v (Scheme.side U.G e (!t)) = V.post.index z (Scheme.side V.G f (!t)) := by
  subst v
  let i := U.post.stub e t
  let x := U.G.ix e
  let v := Scheme.side U.G e t
  have pat : U.pat v x = V.pat z x := congrArg S.decode ht
  have eq := U.stub_link e t
  change (U.pat v x).peer 0 i = some _ at eq
  obtain ⟨f, hf, hx, hi⟩ := V.endpoint z x t i
    (by rw [← pat]; exact U.hu.trans_eq (U.post.length e t).symm)
    (by rw [← pat]; exact U.post.dir e t)
    (by rw [← pat, eq]; rfl)
  have other := V.stub_link f t
  dsimp only at other
  rw [hf, hx, hi, ← pat, eq, Option.some.injEq] at other
  refine ⟨f, hf, hx.symm, ?_, (Prod.mk.inj other).1⟩
  intro b
  by_cases hb : b = t
  · rw [hb]; exact hi.symm
  have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
  rw [this]
  exact (Prod.mk.inj (Prod.mk.inj other).2).2

end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-!
# Common information read from a template header

A graph with very large full degree can omit its noncore edges
when they cannot affect a split at the present height.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (full : Bool)

abbrev adj := if full then U.G.N else U.G.C

structure Reading where
  flags : U.G.V → (Group.Flags S.d).obj
  counts : U.G.V → B S.d → ℕ
  chart : U.chart.label = label U.post.nav
  links : ∀ v z, z ∈ U.adj full v ↔ ∃ j, U.post.nav v j = z ∧ (flags v j).1 = true
  core : ∀ v z, z ∈ U.G.C v ↔ ∃ j, U.post.nav v j = z ∧ (flags v j).2 = true
  weight : ∀ (c : CoreContact U.G.C) x,
    U.amount c x = (∑ j ∈ hops U.post.nav c.val.1 c.val.2, ((U.pat c.val.1 x).uses j).card : ℕ) * ((u : ℝ) / B')
  total : ∀ c : CoreContact U.G.C,
    (∑ x, U.amount c x) = (∑ j ∈ hops U.post.nav c.val.1 c.val.2, counts c.val.1 j : ℕ) * ((u : ℝ) / B')

def reading {T : Template F} (U : Setup T.scheme T.scheme.h u a Δ D Y w B')
    (b : (Format.vec T.scheme.m T.header).obj) (p : T.Encodes (U.r, b) U.G)
    (he : p.post = U.post) (hc : U.chart = p.resetChart) : U.Reading T.full where
  flags v := T.flags (U.r, b) (U.post.host v)
  counts v j := (T.unitCount (U.r, b) (U.post.host v) j).val
  chart := by rw [hc, ← he]; rfl
  links v z := by
    change z ∈ T.adj U.G v ↔ _
    rw [p.edge, ← he]
    apply exists_congr
    intro j
    rw [← p.host_nav, p.post.host.injective.eq_iff]
  core v z := by
    rw [p.core, ← he]
    apply exists_congr
    intro j
    rw [← p.host_nav, p.post.host.injective.eq_iff]
  weight c x := by
    simp only [pat, tag, ← he, p.block]
    exact p.column_load U.hu c x _
  total c := by
    rw [← he]
    exact p.column_total U.hu c _

variable {U V full} (P : U.Reading full) (Q : V.Reading full)
  (σ : Cell a) (R : Relation U V) (n : ℕ)

structure Look : Prop where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  next : ∀ {k v z}, R k v z → ∀ j, R (k + 1) (U.post.nav v j) (V.post.nav z j)
  margin : U.g = V.g
  mix : U.Z.π = V.Z.π
  flags : ∀ {v z}, R n v z → P.flags v = Q.flags z
  counts : ∀ {v z}, R n v z → P.counts v = Q.counts z
  base : ∀ {v z}, R n v z → U.Z.base v = V.Z.base z
  tag : ∀ {v z}, R n v z → ∀ j, U.Z.group j = σ → U.tag v j = V.tag z j
  load : ∀ {v z}, R n v z → ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j

namespace Look
variable {P Q σ R n} (p : Look P Q σ R n)
  {v v' : U.G.V} {z z' : V.G.V} {k : ℕ}
include p

theorem group (x : Cell h) : U.Z.group x = V.Z.group x := by unfold Schedule.group; rw [p.mix]

theorem symm : Look Q P σ (flip R) n :=
  ⟨fun h r => p.widen h r, fun r s => (p.same r s).symm, fun r j => p.next r j,
   p.margin.symm, p.mix.symm, fun r => (p.flags r).symm, fun r => (p.counts r).symm,
   fun r => (p.base r).symm, fun r x h => (p.tag r x ((p.group x).trans h)).symm,
   fun r x h => (p.load r x ((p.group x).trans h)).symm⟩

variable (hk : k < n) (hr : R k v z) (ht : R n v' z')
include hk hr ht

theorem reach (j : B S.d) : U.post.nav v j = v' ↔ V.post.nav z j = z' :=
  p.same (p.widen hk (p.next hr j)) ht

theorem labels : U.chart.label v v' = V.chart.label z z' := by
  rw [P.chart, Q.chart]
  exact label_eq (p.same (p.widen hk.le hr) ht) (p.reach hk hr ht)

theorem columns : hops U.post.nav v v' = hops V.post.nav z z' := by
  ext j
  simp only [hops, mem_filter, mem_univ, true_and, p.reach hk hr ht]

theorem links : v' ∈ U.adj full v ↔ z' ∈ V.adj full z := by
  simp only [P.links, Q.links, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

theorem core : v' ∈ U.G.C v ↔ z' ∈ V.G.C z := by
  simp only [P.core, Q.core, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

end Look
end Unification.OmegaNetworks.Assembly.History.Reset.Setup
end

/-! # From matching records to a matching reset region -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Setup.Look
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w k n : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {full : Bool} {P : U.Reading full} {Q : V.Reading full}
  {σ : Cell a} {R : Relation U V} (p : Look P Q σ R n)
  {v v' : U.G.V} {z z' : V.G.V} {c : CoreContact U.G.C} {c' : CoreContact V.G.C}

include p in
theorem amounts (hk : k < n) (hr : R k c.val.1 c'.val.1) (ht : R k c.val.2 c'.val.2) :
    U.Z.capacity c = V.Z.capacity c' ∧ ∀ j, U.Z.group j = σ → U.amount c j = V.amount c' j := by
  have ha := p.widen hk.le hr
  have hb := p.widen hk.le ht
  have hs := p.columns hk hr hb
  have hc : (∑ j, U.amount c j) = (∑ j, V.amount c' j) := by
    rw [P.total, Q.total, hs, p.counts ha]
  have hd : contactDepth U.Z.base unitEnds c = contactDepth V.Z.base unitEnds c' :=
    congrArg₂ max (p.base ha) (p.base hb)
  constructor
  · change (∑ j, U.amount c j) / 2 ^ (contactDepth U.Z.base unitEnds c) + 1 / U.g =
      (∑ j, V.amount c' j) / 2 ^ (contactDepth V.Z.base unitEnds c') + 1 / V.g
    rw [hc, hd, p.margin]
  · intro j hj
    rw [P.weight, Q.weight, hs]
    simp only [pat, p.tag ha j hj]

include p in
theorem siblings (hk : k + 1 < n) (hr : R k v z) : Siblings U V σ R k v z := by
  intro c t he
  have hm : unitEnds c (!t) ∈ U.G.C v := he ▸ Chart.partner_mem U.G.cs c t
  obtain ⟨j, hj, _⟩ := (P.core _ _).mp hm
  let w := V.post.nav z j
  have ht : R (k + 1) (unitEnds c (!t)) w := hj ▸ p.next hr j
  have hm' := (p.core (by omega) hr (p.widen hk.le ht)).mp hm
  have hl := p.labels (by omega) hr (p.widen hk.le ht)
  have hv : R (k + 1) (unitEnds c t) z := he.symm ▸ p.widen (by omega) hr
  cases t
  · let c' : CoreContact V.G.C := ⟨(z, w), hm'⟩
    exact ⟨c', rfl, ht, hl, p.amounts (c' := c') hk hv ht⟩
  · let c' : CoreContact V.G.C := ⟨(w, z), V.G.cs _ _ hm'⟩
    exact ⟨c', rfl, ht, hl, p.amounts (c' := c') hk ht hv⟩

include p in
theorem side (hn : k < n) (hD : 0 < D) (delayed : full = false → h - a ≤ 32 * Nat.clog 2 (2 * D)) :
    SurveySide U V σ R k := by
  refine ⟨p.mix, fun _ _ _ hr hi => p.base (p.widen (hi.trans hn.le) hr),
    fun _ _ _ hr hi => p.load (p.widen (hi.trans hn.le) hr), ?_, ?_, ?_⟩
  · intro i v z hr hi t ht hd
    have hm : t ∈ U.adj full v := by
      by_cases he : full = true
      · simpa [adj, he] using ht
      have h' := delayed (by simpa using he)
      have hc : t ∈ U.G.C v := by
        by_contra hbad
        simp only [delay, resetDelay, hbad, ite_false] at hd
        omega
      simpa [adj, he] using hc
    obtain ⟨j, hj, _⟩ := (P.links _ _).mp hm
    let t' := V.post.nav z j
    have ht' : R (i + 1) t t' := hj ▸ p.next hr j
    have hh := p.widen (by omega : i + 1 ≤ n) ht'
    have he := (p.links (by omega) hr hh).mp hm
    have hc := p.core (by omega) hr hh
    refine ⟨?_, t', ?_, ?_, ht'⟩
    · unfold delay resetDelay
      apply Nat.mul_pos (by decide)
      apply Nat.clog_pos (by decide)
      have := U.hΔ
      split_ifs <;> omega
    · unfold adj at he
      split at he <;> first | exact he | exact V.G.sub _ he
    · simp only [delay, resetDelay, hc]
  · intro i v z hr hi
    exact p.siblings (by omega) hr
  · intro i v z hr hi e t hx hv
    obtain ⟨f, hz, hb, hs, he⟩ := U.transfer V hv (p.tag (p.widen (by omega) hr) _ hx)
    have ht := p.next hr (U.post.index v (Scheme.side U.G e (!t)))
    have eh := U.stub_nav e t
    have fh := V.stub_nav f t
    dsimp only at eh fh
    rw [hv] at eh
    rw [hz] at fh
    rw [eh, he, fh] at ht
    exact ⟨f, hz, ⟨hb, hs, p.labels (by omega) hr (p.widen (by omega) ht)⟩, ht⟩

include p in
theorem region (hn : k < n) (hD : 0 < D) (delayed : full = false → h - a ≤ 32 * Nat.clog 2 (2 * D)) :
    Region U V σ R k :=
  ⟨⟨p.side hn hD delayed, p.symm.side hn hD delayed⟩, p.widen,
    fun r s => p.same (p.widen hn.le r) (p.widen hn.le s),
    fun h r s => p.labels (h.trans hn) r (p.widen hn.le s)⟩

end Unification.OmegaNetworks.Assembly.History.Reset.Setup.Look
end

/-! # The explicit reset selected by a template's controller -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Encodes
open Packing History.Reset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj}
  (p : A.Encodes r G) {a t Δ D Y w Z k d : ℕ} {W ε : ℝ}

def margin (Δ : ℕ) := 2 * Δ * 2 ^ (32 * Nat.clog 2 (2 * Δ))

theorem margin_eq (Δ : ℕ) : (margin Δ : ℝ) = reserveCount Δ := by simp [margin, reserveCount]

variable (ok : Fits (G := G) a t Δ D (margin Δ) Z k d W ε) (enough : 4 * coreBins Δ ≤ Y)
  (space : Y ^ 2 * w ≤ 2 ^ t) (unit : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t)

def elected : Setup A.scheme A.scheme.h u a Δ D Y w W where
  T := T
  x := x
  y := y
  L := L
  G := G
  r := r.1
  post := p.post
  chart := p.resetChart
  k := t
  g := margin Δ
  ε := ε
  Z := p.resetSchedule ok
  bound := (p.resetSchedule ok).reserve G.cs G.sub ok.corePos ok.cdeg enough (margin_eq _)
  hu := ok.width
  hB := ok.capacity
  hΔ := ok.corePos
  deg := ok.cdeg
  space := space
  unit := unit

def reading : (p.elected ok enough space unit).Reading A.full :=
  Setup.reading _ r.2 p rfl rfl

end Unification.OmegaNetworks.Assembly.Template.Encodes
end

/-!
# Short records for the reset controller

The mixer and full contact totals are selected once. A subsequent
lookup uses one group of blocks at every host reached by a short
walk, with a Boolean mask for coincidences of host names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset.Tile
open Coloring
open scoped Classical
variable {F : Type} (A : Template F) (a k : ℕ) (ha : a ≤ A.scheme.h)
local notation "S" => A.scheme

abbrev summary := Format.pair (.addr A.scheme.h) (.vec A.scheme.m (A.Statistics k))
abbrev pair := A.format.pair (summary A k)
abbrev data := Format.pair (.addr A.scheme.ℓ) (.addr A.count)
abbrev row := (A.Statistics k).pair ((Group.Flags A.scheme.d).pair (.vec (A.scheme.h - a) (data A)))
abbrev bank := Fmt.groups A.scheme.m A.scheme.d a (row A a k)

def packet (x : (pair A k).obj) : (bank A a k).obj :=
  fun v => (A.nav x.1 v, fun i => (x.2.2 v, A.flags x.1 v, fun j =>
    let b := cellIndex _ (Mixing.original A.scheme.h a ha x.2.1 i j)
    ((x.1.1 v).2 b, A.counter x.1 v b)))

abbrev coincides (d n : ℕ) := Format.vec ((d + 1) * n) (.vec ((d + 1) * n) .bit)

def mask (n : ℕ) (r : A.format.obj) (v : B A.scheme.m) : (coincides A.scheme.d n).obj :=
  fun i j => decide (Neighborhood.walks n (A.nav r) v i = Neighborhood.walks n (A.nav r) v j)

abbrev sample (n t : ℕ) :=
  Format.pair (.pair .bit (.addr t)) (.pair (.pair (.addr A.scheme.h) (.addr a))
    (.pair (coincides A.scheme.d n) (Window.Walks n A.scheme.d (row A a k))))

def look (n t : ℕ) (x : (pair A k).obj) (v : B (A.scheme.m + t)) (i : B a) :
    (sample A a k n t).obj :=
  let p := Match.rowIndex A.scheme.m t v
  ((A.live x.1 p.1, p.2), (x.2.1, i), mask A n x.1 p.1, (Window.reads n (packet A a k ha x) p.1).2 i)

abbrev output (D : Template F) :=
  (data D).pair (.vec D.scheme.k (.vec D.scheme.e (BatchDescent.Trail.pointer S 0)))

abbrev whole (D : Template F) := D.format.pair (BatchDescent.Trail.controls S D.scheme 0)

def part (D : Template F) (x : (whole A D).obj) (v : B D.scheme.m) (i : B D.scheme.h) :
    (output A D).obj :=
  (((x.1.1 v).2 i, D.counter x.1 v i), x.2 v i)

end Unification.OmegaNetworks.Assembly.History.Reset.Tile
end

/-! # Representation of an elected reset by its short and long records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Coloring Packing
open scoped Classical
variable {F : Type} [Field F] (A : Template F) {u a Δ D Y w : ℕ} {W : ℝ}
  (U : Setup A.scheme A.scheme.h u a Δ D Y w W)

structure Board (k : ℕ) where
  read : U.Reading A.full
  tape : (Tile.pair A k).obj
  nav : ∀ v i, U.post.host (U.post.nav v i) = A.nav tape.1 (U.post.host v) i
  live : ∀ i, A.live tape.1 i = true ↔ i ∈ Set.range U.post.host
  frozen : ∀ v, A.frozen tape.1 (U.post.host v) = true ↔ U.G.frozen v
  flags : ∀ v, read.flags v = A.flags tape.1 (U.post.host v)
  counts : ∀ v j, read.counts v j = ((tape.2.2 (U.post.host v)).2 j).val
  depth : ∀ v, U.Z.base v = (tape.2.2 (U.post.host v)).1.val
  mix : U.Z.π = Packing.menu A.scheme.h tape.2.1
  margin : U.g = reserveCount Δ
  block : ∀ x, U.post.block x = cellIndex _ x
  tag : ∀ v x, U.tag v x = (tape.1.1 (U.post.host v)).2 (cellIndex _ x)
  load : ∀ v x, U.G.load v x = A.load (A.counter tape.1 (U.post.host v) (cellIndex _ x))
  park : ∀ v x, push U.G.park U.L.charge (v, x) = A.park (A.counter tape.1 (U.post.host v) (cellIndex _ x))
  past : ∀ v x, U.G.past (v, x) = A.past (A.counter tape.1 (U.post.host v) (cellIndex _ x))

variable {A} {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {G : HostNet F L A.scheme.h u}
  {r : A.format.obj} (p : A.Encodes r G) {t Z k d : ℕ} {ε : ℝ}
  (ok : Template.Encodes.Fits (G := G) a t Δ D (Template.Encodes.margin Δ) Z k d W ε)
  (enough : 4 * coreBins Δ ≤ Y) (space : Y ^ 2 * w ≤ 2 ^ t) (unit : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t)

def electedBoard : Board A (p.elected ok enough space unit) k where
  read := p.reading ok enough space unit
  tape := (r, A.mixerChoice a t Δ D u _ Z k d ok.depth W r,
    fun v => (A.baseDepth a t Δ D Z k d W r v, A.unitCount r v))
  nav := p.host_nav
  live := p.live
  frozen := p.frozen
  flags _ := rfl
  counts _ _ := rfl
  depth := p.reset_depth ok
  mix := p.reset_mixer ok
  margin := Template.Encodes.margin_eq Δ
  block := p.block
  tag v x := congrArg (r.1 (p.post.host v)).2 (p.block x)
  load v x := (p.load v x).symm.trans (by rw [p.block]; rfl)
  park v x := (p.park v x).symm.trans (by rw [p.block]; rfl)
  past v x := (p.past v x).symm.trans (by rw [p.block]; rfl)

namespace Board
variable {U} (b : Board A U k) (v : U.G.V)

def node (p : List (B A.scheme.d)) := Window.visit U.post.nav v p

include b in
theorem at_node (p : List (B A.scheme.d)) :
    U.post.host (node v p) = Window.visit (A.nav b.tape.1) (U.post.host v) p := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    rw [show node v (j::p) = U.post.nav (node v p) j from rfl, b.nav, ih]
    rfl

def localRow (σ : Cell a) :=
  ((Tile.packet A a k U.groups b.tape) (U.post.host v)).2 (cellIndex a σ)

theorem original (x : Cell A.scheme.h) :
    Mixing.original A.scheme.h a U.groups b.tape.2.1 (cellIndex _ (U.Z.group x))
      (cellIndex _ (splitCell a U.groups (U.Z.π x)).2) = x := by
  simp only [Mixing.original, Mixing.merge, Equiv.symm_apply_apply, ← b.mix]
  change U.Z.π.symm ((splitCell a U.groups).symm (splitCell a U.groups (U.Z.π x))) = x
  simp

end Board
end Unification.OmegaNetworks.Assembly.History.Reset
end

/-! # Decoding a short parent hop and appending a hardware address -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Reset
open Coloring Packing Finset
open scoped Classical

namespace Child
variable {m d k l : ℕ} (r : (Input m d k l).obj)

theorem follow_hop (x : B m) (p : Option (B d)) :
    follow r.1 x (BatchDescent.Trail.hop d p) = p.elim x (r.1 x) := by
  cases p <;> simp [follow, BatchDescent.Trail.hop]

theorem build_hop (x : B (m + k)) (j : B l) (p : Option (B d)) (z : B k)
    (he : ((r.2 x).2 j).2 = (BatchDescent.Trail.hop d p, z)) :
    let v := (Match.rowIndex m k x).1
    (build m d k l r).1 x j = (Match.rowIndex m k).symm (p.elim v (r.1 v), z) := by
  simp only [build, he, follow_hop]

theorem build_stay (x : B (m + k)) (j : B l)
    (he : ((r.2 x).2 j).2 = (BatchDescent.Trail.hop d none, (Match.rowIndex m k x).2)) :
    (build m d k l r).1 x j = x :=
  (build_hop r x j none _ he).trans ((Match.rowIndex m k).symm_apply_apply _)

end Child

namespace Board
variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k : ℕ} {W : ℝ}
  {U : Setup A.scheme A.scheme.h u a Δ D Y w W} (b : Board A U k)

theorem parent_hop (v z : U.G.V) (h : z ∈ insert v (U.adj A.full v)) :
    (U.chart.label v z).elim (U.post.host v) (A.nav b.tape.1 (U.post.host v)) = U.post.host z := by
  have ht : z = v ∨ ∃ i, U.post.nav v i = z := by
    rcases mem_insert.mp h with he|he
    · exact .inl he
    obtain ⟨i, hi, _⟩ := (b.read.links _ _).mp he
    exact .inr ⟨i, hi⟩
  have he := label_spec U.post.nav ht
  rw [← b.read.chart] at he
  cases hm : U.chart.label v z with
  | none => simp only [hm, Option.elim_none] at he; exact congrArg U.post.host he
  | some i =>
    simp only [hm, Option.elim_some] at he
    exact (b.nav _ i).symm.trans (congrArg U.post.host he)

end Board
end Unification.OmegaNetworks.Assembly.History.Reset
end
