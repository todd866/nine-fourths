-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceTrails
import Unification.OmegaNetworks.PriceChildren

open Unification.OmegaNetworks.Compression.Rounds

/-! # Addressing child hosts by a parent and a fixed trie slot -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical

abbrev Header (m e : ℕ) := Format.vec m (.pair .bit (.vec e .bit))
abbrev Tape (m e : ℕ) := (Neighborhood.Rows m e).pair (Header m e)
abbrev Part (M D k d : ℕ) := Node (Sharing.Slot M D k) (Sharing.radius k * d)
abbrev degree (e w : ℕ) := (e + 1) * 1 + w

def parts (V : Type) (M D k d : ℕ) : Host V M D k d ≃ V × Part M D k d where
  toFun v := ((root v).1, lift Prod.snd v)
  invFun j := lift (Prod.mk j.1) j.2
  left_inv v := by cases v <;> rfl
  right_inv j := by rcases j with ⟨v, s|s⟩ <;> rfl

variable {V : Type} {M D k d m e w : ℕ}

def hop (g : B m → B e → B m) (i j : B m) : B ((e + 1) * 1) :=
  if i = j then 0 else if h : ∃ z, Neighborhood.expand 1 g i z = j then h.choose else 0

@[simp] theorem hop_self (g : B m → B e → B m) (i : B m) : hop g i i = 0 := ite_eq_left rfl

theorem expand_hop {g : B m → B e → B m} {i j : B m} (h : Neighborhood.Reach g 1 i j) :
    Neighborhood.expand 1 g i (hop g i j) = j := by
  by_cases he : i = j
  · subst j
    rw [hop_self, Neighborhood.origin]
  obtain hh := Neighborhood.mem.mpr h
  rw [hop, ite_eq_right he, dite_eq_left hh]
  exact hh.choose_spec

structure Shows (adj : V → Finset V) (old : V ↪ B m) (r : (Tape m e).obj) : Prop where
  live : ∀ i, (r.2 i).1 = true ↔ i ∈ Set.range old
  closed : ∀ v j, r.1 (old v) j ∈ Set.range old
  reciprocal : ∀ v j, r.1 v j ≠ v → ∃! i, r.1 (r.1 v j) i = v
  edge : ∀ v z, v ≠ z → (z ∈ adj v ↔ ∃ j, r.1 (old v) j = old z ∧ (r.2 (old v)).2 j = true)

variable (old : V ↪ B m) (slot : Part M D k d ↪ B w)

def host : Host V M D k d ↪ B (m + w) :=
  (parts V M D k d).toEmbedding.trans ((old.prodMap slot).trans (Match.rowIndex m w).symm.toEmbedding)

def idx (g : B m → B e → B m) (x y : Host V M D k d) : B (degree e w) :=
  (Match.rowIndex _ w).symm (hop g (old (root x).1) (old (root y).1), slot (lift Prod.snd y))

@[simp] theorem host_split (x : Host V M D k d) :
    Match.rowIndex m w (host old slot x) = (old (root x).1, slot (lift Prod.snd x)) :=
  (Match.rowIndex _ _).apply_symm_apply _

@[simp] theorem idx_split (g : B m → B e → B m) (x y : Host V M D k d) :
    Match.rowIndex ((e + 1) * 1) w (idx old slot g x y) =
      (hop g (old (root x).1) (old (root y).1), slot (lift Prod.snd y)) :=
  (Match.rowIndex _ _).apply_symm_apply _

variable {old} {adj : V → Finset V} {r : (Tape m e).obj} (p : Shows adj old r)

include p in
theorem Shows.reach {v z : V} (he : z ∈ insert v (adj v)) : Neighborhood.Reach r.1 1 (old v) (old z) := by
  rcases Finset.mem_insert.mp he with rfl | he
  · exact Neighborhood.Reach.refl ..
  by_cases h : v = z
  · subst z; exact Neighborhood.Reach.refl ..
  obtain ⟨j, hj, _⟩ := (p.edge _ _ h).mp he
  exact ⟨_, Or.inr ⟨j, hj⟩, rfl⟩

def Shows.steer (hb : 2 ^ ((e + 1) * 1) ≤ D ^ k + 1) : Sharing.Steering adj (D ^ k) where
  rank v z := (hop r.1 (old v) (old z)).castLE hb
  inject v x hx y hy eq := by
    have hh : hop r.1 (old v) (old x) = hop r.1 (old v) (old y) := Fin.castLE_injective hb eq
    exact old.injective ((expand_hop (p.reach hx)).symm.trans (hh ▸ expand_hop (p.reach hy)))

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # Reading one-hop contacts and their return columns from short masks -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}

abbrev hops (e : ℕ) := (e + 1) * 1
abbrev comparisons (a b : ℕ) := Format.vec a (.vec b (.vec a .bit))
abbrev Info (e : ℕ) := Format.pair (.pair .bit (.vec e .bit))
  (.pair (comparisons (hops e) e) (comparisons (hops e) (hops e)))
abbrev Query (m e : ℕ) := (Neighborhood.Rows m (hops e)).pair (.vec m (Info e))

def prepare (r : (Tape m e).obj) : (Query m e).obj :=
  let g := Neighborhood.expand 1 r.1
  (g, fun v => (r.2 v, Neighborhood.maskRows g r.1 v, Neighborhood.maskRows g g v))

def contact (x : (Info e).obj) (i : B (hops e)) : Prop :=
  i = 0 ∨ (x.2.2 0 0 i = false ∧ ∃ j, x.2.1 0 j i = true ∧ x.1.2 j = true)

def back (x : (Info e).obj) (i : B (hops e)) : B (hops e) :=
  if x.2.2 i 0 0 then 0 else if h : ∃ j, x.2.2 i j 0 = true then h.choose else 0

variable {adj : V → Finset V} {old : V ↪ B m} {r : (Tape m e).obj} (p : Shows adj old r)
  {v z : V} {i : B (hops e)}

include p in
theorem Shows.closed_expand (v : V) (i : B (hops e)) :
    Neighborhood.expand 1 r.1 (old v) i ∈ Set.range old := by
  obtain ⟨y, he, hy⟩ := (Neighborhood.mem
    (g := r.1) (r := 1) (x := old v)).mp ⟨i, rfl⟩
  change y = Neighborhood.expand 1 r.1 (old v) i at hy
  rw [← hy]
  rcases he with rfl|⟨j, rfl⟩
  · exact ⟨v, rfl⟩
  · exact p.closed v j

include p in
theorem Shows.contact_eq (he : Neighborhood.expand 1 r.1 (old v) i = old z) :
    contact ((prepare r).2 (old v)) i ↔
      z ∈ insert v (adj v) ∧ i = hop r.1 (old v) (old z) := by
  simp only [contact, prepare, Neighborhood.maskRows, Neighborhood.origin, he, decide_eq_true_eq,
    decide_eq_false_iff_not, old.injective.eq_iff]
  by_cases h : v = z
  · subst z
    simp
  have hi : i ≠ 0 := by
    rintro rfl
    exact h (old.injective (Neighborhood.origin.symm.trans he))
  have hk : i = hop r.1 (old v) (old z) :=
    Neighborhood.unique he (expand_hop (Neighborhood.mem.mp ⟨i, he⟩))
      (fun e => h (old.injective e.symm))
  rw [← p.edge _ _ h, Finset.mem_insert]
  exact ⟨fun he => ⟨.inr (he.resolve_left hi).2, hk⟩,
    fun he => .inr ⟨h, he.1.resolve_left (Ne.symm h)⟩⟩

theorem back_eq (v : B m) (i : B (hops e)) :
    back ((prepare r).2 v) i = hop r.1 (Neighborhood.expand 1 r.1 v i) v := by
  simp only [back, prepare, Neighborhood.maskRows, Neighborhood.origin, decide_eq_true_eq, hop]

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # Testing a trie edge from two slots and a pair of short hop codes -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}

def fixed : Part M D k d → Prop := Sum.elim Sharing.frozenSlot (fun _ => False)

variable (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)

def link (f : (Info e).obj) (j : B (hops e)) (x y : Part M D k d) : Prop :=
  contact f j ∧ traceAdj (j = 0 ∧ root x = root y)
    (Sharing.frozenSlot (root x)) (Sharing.frozenSlot (root y))
    (Sharing.Geo.steeringCode hD hd hc (j.castLE hb, root y))
    (Sharing.Geo.steeringCode hD hd hc ((back f j).castLE hb, root x))
    (lift (fun _ => ()) x) (lift (fun _ => ()) y)

theorem root_part (x : Host V M D k d) : root (lift Prod.snd x) = (root x).2 := by
  cases x <;> rfl

theorem shape_part (x : Host V M D k d) :
    lift (fun _ => ()) (lift Prod.snd x) = lift (fun _ => ()) x := by cases x <;> rfl

variable {F T X E Z K : Type} {r t : ℕ}
    {C : Z → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
    {S : Sharing C a b Y} {h W₀ R g : ℕ} {W : ℝ} {P : Rounds.Input F a b h D W₀ R g W}
    {old : P.V ↪ B m} {u : (Tape m e).obj} (G : S.Geo P k)
    (p : Shows P.adj old u) (hs : G.steer = p.steer hb)
local notation "T₀" => (G.tree hD hd)
local notation "H" => Host P.V M D k d

theorem fixed_iff (x : H) : fixed (lift Prod.snd x) ↔ (T₀).fixed x := by
  cases x <;> rfl

theorem adj_root {x y : H} (he : y ∈ (T₀).adj x) : (root y).1 ∈ insert (root x).1 (P.adj (root x).1) :=
  (Finset.mem_product.mp (adj_near T₀ (fun _ => Finset.mem_product.mpr
    ⟨Finset.mem_insert_self .., Finset.mem_univ _⟩) he)).1

include hs in
theorem link_iff (x y : H) (i : B (hops e))
    (he : Neighborhood.expand 1 u.1 (old (root x).1) i = old (root y).1) :
    link hD hd hc hb ((prepare u).2 (old (root x).1)) i (lift Prod.snd x) (lift Prod.snd y) ↔
      y ∈ (T₀).adj x ∧ i = hop u.1 (old (root x).1) (old (root y).1) := by
  unfold link
  rw [p.contact_eq he, back_eq, he, root_part, root_part, shape_part, shape_part]
  have near (h : (root y).1 ∈ insert (root x).1 (P.adj (root x).1))
      (hi : i = hop u.1 (old (root x).1) (old (root y).1)) :
      y ∈ (T₀).adj x ↔ traceAdj (i = 0 ∧ (root x).2 = (root y).2)
        (Sharing.frozenSlot (root x).2) (Sharing.frozenSlot (root y).2)
        (Sharing.Geo.steeringCode hD hd hc (i.castLE hb, (root y).2))
        (Sharing.Geo.steeringCode hD hd hc ((hop u.1 (old (root y).1) (old (root x).1)).castLE hb, (root x).2))
        (lift (fun _ => ()) x) (lift (fun _ => ()) y) := by
    have hsame : (root x = root y) ↔ i = 0 ∧ (root x).2 = (root y).2 := by
      constructor
      · intro eq
        rw [hi, eq, hop_self]
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, hz⟩
        exact Prod.ext (old.injective (Neighborhood.origin.symm.trans he)) hz
    have code (a b : Bench P.V M D k) :
        (T₀).code a b = Sharing.Geo.steeringCode hD hd hc
          ((hop u.1 (old a.1) (old b.1)).castLE hb, b.2) := by
      change Sharing.Geo.steeringCode hD hd hc (G.steer.rank a.1 b.1, b.2) = _
      rw [hs]; rfl
    rw [adj_iff T₀ (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩), hsame, code, code, hi]
  constructor
  · rintro ⟨⟨h, hi⟩, eq⟩
    exact ⟨(near h hi).mpr eq, hi⟩
  · rintro ⟨h, hi⟩
    have hr := adj_root hD hd G h
    exact ⟨⟨hr, hi⟩, (near hr hi).mp h⟩

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # Graph headers of the expanded trie -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)

def valid (f : (Info e).obj) (s : B w) : Prop := f.1.1 = true ∧ s ∈ Set.range slot

def frozen (s : B w) : Prop := ∃ z, slot z = s ∧ fixed z

@[simp] theorem frozen_slot (x : Part M D k d) : frozen slot (slot x) ↔ fixed x := by
  simp [frozen, slot.injective.eq_iff]

def enabled (f : (Info e).obj) (s : B w) (j : B (degree e w)) : Prop :=
  let v := Match.rowIndex (hops e) w j
  f.1.1 = true ∧ ∃ x y, slot x = s ∧ slot y = v.2 ∧ link hD hd hc hb f v.1 x y

def record (f : (Info e).obj) (s : B w) : (Child.Suffix (hops e) w (degree e w)).obj :=
  ((decide (valid slot f s), decide (frozen slot s)), fun j =>
    let v := Match.rowIndex (hops e) w j
    if enabled slot hD hd hc hb f s j then
      ((true, decide (¬frozen slot s ∧ ¬frozen slot v.2)), BatchDescent.Trail.hop _ (some v.1), v.2)
    else ((false, false), BatchDescent.Trail.hop _ none, s))

def entries (u : (Tape m e).obj) : (Child.Input m (hops e) w (degree e w)).obj :=
  ((prepare u).1, fun i => record slot hD hd hc hb
    ((prepare u).2 (Match.rowIndex m w i).1) (Match.rowIndex m w i).2)

def graph (u : (Tape m e).obj) : (Child.Graph (m + w) (degree e w)).obj :=
  Child.build _ _ _ _ (entries slot hD hd hc hb u)

variable {old : V ↪ B m} {u : (Tape m e).obj} {adj : V → Finset V} (p : Shows adj old u)
local notation "net" => graph slot hD hd hc hb u
local notation "entry" => entries slot hD hd hc hb u
local notation "split" => Match.rowIndex m w
local notation "addr" => host old slot

include p in
theorem valid_iff (x : B (m + w)) :
    valid slot ((prepare u).2 (split x).1) (split x).2 ↔ x ∈ Set.range addr := by
  change (u.2 _).1 = true ∧ _ ↔ _
  rw [p.live]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨s, hs⟩⟩
    refine ⟨(parts V M D k d).symm (v, s), (split).injective ?_⟩
    have eq := (parts V M D k d).apply_symm_apply (v, s)
    rw [host_split]
    exact (congrArg (Prod.map old slot) eq).trans (Prod.ext hv hs)
  · rintro ⟨i, rfl⟩
    rw [host_split]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

include p in
theorem live (x : B (m + w)) : ((net).2 x).1.1 = true ↔ x ∈ Set.range addr := by
  change decide (valid slot ((prepare u).2 (split x).1) (split x).2) = true ↔ _
  rw [decide_eq_true_eq, valid_iff slot p]

theorem fixed_slot (x : Host V M D k d) :
    ((net).2 (addr x)).1.2 = true ↔ fixed (lift Prod.snd x) := by
  change decide (frozen slot (split (addr x)).2) = true ↔ _
  rw [decide_eq_true_eq, host_split, frozen_slot]

def used (x : B (m + w)) (j : B (degree e w)) :=
  enabled slot hD hd hc hb ((prepare u).2 (split x).1) (split x).2 j

theorem spare (x : B (m + w)) (j : B (degree e w)) (hj : ¬used slot hD hd hc hb (u:=u) x j) :
    (net).1 x j = x ∧ ((net).2 x).2 j = (false, false) := by
  have he : ((entry).2 x).2 j = ((false, false), BatchDescent.Trail.hop _ none, (split x).2) :=
    ite_eq_right hj
  exact ⟨Child.build_stay entry x j (congrArg Prod.snd he), congrArg Prod.fst he⟩

include p in
theorem idle (x : B (m + w)) (hx : x ∉ Set.range addr) (j : B (degree e w)) :
    (net).1 x j = x := by
  refine (spare slot hD hd hc hb x j ?_).1
  rintro ⟨hv, s, t, he, _⟩
  exact hx ((valid_iff slot p x).mp ⟨hv, s, he⟩)

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # The enabled columns are exactly the incident trie edges -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)
variable {F T X E Z K : Type} {r t : ℕ}
    {C : Z → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
    {S : Sharing C a b Y} {h W₀ R g : ℕ} {W : ℝ} {P : Rounds.Input F a b h D W₀ R g W}
    {old : P.V ↪ B m} {u : (Tape m e).obj} (G : S.Geo P k)
    (p : Shows P.adj old u) (hs : G.steer = p.steer hb)
local notation "T₀" => (G.tree hD hd)
local notation "H" => Host P.V M D k d
local notation "net" => graph slot hD hd hc hb u
local notation "entry" => entries slot hD hd hc hb u
local notation "split" => Match.rowIndex m w
local notation "col" => Match.rowIndex (hops e) w
local notation "addr" => host old slot
local notation "ix" => idx old slot (Prod.fst u)
local notation "test" => used slot hD hd hc hb (u:=u)

include hs in
theorem columns (x : H) (j : B (degree e w)) :
    test (addr x) j ↔ ∃ y ∈ (T₀).adj x, ix x y = j := by
  unfold used enabled
  rw [host_split]
  have live := (p.live _).mpr ⟨(root x).1, rfl⟩
  constructor
  · rintro ⟨_, v, z, hv, hz, hl⟩
    have eq : v = lift Prod.snd x := slot.injective hv
    subst v
    obtain ⟨i, hi⟩ := p.closed_expand (root x).1 (col j).1
    let y := (parts P.V M D k d).symm (i, z)
    have hr : ((root y).1, lift Prod.snd y) = (i, z) := (parts P.V M D k d).apply_symm_apply _
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hr
    have he : Neighborhood.expand 1 u.1 (old (root x).1) (col j).1 = old (root y).1 := by rw [h₁, hi]
    obtain ⟨hadj, hh⟩ := (link_iff hD hd hc hb G p hs x y (col j).1 he).mp (h₂.symm ▸ hl)
    refine ⟨y, hadj, (col).injective ?_⟩
    rw [idx_split, h₂, hz, ← hh]
  · rintro ⟨y, hy, rfl⟩
    rw [idx_split]
    have he := expand_hop (p.reach (adj_root hD hd G hy))
    exact ⟨live, _, _, rfl, rfl, (link_iff hD hd hc hb G p hs x y _ he).mpr ⟨hy, rfl⟩⟩

include hs in
theorem used_column (x y : H) (hy : y ∈ (T₀).adj x) :
    (net).1 (addr x) (ix x y) = addr y ∧
      ((net).2 (addr x)).2 (ix x y) = (true, decide (y ∈ (T₀).core x)) := by
  have used := (columns slot hD hd hc hb G p hs x _).mpr ⟨y, hy, rfl⟩
  have he : ((entry).2 (addr x)).2 (ix x y) =
      ((true, decide (¬frozen slot (split (addr x)).2 ∧ ¬frozen slot (col (ix x y)).2)),
        BatchDescent.Trail.hop _ (some (col (ix x y)).1), (col (ix x y)).2) := ite_eq_left used
  rw [host_split, idx_split] at he
  constructor
  · have hx := Child.build_hop entry (addr x) (ix x y) _ _ (congrArg Prod.snd he)
    dsimp only [Option.elim] at hx
    rw [host_split] at hx
    refine hx.trans ?_
    apply (split).symm_apply_eq.mpr
    rw [host_split]
    exact Prod.ext (expand_hop (p.reach (adj_root hD hd G hy))) rfl
  · refine (congrArg Prod.fst he).trans ?_
    simp only [frozen_slot, fixed_iff hD hd G, Trie.core, Finset.mem_filter, hy, true_and]

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # Replicating each block label with its static child address -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)

abbrev input (m e h l : ℕ) := Format.pair (Fmt.rows m e h (.addr l)) (Header m e)
abbrev labels (m h l w : ℕ) := Format.vec (m + w) (.vec h (.addr (l + w)))

abbrev output (m e h l w : ℕ) := Format.pair (Fmt.rows (m + w) (degree e w) h (.addr (l + w)))
  (.vec (m + w) (.pair (.pair .bit .bit) (.pair (Group.Flags (degree e w)) (.vec h (.addr (l + w))))))

variable {h l : ℕ}

def tape (r : (input m e h l).obj) : (Tape m e).obj := (fun i => (r.1 i).1, r.2)

def label (w : ℕ) (r : (input m e h l).obj) : (labels m h l w).obj :=
  fun i j => let v := Match.rowIndex m w i
    (Match.rowIndex l w).symm ((r.1 v.1).2 j, v.2)

def join (x : (Format.pair (Child.Graph (m + w) (degree e w)) (labels m h l w)).obj) :
    (output m e h l w).obj :=
  (fun i => (x.1.1 i, x.2 i), fun i => ((x.1.2 i).1, (x.1.2 i).2, x.2 i))

def write (r : (input m e h l).obj) : (output m e h l w).obj :=
  join (graph slot hD hd hc hb (tape r), label w r)

theorem label_at (r : (input m e h l).obj) (i : B (m + w)) (j : B h) :
    Match.rowIndex l w (label w r i j) =
      ((r.1 (Match.rowIndex m w i).1).2 j, (Match.rowIndex m w i).2) :=
  (Match.rowIndex l w).apply_symm_apply _

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # Correctness of the printed host graph -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)
variable {F T X E Z K : Type} {r t : ℕ}
    {C : Z → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
    {S : Sharing C a b Y} {h W₀ R g : ℕ} {W : ℝ} {P : Rounds.Input F a b h D W₀ R g W}
    {old : P.V ↪ B m} {u : (Tape m e).obj} (G : S.Geo P k)
    (p : Shows P.adj old u) (hs : G.steer = p.steer hb)
local notation "T₀" => (G.tree hD hd)
local notation "H" => Host P.V M D k d
local notation "net" => graph slot hD hd hc hb u
local notation "addr" => host old slot
local notation "ix" => idx old slot (Prod.fst u)
local notation "test" => used slot hD hd hc hb (u:=u)

include hs

private theorem classify (x : H) (j : B (degree e w)) :
    (∃ y ∈ (T₀).adj x, ix x y = j) ∨
      ((net).1 (addr x) j = addr x ∧ ((net).2 (addr x)).2 j = (false, false)) := by
  by_cases h : test (addr x) j
  · exact .inl ((columns slot hD hd hc hb G p hs _ _).mp h)
  · exact .inr (spare slot hD hd hc hb _ _ h)

local notation "data" => used_column slot hD hd hc hb G p hs
local notation "inspect" => classify slot hD hd hc hb G p hs

theorem closed (v : H) (j : B (degree e w)) : (net).1 (addr v) j ∈ Set.range addr := by
  rcases inspect v j with ⟨z, hz, rfl⟩|⟨he, _⟩
  · exact ⟨z, (data _ _ hz).1.symm⟩
  · exact ⟨v, he.symm⟩

theorem reciprocal (i : B (m + w)) (j : B (degree e w)) (hn : (net).1 i j ≠ i) :
    ∃! t, (net).1 ((net).1 i j) t = i := by
  by_cases hi : i ∈ Set.range addr
  swap
  · exact (hn (idle slot hD hd hc hb p i hi j)).elim
  obtain ⟨v, rfl⟩ := hi
  rcases inspect v j with ⟨z, hz, rfl⟩|⟨he, _⟩
  swap
  · exact (hn he).elim
  rw [(data _ _ hz).1] at hn ⊢
  refine ⟨ix z v, (data _ _ ((T₀).adj_symm hz)).1, fun j he => ?_⟩
  rcases inspect z j with ⟨t, ht, rfl⟩|⟨hh, _⟩
  · exact congrArg (ix z) ((addr).injective ((data _ _ ht).1.symm.trans he))
  · exact (hn (hh.symm.trans he)).elim

theorem edge (v z : H) :
    z ∈ (T₀).adj v ↔ ∃ j, (net).1 (addr v) j = addr z ∧ (((net).2 (addr v)).2 j).1 = true := by
  constructor
  · intro h
    exact ⟨ix v z, (data _ _ h).1, congrArg Prod.fst (data _ _ h).2⟩
  rintro ⟨j, he, h⟩
  rcases inspect v j with ⟨t, ht, rfl⟩|⟨_, hh⟩
  · exact (addr).injective ((data _ _ ht).1.symm.trans he) ▸ ht
  · rw [hh] at h; cases h

theorem core (v z : H) :
    z ∈ (T₀).core v ↔ ∃ j, (net).1 (addr v) j = addr z ∧ (((net).2 (addr v)).2 j).2 = true := by
  constructor
  · intro h
    have hd := data _ _ (Finset.mem_filter.mp h).1
    exact ⟨ix v z, hd.1, by rw [hd.2]; exact decide_eq_true h⟩
  rintro ⟨j, he, h⟩
  rcases inspect v j with ⟨t, ht, rfl⟩|⟨_, hh⟩
  · have e := (addr).injective ((data _ _ ht).1.symm.trans he)
    subst z
    rw [(data _ _ ht).2] at h
    exact of_decide_eq_true h
  · rw [hh] at h; cases h

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # Short bundle names from a colored atlas and local key aliases -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Surface Surface.Local
open Unification.OmegaNetworks.Compression.Sphere.Layout (Alphabet Key Place item)
open scoped Classical

variable {F T V E X K : Type} [Fintype V] {r t M n B d h R q g : ℕ}
  {Y : Alphabet V} {a b : Wire} (s : Stage F (M * r) (M * t) T V E X) (A : Key.Source Y a b s)
  (c : Atlas V E B d h) (π : Palette c R q) (β : V ⊕ ℕ → K)

def coordinate (hc : ∀ v, (s.scene.cell v).stations.length ≤ n) (i : Place s.scene.cell) :
    Bool × Fin n := (decide ((item s.scene.cell i).label.role = .collector), Fin.castLE (hc i.1) i.2)

def marking (hc : ∀ v, (s.scene.cell v).stations.length ≤ n)
    (hs : A.src = c.src) (ht : A.dst = c.dst) (hR : 2 ≤ R) (hl : s.Layout c.src c.dst g)
    (hd : Distinct (c.near 1) s β) : Marking (Key.share s A) (Fin q) (Bool × Fin n) K where
  mark := π.mark
  number := coordinate s hc
  key := β ∘ Key.name s.hidden
  atCell i j h he := by
    obtain ⟨v, i⟩ := i
    obtain ⟨w, j⟩ := j
    change v = w at h
    subst w
    have eq : i = j := Fin.ext (congrArg (fun p : Bool × Fin n => p.2.val) he)
    rw [eq]
  atKey v j hj k hk he := (Key.name s.hidden).injective <|
    hd v v (.refl ..) _ (Key.mem_filter.mp hj) _ (Key.mem_filter.mp hk) he
  across e i j hi hj he := by
    apply (Key.name s.hidden).injective
    have h' : c.near 1 (A.src e) (A.dst e) := by rw [hs, ht]; exact c.near_edge e
    exact hd _ _ h' _ (Key.mem_filter.mp hi) _ (Key.mem_filter.mp hj) he
  marks e he := by
    apply π.distinguish _ he
    change c.near R (A.src e) (A.dst e)
    rw [hs, ht]
    exact (c.near_edge e).mono (by omega)
  seams v e f he hf eq := by
    have pair (j : E) (hj : uses (Key.share s A) v j) :
        c.near 1 v (A.src j) ∧ c.near 1 v (A.dst j) := by
      change A.src j = v ∨ A.dst j = v at hj
      rw [hs, ht] at hj ⊢
      rcases hj with rfl|rfl
      · exact ⟨.refl .., c.near_edge _⟩
      · exact ⟨(c.near_edge _).symm, .refl ..⟩
    have h₁ := π.injective_at hR (pair e he).1 (pair f hf).1 (Prod.mk.inj eq).1
    have h₂ := π.injective_at hR (pair e he).2 (pair f hf).2 (Prod.mk.inj eq).2
    rw [hs] at h₁
    rw [ht] at h₂
    exact c.links (Prod.ext h₁ h₂)
  ports v e he := by
    change A.src e = v ∨ A.dst e = v at he
    rw [hs, ht] at he
    obtain ⟨⟨j, z⟩, hj, rfl⟩ := List.mem_map.mp ((hl.incident v e).mpr he)
    exact ⟨z, hj⟩

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# Reading a short neighbor address from colors

Only occupied cells have a color. Colors can repeat between blocks
and outside the neighborhood of a cell.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print

open Coloring Assembly Surface.Local
open scoped Classical

abbrev Step (d : ℕ) := B ((d + 1) * 1)
abbrev Sight (d : ℕ) (X : Type) := Step d → Step d → X

variable {d m h q R : ℕ} {X V E : Type}

def search (f : Step d → Option X) (x : X) : Step d :=
  if f 0 = some x then 0 else if H : ∃ i, f i = some x then H.choose else 0

theorem search_hit (f : Step d → Option X) (x : X) (h : ∃ i, f i = some x) :
    f (search f x) = some x := by
  unfold search
  rw [dite_eq_left h]
  split_ifs with h'
  · exact h'
  · exact h.choose_spec

def Sight.turn (o : Sight d (Option X)) (x y : X) : Step d :=
  search (o (search (o 0) x)) y

def scan (a : Atlas V E m d h) (f : B m × B h → X) (x : B m × B h) : Sight d X :=
  fun i j => f (a.around 1 (a.around 1 x i) j)

variable {a : Atlas V E m d h} (π : Palette a R q) (hR : 2 ≤ R)

def colors (v : V) := scan a (a.fill π.mark) (a.coord v)

include hR in
theorem recognized {v w : V} (h : a.near 1 v w) (i : Step d) :
    a.fill π.mark (a.around 1 (a.coord v) i) = some (π.mark w) ↔
      a.around 1 (a.coord v) i = a.coord w := by
  constructor
  · intro e
    by_cases hi : a.around 1 (a.coord v) i ∈ Set.range a.coord
    · obtain ⟨z, hz⟩ := hi
      rw [← hz, a.fill_at] at e
      exact hz.symm.trans (congrArg a.coord (π.injective_at hR
        ((a.around_iff 1 v z).mp ⟨i, hz.symm⟩) h (Option.some.inj e)))
    · simp [a.fill_away _ hi] at e
  · intro e; rw [e, a.fill_at]

include hR in
theorem located {v w : V} (h : a.near 1 v w) :
    a.around 1 (a.coord v) (search (colors π v 0) (π.mark w)) = a.coord w := by
  have hf (i) : colors π v 0 i = some (π.mark w) ↔ a.around 1 (a.coord v) i = a.coord w := by
    simpa only [colors, scan, Atlas.around_zero] using recognized π hR h i
  exact (hf _).mp (search_hit _ _ (by
    obtain ⟨i, hi⟩ := (a.around_iff 1 v w).mpr h
    exact ⟨i, (hf i).mpr hi⟩))

include hR in
theorem turn_eq {v w : V} (h : a.near 1 v w) (x : Fin q) :
    (colors π v).turn (π.mark w) x = search (colors π w 0) x := by
  unfold Sight.turn
  congr 1
  funext i
  change a.fill π.mark (a.around 1 (a.around 1 (a.coord v) _) i) = _
  rw [located π hR h]
  simp [colors, scan]

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# Cell data recovered from the terminal motion record

The exterior widths are read at the original immobile marks. The
new information consists of two chunk shapes per station and one per
seam end. Absolute motion-history indices are replaced by aliases.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Surface Surface.Local
open Unification.OmegaNetworks.Compression.Sphere.Layout (Alphabet Key Place item Profile secondList)

abbrev Vector (M : ℕ) := Fin M → ℕ

structure Shapes (M : ℕ) where
  rows : List (Vector M × Vector M)
  ports : List (Vector M)

variable {F T V E X J I K N Z : Type} {r t M n q : ℕ}
  {s : Stage F (M * r) (M * t) T V E X}

def shapeStamp (s : Stage F (M * r) (M * t) T V E X) (p : Profile s.scene.cell s.scene.level) (v : V) :
    Shapes M where
  rows := (secondList s.scene.cell v).map fun i =>
    (fun j => ((p.1 (.inr i)).val j).val, fun j => ((p.2 i).val j).val)
  ports := (s.scene.cell v).ports.map fun i j => ((p.1 (.inl i.1)).val j).val

def indexed {A : Type} (l : List A) := List.ofFn fun i : Fin l.length => (i.val, l.get i)

def ofTile (u : Tile F (M * r) (M * t) q K N) (mark : Fin q) (number : ℕ → Role → Z)
    (ext : Option N → Bool → ℕ) (b : Shapes M) : Sheet F (Fin q) Z K M r t where
  mark := mark
  rows := (indexed u.rows).zipWith (fun ⟨j, x⟩ d =>
    ⟨number j x.role, x.pos, ext x.name, x.reads, x.reads.toFinset, x.label, d.1, d.2⟩) b.rows
  ports := u.ports.zipWith (fun j d => ⟨j.1, j.2.1, d⟩) b.ports
  catalog := u.catalog.image (fun j => (j.1, Key.info (M * t) j.2))

variable {R : Reference J I N V E T X} {β : V ⊕ ℕ → K}
  {B : Record F (M * r) (M * t) V E K N} (h : Matches R.world β s B)

theorem indexed_rows (v : V) :
    indexed (B.rows v) = (secondList s.scene.cell v).map (fun i => (i.2.val, h.row i)) := by
  have he : (s.scene.cell v).stations.length = (B.rows v).length := (h.rows v).length_eq
  unfold indexed secondList
  rw [List.map_map, ← List.ofFn_eq_map]
  apply List.ext_get
  · simp [he]
  · intro i hi hj
    rw [List.get_ofFn, List.get_ofFn]
    rfl

variable [Fintype V] {Y : Alphabet V} {a b : Wire} {Q : Key.Source Y a b s}
  (m : Marking (Key.share s Q) (Fin q) Z K) (hkey : m.key = β ∘ Key.name s.hidden)

include h hkey

theorem footprint (v : V) : ((Key.share s Q).seen v).image m.key = B.footprint v := by
  rw [← h.footprint v]
  ext i
  simp only [Finset.mem_image, hkey, Function.comp_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, Key.mem_filter.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, rfl⟩ := Key.exists_name _ _ (h.known v j hj)
    exact ⟨k, Key.mem_filter.mpr hj, rfl⟩

private theorem visible (i : Place s.scene.cell) :
    ((Key.share s Q).reads i).image m.key = (h.row i).reads.toFinset := by
  obtain ⟨u, hu, hd⟩ := (h.represents i).label
  rw [← hu]
  ext j
  simp only [Finset.mem_image, hkey, Function.comp_apply, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, List.mem_toFinset.mp (hd.1.symm ▸ Key.mem_filter.mp hk), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have ht := hd.1 ▸ List.mem_toFinset.mpr hk
    obtain ⟨j, rfl⟩ := Key.exists_name _ _ ((h.represents i).known k ht)
    exact ⟨j, Key.mem_filter.mpr ht, rfl⟩

theorem ofTile_eq (L : Order.Rules (Key.share s Q)) (size : V → ℕ) (number : ℕ → Role → Z)
    (ext : V → Option N → Bool → ℕ) (p : Profile s.scene.cell s.scene.level)
    (hnum : ∀ i, m.number i = number i.2.val (h.row i).role)
    (hext : ∀ i b, cond b (L.right.ports i).length (L.left.ports i).length = ext i.1 (h.row i).name b)
    (hlabel : ∀ i, L.label i = (h.row i).label ∧ (L.reads i).map m.key = (h.row i).reads)
    (hinfo : ∀ k, ((Key.alphabet Y (M * t) s.hidden).width k, L.signal k) =
      Key.info (M * t) (kind size s.hidden (Key.name s.hidden k))) (v : V) :
    ofTile ⟨B.body m.edge v, catalog size β s v⟩ (m.mark v) number (ext v) (shapeStamp s p v) =
      m.sheet L p v := by
  have hp : (s.scene.cell v).ports = B.ports v := by
    have hh := h.ports v
    change (s.scene.cell v).ports = (B.ports v).map id at hh
    simpa using hh
  unfold ofTile Marking.sheet
  congr 1
  · change (indexed (B.rows v)).zipWith _ (shapeStamp s p v).rows = _
    rw [indexed_rows h]
    simp only [shapeStamp, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]
    apply List.map_congr_left
    intro i hi
    obtain ⟨l, _, heq⟩ := List.mem_map.mp hi
    have hj : i.1 = v := congrArg Sigma.fst heq.symm
    have hl := hlabel i
    have hv := visible h m hkey i
    have he := (h.represents i).pos
    simp only [Marking.rowData, hnum i, he, hl.1, hl.2, hv, hext, hj]
  · change ((B.ports v).map _).zipWith _ (shapeStamp s p v).ports = _
    rw [← hp]
    simp only [shapeStamp, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]
    rfl
  · change (catalog size β s v).image _ = ((Key.share s Q).seen v).image _
    have hi (j : Key V s.hidden) :
        m.entry L j = (β (Key.name s.hidden j), Key.info (M * t) (kind size s.hidden (Key.name s.hidden j))) :=
      Prod.ext (congrFun hkey j) (hinfo j)
    ext x
    simp only [catalog, Finset.image_image, Finset.mem_image, Function.comp_apply, hi]
    constructor
    · rintro ⟨j, hj, hx⟩
      obtain ⟨k, rfl⟩ := Key.exists_name _ _ (h.known v _ hj)
      exact ⟨k, Key.mem_filter.mpr hj, hx⟩
    · rintro ⟨k, hk, hx⟩
      exact ⟨_, Key.mem_filter.mp hk, hx⟩

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# Local tests for a global profile

Only the source records the shape of a seam. Unused selector fields
have quota zero, so their only possible assignment is zero.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical
open Unification.OmegaNetworks.Compression.Sphere.Layout (Alphabet Sharing Profile Place secondList item)

structure Quotas (J Z : Type) where
  mark : J
  rows : List (Z × ℕ × ℕ)
  ports : List ((J × J) × ℕ)

variable {F U X E V K J Z A I : Type} {M r t : ℕ}

def Quotas.items (q : Quotas J Z) : Set (Axis J Z × ℕ) :=
  {k | (∃ p ∈ q.ports, p.1.1 = q.mark ∧ k = (.inl p.1.2, p.2)) ∨
    (∃ i ∈ q.rows, k = (.inr (false, i.1), i.2.1) ∨ k = (.inr (true, i.1), i.2.2))}

def quota (q : Option (Quotas J Z)) (i : Axis J Z) : ℕ :=
  if h : ∃ n, ∃ t ∈ q, (i, n) ∈ t.items then h.choose else 0

def Quotas.stamp (q : Quotas J Z) (f : J → Axis J Z → Vector M) : Shapes M where
  rows := q.rows.map fun i => (f q.mark (.inr (false, i.1)), f q.mark (.inr (true, i.1)))
  ports := q.ports.map fun p => f p.1.1 (.inl p.1.2)

namespace Marking
variable {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (m : Marking S J Z A) (e : E → ℕ)

def quotas (v : V) : Quotas J Z :=
  ⟨m.mark v, (secondList C v).map fun i => (m.number i, (item C i).a, (item C i).b),
    (C v).ports.map fun p => (m.edge p.1, e p.1)⟩

theorem row_here (v : V) (i : Place C) : i ∈ secondList C v ↔ i.1 = v := by
  constructor
  · rintro hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩

theorem items (v : V) (i : Axis J Z) (n : ℕ) :
    (i, n) ∈ (m.quotas e v).items ↔ ∃ j, m.address j = (v, i) ∧ cost C e j = n := by
  constructor
  · rintro (⟨_, hp, he, hi⟩|⟨_, hx, hi⟩)
    · obtain ⟨⟨j, w⟩, hj, rfl⟩ := List.mem_map.mp hp
      have hs : S.src j = v := by
        rcases S.meets v (j, w) hj with h|h
        · exact h
        · exact (m.marks j (he.trans (congrArg m.mark h.symm))).trans h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      exact ⟨.inl (.inl j), Prod.ext hs rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have he := (row_here v j).mp hj
      rcases hi with hi|hi <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      · exact ⟨.inl (.inr j), Prod.ext he rfl, rfl⟩
      · exact ⟨.inr j, Prod.ext he rfl, rfl⟩
  · rintro ⟨(j|j)|j, hj, rfl⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    · obtain ⟨w, hw⟩ := m.ports (S.src j) j (.inl rfl)
      exact .inl ⟨_, List.mem_map_of_mem hw, rfl, rfl⟩
    · exact .inr ⟨_, List.mem_map_of_mem ((row_here _ j).mpr rfl), .inl rfl⟩
    · exact .inr ⟨_, List.mem_map_of_mem ((row_here _ j).mpr rfl), .inr rfl⟩

variable (loc : V ↪ I) (qs : I → Option (Quotas J Z))
  (hl : ∀ v, qs (loc v) = some (m.quotas e v)) (hv : ∀ i ∉ Set.range loc, qs i = none)

include hl hv in
theorem target_eq (i : I) (j : Axis J Z) :
    quota (qs i) j = Pick.target (m.shapeSeat loc) (cost C e) (i, j) := by
  have he (n : ℕ) : (∃ t ∈ qs i, (j, n) ∈ t.items) ↔
      ∃ k, m.shapeSeat loc k = (i, j) ∧ cost C e k = n := by
    constructor
    · rintro ⟨t, ht, hj⟩
      by_cases hi : i ∈ Set.range loc
      · obtain ⟨v, rfl⟩ := hi
        rw [hl] at ht
        cases Option.some.inj ht
        obtain ⟨k, hk, rfl⟩ := (m.items e v j n).mp hj
        exact ⟨k, congrArg (Prod.map loc id) hk, rfl⟩
      · simp [hv i hi] at ht
    · rintro ⟨k, hk, rfl⟩
      change (loc (m.address k).1, (m.address k).2) = (i, j) at hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact ⟨_, hl _, (m.items ..).mpr ⟨k, rfl, rfl⟩⟩
  unfold quota Pick.target
  split_ifs with ht
  · obtain ⟨k, hk, he⟩ := (he _).mp ht.choose_spec
    exact he.symm.trans ((m.shapeSeat loc).injective.extend_apply _ _ _).symm |>.trans
      (congrArg _ hk)
  · symm
    apply Function.extend_apply'
    rintro ⟨k, hk⟩
    exact ht ⟨_, (he _).mpr ⟨k, hk, rfl⟩⟩

end Marking
end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-! # Extracting shape budgets, shapes and their scalar signs locally -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Surface Surface.Local Finset
open Unification.OmegaNetworks.Compression.Sphere.Layout (Alphabet Key Place item Profile secondList)

variable {F T V E X J I K N Z : Type} {r t M q : ℕ}
  {s : Stage F (M * r) (M * t) T V E X}

def ofBody (b : Body F r t q K N) (mark : Fin q) (number : ℕ → Role → Z) : Quotas (Fin q) Z :=
  ⟨mark, (indexed b.rows).map fun ⟨i, x⟩ => (number i x.role, x.a, x.b),
    b.ports.map fun j => (j.1, j.2.2)⟩

variable [Fintype V] {Y : Alphabet V} {a b : Wire} {Q : Key.Source Y a b s}
  {R : Reference J I N V E T X} {β : V ⊕ ℕ → K}
  {B : Record F (M * r) (M * t) V E K N} (h : Matches R.world β s B)
  (m : Marking (Key.share s Q) (Fin q) Z K)

theorem ofBody_eq (number : ℕ → Role → Z) (hnum : ∀ i, m.number i = number i.2.val (h.row i).role)
    (v : V) : ofBody (B.body m.edge v) (m.mark v) number = m.quotas s.scene.level v := by
  have hp : (s.scene.cell v).ports = B.ports v := by
    have hh := h.ports v
    change (s.scene.cell v).ports = (B.ports v).map id at hh
    simpa using hh
  have he (i : E) : s.scene.level i = B.level i := h.level i
  simp only [ofBody, Record.body, Marking.quotas, indexed_rows h, ← hp, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i _
    exact Prod.ext (hnum i).symm (Prod.ext (h.represents i).left.symm (h.represents i).right.symm)
  · apply List.map_congr_left
    intro i _
    exact Prod.ext rfl (he i.1).symm

theorem stamp_eq {I : Type} (loc : V ↪ I) (p : Profile s.scene.cell s.scene.level)
    {z : ℕ} (hz : ∀ j, cost s.scene.cell s.scene.level j < 2 ^ z) (v : V)
    (read : Fin q → Axis (Fin q) Z → Vector M)
    (ha : ∀ w, (w = v ∨ ∃ e, uses (Key.share s Q) v e ∧ Q.src e = w) → ∀ i j,
      read (m.mark w) i j = ((m.select loc _ hz).write p (loc w, i) j).val) :
    (m.quotas s.scene.level v).stamp read = shapeStamp s p v := by
  simp only [Marking.quotas, Quotas.stamp, shapeStamp, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hh := (Marking.row_here _ _).mp hi
    subst v
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact (ha _ (.inl rfl) _ _).trans (m.select_first loc _ hz p i j)
    · exact (ha _ (.inl rfl) _ _).trans (m.select_second loc _ hz p i j)
  · apply List.map_congr_left
    intro i hi
    exact funext fun j => (ha _ (.inr ⟨i.1, Q.meets v i hi, rfl⟩) _ _).trans
      (m.select_seam loc _ hz p i.1 j)

private theorem shuffle_map {A B : Type} (f : A → B) (g : B → Vector M) (l : List A) :
    Plant.shuffle g (List.finRange M) (l.map f) = Plant.shuffle (g ∘ f) (List.finRange M) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, Plant.shuffle, ih, Function.comp_apply, List.map_map, Function.comp_def]

def Shapes.sign (F : Type) [Field F] (p : Shapes M) : F :=
  (-1) ^ Plant.shuffle id (List.finRange M) (p.rows.map Prod.fst ++ p.ports) *
  (-1) ^ Plant.shuffle id (List.finRange M) (p.rows.map Prod.snd)

theorem sign_stamp [Field F] (p : Profile s.scene.cell s.scene.level) :
    ∏ v, (shapeStamp s p v).sign F = p.sign := by
  unfold Layout.Profile.sign
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  let f (i : Layout.Marked s.scene.cell) (j : Fin M) := ((p.1 (Layout.source s.scene.cell i)).val j).val
  let g (i : Place s.scene.cell) (j : Fin M) := ((p.2 i).val j).val
  have ha : (shapeStamp s p v).rows.map Prod.fst ++ (shapeStamp s p v).ports =
      (Layout.firstList s.scene.cell v).map f := by
    simp only [Layout.firstList, shapeStamp, List.map_append, List.map_map]
    rfl
  have hb : (shapeStamp s p v).rows.map Prod.snd = (secondList s.scene.cell v).map g := by
    simp only [shapeStamp, List.map_map]; rfl
  rw [Shapes.sign, ha, hb, shuffle_map, shuffle_map]
  rfl

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# A single window for the final shape selection

A window contains the indicated station widths, the terminal records
and the proposed shape digits. Its score rejects invalid digits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Surface Surface.Local Coloring

structure Face (F : Type) (r t q : ℕ) (K N : Type) where
  ext : Option N → Bool → ℕ
  color : Fin q
  tile : Tile F r t q K N

abbrev Ballot (M q D k z : ℕ) := Axis (Fin q) (Number D k) → Digits M z

abbrev Lens (F K N : Type) (M r t q D k z d : ℕ) :=
  Sight d (Option (Face F (M * r) (M * t) q K N) × Ballot M q D k z)

variable {F K N : Type} {M r t q D k z d : ℕ}

def number (h : 0 < D ^ k) (i : ℕ) (j : Role) : Number D k :=
  (decide (j = .collector), ⟨i % D ^ k, Nat.mod_lt _ h⟩)

namespace Lens
variable (v : Lens F K N M r t q D k z d) (h : 0 < D ^ k)

def tone : Sight d (Option (Fin q)) := fun i j => (v i j).1.map Face.color

def nearby (j : Fin q) := v 0 (search (v.tone 0) j)
def read (x : Fin q) (j : Axis (Fin q) (Number D k)) : Vector M :=
  fun i => ((v.nearby x).2 j i).val

def ask := (v 0 0).1.map fun x => ofBody x.tile.toBody x.color (number h)

def valid := ∀ i, tally ((v 0 0).2 i) = quota (v.ask h) i

def plan (x : Face F (M * r) (M * t) q K N) : Shapes M :=
  (ofBody x.tile.toBody x.color (number h)).stamp v.read

def score [Field F] : F :=
  if v.valid h then (v 0 0).1.elim 1 (fun x => (v.plan h x).sign F) else 0

def keys : Finset (Fin q × K) :=
  Finset.univ.biUnion fun j => ((v.nearby j).1.elim ∅ (fun x => x.tile.footprint)).image (j, ·)

theorem keys_at (j : Fin q) (a : K) :
    (j, a) ∈ v.keys ↔ a ∈ (v.nearby j).1.elim ∅ (fun x => x.tile.footprint) := by
  simp [keys]

def page : Option (Page F (Fin q) (Number D k) K M r t) :=
  (v 0 0).1.map (fun x => (ofTile x.tile x.color (number h) x.ext (v.plan h x), v.keys))

end Lens

variable {V E : Type} {m b R : ℕ} {a : Atlas V E m d b} (π : Palette a R q)
  (f : V → Face F (M * r) (M * t) q K N) (sel : B m × B b → Ballot M q D k z)

def lens (a : Atlas V E m d b) (f : V → Face F (M * r) (M * t) q K N)
    (sel : B m × B b → Ballot M q D k z) (x : B m × B b) : Lens F K N M r t q D k z d :=
  scan a (fun i => (a.fill f i, sel i)) x

theorem center (x : B m × B b) : lens a f sel x 0 0 = (a.fill f x, sel x) := by
  simp [lens, scan]

variable (hf : ∀ i, (f i).color = π.mark i)
include hf

theorem tones (v : V) : (lens a f sel (a.coord v)).tone = colors π v := by
  have e (i) : (a.fill f i).map Face.color = a.fill π.mark i := by
    by_cases h : i ∈ Set.range a.coord
    · obtain ⟨w, rfl⟩ := h
      simp [a.fill_at, hf]
    · simp [a.fill_away _ h]
  exact funext fun i => funext fun j => e _

theorem close_by (hR : 2 ≤ R) {v w : V} (h : a.near 1 v w) :
    (lens a f sel (a.coord v)).nearby (π.mark w) = (some (f w), sel (a.coord w)) := by
  rw [Lens.nearby, tones π f sel hf]
  simp only [lens, scan, Atlas.around_zero, located π hR h, Atlas.fill_at]

end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-! # Agreement between terminal labels and the physical drawing -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print

open Surface Surface.Local Coloring Finset
open Unification.OmegaNetworks.Compression.Sphere.Layout (Alphabet Key Profile)
open scoped Classical

variable {F T V E X K N : Type} [Fintype V] {r t M q D k m d b R z : ℕ}
  {s : Stage F (M * r) (M * t) T V E X} {Y : Alphabet V} {x y : Wire} {Q : Key.Source Y x y s}
  {a : Atlas V E m d b} (π : Palette a R q) (hp : 0 < D ^ k)
  (W : Marking (Key.share s Q) (Fin q) (Number D k) K) (rules : Order.Rules (Key.share s Q))
  (f : V → Face F (M * r) (M * t) q K N)

structure Aligned : Prop where
  radius : 2 ≤ R
  mark : W.mark = π.mark
  color : ∀ i, (f i).color = π.mark i
  near : ∀ i, a.near 1 (Q.src i) (Q.dst i)
  quotas : ∀ i, ofBody (f i).tile.toBody (f i).color (number hp) = W.quotas s.scene.level i
  keys : ∀ i, (f i).tile.footprint = ((Key.share s Q).seen i).image W.key
  sheet : ∀ p i, ofTile (f i).tile (f i).color (number hp) (f i).ext (shapeStamp s p i) =
    W.sheet rules p i

namespace Aligned
variable {π hp W rules f} (A : Aligned π hp W rules f)
  (hz : ∀ j, cost s.scene.cell s.scene.level j < 2 ^ z)
  (p : Profile s.scene.cell s.scene.level) (sel : B m × B b → Ballot M q D k z)

abbrev ballots (_ : Aligned π hp W rules f) (hz : ∀ j, cost s.scene.cell s.scene.level j < 2 ^ z)
    (p : Profile s.scene.cell s.scene.level) : B m × B b → Ballot M q D k z :=
  fun v i => (W.select a.coord _ hz).write p (v, i)

include A

theorem connected {e : E} {v w : V} (hv : uses (Key.share s Q) v e) (hw : uses (Key.share s Q) w e) :
    a.near 1 v w := by
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · exact .refl ..
  · exact A.near _
  · exact (A.near _).symm
  · exact .refl ..

theorem observes (v : V) :
    W.Observes v (fun j k => (j, k) ∈ (lens a f sel (a.coord v)).keys) := by
  apply W.observes
  intro i hi w hw e
  rw [Lens.keys_at, A.mark, close_by π f sel A.color A.radius (A.connected hi hw)]
  simp only [Option.elim_some, A.keys]

theorem plan (v : V) : (lens a f (A.ballots hz p) (a.coord v)).plan hp (f v) = shapeStamp s p v := by
  rw [Lens.plan, A.quotas]
  apply stamp_eq W a.coord p hz
  intro w hw i j
  have hn : a.near 1 v w := by
    rcases hw with rfl|⟨e, he, rfl⟩
    · exact .refl ..
    · exact A.connected he (.inl rfl)
  rw [Lens.read, A.mark, close_by π f _ A.color A.radius hn]

theorem page (v : V) :
    (lens a f (A.ballots hz p) (a.coord v)).page hp =
      some (W.sheet rules p v, (lens a f (A.ballots hz p) (a.coord v)).keys) := by
  rw [Lens.page, center, Atlas.fill_at, Option.map_some, A.plan hz p v, A.sheet]

theorem valid_iff :
    (∀ i, (lens a f sel i).valid hp) ↔
      ((W.select a.coord _ hz).read (fun i => sel i.1 i.2)).isSome := by
  let qs i := (lens a f sel i).ask hp
  have ha (v) : qs (a.coord v) = some (W.quotas s.scene.level v) := by
    simp [qs, Lens.ask, center, Atlas.fill_at, A.quotas]
  have hv (i) (h : i ∉ Set.range a.coord) : qs i = none := by
    simp [qs, Lens.ask, center, a.fill_away _ h]
  rw [W.select_some]
  change (∀ i j, _ = quota (qs i) j) ↔ _
  simp only [W.target_eq s.scene.level a.coord qs ha hv, center, Pick.accepts, Prod.forall]

theorem score [Field F] :
    ∏ i, (lens a f sel i).score hp =
      ((W.select a.coord _ hz).read (fun i => sel i.1 i.2)).elim 0 Layout.Profile.sign := by
  cases he : (W.select a.coord _ hz).read (fun i => sel i.1 i.2) with
  | none =>
    have hf : ¬ ∀ i, (lens a f sel i).valid hp := by rw [A.valid_iff hz sel, he]; simp
    obtain ⟨i, hi⟩ := not_forall.mp hf
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  | some p =>
    have hw := ((W.select a.coord _ hz).valid _ _).mp he
    have ht : sel = A.ballots hz p := funext fun i => funext fun j => congrFun hw (i, j)
    have hv : ∀ i, (lens a f sel i).valid hp := (A.valid_iff hz sel).mpr (by simp [he])
    subst sel
    simp only [Option.elim_some, Lens.score, hv, ite_true, center]
    rw [← sign_stamp p, ← prod_subset (subset_univ (univ.map a.coord)), prod_map]
    · simp [Atlas.fill_at, A.plan]
    · intro i _ hi
      have ha : i ∉ Set.range a.coord := by simpa [Set.mem_range] using hi
      simp [a.fill_away _ ha]

end Aligned
end Unification.OmegaNetworks.Compression.Sphere.Print
end

/-!
# Recovering relay addresses from a two-step view

The origin has index zero. Every other neighboring host occurs
once after deduplication. This determines both orientations of a link.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print
open Classical Coloring Assembly Surface.Local
open Unification.OmegaNetworks.Compression.Sphere.Layout (Sharing Node)

variable {V E : Type} {m d h R q : ℕ} {a : Atlas V E m d h} (π : Palette a R q)

theorem turn_hop (hR : 2 ≤ R) {v w u : V} (hv : a.near 1 v w) (hu : a.near 1 w u) :
    (colors π v).turn (π.mark w) (π.mark u) = Children.hop a.graph (a.coord w).1 (a.coord u).1 := by
  rw [turn_eq π hR hv]
  by_cases e : (a.coord w).1 = (a.coord u).1
  · have := a.coord.injective (Prod.ext e hu.1)
    subst u
    simp [search, colors, scan, Atlas.fill_at]
  · exact Neighborhood.unique (congrArg Prod.fst (located π hR hu)) (Children.expand_hop hu.2) (Ne.symm e)

variable {D k n M b : ℕ}

def wiring (hD : D = 2 ^ n) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ ((d + 1) * 1) ≤ D ^ k + 1)
    (slot : Children.Part M D k n ↪ B b) (o : Sight d (Option (Fin q))) :
    Guide (Spot (Fin q) (Number D k) M) (Sharing.radius k * n) (Children.degree d b) where
  branch x y j :=
    let code := Sharing.Geo.steeringCode hD hd hc ((o.turn x.1 y.1).castLE hb, y.2)
    if Sharing.frozenSlot x.2 then code else fun i => if i.val < j.val then code i else false
  next x y := (Match.rowIndex _ b).symm (o.turn (root x).1 (root y).1, slot (lift Prod.snd y))

variable {F T X K Z : Type} [Field F] [Fintype V] [Fintype E] [Fintype K]
  {r t : ℕ} {C : V → Surface.Cell F (M * r) (M * t) T E X} {x y : Wire} {Y : Layout.Alphabet K}
  {S : Sharing C x y Y} {T₀ R₀ g : ℕ} {W : ℝ} {P : Rounds.Input F x y h D T₀ R₀ g W}
  (G : S.Geo P k) (L : Marking S (Fin q) (Number D k) Z) (old : P.V ↪ B m)
  (hb : 2 ^ ((d + 1) * 1) ≤ D ^ k + 1)

structure CircuitMap : Prop where
  coord : ∀ i, (a.coord i).1 = old (G.site i).1
  slot : ∀ i, L.spot i = (π.mark (S.home i), G.slot i)
  rank : ∀ v w, G.steer.rank v w = (Children.hop a.graph (old v) (old w)).castLE hb
  near : ∀ e, a.near 1 (S.src e) (S.dst e)
  radius : 2 ≤ R

namespace CircuitMap
variable {π G L old hb} (A : CircuitMap π G L old hb)
  (hD : D = 2 ^ n) (hd : 4 ≤ D) (slot : Children.Part M D k n ↪ B b)
  {e : E → ℕ} (p : Layout.Profile C e) (j u : ℕ)

local notation "H" => G.layout hD hd p j
local notation "net" => S.backdrop.emitted p j
local notation "guide" => wiring hD hd G.chunks hb slot
local notation "idx" => Children.idx old slot a.graph

include A

theorem contact (i : (net).E) : a.near 1 (S.home ((net).src i)) (S.home ((net).dst i)) := by
  rcases i with ⟨i, z|z|z⟩|⟨i, z⟩|⟨i, z⟩|⟨i, z⟩
  · exact .refl ..
  · exact A.near _
  · exact .refl ..
  · exact A.near _
  · exact .refl ..
  · exact .refl ..

theorem linked {i : (net).E} {v w : S.Position} (hv : touches net v i) (hw : touches net w i) :
    a.near 1 (S.home v) (S.home w) := by
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · exact .refl ..
  · exact A.contact p j i
  · exact (A.contact p j i).symm
  · exact .refl ..

theorem follows {v : S.Position} (i : (net).E) (hi : touches net v i) :
    Follows H L.spot (guide (colors π (S.home v))).branch i := by
  intro s
  have he := turn_hop π A.radius (A.linked p j hi (touches_side net s i))
    (A.linked p j (touches_side net s i) (touches_side net (!s) i))
  rw [A.slot, A.slot]
  funext l
  simp only [wiring, he, A.coord]
  unfold Layout.Trie.address
  simp only [Sharing.Geo.place, A.rank]
  rfl

theorem go (v w : Node S.Position (Sharing.radius k * n))
    (hnear : a.near 1 (S.home (root v)) (S.home (root w))) :
    (guide (colors π (S.home (root v)))).next (lift L.spot v) (lift L.spot w) = pointer H idx v w := by
  have he := turn_hop π A.radius (.refl a 1 _) hnear
  have hs (z : Node S.Position (Sharing.radius k * n)) :
      lift Prod.snd (lift L.spot z) = lift Prod.snd ((H).place z).1 := by
    cases z with
    | inl i => exact congrArg (fun z => Sum.inl z.2) (A.slot i)
    | inr i => exact congrArg (fun z => Sum.inr (z.2, i.2)) (A.slot i.1)
  have ht (z : Node S.Position (Sharing.radius k * n)) :
      (root ((H).place z).1).1 = (G.site (S.home (root z))).1 := by cases z <;> rfl
  simp only [wiring, root_lift, A.slot, he, A.coord, hs, pointer, Children.idx, ht]

theorem emit (rules : Order.Rules S) (v : Node S.Position (Sharing.radius k * n))
    (req : Request F (Fin q) (Number D k) Z M r t (Sharing.radius k * n) (Children.degree d b))
    (hs : req.sheet = L.sheet rules p (S.home (root v)))
    (ho : L.Observes (S.home (root v)) req.known) (hv : req.seat = lift L.spot v)
    (hg : req.guide = guide (colors π (S.home (root v)))) :
    req.emit j u = some ((L.names p j u H idx).star ((H).routed (rules.script p j) u) v) := by
  rw [Request.emit, hv, hg, hs, root_lift, L.inventory_eq rules p j _ _ ho]
  apply congrArg some
  symm
  apply printed H u L.lane (L.unique p j) (pointer H idx) (rules.script p j) L.spot v (L.same p j _)
    _ (fun i hi => A.follows hD hd slot p j i hi)
  intro s i hi
  apply A.go hD hd slot p j
  exact A.linked p j (hi ▸ end_root H u s i) (end_root H u (!s) i)

end CircuitMap
end Unification.OmegaNetworks.Compression.Sphere.Print
end
