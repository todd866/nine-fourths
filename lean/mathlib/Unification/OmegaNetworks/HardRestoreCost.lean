-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardDelivery
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

section
/-!
# Balanced binary trees gathering a fixed set of ports

Heap position zero is unused. The root has room for an outside
connection and each leaf can connect to a port.
-/

namespace Unification.OmegaNetworks.Packing.Tree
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

end Unification.OmegaNetworks.Packing.Tree
end

/-! # A fixed contact tree at each terminal -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Detour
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
end Unification.OmegaNetworks.Packing.Detour
end

/-!
# Bounded-degree host for tether restoration

Give each parked frozen member a private splitting tree. Its leaves
are outlets. The outlets and the old core use a common contact switch.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Tether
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

end Unification.OmegaNetworks.Packing.Tether
end

/-! # One programmable trivalent permutation network -/

noncomputable section
namespace Unification.OmegaNetworks.Packing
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
  obtain ⟨G, eval, tri, size⟩ := h.diagram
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
end Unification.OmegaNetworks.Packing
end

/-!
# Deploying simultaneous permutation layers

All copies use the same hardware. Each active port has
its own wire along the paths joining the terminals to the programmed
network. Both ends of unused port are pinned.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Rotor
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

end Unification.OmegaNetworks.Packing.Rotor
end

/-!
# Common support of a rotor and its gathering trees

The support leaves one free connection at every root. It does not
depend on the demand, layer count, port assignment or permutation.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Rotor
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

end Unification.OmegaNetworks.Packing.Rotor
end

/-! # Realizing the good contacts by permutation networks and direct links -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Delivery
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

end Unification.OmegaNetworks.Packing.Delivery
end

/-! # Degree-three support shared by all good contacts -/

noncomputable section
namespace Unification.OmegaNetworks.Packing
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

end Unification.OmegaNetworks.Packing
end

/-!
# Attaching the contact trees to the rotor

Common core support consists of three parts. Each site has one rotor
and its gathering trees. Each output terminal has at most one direct
link, and each input terminal has one contact tree for exceptional traffic.
The full support adds tether connections at the input terminals.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Rotor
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

end Unification.OmegaNetworks.Packing.Rotor
end

/-! # Wire cost of all permutation layers and their direct links -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Delivery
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

end Unification.OmegaNetworks.Packing.Delivery
end

/-!
# Routing exceptional units through their two contact trees

Descend to the tip assigned to the destination, cross its unique link,
then climb to the receiving terminal. The group label stays fixed.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Detour

variable {w : ℕ} {X : Type}
local notation "L" => Nat.clog 2 w

def steps (w : ℕ) := 2 * Nat.clog 2 w + 3

private def arm (x : X) (pin : Fin w) (k : ℕ) : Hub X w :=
  if k ≤ L then .inr (x, Tree.climb pin k) else .inl x

private theorem owner_arm (x : X) (pin : Fin w) (k : ℕ) : owner (arm x pin k) = x := by
  unfold arm
  split_ifs <;> rfl

private theorem arm_inj (x : X) (pin : Fin w) {i j : ℕ} (hi : i ≤ L + 1) (hj : j ≤ L + 1)
    (he : arm x pin i = arm x pin j) : i = j := by
  unfold arm at he
  split_ifs at he with h h'
  · have eq := (Prod.mk.inj (Sum.inr.inj he)).2
    exact congrArg Fin.val (Tree.climb_injective pin (a₁ := ⟨i, by omega⟩)
      (a₂ := ⟨j, by omega⟩) eq)
  · omega

namespace Switch
variable (sw : Switch X w) {x y : X}

private theorem arm_adj [Fintype X] (x : X) (pin : Fin w) {i : ℕ} (hi : i ≤ L) :
    arm x pin (i + 1) ∈ sw.adj (arm x pin i) := by
  rcases hi.eq_or_lt with rfl | hi
  · apply sw.adj_symm
    simp [arm]
  · rw [arm, arm, ite_eq_left hi.le, ite_eq_left (by omega)]
    exact sw.adj_inner _ (Tree.climb_adj _ hi)

def path (hx : y ∈ sw.near x) (i : ℕ) : Hub X w :=
  if i ≤ L + 1 then arm x (sw.pin x ⟨y, hx⟩) (L + 1 - i)
  else arm y (sw.pin y ⟨x, sw.sym _ _ hx⟩) (i - (L + 2))

@[simp] theorem path_zero (hx : y ∈ sw.near x) : sw.path hx 0 = .inl x := by simp [path, arm]

@[simp] theorem path_last (hx : y ∈ sw.near x) : sw.path hx (steps w) = .inl y := by
  unfold path steps arm
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem path_adj [Fintype X] (hx : y ∈ sw.near x) {i : ℕ} (hi : i < steps w) :
    sw.path hx (i + 1) ∈ sw.adj (sw.path hx i) := by
  unfold steps at hi
  simp only [path]
  rcases lt_trichotomy i (L + 1) with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_left (by omega), show L + 1 - i = L + 1 - (i + 1) + 1 by omega]
    exact sw.adj_symm _ _ (sw.arm_adj _ _ (by omega))
  · simpa [arm] using sw.adj_bridge x y hx
  · rw [ite_eq_right h.not_ge, ite_eq_right (by omega), show i + 1 - (L + 2) = i - (L + 2) + 1 by omega]
    exact sw.arm_adj _ _ (by omega)

/-- The endpoint owning an intermediate station. -/
def side (w i : ℕ) := decide (Nat.clog 2 w + 1 < i)

theorem path_owner (hx : y ∈ sw.near x) (i : ℕ) :
    owner (sw.path hx i) = if side w i then y else x := by
  by_cases h : i ≤ L + 1
  · simp [path, owner_arm, side, h, not_lt.mpr h]
  · simp [path, owner_arm, side, h, lt_of_not_ge h]

theorem path_inj (hx : y ∈ sw.near x) {i j : ℕ} (hi : i ≤ steps w) (hj : j ≤ steps w)
    (hs : side w i = side w j) (he : sw.path hx i = sw.path hx j) : i = j := by
  unfold steps at hi hj
  have iff : i ≤ L + 1 ↔ j ≤ L + 1 := by
    have : L + 1 < i ↔ L + 1 < j := by simpa [side] using hs
    omega
  unfold path at he
  by_cases h : i ≤ L + 1
  · rw [ite_eq_left h, ite_eq_left (iff.mp h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega
  · rw [ite_eq_right h, ite_eq_right (mt iff.mpr h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega

variable {U G : Type} (group : U → G) (ends : U → Bool → X)
  (h : ∀ u, ends u true ∈ sw.near (ends u false))

def route (p : Fin (steps w) × U) : (G × Hub X w) × (G × Hub X w) :=
  ((group p.2, sw.path (h p.2) p.1.val), (group p.2, sw.path (h p.2) (p.1.val + 1)))

theorem route_adj [Fintype X] (p : Fin (steps w) × U) :
    (sw.route group ends h p).1.1 = (sw.route group ends h p).2.1 ∧
    (sw.route group ends h p).2.2 ∈ sw.adj (sw.route group ends h p).1.2 :=
  ⟨rfl, sw.path_adj (h p.2) p.1.isLt⟩

def rule [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet.Rule K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (Spectral.Packet.Rule.path K (fun i u => (group u, sw.path (h u) i)) (steps w)).congr
    (by simp only [path_zero, path_last]) rfl

theorem packet [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (sw.rule group ends h K).packet

open scoped Classical

/-- Each station on an arm is visited at most once. Count both wire
incidences at a visit, even when both ends have the same owner. -/
theorem route_degree [Fintype U] (z : G × Hub X w) :
    degree (sw.route group ends h) z ≤ 2 *
      degree (fun u => ((group u, ends u false), (group u, ends u true))) (z.1, owner z.2) := by
  let v := (z.1, owner z.2)
  let f (u : U) (s : Bool) := (group u, ends u s)
  let k := degree (fun u => (f u false, f u true)) v
  have each (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {p : Fin (steps w) × U //
        (group p.2, sw.path (h p.2) (p.1.val + n)) = z} ≤ k := by
    let S := {p : Fin (steps w) × U // (group p.2, sw.path (h p.2) (p.1.val + n)) = z}
    let T := {s : U × Bool // f s.1 s.2 = v}
    have hv (p : S) : f p.val.2 (side w (p.val.1.val + n)) = v := by
      unfold v
      refine Eq.trans ?_ (congrArg (fun a => (a.1, owner a.2)) p.property)
      simp only [path_owner]
      cases side w (p.val.1.val + n) <;> rfl
    let index (p : S) : T := ⟨(p.val.2, side w (p.val.1.val + n)), hv p⟩
    have hi : Function.Injective index := by
      rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, u'⟩, hu'⟩ e
      obtain ⟨he, hs⟩ := Prod.mk.inj (congrArg Subtype.val e)
      change u = u' at he
      subst u'
      have t := congrArg Prod.snd (hu.trans hu'.symm)
      have ht : i.val + n = j.val + n := sw.path_inj (h u) (by omega) (by omega) hs t
      have : i = j := Fin.ext (by omega)
      subst j
      rfl
    have hk : Fintype.card T = k := by
      simp only [T, k, degree, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
      exact add_comm _ _
    exact (Fintype.card_le_of_injective index hi).trans_eq hk
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (each 0 (by decide)) (each 1 (by decide)) using 1
  congr! 3

end Switch
end Unification.OmegaNetworks.Packing.Detour
end

/-!
# Routing tethers between frozen members and the core

A short splitting tree may carry the whole frozen charge. The long
addressing trees carry only the load of a single outlet or core endpoint.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Tether
open scoped Classical
open Finset

variable {V G I : Type} {r s w : ℕ} (sw : Detour.Switch (End V r s) w)

/-- Each tether bit has its own index, even when many bits take one route. -/
structure Plan (G I : Type) where
  group : I → G
  dst : I → V
  src : I → V × Fin r
  pin : I → Fin s
  ok : ∀ i, Sum.inr (src i, Tree.tip (pin i)) ∈ sw.near (.inl (dst i))

namespace Plan
variable {sw} (P : Plan sw G I)

abbrev Wire (s w : ℕ) (I : Type) := (Fin (Detour.steps w) × I) ⊕ (Fin (Nat.clog 2 s) × I)

def ends (i : I) (t : Bool) : End V r s :=
  if t then .inr (P.src i, Tree.tip (P.pin i)) else .inl (P.dst i)

def terminal (i : I) : G × Host V r s w := (P.group i, core (P.dst i))
def frozen (i : I) : G × Host V r s w := (P.group i, member (P.src i))
def climb (k : ℕ) (i : I) : G × Host V r s w :=
  (P.group i, .inl (.inr (P.src i, Tree.climb (P.pin i) k)))

def cold := sw.route P.group P.ends P.ok
def hot (q : Fin (Nat.clog 2 s) × I) := (P.climb q.1.val q.2, P.climb (q.1.val + 1) q.2)
def supply := Sum.elim P.cold P.hot

variable [Fintype V]

theorem support (C : V → Finset V) (e : Wire s w I) :
    (P.supply e).1.1 = (P.supply e).2.1 ∧ (P.supply e).2.2 ∈ adj sw C (P.supply e).1.2 := by
  cases e with
  | inl e => exact ⟨rfl, mem_union_left _ (sw.route_adj P.group P.ends P.ok e).2⟩
  | inr e => exact ⟨rfl, branch_adj sw C (P.src e.2) (Tree.climb_adj (P.pin e.2) e.1.isLt)⟩

variable [Fintype I] [Fintype G]

theorem packet (F : Type) [Field F] :
    Spectral.Packet F (fun i => (P.terminal i, P.frozen i)) (fun _ : Unit => P.supply) := by
  have hc := sw.packet P.group P.ends P.ok F
  have hh := Spectral.Packet.path F P.climb (Nat.clog 2 s)
  have h : Spectral.Packet F (fun i => ((P.group i, Sum.inl (P.ends i true)), P.frozen i))
      (fun _ : Unit => P.hot) := by
    unfold frozen member hot
    simpa only [climb, ends, ite_true, Tree.climb_zero, Tree.climb_top] using hh
  exact hc.series h

theorem cardinality : Fintype.card (Wire s w I) =
    (Detour.steps w + Nat.clog 2 s) * Fintype.card I := by simp [Wire, add_mul]

end Plan
end Unification.OmegaNetworks.Packing.Tether
end

/-! # Squared arity on the short splitting trees -/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Finset
open scoped Classical

variable {V G I T : Type} [Fintype I]

private theorem sum_fiber_card [Fintype T] (f : I → T) :
    ∑ i, Fintype.card {j // f j = f i} = ∑ t, (Fintype.card {j // f j = t}) ^ 2 := by
  let n t := Fintype.card {j // f j = t}
  change ∑ i, n (f i) = ∑ t, n t ^ 2
  rw [← Fintype.sum_fiberwise f]
  apply sum_congr rfl
  intro t _
  have he (i : {i // f i = t}) : n (f i.val) = n t := congrArg n i.property
  simp only [he, sum_const, card_univ, Nat.nsmul_eq_mul, pow_two]
  rfl

namespace Tether.Plan
variable {r s w : ℕ} {sw : Detour.Switch (End V r s) w}
  (P : Plan sw G I) (f : I → T)
  (sep : ∀ i j, P.group i = P.group j → P.src i = P.src j → f i = f j)

include sep

/-- All paths visiting a vertex of a splitting tree come from one
frozen tensor. Each contributes at most two incidences there. -/
theorem hot_at (i : I) (k : ℕ) :
    degree P.hot (P.climb k i) ≤ 2 * Fintype.card {j // f j = f i} := by
  have once (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {e : Fin (Nat.clog 2 s) × I // P.climb (e.1.val + n) e.2 = P.climb k i}
        ≤ Fintype.card {j // f j = f i} := by
    let A := {e : Fin (Nat.clog 2 s) × I // P.climb (e.1.val + n) e.2 = P.climb k i}
    have hlabel (a : A) : f a.val.2 = f i := by
      have he := a.property
      simp only [climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at he
      exact sep _ _ he.1 he.2.1
    let send (a : A) : {j // f j = f i} := ⟨a.val.2, hlabel a⟩
    apply Fintype.card_le_of_injective send
    rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ he
    have eq : j = l := congrArg Subtype.val he
    subst l
    have hc := ha.trans hb.symm
    simp only [climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] at hc
    have e := Tree.climb_injective (P.pin j) (a₁ := ⟨a.val + n, by omega⟩)
      (a₂ := ⟨b.val + n, by omega⟩) hc
    have : a = b := Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    subst b
    rfl
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (once 0 (by decide)) (once 1 le_rfl) using 1

variable [Fintype V] [Fintype G] [Fintype T]

/-- Only the short splitting-tree depth multiplies the frozen square
budget. It is independent of the full host degree. -/
theorem hot_squares :
    ∑ z, (degree P.hot z) ^ 2 ≤ 4 * Nat.clog 2 s * ∑ t, (Fintype.card {i // f i = t}) ^ 2 := by
  simp_rw [pow_two (degree P.hot _)]
  rw [weighted_degree, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _k : Fin (Nat.clog 2 s), ∑ i, 4 * Fintype.card {j // f j = f i} := by
      refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
      have := P.hot_at f sep i k.val
      have := P.hot_at f sep i (k.val + 1)
      change degree P.hot (P.climb k.val i) + degree P.hot (P.climb (k.val + 1) i) ≤ _
      omega
    _ = _ := by rw [← mul_sum, sum_fiber_card]; simp [mul_assoc, mul_left_comm]

omit [Fintype V] [Fintype G] [Fintype T] in
theorem hot_max (B : ℝ) (hb : 0 ≤ B) (hB : ∀ t, Fintype.card {j // f j = t} ≤ B)
    (z : G × Host V r s w) : degree P.hot z ≤ 2 * B := by
  by_cases hz : ∃ i k, P.climb k i = z
  · obtain ⟨i, k, rfl⟩ := hz
    have hd : (degree P.hot (P.climb k i) : ℝ) ≤ 2 * Fintype.card {j // f j = f i} := by
      exact_mod_cast P.hot_at f sep i k
    exact hd.trans (mul_le_mul_of_nonneg_left (hB _) (by norm_num))
  · push Not at hz
    simp [degree_sum, arityCost, hot, hz, hb]

omit sep [Fintype V] [Fintype G] [Fintype T] in
/-- A single outlet serves a single core destination. Thus both sides
of any cold route satisfy the same core load bound. -/
theorem cold_max (B : ℝ) (hb : 0 ≤ B)
    (dst : ∀ g v, Fintype.card {i // P.group i = g ∧ P.dst i = v} ≤ B)
    (dest : ∀ i j, P.group i = P.group j → P.src i = P.src j → P.pin i = P.pin j → P.dst i = P.dst j)
    (z : G × Host V r s w) : degree P.cold z ≤ 2 * B := by
  let a i := ((P.group i, P.ends i false), (P.group i, P.ends i true))
  have bound (g : G) (v : End V r s) : degree a (g, v) ≤ B := by
    cases v with
    | inl v =>
      simpa [degree_sum, arityCost, a, ends, sum_boole, Fintype.card_subtype] using dst g v
    | inr v =>
      by_cases he : ∃ i, P.group i = g ∧ (P.src i, Tree.tip (P.pin i)) = v
      · obtain ⟨i, hi, hv⟩ := he
        have hd : degree a (g, .inr v) ≤ Fintype.card {j // P.group j = g ∧ P.dst j = P.dst i} := by
          rw [degree_sum, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
          refine sum_le_sum fun j _ => ?_
          by_cases hj : P.group j = g ∧ (P.src j, Tree.tip (P.pin j)) = v
          · obtain ⟨e, p⟩ := Prod.mk.inj (hj.2.trans hv.symm)
            have := dest j i (hj.1.trans hi.symm) e (Tree.tip_injective p)
            simp [arityCost, a, ends, hj.1, hj.2, this]
          · simp [arityCost, a, ends, hj]
        exact (Nat.cast_le.mpr hd).trans (dst _ _)
      · have hn (i : I) : ¬(P.group i = g ∧ (P.src i, Tree.tip (P.pin i)) = v) :=
          fun h => he ⟨i, h⟩
        simp [degree_sum, arityCost, a, ends, hn, hb]
  have h : (degree P.cold z : ℝ) ≤ 2 * degree a (z.1, Detour.owner z.2) := by
    exact_mod_cast sw.route_degree P.group P.ends P.ok z
  exact h.trans (mul_le_mul_of_nonneg_left (bound _ _) (by norm_num))

end Tether.Plan
end Unification.OmegaNetworks.Packing
end

/-!
# Indexing frozen members and tether outlets

A positive load floor and a bound on the total load at a site give a
bound on the required slots. One outlet per distinct core destination
suffices. Thus a group of parallel bits is never split.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Tether
open Finset
open scoped Classical

variable {I T V : Type} [Fintype I]

/-- Number the occupants of each location without conflicts. -/
theorem number (loc : I → V) (l : I → ℝ) (b : ℝ) (hb : 0 < b)
    (lo : ∀ i, b ≤ l i) (r : ℕ) (hi : ∀ v, push loc l v ≤ r * b) :
    ∃ t : I → Fin r, Function.Injective (fun i => (loc i, t i)) := by
  have slots (v : V) : Nonempty ({i // loc i = v} ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ)]
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = push loc (fun _ => b) v := by
        rw [push, ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype]
      _ ≤ push loc l v := push_le_push loc lo v
      _ ≤ _ := hi v
  let p := fun v => Classical.choice (slots v)
  let t i := p (loc i) ⟨i, rfl⟩
  have aux i v (he : loc i = v) : t i = p v ⟨i, he⟩ := by subst v; rfl
  refine ⟨t, fun i j h => ?_⟩
  obtain ⟨e, h⟩ := Prod.mk.inj h
  rw [aux i _ e, aux j _ rfl] at h
  exact congrArg Subtype.val ((p _).injective h)

/-- Bits of a frozen member have the same outlet exactly when they
have the same core destination. -/
theorem outlets (f : I → T) (v : I → V) (b : ℝ) (hb : 0 < b)
    (lo : ∀ i, b ≤ Fintype.card {j // f j = f i ∧ v j = v i})
    (s : ℕ) (hi : ∀ t, Fintype.card {i // f i = t} ≤ s * b) :
    ∃ pin : I → Fin s, ∀ i j, f i = f j → (pin i = pin j ↔ v i = v j) := by
  let A := Set.range (fun i => (f i, v i))
  let e (i : I) : A := ⟨(f i, v i), i, rfl⟩
  let wt := push e (fun _ => 1)
  let owner (p : A) := p.val.1
  have hw (p : A) : b ≤ wt p := by
    obtain ⟨i, hi⟩ := p.property
    have he : e i = p := Subtype.ext hi
    rw [← he]
    have eq (j : I) : e j = e i ↔ f j = f i ∧ v j = v i := by
      rw [Subtype.ext_iff]
      simp only [e, Prod.mk.injEq]
    simpa only [wt, push, eq, sum_boole, Fintype.card_subtype] using lo i
  have cap t : push owner wt t ≤ s * b := by
    unfold wt
    rw [push_comp]
    change push f (fun _ => 1) t ≤ _
    simpa only [push, sum_boole, Fintype.card_subtype] using hi t
  obtain ⟨p, hp⟩ := number owner wt b hb hw s cap
  refine ⟨p ∘ e, fun i j he => ⟨fun h => ?_, fun h => congrArg p (Subtype.ext (Prod.ext he h))⟩⟩
  exact congrArg (fun z : A => z.val.2) (hp (show (owner (e i), p (e i)) = _ from Prod.ext he h))

end Unification.OmegaNetworks.Packing.Tether
end

/-! # Restoring individual frozen members on the common host -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet
open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {h u : ℕ} {L : Fringe x y T} (G : HostNet F L h u)

def far (i : slots x ⊕ slots y) := G.units.place (portEnd G.diagram i)

/-- Parallel tether bits from one frozen tensor to a core occurrence. -/
def parallelBits (i : slots x ⊕ slots y) :=
  letI : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  Fintype.card {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}

theorem Preserves.parallelBits {h' u' : ℕ} {Q : HostNet F L h' u'} (hq : G.Preserves Q)
    (i : slots x ⊕ slots y) : G.parallelBits i ≤ Q.parallelBits i := by
  obtain ⟨o, _, ho, _⟩ := hq
  simp only [HostNet.parallelBits, Fintype.card_subtype]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, (ho j).trans ((congrArg o hj.2).trans (ho i).symm)⟩

structure Restore (D r s : ℕ) where
  degree : ∀ v, (G.N v).card ≤ D
  slot : T → Fin r
  unique : Function.Injective (fun t => (G.park t, slot t))
  pin : slots x ⊕ slots y → Fin s
  outlet : ∀ i j, L.tensor i = L.tensor j → (pin i = pin j ↔ G.far i = G.far j)
  pins : ∀ x, ↥(Tether.near G.N r s x) ↪ Fin (Tether.width D r s) :=
    (Detour.switch (Tether.near G.N r s) (Tether.near_symm G.N G.ns)
      (Tether.near_card G.N D degree)).pin

theorem restore [Fintype T] (D r s : ℕ) (B b : ℝ) (hb : 0 < b)
    (host : G.Bounded 3 D B) (member_cap : B ≤ L.scale * (r * b))
    (charges : ∀ t, b ≤ L.charge t ∧ L.charge t ≤ s * b)
    (contacts : ∀ i, b ≤ G.parallelBits i) : Nonempty (G.Restore D r s) := by
  have upper (v : G.V × Cell h) : push G.park L.charge v ≤ r * b := by
    apply le_of_mul_le_mul_left _ L.pos
    refine le_trans ?_ ((host.2.2 v.1 v.2).trans member_cap)
    change _ ≤ (G.tetherLoad v : ℝ) + degree G.pair v * (u : ℝ) +
      L.scale * push G.park L.charge v + G.rate * G.past v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨p, hp⟩ := Tether.number G.park L.charge b hb (fun t => (charges t).1) r upper
  obtain ⟨pin, hit⟩ := Tether.outlets L.tensor G.far b hb contacts s
    (fun t => (L.cover t).trans (charges t).2)
  exact ⟨{ degree := host.2.1, slot := p, unique := hp, pin := pin, outlet := hit }⟩

namespace Restore
variable {G} {D r s : ℕ} (A : G.Restore D r s)
local notation "W" => Tether.width D r s

abbrev Space (_ : G.Restore D r s) := Tether.Host G.V r s W

def sw : Detour.Switch (Tether.End G.V r s) W :=
  ⟨Tether.near G.N r s, Tether.near_symm G.N G.ns, A.pins⟩

def plan : Tether.Plan A.sw (Cell h) (slots x ⊕ slots y) where
  group i := (G.far i).2
  dst i := (G.far i).1
  src i := ((G.park (L.tensor i)).1, A.slot (L.tensor i))
  pin := A.pin
  ok i := mem_image_of_mem _ (mem_product.mpr
    ⟨mem_product.mpr ⟨(G.tether i).2.2, mem_univ _⟩, mem_univ _⟩)

def toCore (z : G.V × Cell h) : Cell h × A.Space := (z.2, Tether.core z.1)

theorem core_injective : Function.Injective A.toCore := by
  intro p q he
  simp only [toCore, Tether.core, Prod.mk.injEq, Sum.inl.injEq] at he
  exact Prod.ext he.2 he.1

def toFrozen (t : T) : Cell h × A.Space :=
  ((G.park t).2, Tether.member ((G.park t).1, A.slot t))

theorem frozen_injective : Function.Injective A.toFrozen := by
  intro p q he
  simp only [toFrozen, Tether.member, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at he
  exact A.unique (Prod.ext (Prod.ext he.2.1 he.1) he.2.2)

theorem frozen_eq (i : slots x ⊕ slots y) : A.plan.frozen i = A.toFrozen (L.tensor i) :=
  Prod.ext (G.tether i).2.1 rfl

theorem sep (i j : slots x ⊕ slots y) (hg : A.plan.group i = A.plan.group j)
    (hs : A.plan.src i = A.plan.src j) : L.tensor i = L.tensor j := by
  apply A.frozen_injective
  rw [← frozen_eq, ← frozen_eq, Tether.Plan.frozen, Tether.Plan.frozen, hg, hs]

variable [Fintype T]

omit [Fintype T] in
theorem hot_max (B : ℝ) (hB : 0 ≤ B) (hc : ∀ t, L.charge t ≤ B) (z : Cell h × A.Space) :
    Packing.degree A.plan.hot z ≤ 2 * B :=
  A.plan.hot_max L.tensor A.sep B hB (fun t => (L.cover t).trans (hc t)) z

theorem hot_squares : (∑ z, (Packing.degree A.plan.hot z : ℝ) ^ 2) ≤
    4 * Nat.clog 2 s * ∑ t, (L.charge t) ^ 2 := by
  have h := A.plan.hot_squares L.tensor A.sep
  have h' : (∑ z, (Packing.degree A.plan.hot z : ℝ) ^ 2) ≤
      4 * Nat.clog 2 s * ∑ t, (Fintype.card {i // L.tensor i = t} : ℝ) ^ 2 := by
    exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (L.cover t) 2) (by positivity))

theorem cold_max (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B) (z : Cell h × A.Space) :
    Packing.degree A.plan.cold z ≤ 2 * B := by
  apply A.plan.cold_max B hb _ _ z
  · intro i v
    have ht : (G.tetherLoad (v, i) : ℝ) ≤ B := le_trans (le_add_of_nonneg_right (by positivity))
      ((G.core_le_load v i).trans (host.2.2 v i))
    rw [tetherLoad, port_load] at ht
    simpa [plan, far, push, Prod.ext_iff, and_comm, sum_boole, Fintype.card_subtype] using ht
  · intro i j hg hs hp
    exact congrArg Prod.fst ((A.outlet i j (A.sep i j hg hs)).mp hp)

end Restore
end Unification.OmegaNetworks.Packing.HostNet
end

/-!
# Restoring the frozen border and the degree-four support

Keep the core wires and realize the tethers by one exact packet.
The orientation of each old incidence is retained. Exterior bits
are never identified, even when frozen members share a parking site.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet.Restore
open scoped Classical
open Spectral

variable {F T : Type} {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)

abbrev Wires (_ : G.Restore D r s) :=
  Tether.Plan.Wire s (Tether.width D r s) (slots x ⊕ slots y) ⊕ G.diagram.E

def owner : G.diagram.V ⊕ T → Cell h × A.Space :=
  Sum.elim (A.toCore ∘ G.units.place) A.toFrozen

def oldCore (e : G.diagram.E) :=
  (A.toCore (G.units.place (G.diagram.source e)), A.toCore (G.units.place (G.diagram.target e)))

def supply : A.Wires → (Cell h × A.Space) × (Cell h × A.Space) :=
  Sum.elim A.plan.supply A.oldCore

def adj : A.Space → Finset A.Space := Tether.adj A.sw G.C

theorem support (e : A.Wires) :
    (A.supply e).1.1 = (A.supply e).2.1 ∧ (A.supply e).2.2 ∈ A.adj (A.supply e).1.2 := by
  cases e with
  | inl e => exact A.plan.support G.C e
  | inr e =>
    simp only [supply, Sum.elim_inr, oldCore, G.units.left, G.units.right, toCore, true_and]
    exact Tether.core_adj _ _ (G.edge _)

variable [Fintype T] [Field F] (B : Border F T a b x y) (hB : L.tensor = B.tensor)

def demands (e : (B.attach G.diagram).E) :=
  (A.owner ((B.attach G.diagram).source e), A.owner ((B.attach G.diagram).target e))

include hB in
theorem packet : Packet F (A.demands B) (fun _ : Unit => A.supply) := by
  let flip : slots x ⊕ slots y → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have ht := (A.plan.packet F).orient flip
  have hp := ((ht.keep A.oldCore).place (Sum.elim id id)).reindex
    (Equiv.sumComm G.diagram.E (slots x ⊕ slots y))
  convert hp using 1
  · funext e
    rcases e with e | i | j
    · rfl
    · change (A.plan.terminal (.inl i), A.toFrozen (B.tensor (.inl i))) =
        (A.plan.terminal (.inl i), A.plan.frozen (.inl i))
      rw [A.frozen_eq, hB]
    · change (A.toFrozen (B.tensor (.inr j)), A.plan.terminal (.inr j)) =
        (A.plan.frozen (.inr j), A.plan.terminal (.inr j))
      rw [A.frozen_eq, hB]
  · funext _ e
    cases e <;> rfl

omit [Field F] in
private theorem aligned :
    (B.attach G.diagram).Aligned (fun _ : Unit => A.owner) (fun _ => id) (A.demands B) :=
  fun _ _ => ⟨rfl, rfl⟩

abbrev graph : Diagram F a b :=
  (B.attach G.diagram).replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id) ()

theorem eval : (A.graph B hB).eval = (B.attach G.diagram).eval := by
  funext x y
  simpa only [Fintype.sum_unique] using
    (B.attach G.diagram).eval_replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id) x y

theorem supported (e : (A.graph B hB).E) :
    let p := (A.graph B hB).source e
    let q := (A.graph B hB).target e
    p.1 = q.1 ∧ q.2 ∈ A.adj p.2 := by
  obtain ⟨i, rfl⟩ := ((B.attach G.diagram).cutEdges (A.packet B hB).rule
    (fun _ => A.owner) (fun _ => id) (A.aligned B) ()).surjective e
  exact A.support i.val

theorem arity (p : Cell h × A.Space) :
    (A.graph B hB).arity p ≤ exterior (B.attach G.diagram) A.owner p + Packing.degree A.supply p :=
  (B.attach G.diagram).arity_replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id)
    (A.aligned B) () p

end Unification.OmegaNetworks.Packing.HostNet.Restore
end

/-! # Total load and squared load after restoring bounded degree -/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Finset
open scoped Classical

variable {V W : Type} [Fintype V] {f : V → W}

private theorem push_inj (hf : Function.Injective f) (l : V → ℝ) (v : V) :
    push f l (f v) = l v := by simp [push, hf.eq_iff]

private theorem push_zero (l : V → ℝ) {w : W} (hw : w ∉ Set.range f) :
    push f l w = 0 := by
  have hn v : f v ≠ w := fun h => hw ⟨v, h⟩
  simp [push, hn]

private theorem push_sq (hf : Function.Injective f) (l : V → ℝ) (w : W) :
    (push f l w) ^ 2 = push f (fun v => (l v) ^ 2) w := by
  by_cases h : w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := h
    rw [push_inj hf, push_inj hf]
  · rw [push_zero _ h, push_zero _ h]; norm_num

namespace HostNet.Restore

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)

/-- Charge every parked member and all incident supply bits, also when
coarsening makes some of those bits internal to a site. -/
def charge (p : Cell h × A.Space) := push A.toFrozen L.charge p + Packing.degree A.supply p

theorem charge_nonneg (p : Cell h × A.Space) : 0 ≤ A.charge p :=
  add_nonneg (push_nonneg _ _ L.nonneg _) (Nat.cast_nonneg _)

theorem exterior_covers (B : Border F T a b x y)
    (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)
    (p : Cell h × A.Space) : exterior (B.attach G.diagram) A.owner p ≤ push A.toFrozen L.charge p := by
  let H := B.attach G.diagram
  let f : slots a ⊕ slots b → T :=
    Sum.elim (fun i => (B.src.symm (.inl i)).1) (fun j => (B.dst.symm (.inl j)).1)
  have hf : portEnd H = Sum.inr ∘ f := by funext q; cases q <;> rfl
  have bound (t : T) : push f (fun _ => 1) t ≤ L.charge t := by
    have hi := site_arity H id (.inr t)
    rw [port_load, hf] at hi
    have bit : push f (fun _ => 1) t ≤ (H.arity (.inr t) : ℝ) := by
      rw [show (H.arity (.inr t) : ℝ) = push id (fun i => (H.arity i : ℝ)) (.inr t)
        by exact (push_inj Function.injective_id (fun i => (H.arity i : ℝ)) (.inr t)).symm, hi]
      have eq : push (id ∘ Sum.inr ∘ f) (fun _ => 1) (Sum.inr t : H.V) =
          push f (fun _ => 1) t := by simp only [push, Function.comp_apply, id_eq, Sum.inr.injEq]
      rw [eq]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact bit.trans (cap t)
  change (exterior H A.owner p : ℝ) ≤ _
  rw [port_load, hf]
  change push (A.toFrozen ∘ f) (fun _ => 1) p ≤ _
  rw [← push_comp]
  exact push_le_push A.toFrozen bound p

theorem charge_covers [Field F] (B : Border F T a b x y) (he : L.tensor = B.tensor)
    (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)
    (p : Cell h × A.Space) : (A.graph B he).arity p ≤ A.charge p := by
  have outside := A.exterior_covers B cap p
  have := Nat.cast_le (α := ℝ) |>.mpr (A.arity B he p)
  rw [Nat.cast_add] at this
  exact this.trans (add_le_add_left outside _)

theorem mass :
    ∑ p, A.charge p ≤ 2 * G.X +
      (1 + 2 * (Detour.steps (Tether.width D r s) + Nat.clog 2 s)) * L.Z := by
  have hc : Fintype.card G.diagram.E = G.X := by
    simp [X, Fintype.card_congr G.units.bits]
  rw [show (∑ p, A.charge p) = ∑ t, L.charge t + 2 * Fintype.card A.Wires by
    simp only [charge, sum_add_distrib, sum_push, ← Nat.cast_sum, sum_degree, Nat.cast_mul, Nat.cast_ofNat]]
  unfold Wires
  rw [Fintype.card_sum, Tether.Plan.cardinality, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_add]
  have ht := mul_le_mul_of_nonneg_left L.tethers
    (show (0 : ℝ) ≤ Detour.steps (Tether.width D r s) + Nat.clog 2 s by positivity)
  have hp := L.reserve_nonneg
  unfold Fringe.Z at *
  linarith [L.reserve_nonneg]

omit [Fintype T] in
theorem core_degree (p : Cell h × A.Space) :
    (Packing.degree A.oldCore p : ℝ) = push A.toCore (fun v => (Packing.degree G.pair v : ℝ) * u) p := by
  let pair (e : G.diagram.E) := (G.units.place (G.diagram.source e), G.units.place (G.diagram.target e))
  have hh (z : G.V × Cell h) : Packing.degree pair z = Packing.degree G.pair z * u := by
    rw [← degree_bundle G.pair u z, degree_sum, degree_sum]
    exact Fintype.sum_equiv G.units.bits _ _ (fun e =>
      congrArg (arityCost z) (Prod.ext (G.units.left e) (G.units.right e)))
  change (Packing.degree (fun e => Prod.map A.toCore A.toCore (pair e)) p : ℝ) = _
  simp only [degree_map, hh, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul, push]

private def light (p : Cell h × A.Space) :=
  (Packing.degree A.oldCore p : ℝ) + Packing.degree A.plan.cold p

private theorem light_bound (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B)
    (p : Cell h × A.Space) : A.light p ≤ 3 * B := by
  have hc : (Packing.degree A.oldCore p : ℝ) ≤ B := by
    rw [core_degree]
    by_cases hx : p ∈ Set.range A.toCore
    · obtain ⟨⟨v, i⟩, rfl⟩ := hx
      rw [push_inj A.core_injective]
      exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
        ((G.core_le_load v i).trans (host.2.2 v i))
    · rw [push_zero _ hx]; exact hb
  unfold light
  linarith [A.cold_max B hb host p]

private theorem parts (p : Cell h × A.Space) :
    A.charge p = push A.toFrozen L.charge p + Packing.degree A.plan.hot p + A.light p := by
  simp only [charge, light, supply, Tether.Plan.supply, degree_partition, Nat.cast_add]
  ring

theorem maximum (B Q : ℝ) (hb : 0 ≤ B) (hq : 0 ≤ Q)
    (host : G.Bounded 3 D B) (hQ : ∀ t, L.charge t ≤ Q) (p : Cell h × A.Space) :
    A.charge p ≤ 3 * (B + Q) := by
  have hf : push A.toFrozen L.charge p ≤ Q := by
    by_cases h : p ∈ Set.range A.toFrozen
    · obtain ⟨t, rfl⟩ := h
      rw [push_inj A.frozen_injective]
      exact hQ _
    · rw [push_zero _ h]; exact hq
  rw [parts]
  linarith [A.hot_max Q hq hQ p, A.light_bound B hb host p]

/-- Full-degree routing contributes only a light-arity term. The large
frozen square budget is multiplied only by the short outlet depth. -/
theorem squares (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B) :
    ∑ p, (A.charge p) ^ 2 ≤ 3 * (1 + 4 * Nat.clog 2 s) * (∑ t, (L.charge t) ^ 2) +
      9 * B * ∑ p, A.charge p := by
  have point (p : Cell h × A.Space) : (A.charge p) ^ 2 ≤
      3 * ((push A.toFrozen L.charge p) ^ 2 + (Packing.degree A.plan.hot p : ℝ) ^ 2) + 9 * B * A.charge p := by
    let x := push A.toFrozen L.charge p
    let y : ℝ := Packing.degree A.plan.hot p
    let z := A.light p
    have hx : 0 ≤ x := push_nonneg _ _ L.nonneg _
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have hz : 0 ≤ z := by unfold z light; positivity
    have he : A.charge p = x + y + z := A.parts p
    have ht : z ≤ 3 * B := A.light_bound B hb host p
    change (A.charge p) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2) + 9 * B * A.charge p
    rw [he]
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z),
      mul_nonneg hb hx, mul_nonneg hb hy, mul_le_mul_of_nonneg_right ht hz]
  have := sum_le_sum (fun p (_ : p ∈ univ) => point p)
  simp only [sum_add_distrib, ← mul_sum, push_sq A.frozen_injective, sum_push] at this
  linarith [A.hot_squares]

omit [Fintype T] in
private theorem repeated (b : ℝ) (units : b ≤ u) (contacts : ∀ i, b ≤ G.parallelBits i)
    (e : A.Wires) : b ≤ Fintype.card {i // A.supply i = A.supply e} := by
  let : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  rcases e with (⟨k, i⟩ | ⟨k, i⟩) | e
  · refine (contacts i).trans (Nat.cast_le.mpr ?_)
    unfold parallelBits
    let t (j : {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}) :
        {e // A.supply e = A.supply (.inl (.inl (k, i)))} := ⟨.inl (.inl (k, j.val)), by
      have hh := (A.outlet _ _ j.property.1).mpr j.property.2
      simp only [supply, Tether.Plan.supply, Sum.elim_inl, Tether.Plan.cold, Detour.Switch.route,
        Tether.Plan.ends, plan, j.property.1, j.property.2, hh]⟩
    exact Fintype.card_le_of_injective t (by intro j l h; simpa [t, Subtype.ext_iff] using h)
  · refine (contacts i).trans (Nat.cast_le.mpr ?_)
    unfold parallelBits
    let t (j : {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}) :
        {e // A.supply e = A.supply (.inl (.inr (k, i)))} := ⟨.inl (.inr (k, j.val)), by
      have hh := (A.outlet _ _ j.property.1).mpr j.property.2
      simp only [supply, Tether.Plan.supply, Sum.elim_inl, Sum.elim_inr, Tether.Plan.hot,
        Tether.Plan.climb, plan, j.property.1, j.property.2, hh]⟩
    exact Fintype.card_le_of_injective t (by intro j l h; simpa [t, Subtype.ext_iff] using h)
  · let t (j : Fin u) : {i // A.supply i = A.supply (.inr e)} :=
      ⟨.inr (G.units.bits.symm ((G.units.bits e).1, j)), by
        simp only [supply, Sum.elim_inr, oldCore, G.units.left, G.units.right, Equiv.apply_symm_apply]⟩
    have hi : Function.Injective t := by intro j l he; simpa [t, Subtype.ext_iff] using he
    refine units.trans (Nat.cast_le.mpr ?_)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective t hi

/-- Unoccupied sites have zero charge. Every other site carries at
least one whole original bundle or one surviving frozen member. -/
theorem floor (b : ℝ) (units : b ≤ u) (contacts : ∀ i, b ≤ G.parallelBits i)
    (frozen : ∀ t, b ≤ L.charge t) (p : Cell h × A.Space) :
    A.charge p = 0 ∨ b ≤ A.charge p := by
  unfold charge
  by_cases hf : p ∈ Set.range A.toFrozen
  · obtain ⟨t, rfl⟩ := hf
    rw [push_inj A.frozen_injective]
    exact .inr ((frozen t).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [push_zero _ hf, zero_add]
  by_cases ha : ∃ e, (A.supply e).1 = p ∨ (A.supply e).2 = p
  · obtain ⟨e, he⟩ := ha
    refine .inr ((A.repeated b units contacts e).trans (Nat.cast_le.mpr ?_))
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : A.supply i = A.supply e
    · rcases he with he|he <;> simp [h, arityCost, he]
    · simp [h]
  · push Not at ha
    left
    simp [degree_sum, arityCost, (ha _).1, (ha _).2]

end HostNet.Restore
end Unification.OmegaNetworks.Packing
end

/-! # Original tether multiplicities are lower bounds after cutting -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Freeze
open scoped Classical

variable {F : Type} {a b : Wire} {G : Diagram F a b} (Z : Freeze G)

private theorem parallel_tether (i : slots Z.x ⊕ slots Z.y) (e : G.E)
    (hs : G.source e = G.source (Z.tether i)) (ht : G.target e = G.target (Z.tether i)) :
    ∃ j, Z.tether j = e ∧ Z.border.tensor j = Z.border.tensor i ∧
      portEnd Z.core j = portEnd Z.core i := by
  cases i with
  | inl i =>
    have h : Z.frozen (G.target e) := ht.symm ▸ (Z.input i).property
    obtain ⟨j, hj⟩ := Z.input.surjective ⟨e, h⟩
    have eq : Z.tether (.inl j) = e := congrArg Subtype.val hj
    exact ⟨.inl j, eq, Subtype.ext ((congrArg G.target eq).trans ht),
      Subtype.ext ((congrArg G.source eq).trans hs)⟩
  | inr i =>
    have h : Z.frozen (G.source e) := hs.symm ▸ (Z.output i).property
    obtain ⟨j, hj⟩ := Z.output.surjective ⟨e, h⟩
    have eq : Z.tether (.inr j) = e := congrArg Subtype.val hj
    exact ⟨.inr j, eq, Subtype.ext ((congrArg G.source eq).trans hs),
      Subtype.ext ((congrArg G.target eq).trans ht)⟩

namespace Frame
variable {V : Type} [Fintype V] {h u : ℕ} {Z}
    (H : Z.Frame V h) (hu : 0 < u) (hd : Z.Divisible u)
    (L : Fringe Z.x Z.y Z.Fixed) (hL : L.tensor = Z.border.tensor)

theorem host_parallel
    (hw : ∀ v w, u ∣ Fintype.card {e // G.source e = v ∧ G.target e = w})
    (i : slots Z.x ⊕ slots Z.y) : u ≤ (H.host hu hd L hL).parallelBits i := by
  let Q := H.host hu hd L hL
  let W := {e // G.source e = G.source (Z.tether i) ∧ G.target e = G.target (Z.tether i)}
  have : Nonempty W := ⟨⟨Z.tether i, rfl, rfl⟩⟩
  have lower : u ≤ Fintype.card W := Nat.le_of_dvd Fintype.card_pos (hw _ _)
  refine lower.trans ?_
  choose j he ht hc using fun e : W => Z.parallel_tether i e.val e.property.1 e.property.2
  have far (e : W) : Q.far (j e) = Q.far i :=
    congrArg (fun v : Z.Core => H.place v.val) (hc e)
  let f (e : W) : {p // L.tensor p = L.tensor i ∧ Q.far p = Q.far i} :=
    ⟨j e, by rw [hL]; exact ht e, far e⟩
  have inj : Function.Injective f := by
    intro e e' eq
    exact Subtype.ext ((he e).symm.trans
      ((congrArg (fun p => Z.tether p.val) eq).trans (he e')))
  unfold HostNet.parallelBits
  convert! Fintype.card_le_of_injective f inj using 2

end Frame
end Unification.OmegaNetworks.Packing.Freeze
end
