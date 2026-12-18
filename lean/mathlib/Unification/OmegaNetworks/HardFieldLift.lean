-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardResetLocation
import Unification.OmegaNetworks.HardRestoreCost
import Mathlib.Algebra.BigOperators.Field

section
/-!
# The result of resetting a host

Group-prefixed endpoints keep distinct blocks independent. The common
host contains both core links and possible tethers. Width is measured
in the same unit before and after the reset.
-/

namespace Unification.OmegaNetworks.Packing

variable {V U : Type} [Fintype V] [Fintype U] {h : ℕ}

structure ResetResult (F : Type) [Field F] (a : ℕ) (N : V → Finset V)
    (src dst : U → V) (ix : U → Cell h) (l : V → Cell h → ℝ)
    (u B W : ℝ) (H D : ℕ) where
  vertex : Type
  wire : Type
  [fv : Fintype vertex]
  [fw : Fintype wire]
  core : vertex → Finset vertex
  full : vertex → Finset vertex
  core_symm : ∀ v w, w ∈ core v → v ∈ core w
  full_symm : ∀ v w, w ∈ full v → v ∈ full w
  sub : ∀ v, core v ⊆ full v
  core_degree : ∀ v, (core v).card ≤ 3
  full_degree : ∀ v, (full v).card ≤ D
  positions : Fintype.card vertex ≤ H * 2 ^ (h - a) * Fintype.card V
  le : a ≤ h
  mix : Cell h ≃ₗ[ZMod 2] Cell h
  owner : V × Cell h → Cell a × vertex
  origin : vertex → V
  uniform : ∃ (Y : Type) (_ : Fintype Y) (e : vertex ≃ V × Y), ∀ t, (e t).1 = origin t
  group : ∀ p, (owner p).1 = ancestor le (mix p.2)
  origin_owner : ∀ p, origin (owner p).2 = p.1
  tether : ∀ v z, z ∈ N v → ∀ x, (owner (z, x)).2 ∈ full (owner (v, x)).2
  supply : wire → (Cell a × vertex) × (Cell a × vertex)
  support : ∀ e, (supply e).1.1 = (supply e).2.1 ∧ (supply e).2.2 ∈ core (supply e).1.2
  active : ∀ e t, ∃ q, src q = origin (cond t (supply e).2 (supply e).1).2 ∨
    dst q = origin (cond t (supply e).2 (supply e).1).2
  rule : Spectral.Packet.Rule F (fun i => (owner (src i, ix i), owner (dst i, ix i)))
    (fun _ : Unit => supply)
  cost : Fintype.card wire * u ≤ W * (Fintype.card V * (2 : ℝ) ^ a * B + ∑ v, ∑ x, l v x)
  load : ∀ p, push owner (Function.uncurry l) p + degree supply p * u ≤ 89 * B

attribute [instance] ResetResult.fv ResetResult.fw

/-- Undo the normalization by a single base's capacity. -/
noncomputable def ResetResult.unscale {F : Type} [Field F] {a H D : ℕ} {N : V → Finset V}
    {src dst : U → V} {ix : U → Cell h} {l : V → Cell h → ℝ} {u B W : ℝ} (hb : 0 < B)
    (G : ResetResult F a N src dst ix (fun v x => l v x / B) (u / B) 1 W H D) :
    ResetResult F a N src dst ix l u B W H D := by
  refine { G with cost := ?_, load := ?_ }
  · have hc := G.cost
    simp only [mul_one, ← Finset.sum_div] at hc
    calc
      _ = (Fintype.card G.wire : ℝ) * (u / B) * B := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hb.le).trans_eq (by field_simp)
  · intro p
    have hc := G.load p
    rw [show Function.uncurry (fun v x => l v x / B) = fun p => Function.uncurry l p / B from rfl,
      push_div, ← mul_div_assoc, ← add_div, mul_one, div_le_iff₀ hb] at hc
    exact hc

end Unification.OmegaNetworks.Packing
end

/-!
# The reset as an exact wire packet

Good contacts use the fixed reserved links. Exceptional ones have their
own paths in the contact trees. All sites project to a group and a slot
in the common trivalent host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

-- Freeze the same finite enumeration as the delivery packet.
instance {P U' X W : Type} [Fintype P] [Fintype X] [Fintype U']
    {leaf : P → X} {point : U' → Bool → P} {good : U' → Prop}
    {edge : U' → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
    {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l' : P → ℝ}
    (p : Delivery leaf point good edge outLeaf cap Y w out l' u) :
    Fintype (p.Wires R) := inferInstance

abbrev Space (V : Type) (h a L : ℕ) := R.Host (Site V (h - a)) L

def terminal (p : V × Cell h) := ((Z.leaf p).drop a, D.terminal p)

def owner (p : V × Cell h) : Cell a × Space R V h a L :=
  (Z.group p.2, R.input (Z.terminal D p))

def mainPlace (x : Site V h × R.Hardware) : Cell a × Space R V h a L :=
  (x.1.group a, Sum.inl (x.1.drop a, x.2))

def treePlace (x : Cell a × Detour.Hub (Site V (h - a) × Fin Y) L) : Cell a × Space R V h a L :=
  (x.1, R.hub x.2)

theorem place_source (q : {i // Z.good i}) (t : Bool) :
    mainPlace R (D.source R q t) = Z.owner (L := L) D R (T.point q.val t) := by
  exact Prod.ext (Z.group_end _ t) rfl

variable (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
variable (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

abbrev Exceptional := {i : U // ¬Z.good i}
abbrev Wires := D.Wires R ⊕ (Fin (Detour.steps L) × Z.Exceptional)

def treeRoute := sw.route (fun i : Z.Exceptional => Z.group (T.ix i.val))
  (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val)

def supply : Z.Wires (L := L) D R → (Cell a × Space R V h a L) × (Cell a × Space R V h a L) :=
  Sum.elim (fun e => Prod.map (mainPlace R) (mainPlace R) (D.supply R e))
    (fun e => Prod.map (treePlace R) (treePlace R) (Z.treeRoute D sw ok e))

def rule :
    Spectral.Packet.Rule F (fun i => (Z.owner D R (T.point i false), Z.owner D R (T.point i true)))
      (fun _ : Unit => Z.supply D R sw ok) := by
  have hf := D.deployRule R
  have hp := hf.place (mainPlace (V := V) (h := h) (a := a) (L := L) R)
  apply Spectral.Packet.Rule.partition Z.good
  · exact hp.congr (by simp only [Z.place_source]) rfl
  · exact (sw.rule (fun i : Z.Exceptional => Z.group (T.ix i.val))
      (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) F).place (treePlace R)

theorem supported (e : Z.Wires (L := L) D R) :
    let z := Z.supply D R sw ok e
    z.1.1 = z.2.1 ∧ z.2.2 ∈ R.links sw (peer o) z.1.2 := by
  cases e with
  | inl e =>
    refine ⟨D.same_group R (Site.group a) (fun i _ => ?_) e, R.links_net sw _ ?_⟩
    · rw [Z.group_end, Z.group_end]
    · exact D.supply_mem R (Site.drop a) (peer o) (fun q => D.peer_relative q false) e
  | inr e =>
    have ha := sw.route_adj (fun i : Z.Exceptional => Z.group (T.ix i.val))
      (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) e
    exact ⟨ha.1, R.links_detour sw _ ha.2⟩

end Unification.OmegaNetworks.Packing.Schedule
end

/-! # Incidence budget on the permutation hardware -/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Finset
open scoped Classical

private theorem add_degree {S A B : Type} [Fintype A] [Fintype B]
    (f : A → S × S) (g : B → S × S) (v : S) :
    degree (Sum.elim f g) v = degree f v + degree g v := by
  rw [degree_sum, degree_sum, degree_sum, Fintype.sum_sum_type]
  rfl

variable {F : Type} [Field F] {Y w n : ℕ} (R : Rotor F Y w)

namespace Rotor

private theorem walk_inj (t : Bool) (i : Fin Y) (j : Fin w) {k l : ℕ}
    (hk : k ≤ Nat.clog 2 w + 1) (hl : l ≤ Nat.clog 2 w + 1)
    (he : R.walk t i j k = R.walk t i j l) : k = l := by
  cases k <;> cases l
  · rfl
  · cases he
  · cases he
  · rename_i k l
    have eq : Tree.climb j k = Tree.climb j l := by simpa [walk] using he
    exact congrArg (fun a => a.val + 1)
      (Tree.climb_injective j (a₁ := ⟨k, by omega⟩) (a₂ := ⟨l, by omega⟩) eq)

private theorem layer_degree (v : R.Hardware) :
    Packing.degree (R.layerEdge (n := n)) v ≤ 3 * n := by
  rw [degree_sum, Fintype.sum_sigma]
  calc
    _ ≤ ∑ _i : Fin n, 3 := by
      apply sum_le_sum
      intro i _
      rcases v with v | v
      · have ht : (∑ e, if R.pos e = v then 1 else 0) ≤ 3 := by
          simpa only [sum_boole, Nat.cast_id, Fintype.card_subtype] using R.degree v
        simp only [Fintype.sum_sum_type] at ht
        simp only [arityCost, layerEdge, edge, Sum.inl.injEq, sum_add_distrib]
        omega
      · simp [arityCost, layerEdge]
    _ = _ := by simp [mul_comm]

variable {A : Type} [Fintype A] (p q : A → Fin Y) (lane : A → Fin n × Fin w)

/-- A path visits each vertex at most once, hence contributes at most
two incidences there. -/
private theorem path_degree (t : Bool) (v : R.Hardware) :
    Packing.degree (R.pathEdge t p lane) v ≤ 2 * Fintype.card A := by
  let : DecidableEq R.Hardware := Classical.typeDecidableEq _
  have once (a : A) (k : ℕ) (hk : k ≤ 1) :
      (∑ j : Fin (Nat.clog 2 w + 1), if R.walk t (p a) (lane a).2 (j.val + k) = v then 1 else 0) ≤ 1 := by
    rw [sum_boole, Nat.cast_id]
    apply card_le_one.mpr
    intro i hi j hj
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact Fin.ext (Nat.add_right_cancel (R.walk_inj _ _ _ (by omega) (by omega) he))
  rw [degree_sum, Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ _a : A, 2 := by
      refine sum_le_sum fun a _ => ?_
      simp only [arityCost, pathEdge, sum_add_distrib]
      exact Nat.add_le_add (once a 0 (by decide)) (once a 1 le_rfl)
    _ = _ := by simp [mul_comm]

theorem supply_degree (v : R.Hardware) :
    Packing.degree (R.supply p q lane) v ≤ 3 * n + 4 * Fintype.card A := by
  rw [supply, add_degree, add_degree]
  have := R.layer_degree (n := n) v
  have := R.path_degree p lane false v
  have := R.path_degree q lane true v
  omega

end Rotor

namespace Delivery

variable {P U X W : Type} [Fintype P] [Fintype U] [Fintype X]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u)

private theorem degree_inside (x : X) (v : R.Hardware) :
    degree (d.inside R) (x, v) = degree (R.supply (d.inputAt x) (d.outputAt x) (d.lane x)) v := by
  let : DecidableEq R.Hardware := Classical.typeDecidableEq _
  rw [degree_sum, degree_sum, Fintype.sum_sigma, sum_eq_single x]
  · simp only [inside, arityCost, Prod.mk.injEq, true_and]
    exact sum_congr rfl (fun _ _ => by congr 1)
  · intro y _ hy
    simp [inside, arityCost, hy]
  · simp

omit [Fintype X] in
private theorem degree_links (x : X) (v : R.Hardware) :
    degree (fun q => (d.target R q false, d.target R q true)) (x, v) ≤
      Fintype.card (GoodEnd leaf point good x) := by
  let : DecidableEq (X × R.Hardware) := Classical.typeDecidableEq _
  have hb : (∑ q : {i // good i}, ∑ t : Bool, if leaf (point q.val t) = x then 1 else 0) =
      Fintype.card (GoodEnd leaf point good x) := by
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  have h (q : {i // good i}) (t : Bool) :
      (if d.target R q t = (x, v) then 1 else 0) ≤ if leaf (point q.val t) = x then 1 else 0 := by
    by_cases ht : d.target R q t = (x, v)
    · have he : leaf (point q.val t) = x := congrArg Prod.fst ht
      simp [he, ht]
    · simp [ht]
  rw [degree_sum, ← hb]
  apply sum_le_sum
  intro q _
  rw [Fintype.sum_bool, add_comm]
  unfold arityCost
  exact Nat.add_le_add (h q false) (h q true)

/-- Bound both endpoints of all supply wires on each absolute host site.
This includes repeated incidences and both ends of a loop. -/
theorem incidence (hY : 0 < Y) (hw : 0 < w) (x : X × R.Hardware) :
    degree (d.supply R) x ≤ 8 * (d.layers x.1 * Y * w) := by
  obtain ⟨x, v⟩ := x
  rw [supply, add_degree, degree_inside]
  have hi := R.supply_degree (d.inputAt x) (d.outputAt x) (d.lane x) v
  have hd := degree_links R d x v
  have he := d.card_ends x
  have hl : d.layers x ≤ d.layers x * Y * w :=
    (Nat.le_mul_of_pos_right _ hY).trans (Nat.le_mul_of_pos_right _ hw)
  change _ ≤ 8 * (d.layers x * Y * w)
  omega

end Delivery
end Unification.OmegaNetworks.Packing
end

/-! # Per-site bounds on loads and wires in the reset packet -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

private def dest (p : V × Cell h) := (Z.group p.2, Z.terminal D p)

private theorem leaf_of_dest {p q : V × Cell h} (e : Z.dest D p = Z.dest D q) :
    Z.leaf p = Z.leaf q := by
  apply Site.group_drop (Z.leaf_depth p) (Z.leaf_depth q)
  · rw [Z.leaf_group, Z.leaf_group]
    exact congrArg Prod.fst e
  · exact congrArg (fun z => z.2.1) e

private theorem leaf_bound {X : Type} (f : V × Cell h → X)
    (he : ∀ p q, f p = f q → Z.leaf p = Z.leaf q) (x : X) :
    push f (Function.uncurry l) x ≤ 3 := by
  by_cases h : ∃ p, f p = x
  · obtain ⟨p, rfl⟩ := h
    refine le_trans ?_ ((Z.at_leaf (Z.leaf p)).trans (by norm_num))
    unfold push
    apply sum_le_sum
    intro q _
    by_cases hc : f q = f p
    · rw [ite_eq_left hc, ite_eq_left (he _ _ hc)]
    · rw [ite_eq_right hc]
      split_ifs <;> first | exact (Z.sizes _ _).1 | exact le_rfl
  · push Not at h
    simp [push, h]

theorem owner_load (p : Cell a × Space R V h a L) :
    push (Z.owner D R) (Function.uncurry l) p ≤ 3 := by
  apply Z.leaf_bound
  intro q r he
  apply Z.leaf_of_dest D
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact Prod.ext h₁ (R.input_injective h₂)

private theorem core_load (z : Cell a × (Site V (h - a) × Fin Y)) :
    degree (fun i => (Z.dest D (T.point i false), Z.dest D (T.point i true))) z * u ≤ 3 := by
  rw [degree_push (fun i t => Z.dest D (T.point i t))]
  change push (Z.dest D ∘ Function.uncurry T.point) _ _ ≤ _
  rw [← push_comp]
  exact (push_le_push (Z.dest D) (fun p => Z.mass p.1 p.2) z).trans
    (Z.leaf_bound _ (fun _ _ => Z.leaf_of_dest D) z)

private theorem main_degree (hY : 0 < Y) (hw : 0 < w) (z : Cell a × Space R V h a L) :
    degree (fun e => Prod.map (mainPlace R) (mainPlace R) (D.supply R e)) z * u ≤ 80 := by
  apply degree_le_map (D.supply R) (mainPlace R) (fun x => a ≤ x.1.depth) u 80 (by norm_num)
  · intro x
    have cost {i n : ℕ} (hi : i ≤ 8 * (n * Y * w)) (hn : (n : ℝ) * Y * w * u ≤ 10) :
        (i : ℝ) * u ≤ 80 := by
      have hc : (i : ℝ) ≤ 8 * ((n : ℝ) * Y * w) := by exact_mod_cast hi
      linarith only [mul_le_mul_of_nonneg_right hc Z.width.le, hn]
    exact cost (D.incidence R hY hw x) (D.cost x.1)
  · intro x hx
    have hempty : IsEmpty (GoodEnd Z.leaf T.point Z.good x.1) :=
      ⟨fun p => hx (p.property ▸ Z.leaf_depth _)⟩
    simpa only [D.empty x.1 hempty, zero_mul, mul_zero, Nat.le_zero] using D.incidence R hY hw x
  · intro x hx y hy he
    obtain ⟨hg, he'⟩ := Prod.mk.inj he
    obtain ⟨hd, hr⟩ := Prod.mk.inj (Sum.inl.inj he')
    exact Prod.ext (Site.group_drop hx hy hg hd) hr

variable (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
variable (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

private theorem tree_degree (z : Cell a × Space R V h a L) :
    degree (fun e => Prod.map (treePlace R) (treePlace R) (Z.treeRoute D sw ok e)) z * u ≤ 6 := by
  apply degree_le_map _ _ (fun _ => True) _ _ (by norm_num)
  · intro p
    let v := (p.1, Detour.owner p.2)
    let f i := (Z.dest D (T.point i false), Z.dest D (T.point i true))
    let e : Z.Exceptional ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
    have ht : degree (Z.treeRoute D sw ok) p ≤ 2 * degree (f ∘ e) v :=
      sw.route_degree (fun i : Z.Exceptional => Z.group (T.ix i.val))
        (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) p
    have hi : (degree (Z.treeRoute D sw ok) p : ℝ) ≤ 2 * degree f v := by
      exact_mod_cast ht.trans (Nat.mul_le_mul_left 2 (degree_select f e v))
    have hc : degree f v * u ≤ 3 := Z.core_load D v
    linarith only [mul_le_mul_of_nonneg_right hi Z.width.le, hc]
  · simp
  · intro x _ y _ he
    obtain ⟨hg, hx⟩ := Prod.mk.inj he
    exact Prod.ext hg (R.hub_injective hx)

theorem incidence (hY : 0 < Y) (hw : 0 < w) (p : Cell a × Space R V h a L) :
    degree (Z.supply D R sw ok) p * u ≤ 86 := by
  rw [supply, degree_partition, Nat.cast_add, add_mul]
  linarith only [Z.main_degree D R hY hw p, Z.tree_degree D R sw ok p]

def origin : Space R V h a L → V :=
  Sum.elim (fun z => z.1.1) (fun z => z.1.1.1)

/-- No core wiring is introduced at a frozen host position. -/
theorem active (e : Z.Wires (L := L) D R) (t : Bool) :
    ∃ q b, (T.point q b).1 =
      origin R (cond t (Z.supply D R sw ok e).2 (Z.supply D R sw ok e).1).2 := by
  rcases e with (⟨x, e⟩ | q) | ⟨i, q⟩
  · have hn : Nonempty (GoodEnd Z.leaf T.point Z.good x) := by
      rcases e with e | e | e
      · exact ⟨e.2⟩
      · by_contra h
        have he := D.empty x (not_nonempty_iff.mp h)
        have := e.1.isLt
        omega
      · exact ⟨e.2⟩
    obtain ⟨p⟩ := hn
    have hp := congrArg Prod.fst p.property
    refine ⟨p.val.1.val, p.val.2, ?_⟩
    cases t <;> exact hp
  · exact ⟨q.val, t, by cases t <;> rfl⟩
  · have hub (s : Detour.Hub (Site V (h - a) × Fin Y) L) :
        origin R (R.hub s) = (Detour.owner s).1.1 := by cases s <;> rfl
    have path (n : ℕ) :
        ∃ b, (T.point q.val b).1 = origin R (R.hub (sw.path (ok q.val) n)) := by
      rw [hub, sw.path_owner]
      split_ifs
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    refine ⟨q.val, ?_⟩
    cases t
    · exact path i.val
    · exact path (i.val + 1)

end Unification.OmegaNetworks.Packing.Schedule
end

/-! # Total core width after the degree reset -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

/-- Width is measured relative to the capacity of one base. -/
theorem total_cost (c : ℝ) (hc : 0 ≤ c) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w)
    (he : Detour.steps L * ε ≤ 1) :
    (Fintype.card (Z.Wires (L := L) D R) : ℝ) * u ≤
      (40 * (c + 2 * (Nat.clog 2 w + 1) + 1) + 1) *
        (Fintype.card V * (2 : ℝ) ^ a + ∑ v, ∑ x, l v x) := by
  let A := (univ : Finset (Σ v, Cell (Z.base v))).image (baseSite Z.base Z.depth)
  have act i (hi : Z.good i) t : Z.leaf (T.point i t) ∈ A := by
    rw [Z.routes i hi t]
    exact mem_image_of_mem _ (mem_univ _)
  let M := ∑ v, ∑ x, l v x
  have hM : 0 ≤ M := sum_nonneg fun v _ => sum_nonneg fun x _ => (Z.sizes v x).1
  let X := Fintype.card V * (2 : ℝ) ^ a
  have hX : 0 ≤ X := by unfold X; positivity
  have count : (A.card : ℝ) ≤ 4 * (X + M) := calc
    _ ≤ (Fintype.card (Σ v, Cell (Z.base v)) : ℝ) := Nat.cast_le.mpr card_image_le
    _ ≤ 2 * X + 4 * M := by
      simp only [Fintype.card_sigma, card_cell, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
      simpa only [X, M, mul_assoc] using Z.count
    _ ≤ _ := by linarith
  let C : ℝ := c + 2 * (Nat.clog 2 w + 1) + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hr : (Fintype.card (D.Wires R) : ℝ) * u ≤ 40 * C * (X + M) := calc
    _ ≤ 10 * C * A.card := D.width_le R c hc Z.width.le hR A act
    _ ≤ 10 * C * (4 * (X + M)) := mul_le_mul_of_nonneg_left count (by positivity)
    _ = _ := by ring
  have ex : (Fintype.card Z.Exceptional : ℝ) * u ≤ ε * M := by
    have hy := Z.exceptional
    unfold Exceptional
    rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const, sum_filter]
    simpa only [ite_not] using hy
  have hd : (Detour.steps L : ℝ) * (Fintype.card Z.Exceptional : ℝ) * u ≤ X + M := calc
    _ ≤ (Detour.steps L : ℝ) * (ε * M) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ex (by positivity)
    _ ≤ M := by rw [← mul_assoc]; exact mul_le_of_le_one_left hM he
    _ ≤ X + M := le_add_of_nonneg_left hX
  change _ ≤ (40 * C + 1) * (X + M)
  unfold Wires
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, add_mul]
  linarith

end Unification.OmegaNetworks.Packing.Schedule
end

/-!
# Resetting the core degree

The rotor and the core degree determine the depth, load and position
overheads. The full degree, which counts tethers, enters only the bound
on the new full degree. Every core demand is transmitted exactly.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Finset
open scoped Classical

variable {F V U : Type} [Field F] [Fintype V] [Fintype U] {Y w Δ D h a k : ℕ}

def resetWidth (c : ℝ) (w : ℕ) := 40 * (c + 2 * (Nat.clog 2 w + 1) + 1) + 1

def resetPositions (R : Rotor F Y w) (Δ : ℕ) :=
  2 * (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y)))

abbrev Schedule.Address (h : ℕ) := Σ i : Fin (h + 1), Cell i.val

def Schedule.splitHost (R : Rotor F Y w) (a h L : ℕ) :
    Schedule.Space R V h a L ≃ V × R.Host (Schedule.Address (h - a)) L where
  toFun
    | .inl ((v, j), z) => (v, .inl (j, z))
    | .inr (((v, j), t), r) => (v, .inr ((j, t), r))
  invFun
    | (v, .inl (j, z)) => .inl ((v, j), z)
    | (v, .inr ((j, t), r)) => .inr (((v, j), t), r)
  left_inv := by rintro (x|y) <;> rfl
  right_inv := by rintro ⟨v, x|y⟩ <;> rfl

private theorem size_limit (R : Rotor F Y w) :
    Fintype.card (Schedule.Space R V h a (terminalWidth Δ Y)) ≤
      resetPositions R Δ * 2 ^ (h - a) * Fintype.card V := by
  unfold Schedule.Space Rotor.Host
  unfold resetPositions
  calc
    _ = Fintype.card (Site V (h - a)) *
        (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y))) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    _ ≤ (2 * 2 ^ (h - a) * Fintype.card V) *
        (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y))) :=
      Nat.mul_le_mul_right _ (Site.card _ _)
    _ = _ := by ring

def Schedule.result {N C : V → Finset V} {src dst : U → V} {ix : U → Cell h}
    {edge : ∀ i, dst i ∈ C (src i)} {l : V → Cell h → ℝ} {u g ε : ℝ}
    (Z : Schedule (coreDemands ix edge) N (resetDelay C Δ D) a k l u g ε)
    {o : Z.Plugs Y} (q : Z.Dispatch o w) (R : Rotor F Y w) (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (hD : Δ ≤ D)
    (ns : ∀ v z, z ∈ N v → v ∈ N z) (cs : ∀ v z, z ∈ C v → v ∈ C z)
    (sub : ∀ v, C v ⊆ N v) (ndeg : ∀ v, (N v).card ≤ D)
    (pin : ∀ x : Site V (h - a) × Fin Y, ↥(terminalNear C Δ Y x) ↪ Fin (terminalWidth Δ Y))
    (c : ℝ) (hc : 0 ≤ c) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w)
    (he : Detour.steps (terminalWidth Δ Y) * ε ≤ 1) :
    ResetResult F a N src dst ix l u 1 (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y) := by
  let L := terminalWidth Δ Y
  let sw : Detour.Switch (Site V (h - a) × Fin Y) L :=
    ⟨terminalNear C Δ Y, terminal_symm cs _ _, pin⟩
  have ok (i : U) : Z.terminal q (dst i, ix i) ∈ sw.near (Z.terminal q (src i, ix i)) :=
    mem_product.mpr ⟨Z.leaf_near cs sub (fun _ _ he => by simp [he]) (edge i) (ix i), mem_univ _⟩
  let A := terminalNear (h := h - a) N D Y
  refine {
    vertex := Schedule.Space R V h a L
    wire := Z.Wires (L := L) q R
    core := R.links sw (peer o)
    full := R.full sw (peer o) A
    core_symm := R.links_symm sw _ (peer_involutive o)
    full_symm := R.full_symm sw _ _ (peer_involutive o) (terminal_symm ns _ _)
    sub := R.links_sub sw _ _
    core_degree := R.links_degree sw _
    full_degree := R.full_degree sw _ _ (terminal_card _ _ _ (hΔ.trans_le hD) ndeg)
    positions := size_limit R
    le := (Nat.le_add_right _ _).trans Z.block
    mix := Z.π
    owner := Z.owner q R
    origin := Schedule.origin R
    uniform := ⟨_, inferInstance, Schedule.splitHost R a h L, by rintro (x|y) <;> rfl⟩
    group := fun _ => rfl
    origin_owner := fun _ => rfl
    tether := ?_
    supply := Z.supply q R sw ok
    support := Z.supported q R sw ok
    active := ?_
    rule := Z.rule q R sw ok
    cost := ?_
    load := ?_ }
  · intro v z hz x
    apply R.input_full
    exact mem_product.mpr ⟨Z.leaf_near ns (fun _ => subset_rfl)
      (fun _ _ _ => by split_ifs <;> omega) hz x, mem_univ _⟩
  · intro e t
    obtain ⟨i, b, hb⟩ := Z.active q R sw ok e t
    cases b
    · exact ⟨i, .inl hb⟩
    · exact ⟨i, .inr hb⟩
  · rw [mul_one]
    exact Z.total_cost q R c hc hR he
  · intro p
    have lo := Z.owner_load q R p
    have hi := Z.incidence q R sw ok hY hw p
    linarith

/-- A trivalent rotor of width `w` resets arbitrarily many independent
graphs on a common host. The cutoff for the group length is independent
of the number of frozen neighbors. -/
theorem reset_exists (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (enough : 4 * coreBins Δ ≤ Y)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ k, Y ^ 2 * w ≤ 2 ^ k ∧
    ∀ (F : Type) [Field F] (R : Rotor F Y w), (Fintype.card R.E : ℝ) ≤ c * Y * w →
    ∀ (V U : Type) [Fintype V] [Fintype U] (h a D : ℕ), a + k ≤ h → Δ ≤ D →
    ∀ (N C : V → Finset V) (src dst : U → V) (ix : U → Cell h) (edge : ∀ i, dst i ∈ C (src i)),
    (∀ v z, z ∈ N v → v ∈ N z) → (∀ v z, z ∈ C v → v ∈ C z) →
    (∀ v, C v ⊆ N v) → (∀ v, (N v).card ≤ D) → (∀ v, (C v).card ≤ Δ) →
    ∀ (l : V → Cell h → ℝ) (u B : ℝ), (∀ v x, 0 ≤ l v x ∧ l v x ≤ B) →
    0 < u → u ≤ B → (∀ v x, (coreDemands ix edge).incident u v x ≤ l v x) →
    Nonempty (ResetResult F a N src dst ix l u ((2 : ℝ) ^ k * B) (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y)) := by
  let L := Detour.steps (terminalWidth Δ Y)
  have hL : 0 < (L : ℝ) := by unfold L Detour.steps; positivity
  obtain ⟨k, hk, ex⟩ := core_schedule Y w Δ (1 / L) hY hw hΔ (by positivity) enough
  refine ⟨k, hk, ?_⟩
  intro F _ R hR V U _ _ h a D ha hD N C src dst ix edge ns cs sub ndeg cdeg l u B hl hu ub mass
  let S := (2 : ℝ) ^ k * B
  have hB : 0 < B := hu.trans_le ub
  have hS : 0 < S := by unfold S; positivity
  have hs : B / S = 1 / (2 : ℝ) ^ k := by unfold S; field_simp
  have hl' v x : 0 ≤ l v x / S ∧ l v x / S ≤ 1 / (2 : ℝ) ^ k :=
    ⟨div_nonneg (hl v x).1 hS.le, (div_le_div_of_nonneg_right (hl v x).2 hS.le).trans_eq hs⟩
  have hi v x : (coreDemands ix edge).incident (u / S) v x ≤ l v x / S := by
    unfold Demands.incident
    rw [push_div]
    exact div_le_div_of_nonneg_right (mass v x) hS.le
  obtain ⟨Z, o, ⟨q⟩⟩ := ex V U h a D ha hD N C src dst ix edge ns cs sub ndeg cdeg
    _ _ hl' (div_pos hu hS) ((div_le_div_of_nonneg_right ub hS.le).trans_eq hs) hi
  have he : (L : ℝ) * (1 / L) ≤ 1 := by simp [hL.ne']
  let sw := Detour.switch (terminalNear (h := h - a) C Δ Y)
    (terminal_symm cs _ _) (terminal_card _ _ _ hΔ cdeg)
  let Q := Z.result q R hY hw hΔ hD ns cs sub ndeg sw.pin c hc hR he
  exact ⟨Q.unscale hS⟩

end Unification.OmegaNetworks.Packing
end

/-!
# Applying a reset to a core diagram

All exterior ports, including tether ends, remain separately named.
Only crossing supplies survive, still bundled in the original unit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.ResetResult

open Finset Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {x y : Wire} {a h u D H : ℕ}
  {src dst : E → V} {ix : E → Cell h} {N : V → Finset V} {l : V → Cell h → ℝ} {B W : ℝ}
  (q : ResetResult F a N src dst ix l u B W H D)
  {G : Diagram F x y} (s : Bundles G src dst ix u)

def assign (_ : Unit) (v : G.V) := q.owner (s.place v)

private abbrev raw := (q.rule.bundle u).reindex s.bits

private def demand (e : G.E) :=
  (q.owner (src (s.bits e).1, ix (s.bits e).1), q.owner (dst (s.bits e).1, ix (s.bits e).1))

private theorem aligned : G.Aligned (q.assign s) (fun _ => id) (q.demand s) := by
  intro _ e
  exact ⟨congrArg q.owner (s.left e), congrArg q.owner (s.right e)⟩

abbrev contract := G.replaced (q.raw s) (q.assign s) (fun _ => id) ()

theorem eval_contract (p : Val x) (r : Val y) : (q.contract s).eval p r = G.eval p r := by
  simpa only [Fintype.sum_unique] using G.eval_replaced (q.raw s) (q.assign s) (fun _ => id) p r

abbrev Survivors := {e : q.wire // (q.supply e).1 ≠ (q.supply e).2}

private def crossingIndex :
    q.Survivors × Fin u ≃
      Diagram.Cut (W := fun _ : Unit => fun z : q.wire × Fin u => q.supply z.1) (fun _ => id) () where
  toFun e := ⟨(e.1.val, e.2), e.1.property⟩
  invFun e := (⟨e.val.1, e.property⟩, e.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def remaining : q.Survivors × Fin u ≃ (q.contract s).E :=
  q.crossingIndex.trans (G.cutEdges (q.raw s) (q.assign s) (fun _ => id) (q.aligned s) ())

def bundles : Bundles (q.contract s) (fun e : q.Survivors => (q.supply e.val).1.2)
    (fun e => (q.supply e.val).2.2) (fun e => (q.supply e.val).1.1) u where
  place := Prod.swap
  bits := (q.remaining s).symm
  left e := by
    obtain ⟨p, rfl⟩ := (q.remaining s).surjective e
    rw [Equiv.symm_apply_apply]
    rfl
  right e := by
    obtain ⟨p, rfl⟩ := (q.remaining s).surjective e
    rw [Equiv.symm_apply_apply, (q.support _).1]
    rfl

theorem cost_contract :
    (Fintype.card (q.contract s).E : ℝ) ≤ W * (Fintype.card V * (2 : ℝ) ^ a * B + ∑ v, ∑ x, l v x) := by
  rw [← Fintype.card_congr (q.remaining s), Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _))
    (Nat.cast_nonneg _)).trans q.cost

theorem arity_contract (he : ∀ p, (exterior G s.place p : ℝ) ≤ l p.1 p.2)
    (p : Cell a × q.vertex) : ((q.contract s).arity p : ℝ) ≤ 89 * B := by
  have hb := G.arity_replaced (q.raw s) (q.assign s) (fun _ => id) (q.aligned s) () p
  change (q.contract s).arity p ≤ exterior G (q.owner ∘ s.place) p +
    degree (fun i : q.wire × Fin u => q.supply i.1) p at hb
  rw [degree_bundle] at hb
  refine (Nat.cast_le.mpr hb).trans (le_trans ?_ (q.load p))
  rw [Nat.cast_add, Nat.cast_mul, exterior_comp]
  exact add_le_add_left (push_le_push q.owner he p) _

end Unification.OmegaNetworks.Packing.ResetResult
end

/-! # Degree reset on a common host with frozen tensors -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {h u a : ℕ}
  {L : Fringe x y T} (G : HostNet F L h u)

section Transform
variable {B W : ℝ} {H D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B W H D)

private theorem moved (p : slots x ⊕ slots y) :
    (q.bundles G.units).place (portEnd (q.contract G.units) p) =
      (q.owner (G.units.place (portEnd G.diagram p))).swap := by
  cases p <;> rfl

def afterReset : HostNet F L a u where
  diagram := q.contract G.units
  V := q.vertex
  E := q.Survivors
  src e := (q.supply e.val).1.2
  dst e := (q.supply e.val).2.2
  ix e := (q.supply e.val).1.1
  units := q.bundles G.units
  past := G.carried (Prod.swap ∘ q.owner)
  park := Prod.swap ∘ q.owner ∘ G.park
  frozen := G.frozen ∘ q.origin
  N := q.full
  C := q.core
  ns := q.full_symm
  cs := q.core_symm
  sub := q.sub
  kept t := by
    dsimp only [Function.comp_apply, Prod.fst_swap]
    rw [q.origin_owner]
    exact G.kept t
  core e := by
    have hs t : ¬ G.frozen (q.origin (cond t (q.supply e.val).2 (q.supply e.val).1).2) := by
      obtain ⟨i, he|he⟩ := q.active e.val t
      · exact he ▸ (G.core i).1
      · exact he ▸ (G.core i).2
    exact ⟨hs false, hs true⟩
  edge e := (q.support e.val).2
  tether t := by
    rw [G.moved q t]
    let p := G.units.place (portEnd G.diagram t)
    let z := G.park (L.tensor t)
    change ¬G.frozen (q.origin (q.owner p).2) ∧ (q.owner p).1 = (q.owner z).1 ∧
      (q.owner z).2 ∈ q.full (q.owner p).2
    obtain ⟨hf, hi, he⟩ := G.tether t
    change p.2 = z.2 at hi
    rw [q.origin_owner, q.group, q.group, hi]
    refine ⟨hf, rfl, ?_⟩
    have ht := q.tether p.1 z.1 he p.2
    rw [show (z.1, p.2) = z by rw [hi]] at ht
    exact ht

theorem reset_load (v : q.vertex) (i : Cell a) :
    (G.afterReset q).load v i ≤ 89 * B := by
  let Q := G.afterReset q
  let f := Prod.swap ∘ q.owner
  have hm := G.reassign Q f rfl (G.moved q) rfl (v, i)
  have hp : push f (Function.uncurry G.load) (v, i) = push q.owner (Function.uncurry G.load) (i, v) := by
    apply sum_congr rfl
    intro j _
    simp [f, Prod.ext_iff, and_comm]
  have hd : degree Q.pair (v, i) ≤ degree q.supply (i, v) := by
    let e : Q.E ↪ q.wire := Function.Embedding.subtype _
    refine le_trans ?_ (degree_select q.supply e (i, v))
    rw [degree_sum, degree_sum]
    apply sum_le_sum
    intro t _
    have he := (q.support (e t)).1
    change arityCost (v, i)
      (((q.supply (e t)).1.2, (q.supply (e t)).1.1),
       ((q.supply (e t)).2.2, (q.supply (e t)).1.1)) ≤ arityCost (i, v) (q.supply (e t))
    simp [arityCost, Prod.ext_iff, and_comm, he]
  exact hm.trans ((add_le_add hp.le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (Nat.cast_nonneg _))).trans (q.load (i, v)))

theorem afterReset_spec {σ : ℝ} (width : 0 ≤ W)
    (slack : B * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    (G.afterReset q).Bounded 3 D (89 * B) ∧ (G.afterReset q).X ≤ W * (σ + 2 * G.X + 2 * L.Z) ∧
      G.Preserves (G.afterReset q) ∧ (G.afterReset q).mass = G.mass + 2 * G.X ∧
      G.Tracks (G.afterReset q) (H + 1) := by
  obtain ⟨S, _, β, hβ⟩ := q.uniform
  refine ⟨⟨q.core_degree, q.full_degree, G.reset_load q⟩, ?_,
    ⟨Prod.swap ∘ q.owner, rfl, G.moved q, ⟨(prefixMap q.le).comp q.mix.toLinearMap,
      (prefixMap_onto q.le).comp q.mix.surjective, q.group⟩,
      S, inferInstance, β, fun t => (hβ _).trans (q.origin_owner (G.park t))⟩, G.carry_sum (Prod.swap ∘ q.owner), ?_⟩
  · have hs : (Fintype.card G.V : ℝ) * 2 ^ a * B ≤ σ := by
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at slack
    change ((Fintype.card q.Survivors * u : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _))
      (Nat.cast_nonneg _)).trans (q.cost.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [hs, G.sum_load]) width

  · have hpos : 0 < H + 1 := by omega
    have ht : G.Tracks (G.afterReset q) (1 * (H + 1)) := by
      refine tracks_of_slots β (fun v => {v}) (by simp [eq_comm]) (by simp) hpos
        (q.positions.trans (by gcongr; omega)) ?_
      intro j
      rw [mem_singleton]
      exact (hβ _).trans ((congrArg (fun p => q.origin p.1) (G.moved q j)).trans
        (q.origin_owner _))
    simpa only [one_mul] using ht

end Transform

/-- Reset all groups using one choice of common links and a single rotor. -/
theorem reset {Y w Δ : ℕ} (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (enough : 4 * coreBins Δ ≤ Y)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ k, ∀ (F : Type) [Field F] (R : Rotor F Y w), (Fintype.card R.E : ℝ) ≤ c * Y * w →
      ∀ (T : Type) [Fintype T] (x y : Wire) (L : Fringe x y T)
      (h a u D : ℕ) (B σ : ℝ) (G : HostNet F L h u),
      a + k ≤ h → Δ ≤ D → G.Bounded Δ D B → 0 < u → u ≤ B →
      (2 : ℝ) ^ k * B * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ →
      ∃ Q : HostNet F L a u,
        (∀ x y, Q.diagram.eval x y = G.diagram.eval x y) ∧
        Fintype.card Q.V ≤ resetPositions R Δ * 2 ^ (h - a) * Fintype.card G.V ∧
        Q.Bounded 3 (3 + terminalWidth D Y) (89 * (2 : ℝ) ^ k * B) ∧
        Q.X ≤ resetWidth c w * (σ + 2 * G.X + 2 * L.Z) ∧ G.Preserves Q ∧
        Q.mass = G.mass + 2 * G.X ∧ G.Tracks Q (resetPositions R Δ + 1) := by
  obtain ⟨k, _, ex⟩ := reset_exists hY hw hΔ enough c hc
  refine ⟨k, ?_⟩
  intro F _ R hR T _ x y L h a u D B σ G ha hD bounds hu hb slack
  have load v i : (coreDemands G.ix G.edge).incident u v i ≤ G.load v i := by
    unfold Demands.incident
    rw [← degree_push]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load v i)
  obtain ⟨q⟩ := ex F R hR G.V G.E h a D ha hD G.N G.C G.src G.dst G.ix G.edge G.ns G.cs G.sub
    bounds.2.1 bounds.1 _ _ _ (fun v i => ⟨G.load_nonneg v i, bounds.2.2 v i⟩)
    (Nat.cast_pos.mpr hu) hb load
  obtain ⟨bound, rest⟩ := G.afterReset_spec q (by unfold resetWidth; positivity) slack
  exact ⟨G.afterReset q, q.eval_contract _, q.positions, by simpa only [mul_assoc] using bound, rest⟩

end Unification.OmegaNetworks.Packing.HostNet
end

/-!
# Packing and matching one dyadic group

Represent a colony by its host and dyadic interval. Each unit wire keeps
its block index, while its two hosts determine its two colonies.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {h : ℕ}

namespace Grouping
variable {N C : V → Finset V} {Δ D k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l)

local instance : DecidableEq g.Colony := Classical.typeDecidableEq _

variable {E : Type} [Fintype E] (src dst : E → V) (ix : E → Cell h)

theorem outgoing (u : ℝ) (hu : 0 ≤ u)
    (hs : ∀ v x, u * (univ.filter fun e => src e = v ∧ ix e = x).card ≤ l v x)
    (p : g.Colony) (x : Cell h) :
    u * (univ.filter fun e => g.ends src ix e = p ∧ ix e = x).card ≤ l p.1 x := by
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) hu) (hs _ _)
  intro e he
  obtain ⟨_, hp, hx⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _, congrArg Sigma.fst hp, hx⟩

theorem destinations (hd : ∀ e, dst e ∈ C (src e)) (p : g.Colony) :
    ((univ.filter fun e => g.ends src ix e = p).image (g.ends dst ix)).card ≤ coreBins Δ := by
  apply le_trans _ (g.bins p.1 p.2.val p.2.property)
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun q : g.Colony => ⟨q.1, q.2.val⟩)
  · intro q hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    rw [← (mem_filter.mp he).2]
    exact mem_sigma.mpr ⟨hd e, mem_image.mpr ⟨ix e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
  · rintro ⟨v, a⟩ _ ⟨w, b⟩ _ eq
    obtain ⟨rfl, hab⟩ := Sigma.mk.inj eq
    have he : a = b := Subtype.ext (eq_of_heq hab)
    cases he
    rfl

theorem card_bound :
    (Fintype.card g.Colony : ℝ) ≤
      Fintype.card V + 16 * (∑ v, ∑ x, l v x) / ((2 : ℝ) ^ k * B) := by
  simpa only [Colony, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum] using g.total

end Grouping

/-- Pay for all core bins out of the total load and one allowance per host. -/
theorem bin_charge {B S K P H L X Z σ : ℝ}
    (hb : 0 < B) (hs : 0 < S) (hp : 0 ≤ P) (hz : 0 ≤ Z) (hσ : 0 ≤ σ)
    (hk : 256 * (K + 1) ≤ S) (hh : S * B * H ≤ σ)
    (hl : L ≤ 2 * (X + Z)) (hc : P ≤ H + 16 * L / (S * B)) :
    B * (K + 1) * P ≤ X / 8 + (Z + σ) := by
  have h₁ := mul_le_mul_of_nonneg_right hk (mul_nonneg hb.le hp)
  have h₂ := (le_div_iff₀ (mul_pos hs hb)).mp (sub_le_iff_le_add'.mpr hc)
  linarith

/-- A packing together with a compatible matching that internalizes at least
a quarter of the core width, less the tether and host allowances. -/
theorem pack_subround {E : Type} [Fintype E] {k : ℕ}
    (N C : V → Finset V) (Δ D : ℕ) (hΔ : 0 < Δ) (hD : 0 < D)
    (eSym : ∀ v u, u ∈ N v → v ∈ N u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ N v) (eDeg : ∀ v, (N v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hk : 1 ≤ k) (hkh : k ≤ h) (B : ℝ) (hB : 0 < B)
    (l : V → Cell h → ℝ) (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ B)
    (src dst : E → V) (ix : E → Cell h) (u Z σ : ℝ) (hu : 0 < u) (hZ : 0 ≤ Z)
    (hs : ∀ v x, u * (univ.filter fun e => src e = v ∧ ix e = x).card ≤ l v x)
    (hd : ∀ e, dst e ∈ C (src e))
    (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (hhosts : (2 : ℝ) ^ k * B * Fintype.card V ≤ σ)
    (hload : (∑ v, ∑ x, l v x) ≤ 2 * (u * Fintype.card E + Z)) :
    ∃ (g : Grouping N C Δ D k B l) (m : Matching (g.ends src ix) (g.ends dst ix) ix),
      u * Fintype.card E / 4 - (Z + σ) ≤ u * m.count := by
  obtain ⟨g⟩ := pack_group N C Δ D hΔ hD eSym cSym sub eDeg cDeg hk hkh B hB l hl
  obtain ⟨m, hm⟩ := subround (g.ends src ix) (g.ends dst ix) ix u B (coreBins Δ) hu hB.le
    (fun p x => (g.outgoing src ix u hu.le hs p x).trans (hl p.1 x).2)
    (g.destinations src dst ix hd)
  have hb : (256 : ℝ) * (coreBins Δ + 1) ≤ 2 ^ k := by exact_mod_cast hbins
  have hσ : 0 ≤ σ := le_trans (by positivity) hhosts
  have hc := bin_charge hB (by positivity) (Nat.cast_nonneg _) hZ hσ hb hhosts hload g.card_bound
  exact ⟨g, m, by linarith only [hc, hm]⟩

end Unification.OmegaNetworks.Packing
end

/-!
# Charging the incidences of replacement wires

Each gadget has fewer than `4*b` wires. Both ends of every wire are
charged to one of its four original endpoints. The matched pairs use
disjoint sets of original wires.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Finset Spectral.Tensor
open scoped Classical

variable {V E : Type} [Fintype E]

private def weight (v x : V) : ℕ := if x = v then 1 else 0

namespace Grouping

variable [Fintype V] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

def oldContact (col : Bool) (e : E) :=
  (g.route m col (src e) (ix e), g.route m col (dst e) (ix e))

theorem contact_degree (b : ℕ) (f : m.items → Fin 8 → ℕ)
    (hf : ∀ e, ∑ j, f e j < 4 * b) (col : Bool) (z : Site V h) :
    degree (g.contact (b := b) (f := f) m col) z ≤ 8 * b * degree (g.oldContact m col) z := by
  let old e := arityCost z (g.oldContact m col e)
  let new (s : m.replaced b f) := arityCost z (g.contact m col s)
  let wt := weight z
  let mass e := old (m.mate e) + old e.val
  have one (e : m.items) (i : Fin 6) : wt (g.party m col e i) ≤ mass e := by
    have a : wt (g.party m col e 0) + wt (g.party m col e 1) +
        (wt (g.party m col e 2) + wt (g.party m col e 3)) = mass e := rfl
    have h₀ : wt (g.party m col e 0) ≤ mass e := by omega
    have h₁ : wt (g.party m col e 1) ≤ mass e := by omega
    have h₂ : wt (g.party m col e 2) ≤ mass e := by omega
    have h₃ : wt (g.party m col e 3) ≤ mass e := by omega
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · cases col <;> assumption
    · cases col <;> assumption
  have gadget (e : m.items) :
      (∑ j, ∑ i : Fin (f e j), new (.inl ⟨e, j, i⟩)) ≤ 8 * b * mass e := calc
    _ ≤ ∑ j, ∑ _i : Fin (f e j), (mass e + mass e) :=
      sum_le_sum fun j _ => sum_le_sum fun i _ =>
        Nat.add_le_add (one e (sixPair j).1) (one e (sixPair j).2)
    _ = (∑ j, f e j) * (mass e + mass e) := by simp [sum_mul]
    _ ≤ 4 * b * (mass e + mass e) := Nat.mul_le_mul_right _ (hf e).le
    _ = 8 * b * mass e := by ring
  have unpaired (e : m.unpaired) : (∑ i : Fin b, new (.inr (e, i))) ≤ 8 * b * old e.val := by
    change (∑ _i : Fin b, old e.val) ≤ _
    simpa using Nat.mul_le_mul_right (old e.val) (show b ≤ 8 * b by omega)
  have split : (∑ e, old e) = (∑ e, mass e) + ∑ e : m.unpaired, old e.val := by
    rw [← Equiv.sum_comp m.partition, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    rfl
  rw [degree_sum, degree_sum]
  change (∑ e, new e) ≤ 8 * b * (∑ e, old e)
  rw [split, mul_add, mul_sum, mul_sum, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sigma]
  exact Nat.add_le_add (sum_le_sum fun e _ => gadget e) (sum_le_sum fun e _ => unpaired e)

/-- Each new wire has width `u / b`. Both endpoints count toward the load,
including two incidences at a common site when the wire is a loop. -/
theorem contact_load (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (hl : ∀ v x, 0 ≤ l v x) (hB : 0 ≤ B)
    (b : ℕ) (hb : 0 < b) (f : m.items → Fin 8 → ℕ) (hf : ∀ e, ∑ j, f e j < 4 * b)
    (u : ℝ) (hu : 0 < u)
    (hload : ∀ t : V × Cell h,
      u * degree (fun e => ((src e, ix e), (dst e, ix e))) t ≤ l t.1 t.2)
    (col : Bool) (z : Site V h) :
    u / b * degree (g.contact (b := b) (f := f) m col) z ≤
      8 * (near C Δ z).card * ((2 : ℝ) ^ k * B) := by
  let pair (e : E) := ((src e, ix e), (dst e, ix e))
  let r (t : V × Cell h) := g.route m col t.1 t.2
  have hold : u * degree (g.oldContact m col) z ≤ (near C Δ z).card * ((2 : ℝ) ^ k * B) := by
    refine le_trans ?_ (g.route_load m cs sub hedge hl hB col z)
    change u * degree (fun e => Prod.map r r (pair e)) z ≤ _
    rw [degree_map, Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro t _
    by_cases htz : g.route m col t.1 t.2 = z
    · simpa only [r, ite_eq_left htz] using hload t
    · simp [r, htz]
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  calc
    _ ≤ u / b * (8 * b * degree (g.oldContact m col) z) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hu.le hb'.le)
      exact_mod_cast g.contact_degree m b f hf col z
    _ = 8 * (u * degree (g.oldContact m col) z) := by
      rw [← mul_assoc, mul_left_comm (u / _), div_mul_cancel₀ _ hb'.ne', mul_assoc]
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hold (by norm_num : (0 : ℝ) ≤ 8)

end Grouping
end Unification.OmegaNetworks.Packing
end

/-!
# Choosing the cheaper contraction before identifying any endpoints

The profile alone gives two complementary upper bounds on the number
of crossings. Their comparison does not inspect the actual diagram.
Additional coincidences of endpoints can only reduce the chosen cost.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing

open Finset
open scoped Classical

def profileScore (c : Bool) (f : Fin 8 → ℕ) :=
  ∑ j, if c = decide (4 ≤ j.val) then 0 else f j

theorem score_sum (f : Fin 8 → ℕ) :
    profileScore true f + profileScore false f = ∑ j, f j := by
  unfold profileScore
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases decide (4 ≤ j.val) <;> simp

def side {I : Type} [Fintype I] (f : I → Fin 8 → ℕ) : Bool :=
  decide ((∑ i, profileScore true (f i)) < ∑ i, profileScore false (f i))

private theorem side_bound {I : Type} [Fintype I] (f : I → Fin 8 → ℕ) :
    2 * (∑ i, profileScore (side f) (f i)) ≤ ∑ i, ∑ j, f i j := by
  simp_rw [← score_sum, sum_add_distrib]
  unfold side
  by_cases h : (∑ i, profileScore true (f i)) < ∑ i, profileScore false (f i)
  · rw [decide_eq_true h]; omega
  · rw [decide_eq_false h]; omega

namespace Grouping

variable {V E : Type} [Fintype V] [Fintype E] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

theorem cross_side (b : ℕ) (f : m.items → Fin 8 → ℕ) (hf : ∀ e, ∑ j, f e j < 4 * b) :
    2 * Fintype.card {e : m.replaced b f //
      (g.contact m (side f) e).1 ≠ (g.contact m (side f) e).2} + m.count ≤
      2 * b * Fintype.card E := by
  let col := side f
  let cost (e : m.replaced b f) : ℕ :=
    if (g.contact m col e).1 ≠ (g.contact m col e).2 then 1 else 0
  have unit (e : m.replaced b f) : cost e ≤ 1 := by
    unfold cost
    split_ifs <;> omega
  have first (e : m.items) (j : Fin 8) :
      (∑ t : Fin (f e j), cost (.inl ⟨e, j, t⟩)) ≤
        if col = decide (4 ≤ j.val) then 0 else f e j := by
    split_ifs with hc
    · have he := g.party_closed m e j
      rw [← hc] at he
      have hz (t : Fin (f e j)) : cost (.inl ⟨e, j, t⟩) = 0 := ite_eq_right (not_not.mpr he)
      simp only [hz, sum_const_zero, le_refl]
    · simpa using sum_le_sum (s := univ) (fun t _ => unit (.inl ⟨e, j, t⟩))
  have bound : ∑ e, cost e ≤ (∑ e, profileScore col (f e)) + Fintype.card m.unpaired * b := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    apply Nat.add_le_add
    · exact sum_le_sum fun e _ => sum_le_sum fun j _ => first e j
    · simpa using sum_le_sum (s := univ) (fun e _ => unit (.inr e))
  have total : (∑ e, ∑ j, f e j) + m.count ≤ m.count * (4 * b) := by
    have h := sum_le_sum (s := univ) (fun e _ => Nat.succ_le_of_lt (hf e))
    simpa only [Nat.succ_eq_add_one, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul,
      mul_one, m.card_items] using h
  rw [Fintype.card_subtype, card_filter]
  change 2 * (∑ e, cost e) + m.count ≤ _
  have hc := side_bound f
  change 2 * (∑ e, profileScore col (f e)) ≤ _ at hc
  calc
    _ ≤ m.count * (4 * b) + 2 * (Fintype.card m.unpaired * b) := by omega
    _ = _ := by rw [← m.card_partition]; ring

theorem cross_bound (b : ℕ) (f : m.items → Fin 8 → ℕ) (hf : ∀ e, ∑ j, f e j < 4 * b) :
    ∃ col, 2 * Fintype.card {e : m.replaced b f // (g.contact m col e).1 ≠ (g.contact m col e).2}
      + m.count ≤ 2 * b * Fintype.card E :=
  ⟨side f, g.cross_side m b f hf⟩

end Grouping
end Unification.OmegaNetworks.Packing
end

/-!
# Simultaneous replacement of matched bundles

Each matched pair uses the same six-site identity, with its own
selector. Unmatched bundles pass through unchanged. The choices of
row or column contractions can be made after expanding this identity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Spectral Spectral.Tensor Classical

variable {V E : Type} [Fintype V] [Fintype E] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

namespace Grouping

abbrev Parties := (Σ _ : m.items, Fin 6) ⊕ (V × Cell h)

def locate (col : Bool) : g.Parties m → Site V h
  | .inl ⟨e, j⟩ => g.party m col e j
  | .inr (v, x) => g.route m col v x

private abbrev Demand (b : ℕ) := (Σ _ : m.items, Fin 2 × Fin b) ⊕ (m.unpaired × Fin b)

private def demandIndex (b : ℕ) : Demand g m b ≃ E × Fin b :=
  (((((Equiv.sigmaEquivProd _ _).trans (Equiv.prodAssoc _ _ _).symm).sumCongr (.refl _)).trans
    (Equiv.sumProdDistrib _ _ _).symm).trans (m.partition.prodCongr (.refl _)))

private def untouched {b : ℕ} (e : m.unpaired × Fin b) : (V × Cell h) × (V × Cell h) :=
  ((src e.1.val, ix e.1.val), (dst e.1.val, ix e.1.val))

private def demand0 {b : ℕ} : Demand g m b → g.Parties m × g.Parties m :=
  Packet.together (Packet.parallelDemand (fun _ e => sixDemandPair e.1)) (untouched g m)

def demand {b : ℕ} : E × Fin b → g.Parties m × g.Parties m :=
  demand0 g m ∘ (demandIndex g m b).symm

theorem locate_demand {b : ℕ} (col : Bool) (e : E × Fin b) :
    Prod.map (g.locate m col) (g.locate m col) (g.demand m e) =
      (g.route m col (src e.1) (ix e.1), g.route m col (dst e.1) (ix e.1)) := by
  obtain ⟨q, rfl⟩ := (demandIndex g m b).surjective e
  rw [demand, Function.comp_apply, Equiv.symm_apply_apply]
  rcases q with ⟨q, j, t⟩|⟨q, t⟩
  · exact congrArg (Prod.map (fun p => g.route m col p.1 p.2)
      (fun p => g.route m col p.1 p.2)) (g.rep_demand m col q j)
  · rfl

abbrev Selector (A : ℕ) (H : Finset (Fin 8 → ℕ)) := m.items → Fin A × ↥H

def profile {A H} (i : g.Selector m A H) (v : m.items) : Fin 8 → ℕ := (i v).2.val

def supplies {b : ℕ} {f : m.items → Fin 8 → ℕ} : m.replaced b f → g.Parties m × g.Parties m
  | .inl ⟨e, j, _⟩ => (.inl ⟨e, (sixPair j).1⟩, .inl ⟨e, (sixPair j).2⟩)
  | .inr t => (.inr (untouched g m t).1, .inr (untouched g m t).2)

omit [Fintype E] in
theorem locate_supply {b : ℕ} {f : m.items → Fin 8 → ℕ} (col : Bool) (e : m.replaced b f) :
    Prod.map (g.locate m col) (g.locate m col) (g.supplies m e) = g.contact m col e := by
  rcases e with ⟨q, j, t⟩|⟨q, t⟩ <;> rfl

private def supplyIndex (b z : ℕ) (f : m.items → Fin 8 → ℕ) :
    (m.replaced b f × Fin z) ≃ m.replaced (b * z) (fun q j => f q j * z) :=
  (Equiv.sumProdDistrib _ _ _).trans <| Equiv.sumCongr
    ((Equiv.sigmaProdDistrib _ _).trans <| Equiv.sigmaCongrRight fun _ =>
      (Equiv.sigmaProdDistrib _ _).trans <| Equiv.sigmaCongrRight fun _ => finProdFinEquiv)
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv))

/-- A profile of each selector counts sub-bundles of width `z`. -/
def wireRule {K : Type} [Field K] {b z A : ℕ} {H : Finset (Fin 8 → ℕ)}
    (P : Packet.Rule K (fun e : Fin 2 × Fin (b * z) => sixDemandPair e.1)
      (fun i : Fin A × ↥H => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => sixPair e.1)) :
    Packet.Rule K (g.demand (b := b * z) m)
      (fun i : g.Selector m A H => fun e : m.replaced b (g.profile m i) × Fin z =>
        g.supplies m e.1) := by
  let all := (Packet.Rule.parallel (fun _ : m.items => P)).keep (untouched g m (b := b * z))
  let old := all.reindex (demandIndex g m (b * z)).symm
  let new := old.supplies_equiv (fun i => supplyIndex g m b z (g.profile m i))
  refine new.congr rfl ?_
  funext i e
  rcases e with ⟨⟨e, j, s⟩|⟨e, s⟩, t⟩ <;> rfl

theorem wireIdentity {K : Type} [Field K] {b z A : ℕ} {H : Finset (Fin 8 → ℕ)}
    (P : Packet K (fun e : Fin 2 × Fin (b * z) => sixDemandPair e.1)
      (fun i : Fin A × ↥H => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => sixPair e.1)) :
    Packet K (g.demand (b := b * z) m)
      (fun i : g.Selector m A H => fun e : m.replaced b (g.profile m i) × Fin z =>
        g.supplies m e.1) :=
  (g.wireRule m P.rule).packet

end Grouping
end Unification.OmegaNetworks.Packing
end

/-!
# Contracting a matched subround

On the core diagram, tether ends are named exterior wires. The selector
determines which layout to contract. Every surviving bundle still has
exactly `z` bits and the sum of the diagrams is the unmodified tensor.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open Spectral Classical

/-- Fixed independently of the subdivision width. -/
structure Gadget (F : Type) [Field F] where
  b : ℕ
  copies : ℕ
  shapes : Finset (Fin 8 → ℕ)
  pos : 0 < b
  cost : ∀ f ∈ shapes, ∑ j, f j < 4 * b
  packet : ∀ z : ℕ, 0 < z →
    Packet F (fun e : Fin 2 × Fin (b * z) => Tensor.sixDemandPair e.1)
      (fun i : Fin copies × ↥shapes => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => Tensor.sixPair e.1)

theorem gadget_exists (F : Type) [Field F] : Nonempty (Gadget F) :=
  let ⟨b, c, H, hb, hc, h⟩ := Tensor.six_packets F
  ⟨⟨b, c, H, hb, hc, h⟩⟩

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) (G : Diagram F a b) (z : ℕ)

namespace Grouping

abbrev Choice := g.Selector m P.copies P.shapes

abbrev Supply (i : g.Choice m P) := m.replaced P.b (g.profile m i)

abbrev Crossing (i : g.Choice m P) (c : Bool) :=
  {e : g.Supply m P i // (g.contact m c e).1 ≠ (g.contact m c e).2}

def layout (i : g.Choice m P) := side (g.profile m i)

abbrev Survivors (i : g.Choice m P) := g.Crossing m P i (g.layout m P i)

def ends' (i : g.Choice m P) (e : g.Survivors m P i) : Site V h × Site V h :=
  g.contact m (g.layout m P i) e.1

variable {G z}
variable (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z)

def assign (i : g.Choice m P) (v : G.V) :=
  g.route m (g.layout m P i) (s.place v).1 (s.place v).2

private def station (i : g.Choice m P) := g.locate m (g.layout m P i)

private theorem aligned :
    G.Aligned (g.assign m P s) (g.station m P) (g.demand m ∘ s.bits) := by
  intro i e
  have := g.locate_demand m (g.layout m P i) (s.bits e)
  simp only [assign, s.left, s.right, station, Function.comp_apply]
  exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩

abbrev expansion := (g.wireRule m (P.packet z hz).rule).reindex s.bits

abbrev contract (i : g.Choice m P) :=
  G.replaced (g.expansion m P s hz) (g.assign m P s) (g.station m P) i

theorem eval_contract (x : Val a) (y : Val b) :
    ∑ i, (g.contract m P s hz i).eval x y = G.eval x y :=
  G.eval_replaced _ _ _ x y

theorem bound_survivors (i : g.Choice m P) :
    2 * Fintype.card (g.Survivors m P i) + m.count ≤ 2 * P.b * Fintype.card E :=
  g.cross_side m P.b (g.profile m i) (fun t => P.cost _ (i t).2.property)

private abbrev SupplyEnd (i : g.Choice m P) (e : g.Supply m P i × Fin z) :=
  g.supplies m e.1

private theorem across (i : g.Choice m P) (e : g.Supply m P i) :
    (g.contact m (g.layout m P i) e).1 ≠ (g.contact m (g.layout m P i) e).2 ↔
      g.station m P i (g.supplies m e).1 ≠ g.station m P i (g.supplies m e).2 := by
  rw [← g.locate_supply m (g.layout m P i)]
  rfl

private def crossingIndex (i : g.Choice m P) :
    g.Survivors m P i × Fin z ≃ Diagram.Cut (W := g.SupplyEnd m P (z := z)) (g.station m P) i where
  toFun e := ⟨(e.1.val, e.2), (g.across m P i _).mp e.1.property⟩
  invFun e := (⟨e.val.1, (g.across m P i _).mpr e.property⟩, e.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def remaining (i : g.Choice m P) :
    g.Survivors m P i × Fin z ≃ (g.contract m P s hz i).E :=
  (g.crossingIndex m P i).trans
    (G.cutEdges (g.expansion m P s hz) _ _ (g.aligned m P s) i)

theorem contact_contract (i : g.Choice m P) (t : g.Survivors m P i × Fin z) :
    ((g.contract m P s hz i).source (g.remaining m P s hz i t),
     (g.contract m P s hz i).target (g.remaining m P s hz i t)) = g.ends' m P i t.1 :=
  g.locate_supply m (g.layout m P i) t.1.val

/-- The saving counts individual wire bits, even though matching was
performed on whole bundles. -/
theorem width_contract (i : g.Choice m P) :
    2 * Fintype.card (g.contract m P s hz i).E + m.count * z ≤ 2 * Fintype.card G.E := by
  rw [← Fintype.card_congr (g.remaining m P s hz i), Fintype.card_congr s.bits]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have ht := Nat.mul_le_mul_right z (g.bound_survivors m P i)
  rw [add_mul, mul_assoc 2] at ht
  rw [show 2 * P.b * Fintype.card E * z = 2 * (Fintype.card E * (P.b * z)) by ring] at ht
  exact ht

theorem contraction (i : g.Choice m P) {Z : ℝ} (hZ : 0 ≤ Z)
    (matched : (P.b * z : ℕ) * (Fintype.card E : ℝ) / 4 - Z ≤ (P.b * z : ℕ) * (m.count : ℝ)) :
    (Fintype.card (g.contract m P s hz i).E : ℝ) ≤
      (1 - 1 / (8 * (P.b : ℝ))) * Fintype.card G.E + Z := by
  have hw : 2 * (Fintype.card (g.contract m P s hz i).E : ℝ) + m.count * (z : ℝ) ≤
      2 * (Fintype.card G.E : ℝ) := by exact_mod_cast g.width_contract m P s hz i
  have hb : 1 ≤ (P.b : ℝ) := by exact_mod_cast P.pos
  have hn : Fintype.card G.E = Fintype.card E * (P.b * z) := by
    simpa using Fintype.card_congr s.bits
  have hm : (Fintype.card G.E : ℝ) / (8 * (P.b : ℝ)) ≤ m.count * (z : ℝ) / 2 + Z := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hn]
    push_cast at matched ⊢
    nlinarith only [matched, mul_le_mul_of_nonneg_right hb hZ, hZ]
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  linarith only [hw, hm]

theorem input_contract (i : g.Choice m P) (t : slots a) :
    ((g.contract m P s hz i).src.symm (.inl t)).1 = g.assign m P s i (G.src.symm (.inl t)).1 := rfl

theorem output_contract (i : g.Choice m P) (t : slots b) :
    ((g.contract m P s hz i).dst.symm (.inl t)).1 = g.assign m P s i (G.dst.symm (.inl t)).1 := rfl

theorem arity_contract (i : g.Choice m P) (v : Site V h) :
    (g.contract m P s hz i).arity v ≤ exterior G (g.assign m P s i) v +
      degree (g.contact (b := P.b) (f := g.profile m i) m (g.layout m P i)) v * z := by
  let col := g.layout m P i
  let edge := g.contact (b := P.b) (f := g.profile m i) m col
  let f (e : g.Supply m P i × Fin z) :=
    Prod.map (g.station m P i) (g.station m P i) (g.supplies m e.1)
  have eqn : f = fun e => edge e.1 := funext fun e => g.locate_supply m col e.1
  have ht := G.arity_replaced (g.expansion m P s hz) (g.assign m P s) (g.station m P)
    (g.aligned m P s) i v
  change (g.contract m P s hz i).arity v ≤ exterior G (g.assign m P s i) v + degree f v at ht
  rwa [eqn, degree_bundle] at ht

theorem load_contract (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (hl : ∀ v x, 0 ≤ l v x) (hB : 0 ≤ B)
    (hi : ∀ t : V × Cell h,
      (P.b * z : ℕ) * (degree (fun e => ((src e, ix e), (dst e, ix e))) t : ℝ) ≤ l t.1 t.2)
    (he : ∀ t, (exterior G s.place t : ℝ) ≤ l t.1 t.2)
    (i : g.Choice m P) (v : Site V h) :
    ((g.contract m P s hz i).arity v : ℝ) ≤ 9 * (near C Δ v).card * ((2 : ℝ) ^ k * B) := by
  let col := g.layout m P i
  let f (t : V × Cell h) := g.route m col t.1 t.2
  have h₁ : (exterior G (g.assign m P s i) v : ℝ) ≤ (near C Δ v).card * ((2 : ℝ) ^ k * B) := by
    change (exterior G (f ∘ s.place) v : ℝ) ≤ _
    rw [exterior_comp]
    refine le_trans ?_ (g.route_load m cs sub hedge hl hB col v)
    exact Finset.sum_le_sum fun t _ => by split_ifs <;> first | exact he t | exact le_rfl
  have hb : 0 < (P.b : ℝ) := Nat.cast_pos.mpr P.pos
  have h₂ := g.contact_load m cs sub hedge hl hB P.b P.pos (g.profile m i)
    (fun t => P.cost _ (i t).2.property) (P.b * z : ℕ) (Nat.cast_pos.mpr (Nat.mul_pos P.pos hz))
    hi col v
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hb.ne'] at h₂
  have ht := (Nat.cast_le (α := ℝ)).mpr (g.arity_contract m P s hz i v)
  rw [Nat.cast_add, Nat.cast_mul] at ht
  dsimp only [col] at h₂
  linarith only [ht, h₁, h₂]

end Grouping
end Unification.OmegaNetworks.Packing
end

/-!
# Contracting on a projected host

Surviving core bundles have both ends in one group. Reassign tether
ends and frozen charges by the same layout, keeping their names intact.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h a z Δ D k : ℕ} {B : ℝ} {P : Gadget F} {G : HostNet F L h (P.b * z)}
  (s : G.Projection Δ D a) (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix)
  (hz : 0 < z) (hle : Δ ≤ D) (i : g.Choice m P)

private theorem keep (col : Bool) (v : G.V) (t : Cell h) :
    s.frozen (s.place (g.route m col v t)).1 ↔ G.frozen v := by
  rw [s.keep]
  rcases g.route_cases m col v t with he | ⟨e, he, _, _, ht⟩
  · rw [he]; rfl
  · rw [ht, ← he]
    exact iff_of_false (G.core (m.mate e)).2 (G.core e.val).1

private theorem active (col : Bool) (e : m.items) (j : Fin 6) :
    ¬s.frozen (s.place (g.party m col e j)).1 := by
  unfold Grouping.party
  rw [keep]
  obtain ⟨h₁, h₂⟩ := G.core (m.mate e)
  obtain ⟨h₃, h₄⟩ := G.core e.val
  fin_cases j
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · cases col <;> assumption
  · cases col <;> assumption

private theorem surviving (e : g.Survivors m P i) :
    let t := g.ends' m P i e
    (s.place t.1).2 = (s.place t.2).2 ∧ (s.place t.2).1 ∈ s.C (s.place t.1).1 :=
  s.core _ _ (g.contact_mem m G.cs G.sub G.edge _ e.val)

def assignment (p : G.V × Cell h) : s.W × Cell a :=
  s.place (g.route m (g.layout m P i) p.1 p.2)

theorem port_contract (q : slots x ⊕ slots y) :
    s.place (portEnd (g.contract m P G.units hz i) q) =
      assignment s g m i (G.units.place (portEnd G.diagram q)) := by
  cases q <;> rfl

def contracted : HostNet F L a z where
  diagram := g.contract m P G.units hz i
  V := s.W
  E := g.Survivors m P i
  src e := (s.place (g.ends' m P i e).1).1
  dst e := (s.place (g.ends' m P i e).2).1
  ix e := (s.place (g.ends' m P i e).1).2
  units := {
    place := s.place
    bits := (g.remaining m P G.units hz i).symm
    left e := by
      obtain ⟨p, rfl⟩ := (g.remaining m P G.units hz i).surjective e
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun q => s.place q.1) (g.contact_contract m P G.units hz i p)
    right e := by
      obtain ⟨p, rfl⟩ := (g.remaining m P G.units hz i).surjective e
      rw [Equiv.symm_apply_apply, (surviving s g m i p.1).1]
      exact congrArg (fun q => s.place q.2) (g.contact_contract m P G.units hz i p) }
  past := G.carried (assignment s g m i)
  park := assignment s g m i ∘ G.park
  frozen := s.frozen
  N := s.N
  C := s.C
  ns := s.ns
  cs := s.cs
  sub := s.sub
  kept t := (keep s g m _ _ _).mpr (G.kept t)
  core e := by
    change ¬s.frozen (s.place (g.contact m _ e.val).1).1 ∧
      ¬s.frozen (s.place (g.contact m _ e.val).2).1
    rcases e with ⟨⟨e, j, t⟩ | ⟨e, t⟩, _⟩
    · exact ⟨active s g m _ e _, active s g m _ e _⟩
    · exact ⟨mt (keep s g m _ _ _).mp (G.core e.val).1,
        mt (keep s g m _ _ _).mp (G.core e.val).2⟩
  edge e := (surviving s g m i e).2
  tether q := by
    obtain ⟨hc, hi, he⟩ := G.tether q
    dsimp only
    rw [port_contract]
    refine ⟨mt (keep s g m _ _ _).mp hc, ?_⟩
    unfold assignment
    simp only [Function.comp_apply, ← hi]
    exact s.full _ _ (g.contact_full m G.cs G.sub G.edge G.ns hle _ he _)

theorem contracted_X : (contracted s g m hz hle i).X =
    Fintype.card (g.contract m P G.units hz i).E := by
  rw [← Fintype.card_congr (g.remaining m P G.units hz i), Fintype.card_prod, Fintype.card_fin]
  rfl

theorem choice_card :
    Fintype.card (g.Choice m P) ≤ (P.copies * P.shapes.card + 1) ^ (Fintype.card G.E) := by
  have hm : Fintype.card m.items ≤ Fintype.card G.E := Fintype.card_subtype_le _
  change Fintype.card (m.items → Fin P.copies × ↥P.shapes) ≤ _
  rw [Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hm)

theorem contracted_load (hB : 0 ≤ B) (p : Site G.V h) :
    (contracted s g m hz hle i).load (s.place p).1 (s.place p).2 ≤
      9 * (near G.C Δ p).card * ((2 : ℝ) ^ k * B) := by
  let Q := contracted s g m hz hle i
  let c := g.layout m P i
  let r := assignment s g m i
  have outside := G.reassign Q r rfl (port_contract s g m hz i) rfl (s.place p)
  have hr : push r (Function.uncurry G.load) (s.place p) ≤
      (near G.C Δ p).card * ((2 : ℝ) ^ k * B) := by
    have he := g.route_load m G.cs G.sub G.edge G.load_nonneg hB c p
    simpa only [push, r, assignment, s.place.injective.eq_iff, c, Function.uncurry_def] using he
  let edge := g.contact (b := P.b) (f := g.profile m i) m c
  let emb : g.Survivors m P i ↪ g.Supply m P i := ⟨Subtype.val, Subtype.val_injective⟩
  have eqn : (Q.pair : g.Survivors m P i → _) =
      fun e => Prod.map s.place s.place ((edge ∘ emb) e) := by
    funext e
    apply Prod.ext
    · rfl
    · exact Prod.ext rfl (surviving s g m i e).1
  have hd : degree Q.pair (s.place p) ≤ degree edge p := by
    rw [eqn]
    change degree (fun e => Prod.map s.place s.place ((edge ∘ emb) e)) (s.place p) ≤ degree edge p
    rw [degree_map (edge ∘ emb) s.place]
    simpa only [s.place.injective.eq_iff, sum_ite_eq', mem_univ, ite_true] using degree_select edge emb p
  have hi (t : G.V × Cell h) : ((P.b * z : ℕ) : ℝ) * degree G.pair t ≤ G.load t.1 t.2 := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load t.1 t.2)
  have ht := g.contact_load m G.cs G.sub G.edge G.load_nonneg hB P.b P.pos (g.profile m i)
    (fun t => P.cost _ (i t).2.property) (P.b * z : ℕ) (Nat.cast_pos.mpr (Nat.mul_pos P.pos hz))
    hi c p
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr P.pos.ne')] at ht
  have cost := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hd) (Nat.cast_nonneg z)
  change Q.load _ _ ≤ _
  change z * (degree edge p : ℝ) ≤ _ at ht
  rw [mul_comm (z : ℝ)] at ht
  exact (outside.trans (add_le_add hr (cost.trans ht))).trans_eq (by ring)

end Unification.OmegaNetworks.Packing.HostNet
end

/-!
# Simultaneous contraction of dyadic groups

Treat the group prefix as an extra host coordinate while packing.
Projection then returns that prefix to the block index. The resulting
host bounds are independent of the number of groups.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h u z : ℕ}

omit [Field F] in
theorem outgoing (G : HostNet F L h u) (v : G.V) (i : Cell h) :
    (u : ℝ) * (univ.filter fun e => G.src e = v ∧ G.ix e = i).card ≤ G.load v i := by
  have count : (univ.filter fun e => G.src e = v ∧ G.ix e = i).card ≤ degree G.pair (v, i) := by
    unfold degree
    apply le_trans _ (Nat.le_add_right _ _)
    simp [Fintype.card_subtype, pair]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg _)).trans
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load v i))

omit [Field F] [Fintype T] in
theorem diagram_width (G : HostNet F L h u) : Fintype.card G.diagram.E = G.X := by
  simpa [X] using Fintype.card_congr G.units.bits

theorem projected_bounds (P : Gadget F) (G : HostNet F L h (P.b * z)) (hz : 0 < z)
    (a k Δ D : ℕ) (hΔ : 0 < Δ) (hle : Δ ≤ D) (ah : a ≤ h)
    (B σ : ℝ) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (bounds : G.Bounded Δ D B)
    (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B (G.regroup a ah).load)
    (m : Matching (g.ends (G.regroup a ah).src (G.regroup a ah).ix)
      (g.ends (G.regroup a ah).dst (G.regroup a ah).ix) (G.regroup a ah).ix)
    (matched : (G.X : ℝ) / 4 - (L.Z + σ) ≤ (P.b * z : ℕ) * (m.count : ℝ)) (i : g.Choice m P) :
    let q := contracted (G.project a ah Δ D hle) g m hz hle
    Fintype.card (q i).V ≤ 2 * 2 ^ (h - a) * Fintype.card G.V ∧
        (q i).Bounded ((4 * Δ) ^ 900) ((4 * D) ^ 900) (9 * ((4 * Δ) ^ 300 : ℕ) * ((2 : ℝ) ^ k * B)) ∧
        ((q i).X : ℝ) ≤ (1 - 1 / (8 * (P.b : ℝ))) * G.X + (L.Z + σ) ∧
        G.Preserves (q i) ∧ (q i).mass = G.mass + 2 * G.X ∧ G.Tracks (q i) ((Δ + 1) * 2) := by
  let H := G.regroup a ah
  have hb := G.regroup_bounded a ah bounds
  let s : H.Projection Δ D a := G.project a ah Δ D hle
  let q := contracted s g m hz hle
  refine ⟨Site.card _ _, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨cube_near_card G.C Δ hΔ bounds.1, cube_near_card G.N D (hΔ.trans_le hle) bounds.2.1,
      fun v x => ?_⟩
    obtain ⟨p, he⟩ := s.place.surjective (v, x)
    have ht := contracted_load s g m hz hle i hB p
    rw [he] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (near_card H.C Δ hΔ hb.1 p)) (by norm_num)
  · have ht := g.contraction m P H.units hz i (add_nonneg L.total_nonneg hσ) (by
      have he : Fintype.card (G.regroup a ah).E = Fintype.card G.E := rfl
      simpa only [X, Nat.cast_mul, he, mul_comm (Fintype.card G.E : ℝ)] using matched)
    erw [H.diagram_width, ← contracted_X s g m hz hle i] at ht
    exact ht
  · refine ⟨assignment s g m i ∘ splitAddr G.V a ah, rfl, port_contract s g m hz i,
      ⟨prefixMap ah, prefixMap_onto ah, ?_⟩,
      Σ d : Fin (h - a + 1), Cell d.val, inferInstance, Equiv.refl _, ?_⟩
    · intro q
      let t := splitAddr G.V a ah q
      have near := g.route_near m H.cs H.sub H.edge (g.layout m P i) t.1 t.2
      exact (split_near G.C Δ near).1.symm
    · intro j
      let t := H.park j
      change (g.route m (g.layout m P i) t.1 t.2).1.1 = _
      rcases g.route_cases m (g.layout m P i) t.1 t.2 with he | ⟨e, he, _⟩
      · rw [he]; rfl
      · exact ((H.core e.val).1 (he.symm ▸ H.kept j)).elim

  · have hc := H.carry_sum (assignment s g m i)
    rw [regroup_mass, regroup_X] at hc
    exact hc
  · let f : (q i).V ≃ G.V × (Σ j : Fin (h - a + 1), Cell j.val) := Equiv.refl _
    refine tracks_of_slots f (fun v => insert v (G.C v)) ?_ ?_ (by norm_num)
      (Site.card _ _) ?_
    · intro u v he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (G.cs _ _ he)
    · exact fun v => (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (bounds.1 v) _)
    · intro j
      let t := H.units.place (portEnd H.diagram j)
      have he := (mem_near _ _ _ _).mp (g.route_near m H.cs H.sub H.edge (g.layout m P i) t.1 t.2)
      unfold tip
      rw [show (q i).units.place (portEnd (q i).diagram j) = _ from port_contract s g m hz i j]
      change (g.route m (g.layout m P i) t.1 t.2).1.1 ∈ insert t.1.1 (G.C t.1.1)
      rcases he with he | he
      · rw [he]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((mem_inGroup _ _ _ _).mp he.1).1

theorem subround (P : Gadget F) (G : HostNet F L h (P.b * z)) (hz : 0 < z)
    (a k Δ D : ℕ) (hΔ : 0 < Δ) (hle : Δ ≤ D) (hk : 1 ≤ k) (ha : a + k ≤ h)
    (B σ : ℝ) (hB : 0 < B) (bounds : G.Bounded Δ D B)
    (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * B * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    ∃ (I : Type) (_ : Fintype I) (q : I → HostNet F L a z),
      Fintype.card I ≤ (P.copies * P.shapes.card + 1) ^ (Fintype.card G.E) ∧
      (∀ x y, ∑ i, (q i).diagram.eval x y = G.diagram.eval x y) ∧
      ∀ i, Fintype.card (q i).V ≤ 2 * 2 ^ (h - a) * Fintype.card G.V ∧
        (q i).Bounded ((4 * Δ) ^ 900) ((4 * D) ^ 900) (9 * ((4 * Δ) ^ 300 : ℕ) * ((2 : ℝ) ^ k * B)) ∧
        ((q i).X : ℝ) ≤ (1 - 1 / (8 * (P.b : ℝ))) * G.X + (L.Z + σ) ∧
        G.Preserves (q i) ∧ (q i).mass = G.mass + 2 * G.X ∧ G.Tracks (q i) ((Δ + 1) * 2) := by
  have ah : a ≤ h := by omega
  let H := G.regroup a ah
  have hb : H.Bounded Δ D B := G.regroup_bounded a ah bounds
  have hs : (2 : ℝ) ^ k * B * Fintype.card H.V ≤ σ := by
    change (2 : ℝ) ^ k * B * Fintype.card (G.V × Cell a) ≤ σ
    rwa [Fintype.card_prod, card_cell]
  have hm : (∑ v, ∑ i, H.load v i) ≤ 2 * ((P.b * z : ℕ) * (Fintype.card H.E : ℝ) + L.Z) := by
    simpa only [X, Nat.cast_mul, mul_add, mul_comm (Fintype.card H.E : ℝ)] using H.sum_load
  obtain ⟨g, m, matched⟩ := pack_subround H.N H.C Δ D hΔ (hΔ.trans_le hle)
    H.ns H.cs H.sub hb.2.1 hb.1 hk (by omega) B hB H.load
    (fun v i => ⟨H.load_nonneg v i, hb.2.2 v i⟩) H.src H.dst H.ix (P.b * z : ℕ)
    L.Z σ (Nat.cast_pos.mpr (Nat.mul_pos P.pos hz)) L.total_nonneg H.outgoing H.edge
    hbins hs hm
  let s : H.Projection Δ D a := G.project a ah Δ D hle
  let q := contracted s g m hz hle
  refine ⟨g.Choice m P, inferInstance, q, choice_card g m,
    g.eval_contract m P H.units hz, ?_⟩
  apply G.projected_bounds P hz a k Δ D hΔ hle ah B σ hB.le (le_trans (by positivity) hs) bounds g m
  have he : Fintype.card H.E = Fintype.card G.E := rfl
  simp only [he, X, Nat.cast_mul, mul_comm (Fintype.card G.E : ℝ)] at matched ⊢
  exact matched

end Unification.OmegaNetworks.Packing.HostNet
end

/-! # Transporting a contraction and a reset to a larger field -/

noncomputable section
namespace Unification.OmegaNetworks.Packing
open HostNet

variable {F : Type} [Field F]

/-- Extend the local factors of a packet along a field homomorphism.
The supply graph and selector set are unchanged. -/
private theorem map_packet {S E I K : Type} {J : I → Type}
    [Fintype S] [Fintype E] [Fintype I] [∀ i, Fintype (J i)] [Field K]
    {D : E → S × S} {W : (i : I) → J i → S × S}
    (f : F →+* K) (h : Spectral.Packet F D W) : Spectral.Packet K D W := by
  classical
  obtain ⟨a, hl, he⟩ := h
  refine ⟨fun i v x y z => f (a i v x y z),
    fun i v x y z x' y' z' hx hy hz => congrArg f (hl i v x y z x' y' z' hx hy hz), ?_⟩
  intro x y
  simpa only [apply_ite, map_one, map_zero, map_sum, map_prod] using congrArg f (he x y)

abbrev Gadget.extend (P : Gadget F) (K : Type) [Field K] [Algebra F K] : Gadget K :=
  ⟨P.b, P.copies, P.shapes, P.pos, P.cost, fun z h => map_packet (algebraMap F K) (P.packet z h)⟩

abbrev Rotor.extend {Y w : ℕ} (R : Rotor F Y w) (K : Type) [Field K] [Algebra F K] :
    Rotor K Y w :=
  ⟨R.V, R.E, R.pos, R.degree, fun σ => map_packet (algebraMap F K) (R.packet σ)⟩

end Unification.OmegaNetworks.Packing
end
