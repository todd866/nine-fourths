-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardFootprint
import Unification.OmegaNetworks.HardTrail
import Mathlib.Data.Fin.Tuple.Basic

/-! # Turning a diagram of packet wires into local sphere templates -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

abbrev Occupied := ↥(univ.image P.place)

def packets := (ordered_packets P.diagram r P.width).choose

theorem packets_succ : P.packets.Ordered := (ordered_packets P.diagram r P.width).choose_spec.1

theorem packets_numbered : P.packets.Numbered := (ordered_packets P.diagram r P.width).choose_spec.2

abbrev Edges := P.packets.E

def stationRank : P.diagram.V → ℕ := P.ranks.elim (fun _ => 0) Prod.fst
def hostRank : P.V → ℕ := P.ranks.elim (fun _ => 0) Prod.snd
def nodeRank (v : P.diagram.V) := Nat.pair (P.hostRank (P.place v).1) (P.stationRank v)

def packetRank (e : P.Edges) : ℕ :=
  if h : P.ranks.isSome ∧ 0 < r then
    let u := P.packets.bits.symm (e, ⟨0, h.2⟩)
    Nat.pair (P.nodeRank (P.packets.src e))
      (Nat.pair (P.nodeRank (P.packets.dst e)) (ordinal P.diagram u / r))
  else 0

def grid : Grid P.diagram.V P.Edges P.Occupied where
  stationRank := P.stationRank
  cellRank c := P.hostRank c.val.1
  packetRank := P.packetRank
  src := P.packets.src
  dst := P.packets.dst
  cell v := ⟨P.place v, mem_image_of_mem _ (mem_univ _)⟩

theorem station_place (v : P.diagram.V) : (P.grid.cell v).val = P.place v := rfl

theorem contact (hr : 0 < r) (e : P.Edges) :
    let q := P.place (P.grid.src e)
    let p := P.place (P.grid.dst e)
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ P.adj q.1) := by
  obtain ⟨i, hi⟩ := P.packets.bits.surjective (e, ⟨0, hr⟩)
  have hs := P.packets.left i
  have ht := P.packets.right i
  rw [hi] at hs ht
  simpa only [grid, hs, ht] using P.edge i

theorem uses_card (v : P.diagram.V) : r * (P.grid.uses v).card ≤ P.diagram.arity v := by
  let A := ↥(P.grid.uses v) × Fin r
  let bit (p : A) := P.packets.bits.symm (p.1.val, p.2)
  let endpoint (p : A) : P.diagram.End :=
    if P.grid.src p.1.val = v then .inl (.inr (bit p)) else .inr (.inr (bit p))
  have hv (p : A) : P.diagram.station (endpoint p) = v := by
    have hs := P.packets.left (bit p)
    have ht := P.packets.right (bit p)
    simp only [bit, Equiv.apply_symm_apply] at hs ht
    unfold endpoint
    split_ifs with he
    · exact hs.symm.trans he
    · exact ht.symm.trans ((mem_filter.mp p.1.property).2.resolve_left he)
  let f (p : A) : {e // P.diagram.station e = v} := ⟨endpoint p, hv p⟩
  have hi : Function.Injective f := by
    intro p q he
    have eq : endpoint p = endpoint q := congrArg Subtype.val he
    have hb : bit p = bit q := by unfold endpoint at eq; split_ifs at eq <;> simpa using eq
    obtain ⟨hp, hq⟩ := Prod.mk.inj (P.packets.bits.symm.injective hb)
    exact Prod.ext (Subtype.ext hp) hq
  simpa only [A, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, P.diagram.degree,
    mul_comm] using Fintype.card_le_of_injective f hi

def unpack : (P.Edges → Fin r → Bool) ≃ (P.diagram.E → Bool) :=
  (Equiv.curry _ _ _).symm.trans (P.packets.bits.symm.arrowCongr (Equiv.refl _))

def weight (v : P.diagram.V) (p : Val x × Val y) (z : P.Edges → Fin r → Bool) :=
  P.diagram.vertex p.1 p.2 (P.unpack z) v

theorem local_weight : P.grid.LocalWeight P.weight := by
  intro v p s t he
  have hb (e : P.diagram.E) (h : P.diagram.source e = v ∨ P.diagram.target e = v) :
      P.unpack s e = P.unpack t e := by
    have hh : (P.packets.bits e).1 ∈ P.grid.uses v := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa only [grid, P.packets.left, P.packets.right] using h
    exact congrFun (he _ hh) (P.packets.bits e).2
  unfold weight Diagram.vertex
  apply congrArg₂ (P.diagram.table v).2.2
  · apply congrArg (bits (P.diagram.table v).1).symm
    funext i
    cases eq : P.diagram.src ⟨v, i⟩ with
    | inl _ => rfl
    | inr e => exact hb e (.inl (congrArg Sigma.fst (P.diagram.src.symm_apply_eq.mpr eq.symm)))
  · apply congrArg (bits (P.diagram.table v).2.1).symm
    funext i
    cases eq : P.diagram.dst ⟨v, i⟩ with
    | inl _ => rfl
    | inr e => exact hb e (.inr (congrArg Sigma.fst (P.diagram.dst.symm_apply_eq.mpr eq.symm)))

variable [Field F] (K : Type) [Field K] [Algebra K F]

theorem sew (s : Val x) (t : Val y) :
    (∑ z : P.grid.State r, ∏ c, (P.grid.template K P.weight c).eval (s, t) (fun e => (z e).val)) =
      P.diagram.eval s t := by
  refine (P.grid.sew K P.weight P.local_weight (s, t)).trans ?_
  exact Equiv.sum_comp P.unpack (fun z => ∏ v, P.diagram.vertex s t z v)

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Size and energy of the installed templates

A cell's seam widths charge incident station widths. For a global bound
on station energy, each original vertex contributes its squared arity once.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

private theorem stations_eq (c : P.Occupied) :
    P.grid.stations c = univ.filter fun v => P.place v = c.val := by
  ext v
  simp only [Grid.stations, mem_filter_univ, Subtype.ext_iff, station_place]

theorem stations_bound (c : P.Occupied) : (P.grid.stations c).card ≤ 100 * D := by
  simpa only [P.stations_eq, Fintype.card_subtype] using P.count c.val

theorem ports_bound (hr : 0 < r) (c : P.Occupied) : (P.grid.ports c).card ≤ 2 * g := by
  let N (p : P.Occupied) := univ.filter fun q : P.Occupied =>
    q.val.2 = p.val.2 ∧ q.val.1 ∈ P.adj p.val.1
  have sym p q (hq : q ∈ N p) : p ∈ N q := by
    obtain ⟨_, hx, ha⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _, hx.symm, P.sym _ _ ha⟩
  have adj e (hne : P.grid.cell (P.grid.src e) ≠ P.grid.cell (P.grid.dst e)) :
      P.grid.cell (P.grid.dst e) ∈ N (P.grid.cell (P.grid.src e)) := by
    obtain ⟨hx, he | he⟩ := P.contact hr e
    · exact (hne (Subtype.ext (Prod.ext he.symm hx.symm))).elim
    · exact mem_filter.mpr ⟨mem_univ _, hx, he⟩
  have le : (N c).card ≤ (P.adj c.val.1).card := by
    apply card_le_card_of_injOn (fun p : P.Occupied => p.val.1)
    · exact fun p hp => (mem_filter.mp hp).2.2
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm))
  exact (P.grid.ports_bound N sym adj c).trans (Nat.mul_le_mul_left 2 (le.trans (P.degree _)))

private theorem sum_number {I : Type} {rank : I → ℕ} (s : Finset I) (f : I → ℕ) :
    (∑ i, f (Grid.number rank s i).val) = ∑ i ∈ s, f i := by
  rw [Equiv.sum_comp (Grid.number rank s) (fun a => f a.val), sum_coe_sort]

theorem grid_width (c : P.Occupied) :
    (∑ i, P.grid.width c i) * r ≤ 200 * D * T := by
  let a := ∑ v ∈ P.grid.stations c, (P.grid.uses v).card
  have H : ∑ i, P.grid.width c i ≤ 2 * a := by
    rw [Fin.sum_univ_add]
    simp only [Grid.width, Grid.mark_label, Grid.mark_seam, Grid.label, Grid.seam]
    rw [sum_number _ (fun v => (P.grid.uses v).card),
      sum_number _ (fun s => (P.grid.carries s).card)]
    exact (Nat.add_le_add_left (P.grid.carries_le_uses c) _).trans_eq (two_mul a).symm
  have ha : r * a ≤ ∑ v ∈ P.grid.stations c, P.diagram.arity v := by
    dsimp only [a]
    rw [mul_sum]
    exact sum_le_sum fun v _ => P.uses_card v
  have hm : (∑ v ∈ P.grid.stations c, P.diagram.arity v) ≤ 100 * D * T := by
    have hm : (∑ v ∈ P.grid.stations c, (P.diagram.arity v : ℝ)) ≤ 100 * (D : ℝ) * T := by
      refine le_trans ?_ (P.mass c.val)
      rw [stations_eq, sum_filter, push]
      apply sum_le_sum
      intro v _
      by_cases hv : P.place v = c.val <;> simp [hv]
    exact_mod_cast hm
  calc
    _ ≤ (2 * a) * r := Nat.mul_le_mul_right _ H
    _ = 2 * (r * a) := by ac_rfl
    _ ≤ 2 * (100 * D * T) := Nat.mul_le_mul_left _ (ha.trans hm)
    _ = _ := by ring

private theorem scale_energy {I : Type} [Fintype I] (m : I → ℕ) (r : ℕ) :
    (∑ i, (↑(r * (8 * (m i) ^ 2) : ℕ) : ℝ)) * r = 8 * ∑ i, ((m i : ℝ) * r) ^ 2 := by
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem grid_energy (hr : 0 < r) (c : P.Occupied) :
    (∑ i, (↑(r * (8 * (P.grid.width c i) ^ 2) : ℕ) : ℝ)) ≤ 8 * (200 * (D : ℝ) * T) ^ 2 / r := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr
  rw [scale_energy]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (sum_sq_le_sq_sum_of_nonneg (fun i _ => by positivity))
  rw [← sum_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast P.grid_width c

theorem station_energy (hr : 0 < r) :
    (∑ c, ∑ i : Fin (P.grid.stations c).card,
      (↑(r * (8 * (P.grid.width c (Fin.castAdd _ i)) ^ 2) : ℕ) : ℝ)) ≤ 8 * W * T / r := by
  let m (v : P.diagram.V) := (P.grid.uses v).card
  let cost (v : P.diagram.V) : ℝ := ↑(r * (8 * (m v) ^ 2) : ℕ)
  have he : (∑ c, ∑ i : Fin (P.grid.stations c).card, cost (P.grid.label c i)) =
      ∑ v, cost v := by
    rw [← Equiv.sum_comp P.grid.labelEquiv cost, Fintype.sum_sigma]
    rfl
  simp only [Grid.width, Grid.mark_label]
  change (∑ c, ∑ i, cost (P.grid.label c i)) ≤ _
  rw [he]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr
  unfold cost
  rw [scale_energy, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ P.squares
  apply sum_le_sum
  intro v _
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_comm]
  exact_mod_cast P.uses_card v

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Planting the wiring rule of each occupied input cell -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)

def externalBit (p : Val x × Val y) : slots x ⊕ slots y → Bool :=
  Sum.elim (bits x p.1) (bits y p.2)

theorem weight_external (v : P.diagram.V) (p q : Val x × Val y) (s : P.Edges → Fin (d * b) → Bool)
    (H : ∀ i, Packing.portEnd P.diagram i = v → externalBit p i = externalBit q i) :
    P.weight v p s = P.weight v q s := by
  unfold weight Diagram.vertex
  apply congrArg₂ (P.diagram.table v).2.2
  · apply congrArg (bits (P.diagram.table v).1).symm
    funext i
    cases eq : P.diagram.src ⟨v, i⟩ with
    | inr _ => rfl
    | inl j => exact H (.inl j) (congrArg Sigma.fst (P.diagram.src.symm_apply_eq.mpr eq.symm))
  · apply congrArg (bits (P.diagram.table v).2.1).symm
    funext i
    cases eq : P.diagram.dst ⟨v, i⟩ with
    | inr _ => rfl
    | inl j => exact H (.inr j) (congrArg Sigma.fst (P.diagram.dst.symm_apply_eq.mpr eq.symm))

variable [Field F] [Field K] [Algebra K F]

abbrev Kits (K : Type) [Field K] [Algebra K F] (m n : ℕ) (ε : ℝ) :=
  Template.Kits (P.grid.template K P.weight) m n ε

variable {L : Type} (p : P.Kits K m n ε) (tag : P.Occupied → Template.Name P.diagram.V n → L)

def initial (s : P.Occupied → Shape n b d) :
    Surface.Scene F (d * b) d L P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p) :=
  ⟨Template.cells p tag s, P.grid.energy (d * b)⟩

private theorem sum_instances {I J S : Type} [i : Fintype I] [j : Fintype J] [s : Fintype S]
    {i' : Fintype I} {j' : Fintype J} {s' : Fintype S} {f : I → J → F} {r : S → F}
    (h : (∑ x ∈ @univ I i', ∑ y ∈ @univ J j', f x y) = ∑ z ∈ @univ S s', r z) :
    (∑ x ∈ @univ I i, ∑ y ∈ @univ J j, f x y) = ∑ z ∈ @univ S s, r z := by
  rwa [Subsingleton.elim i' i, Subsingleton.elim j' j, Subsingleton.elim s' s] at h

theorem eval_initial (x' : Val x) (y' : Val y) :
    ∑ s, ∑ z, (P.initial p tag s).value m ((x', y'), z) = P.diagram.eval x' y' := by
  have he (i : P.Occupied) (j : Fin (P.grid.ports i).card) :
      P.grid.energy (d * b) (P.grid.seam i j) =
        (P.grid.template K P.weight i).level (Fin.natAdd _ j) := by
    exact congrArg (fun v : Finset P.Edges => (d * b) * (8 * v.card ^ 2)) (P.grid.mark_seam i j).symm
  have H := Template.eval_cells p tag (P.grid.energy (d * b)) he (x', y')
  refine Eq.trans ?_ (P.sew K x' y')
  exact sum_instances (I := P.Occupied → Shape n b d) (J := Template.Keys p) (S := P.grid.State (d * b)) H

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Initial motion stage

Every occupied cell has a vacuum collector. Original immobile stations
are named collectors. The only initial selector reads occur at the
auxiliary marks and the vacuum collector of the same cell.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)

def tag (c : P.Occupied) : Template.Name P.diagram.V n → Tag P.Occupied P.diagram.V
  | .inl v => if P.mobile v then ⟨.active 0, none, ∅⟩ else ⟨.collector, some v, ∅⟩
  | .inr none => ⟨.collector, none, {Sum.inl c}⟩
  | .inr (some _) => ⟨.residue, none, {Sum.inl c}⟩

variable [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def plant : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p) where
  hidden := []
  scene := P.initial p P.tag s
  hits _ := 0
  expired := 0
  footprint c := {Sum.inl c}

theorem eval_plant (v : Val x) (w : Val y) :
    ∑ s, ∑ z, (P.plant p s).value m ((v, w), z) = P.diagram.eval v w :=
  P.eval_initial p P.tag v w

variable (c : P.Occupied)

theorem plant_stations : ((P.plant p s).scene.cell c).stations =
    Template.collectorAt p P.tag s c ::
      (List.ofFn (Template.auxAt p P.tag s c) ++ List.ofFn (Template.originalAt p P.tag c)) :=
  Template.cells_stations p P.tag s c

theorem plant_ports : ((P.plant p s).ports c).map Prod.fst = List.ofFn (P.grid.seam c) := by
  change ((Template.cells p P.tag s c).ports.map Prod.fst) = _
  rw [Template.cells_ports, List.map_ofFn]
  rfl

theorem plant_edges : (P.plant p s).edges c = P.grid.ports c := by
  change (((P.plant p s).ports c).map Prod.fst).toFinset = _
  rw [plant_ports]
  ext e
  rw [List.mem_toFinset, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (Grid.number P.grid.seamRank (P.grid.ports c) i).property
  · intro he
    exact P.grid.seam_installed c e (by simpa only [Grid.ports, mem_filter, mem_univ, true_and] using he)

theorem plant_layout (hr : 0 < d * b) :
    (P.plant p s).Layout (fun e => e.val.1) (fun e => e.val.2) (2 * g) where
  loopless e := e.property.1
  incident c e := by
    have he := P.plant_edges p s c
    rw [← List.mem_toFinset]
    change e ∈ (P.plant p s).edges c ↔ _
    rw [he]
    simp only [Grid.ports, mem_filter, mem_univ, true_and]
  unique c := by
    rw [plant_ports, List.nodup_ofFn]
    exact Subtype.val_injective.comp (Grid.number P.grid.seamRank (P.grid.ports c)).injective
  degree c := by
    rw [← List.length_map (f := Prod.fst), plant_ports, List.length_ofFn]
    exact P.ports_bound hr c

theorem plant_cases (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations) :
    u = Template.collectorAt p P.tag s c ∨
      (∃ i, Template.auxAt p P.tag s c i = u) ∨ ∃ i, Template.originalAt p P.tag c i = u := by
  unfold Stage.St plant at u hu
  change u ∈ (Template.cells p P.tag s c).stations at hu
  rwa [Template.cells_stations, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hu

theorem plant_clock (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations) :
    u.label.role.clock = 0 := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · rfl
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).role.clock = 0
    by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h, Role.clock]

theorem plant_valid (U : ℕ) : (P.plant p s).Valid U where
  distinct c := Template.cells_positions p P.tag s c
  collector c := ⟨Template.collectorAt p P.tag s c, by rw [P.plant_stations]; exact List.mem_cons_self .., rfl⟩
  bound c u h := by rw [P.plant_clock p s c u h]; exact Nat.zero_le _
  focus c u h hn := (hn (P.plant_clock p s c u h)).elim

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Initial motion budgets, including the reserve of every active station -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def reserve (D b d n m H : ℕ) := (2 * m * H) * (100 * D) + n * (m * (d * b) + d * (energyConstant * b ^ 2))

theorem plant_length (c : P.Occupied) :
    ((P.plant p s).scene.cell c).stations.length ≤ 100 * D + n + 1 := by
  change (Template.cells p P.tag s c).stations.length ≤ _
  rw [Template.cells_stations, List.length_cons, List.length_append, List.length_ofFn, List.length_ofFn]
  have h := P.stations_bound c
  change n + (P.grid.stations c).card + 1 ≤ _
  omega

theorem plant_zero (H : ℕ) : ((P.plant p s).ledger m H).clock = 0 := by
  apply sum_eq_zero
  intro c _
  unfold Stage.tally
  apply List.sum_eq_zero
  rintro i hi
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
  exact P.plant_clock p s c u hu

private theorem tally (f : Role → ℕ → ℕ) (c : P.Occupied) :
    (P.plant p s).tally m f c = f .collector 0 +
      ((∑ i, f .residue (m * ((s c).1 i).val + ((s c).2 i).val)) +
       ∑ i : Fin (P.grid.stations c).card,
         f (P.tag (n := n) c (.inl (P.grid.label c i))).role
           (m * ((d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2)))) := by
  unfold Stage.tally
  change ((Template.cells p P.tag s c).stations.map (fun v => f v.label.role (energyOf m v))).sum = _
  rw [Template.cells_stations]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.sum_cons, List.sum_append, List.sum_ofFn]
  rfl

theorem initial_sum (H : ℕ) (c : P.Occupied) :
    let a := (P.plant p s).ledger m H
    a.mobile c + a.collected c ≤ reserve D b d n m H + m *
      ∑ i : Fin (P.grid.stations c).card, (d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2) := by
  let role i := (P.tag (n := n) c (.inl (P.grid.label c i))).role
  let E (i : Fin (P.grid.stations c).card) := m * ((d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2))
  let B i := m * ((s c).1 i).val + ((s c).2 i).val
  have aux : (∑ i, B i) ≤ n * (m * (d * b) + d * (energyConstant * b ^ 2)) := calc
    _ ≤ ∑ _ : Fin n, (m * (d * b) + d * (energyConstant * b ^ 2)) :=
      sum_le_sum fun i _ => Nat.add_le_add
        (Nat.mul_le_mul_left m (Nat.le_of_lt_succ ((s c).1 i).isLt))
        (Nat.le_of_lt_succ ((s c).2 i).isLt)
    _ = _ := by simp
  have old : (∑ i, Role.mobile (2 * m * H) (role i) (E i)) + (∑ i, Role.collected (role i) (E i)) ≤
      (2 * m * H) * (100 * D) + ∑ i, E i := calc
    _ ≤ ∑ i, (2 * m * H + E i) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      cases role i <;> simp [Role.mobile, Role.collected, add_comm]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_comm _ (2 * m * H)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (P.stations_bound c)) _
  dsimp only [Stage.ledger]
  rw [tally, tally, mul_sum]
  change (0 + ((∑ i, B i) + ∑ i, Role.mobile (2 * m * H) (role i) (E i))) +
    (0 + ((∑ _i : Fin n, 0) + ∑ i, Role.collected (role i) (E i))) ≤
      reserve D b d n m H + ∑ i, E i
  simp only [sum_const_zero, zero_add, reserve]
  omega

private theorem initial_seams (H : ℕ) (c : P.Occupied) :
    (∑ e ∈ (P.plant p s).edges c, ((P.plant p s).ledger m H).seam e) =
      m * ∑ i : Fin (P.grid.ports c).card, (d * b) * (8 * P.grid.width c (Fin.natAdd _ i) ^ 2) := by
  rw [P.plant_edges]
  change (∑ e ∈ P.grid.ports c, m * P.grid.energy (d * b) e) = _
  rw [← mul_sum, ← sum_coe_sort, ← Equiv.sum_comp (Grid.number P.grid.seamRank (P.grid.ports c))]
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg (fun a : Finset P.Edges => (d * b) * (8 * a.card ^ 2)) (P.grid.mark_seam c i).symm

theorem plant_local_energy (hr : 0 < d * b) (H : ℕ) (c : P.Occupied) :
    let A := (P.plant p s).ledger m H
    ((A.mobile c + A.collected c + ∑ e ∈ (P.plant p s).edges c, A.seam e : ℕ) : ℝ) ≤
      reserve D b d n m H + m * (8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ)) := by
  let A := (P.plant p s).ledger m H
  have he : A.mobile c + A.collected c + (∑ e ∈ (P.plant p s).edges c, A.seam e) ≤
      reserve D b d n m H + m * ∑ i, (d * b) * (8 * P.grid.width c i ^ 2) := by
    rw [Fin.sum_univ_add, mul_add, ← add_assoc, ← P.initial_seams p s H c]
    exact Nat.add_le_add_right (P.initial_sum p s H c) _
  refine ((Nat.cast_le (α := ℝ)).mpr he).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (P.grid_energy hr c) (Nat.cast_nonneg _)) _

theorem plant_global_energy (hr : 0 < d * b) (H : ℕ) :
    let A := (P.plant p s).ledger m H
    ((∑ c, (A.mobile c + A.collected c) : ℕ) : ℝ) ≤
      Fintype.card P.Occupied * (reserve D b d n m H : ℝ) + m * (8 * W * T / (d * b : ℕ)) := by
  have he := sum_le_sum (s := univ) fun c _ => P.initial_sum p s H c
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_univ] at he
  rw [← mul_sum] at he
  dsimp only
  rw [sum_add_distrib]
  refine ((Nat.cast_le (α := ℝ)).mpr he).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  simp only [Nat.cast_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (P.station_energy hr) (Nat.cast_nonneg _)) _

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Read sets of the initial station tables -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

variable (c : P.Occupied) (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations)

include hu

theorem plant_reads : u.label.reads ⊆ {Sum.inl c} := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Subset.rfl
  · exact Subset.rfl
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).reads ⊆ _
    by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h]

theorem plant_collector (hn : u.label.name ≠ none) : u.label.role = .collector := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · exact (hn rfl).elim
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).role = _
    change (P.tag (n := n) c (.inl (P.grid.label c i))).name ≠ none at hn
    by_cases h : P.mobile (P.grid.label c i)
    · simp [tag, h] at hn
    · simp [tag, h]

theorem plant_local (v w : (Val x × Val y) × Template.Keys p)
    (he : ∀ i, u.label.name = some (Packing.portEnd P.diagram i) → externalBit v.1 i = externalBit w.1 i)
    (hk : ∀ t, Sum.inl t ∈ u.label.reads → v.2 t = w.2 t) : u.table v = u.table w := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have eq := hk c (mem_singleton_self _)
    funext a b
    exact congrArg ((p c).program.scalar (s c)) eq
  · have eq := hk c (mem_singleton_self _)
    exact congrArg (fun j => (p c).program.table (s c) j i) eq
  · let t := P.grid.label c i
    have ext (j) (hj : Packing.portEnd P.diagram j = t) :
        externalBit v.1 j = externalBit w.1 j := by
      apply he j
      change (P.tag (n := n) c (.inl t)).name = _
      have ht : ¬P.mobile t := hj ▸ P.ext j
      simp [tag, ht, hj]
    let u := P.grid.template K P.weight c
    have H (z : Level (d * b) (u.level (u.old i))) : u.stationWeight v.1 i z = u.stationWeight w.1 i z := by
      unfold Template.stationWeight
      apply sum_congr rfl
      intro t' _
      split_ifs
      · exact P.weight_external t _ _ _ ext
      · rfl
    exact funext fun z => funext fun _ => H z

theorem plant_name (v : P.diagram.V) (hv : u.label.name = some v) :
    ¬P.mobile v ∧ ∃ i, P.grid.label c i = v ∧ u = Template.originalAt p P.tag c i := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases hv
  · cases hv
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).name = some v at hv
    by_cases h : P.mobile (P.grid.label c i)
    · simp [tag, h] at hv
    · simp only [tag, ite_eq_right h, Option.some.injEq] at hv
      exact ⟨hv ▸ h, i, hv, rfl⟩

omit hu in
theorem plant_unique (v : P.diagram.V) (hv : ¬P.mobile v) :
    ∃! q : P.Occupied × (P.plant p s).St,
      q.2 ∈ ((P.plant p s).scene.cell q.1).stations ∧ q.2.label.name = some v := by
  obtain ⟨⟨c, i⟩, hi⟩ := P.grid.labelEquiv.surjective v
  change P.grid.label c i = v at hi
  let u := Template.originalAt p P.tag c i
  refine ⟨(c, u), ⟨?_, ?_⟩, ?_⟩
  · rw [P.plant_stations]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).name = some v
    simp [tag, hi, hv]
  · rintro ⟨z, t⟩ ⟨ht, hn⟩
    obtain ⟨_, j, hj, rfl⟩ := P.plant_name p s z t ht v hn
    have eq : (⟨z, j⟩ : Σ z, Fin (P.grid.stations z).card) = ⟨c, i⟩ :=
      P.grid.labelEquiv.injective (hj.trans hi.symm)
    cases eq
    rfl

omit hu

abbrev Parameters := (Val x × Val y) × Template.Keys p

def keyEq (i : P.Occupied) (a b : P.Parameters p) := a.2 i = b.2 i

def extEq (v : P.diagram.V) (a b : P.Parameters p) :=
  ∀ i, Packing.portEnd P.diagram i = v → externalBit a.1 i = externalBit b.1 i

theorem plant_controls : (P.plant p s).Controls (P.keyEq p) (P.extEq p) := by
  intro c u hu
  refine ⟨P.plant_collector p s c u hu, P.plant_reads p s c u hu, ?_⟩
  intro a b keys ext
  apply P.plant_local p s c u hu
  · exact fun i hi => ext _ hi i rfl
  · exact fun t ht => keys (.inl t) ht

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Original immobile labels after any motion sequence -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

private theorem nodup_names {A B : Type} (f : A → Option B) (l : List A) (hl : l.Nodup)
    (hi : ∀ x ∈ l, ∀ y ∈ l, ∀ b, f x = some b → f y = some b → x = y) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have ht := ih hl (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))
    cases h : f a with
    | none => simpa [h] using ht
    | some b =>
      simp only [List.filterMap_cons, h, List.nodup_cons]
      refine ⟨?_, ht⟩
      intro hb
      obtain ⟨x, hx, hf⟩ := List.mem_filterMap.mp hb
      exact ha ((hi x (by simp [hx]) a (by simp) b hf h) ▸ hx)

private theorem unique_name {A B : Type} (f : A → Option B) {l : List A} (h : (l.filterMap f).Nodup)
    {x y : A} (hx : x ∈ l) (hy : y ∈ l) {b : B} (h₁ : f x = some b) (h₂ : f y = some b) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hn (ha : f a = some b) : b ∉ l.filterMap f := by
      rw [List.filterMap_cons, ha, List.nodup_cons] at h
      exact h.1
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hn h₁ (List.mem_filterMap.mpr ⟨y, hy', h₂⟩)).elim
    · exact (hn h₂ (List.mem_filterMap.mpr ⟨x, hx', h₁⟩)).elim
    · apply ih _ hx' hy'
      cases he : f a with
      | none => simpa [he] using h
      | some b => rw [List.filterMap_cons, he, List.nodup_cons] at h; exact h.2

variable {F K : Type} {x y : Wire} {h D T b d g n m H U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W) [Field F] [Field K] [Algebra K F]
  (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)
  {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam (P.Parameters p)}

theorem plant_nodup (c : P.Occupied) : ((P.plant p s).names c).Nodup := by
  apply nodup_names
  · exact List.Nodup.of_map Station.pos (List.nodup_append.mp ((P.plant_valid p s 0).distinct c)).1
  · intro a ha b hb v hv hw
    obtain ⟨hn, _⟩ := P.plant_name p s c a ha v hv
    obtain ⟨_, _, hu⟩ := P.plant_unique p s v hn
    exact congrArg Prod.snd ((hu (c, a) ⟨ha, hv⟩).trans (hu (c, b) ⟨hb, hw⟩).symm)

variable (hz : (P.plant p s).Reach m (2 * g) H U z)
include hz

theorem reached_name {c : P.Occupied} {a : z.St} (ha : a ∈ (z.scene.cell c).stations)
    {v : P.diagram.V} (hv : a.label.name = some v) : ¬P.mobile v ∧ P.grid.cell v = c := by
  have h := (hz.names (P.plant_controls p s) c).mem_iff.mp ((z.mem_names c v).mpr ⟨a, ha, hv⟩)
  obtain ⟨u, hu, he⟩ := ((P.plant p s).mem_names c v).mp h
  obtain ⟨hn, i, hi, _⟩ := P.plant_name p s c u hu v he
  exact ⟨hn, hi ▸ P.grid.label_cell c i⟩

theorem reached_unique (v : P.diagram.V) (hv : ¬P.mobile v) :
    ∃! q : P.Occupied × z.St, q.2 ∈ (z.scene.cell q.1).stations ∧ q.2.label.name = some v := by
  obtain ⟨⟨c, i⟩, ⟨hi, he⟩, _⟩ := P.plant_unique p s v hv
  have perm := hz.names (P.plant_controls p s) c
  have hm := perm.mem_iff.mpr (((P.plant p s).mem_names c v).mpr ⟨i, hi, he⟩)
  obtain ⟨u, hu, he⟩ := (z.mem_names c v).mp hm
  refine ⟨(c, u), ⟨hu, he⟩, ?_⟩
  rintro ⟨c', u'⟩ ⟨hu', he'⟩
  have eq : c' = c := (P.reached_name p s hz hu' he').2.symm.trans (P.reached_name p s hz hu he).2
  subst c'
  refine Prod.ext rfl ?_
  exact unique_name _ (perm.nodup_iff.mpr (P.plant_nodup p s c)) hu' hu he' he

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Counts and energies of the final residues of a planted surface -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

private theorem aux_thin (c : P.Occupied) (i : Fin n) : thinStation (Template.auxAt p P.tag s c i) := by
  refine ⟨rfl, ?_⟩
  change ∀ k ∈ ({.inl c} : Finset (P.Occupied ⊕ ℕ)), k.isLeft
  simp

private theorem original_role (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    (Template.originalAt p P.tag c i).label.role ≠ .residue := by
  change (P.tag (n := n) c (.inl (P.grid.label c i))).role ≠ _
  by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h]

theorem plant_residues : (P.plant p s).Residues (d * b) (d * (energyConstant * b ^ 2)) := by
  intro c u hu hr
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases hr
  · change if thinStation (Template.auxAt p P.tag s c i) then _ else _
    rw [ite_eq_left (P.aux_thin p s c i)]
    exact ⟨Nat.le_of_lt_succ ((s c).1 i).isLt, Nat.le_of_lt_succ ((s c).2 i).isLt⟩
  · exact (P.original_role p c i hr).elim

theorem plant_counts (c : P.Occupied) :
    thinCount ((P.plant p s).scene.cell c).stations = n ∧
      heavyCount ((P.plant p s).scene.cell c).stations ≤ 100 * D + 1 := by
  have ha := P.aux_thin p s c
  have hc : ¬thinStation (Template.collectorAt p P.tag s c) := by intro h; cases h.1
  have ho (i) : ¬thinStation (Template.originalAt p P.tag c i) :=
    fun h => P.original_role p c i h.1
  change thinCount (Template.cells p P.tag s c).stations = n ∧
    heavyCount (Template.cells p P.tag s c).stations ≤ 100 * D + 1
  rw [Template.cells_stations]
  simp only [thinCount, heavyCount, List.map_cons, List.map_append, List.map_ofFn, List.sum_cons,
    List.sum_append, List.sum_ofFn, Function.comp_apply, ha, hc, ho, ite_true, ite_false, sum_const,
    Nat.nsmul_eq_mul, card_univ, Fintype.card_fin, mul_zero, mul_one, zero_add, add_zero]
  have := P.stations_bound c
  change True ∧ 1 + (P.grid.stations c).card ≤ 100 * D + 1
  exact ⟨True.intro, by omega⟩

private theorem count_get {A : Type} (l : List A) (f : A → Prop) [DecidablePred f] :
    Fintype.card {i : Fin l.length // f (l.get i)} = (l.map (fun a => if f a then 1 else 0)).sum := by
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, ←List.sum_ofFn]
  change (List.ofFn ((fun a => if f a then 1 else 0) ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem plant_final {ℓ g' H U : ℕ} (sc : SphereScale.Scales g ℓ D T m b d)
    {t : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (reach : (P.plant p s).Reach m g' H U t) (stop : t.Stopped)
    (visits : ∀ v, t.visits v ≤ SphereScale.budget g * D ^ 2) :
    let C := t.scene.cell
    let thin := fun i => thinStation (Sphere.Layout.item C i)
    (∀ v, Fintype.card {i : Fin (C v).stations.length // thin ⟨v, i⟩} ≤ n) ∧
    (∀ v, Fintype.card {i : Fin (C v).stations.length // ¬thin ⟨v, i⟩} ≤ D ^ 5) ∧
    (∀ i, thin i → (Sphere.Layout.item C i).a ≤ d * b ∧
      (Sphere.Layout.item C i).b ≤ d * (energyConstant * b ^ 2)) ∧
    (∀ i, ¬thin i → (Sphere.Layout.item C i).label.role ≠ .collector →
      (Sphere.Layout.item C i).a = 0) := by
  intro C thin
  have hres := reach.residues (P.plant_residues p s)
  refine ⟨?_, ?_, fun i => (hres.classify stop _ _ (List.get_mem ..)).1,
    fun i => (hres.classify stop _ _ (List.get_mem ..)).2⟩
  · intro v
    exact (count_get (C v).stations thinStation).le.trans
      ((reach.counts v).1.trans_eq (P.plant_counts p s v).1)
  · intro v
    have hcount := (reach.counts v).2
    have hv := visits v
    rw [Stage.visits, reach.edges_eq] at hv
    have hb := (P.plant_counts p s v).2
    have he : heavyCount (C v).stations ≤ 100 * D + 1 + SphereScale.budget g * D ^ 2 := by
      unfold C; omega
    have hl := sc.large
    have hD := sc.bound
    have hd := Nat.le_self_pow (by decide : 2 ≠ 0) D
    calc
      _ = heavyCount (C v).stations := by
        have hc := count_get (C v).stations (fun a => ¬ thinStation a)
        simp only [ite_not] at hc
        exact hc
      _ ≤ 100 * D + 1 + SphereScale.budget g * D ^ 2 := he
      _ ≤ (101 + SphereScale.budget g) * D ^ 2 := by rw [add_mul]; omega
      _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right sc.Dpos (by decide)

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Inserting a finite family of isolated scalar tables -/

noncomputable section
namespace Unification.OmegaNetworks.Diagram
open Packing
open scoped Classical

private def discard {V I : Type} (X : V ⊕ I → Type) (empty : ∀ i, X (.inr i) → False) :
    (Σ j, X j) ≃ Σ j, X (.inl j) where
  toFun
    | ⟨.inl v, p⟩ => ⟨v, p⟩
    | ⟨.inr i, p⟩ => (empty i p).elim
  invFun t := ⟨.inl t.1, t.2⟩
  left_inv := by
    rintro ⟨v|i, p⟩
    · rfl
    · exact (empty i p).elim
  right_inv _ := rfl

variable {F I : Type} [Fintype I] {x y : Wire} (G : Diagram F x y) (c : I → F)

abbrev scalarTable (v : F) : Table F := ⟨.unit, .unit, fun _ _ => v⟩

abbrev withScalars : Diagram F x y where
  V := G.V ⊕ I
  E := G.E
  table := Sum.elim G.table (scalarTable ∘ c)
  src := (discard (fun j => slots ((Sum.elim G.table (scalarTable ∘ c)) j).1) (fun _ => Empty.elim)).trans G.src
  dst := (discard (fun j => slots ((Sum.elim G.table (scalarTable ∘ c)) j).2.1) (fun _ => Empty.elim)).trans G.dst

theorem scalar_portEnd (i : slots x ⊕ slots y) : portEnd (G.withScalars c) i = .inl (portEnd G i) := by
  cases i <;> rfl

theorem scalar_source (i : G.E) : (G.withScalars c).source i = .inl (G.source i) := rfl
theorem scalar_target (i : G.E) : (G.withScalars c).target i = .inl (G.target i) := rfl

theorem eval_scalars [Field F] (a : Val x) (b : Val y) :
    (G.withScalars c).eval a b = (∏ i, c i) * G.eval a b := by
  unfold eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (∏ i : G.V ⊕ I, (G.withScalars c).vertex a b z i) = _
  rw [Fintype.prod_sum_type, mul_comm]
  rfl

end Unification.OmegaNetworks.Diagram
end

/-!
# Counting terminal collectors

Each occupied cell starts with one extra vacuum collector. A new
collector can only be created by using a full movement allowance.
Charge its crossings to incidences at occupied cells.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage
open Finset
open scoped Classical
variable {F T V E X : Type} {r t : ℕ} [Fintype V] (s : Stage F r t T V E X)

theorem card_collectors :
    Fintype.card {i : Sphere.Layout.Place s.scene.cell //
      (Sphere.Layout.item s.scene.cell i).label.role = .collector} = s.collectors := by
  have eq (r : Role) : (if r = .collector then 1 else 0) = r.collected 1 := by
    cases r <;> simp [Role.collected]
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_sigma]
  unfold collectors
  apply sum_congr rfl
  intro v _
  simp only [Sphere.Layout.item, tally]
  let l := (s.scene.cell v).stations
  let f := fun a : s.St => a.label.role.collected 1
  trans ∑ i : Fin l.length, f (l.get i)
  · exact sum_congr rfl fun i _ => eq _
  change _ = (l.map f).sum
  rw [←List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [←List.map_ofFn, List.ofFn_get]

theorem hits_le_visits [Fintype E] (src : E → V) (incident : ∀ e, e ∈ s.edges (src e)) :
    (∑ e, s.hits e) ≤ ∑ v, s.visits v := by
  rw [← sum_fiberwise univ src]
  apply sum_le_sum
  intro v _
  apply sum_le_sum_of_subset
  intro e he
  rw [← (mem_filter.mp he).2]
  exact incident e

end Unification.OmegaNetworks.Sphere.Surface.Stage

namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private SphereScale
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def collectorCount (c : P.Occupied) : ℕ :=
  1 + ∑ v ∈ P.grid.stations c, if ¬P.mobile v then 1 else 0

theorem plant_collector_cell (t : ℕ) (c : P.Occupied) :
    (P.plant p s).tally t (fun r _ => r.collected 1) c = P.collectorCount c := by
  let wt := fun v => if ¬P.mobile v then 1 else 0
  unfold Stage.tally collectorCount
  change ((Template.cells p P.tag s c).stations.map (fun u => u.label.role.collected 1)).sum =
    1 + ∑ v ∈ P.grid.stations c, wt v
  rw [Template.cells_stations, ←sum_coe_sort, ←(Grid.number P.grid.stationRank (P.grid.stations c)).sum_comp]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.sum_cons, List.sum_append, List.sum_ofFn]
  change 1 + ((∑ _ : Fin n, 0) + ∑ i, (P.tag (n := n) c (.inl (P.grid.label c i))).role.collected 1)
    = 1 + ∑ i, wt (P.grid.label c i)
  simp only [sum_const_zero, zero_add]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : P.mobile (P.grid.label c i) <;> simp [wt, tag, h, Role.collected]

theorem plant_collectors :
    (P.plant p s).collectors = Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} := by
  let wt := fun v => if ¬P.mobile v then 1 else 0
  have each c : (P.plant p s).tally 0 (fun r _ => r.collected 1) c =
      1 + ∑ v ∈ P.grid.stations c, wt v := P.plant_collector_cell p s 0 c
  unfold Stage.collectors
  simp only [each, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one]
  simp only [Grid.stations, sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, wt, sum_boole, Nat.cast_id, Fintype.card_subtype]

theorem final_count {ℓ : ℕ} (sc : Scales g ℓ D T m b d)
    {t : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (reach : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) t)
    (visits : ∀ v, t.visits v ≤ budget g * D ^ 2) :
    (t.collectors : ℝ) * D * T ≤ budget g * W := by
  have total : D ^ 5 * t.expired ≤ ∑ v, t.visits v := by
    have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s _) rfl).2.2.2.1
    refine ht.trans (t.hits_le_visits (fun e => e.val.1) ?_)
    intro e
    rw [reach.edges_eq, Stage.edges, List.mem_toFinset]
    exact ((P.plant_layout p s sc.Rpos).incident _ e).mpr (Or.inl rfl)
  have hb : budget g * D ^ 2 ≤ D ^ 5 := calc
    _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ (by have := sc.large; omega)
    _ ≤ _ := by rw [←pow_succ']; exact Nat.pow_le_pow_right sc.Dpos (by decide)
  have exp : t.expired ≤ Fintype.card P.Occupied := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos sc.Dpos 5)
    apply total.trans
    simpa [mul_comm] using sum_le_sum (fun v (_ : v ∈ univ) => (visits v).trans hb)
  have cnt := reach.collectors
  rw [P.plant_collectors] at cnt
  have bnd : t.collectors ≤ 2 * Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} := by omega
  have occ : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    simpa only [Occupied, Fintype.card_coe] using P.occupied
  calc
    _ ≤ (2 * Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} : ℝ) * D * T := by
      gcongr
      exact_mod_cast bnd
    _ ≤ 3 * W := by linarith only [occ, P.immobile]
    _ ≤ budget g * W := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 3 ≤ budget g by have := budget_large g; omega))
      (le_trans (by positivity) occ)

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Uniform room for the motion of planted stations -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m H U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def initialEnergy (D T b d n m H : ℕ) : ℝ :=
  reserve D b d n m H + m * (8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ))

theorem plant_room (hr : 0 < d * b) (hm : 0 < m) (hh : 0 < H) (M N : ℕ)
    (size : (2 * m * H * (100 * D + n + 1 + 2 * g) : ℕ) + initialEnergy D T b d n m H ≤ (2 * m * H * M : ℕ))
    (en : (1 + 4 * g : ℕ) * initialEnergy D T b d n m H ≤ N)
    {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (hz : (P.plant p s).Reach m (2 * g) H U z) : z.Room M N := by
  let S := P.plant p s
  let A := S.ledger m H
  let seam c := ∑ e ∈ S.edges c, A.seam e
  let total c := A.mobile c + A.collected c + seam c
  have ht c : (total c : ℝ) ≤ initialEnergy D T b d n m H := P.plant_local_energy p s hr H c
  apply hz.room hm hh (P.plant_layout p s hr).unique M N
  · intro c
    have pos : (S.scene.cell c).positions.length ≤ 100 * D + n + 1 + 2 * g := by
      rw [Cell.positions, List.length_append, List.length_map, List.length_map]
      exact Nat.add_le_add (P.plant_length p s c) ((P.plant_layout p s hr).degree c)
    have hs : (seam c : ℝ) ≤ initialEnergy D T b d n m H :=
      ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_left _ _)).trans (ht c)
    change (2 * m * H) * (S.scene.cell c).positions.length + seam c ≤ 2 * m * H * M
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    exact (add_le_add ((Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_left _ pos)) hs).trans size
  · intro c
    change A.cost (2 * g) c + (1 + 2 * (2 * g)) * (seam c) ≤ N
    calc
      _ ≤ (1 + 4 * g) * (total c) := by
        dsimp only [total, Ledger.cost]
        rw [show 2 * (2 * g) = 4 * g by omega, mul_add, mul_add]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) _
      _ ≤ N := by
        apply (Nat.cast_le (α := ℝ)).mp
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left (ht c) (Nat.cast_nonneg _)).trans en

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# A separate bank of scalar stations

The new bank uses the input host and block indices. All new
stations are mobile, have no edges, and pay the unit floor charge.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u : ℕ} {W : ℝ}
    (P : Input F x y h D T R g W) (Q : LocalTerm F x y h u) (c : P.Occupied → F)

local notation "G" => Q.diagram.withScalars c

def scalarPlace : Q.diagram.V ⊕ P.Occupied → (Q.V ⊕ P.V) × Cell h
  | .inl v => (.inl (Q.frame.place v).1, (Q.frame.place v).2)
  | .inr i => (.inr i.val.1, i.val.2)

private theorem scalar_one : Function.Injective (P.scalarPlace Q) := by
  rintro (a|a) (b|b) e
  · exact congrArg Sum.inl (Q.one (Prod.ext (Sum.inl.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2))
  · cases (Prod.mk.inj e).1
  · cases (Prod.mk.inj e).1
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Sum.inr.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2))

abbrev scalarAdj (N : Q.V → Finset Q.V) : Q.V ⊕ P.V → Finset (Q.V ⊕ P.V) :=
  Sum.elim (fun v => (N v).map Function.Embedding.inl) (fun _ => ∅)

private theorem scalar_sym {N : Q.V → Finset Q.V} (hn : ∀ v w, w ∈ N v → v ∈ N w) :
    ∀ v w, w ∈ P.scalarAdj Q N v → v ∈ P.scalarAdj Q N w := by
  rintro (v|v) w hw
  · obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
    exact mem_map_of_mem _ (hn v z hz)
  · exact (notMem_empty w hw).elim

abbrev scalarFreeze : Freeze (G) where
  frozen := Sum.elim Q.freeze.frozen (fun _ => False)
  exterior i := by rw [Diagram.scalar_portEnd]; exact Q.freeze.exterior i
  separate i := Q.freeze.separate i

abbrev scalarFrame : (P.scalarFreeze Q c).Frame (Q.V ⊕ P.V) h where
  place := P.scalarPlace Q
  frozen := Sum.elim Q.frame.frozen (fun _ => False)
  keep v := by cases v with | inl v => exact Q.frame.keep v | inr _ => rfl
  N := P.scalarAdj Q Q.frame.N
  C := P.scalarAdj Q Q.frame.C
  ns := P.scalar_sym Q Q.frame.ns
  cs := P.scalar_sym Q Q.frame.cs
  sub v := by
    cases v with
    | inl v => exact map_subset_map.mpr (Q.frame.sub v)
    | inr _ => exact Subset.rfl
  group e := Q.frame.group e
  edge e := mem_map_of_mem _ (Q.frame.edge ⟨e.val, e.property⟩)
  full e := mem_map_of_mem _ (Q.frame.full e)

private theorem scalar_width (v w : (G).V) :
    u ∣ Fintype.card {e // (G).source e = v ∧ (G).target e = w} := by
  rcases v with v|v <;> rcases w with w|w <;>
    simp only [Fintype.card_subtype, Diagram.scalar_source, Diagram.scalar_target, Sum.inl.injEq,
      reduceCtorEq, false_and, and_false, filter_false, card_empty, dvd_zero]
  simpa only [Fintype.card_subtype] using Q.width v w

abbrev weighted : LocalTerm F x y h u where
  V := Q.V ⊕ P.V
  diagram := G
  freeze := P.scalarFreeze Q c
  frame := P.scalarFrame Q c
  one := P.scalar_one Q
  width v w := by simpa only [Fintype.card_eq_nat_card] using P.scalar_width Q c v w
  charge := Sum.elim Q.charge (fun _ => (u : ℝ))
  cover v := by
    cases v with
    | inl v => exact Q.cover v
    | inr _ => exact Nat.cast_le.mpr (Nat.zero_le _)
  floor v := by cases v with | inl v => exact Q.floor v | inr _ => rfl

theorem weighted_eval [Field F] (a : Val x) (b : Val y) :
    (P.weighted Q c).diagram.eval a b = (∏ v, c v) * Q.diagram.eval a b :=
  Q.diagram.eval_scalars c a b

theorem weighted_portEnd (i : slots x ⊕ slots y) :
    portEnd (P.weighted Q c).diagram i = .inl (portEnd Q.diagram i) :=
  Q.diagram.scalar_portEnd c i

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Concentration after incorporating the scalar weights

Each occupied cell pays the floor charge once. The input bound
on occupied cells covers these charges without a factor growing
with the number of blocks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C d ℓ : ℕ} {W : ℝ}
    (P : Input F x y h D T R g W) (Q : LocalTerm F x y h u) (c : P.Occupied → F)

local notation "A" => P.weighted Q c

namespace Input

def scalarFixed : Q.freeze.Fixed ≃ (A).freeze.Fixed where
  toFun v := ⟨.inl v.val, v.property⟩
  invFun
    | ⟨.inl v, h⟩ => ⟨v, h⟩
    | ⟨.inr _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv := by rintro ⟨v|i, h⟩; rfl; exact False.elim h

def scalarCore : Q.freeze.Core ⊕ P.Occupied ≃ (A).freeze.Core where
  toFun
    | .inl v => ⟨.inl v.val, v.property⟩
    | .inr i => ⟨.inr i, fun h => h⟩
  invFun
    | ⟨.inl v, h⟩ => .inl ⟨v, h⟩
    | ⟨.inr i, _⟩ => .inr i
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_|_, _⟩ <;> rfl

theorem scalar_sum :
    (∑ v : (A).freeze.Core, (A).charge v.val) =
      (∑ v : Q.freeze.Core, Q.charge v.val) + Fintype.card P.Occupied * u := by
  rw [← (P.scalarCore Q c).sum_comp, Fintype.sum_sum_type]
  change (∑ v : Q.freeze.Core, Q.charge v.val) + (∑ _ : P.Occupied, (u : ℝ)) = _
  simp only [sum_const, card_univ, nsmul_eq_mul]

end Input

variable {P Q}

theorem Concentrated.weighted (hc : Concentrated P Q C d ℓ) (c : P.Occupied → F)
    (hD : 2 ≤ D) (hu : u * D ^ ℓ ≤ T) : Concentrated P (P.weighted Q c) (C + 2) d ℓ := by
  have hd : 0 < D := by omega
  have hw : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T) |>.trans P.occupied
  have he : D ^ C + 1 ≤ D ^ (C + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow : D ^ C ≤ D ^ (C + 2) := (Nat.le_add_right ..).trans he
  have hC : (C : ℝ) ≤ (C + 2 : ℕ) := Nat.cast_le.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (Q.V ⊕ P.V) ≤ _
    rw [Fintype.card_sum]
    calc
      _ ≤ D ^ C * Fintype.card P.V + Fintype.card P.V := Nat.add_le_add_right hc.cells _
      _ = (D ^ C + 1) * Fintype.card P.V := by rw [add_mul, one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ he
  · rintro (v|v)
    · exact (card_map _).le.trans ((hc.coreDegree v).trans (by omega))
    · exact Nat.zero_le _
  · rintro (v|v)
    · exact (card_map _).le.trans ((hc.fullDegree v).trans hpow)
    · exact Nat.zero_le _
  · rw [← Fintype.card_congr (P.scalarFixed Q c)]
    exact hc.frozenCount.trans (mul_le_mul_of_nonneg_right hC hw)
  · intro i
    obtain ⟨v, rfl⟩ := (P.scalarFixed Q c).surjective i
    exact (hc.frozenMax v).trans (by gcongr)
  · rw [← (P.scalarFixed Q c).sum_comp]
    exact hc.frozenSquare.trans (by gcongr)
  · rintro ⟨v|j, hv⟩
    · exact hc.coreMax ⟨v, hv⟩
    · change (u : ℝ) * D ^ ℓ ≤ T
      exact_mod_cast hu
  · rw [P.scalar_sum]
    have hu' : u ≤ D * T := ((Nat.le_mul_of_pos_right _ (pow_pos hd _)).trans hu).trans
      (Nat.le_mul_of_pos_left _ hd)
    have cost : (Fintype.card P.Occupied : ℝ) * u ≤ W := calc
      _ ≤ (Fintype.card P.Occupied : ℝ) * (D * T) := mul_le_mul_of_nonneg_left (by exact_mod_cast hu') (by positivity)
      _ ≤ _ := by simpa only [Input.Occupied, Fintype.card_coe, mul_assoc] using P.occupied
    refine (add_le_add hc.coreSum cost).trans ?_
    have hh : (1 : ℝ) ≤ (1 + (d : ℝ)) ^ 2 := one_le_pow₀ (by simp)
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hh hw, hw]

end Unification.OmegaNetworks.Rounds
end

/-!
# A common binary tree for each host position

At a core position edges for different neighbors share a prefix tree.
At a frozen position each neighbor has a separate path from the root.
Thus a frozen station of large arity need not send all its bits through
one core relay. All potential relay positions are fixed by the host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Classical Finset

abbrev Address (d : ℕ) := Fin d → Bool
abbrev Relay (V : Type) (d : ℕ) := V × Fin (d + 1) × Address d
abbrev Node (V : Type) (d : ℕ) := V ⊕ Relay V d

theorem node_count (V : Type) [Fintype V] (d : ℕ) :
    Fintype.card (Node V d) = (1 + (d + 1) * 2 ^ d) * Fintype.card V := by
  simp [Node, Relay, Address]
  ring

/-- Each potential neighbor gets its own address. -/
structure Trie (V : Type) (d : ℕ) where
  frozen : V → Prop
  near : V → Finset V
  symm : ∀ u v, u ∈ near v → v ∈ near u
  code : V → V → Address d
  inject : ∀ v, Set.InjOn (code v) (near v)

namespace Trie
variable {V : Type} {d : ℕ}

def make (frozen : V → Prop) (near : V → Finset V)
    (hs : ∀ u v, u ∈ near v → v ∈ near u) (hd : ∀ v, (near v).card ≤ 2 ^ d) : Trie V d where
  frozen := frozen
  near := near
  symm := hs
  code v u := if h : u ∈ near v then
    binaryCode ↥(near v) d (by simpa using hd v) ⟨u, h⟩ else fun _ => false
  inject v u hu w hw he := by
    change u ∈ near v at hu
    change w ∈ near v at hw
    simp only [dite_eq_left hu, dite_eq_left hw] at he
    exact congrArg Subtype.val ((binaryCode _ _ _).injective he)

variable (T : Trie V d)

def fixed : Node V d → Prop := Sum.elim T.frozen (fun _ => False)

def peer (v : V) (c : Address d) : V :=
  if h : ∃ w ∈ T.near v, T.code v w = c then h.choose else v

theorem peer_code {v w : V} (hw : w ∈ T.near v) : T.peer v (T.code v w) = w := by
  have h : ∃ u ∈ T.near v, T.code v u = T.code v w := ⟨w, hw, rfl⟩
  rw [peer, dite_eq_left h]
  exact T.inject v h.choose_spec.1 hw h.choose_spec.2

def mask (c : Address d) (j : ℕ) : Address d :=
  fun i => if i.val < j then c i else false

def address (v w : V) (j : Fin (d + 1)) :=
  if T.frozen v then T.code v w else mask (T.code v w) j

def branch (v w : V) (j : Fin (d + 1)) : Relay V d := (v, j, T.address v w j)

theorem address_last (v w : V) : T.address v w (Fin.last d) = T.code v w := by
  have h : mask (T.code v w) d = T.code v w := funext fun i => ite_eq_left i.isLt
  simp [address, h]

def up (v : V) (j : Fin (d + 1)) (c : Address d) : Node V d :=
  Fin.cases (.inl v) (fun i => .inr (v, i.castSucc, if T.frozen v then c else mask c i)) j

def down (v : V) (j : Fin (d + 1)) (c : Address d) (b : Bool) : Node V d :=
  Fin.lastCases (.inr (T.branch (T.peer v c) v (Fin.last d)))
    (fun i => .inr (v, i.succ, if T.frozen v then c else Function.update c i b)) j

private theorem up_branch (v w : V) (j : Fin d) :
    T.up v j.succ (T.address v w j.succ) = .inr (T.branch v w j.castSucc) := by
  simp only [up, Fin.cases_succ, branch, address]
  by_cases h : T.frozen v
  · simp [h]
  · simp only [ite_eq_right h]
    congr 3
    funext i
    simp only [mask, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega

private theorem down_branch (v w : V) (j : Fin d) :
    T.down v j.castSucc (T.address v w j.castSucc) (T.code v w j) = .inr (T.branch v w j.succ) := by
  simp only [down, Fin.lastCases_castSucc, branch, address]
  by_cases h : T.frozen v
  · simp [h]
  · simp only [ite_eq_right h]
    congr 3
    funext i
    by_cases he : i = j
    · subst i; simp [mask]
    · rw [Function.update_of_ne he]
      simp only [mask, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega

def possible : Node V d → Finset (Node V d)
  | .inl v => if T.frozen v then univ.image (fun c : Address d => .inr (v, 0, c))
    else {.inr (v, 0, fun _ => false)}
  | .inr (v, j, c) => {T.up v j c, T.down v j c false, T.down v j c true}

def adj (x : Node V d) := (T.possible x).filter (fun y => x ∈ T.possible y)

def core (x : Node V d) := (T.adj x).filter (fun y => ¬ T.fixed x ∧ ¬ T.fixed y)

theorem adj_symm {x y : Node V d} : y ∈ T.adj x → x ∈ T.adj y := by
  simp [adj, and_comm]

theorem core_symm {x y : Node V d} (h : y ∈ T.core x) : x ∈ T.core y := by
  obtain ⟨h, hx, hy⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨T.adj_symm h, hy, hx⟩

theorem separate {v w : Node V d} (h : w ∈ T.adj v) : ¬ (T.fixed v ∧ T.fixed w) := by
  rintro ⟨hv, hw⟩
  cases v with
  | inr _ => exact hv
  | inl v =>
    cases w with
    | inr _ => exact hw
    | inl w =>
      change T.frozen v at hv
      have := (mem_filter.mp h).1
      simp [possible, hv] at this

private theorem relay_degree (v : Relay V d) : (T.adj (.inr v)).card ≤ 3 := by
  obtain ⟨u, j, c⟩ := v
  refine (card_filter_le _ _).trans ?_
  unfold possible
  have hh := card_insert_le (T.down u j c false) {T.down u j c true}
  simp only [card_singleton] at hh
  exact (card_insert_le _ _).trans (by omega)

theorem degree (v : Node V d) : (T.adj v).card ≤ max 3 (2 ^ d) := by
  cases v with
  | inl v =>
    refine (card_filter_le _ _).trans ?_
    simp only [possible]
    split_ifs
    · apply le_trans card_image_le
      simp [Address]
    · simp
  | inr v => exact (T.relay_degree v).trans (le_max_left _ _)

theorem core_degree (v : Node V d) : (T.core v).card ≤ 3 := by
  cases v with
  | inl v =>
    by_cases h : T.frozen v
    · simp [core, fixed, h]
    · refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
      simp [possible, h]
  | inr v => exact (card_filter_le _ _).trans (T.relay_degree v)

private theorem mem_up (v : V) (j : Fin (d + 1)) (c : Address d) :
    T.up v j c ∈ T.possible (.inr (v, j, c)) := mem_insert_self _ _

private theorem mem_down (v : V) (j : Fin (d + 1)) (c : Address d) (b : Bool) :
    T.down v j c b ∈ T.possible (.inr (v, j, c)) := by cases b <;> simp [possible]

theorem root (v w : V) : .inr (T.branch v w 0) ∈ T.adj (.inl v) := by
  apply mem_filter.mpr
  refine ⟨?_, T.mem_up v 0 (T.address v w 0)⟩
  by_cases h : T.frozen v
  · simp [possible, h, branch]
  · have he : mask (T.code v w) 0 = fun _ => false := by funext i; simp [mask]
    simp [possible, h, branch, address, he]

theorem edge (v w : V) (j : Fin d) :
    .inr (T.branch v w j.succ) ∈ T.adj (.inr (T.branch v w j.castSucc)) := by
  apply mem_filter.mpr
  constructor
  · rw [← T.down_branch]
    exact T.mem_down _ _ _ _
  · rw [← T.up_branch]
    exact T.mem_up _ _ _

private theorem end_mem {v w : V} (h : w ∈ T.near v) :
    .inr (T.branch w v (Fin.last d)) ∈ T.possible (.inr (T.branch v w (Fin.last d))) := by
  have he := T.mem_down v (Fin.last d) (T.address v w (Fin.last d)) false
  simpa only [down, Fin.lastCases_last, branch, address_last, T.peer_code h] using he

theorem join {v w : V} (h : w ∈ T.near v) :
    .inr (T.branch w v (Fin.last d)) ∈ T.adj (.inr (T.branch v w (Fin.last d))) :=
  mem_filter.mpr ⟨T.end_mem h, T.end_mem (T.symm w v h)⟩

end Trie
end Unification.OmegaNetworks.Sphere.Layout

/-!
# Attaching insertion tables to sphere forms

The ordinary network contains exterior bits and any private selectors.
The closed network contains the seams. A link joins one station of each
network. All three kinds of internal states are summed independently.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Classical Finset

structure Alphabet (I : Type) where
  state : I → Type
  [fs : ∀ i, Fintype (state i)]
  width : I → ℕ
  code : ∀ i, state i ↪ (Fin (width i) → Bool)

attribute [instance] Alphabet.fs

abbrev Alphabet.State {I : Type} (A : Alphabet I) := ∀ i, A.state i

variable {F I : Type} [Fintype I] {a b : Wire} (A : Alphabet I)

structure Attach (L : Bundled (A.State → F) a b) (R : Bundled (A.State → F) .unit .unit) where
  left : I → L.V
  right : I → R.V
  left_local : ∀ v x y z s t, (∀ i, left i = v → s i = t i) →
    L.station v x y z s = L.station v x y z t
  right_local : ∀ v z s t, (∀ i, right i = v → s i = t i) →
    R.station v () () z s = R.station v () () z t

theorem Bundled.eval_equiv [Field F] {Y : Type} [Fintype Y] (G : Bundled F a b)
    (x : Val a) (y : Val b) (e : G.State ≃ Y) (f : Y → F)
    (h : ∀ s, ∏ v, G.station v x y s = f (e s)) : G.eval x y = ∑ t, f t :=
  Fintype.sum_equiv e _ _ h

namespace Attach

variable {A} {L : Bundled (A.State → F) a b} {R : Bundled (A.State → F) .unit .unit}
  (H : Attach A L R)

abbrev net : Bundled F a b where
  V := L.V ⊕ R.V
  E := L.E ⊕ (R.E ⊕ I)
  src := Sum.elim (.inl ∘ L.src) (Sum.elim (.inr ∘ R.src) (.inl ∘ H.left))
  dst := Sum.elim (.inl ∘ L.dst) (Sum.elim (.inr ∘ R.dst) (.inr ∘ H.right))
  left := .inl ∘ L.left
  right := .inl ∘ L.right
  state := Sum.elim L.state (Sum.elim R.state A.state)
  fs := Sum.rec L.fs (Sum.rec R.fs A.fs)
  width := Sum.elim L.width (Sum.elim R.width A.width)
  code := Sum.rec L.code (Sum.rec R.code A.code)
  station v x y z := Sum.elim
    (fun u => L.station u x y (fun i => z (.inl i)) (fun i => z (.inr (.inr i))))
    (fun u => R.station u () () (fun i => z (.inr (.inl i))) (fun i => z (.inr (.inr i)))) v
  locality := by
    intro v x y z x' y' z' hx hy hz
    cases v with
    | inl v =>
      have h := L.locality v x y (fun i => z (.inl i)) x' y' (fun i => z' (.inl i))
        (fun i hi => hx i (congrArg Sum.inl hi)) (fun i hi => hy i (congrArg Sum.inl hi))
        (fun i hi => hz (.inl i) (hi.imp (congrArg Sum.inl) (congrArg Sum.inl)))
      exact (congrFun h _).trans (H.left_local _ _ _ _ _ _ fun i hi =>
        hz (.inr (.inr i)) (.inl (congrArg Sum.inl hi)))
    | inr v =>
      have h := R.locality v () () (fun i => z (.inr (.inl i))) () () (fun i => z' (.inr (.inl i)))
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun i hi => hz (.inr (.inl i)) (hi.imp (congrArg Sum.inr) (congrArg Sum.inr)))
      exact (congrFun h _).trans (H.right_local _ _ _ _ fun i hi =>
        hz (.inr (.inr i)) (.inr (congrArg Sum.inr hi)))

def split : H.net.State ≃ L.State × R.State × A.State :=
  (Equiv.sumPiEquivProdPi _).trans ((Equiv.refl _).prodCongr (Equiv.sumPiEquivProdPi _))

theorem eval_net [Field F] (x : Val a) (y : Val b) :
    H.net.eval x y = ∑ s : L.State, ∑ t : R.State, ∑ u : A.State,
      (∏ v, L.station v x y s u) * ∏ v, R.station v () () t u := by
  let f (w : L.State × R.State × A.State) :=
    (∏ v, L.station v x y w.1 w.2.2) * ∏ v, R.station v () () w.2.1 w.2.2
  calc
    _ = ∑ w, f w := by
      apply H.net.eval_equiv x y H.split f
      intro s
      exact Fintype.prod_sum_type _
    _ = _ := by simp only [Fintype.sum_prod_type, f]

theorem left_arity (v : L.V) :
    H.net.arity (.inl v) = L.arity v + ∑ i, if H.left i = v then A.width i else 0 := by
  simp [Bundled.arity, net, Fintype.card_subtype, Fintype.sum_sum_type, add_assoc, add_comm,
    add_left_comm]

theorem right_arity (v : R.V) :
    H.net.arity (.inr v) = R.arity v + ∑ i, if H.right i = v then A.width i else 0 := by
  simp [Bundled.arity, net, Fintype.sum_sum_type, add_assoc]

end Attach
end Unification.OmegaNetworks.Sphere.Layout
end

/-! Assignment spaces for the two forms at every cell and chunk. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ}

/-- The parameters may include ordinary selector bits. A table must read
only the ordinary ports at its assigned station. -/
structure Backdrop (C : V → Surface.Cell F (M * r) (M * t) T E X) (a b : Wire) where
  base : Bundled F a b
  owner : Place C → base.V
  param : Val a → Val b → base.State → X
  paramAt : Place C → Val a → Val b → base.State → X
  compatible : ∀ x y z, (∏ v, base.station v x y z) ≠ 0 → ∀ i,
    (item C i).table (paramAt i x y z) = (item C i).table (param x y z)
  local_param : ∀ i x y z x' y' z',
    (∀ j, base.left j = owner i → bits a x j = bits a x' j) →
    (∀ j, base.right j = owner i → bits b y j = bits b y' j) →
    (∀ e, base.src e = owner i ∨ base.dst e = owner i → z e = z' e) →
    (item C i).table (paramAt i x y z) = (item C i).table (paramAt i x' y' z')
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (C v).ports → src j.1 = v ∨ dst j.1 = v

abbrev Grid (M : ℕ) (I : Type) := (I × Fin M) ⊕ (I × Fin M)

def Grid.point {I : Type} : Grid M I → I := Sum.elim Prod.fst Prod.fst

def Grid.map {I J : Type} (f : I → J) : Grid M I → Grid M J :=
  Sum.map (Prod.map f id) (Prod.map f id)

namespace Profile
variable (p : Profile C d)

abbrev seam (i : E × Fin M) := Level r ((p.1 (.inl i.1)).val i.2).val

abbrev leg : Grid M (Place C) → Type :=
  Sum.elim (fun i => Level r ((p.1 (.inr i.1)).val i.2).val)
    (fun i => Level t ((p.2 i.1).val i.2).val)

instance (i : Grid M (Place C)) : Fintype (p.leg i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Level r _))
  | .inr _ => inferInstanceAs (Fintype (Level t _))

abbrev Seams := ∀ i, p.seam i
abbrev Legs := ∀ i, p.leg i

def first (y : p.Seams) (z : p.Legs) : p.AState
  | .inl i, j => y (i, j)
  | .inr i, j => z (.inl (i, j))

def second (z : p.Legs) : p.BState := fun i j => z (.inr (i, j))

def assignments : p.Seams × p.Legs ≃ p.AState × p.BState where
  toFun s := (p.first s.1 s.2, p.second s.2)
  invFun s := (fun i => s.1 (.inl i.1) i.2,
    Sum.rec (fun i => s.1 (.inr i.1) i.2) (fun i => s.2 i.1 i.2))
  left_inv s := by
    apply Prod.ext
    · rfl
    · funext i; cases i <;> rfl
  right_inv s := by
    apply Prod.ext
    · funext i j; cases i <;> rfl
    · rfl

structure Widths where
  seam : E × Fin M → ℕ
  leg : Grid M (Place C) → ℕ
  seam_bound : ∀ i, Fintype.card (p.seam i) ≤ 2 ^ (seam i)
  leg_bound : ∀ i, Fintype.card (p.leg i) ≤ 2 ^ (leg i)

def widths : p.Widths where
  seam i := Chunk.width r ((p.1 (.inl i.1)).val i.2).val
  leg := Sum.elim (fun i => Chunk.width r ((p.1 (.inr i.1)).val i.2).val)
    (fun i => Chunk.width t ((p.2 i.1).val i.2).val)
  seam_bound _ := Chunk.card_le _ _
  leg_bound := by rintro (i | i) <;> exact Chunk.card_le _ _

abbrev Widths.alphabet {p : Profile C d} (w : p.Widths) : Alphabet (Grid M (Place C)) where
  state := p.leg
  width := w.leg
  code i := binaryCode _ _ (w.leg_bound i)

def insertion (z : p.Legs) (x : X) (i : Place C) :=
  (item C i).table x (Chunk.states M r _ ⟨p.1 (.inr i), fun j => z (.inl (i, j))⟩)
    (p.joinB (p.second z) i)

def form (P : ℕ) (y : p.Seams) (z : p.Legs) : Grid M V → F
  | .inl (v, j) => read (firstPoint C P) (fun i => (p.first y z (source C i) j).val) (firstList C v)
  | .inr (v, j) => read (secondPoint C) (fun i => (p.second z i j).val) (secondList C v)

end Profile
end Unification.OmegaNetworks.Sphere.Layout
end

/-! The scalar from reordering generators is fixed by the energy profile. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Profile
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ} (p : Profile C d)

private def signA (v : V) : F :=
  (-1) ^ Plant.shuffle (fun i j => ((p.1 (source C i)).val j).val)
    (List.finRange M) (firstList C v)

private def signB (v : V) : F :=
  (-1) ^ Plant.shuffle (fun i j => ((p.2 i).val j).val)
    (List.finRange M) (secondList C v)

def sign : F := (∏ v, p.signA v) * ∏ v, p.signB v

omit [Fintype E] in
theorem factors_split (P : ℕ) (x : X) (y : p.Seams) (z : p.Legs) :
    factors C P d x (p.joinA (p.first y z)) (p.joinB (p.second z)) =
      p.sign * ((∏ i, p.insertion z x i) * ∏ v, p.form P y z v) := by
  have ha (v : V) :
      read (firstPoint C P) (fun i => (p.joinA (p.first y z) (source C i)).val) (firstList C v) =
        p.signA v * ∏ j, p.form P y z (.inl (v, j)) :=
    Chunk.wick_chunks (firstPoint C P) (fun i => firstEnergy C d (source C i))
      (fun i => p.1 (source C i)) (fun i => p.first y z (source C i)) (firstList C v)
  have hb (v : V) :
      read (secondPoint C) (fun i => (p.joinB (p.second z) i).val) (secondList C v) =
        p.signB v * ∏ j, p.form P y z (.inr (v, j)) :=
    Chunk.wick_chunks (secondPoint C) (secondEnergy C) p.2 (p.second z) (secondList C v)
  have he (i : Place C) : (item C i).table x (p.joinA (p.first y z) (.inr i)) (p.joinB (p.second z) i) =
      p.insertion z x i := rfl
  rw [Fintype.prod_sum_type (p.form P y z), Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [factors, he, ha, hb, prod_mul_distrib, sign]
  ring

theorem value_split (P : ℕ) (x : X) :
    p.value P x = p.sign * ∑ y : p.Seams, ∑ z : p.Legs,
      (∏ i, p.insertion z x i) * ∏ v, p.form P y z v := by
  let f (s : p.AState × p.BState) := factors C P d x (p.joinA s.1) (p.joinB s.2)
  calc
    _ = ∑ s, f s := (Fintype.sum_prod_type f).symm
    _ = ∑ s, f (p.assignments s) := (p.assignments.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change ∑ y, ∑ z, factors C P d x (p.joinA (p.first y z)) (p.joinB (p.second z)) = _
      simp only [factors_split, mul_sum]

end Unification.OmegaNetworks.Sphere.Layout.Profile
end

/-!
# Emitting a network at fixed chunk energies

A form has its own station in each cell and chunk on each sphere.
Insertion vertices retain the original exterior bits and selector wires.
Each seam state is shared by its two ends.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Classical

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {d : E → ℕ} {a b : Wire}

private theorem read_ext {I : Type} {q : ℕ} {f g : I → Wedge q} (l : List I) (z : I → F)
    (h : ∀ i ∈ l, f i = g i) : read z f l = read z g l := by
  unfold read
  congr 1
  exact List.flatMap_congr fun i hi => congrArg (Surface.modes (z i)) (h i hi)

namespace Backdrop

variable (B : Backdrop C a b) (p : Profile C d)

def arm (i : Grid M (Place C)) := B.owner (Grid.point i)

def socket (i : Grid M (Place C)) : Grid M V := Grid.map Sigma.fst i

def seamEnd (s : E → V) (i : E × Fin M) : Grid M V := .inl (s i.1, i.2)

omit [Fintype E] [Fintype V] in
private theorem form_eq (P : ℕ) (v : Grid M V) (s s' : p.Seams) (z z' : p.Legs)
    (hs : ∀ e, seamEnd B.src e = v ∨ seamEnd B.dst e = v → s e = s' e)
    (hz : ∀ i, socket i = v → z i = z' i) :
    p.form P s z v = p.form P s' z' v := by
  rcases v with ⟨v, j⟩ | ⟨v, j⟩
  · apply read_ext
    simp only [firstList, secondList, List.forall_mem_append, List.forall_mem_map]
    constructor
    · intro k _
      exact congrArg Subtype.val (hz (.inl (⟨v, k⟩, j)) rfl)
    · intro k hk
      apply congrArg Subtype.val
      apply hs (k.1, j)
      simpa [seamEnd] using B.meets v k hk
  · apply read_ext
    simp only [secondList, List.forall_mem_map]
    intro k _
    exact congrArg Subtype.val (hz (.inr (⟨v, k⟩, j)) rfl)

abbrev ordinary : Bundled (p.Legs → F) a b where
  V := B.base.V
  E := B.base.E
  state := B.base.state
  width := B.base.width
  code := B.base.code
  left := B.base.left
  right := B.base.right
  src := B.base.src
  dst := B.base.dst
  station v x y s z := B.base.station v x y s *
    ∏ i, if B.owner i = v then p.insertion z (B.paramAt i x y s) i else 1
  locality := by
    intro v x y s x' y' s' hx hy hs
    funext z
    rw [B.base.locality _ _ _ _ _ _ _ hx hy hs]
    congr 1
    apply prod_congr rfl
    intro i _
    split_ifs with h
    · unfold Profile.insertion
      subst v
      rw [B.local_param _ _ _ _ _ _ _ hx hy hs]
    · rfl

abbrev chambers (P : ℕ) (w : p.Widths) : Bundled (p.Legs → F) .unit .unit where
  V := Grid M V
  E := E × Fin M
  state := p.seam
  width := w.seam
  code i := binaryCode _ _ (w.seam_bound i)
  left := Empty.elim
  right := Empty.elim
  src := seamEnd B.src
  dst := seamEnd B.dst
  station v _ _ s z := p.form P s z v
  locality := by
    intro v _ _ s _ _ s' _ _ hs
    funext z
    exact B.form_eq p P v s s' z z hs (fun _ _ => rfl)

abbrev emit (P : ℕ) (w : p.Widths) : Attach w.alphabet (B.ordinary p) (B.chambers p P w) where
  left := B.arm
  right := socket
  left_local := by
    intro v x y s z z' h
    change _ * ∏ i, (if B.owner i = v then p.insertion z (B.paramAt i x y s) i else 1) =
      _ * ∏ i, (if B.owner i = v then p.insertion z' (B.paramAt i x y s) i else 1)
    congr 1
    apply prod_congr rfl
    intro i _
    split_ifs with hi
    · have ha : (fun j => z (.inl (i, j))) = fun j => z' (.inl (i, j)) :=
        funext fun j => h (.inl (i, j)) hi
      have hb : (fun j => z (.inr (i, j))) = fun j => z' (.inr (i, j)) :=
        funext fun j => h (.inr (i, j)) hi
      unfold Profile.insertion
      change _ = (item C i).table _ _ (Chunk.states M t _ ⟨p.2 i, fun j => z' (.inr (i, j))⟩)
      rw [← ha, ← hb]
      rfl
    · rfl
  right_local v s z z' h := B.form_eq p P v s s z z' (fun _ _ => rfl) h

omit [Fintype E] in
private theorem ordinary_prod (x : Val a) (y : Val b) (s : B.base.State) (z : p.Legs) :
    (∏ v, (B.ordinary p).station v x y s z) =
      (∏ v, B.base.station v x y s) * ∏ i, p.insertion z (B.param x y s) i := by
  unfold ordinary
  rw [prod_mul_distrib, prod_comm]
  by_cases h : (∏ v, B.base.station v x y s) = 0
  · simp [h]
  · have eq (i : Place C) : p.insertion z (B.paramAt i x y s) i = p.insertion z (B.param x y s) i := by
      unfold Profile.insertion
      rw [B.compatible x y s h i]
    simp [eq]

theorem profile_eval (P : ℕ) (w : p.Widths) (x : Val a) (y : Val b) :
    p.sign * (B.emit p P w).net.eval x y =
      ∑ s : B.base.State, (∏ v, B.base.station v x y s) * p.value P (B.param x y s) := by
  rw [Attach.eval_net, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Profile.value_split]
  simp only [mul_sum]
  refine sum_congr (by ext; simp) ?_
  intro t _
  refine sum_congr (by ext; simp) ?_
  intro u _
  change p.sign * ((∏ v, (B.ordinary p).station v x y s u) * ∏ v, p.form P t u v) = _
  rw [B.ordinary_prod]
  ring

/-- Expand over public energy profiles, keeping all ordinary selectors
inside each contraction. Each profile has one scalar sign. -/
theorem expansion (P : ℕ) (w : ∀ p : Profile C d, p.Widths) (x : Val a) (y : Val b) :
    (∑ p : Profile C d, p.sign * (B.emit p P (w p)).net.diagram.eval x y) =
      ∑ s : B.base.State, (∏ v, B.base.station v x y s) * Surface.eval P C d (B.param x y s) := by
  simp only [Bundled.eval_diagram, profile_eval, eval_shapes, mul_sum]
  rw [sum_comm]

end Backdrop
end Unification.OmegaNetworks.Sphere.Layout
end

/-!
# Routing whole bundles through relay stations

Every old bundle follows its own path. A relay table is the product
of the equality constraints for paths passing through it. Each old
assignment consequently has exactly one consistent extension.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Classical

variable {F Y : Type} {a b : Wire} (G : Bundled F a b)

/-- The internal vertices of a directed path for each bundle. -/
structure Routes (Y : Type) where
  length : G.E → ℕ
  via : ∀ e, Fin (length e) → Y

namespace Routes
variable {G} (R : Routes G Y)

abbrev Hop := Σ e, Fin (R.length e + 1)
abbrev Data := ∀ i : R.Hop, G.state i.1

def src (i : R.Hop) : G.V ⊕ Y :=
  Fin.cases (.inl (G.src i.1)) (fun j => .inr (R.via i.1 j)) i.2

def dst (i : R.Hop) : G.V ⊕ Y :=
  Fin.lastCases (.inl (G.dst i.1)) (fun j => .inr (R.via i.1 j)) i.2

def read (v : G.V) (z : R.Data) : G.State := fun e =>
  if G.src e = v then z ⟨e, 0⟩ else z ⟨e, Fin.last _⟩

def Valid (v : Y) (z : R.Data) : Prop :=
  ∀ e j, R.via e j = v → z ⟨e, j.castSucc⟩ = z ⟨e, j.succ⟩

def copy (z : G.State) : R.Data := fun i => z i.1

theorem copy_injective : Function.Injective R.copy := by
  intro x y h
  exact funext fun i => congrFun h ⟨i, 0⟩

private theorem copy_of_valid {z : R.Data} (h : ∀ v, R.Valid v z) :
    ∃ s, R.copy s = z := by
  refine ⟨fun e => z ⟨e, 0⟩, ?_⟩
  funext i
  obtain ⟨e, j⟩ := i
  change z ⟨e, 0⟩ = z ⟨e, j⟩
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (h _ e j rfl)

variable [Fintype Y] [Field F]

abbrev net : Bundled F a b where
  V := G.V ⊕ Y
  E := R.Hop
  src := R.src
  dst := R.dst
  state i := G.state i.1
  width i := G.width i.1
  code i := G.code i.1
  left := .inl ∘ G.left
  right := .inl ∘ G.right
  station v x y z := Sum.elim (fun u => G.station u x y (R.read u z))
    (fun u => if R.Valid u z then 1 else 0) v
  locality := by
    intro v x y z x' y' z' hx hy hz
    cases v with
    | inl v =>
      apply G.locality _ _ _ _ _ _ _ (fun i hi => hx i (congrArg Sum.inl hi))
        (fun i hi => hy i (congrArg Sum.inl hi))
      intro e he
      unfold read
      split_ifs with hs
      · exact hz ⟨e, 0⟩ (.inl (by simp [src, hs]))
      · exact hz ⟨e, Fin.last _⟩ (.inr (by simp [dst, he.resolve_left hs]))
    | inr v =>
      have hh : R.Valid v z ↔ R.Valid v z' := by
        unfold Valid
        apply forall_congr'
        intro e
        apply forall_congr'
        intro j
        apply imp_congr_right
        intro hj
        rw [hz ⟨e, j.castSucc⟩ (.inr (by simp [dst, hj])), hz ⟨e, j.succ⟩ (.inl (by simp [src, hj]))]
      simp only [Sum.elim_inr, hh]

theorem copy_prod (x : Val a) (y : Val b) (s : G.State) :
    ∏ v, R.net.station v x y (R.copy s) = ∏ v, G.station v x y s := by
  rw [Fintype.prod_sum_type]
  have hv (v : Y) : R.Valid v (R.copy s) := fun _ _ _ => rfl
  have he (v : G.V) : R.read v (R.copy s) = s := by funext e; simp [read, copy]
  simp [he, hv]

theorem eval_net : R.net.eval = G.eval := by
  funext x y
  symm
  unfold Bundled.eval
  calc
    _ = ∑ z ∈ univ.image R.copy, ∏ v, R.net.station v x y z := by
      rw [sum_image R.copy_injective.injOn]
      exact sum_congr rfl fun s _ => (R.copy_prod x y s).symm
    _ = ∑ z : R.Data, ∏ v, R.net.station v x y z := by
      apply sum_subset (subset_univ _)
      intro z _ hz
      have : ¬∀ v, R.Valid v z := fun h => hz (by
        obtain ⟨s, rfl⟩ := R.copy_of_valid h
        exact mem_image_of_mem _ (mem_univ _))
      obtain ⟨v, hv⟩ := not_forall.mp this
      exact prod_eq_zero (mem_univ (Sum.inr v : G.V ⊕ Y)) (ite_eq_right hv)
    _ = _ := by congr!

def hits (v : G.V ⊕ Y) := ∑ e, ∑ j : Fin (R.length e), if .inr (R.via e j) = v then G.width e else 0

omit [Field F] [Fintype Y] in
private theorem count_src (v : G.V ⊕ Y) :
    (∑ s, if R.src s = v then G.width s.1 else 0) =
      (∑ e, if .inl (G.src e) = v then G.width e else 0) + R.hits v := by
  unfold hits
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Fin.sum_univ_succ]
  simp only [src, Fin.cases_zero, Fin.cases_succ]
  congr!

omit [Field F] [Fintype Y] in
private theorem count_dst (v : G.V ⊕ Y) :
    (∑ s, if R.dst s = v then G.width s.1 else 0) =
      (∑ e, if .inl (G.dst e) = v then G.width e else 0) + R.hits v := by
  unfold hits
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Fin.sum_univ_castSucc, add_comm]
  simp only [dst, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem old_arity (v : G.V) : R.net.arity (.inl v) = G.arity v := by
  simp only [Bundled.arity, net]
  rw [count_src, count_dst]
  simp [hits, Fintype.card_subtype]

theorem relay_arity (v : Y) : R.net.arity (.inr v) = 2 * R.hits (.inr v) := by
  simp only [Bundled.arity, net]
  rw [count_src, count_dst]
  simp [two_mul]

theorem total_relay : ∑ v : Y, R.net.arity (.inr v) = 2 * ∑ e, R.length e * G.width e := by
  simp_rw [relay_arity]
  rw [← mul_sum]
  unfold hits
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  simp

end Routes
end Unification.OmegaNetworks.Sphere.Layout
end

/-!
# Ordinary values shared across cells

A key has a connected footprint in the seam graph. Link its storage
at each visited cell to the local readers and to the neighboring hubs.
The local factors enforce equality at each hub, even on cycles.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open scoped Classical
open Finset

variable {F T X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}

structure Sharing (C : V → Surface.Cell F (M * r) (M * t) T E X) (a b : Wire) (Y : Alphabet K) where
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (C v).ports → src j.1 = v ∨ dst j.1 = v
  seen : V → Finset K
  reads : Place C → Finset K
  within : ∀ i, reads i ⊆ seen i.1
  present : ∀ k, ∃ v, k ∈ seen v
  connected : ∀ k v w, k ∈ seen v → k ∈ seen w →
    Relation.EqvGen (fun p q => k ∈ seen p ∧ k ∈ seen q ∧ ∃ e, src e = p ∧ dst e = q) v w
  left : slots a → Place C
  right : slots b → Place C
  param : Val a → Val b → Y.State → X
  locality : ∀ i x y z x' y' z',
    (∀ j, left j = i → bits a x j = bits a x' j) →
    (∀ j, right j = i → bits b y j = bits b y' j) →
    (∀ k ∈ reads i, z k = z' k) →
    (item C i).table (param x y z) = (item C i).table (param x' y' z')

namespace Sharing
variable {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

abbrev Vertex (_ : Sharing C a b Y) := Place C ⊕ V ⊕ V
abbrev Stores (k : K) := {v // k ∈ S.seen v}
abbrev Links (k : K) := {e // k ∈ S.seen (S.src e) ∧ k ∈ S.seen (S.dst e)}
abbrev Readers (k : K) := {i // k ∈ S.reads i}
abbrev Line (k : K) := S.Stores k ⊕ S.Links k ⊕ S.Readers k
abbrev Edge := Σ k, S.Line k
abbrev State := ∀ e : S.Edge, Y.state e.1

instance : Fintype S.State :=
  @Pi.instFintype S.Edge (fun e => Y.state e.1) (Classical.typeDecidableEq _) _ (fun e => Y.fs e.1)

def start {k : K} : S.Line k → S.Stores k
  | .inl v => v
  | .inr (.inl e) => ⟨S.src e.val, e.property.1⟩
  | .inr (.inr i) => ⟨i.val.1, S.within i.val i.property⟩

def source (e : S.Edge) : S.Vertex := .inr (.inl (S.start e.2).val)

def target : S.Edge → S.Vertex
  | ⟨_, .inl v⟩ => .inr (.inr v.val)
  | ⟨_, .inr (.inl e)⟩ => .inr (.inl (S.dst e.val))
  | ⟨_, .inr (.inr i)⟩ => .inl i.val

def checks (p : S.Vertex) (z : S.State) : Prop :=
  ∀ k (v : S.Stores k), p = .inr (.inl v.val) → ∀ e : S.Line k,
    S.source ⟨k, e⟩ = p ∨ S.target ⟨k, e⟩ = p → z ⟨k, e⟩ = z ⟨k, .inl v⟩

abbrev base : Bundled F a b where
  V := S.Vertex
  E := S.Edge
  state e := Y.state e.1
  width e := Y.width e.1
  code e := Y.code e.1
  src := S.source
  dst := S.target
  left j := .inl (S.left j)
  right j := .inl (S.right j)
  station p _ _ z := if S.checks p z then 1 else 0
  locality p _ _ z _ _ z' _ _ hz := by
    have same : S.checks p z ↔ S.checks p z' := by
      unfold checks
      refine forall_congr' fun k => forall_congr' fun v => imp_congr_right fun hp =>
        forall_congr' fun e => imp_congr_right fun he => ?_
      rw [hz _ he, hz ⟨k, .inl v⟩ (.inl hp.symm)]
    simp only [same]

def store (k : K) : S.Stores k := ⟨(S.present k).choose, (S.present k).choose_spec⟩

def decode (z : S.State) : Y.State := fun k => z ⟨k, .inl (S.store k)⟩

def encode (x : Y.State) : S.State := fun e => x e.1

omit [Field F] [Fintype K] [Fintype V] [Fintype E] in
private theorem consistent (z : S.State) (ok : ∀ p, S.checks p z) :
    S.encode (S.decode z) = z := by
  have same (k : K) (p q : S.Stores k) : z ⟨k, .inl p⟩ = z ⟨k, .inl q⟩ := by
    let value (v : V) := if h : k ∈ S.seen v then z ⟨k, .inl ⟨v, h⟩⟩ else S.decode z k
    have link (v w : V) (h : Relation.EqvGen
        (fun i j => k ∈ S.seen i ∧ k ∈ S.seen j ∧ ∃ e, S.src e = i ∧ S.dst e = j) v w) :
        value v = value w := by
      induction h with
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i j => exact i.trans j
      | rel v w he =>
        obtain ⟨hv, hw, e, rfl, rfl⟩ := he
        let l : S.Line k := .inr (.inl ⟨e, hv, hw⟩)
        simp only [value, dite_eq_left hv, dite_eq_left hw]
        exact (ok _ k ⟨_, hv⟩ rfl l (.inl rfl)).symm.trans (ok _ k ⟨_, hw⟩ rfl l (.inr rfl))
    simpa only [value, dite_eq_left p.property, dite_eq_left q.property] using
      link _ _ (S.connected k _ _ p.property q.property)
  funext ⟨k, e⟩
  exact (same k (S.store k) (S.start e)).trans (ok _ k (S.start e) rfl e (.inl rfl)).symm

def localState (i : Place C) (z : S.State) : Y.State :=
  fun k => if h : k ∈ S.reads i then z ⟨k, .inr (.inr ⟨i, h⟩)⟩ else S.decode z k

private theorem valid (x : Val a) (y : Val b) (z : S.State)
    (hp : (∏ v, S.base.station v x y z) ≠ 0) : S.encode (S.decode z) = z := by
  apply S.consistent
  intro v
  by_contra h
  exact hp (prod_eq_zero (mem_univ v) (ite_eq_right h))

abbrev backdrop : Backdrop C a b where
  base := S.base
  owner := .inl
  param x y z := S.param x y (S.decode z)
  paramAt i x y z := S.param x y (S.localState i z)
  compatible x y z hp i := by
    refine S.locality i x y _ x y _ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro k hk
    rw [localState, dite_eq_left hk]
    exact (congrFun (S.valid x y z hp) ⟨k, .inr (.inr ⟨i, hk⟩)⟩).symm
  local_param i x y z x' y' z' hx hy hz := by
    apply S.locality _ _ _ _ _ _ _ (fun j hj => hx j (congrArg Sum.inl hj))
      (fun j hj => hy j (congrArg Sum.inl hj))
    intro k hk
    simp only [localState, dite_eq_left hk]
    exact hz _ (.inr rfl)
  src := S.src
  dst := S.dst
  meets := S.meets

/-- Each shared assignment contributes once. Inconsistent assignments
contribute zero. -/
theorem eval (x : Val a) (y : Val b) (f : X → F) :
    ∑ z : S.State, (∏ v, S.backdrop.base.station v x y z) * f (S.backdrop.param x y z) =
      ∑ a, f (S.param x y a) := by
  let g (z : S.State) := (∏ v, S.base.station v x y z) * f (S.param x y (S.decode z))
  have hinj : Function.Injective S.encode := Function.LeftInverse.injective (g := S.decode) (fun _ => rfl)
  have hgood (a : Y.State) : g (S.encode a) = f (S.param x y a) := by
    have h (v : S.Vertex) : S.checks v (S.encode a) := fun _ _ _ _ _ => rfl
    change (∏ v, if S.checks v (S.encode a) then (1 : F) else 0) * f (S.param x y a) = _
    simp [h]
  trans ∑ z ∈ univ.image S.encode, g z
  · symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have he : (∏ v, S.base.station v x y z) = 0 := by
      by_contra hp
      exact hz (mem_image.mpr ⟨S.decode z, mem_univ _, S.valid x y z hp⟩)
    exact mul_eq_zero_of_left he _
  · rw [sum_image hinj.injOn]
    exact sum_congr rfl (fun z _ => hgood z)

end Sharing
end Unification.OmegaNetworks.Sphere.Layout
end

/-!
# Routing on the common host

Independent blocks have distinct physical vertices but use the same
host slots. Every subbundle follows a source branch, crosses to the
peer's leaf, and follows the target branch backwards.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Classical

variable {F V I : Type} {a b : Wire} {d : ℕ} {G : Bundled F a b}

private theorem Routes.connect {Y : Type} (R : Routes G Y) (rel : G.V ⊕ Y → G.V ⊕ Y → Prop)
    (pos : ∀ e, 0 < R.length e)
    (first : ∀ e j, j.val = 0 → rel (.inl (G.src e)) (.inr (R.via e j)))
    (last : ∀ e j, j.val + 1 = R.length e → rel (.inr (R.via e j)) (.inl (G.dst e)))
    (mid : ∀ e j k, j.val + 1 = k.val → rel (.inr (R.via e j)) (.inr (R.via e k))) :
    ∀ h, rel (R.src h) (R.dst h) := by
  rintro ⟨e, i⟩
  have h := pos e
  have hs (j : Fin (R.length e + 1)) :
      (j.val = 0 ∧ R.src ⟨e, j⟩ = .inl (G.src e)) ∨
      ∃ k, k.val + 1 = j.val ∧ R.src ⟨e, j⟩ = .inr (R.via e k) := by
    induction j using Fin.cases with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ k => exact .inr ⟨k, rfl, rfl⟩
  have ht (j : Fin (R.length e + 1)) :
      (j.val = R.length e ∧ R.dst ⟨e, j⟩ = .inl (G.dst e)) ∨
      ∃ k, k.val = j.val ∧ R.dst ⟨e, j⟩ = .inr (R.via e k) := by
    induction j using Fin.lastCases with
    | last => exact .inl ⟨rfl, by simp [dst]⟩
    | cast k => exact .inr ⟨k, rfl, by simp [dst]⟩
  rcases hs i with ⟨hs, es⟩ | ⟨j, hs, es⟩ <;> rcases ht i with ⟨ht, et⟩ | ⟨k, ht, et⟩
  · omega
  · rw [es, et]; exact first e k (by omega)
  · rw [es, et]; exact last e j (by omega)
  · rw [es, et]; exact mid e j k (by omega)

/-- One station per host slot per independent block. -/
structure Fanout (G : Bundled F a b) (T : Trie V d) (I : Type) where
  site : G.V → V × I
  one : Function.Injective site
  near : ∀ e, (site (G.dst e)).1 ∈ T.near (site (G.src e)).1
  group : ∀ e, (site (G.src e)).2 = (site (G.dst e)).2

namespace Fanout
variable {T : Trie V d} (H : Fanout G T I)

def place : Node G.V d → Node V d × I
  | .inl v => (.inl (H.site v).1, (H.site v).2)
  | .inr u => (.inr ((H.site u.1).1, u.2), (H.site u.1).2)

theorem injective : Function.Injective H.place := by
  rintro (v|⟨v, i⟩) (w|⟨w, j⟩) h
  all_goals simp only [place, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    false_and] at h
  · rw [H.one (Prod.ext h.1 h.2)]
  · rw [H.one (Prod.ext h.1.1 h.2), h.1.2]

def side (v w : G.V) (i : Fin (d + 1)) : Relay G.V d :=
  (v, i, T.address (H.site v).1 (H.site w).1 i)

abbrev route : Routes G (Relay G.V d) where
  length _ := (d + 1) + (d + 1)
  via e := Fin.append (H.side (G.src e) (G.dst e))
    (fun j => H.side (G.dst e) (G.src e) j.rev)

def linked (x y : Node G.V d) : Prop :=
  (H.place x).2 = (H.place y).2 ∧ (H.place y).1 ∈ T.adj (H.place x).1

private theorem reverse {x y} (h : H.linked x y) : H.linked y x :=
  ⟨h.1.symm, T.adj_symm h.2⟩

private theorem arm (v w : G.V) : H.linked (.inl v) (.inr (H.side v w 0)) :=
  ⟨rfl, T.root _ _⟩

private theorem next (v w : G.V) (j k : Fin (d + 1)) (hj : j.val + 1 = k.val) :
    H.linked (.inr (H.side v w j)) (.inr (H.side v w k)) := by
  let s : Fin d := ⟨j.val, by have := k.isLt; omega⟩
  have h₁ : j = s.castSucc := Fin.ext rfl
  have h₂ : k = s.succ := Fin.ext hj.symm
  rw [h₁, h₂]
  exact ⟨rfl, T.edge _ _ _⟩

private theorem bridge (e : G.E) :
    H.linked (.inr (H.side (G.src e) (G.dst e) (Fin.last d)))
      (.inr (H.side (G.dst e) (G.src e) (Fin.last d))) :=
  ⟨H.group e, T.join (H.near e)⟩

theorem edges (i : H.route.Hop) : H.linked (H.route.src i) (H.route.dst i) := by
  apply Routes.connect H.route H.linked (fun _ => by change 0 < (d + 1) + (d + 1); omega)
  · intro e j hj
    have he : j = Fin.castAdd (d + 1) (0 : Fin (d + 1)) := Fin.ext hj
    simp only [he, Fin.append_left]
    exact H.arm _ _
  · intro e j hj
    have he : j = Fin.natAdd (d + 1) (Fin.last d) := Fin.ext (by
      change j.val + 1 = (d + 1) + (d + 1) at hj
      change j.val = d + 1 + d
      omega)
    simp only [he, Fin.append_right, Fin.rev_last]
    exact H.reverse (H.arm _ _)
  · intro e j k hjk
    change Fin ((d + 1) + (d + 1)) at j k
    induction j using Fin.addCases <;> induction k using Fin.addCases
    all_goals simp only [Fin.append_left, Fin.append_right]
    · exact H.next _ _ _ _ hjk
    · rename_i j k
      change j.val + 1 = d + 1 + k.val at hjk
      have hj : j = Fin.last d := Fin.ext (by have := j.isLt; simp; omega)
      have hk : k = 0 := Fin.ext (by change k.val = 0; have := j.isLt; omega)
      rw [hj, hk, Fin.rev_zero]
      exact H.bridge e
    · rename_i j k
      change d + 1 + j.val + 1 = k.val at hjk
      have := k.isLt
      omega
    · rename_i j k
      apply H.reverse
      apply H.next
      change d + 1 + j.val + 1 = d + 1 + k.val at hjk
      change (d + 1 - (k.val + 1)) + 1 = d + 1 - (j.val + 1)
      have := k.isLt
      omega

end Fanout
end Unification.OmegaNetworks.Sphere.Layout
end

/-! # Arity charges for tree routing -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Finset Classical

variable {F V I : Type} {a b : Wire} {d : ℕ} (G : Bundled F a b)

/-- The total width from one station to another, in both orientations. -/
def Bundled.ties (u v : G.V) :=
  (∑ e, if G.src e = u ∧ G.dst e = v then G.width e else 0) +
    (∑ e, if G.dst e = u ∧ G.src e = v then G.width e else 0)

theorem Bundled.ties_le (u v : G.V) : G.ties u v ≤ G.arity v := by
  unfold ties arity
  rw [add_comm (∑ e, if G.src e = u ∧ G.dst e = v then G.width e else 0)]
  apply Nat.add_le_add
  · apply le_trans _ (Nat.le_add_left _ _)
    exact sum_le_sum (fun e _ => by split_ifs <;> simp_all)
  · exact sum_le_sum (fun e _ => by split_ifs <;> simp_all)

namespace Fanout
variable {G} {T : Trie V d} (H : Fanout G T I)

private theorem side_count (u v : G.V) (s : Relay G.V d) (w : ℕ) :
    (∑ j, if H.side u v j = s then w else 0) =
      if H.side u v s.2.1 = s then w else 0 := by
  apply Fintype.sum_eq_single s.2.1
  intro j hj
  exact ite_eq_right (fun h => hj (congrArg (fun x => x.2.1) h))

private theorem hits (s : Relay G.V d) :
    H.route.hits (.inr s) =
      (∑ e, if H.side (G.src e) (G.dst e) s.2.1 = s then G.width e else 0) +
      (∑ e, if H.side (G.dst e) (G.src e) s.2.1 = s then G.width e else 0) := by
  unfold Routes.hits
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Sum.inr.injEq]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hr := Equiv.sum_comp Fin.revPerm
    (fun j => if H.side (G.dst e) (G.src e) j = s then G.width e else 0)
  simp only [Fin.revPerm_apply] at hr
  rw [hr, side_count, side_count]

theorem total [Field F] : ∑ s, H.route.net.arity (.inr s) = 4 * (d + 1)*∑ e, G.width e := by
  rw [Routes.total_relay]
  change 2 * (∑ e, ((d + 1) + (d + 1)) * G.width e) = _
  rw [← mul_sum]
  ring

private theorem sides_le (s : Relay G.V d) (L R : G.E → G.V) (p : G.E → Prop)
    [DecidablePred p] (h : ∀ e, H.side (L e) (R e) s.2.1 = s → p e) :
    (∑ e, if H.side (L e) (R e) s.2.1 = s then G.width e else 0) ≤
      ∑ e, if p e then G.width e else 0 := by
  apply sum_le_sum
  intro e _
  by_cases he : H.side (L e) (R e) s.2.1 = s
  · rw [ite_eq_left he, ite_eq_left (h e he)]
  · rw [ite_eq_right he]; exact Nat.zero_le _

theorem relay_le [Field F] (s : Relay G.V d) :
    H.route.net.arity (.inr s) ≤ 2 * G.arity s.1 := by
  rw [Routes.relay_arity, hits, Bundled.arity]
  have bound (L R : G.E → G.V) := H.sides_le s L R (fun e => L e = s.1)
    (fun _ he => congrArg Prod.fst he)
  have h := bound G.src G.dst
  have i := bound G.dst G.src
  omega

/-- On a frozen branch the address identifies one opposite station. -/
theorem frozen_relay [Field F] (s : Relay G.V d) (hf : T.frozen (H.site s.1).1) :
    ∃ v, H.route.net.arity (.inr s) ≤ 2 * G.ties s.1 v := by
  let p := (T.peer (H.site s.1).1 s.2.2, (H.site s.1).2)
  let v := if h : ∃ v, H.site v = p then h.choose else s.1
  have unique (u w : G.V) (h : H.side u w s.2.1 = s)
      (hn : (H.site w).1 ∈ T.near (H.site u).1) (hg : (H.site u).2 = (H.site w).2) :
      u = s.1 ∧ w = v := by
    have hu : u = s.1 := congrArg Prod.fst h
    subst u
    have he := congrArg (fun x => x.2.2) h
    simp only [side, Trie.address, ite_eq_left hf] at he
    have hw : H.site w = p := Prod.ext (by unfold p; rw [← he, T.peer_code hn]) hg.symm
    have hx : ∃ v, H.site v = p := ⟨w, hw⟩
    exact ⟨rfl, by unfold v; rw [dite_eq_left hx]; exact H.one (hw.trans hx.choose_spec.symm)⟩
  refine ⟨v, ?_⟩
  rw [Routes.relay_arity, hits, Bundled.ties]
  have hl := H.sides_le s G.src G.dst (fun e => G.src e = s.1 ∧ G.dst e = v)
    (fun e he => unique _ _ he (H.near e) (H.group e))
  have hr := H.sides_le s G.dst G.src (fun e => G.dst e = s.1 ∧ G.src e = v)
    (fun e he => unique _ _ he (T.symm _ _ (H.near e)) (H.group e).symm)
  omega

end Fanout
end Unification.OmegaNetworks.Sphere.Layout
