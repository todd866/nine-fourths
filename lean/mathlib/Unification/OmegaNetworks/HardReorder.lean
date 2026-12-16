-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardDepth
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! # Initial energy estimates at the chosen public and private scales -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.SphereScale.Scales
open Routing.Private

variable {g ℓ D T m b d : ℕ} (s : Scales g ℓ D T m b d)
private theorem constants (c : ℕ) :
    200 + 1600 * (c + 1) ≤ 2000 * (c + 1) ∧ 2000 * (c + 1) + 16 ≤ 10000000 * (c + 1) := by
  constructor <;> omega

include s

private theorem block_le : b ≤ m * size ℓ D := by
  rw [s.block]
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right s.qpos (by decide))

theorem reserve_bound :
    Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) ≤
      2000 * (energyConstant + 1) * D * m * energy ℓ D (d * b) := by
  let R := d * b
  let A := size ℓ D
  let H := R * A ^ 2
  have h₁ : m * R ≤ m * R * A := Nat.le_mul_of_pos_right _ s.apos
  have h₂ : d * (energyConstant * b ^ 2) ≤ energyConstant * m * R * A := calc
    _ = (energyConstant * R) * b := by unfold R; ring
    _ ≤ (energyConstant * R) * (m * A) := Nat.mul_le_mul_left _ s.block_le
    _ = _ := by ring
  unfold Input.reserve probes
  change 2 * m * H * (100 * D) + 1600 * D * A * (m * R + d * (energyConstant * b ^ 2)) ≤ _
  calc
    _ ≤ 2 * m * H * (100 * D) + 1600 * D * A * (m * R * A + energyConstant * m * R * A) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)) _
    _ = (200 + 1600 * (energyConstant + 1)) * (D * m * H) := by unfold H; ring
    _ ≤ (2000 * (energyConstant + 1)) * (D * m * H) := Nat.mul_le_mul_right (D * m * H)
      (constants energyConstant).1
    _ = _ := by change _ = 2000 * (energyConstant + 1) * D * m * H; ring

private theorem square_upper :
    (T : ℝ) ^ 2 ≤ 4 * (d * b : ℕ) * energy ℓ D (d * b) := by
  have ht : T ^ 2 ≤ 4 * (d * b) * energy ℓ D (d * b) := calc
    _ ≤ (2 * (d * b * size ℓ D)) ^ 2 := Nat.pow_le_pow_left s.upper _
    _ = _ := by unfold energy; ring
  exact_mod_cast ht

theorem initial_bound :
    (1 + 4 * g : ℕ) * Input.initialEnergy D T b d (probes ℓ D) m (energy ℓ D (d * b)) ≤
      (budget g * D ^ 2 * m * energy ℓ D (d * b) : ℕ) := by
  let H := energy ℓ D (d * b)
  have ht : 8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ) ≤ (1280000 * D ^ 2 * H : ℕ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr s.Rpos)).mpr
    calc
      _ = (320000 * (D : ℝ) ^ 2) * T ^ 2 := by ring
      _ ≤ (320000 * (D : ℝ) ^ 2) * (4 * (d * b : ℕ) * H) :=
        mul_le_mul_of_nonneg_left s.square_upper (by positivity)
      _ = _ := by push_cast; ring
  let A := 2000 * (energyConstant + 1)
  have r : Input.reserve D b d (probes ℓ D) m H ≤ A * D ^ 2 * m * H :=
    s.reserve_bound.trans (by gcongr; exact Nat.le_self_pow (by decide) _)
  have hx : Input.initialEnergy D T b d (probes ℓ D) m H ≤
      (A * D ^ 2 * m * H + m * (1280000 * D ^ 2 * H) : ℕ) := by
    rw [Input.initialEnergy, Nat.cast_add, Nat.cast_mul m]
    exact add_le_add (Nat.cast_le.mpr r) (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
  rw [← Nat.cast_mul, Nat.cast_le]
  change _ ≤ budget g * D ^ 2 * m * H
  calc
    _ = (A + 1280000) * ((1 + 4 * g) * D ^ 2 * m * H) := by ring
    _ ≤ (10000000 * (energyConstant + 1)) * ((1 + 4 * g) * D ^ 2 * m * H) :=
      Nat.mul_le_mul_right _ (by unfold A; omega)
    _ = _ := by unfold budget; ring

theorem global_bound (N : ℕ) (W : ℝ) (hN : (N : ℝ) * D * T ≤ W) :
    (1 + 4 * g : ℕ) * (N * (Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) : ℝ) +
      m * (8 * W * T / (d * b : ℕ))) ≤ budget g * (m : ℝ) * size ℓ D * W := by
  have hw : 0 ≤ W := le_trans (by positivity) hN
  let A := size ℓ D
  let Q := 2000 * (energyConstant + 1)
  have hr : Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) ≤ Q * D * m * (T * A) :=
    s.reserve_bound.trans (Nat.mul_le_mul_left _ s.smallH)
  have hx : N * (Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) : ℝ) ≤ (Q : ℝ) * m * A * W := calc
    _ ≤ (N : ℝ) * (Q * D * m * (T * A) : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (Nat.cast_nonneg _)
    _ = (Q : ℝ) * m * A * (N * D * T) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  have ht : 8 * W * T / (d * b : ℕ) ≤ 16 * W * A := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr s.Rpos)).mpr
    calc
      _ ≤ 8 * W * (2 * (d * b * A) : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.upper) (by positivity)
      _ = _ := by push_cast; ring
  apply (mul_le_mul_of_nonneg_left (add_le_add hx (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)))
    (Nat.cast_nonneg _)).trans
  have h : (1 + 4 * g) * (Q + 16) ≤ budget g := by
    rw [budget, mul_comm 10000000, mul_assoc]
    exact Nat.mul_le_mul_left (1 + 4 * g) (constants energyConstant).2
  calc
    _ = ((1 + 4 * g) * (Q + 16) : ℕ) * ((m : ℝ) * A * W) := by push_cast; ring
    _ ≤ (budget g : ℝ) * ((m : ℝ) * A * W) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
    _ = _ := by unfold A; ring

end Unification.OmegaNetworks.Rounds.SphereScale.Scales
end

section
/-! # Polynomial bounds for cell slots and ordinary key counts -/

namespace Unification.OmegaNetworks.Rounds.SphereScale

open Sphere.Layout.Sharing
variable {g ℓ D T m b d : ℕ} (s : Scales g ℓ D T m b d)
include s

theorem Scales.budget_le : budget g ≤ D := by have := s.large; omega

theorem Scales.hits_le : budget g * D ^ 2 ≤ D ^ 3 := calc
  _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ s.budget_le
  _ = _ := by ring

theorem Scales.room_le : room ℓ D g ≤ D ^ allocation g ℓ := by
  let a := size ℓ D
  have ha : 1 ≤ a := s.apos
  have hD := s.bound
  have hl : 100 * D + 2 * g + 1 ≤ 200 * D := by have := s.degree; omega
  have hD' : 1800 * D ≤ D ^ 2 := by nlinarith
  calc
    _ = (100 * D + 2 * g + 1) + 1600 * D * a + budget g * D ^ 2 := by unfold room slots probes a; ring
    _ ≤ 200 * D * a + 1600 * D * a + D ^ 3 * a := Nat.add_le_add
      (Nat.add_le_add_right (hl.trans (Nat.le_mul_of_pos_right _ ha)) _)
      (s.hits_le.trans (Nat.le_mul_of_pos_right _ ha))
    _ = (1800 * D + D ^ 3) * a := by ring
    _ ≤ D ^ 4 * a := by
      apply Nat.mul_le_mul_right
      have h₂ := hD'.trans (Nat.pow_le_pow_right s.Dpos (by decide : 2 ≤ 3))
      have h₃ := Nat.mul_le_mul_right (D ^ 3) (by omega : 2 ≤ D)
      rw [show D * D ^ 3 = D ^ 4 by ring] at h₃
      omega
    _ = D ^ (4 + (ℓ + 32) * 8) := by unfold a size q; rw [pow_add D 4, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right s.Dpos (by unfold allocation; omega)

theorem Scales.chunks_le : chunks ℓ D ≤ D ^ allocation g ℓ := by
  unfold chunks q
  rw [← pow_mul]
  exact Nat.pow_le_pow_right s.Dpos (by unfold allocation; omega)

theorem Scales.footprint_le :
    budget g * D ^ 2 * Sphere.Surface.Stage.loadLimit (D ^ 5) (budget g * D ^ 2) + 1 ≤ D ^ 14 := by
  have hd := s.bound
  have h₁ := Nat.le_self_pow (by decide : 5 ≠ 0) D
  have h₂ := Nat.le_self_pow (by decide : 3 ≠ 0) D
  have h₃ := Nat.le_self_pow (by decide : 8 ≠ 0) D
  have hp := s.hits_le
  unfold Sphere.Surface.Stage.loadLimit
  calc
    _ ≤ D ^ 3 * ((2 * D ^ 5) * (2 * D ^ 3) + 1) + 1 := by gcongr <;> omega
    _ = 4 * D ^ 11 + D ^ 3 + 1 := by ring
    _ ≤ 6 * D ^ 11 := by have := Nat.pow_le_pow_right s.Dpos (by decide : 3 ≤ 11); omega
    _ ≤ D ^ 3 * D ^ 11 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Unification.OmegaNetworks.Rounds.SphereScale
end

/-! # Energy, space, and visitation bounds throughout a motion -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private
open SphereScale (Scales size budget probes room depth)
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g ℓ m U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m (probes ℓ D) ε)
  (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "H" => SphereScale.energy ℓ D (d * b)
local notation "N" => depth ℓ D g m (d * b)

variable (sc : Scales g ℓ D T m b d)
  {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam (P.Parameters p)}
  (reach : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) U z)

include sc

private theorem initial_local (c : P.Occupied) :
    let a := (P.plant p s).ledger m H
    (1 + 2 * (2 * g)) * (a.mobile c + a.collected c + ∑ e ∈ (P.plant p s).edges c, a.seam e) ≤ N := by
  rw [show 2 * (2 * g) = 4 * g by omega]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (P.plant_local_energy p s sc.Rpos H c)
    (Nat.cast_nonneg _)).trans sc.initial_bound

private theorem initial_seam_bound (c : P.Occupied) :
    (∑ e ∈ (P.plant p s).edges c, ((P.plant p s).ledger m H).seam e) ≤ N :=
  (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
    (P.initial_local p s sc c))

include reach

theorem moved_room : z.Room (room ℓ D g) N := by
  refine P.plant_room p s sc.Rpos sc.pos sc.Hpos _ _ ?_ sc.initial_bound reach
  let e := initialEnergy D T b d (probes ℓ D) m H
  have h₀ : 0 ≤ e := by unfold e initialEnergy; positivity
  have he : e ≤ (N : ℝ) := (le_mul_of_one_le_left h₀ (by norm_cast; omega)).trans sc.initial_bound
  have h₁ : 2 * m * H * (100 * D + probes ℓ D + 1 + 2 * g) + N ≤ 2 * m * H * room ℓ D g := by
    conv_rhs => rw [room, SphereScale.slots, mul_add]
    rw [show 100 * D + 2 * g + probes ℓ D + 1 = 100 * D + probes ℓ D + 1 + 2 * g by omega]
    apply Nat.add_le_add_left
    change budget g * D ^ 2 * m * H ≤ _
    rw [show 2 * m * H * (budget g * D ^ 2) = 2 * (budget g * D ^ 2 * m * H) by ring]
    omega
  exact (add_le_add_right he _).trans (by exact_mod_cast h₁)

theorem moved_visits (c : P.Occupied) : z.visits c ≤ budget g * D ^ 2 := by
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).2.2.1 c
  have hb := ht.trans (P.initial_seam_bound p s sc c)
  have hv : 2 * m * H * z.visits c ≤ N := by
    unfold Stage.visits
    rw [reach.edges_eq]
    exact hb
  have pos : 0 < m * H := Nat.mul_pos sc.pos sc.Hpos
  apply Nat.le_of_mul_le_mul_left _ pos
  exact ((Nat.mul_le_mul_right _ (show m * H ≤ 2 * m * H by rw [mul_assoc]; omega)).trans hv).trans_eq
    (by unfold depth; ring)

theorem moved_seam (e : P.grid.Seam) : z.scene.level e ≤ budget g * D ^ 2 * H := by
  let c := e.val.1
  have he : e ∈ (P.plant p s).edges c := by
    rw [P.plant_edges]
    simp [Grid.ports, c]
  have hi : ((P.plant p s).ledger m H).seam e ≤ N :=
    (single_le_sum (fun _ _ => Nat.zero_le _) he).trans (P.initial_seam_bound p s sc c)
  have ht := reach.budget.edge e
  change m * z.scene.level e + _ ≤ ((P.plant p s).ledger m H).seam e + 2 * m * H * 0 at ht
  rw [mul_zero, add_zero] at ht
  apply Nat.le_of_mul_le_mul_left _ sc.pos
  exact ((Nat.le_add_right _ _).trans (ht.trans hi)).trans_eq (by unfold depth; ring)

omit reach sc in
private theorem item_sum (v : P.Occupied) :
    (∑ i : Fin (z.scene.cell v).stations.length, energyOf m (Layout.item z.scene.cell ⟨v, i⟩)) ≤
      (z.ledger m H).mobile v + (z.ledger m H).collected v := by
  refine le_trans ?_ (z.energy_le m H v)
  dsimp only [Layout.item, energyOf]
  rw [sum_add_distrib, ← mul_sum]
  have he (f : z.St → ℕ) : ∑ i, f ((z.scene.cell v).stations.get i) =
      ((z.scene.cell v).stations.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ (z.scene.cell v).stations.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he Station.a, he Station.b]
  exact le_rfl

theorem moved_energy (i : Layout.Place z.scene.cell) :
    energyOf m (Layout.item z.scene.cell i) ≤ N := by
  rcases i with ⟨v, i⟩
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).2.1 v
  exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    ((P.item_sum p (z := z) v).trans (ht.trans (P.initial_local p s sc v)))

theorem moved_total (frozen : Layout.Place z.scene.cell → Prop) :
    (∑ i : {i // frozen i}, (energyOf m (Layout.item z.scene.cell i.val) : ℝ)) ≤
      budget g * (m : ℝ) * size ℓ D * W := by
  let f (i : Layout.Place z.scene.cell) := energyOf m (Layout.item z.scene.cell i)
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).1
  have hs : (∑ i : {i // frozen i}, f i.val) ≤ ∑ i, f i := by
    rw [← sum_subtype (univ.filter frozen) (fun _ => mem_filter_univ _) f]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sigma] at hs
  have h₁ := (hs.trans (sum_le_sum fun c _ => P.item_sum p (z := z) c)).trans ht
  have hc : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    rw [show Fintype.card P.Occupied = (univ.image P.place).card from Fintype.card_coe _]
    exact P.occupied
  rw [← Nat.cast_sum]
  apply ((Nat.cast_le (α := ℝ)).mpr h₁).trans
  rw [Nat.cast_mul, show 2 * (2 * g) = 4 * g by omega]
  exact (mul_le_mul_of_nonneg_left (P.plant_global_energy p s sc.Rpos H) (Nat.cast_nonneg _)).trans
    (sc.global_bound _ _ hc)

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Expansion of one terminal surface into padded bit diagrams -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)

abbrev Tools (K : Type) [Field K] [Algebra K F] (ℓ m : ℕ) :=
  P.Kits K m (SphereScale.probes ℓ D) (SphereScale.rate ℓ D)

abbrev Configuration (p : P.Tools K ℓ m) :=
  Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)

def termsBound (ℓ m : ℕ) :=
  (SphereScale.depth ℓ D g m (d * b) + 1) ^
    (SphereScale.chunks ℓ D * (Fintype.card P.grid.Seam + 2 * SphereScale.room ℓ D g *
      Fintype.card P.Occupied))

def Emitted (p : P.Tools K ℓ m) (z : P.Configuration p) (u C a : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ P.termsBound ℓ m ∧
    (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = ∑ j, z.value m ((x, y), j)) ∧
    ∀ i, Concentrated P (Q i) C a ℓ

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Exterior bits stay at named collectors

The place of each immobile station is unique, including its index
within the cell. Charging exterior bits to the original station then
preserves the initial maximum and square bounds.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface Finset Routing.Private
open Sphere.Layout (Place item)
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

include hz in
private theorem name_unique {v : P.diagram.V} (i j : Place z.scene.cell)
    (hi : (item z.scene.cell i).label.name = some v)
    (hj : (item z.scene.cell j).label.name = some v) : i = j := by
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  have hab : a = b := (P.reached_name p s hz (List.get_mem _ i) hi).2.symm.trans
    (P.reached_name p s hz (List.get_mem _ j) hj).2
  subst b
  have hn := (hz.names (P.plant_controls p s) a).nodup_iff.mpr (P.plant_nodup p s a)
  have hp := List.pairwise_iff_get.mp (List.pairwise_filterMap.mp hn)
  rcases lt_trichotomy i j with he | rfl | he
  · exact (hp i j he _ hi _ hj rfl).elim
  · rfl
  · exact (hp j i he _ hj _ hi rfl).elim

include hz in
private theorem exists_named (q : slots x ⊕ slots y) :
    ∃ i : Place z.scene.cell, (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q) := by
  obtain ⟨⟨c, a⟩, ⟨hm, he⟩, _⟩ := P.reached_unique p s hz _ (P.ext q)
  change a ∈ (z.scene.cell c).stations at hm
  obtain ⟨j, rfl⟩ := List.get_of_mem hm
  exact ⟨⟨c, j⟩, he⟩

def draw (q : slots x ⊕ slots y) : Place z.scene.cell := (P.exists_named p s hz q).choose

theorem draw_name (q : slots x ⊕ slots y) :
    (item z.scene.cell (P.draw p s hz q)).label.name = some (Packing.portEnd P.diagram q) :=
  (P.exists_named p s hz q).choose_spec

theorem draw_eq (q : slots x ⊕ slots y) (i : Place z.scene.cell)
    (hi : (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q)) :
    P.draw p s hz q = i :=
  P.name_unique p s hz _ _ (P.draw_name p s hz q) hi

theorem draw_collector (q : slots x ⊕ slots y) :
    (item z.scene.cell (P.draw p s hz q)).label.role = .collector :=
  (hz.controls (P.plant_controls p s) _ _ (List.get_mem ..)).named
    (fun h => by have := (P.draw_name p s hz q).symm.trans h; cases this)

def drawLoad (i : Place z.scene.cell) :=
  Fintype.card {j // P.draw p s hz (.inl j) = i} + Fintype.card {j // P.draw p s hz (.inr j) = i}

private theorem draw_load (i : Place z.scene.cell) : (P.drawLoad p s hz i : ℝ) ≤
    ((item z.scene.cell i).label.name.elim 0 P.diagram.arity : ℕ) := by
  have he q : P.draw p s hz q = i ↔ (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q) :=
    ⟨fun h => h ▸ P.draw_name p s hz q, P.draw_eq p s hz q i⟩
  cases hn : (item z.scene.cell i).label.name with
  | none => simp [drawLoad, he, hn]
  | some v =>
    have ho : P.drawLoad p s hz i = Packing.exterior P.diagram id v := by
      simp only [drawLoad, Packing.exterior, Fintype.card_subtype, he, hn, Option.some.injEq,
        Packing.portEnd, Sum.elim_inl, Sum.elim_inr, id_eq, eq_comm (a := v)]
    have hw := Packing.site_arity P.diagram id v
    simp only [Packing.push, id_eq, sum_ite_eq', mem_univ, ite_true] at hw
    simpa [ho] using (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq hw.symm

theorem draw_max (i : Place z.scene.cell) : (P.drawLoad p s hz i : ℝ) ≤ 100 * D * T := by
  refine (P.draw_load p s hz i).trans ?_
  cases hn : (item z.scene.cell i).label.name with
  | none => simp; positivity
  | some v =>
    refine le_trans ?_ (P.mass (P.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if P.place w = P.place v then (P.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)

theorem draw_squares :
    (∑ i : Place z.scene.cell, (P.drawLoad p s hz i : ℝ) ^ 2) ≤ W * T := by
  calc
    _ ≤ ∑ i : Place z.scene.cell, ∑ v,
        if (item z.scene.cell i).label.name = some v then (P.diagram.arity v : ℝ) ^ 2 else 0 := by
      refine sum_le_sum fun i _ => ?_
      have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (P.draw_load p s hz i) 2
      cases hn : (item z.scene.cell i).label.name <;> simpa [hn] using hd
    _ ≤ ∑ v, (P.diagram.arity v : ℝ) ^ 2 := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      by_cases he : ∃ i, (item z.scene.cell i).label.name = some v
      · obtain ⟨i, hi⟩ := he
        have hq j : (item z.scene.cell j).label.name = some v ↔ j = i :=
          ⟨fun hj => P.name_unique p s hz j i hj hi, fun h => h ▸ hi⟩
        simp only [hq, sum_ite_eq', mem_univ, ite_true, le_refl]
      · push Not at he
        simp [he]
    _ ≤ _ := P.squares

theorem draw_fixed_squares :
    (∑ i : {i : Place z.scene.cell // (item z.scene.cell i).label.role = .collector},
      (P.drawLoad p s hz i.val : ℝ) ^ 2) ≤ W * T := by
  refine le_trans ?_ (P.draw_squares p s hz)
  rw [← sum_subtype (univ.filter fun i => (item z.scene.cell i).label.role = .collector)
    (by simp) (fun i => (P.drawLoad p s hz i : ℝ) ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Unchunked motion bounds for a terminal stage -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Sphere Finset Surface
open Sphere.Layout (Place item Alphabet)
open SphereScale (budget room depth size probes q)
open scoped Classical

variable {F T X : Type} [Field F] {x y : Wire} {h D u b d g r t : ℕ} {W : ℝ}
  (P : Input F x y h D u (d * b) g W) {Y : Alphabet P.Occupied}
  {z : Stage F r t T P.Occupied P.grid.Seam X} (A : Layout.Key.Source Y x y z)

def fixed (i : Place z.scene.cell) := (item z.scene.cell i).label.role = .collector

def exterior (i : Place z.scene.cell) :=
  Fintype.card {j // A.left j = i} + Fintype.card {j // A.right j = i}

/-- Numerical inputs before reindexing public and private species by
chunks. All dimensions are energies or counts on the original cells. -/
structure FinalBounds (ℓ m : ℕ) : Prop where
  near : ∀ e, let v := (A.src e).val; let w := (A.dst e).val
    w.2 = v.2 ∧ (w.1 = v.1 ∨ w.1 ∈ P.adj v.1)
  left : ∀ i, P.fixed (A.left i)
  right : ∀ i, P.fixed (A.right i)
  positions : ∀ v, (z.scene.cell v).stations.length ≤ room ℓ D g
  seams : ∀ v, Packing.degree (fun e => (A.src e, A.dst e)) v ≤ budget g
  seamEnergy : ∀ i, z.scene.level i ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (d * b)
  energy : ∀ i, energyOf m (item z.scene.cell i) ≤ depth ℓ D g m (d * b)
  collected : (∑ i : {i : Place z.scene.cell // P.fixed i}, (energyOf m (item z.scene.cell i.val) : ℝ)) ≤
    budget g * (m : ℝ) * size ℓ D * W
  collectors : (Fintype.card {i : Place z.scene.cell // P.fixed i} : ℝ) * D * u ≤ budget g * W
  extMax : ∀ i, P.fixed i → P.exterior A i ≤ budget g * D * u
  extSquare : (∑ i : {i : Place z.scene.cell // P.fixed i}, (P.exterior A i.val : ℝ) ^ 2) ≤
    budget g * W * u
  light : ∀ v, Fintype.card {i : Fin (z.scene.cell v).stations.length //
    thinStation (item z.scene.cell ⟨v, i⟩)} ≤ probes ℓ D
  heavy : ∀ v, Fintype.card {i : Fin (z.scene.cell v).stations.length //
    ¬thinStation (item z.scene.cell ⟨v, i⟩)} ≤ D ^ 5
  aux : ∀ i, thinStation (item z.scene.cell i) →
    (item z.scene.cell i).a ≤ d * b ∧ (item z.scene.cell i).b ≤ d * (Routing.Private.energyConstant * b ^ 2)
  residue : ∀ i, ¬thinStation (item z.scene.cell i) → ¬P.fixed i → (item z.scene.cell i).a = 0
  keys : ∀ v, (z.footprint v).card ≤ D ^ 14
  hidden : ∀ j ∈ z.hidden, j ≤ depth ℓ D g m (d * b)
  selector : ∀ i, (Y.width i : ℝ) ≤ d * b / (q ℓ D : ℝ)

def terminalExponent (g ℓ : ℕ) :=
  Layout.Fanout.exponent (Layout.Sharing.radius (Layout.Sharing.allocation g ℓ)) ℓ

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Numerical bounds after the movers have stopped -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Surface
open SphereScale (q budget room depth probes)
open scoped Classical
variable {F K : Type} {x y : Wire} {h D T b d g m ℓ : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W)

private theorem seam_degree (hr : 0 < d * b) (v : P.Occupied) :
    Packing.degree (fun e : P.grid.Seam => e.val) v ≤ budget g := by
  have side (f : P.grid.Seam → P.Occupied)
      (hf : ∀ e, f e = e.val.1 ∨ f e = e.val.2) : Fintype.card {e // f e = v} ≤ 2 * g := by
    refine le_trans ?_ (P.ports_bound hr v)
    rw [Fintype.card_subtype]
    apply card_le_card
    intro e he
    have hv := (mem_filter.mp he).2
    simp only [Grid.ports, mem_filter_univ]
    rcases hf e with h|h
    · exact .inl (h.symm.trans hv)
    · exact .inr (h.symm.trans hv)
  have h₁ := side (fun e => e.val.1) (fun _ => .inl rfl)
  have h₂ := side (fun e => e.val.2) (fun _ => .inr rfl)
  have hh : 10000000 * (1 + 4 * g) ≤ budget g := Nat.le_mul_of_pos_right _ (by omega)
  simp only [Packing.degree, ← Nat.card_eq_fintype_card] at h₁ h₂ ⊢
  omega

variable [Field F] [Field K] [Algebra K F] (p : P.Tools K ℓ m)
  (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d)
  (sc : SphereScale.Scales g ℓ D T m b d) {z : P.Configuration p}
  (hz : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z)

include sc hz in
theorem reached_bounds (hs : z.Stopped) {Y : Layout.Alphabet P.Occupied}
    (A : Layout.Key.Source Y x y z) (hsrc : ∀ e, A.src e = e.val.1) (hdst : ∀ e, A.dst e = e.val.2)
    (hl : ∀ i, P.fixed (A.left i)) (hr : ∀ i, P.fixed (A.right i))
    (hm : ∀ i, P.fixed i → P.exterior A i ≤ budget g * D * T)
    (he : (∑ i : {i : Layout.Place z.scene.cell // P.fixed i}, (P.exterior A i.val : ℝ) ^ 2) ≤
      budget g * W * T)
    (hy : ∀ i, (Y.width i : ℝ) ≤ d * b / (q ℓ D : ℝ)) :
    P.FinalBounds A ℓ m := by
  have hv := P.moved_visits p s sc hz
  obtain ⟨hlight, hheavy, haux, hres⟩ := P.plant_final p s sc hz hs hv
  refine ⟨?_, hl, hr, ?_, ?_, P.moved_seam p s sc hz, P.moved_energy p s sc hz,
    P.moved_total p s sc hz _, ?_, hm, he, hlight, hheavy, haux, hres, ?_, ?_, hy⟩
  · intro e
    obtain ⟨i, hi, hj⟩ := e.property.2
    rw [hsrc, hdst, ← hi, ← hj]
    exact P.contact sc.Rpos i
  · intro v
    have h := (P.moved_room p s sc hz v).1
    simp only [Cell.positions, List.length_append, List.length_map] at h
    exact (Nat.le_add_right _ _).trans h
  · simp only [hsrc, hdst, Prod.mk.eta]
    exact P.seam_degree sc.Rpos
  · have h : Fintype.card {i : Layout.Place z.scene.cell // P.fixed i} = z.collectors := by
      refine Eq.trans ?_ (Stage.card_collectors z)
      exact Fintype.card_congr (Equiv.refl _)
    rw [h]
    exact P.final_count p s sc hz hv
  · intro v
    refine (hz.footprint_bound (Stage.init_load (P.plant_controls p s) (fun _ => rfl))
      (fun _ reach => P.moved_visits p s sc reach) v).trans sc.footprint_le
  · apply Stage.Reach.hidden_le hz (by simp [plant])
    intro z hz v a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact (Nat.le_add_left _ _).trans (P.moved_energy p s sc hz ⟨v, i⟩)

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Enough auxiliary marks for every occupied cell -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)

omit [Field F] in
theorem probe_width (sc : SphereScale.Scales g ℓ D T m b d) (v : P.Occupied) :
    ∑ i, 4 * P.grid.width v i ≤ SphereScale.probes ℓ D := by
  apply Nat.le_of_mul_le_mul_right _ sc.Rpos
  rw [← mul_sum, mul_assoc]
  calc
    _ ≤ 4 * (200 * D * T) := Nat.mul_le_mul_left _ (P.grid_width v)
    _ ≤ 4 * (200 * D * (2 * (d * b * SphereScale.size ℓ D))) := by gcongr; exact sc.upper
    _ = _ := by unfold SphereScale.probes; ring

theorem tools_exist (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) : Nonempty (P.Tools K ℓ m) := by
  refine ⟨fun v => Classical.choice ?_⟩
  exact hK F _ _ _ inferInstance inferInstance (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Binary width of the original private selectors -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere SphereScale

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) (p : P.Tools K ℓ m)

abbrev selectors : Layout.Alphabet P.Occupied where
  state i := Fin (p i).program.labels
  width i := Nat.clog 2 (p i).program.labels
  code i := Layout.binaryCode (Fin (p i).program.labels) _ (by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _)

/-- The species ratio makes the target width integral. -/
theorem selector_le (hc : Scales g ℓ D T m b d) (i : P.Occupied) :
    ((P.selectors p).width i : ℝ) ≤ d * b / (q ℓ D : ℝ) := by
  let n := d * m * q ℓ D ^ 3
  have hn : d * b = n * q ℓ D := by unfold n; rw [hc.block]; ring
  have hq : (0 : ℝ) < q ℓ D := Nat.cast_pos.mpr hc.qpos
  have hd : (d : ℝ) * b = n * (q ℓ D : ℝ) := by exact_mod_cast hn
  have hr : rate ℓ D * d * b = (n : ℝ) / 4 := by
    unfold rate
    rw [mul_assoc, hd]
    field_simp
  have hlog : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at ht
    linarith
  have bound : ((p i).program.labels : ℝ) ≤ (2 : ℝ) ^ n := calc
    _ ≤ Real.exp (rate ℓ D * d * b) := (p i).small
    _ ≤ Real.exp ((n : ℝ) * Real.log 2) := by
      rw [hr, div_eq_mul_one_div]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hd, mul_div_cancel_right₀ _ hq.ne']
  exact Nat.cast_le.mpr (Nat.clog_le_of_le_pow (by exact_mod_cast bound))

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Realizing the ordinary inputs of a reachable stage -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Sphere Surface SphereScale Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) (p : P.Tools K ℓ m)
  (s : P.Occupied → Shape (probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

/-- The original port names still determine all exterior bits. Other
information enters only through connected footprints. -/
def shared (hR : 0 < d * b) :
    Layout.Key.Source (P.selectors p) x y z where
  src e := e.val.1
  dst e := e.val.2
  meets v j hj := by
    apply ((P.plant_layout p s hR).incident v j.1).mp
    rw [← hz.ports_eq]
    exact List.mem_map_of_mem hj
  tracks := hz.tracks (P.plant_layout p s hR) (P.plant_controls p s) tracks_init
  left i := P.draw p s hz (.inl i)
  right i := P.draw p s hz (.inr i)
  init a b c := ((a, b), c)
  keys := P.keyEq p
  ext := P.extEq p
  controls := hz.controls (P.plant_controls p s)
  original := fun _ _ _ _ _ _ _ h => h
  exterior i j he _ _ _ _ _ _ hl hr k hk := by
    have hh := P.draw_eq p s hz k i (he.trans (congrArg some hk.symm))
    cases k with
    | inl k => exact hl k hh
    | inr k => exact hr k hh

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Combining the three finite expansions

The ordinary selector remains summed inside every surface term. The
outer choices are energy profiles, movement branches and level splits
in the final diagrams. Bounds grow exponentially only in the number
of occupied cells.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Finset Sphere Surface Routing.Private SphereScale
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g m ℓ u C a : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W)

private theorem seams_bound (hr : 0 < d * b) :
    Fintype.card P.grid.Seam ≤ 2 * g * Fintype.card P.Occupied := by
  let f (e : P.grid.Seam) : Σ v, ↥(P.grid.ports v) :=
    ⟨e.val.1, e, by simp [Grid.ports]⟩
  have inj : Function.Injective f := fun i j h => congrArg (fun x : Σ v, ↥(P.grid.ports v) => x.2.val) h
  refine (Fintype.card_le_of_injective f inj).trans ?_
  rw [Fintype.card_sigma]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => P.ports_bound hr i)

private theorem terminal_bound (hr : 0 < d * b) :
    P.termsBound ℓ m ≤ finalChoices g ℓ D m b d ^ Fintype.card P.Occupied := by
  unfold termsBound finalChoices
  rw [← pow_mul, mul_assoc (chunks ℓ D) _ (Fintype.card P.Occupied), add_mul]
  exact Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (P.seams_bound hr) _))

variable [Field F] [Field K] [Algebra K F] (kit : P.Tools K ℓ m)

private theorem potential_bound (s : P.Occupied → Shape (probes ℓ D) b d) :
    (P.plant kit s).potential (D ^ 5) ≤ ((2 + 2 * D ^ 5) * (100 * D + probes ℓ D + 1)) * Fintype.card P.Occupied := by
  refine ((P.plant kit s).potential_le _).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => P.plant_length kit s i)

def SumOf (good : LocalTerm F x y h u → Prop) (n : ℕ) (f : Val x → Val y → F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ n ∧ (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = f x y) ∧
      ∀ i, good (Q i)

variable {good : LocalTerm F x y h u → Prop}

private theorem SumOf.mono {n n' : ℕ} {f} (hs : SumOf good n f) (hn : n ≤ n') :
    SumOf good n' f := by
  obtain ⟨I, fi, Q, c, hc, he, hq⟩ := hs
  exact ⟨I, fi, Q, c, hc.trans hn, he, hq⟩

private theorem combine {I : Type} [Fintype I] {n : ℕ} (k : I → F)
    (f : I → Val x → Val y → F) (hs : ∀ i, SumOf good n (f i)) :
    SumOf good (Fintype.card I * n) (fun x y => ∑ i, k i * f i x y) := by
  unfold SumOf at hs ⊢
  choose J fj Q c hc he hq using hs
  let _ := fj
  refine ⟨Σ i, J i, inferInstance, fun i => Q i.1 i.2, fun i => k i.1 * c i.1 i.2,
    ?_, fun x y => ?_, fun i => hq _ _⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_sum (s := univ) (fun i _ => hc i)
  · simp only [Fintype.sum_sigma, mul_assoc, ← mul_sum, he]

def ordinary (z : P.Configuration kit) (v : Val x) (w : Val y) := ∑ i, z.value m ((v, w), i)

variable (sc : Scales g ℓ D T m b d)
variable (terminal : ∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g)
    (SphereScale.energy ℓ D (d * b)) (D ^ 5) z → z.Valid (D ^ 5) → z.Stopped → Input.SumOf good (P.termsBound ℓ m) (P.ordinary kit z))

include sc terminal in
private theorem emit_stage (s : P.Occupied → Shape (probes ℓ D) b d)
    (hs : Stage.Terms m (fun z => (P.plant kit s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z ∧
      z.Valid (D ^ 5) ∧ z.Stopped) (branches m (2 * g) (SphereScale.energy ℓ D (d * b)) (room ℓ D g)
        (depth ℓ D g m (d * b)) ^ (P.plant kit s).potential (D ^ 5)) ((P.plant kit s).value m)) :
    SumOf good ((moveChoices g ℓ D m b d * finalChoices g ℓ D m b d) ^ Fintype.card P.Occupied)
      (P.ordinary kit (P.plant kit s)) := by
  obtain ⟨I, fi, k, z, hc, hz, he⟩ := hs
  have hc' : Fintype.card I ≤ moveChoices g ℓ D m b d ^ Fintype.card P.Occupied := by
    rw [moveChoices, ← pow_mul]
    exact hc.trans (Nat.pow_le_pow_right (branches_pos _ _ _ _ _) (P.potential_bound kit s))
  have emit (i : I) : SumOf good (P.termsBound ℓ m) (P.ordinary kit (z i)) :=
    terminal s (z i) (hz i).1 (hz i).2.1 (hz i).2.2
  have eqn : P.ordinary kit (P.plant kit s) = fun x y => ∑ i, k i * P.ordinary kit (z i) x y := by
    funext v w
    simp only [ordinary, he, mul_sum]
    rw [sum_comm]
  rw [eqn, mul_pow]
  exact (combine k _ emit).mono (Nat.mul_le_mul hc' (P.terminal_bound sc.Rpos))

end Unification.OmegaNetworks.Rounds.Input

namespace Unification.OmegaNetworks.Rounds.SphereScale

open Finset Sphere.Surface Routing.Private
open scoped Classical

/-- Select the field threshold and bit-count constant before the
input width, working field and family of diagrams are specified. -/
theorem stack_with (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d} (_ : Scales g ℓ D T m b d) (F K : Type) [Field F] [Fintype F]
      [Field K] [Algebra K F] (p l : ℕ) [ExpChar F p], m = p ^ l →
      A * (1 + T) ^ A ≤ Fintype.card F →
      ∀ {x y h W} (P : Input F x y h D T (d * b) g W) (kit : P.Tools K ℓ m) (u : ℕ) (good : LocalTerm F x y h u → Prop),
      (∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g) (energy ℓ D (d * b)) (D ^ 5) z →
        z.Valid (D ^ 5) → z.Stopped → Input.SumOf good (P.termsBound ℓ m) (P.ordinary kit z)) →
      Input.SumOf good (2 ^ (A * (1 + Nat.clog 2 (T + 1)) * (univ.image P.place).card)) P.diagram.eval := by
  obtain ⟨A, hA⟩ := choice_bound g ℓ D m b
  refine ⟨A, ?_⟩
  intro T d sc F K _ _ _ _ p l _ hm hF x y h W P kit u good terminal
  subst m
  obtain ⟨hroom, hindex⟩ := hA sc
  let I := P.Occupied → Shape (probes ℓ D) b d
  let n := (moveChoices g ℓ D (p ^ l) b d * finalChoices g ℓ D (p ^ l) b d) ^ Fintype.card P.Occupied
  have terms (s : I) : Input.SumOf good n (P.ordinary kit (P.plant kit s)) := by
    apply P.emit_stage kit sc terminal s
    exact (P.plant kit s).complete p l (P.plant_layout kit s sc.Rpos)
      (P.plant_valid kit s _) (fun _ reach => P.moved_room kit s sc reach) (hroom.trans_le hF)
  have total := Input.combine (fun _ : I => 1) _ terms
  simp only [one_mul] at total
  have eqn : (fun v w => ∑ s : I, P.ordinary kit (P.plant kit s) v w) = P.diagram.eval :=
    funext fun v => funext fun w => P.eval_plant kit v w
  rw [eqn] at total
  apply total.mono
  have hI : Fintype.card I = initialChoices ℓ D b d ^ Fintype.card P.Occupied := by
    unfold I
    rw [Fintype.card_fun, card_shape]
    rfl
  unfold n
  rw [hI, ← mul_pow, ← mul_assoc, pow_mul, ← Fintype.card_coe (univ.image P.place)]
  exact Nat.pow_le_pow_left hindex _

theorem stack (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d} (_ : Scales g ℓ D T m b d) (F K : Type) [Field F] [Fintype F]
      [Field K] [Algebra K F] (p l : ℕ) [ExpChar F p], m = p ^ l →
      A * (1 + T) ^ A ≤ Fintype.card F →
      ∀ {x y h W} (P : Input F x y h D T (d * b) g W) (kit : P.Tools K ℓ m) (u C a : ℕ),
      (∀ s (z : P.Configuration kit), (P.plant kit s).Reach m (2 * g) (energy ℓ D (d * b)) (D ^ 5) z →
        z.Valid (D ^ 5) → z.Stopped → P.Emitted kit z u C a) →
      LocalExpansion P u C a ℓ A := by
  obtain ⟨A, hA⟩ := stack_with g ℓ D m b
  refine ⟨A, ?_⟩
  intro T d sc F K _ _ _ _ p l _ hm hF x y h W P kit u C a terminal
  exact hA sc F K p l hm hF P kit u (fun Q => Concentrated P Q C a ℓ) terminal

end Unification.OmegaNetworks.Rounds.SphereScale
end

/-!
# Recording a sequence with few interruptions

It suffices to name the first entry and the position and value just
after each interruption of the deterministic successor rule.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Control
open Finset
open scoped Classical
variable {α : Type} {n k : ℕ} (next : α → α)

def Sparse (f : Fin n → α) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin n), s.card ≤ k ∧
    ∀ i j : Fin n, i.val + 1 = j.val → i ∉ s → f j = next (f i)

private abbrev Log (α : Type) (n k : ℕ) := Fin (k + 1) → Option (Fin n × α)

private def Encodes (a : Log α n k) (f : Fin n → α) : Prop :=
  (∀ s i v, a s = some (i, v) → f i = v) ∧
    ∀ i : Fin n, (∃ s v, a s = some (i, v)) ∨
      ∃ j : Fin n, j.val + 1 = i.val ∧ f i = next (f j)

private theorem Encodes.unique {a : Log α n k} {f g : Fin n → α}
    (h : Encodes next a f) (e : Encodes next a g) : f = g := by
  funext i
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases named : ∃ s v, a s = some (i, v)
    · obtain ⟨s, v, hv⟩ := named
      exact (h.1 s i v hv).trans (e.1 s i v hv).symm
    obtain ⟨j, hj, hu⟩ := (h.2 i).resolve_left named
    obtain ⟨l, hl, hv⟩ := (e.2 i).resolve_left named
    rw [hu, hv, show l = j from Fin.ext (by omega), ih j.val (by omega) j rfl]

private theorem Sparse.encodes {f : Fin n → α} (h : Sparse next f k) :
    ∃ a : Log α n k, Encodes next a f := by
  obtain ⟨s, hk, h⟩ := h
  let e := s.equivFin
  let pos (i : Fin n) := if hi : i.val + 1 < n then (⟨i.val + 1, hi⟩ : Fin n) else i
  let first := if hn : 0 < n then some (⟨0, hn⟩ : Fin n) else none
  let rest (i : Fin k) :=
    if hi : i.val < s.card then some (pos (e.symm ⟨i.val, hi⟩).val) else none
  let p : Fin (k + 1) → Option (Fin n) := Fin.cons first rest
  refine ⟨fun i => (p i).map (fun j => (j, f j)), ?_, ?_⟩
  · intro a i v ha
    obtain ⟨j, _, h⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  intro i
  have named (j) (hj : p j = some i) :
      ∃ s v, (p s).map (fun j => (j, f j)) = some (i, v) := ⟨j, f i, by simp [hj]⟩
  by_cases hi : i.val = 0
  · apply Or.inl (named 0 ?_)
    simp only [p, Fin.cons_zero, first, dite_eq_left (by omega : 0 < n)]
    exact congrArg some (Fin.ext hi.symm)
  let j : Fin n := ⟨i.val - 1, by omega⟩
  have hj : j.val + 1 = i.val := by dsimp [j]; omega
  by_cases hs : j ∈ s
  · let q := e ⟨j, hs⟩
    refine .inl (named (Fin.castLE hk q).succ ?_)
    have he : pos j = i := by simp [pos, hj]
    simp [p, rest, q, he]
  · exact .inr ⟨j, hj, h j i hj hs⟩

theorem card_sparse [Fintype α] (n k : ℕ) :
    Fintype.card {f : Fin n → α // Sparse next f k} ≤ (n * Fintype.card α + 1) ^ (k + 1) := by
  choose g hg using fun f : {f : Fin n → α // Sparse next f k} => Sparse.encodes next f.property
  have hh : Function.Injective g := by
    intro i j h
    exact Subtype.ext (Encodes.unique next (h ▸ hg i) (hg j))
  simpa [Log] using Fintype.card_le_of_injective g hh

end Unification.OmegaNetworks.Sphere.Control
end

/-!
# A uniform local script

The index set and coefficient of each branch are chosen from a region
record. They must work in every larger graph realizing that record.
The domain of hidden-state indices can differ among those graphs.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t P g H U M D : ℕ}

def pending (s : Stage F r t T V E X) : Set (V × F) :=
  {q | ∃ u ∈ (s.scene.cell q.1).stations, u.pos = q.2 ∧ ∃ n, u.label.role = .active n}

def Calm (s : Stage F r t T V E X) : Prop :=
  ∀ v u, u ∈ (s.scene.cell v).stations → u.label.role.clock = 0

/-- Every seam traversable within the crossing allowance has its
other endpoint in the region. -/
def Covers (ports : J → List (L × F)) (v : J) : ℕ → Prop
  | 0 => True
  | n + 1 => ∀ p ∈ ports v, ∃ w y, w ≠ v ∧ (p.1, y) ∈ ports w ∧ Covers ports w n

structure Script (F : Type) (r t : ℕ) (J L K N : Type) where
  I : Type
  [finite : Fintype I]
  weight : I → F
  result : I → Record F r t J L K N
  fresh : I → List (K × ℕ)

attribute [instance] Script.finite

def Script.Ordered (h : Script F r t J L K N) (ν : ℕ → K) (n U : ℕ) :=
  ∀ i, n + (h.fresh i).length ≤ U ∧ ∀ j : Fin (h.fresh i).length, ((h.fresh i).get j).1 = ν (n + j.val)

variable [Field F]

structure Update (P g H U : ℕ) (R : Reference J L N V E T X) (β β' : V ⊕ ℕ → K)
    (s q : Stage F r t T V E X) (a : Record F r t J L K N) (fresh : List (K × ℕ)) : Prop where
  reach : s.Reach P g H U q
  valid : q.Valid U
  match' : Matches R β' q a
  outside : Outside (Set.range R.vertex) (Set.range R.edge) R.key s q β β' fresh

def Script.Executes [Fintype V] [Fintype E] (script : Script F r t J L K N) (P g H U : ℕ)
    (R : Reference J L N V E T X) (β : V ⊕ ℕ → K) (s : Stage F r t T V E X)
    (allowed : Set (V × F)) (f : X → F) : Prop :=
  ∃ (q : script.I → Stage F r t T V E X) (γ : script.I → V ⊕ ℕ → K),
    (∀ i, Update P g H U R β (γ i) s (q i) (script.result i) (script.fresh i) ∧
      Calm (q i) ∧ pending (q i) ⊆ allowed) ∧
    ∀ x, f x = ∑ i, script.weight i * (q i).value P x

def Script.Runs (script : Script F r t J L K N) (a : Record F r t J L K N)
    (P g H U M D : ℕ) (v : J) (z : F) : Prop :=
  ∀ {V E T X : Type} [Fintype V] [Fintype E] (R : Reference J L N V E T X)
    (β : V ⊕ ℕ → K) (s : Stage F r t T V E X) (src dst : E → V),
    Matches R β s a → s.Layout src dst g → s.Valid U →
    (∀ y, s.Reach P g H U y → y.Room M D) → Calm s →
    script.Executes P g H U R β s (pending s \ {(R.vertex v, z)}) (s.value P)

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Composition of uniform region scripts -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} [Field F] [Fintype E] [Fintype V]
  {r t P g H U M D : ℕ}
variable {R : Reference J L N V E T X} {β β' : V ⊕ ℕ → K}
  {s q : Stage F r t T V E X} {a : Record F r t J L K N}
  {f : X → F} {A : Set (V × F)} {ν : ℕ → K} {n : ℕ}

omit [Fintype V] [Fintype E] in
theorem Update.refl (h : Matches R β s a) (hv : s.Valid U) : Update P g H U R β β s s a [] :=
  ⟨.refl, hv, h, .refl⟩

namespace Script

def pure (a : Record F r t J L K N) : Script F r t J L K N :=
  ⟨Unit, fun _ => 1, fun _ => a, fun _ => []⟩

theorem ordered_pure (a : Record F r t J L K N) (h : n ≤ U) : (pure a).Ordered ν n U :=
  fun _ => ⟨h, fun i => i.elim0⟩

theorem executes_pure (h : Update P g H U R β β' s q a []) (hc : Calm q) (hp : pending q ⊆ A) :
    (pure a).Executes P g H U R β s A (q.value P) :=
  ⟨fun _ => q, fun _ => β', fun _ => ⟨h, hc, hp⟩, fun x => by change _ = ∑ _ : Unit, (1 : F) * q.value P x; simp⟩

variable {w : Script F r t J L K N}

def times (w : Script F r t J L K N) (k : F) := {w with weight := fun i => k * w.weight i}

theorem Executes.times (h : w.Executes P g H U R β s A f) (k : F) :
    (w.times k).Executes P g H U R β s A (fun x => k * f x) := by
  obtain ⟨q, γ, hg, he⟩ := h
  refine ⟨q, γ, hg, fun x => ?_⟩
  change k * f x = ∑ i, (k * w.weight i) * (q i).value P x
  rw [he, mul_sum]
  simp only [mul_assoc]

def prepend (s : Script F r t J L K N) (v : List (K × ℕ)) :=
  {s with fresh := fun i => v ++ s.fresh i}

omit [Field F] in
theorem Ordered.emit (h : w.Ordered ν (n + 1) U) (m : ℕ) :
    (w.prepend [(ν n, m)]).Ordered ν n U := by
  intro i
  obtain ⟨h, he⟩ := h i
  change n + ((ν n, m) :: w.fresh i).length ≤ U ∧ _
  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
  change ∀ j : Fin ((w.fresh i).length + 1), (( (ν n, m) :: w.fresh i).get j).1 = ν (n + j.val)
  intro j
  refine Fin.cases rfl (fun j => ?_) j
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he j

theorem Executes.before {l} (h : w.Executes P g H U R β' q A f)
    (step : Update P g H U R β β' s q a l) :
    (w.prepend l).Executes P g H U R β s A f := by
  obtain ⟨z, γ, hg, he⟩ := h
  refine ⟨z, γ, fun i => ?_, he⟩
  obtain ⟨hr, hc, hp⟩ := hg i
  exact ⟨⟨step.reach.trans hr.reach, hr.valid, hr.match', step.outside.trans hr.outside⟩, hc, hp⟩

theorem Executes.prior (h : w.Executes P g H U R β' q A f)
    (step : Update P g H U R β β' s q a []) : w.Executes P g H U R β s A f :=
  h.before step

variable {I : Type} [Fintype I] (k : I → F) (u : I → Script F r t J L K N)

def sum : Script F r t J L K N where
  I := Σ i, (u i).I
  weight i := k i.1 * (u i.1).weight i.2
  result i := (u i.1).result i.2
  fresh i := (u i.1).fresh i.2

theorem ordered_sum (h : ∀ i, (u i).Ordered ν n U) : (sum k u).Ordered ν n U :=
  fun i => h i.1 i.2

theorem executes_sum (f : I → X → F) (h : ∀ i, (u i).Executes P g H U R β s A (f i)) :
    (sum k u).Executes P g H U R β s A (fun x => ∑ i, k i * f i x) := by
  unfold Executes at h
  choose q γ hq he using h
  refine ⟨fun i => q i.1 i.2, fun i => γ i.1 i.2, fun i => hq i.1 i.2, fun x => ?_⟩
  change _ = ∑ i : Σ i, (u i).I, _
  simp only [he, mul_sum, Fintype.sum_sigma, sum, mul_assoc]

end Script
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Running one mover uniformly in all ambient graphs -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset
open scoped Classical

structure Params where
  P : ℕ
  g : ℕ
  H : ℕ
  U : ℕ
  M : ℕ
  D : ℕ

structure Job (F : Type) (r t : ℕ) (J L K N : Type) where
  a : Record F r t J L K N
  v : J
  x : Entry F r t K N
  tail : List (Entry F r t K N)
  n : ℕ
  row : a.rows v = x :: tail
  active : x.role = .active n

variable {F T V E X J L K N : Type} {r t : ℕ}

def idle (A : Set (V × F)) (v : V) (u : Station F r t (Tag V T) X) :=
  u.label.role.clock = 0 ∧ (∀ n, u.label.role = .active n → (v, u.pos) ∈ A)

theorem idle_done {s : Stage F r t T V E X} {A : Set (V × F)}
    (h : ∀ v u, u ∈ (s.scene.cell v).stations → idle A v u) :
    Calm s ∧ pending s ⊆ A := by
  refine ⟨fun v u hu => (h v u hu).1, ?_⟩
  rintro ⟨v, z⟩ ⟨u, hu, he, n, hn⟩
  change u.pos = z at he
  exact he ▸ (h v u hu).2 n hn

variable [Field F]

/-- An ambient graph and arbitrary input functions interpreting a
given region record. Moving outside the region is excluded by Covers. -/
structure World (p : Params) (a : Record F r t J L K N) where
  T : Type
  X : Type
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  R : Reference J L N V E T X
  β : V ⊕ ℕ → K
  s : Stage F r t T V E X
  src : E → V
  dst : E → V
  allowed : Set (V × F)
  match' : Matches R β s a
  layout : s.Layout src dst p.g
  valid : s.Valid p.U
  room : ∀ y, s.Reach p.P p.g p.H p.U y → y.Room p.M p.D

attribute [instance] World.fv World.fe
variable {p : Params} {a a' : Record F r t J L K N}

def World.next (w : World p a) {q γ h} (u : Update p.P p.g p.H p.U w.R w.β γ w.s q a' h) :
    World p a' where
  T := w.T
  X := w.X
  V := w.V
  E := w.E
  R := w.R
  β := γ
  s := q
  src := w.src
  dst := w.dst
  allowed := w.allowed
  match' := u.match'
  layout := by
    have layout {q} (h : w.s.Reach p.P p.g p.H p.U q) : q.Layout w.src w.dst p.g := by
      induction h with
      | refl => exact w.layout
      | tail _ h ih => exact h.layout ih
    exact layout u.reach
  valid := u.valid
  room _ h := w.room _ (u.reach.trans h)

variable (m : Job F r t J L K N)

structure Task (p : Params) extends World p m.a where
  rest : s.Ct
  raw : s.St
  located : s.scene.cell (R.vertex m.v) = rest.insert raw
  others : ∀ u ∈ rest.stations, idle allowed (R.vertex m.v) u
  away : ∀ k, k ≠ R.vertex m.v → ∀ u ∈ (s.scene.cell k).stations, idle allowed k u

namespace Task
variable {m} (q : Task m p)

private theorem aligned : Represents q.R q.β q.s.hidden q.raw m.x ∧
    List.Forall₂ (Represents q.R q.β q.s.hidden) q.rest.stations m.tail := by
  have e := q.match'.rows m.v
  rw [q.located, m.row] at e
  exact List.forall₂_cons.mp e

private def recast (u : Station F r t T X) (x : F) (a b : ℕ) (h : u.a = a) (g : u.b = b) :
    Station F r t T X :=
  ⟨x, a, b, u.label, fun x i j => u.table x (h.symm ▸ i) (g.symm ▸ j)⟩

omit [Field F] in
private theorem recast_eq (u : Station F r t T X) (x : F) (a b : ℕ)
    (h : u.a = a) (g : u.b = b) (e : u.pos = x) : recast u x a b h g = u := by
  subst_vars
  rfl

/-- Present the ambient station with the dimensions of the intrinsic record. -/
def mover := recast q.raw m.x.pos m.x.a m.x.b q.aligned.1.left q.aligned.1.right

theorem mover_eq : q.mover = q.raw := recast_eq _ _ _ _ _ _ q.aligned.1.pos

theorem here : q.s.scene.cell (q.R.vertex m.v) = q.rest.insert q.mover := by
  rw [mover_eq, q.located]

theorem rows : Represents q.R q.β q.s.hidden q.mover m.x ∧
    List.Forall₂ (Represents q.R q.β q.s.hidden) q.rest.stations m.tail := by
  rw [mover_eq]
  exact q.aligned

def move : Move q.s :=
  ⟨q.R.vertex m.v, q.rest, q.mover, m.n, q.here, q.rows.1.role.trans m.active,
    fun u h => (q.others u h).1, fun v h u h' => (q.away v h u h').1⟩

def executes (x : Script F r t J L K N) (f : q.X → F) :=
  x.Executes p.P p.g p.H p.U q.R q.β q.s q.allowed f

end Task

def Job.fuel (p : Params) := (p.U - m.n) * (p.M + 1) + m.tail.length

def Params.limit (p : Params) (F : Type) := breadth p.P p.g p.H p.M p.D (Nat.card F + 1)

def Params.fan (p : Params) (F : Type) := width p.P p.g p.H p.D (Nat.card F + 1)

omit [Field F] in
theorem Params.limit_pos (p : Params) (F : Type) : 0 < p.limit F := by
  unfold limit breadth window; positivity

omit [Field F] in
theorem Params.fan_pos (p : Params) (F : Type) : 0 < p.fan F := by
  unfold fan width window; positivity

def Job.Bounded (p : Params) (ν : ℕ → K) (b : ℕ) (f : ∀ q : Task m p, q.X → F) :=
  ∃ s : Script F r t J L K N, s.Ordered ν m.n p.U ∧
    Fintype.card s.I ≤ b ∧ ∀ q : Task m p, q.executes s (f q)

def Job.Solvable (p : Params) (ν : ℕ → K) :=
  m.Bounded p ν (p.fan F * p.limit F ^ (m.fuel p - 1))

def Job.Solves (p : Params) (ν : ℕ → K) :=
  m.Bounded p ν (p.limit F ^ m.fuel p) (fun q => q.s.value p.P)

def Job.Subtasks (p : Params) (ν : ℕ → K) :=
  ∀ l : Job F r t J L K N, l.fuel p < m.fuel p → l.n ≤ p.U →
    Covers l.a.ports l.v (p.U - l.n) → l.Solves p ν

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Intrinsic energies, marks and order signs -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F J L K N T E V X : Type} {r t : ℕ}

theorem split_match {A B : Type} {R : A → B → Prop} {xs : List A}
    {p q : List B} {x : B} (h : List.Forall₂ R xs (p ++ x :: q)) :
    ∃ a b u, xs = a ++ u :: b ∧ List.Forall₂ R a p ∧ R u x ∧ List.Forall₂ R b q := by
  induction p generalizing xs with
  | nil =>
    cases h with
    | cons hu hx => exact ⟨[], _, _, rfl, .nil, hu, hx⟩
  | cons y p ih =>
    cases h with
    | @cons i _ _ _ hu he =>
      obtain ⟨a, b, u, eq, hp, hq, hz⟩ := ih he
      exact ⟨i::a, b, u, congrArg (i :: ·) eq, .cons hu hp, hq, hz⟩

theorem image_match {A B C : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    {f : A → C} {g : B → C} (h : List.Forall₂ R xs ys) (he : ∀ a b, R a b → f a = g b) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, he _ _ h, ih]

def eA (us : List (Entry F r t K N)) := (us.map Entry.a).sum
def eB (us : List (Entry F r t K N)) := (us.map Entry.b).sum

variable {R : Reference J L N V E T X} {β : V ⊕ ℕ → K} {ns : List ℕ}
  {xs : List (Station F r t (Tag V T) (Stack X t ns))} {ys : List (Entry F r t K N)}

theorem match_a (h : List.Forall₂ (Represents R β ns) xs ys) : sumA xs = eA ys :=
  congrArg List.sum (image_match h fun _ _ h => h.left)

theorem match_b (h : List.Forall₂ (Represents R β ns) xs ys) : sumB xs = eB ys :=
  congrArg List.sum (image_match h fun _ _ h => h.right)

theorem match_pos (h : List.Forall₂ (Represents R β ns) xs ys) :
    xs.map Station.pos = ys.map Entry.pos := image_match h fun _ _ h => h.pos

theorem match_role (h : List.Forall₂ (Represents R β ns) xs ys) :
    xs.map (fun u => (u.pos, u.label.role)) = ys.map (fun u => (u.pos, u.role)) :=
  image_match h fun _ _ h => Prod.ext h.pos h.role

variable {s : Stage F r t T V E X} {a : Record F r t J L K N}

theorem Matches.portWeight (h : Matches R β s a) (l : List (L × F)) :
    Surface.portWeight s.scene.level (l.map (Prod.map R.edge id)) = Surface.portWeight a.level l := by
  simp [Surface.portWeight, Function.comp_def, h.level]

def Record.sites (a : Record F r t J L K N) (v : J) :=
  ((a.rows v).map Entry.pos ++ (a.ports v).map Prod.snd).toFinset

theorem Matches.sites (h : Matches R β s a) (i : J) : (s.scene.cell (R.vertex i)).sites = a.sites i := by
  simp [Cell.sites, Cell.positions, Record.sites, match_pos (h.rows i), h.ports, Function.comp_def]

namespace Job

variable (m : Job F r t J L K N)

def B := (m.tail.map Entry.pos).toFinset
def seams := ((m.a.ports m.v).map Prod.snd).toFinset
def A := m.B ∪ m.seams
def d := (m.x.a + eA m.tail + portWeight m.a.level (m.a.ports m.v)) / 2
def e := (m.x.b + eB m.tail) / 2
def order (P : ℕ) := Motion.poleOrder P m.d m.e m.B
def threshold (p : Params) := p.P * m.x.a + m.x.b + 2 * p.P * p.H

end Job

namespace Task

variable [Field F] {p : Params} {m : Job F r t J L K N} (q : Task m p)

theorem ports : q.rest.ports = (m.a.ports m.v).map (Prod.map q.R.edge id) := by
  have h := q.match'.ports m.v
  rw [q.here] at h
  exact h

theorem inserts : q.rest.inserts = m.B := congrArg List.toFinset (match_pos q.rows.2)

theorem seams : q.rest.seams = m.seams := by simp [Cell.seams, Job.seams, q.ports, Function.comp_def]

theorem sites : q.rest.sites = m.A := by rw [Cell.sites_eq, q.inserts, q.seams]; rfl

theorem orderA : (q.s.scene.cell (q.R.vertex m.v)).orderA q.s.scene.level = m.d := by
  rw [q.here]
  change (m.x.a + sumA q.rest.stations + portWeight q.s.scene.level q.rest.ports) / 2 = _
  rw [match_a q.rows.2, q.ports, q.match'.portWeight]
  rfl

theorem orderB : (q.s.scene.cell (q.R.vertex m.v)).orderB = m.e := by
  rw [q.here]
  change (m.x.b + sumB q.rest.stations) / 2 = _
  rw [match_b q.rows.2]; rfl

end Task
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Uniform scalar combinations and expiration -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset Function
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

theorem Script.card_pure (a : Record F r t J L K N) : Fintype.card (Script.pure a).I = 1 :=
  Fintype.card_unit

theorem Script.card_sum {I : Type} [Fintype I] (w : I → F) (f : I → Script F r t J L K N)
    {k : ℕ} (h : ∀ i, Fintype.card (f i).I ≤ k) :
    Fintype.card (Script.sum w f).I ≤ Fintype.card I * k := by
  change Fintype.card (Σ i, (f i).I) ≤ _
  rw [Fintype.card_sigma]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem Job.vacuous {b : ℕ} (hb : 0 < b) (hn : m.n ≤ p.U) (h : ¬ Nonempty (Task m p)) (f) :
    m.Bounded p ν b f :=
  ⟨Script.pure m.a, Script.ordered_pure _ hn, by rw [Script.card_pure]; exact hb, fun q => (h ⟨q⟩).elim⟩

theorem Job.combine {I : Type} [Fintype I] (w : I → F) (f : I → ∀ q : Task m p, q.X → F)
    (h : ∀ i, m.Solvable p ν (f i)) (fuel : 0 < m.fuel p)
    (count : Fintype.card I ≤ p.M * window p.P p.g p.H p.D) :
    m.Bounded p ν (p.limit F ^ m.fuel p) (fun q x => ∑ i, w i * f i q x) := by
  unfold Solvable Bounded at h
  choose s hs hc he using h
  refine ⟨Script.sum w s, Script.ordered_sum w s hs, ?_, fun q => Script.executes_sum w s _ (fun i => he i q)⟩
  calc
    _ ≤ Fintype.card I * (p.fan F * p.limit F ^ (m.fuel p - 1)) := Script.card_sum w s hc
    _ ≤ (p.M + 1) * window p.P p.g p.H p.D * (p.fan F * p.limit F ^ (m.fuel p - 1)) :=
      Nat.mul_le_mul_right _ (count.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    _ = p.limit F * p.limit F ^ (m.fuel p - 1) := by
      rw [← mul_assoc]
      congr 1
      unfold Params.limit Params.fan breadth width; ring
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel fuel]

theorem Task.finished (q : Task m p) (c : q.s.Ct) (n : ℕ)
    (hc : ∀ a ∈ c.stations, idle q.allowed (q.R.vertex m.v) a) :
    let s := {q.s.put (q.R.vertex m.v) c with expired := n}
    Calm s ∧ pending s ⊆ q.allowed := by
  apply idle_done
  intro v a ha
  change a ∈ (update q.s.scene.cell (q.R.vertex m.v) c v).stations at ha
  by_cases hv : v = q.R.vertex m.v
  · subst v; rw [update_self] at ha; exact hc a ha
  · rw [update_of_ne hv] at ha; exact q.away v hv a ha

theorem Job.expire (he : m.n = p.U) : m.Solves p ν := by
  let r := m.a.edit m.v (m.x.freeze :: m.tail)
  refine ⟨Script.pure r, Script.ordered_pure r he.le, by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _, fun q => ?_⟩
  let v := q.R.vertex m.v
  let u := {q.mover with label := {q.mover.label with role := Role.collector}}
  let c := q.rest.insert u
  let s := q.s.freeze v q.rest q.mover
  have hstep : q.s.Step p.P p.g p.H p.U s :=
    .expire _ _ _ _ q.here (q.rows.1.role.trans (m.active.trans (congrArg Role.active he))) q.move.ready
  have hu : Update p.P p.g p.H p.U q.R q.β q.β q.s s r [] :=
    ⟨.single hstep, q.valid.freeze _ _ _ q.here q.move.ready,
      q.match'.edit m.v c _ (by rw [q.here]; rfl) (.cons q.rows.1.freeze q.rows.2) _,
      Outside.edit v (Set.mem_range_self m.v) c _⟩
  obtain ⟨hc, hp⟩ := q.finished c (q.s.expired + 1) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [idle, u, Role.clock]
    · exact q.others _ ha)
  change q.executes (Script.pure r) (q.s.value p.P)
  rw [Stage.freeze_value _ _ _ q.here]
  exact Script.executes_pure hu hc hp

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Two locally identified seam sockets -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} {r t : ℕ} {p : Params} {m : Job F r t J L K N}

structure Gate (m : Job F r t J L K N) where
  i : L
  w : J
  z : F
  y : F
  left₁ : List (L × F)
  left₂ : List (L × F)
  right₁ : List (L × F)
  right₂ : List (L × F)
  ne : m.v ≠ w
  left : m.a.ports m.v = left₁ ++ (i, z) :: left₂
  right : m.a.ports w = right₁ ++ (i, y) :: right₂

namespace Gate

variable (G : Gate m)

theorem of_cover (hc : Covers m.a.ports m.v (p.U - m.n)) (hn : m.n < p.U) {z : F}
    (hz : z ∈ m.seams) : ∃ G : Gate m, G.z = z ∧ Covers m.a.ports G.w (p.U - (m.n + 1)) := by
  obtain ⟨⟨i, y⟩, hi, hy⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  change y = z at hy
  subst y
  rw [show p.U - m.n = (p.U - (m.n + 1)) + 1 by omega] at hc
  obtain ⟨w, y, ne, hw, ht⟩ := hc (i, z) hi
  obtain ⟨l, k, hl⟩ := List.append_of_mem hi
  obtain ⟨a, b, hr⟩ := List.append_of_mem hw
  exact ⟨⟨i, w, z, y, l, k, a, b, ne.symm, hl, hr⟩, rfl, ht⟩

def level := m.a.level G.i
def na := eA m.tail + portWeight m.a.level (G.left₁ ++ G.left₂)
def nb (_ : Gate m) := eB m.tail
def fa := eA (m.a.rows G.w) + portWeight m.a.level (G.right₁ ++ G.right₂)
def C := m.a.sites G.w

variable [Field F] (q : Task m p)

def near : q.s.Sock := ⟨G.left₁.map (Prod.map q.R.edge id), G.left₂.map (Prod.map q.R.edge id),
  q.rest.stations⟩
def far : q.s.Sock := ⟨G.right₁.map (Prod.map q.R.edge id), G.right₂.map (Prod.map q.R.edge id),
  (q.s.scene.cell (q.R.vertex G.w)).stations⟩

theorem near_eq : (G.near q).plug (q.R.edge G.i) G.z = q.rest := by
  have h := q.ports
  rw [G.left, List.map_append, List.map_cons] at h
  change (⟨_, q.rest.stations⟩ : q.s.Ct) = _
  rw [show (G.near q).before ++ (q.R.edge G.i, G.z) :: (G.near q).after = q.rest.ports from h.symm]

theorem far_eq : (G.far q).plug (q.R.edge G.i) G.y = q.s.scene.cell (q.R.vertex G.w) := by
  have h := q.match'.ports G.w
  rw [G.right, List.map_append, List.map_cons] at h
  change (⟨_, (q.s.scene.cell (q.R.vertex G.w)).stations⟩ : q.s.Ct) = _
  rw [show (G.far q).before ++ (q.R.edge G.i, G.y) :: (G.far q).after = _ from h.symm]

theorem nearA : (G.near q).base.bigA q.s.scene.level = G.na := by
  unfold na near Socket.base Cell.bigA
  dsimp only
  rw [match_a q.rows.2, ← List.map_append, q.match'.portWeight]

theorem nearB : sumB (G.near q).stations = G.nb := match_b q.rows.2

theorem farA : (G.far q).base.bigA q.s.scene.level = G.fa := by
  unfold fa far Socket.base Cell.bigA
  dsimp only
  rw [match_a (q.match'.rows G.w), ← List.map_append, q.match'.portWeight]

theorem available_ports :
    Unused (q.R.edge G.i) (G.near q).base.ports ∧ Unused (q.R.edge G.i) (G.far q).base.ports ∧
    ∀ k, k ≠ q.R.vertex m.v → k ≠ q.R.vertex G.w → Unused (q.R.edge G.i) (q.s.ports k) := by
  let v := q.R.vertex m.v
  let w := q.R.vertex G.w
  let i := q.R.edge G.i
  have l : ((G.near q).plug i G.z).ports = q.s.ports v := by
    unfold Stage.ports; rw [q.here, G.near_eq]; rfl
  have r : ((G.far q).plug i G.y).ports = q.s.ports w := congrArg Cell.ports (G.far_eq q)
  refine ⟨(G.near q).unused i G.z (by rw [l]; exact q.layout.unique _),
    (G.far q).unused i G.y (by rw [r]; exact q.layout.unique _), fun k hv hw a ha e => ?_⟩
  have hl := (q.layout.incident v i).mp (List.mem_map.mpr ⟨_, l ▸ (G.near q).mem i G.z, rfl⟩)
  have hr := (q.layout.incident w i).mp (List.mem_map.mpr ⟨_, r ▸ (G.far q).mem i G.y, rfl⟩)
  have ht := (q.layout.incident k i).mp (List.mem_map.mpr ⟨a, ha, e⟩)
  have ne : v ≠ w := q.R.vertex.injective.ne G.ne
  grind

include q in
theorem room :
    m.A.card ≤ p.M ∧ G.C.card ≤ p.M ∧
    m.x.a + m.x.b + (G.level + G.na) + G.nb ≤ p.D ∧ G.level + G.fa ≤ p.D ∧
    (m.a.rows G.w).length ≤ p.M := by
  have h := q.room _ .refl
  obtain ⟨h₁, h₂⟩ := q.move.room h
  change q.rest.sites.card ≤ _ at h₁
  rw [q.sites] at h₁
  change m.x.a + m.x.b + q.rest.bigA _ + sumB q.rest.stations ≤ _ at h₂
  have e : q.rest.bigA q.s.scene.level = G.level + G.na := by
    rw [← G.near_eq q, Socket.bigA, q.match'.level, G.nearA]; rfl
  rw [e, match_b q.rows.2] at h₂
  obtain ⟨h₃, h₄⟩ := h (q.R.vertex G.w)
  have size := (q.s.scene.cell (q.R.vertex G.w)).sizes h₃
  rw [q.match'.sites] at size
  have ee := (q.match'.rows G.w).length_eq
  simp only [Cell.positions, List.length_append, List.length_map] at h₃
  rw [← G.far_eq q, Socket.bigA, q.match'.level, G.farA] at h₄
  exact ⟨h₁, size, h₂, (Nat.le_add_right _ _).trans h₄, by omega⟩

end Gate
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Choosing the same seam expansion in every ambient graph -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local.Gate

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] [Fintype F] {r t : ℕ} {p : Params} {m : Job F r t J L K N}

variable (G : Gate m)

def nearSet (_ : Gate m) := fresh m.A
def farSet (P : ℕ) := powered P (fresh G.C)

def root (P : ℕ) (i : G.farSet P) : F := (mem_image.mp i.property).choose

abbrev indices (P : ℕ) (j : ℤ) := Hop P ((G.level + m.x.a + G.na) / 2) G.level m.x.a j G.nearSet (G.farSet P)

variable (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) (hF : p.M * (2 * p.D + 1) < Fintype.card F)
  (j : ℤ) (hj : m.threshold p ≤ -j)

def path (q : Task m p) : Passage p.P q.mover where
  z := G.z
  y := G.y
  A := powered p.P m.A
  B := m.B
  C := powered p.P G.C
  U := G.nearSet
  V := G.farSet p.P
  root := G.root p.P
  hroot i := (mem_image.mp i.property).choose_spec.2
  hz := mem_image_of_mem _ (by rw [← q.sites, ← G.near_eq q, Socket.sites]; exact mem_insert_self ..)
  hy := mem_image_of_mem _ (by unfold C; rw [← q.match'.sites, ← G.far_eq q, Socket.sites]; exact mem_insert_self ..)
  hb := by
    rw [← q.inserts]
    exact disjoint_right.mp (q.rest.disjoint (q.move.distinct q.valid).1)
      (q.rest.mem_seams (G.near_eq q ▸ (G.near q).mem (q.R.edge G.i) G.z))
  hu := by rw [hP, powered_iff, ← q.sites]; exact (q.move.distinct q.valid).2
  hu' := by rw [← q.inserts]; exact fun e => (q.move.distinct q.valid).2 (q.rest.inserts_sub e)
  hU := disjoint_left.mpr (fun _ h e => (mem_sdiff.mp h).2 (mem_union_left _ e))
  hV := disjoint_left.mpr (by
    intro x hx he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [hP, powered_iff] at he
    exact (mem_sdiff.mp hy).2 he)
  e := G.level
  a := G.na
  b := G.nb
  c := G.fa
  sizeU := by
    obtain ⟨hA, _, h, _, _⟩ := G.room q
    have hB := (card_le_card (show m.B ⊆ m.A from subset_union_left)).trans hA
    exact (Nat.mul_le_mul hB (by change (m.x.b + G.nb) / 2 ≤ _; omega)).trans_lt (fresh_size hA hF)
  sizeV := by
    obtain ⟨_, hC, h, h', _⟩ := G.room q
    have hs : (G.farSet p.P).card = (fresh G.C).card := by
      rw [farSet, powered, hP, card_image_of_injective _ (power_injective d l)]
    rw [hs]
    refine (Nat.mul_le_mul (card_image_le.trans hC) ?_).trans_lt (fresh_size hC hF)
    change (G.level + m.x.a + G.fa) / 2 ≤ _
    omega
  H := p.H
  j := j
  low := hj

theorem fits (q : Task m p) :
    (G.path d l hP hF j hj q).Fits (G.near q).base (G.far q).base q.s.scene.level := by
  refine ⟨?_, ⟨(G.far q).base.inserts, ?_⟩, G.nearA q, G.nearB q, G.farA q⟩
  · have he := G.near_eq q
    have hs : m.A = insert G.z (G.near q).base.sites := by rw [← q.sites, ← he, Socket.sites]
    have hn := (G.near q).avoids _ _ (by rw [he]; exact (q.move.distinct q.valid).1)
    change Cell.Fixed p.P _ ((powered p.P m.A).erase (G.z ^ p.P)) m.B
    rw [hP]
    exact (G.near q).base.fixed_erase d l _ hn _ _ (by rw [hs]; exact subset_insert ..)
      (by rw [← q.inserts, ← he]; rfl)
  · have he := G.far_eq q
    have hs : G.C = insert G.y (G.far q).base.sites := by unfold C; rw [← q.match'.sites, ← he, Socket.sites]
    have hn := (G.far q).avoids _ _ (he.symm ▸ q.valid.distinct (q.R.vertex G.w))
    change Cell.Fixed p.P _ ((powered p.P G.C).erase (G.y ^ p.P)) _
    rw [hP]
    exact (G.far q).base.fixed_erase d l _ hn _ _ (by rw [hs]; exact subset_insert ..) Subset.rfl

theorem uniform (q v : Task m p) (i : G.indices p.P j) :
    (G.path d l hP hF j hj q).signed q.s.scene.level (G.near q) (G.far q) d l hP i =
      (G.path d l hP hF j hj v).signed v.s.scene.level (G.near v) (G.far v) d l hP i := by
  have left (q : Task m p) (e k : ℕ) : (G.near q).sign q.s.scene.level e k =
      (-1 : F) ^ ((k + eA m.tail + portWeight m.a.level G.left₁) * e) := by
    simp only [Socket.sign, near, match_a q.rows.2, q.match'.portWeight]
  have right (q : Task m p) (e k : ℕ) : (G.far q).sign q.s.scene.level e k =
      (-1 : F) ^ ((k + eA (m.a.rows G.w) + portWeight m.a.level G.right₁) * e) := by
    simp only [Socket.sign, far, match_a (q.match'.rows G.w), q.match'.portWeight]
  simp only [Passage.signed, left, right]
  rcases p with ⟨P, g, H, U, M, D⟩
  change P = d ^ l at hP
  subst P
  rfl

end Unification.OmegaNetworks.Sphere.Surface.Local.Gate
end

/-! # Rotating one recorded station to the front of a cell -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F J L K N V E T X : Type} [Field F] [Fintype V] [Fintype E] {r t : ℕ}
  {p : Params} {a : Record F r t J L K N} {s : Stage F r t T V E X}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}

def rotSign (ls : List (Entry F r t K N)) (u : Entry F r t K N) : F :=
  (-1) ^ (eA ls * u.a + eB ls * u.b)

theorem Matches.rotate (h : Matches R β s a) (valid : s.Valid p.U) (j : J)
    (l rest : List s.St) (u : s.St) (ls ts : List (Entry F r t K N)) (v : Entry F r t K N)
    (here : (s.scene.cell (R.vertex j)).stations = l ++ u :: rest)
    (hl : List.Forall₂ (Represents R β s.hidden) l ls)
    (ht : List.Forall₂ (Represents R β s.hidden) rest ts) (hu : Represents R β s.hidden u v) :
    let s' := s.reord (R.vertex j) l [u] rest
    Update p.P p.g p.H p.U R β β s s' (a.edit j (v :: (ls ++ ts))) [] ∧
      ∀ f : Test F r t, Signed f → s.observe p.P (R.vertex j) f =
        fun x => rotSign ls v * s'.observe p.P (R.vertex j) f x := by
  intro s'
  have perm : (s.scene.cell (R.vertex j)).stations.Perm ([u] ++ l ++ rest) := by
    rw [here]
    exact List.perm_middle
  refine ⟨⟨.single (.perm _ _ _ perm), valid.perm _ _ perm, ?_, Outside.put _ (Set.mem_range_self j) _⟩, ?_⟩
  · exact h.edit j ⟨(s.scene.cell (R.vertex j)).ports, u :: (l ++ rest)⟩ _ rfl (.cons hu (List.rel_append hl ht)) s.expired
  · intro f hf
    have e := s.scene.rotate (P := p.P) (R.vertex j) f hf l [u] rest (by simpa using here)
    have ha : sumA [u] = v.a := by simp [sumA, hu.left]
    have hb : sumB [u] = v.b := by simp [sumB, hu.right]
    rw [match_a hl, match_b hl, ha, hb] at e
    funext x
    unfold observe
    rw [funext e, trace_mul]
    rfl

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Resuming a move or stopping at a collector -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {m : Job F r t J L K N} {p : Params} {ν : ℕ → K}

def Script.Resumes (f : Script F r t J L K N) (p : Params) (a : Record F r t J L K N) (v : J) : Prop :=
  ∀ (w : World p a) (c : w.s.Ct) (u : w.s.St), w.s.scene.cell (w.R.vertex v) = c.insert u →
    (∀ z ∈ c.stations, idle w.allowed (w.R.vertex v) z) →
    (∀ k, k ≠ w.R.vertex v → ∀ z ∈ (w.s.scene.cell k).stations, idle w.allowed k z) →
    f.Executes p.P p.g p.H p.U w.R w.β w.s w.allowed (w.s.value p.P)

theorem Job.Subtasks.resume (rec : m.Subtasks p ν) (a : Record F r t J L K N) (v : J)
    (x : Entry F r t K N) (xs : List (Entry F r t K N)) (n : ℕ)
    (row : a.rows v = x::xs) (role : x.role = .active n ∨ x.role = .collector) (hn : n ≤ p.U)
    (safe : Covers a.ports v (p.U - n)) (decr : (p.U - n) * (p.M + 1) + xs.length < m.fuel p) :
    ∃ f : Script F r t J L K N, f.Ordered ν n p.U ∧
      Fintype.card f.I ≤ p.limit F ^ (m.fuel p - 1) ∧ f.Resumes p a v := by
  rcases role with ha|hc
  · let j : Job F r t J L K N := ⟨a, v, x, xs, n, row, ha⟩
    obtain ⟨f, hf, hc, he⟩ := rec j decr hn safe
    have hd : j.fuel p ≤ m.fuel p - 1 := Nat.le_pred_of_lt decr
    exact ⟨f, hf, hc.trans (Nat.pow_le_pow_right (p.limit_pos F) hd), fun w c u hv h₁ h₂ => he ⟨w, c, u, hv, h₁, h₂⟩⟩
  refine ⟨Script.pure a, Script.ordered_pure _ hn, by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _, fun w c u hv h₁ h₂ => ?_⟩
  have h := w.match'.rows v
  rw [hv, row] at h
  have hrole := (List.forall₂_cons.mp h).1.role.trans hc
  have closed : Calm w.s ∧ pending w.s ⊆ w.allowed := by
    apply idle_done
    intro i z hz
    by_cases e : i = w.R.vertex v
    · subst i; rw [hv] at hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp [idle, hrole, Role.clock]
      · exact h₁ z hz
    · exact h₂ i e z hz
  exact Script.executes_pure (.refl w.match' w.valid) closed.1 closed.2

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # A uniform fusion script -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

def Job.test (m : Job F r t J L K N) (P : ℕ) (z : F) (j : ℤ) : Test F r t :=
  coefficient P (powered P m.A) m.B z j

def Job.evalAt (m : Job F r t J L K N) (p : Params) (z : F) (j : ℤ) (q : Task m p) :=
  q.s.observe p.P (q.R.vertex m.v) (m.test p.P z j)

def Job.pairs (m : Job F r t J L K N) (P : ℕ) (u : Entry F r t K N) (j : ℤ) :=
  (Motion.pairs P m.d m.e j).filter
    (fun i => 0 ≤ fusedEnergy u.a m.x.a i.1 ∧ 0 ≤ fusedEnergy u.b m.x.b i.2)

private theorem Task.prepare (q : Task m p) (a : q.s.St) (c : q.s.Ct)
    (ha : a ∈ q.rest.stations) (he : q.rest.positions.Perm (a.pos :: c.positions))
    (hc : c.inserts ⊆ q.rest.inserts) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) :
      let A := powered p.P m.A
      let B := m.B
      a.pos ^ p.P ∈ A ∧ a.pos ∈ B ∧ q.mover.pos ^ p.P ∉ A ∧ q.mover.pos ∉ B ∧
        c.Fixed p.P (A.erase (a.pos ^ p.P)) (B.erase a.pos) := by
  rw [← q.sites, ← q.inserts, hP]
  have hv := q.move.distinct q.valid
  have ht : a.pos ∉ c.sites := fun h =>
    (List.nodup_cons.mp (he.nodup_iff.mp hv.1)).1 (List.mem_toFinset.mp h)
  have hs : c.sites ⊆ q.rest.sites := fun i hi =>
    List.mem_toFinset.mpr (he.mem_iff.mpr (.tail _ (List.mem_toFinset.mp hi)))
  have hb := q.rest.mem_inserts ha
  exact ⟨mem_image_of_mem _ (q.rest.inserts_sub hb), hb, (powered_iff _ _ _ _).not.mpr hv.2,
    fun h => hv.2 (q.rest.inserts_sub h), c.fixed_erase d l a.pos ht _ _ hs
      (fun i hi => mem_erase.mpr ⟨fun h => ht (h ▸ c.inserts_sub hi), hc hi⟩)⟩

theorem Job.absorb (q₀ : Task m p) (rec : m.Subtasks p ν) (hn : m.n ≤ p.U) (safe : Covers m.a.ports m.v (p.U - m.n))
    (a : Entry F r t K N) (ha : a ∈ m.tail) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (j : ℤ) (hj : j ≤ if a.role = .collector then (p.g * m.threshold p : ℕ) else 0) :
    m.Solvable p ν (m.evalAt p a.pos j) := by
  obtain ⟨ls, rs, hxs⟩ := List.append_of_mem ha
  let I := m.pairs p.P a j
  let M (i : I) := m.a.edit m.v (a.merge m.x i.val :: (ls ++ rs))
  have cont (i : I) : ∃ f : Script F r t J L K N, f.Ordered ν m.n p.U ∧
      Fintype.card f.I ≤ p.limit F ^ (m.fuel p - 1) ∧ f.Resumes p (M i) m.v := by
    refine rec.resume _ _ (a.merge m.x i.val) (ls ++ rs) _ (by simp [M, Record.edit]) ?_ hn safe ?_
    · simp only [Entry.merge, m.active]; split_ifs <;> simp
    · simp only [fuel, hxs, List.length_append, List.length_cons]; omega
  choose f hf hc hg using cont
  have size : Fintype.card I ≤ p.fan F := by
    have bound : j ≤ (p.g * (p.P * p.D + p.D + 2 * p.P * p.H) : ℕ) := by
      have ht := q₀.move.threshold_le (H := p.H) (P := p.P) (q₀.room _ .refl)
      change m.threshold p ≤ _ at ht
      have := Nat.mul_le_mul_left p.g ht
      split_ifs at hj <;> omega
    obtain ⟨hA, hB⟩ := (q₀.s.scene.cell (q₀.R.vertex m.v)).order_bounds q₀.s.scene.level
      (q₀.room _ .refl _).2
    rw [q₀.orderA] at hA
    rw [q₀.orderB] at hB
    rw [Fintype.card_coe]
    refine (card_filter_le _ _).trans ((pairs_card hA hB bound).trans ?_)
    unfold Params.fan width
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  let sig := rotSign (m.x::ls) a
  let res := Script.sum (fun _ : I => (1 : F)) f
  refine ⟨res.times sig, Script.ordered_sum (fun _ : I => (1 : F)) f hf,
    (Script.card_sum (fun _ : I => (1 : F)) f hc).trans (Nat.mul_le_mul_right _ size), fun q => ?_⟩
  let v := q.R.vertex m.v
  let b := q.mover
  obtain ⟨xs, ys, u, er, hl, hu, hr⟩ := split_match (hxs ▸ q.rows.2)
  let c : q.s.Ct := ⟨q.rest.ports, xs++ys⟩
  let s := q.s.reord v (b::xs) [u] ys
  have here : (q.s.scene.cell v).stations = (b::xs) ++ u :: ys := by simp [v, b, q.here, Cell.insert, er]
  obtain ⟨upd, eqn⟩ := q.match'.rotate (p := p) q.valid m.v (b::xs) ys u (m.x::ls) rs a here
    (.cons q.rows.1 hl) hr hu
  have loc : s.scene.cell v = (c.insert b).insert u := by simp [s, reord, put, Scene.put, v, q.here, Cell.insert, c]
  have moved : b.label.role = .active m.n := q.rows.1.role.trans m.active
  have other (w) (h : w ≠ v) : s.scene.cell w = q.s.scene.cell w := by
    simp [s, reord, put, Scene.put, h]
  have idle' : ∀ w ∈ u :: c.stations, idle q.allowed v w := by
    intro w hw
    apply q.others
    rw [er]; exact List.perm_middle.mem_iff.mpr hw
  have ready : s.Ready v (u :: c.stations) := by
    refine ⟨fun w h => (idle' w h).1, fun w hw z hz => ?_⟩
    rw [other _ hw] at hz
    exact (q.away _ hw _ hz).1
  have hperm : q.rest.positions.Perm (u.pos :: c.positions) := by
    simp only [Cell.positions, er, c, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact List.perm_middle
  have hm : u ∈ q.rest.stations := by rw [er]; simp
  have hc : c.inserts ⊆ q.rest.inserts := by
    simp only [Cell.inserts, c, er, List.map_append, List.map_cons, List.toFinset_append, List.toFinset_cons]
    exact union_subset_union Subset.rfl (subset_insert _ _)
  obtain ⟨HA, HB, HA', HB', fixed⟩ := q.prepare _ _ hm hperm hc d l hP
  have eA : (s.scene.cell v).orderA s.scene.level = m.d := by
    rw [← q.orderA, loc, q.here]
    simp only [Cell.orderA, s, reord, put, Scene.put, Cell.insert, c, er, sumA, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, b]
    omega
  have eB : (s.scene.cell v).orderB = m.e := by
    rw [← q.orderB, loc, q.here]
    simp only [Cell.orderB, s, reord, put, Scene.put, Cell.insert, c, er, sumB, List.map_cons, List.sum_cons, List.map_append, List.sum_append, b]
    omega
  let U (i : I) := mergeAt u b (u.label.join b.label) i.val
  let Q (i : I) := s.put v (c.insert (U i))
  have pairs : merges p.P u b ((s.scene.cell v).orderA s.scene.level) (s.scene.cell v).orderB j = I := by
    rw [eA, eB]
    simp only [I, merges, Job.pairs, hu.left, hu.right, b, q.rows.1.left, q.rows.1.right]
  have update (i : I) : Update p.P p.g p.H p.U q.R q.β q.β s (Q i) (M i) [] := by
    have hb : j ≤ if u.label.role = .collector then (p.g * (energyOf p.P b + 2 * p.P * p.H) : ℕ) else 0 := by
      rw [hu.role]; exact hj
    have hstep : s.Step p.P p.g p.H p.U (Q i) :=
      .merge _ _ _ _ _ _ loc moved ready _ _ (by erw [pairs]; exact i.property) hb
    refine ⟨.single hstep, upd.valid.merge v c u b _ loc moved ready i.val, ?_, Outside.put _ (Set.mem_range_self m.v) _⟩
    have step := upd.match'.edit m.v (c.insert (U i)) (a.merge m.x i.val :: (ls++rs))
      (by rw [loc]; rfl) (.cons (hu.merge q.rows.1 (by rw [moved]; simp) _) (List.rel_append hl hr)) s.expired
    simp only [Record.edit, Function.update_idem] at step
    exact step
  have branch (i : I) : (f i).Executes p.P p.g p.H p.U q.R q.β s q.allowed ((Q i).value p.P) := by
    let w := (q.toWorld.next upd).next (update i)
    have e : (Q i).scene.cell v = c.insert (U i) := by
      simp only [Q, put, Scene.put]
      erw [Function.update_self]
    have away z (hz : z ≠ v) : (Q i).scene.cell z = q.s.scene.cell z := by
      exact (Function.update_of_ne hz (c.insert (U i)) s.scene.cell).trans (other z hz)
    have h := hg i w c (U i) e (fun x hx => idle' x (.tail _ hx)) (by
      intro z hz y hy
      change y ∈ ((Q i).scene.cell z).stations at hy
      rw [away z hz] at hy
      exact q.away _ hz _ hy)
    exact h.prior (update i)
  have value : s.observe p.P v (m.test p.P a.pos j) = fun x => ∑ i : I, (1 : F) * (Q i).value p.P x := by
    have e := s.scene.merge d l v c u b loc (u.label.join b.label) _ _
      (by rwa [← hP]) HB (by rwa [← hP]) HB' (by rwa [← hP]) j
    rw [← hP] at e
    dsimp only at e
    erw [pairs, hu.pos] at e
    funext x
    unfold observe Job.test
    rw [funext e, trace_sum]
    simp only [one_mul]
    rfl
  have h := Script.executes_sum (fun _ : I => (1 : F)) f _ branch
  rw [← value] at h
  change (res.times sig).Executes _ _ _ _ _ _ _ _ (q.s.observe _ _ _)
  rw [eqn (m.test p.P a.pos j) (coefficient_signed _ _ _ _ _)]
  exact (h.prior upd).times _

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Crossing a seam inside a common local script -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local.Gate

open Finset Motion Stage Function
open scoped Classical
variable {F J L K N : Type} [Field F] [Fintype F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

variable (G : Gate m)

def result (P : ℕ) (key : K) (j : ℤ) (i : G.indices P j) :=
  m.a.cross m.v G.w G.i m.x key i.2.1.val (G.root P i.2.2.2) i.height i.2.2.1.val

variable (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) (hF : p.M * (2 * p.D + 1) < Fintype.card F)
  (j : ℤ) (hj : m.threshold p ≤ -j)

def out (q : Task m p) (i : G.indices p.P j) := q.s.advance (G.path d l hP hF j hj q)
  (q.R.vertex m.v) (q.R.vertex G.w) (q.R.edge G.i) (G.near q) (G.far q) (lowering F r) i

theorem enact (q : Task m p) (hn : m.n < p.U) (k : K) (i : G.indices p.P j) :
    Update p.P p.g p.H p.U q.R q.β (allocate q.β q.s.hidden.length k) q.s
      (G.out d l hP hF j hj q i) (G.result p.P k j i) [(k, m.x.b)] := by
  let a := G.path d l hP hF j hj q
  have ha : q.mover.label.role = .active m.n := q.rows.1.role.trans m.active
  have hv : q.s.scene.cell (q.R.vertex m.v) = ((G.near q).plug (q.R.edge G.i) a.z).insert q.mover := by
    change _ = ((G.near q).plug _ G.z).insert _
    rw [G.near_eq, q.here]
  have hw := (G.far_eq q).symm
  have ne := q.R.vertex.injective.ne G.ne
  have step : q.s.Step p.P p.g p.H p.U (G.out d l hP hF j hj q i) :=
    .cross _ _ _ _ _ _ _ a _ i m.n hv hw ne (q.match'.level G.i) rfl ha hn q.move.ready rfl
  have fresh₁ : i.2.1.val ∉ ((G.near q).plug (q.R.edge G.i) G.z).positions := by
    rw [G.near_eq]
    intro h
    have h' : i.2.1.val ∈ q.rest.sites := List.mem_toFinset.mpr h
    rw [q.sites] at h'
    exact (mem_sdiff.mp i.2.1.property).2 h'
  have fresh₂ : G.root p.P i.2.2.2 ∉ ((G.far q).plug (q.R.edge G.i) G.y).positions := by
    rw [G.far_eq]
    intro h
    have h' : G.root p.P i.2.2.2 ∈ (q.s.scene.cell (q.R.vertex G.w)).sites := List.mem_toFinset.mpr h
    rw [q.match'.sites] at h'
    exact (mem_sdiff.mp (mem_image.mp i.2.2.2.property).choose_spec.1).2 h'
  exact ⟨.single step,
    q.valid.advance _ _ _ _ _ _ a _ i m.n hv hw ne ha hn q.move.ready fresh₁ fresh₂,
    q.match'.advance a _ _ _ _ _ i m.x k hv hw G.ne (by rw [m.row]; rfl) (by rw [ha]; simp),
    Outside.advance a (Set.mem_range_self m.v) (Set.mem_range_self G.w) (Set.mem_range_self G.i)
      _ _ _ i k⟩

theorem follows (q : Task m p) (hn : m.n < p.U) (k : K) (i : G.indices p.P j)
    (S : Script F r t J L K N) (hS : S.Resumes p (G.result p.P k j i) G.w) :
    q.executes (S.prepend [(k, m.x.b)]) ((G.out d l hP hF j hj q i).value p.P) := by
  let a := G.path d l hP hF j hj q
  let u := G.enact d l hP hF j hj q hn k i
  let w := q.toWorld.next u
  let z := G.out d l hP hF j hj q i
  let v := q.R.vertex G.w
  let c : z.Ct := (q.s.scene.cell v).pull Prod.fst id
  let arrives := a.arrives (q.mover.label.take q.s.hidden.length) (lowering F r) i
  have he : z.scene.cell v = c.insert arrives := by
    simp only [z, out, v, Stage.advance, Scene.crossed, update_self, Passage.right]
    change (((G.far q).plug _ G.y).pull Prod.fst id).insert _ = _
    rw [G.far_eq]; rfl
  have hi : ∀ x ∈ c.stations, idle q.allowed v x := by
    intro x hx
    obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
    exact q.away _ (q.R.vertex.injective.ne G.ne.symm) x hxin
  have other : ∀ j, j ≠ v → ∀ x ∈ (z.scene.cell j).stations, idle q.allowed j x := by
    intro y hy x hx
    change y ≠ q.R.vertex G.w at hy
    simp only [z, out, Stage.advance, Scene.crossed, update_of_ne hy] at hx
    by_cases h : y = q.R.vertex m.v
    · subst y
      rw [update_self] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨rfl, fun _ h => by cases h⟩
      · obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
        exact q.others x hxin
    rw [update_of_ne h] at hx
    obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
    exact q.away y h x hxin
  exact (hS w c arrives he hi other).before u

theorem value (q w : Task m p) :
    m.evalAt p G.z j q = fun x =>
      ∑ i : G.indices p.P j, (G.path d l hP hF j hj w).signed w.s.scene.level (G.near w) (G.far w) d l hP i *
        (G.out d l hP hF j hj q i).value p.P x := by
  let a := G.path d l hP hF j hj q
  have hv : q.s.scene.cell (q.R.vertex m.v) = ((G.near q).plug (q.R.edge G.i) a.z).insert q.mover := by
    change _ = ((G.near q).plug _ G.z).insert _
    rw [G.near_eq, q.here]
  obtain ⟨hl, hr, other⟩ := G.available_ports q
  have h := q.s.scene.cross a _ _ _ _ _ (Tag.leave q.s.hidden.length) (q.mover.label.take q.s.hidden.length)
    d l hP (G.fits d l hP hF j hj q) (q.R.vertex.injective.ne G.ne)
    (q.match'.level G.i) hv (G.far_eq q).symm hl hr other
  funext x
  change traceStack t x q.s.hidden (q.s.scene.observe p.P (q.R.vertex m.v) a.coeff) = _
  rw [funext h, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_mul, G.uniform d l hP hF j hj q w i]
  rfl

include hP hF hj in
theorem exit (w : Task m p) (rec : m.Subtasks p ν) (hn : m.n < p.U)
    (safe : Covers m.a.ports G.w (p.U - (m.n + 1))) :
    m.Solvable p ν (m.evalAt p G.z j) := by
  let I := G.indices p.P j
  let k := ν m.n
  let f (i : I) := (G.path d l hP hF j hj w).signed w.s.scene.level (G.near w) (G.far w) d l hP i
  obtain ⟨_, _, hnear, _, hlen⟩ := G.room w
  have decr : (p.U - (m.n + 1)) * (p.M + 1) + (m.a.rows G.w).length < m.fuel p := by
    unfold Job.fuel
    rw [show p.U - m.n = (p.U - (m.n + 1)) + 1 by omega, add_mul]
    omega
  have size : Fintype.card I ≤ p.fan F := by
    have card (s : Finset F) : s.card ≤ Nat.card F + 1 := by
      rw [Nat.card_eq_fintype_card]; exact (card_le_univ s).trans (by omega)
    apply hop_card _ _ _ _ _ _ _ (card _) (card _)
    · omega
    · omega
    · omega
  have cont (i : I) : ∃ S : Script F r t J L K N, S.Ordered ν (m.n + 1) p.U ∧
      Fintype.card S.I ≤ p.limit F ^ (m.fuel p - 1) ∧ S.Resumes p (G.result p.P k j i) G.w := by
    let x := m.x.taken k (G.root p.P i.2.2.2) i.2.2.1.val
    refine rec.resume _ _ x (m.a.rows G.w) _ ?_ ?_ (by omega) safe decr
    · simp [result, Record.cross, x]
    · exact .inl (by simp [x, Entry.taken, m.active, Role.clock])
  choose S hS hc hf using cont
  let prog i := (S i).prepend [(k, m.x.b)]
  have order (i) : (prog i).Ordered ν m.n p.U := (hS i).emit _
  refine ⟨Script.sum f prog, Script.ordered_sum f prog order,
    (Script.card_sum f prog hc).trans (Nat.mul_le_mul_right _ size), fun q => ?_⟩
  rw [G.value d l hP hF j hj q w]
  exact Script.executes_sum f prog _ (fun i => G.follows d l hP hF j hj q hn k i (S i) (hf i))

end Unification.OmegaNetworks.Sphere.Surface.Local.Gate
end

/-! # Selecting a dormant original mark by position -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params} {ν : ℕ → K}

theorem Record.select (a : Record F r t J L K N) (v : J) (z : F) (safe : Covers a.ports v p.U)
    (complete : ∀ m : Job F r t J L K N, m.n = 0 → Covers m.a.ports m.v p.U → m.Solves p ν) :
    ∃ f : Script F r t J L K N, f.Ordered ν 0 p.U ∧ f.Runs a p.P p.g p.H p.U p.M p.D v z ∧
      Fintype.card f.I ≤ p.limit F ^ ((p.U + 1) * (p.M + 1)) := by
  by_cases h : (z, Role.active 0) ∈ (a.rows v).map (fun u => (u.pos, u.role))
  swap
  · refine ⟨Script.pure a, Script.ordered_pure _ (Nat.zero_le _), ?_,
      by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _⟩
    intro V E T X _ _ R β s src dst match' _ valid _ calm
    apply Script.executes_pure (.refl match' valid) calm
    intro j hj
    refine ⟨hj, ?_⟩
    rintro rfl
    obtain ⟨u, hu, he, n, hn⟩ := hj
    have hn' := calm _ u hu
    rw [hn] at hn'
    change n = 0 at hn'
    apply h
    rw [← match_role (match'.rows v)]
    exact List.mem_map.mpr ⟨u, hu, Prod.ext he (hn.trans (by rw [hn']))⟩
  obtain ⟨e, he, hz, hn⟩ : ∃ e ∈ a.rows v, e.pos = z ∧ e.role = .active 0 := by
    simpa only [List.mem_map, Prod.mk.injEq] using h
  obtain ⟨l, b, hs⟩ := List.append_of_mem he
  let m : Job F r t J L K N :=
    ⟨a.edit v (e::(l++b)), v, e, l++b, 0, by simp [edit], hn⟩
  have bounded : m.Bounded p ν (p.limit F ^ ((p.U + 1) * (p.M + 1))) (fun q => q.s.value p.P) := by
    by_cases h : Nonempty (Task m p)
    · obtain ⟨q⟩ := h
      have e := (q.match'.rows m.v).length_eq
      rw [m.row, List.length_cons] at e
      have len := ((q.room _ .refl) (q.R.vertex m.v)).1
      simp only [Cell.positions, List.length_append, List.length_map] at len
      have lim : m.fuel p ≤ (p.U + 1) * (p.M + 1) := by
        unfold Job.fuel
        rw [show m.n = 0 from rfl, Nat.sub_zero, add_mul]
        omega
      obtain ⟨f, hf, hc, ht⟩ := complete m rfl safe
      exact ⟨f, hf, hc.trans (Nat.pow_le_pow_right (p.limit_pos F) lim), ht⟩
    · exact Job.vacuous (pow_pos (p.limit_pos F) _) (Nat.zero_le _) h _
  obtain ⟨f, hf, hh, ht⟩ := bounded
  refine ⟨f.times (rotSign l e), hf, ?_, hh⟩
  intro V E T X _ _ R β s src dst hm hl hv hroom calm
  let A := pending s \ {(R.vertex v, z)}
  let world : World p a := ⟨T, X, V, E, R, β, s, src, dst, A, hm, hl, hv, hroom⟩
  obtain ⟨xs, ys, u, here, hxs, hu, hys⟩ := split_match (hs ▸ hm.rows v)
  obtain ⟨upd, eqn⟩ := hm.rotate (p := p) hv v xs ys u l b e here hxs hys hu
  let s' := s.reord (R.vertex v) xs [u] ys
  let c : s.Ct := ⟨(s.scene.cell (R.vertex v)).ports, xs++ys⟩
  have loc : s'.scene.cell (R.vertex v) = c.insert u := by simp [s', reord, put, Scene.put, c, Cell.insert]
  have old (j : V) (x : s.St) (hx : x ∈ (s.scene.cell j).stations) (h : (j, x.pos) ≠ (R.vertex v, z)) :
      idle A j x := ⟨calm _ _ hx, fun n hn => ⟨⟨x, hx, rfl, n, hn⟩, h⟩⟩
  have rest : ∀ x ∈ c.stations, idle A (R.vertex v) x := by
    intro x hx
    apply old
    · rw [here]; exact List.perm_middle.mem_iff.mpr (.tail _ hx)
    · have hh := upd.valid.distinct (R.vertex v)
      erw [loc, Cell.positions_insert, List.nodup_cons] at hh
      intro h
      have he := (congrArg Prod.snd h).trans (hu.pos.trans hz).symm
      exact hh.1 (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, he⟩))
  have away : ∀ j, j ≠ R.vertex v → ∀ x ∈ (s'.scene.cell j).stations, idle A j x := by
    intro j hj x hx
    simp only [s', reord, put, Scene.put, update_of_ne hj] at hx
    exact old j x hx (fun h => hj (congrArg Prod.fst h))
  let q : Task m p := ⟨world.next upd, c, u, loc, rest, away⟩
  have lower : f.Executes p.P p.g p.H p.U R β s' A (s'.value p.P) := ht q
  have he := eqn forms forms_signed
  rw [observe_forms, observe_forms] at he
  rw [he]
  exact (lower.prior upd).times _

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# A bounded-radius motion script

Only a crossing changes the current cell. Every such change decreases
the remaining radius. A continued fusion consumes a stationary mark.
Together these give a bound on the number of steps independent of the
size of the ambient graph.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

abbrev Job.choices (m : Job F r t J L K N) (p : Params) (c : F) :=
  Σ z : m.A, Fin (orders m.seams c (m.order p.P) p.g (m.threshold p) z.val)

def Job.degree (m : Job F r t J L K N) (p : Params) (c : F) (i : m.choices p c) : ℤ :=
  (i.2.val : ℤ) - m.order p.P i.1.val

private theorem Task.collector (q : Task m p) :
    ∃ a ∈ m.tail, a.role = .collector := by
  obtain ⟨c, hc, h⟩ := q.move.collector q.valid
  have he : (c.pos, Role.collector) ∈ m.tail.map (fun a => (a.pos, a.role)) := by
    rw [← match_role q.rows.2]
    exact List.mem_map.mpr ⟨c, hc, by rw [h]⟩
  obtain ⟨a, ha, h⟩ := List.mem_map.mp he
  exact ⟨a, ha, congrArg Prod.snd h⟩

private theorem Task.choices_le (q : Task m p) (c : F) :
    Fintype.card (m.choices p c) ≤ p.M * window p.P p.g p.H p.D := by
  have room := q.room _ .refl
  have hd : ∀ i, m.order p.P i ≤ p.P * p.D + p.D := by
    intro i
    have e := q.move.order_le (P := p.P) room i
    change poleOrder _ ((q.s.scene.cell (q.R.vertex m.v)).orderA q.s.scene.level)
      (q.s.scene.cell (q.R.vertex m.v)).orderB q.rest.inserts i ≤ _ at e
    rw [q.orderA, q.orderB, q.inserts] at e
    exact e
  exact orders_card hd (q.move.threshold_le room) (q.sites ▸ (q.move.room room).1)

private theorem Job.interpolate (q₀ : Task m p) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (c : Entry F r t K N) (hc : c ∈ m.tail) :
    ∃ f : m.choices p c.pos → F, ∀ q : Task m p, ∀ x : q.X,
      q.s.value p.P x = ∑ i, f i * m.evalAt p i.1.val (m.degree p c.pos i) q x := by
  rcases p with ⟨P, g, H, U, M, D⟩
  change P = d ^ l at hP
  subst P
  let p : Params := ⟨d ^ l, g, H, U, M, D⟩
  have hc' : c.pos ∈ m.B := List.mem_toFinset.mpr (List.mem_map_of_mem hc)
  have hd : c.pos ∉ m.seams := by
    rw [← q₀.seams]
    exact disjoint_left.mp (q₀.rest.disjoint (q₀.move.distinct q₀.valid).1) (q₀.inserts.symm ▸ hc')
  have hg : m.seams.card ≤ g := by
    have e := q₀.layout.degree (q₀.R.vertex m.v)
    rw [Stage.ports, q₀.here] at e
    rw [← q₀.seams]
    exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans e)
  have hz : m.x.pos ∉ m.A := by rw [← q₀.sites]; exact (q₀.move.distinct q₀.valid).2
  obtain ⟨f, hf⟩ := reconstruct_cells (r := r) (t := t) d l m.d m.e m.A m.B m.seams
    subset_union_left subset_union_right c.pos (mem_union_left _ hc') hd g (m.threshold p) hg m.x.pos hz
  refine ⟨f, fun q x => ?_⟩
  let v := q.R.vertex m.v
  have st : ∀ a ∈ (q.s.scene.cell v).stations, a.pos = m.x.pos ∨ a.pos ∈ m.B := by
    rw [q.here, ← q.inserts]
    exact List.forall_mem_cons.mpr ⟨.inl rfl, fun _ h => .inr (q.rest.mem_inserts h)⟩
  have pt : ∀ i ∈ (q.s.scene.cell v).ports, i.2 ∈ m.A := by
    rw [q.here, ← q.sites]
    exact fun i h => q.rest.seams_sub (q.rest.mem_seams h)
  have e (x : Stack q.X t q.s.hidden) : q.s.scene.value p.P x = ∑ i : m.choices p c.pos,
      f i * q.s.scene.observe p.P v (m.test p.P i.1.val (m.degree p c.pos i)) x :=
    contractGraph_replace _ _ v f _ (fun h hh => hf _ _ q.orderA q.orderB st pt x h (fun i _ => hh _))
  change traceStack t x q.s.hidden (q.s.scene.value p.P) = _
  rw [funext e, trace_sum]
  exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _

variable [Fintype F]

private theorem Job.next (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (hF : p.M * (2 * p.D + 1) < Fintype.card F) (hn : m.n < p.U)
    (safe : Covers m.a.ports m.v (p.U - m.n)) (rec : m.Subtasks p ν) : m.Solves p ν := by
  by_cases real : Nonempty (Task m p)
  swap
  · exact Job.vacuous (pow_pos (p.limit_pos F) _) hn.le real _
  obtain ⟨q⟩ := real
  obtain ⟨c, hc, hc'⟩ := q.collector
  obtain ⟨f, hf⟩ := Job.interpolate q d l hP c hc
  have solve (i : m.choices p c.pos) :
      m.Solvable p ν (m.evalAt p i.1.val (m.degree p c.pos i)) := by
    let z := i.1.val
    let j := m.degree p c.pos i
    have hi : i.2.val < orders m.seams c.pos (m.order p.P) p.g (m.threshold p) z := i.2.isLt
    change m.Solvable p ν (m.evalAt p z j)
    by_cases hs : z ∈ m.seams
    · have he : (m.threshold p : ℤ) ≤ -j := by
        conv at hi => rhs; rw [orders, ite_eq_left hs]
        dsimp only [j, z, degree] at *
        omega
      obtain ⟨G, hg, h'⟩ := Gate.of_cover safe hn hs
      rw [← hg]
      exact G.exit d l hP hF _ he q rec hn h'
    conv at hi => rhs; rw [orders, ite_eq_right hs]
    by_cases ht : z = c.pos
    · rw [ite_eq_left ht] at hi
      have he : j ≤ (p.g * m.threshold p : ℕ) := by dsimp only [j, z, degree] at *; omega
      rw [ht]
      exact Job.absorb q rec hn.le safe c hc d l hP j (by rw [ite_eq_left hc']; exact he)
    rw [ite_eq_right ht] at hi
    have he : j ≤ 0 := by dsimp only [j, z, degree] at *; omega
    have hz : z ∈ m.B := (mem_union.mp i.1.property).resolve_right hs
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [← heq]
    exact Job.absorb q rec hn.le safe u hu d l hP j (by split_ifs <;> omega)
  have fuel : 0 < m.fuel p := by
    have : 0 < p.U - m.n := by omega
    unfold Job.fuel
    positivity
  obtain ⟨z, hz, hb, h⟩ := Job.combine f _ solve fuel (q.choices_le c.pos)
  exact ⟨z, hz, hb, fun q => by change q.executes z (q.s.value p.P); rw [funext (hf q)]; exact h q⟩

/-- Complete the designated move, or leave the region unchanged if its
original station was already absorbed. The script and weights do not
depend on the interpretation of local indices in the ambient graph. -/
theorem Record.run (a : Record F r t J L K N) (p l : ℕ) [ExpChar F p] (g H U M D : ℕ)
    (hF : M * (2 * D + 1) < Fintype.card F) (v : J) (z : F) (ν : ℕ → K) (safe : Covers a.ports v U) :
    ∃ q : Script F r t J L K N, q.Ordered ν 0 U ∧ q.Runs a (p ^ l) g H U M D v z ∧
      Fintype.card q.I ≤ breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) := by
  let P : Params := ⟨p ^ l, g, H, U, M, D⟩
  have go (m : Job F r t J L K N) (hn : m.n ≤ U) (hc : Covers m.a.ports m.v (U - m.n)) :
      m.Solves P ν := by
    induction h : m.fuel P using Nat.strong_induction_on generalizing m with
    | ind n ih =>
      by_cases he : m.n = U
      · exact Job.expire he
      apply Job.next p l rfl hF (lt_of_le_of_ne hn he) hc
      intro q he hn' safe'
      exact ih _ (he.trans_eq h) q hn' safe' rfl
  exact a.select (p := P) v z safe (fun m he h => go m (by omega) (by simpa [he] using h))

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Restricting a named surface record to a local region -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open scoped Classical
variable {F T V E X J L K N J' L' : Type} {r t : ℕ}
  (R : Reference J L N V E T X)

def Reference.region (vertex : J' ↪ V) (edge : L' ↪ E) : Reference J' L' N V E T X :=
  ⟨vertex, edge, R.name, R.key, R.ext, R.empty⟩

def Reference.world := R.region (.refl V) (.refl E)

variable {R} {R' : Reference J' L' N V E T X} {β : V ⊕ ℕ → K}
  {s : Stage F r t T V E X}

theorem Represents.change {u : s.St} {a : Entry F r t K N}
    (h : Represents R β s.hidden u a)
    (hk : R.key = R'.key) (hn : R.name = R'.name) (he : R.ext = R'.ext) :
    Represents R' β s.hidden u a :=
  ⟨h.pos, h.left, h.right, h.role, hn ▸ h.name, h.named, h.known, he ▸ hk ▸ h.label⟩

structure View (G : Record F r t V E K N) (f : J ↪ V) (g : L ↪ E)
    (a : Record F r t J L K N) : Prop where
  rows : ∀ i, G.rows (f i) = a.rows i
  ports : ∀ i, G.ports (f i) = (a.ports i).map (Prod.map g id)
  level : ∀ j, G.level (g j) = a.level j
  footprint : ∀ i, G.footprint (f i) = a.footprint i

variable {G : Record F r t V E K N} {a : Record F r t J L K N}

theorem Matches.view (h : Matches R'.world β s G)
    (v : View G R.vertex R.edge a)
    (hk : R'.key = R.key) (hn : R'.name = R.name) (he : R'.ext = R.ext) :
    Matches R β s a := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => h.known (R.vertex i)⟩
  · rw [← v.rows]
    exact (h.rows (R.vertex i)).imp fun u _ h => h.change (s := s) hk hn he
  · rw [← v.ports]
    have hc := h.ports (R.vertex i)
    change _ = (G.ports (R.vertex i)).map id at hc
    rwa [List.map_id] at hc
  · exact (h.level _).trans (v.level _)
  · exact (h.footprint _).trans (v.footprint _)

theorem View.unique {f : J ↪ V} {g : L ↪ E} {b : Record F r t J L K N}
    (h : View G f g a) (i : View G f g b) : a = b := by
  obtain ⟨ar, ap, al, af⟩ := a
  obtain ⟨br, bp, bl, bf⟩ := b
  congr 1
  · exact funext fun j => (h.rows j).symm.trans (i.rows j)
  · funext j
    exact (g.injective.prodMap Function.injective_id).list_map ((h.ports j).symm.trans (i.ports j))
  · exact funext fun j => (h.level j).symm.trans (i.level j)
  · exact funext fun j => (h.footprint j).symm.trans (i.footprint j)

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# Independent scripts on disjoint regions

A wave of local scripts acts by a product of its kernels. Sequential
execution proves this identity, allocating fresh keys in command order.
Each command's output is unaffected by the other commands.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local
open Finset
open scoped Classical

structure Command (F : Type) [Field F] (r t : ℕ) (T V E X K N : Type)
    (P g H U M D : ℕ) (key : V → X → ℕ) where
  vertices : Type
  edges : Type
  ref : Reference vertices edges N V E T X
  shared : ref.key = key
  input : Record F r t vertices edges K N
  action : Script F r t vertices edges K N
  start : vertices
  pos : F
  runs : action.Runs input P g H U M D start pos

variable {F T V E X K N : Type} [Field F] {r t P g H U M D n : ℕ}
  {key : V → X → ℕ} {src dst : E → V}

local notation "Cmd" => Command F r t T V E X K N P g H U M D key
local notation "St" => Stage F r t T V E X

def Command.target (c : Cmd) := (c.ref.vertex c.start, c.pos)

omit [Field F] in
theorem Outside.rekey {B : Set V} {A : Set E} {a b : St} {β γ : V ⊕ ℕ → K}
    {add : List (K × ℕ)} {left right : V → X → ℕ}
    (h : Outside B A left a b β γ add) (he : left = right) : Outside B A right a b β γ add :=
  he ▸ h

namespace Wave

variable (C : Fin n → Command F r t T V E X K N P g H U M D key)

def vertices : Set V := {v | ∃ i, v ∈ Set.range (C i).ref.vertex}
def edges : Set E := {v | ∃ i, v ∈ Set.range (C i).ref.edge}

structure Separate : Prop where
  vertex : ∀ i j, i ≠ j → Disjoint (Set.range (C i).ref.vertex) (Set.range (C j).ref.vertex)
  edge : ∀ i j, i ≠ j → Disjoint (Set.range (C i).ref.edge) (Set.range (C j).ref.edge)

abbrev Index : Type := ∀ i, (C i).action.I

def fresh (a : Index C) := (List.ofFn fun i => (C i).action.fresh (a i)).flatten

/-- Witnesses where each fresh key was created, in command order. -/
def Execution : {n : ℕ} → (C : Fin n → Cmd) → Index C →
    St → St → (V ⊕ ℕ → K) → (V ⊕ ℕ → K) → Prop
  | 0, _, _, s, q, β, γ => s = q ∧ β = γ
  | _ + 1, C, a, s, q, β, γ =>
      ∃ p β', Update P g H U (C 0).ref β β' s p ((C 0).action.result (a 0))
          ((C 0).action.fresh (a 0)) ∧ Execution (Fin.tail C) (Fin.tail a) p q β' γ

structure Finish (s q : St) (β γ : V ⊕ ℕ → K) (a : Index C) : Prop where
  history : Execution C a s q β γ
  reach : s.Reach P g H U q
  valid : q.Valid U
  calm : Calm q
  pending : Local.pending q ⊆ Local.pending s \ Set.range (Command.target ∘ C)
  outside : Outside (vertices C) (edges C) key s q β γ (fresh C a)
  result : ∀ i, Matches (C i).ref γ q ((C i).action.result (a i))

private theorem layout_of_reach {s q : St} (h : s.Reach P g H U q) (hl : s.Layout src dst g) :
    q.Layout src dst g := by
  induction h with
  | refl => exact hl
  | tail _ step ih => exact step.layout ih

variable [Fintype V] [Fintype E]

/-- Local results, scalar weights and independently chosen indices work
simultaneously for all values of the ordinary parameters. -/
theorem execute (h : Separate C) (s : St) (β : V ⊕ ℕ → K)
    (hin : ∀ i, Matches (C i).ref β s (C i).input) (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : ∀ q, s.Reach P g H U q → q.Room M D) (hc : Calm s) :
    ∃ (q : Index C → St) (γ : Index C → V ⊕ ℕ → K),
      (∀ a, Finish C s (q a) β (γ a) a) ∧
      ∀ x, s.value P x = ∑ a, (∏ i, (C i).action.weight (a i)) * (q a).value P x := by
  induction n generalizing s β with
  | zero =>
    refine ⟨fun _ => s, fun _ => β, fun a => ?_, by simp⟩
    refine ⟨⟨rfl, rfl⟩, .refl, hv, hc, by simp, ?_, fun i => i.elim0⟩
    simp only [fresh, List.ofFn_zero, List.flatten_nil]
    exact ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
      id, fun _ => rfl, fun _ _ _ => rfl, fun i _ => ((s.scene.cell i).pull_id).symm⟩
  | succ n ih =>
    let B := C 0
    let R := Fin.tail C
    obtain ⟨p, γ, hp, eq⟩ := B.runs B.ref β s src dst (hin 0) hl hv hr hc
    have hs : Separate R :=
      ⟨fun i j hn => h.vertex _ _ (Fin.succ_injective _ |>.ne hn),
        fun i j hn => h.edge _ _ (Fin.succ_injective _ |>.ne hn)⟩
    have he (j : B.action.I) (i : Fin n) : Matches (R i).ref (γ j) (p j) (R i).input := by
      have out := (hp j).1.outside.rekey (B.shared.trans (R i).shared.symm)
      apply (hin i.succ).outside out
      · exact fun v => Set.disjoint_left.mp (h.vertex i.succ 0 (Fin.succ_ne_zero _)) ⟨v, rfl⟩
      · exact fun e => Set.disjoint_left.mp (h.edge i.succ 0 (Fin.succ_ne_zero _)) ⟨e, rfl⟩
    have run (j : B.action.I) :=
      ih R hs (p j) (γ j) (he j) (layout_of_reach (hp j).1.reach hl) (hp j).1.valid
        (fun y hy => hr y ((hp j).1.reach.trans hy)) (hp j).2.1
    choose q δ hq hval using run
    refine ⟨fun a => q (a 0) (Fin.tail a), fun a => δ (a 0) (Fin.tail a), ?_, ?_⟩
    · intro a
      obtain ⟨h₁, _, pending₁⟩ := hp (a 0)
      have h₂ := hq (a 0) (Fin.tail a)
      refine ⟨⟨_, _, h₁, h₂.history⟩, h₁.reach.trans h₂.reach, h₂.valid, h₂.calm, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hx, hrest⟩ := h₂.pending hx
        obtain ⟨hx, hhead⟩ := pending₁ hx
        refine ⟨hx, ?_⟩
        rintro ⟨i, rfl⟩
        induction i using Fin.cases with
        | zero => exact hhead rfl
        | succ i => exact hrest ⟨i, rfl⟩
      · have a₁ := h₁.outside.mono (B' := vertices C) (A' := edges C)
          (fun _ h => ⟨0, h⟩) (fun _ h => ⟨0, h⟩)
        rw [B.shared] at a₁
        have a₂ := h₂.outside.mono (B' := vertices C) (A' := edges C)
          (fun _ ⟨i, h⟩ => ⟨i.succ, h⟩) (fun _ ⟨i, h⟩ => ⟨i.succ, h⟩)
        rw [fresh, List.ofFn_succ, List.flatten_cons]
        exact a₁.trans a₂
      · intro i
        induction i using Fin.cases with
        | zero =>
          have out := h₂.outside.rekey B.shared.symm
          apply h₁.match'.outside out
          · rintro v ⟨i, hi⟩
            exact Set.disjoint_left.mp (h.vertex i.succ 0 (Fin.succ_ne_zero _)) hi ⟨v, rfl⟩
          · rintro e ⟨i, hi⟩
            exact Set.disjoint_left.mp (h.edge i.succ 0 (Fin.succ_ne_zero _)) hi ⟨e, rfl⟩
        | succ i => exact h₂.result i
    · intro x
      rw [eq x, ← (Fin.consEquiv (fun i => (C i).action.I)).sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro j _
      rw [hval, mul_sum]
      apply sum_congr rfl
      intro l _
      simp only [show Fin.consEquiv (fun i => (C i).action.I) (j, l) = Fin.cons j l from rfl,
        Fin.prod_univ_succ, mul_assoc]
      rfl

end Wave
end Unification.OmegaNetworks.Sphere.Surface.Local
end

section
/-!
# A key stays local in a wave

Every ordinary key seen after a wave was either already present
within the same region or created there. New addresses in each
script correspond to a consecutive interval in the global stack.
-/

namespace Unification.OmegaNetworks.Sphere.Surface.Local
open scoped Classical
variable {F T V E X K N J L : Type} [Field F] {r t P g H U M D n : ℕ}
  {key : V → X → ℕ} {β γ : V ⊕ ℕ → K}
  {s q : Stage F r t T V E X} {R : Reference J L N V E T X} {a : Record F r t J L K N}
  {f : List (K × ℕ)} {B : Set V} {A : Set E}

def Known (s : Stage F r t T V E X) := ∀ v j, j ∈ s.footprint v → available s.hidden.length j

private theorem Update.known (h : Update P g H U R β γ s q a f) (hs : Known s) : Known q := by
  intro v j hj
  by_cases hv : v ∈ Set.range R.vertex
  · obtain ⟨i, rfl⟩ := hv
    exact h.match'.known i j hj
  · exact h.outside.known j (hs v j (by rwa [h.outside.footprint v hv] at hj))

/-- The energy stored at a natural-number key. -/
def degree (ns : List ℕ) : V ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr i => (ns.reverse[i]?).getD 0

omit [Field F] in
theorem Outside.degree_old (h : Outside B A key s q β γ f) {j : V ⊕ ℕ}
    (hj : available s.hidden.length j) : degree q.hidden j = degree s.hidden j := by
  cases j with
  | inl => rfl
  | inr i =>
    change i < s.hidden.length at hj
    simp only [degree, h.history, List.reverse_append, List.reverse_reverse]
    rw [List.getElem?_append_left (by simpa using hj)]

omit [Field F] in
private theorem Outside.degree_new (h : Outside B A key s q β γ f) (i : Fin f.length) :
    degree q.hidden (.inr (s.hidden.length + i.val) : V ⊕ ℕ) = (f.get i).2 := by
  simp only [degree, h.history, List.reverse_append, List.reverse_reverse]
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem Update.fresh {j : V ⊕ ℕ} (h : Update P g H U R β γ s q a f)
    (hold : ¬ available s.hidden.length j) (hnew : available q.hidden.length j) :
    ∃ i : Fin f.length, j = .inr (s.hidden.length + i.val) ∧
      (γ j, degree q.hidden j) = f.get i := by
  cases j with
  | inl => exact (hold trivial).elim
  | inr j =>
    simp only [available, h.outside.length] at hold hnew
    let i : Fin f.length := ⟨j - s.hidden.length, by omega⟩
    have hi : j = s.hidden.length + i.val := by dsimp [i]; omega
    refine ⟨i, congrArg _ hi, ?_⟩
    rw [hi, h.outside.new, h.outside.degree_new]

namespace Wave

variable {C : Fin n → Command F r t T V E X K N P g H U M D key} {a : Index C}

def Together (C : Fin n → Command F r t T V E X K N P g H U M D key) (v w : V) :=
  v = w ∨ ∃ i, v ∈ Set.range (C i).ref.vertex ∧ w ∈ Set.range (C i).ref.vertex

/-- Each key present in a region has an old origin in that same region
or a fresh origin in the script for it. The offset is common to all
keys introduced by any one script. -/
def Origins (C : Fin n → Command F r t T V E X K N P g H U M D key) (a : Index C)
    (s q : Stage F r t T V E X) (β γ : V ⊕ ℕ → K) : Prop :=
  ∃ offset : Fin n → ℕ, ∀ v j, j ∈ q.footprint v →
    (∃ w, Together C v w ∧ j ∈ s.footprint w ∧ γ j = β j ∧ degree q.hidden j = degree s.hidden j) ∨
    ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ k : Fin ((C i).action.fresh (a i)).length,
      j = .inr (offset i + k.val) ∧ (γ j, degree q.hidden j) = ((C i).action.fresh (a i)).get k

theorem Execution.origins {keys : V → X → X → Prop} {ext : T → X → X → Prop}
    (h : Execution C a s q β γ) (sep : Separate C) (ctrl : s.Controls keys ext)
    (known : Known s) : Origins C a s q β γ := by
  induction n generalizing s β with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Fin.elim0, fun v j hj => .inl ⟨v, .inl rfl, hj, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨p, δ, head, tail⟩ := h
    have sep' : Separate (Fin.tail C) :=
      ⟨fun i j hn => sep.vertex _ _ ((Fin.succ_injective _).ne hn),
        fun i j hn => sep.edge _ _ ((Fin.succ_injective _).ne hn)⟩
    obtain ⟨offset, h₁⟩ := ih tail sep' (head.reach.controls ctrl) (head.known known)
    refine ⟨Fin.cons s.hidden.length offset, fun v j hj => ?_⟩
    rcases h₁ v j hj with ⟨w, hvw, hw, hγ, he⟩|⟨i, hv, k, hj, hγ⟩
    · rcases hvw with rfl|⟨i, hv, hw'⟩
      · rcases head.outside.origin head.reach ctrl known hw with ⟨w, hv, hj⟩|⟨hv, hj⟩
        · have ho := known w _ hj
          refine .inl ⟨w, ?_, hj, hγ.trans (head.outside.old _ ho), he.trans (head.outside.degree_old ho)⟩
          exact hv.imp_right (fun h => ⟨0, h⟩)
        · obtain ⟨k, hk, heq⟩ := head.fresh hj (head.known known _ _ hw)
          refine .inr ⟨0, hv, k, ?_, ?_⟩
          · simpa only [Fin.cons_zero] using hk
          · rw [hγ, he]; exact heq
      · have out := Set.disjoint_left.mp (sep.vertex i.succ 0 (Fin.succ_ne_zero i)) hw'
        rw [head.outside.footprint w out] at hw
        have ho := known w _ hw
        exact .inl ⟨w, .inr ⟨i.succ, hv, hw'⟩, hw, hγ.trans (head.outside.old _ ho),
          he.trans (head.outside.degree_old ho)⟩
    · exact .inr ⟨i.succ, hv, k, by simpa only [Fin.cons_succ] using hj, hγ⟩

end Wave
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# Reusing short key names

Each private selector starts with the color of its home cell. Fresh
residue names include a wave number and a crossing ordinal. An
available separation radius shrinks by twice the region diameter per
wave. Global uniqueness of the short names is unnecessary.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local
open scoped Classical
variable {F T V E X K N : Type} {r t P g H U M D n Q W : ℕ}

abbrev Stamp (Q W U : ℕ) := Fin Q × Option (Fin W × Fin (U + 1))

def created (color : V → Fin Q) (i : Fin W) (v : V) (k : ℕ) : Stamp Q W U :=
  (color v, some (i, ⟨min k U, by omega⟩))

def earlier (n : ℕ) (a : Stamp Q W U) : Prop :=
  ∀ i, a.2 = some i → i.1.val < n

theorem earlier.created (color : V → Fin Q) (i : Fin W) (v : V) (k : ℕ) :
    earlier (i.val + 1) (Local.created (U := U) color i v k) := by
  rintro _ h
  cases Option.some.inj h
  exact Nat.lt_succ_self _

theorem earlier.ne_created (color : V → Fin Q) (i : Fin W) {s : Stamp Q W U}
    (h : earlier i.val s) (v : V) (k : ℕ) : s ≠ Local.created color i v k := by
  rintro rfl
  exact Nat.lt_irrefl _ (h _ rfl)

def Distinct (near : V → V → Prop) (s : Stage F r t T V E X) (β : V ⊕ ℕ → K) : Prop :=
  ∀ v w, near v w → ∀ j ∈ s.footprint v, ∀ k ∈ s.footprint w, β j = β k → j = k

structure Clean (near : V → V → Prop) (s : Stage F r t T V E X)
    (β : V ⊕ ℕ → Stamp Q W U) (i : ℕ) : Prop where
  distinct : Distinct near s β
  old : ∀ v j, j ∈ s.footprint v → earlier i (β j)

namespace Wave
variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key} {a : Index C}

theorem Origins.clean (h : Origins C a s q β γ)
    {outer inner : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean outer s β wave.val)
    (unique : ∀ v w, outer v w → color v = color w → v = w)
    (room : ∀ v w v' w', inner v w → Together C v v' → Together C w w' → outer v' w')
    (root : Fin n ↪ V) (home : ∀ i, root i ∈ Set.range (C i).ref.vertex)
    (fresh : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U) :
    Clean inner q γ (wave.val + 1) := by
  obtain ⟨o, ho⟩ := h
  have from_key (v j) (hj : j ∈ q.footprint v) :
      (∃ w, Together C v w ∧ j ∈ s.footprint w ∧ γ j = β j) ∨
      ∃ i k, Together C v (root i) ∧ k < U ∧ j = .inr (o i + k) ∧
        γ j = created color wave (root i) k := by
    rcases ho v j hj with ⟨w, hw, hm, hg, _⟩ | ⟨i, hi, k, hk, hg⟩
    · exact .inl ⟨w, hw, hm, hg⟩
    · obtain ⟨hb, he⟩ := fresh i (a i)
      simp only [zero_add] at hb he
      exact .inr ⟨i, k.val, .inr ⟨i, hi, home i⟩, k.isLt.trans_le hb, hk,
        (congrArg Prod.fst hg).trans (he k)⟩
  constructor
  · intro v w hw j hj k hk he
    rcases from_key v j hj with ⟨a, ha, hb, hc⟩ | ⟨i, l, ha, hb, hi, hc⟩ <;>
      rcases from_key w k hk with ⟨b, ha', hb', hc'⟩ | ⟨i', l', ha', hb', hi', hc'⟩
    · exact old.distinct _ _ (room _ _ _ _ hw ha ha') _ hb _ hb' (hc.symm.trans (he.trans hc'))
    · exact (earlier.ne_created color wave (old.old _ _ hb) _ _ (hc.symm.trans (he.trans hc'))).elim
    · exact (earlier.ne_created color wave (old.old _ _ hb') _ _ (hc'.symm.trans (he.symm.trans hc))).elim
    · have e := hc.symm.trans (he.trans hc')
      have root_eq := unique _ _ (room _ _ _ _ hw ha ha') (congrArg Prod.fst e)
      have eq := root.injective root_eq
      have hval := congrArg (fun x => x.2.val) (Option.some.inj (congrArg Prod.snd e))
      change min l U = min l' U at hval
      rw [min_eq_left hb.le, min_eq_left hb'.le] at hval
      rw [hi, hi', eq, hval]
  · intro v j hj
    rcases from_key v j hj with ⟨w, _, hm, hg⟩ | ⟨i, k, _, _, _, hg⟩
    · rw [hg]
      exact fun _ he => Nat.lt_succ_of_lt (old.old _ _ hm _ he)
    · rw [hg]
      exact earlier.created _ _ _ _

end Wave
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# Updating a global record by disjoint regional scripts

A touched vertex or seam takes the data returned by its unique
region. The port list never changes. All other records pass through.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local.Wave

open scoped Classical
variable {I V A : Type} {J : I → Type}

def write (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A) : V → A :=
  Function.extend (fun t : Σ i, J i => addr t.1 t.2) (fun t => data t.1 t.2) old

theorem write_at (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A)
    (h : ∀ i j, i ≠ j → Disjoint (Set.range (addr i)) (Set.range (addr j)))
    (i : I) (v : J i) : write addr old data (addr i v) = data i v := by
  have hinj : Function.Injective (fun t : Σ i, J i => addr t.1 t.2) := by
    rintro ⟨i, v⟩ ⟨j, w⟩ eq
    have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (h i j hn) ⟨v, rfl⟩ ⟨w, eq.symm⟩
    subst j
    rw [show v = w from (addr i).injective eq]
  exact hinj.extend_apply _ _ ⟨i, v⟩

theorem write_away (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A)
    (v : V) (h : ¬ ∃ i, v ∈ Set.range (addr i)) : write addr old data v = old v := by
  apply Function.extend_apply'
  rintro ⟨⟨i, j⟩, e⟩
  exact h ⟨i, j, e⟩

variable {F T E X K N : Type} [Field F] {r t P g H U M D n : ℕ} {key : V → X → ℕ}
  (C : Fin n → Command F r t T V E X K N P g H U M D key)
  (G : Record F r t V E K N)

def update (i : Index C) : Record F r t V E K N where
  rows := write (fun j => (C j).ref.vertex) G.rows (fun j => ((C j).action.result (i j)).rows)
  ports := G.ports
  level := write (fun j => (C j).ref.edge) G.level (fun j => ((C j).action.result (i j)).level)
  footprint := write (fun j => (C j).ref.vertex) G.footprint
    (fun j => ((C j).action.result (i j)).footprint)

variable {J' L' : Type} (R : Reference J' L' N V E T X)

structure Prepared : Prop where
  separate : Separate C
  key_eq : R.key = key
  name_eq : ∀ i, (C i).ref.name = R.name
  ext_eq : ∀ i, (C i).ref.ext = R.ext
  views : ∀ i, View G (C i).ref.vertex (C i).ref.edge (C i).input

variable {C G R} {s q : Stage F r t T V E X} {β γ : V ⊕ ℕ → K} {a : Index C}

theorem Prepared.inputs (h : Prepared C G R) (e : Matches R.world β s G) :
    ∀ i, Matches (C i).ref β s (C i).input :=
  fun i => e.view (h.views i) (h.key_eq.trans (C i).shared.symm) (h.name_eq i).symm (h.ext_eq i).symm

theorem Prepared.outputs (h : Prepared C G R) (e : Matches R.world β s G)
    (done : Finish C s q β γ a) : Matches R.world γ q (update C G a) := by
  have out := done.outside.rekey h.key_eq.symm
  obtain ⟨π, hb, hk, hw⟩ := out.project
  have vertex (v : V) :
      List.Forall₂ (Represents R.world γ q.hidden) (q.scene.cell v).stations ((update C G a).rows v) ∧
      (q.footprint v).image γ = (update C G a).footprint v ∧
      ∀ j ∈ q.footprint v, available q.hidden.length j := by
    by_cases hv : v ∈ vertices C
    · obtain ⟨i, j, rfl⟩ := hv
      unfold update
      simp only [write_at _ _ _ h.separate.vertex i j]
      refine ⟨?_, (done.result i).footprint j, (done.result i).known j⟩
      exact ((done.result i).rows j).imp fun _ _ hx =>
        hx.change (s := q) ((C i).shared.trans h.key_eq.symm) (h.name_eq i) (h.ext_eq i)
    · unfold update
      simp only [write_away _ _ _ v hv]
      rw [hw v hv, out.footprint v hv]
      refine ⟨?_, ?_, fun j hj => out.known j (e.known v j hj)⟩
      · change List.Forall₂ _ (List.map _ _) _
        rw [List.forall₂_map_left_iff]
        exact (e.rows v).imp (fun _ _ h' => Represents.project (R := R.world) out π hb hk h')
      · rw [← e.footprint]
        exact Finset.image_congr fun j hj => out.old j (e.known v j hj)
  refine ⟨fun v => (vertex v).1, ?_, ?_, fun v => (vertex v).2.1, fun v => (vertex v).2.2⟩
  · intro v
    exact (congrFun done.reach.ports_eq v).trans (e.ports v)
  · intro j
    change q.scene.level j = (update C G a).level j
    simp only [update]
    by_cases hj : j ∈ edges C
    · obtain ⟨i, k, rfl⟩ := hj
      rw [write_at _ _ _ h.separate.edge i k]
      exact (done.result i).level k
    · rw [write_away _ _ _ j hj, out.level j hj]
      exact e.level j

end Unification.OmegaNetworks.Sphere.Surface.Local.Wave
end

/-!
# Wiring programs independent of station tables

A program is selected using the sizes of the marks and the local
one-species wiring rule. These are bounded independently of the
number of species and of the working field.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.SphereScale

open Sphere Routing.Private Finset
open scoped Classical
variable {F K T E X : Type} [Field F] [Field K] [Algebra K F] {ℓ D g b d m : ℕ}

/-- Information on which the two-sphere program is allowed to depend. -/
abbrev Pattern (K : Type) (D g n : ℕ) :=
  Σ s : Fin (100 * D + 1), Σ p : Fin (2 * g + 1),
    Σ w : {u : Fin (s.val + p.val) → Fin (n + 1) // (∑ i, 4 * (u i).val) ≤ n},
      Plant.Bits (fun i => (w.val i).val) → K

def Pattern.template (p : Pattern K D g (probes ℓ D)) (F : Type) [Field F] (r : ℕ) :
    Template K F Unit Unit Unit r where
  stations := p.1.val
  ports := p.2.1.val
  label _ := ()
  seam _ := ()
  width i := (p.2.2.1.val i).val
  weight _ _ _ := 0
  rule := p.2.2.2

def Pattern.patch (p : Pattern K D g (probes ℓ D)) (h : Ready K ℓ D g m b d) :
    (p.template F (d * b)).Patch m (probes ℓ D) (rate ℓ D) :=
  (h F _ _ _ inferInstance inferInstance _ p.2.2.1.2
    (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.1.isLt)).some

def pattern (u : Template K F T E X (d * b)) (hw : (∑ i, 4 * u.width i) ≤ probes ℓ D)
    (hs : u.stations ≤ 100 * D) (hp : u.ports ≤ 2 * g) : Pattern K D g (probes ℓ D) :=
  ⟨⟨_, Nat.lt_succ_of_le hs⟩, ⟨_, Nat.lt_succ_of_le hp⟩, ⟨fun i => ⟨u.width i, by
    have := (single_le_sum (fun j _ => Nat.zero_le (4 * u.width j)) (mem_univ i)).trans hw
    omega⟩, hw⟩, u.rule⟩

def canonical (h : Ready K ℓ D g m b d) (u : Template K F T E X (d * b))
    (hw : (∑ i, 4 * u.width i) ≤ probes ℓ D) (hs : u.stations ≤ 100 * D) (hp : u.ports ≤ 2 * g) :
    u.Patch m (probes ℓ D) (rate ℓ D) :=
  let v := (pattern u hw hs hp).patch (F := F) h
  ⟨v.pos, v.program, v.small, v.sound⟩

variable [Fintype K] (F)

/-- The pool has bounded cardinality even when the working extension
changes. Its entries can be arbitrary field tables. -/
def pool (h : Ready K ℓ D g m b d) : Finset (Program F (probes ℓ D) b d) :=
  univ.image (fun i : Pattern K D g (probes ℓ D) => (i.patch (F := F) h).program)

theorem pool_bound (h : Ready K ℓ D g m b d) :
    (pool F h).card ≤ Fintype.card (Pattern K D g (probes ℓ D)) := card_image_le

end Unification.OmegaNetworks.Rounds.SphereScale
end
