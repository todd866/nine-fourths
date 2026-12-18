-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardLayout
import Mathlib.Data.List.NodupEquivFin

/-!
# Bounding the depth of local table descriptions

A merger consumes a station. A crossing charges the receiving cell
one visit, and advances the moving clock. The collector has priority
over all moving clocks and keeps its local budget across arrivals.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N K : ℕ} {s s' : Stage F r t T V E X}

def localDepth (s : Stage F r t T V E X) (M : ℕ) (v : V) :=
  1 + (M + s.visits v - (s.scene.cell v).stations.length)

def priority (U : ℕ) (a : Role) := if a = .collector then U + 1 else min U a.clock

def labelDepth (s : Stage F r t T V E X) (U M K : ℕ) (v : V) (a : Role) :=
  priority U a * (M + K + 2) + s.localDepth M v

def depthLimit (U M K : ℕ) := (U + 2) * (M + K + 2)

theorem depth_pos (v : V) (a : Role) : 1 ≤ s.labelDepth U M K v a := by
  unfold labelDepth localDepth
  omega

theorem depth_le (v : V) (a : Role) (h : s.visits v ≤ K) :
    s.labelDepth U M K v a ≤ depthLimit U M K := by
  have hc : priority U a ≤ U + 1 := by unfold priority; split_ifs <;> omega
  have := Nat.mul_le_mul_right (M + K + 2) hc
  unfold labelDepth localDepth depthLimit
  rw [show (U + 2) * (M + K + 2) = (U + 1) * (M + K + 2) + (M + K + 2) by ring]
  omega

theorem Room.length (h : s.Room M N) (v : V) : (s.scene.cell v).stations.length ≤ M := by
  have h₁ := (h v).1
  simp only [Cell.positions, List.length_append, List.length_map] at h₁
  omega

theorem Room.energies (h : s.Room M N) (v : V) (u : s.St) (hu : u ∈ (s.scene.cell v).stations) :
    u.a ≤ N ∧ u.b ≤ N := by
  have h₁ := (h v).2
  have e (f : s.St → ℕ) : f u ≤ ((s.scene.cell v).stations.map f).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hu)
  have := e Station.a
  have := e Station.b
  unfold Cell.bigA sumA sumB at h₁
  omega

variable [Field F]

theorem Step.depth_mono (h : Step P g H U s s') (v : V) (a : Role) :
    s.labelDepth U M K v a ≤ s'.labelDepth U M K v a := by
  have hh := h.stations_le v
  unfold labelDepth localDepth visits
  rw [h.edges_eq]
  omega

omit [Field F] in
theorem depth_freeze (v : V) (a : Role) :
    s.labelDepth U M K v a ≤ s.labelDepth U M K v .collector := by
  unfold labelDepth priority
  simp only [↓reduceIte]
  gcongr
  split_ifs <;> omega

omit [Field F] in
theorem depth_join (v : V) (a b : Tag V T) (ha : a.role.clock = 0)
    (h : s.localDepth M v < s'.localDepth M v) :
    max (s.labelDepth U M K v a.role) (s.labelDepth U M K v b.role) + 1 ≤
      s'.labelDepth U M K v (a.join b).role := by
  by_cases he : a.role = .collector
  · have e := depth_freeze (s := s) (U := U) (M := M) (K := K) v b.role
    simp only [Tag.join, he, ↓reduceIte, labelDepth] at *
    omega
  · simp only [Tag.join, ite_eq_right he, labelDepth]
    rw [show priority U a.role = 0 by simp [priority, he, ha]]
    omega

omit [Field F] in
theorem depth_hop (v w : V) {n : ℕ} (hn : n < U) (hv : s.visits v ≤ K) :
    s.labelDepth U M K v (.active n) + 1 ≤ s'.labelDepth U M K w (.active (n + 1)) := by
  simp only [labelDepth, priority, reduceCtorEq, ↓reduceIte, Role.clock,
    min_eq_right hn.le, min_eq_right (show n + 1 ≤ U by omega), add_mul, one_mul, localDepth]
  omega

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-!
# Local station labels

A label depends only on two local exterior strings, a list of selector
values and residual states, and the two sphere indices. Global station
and wire names occur in the layout and never in this interface.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open scoped Classical

abbrev Symbol (t : ℕ) := ℕ ⊕ Wedge t

abbrev Label (F : Type) (r t : ℕ) :=
  List Bool → List Bool → List (Symbol t) → Wedge r → Wedge t → F

variable {F T V X : Type} {r t : ℕ} (key : V → X → ℕ)

def lookup : (ns : List ℕ) → V ⊕ ℕ → Stack X t ns → Symbol t
  | [], .inl v, x => .inl (key v x)
  | [], .inr _, _ => .inl 0
  | _ :: ns, j, x =>
      if j = .inr ns.length then .inr x.2.val else lookup ns j x.1

theorem lookup_previous {ns : List ℕ} {m : ℕ} (j : V ⊕ ℕ) (h : available ns.length j)
    (x : Stack X t (m :: ns)) : lookup key (m :: ns) j x = lookup key ns j x.1 := by
  have hj : j ≠ .inr ns.length := by rintro rfl; exact Nat.lt_irrefl _ h
  simp only [lookup, ite_eq_right hj]

theorem lookup_fresh {ns : List ℕ} {m : ℕ} (x : Stack X t (m :: ns)) :
    lookup key (m :: ns) (.inr ns.length) x = .inr x.2.val := by simp [lookup]

def Describes (ext : Option T → X → List Bool × List Bool) (ns : List ℕ)
    (S : Station F r t (Tag V T) (Stack X t ns)) (L : Label F r t) (reads : List (V ⊕ ℕ)) : Prop :=
  reads.toFinset = S.label.reads ∧ ∀ x a b,
    S.table x a b = L (ext S.label.name (base ns x)).1 (ext S.label.name (base ns x)).2
      (reads.map fun j => lookup key ns j x) a.val b.val

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-!
# A finite menu of station tables

One operation fuses two labels, leaves a residue, or moves an
insertion. Its description includes input energies and the number
of ordinary keys to read for the first operand. No field elements
or absolute cell, edge, or wire names are needed by the operation.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F : Type} [Field F] {r t N k : ℕ}

abbrev Energies (N : ℕ) := Fin (N + 1) × Fin (N + 1)

def leaveLabel : Label F r t :=
  fun _ _ rs _ b => if rs = [.inr b] then 1 else 0

def moveLabel (u : Label F r t) (a : ℕ) : Label F r t :=
  fun x y rs c _ => match rs with
  | .inr b :: l => ∑ v : Level r a, u x y l v.val b * Motion.lowering F r (Finsupp.single v.val 1) c
  | _ => 0

def mergeLabel (u v : Label F r t) (a b : Energies N) (n : ℕ) : Label F r t :=
  fun x y rs c d =>
    ∑ i : (Level r a.1 × Level t a.2) × (Level r b.1 × Level t b.2),
      u x y (rs.take n) i.1.1.val i.1.2.val * v [] [] (rs.drop n) i.2.1.val i.2.2.val *
      fusion F i.1.1.val.val i.2.1.val.val c.val * fusion F i.1.2.val.val i.2.2.val.val d.val

private abbrev Op (A : Finset (Label F r t)) (N k : ℕ) :=
  ↥A ⊕ Unit ⊕ (↥A × Fin (N + 1)) ⊕ (↥A × ↥A × Energies N × Energies N × Fin (2 ^ k + 1))

private def interpret {A : Finset (Label F r t)} : Op A N k → Label F r t
  | .inl a => a.val
  | .inr (.inl _) => leaveLabel
  | .inr (.inr (.inl (L, n))) => moveLabel L.val n.val
  | .inr (.inr (.inr (L, W, a, b, j))) => mergeLabel L.val W.val a b j.val

def menu (A : Finset (Label F r t)) (N : ℕ) : ℕ → Finset (Label F r t)
  | 0 => A
  | k + 1 => (univ : Finset (Op (menu A N k) N k)).image interpret

variable {A : Finset (Label F r t)} {L W : Label F r t}

theorem menu_mono : Monotone (menu A N) := by
  refine monotone_nat_of_le_succ fun k a ha => ?_
  exact mem_image_of_mem interpret (mem_univ (.inl ⟨a, ha⟩ : Op (menu A N k) N k))

theorem menu_leave : leaveLabel ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret (mem_univ (.inr (.inl ()) : Op (menu A N k) N k))

theorem menu_move (h : L ∈ menu A N k) {a : ℕ} (ha : a ≤ N) : moveLabel L a ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret
    (mem_univ (.inr (.inr (.inl (⟨L, h⟩, ⟨a, by omega⟩))) : Op (menu A N k) N k))

theorem menu_merge (h : L ∈ menu A N k) (g : W ∈ menu A N k) (a b : Energies N)
    {n : ℕ} (hn : n ≤ 2 ^ k) : mergeLabel L W a b n ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret
    (mem_univ (.inr (.inr (.inr (⟨L, h⟩, ⟨W, g⟩, a, b, ⟨n, by omega⟩))) : Op (menu A N k) N k))

def menuPower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * menuPower k + k + 7

theorem card_menu (A : Finset (Label F r t)) (N k : ℕ) :
    (menu A N k).card ≤ (A.card + N + 2) ^ (menuPower k) := by
  let a := A.card + N + 2
  have ha : 2 ≤ a := by unfold a; omega
  have hn : N + 1 ≤ a := by unfold a; omega
  have hap : 0 < a := by omega
  change _ ≤ a ^ _
  induction k with
  | zero => simp [menu, menuPower, a]; omega
  | succ k ih =>
    let b := a ^ menuPower k
    let u := b * b * a ^ 4 * a ^ (k + 1)
    have hb : 1 ≤ b := pow_pos hap _
    have hj : 2 ^ k + 1 ≤ a ^ (k + 1) := by
      have h := Nat.pow_le_pow_left ha k
      have := pow_pos hap k
      rw [pow_succ]
      have := Nat.mul_le_mul_left (a ^ k) ha
      omega
    have hba : b * a ≤ u := by
      have hh : b * a ≤ (b * b) * a ^ 4 := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hb)
        (by simpa using Nat.pow_le_pow_right hap (show 1 ≤ 4 by decide))
      exact hh.trans (Nat.le_mul_of_pos_right _ (pow_pos hap _))
    have hb' : b ≤ b * a := Nat.le_mul_of_pos_right _ hap
    have h2 : 4 ≤ a ^ 2 := Nat.pow_le_pow_left ha 2
    calc
      _ ≤ Fintype.card (Op (menu A N k) N k) := card_image_le
      _ ≤ b + (1 + (b * a + u)) := by
        simp only [Op, Energies, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_unit, Fintype.card_coe]
        rw [show u = b * (b * ((a * a) * ((a * a) * a ^ (k + 1)))) by unfold u; ring]
        gcongr
      _ ≤ u * 4 := by omega
      _ ≤ u * a ^ 2 := Nat.mul_le_mul_left _ h2
      _ = _ := by unfold u b; rw [menuPower]; ring

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-! # Descriptions of the elementary station operations -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V X : Type} {r t N k : ℕ}

def Tabulated (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool) (ns : List ℕ)
    (u : Station F r t (Tag V T) (Stack X t ns)) (A : Finset (Label F r t)) (n : ℕ) : Prop :=
  ∃ L ∈ A, ∃ q : List (V ⊕ ℕ), q.length ≤ n ∧ Describes key ext ns u L q

variable [Field F] {key : V → X → ℕ} {ext : Option T → X → List Bool × List Bool}
  {A : Finset (Label F r t)} {ns : List ℕ}
  {u v : Station F r t (Tag V T) (Stack X t ns)}

structure Recorded (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool)
    (A : Finset (Label F r t)) (N : ℕ) (ns : List ℕ)
    (u : Station F r t (Tag V T) (Stack X t ns)) (k : ℕ) : Prop where
  named : u.label.role ≠ .collector → u.label.name = none
  known : ∀ j ∈ u.label.reads, available ns.length j
  table : Tabulated key ext ns u (menu A N k) (2 ^ k)

namespace Recorded

theorem mono (h : Recorded key ext A N ns u k) {l : ℕ} (hle : k ≤ l) :
    Recorded key ext A N ns u l := by
  obtain ⟨a, ha, r, hr, he⟩ := h.table
  exact ⟨h.named, h.known, a, menu_mono hle ha, r, hr.trans (Nat.pow_le_pow_right (by decide) hle), he⟩

theorem freeze (h : Recorded key ext A N ns u k) :
    Recorded key ext A N ns {u with label := {u.label with role := .collector}} k :=
  ⟨fun he => (he rfl).elim, h.known, h.table⟩

private theorem extend {j : V ⊕ ℕ} (h : available ns.length j) (n : ℕ) : available (n::ns).length j := by
  cases j <;> simp only [available, List.length_cons] at *; omega

private theorem read_old (h : Recorded key ext A N ns u k) {q : List (V ⊕ ℕ)}
    (hq : q.toFinset = u.label.reads) (n : ℕ) (x : Stack X t (n :: ns)) :
    q.map (fun j => lookup key (n :: ns) j x) = q.map (fun j => lookup key ns j x.1) := by
  refine List.map_congr_left fun j hj => lookup_previous key j (h.known j ?_) x
  simpa [← hq] using hj

theorem pull (h : Recorded key ext A N ns u k) (n : ℕ) :
    Recorded key ext A N (n::ns) (u.pull Prod.fst id) k := by
  obtain ⟨a, ha, q, hq, hr, he⟩ := h.table
  refine ⟨h.named, fun j hj => extend (h.known j hj) n, a, ha, q, hq, hr, fun x i j => ?_⟩
  rw [read_old h hr]
  exact he _ _ _

theorem leave (z : F) (u : Station F r t (Tag V T) (Stack X t ns)) :
    Recorded key ext A N (u.b::ns) (residue u (Tag.leave ns.length) z) 1 := by
  refine ⟨fun _ => rfl, ?_, leaveLabel, menu_leave (k := 0), [.inr ns.length], by simp, by simp [residue, Tag.leave], ?_⟩
  · simp [residue, Tag.leave, available]
  · intro x i j
    simp only [residue, leaveLabel, List.map_cons, List.map_nil, lookup_fresh, List.cons.injEq,
      Sum.inr.injEq, and_true]
    simp only [show x.2.val = j.val ↔ x.2 = j from Subtype.ext_iff.symm]
    congr!

theorem take (h : Recorded key ext A N ns u k) (ha : u.a ≤ N) (hn : u.label.role ≠ .collector)
    (z : F) (m : ℕ) :
    Recorded key ext A N (u.b::ns) (transfer u (u.label.take ns.length) z (Motion.lowering F r) m) (k + 1) := by
  obtain ⟨a, ha', q, hq, hr, he⟩ := h.table
  have pos := pow_pos (by decide : 0 < 2) k
  refine ⟨fun _ => h.named hn, ?_, moveLabel a u.a, menu_move ha' ha, .inr ns.length :: q,
    by rw [List.length_cons, pow_succ]; omega, by simp [transfer, Tag.take, hr], ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Nat.lt_succ_self _
    · exact extend (h.known j hj) _
  · intro x i j
    simp only [transfer, Tag.take, base, List.map_cons, lookup_fresh, moveLabel, read_old h hr, he]

theorem join (h : Recorded key ext A N ns u k) (hv : Recorded key ext A N ns v k)
    (hu : u.a ≤ N ∧ u.b ≤ N) (hb : v.a ≤ N ∧ v.b ≤ N)
    (hn : v.label.role ≠ .collector) (hext : ∀ x, ext none x = ([], [])) (j : ℤ × ℤ) :
    Recorded key ext A N ns (mergeAt u v (u.label.join v.label) j) (k + 1) := by
  obtain ⟨a, ha, q, hq, hr, he⟩ := h.table
  obtain ⟨b, hb', s, hs, hp, hf⟩ := hv.table
  let e : Energies N := (⟨u.a, by omega⟩, ⟨u.b, by omega⟩)
  let f : Energies N := (⟨v.a, by omega⟩, ⟨v.b, by omega⟩)
  have name : (u.label.join v.label).name = u.label.name := by
    unfold Tag.join
    split_ifs with hc
    · rfl
    · exact (hv.named hn).trans (h.named hc).symm
  have reads : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨?_, ?_, mergeLabel a b e f q.length, menu_merge ha hb' e f hq, q++s,
    by rw [List.length_append, pow_succ]; omega, ?_, ?_⟩
  · change (u.label.join v.label).role ≠ .collector → _
    by_cases hc : u.label.role = .collector
    · simp [Tag.join, hc]
    · exact fun _ => name.trans (h.named hc)
  · intro i hi
    change i ∈ (u.label.join v.label).reads at hi
    rw [reads, mem_union] at hi
    exact hi.elim (h.known i) (hv.known i)
  · simp [mergeAt, Surface.merge, reads, hr, hp]
  · intro x i j
    simp only [mergeAt, Surface.merge, jointWeight, name, he, hf, hv.named hn, hext, mergeLabel,
      List.map_append, List.take_append, List.drop_append, List.length_map, Nat.sub_self,
      List.take_zero, List.drop_zero, List.append_nil, e, f]
    simp only [← List.map_take, ← List.map_drop, List.take_length, List.drop_length, List.map_nil, List.nil_append]

end Recorded
end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-!
# An intrinsic record of a region

Station and seam identifiers are local. Ordinary keys and named
exterior interfaces may be renamed. No part of a station table
outside its label occurs in this record.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ}

structure Entry (F : Type) (r t : ℕ) (K N : Type) where
  pos : F
  a : ℕ
  b : ℕ
  role : Role
  name : Option N
  reads : List K
  label : Stage.Label F r t

structure Record (F : Type) (r t : ℕ) (J L K N : Type) where
  rows : J → List (Entry F r t K N)
  ports : J → List (L × F)
  level : L → ℕ
  footprint : J → Finset K

structure Reference (J L N V E T X : Type) where
  vertex : J ↪ V
  edge : L ↪ E
  name : T → N
  key : V → X → ℕ
  ext : Option T → X → List Bool × List Bool
  empty : ∀ x, ext none x = ([], [])

structure Represents (R : Reference J L N V E T X) (β : V ⊕ ℕ → K)
    (ns : List ℕ) (u : Station F r t (Tag V T) (Stack X t ns)) (a : Entry F r t K N) : Prop where
  pos : u.pos = a.pos
  left : u.a = a.a
  right : u.b = a.b
  role : u.label.role = a.role
  name : u.label.name.map R.name = a.name
  named : u.label.role ≠ .collector → u.label.name = none
  known : ∀ j ∈ u.label.reads, available ns.length j
  label : ∃ q : List (V ⊕ ℕ), q.map β = a.reads ∧ Stage.Describes R.key R.ext ns u a.label q

structure Matches (R : Reference J L N V E T X) (β : V ⊕ ℕ → K)
    (s : Stage F r t T V E X) (a : Record F r t J L K N) : Prop where
  rows : ∀ i, List.Forall₂ (Represents R β s.hidden) (s.scene.cell (R.vertex i)).stations (a.rows i)
  ports : ∀ i, (s.scene.cell (R.vertex i)).ports = (a.ports i).map (Prod.map R.edge id)
  level : ∀ j, s.scene.level (R.edge j) = a.level j
  footprint : ∀ i, (s.footprint (R.vertex i)).image β = a.footprint i
  known : ∀ i j, j ∈ s.footprint (R.vertex i) → available s.hidden.length j

/-- Unrelated cells keep their tables and ignore newly allocated wires.
The fresh keys and their levels are listed in order of creation. -/
structure Outside (B : Set V) (A : Set E) (key : V → X → ℕ)
    (s q : Stage F r t T V E X) (β β' : V ⊕ ℕ → K) (fresh : List (K × ℕ)) : Prop where
  history : q.hidden = (fresh.map Prod.snd).reverse ++ s.hidden
  old : ∀ j, available s.hidden.length j → β' j = β j
  new : ∀ i : Fin fresh.length, β' (.inr (s.hidden.length + i.val)) = (fresh.get i).1
  level : ∀ j, j ∉ A → q.scene.level j = s.scene.level j
  footprint : ∀ i, i ∉ B → q.footprint i = s.footprint i
  project : ∃ π : Stack X t q.hidden → Stack X t s.hidden,
    (∀ x, Stage.base s.hidden (π x) = Stage.base q.hidden x) ∧
    (∀ j, available s.hidden.length j → ∀ x,
      Stage.lookup key s.hidden j (π x) = Stage.lookup key q.hidden j x) ∧
    ∀ i, i ∉ B → q.scene.cell i = (s.scene.cell i).pull π id

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Effects of local edits outside the affected cells -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Function
open scoped Classical
variable {F T V E X J L K N : Type} {r t P : ℕ}
variable {A : Set E} {B : Set V} {key : V → X → ℕ}
  {β : V ⊕ ℕ → K} {s : Stage F r t T V E X}

theorem Outside.refl : Outside B A key s s β β [] :=
  ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
    id, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => (Cell.pull_id _).symm⟩

theorem Outside.edit (v : V) (hv : v ∈ B) (c : s.Ct) (n : ℕ) :
    Outside B A key s {s.put v c with expired := n} β β [] := by
  refine ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
    id, fun _ => rfl, fun _ _ _ => rfl, fun i hi => ?_⟩
  change update s.scene.cell v c i = (s.scene.cell i).pull id id
  rw [update_of_ne (show i ≠ v from fun e => hi (e ▸ hv)), Cell.pull_id]

theorem Outside.put (v : V) (hv : v ∈ B) (c : s.Ct) :
    Outside B A key s (s.put v c) β β [] := Outside.edit v hv c s.expired

def allocate (β : V ⊕ ℕ → K) (n : ℕ) (k : K) := update β (.inr n) k

theorem old_allocate (n : ℕ) (k : K) (j : V ⊕ ℕ) (h : available n j) :
    allocate β n k j = β j :=
  update_of_ne (show j ≠ .inr n from fun e => by subst j; exact Nat.lt_irrefl _ h) _ _

theorem Outside.advance [Field F] {u : s.St} (a : Passage P u) {v w : V} {j : E}
    (hv : v ∈ B) (hw : w ∈ B) (hj : j ∈ A) (L R : s.Sock) (S : Lower F r)
    (b : a.Branch) (k : K) :
    Outside B A key s (s.advance a v w j L R S b) β (allocate β s.hidden.length k) [(k, u.b)] := by
  refine ⟨rfl, old_allocate _ _, ?_, ?_, ?_, Prod.fst, fun _ => rfl,
    fun j h x => (Stage.lookup_previous key j h x).symm, ?_⟩
  · intro i
    simp [allocate]
  · intro e he
    exact update_of_ne (show e ≠ j from fun h => he (h ▸ hj)) _ _
  · intro i hi
    have e : ¬(i = v ∨ i = w) := by grind
    exact ite_eq_right e
  · intro i hi
    have e : i ≠ v ∧ i ≠ w := by grind
    simp only [Stage.advance, Scene.crossed, update_of_ne e.1, update_of_ne e.2]

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# Composition of local rewrites

Beyond the edited vertices and seam labels, the only effect of a
rewrite is to project away its newly allocated ordinary keys.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ} {B B' : Set V} {A A' : Set E}
  {s p q : Stage F r t T V E X} {key : V → X → ℕ}
  {β β' β'' : V ⊕ ℕ → K} {f g : List (K × ℕ)}

theorem Outside.mono (h : Outside B A key s p β β' f) (hb : B ⊆ B') (ha : A ⊆ A') :
    Outside B' A' key s p β β' f := by
  obtain ⟨π, h₁, h₂, h₃⟩ := h.project
  exact ⟨h.history, h.old, h.new, fun i hi => h.level i (fun hh => hi (ha hh)),
    fun i hi => h.footprint i (fun hh => hi (hb hh)),
    π, h₁, h₂, fun i hi => h₃ i (fun hh => hi (hb hh))⟩

theorem Outside.length (h : Outside B A key s p β β' f) :
    p.hidden.length = s.hidden.length + f.length := by simp [h.history, add_comm]

theorem Outside.known (h : Outside B A key s p β β' f) (i : V ⊕ ℕ)
    (hi : available s.hidden.length i) : available p.hidden.length i := by
  cases i <;> simp only [available, h.length] at *; omega

private theorem pull_trans {Y Z : Type} (c : Cell F r t T E X) (π : Y → X) (ρ : Z → Y) :
    (c.pull π id).pull ρ id = c.pull (π ∘ ρ) id := by
  simp only [Cell.pull, List.map_map]
  rfl

theorem Outside.trans (h : Outside B A key s p β β' f) (h' : Outside B A key p q β' β'' g) :
    Outside B A key s q β β'' (f ++ g) := by
  obtain ⟨π, hb, hk, hv⟩ := h.project
  obtain ⟨ρ, hb', hk', hv'⟩ := h'.project
  refine ⟨by simp [h.history, h'.history], ?_, ?_, ?_, ?_, π ∘ ρ, ?_, ?_, ?_⟩
  · intro j hj
    exact (h'.old j (h.known j hj)).trans (h.old j hj)
  · intro i
    have hi := i.isLt
    simp only [List.length_append] at hi
    by_cases hi' : i.val < f.length
    · have hv : available p.hidden.length (.inr (s.hidden.length + i.val) : V ⊕ ℕ) := by
        simp only [available, h.length]; omega
      rw [h'.old _ hv, h.new ⟨i.val, hi'⟩]
      simp only [List.get_eq_getElem, List.getElem_append_left hi']
    · have hi'' : i.val - f.length < g.length := by omega
      rw [show s.hidden.length + i.val = p.hidden.length + (i.val - f.length) by rw [h.length]; omega,
        h'.new ⟨_, hi''⟩]
      simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_gt hi')]
  · exact fun i hi => (h'.level i hi).trans (h.level i hi)
  · exact fun i hi => (h'.footprint i hi).trans (h.footprint i hi)
  · exact fun x => (hb _).trans (hb' x)
  · exact fun j hj x => (hk j hj _).trans (hk' j (h.known j hj) x)
  · intro i hi
    rw [hv' i hi, hv i hi, pull_trans]

variable {R : Reference J L N V E T X} {a : Record F r t J L K N}

theorem Represents.project (h : Outside B A R.key s q β β' f)
    (π : Stack X t q.hidden → Stack X t s.hidden)
    (hb : ∀ x, Stage.base s.hidden (π x) = Stage.base q.hidden x)
    (hk : ∀ j, available s.hidden.length j → ∀ x,
      Stage.lookup R.key s.hidden j (π x) = Stage.lookup R.key q.hidden j x)
    {u : s.St} {v : Entry F r t K N} (e : Represents R β s.hidden u v) :
    Represents R β' q.hidden (u.pull π id) v := by
  obtain ⟨l, hl, hr, he⟩ := e.label
  have valid j (hj : j ∈ l) := e.known j (hr ▸ List.mem_toFinset.mpr hj)
  refine ⟨e.pos, e.left, e.right, e.role, e.name, e.named, fun j hj => h.known j (e.known j hj),
    l, ?_, hr, fun x a b => ?_⟩
  · rw [← hl]
    exact List.map_congr_left fun j hj => h.old j (valid j hj)
  · have hmap : l.map (fun j => Stage.lookup R.key s.hidden j (π x)) =
        l.map (fun j => Stage.lookup R.key q.hidden j x) :=
      List.map_congr_left fun j hj => hk j (valid j hj) x
    have ht := he (π x) a b
    rw [hb, hmap] at ht
    exact ht

/-- A disjoint region keeps its entire record. -/
theorem Matches.outside (e : Matches R β s a) (h : Outside B A R.key s q β β' f)
    (hl : ∀ i, R.vertex i ∉ B) (he : ∀ i, R.edge i ∉ A) :
    Matches R β' q a := by
  obtain ⟨π, hb, hk, hv⟩ := h.project
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hj => ?_⟩
  · rw [hv _ (hl i)]
    change List.Forall₂ _ (List.map _ _) _
    rw [List.forall₂_map_left_iff]
    exact (e.rows i).imp (fun u v h' => h'.project h π hb hk)
  · rw [hv _ (hl i)]; exact e.ports i
  · rw [h.level _ (he i), e.level]
  · rw [h.footprint _ (hl i), ← e.footprint]
    exact image_congr fun j hj => h.old j (e.known i j hj)
  · rw [h.footprint _ (hl i)] at hj
    exact h.known j (e.known i j hj)

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Region records for individual station operations -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ}

def Entry.freeze (a : Entry F r t K N) := {a with role := Role.collector}

variable {R : Reference J L N V E T X} {β : V ⊕ ℕ → K} {ns : List ℕ}
  {u v : Station F r t (Tag V T) (Stack X t ns)} {x y : Entry F r t K N}

theorem Represents.freeze (h : Represents R β ns u x) :
    Represents R β ns {u with label := {u.label with role := .collector}} x.freeze :=
  ⟨h.pos, h.left, h.right, rfl, h.name, fun hn => (hn rfl).elim, h.known, h.label⟩

variable [Field F]

def Entry.merge (x y : Entry F r t K N) (j : ℤ × ℤ) : Entry F r t K N where
  pos := x.pos
  a := (Motion.fusedEnergy x.a y.a j.1).toNat
  b := (Motion.fusedEnergy x.b y.b j.2).toNat
  role := if x.role = .collector then .collector else y.role
  name := x.name
  reads := x.reads ++ y.reads
  label := mergeLabel (N := x.a + x.b + y.a + y.b) x.label y.label
    (⟨x.a, by omega⟩, ⟨x.b, by omega⟩) (⟨y.a, by omega⟩, ⟨y.b, by omega⟩) x.reads.length

def Entry.leaf (x : Entry F r t K N) (k : K) (z : F) : Entry F r t K N :=
  ⟨z, 0, x.b, .residue, none, [k], leaveLabel⟩

def Entry.taken (x : Entry F r t K N) (k : K) (z : F) (m : ℕ) : Entry F r t K N :=
  ⟨z, m, 0, .active (x.role.clock + 1), x.name, k :: x.reads, moveLabel x.label x.a⟩

theorem Represents.merge (h : Represents R β ns u x) (g : Represents R β ns v y)
    (hn : v.label.role ≠ .collector) (j : ℤ × ℤ) :
    Represents R β ns (mergeAt u v (u.label.join v.label) j) (x.merge y j) := by
  obtain ⟨q, hq, hr, hf⟩ := h.label
  obtain ⟨s, hs, ht, he⟩ := g.label
  have name : (u.label.join v.label).name = u.label.name := by
    unfold Tag.join
    split_ifs with hc
    · rfl
    · exact (g.named hn).trans (h.named hc).symm
  have reads : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_, q++s, by simp [Entry.merge, hq, hs], ?_, ?_⟩
  · simp [mergeAt, Surface.merge, Entry.merge, h.left, g.left]
  · simp [mergeAt, Surface.merge, Entry.merge, h.right, g.right]
  · by_cases hc : u.label.role = .collector <;> simp [mergeAt, Surface.merge, Entry.merge, Tag.join,
      ← h.role, ← g.role, hc]
  · exact (congrArg (Option.map R.name) name).trans h.name
  · intro hc
    exact name.trans (h.named fun hu => hc (by simp [mergeAt, Surface.merge, Tag.join, hu]))
  · intro i hi
    change i ∈ (u.label.join v.label).reads at hi
    rw [reads, mem_union] at hi
    exact hi.elim (h.known i) (g.known i)
  · simp [mergeAt, Surface.merge, reads, hr, ht]
  · intro z a b
    have hlen : x.reads.length = q.length := by rw [← hq, List.length_map]
    simp only [Entry.merge, mergeAt, Surface.merge, jointWeight, name, hf, he, g.named hn, R.empty,
      mergeLabel, hlen, List.map_append, List.take_append, List.drop_append, List.length_map, Nat.sub_self,
      List.take_zero, List.drop_zero, List.append_nil]
    simp only [← List.map_take, ← List.map_drop, List.take_length, List.drop_length, List.map_nil, List.nil_append]
    obtain ⟨hx, hy, hx', hy'⟩ := And.intro h.left (And.intro h.right (And.intro g.left g.right))
    cases x; cases y; dsimp only at hx hy hx' hy'; subst_vars; rfl

theorem Represents.leaf (h : Represents R β ns u x) (k : K) (z : F) :
    Represents R (allocate β ns.length k) (u.b::ns)
      (residue u (Tag.leave ns.length) z) (x.leaf k z) := by
  refine ⟨rfl, rfl, h.right, rfl, rfl, fun _ => rfl, ?_, [.inr ns.length], ?_, ?_, ?_⟩
  · simp [residue, Tag.leave, available]
  · simp [allocate, Entry.leaf]
  · simp [residue, Tag.leave]
  · intro x i j
    simp only [Entry.leaf, residue, leaveLabel, List.map_cons, List.map_nil, lookup_fresh, List.cons.injEq,
      Sum.inr.injEq, and_true]
    simp only [show x.2.val = j.val ↔ x.2 = j from Subtype.ext_iff.symm]
    congr!

theorem Represents.taken (h : Represents R β ns u x) (hn : u.label.role ≠ .collector)
    (k : K) (z : F) (m : ℕ) :
    Represents R (allocate β ns.length k) (u.b::ns)
      (transfer u (u.label.take ns.length) z (Motion.lowering F r) m) (x.taken k z m) := by
  obtain ⟨q, hq, hr, he⟩ := h.label
  have avail j (hj : j ∈ q) := h.known j (hr ▸ List.mem_toFinset.mpr hj)
  refine ⟨rfl, rfl, rfl, ?_, h.name, fun _ => h.named hn, ?_, .inr ns.length :: q, ?_, ?_, ?_⟩
  · simp [transfer, Tag.take, h.role, Entry.taken]
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Nat.lt_succ_self _
    · have := h.known j hj
      cases j <;> simp only [available, List.length_cons] at *; omega
  · have ee : q.map (allocate β ns.length k) = q.map β :=
      List.map_congr_left fun j hj => old_allocate _ k j (avail j hj)
    simp only [Entry.taken, List.map_cons, ee, hq]
    rw [allocate, update_self]
  · simp [transfer, Tag.take, hr]
  · intro w i j
    have ee : q.map (fun j => lookup R.key (u.b::ns) j w) =
        q.map (fun j => lookup R.key ns j w.1) :=
      List.map_congr_left fun j hj => lookup_previous _ _ (avail j hj) _
    simp only [Entry.taken, transfer, Tag.take, base, List.map_cons, lookup_fresh, moveLabel, ee, he]
    rw [← h.left]

end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Updating a region without using global identifiers -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset Function
open scoped Classical
variable {F T V E X J L K N : Type} {r t P : ℕ}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}
  {s : Stage F r t T V E X} {a : Record F r t J L K N}

def Record.edit (a : Record F r t J L K N) (i : J) (rows : List (Entry F r t K N)) :=
  {a with rows := update a.rows i rows}

theorem Matches.edit (h : Matches R β s a) (i : J) (c : s.Ct) (rows : List (Entry F r t K N))
    (hc : c.ports = (s.scene.cell (R.vertex i)).ports)
    (hr : List.Forall₂ (Represents R β s.hidden) c.stations rows) (m : ℕ) :
    Matches R β {s.put (R.vertex i) c with expired := m} (a.edit i rows) := by
  refine ⟨fun j => ?_, fun j => ?_, h.level, h.footprint, h.known⟩
  · change List.Forall₂ (Represents R β s.hidden)
      (update s.scene.cell (R.vertex i) c (R.vertex j)).stations (update a.rows i rows j)
    by_cases he : j = i
    · subst j; rw [update_self, update_self]; exact hr
    · rw [update_of_ne he, update_of_ne (R.vertex.injective.ne he)]; exact h.rows j
  · change (update s.scene.cell (R.vertex i) c (R.vertex j)).ports = _
    by_cases he : j = i
    · subst j; rw [update_self, hc]; exact h.ports i
    · rw [update_of_ne (R.vertex.injective.ne he)]; exact h.ports j

variable [Field F]

def Record.cross (a : Record F r t J L K N) (i j : J) (e : L) (x : Entry F r t K N)
    (k : K) (z y : F) (h m : ℕ) : Record F r t J L K N where
  rows := update (update a.rows i (x.leaf k z :: (a.rows i).tail)) j (x.taken k y m :: a.rows j)
  ports := a.ports
  level := update a.level e h
  footprint b :=
    if b = i ∨ b = j then insert k (a.footprint b ∪ x.reads.toFinset) else a.footprint b

theorem Matches.advance (h : Matches R β s a) {u : s.St} (p : Passage P u)
    (i j : J) (e : L) (l d : s.Sock) (v : p.Branch) (x : Entry F r t K N) (k : K)
    (hi : s.scene.cell (R.vertex i) = (l.plug (R.edge e) p.z).insert u)
    (hj : s.scene.cell (R.vertex j) = d.plug (R.edge e) p.y)
    (hn : i ≠ j) (hx : a.rows i = x :: (a.rows i).tail) (hc : u.label.role ≠ .collector) :
    Matches R (allocate β s.hidden.length k)
      (s.advance p (R.vertex i) (R.vertex j) (R.edge e) l d (Motion.lowering F r) v)
      (a.cross i j e x k v.2.1.val (p.root v.2.2.2) v.height v.2.2.1.val) := by
  let q := s.advance p (R.vertex i) (R.vertex j) (R.edge e) l d (Motion.lowering F r) v
  let γ := allocate β s.hidden.length k
  have ext : Outside Set.univ Set.univ R.key s q β γ [(k, u.b)] :=
    Outside.advance p (by simp) (by simp) (by simp) l d _ v k
  have hu := h.rows i
  rw [hi, hx] at hu
  obtain ⟨hu, ht⟩ := List.forall₂_cons.mp hu
  have transport (m : List s.St) (n : List (Entry F r t K N))
      (hm : List.Forall₂ (Represents R β s.hidden) m n) :
      List.Forall₂ (Represents R γ (u.b::s.hidden)) (m.map (Station.pull · Prod.fst id)) n := by
    rw [List.forall₂_map_left_iff]
    exact hm.imp fun _ _ e => e.project ext Prod.fst (fun _ => rfl)
      (fun j hh x => (Stage.lookup_previous _ _ hh x).symm)
  have near := R.vertex.injective.ne hn
  refine ⟨fun b => ?_, fun b => ?_, fun j => ?_, fun b => ?_, fun b y hy => ?_⟩
  · simp only [Stage.advance, Scene.crossed, Record.cross]
    by_cases he : b = i
    · subst b
      rw [update_of_ne hn, update_of_ne near, update_self, update_self]
      exact .cons (hu.leaf k _) (transport _ _ ht)
    by_cases he' : b = j
    · subst b
      rw [update_self, update_self]
      exact .cons (hu.taken hc k _ _) (transport _ _ (hj ▸ h.rows j))
    rw [update_of_ne he', update_of_ne he, update_of_ne (R.vertex.injective.ne he'),
      update_of_ne (R.vertex.injective.ne he)]
    exact transport _ _ (h.rows b)
  · by_cases he : b = j
    · subst b
      simp only [Stage.advance, Scene.crossed, update_self, Passage.right, Cell.insert, Cell.pull, Record.cross, ← hj]
      exact h.ports j
    by_cases he' : b = i
    · subst b
      have := h.ports i
      rw [hi] at this
      simp only [Stage.advance, Scene.crossed, update_of_ne near, update_self, Passage.left, Cell.insert, Cell.pull,
        Record.cross]
      exact this
    simp only [Stage.advance, Scene.crossed, update_of_ne (R.vertex.injective.ne he),
      update_of_ne (R.vertex.injective.ne he'), Cell.pull, Record.cross]
    exact h.ports b
  · change update s.scene.level (R.edge e) v.height (R.edge j) = update a.level e v.height j
    by_cases ha : j = e
    · subst j; rw [update_self, update_self]
    · rw [update_of_ne ha, update_of_ne (R.edge.injective.ne ha), h.level]
  · have old : (s.footprint (R.vertex b)).image γ = a.footprint b := by
      rw [← h.footprint]; exact image_congr fun i hi => ext.old i (h.known b i hi)
    have reads : u.label.reads.image γ = x.reads.toFinset := by
      obtain ⟨l, hl, hr, _⟩ := hu.label
      rw [show u.label.reads.image γ = u.label.reads.image β from
        image_congr fun i hi => ext.old i (hu.known i hi), ← hr, ← hl]
      ext z
      simp
    change (q.footprint (R.vertex b)).image γ = _
    simp only [q, Stage.advance, Record.cross, R.vertex.injective.eq_iff]
    split_ifs
    · rw [image_insert, image_union, old, reads, show γ (.inr s.hidden.length) = k from update_self ..]
    · exact old
  · simp only [Stage.advance] at hy
    split_ifs at hy
    · rcases mem_insert.mp hy with rfl|hy
      · exact Nat.lt_succ_self _
      · exact ext.known _ ((mem_union.mp hy).elim (h.known b _) (hu.known _))
    · exact ext.known _ (h.known b y hy)

end Unification.OmegaNetworks.Sphere.Surface.Local
end

section
/-!
# Locality of keys

A crossing always leaves a fresh key at both endpoints, and
footprints never shrink. Thus any operation preserving footprints
outside a region can only move previously available keys within it.
-/

namespace Unification.OmegaNetworks.Sphere.Surface
open Finset Stage
open scoped Classical

variable {F T V E X K : Type} [Field F] {r t P g H U : ℕ}
  {s q : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}

namespace Stage

theorem Step.footprint_le (h : Step P g H U s q) (v : V) :
    s.footprint v ⊆ q.footprint v := by
  cases h with
  | perm | expire | merge => exact Subset.rfl
  | cross => exact carry_mono v

theorem Reach.footprint_le (h : s.Reach P g H U q) (v : V) :
    s.footprint v ⊆ q.footprint v := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ h ih => exact ih.trans (h.footprint_le v)

theorem Reach.length_le (h : s.Reach P g H U q) : s.hidden.length ≤ q.hidden.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => cases h <;> first | exact ih | exact ih.trans (Nat.le_succ _)

private theorem Step.from_region (h : Step P g H U s q) (ctrl : s.Controls keys ext)
    (B : Set V) (n : ℕ) (hn : n ≤ s.hidden.length)
    (safe : ∀ v ∉ B, ∀ j ∈ q.footprint v, available n j)
    (j : V ⊕ ℕ) (old : available n j) (v : V) (hv : v ∈ B) (hj : j ∈ q.footprint v) :
    ∃ w ∈ B, j ∈ s.footprint w := by
  cases h with
  | perm | expire | merge => exact ⟨v, hv, hj⟩
  | cross x y k l u a b c i m hx =>
    have fresh : ¬ available n (Sum.inr s.hidden.length : V ⊕ ℕ) := Nat.not_lt.mpr hn
    have region : x ∈ B := by
      by_contra hh
      exact fresh (safe x hh _ (by simp [advance]))
    simp only [advance] at hj
    split_ifs at hj
    · rcases mem_insert.mp hj with rfl | hj
      · exact (fresh old).elim
      rcases mem_union.mp hj with hj | hj
      · exact ⟨v, hv, hj⟩
      · exact ⟨x, region, (ctrl x a (by rw [hx]; exact List.mem_cons_self)).within hj⟩
    · exact ⟨v, hv, hj⟩

theorem Reach.from_region (h : s.Reach P g H U q) (ctrl : s.Controls keys ext) (B : Set V)
    (safe : ∀ v ∉ B, ∀ j ∈ q.footprint v, available s.hidden.length j)
    (j : V ⊕ ℕ) (old : available s.hidden.length j) (v : V) (hv : v ∈ B)
    (hj : j ∈ q.footprint v) : ∃ w ∈ B, j ∈ s.footprint w := by
  induction h generalizing v with
  | refl => exact ⟨v, hv, hj⟩
  | tail h step ih =>
    obtain ⟨w, hw, hj⟩ :=
      step.from_region (Reach.controls h ctrl) B _ (Reach.length_le h) safe j old v hv hj
    exact ih (fun v hv j hj => safe v hv j (step.footprint_le _ hj)) w hw hj

end Stage

namespace Local
variable {B : Set V} {A : Set E} {key : V → X → ℕ} {β γ : V ⊕ ℕ → K} {f : List (K × ℕ)}

theorem Outside.origin (h : Outside B A key s q β γ f) (reach : s.Reach P g H U q)
    (ctrl : s.Controls keys ext) (valid : ∀ v j, j ∈ s.footprint v → available s.hidden.length j)
    {v : V} {j : V ⊕ ℕ} (hj : j ∈ q.footprint v) :
    (∃ w, (v = w ∨ (v ∈ B ∧ w ∈ B)) ∧ j ∈ s.footprint w) ∨
      (v ∈ B ∧ ¬ available s.hidden.length j) := by
  by_cases hv : v ∈ B
  · by_cases hj' : available s.hidden.length j
    · obtain ⟨w, hw, hi⟩ := reach.from_region ctrl B
        (fun v hv j hj => valid v j (by rwa [h.footprint v hv] at hj)) j hj' v hv hj
      exact .inl ⟨w, .inr ⟨hv, hw⟩, hi⟩
    · exact .inr ⟨hv, hj'⟩
  · exact .inl ⟨v, .inl rfl, by rwa [h.footprint v hv] at hj⟩

end Local
end Unification.OmegaNetworks.Sphere.Surface
end

/-! # Number of bundle incidences after routing -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open Classical Finset
variable {F V I : Type} [Field F] {a b : Wire} {d : ℕ}

/-- A unit width on every bundle specializes the arity estimates to degree. -/
private abbrev thin (G : Bundled F a b) : Bundled F .unit .unit where
  V := G.V
  E := G.E
  state _ := Unit
  width _ := 1
  code _ := binaryCode _ _ (by simp)
  src := G.src
  dst := G.dst
  left := Empty.elim
  right := Empty.elim
  station _ _ _ _ := 1
  locality _ _ _ _ _ _ _ _ _ _ := rfl

private theorem thin_arity (G : Bundled F a b) (v : G.V) : (thin G).arity v = G.degree v := by
  simp [Bundled.arity, Bundled.degree, thin]

namespace Fanout
variable {G : Bundled F a b} {T : Trie V d} (H : Fanout G T I)

private abbrev unitFan : Fanout (thin G) T I :=
  ⟨H.site, H.one, H.near, H.group⟩

private theorem fan_arity (v : Node G.V d) : H.route.net.degree v = H.unitFan.route.net.arity v := by
  rw [← thin_arity]
  unfold Bundled.arity
  rfl

theorem fan_degree {k : ℕ} (hk : ∀ v, G.degree v ≤ k) (v : Node G.V d) :
    H.route.net.degree v ≤ 2 * k := by
  rw [fan_arity]
  cases v with
  | inl v => rw [Routes.old_arity, thin_arity]; have := hk v; omega
  | inr v =>
    refine (H.unitFan.relay_le v).trans ?_
    rw [thin_arity]
    exact Nat.mul_le_mul_left 2 (hk _)

end Fanout
end Unification.OmegaNetworks.Sphere.Layout
end

/-!
# Diagrams with prescribed ordered station tables

Local recipes see only the two exterior strings and two lists of bundle
words. The incidence bijections preserve bundle offsets at both ends.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Transcript Finset Classical Unification.OmegaNetworks.Sphere.Layout

variable {F : Type} {a b : Wire}

structure Drawing (G : Bundled F a b) where
  left : Side G.left G.src
  right : Side G.right G.dst
  recipe : G.V → Recipe F

namespace Drawing
variable {G : Bundled F a b} (D : Drawing G)

abbrev front (v : G.V) := D.left.panel G.width v
abbrev back (v : G.V) := D.right.panel G.width v

abbrev diagram : Diagram F a b where
  V := G.V
  E := G.Bit
  table v := (D.front v).table (D.back v) (D.recipe v)
  src := D.left.ports G.width
  dst := D.right.ports G.width

theorem source (e : G.Bit) : D.diagram.source e = G.src e.1 := D.left.owner G.width (.inr e)
theorem target (e : G.Bit) : D.diagram.target e = G.dst e.1 := D.right.owner G.width (.inr e)

theorem exterior (q : slots a ⊕ slots b) :
    Packing.portEnd D.diagram q = Sum.elim G.left G.right q := by
  cases q with
  | inl i => exact D.left.owner G.width (.inl i)
  | inr i => exact D.right.owner G.width (.inl i)

theorem arity (v : G.V) : D.diagram.arity v = G.arity v := by
  change wd (D.left.panel G.width v).wire + wd (D.right.panel G.width v).wire = _
  rw [Side.wd_panel, Side.wd_panel, Bundled.arity]
  omega

theorem count (v : G.V) : (D.front v).count + (D.back v).count = G.degree v := by
  change D.left.inner.count v + D.right.inner.count v = _
  simp only [Enum.count_eq, Fintype.card_subtype, card_filter, Bundled.degree]

theorem vertex (x : Val a) (y : Val b) (z : G.Bit → Bool) (v : G.V) :
    D.diagram.vertex x y z v =
      D.recipe v (D.left.view G.width v (bits a x) z) (D.right.view G.width v (bits b y) z) :=
  congrArg₂ (D.recipe v) (D.left.read G.width v (bits a x) z) (D.right.read G.width v (bits b y) z)

variable [Field F]

theorem eval
    (valid : ∀ x y s v, D.diagram.vertex x y (G.pack s) v = G.station v x y s)
    (invalid : ∀ x y z, z ∉ Set.range G.pack → ∃ v, D.diagram.vertex x y z v = 0) :
    D.diagram.eval = G.eval := by
  rw [← Bundled.eval_diagram]
  funext x y
  apply sum_congr rfl
  intro z _
  by_cases h : z ∈ Set.range G.pack
  · obtain ⟨s, rfl⟩ := h
    exact prod_congr rfl fun v _ => (valid x y s v).trans (G.vertex x y s v).symm
  · obtain ⟨v, hv⟩ := invalid x y z h
    exact (prod_eq_zero (mem_univ v) hv).trans (G.invalid x y z h).symm

end Drawing
end Unification.OmegaNetworks.Sphere.Order
end

/-! # Consecutive blocks on both sides of each physical station -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Transcript Finset Classical Unification.OmegaNetworks.Sphere.Layout

namespace Side
variable {X Y V E : Type} {f : X → V} {g : Y → V} {u v : E → V}
  (P : Side f u) (Q : Side g v) (w : E → ℕ) (a : V) (b : Bool)

def remote : (P.panel w a).Port → Bool × Option (V × ℕ)
  | .inl _ => (b, none)
  | .inr ⟨i, j⟩ => (b, some (Q.peer w ⟨P.inner.get a i, j⟩))

theorem adjacent (i j : (P.panel w a).Port)
    (h : (P.panel w a).number i + 1 = (P.panel w a).number j)
    (he : (P.panel w a).block i = (P.panel w a).block j) :
    P.remote Q w a b j = Diagram.advance (P.remote Q w a b i) := by
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · rfl
  · simp [Panel.block] at he
  · simp [Panel.block] at he
  · have hij : i = j := Fin.ext (Nat.succ.inj he)
    subst j
    rw [Panel.number_inner, Panel.number_inner] at h
    have hl : k.val + 1 = l.val := by dsimp only at h; omega
    obtain ⟨s, hs⟩ := Q.peer_offset w (P.inner.get a i)
    unfold remote
    simp only [hs, Diagram.advance, Option.map_some, Nat.add_assoc, hl]

end Side

namespace Drawing
variable {F : Type} {a b : Wire} {G : Bundled F a b} (D : Drawing G) (v : G.V)

private abbrev Both := (D.front v).Port ⊕ (D.back v).Port

private def place : D.Both v ≃ Fin (D.diagram.arity v) :=
  ((D.front v).port.symm.sumCongr (D.back v).port.symm).trans
    (positions (.pair (D.front v).wire (D.back v).wire))

private theorem left_val (i : (D.front v).Port) :
    (D.place v (.inl i)).val = (D.front v).number i := rfl

private theorem right_val (i : (D.back v).Port) :
    (D.place v (.inr i)).val = wd (D.front v).wire + (D.back v).number i := rfl

private theorem left_peer (i : (D.front v).Port) :
    D.diagram.peer v (D.place v (.inl i)) = D.left.remote D.right G.width v false i := by
  let e := positions (.pair (D.front v).wire (D.back v).wire)
  change D.diagram.portPeer v (e.symm (e (.inl ((D.front v).port.symm i)))) = _
  rw [Equiv.symm_apply_apply]
  change (false, (D.left.ports G.width ⟨v, (D.front v).port.symm i⟩).elim (fun _ => none)
    (fun j => some (D.right.peer G.width j))) = _
  rcases i with i | ⟨i, k⟩
  · rw [D.left.ports_ext G.width v i]; rfl
  · rw [D.left.ports_inner G.width v i k]; rfl

private theorem right_peer (i : (D.back v).Port) :
    D.diagram.peer v (D.place v (.inr i)) = D.right.remote D.left G.width v true i := by
  let e := positions (.pair (D.front v).wire (D.back v).wire)
  change D.diagram.portPeer v (e.symm (e (.inr ((D.back v).port.symm i)))) = _
  rw [Equiv.symm_apply_apply]
  change (true, (D.right.ports G.width ⟨v, (D.back v).port.symm i⟩).elim (fun _ => none)
    (fun j => some (D.left.peer G.width j))) = _
  rcases i with i | ⟨i, k⟩
  · rw [D.right.ports_ext G.width v i]; rfl
  · rw [D.right.ports_inner G.width v i k]; rfl

private def block : D.Both v → ℕ
  | .inl i => (D.front v).block i
  | .inr i => (D.front v).count + 1 + (D.back v).block i

private theorem block_lt (i : D.Both v) : D.block v i < G.degree v + 2 := by
  have hc := D.count v
  have ef : (D.front v).count = D.left.inner.count v := rfl
  cases i with
  | inl i => have := (D.front v).block_le i; unfold block; dsimp only; omega
  | inr i => have := (D.back v).block_le i; unfold block; dsimp only; omega

private theorem block_mono (i j : D.Both v) (h : (D.place v i).val ≤ (D.place v j).val) :
    D.block v i ≤ D.block v j := by
  have ef : (D.front v).count = D.left.inner.count v := rfl
  rcases i with i | i <;> rcases j with j | j
  all_goals simp only [left_val, right_val] at h
  all_goals simp only [block]
  · exact (D.front v).monotone i j h
  · have := (D.front v).block_le i; omega
  · have : (D.front v).number j < wd (D.front v).wire := Fin.isLt _
    omega
  · exact Nat.add_le_add_left ((D.back v).monotone i j (by omega)) _

private theorem block_next (i j : D.Both v)
    (h : (D.place v i).val + 1 = (D.place v j).val) (he : D.block v i = D.block v j) :
    D.diagram.peer v (D.place v j) = Diagram.advance (D.diagram.peer v (D.place v i)) := by
  have ef : (D.front v).count = D.left.inner.count v := rfl
  rcases i with i | i <;> rcases j with j | j
  all_goals simp only [block] at he
  · rw [left_peer, left_peer]
    exact D.left.adjacent D.right _ _ _ i j h he
  · have := (D.front v).block_le i; omega
  · have := (D.front v).block_le j; omega
  · rw [right_peer, right_peer]
    rw [right_val, right_val] at h
    apply D.right.adjacent D.left
    · exact Nat.add_left_cancel (by rwa [Nat.add_assoc] at h)
    · exact Nat.add_left_cancel he

theorem order {R : ℕ} (hR : ∀ v, G.degree v + 2 ≤ R) : D.diagram.PortOrder R := by
  intro v
  let block (i : Fin (D.diagram.arity v)) : Fin R :=
    ⟨D.block v ((D.place v).symm i), (D.block_lt v _).trans_le (hR v)⟩
  refine ⟨block, ?_, ?_⟩
  · intro i j h
    apply D.block_mono
    simpa only [Equiv.apply_symm_apply] using (show i.val ≤ j.val from h)
  · intro i j h he
    obtain ⟨i, rfl⟩ := (D.place v).surjective i
    obtain ⟨j, rfl⟩ := (D.place v).surjective j
    exact D.block_next v i j h (by simpa [block] using congrArg Fin.val he)

end Drawing
end Unification.OmegaNetworks.Sphere.Order
end

/-! # Decoding a bundle with its own finite alphabet -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Classical Unification.OmegaNetworks.Sphere.Layout

abbrev Decoder (α : Type) := List Bool → Option α

variable {α β : Type}

def decode (X : Type) (n : ℕ) (c : X ↪ (Fin n → Bool)) (tag : X → α) : Decoder α :=
  Function.extend (fun x => List.ofFn (c x)) (fun x => some (tag x)) (fun _ => none)

variable {X : Type} {n : ℕ} (c : X ↪ (Fin n → Bool)) (tag : X → α)

theorem decode_good (x : X) : decode X n c tag (List.ofFn (c x)) = some (tag x) :=
  Function.Injective.extend_apply
    (show Function.Injective (fun x => List.ofFn (c x)) from List.ofFn_injective.comp c.injective) _ _ x

theorem decode_none (x : List Bool) (h : ¬ ∃ j, List.ofFn (c j) = x) :
    decode X n c tag x = none := by simp [decode, Function.extend, h]

def Decoder.map (f : α → β) (D : Decoder α) : Decoder β := fun x => (D x).map f

theorem decode_comp (f : α → β) : decode X n c (f ∘ tag) = (decode X n c tag).map f := by
  funext x
  by_cases h : ∃ j, List.ofFn (c j) = x
  · obtain ⟨j, rfl⟩ := h
    simp [Decoder.map, decode_good]
  · simp [Decoder.map, decode_none _ _ _ h]

def padBits (u n : ℕ) (x : Fin n → Bool) : Fin (Diagram.padWidth u n) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else false

theorem padBits_injective (u n : ℕ) : Function.Injective (padBits u n) := by
  intro x y h
  funext i
  simpa [padBits] using congrFun h (Fin.castLE (Diagram.le_padWidth u n) i)

def Decoder.pad (u n : ℕ) (D : Decoder α) : Decoder α :=
  Function.extend (fun x => List.ofFn (padBits u n x)) (fun x => D (List.ofFn x)) (fun _ => none)

theorem decode_pad {F : Type} {a b : Wire} (G : Bundled F a b) (e : G.E) (u : ℕ)
    (tag : G.state e → α) :
    decode _ _ ((G.pad u).code e) tag = Decoder.pad u (G.width e) (decode _ _ (G.code e) tag) := by
  let w := G.width e
  have hp (s : G.state e) : (G.pad u).code e s = padBits u w (G.code e s) := rfl
  have hi : Function.Injective (fun z => List.ofFn (padBits u w z)) :=
    List.ofFn_injective.comp (padBits_injective u w)
  funext x
  by_cases h : ∃ z, List.ofFn (padBits u w z) = x
  · obtain ⟨z, rfl⟩ := h
    rw [Decoder.pad, hi.extend_apply]
    by_cases hz : ∃ s, G.code e s = z
    · obtain ⟨s, rfl⟩ := hz
      rw [← hp, decode_good, decode_good]
    · rw [decode_none, decode_none]
      · rintro ⟨s, hs⟩; exact hz ⟨s, List.ofFn_injective hs⟩
      · rintro ⟨s, hs⟩; exact hz ⟨s, hi hs⟩
  · rw [decode_none _ _ _ (fun ⟨s, hs⟩ => h ⟨G.code e s, hs⟩)]
    simp [Decoder.pad, Function.extend, show ¬ ∃ z, List.ofFn (padBits u (G.width e) z) = x from h]

end Unification.OmegaNetworks.Sphere.Order
end

/-!
# Local scripts

A script supplies the exterior order, a list of incident operands and
an operation on their decoded symbols. The rendered recipe names
operands by local bundle offsets only. Every source checks its own
bundle words, including those omitted by the operation.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Classical Finset Unification.OmegaNetworks.Sphere.Layout

abbrev Program (F α : Type) := List Bool → List Bool → List α → F
abbrev Call (α : Type) := Bool × ℕ × Decoder α

variable {F α V X : Type} {a b : Wire} {G : Bundled F a b}

structure Exterior (f : X → V) where
  ports : V → List X
  nodup : ∀ v, (ports v).Nodup
  mem : ∀ v i, i ∈ ports v ↔ f i = v

variable {f : X → V}

def Exterior.enum (B : Exterior f) : Enum f where
  count v := (B.ports v).length
  elem v := (List.Nodup.getEquiv _ (B.nodup v)).trans (Equiv.subtypeEquivRight (B.mem v))

theorem Exterior.values (B : Exterior f) (v : V) (x : X → Bool) :
    List.ofFn (fun i => x (B.enum.get v i)) = (B.ports v).map x := by
  change List.ofFn (x ∘ (B.ports v).get) = _
  rw [← List.map_ofFn, List.ofFn_get]

structure Script (G : Bundled F a b) (α : Type) where
  left : Exterior G.left
  right : Exterior G.right
  tag : ∀ e, G.state e ↪ α
  program : G.V → Program F α
  reads : G.V → List G.E
  incident : ∀ v e, e ∈ reads v → G.src e = v ∨ G.dst e = v
  run : ∀ v x y z, G.station v x y z =
    program v ((left.ports v).map (bits a x)) ((right.ports v).map (bits b y))
      ((reads v).map fun e => tag e (z e))

def Call.read (t : Call α) (x y : View) : Option α :=
  t.2.2 (((if t.1 then y else x).2[t.2.1]?).getD [])

def render [Zero F] (f : Program F α) (reads checks : List (Call α)) : Recipe F :=
  fun x y => if ∀ c ∈ checks ++ reads, c.read x y ≠ none then
    f x.1 y.1 (reads.filterMap (fun c => c.read x y)) else 0

namespace Script
variable (p : Script G α)

abbrev source : Side G.left G.src := ⟨p.left.enum, Enum.any G.src⟩
abbrev target : Side G.right G.dst := ⟨p.right.enum, Enum.any G.dst⟩

def signal (e : G.E) := decode _ _ (G.code e) (p.tag e)

def call (v : G.V) (e : G.E) : Call α :=
  if G.src e = v then (false, (p.source.inner.index e).val, p.signal e)
  else (true, (p.target.inner.index e).val, p.signal e)

def checks (v : G.V) := (univ.filter fun e => G.src e = v).toList

abbrev drawing [Field F] : Drawing G where
  left := p.source
  right := p.target
  recipe v := render (p.program v) ((p.reads v).map (p.call v))
    ((checks (G := G) v).map (p.call v))

theorem read_side {X E V : Type} {l : X → V} {f : E → V} (S : Side l f)
    (w : E → ℕ) (x : X → Bool) (s : Side.Bit w → Bool) (e : E) :
    (((S.view w (f e) x s).2[(S.inner.index e).val]?).getD []) =
      List.ofFn (fun i => s ⟨e, i⟩) := by
  let q (e : E) := List.ofFn (fun i => s ⟨e, i⟩)
  change ((List.ofFn (fun j => q (S.inner.get (f e) j)))[(S.inner.index e).val]?).getD [] = q e
  simp

theorem read_call (v : G.V) (e : G.E) (h : G.src e = v ∨ G.dst e = v)
    (x : Val a) (y : Val b) (z : G.Bit → Bool) :
    (p.call v e).read (p.source.view G.width v (bits a x) z) (p.target.view G.width v (bits b y) z) =
      p.signal e (List.ofFn fun i => z ⟨e, i⟩) := by
  by_cases hs : G.src e = v
  · subst v
    simp only [call, ite_true, Call.read, Bool.false_eq_true, ite_false]
    rw [read_side]
  · have he := h.resolve_left hs
    subst v
    simp only [call, ite_eq_right hs, Call.read, ite_true]
    rw [read_side]

variable [Field F]

private theorem valid (x : Val a) (y : Val b) (s : G.State) (v : G.V) :
    p.drawing.diagram.vertex x y (G.pack s) v = G.station v x y s := by
  rw [Drawing.vertex, p.run]
  let l := p.source.view G.width v (bits a x) (G.pack s)
  let r := p.target.view G.width v (bits b y) (G.pack s)
  have h (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
      (p.call v e).read l r = some (p.tag e (s e)) :=
    (p.read_call v e he _ _ _).trans (decode_good (G.code e) (p.tag e) (s e))
  have hv : ∀ c ∈ (checks (G := G) v).map (p.call v), c.read l r ≠ none := by
    simp only [List.forall_mem_map, checks, mem_toList, mem_filter, mem_univ, true_and]
    intro e he
    rw [h e (.inl he)]
    exact Option.some_ne_none _
  have hr (es : List G.E) (hs : es ⊆ p.reads v) :
      (es.map (p.call v)).filterMap (fun c => c.read l r) = es.map (fun e => p.tag e (s e)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, List.filterMap_cons, h e (p.incident _ _ (hs (by simp)))]
      exact congrArg _ (ih (fun _ ht => hs (List.mem_cons_of_mem _ ht)))
  change render _ _ _ l r = _
  have ha : ∀ c ∈ (p.reads v).map (p.call v), c.read l r ≠ none := by
    rw [List.forall_mem_map]
    intro e he
    rw [h e (p.incident _ _ he)]
    exact Option.some_ne_none _
  rw [render, ite_eq_left (List.forall_mem_append.mpr ⟨hv, ha⟩), hr _ (fun _ he => he)]
  exact congrArg₂ (fun a b => p.program v a b _) (p.left.values _ _) (p.right.values _ _)

private theorem invalid (x : Val a) (y : Val b) (z : G.Bit → Bool) (h : z ∉ Set.range G.pack) :
    ∃ v, p.drawing.diagram.vertex x y z v = 0 := by
  have he : ∃ e, ¬ ∃ t, List.ofFn (G.code e t) = List.ofFn (fun i => z ⟨e, i⟩) := by
    by_contra! hh
    choose s hs using hh
    exact h ⟨s, funext fun j => congrFun (List.ofFn_injective (hs j.1)) j.2⟩
  obtain ⟨e, he⟩ := he
  refine ⟨G.src e, ?_⟩
  rw [Drawing.vertex]
  apply ite_eq_right
  intro h'
  have hx := h' (p.call (G.src e) e) (List.mem_append_left _ (List.mem_map_of_mem (by simp [checks])))
  exact hx ((p.read_call (G.src e) e (.inl rfl) _ _ _).trans (decode_none _ _ _ he))

theorem eval : p.drawing.diagram.eval = G.eval := p.drawing.eval p.valid p.invalid

end Script
end Unification.OmegaNetworks.Sphere.Order
end

/-!
# Counting physical table names

Boundedly many whole records are selected from finite dictionaries.
The exponent depends on the number of bundles read, never on their bit
width. The bound is uniform over all global station and edge names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Finset Classical Unification.OmegaNetworks.Sphere.Layout

variable {α F : Type}

def strings (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] ((s ×ˢ strings s n).image fun p => p.1 :: p.2)

theorem mem_strings (s : Finset α) (n : ℕ) (l : List α)
    (hl : l.length ≤ n) (h : ∀ x ∈ l, x ∈ s) : l ∈ strings s n := by
  induction n generalizing l with
  | zero => simp [strings, List.length_eq_zero_iff.mp (by omega : l.length = 0)]
  | succ n ih =>
    cases l with
    | nil => exact mem_insert_self _ _
    | cons x l =>
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨(x, l), mem_product.mpr ⟨h x (by simp), ?_⟩, rfl⟩
      exact ih _ (Nat.succ_le_succ_iff.mp hl) (fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem card_strings (s : Finset α) (n : ℕ) : (strings s n).card ≤ (s.card + 1) ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
    rw [card_product, pow_succ', add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

def Panel.ofList (e : ℕ) (xs : List ℕ) : Panel := ⟨e, xs.length, xs.get⟩

private theorem panel_roundtrip (p : Panel) : Panel.ofList p.ext (List.ofFn p.width) = p := by
  cases p with
  | mk e n f =>
    simp only [Panel.ofList, Panel.mk.injEq, true_and, List.length_ofFn]
    exact Function.hfunext (by simp) (fun i j h => by simp [Fin.val_eq_val_of_heq h])

def panels (k u : ℕ) : Finset Panel :=
  ((range (u + 1)) ×ˢ strings (range (u + 1)) k).image fun p => Panel.ofList p.1 p.2

theorem panel_mem (p : Panel) {k u : ℕ} (hk : p.count ≤ k) (hu : wd p.wire ≤ u) :
    p ∈ panels k u := by
  rw [Panel.wd_wire] at hu
  refine mem_image.mpr ⟨(p.ext, List.ofFn p.width), mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_strings _ _ _ (by simpa using hk) ?_⟩, panel_roundtrip p⟩
  rintro _ hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have h : p.width i ≤ p.size := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact mem_range.mpr (by omega)

theorem panel_count (k u : ℕ) : (panels k u).card ≤ (u + 1) * (u + 2) ^ k := by
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (by simpa only [card_range] using card_strings (range (u + 1)) k)

def calls (d : Finset (Decoder α)) (k : ℕ) : Finset (Call α) :=
  univ ×ˢ (range k ×ˢ d)

def menu [Zero F] (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ) : Finset (Table F) :=
  let side := panels k u
  let args := strings (calls dec k) k
  ((side ×ˢ side) ×ˢ (ops ×ˢ (args ×ˢ args))).image fun s =>
    s.1.1.table s.1.2 (render s.2.1 s.2.2.1 s.2.2.2)

theorem menu_count [Zero F] (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ) :
    (menu ops dec k u).card ≤ ((u + 1) * (u + 2) ^ k) ^ 2 * ops.card * ((2 * k * dec.card + 1) ^ k) ^ 2 := by
  have ha : (strings (calls dec k) k).card ≤ (2 * k * dec.card + 1) ^ k := by
    simpa [calls, mul_assoc] using card_strings (calls dec k) k
  refine card_image_le.trans ?_
  rw [card_product, card_product, card_product, card_product, ← pow_two, ← pow_two, ← mul_assoc]
  gcongr
  exact panel_count _ _

namespace Script
variable [Field F] {a b : Wire} {G : Bundled F a b} (s : Script G α)
  (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ)

theorem menu_mem (ho : ∀ v, s.program v ∈ ops) (hc : ∀ e, s.signal e ∈ dec)
    (hw : ∀ v, G.arity v ≤ u) (hv : ∀ v, G.degree v ≤ k) (hr : ∀ v, (s.reads v).length ≤ k)
    (v : G.V) : s.drawing.diagram.table v ∈ menu ops dec k u := by
  let L := s.drawing.front v
  let R := s.drawing.back v
  have hdeg : L.count + R.count ≤ k := (s.drawing.count v).trans_le (hv v)
  have hwidth : wd L.wire + wd R.wire ≤ u := (s.drawing.arity v).trans_le (hw v)
  have hm (e : G.E) (he : G.src e = v ∨ G.dst e = v) : s.call v e ∈ calls dec k := by
    unfold call calls
    split_ifs with h
    · have h' : (s.source.inner.index e).val < L.count := by
        change _ < s.source.inner.count v
        rw [← h]
        exact Fin.isLt _
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (h'.trans_le (show L.count ≤ k by omega)), hc e⟩⟩
    · have h' : (s.target.inner.index e).val < R.count := by
        change _ < s.target.inner.count v
        rw [← he.resolve_left h]
        exact Fin.isLt _
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (h'.trans_le (show R.count ≤ k by omega)), hc e⟩⟩
  have hl (l : List G.E) (hn : l.length ≤ k) (hi : ∀ e ∈ l, G.src e = v ∨ G.dst e = v) :
      l.map (s.call v) ∈ strings (calls dec k) k := by
    refine mem_strings _ _ _ (by simpa using hn) ?_
    rintro _ h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact hm e (hi e he)
  let c := checks (G := G) v
  have hn : c.length ≤ k := by
    have : c.length = L.count := by
      change (univ.filter fun e => G.src e = v).toList.length = s.source.inner.count v
      rw [Enum.count_eq, Fintype.card_subtype, length_toList]
    omega
  refine mem_image.mpr ⟨((L, R), s.program v, (s.reads v).map (s.call v), c.map (s.call v)), ?_, rfl⟩
  simp only [mem_product]
  refine ⟨⟨panel_mem _ (by omega) (by omega), panel_mem _ (by omega) (by omega)⟩,
    ho v, hl _ (hr v) (s.incident v), hl _ hn ?_⟩
  simp only [c, checks, mem_toList, mem_filter, mem_univ, true_and]
  exact fun _ h => .inl h

end Script
end Unification.OmegaNetworks.Sphere.Order
end

/-! # One equality program suffices for all relay and hub tables -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Classical Unification.OmegaNetworks.Sphere.Layout Finset

variable {F α V E X Y : Type} {a b : Wire} {G : Bundled F a b}

def Exterior.lift {f : X → V} (P : Exterior f) (Y : Type) :
    Exterior (Sum.inl ∘ f : X → V ⊕ Y) where
  ports := Sum.elim P.ports (fun _ => [])
  nodup := by rintro (v|v); exact P.nodup v; simp
  mem := by rintro (v|v) i <;> simp [P.mem]

def pairs (l : List (E × E)) : List E := l.flatMap (fun p => [p.1, p.2])

theorem length_pairs (l : List (E × E)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => change (p.1 :: p.2 :: pairs l).length = _; simp [ih]; omega

theorem pairs_forall (l : List (E × E)) (p : E → Prop) :
    (∀ e ∈ pairs l, p e) ↔ ∀ t ∈ l, p t.1 ∧ p t.2 := by
  simp [pairs]
  grind

def equalPairs : List α → Prop
  | [] => True
  | [_] => False
  | x :: y :: l => x = y ∧ equalPairs l

def checkPairs [Field F] : Program F α := fun _ _ l => if equalPairs l then 1 else 0

theorem checkPairs_eq [Field F] (f : E → α) (l : List (E × E)) (x y : List Bool) :
    checkPairs x y ((pairs l).map f) = if ∀ p ∈ l, f p.1 = f p.2 then (1 : F) else 0 := by
  have h : equalPairs ((pairs l).map f) ↔ ∀ p ∈ l, f p.1 = f p.2 := by
    induction l with
    | nil => simp [pairs, equalPairs]
    | cons p l ih =>
      change (f p.1 = f p.2 ∧ equalPairs ((pairs l).map f)) ↔ _
      rw [List.forall_mem_cons, ih]
  simp only [checkPairs, h]

namespace Script
variable (p : Script G α)

abbrev pad (u : ℕ) : Script (G.pad u) α :=
  ⟨p.left, p.right, p.tag, p.program, p.reads, p.incident, p.run⟩

theorem signal_pad (u : ℕ) (e : G.E) :
    (p.pad u).signal e = Decoder.pad u (G.width e) (p.signal e) := decode_pad _ _ _ _

variable (R : Routes G Y)

def endpoint (v : G.V) (e : G.E) : R.Hop :=
  if G.src e = v then ⟨e, 0⟩ else ⟨e, Fin.last _⟩

private theorem endpoint_incident (v : G.V) (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
    R.src (endpoint R v e) = .inl v ∨ R.dst (endpoint R v e) = .inl v := by
  unfold endpoint
  split_ifs with h
  · exact .inl (by simp [Routes.src, h])
  · exact .inr (by simp [Routes.dst, he.resolve_left h])

private def routeTag (i : R.Hop) := p.tag i.1

private theorem endpoint_tag (v : G.V) (s : R.Data) (e : G.E) :
    p.routeTag R (endpoint R v e) (s (endpoint R v e)) = p.tag e (R.read v s e) := by
  unfold Routes.read
  by_cases h : G.src e = v
  · rw [ite_eq_left h, show endpoint R v e = ⟨e, 0⟩ from ite_eq_left h]
    rfl
  · rw [ite_eq_right h, show endpoint R v e = ⟨e, Fin.last _⟩ from ite_eq_right h]
    rfl

abbrev Visit := Σ e, Fin (R.length e)
def visits (v : Y) := univ.filter (fun i : Visit R => R.via i.1 i.2 = v)
def ends (i : Visit R) : R.Hop × R.Hop := (⟨i.1, i.2.castSucc⟩, ⟨i.1, i.2.succ⟩)
def matched (v : Y) := (visits R v).toList.map (ends R)

variable [Field F] [Fintype Y]

abbrev route : Script R.net α where
  left := p.left.lift Y
  right := p.right.lift Y
  tag := p.routeTag R
  program := Sum.elim p.program (fun _ => checkPairs)
  reads := Sum.elim (fun v => (p.reads v).map (endpoint R v)) (fun v => pairs (matched R v))
  incident := by
    rintro (v|v) e he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact endpoint_incident R v i (p.incident v i hi)
    · have h : ∀ e ∈ pairs (matched R v), R.src e = .inr v ∨ R.dst e = .inr v := by
        rw [pairs_forall]
        rintro _ hs
        obtain ⟨⟨i, j⟩, hi, rfl⟩ := List.mem_map.mp hs
        have hj := (mem_filter.mp (mem_toList.mp hi)).2
        exact ⟨.inr (by simp [ends, Routes.dst, hj]), .inl (by simp [ends, Routes.src, hj])⟩
      exact h e he
  run := by
    rintro (v|v) x y z
    · change G.station v x y (R.read v z) =
        p.program v _ _ (((p.reads v).map (endpoint R v)).map (fun e => p.routeTag R e (z e)))
      rw [p.run, List.map_map]
      simp only [Function.comp_def, endpoint_tag]
      rfl
    · change (if R.Valid v z then 1 else 0) =
        checkPairs [] [] ((pairs (matched R v)).map (fun e => p.routeTag R e (z e)))
      rw [checkPairs_eq]
      have he : (∀ i ∈ matched R v,
          p.routeTag R i.1 (z i.1) = p.routeTag R i.2 (z i.2)) ↔ R.Valid v z := by
        simp only [matched, List.forall_mem_map, mem_toList, visits, mem_filter, mem_univ, true_and,
          ends, routeTag, Routes.Valid, Sigma.forall]
        constructor
        · exact fun h e j hj => (p.tag e).injective (h e j hj)
        · exact fun h e j hj => congrArg (p.tag e) (h e j hj)
      simp only [he]

private theorem visit_count (v : Y) : (visits R v).card ≤ R.net.degree (.inr v) := by
  unfold visits Bundled.degree
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [card_filter, Fintype.sum_sigma, Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  rw [Fin.sum_univ_succ]
  simp [Routes.src]

theorem length_route (v : Y) : ((p.route R).reads (.inr v)).length ≤ 2 * R.net.degree (.inr v) := by
  change (pairs (matched R v)).length ≤ _
  rw [length_pairs, matched, List.length_map, length_toList]
  exact Nat.mul_le_mul_left _ (visit_count R v)

end Script
end Unification.OmegaNetworks.Sphere.Order
end

/-! A station reads a list of ordinary keys; repeated reads are allowed. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Unification.OmegaNetworks.Sphere.Layout Surface.Stage

variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}

structure Rules (S : Sharing C a b Y) where
  left : Exterior S.left
  right : Exterior S.right
  tag : ∀ k, Y.state k ↪ Symbol (M * t)
  label : Place C → Label F (M * r) (M * t)
  reads : Place C → List K
  seen : ∀ i k, k ∈ reads i → k ∈ S.reads i
  run : ∀ i x y s a' b', (item C i).table (S.param x y s) a' b' =
    label i ((left.ports i).map (bits a x)) ((right.ports i).map (bits b y))
      ((reads i).map fun k => tag k (s k)) a'.val b'.val

namespace Rules
variable {S : Sharing C a b Y} (L : Rules S)
def signal (k : K) := decode _ _ (Y.code k) (L.tag k)
end Rules

end Unification.OmegaNetworks.Sphere.Order
end

/-! An ordinary hub compares each visible key with its local storage copy. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Unification.OmegaNetworks.Sphere.Layout Finset Classical

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) (v : V)

def contacts : Finset S.Edge :=
  univ.filter fun e => e.1 ∈ S.seen v ∧ (S.source e = .inr (.inl v) ∨ S.target e = .inr (.inl v))

def mates (i : ↥(contacts S v)) : S.Edge × S.Edge :=
  (i.val, ⟨i.val.1, .inl ⟨v, (mem_filter.mp i.property).2.1⟩⟩)

def hubReads : List S.Edge := pairs ((contacts S v).attach.toList.map (mates S v))

omit [Field F] in
theorem hub_meets : ∀ e ∈ hubReads S v, S.source e = .inr (.inl v) ∨ S.target e = .inr (.inl v) := by
  unfold hubReads
  rw [pairs_forall]
  rintro _ he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact ⟨(mem_filter.mp i.property).2.2, .inl rfl⟩

theorem hub_eval {α : Type} (tag : ∀ k, Y.state k ↪ α) (z : S.State) (x y : List Bool) :
    checkPairs x y ((hubReads S v).map (fun e => tag e.1 (z e))) =
      if S.checks (.inr (.inl v)) z then (1 : F) else 0 := by
  rw [hubReads, checkPairs_eq]
  simp only [List.forall_mem_map, mem_toList, mem_attach, true_implies]
  congr 1
  apply propext
  constructor
  · intro h k j hj e he
    have hj' : v = j.val := Sum.inl.inj (Sum.inr.inj hj)
    subst v
    let i : ↥(contacts S j.val) := ⟨⟨k, e⟩, mem_filter.mpr ⟨mem_univ _, j.property, he⟩⟩
    exact (tag k).injective (h i)
  · intro h i
    obtain ⟨_, hs, he⟩ := mem_filter.mp i.property
    exact congrArg (tag i.val.1) (h _ ⟨v, hs⟩ rfl i.val.2 he)

theorem length_hubReads : (hubReads S v).length ≤ 2 * S.base.degree (.inr (.inl v)) := by
  rw [hubReads, length_pairs, List.length_map, length_toList, card_attach]
  apply Nat.mul_le_mul_left
  simp only [contacts, card_filter, Bundled.degree, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> grind

end Unification.OmegaNetworks.Sphere.Order
end

/-! Local operations for reassembling chunk states and evaluating sphere forms. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Unification.OmegaNetworks.Sphere.Layout Surface.Stage Classical

inductive Signal (M r t : ℕ) where
  | key : Symbol (M * t) → Signal M r t
  | front : Wedge r → Signal M r t
  | back : Wedge t → Signal M r t

variable {M r t : ℕ}

abbrev Args (M r t : ℕ) := List (Symbol (M * t)) × (Fin M → Wedge r) × (Fin M → Wedge t)

def symbols (u : Args M r t) : List (Signal M r t) :=
  u.1.map .key ++ List.ofFn (fun j => .front (u.2.1 j)) ++ List.ofFn (fun j => .back (u.2.2 j))

private theorem symbols_injective : Function.Injective (symbols (M := M) (r := r) (t := t)) := by
  rintro ⟨x, a, b⟩ ⟨x', a', b'⟩ h
  unfold symbols at h
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_ofFn, List.length_map] at hl
  obtain ⟨h, hb⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn, List.length_map]; omega)
  obtain ⟨hx, ha⟩ := List.append_inj h (by simp only [List.length_map]; omega)
  have hx' := Function.Injective.list_map (fun _ _ he => Signal.key.inj he) hx
  have ha' : a = a' := funext fun i => Signal.front.inj (congrFun (List.ofFn_injective ha) i)
  have hb' : b = b' := funext fun i => Signal.back.inj (congrFun (List.ofFn_injective hb) i)
  exact Prod.ext hx' (Prod.ext ha' hb')

variable {F : Type} [Field F]

def load (f : Label F (M * r) (M * t)) : Program F (Signal M r t) :=
  fun x y => Function.extend symbols
    (fun u => f x y u.1 (Chunk.join u.2.1) (Chunk.join u.2.2)) (fun _ => 0)

theorem load_symbols (f : Label F (M * r) (M * t)) (x y : List Bool) (u : Args M r t) :
    load f x y (symbols u) = f x y u.1 (Chunk.join u.2.1) (Chunk.join u.2.2) :=
  symbols_injective.extend_apply _ _ u

def Signal.first : Signal M r t → Wedge r
  | .front a => a
  | _ => ⟨[], by simp⟩

def Signal.second : Signal M r t → Wedge t
  | .back a => a
  | _ => ⟨[], by simp⟩

def chamber {α : Type} (g : α → Wedge r) (z : List F) : Program F α :=
  fun _ _ u => wick fieldKernel (z.zipWith (fun v s => Surface.modes v (g s)) u).flatten

theorem chamber_eval {α I : Type} (g : α → Wedge r) (h : I → α) (z : I → F)
    (l : List I) (x y : List Bool) :
    chamber g (l.map z) x y (l.map h) = Layout.read z (g ∘ h) l := by
  unfold chamber Layout.read
  congr 1
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.flatten_cons, List.flatMap_cons, ih,
      Function.comp_apply]

end Unification.OmegaNetworks.Sphere.Order
end

/-!
# Summing widths at cells and throughout the surface

The many untouched auxiliaries use their individual level bounds.
Charge all other residues by the private-species estimate, and use
the global number of collectors for the remaining legs.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real Packing
open SphereScale (Scales size budget probes q)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

include hr s ha hM in
private theorem seam_load (v : V) :
    push S.src (seamWidth C e) v + push S.dst (seamWidth C e) v ≤ 5 * (budget g : ℝ) ^ 2 * D * T := by
  let c := 5 * (budget g : ℝ) * D * T
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ (S.seamDegree v : ℝ) * c := by
      simp only [push, seamDegree, Packing.degree_sum, Packing.arityCost,
        ← sum_add_distrib, Nat.cast_sum, sum_mul, Nat.cast_add, add_mul, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
      apply sum_le_sum
      intro i _
      have hh : seamWidth C e i ≤ c := hr.seam_le s ha hM i
      split_ifs <;> linarith only [hh]
    _ ≤ budget g * c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr.seams v)) hc
    _ = _ := by unfold c; ring

include hr s ha hb hM

private theorem site_load (v : V) (f : Place C → ℝ) (hf : ∀ i, f i ≤ legWidth C i)
    (A : ℝ) (hA : 0 ≤ A) (h : ∀ i, ¬thin i → f i ≤ A) :
    ∑ j, f ⟨v, j⟩ ≤ (budget g : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * A := by
  have h₁ := hr.station_sum v (10 * (budget g : ℝ) * ((m : ℝ) * B)) A (by positivity) hA f
    (fun i hi => (hf i).trans (hr.thin_le s ha hb hM i hi)) h
  refine h₁.trans (add_le_add_left ?_ _)
  have hlarge : 16000 ≤ (budget g : ℝ) := by
    exact_mod_cast (show 16000 ≤ budget g by have := SphereScale.budget_large g; omega)
  calc
    _ = 16000 * (budget g : ℝ) * D * ((m : ℝ) * B * size ℓ D) := by unfold probes; push_cast; ring
    _ ≤ (budget g : ℝ) * budget g * D * T := by gcongr; exact_mod_cast s.lower
    _ = _ := by ring

theorem total_load : (∑ i, legWidth C i) + (∑ j, seamWidth C e j) ≤ 17 * (budget g : ℝ) ^ 2 * W := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have sum_cell (f : V → ℝ) (A : ℝ) (hA : 0 ≤ A) (hf : ∀ v, f v ≤ A * D * T) :
      ∑ v, f v ≤ A * W := by
    have he := sum_le_card_nsmul univ f _ (fun i _ => hf i)
    simp only [card_univ, nsmul_eq_mul] at he
    linarith only [he, mul_le_mul_of_nonneg_left hr.occupied hA]
  have hseam : ∑ j, seamWidth C e j ≤ 5 * (budget g : ℝ) ^ 2 * W := by
    rw [← sum_push S.src]
    apply sum_cell _ _ (by positivity)
    intro v
    exact (le_add_of_nonneg_right (push_nonneg S.dst _ (fun _ => proxy_nonneg ..) _)).trans
      (hr.seam_load s ha hM v)
  let f (i : Place C) := if G.frozen i then 0 else legWidth C i
  have hmob : ∑ i, f i ≤ 2 * (budget g : ℝ) ^ 2 * W := by
    rw [Fintype.sum_sigma]
    apply sum_cell _ _ (by positivity)
    intro v
    have hf (i : Place C) : f i ≤ legWidth C i := by
      unfold f
      split_ifs <;> first | exact legWidth_nonneg .. | rfl
    have hh := hr.site_load s ha hb hM v f hf ((D : ℝ) ^ 3 * (T / (q ℓ D : ℝ))) (by positivity)
      (fun i _ => by unfold f; split_ifs with hi; positivity; exact hr.residue_le s ha hb hM i hi)
    have he : (D : ℝ) ^ 5 * ((D : ℝ) ^ 3 * (T / (q ℓ D : ℝ))) ≤ T := by
      rw [← mul_assoc, ← pow_add]
      exact (room s.Dpos (by decide)).trans
        (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast s.Dpos)))
    have hp : 1 ≤ (budget g : ℝ) ^ 2 * D := by
      have : 1 ≤ budget g ^ 2 * D :=
        Nat.mul_pos (pow_pos (by have := SphereScale.budget_large g; omega) _) s.Dpos
      exact_mod_cast this
    linarith only [hh, he, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg T)]
  have hfix : ∑ i : {i // G.frozen i}, legWidth C i.val ≤ 10 * (budget g : ℝ) ^ 2 * W := by
    have hh := sum_le_card_nsmul univ _ _ (fun (i : {i // G.frozen i}) _ => hr.leg_le s ha hb hM i.val)
    simp only [card_univ, nsmul_eq_mul] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left hr.collectors (Nat.cast_nonneg (budget g))]
  have hsplit : (∑ i, legWidth C i) = ∑ i : {i // G.frozen i}, legWidth C i.val + ∑ i, f i := by
    rw [← sum_subtype (univ.filter G.frozen) (by simp) (legWidth C), sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f
    split_ifs <;> simp
  linarith only [hsplit, hmob, hfix, hseam]

variable [Field F] [Fintype K]

theorem chamber_load (v : V) : S.backdrop.chamberLoad e v ≤ T / (D : ℝ) ^ (ℓ + 2) * sqrt M := by
  have hs := hr.seam_load s ha hM v
  have hl := hr.site_load s ha hb hM v (legWidth C) (fun _ => le_rfl)
    (10 * (budget g : ℝ) * D * T) (by positivity) (fun i _ => hr.leg_le s ha hb hM i)
  have hD : 16 ≤ (D : ℝ) := by exact_mod_cast (show 16 ≤ D by have := s.bound; omega)
  have hD' : 1 ≤ (D : ℝ) := by linarith
  have hg : (budget g : ℝ) ≤ D := by exact_mod_cast (show budget g ≤ D by have := s.large; omega)
  have hs' : S.backdrop.chamberLoad e v ≤ 6 * (budget g : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * (10 * budget g * D * T) := by
    change push S.src _ v + push S.dst _ v + push Sigma.fst (legWidth C) v ≤ _
    rw [show push Sigma.fst (legWidth C) v = ∑ j, legWidth C ⟨v, j⟩ from sum_place _ _]
    linarith only [hs, hl]
  have hm : sqrt (M : ℝ) = q ℓ D := by
    rw [hM, SphereScale.chunks, Nat.cast_pow, sqrt_sq (by positivity)]
  calc
    _ ≤ _ := hs'
    _ ≤ 6 * (D : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * (10 * D * D * T) := by gcongr
    _ ≤ 16 * (D : ℝ) ^ 7 * T := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD' (by decide : 3 ≤ 7))
        (Nat.cast_nonneg T)]
    _ ≤ (D : ℝ) ^ 8 * T := by rw [pow_succ' (D : ℝ) 7]; gcongr
    _ ≤ _ := by
      rw [hm, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((D : ℝ) ^ 8),
        mul_assoc, ← pow_add, q, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD' (by omega)) (by positivity)

end Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo.Raw

/-!
# Finite keys for the motion history

A cell's private selector has its original name. Each new ordinary
residue wire is numbered by the previous stack length.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout
open scoped Classical
open Finset Surface

abbrev Key (V : Type) (ns : List ℕ) := V ⊕ Fin ns.length

namespace Key
variable {V : Type}

def name (ns : List ℕ) : Key V ns ↪ V ⊕ ℕ :=
  (Function.Embedding.refl _).sumMap ⟨Fin.val, Fin.val_injective⟩

theorem available (ns : List ℕ) (i : Key V ns) : Surface.available ns.length (name ns i) := by
  cases i with
  | inl _ => exact trivial
  | inr i => exact i.isLt

theorem exists_name (ns : List ℕ) (i : V ⊕ ℕ) (hi : Surface.available ns.length i) :
    ∃ j, name ns j = i := by
  cases i with
  | inl i => exact ⟨.inl i, rfl⟩
  | inr i => exact ⟨.inr ⟨i, hi⟩, rfl⟩

def filter [Fintype V] (ns : List ℕ) (s : Finset (V ⊕ ℕ)) : Finset (Key V ns) :=
  univ.filter fun i => name ns i ∈ s

@[simp] theorem mem_filter [Fintype V] {ns : List ℕ} {s : Finset (V ⊕ ℕ)} {i : Key V ns} :
    i ∈ filter ns s ↔ name ns i ∈ s := by simp [filter]

theorem card_filter [Fintype V] (ns : List ℕ) (s : Finset (V ⊕ ℕ)) :
    (filter ns s).card ≤ s.card := by
  rw [← card_map (name ns)]
  apply card_le_card
  rintro _ he
  obtain ⟨i, hi, rfl⟩ := mem_map.mp he
  exact mem_filter.mp hi

def order : (ns : List ℕ) → Fin ns.length → ℕ
  | [] => Fin.elim0
  | n :: ns => Fin.snoc (order ns) n

theorem order_mem (ns : List ℕ) (i : Fin ns.length) : order ns i ∈ ns := by
  induction ns with
  | nil => exact i.elim0
  | cons n ns ih =>
    induction i using Fin.lastCases with
    | last => simp [order]
    | cast i => simp [order, ih i]

def alphabet (Y : Alphabet V) (t : ℕ) (ns : List ℕ) : Alphabet (Key V ns) where
  state := Sum.elim Y.state fun j => Level t (order ns j)
  fs := Sum.rec Y.fs (fun j => inferInstanceAs (Fintype (Level t (order ns j))))
  width := Sum.elim Y.width fun j => Chunk.width t (order ns j)
  code := Sum.rec Y.code (fun j => binaryCode (Level t (order ns j)) _ (Chunk.card_le t (order ns j)))

@[simp] theorem width_inl (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (v : V) :
    (alphabet Y t ns).width (.inl v) = Y.width v := rfl

@[simp] theorem width_inr (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (j : Fin ns.length) :
    (alphabet Y t ns).width (.inr j) = Chunk.width t (order ns j) := rfl

theorem width_le (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (J : ℝ)
    (original : ∀ v, (Y.width v : ℝ) ≤ J)
    (residue : ∀ b ∈ ns, (Chunk.width t b : ℝ) ≤ J) (i : Key V ns) :
    ((alphabet Y t ns).width i : ℝ) ≤ J := by
  cases i with
  | inl v => exact original v
  | inr j => exact residue _ (order_mem ns j)

end Key
end Unification.OmegaNetworks.Sphere.Layout
end

/-! # Identifying the motion stack with independently named ordinary wires -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Key
open Surface
open scoped Classical

variable {V X F : Type} {t : ℕ}

abbrev Values (t : ℕ) (ns : List ℕ) := ∀ i : Fin ns.length, Level t (order ns i)

def cut (n : ℕ) (ns : List ℕ) : Values t (n::ns) ≃ Values t ns × Level t n :=
  (Fin.snocEquiv (fun i => Level t (order (n::ns) i))).symm.trans
    ((Equiv.prodComm _ _).trans ((Equiv.piCongrRight fun i => Equiv.cast (by simp [order])).prodCongr
      (Equiv.cast (by simp [order]))))

def nest (x : X) : (ns : List ℕ) → Values t ns → Stack X t ns
  | [], _ => x
  | n::ns, z => (nest x ns (cut n ns z).1, (cut n ns z).2)

private theorem trace_nest [Field F] (x : X) (ns : List ℕ) (f : Stack X t ns → F) :
    traceStack t x ns f = ∑ z, f (nest x ns z) := by
  induction ns with
  | nil => simp [traceStack, nest, Values]
  | cons n ns ih =>
    rw [traceStack, ih, ← (cut (t := t) n ns).symm.sum_comp, Fintype.sum_prod_type]
    simp only [nest, Equiv.apply_symm_apply]

private theorem observe_nest (keys : V → X → X → Prop) (x y : X) (ns : List ℕ)
    (u : V ⊕ ℕ) (z z' : Values t ns)
    (orig : ∀ i, u = .inl i → keys i x y)
    (fresh : ∀ i : Fin ns.length, u = .inr i.val → z i = z' i) :
    Stage.Observe keys ns u (nest x ns z) (nest y ns z') := by
  induction ns with
  | nil => cases u with
    | inl i => exact orig i rfl
    | inr _ => exact trivial
  | cons n ns ih =>
    refine ⟨ih _ _ ?_, ?_⟩
    · intro i hi
      exact congrArg (Equiv.cast (by simp [order]) : Level t (order (n::ns) i.castSucc) ≃ _)
        (fresh i.castSucc hi)
    · intro hi
      exact congrArg (Equiv.cast (by simp [order]) : Level t (order (n::ns) (Fin.last ns.length)) ≃ _)
        (fresh (Fin.last ns.length) hi)

private theorem base_nest (x : X) (ns : List ℕ) (z : Values t ns) :
    Stage.base ns (nest x ns z) = x := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact ih _

variable (Y : Alphabet V) (t : ℕ) (ns : List ℕ)

def old (z : (alphabet Y t ns).State) : Y.State := fun i => z (.inl i)

/-- Fill the original parameters and unwind the numbered residue states
into the order in which the motion procedure produced them. -/
def stack (init : Y.State → X) (z : (alphabet Y t ns).State) : Stack X t ns :=
  nest (init (old Y t ns z)) ns (fun i => z (.inr i))

@[simp] theorem base_stack (init : Y.State → X) (z : (alphabet Y t ns).State) :
    Stage.base ns (stack Y t ns init z) = init (old Y t ns z) := base_nest _ _ _

theorem observe_stack (keys : V → X → X → Prop) (init init' : Y.State → X)
    (old_keys : ∀ v x y, x v = y v → keys v (init x) (init' y))
    (z z' : (alphabet Y t ns).State) (k : Key V ns) (hz : z k = z' k) :
    Stage.Observe keys ns (name ns k) (stack Y t ns init z) (stack Y t ns init' z') := by
  refine observe_nest _ _ _ _ _ _ _ ?_ ?_
  · intro i hi
    have he : k = .inl i := (name ns).injective hi
    subst k
    exact old_keys i _ _ hz
  · intro i hi
    have he : k = .inr i := (name ns).injective hi
    subst k
    exact hz

theorem sum_stack [Field F] [Fintype V] (init : Y.State → X) (f : Stack X t ns → F) :
    (∑ z, f (stack Y t ns init z)) = ∑ x : Y.State, traceStack t (init x) ns f := by
  let e : (alphabet Y t ns).State ≃ Y.State × Values t ns :=
    Equiv.sumPiEquivProdPi (alphabet Y t ns).state
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_nest]
  rfl

end Unification.OmegaNetworks.Sphere.Layout.Key
end

/-! # From terminal stages to ordinary shared values -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Key
open Surface Finset
open scoped Classical

variable {V E T F X : Type} {r t M : ℕ}

/-- Input data for the ordinary network before choosing a chunk layout. -/
structure Source (Y : Alphabet V) (a b : Wire) (S : Stage F r t T V E X) where
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (S.scene.cell v).ports → src j.1 = v ∨ dst j.1 = v
  tracks : Tracks src dst S.footprint S.hidden.length
  left : slots a → Place S.scene.cell
  right : slots b → Place S.scene.cell
  init : Val a → Val b → Y.State → X
  keys : V → X → X → Prop
  ext : T → X → X → Prop
  controls : S.Controls keys ext
  original : ∀ i x y z x' y' z', z i = z' i → keys i (init x y z) (init x' y' z')
  exterior : ∀ i j, (item S.scene.cell i).label.name = some j → ∀ x y z x' y' z',
    (∀ k, left k = i → bits a x k = bits a x' k) →
    (∀ k, right k = i → bits b y k = bits b y' k) → ext j (init x y z) (init x' y' z')

variable {Y : Alphabet V} {a b : Wire} [Fintype V]
  (S : Stage F (M * r) (M * t) T V E X) (A : Source Y a b S)

/-- Read only ordinary wires belonging to the station's footprint. -/
def share : Sharing S.scene.cell a b (alphabet Y (M * t) S.hidden) where
  src := A.src
  dst := A.dst
  meets := A.meets
  seen v := filter S.hidden (S.footprint v)
  reads i := filter S.hidden (item S.scene.cell i).label.reads
  within i _ h := mem_filter.mpr
    ((A.controls i.1 _ (List.get_mem _ i.2)).within (mem_filter.mp h))
  present k := by
    obtain ⟨v, hv⟩ := (A.tracks.present _).mpr (available S.hidden k)
    exact ⟨v, mem_filter.mpr hv⟩
  connected k v w hv hw := by
    simp only [mem_filter]
    exact A.tracks.connected _ _ _ (mem_filter.mp hv) (mem_filter.mp hw)
  left := A.left
  right := A.right
  param x y := stack Y (M * t) S.hidden (A.init x y)
  locality i x y z x' y' z' hx hy hz := by
    have ctrl := A.controls i.1 _ (List.get_mem _ i.2)
    apply ctrl.respects
    · intro j hj
      have hav := (A.tracks.present j).mp ⟨_, ctrl.within hj⟩
      obtain ⟨k, rfl⟩ := exists_name S.hidden j hav
      exact observe_stack Y (M * t) S.hidden A.keys _ _
        (fun v a b => A.original v x y a x' y' b) z z' k (hz k (mem_filter.mpr hj))
    · intro j hj
      rw [base_stack, base_stack]
      exact A.exterior i j hj _ _ _ _ _ _ hx hy

/-- Contracting the ordinary network sums all private keys and
residual wires, each with multiplicity one. -/
theorem eval_share [Field F] [Fintype E] (P : ℕ) (x : Val a) (y : Val b) :
    let B := (share S A).backdrop
    (∑ z : (share S A).State, (∏ v, B.base.station v x y z) * S.scene.value P (B.param x y z)) =
      ∑ i : Y.State, S.value P (A.init x y i) := by
  refine ((share S A).eval x y (S.scene.value P)).trans ?_
  refine Eq.trans ?_ (sum_stack Y (M * t) S.hidden (A.init x y) (S.scene.value P))
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end Unification.OmegaNetworks.Sphere.Layout.Key
end

/-! # Local operands of the emitted tables -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order.Rules
open Unification.OmegaNetworks.Sphere.Layout Finset Classical

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (L : Rules S) {d : E → ℕ} (p : Profile C d) (P : ℕ)

abbrev Line (S : Sharing C a b Y) := S.Edge ⊕ (E × Fin M) ⊕ Layout.Grid M (Place C)
abbrev Vertex (S : Sharing C a b Y) := S.Vertex ⊕ Layout.Grid M V

def keyTag (k : K) : Y.state k ↪ Signal M r t :=
  (L.tag k).trans ⟨.key, fun _ _ h => Signal.key.inj h⟩

def frontTag (e : ℕ) : Level r e ↪ Signal M r t :=
  ⟨fun x => .front x.val, fun _ _ h => Subtype.ext (Signal.front.inj h)⟩

def backTag (e : ℕ) : Level t e ↪ Signal M r t :=
  ⟨fun x => .back x.val, fun _ _ h => Subtype.ext (Signal.back.inj h)⟩

def tagAt : (i : Line S) → (S.backdrop.emitted p P).state i ↪ Signal M r t
  | .inl e => L.keyTag e.1
  | .inr (.inl _) | .inr (.inr (.inl _)) => frontTag _
  | .inr (.inr (.inr _)) => backTag _

def program : Vertex S → Program F (Signal M r t)
  | .inl (.inl i) => load (L.label i)
  | .inl (.inr (.inl _)) => checkPairs
  | .inl (.inr (.inr _)) => fun _ _ _ => 1
  | .inr (.inl (v, _)) => chamber Signal.first ((firstList C v).map (firstPoint C P))
  | .inr (.inr (v, _)) => chamber Signal.second ((secondList C v).map (secondPoint C))

def reader (i : Place C) (j : {k // k ∈ L.reads i}) : Line S :=
  .inl ⟨j.val, .inr (.inr ⟨i, L.seen i j.val j.property⟩)⟩

def front (i : Place C) (j : Fin M) : Line S := .inr (.inr (.inl (i, j)))
def back (i : Place C) (j : Fin M) : Line S := .inr (.inr (.inr (i, j)))

def first (j : Fin M) : Marked C → Line S
  | .inl i => .inr (.inl (i.1, j))
  | .inr i => front i j

def operands : Vertex S → List (Line S)
  | .inl (.inl i) => (L.reads i).attach.map (L.reader i) ++ List.ofFn (front i) ++ List.ofFn (back i)
  | .inl (.inr (.inl v)) => (hubReads S v).map .inl
  | .inl (.inr (.inr _)) => []
  | .inr (.inl (v, j)) => (firstList C v).map (first j)
  | .inr (.inr (v, j)) => (secondList C v).map (fun i => back i j)

theorem incident (v : Vertex S) : ∀ i ∈ L.operands v,
    (S.backdrop.emitted p P).src i = v ∨ (S.backdrop.emitted p P).dst i = v := by
  rcases v with ((i|v|v) | (⟨v, j⟩|⟨v, j⟩))
  · simp only [operands, List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff]
    exact ⟨⟨fun _ _ => .inr rfl, fun _ => .inl rfl⟩, fun _ => .inl rfl⟩
  · simp only [operands, List.forall_mem_map]
    exact fun i hi => (hub_meets S v i hi).imp (congrArg Sum.inl) (congrArg Sum.inl)
  · simp [operands]
  · simp only [operands, firstList, secondList, List.forall_mem_map, List.forall_mem_append]
    refine ⟨fun _ _ => .inr rfl, fun k hk => ?_⟩
    let f (v : V) : Vertex S := .inr (.inl (v, j))
    exact (S.meets v k hk).imp (congrArg f) (congrArg f)
  · simp only [operands, secondList, List.forall_mem_map]
    exact fun _ _ => .inr rfl

variable (z : (S.backdrop.emitted p P).State)

private def value (j : Line S) := L.tagAt p P j (z j)

private def ordinary : S.State := fun i => z (.inl i)

private def links : p.Legs := fun i => z (.inr (.inr i))

private def seam : p.Seams := fun i => z (.inr (.inl i))

private def args (i : Place C) : Args M r t :=
  ((L.reads i).map (fun k => L.tag k (S.localState i (ordinary p P z) k)),
    fun j => ((links p P z) (.inl (i, j))).val, fun j => ((links p P z) (.inr (i, j))).val)

private theorem operands_item (i : Place C) :
    (L.operands (.inl (.inl i))).map (L.value p P z) = symbols (L.args p P z i) := by
  simp only [operands, symbols, args, List.map_append, List.map_map, List.map_ofFn]
  congr 2
  rw [← List.attach_map_val (l := L.reads i)]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Sharing.localState, dite_eq_left (L.seen i k.val k.property)]
  rfl

private theorem insert_eq (i : Place C) (x : Val a) (y : Val b) :
    p.insertion (links p P z) (S.param x y (S.localState i (ordinary p P z))) i =
      load (L.label i) ((L.left.ports i).map (bits a x)) ((L.right.ports i).map (bits b y))
        (symbols (L.args p P z i)) := by
  rw [load_symbols]
  exact L.run i x y (S.localState i (ordinary p P z))
    (p.joinA (p.first (seam p P z) (links p P z)) (.inr i)) (p.joinB (p.second (links p P z)) i)

abbrev script : Script (S.backdrop.emitted p P) (Signal M r t) where
  left := (L.left.lift (V ⊕ V)).lift (Layout.Grid M V)
  right := (L.right.lift (V ⊕ V)).lift (Layout.Grid M V)
  tag := L.tagAt p P
  program := L.program P
  reads := L.operands
  incident := L.incident p P
  run := by
    rintro ((i|v|v)|(⟨v, j⟩|⟨v, j⟩)) x y z
    · have he : (S.backdrop.emitted p P).station (.inl (.inl i)) x y z =
          p.insertion (links p P z) (S.param x y (S.localState i (ordinary p P z))) i := by
        simp [Sharing.checks]
        rfl
      rw [he, L.insert_eq]
      exact congrArg (load (L.label i) _ _) (L.operands_item p P z i).symm
    · have he : (S.backdrop.emitted p P).station (.inl (.inr (.inl v))) x y z =
          if S.checks (.inr (.inl v)) (ordinary p P z) then 1 else 0 := by
        simp
        rfl
      rw [he]
      change _ = checkPairs [] [] (((hubReads S v).map Sum.inl).map (L.value p P z))
      rw [List.map_map]
      exact (hub_eval S v L.keyTag (ordinary p P z) [] []).symm
    · change (S.backdrop.emitted p P).station (.inl (.inr (.inr v))) x y z = 1
      simp [Sharing.checks]
    · change p.form P (seam p P z) (links p P z) (.inl (v, j)) =
        chamber Signal.first ((firstList C v).map (firstPoint C P)) [] []
          (((firstList C v).map (first j)).map (L.value p P z))
      rw [List.map_map, chamber_eval]
      simp only [Profile.form]
      congr 1
      funext h
      cases h <;> rfl
    · change p.form P (seam p P z) (links p P z) (.inr (v, j)) =
        chamber Signal.second ((secondList C v).map (secondPoint C)) [] []
          (((secondList C v).map (fun i => back i j)).map (L.value p P z))
      rw [List.map_map, chamber_eval]
      rfl

end Unification.OmegaNetworks.Sphere.Order.Rules
end

/-!
# One physical dictionary for all emitted configurations

The operations use the input book, the two families of marked sphere
forms, and equality. The decoders depend only on the supplied ordinary
alphabet or one chunk energy, and on the unpadded width.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order
open Finset Classical Surface.Stage Unification.OmegaNetworks.Sphere.Layout Unification.OmegaNetworks.Sphere.Surface.Stage.Layout

variable {F : Type} [Field F] [Fintype F] {M r t : ℕ}

def operations (book : Finset (Label F (M * r) (M * t))) (k : ℕ) :
    Finset (Program F (Signal M r t)) :=
  (book.image load) ∪ {checkPairs, fun _ _ _ => 1} ∪
    ((strings univ k).image (chamber Signal.first)) ∪
      ((strings univ k).image (chamber Signal.second))

def frontDecode (M r t e : ℕ) : Decoder (Signal M r t) :=
  decode _ _ (binaryCode _ _ (Chunk.card_le r e)) (Rules.frontTag e)

def backDecode (M r t e : ℕ) : Decoder (Signal M r t) :=
  decode _ _ (binaryCode _ _ (Chunk.card_le t e)) (Rules.backTag e)

def signals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N : ℕ) :
    Finset (Decoder (Signal M r t)) :=
  (codes.image (Decoder.map Signal.key)) ∪ ((range (N + 1)).image (frontDecode M r t)) ∪
    ((range (N + 1)).image (backDecode M r t))

def paddedSignals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N u : ℕ) :=
  ((range (N + 1)) ×ˢ signals r codes N).image fun i => Decoder.pad u i.1 i.2

def dictionary (book : Finset (Label F (M * r) (M * t))) (codes : Finset (Decoder (Symbol (M * t))))
    (k N u : ℕ) : Finset (Table F) :=
  menu (operations book k) (paddedSignals r codes N u) k N

theorem count_operations (book : Finset (Label F (M * r) (M * t))) (k : ℕ) :
    (operations book k).card ≤ book.card + 2 + 2 * (Fintype.card F + 1) ^ k := by
  unfold operations
  have hh := card_strings (univ : Finset F) k
  simp only [card_univ] at hh
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hh))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hh))
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  exact (card_insert_le _ _).trans_eq (by rw [card_singleton])

theorem count_signals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N u : ℕ) :
    (paddedSignals r codes N u).card ≤ (N + 1) * (codes.card + 2 * (N + 1)) := by
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  apply Nat.mul_le_mul_left
  unfold signals
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans_eq (card_range _)))
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans_eq (card_range _)))

private theorem polynomial (B N k A S H : ℕ) (hB : 4 ≤ B)
    (hN : N + 2 ≤ B) (hA : A ≤ B) (hS : S ≤ B) (hH : H + 1 ≤ B) :
    ((N + 1) * (N + 2) ^ k) ^ 2 * (A + 2 + 2 * (H + 1) ^ k) * ((2 * k * ((N + 1) * (S + 2 * (N + 1))) + 1) ^ k) ^ 2 ≤
      B ^ ((k + 12) ^ 3) := by
  have hb : 0 < B := by omega
  have he : 1 ≤ B ^ k := Nat.one_le_pow _ _ hb
  have hk : k ≤ B ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have h₁ : (N + 1) * (N + 2) ^ k ≤ B ^ (k + 1) := by rw [pow_succ']; gcongr; omega
  have h₂ : A + 2 + 2 * (H + 1) ^ k ≤ B ^ (k + 2) := by
    have := Nat.pow_le_pow_left hH k
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (B ^ k) (show 4 * B ≤ B ^ 2 by nlinarith)]
  have h₃ : (N + 1) * (S + 2 * (N + 1)) ≤ B ^ 3 := calc
    _ ≤ B * (B + 2 * B) := by gcongr <;> omega
    _ ≤ B ^ 3 := by nlinarith [Nat.mul_le_mul_right (B ^ 2) hB]
  have h₄ : 2 * k * ((N + 1) * (S + 2 * (N + 1))) + 1 ≤ B ^ (k + 4) := calc
    _ ≤ 2 * B ^ k * B ^ 3 + 1 := by gcongr
    _ ≤ B ^ (k + 4) := by
      rw [pow_add]
      nlinarith [Nat.mul_le_mul_right (B ^ k * B ^ 3) hB, Nat.one_le_pow 3 B hb]
  calc
    _ ≤ (B ^ (k + 1)) ^ 2 * B ^ (k + 2) * ((B ^ (k + 4)) ^ k) ^ 2 := by gcongr
    _ = B ^ ((k + 1) * 2 + (k + 2) + (k + 4) * (k * 2)) := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hb (by nlinarith [Nat.zero_le (k ^ 3)])

theorem dictionary_count (book : Finset (Label F (M * r) (M * t)))
    (codes : Finset (Decoder (Symbol (M * t)))) (k N u : ℕ) :
    (dictionary book codes k N u).card ≤
      (N + 2 + Fintype.card F + book.card + codes.card) ^ ((k + 12) ^ 3) := by
  have hf : 1 < Fintype.card F := Fintype.one_lt_card
  refine (menu_count _ _ _ _).trans (le_trans ?_ (polynomial _ N k book.card codes.card
    (Fintype.card F) (by omega) (by omega) (by omega) (by omega) (by omega)))
  gcongr
  · exact count_operations _ _
  · exact count_signals _ _ _ _

end Unification.OmegaNetworks.Sphere.Order
end

/-! # Ordered tables preserve all host, placement and charge information -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Fanout
open Unification.OmegaNetworks.Sphere.Order Finset Classical Packing Rounds

variable {F V α : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))
  (he : H.exterior) (hw : ∀ e, u ∣ G.width e) (D : Drawing H.route.net)

private abbrev drawnFreeze : Freeze D.diagram where
  frozen v := T.fixed (H.place v).1
  exterior i := by rw [D.exterior]; cases i with
    | inl i => exact he.1 i
    | inr i => exact he.2 i
  separate i := by rw [D.source, D.target]; exact T.separate (H.edges i.1).2

private abbrev drawnFrame : (drawnFreeze H he D).Frame (Node V d) h where
  place := H.place
  frozen := T.fixed
  keep _ := Iff.rfl
  N := T.adj
  C := T.core
  ns _ _ := T.adj_symm
  cs _ _ := T.core_symm
  sub _ := filter_subset _ _
  group i := by rw [D.source, D.target]; exact (H.edges i.1).1
  edge i := mem_filter.mpr ⟨by rw [D.source, D.target]; exact (H.edges i.val.1).2, i.property⟩
  full i := by rw [D.source, D.target]; exact (H.edges i.1).2

abbrev drawn : LocalTerm F a b h u where
  V := Node V d
  diagram := D.diagram
  freeze := drawnFreeze H he D
  frame := drawnFrame H he D
  one := H.injective
  width v w := by
    have h := H.route.net.divisible v w u (fun e _ _ => hw e.1)
    convert h using 1
    refine @Fintype.card_congr _ _ ?_ ?_ ?_
    exact Equiv.subtypeEquivRight fun i => by rw [D.source, D.target]; rfl
  charge := (H.term he hw).charge
  cover v := by rw [D.arity]; exact le_add_of_nonneg_right (by positivity)
  floor := (H.term he hw).floor

theorem drawn_concentrated {n c K A R g ℓ : ℕ} {W : ℝ} (P : Input F a b h n A R g W)
    (hP : Concentrated P (H.term he hw) K c ℓ) : Concentrated P (H.drawn he hw D) K c ℓ :=
  ⟨hP.cells, hP.coreDegree, hP.fullDegree, hP.frozenCount, hP.frozenMax, hP.frozenSquare,
    hP.coreMax, hP.coreSum⟩

abbrev routed (s : Script G α) (u : ℕ) := (s.pad u).route (H.pad u).route

abbrev ordered (hu : 0 < u) (s : Script G α) : LocalTerm F a b h u :=
  (H.pad u).drawn he (G.divisible_pad u hu) (H.routed s u).drawing

theorem eval_ordered (hu : 0 < u) (s : Script G α) : (H.ordered he hu s).diagram.eval = G.eval :=
  (H.routed s u).eval.trans ((H.pad u).route.eval_net.trans (G.eval_pad u))

end Unification.OmegaNetworks.Sphere.Layout.Fanout
end

/-! # Numerical hypotheses for emitting a terminal configuration -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds
open SphereScale (Scales size budget q)

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)
  (hk : allocation g ℓ ≤ k)

include s hk in
theorem slots_fit : SphereScale.probes ℓ D + D ^ 5 ≤ D ^ k ∧
    SphereScale.chunks ℓ D ≤ D ^ k ∧ g ≤ D ^ k := by
  have h := s.bound
  have hpos := s.Dpos
  have he : 8 * (ℓ + 32) + 10 ≤ k :=
    (Nat.add_le_add_right (Nat.le_add_left _ _) 10).trans hk
  have hx : 1600 * D ≤ D ^ 2 := by nlinarith
  have hn : SphereScale.probes ℓ D ≤ D ^ (2 + (ℓ + 32) * 8) := by
    rw [SphereScale.probes, size, q, pow_add D 2, pow_mul]
    exact Nat.mul_le_mul_right _ hx
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * D ^ (2 + (ℓ + 32) * 8) := by
        rw [two_mul]
        exact Nat.add_le_add hn (Nat.pow_le_pow_right hpos (by omega))
      _ ≤ D ^ (2 + (ℓ + 32) * 8 + 1) := by rw [pow_succ']; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right hpos (by omega)
  · rw [SphereScale.chunks, q, ← pow_mul]
    exact Nat.pow_le_pow_right hpos (by omega)
  · exact (show g ≤ D by have := s.degree; omega).trans (Nat.le_self_pow (by omega) _)

include hr s hM in
omit [Field F] [Fintype K] in
theorem term_count (hroom : ∀ v, (C v).stations.length ≤ SphereScale.room ℓ D g) :
    Fintype.card (Profile C e) ≤ (SphereScale.depth ℓ D g L (m * B) + 1) ^
      (SphereScale.chunks ℓ D * (Fintype.card E + 2 * SphereScale.room ℓ D g * Fintype.card V)) := by
  let N := SphereScale.depth ℓ D g L (m * B)
  have he (i : E) : e i ≤ N := (hr.seamEnergy i).trans (by
    unfold N SphereScale.depth
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ s.pos))
  have h₁ (i : Place C) : (item C i).a ≤ N :=
    ((Nat.le_mul_of_pos_left _ s.pos).trans (Nat.le_add_right _ _)).trans (hr.energy i)
  have h₂ (i : Place C) : (item C i).b ≤ N := (Nat.le_add_left _ _).trans (hr.energy i)
  refine (card_profile C e N he h₁ h₂).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) ?_)
  have hc : Fintype.card (Place C) ≤ SphereScale.room ℓ D g * Fintype.card V := by
    rw [Fintype.card_sigma, mul_comm (SphereScale.room ℓ D g)]
    simpa using sum_le_card_nsmul univ (fun v => (C v).stations.length) _ (fun v _ => hroom v)
  rw [← hM, mul_assoc]
  gcongr

include hr s ha hb hM hk

theorem budgets (d : ℕ) : G.Budgets d ℓ e := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have hD := s.Dpos
  have hbig : 122 * budget g ≤ k ∧ 17 * (budget g) ^ 2 ≤ k ∧ 14 ≤ k := by
    unfold allocation at hk
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hk]
  have hk' : budget g ≤ k := by omega
  refine ⟨?_, ?_, ?_, hr.ordinary_small s, ?_, ?_, ?_, ?_, hr.chamber_load s ha hb hM, ?_⟩
  · refine le_trans ?_ hr.occupied
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hD)
  · exact fun v => (hr.keys v).trans (Nat.pow_le_pow_right s.Dpos hbig.2.2)
  · exact fun v => ((hr.seams v).trans (show budget g ≤ D by have := s.large; omega)).trans
      (Nat.le_self_pow (by omega) _)
  · exact hr.collectors.trans (by gcongr)
  · intro i hi
    have hx : (S.exteriorLoad i : ℝ) ≤ budget g * (D : ℝ) * T := by exact_mod_cast hr.exterior i hi
    calc
      _ ≤ 11 * (budget g : ℝ) * D * T := by unfold stationLoad; linarith only [hx, hr.leg_le s ha hb hM i]
      _ ≤ _ := by gcongr; exact_mod_cast (show 11 * budget g ≤ k by omega)
  · refine (hr.frozen_square s ha hb hM).trans ?_
    gcongr
    exact_mod_cast hbig.1
  · exact fun i hi => (hr.residue_le s ha hb hM i hi).trans (room hD (by decide))
  · refine (hr.total_load s ha hb hM).trans ?_
    calc
      _ ≤ (k : ℝ) * W := by gcongr; exact_mod_cast hbig.2.1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)

end Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo.Raw
end

/-! # Coverage of all vertices and decoders by the same dictionaries -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Order.Rules
open Finset Classical Unification.OmegaNetworks.Sphere.Layout Surface.Stage

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (L : Rules S) {d : E → ℕ} (p : Profile C d) (P : ℕ)
  (book : Finset (Label F (M * r) (M * t))) (codes : Finset (Decoder (Symbol (M * t)))) (k N : ℕ)

theorem signal_mem (h : ∀ i, L.signal i ∈ codes)
    (hd : ∀ i, d i ≤ N) (ha : ∀ i, (item C i).a ≤ N) (hb : ∀ i, (item C i).b ≤ N)
    (e : Line S) : (L.script p P).signal e ∈ signals r codes N := by
  have ma (j : ℕ) (hj : j ≤ N) : frontDecode M r t j ∈ signals r codes N :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))))
  have mb (j : ℕ) (hj : j ≤ N) : backDecode M r t j ∈ signals r codes N :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj)))
  rcases e with e | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · change decode _ _ (Y.code e.1) (Signal.key ∘ L.tag e.1) ∈ _
    rw [decode_comp]
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (h e.1)))
  · exact ma _ ((Nat.le_of_lt_succ ((p.1 (.inl i)).val j).isLt).trans (hd i))
  · exact ma _ ((Nat.le_of_lt_succ ((p.1 (.inr i)).val j).isLt).trans (ha i))
  · exact mb _ ((Nat.le_of_lt_succ ((p.2 i).val j).isLt).trans (hb i))

variable (hl : ∀ v, (C v).stations.length + (C v).ports.length ≤ k)
include hl

theorem program_mem [Fintype F] (h : ∀ i, L.label i ∈ book) (v : Vertex S) :
    (L.script p P).program v ∈ operations book k := by
  have hm (l : List F) (hn : l.length ≤ k) : l ∈ strings univ k :=
    mem_strings _ _ _ hn (fun _ _ => mem_univ _)
  rcases v with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (h i))))
  · simp [operations, program]
  · simp [operations, program]
  · apply mem_union_left
    apply mem_union_right
    apply mem_image_of_mem
    apply hm
    simpa [firstList, secondList] using hl v
  · apply mem_union_right
    apply mem_image_of_mem
    apply hm
    simpa [secondList] using (Nat.le_add_right _ _).trans (hl v)

theorem reads_bound (h : ∀ i, (L.reads i).length + 2 * M ≤ k)
    (hg : ∀ v, 2 * (S.backdrop.emitted p P).degree v ≤ k) (v : Vertex S) :
    ((L.script p P).reads v).length ≤ k := by
  rcases v with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · simpa [operands, two_mul, add_assoc] using h i
  · have hh := hg (.inl (.inr (.inl v)))
    rw [Backdrop.base_degree] at hh
    have hle : 2 * S.base.degree (.inr (.inl v)) ≤ k := (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans hh
    simpa [operands] using (length_hubReads S v).trans hle
  · simp [operands]
  · simpa [operands, firstList, secondList] using hl v
  · simpa [operands, secondList] using (Nat.le_add_right _ _).trans (hl v)

end Unification.OmegaNetworks.Sphere.Order.Rules
end

/-! # The dictionary and port-order bounds survive routing and padding -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Fanout
open Unification.OmegaNetworks.Sphere.Order Packing Rounds Classical Finset

variable {F V α : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))
  (he : H.exterior) (hu : 0 < u)

omit [Fintype V] [Field F] in
theorem source_arity (G : Bundled F a b) (e : G.E) : G.width e ≤ G.arity (G.src e) := by
  have h := single_le_sum (f := fun j => if G.src j = G.src e then G.width j else 0)
    (fun _ (_ : _ ∈ univ) => Nat.zero_le _) (mem_univ e)
  rw [ite_eq_left rfl] at h
  unfold Bundled.arity
  omega

variable {D W₀ R g C z ℓ : ℕ} {W : ℝ} {P : Input F a b h D W₀ R g W}
  (hc : Concentrated P (H.finish he hu) C z ℓ) (hD : 1 ≤ D) (hC : 1 ≤ C)

include hc hD hC in
theorem arity_max (v : Node G.V d) : (H.pad u).route.net.arity v ≤ C * D * W₀ := by
  have hl : ((H.pad u).route.net.arity v : ℝ) ≤ (H.finish he hu).charge v :=
    le_add_of_nonneg_right (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine hl.trans ?_
  by_cases hv : (H.finish he hu).freeze.frozen v
  · exact hc.frozenMax ⟨v, hv⟩
  · calc
      _ ≤ (H.finish he hu).charge v * (D : ℝ) ^ ℓ := le_mul_of_one_le_right
        ((Nat.cast_nonneg _).trans hl) (one_le_pow₀ (by exact_mod_cast hD))
      _ ≤ W₀ := hc.coreMax ⟨v, hv⟩
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.mul_pos hC hD)

include hc hD hC in
theorem ordered_properties (s : Script G α) (k N K : ℕ)
    (ops : Finset (Program F α)) (signals : Finset (Decoder α))
    (h₀ : checkPairs ∈ ops) (hop : ∀ v, s.program v ∈ ops)
    (hs : ∀ e, s.signal e ∈ signals) (hr : ∀ v, (s.reads v).length ≤ k)
    (hk : ∀ v, G.degree v ≤ K) (hR : 4 * K ≤ k) (hN : C * D * W₀ ≤ N) :
    Concentrated P (H.ordered he hu s) C z ℓ ∧
      (H.ordered he hu s).diagram.PortOrder (k + 2) ∧
      ∀ v, (H.ordered he hu s).diagram.table v ∈ menu ops
        (((range (N + 1)) ×ˢ signals).image fun i => Decoder.pad u i.1 i.2) k N := by
  let q := H.routed s u
  have ha (v) := (H.arity_max he hu hc hD hC v).trans hN
  have hd (v) : (H.pad u).route.net.degree v ≤ 2 * K := (H.pad u).fan_degree hk v
  have hdeg (v) : (H.pad u).route.net.degree v ≤ k := (hd v).trans (by omega)
  refine ⟨(H.pad u).drawn_concentrated he _ _ P hc, q.drawing.order (fun v => Nat.add_le_add_right (hdeg v) 2), ?_⟩
  apply q.menu_mem _ _ _ _ _ _ ha hdeg
  · rintro (v|v)
    · simpa [q] using hr v
    · exact ((s.pad u).length_route (H.pad u).route v).trans (by have := hd (.inr v); omega)
  · rintro (v|v)
    · exact hop v
    · exact h₀
  · intro e
    have hh : G.width e.1 ≤ N := calc
      _ ≤ (G.pad u).width e.1 := Diagram.le_padWidth _ _
      _ ≤ (G.pad u).arity (G.src e.1) := source_arity (G.pad u) _
      _ = (H.pad u).route.net.arity (.inl (G.src e.1)) := (Routes.old_arity _ _).symm
      _ ≤ N := ha _
    exact mem_image.mpr ⟨(G.width e.1, s.signal e.1), mem_product.mpr ⟨mem_range.mpr (by omega), hs e.1⟩,
      (s.signal_pad u e.1).symm⟩

end Unification.OmegaNetworks.Sphere.Layout.Fanout
end
