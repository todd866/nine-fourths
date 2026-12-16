-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardAlignment
import Unification.OmegaNetworks.HardMatch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

section
/-!
# Packing port and table rows

Keep a tuple of size at most `u` intact by assigning it to the row of
its first slot and allowing `2*u` slots per row. Both coordinates use
prefix sums. The same construction packs whole positions into bins.
-/

namespace Unification.OmegaNetworks.BatchDescent.PackRows

variable {m d H : ℕ}

abbrev Blocks (l : Fin m → ℕ) := Σ i, Fin (l i)

def start (l : Fin m → ℕ) (i : Fin m) := Routing.offset l Fin.val i

private theorem ordered (l : Fin m → ℕ) : Routing.Ordered l Fin.val :=
  fun _ _ _ _ he => Fin.ext he

noncomputable def order (l : Fin m → ℕ) : Blocks l ≃ Fin (∑ i, l i) :=
  Routing.pack l Fin.val (ordered l)

theorem order_val (l : Fin m → ℕ) (i : Fin m) (j : Fin (l i)) :
    (order l ⟨i, j⟩).val = start l i + j.val := rfl

def rows (l : Fin m → ℕ) (u : ℕ) := (∑ i, l i) / u + 1

theorem rows_cost (l : Fin m → ℕ) (u : ℕ) :
    rows l u * u ≤ (∑ i, l i) + u := by
  rw [rows, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

/-- The last row is always available, even for an empty trailing tuple. -/
def row (l : Fin m → ℕ) (u : ℕ) (i : Fin m) : Fin (rows l u) :=
  ⟨start l i / u, Nat.lt_succ_of_le (Nat.div_le_div_right
    (by unfold start Routing.offset; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))⟩

def pack (l : Fin m → ℕ) (u : ℕ) (hu : 0 < u) (hl : ∀ i, l i ≤ u) :
    Blocks l ↪ Fin (rows l u) × Fin (2 * u) where
  toFun t := (row l u t.1, ⟨start l t.1 % u + t.2.val, by
    have := Nat.mod_lt (start l t.1) hu
    have := t.2.isLt.trans_le (hl _)
    omega⟩)
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    apply (order l).injective
    apply Fin.ext
    have h := congrArg (fun z => u * z.1.val + z.2.val) he
    simpa only [row, ← Nat.add_assoc, Nat.div_add_mod, order_val] using h

/-- Occurrences are indexed first, incident ports second. -/
abbrev Lengths (m d : ℕ) := Fin m → Fin d → ℕ
abbrev Slots (l : Lengths m d) := Σ i, Blocks (l i)

def arity (l : Lengths m d) (i : Fin m) := ∑ j, l i j

def total (l : Lengths m d) := ∑ i, arity l i

def tables (l : Lengths m d) (u : ℕ) := rows (arity l) u

def port (l : Lengths m d) (j : Fin d) (i : Fin m) := l i j

def ports (l : Lengths m d) (u : ℕ) (j : Fin d) := rows (port l j) (2 * u)

def size (l : Lengths m d) (u : ℕ) := tables l u + (∑ j, ports l u j) + 1

theorem size_cost (l : Lengths m d) (u : ℕ) :
    size l u * u ≤ (d + 2) * u + 2 * total l := by
  have ht : tables l u * u ≤ total l + u := rows_cost _ _
  have hp (j : Fin d) : ports l u j * u ≤ (∑ i, l i j) + u := by
    unfold ports rows
    rw [Nat.add_mul, Nat.one_mul]
    refine Nat.add_le_add_right ?_ _
    exact (Nat.mul_le_mul_left _ (show u ≤ 2 * u by omega)).trans (Nat.div_mul_le_self _ _)
  have hs : (∑ j, ports l u j) * u ≤ total l + d * u := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun j _ => hp j) ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp [total, arity]
  unfold size
  simp only [Nat.add_mul, Nat.one_mul]
  omega

noncomputable def tableSlot (l : Lengths m d) (u : ℕ) (hu : 0 < u) (hl : ∀ i, arity l i ≤ u) :
    Slots l ↪ Fin (tables l u) × Fin (2 * u) :=
  (Equiv.sigmaCongrRight (fun i => order (l i))).toEmbedding.trans (pack (arity l) u hu hl)

theorem tableSlot_val (l : Lengths m d) (u : ℕ) (hu : 0 < u) (hl : ∀ i, arity l i ≤ u)
    (i : Fin m) (j : Fin d) (t : Fin (l i j)) :
    let pos := tableSlot l u hu hl ⟨i, j, t⟩
    pos.1.val = start (arity l) i / u ∧
    pos.2.val = start (arity l) i % u + (start (l i) j + t.val) := ⟨rfl, rfl⟩

private def byPort (l : Lengths m d) : Slots l ≃ Σ j, Blocks (port l j) where
  toFun t := ⟨t.2.1, t.1, t.2.2⟩
  invFun t := ⟨t.2.1, t.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def divmod (n u : ℕ) (hu : 0 < u) : Fin n ↪ Fin (n / u + 1) × Fin u where
  toFun t := (⟨t.val / u, Nat.lt_succ_of_le (Nat.div_le_div_right t.isLt.le)⟩,
    ⟨t.val % u, Nat.mod_lt _ hu⟩)
  inj' := by
    intro i j h
    apply Fin.ext
    simpa only [Nat.div_add_mod] using congrArg (fun z => u * z.1.val + z.2.val) h

noncomputable def portSlot (l : Lengths m d) (u : ℕ) (hu : 0 < u) :
    Slots l ↪ Fin (∑ j, ports l u j) × Fin (2 * u) := by
  let e (j : Fin d) : Blocks (port l j) ↪ Fin (ports l u j) × Fin (2 * u) :=
    (order (port l j)).toEmbedding.trans (divmod _ _ (by omega))
  let f : (Σ j, Blocks (port l j)) ↪ Σ j, Fin (ports l u j) × Fin (2 * u) :=
    (Function.Embedding.refl _).sigmaMap e
  exact (byPort l).toEmbedding.trans <| f.trans <|
    (Equiv.sigmaProdDistrib _ _).symm.toEmbedding.trans <|
      (order (ports l u)).toEmbedding.prodMap (.refl _)

theorem portSlot_val (l : Lengths m d) (u : ℕ) (hu : 0 < u)
    (i : Fin m) (j : Fin d) (t : Fin (l i j)) :
    let pos := portSlot l u hu ⟨i, j, t⟩
    let rank := start (port l j) i + t.val
    pos.1.val = start (ports l u) j + rank / (2 * u) ∧
    pos.2.val = rank % (2 * u) := ⟨rfl, rfl⟩

/-- Row reservations for each position include a spare row. -/
def counts (l : Fin H → Lengths m d) (u : ℕ) (i : Fin H) := size (l i) u

def bins (l : Fin H → Lengths m d) (u v : ℕ) := rows (counts l u) v

def place (l : Fin H → Lengths m d) (u v : ℕ) (hv : 0 < v) (hl : ∀ i, size (l i) u ≤ v) :
    Blocks (counts l u) ↪ Fin (bins l u v) × Fin (2 * v) :=
  pack (counts l u) v hv hl

theorem place_val (l : Fin H → Lengths m d) (u v : ℕ) (hv : 0 < v)
    (hl : ∀ i, size (l i) u ≤ v) (i : Fin H) (j : Fin (size (l i) u)) :
    let pos := place l u v hv hl ⟨i, j⟩
    pos.1.val = start (counts l u) i / v ∧ pos.2.val = start (counts l u) i % v + j.val :=
  ⟨rfl, rfl⟩

theorem bins_cost (l : Fin H → Lengths m d) (u v : ℕ) :
    bins l u v * v * u ≤ H * ((d + 2) * u) + 2 * (∑ i, total (l i)) + v * u := by
  have cost : (∑ i, counts l u i) * u ≤ H * ((d + 2) * u) + 2 * (∑ i, total (l i)) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i : Fin H, ((d + 2) * u + 2 * total (l i)) :=
        Finset.sum_le_sum (fun i _ => size_cost (l i) u)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  refine (Nat.mul_le_mul_right u (rows_cost (counts l u) v)).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_right cost _

end Unification.OmegaNetworks.BatchDescent.PackRows
end

section
/-!
# Common bins for the two endpoint orders

The table rows, port rows and spare row of one position all occupy
the same bin. Slots in each order are injectively placed, so a bit
assignment can be transferred between orders without duplication.
-/

namespace Unification.OmegaNetworks.BatchDescent.PackRows

variable {H m d u v K : ℕ}

abbrev Inventory (H m d : ℕ) := Fin H → Lengths m d
abbrev Endpoints (l : Inventory H m d) := Σ i, Slots (l i)
abbrev PortRows (l : Inventory H m d) (u : ℕ) := Σ i, Blocks (ports (l i) u)
abbrev Address (v K : ℕ) := Fin K × Fin (2 * v)

/-- The ordinal in the list at one port, independent of its row address. -/
def rank (l : Inventory H m d) (x : Endpoints l) : ℕ :=
  start (port (l x.1) x.2.2.1) x.2.1 + x.2.2.2.val

def portRow (l : Inventory H m d) (u : ℕ) (x : Endpoints l) : PortRows l u :=
  ⟨x.1, x.2.2.1, ⟨rank l x / (2 * u), Nat.lt_succ_of_le (Nat.div_le_div_right
    (order (port (l x.1) x.2.2.1) ⟨x.2.1, x.2.2.2⟩).isLt.le)⟩⟩

structure Layout (l : Inventory H m d) (u v K : ℕ) where
  tableLoc : Fin H → Fin m → Address v K
  tableSlots : Endpoints l ↪ Address v K × Fin (2 * u)
  portSlots : Endpoints l ↪ Address v K × Fin (2 * u)
  portLoc : PortRows l u ↪ Address v K
  tuple : ∀ x, (tableSlots x).1 = tableLoc x.1 x.2.1
  separate : ∀ i j i' j', tableLoc i j = tableLoc i' j' → i = i'
  sameBin : ∀ i j r, (tableLoc i j).1 = (portLoc ⟨i, r⟩).1
  locate : ∀ x, (portSlots x).1 = portLoc (portRow l u x)
  ordinal : ∀ x, (portSlots x).2.val = rank l x % (2 * u)

variable {l : Inventory H m d}

theorem Layout.bin_eq (L : Layout l u v K) (x : Endpoints l) :
    (L.tableSlots x).1.1 = (L.portSlots x).1.1 := by
  rw [L.tuple, L.locate]
  exact L.sameBin _ _ _

theorem Layout.port_iff (L : Layout l u v K) (x : Endpoints l) (r : PortRows l u) (j : Fin (2 * u)) :
    L.portSlots x = (L.portLoc r, j) ↔ portRow l u x = r ∧ rank l x % (2 * u) = j.val := by
  simp only [Prod.ext_iff, L.locate, L.portLoc.injective.eq_iff, Fin.ext_iff, L.ordinal]

theorem Layout.row_eq (L : Layout l u v K) (x y : Endpoints l) :
    (L.portSlots x).1 = (L.portSlots y).1 ↔ (x.1 = y.1 ∧ x.2.2.1 = y.2.2.1) ∧
      rank l x / (2 * u) = rank l y / (2 * u) := by
  rw [L.locate, L.locate, L.portLoc.injective.eq_iff]
  constructor
  · exact fun h => ⟨⟨congrArg (fun z : PortRows l u => z.1) h,
      congrArg (fun z : PortRows l u => z.2.1) h⟩,
      congrArg (fun k => k.2.2.val) h⟩
  · obtain ⟨i, j, p, t⟩ := x
    obtain ⟨i', j', p', t'⟩ := y
    rintro ⟨⟨rfl, rfl⟩, he⟩
    apply congrArg (fun n : Fin (ports (l i) u p) => (⟨i, p, n⟩ : PortRows l u))
    exact Fin.ext he

private def enterTable (l : Lengths m d) (u : ℕ) : Fin (tables l u) ↪ Fin (size l u) :=
  Fin.castLEEmb (by unfold size; omega)

private def enterPort (l : Lengths m d) (u : ℕ) :
    Fin (∑ j, ports l u j) ↪ Fin (size l u) where
  toFun j := ⟨tables l u + j.val, by unfold size; have := j.isLt; omega⟩
  inj' := fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private def stack (e : Blocks (counts l u) ↪ Address v K)
    (f : ∀ i, Slots (l i) ↪ Fin (size (l i) u) × Fin (2 * u)) :
    Endpoints l ↪ Address v K × Fin (2 * u) :=
  ((Function.Embedding.refl _).sigmaMap f).trans
    ((Equiv.sigmaProdDistrib _ _).symm.toEmbedding.trans (e.prodMap (.refl _)))

variable (l : Inventory H m d) (u v K : ℕ) (hu : 0 < u) (hv : 0 < v)
  (ha : ∀ i j, arity (l i) j ≤ u) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)

noncomputable def make : Layout l u v K := by
  let e : Blocks (counts l u) ↪ Address v K :=
    (place l u v hv hs).trans ((Fin.castLEEmb hk).prodMap (.refl _))
  let a (i) := (tableSlot (l i) u hu (ha i)).trans ((enterTable (l i) u).prodMap (.refl _))
  let b (i) := (portSlot (l i) u hu).trans ((enterPort (l i) u).prodMap (.refl _))
  let c (i) := (order (ports (l i) u)).toEmbedding.trans (enterPort (l i) u)
  let t i j := e ⟨i, enterTable (l i) u (row (arity (l i)) u j)⟩
  let p : PortRows l u ↪ Address v K := ((Function.Embedding.refl _).sigmaMap c).trans e
  exact ⟨t, stack e a, stack e b, p, fun _ => rfl,
    fun _ _ _ _ h => congrArg Sigma.fst (e.injective h), fun _ _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

theorem make_table (i : Fin H) (j : Fin m) :
    let a := (make l u v K hu hv ha hs hk).tableLoc i j
    a.1.val = start (counts l u) i / v ∧
    a.2.val = start (counts l u) i % v + start (arity (l i)) j / u := ⟨rfl, rfl⟩

theorem make_tuple (i : Fin H) (j : Fin m) (p : Fin d) (t : Fin (l i j p)) :
    ((make l u v K hu hv ha hs hk).tableSlots ⟨i, j, p, t⟩).2.val =
      start (arity (l i)) j % u + (start (l i j) p + t.val) := rfl

theorem make_port (i : Fin H) (p : Fin d) (j : Fin (ports (l i) u p)) :
    let a := (make l u v K hu hv ha hs hk).portLoc ⟨i, p, j⟩
    a.1.val = start (counts l u) i / v ∧
    a.2.val = start (counts l u) i % v + (tables (l i) u + (start (ports (l i) u) p + j.val)) :=
  ⟨rfl, rfl⟩

end Unification.OmegaNetworks.BatchDescent.PackRows
end

section
/-! # The anchor of a position and its consecutive port headers -/

namespace Unification.OmegaNetworks.BatchDescent.PackRows

variable {H m d : ℕ}

abbrev Anchor (v K : ℕ) := Fin K × Fin v

theorem size_lower (l : Lengths m d) (u : ℕ) : d + 2 ≤ size l u := by
  have hp : d ≤ ∑ j, ports l u j := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      show 1 ≤ ports l u j from Nat.le_add_left _ _)
  have ht : 1 ≤ tables l u := Nat.le_add_left _ _
  unfold size
  omega

variable (l : Inventory H m d) (u v K : ℕ)
  (hv : 0 < v) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)

/-- A header for the entire position fits in the first half of its bin. -/
def anchor : Fin H ↪ Anchor v K where
  toFun i := (Fin.castLE hk (row (counts l u) v i), ⟨start (counts l u) i % v, Nat.mod_lt _ hv⟩)
  inj' := by
    intro i j he
    let atStart (k : Fin H) : Blocks (counts l u) :=
      ⟨k, ⟨0, lt_of_lt_of_le (by omega) (size_lower _ _)⟩⟩
    have eq : place l u v hv hs (atStart i) = place l u v hv hs (atStart j) :=
      Prod.ext (Fin.ext (congrArg (fun p => p.1.val) he)) (Fin.ext (congrArg (fun p => p.2.val) he))
    exact congrArg Sigma.fst ((place l u v hv hs).injective eq)

theorem anchor_val (i : Fin H) :
    let a := anchor l u v K hv hs hk i
    a.1.val = start (counts l u) i / v ∧ a.2.val = start (counts l u) i % v := ⟨rfl, rfl⟩

/-- The port headers use distinct consecutive slots in the same bin. -/
def portAnchor : Fin H × Fin d ↪ Address v K :=
  let emb : Fin H × Fin d ↪ Blocks (counts l u) :=
    { toFun := fun p => ⟨p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt
        ((Nat.le_add_right d 2).trans (size_lower _ _))⟩⟩
      inj' := fun _ _ he => Prod.ext (congrArg Sigma.fst he) (Fin.ext (congrArg (fun x => x.2.val) he)) }
  (emb.trans (place l u v hv hs)).trans ((Fin.castLEEmb hk).prodMap (.refl _))

theorem portAnchor_val (p : Fin H × Fin d) :
    let a := portAnchor l u v K hv hs hk p
    a.1.val = start (counts l u) p.1 / v ∧ a.2.val = start (counts l u) p.1 % v + p.2.val :=
  ⟨rfl, rfl⟩

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# Reassembling port rows into table rows

Each bin holds rows indexed by `R`, with slots indexed by `S`. Split
each slot into `R` pieces with bit positions `P`. A slice takes one
piece from every slot of every row, so it has the width of one row.
The same list of sources determines the rearrangement in each slice.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Transcript Classical

abbrev Piece (R P : Type) := R × P
abbrev Row (R S P : Type) := S × Piece R P
abbrev Slice (R S P : Type) := (R × S) × P

variable {G R S P A D X F : Type}

/-- A common routing dictionary and a common table dictionary. Taps
may read any exterior or private position of a larger transcript. -/
structure Bins (F G R S P A D X : Type) where
  move : (A → Bool) → R × S → Option (R × S)
  scalar : (D → Bool) → (Row R S P → Bool) → F
  control : G → A → X ⊕ Bool
  format : G × R → D → X ⊕ Bool
  port : G → R × S → Piece R P → X ⊕ Bool

namespace Bins
variable (B : Bins F G R S P A D X)

def data (x : X → Bool) (g : G) (r : R) (i : Row R S P) : Bool :=
  (B.move (Sum.elim x id ∘ B.control g) (r, i.1)).elim false
    (fun v => Sum.elim x id (B.port g v i.2))

variable [Field F] [Fintype G] [Fintype R]

def value (x : X → Bool) : F :=
  ∏ i : G × R, B.scalar (Sum.elim x id ∘ B.format i) (B.data x i.1 i.2)

private abbrev Stage (G R S P : Type) := (G × R) × Slice R S P

variable [Fintype S] [Fintype P] [Fintype A] [Fintype D] [Fintype X]

/-- All slices are checked in one batch. The second batch multiplies the
entries for the resulting rows, with no restriction on the entries. -/
theorem reassemble {w j u : ℕ} (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (hmove : Fintype.card A + 2 * Fintype.card (Row R S P) < j)
    (heval : Fintype.card D + Fintype.card (Row R S P) < j)
    (hrows : Fintype.card (G × R) ≤ 2 ^ j) :
    WideWeight F u (SortTables F w) B.value (100 * Fintype.card X + 200000 * 2 ^ j * (1 + j)) := by
  let T := Slice R S P
  let Y := Stage G R S P
  have width : Fintype.card T = Fintype.card (Row R S P) := by
    simp only [T, Fintype.card_prod]; ring
  let copy (x : A ⊕ T → Bool) (v : T) :=
    (B.move (x ∘ Sum.inl) v.1).elim false (fun i => x (.inr (i, v.2)))
  let src (i : G × R) : A ⊕ T → X ⊕ Bool :=
    Sum.elim (B.control i.1) (fun v => B.port i.1 v.1 (i.2, v.2))
  let f := applyRows copy src (Equiv.refl Y)
  have h₁ := transform (F := F) copy src (Equiv.refl Y) hj hj' hu ha
    (by rw [Fintype.card_sum, width]; omega) hrows
  let k (x : D ⊕ Row R S P → Bool) := B.scalar (x ∘ Sum.inl) (x ∘ Sum.inr)
  let read (i : G × R) : D ⊕ Row R S P → (X ⊕ Y) ⊕ Bool :=
    Sum.elim (fun v => Sum.map Sum.inl id (B.format i v))
      (fun v => .inl (.inr ((i.1, v.2.1), (i.2, v.1), v.2.2)))
  have h₂ := dictionary hj hj' hu ha (by rw [Fintype.card_sum]; exact heval) hrows k read
  have H := bind hu h₁ h₂
  have eqn (x : X → Bool) :
      (∏ i, k (Sum.elim (Sum.elim x (f x)) id ∘ read i)) = B.value x := by
    apply Finset.prod_congr rfl
    intro i _
    unfold k
    apply congrArg₂ B.scalar
    · funext v
      simp only [Function.comp_apply, read, Sum.elim_inl]
      cases B.format i v <;> rfl
    · rfl
  have bound : Fintype.card Y ≤ 2 ^ j * j := by
    change Fintype.card ((G × R) × T) ≤ _
    rw [Fintype.card_prod, width]
    exact Nat.mul_le_mul hrows (by omega)
  rw [← funext eqn]
  intro a i
  obtain ⟨v, hv, hw⟩ := H a i
  refine ⟨v, ?_, hw⟩
  rw [Fintype.card_sum] at hv
  change v ≤ 8 * (Fintype.card X + Fintype.card Y) + 9 * (
    (4 * (Fintype.card X + Fintype.card Y) + 11000 * 2 ^ j * (1 + j)) +
    (4 * (Fintype.card X + Fintype.card Y) + 11000 * 2 ^ j * (1 + j))) at hv
  have arithmetic (z x y p j : ℕ) (hb : y ≤ p * j)
      (ht : z ≤ 8 * (x + y) + 9 * ((4 * (x + y) + 11000 * p * (1 + j)) + (4 * (x + y) + 11000 * p * (1 + j)))) :
      z ≤ 100 * x + 200000 * p * (1 + j) := by linarith
  exact arithmetic _ _ _ _ _ bound hv

end Bins
end Unification.OmegaNetworks.BatchDescent
end

/-!
# Descriptions of packed table rows

A bin stores a one-hot map from table sockets to port sockets. A row
stores the presence bit, label and argument positions of each occurrence
there. These descriptions contain no payload bits. An unused argument
is read as zero, and an arity-zero occurrence still contributes its entry.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows
open Classical

abbrev Socket (v u : ℕ) := Fin (2 * v) × Fin (2 * u)
abbrev Route (v u : ℕ) := Socket v u × Socket v u
abbrev Tag (m ℓ u : ℕ) := Fin m × (Unit ⊕ Fin ℓ ⊕ Fin u × Fin (2 * u))

theorem width_route (v u : ℕ) : Fintype.card (Route v u) = (4 * v * u) ^ 2 := by
  simp only [Route, Socket, Fintype.card_prod, Fintype.card_fin]
  ring

theorem width_tag (m ℓ u : ℕ) : Fintype.card (Tag m ℓ u) = m * (1 + ℓ + 2 * u ^ 2) := by
  simp only [Tag, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
  ring

variable {H m d u v K ℓ : ℕ} {l : Inventory H m d} {F P X : Type}

abbrev Index (l : Inventory H m d) (u : ℕ) := ∀ i j, Blocks (l i j) ↪ Fin u
abbrev Label (H m ℓ : ℕ) := Fin H → Fin m → Fin ℓ → Bool

def naturalSlot (ha : ∀ i j, arity (l i) j ≤ u) : Index l u :=
  fun i j => (order (l i j)).toEmbedding.trans (Fin.castLEEmb (ha i j))

theorem naturalSlot_val (ha : ∀ i j, arity (l i) j ≤ u) (i j k) (r : Fin (l i j k)) :
    (naturalSlot ha i j ⟨k, r⟩).val = start (l i j) k + r.val := rfl

abbrev Payload (v : ℕ) (P : Type) := Piece (Fin (2 * v)) P
abbrev Entry (F P : Type) (ℓ u v : ℕ) := (Fin ℓ → Bool) → (Fin u × Payload v P → Bool) → F

def Layout.moves (L : Layout l u v K) (g : Fin K) (j : Route v u) : Bool :=
  decide (∃ i, L.tableSlots i = ((g, j.1.1), j.1.2) ∧ L.portSlots i = ((g, j.2.1), j.2.2))

def Layout.format (L : Layout l u v K) (ix : Index l u) (f : Label H m ℓ)
    (r : Address v K) : Tag m ℓ u → Bool
  | (j, .inl _) => decide (∃ i, L.tableLoc i j = r)
  | (j, .inr (.inl k)) => decide (∃ i, L.tableLoc i j = r ∧ f i j k = true)
  | (j, .inr (.inr (k, b))) =>
    decide (∃ i t, L.tableLoc i j = r ∧ ix i j t = k ∧ (L.tableSlots ⟨i, j, t⟩).2 = b)

def move (y : Route v u → Bool) (i : Socket v u) : Option (Socket v u) :=
  if h : ∃ j, y (i, j) = true then some h.choose else none

def args (c : Tag m ℓ u → Bool) (x : Fin (2 * u) × Payload v P → Bool) (j : Fin m)
    (t : Fin u × Payload v P) :=
  decide (∃ i, c (j, .inr (.inr (t.1, i))) = true ∧ x (i, t.2) = true)

def scalar [Field F] (k : Entry F P ℓ u v) (c : Tag m ℓ u → Bool)
    (x : Fin (2 * u) × Payload v P → Bool) : F :=
  ∏ j, if c (j, .inl ()) then k (fun i => c (j, .inr (.inl i))) (args c x j) else 1

def packTables [Field F] (k : Entry F P ℓ u v)
    (control : Fin K → Route v u → X ⊕ Bool) (format : Address v K → Tag m ℓ u → X ⊕ Bool)
    (port : Fin K → Socket v u → Payload v P → X ⊕ Bool) :
    Bins F (Fin K) (Fin (2 * v)) (Fin (2 * u)) P (Route v u) (Tag m ℓ u) X :=
  ⟨move, scalar k, control, format, port⟩

/-- Reindex a tuple of active slot payloads; fill the other entries with zero. -/
def padded (ix : Index l u) (x : Endpoints l → Payload v P → Bool) (i : Fin H) (j : Fin m)
    (t : Fin u × Payload v P) :=
  decide (∃ a, ix i j a = t.1 ∧ x ⟨i, j, a⟩ t.2 = true)

theorem padded_at (ix : Index l u) (x : Endpoints l → Payload v P → Bool) (i j a t) :
    padded ix x i j (ix i j a, t) = x ⟨i, j, a⟩ t := by
  simp [padded, (ix i j).injective.eq_iff]

theorem padded_other (ix : Index l u) (x : Endpoints l → Payload v P → Bool)
    (i j a t) (ha : a ∉ Set.range (ix i j)) : padded ix x i j (a, t) = false := by
  have hh (b) : ix i j b ≠ a := fun h => ha ⟨b, h⟩
  simp [padded, hh]

def readPort (port : Fin K → Socket v u → Payload v P → X ⊕ Bool) (x : X → Bool)
    (i : Address v K × Fin (2 * u)) (t : Payload v P) :=
  Sum.elim x id (port i.1.1 (i.1.2, i.2) t)

variable (L : Layout l u v K)

private theorem selected (i : Endpoints l) :
    let r := L.tableSlots i
    let p := L.portSlots i
    move (L.moves r.1.1) (r.1.2, r.2) = some (p.1.2, p.2) := by
  let r := L.tableSlots i
  let p := L.portSlots i
  have eq (j : Socket v u) : L.moves r.1.1 ((r.1.2, r.2), j) = true ↔ j = (p.1.2, p.2) := by
    simp only [Layout.moves, decide_eq_true_eq]
    change (∃ x, L.tableSlots x = L.tableSlots i ∧ L.portSlots x = ((r.1.1, j.1), j.2)) ↔ _
    simp only [L.tableSlots.injective.eq_iff, exists_eq_left]
    rw [show r.1.1 = p.1.1 from L.bin_eq i]
    simp [p, Prod.ext_iff, eq_comm]
  have h : ∃ j, L.moves r.1.1 ((r.1.2, r.2), j) = true := ⟨_, (eq _).mpr rfl⟩
  change move (L.moves r.1.1) (r.1.2, r.2) = some _
  rw [move, dite_eq_left h, (eq _).mp h.choose_spec]

private theorem format_key (ix : Index l u) (f : Label H m ℓ) (i : Fin H) (j : Fin m) :
    (fun t => L.format ix f (L.tableLoc i j) (j, .inr (.inl t))) = f i j := by
  have eq (a) : L.tableLoc a j = L.tableLoc i j ↔ a = i :=
    ⟨L.separate _ _ _ _, fun h => by rw [h]⟩
  funext t
  simp [Layout.format, eq]

private theorem format_args (ix : Index l u) (f : Label H m ℓ) (i : Fin H) (j : Fin m)
    (row : Fin (2 * u) × Payload v P → Bool) (y : Endpoints l → Payload v P → Bool)
    (hy : ∀ k t, row ((L.tableSlots ⟨i, j, k⟩).2, t) = y ⟨i, j, k⟩ t) :
    args (L.format ix f (L.tableLoc i j)) row j = padded ix y i j := by
  funext ⟨q, t⟩
  apply Bool.eq_iff_iff.mpr
  simp only [args, Layout.format, padded, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨i', k, he, hk, rfl⟩, hb⟩
    have := L.separate _ _ _ _ he
    subst i'
    exact ⟨k, hk, (hy k t).symm.trans hb⟩
  · rintro ⟨k, hk, hb⟩
    exact ⟨_, ⟨i, k, rfl, hk, rfl⟩, (hy k t).trans hb⟩

variable [Field F] {k : Entry F P ℓ u v}
  {control : Fin K → Route v u → X ⊕ Bool} {format : Address v K → Tag m ℓ u → X ⊕ Bool}
  {port : Fin K → Socket v u → Payload v P → X ⊕ Bool}

private theorem data_eq (x : X → Bool) (hm : ∀ g, Sum.elim x id ∘ control g = L.moves g)
    (s : Endpoints l) (t : Payload v P) :
    (packTables k control format port).data x (L.tableSlots s).1.1 (L.tableSlots s).1.2
      ((L.tableSlots s).2, t) = readPort port x (L.portSlots s) t := by
  simp only [Bins.data, packTables, hm]
  rw [selected L s, L.bin_eq]
  rfl

theorem packed_value (ix : Index l u) (f : Label H m ℓ) (x : X → Bool)
    (hm : ∀ g, Sum.elim x id ∘ control g = L.moves g)
    (hf : ∀ r, Sum.elim x id ∘ format r = L.format ix f r) :
    (packTables k control format port).value x =
      ∏ i, ∏ j, k (f i j) (padded ix (readPort port x ∘ L.portSlots) i j) := by
  let B := packTables k control format port
  let entry (r : Address v K) (j : Fin m) :=
    let c := L.format ix f r
    if c (j, .inl ()) then k (fun i => c (j, .inr (.inl i))) (args c (B.data x r.1 r.2) j) else 1
  have eq : B.value x = ∏ r, ∏ j, entry r j := by
    unfold Bins.value
    apply Finset.prod_congr rfl
    intro r _
    change scalar k (Sum.elim x id ∘ format r) _ = _
    rw [hf]
    rfl
  change B.value x = _
  rw [eq, Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  let e : Fin H ↪ Address v K := ⟨fun i => L.tableLoc i j, fun _ _ => L.separate _ _ _ _⟩
  have absent (r : Address v K) (hr : r ∉ Finset.univ.map e) : entry r j = 1 := by
    have he : ¬∃ i, L.tableLoc i j = r := fun ⟨i, hi⟩ => hr (Finset.mem_map.mpr ⟨i, by simp, hi⟩)
    simp [entry, Layout.format, he]
  rw [← Finset.prod_subset (Finset.subset_univ _) (fun r _ h => absent r h), Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  have live : L.format ix f (L.tableLoc i j) (j, .inl ()) = true := decide_eq_true ⟨i, rfl⟩
  change entry (L.tableLoc i j) j = _
  simp only [entry, live, ite_true, format_key]
  apply congrArg
  apply format_args L
  intro q t
  have he := data_eq (k := k) (format := format) (port := port) L x hm ⟨i, j, q⟩ t
  rw [L.tuple] at he
  exact he

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# Ordered spans as bundles

All spans at an occurrence split into pieces of a common width. A
numbering of those pieces depends only on the short pattern label.
It is independent of the rest of the host and of the row allocation.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Assembly Coloring PackRows Classical

variable {F : Type} {d k e u v p : ℕ}

namespace Parts
variable (A : Pattern F d k e) (z : ℕ)

abbrev Span := B k × B e
abbrev Pin := Σ i : Span (k := k) (e := e), Fin (A.width i.1 i.2)
abbrev Unit := Σ i : Span (k := k) (e := e), Fin (A.width i.1 i.2 / z)

def Uniform : Prop := ∀ i j, z ∣ A.width i j

def join (ha : Uniform A z) : Unit A z × Fin z ≃ Pin A :=
  (Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight fun i =>
    finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel (ha i.1 i.2))))

def number (ha : Fintype.card (Unit A z) ≤ u) : Unit A z ↪ Fin u :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ha)

/-- One label describes all stations at an occurrence. -/
def value [Field F] (data : Pin A → Bool) : F :=
  ∏ i : B k, A.value i (fun j t => data ⟨(i, j), t⟩)

end Parts

variable (S : Scheme F) (r : S.format.obj)

abbrev pattern (i : B S.m) (j : B S.h) := S.decode ((r i).2 j)
abbrev units (z : ℕ) := Σ i : B S.m, Σ j : B S.h, Parts.Unit (pattern S r i j) z

private def fields : S.Pin r ≃ (Σ i : B S.m, Σ j : B S.h, Parts.Pin (pattern S r i j)) where
  toFun x := ⟨x.1.1.1, x.1.1.2.1, (x.1.1.2.2, x.1.2), x.2⟩
  invFun x := ⟨((x.1, x.2.1, x.2.2.1.1), x.2.2.1.2), x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def join (z : ℕ) (h : ∀ i j, Parts.Uniform (pattern S r i j) z) :
    units S r z × Fin z ≃ S.Pin r :=
  (Equiv.sigmaProdDistrib _ _).trans <|
    (Equiv.sigmaCongrRight fun i => (Equiv.sigmaProdDistrib _ _).trans
      (Equiv.sigmaCongrRight fun j => Parts.join _ _ (h i j))).trans (fields S r).symm

theorem join_val (z : ℕ) (h : ∀ i j, Parts.Uniform (pattern S r i j) z)
    (x : units S r z) (a : Fin z) :
    let t := join S r z h (x, a)
    t.1 = ((x.1, x.2.1, x.2.2.1.1), x.2.2.1.2) ∧ t.2.val = a.val + z * x.2.2.2.val :=
  ⟨rfl, rfl⟩

abbrev bundleSize (v p : ℕ) := 2 * v * p

structure Pieces (l : Inventory (2 ^ S.m) (2 ^ S.h) d) (v p : ℕ) where
  uniform : ∀ i j, Parts.Uniform (pattern S r i j) (bundleSize v p)
  locate : ∀ i j, Parts.Unit (pattern S r i j) (bundleSize v p) ≃ Blocks (l i j)

def keys (ℓ : ℕ) : B ℓ ≃ (Fin ℓ → Bool) := Fintype.equivOfCardEq (by simp)

def labels : Label (2 ^ S.m) (2 ^ S.h) S.ℓ := fun i j => keys _ ((r i).2 j)

def entryAt [Field F] (u v p : ℕ) (A : Pattern F d k e) (x : Fin u × Payload v (Fin p) → Bool) : F :=
  let z := bundleSize v p
  if h : Parts.Uniform A z ∧ Fintype.card (Parts.Unit A z) ≤ u then
    Parts.value A (fun k =>
      let t := (Parts.join A z h.1).symm k
      x (Parts.number A z h.2 t.1, finProdFinEquiv.symm t.2))
  else 0

def entry [Field F] (u v p : ℕ) : Entry F (Fin p) S.ℓ u v := fun code =>
  entryAt u v p (S.decode ((keys _).symm code))

end Unification.OmegaNetworks.BatchDescent
end

/-! # Local description of a bin, independent of host and bin identifiers -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows

open scoped Classical

structure Descriptor (m d ℓ : ℕ) where
  len : Lengths m d
  label : Fin m → Fin ℓ → Bool
  slot : Fin m → Fin d → ℕ → ℕ

abbrev BinKey (v : ℕ) (D : Type) := Fin v × Option D
abbrev BinOut (v u m ℓ : ℕ) (Z : Type) :=
  Route v u ⊕ (Fin (2 * v) × (Tag m ℓ u ⊕ Fin (2 * v) ⊕ Z))

variable {D Z : Type} {H m d ℓ v : ℕ}

namespace Descriptor

variable (u : ℕ) (l : Lengths m d)

def tableRow (b : Fin v) (j : Fin m) := b.val + start (arity l) j / u
def tableCol (j : Fin m) (p : Fin d) (r : ℕ) := start (arity l) j % u + (start (l j) p + r)
def channel (b : Fin v) (p : Fin d) (r : ℕ) := b.val + (tables l u + (start (ports l u) p + r))

def routed (b : Fin v) (t : Route v u) : Prop :=
  ∃ j p r, r < l j p ∧ tableRow u l b j = t.1.1.val ∧ tableCol u l j p r = t.1.2.val ∧
    let k := start (port l p) j + r
    channel u l b p (k / (2 * u)) = t.2.1.val ∧ k % (2 * u) = t.2.2.val

def tagged (a : Descriptor m d ℓ) (b : Fin v) (k : Fin (2 * v)) (t : Tag m ℓ u) : Prop :=
  tableRow u a.len b t.1 = k.val ∧
    match t.2 with
    | .inl _ => True
    | .inr (.inl i) => a.label t.1 i = true
    | .inr (.inr (i, x)) => ∃ p r, r < a.len t.1 p ∧ a.slot t.1 p r = i.val ∧
        tableCol u a.len t.1 p r = x.val

def atPort (b : Fin v) (k : Fin (2 * v)) (P : Fin d → Fin v → Prop) : Prop :=
  ∃ p t, t.val < ports l u p ∧ channel u l b p t.val = k.val ∧ P p t

end Descriptor

open Descriptor

def binQuery (u : ℕ) (code : (D → Bool) → Descriptor m d ℓ)
    (user : (D → Bool) → Fin d → Fin v → Z → Bool) (b : Fin v) (x : D → Bool) :
    BinOut v u m ℓ Z → Prop
  | .inl t => routed u (code x).len b t
  | .inr (k, .inl t) => tagged u (code x) b k t
  | .inr (k, .inr (.inl i)) => atPort u (code x).len b k (fun p _ => i.val = b.val + p.val)
  | .inr (k, .inr (.inr z)) => atPort u (code x).len b k (fun p t => user x p t z = true)

/-- The query only inspects descriptors with their validity flag set. -/
def binFunction (u : ℕ) (code : (D → Bool) → Descriptor m d ℓ)
    (user : (D → Bool) → Fin d → Fin v → Z → Bool) (input : BinKey v D → Bool)
    (out : BinOut v u m ℓ Z) : Bool :=
  decide (∃ b, input (b, none) = true ∧ binQuery u code user b (fun k => input (b, some k)) out)

structure BinData (code : (D → Bool) → Descriptor m d ℓ) (l : Inventory H m d) (u v K : ℕ)
    (hv : 0 < v) (hs : ∀ i, size (l i) u ≤ v) (hk : bins l u v ≤ K)
    (ix : Index l u) (f : Label H m ℓ) (src : Fin H → D → Bool) (inp : Fin K → BinKey v D → Bool) :
    Prop where
  live : ∀ b j, inp b (j, none) = true ↔ (b, j) ∈ Set.range (anchor l u v K hv hs hk)
  bits : ∀ i k, inp (anchor l u v K hv hs hk i).1 ((anchor l u v K hv hs hk i).2, some k) = src i k
  len : ∀ i, (code (src i)).len = l i
  label : ∀ i, (code (src i)).label = f i
  slot : ∀ i j p (k : Fin (l i j p)), (code (src i)).slot j p k.val = (ix i j ⟨p, k⟩).val

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-! # Generating the two socket orders and the local controls from bin keys -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows

open Descriptor
open scoped Classical

variable {H m d ℓ u v K : ℕ} {D Z : Type}
  {code : (D → Bool) → Descriptor m d ℓ} {l : Inventory H m d}
  {hv : 0 < v} {hs : ∀ i, size (l i) u ≤ v} {hk : bins l u v ≤ K}
  {ix : Index l u} {f : Label H m ℓ} {src : Fin H → D → Bool} {inp : Fin K → BinKey v D → Bool}
  (data : BinData code l u v K hv hs hk ix f src inp)
  (flags : (D → Bool) → Fin d → Fin v → Z → Bool) (hu : 0 < u) (ha : ∀ i j, arity (l i) j ≤ u)

local notation "anc" => anchor l u v K hv hs hk
local notation "packed" => make l u v K hu hv ha hs hk

include data in
private theorem query (g : Fin K) (t : BinOut v u m ℓ Z) :
    binFunction u code flags (inp g) t = true ↔
      ∃ i, (anc i).1 = g ∧ binQuery u code flags (anc i).2 (src i) t := by
  simp only [binFunction, decide_eq_true_eq, data.live]
  constructor
  · rintro ⟨b, ⟨i, hi⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hi
    exact ⟨i, rfl, by simpa only [data.bits] using h⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨(anc i).2, ⟨i, rfl⟩, by simpa only [data.bits] using h⟩

private theorem table_eq (i : Fin H) (j : Fin m) (r : Address v K) :
    (packed).tableLoc i j = r ↔ (anc i).1 = r.1 ∧ tableRow u (l i) (anc i).2 j = r.2.val := by
  simp only [Prod.ext_iff, Fin.ext_iff]
  rfl

private theorem port_eq (i : Fin H) (p : Fin d) (j : Fin (ports (l i) u p)) (r : Address v K) :
    (packed).portLoc ⟨i, p, j⟩ = r ↔
      (anc i).1 = r.1 ∧ channel u (l i) (anc i).2 p j.val = r.2.val := by
  simp only [Prod.ext_iff, Fin.ext_iff]
  rfl

include data in
theorem BinData.moves (g : Fin K) (t : Route v u) :
    binFunction u code flags (inp g) (.inl t) = (packed).moves g t := by
  apply Bool.eq_iff_iff.mpr
  rw [query data]
  simp only [binQuery, data.len, routed, Layout.moves, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, p, r, hr, h₁, h₂, h₃, h₄⟩
    let x : Endpoints l := ⟨i, j, p, ⟨r, hr⟩⟩
    refine ⟨x, Prod.ext ?_ (Fin.ext h₂), Prod.ext ?_ (Fin.ext h₄)⟩
    · rw [Layout.tuple]
      exact (table_eq hu ha i j _).mpr ⟨hi, h₁⟩
    · rw [Layout.locate]
      exact (port_eq hu ha i p _ _).mpr ⟨hi, h₃⟩
  · rintro ⟨⟨i, j, p, r⟩, h₁, h₂⟩
    have ht := congrArg Prod.fst h₁
    have hp := congrArg Prod.fst h₂
    rw [Layout.tuple] at ht
    rw [Layout.locate] at hp
    obtain ⟨hi, ht⟩ := (table_eq hu ha _ _ _).mp ht
    refine ⟨i, hi, j, p, r.val, r.isLt, ht, congrArg (fun x => x.2.val) h₁,
      (port_eq hu ha i p _ _).mp hp |>.2, congrArg (fun x => x.2.val) h₂⟩

include data in
theorem BinData.format (r : Address v K) (t : Tag m ℓ u) :
    binFunction u code flags (inp r.1) (.inr (r.2, .inl t)) = (packed).format ix f r t := by
  apply Bool.eq_iff_iff.mpr
  rw [query data]
  rcases t with ⟨j, _ | b | ⟨k, z⟩⟩ <;>
    simp only [binQuery, tagged, data.len, data.label, Layout.format, decide_eq_true_eq, and_true]
  · simp only [table_eq hu ha]
  · simp only [table_eq hu ha, and_assoc]
  · constructor
    · rintro ⟨i, hi, hr, p, n, hn, hk', hz⟩
      let a : Fin (l i j p) := ⟨n, hn⟩
      refine ⟨i, ⟨p, a⟩, (table_eq hu ha i j r).mpr ⟨hi, hr⟩, ?_, Fin.ext hz⟩
      exact Fin.ext ((data.slot i j p a).symm.trans hk')
    · rintro ⟨i, ⟨p, n⟩, he, hk', hz⟩
      obtain ⟨hi, hr⟩ := (table_eq hu ha i j r).mp he
      exact ⟨i, hi, hr, p, n.val, n.isLt, (data.slot i j p n).trans (congrArg Fin.val hk'), congrArg Fin.val hz⟩

private theorem port_spec (r : Address v K) (P : Fin H → Fin d → Fin v → Prop) :
    (∃ i, (anc i).1 = r.1 ∧ atPort u (l i) (anc i).2 r.2 (P i)) ↔
      ∃ p : PortRows l u, (packed).portLoc p = r ∧
        ∃ k : Fin v, k.val = p.2.2.val ∧ P p.1 p.2.1 k := by
  constructor
  · rintro ⟨i, hi, p, k, hk', he, hp⟩
    exact ⟨⟨i, p, ⟨k.val, hk'⟩⟩, (port_eq hu ha i p _ r).mpr ⟨hi, he⟩, k, rfl, hp⟩
  · rintro ⟨⟨i, p, j⟩, he, k, hk', hp⟩
    obtain ⟨hi, hr⟩ := (port_eq hu ha i p j r).mp he
    exact ⟨i, hi, p, k, hk'.trans_lt j.isLt, hk' ▸ hr, hp⟩

theorem ports_le (hs : ∀ i, size (l i) u ≤ v) (i : Fin H) (p : Fin d) :
    ports (l i) u p ≤ v := by
  have h := Finset.single_le_sum (f := ports (l i) u) (fun j _ => Nat.zero_le _) (Finset.mem_univ p)
  have h' := hs i
  unfold size at h'
  omega

include data in
theorem BinData.choose (r : Address v K) (t : Fin (2 * v)) :
    binFunction u code flags (inp r.1) (.inr (r.2, .inr (.inl t))) = true ↔
      ∃ p : PortRows l u, (packed).portLoc p = r ∧
        t = (portAnchor l u v K hv hs hk (p.1, p.2.1)).2 := by
  rw [query data]
  simp only [binQuery, data.len]
  rw [port_spec hu ha r (fun i p _ => t.val = (anc i).2.val + p.val)]
  constructor
  · rintro ⟨p, hp, _, _, he⟩
    exact ⟨p, hp, Fin.ext he⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, Fin.castLE (ports_le hs p.1 p.2.1) p.2.2, rfl, congrArg Fin.val he⟩

include data in
theorem BinData.user (r : Address v K) (z : Z) :
    binFunction u code flags (inp r.1) (.inr (r.2, .inr (.inr z))) = true ↔
      ∃ p : PortRows l u, (packed).portLoc p = r ∧
        ∃ k : Fin v, k.val = p.2.2.val ∧ flags (src p.1) p.2.1 k z = true := by
  rw [query data]
  simp only [binQuery, data.len]
  exact port_spec hu ha r (fun i p k => flags (src i) p k z = true)

/-- One dictionary handles every physical bin. No host or bin number
is included in its key. -/
theorem binTransform (F : Type) [Field F] {X Y : Type} [Fintype X] [Fintype Y]
    [Fintype Z] [Fintype D] {w j cap : ℕ} (code : (D → Bool) → Descriptor m d ℓ)
    (flags : (D → Bool) → Fin d → Fin v → Z → Bool)
    (input : Fin K → BinKey v D → X ⊕ Bool) (output : Fin K × BinOut v u m ℓ Z ≃ Y)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap)
    (hd : Fintype.card (BinKey v D) + Fintype.card (BinOut v u m ℓ Z) < j) (hk : K ≤ 2 ^ j) :
    Transcript.WideWeight F cap (SortTables F w)
      (fun x : X ⊕ Y → Bool => if applyRows (binFunction u code flags) input output (x ∘ Sum.inl) =
        x ∘ Sum.inr then 1 else 0) (4 * Fintype.card (X ⊕ Y) + 11000 * 2 ^ j * (1 + j)) :=
  transform _ input output hj hj' hc ha hd (by simpa using hk)

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# A perfect matching at arbitrary positive degree

Enlarge the edge array by one bit. Its second half contains a fixed
dummy matching of the supported vertices. Give each real and dummy
edge the quotient and remainder, respectively, when a power of two
is divided by the degree. Repeated halving deletes every dummy edge.
-/

noncomputable section
namespace Unification.OmegaNetworks.Coloring

variable {h k : ℕ}

def degree (f : Fin (2 ^ h) → Fin (2 ^ k)) (x : Fin (2 ^ h) → Bool) (j : Fin (2 ^ k)) :=
  (Finset.univ.filter fun i => x i = true ∧ f i = j).card

def Regular (S : Finset (Fin (2 ^ k))) (d : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ k))
    (x : Fin (2 ^ h) → Bool) : Prop :=
  (∀ j, degree L x j = if j ∈ S then d else 0) ∧
  (∀ j, degree R x j = if j ∈ S then d else 0)

def halves (h : ℕ) : Fin (2 ^ h) ⊕ Fin (2 ^ h) ≃ Fin (2 ^ (h + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

def join {α : Type} (f g : Fin (2 ^ h) → α) := Sum.elim f g ∘ (halves h).symm

def dummyLabel (S : Finset (Fin (2 ^ k))) (i : Fin (2 ^ h)) : Fin (2 ^ k) :=
  if ha : i.val < S.card then (S.equivFin.symm ⟨i.val, ha⟩).val else 0

def dummy (h : ℕ) : Fin (2 ^ (h + 1)) → Bool := join (fun _ => false) (fun _ => true)

def weights (S : Finset (Fin (2 ^ k))) (d : ℕ) (x : Fin (2 ^ h) → Bool) :=
  join (fun i => if x i then 2 ^ (h + 1) / d else 0)
    (fun i => if i.val < S.card then 2 ^ (h + 1) % d else 0)

def matching (S : Finset (Fin (2 ^ k))) (d : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ k))
    (x : Fin (2 ^ h) → Bool) (i : Fin (2 ^ h)) : Bool :=
  let y := (halve (join L (dummyLabel S)) (join R (dummyLabel S)) (dummy h))^[h + 1]
    (weights S d x)
  decide (y (halves h (.inl i)) = 1)

private theorem sum_halves (m : Fin (2 ^ (h + 1)) → ℕ) :
    ∑ i, m i = ∑ i, m (halves h (.inl i)) + ∑ i, m (halves h (.inr i)) := by
  rw [← (halves h).sum_comp, Fintype.sum_sum_type]

private theorem stock_join (f g : Fin (2 ^ h) → Fin (2 ^ k)) (m : Fin (2 ^ (h + 1)) → ℕ)
    (j : Fin (2 ^ k)) :
    stock (join f g) m j = stock f (fun i => m (halves h (.inl i))) j +
      stock g (fun i => m (halves h (.inr i))) j := by
  simp only [stock, Finset.sum_filter]
  rw [sum_halves]
  simp only [join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

private theorem stock_uniform (f : Fin (2 ^ h) → Fin (2 ^ k)) (x : Fin (2 ^ h) → Bool)
    (a : ℕ) (j : Fin (2 ^ k)) :
    stock f (fun i => if x i then a else 0) j = degree f x j * a := by
  unfold stock degree
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter]
  simp only [and_comm, nsmul_eq_mul, Nat.cast_id]

private theorem dummy_degree (S : Finset (Fin (2 ^ k))) (hs : S.card ≤ 2 ^ h) (j : Fin (2 ^ k)) :
    degree (dummyLabel (h := h) S) (fun i => decide (i.val < S.card)) j =
      if j ∈ S then 1 else 0 := by
  let P := Finset.univ.filter (fun i : Fin (2 ^ h) => i.val < S.card ∧ dummyLabel S i = j)
  suffices P.card = if j ∈ S then 1 else 0 by simpa [P, degree] using this
  by_cases hj : j ∈ S
  · let i := (S.equivFin ⟨j, hj⟩).castLE hs
    have h : P = {i} := by
      ext t
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, he⟩
        rw [dummyLabel, dite_eq_left ht] at he
        have hh : S.equivFin.symm ⟨t.val, ht⟩ = ⟨j, hj⟩ := Subtype.ext he
        exact Fin.ext (congrArg (fun t : Fin S.card => t.val) (S.equivFin.symm_apply_eq.mp hh))
      · rintro rfl
        simp [dummyLabel, i]
    simp [h, hj]
  · have h : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ht, he⟩ := (Finset.mem_filter.mp hi).2
      rw [dummyLabel, dite_eq_left ht] at he
      exact hj (he ▸ (S.equivFin.symm ⟨i.val, ht⟩).property)
    simp [h, hj]

variable {S : Finset (Fin (2 ^ k))} {d : ℕ} {L R : Fin (2 ^ h) → Fin (2 ^ k)} {x : Fin (2 ^ h) → Bool}

private theorem regular_stock (hs : S.card ≤ 2 ^ h)
    (he : ∀ j, degree L x j = if j ∈ S then d else 0) (j : Fin (2 ^ k)) :
    stock (join L (dummyLabel S)) (weights S d x) j = if j ∈ S then 2 ^ (h + 1) else 0 := by
  rw [stock_join]
  simp only [weights, join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  have hg := stock_uniform (dummyLabel (h := h) S) (fun i => decide (i.val < S.card))
    (2 ^ (h + 1) % d) j
  simp only [decide_eq_true_eq, dummy_degree S hs] at hg
  rw [stock_uniform, he, hg]
  by_cases hj : j ∈ S
  · simp only [hj, ite_true, one_mul, Nat.div_add_mod]
  · simp [hj]

private theorem few_dummies (hd : 1 ≤ d) (hs : S.card * d ≤ 2 ^ h) :
    dummyStock (dummy h) (weights S d x) < 2 ^ (h + 1) := by
  rw [dummyStock, Finset.sum_filter, sum_halves]
  simp only [dummy, weights, join, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hb : (Finset.univ.filter fun i : Fin (2 ^ h) => i.val < S.card).card ≤ S.card := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range S.card)
      Fin.val ?_ Fin.val_injective.injOn) (Finset.card_range _).le
    exact fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  exact ((Nat.mul_le_mul hb (Nat.mod_lt _ hd).le).trans hs).trans_lt
    (by rw [pow_succ]; have := Nat.two_pow_pos h; omega)

theorem Regular.matching (he : Regular S d L R x) (hd : 1 ≤ d) (hs : S.card * d ≤ 2 ^ h) :
    Regular S 1 L R (matching S d L R x) ∧ ∀ i, matching S d L R x i = true → x i = true := by
  have sz := (Nat.le_mul_of_pos_right _ hd).trans hs
  let y := (halve (join L (dummyLabel S)) (join R (dummyLabel S)) (dummy h))^[h + 1] (weights S d x)
  obtain ⟨hl, hr, hm, hz⟩ := perfect S (regular_stock sz he.1) (regular_stock sz he.2) (few_dummies hd hs)
  have hz' (i : Fin (2 ^ h)) : y (halves h (.inr i)) = 0 := hz _ (by simp [dummy, join])
  let Y := OmegaNetworks.Coloring.matching S d L R x
  have hy (i) : Y i = true ↔ y (halves h (.inl i)) = 1 := decide_eq_true_iff
  have aux (p : Fin (2 ^ h) → Fin (2 ^ k))
      (hp : ∀ j, stock (join p (dummyLabel S)) y j = if j ∈ S then 1 else 0) (j : Fin (2 ^ k)) :
      degree p Y j = if j ∈ S then 1 else 0 := by
    let m (i) := y (halves h (.inl i))
    have hv (k) : stock p m k = if k ∈ S then 1 else 0 := by
      rw [← hp, stock_join]
      simp [stock, hz', m]
    have hunit : m = (fun i => if Y i then 1 else 0) := by
      funext i
      have hh : m i ≤ stock p m (p i) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
      rw [hv] at hh
      simp only [hy]
      change m i = if m i = 1 then 1 else 0
      split_ifs at * <;> omega
    simpa [hunit, stock_uniform] using hv j
  refine ⟨⟨aux L hl, aux R hr⟩, fun i hi => ?_⟩
  have hc : y (halves h (.inl i)) ≤ weights S d x (halves h (.inl i)) := hm _
  rw [(hy i).mp hi] at hc
  by_contra e
  simp [weights, join, e] at hc

end Unification.OmegaNetworks.Coloring

section
/-! # An exact binary reduction with one additional carry bit per level -/

namespace Unification.OmegaNetworks.Assembly
open Coloring Finset

def total (h k : ℕ) (x : B h → B k) : B (k + h) :=
  ⟨∑ i, (x i).val, by
    have H := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => (x i).isLt)
    simpa [pow_add, mul_comm] using H⟩

private def plus (k : ℕ) (x : B k × B k) : B (k + 1) :=
  ⟨x.1.val + x.2.val, by have := x.1.isLt; have := x.2.isLt; rw [pow_succ]; omega⟩

variable (F : Type) [Field F]

private theorem plus_net (k : ℕ) :
    Circuit F (.pair (.addr k) (.addr k)) (.addr (k + 1)) (plus k) (20000 * (k + 2)) := by
  have t := numeric_extend F k
  have s := (t.par t).comp (numeric_add F (k + 1))
  convert s.mono (n := 20000 * (k + 2)) (by omega) using 1
  funext x
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (plus k x).isLt).symm

private def pairs (h k : ℕ) (x : B (h + 1) → B k) (i : B h) :=
  (x (halves h (.inl i)), x (halves h (.inr i)))

private theorem total_net (h k n : ℕ) (hn : n = k + h) :
    ∃ f : (B h → B k) → B n,
      Circuit F (.vec h (.addr k)) (.addr n) f (2 ^ h * 50000 * (k + 3)) ∧
      ∀ x, (f x).val = ∑ i, (x i).val := by
  induction h generalizing k with
  | zero =>
    simp only [add_zero] at hn
    subst n
    have t := Circuit.project (F := F) (A := .vec 0 (.addr k)) (D := .addr k)
      (f := fun x => x 0) (fun i => (0, i)) (fun _ _ => rfl)
    refine ⟨_, t.mono (by simp; omega), fun x => ?_⟩
    exact (Fin.sum_univ_one (fun i => (x i).val)).symm
  | succ h ih =>
    obtain ⟨f, hf, he⟩ := ih (k + 1) (by omega)
    have t := Circuit.project (F := F) (A := .vec (h + 1) (.addr k))
      (D := .vec h (.pair (.addr k) (.addr k))) (f := pairs h k)
      (fun p => p.2.elim (fun j => (halves h (.inl p.1), j)) (fun j => (halves h (.inr p.1), j)))
      (by rintro x ⟨i, j|j⟩ <;> rfl)
    have s := Circuit.map (A := .pair (.addr k) (.addr k)) (D := .addr (k + 1))
      (fun _ : B h => plus k) (fun _ => plus_net F k)
    refine ⟨_, ((t.comp s).comp hf).mono ?_, fun x => ?_⟩
    · simp only [Format.width_vec, Format.width_pair, Format.width_addr, pow_succ]
      ring_nf
      omega
    · simp only [Function.comp_apply, he, pairs, plus, sum_add_distrib]
      rw [← (halves h).sum_comp (fun i => (x i).val), Fintype.sum_sum_type]

/-- The cost grows linearly with the number of entries for fixed input width. -/
theorem cheap_total (h k : ℕ) :
    Cheap F h k (.vec h (.addr k)) (.addr (k + h)) (total h k) 5 := by
  obtain ⟨f, hf, he⟩ := total_net F h k (k + h) rfl
  have eq : f = total h k := funext fun x => Fin.ext (he x)
  rw [eq] at hf
  refine ⟨_, hf, ?_⟩
  simp only [Format.width_vec, Format.width_addr]
  have hpow : h < 2 ^ h := Nat.lt_pow_self (by decide)
  have hk : k ≤ 2 ^ h * k := Nat.le_mul_of_pos_left _ (by positivity)
  ring_nf at hk ⊢
  omega

end Unification.OmegaNetworks.Assembly
end

/-!
# Electing a common choice from local scores

Rows have short scores even when the number of rows is large.
Accumulate each column along a carry tree before comparing the totals.
Sort with a deterministic tie break by candidate number.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Finset
open scoped Classical

variable {h k d : ℕ}

def rankAt (i : B k) (x : B k → B d) := permutation x (fun _ => true) i

theorem rankAt_le (x : B k → B d) (i j : B k) (hij : i ≤ j) :
    x (rankAt i x) ≤ x (rankAt j x) := by
  have he := Tuple.monotone_sort (fun j => toLex (false, toLex (x j, j))) hij
  change toLex (false, toLex (x (rankAt i x), rankAt i x)) ≤
    toLex (false, toLex (x (rankAt j x), rankAt j x)) at he
  rw [Prod.Lex.toLex_le_toLex] at he
  rcases he with hh | ⟨_, hh⟩
  · exact (lt_irrefl _ hh).elim
  · rw [Prod.Lex.toLex_le_toLex] at hh
    exact hh.elim (fun h => h.le) (fun h => h.1.le)

def elect (i : B k) (x : B k → B h → B d) := rankAt i (fun j => total h d (x j))

theorem elect_min (x : B k → B h → B d) (j : B k) :
    (∑ v, (x (elect ⊥ x) v).val) ≤ ∑ v, (x j v).val := by
  let y i := total h d (x i)
  have hx := rankAt_le y _ ((permutation y (fun _ => true)).symm j) bot_le
  rw [show rankAt _ y = j from (permutation y _).apply_symm_apply j] at hx
  exact hx

theorem elect_max (x : B k → B h → B d) (j : B k) :
    (∑ v, (x j v).val) ≤ ∑ v, (x (elect ⊤ x) v).val := by
  let y i := total h d (x i)
  have hx := rankAt_le y ((permutation y (fun _ => true)).symm j) _ le_top
  rw [show rankAt _ y = j from (permutation y _).apply_symm_apply j] at hx
  exact hx

variable (F : Type) [Field F]

private theorem cheap_rankAt (k d : ℕ) (i : B k) :
    Cheap F k (k + d) (.vec k (.addr d)) (.addr k) (rankAt i) 42 := by
  have addr (m : ℕ) (hm : m ≤ k + d) :
      (Format.vec k (.addr m)).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    simp only [Format.width_vec, Format.width_addr, pow_one]
    gcongr
    omega
  have hv := addr d (by omega)
  have hf : (Format.vec k .bit).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have ho : (Format.addr k).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    rw [Format.width_addr, pow_one]
    exact le_trans (by omega : k ≤ 100 + (k + d)) (Nat.le_mul_of_pos_left _ (by positivity))
  have flags := (Cheap.id F hv).pair (Cheap.const F hv hf (fun _ => true))
  have get := Cheap.project F (A := .vec k (.addr k)) (D := .addr k) (f := fun x => x i) (addr k (by omega)) ho (fun j => (i, j))
    (fun _ _ => rfl)
  exact (flags.comp (cheap_permutation F k d)).comp get

/-- The polynomial in the host address length is incurred just once per
candidate. Per host and candidate the cost only depends on the score width. -/
theorem election (h k d : ℕ) (i : B k) :
    Circuit F (.vec k (.vec h (.addr d))) (.addr k) (elect i)
      (2 ^ k * (2 ^ h * (100 + d) ^ 5 + (100 + (k + (d + h))) ^ 42)) := by
  obtain ⟨m, hm, hm'⟩ := cheap_total F h d
  obtain ⟨n, hn, hn'⟩ := cheap_rankAt F k (d + h) i
  have net := Circuit.map (A := .vec h (.addr d)) (D := .addr (d + h)) (fun _ : B k => total h d)
    (fun _ => hm)
  refine (net.comp hn).mono ?_
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

end Unification.OmegaNetworks.Assembly
end

/-!
# Applying a common weighted table at each occurrence

Carry the graph once per host. A product of the local weights both
rejects invalid choices and withdraws any prescribed scalar factors.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {A D : Format} {u m d h : ℕ} {L : Set (Table F)}

def Fmt.zip (x : (Fmt.rows m d h A).obj × (Format.vec m (.vec h D)).obj) :
    (Fmt.rows m d h (.pair A D)).obj := fun i => ((x.1 i).1, fun j => ((x.1 i).2 j, x.2 i j))

theorem map_zip (hu : 3 ≤ u) :
    Map F u L (.pair (Fmt.rows m d h A) (.vec m (.vec h D))) (Fmt.rows m d h (.pair A D))
      Fmt.zip (12 * (Fmt.rows m d h (.pair A D)).width) := by
  let X := Format.pair (Fmt.rows m d h A) (.vec m (.vec h D))
  let Y := Fmt.rows m d h (.pair A D)
  let pin : Y.pins → X.pins
    | (i, .inl j) => .inl (i, .inl j)
    | (i, .inr (j, .inl k)) => .inl (i, .inr (j, k))
    | (i, .inr (j, .inr k)) => .inr (i, j, k)
  have hp : Circuit F X Y Fmt.zip (X.width + 2 * Y.width) :=
    Circuit.project pin (by rintro x ⟨i, j|⟨j, k|k⟩⟩ <;> rfl)
  have hw : X.width = Y.width := by simp [X, Y, Fmt.rows, mul_add, add_assoc]
  exact (Map.circuit hu hp).mono (by change _ ≤ 12 * Y.width; omega)

variable (f : A.obj → D.obj) (g : A.obj → F)

def Fmt.update (x : (Fmt.rows m d h A).obj) : (Fmt.rows m d h D).obj :=
  fun i => ((x i).1, fun j => f ((x i).2 j))

def Fmt.weight (x : (Fmt.rows m d h A).obj) := ∏ i, ∏ j, g ((x i).2 j)

def updateCost (m d h : ℕ) (A D : Format) := 2 ^ m * (4 * (2 ^ d * m) + 2 ^ h * (1 + A.width + D.width))

def weightTable := lookup F A D (fun x y => if f x = y then g x else 0)

theorem update (hu : 3 ≤ u) (hw : A.width + D.width ≤ u) (hg : weightTable f g ∈ L) :
    Action F u L (Fmt.rows m d h A) (Fmt.rows m d h D) (Fmt.update f) (Fmt.weight g)
      (updateCost m d h A D) := by
  have hk : Action F u L A D f g (1 + A.width + D.width) := Kernel.lookup hw hg
  let P := Format.vec d (.addr m)
  have hP := Action.of_map (Map.circuit (L := L) hu (Circuit.id F P))
  have hb := Action.vec _ _ (fun _ : B h => hk)
  have hr := Action.vec _ _ (fun _ : B m => hP.par hb)
  have hp : P.width = 2 ^ d * m := by simp [P]
  simp only [one_mul, hp] at hr
  exact hr

theorem computes_update (hu : 3 ≤ u) (hw : A.width + D.width ≤ u) (hg : weightTable f g ∈ L)
    (x : I → (Fmt.rows m d h A).obj) :
    Computes F u L (Fmt.rows m d h A) (Fmt.rows m d h D) x
      (Fmt.update f ∘ x) (Fmt.weight g ∘ x) (updateCost m d h A D) :=
  Computes.of_action (update f g hu hw hg) (fun _ => rfl) (fun _ => rfl)

end Unification.OmegaNetworks.Assembly
end

/-!
# Computing a layout from the selected profile tags

Each row presents an activity bit and a short selector. Inactive rows
contribute zero. The comparison is global, but the cost per row depends
only on the size of the profile dictionary.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Side

open Coloring Finset
open scoped Classical

abbrev Entry (a : ℕ) := Format.pair .bit (.addr a)
abbrev Input (n a : ℕ) := Format.vec n (Entry a)

variable {a n t : ℕ} (profile : B a → Fin 8 → ℕ)

def value (col : Bool) (q : (Entry a).obj) :=
  if q.1 then Packing.profileScore col (profile q.2) else 0

def pick (x : (Input n a).obj) : Bool :=
  decide ((∑ i, value profile true (x i)) < ∑ i, value profile false (x i))

/-- Any order and padding of the selected profiles give the same decision. -/
theorem pick_eq_side {I : Type} [Fintype I] (f : I → Fin 8 → ℕ)
    (x : (Input n a).obj) (row : I ↪ B n)
    (active : ∀ i, (x i).1 = true ↔ i ∈ Set.range row)
    (code : ∀ e, profile (x (row e)).2 = f e) :
    pick profile x = Packing.side f := by
  have score (c : Bool) : ∑ i, value profile c (x i) = ∑ e, Packing.profileScore c (f e) := by
    unfold value
    rw [← sum_filter]
    have rows : (univ.filter fun i => (x i).1 = true) = univ.image row := by
      ext i
      simp only [mem_filter_univ, active, mem_image, mem_univ, true_and, Set.mem_range]
    rw [rows, sum_image row.injective.injOn]
    simp only [code]
  simp only [pick, Packing.side, score]

private theorem value_bound (hc : ∀ p, ∑ j, profile p j < 2 ^ t)
    (c : Bool) (q : (Entry a).obj) : value profile c q < 2 ^ t := by
  have he := Packing.score_sum (profile q.2)
  have ht := hc q.2
  unfold value
  split_ifs
  · cases c <;> omega
  · exact Nat.two_pow_pos _

private theorem cheap_row (F : Type) [Field F] (ha : 2 ^ a ≤ t) (f : (Entry a).obj → B t) :
    Cheap F 0 t (Entry a) (.addr t) f 3 := by
  have h : Install.Depends ((Format.addr t).code ∘ f ∘ (Entry a).code.symm) (1 + a) := by
    intro i
    refine ⟨univ, ?_, fun x y he => ?_⟩
    · change (Entry a).width ≤ _
      simp [Entry]
    · rw [funext (fun j => he j (mem_univ _))]
  refine ⟨_, h.bnet F, ?_⟩
  change (Entry a).width + (Format.addr t).width +
    ((Entry a).width + Install.localCost (1 + a) * (Format.addr t).width) ≤ _
  have hat : a ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans ha
  have hp : Install.localCost (1 + a) ≤ 2 * (1 + t) + 32 * t := by
    unfold Install.localCost
    rw [show 1 + a + 1 = a + 1 + 1 by omega, pow_succ, pow_succ]
    omega
  have hs := Nat.mul_le_mul_right t hp
  simp only [Entry, Format.width_pair, Format.width_addr, pow_zero, one_mul]
  rw [Format.width_bit]
  ring_nf at hs ⊢
  omega

private theorem cheap_lt (F : Type) [Field F] (n t : ℕ) :
    Cheap F n t (.pair (.addr (t + n)) (.addr (t + n))) .bit (fun x => decide (x.1 < x.2)) 4 := by
  refine ⟨_, numeric_lt F _, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  have hn := Nat.lt_pow_self (n := n) (by decide : 1 < 2)
  have ht := Nat.le_mul_of_pos_left t (Nat.two_pow_pos n)
  rw [Format.width_bit]
  ring_nf at ht ⊢
  omega

theorem cheap_pick (F : Type) [Field F] (n t : ℕ) (ha : 2 ^ a ≤ t)
    (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Cheap F n t (Input n a) .bit (pick profile) 8 := by
  let score c q : B t := ⟨value profile c q, value_bound profile hc c q⟩
  have sum (c : Bool) : Cheap F n t (Input n a) (.addr (t + n))
      (fun x => total n t (fun i => score c (x i))) 6 :=
    (Cheap.map (A := Entry a) (D := .addr t) (h := n) (fun _ => score c)
      (fun _ => cheap_row F ha (score c))).comp (cheap_total F n t)
  exact ((sum true).pair (sum false)).comp (cheap_lt F n t)

theorem map_pick (F : Type) [Field F] {u : ℕ} (hu : 3 ≤ u) (L : Set (Table F))
    (n t : ℕ) (ha : 2 ^ a ≤ t) (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Map F u L (Input n a) .bit (pick profile) (4 * (2 ^ n * (100 + t) ^ 8)) := by
  obtain ⟨m, hm, hbound⟩ := cheap_pick profile F n t ha hc
  exact (Map.circuit hu hm).mono (by omega)

end Unification.OmegaNetworks.Assembly.Side
end

/-!
# Computing the global layout from short local records

At each host, pair the mask with one selector per row. Inactive
positions can contain arbitrary data and are normalized to zero.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Side

open Coloring

abbrev Tagged (d h e k ℓ a : ℕ) := Format.pair (Match.Input d h e k ℓ) (.vec (h + e) (.addr a))

variable {m d h e k ℓ n a t : ℕ}

def clean (x : (Entry a).obj) : (Entry a).obj := (x.1, if x.1 then x.2 else 0)

def collect (x : (Tagged d h e k ℓ a).obj) : (Input (h + e) a).obj :=
  fun i => clean ((Match.rows x.1).control.1 i, x.2 i)

def extract (x : B m → (Tagged d h e k ℓ a).obj) : (Input (m + (h + e)) a).obj :=
  fun i => collect (x (Match.rowIndex m (h + e) i).1) (Match.rowIndex m (h + e) i).2

variable (F : Type) [Field F]

private theorem cheap_clean (ha : a ≤ t) : Cheap F 0 t (Entry a) (Entry a) clean 10 := by
  have hw : (Entry a).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
    rw [Format.width_pair, Format.width_bit, Format.width_addr]
    simp only [pow_zero, one_mul, pow_one]; omega
  have hv : (Format.addr a).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
    rw [Format.width_addr]; simp only [pow_zero, one_mul, pow_one]; omega
  have x := Cheap.id F hw
  have z := Cheap.const F hw hv (0 : B a)
  have y := ((x.snd.pair z).pair x.fst).comp ((cheap_select F a).widen ha)
  exact (x.fst.pair y).mono (by decide)

private theorem cheap_tag {A D V : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F n t A D f c) (hv : V.width ≤ 2 ^ n * (100 + t)) :
    Cheap F n t (.pair A V) (.pair D V) (fun x => (f x.1, x.2)) (c + 2) := by
  obtain ⟨p, hp, hb⟩ := hf.mono (d := c + 1) (by omega)
  have hh : V.width ≤ 2 ^ n * (100 + t) ^ (c + 1) := by
    apply hv.trans
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨_, hp.par (Circuit.id F V), ?_⟩
  rw [Format.width_pair, Format.width_pair]
  have ht : 4 * (2 ^ n * (100 + t) ^ (c + 1)) ≤ 2 ^ n * (100 + t) ^ (c + 2) := by
    rw [mul_comm 4, show c + 2 = (c + 1) + 1 by omega, pow_succ (100 + t) (c + 1), ← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem cheap_collect (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : a ≤ t) :
    Cheap F (h + e) t (Tagged d h e k ℓ a) (Input (h + e) a) collect 156 := by
  have mask := (Match.cheap_match F d h e k ℓ t ht hk hd).fst
  have hv : (Format.vec (h + e) (.addr a)).width ≤ 2 ^ (h + e) * (100 + t) := by
    rw [Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ (by omega)
  have tag := (cheap_tag F mask hv).zip
  exact (tag.comp (Cheap.map (A := Entry a) (D := Entry a) (h := h + e)
    (fun _ => clean) (fun _ => cheap_clean F ha))).mono (by decide)

private theorem batch {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F n t A D f c) :
    Cheap F (m + n) t (.vec m A) (.vec m D) (fun x i => f (x i)) c := by
  obtain ⟨p, hp, hb⟩ := hf
  refine ⟨_, Circuit.map _ (fun _ : B m => hp), ?_⟩
  simpa only [Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ m) hb

private theorem flatten (A : Format) (hw : A.width ≤ 100 + t) :
    Cheap F (m + n) t (.vec m (.vec n A)) (.vec (m + n) A)
      (fun x i => x (Match.rowIndex m n i).1 (Match.rowIndex m n i).2) 2 := by
  have hb : (Format.vec (m + n) A).width ≤ 2 ^ (m + n) * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ hw
  have he : (Format.vec m (.vec n A)).width = (Format.vec (m + n) A).width := by
    simp only [Format.width_vec, pow_add, mul_assoc]
  exact Cheap.project F (he.le.trans hb) hb
    (fun i => ((Match.rowIndex m n i.1).1, (Match.rowIndex m n i.1).2, i.2)) (fun _ _ => rfl)

theorem cheap_extract (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : a ≤ t) :
    Cheap F (m + (h + e)) t (.vec m (Tagged d h e k ℓ a)) (Input (m + (h + e)) a) extract 157 := by
  have hw : (Entry a).width ≤ 100 + t := by
    rw [Format.width_pair, Format.width_bit, Format.width_addr]
    omega
  exact ((batch F (m := m) (cheap_collect F ht hk hd ha)).comp
    (flatten F (Entry a) (m := m) (n := h + e) hw)).mono (by decide)

theorem map_layout {u : ℕ} (hu : 3 ≤ u) (L : Set (Table F)) (profile : B a → Fin 8 → ℕ)
    (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : 2 ^ a ≤ t) (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Map F u L (.vec m (Tagged d h e k ℓ a)) .bit (pick profile ∘ extract)
      (4 * (2 ^ (m + (h + e)) * (100 + t) ^ 158)) := by
  have hat : a ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans ha
  obtain ⟨s, hs, hb⟩ := (cheap_extract F (m := m) ht hk hd hat).comp
    (cheap_pick profile F _ t ha hc)
  exact (Map.circuit hu hs).mono (Nat.mul_le_mul_left 4 ((Nat.le_add_left _ _).trans hb))

end Unification.OmegaNetworks.Assembly.Side
end

section
/-! # Selecting one marked stub at each block -/

namespace Unification.OmegaNetworks.Assembly.Match
open Coloring
variable {h e t : ℕ}

private abbrev orderMask (x : B e → Bool) := permutation (fun _ => (0 : B 0)) x

def pick (x : B e → Bool) := orderMask x 0

theorem pick_marked (x : B e → Bool) (h : ∃ i, x i = true) : x (pick x) = true := by
  obtain ⟨i, hi⟩ := h
  let σ := orderMask x
  have he := Tuple.monotone_sort (fun j => toLex (!x j, toLex ((0 : B 0), j)))
    (show 0 ≤ σ.symm i from bot_le)
  change toLex (!x (σ 0), toLex ((0 : B 0), σ 0)) ≤
    toLex (!x (σ (σ.symm i)), toLex ((0 : B 0), σ (σ.symm i))) at he
  rw [Equiv.apply_symm_apply, hi, Prod.Lex.toLex_le_toLex] at he
  change x (σ 0) = true
  cases h : x (σ 0) <;> simp [h] at he ⊢
  exact absurd he (by decide)

variable (F : Type) [Field F]

private theorem bit_width (h t : ℕ) : (Format.vec h .bit).width ≤ 2 ^ h * (100 + t) ^ 1 := by
  rw [Format.width_vec, Format.width_bit, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem cheap_orderMask (he : e ≤ t) :
    Cheap F e t (.vec e .bit) (Perm e) (fun x => ⇑(orderMask x)) 42 := by
  have hw := bit_width e t
  have hk := column_width e (Nat.zero_le t)
  have flags := (Cheap.const F hw hk (fun _ => 0)).pair (Cheap.id F hw)
  exact (flags.comp ((cheap_permutation F e 0).widen he)).mono (by decide)

private theorem cheap_pick (he : e ≤ t) (A : Format) (ha : A.width ≤ t) :
    Cheap F e t (.pair (.vec e .bit) (.vec e A)) A (fun x => x.2 (pick x.1)) 47 := by
  have hv : (Format.vec e A).width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]; exact Nat.mul_le_mul_left _ (by omega)
  have hw : (Format.pair (.vec e .bit) (.vec e A)).width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₀ : A.width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_vec] at hv
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hv
  have head : Cheap F e t (.vec e A) A (fun x => x 0) 2 :=
    Cheap.project F hv h₀ (fun i => (0, i)) (fun _ _ => rfl)
  have x := Cheap.id F hw
  have gather := (x.snd.pair (x.fst.comp (cheap_orderMask F he))).comp (Cheap.lookup F e t A he ha)
  exact (gather.comp head).mono (by decide)

private theorem copies {A D : Format} {f : A.obj → D.obj} {n : ℕ}
    (hf : Cheap F e t A D f n) (h : ℕ) :
    Cheap F (h + e) t (.vec h A) (.vec h D) (fun x i => f (x i)) n := by
  obtain ⟨m, hm, hb⟩ := hf
  refine ⟨_, Circuit.map (fun _ => f) (fun _ => hm), ?_⟩
  simpa only [Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ h) hb

noncomputable def sampleRow (x : B (h + e) → Bool) (i : B h) :=
  (rowIndex h e).symm (i, pick (fun j => x ((rowIndex h e).symm (i, j))))

theorem sampleRow_block (x : B (h + e) → Bool) (i : B h) : (rowIndex h e (sampleRow x i)).1 = i := by
  simp [sampleRow]

theorem sampleRow_marked (x : B (h + e) → Bool) {i : B (h + e)} (hi : x i = true) :
    x (sampleRow x (rowIndex h e i).1) = true := by
  unfold sampleRow
  apply pick_marked (fun j => x ((rowIndex h e).symm ((rowIndex h e i).1, j)))
  exact ⟨(rowIndex h e i).2, by simpa using hi⟩

theorem cheap_sample (he : e ≤ t) (A : Format) (ha : A.width ≤ t) :
    Cheap F (h + e) t (.pair (.vec (h + e) .bit) (.vec (h + e) A)) (.vec h A)
      (fun x i => x.2 (sampleRow x.1 i)) 48 := by
  let L := Format.pair (.vec (h + e) .bit) (.vec (h + e) A)
  let R := Format.vec h (.pair (.vec e .bit) (.vec e A))
  have hl : L.width ≤ 2 ^ (h + e) * (100 + t) ^ 1 := by
    unfold L
    rw [Format.width_pair, Format.width_vec, Format.width_vec, Format.width_bit, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have hr : R.width ≤ 2 ^ (h + e) * (100 + t) ^ 1 := by
    refine le_trans ?_ hl
    simp only [L, R, Format.width_vec, Format.width_pair, pow_add, mul_add, mul_assoc]
    exact le_rfl
  have prep : Cheap F (h + e) t L R (fun x i =>
      (fun j => x.1 ((rowIndex h e).symm (i, j)), fun j => x.2 ((rowIndex h e).symm (i, j)))) 2 := by
    apply Cheap.project F hl hr (fun p => Sum.elim
      (fun q => .inl ((rowIndex h e).symm (p.1, q.1), q.2))
      (fun q => .inr ((rowIndex h e).symm (p.1, q.1), q.2)) p.2)
    rintro x ⟨i, j|j⟩ <;> rfl
  exact (prep.comp (copies F (cheap_pick F he A ha) h)).mono (by decide)

end Unification.OmegaNetworks.Assembly.Match
end

section
/-! # Concatenating the high and low parts of a row address -/

namespace Unification.OmegaNetworks.Assembly.Match

open Coloring Control Transcript.Messages

private theorem append_value (a b : ℕ) (x : Val (word a)) (y : Val (word b)) :
    Lookup.value (a + b) (appendWord a b y x) = Lookup.value b y + 2 ^ b * Lookup.value a x := by
  induction b with
  | zero => simp [appendWord, Lookup.value]
  | succ b ih =>
    change y.1.toNat + 2 * Lookup.value (a + b) (appendWord a b y.2 x) =
      y.1.toNat + 2 * Lookup.value b y.2 + 2 ^ (b + 1) * Lookup.value a x
    rw [ih]
    ring

private theorem append_wire (a b : ℕ) :
    Rewire (.pair (word b) (word a)) (word (a + b)) (fun x => appendWord a b x.1 x.2) := by
  induction b with
  | zero => exact (Rewire.swap _ _).comp (.unit _)
  | succ b ih => exact (Rewire.assoc _ _ _).comp ((Rewire.id .bit).par ih)

theorem append_address (F : Type) [Field F] (a b : ℕ) :
    Circuit F (.pair (.addr a) (.addr b)) (.addr (a + b)) (rowIndex a b).symm (a + b) := by
  have h := (DNet.id F (word (a + b))).pre ((Rewire.swap _ _).comp (append_wire a b))
  rw [wd_word] at h
  refine Circuit.of_dnet (.refl _) (.refl _) h (fun x => ?_)
  simp only [Equiv.coe_refl, Function.comp_id]
  have he : (Format.pair (.addr a) (.addr b)).code.symm (bits (.pair (word a) (word b)) x) =
      (index a x.1, index b x.2) := Prod.ext (decode_addr a x.1) (decode_addr b x.2)
  rw [he, ← code_addr]
  congr 1
  exact Fin.ext (append_value a b x.1 x.2)

/-- Each bit of the concatenation is a fixed bit of one input address. -/
theorem append_pin (a b : ℕ) (i : slots (word (a + b))) :
    ∃ k : slots (word a) ⊕ slots (word b), ∀ x y,
      (Format.addr (a + b)).code ((rowIndex a b).symm (x, y)) i =
        Sum.elim ((Format.addr a).code x) ((Format.addr b).code y) k := by
  obtain ⟨e, he⟩ := ((Rewire.swap _ _).comp (append_wire a b)).reindex_exists
  refine ⟨e i, fun x y => ?_⟩
  obtain ⟨r, rfl⟩ := (index a).surjective x
  obtain ⟨s, rfl⟩ := (index b).surjective y
  have hp : index (a + b) (appendWord a b s r) = (rowIndex a b).symm (index a r, index b s) :=
    Fin.ext (append_value a b r s)
  rw [← hp, code_addr, code_addr, code_addr,
    show appendWord a b s r = reindex e (r, s) from congrFun he (r, s), bits_reindex]
  cases e i <;> rfl

end Unification.OmegaNetworks.Assembly.Match
end

/-!
# Simultaneous expansion of host neighborhoods

For one fixed walk use one batched indirect read per step. Add the
costs before estimating the degree, so the exponent of the overhead
is independent of the walk length.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Neighborhood
open Coloring

variable (F : Type) [Field F] {m d q t : ℕ}

theorem width (hm : m ≤ t) (hd : 2 ^ d ≤ t) :
    (Rows m d).width ≤ 2 ^ m * (100 + t) ^ 2 := by
  simp only [Rows, Format.width_vec, Format.width_addr]
  apply Nat.mul_le_mul_left
  nlinarith only [Nat.mul_le_mul hd hm]

private theorem perm_width (hm : m ≤ t) :
    (Perm m).width ≤ 2 ^ m * (100 + t) ^ 2 := by
  simp only [Perm, Format.width_vec, Format.width_addr]
  apply Nat.mul_le_mul_left
  nlinarith

theorem column (hm : m ≤ t) (hd : 2 ^ d ≤ t) (i : B d) :
    Cheap F m t (Rows m d) (Perm m) (fun g x => g x i) 3 := by
  exact Cheap.project F (width hm hd) (perm_width hm) (fun z => (z.1, i, z.2)) fun _ _ => rfl

private theorem walk_cost (hm : m ≤ t) (hd : 2 ^ d ≤ t) (r : ℕ) (hr : r ≤ t) (w : Walk d r) :
    Cheap F m t (Rows m d) (Perm m) (fun g => run g r w) 10 := by
  let c := 2 ^ m * (100 + t) ^ 8
  have col (i : B d) : Cheap F m t (Rows m d) (Perm m) (fun g x => g x i) 8 :=
    (column F hm hd i).mono (by decide)
  obtain ⟨_, _, hc⟩ := col 0
  have hw : (Rows m d).width + (Perm m).width ≤ c := by unfold c; omega
  have bound {A D : Format} {f : A.obj → D.obj} (k : Cheap F m t A D f 8) :
      Circuit F A D f c := by
    obtain ⟨_, hk, hc⟩ := k
    exact hk.mono (by unfold c; omega)
  have get := bound (Cheap.lookup F m t (.addr m) hm (by simpa))
  have aux (a : ℕ) (l : Walk d a) :
      Circuit F (Rows m d) (Perm m) (fun g => run g a l) ((1 + 7 * a) * c) := by
    induction a with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, Nat.one_mul]
      exact bound ((Cheap.const F (width hm hd) (perm_width hm) id).mono (by decide))
    | succ a ih =>
      obtain ⟨_|i, l⟩ := l
      · exact (ih l).mono (by gcongr; omega)
      · refine (((ih l).pair (bound (col i))).comp get).mono ?_
        rw [show (1 + 7 * (a + 1)) * c = (1 + 7 * a) * c + 7 * c by ring]
        omega
  refine ⟨_, aux r w, ?_⟩
  calc
    _ ≤ c + (1 + 7 * r) * c := Nat.add_le_add_right hw _
    _ = c * (2 + 7 * r) := by ring
    _ ≤ c * (100 + t) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by unfold c; rw [mul_assoc, ← pow_add]

private theorem dedup_cheap (ht : q + m ≤ t) (hq : 2 ^ q ≤ t) (x : B m) :
    Cheap F 0 t (Column q m) (Column q m) (dedup x) 120 := by
  have hm : m ≤ t := by omega
  have hj : q ≤ t := by omega
  have a := column_width q hm
  have b := column_width q hj
  have first := (cheap_first F q m).widen ht
  have mask := (first.pair (Cheap.const F a b id)).zip.comp
    (Cheap.map _ (fun _ => cheap_eq F hj))
  have pair := ((Cheap.id F a).pair (Cheap.const F a a (fun _ => x))).zip
  have pick := (pair.pair mask).zip.comp (Cheap.map _ (fun _ => (cheap_select F m).widen hm))
  have h : Cheap F q t (Column q m) (Column q m) (dedup x) 119 := by
    convert pick.mono (d := 119) (by decide) using 1
    funext a i
    simp [dedup]
  obtain ⟨s, hs, hc⟩ := h
  refine ⟨s, hs, hc.trans ?_⟩
  rw [pow_zero, one_mul, show (100 + t) ^ 120 = (100 + t) * (100 + t) ^ 119 from pow_succ' _ _]
  exact Nat.mul_le_mul_right _ (by omega)

theorem cheap_walks (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Rows m ((d + 1) * r)) (walks r) 20 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have ht : q + m ≤ t := by have := Nat.lt_pow_self (n := q) (by decide : 1 < 2); omega
  have hr' : r ≤ t := (Nat.le_mul_of_pos_left r (by omega : 0 < d + 1)).trans (by omega)
  have all := Cheap.share _ (fun i => walk_cost F hm hd r hr' (path d r i)) hq
  have a : (Format.vec q (Perm m)).width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simpa only [Rows, Perm, Format.width_vec, mul_left_comm (2 ^ q)] using width hm hq
  have transpose : Cheap F m t (.vec q (Perm m)) (Rows m q) (fun g i j => g j i) 3 :=
    Cheap.project F a (width hm hq) (fun z => (z.2.1, z.1, z.2.2)) fun _ _ => rfl
  exact (all.comp transpose).mono (by decide)

theorem cheap (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Rows m ((d + 1) * r)) (expand r) 200 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have ht : q + m ≤ t := by have := Nat.lt_pow_self (n := q) (by decide : 1 < 2); omega
  exact ((cheap_walks F m d r hr).comp (Cheap.map _ (dedup_cheap F ht hq))).mono (by decide)

end Unification.OmegaNetworks.Assembly.Neighborhood
end

/-!
# Neighborhood expansion without replicating long names at each block
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring

variable {F : Type} [Field F] {I : Type*} {A : Format} {u m d h v n : ℕ}
  {L : Set (Table F)} (r : ℕ)

local notation "q" => ((d + 1) * r)
local notation "Data" => (Format.vec h A)
local notation "Old" => (Fmt.rows m d h A)
local notation "New" => (Fmt.rows m d h (Format.vec q A))
local notation "Names" => (Neighborhood.Rows m d)
local notation "Bank" => (Fmt.bank m q Data)
local notation "Views" => (Format.vec m (Format.vec q Data))

def Fmt.expand (x : (Old).obj) : (New).obj :=
  fun i => ((x i).1, fun b j => (x (Neighborhood.expand r (fun k => (x k).1) i j)).2 b)

private def rebank (x : (Old).obj) : (Bank).obj :=
  fun i => (Neighborhood.expand r (fun k => (x k).1) i, (x i).2)

private theorem prepare (hr : 0 < r) :
    Circuit F Old (.pair Names Bank) (fun x => (fun i => (x i).1, rebank r x))
      (40 * ((Old).width + 2 ^ m * (100 + (m + 2 ^ q)) ^ 200)) := by
  let E := Neighborhood.Rows m q
  let D := Format.vec m Data
  have a : Circuit F Old Names (fun x i => (x i).1) ((Old).width + 2 * (Names).width) :=
    Circuit.project (fun x => (x.1, .inl x.2)) (fun _ _ => rfl)
  have b : Circuit F Old D (fun x i => (x i).2) ((Old).width + 2 * D.width) :=
    Circuit.project (fun x => (x.1, .inr x.2)) (fun _ _ => rfl)
  have zip : Circuit F (.pair E D) Bank (fun x i => (x.1 i, x.2 i))
      ((E.pair D).width + 2 * (Bank).width) :=
    Circuit.project (Equiv.prodSumDistrib _ _ _) (by rintro x ⟨i, j|j⟩ <;> rfl)
  obtain ⟨s, hs, h⟩ := Neighborhood.cheap F m d r hr
  have hX : (Old).width = (Names).width + D.width := by
    simp only [Fmt.rows, D, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  have hB : (Bank).width = E.width + D.width := by
    simp only [Fmt.bank, E, D, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  change (Names).width + E.width + s ≤ _ at h
  refine (a.pair (((a.comp hs).pair b).comp zip)).mono ?_
  rw [Format.width_pair]
  omega

private def receive (x : (Format.pair Names Views).obj) : (New).obj :=
  fun i => (x.1 i, fun b j => x.2 i j b)

private theorem receive_circuit : Circuit F (.pair Names Views) New (receive r)
    ((Format.pair Names Views).width + 2 * (New).width) := by
  let e (i : (New).pins) : (Format.pair Names Views).pins :=
    i.2.elim (fun j => .inl (i.1, j)) (fun j => .inr (i.1, j.2.1, j.1, j.2.2))
  exact Circuit.project e (by rintro x ⟨i, j|j⟩ <;> rfl)

def expandCost (m d h r v n : ℕ) (A : Format) :=
  200 * ((Fmt.rows m d h A).width + (Fmt.rows m d h (.vec ((d + 1) * r) A)).width +
    2 ^ m * (100 + (m + 2 ^ ((d + 1) * r))) ^ 200) + gatherCost m ((d + 1) * r) v n

theorem computes_expand (hu : 3 ≤ u) (hr : 0 < r) (ht : Access F u L (m + q) v n)
    (hv : (Data).width ≤ v) (X : I → (Old).obj) (hx : ∀ i, Fmt.Reciprocal Data (X i)) :
    Computes F u L Old New X (fun i => Fmt.expand r (X i)) (fun _ => 1)
      (expandCost m d h r v n A) := by
  have pre := Computes.of_map (L := L) (x := X) (Map.circuit hu
    (prepare (F := F) (m := m) (d := d) (h := h) (A := A) r hr)) (fun _ => rfl)
  have hget := gather_neighbors (L := L) Data hu ht hv (fun i => rebank r (X i))
    (fun i => Neighborhood.reciprocal (hx i) r (fun j => (X i j).2))
  have keep := Computes.of_map (L := L) (x := fun i j => (X i j).1)
    (Map.circuit hu (Circuit.id F Names)) (fun _ => rfl)
  have xy := pre.comp (keep.par hget)
  have hpost := xy.comp (Computes.of_map (Map.circuit hu (receive_circuit r)) (fun _ => rfl))
  simp only [mul_one] at hpost
  refine hpost.mono ?_
  have hN : (New).width = (Names).width + (Views).width := by
    simp only [Fmt.rows, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
    rw [mul_left_comm (2 ^ h)]
  unfold expandCost
  rw [Format.width_pair]
  omega

end Unification.OmegaNetworks.Assembly
end

/-!
# Short adjacency masks

Each entry compares a neighbor of a listed host against a second
listed host. Batched reads pay for the long addresses only while
preparing the masks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Neighborhood
open Coloring

abbrev Mask (m q d : ℕ) := Format.vec m (.vec q (.vec d (.vec q .bit)))

variable {m q d t : ℕ}

def maskRows (u : B m → B q → B m) (g : B m → B d → B m) (x : B m)
    (i : B q) (j : B d) (k : B q) := decide (g (u x i) j = u x k)

def mask (r : ℕ) (g : B m → B d → B m) := maskRows (expand r g) g

variable (F : Type) [Field F]

theorem cheap_maskRows (hm : m ≤ t) (hq : 2 ^ q ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F m t (.pair (Rows m q) (Rows m d)) (Mask m q d)
      (fun x => maskRows x.1 x.2) 24 := by
  let A := Format.pair (Rows m q) (Rows m d)
  have ha : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    have h := Nat.add_le_add (width hm hq) (width hm hd)
    rw [← Format.width_pair, ← mul_add] at h
    apply h.trans
    apply Nat.mul_le_mul_left
    ring_nf
    omega
  have base := Cheap.id F ha
  have col (i : B q) := base.fst.comp (column F hm hq i)
  have atHost (j : B d) := base.snd.comp (column F hm hd j)
  have get := Cheap.lookup F m t (.addr m) hm (by simpa)
  have bit (i : B q) (j : B d) (k : B q) :
      Cheap F m t A (.vec m .bit) (fun a x => maskRows a.1 a.2 x i j k) 14 := by
    have name := ((atHost j).pair (col i)).comp get
    exact ((name.pair (col k)).zip.comp (Cheap.map _ (fun _ => cheap_eq F hm))).mono (by decide)
  have all := Cheap.share _ (fun i => Cheap.share _ (fun j => Cheap.share _ (bit i j) hq) hd) hq
  let D := Format.vec q (.vec d (.vec q (.vec m .bit)))
  have hw : (Mask m q d).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Mask, Format.width_vec]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (t * t) := Nat.mul_le_mul hq (Nat.mul_le_mul hd hq)
      _ ≤ _ := by ring_nf; omega
  have he : D.width = (Mask m q d).width := by
    simp only [D, Mask, Format.width_vec]
    ring
  have reorder : Cheap F m t D (Mask m q d) (fun a x i j k => a i j k x) 4 :=
    Cheap.project F (he.le.trans hw) hw (fun z => (z.2.1, z.2.2.1, z.2.2.2.1, z.1, z.2.2.2.2))
      fun _ _ => rfl
  exact (all.comp reorder).mono (by decide)

theorem cheap_mask (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Mask m ((d + 1) * r) d) (mask r) 220 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have args := (cheap F m d r hr).pair (Cheap.id F (width hm hd))
  exact (args.comp (cheap_maskRows F hm hq hd)).mono (by decide)

end Unification.OmegaNetworks.Assembly.Neighborhood
end

/-!
# Weighted updates on two nested neighborhoods

Use one lookup table shared at every occurrence. Expanded views
are temporary; only the output records and original host graph
are carried across the stage boundary.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {A C D : Format} {m d h u r t v n v' n' : ℕ}
  {L : Set (Table F)}

abbrev Fmt.view (d r : ℕ) (A : Format) := Format.vec ((d + 1) * r) A
abbrev Fmt.wave (d r t : ℕ) (A C : Format) := view d t (view d r (A.pair C))
abbrev Fmt.waveIn (m d h : ℕ) (A C : Format) := (rows m d h A).pair (.vec m (.vec h C))

def Fmt.around (r t : ℕ) (x : (waveIn m d h A C).obj) :
    (rows m d h (wave d r t A C)).obj := expand t (expand r (zip x))

def waveCost (m d h r t v n v' n' : ℕ) (A C D : Format) :=
  12 * (Fmt.rows m d h (A.pair C)).width + expandCost m d h r v n (A.pair C) +
    expandCost m d h t v' n' (Fmt.view d r (A.pair C)) + updateCost m d h (Fmt.wave d r t A C) D

theorem computes_wave (hu : 3 ≤ u) (hr : 0 < r) (ht : 0 < t)
    (h₁ : Access F u L (m + (d + 1) * r) v n) (h₂ : Access F u L (m + (d + 1) * t) v' n')
    (hv : (Format.vec h (A.pair C)).width ≤ v)
    (hv' : (Format.vec h (Fmt.view d r (A.pair C))).width ≤ v')
    (f : (Fmt.wave d r t A C).obj → D.obj) (g : (Fmt.wave d r t A C).obj → F)
    (hw : (Fmt.wave d r t A C).width + D.width ≤ u) (hg : weightTable f g ∈ L)
    (X : I → (Fmt.waveIn m d h A C).obj) (hx : ∀ i, Fmt.Reciprocal (.vec h A) (X i).1) :
    Computes F u L (Fmt.waveIn m d h A C) (Fmt.rows m d h D)
      X (fun i => Fmt.update f (Fmt.around r t (X i))) (fun i => Fmt.weight g (Fmt.around r t (X i)))
      (waveCost m d h r t v n v' n' A C D) := by
  have p := Computes.of_map (L := L) (x := X)
    (map_zip (m := m) (d := d) (h := h) (A := A) (D := C) hu) (fun _ => rfl)
  have q := computes_expand (L := L) r hu hr h₁ hv (fun i => Fmt.zip (X i)) hx
  have w := computes_expand (L := L) t hu ht h₂ hv' (fun i => Fmt.expand r (Fmt.zip (X i))) hx
  have a := computes_update f g hu hw hg (fun i => Fmt.around r t (X i))
  have out := ((p.comp q).comp w).comp a
  simp only [one_mul, Function.comp_def] at out
  exact out

end Unification.OmegaNetworks.Assembly
end

/-!
# Representing a diagram by short records

A local port bijection may change the order of the arguments of a
table. The table in the decoding menu reads the reordered arguments.
Only the normalized spans are required to align at both ends.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (S : Scheme F) (r : S.format.obj) (G : Diagram F x y)

structure Seating where
  vertex : G.V ↪ S.Vtx
  pin : ∀ v, G.Port v ≃ S.LocalPin r (vertex v)
  cover : ∀ p : S.Pin r, ∃ v, vertex v = p.1.1
  sample : ∀ v t, S.table r (vertex v) t = Transcript.sample (G.table v) (t ∘ pin v)
  vacant : ∀ v ∉ Set.range vertex, ∀ t, S.table r v t = 1

variable {S r G}

namespace Seating
variable (a : S.Seating r G)

def atPin (i : Σ v, G.Port v) := S.port r (a.vertex i.1) (a.pin i.1 i.2)

theorem atPin_bijective : Function.Bijective a.atPin := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have h' : v = w := a.vertex.injective (congrArg (fun p => p.1.1) h)
    subst w
    have hs : (a.pin v i).1 = (a.pin v j).1 := congrArg (fun p => p.1.2) h
    have hn : (a.pin v i).2.val = (a.pin v j).2.val := congrArg (fun p => p.2.val) h
    have ht : a.pin v i = a.pin v j :=
      Sigma.ext hs ((Fin.heq_ext_iff (congrArg (fun z => S.width r (a.vertex v, z)) hs)).mpr hn)
    rw [(a.pin v).injective ht]
  · rintro ⟨⟨v, j⟩, i⟩
    obtain ⟨u, hu⟩ := a.cover ⟨(v, j), i⟩
    change a.vertex u = v at hu
    subst v
    refine ⟨⟨u, (a.pin u).symm ⟨j, i⟩⟩, ?_⟩
    simp only [atPin, Equiv.apply_symm_apply]
    rfl

def ends : G.End ≃ S.Pin r := G.portEquiv.symm.trans (Equiv.ofBijective a.atPin a.atPin_bijective)

theorem ends_at (v : G.V) (p : G.Port v) :
    a.ends (G.portEquiv ⟨v, p⟩) = S.port r (a.vertex v) (a.pin v p) := by
  simp [ends, atPin]

end Seating

variable (S r G)

structure Presentation extends Seating S r G where
  proper : S.Proper r
  internal : ∀ e : G.E, S.Joins r (toSeating.ends (.inl (.inr e))) (toSeating.ends (.inr (.inr e)))
  input : ∀ i : slots x, S.peer r (toSeating.ends (.inl (.inl i))).1 = none
  output : ∀ i : slots y, S.peer r (toSeating.ends (.inr (.inl i))).1 = none

end Unification.OmegaNetworks.Assembly.Scheme
end

/-!
# Evaluating an ordered-span presentation

The extension of each internal assignment to all the pins is unique.
The proof includes loops and empty stations and does not divide by
the number of possible encodings.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {a b c : S.Pin r}

theorem Joins.symm (h : S.Joins r a b) (p : S.Proper r) : S.Joins r b a :=
  ⟨(p _ _ h.1).1, h.2.symm⟩

theorem Joins.unique (h : S.Joins r a b) (k : S.Joins r a c) : b = c := by
  have he := Option.some.inj (h.1.symm.trans k.1)
  exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr (h.2.symm.trans k.2))

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
  (u : Val x) (v : Val y)

def read (z : G.E → Bool) : S.Pin r → Bool :=
  Sum.elim (Sum.elim (bits x u) z) (Sum.elim (bits y v) z) ∘ p.toSeating.ends.symm

theorem read_end (z : G.E → Bool) (t : G.End) :
    p.read u v z (p.toSeating.ends t) = Sum.elim (Sum.elim (bits x u) z) (Sum.elim (bits y v) z) t := by
  simp only [read, Function.comp_apply, Equiv.symm_apply_apply]

def exterior (q : S.exposed r) := p.read u v (fun _ => false) q.val

theorem read_agrees (z : G.E → Bool) : S.Agrees r (p.exterior u v) (p.read u v z) := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective q
    change p.read u v z (p.toSeating.ends t) = p.read u v _ (p.toSeating.ends t)
    rw [read_end, read_end]
    rcases t with (i|e)|(i|e)
    · rfl
    · rw [(p.internal e).1] at h
      contradiction
    · rfl
    · rw [((p.internal e).symm p.proper).1] at h
      contradiction
  · intro q t h
    obtain ⟨i, rfl⟩ := p.toSeating.ends.surjective q
    rcases i with (i|e)|(i|e)
    · exact (by simpa [p.input i] using h.1 : False).elim
    · rw [h.unique (p.internal e), read_end, read_end]
      rfl
    · exact (by simpa [p.output i] using h.1 : False).elim
    · rw [h.unique ((p.internal e).symm p.proper), read_end, read_end]
      rfl

theorem read_injective : Function.Injective (p.read u v) := by
  intro z w h
  funext e
  have he := congrFun h (p.toSeating.ends (.inl (.inr e)))
  simpa only [read_end, Sum.elim_inl, Sum.elim_inr] using he

theorem read_surjective (w : S.Pin r → Bool) (hw : S.Agrees r (p.exterior u v) w) :
    ∃ z, p.read u v z = w := by
  let z e := w (p.toSeating.ends (.inl (.inr e)))
  refine ⟨z, funext fun q => ?_⟩
  obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective q
  rcases t with (i|e)|(i|e)
  · exact ((p.read_agrees u v z).1 ⟨_, p.input i⟩).trans (hw.1 ⟨_, p.input i⟩).symm
  · rw [read_end]; rfl
  · exact ((p.read_agrees u v z).1 ⟨_, p.output i⟩).trans (hw.1 ⟨_, p.output i⟩).symm
  · rw [read_end]
    exact hw.2 _ _ (p.internal e)

theorem table_eq (z : G.E → Bool) (w : G.V) :
    S.table r (p.vertex w) (p.read u v z ∘ S.port r (p.vertex w)) = G.vertex u v z w := by
  rw [p.sample, ← Transcript.sample_wires]
  apply congrArg (Transcript.sample _)
  funext i
  simp only [Function.comp_apply, ← p.toSeating.ends_at, read_end]
  rcases i with i | i
  · change Sum.elim _ _ (G.src ⟨w, i⟩) = _
    simp only [Transcript.wires]
    cases G.src ⟨w, i⟩ <;> rfl
  · change Sum.elim _ _ (G.dst ⟨w, i⟩) = _
    simp only [Transcript.wires]
    cases G.dst ⟨w, i⟩ <;> rfl

theorem eval : S.eval r (p.exterior u v) = G.eval u v := by
  unfold Scheme.eval Diagram.eval
  symm
  refine Fintype.sum_of_injective (p.read u v) (p.read_injective u v) _ _ ?_ ?_
  · intro w hw
    exact ite_eq_right fun h => hw (p.read_surjective u v w h)
  · intro z
    rw [ite_eq_left (p.read_agrees u v z)]
    exact Fintype.prod_of_injective p.vertex p.vertex.injective _ _
      (fun i hi => p.vacant i hi _) (fun w => (p.table_eq u v z w).symm)

end Presentation
end Unification.OmegaNetworks.Assembly.Scheme
end

/-!
# Reordering a presented diagram

The original vertex names, internal edge names and exterior ends
are retained. Only the order of ports at each vertex changes.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open Transcript

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
  {G : Diagram F x y} (p : S.Presentation r G)

def Directed : Prop :=
  ∀ t : G.End, S.direction r (p.toSeating.ends t).1 = t.isRight

theorem side (h : p.Directed) (v : G.V) (i : G.Port v) :
    S.direction r (p.vertex v, (p.pin v i).1) = i.isRight := by
  have he := h (G.portEquiv ⟨v, i⟩)
  rw [p.toSeating.ends_at] at he
  cases i <;> exact he

private theorem split {A B C D : Type} (e : A ⊕ B ≃ C ⊕ D)
    (h : ∀ i, (e i).isRight = i.isRight) :
    ∃ f : A ≃ C, ∃ g : B ≃ D, f.sumCongr g = e := by
  have l (a : A) : ∃ c, e (.inl a) = .inl c := by
    have hi := h (.inl a)
    cases he : e (.inl a) <;> simp_all
  have r (b : B) : ∃ d, e (.inr b) = .inr d := by
    have hi := h (.inr b)
    cases he : e (.inr b) <;> simp_all
  choose f hf using l
  choose g hg using r
  have he : Sum.map f g = e := by funext i; cases i <;> simp [hf, hg]
  have hk : Function.Bijective (Sum.map f g) := he.symm ▸ e.bijective
  obtain ⟨h₁, h₂⟩ := Sum.map_bijective.mp hk
  exact ⟨Equiv.ofBijective f h₁, Equiv.ofBijective g h₂, Equiv.ext (congrFun he)⟩

def stationTable (v : G.V) := (S.pattern r (p.vertex v)).orderedTable (p.vertex v).2.2

def stationPin (v : G.V) : Ports (p.stationTable v) ≃ S.LocalPin r (p.vertex v) :=
  (S.pattern r (p.vertex v)).orderedPin (p.vertex v).2.2

variable (h : p.Directed)

include h in
private theorem split_pin (v : G.V) :
    ∃ f : slots (p.stationTable v).1 ≃ slots (G.table v).1,
      ∃ g : slots (p.stationTable v).2.1 ≃ slots (G.table v).2.1,
        f.sumCongr g = (p.stationPin v).trans (p.pin v).symm := by
  apply split
  intro i
  rw [← p.side h, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (S.pattern r (p.vertex v)).pin_side _ i

private def left (v : G.V) := (p.split_pin h v).choose
private def right (v : G.V) := (p.split_pin h v).choose_spec.choose

def ordered : Diagram F x y where
  V := G.V
  E := G.E
  table := p.stationTable
  src := (Equiv.sigmaCongrRight (p.left h)).trans G.src
  dst := (Equiv.sigmaCongrRight (p.right h)).trans G.dst

private def seatOrdered : S.Seating r (p.ordered h) where
  vertex := p.vertex
  pin := p.stationPin
  cover := p.cover
  sample v t := ((S.pattern r (p.vertex v)).sample_ordered (p.vertex v).2.2 t).symm
  vacant := p.vacant

private theorem same_ends : (p.seatOrdered h).ends = p.toSeating.ends := by
  apply Equiv.ext
  intro t
  obtain ⟨⟨v, i⟩, rfl⟩ := (p.ordered h).portEquiv.surjective t
  rw [Seating.ends_at]
  let a := (p.left h v).sumCongr (p.right h v)
  have eq : (p.ordered h).portEquiv ⟨v, i⟩ = G.portEquiv ⟨v, a i⟩ := by cases i <;> rfl
  rw [eq]
  refine Eq.trans ?_ (p.toSeating.ends_at v (a i)).symm
  change S.port r (p.vertex v) (p.stationPin v i) = S.port r (p.vertex v) (p.pin v (a i))
  have ha : a = (p.stationPin v).trans (p.pin v).symm := (p.split_pin h v).choose_spec.choose_spec
  rw [ha]
  exact congrArg _ ((p.pin v).apply_symm_apply (p.stationPin v i)).symm

def toOrdered : S.Presentation r (p.ordered h) where
  toSeating := p.seatOrdered h
  proper := p.proper
  internal := by rw [same_ends]; exact p.internal
  input := by rw [same_ends]; exact p.input
  output := by rw [same_ends]; exact p.output

theorem ordered_ends : (p.toOrdered h).toSeating.ends = p.toSeating.ends := p.same_ends h

theorem ordered_eval (a : Val x) (b : Val y) : (p.ordered h).eval a b = G.eval a b := by
  rw [← (p.toOrdered h).eval, ← p.eval]
  unfold exterior read
  rw [ordered_ends]
  rfl

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

/-!
# Port order of a canonical presentation

On internal spans the two ends have the same offset. Consecutive
local offsets therefore advance the position on the remote side.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme
open Transcript

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}

private def startFromOrdered (S : Scheme F) (r : S.format.obj) (s : S.Span) :=
  (S.pattern r s.1).start s.1.2.2 s.2

private def location (z : S.Pin r) : S.Vtx × ℕ :=
  (z.1.1, S.startFromOrdered r z.1 + z.2.val)

private def remote (z : S.Pin r) : Option (S.Vtx × ℕ) :=
  (S.peer r z.1).map fun t => (t.1, S.startFromOrdered r t + z.2.val)

omit [Field F] in
private theorem Joins.remote_eq {z w : S.Pin r} (h : S.Joins r z w) :
    remote z = some (location w) := by
  simp only [remote, location, h.1, h.2, Option.map_some]

namespace Presentation
variable {G : Diagram F x y} (p : S.Presentation r G)

private def pinAt (v : G.V) (i : G.Port v) := S.port r (p.vertex v) (p.pin v i)

private def offset (G : Diagram F x y) (v : G.V) : G.Port v → ℕ :=
  Sum.elim (fun i => (positions (G.table v).1 i).val)
    (fun i => (positions (G.table v).2.1 i).val)

private def Aligned : Prop :=
  ∀ v i, offset G v i = S.startFromOrdered r (p.pinAt v i).1 + (p.pinAt v i).2.val

private def relabel (t : G.V × ℕ) : S.Vtx × ℕ := (p.vertex t.1, t.2)

private theorem relabel_inj : Function.Injective p.relabel := by
  intro i j h
  exact Prod.ext (p.vertex.injective (congrArg Prod.fst h)) (congrArg (Prod.snd (α := S.Vtx)) h)

private theorem loc_src (ha : p.Aligned) (e : slots x ⊕ G.E) :
    location (p.toSeating.ends (.inl e)) =
      p.relabel ((G.src.symm e).1, (positions (G.table (G.src.symm e).1).1 (G.src.symm e).2).val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.src.surjective e
  rw [Equiv.symm_apply_apply]
  have he : p.toSeating.ends (.inl (G.src ⟨v, i⟩)) = p.pinAt v (.inl i) :=
    p.toSeating.ends_at v (.inl i)
  rw [he, location, ← ha]
  rfl

private theorem loc_dst (ha : p.Aligned) (e : slots y ⊕ G.E) :
    location (p.toSeating.ends (.inr e)) =
      p.relabel ((G.dst.symm e).1, (positions (G.table (G.dst.symm e).1).2.1 (G.dst.symm e).2).val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.dst.surjective e
  rw [Equiv.symm_apply_apply]
  have he : p.toSeating.ends (.inr (G.dst ⟨v, i⟩)) = p.pinAt v (.inr i) :=
    p.toSeating.ends_at v (.inr i)
  rw [he, location, ← ha]
  rfl

private theorem mapped_peer (ha : p.Aligned) (v : G.V) (i : G.Port v) :
    (G.portPeer v i).2.map p.relabel = remote (p.pinAt v i) := by
  rcases i with i | i
  · have he : p.pinAt v (.inl i) = p.toSeating.ends (.inl (G.src ⟨v, i⟩)) :=
      (p.toSeating.ends_at v (.inl i)).symm
    rw [he]
    unfold Diagram.portPeer
    dsimp only
    cases G.src ⟨v, i⟩ with
    | inl i => simp only [remote, p.input, Sum.elim_inl, Option.map_none]
    | inr e => rw [(p.internal e).remote_eq, p.loc_dst ha]; rfl
  · have he : p.pinAt v (.inr i) = p.toSeating.ends (.inr (G.dst ⟨v, i⟩)) :=
      (p.toSeating.ends_at v (.inr i)).symm
    rw [he]
    unfold Diagram.portPeer
    dsimp only
    cases G.dst ⟨v, i⟩ with
    | inl i => simp only [remote, p.output, Sum.elim_inl, Option.map_none]
    | inr e => rw [((p.internal e).symm p.proper).remote_eq, p.loc_src ha]; rfl

private theorem adjacent (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hb : i.isRight = j.isRight) (hs : (p.pinAt v i).1 = (p.pinAt v j).1)
    (hn : offset G v i + 1 = offset G v j) :
    G.portPeer v j = Diagram.advance (G.portPeer v i) := by
  have he : (p.pinAt v i).2.val + 1 = (p.pinAt v j).2.val := by
    rw [ha, ha] at hn
    have := congrArg (S.startFromOrdered r) hs
    omega
  apply Prod.ext
  · cases i <;> cases j <;> exact hb.symm
  · have inj : Function.Injective (Option.map p.relabel) := by
      rintro (_|a) (_|b) he <;> simp_all [p.relabel_inj.eq_iff]
    apply inj
    let a : S.Vtx × ℕ → S.Vtx × ℕ := fun t => (t.1, t.2 + 1)
    have eq : (Diagram.advance (G.portPeer v i)).2.map p.relabel =
        ((G.portPeer v i).2.map p.relabel).map a := by
      unfold Diagram.advance
      cases (G.portPeer v i).2 <;> rfl
    rw [eq, p.mapped_peer ha, p.mapped_peer ha]
    unfold remote
    rw [← he, ← hs]
    cases S.peer r (p.pinAt v i).1 <;> rfl

private def position (G : Diagram F x y) (v : G.V) : G.Port v ≃ Fin (G.arity v) :=
  positions (.pair (G.table v).1 (G.table v).2.1)

omit [Field F] in
private theorem position_val (v : G.V) (i : G.Port v) :
    (position G v i).val = (if i.isRight then wd (G.table v).1 else 0) + offset G v i := by
  cases i
  · exact (Nat.zero_add _).symm
  · rfl

private def block (v : G.V) (i : G.Port v) : Fin (2 ^ (S.e + 1)) :=
  ⟨(if i.isRight then 2 ^ S.e else 0) + (p.pin v i).1.val, by
    have := (p.pin v i).1.isLt
    rw [pow_succ]
    split <;> omega⟩

private theorem block_mono (h : p.Directed) (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hn : (position G v i).val ≤ (position G v j).val) : p.block v i ≤ p.block v j := by
  simp only [position_val] at hn
  by_cases hb : i.isRight = j.isRight
  · rw [hb, ha, ha] at hn
    suffices he : (p.pin v i).1 ≤ (p.pin v j).1 by
      simp only [block, Fin.mk_le_mk, hb]
      exact Nat.add_le_add_left he _
    by_contra! he
    have hd := (p.side h v j).trans (hb.symm.trans (p.side h v i).symm)
    have ht : S.startFromOrdered r (p.pinAt v j).1 + S.width r (p.pinAt v j).1 ≤ S.startFromOrdered r (p.pinAt v i).1 :=
      (S.pattern r (p.vertex v)).start_left (p.vertex v).2.2 hd he
    have := (p.pinAt v j).2.isLt
    omega
  · rcases i with i | i <;> rcases j with j | j
    · exact (hb rfl).elim
    · have := (p.pin v (.inl i)).1.isLt
      change 0 + _ ≤ 2 ^ S.e + _
      omega
    · have : offset G v (.inl j) < wd (G.table v).1 := Fin.isLt _
      change wd _ + _ ≤ 0 + _ at hn
      omega
    · exact (hb rfl).elim

private theorem block_next (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hn : (position G v i).val + 1 = (position G v j).val) (he : p.block v i = p.block v j) :
    G.portPeer v j = Diagram.advance (G.portPeer v i) := by
  have he' := congrArg Fin.val he
  simp only [block] at he'
  have hb : i.isRight = j.isRight := by
    have hi := (p.pin v i).1.isLt
    have hj := (p.pin v j).1.isLt
    cases hi' : i.isRight <;> cases hj' : j.isRight <;>
      simp [hi', hj'] at he' ⊢ <;> omega
  have hs : (p.pin v i).1 = (p.pin v j).1 := by
    rw [hb] at he'
    exact Fin.ext (Nat.add_left_cancel he')
  simp only [position_val, hb] at hn
  exact p.adjacent ha v i j hb (congrArg (Prod.mk (p.vertex v)) hs) (by omega)

private theorem portOrder (h : p.Directed) (ha : p.Aligned) : G.PortOrder (2 ^ (S.e + 1)) := by
  intro v
  let e := position G v
  refine ⟨p.block v ∘ e.symm, ?_, ?_⟩
  · intro i j hn
    apply p.block_mono h ha
    simpa only [e, Equiv.apply_symm_apply] using (show i.val ≤ j.val from hn)
  · intro i j hn he
    apply p.block_next ha v (e.symm i) (e.symm j) _ he
    simpa only [e, Equiv.apply_symm_apply] using hn

private theorem ordered_aligned (h : p.Directed) : (p.toOrdered h).Aligned := by
  rintro v (i|i)
  · exact (S.pattern r (p.vertex v)).position_left (p.vertex v).2.2 i
  · exact (S.pattern r (p.vertex v)).position_right (p.vertex v).2.2 i

theorem ordered_order (h : p.Directed) : (p.ordered h).PortOrder (2 ^ (S.e + 1)) := by
  apply (p.toOrdered h).portOrder
  · unfold Directed
    rw [p.ordered_ends h]
    exact h
  · exact p.ordered_aligned h

/-- Read the peer and its offset using only this pattern, neighbor
patterns, and their local station names. -/
def route {d k e : ℕ} (A : Pattern F d k e) (j : Coloring.B k) (near : Coloring.B d → Pattern F d k e)
    (name : Coloring.B d → Coloring.B k → ℕ) : List (Bool × Option (ℕ × ℕ)) :=
  List.ofFn fun i : Fin (wd (A.wire j false) + wd (A.wire j true)) =>
    let arg := (positions (.pair (A.wire j false) (A.wire j true))).symm i
    let pin := A.orderedPin j arg
    (arg.isRight, (A.peer j pin.1).map (fun t =>
      (name t.1 t.2.1, (near t.1).start t.2.1 t.2.2 + pin.2.val)))

def peerRows (v : S.Vtx) (f : S.Vtx → ℕ) (r : S.format.obj) :=
  route (S.pattern r v) v.2.2 (fun j => S.pattern r ((r v.1).1 j, v.2.1, v.2.2))
    (fun j k => f ((r v.1).1 j, v.2.1, k))

/-- Every station sees exactly the table and peer sequence specified
by its pattern. No external bit names are involved. -/
def Canonical : Prop :=
  ∀ v, G.table v = p.stationTable v ∧ ∀ f : S.Vtx → ℕ,
    List.ofFn (fun i : Fin (G.arity v) =>
      ((G.peer v i).1, (G.peer v i).2.map (Prod.map (f ∘ p.vertex) id))) =
      peerRows (p.vertex v) f r

theorem canonical_ordered (h : p.Directed) : (p.toOrdered h).Canonical := by
  let q := p.toOrdered h
  have hq : q.Aligned := p.ordered_aligned h
  intro v
  refine ⟨rfl, fun f => ?_⟩
  let A := S.pattern r (p.vertex v)
  let j := (p.vertex v).2.2
  let G' := p.ordered h
  unfold peerRows route
  refine congrArg List.ofFn (funext fun i : Fin (G'.arity v) => ?_)
  let x := (position G' v).symm i
  have he := q.mapped_peer hq v x
  apply Prod.ext
  · change (G'.portPeer v x).1 = x.isRight
    cases x <;> rfl
  · have e : (G'.peer v i).2.map (Prod.map (f ∘ q.vertex) id) =
        (remote (q.pinAt v x)).map (Prod.map f id) := by
      rw [← he, Option.map_map]
      rfl
    change (G'.peer v i).2.map (Prod.map (f ∘ q.vertex) id) = _
    rw [e]
    let s := A.orderedPin j x
    change (((A.peer j s.1).map _).map _).map _ = (A.peer j s.1).map _
    cases A.peer j s.1 <;> rfl

end Presentation
end Unification.OmegaNetworks.Assembly.Scheme
end

/-!
# Presenting a core with ordered unit bundles

One core station fits at a live occurrence. Opposite spans use the
same ordering of bits in the unit. The longer host names are shared
by all blocks, while each span uses only local indices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
    (S : Scheme F) (r : S.format.obj) (G : HostNet F L h u)

def side (i : G.E) (t : Bool) := cond t (G.dst i) (G.src i)

def endBit (i : G.E) (t : Bool) (j : Fin u) : G.diagram.End :=
  let q := G.units.bits.symm (i, j)
  cond t (.inr (.inr q)) (.inl (.inr q))

def spanAt (host : G.V ↪ B S.m) (block : Cell h ↪ B S.h) (stub : G.E → Bool → B S.e)
    (i : G.E) (t : Bool) : S.Span :=
  ((host (side G i t), block (G.ix i), 0), stub i t)

def outgoing (p : S.Span) : Prop :=
  0 < S.width r p ∧ S.direction r p = false ∧ (S.peer r p).isSome

structure Posting extends S.Presentation r G.diagram where
  host : G.V ↪ B S.m
  block : Cell h ↪ B S.h
  stub : G.E → Bool → B S.e
  index : G.V → G.V → B S.d
  vertex_eq : ∀ v, vertex v = (host (G.units.place v).1, block (G.units.place v).2, 0)
  ordered : ∀ i t j, let p := toSeating.ends (endBit G i t j)
    p.1 = S.spanAt G host block stub i t ∧ p.2.val = j.val
  length : ∀ i t, S.width r (S.spanAt G host block stub i t) = u
  dir : ∀ i t, S.direction r (S.spanAt G host block stub i t) = t
  link : ∀ i t, let p := S.spanAt G host block stub i t
    (S.pattern r p.1).peer p.1.2.2 p.2 =
      some (index (side G i t) (side G i (!t)), 0, stub i (!t))

namespace Posting

variable {S r G} (p : S.Posting r G) (hu : 0 < u)

abbrev span := S.spanAt G p.host p.block p.stub

include hu in
theorem target (i : G.E) :
    (r (p.host (G.src i))).1 (p.index (G.src i) (G.dst i)) = p.host (G.dst i) := by
  let t : Fin u := ⟨0, hu⟩
  have he := (p.internal (G.units.bits.symm (i, t))).1
  change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
    some (p.toSeating.ends (endBit G i true t)).1 at he
  rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1, peer, p.link] at he
  exact congrArg (fun q : S.Span => q.1.1) (Option.some.inj he)

include hu in
theorem distinct {i j : G.E} (h : p.span i false = p.span j false) : i = j := by
  let t : Fin u := ⟨0, hu⟩
  have hi := p.ordered i false t
  have hj := p.ordered j false t
  have ht : p.toSeating.ends (endBit G i false t) = p.toSeating.ends (endBit G j false t) := by
    have hf := hi.1.trans (h.trans hj.1.symm)
    exact Sigma.ext hf ((Fin.heq_ext_iff (congrArg (S.width r) hf)).mpr (hi.2.trans hj.2.symm))
  have he := Sum.inr.inj (Sum.inl.inj (p.toSeating.ends.injective ht))
  exact (Prod.mk.inj (G.units.bits.symm.injective he)).1

include hu in
theorem enumerates (w : S.Span) : S.outgoing r w ↔ ∃ i, p.span i false = w := by
  constructor
  · rintro ⟨hl, hd, hp⟩
    obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨w, ⟨0, hl⟩⟩
    have he : (p.toSeating.ends q).1 = w := congrArg Sigma.fst hq
    rcases q with (i|e)|(i|e)
    · rw [← he, p.input] at hp
      cases hp
    · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
      exact ⟨i, (p.ordered i false j).1.symm.trans he⟩
    · rw [← he, p.output] at hp
      cases hp
    · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
      have : p.span i true = w := (p.ordered i true j).1.symm.trans he
      rw [← this, p.dir] at hd
      cases hd
  · rintro ⟨i, rfl⟩
    unfold outgoing span
    rw [p.length, p.dir, peer, p.link]
    exact ⟨hu, rfl, rfl⟩

end Posting
end Unification.OmegaNetworks.Assembly.Scheme
end

/-!
# Withdrawing zero-arity tables between contractions

Replace every such table by the scalar one. The original scalars
are multiplied into the transition weight, including when one is
zero. All wire, station and host indices remain unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

abbrev Diagram.sweep (G : Diagram F x y) : Diagram F x y :=
  {G with table := fun v => ⟨(G.table v).1, (G.table v).2.1,
    fun a b => if G.arity v = 0 then 1 else (G.table v).2.2 a b⟩}

theorem Diagram.sweep_neutral (G : Diagram F x y) (v : G.V)
    (h : G.arity v = 0) (t : Transcript.Ports (G.table v) → Bool) :
    Transcript.sample (G.sweep.table v) t = 1 :=
  ite_eq_left h

namespace Packing

abbrev HostNet.sweep {T : Type} {L : Fringe x y T} {h u : ℕ}
    (G : HostNet F L h u) : HostNet F L h u :=
  {G with diagram := G.diagram.sweep, units :=
    ⟨G.units.place, G.units.bits, G.units.left, G.units.right⟩}

end Packing

namespace Assembly
open Coloring Packing

namespace Pattern
variable {d e k : ℕ} (P : Pattern F d k e)

def empty (j : B k) := ∀ s, P.width j s = 0

def charge (j : B k) := if P.empty j then P.value j (fun _ _ => false) else 1

abbrev sweep := {P with value := fun j t => if P.empty j then 1 else P.value j t}

theorem after_sweep (j : B k) (t : (s : B e) → Fin (P.width j s) → Bool) :
    P.value j t = P.charge j * P.sweep.value j t := by
  by_cases h : P.empty j
  · simp only [charge, ite_eq_left h, mul_one]
    apply congrArg (P.value j)
    funext s i
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq (h s))).elim
  · simp only [charge, ite_eq_right h, one_mul]

end Pattern

namespace Scheme
variable (S : Scheme F) (r : S.format.obj)

abbrev sweep := {S with decode := fun i => (S.decode i).sweep}

def scalar (i : B S.ℓ) := ∏ j, (S.decode i).charge j

theorem sweep_eval (u : S.exposed r → Bool) :
    S.eval r u = Fmt.weight S.scalar r * S.sweep.eval r u := by
  have hc : Fmt.weight S.scalar r = ∏ v : S.Vtx, (S.pattern r v).charge v.2.2 := by
    simp only [Vtx, Fintype.prod_prod_type, pattern, Fmt.weight, scalar]
  unfold eval
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : S.Agrees r u y
  · rw [ite_eq_left h, ite_eq_left (show S.sweep.Agrees r u y from h), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (S.pattern r j).after_sweep j.2.2 _
  · rw [ite_eq_right h, ite_eq_right (show ¬ S.sweep.Agrees r u y from h), mul_zero]

variable {S r} {G : Diagram F x y} (p : S.Presentation r G)

theorem Presentation.empty_iff (v : G.V) :
    (S.pattern r (p.vertex v)).empty (p.vertex v).2.2 ↔ G.arity v = 0 := by
  have hc := Fintype.card_congr (p.pin v)
  simp only [Diagram.Port, LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots,
    Fintype.card_fin] at hc
  change G.arity v = ∑ s, S.width r (p.vertex v, s) at hc
  rw [hc, Finset.sum_eq_zero_iff]
  simp [Pattern.empty, width]

def Presentation.sweepSeats : S.sweep.Seating r G.sweep where
  vertex := p.vertex
  pin := p.pin
  cover := p.cover
  sample v t := by
    change (if (S.pattern r (p.vertex v)).empty (p.vertex v).2.2 then 1 else S.table r _ t) =
      if G.arity v = 0 then 1 else Transcript.sample _ _
    simp only [p.empty_iff]
    exact congrArg (fun z => if G.arity v = 0 then 1 else z) (p.sample v t)
  vacant v hv t := by
    change (if (S.pattern r v).empty v.2.2 then 1 else S.table r v t) = 1
    exact ite_eq_left_iff.mpr (fun _ => p.vacant v hv t)

theorem Presentation.sweep_end (t : G.End) : p.sweepSeats.ends t = p.toSeating.ends t := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  change p.sweepSeats.ends (G.sweep.portEquiv ⟨v, i⟩) = _
  rw [Seating.ends_at, Seating.ends_at]
  rfl

def Presentation.sweep : S.sweep.Presentation r G.sweep where
  toSeating := p.sweepSeats
  proper := p.proper
  internal e := by erw [p.sweep_end, p.sweep_end]; exact p.internal e
  input i := by erw [p.sweep_end]; exact p.input i
  output i := by erw [p.sweep_end]; exact p.output i

def Posting.sweep {T : Type} {L : Fringe x y T} {h u : ℕ} {G : HostNet F L h u}
    (p : S.Posting r G) : S.sweep.Posting r G.sweep :=
  ⟨p.toPresentation.sweep, p.host, p.block, p.stub, p.index, p.vertex_eq, p.ordered, p.length, p.dir, p.link⟩

include p in
theorem Presentation.sweep_eval (a : Val x) (b : Val y) :
    G.eval a b = Fmt.weight S.scalar r * G.sweep.eval a b := by
  rw [← p.eval, ← p.sweep.eval]
  exact Scheme.sweep_eval S r _

end Scheme
end Assembly
end Unification.OmegaNetworks
end

/-!
# Taking the displayed spans as the core bundles

An arbitrary bijection grouping parallel edges can scramble the two
ends of a packet. Instead use the source span and its local bit
ordinal as the new bundle name and bit index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G)

def wirePin (e : G.E) (t : Bool) : S.Pin r :=
  p.toSeating.ends (cond t (.inr (.inr e)) (.inl (.inr e)))

theorem wirePin_at (e : G.E) (t : Bool) :
    (p.wirePin e t).1.1 = p.vertex (cond t (G.target e) (G.source e)) := by
  have h (a : G.End) : (p.toSeating.ends a).1.1 = p.vertex (G.station a) := by
    obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective a
    rw [Seating.ends_at, G.station_port]
    rfl
  cases t <;> exact h _

theorem wirePin_peer (e : G.E) (t : Bool) :
    S.peer r (p.wirePin e t).1 = some (p.wirePin e (!t)).1 := by
  cases t
  · exact (p.internal e).1
  · exact (p.proper _ _ (p.internal e).1).1

theorem wirePin_dir (h : p.Directed) (e : G.E) (t : Bool) :
    S.direction r (p.wirePin e t).1 = t := by cases t <;> exact h _

def Uniform (u : ℕ) : Prop := ∀ e, S.width r (p.wirePin e false).1 = u

theorem wirePin_width {u : ℕ} (h : p.Uniform u) (e : G.E) (t : Bool) :
    S.width r (p.wirePin e t).1 = u := by
  cases t
  · exact h e
  · exact (p.proper _ _ (p.internal e).1).2.1.symm.trans (h e)

abbrev Bundle := ↥(Set.range (fun e => (p.wirePin e false).1))

def root (i : p.Bundle) : G.E := i.property.choose

theorem origin (i : p.Bundle) : (p.wirePin (p.root i) false).1 = i.val := i.property.choose_spec

variable {u : ℕ} (hd : p.Directed) (hu : p.Uniform u)

def locate (e : G.E) : p.Bundle × Fin u :=
  (⟨(p.wirePin e false).1, ⟨e, rfl⟩⟩, (p.wirePin e false).2.cast (hu e))

theorem located (e : G.E) (t : Bool) :
    (p.wirePin e t).1 = (p.wirePin (p.root (p.locate hu e).1) t).1 ∧
    (p.wirePin e t).2.val = (p.locate hu e).2.val := by
  have h := (p.origin (p.locate hu e).1).symm
  cases t
  · exact ⟨h, rfl⟩
  · refine ⟨Option.some.inj ?_, (p.internal e).2.symm⟩
    exact (p.wirePin_peer e false).symm.trans ((congrArg (S.peer r) h).trans (p.wirePin_peer _ false))

include hd in
theorem locate_bijective : Function.Bijective (p.locate hu) := by
  constructor
  · intro i j h
    have he : (p.wirePin i false).1 = (p.wirePin j false).1 := congrArg (fun z => z.1.val) h
    have ht : (p.wirePin i false).2.val = (p.wirePin j false).2.val := congrArg (fun z => z.2.val) h
    have hp : p.wirePin i false = p.wirePin j false :=
      Sigma.ext he ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr ht)
    exact Sum.inr.inj (Sum.inl.inj (p.toSeating.ends.injective hp))
  · rintro ⟨⟨_, e, rfl⟩, j⟩
    let a : S.Pin r := ⟨(p.wirePin e false).1, j.cast (hu e).symm⟩
    obtain ⟨t, ht⟩ := p.toSeating.ends.surjective a
    have hdir : t.isRight = false := (hd t).symm.trans
      ((congrArg (fun x => S.direction r x.1) ht).trans (p.wirePin_dir hd e false))
    rcases t with (i|k)|i
    · have hh := p.input i
      rw [ht] at hh
      exact (Option.some_ne_none _ ((p.wirePin_peer e false).symm.trans hh)).elim
    · have hspan := congrArg Sigma.fst ht
      have hbit := congrArg (fun x => x.2.val) ht
      exact ⟨k, Prod.ext (Subtype.ext hspan) (Fin.ext hbit)⟩
    · contradiction

def packets : Packing.Packets G u where
  E := p.Bundle
  src i := G.source (p.root i)
  dst i := G.target (p.root i)
  bits := Equiv.ofBijective (p.locate hu) (p.locate_bijective hd hu)
  left e := p.vertex.injective ((p.wirePin_at _ false).symm.trans
    ((congrArg Prod.fst (p.located hu e false).1.symm).trans (p.wirePin_at e false)))
  right e := p.vertex.injective ((p.wirePin_at _ true).symm.trans
    ((congrArg Prod.fst (p.located hu e true).1.symm).trans (p.wirePin_at e true)))

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

/-!
# The named exterior boundary of a presented diagram
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)

def outer : slots x ⊕ slots y → S.exposed r
  | .inl i => ⟨_, p.input i⟩
  | .inr i => ⟨_, p.output i⟩

theorem outer_bijective : Function.Bijective p.outer := by
  constructor
  · intro i j h
    have e := congrArg (fun z => p.toSeating.ends.symm z.val) h
    cases i <;> cases j <;> simp [outer] at e <;> simp [e]
  · rintro ⟨a, ha⟩
    obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective a
    rcases t with (i|e)|(i|e)
    · exact ⟨.inl i, rfl⟩
    · rw [(p.internal e).1] at ha
      contradiction
    · exact ⟨.inr i, rfl⟩
    · rw [((p.internal e).symm p.proper).1] at ha
      contradiction

def boundary := Equiv.ofBijective p.outer p.outer_bijective

@[simp] theorem exterior_boundary (a : Val x) (b : Val y) (i : slots x ⊕ slots y) :
    p.exterior a b (p.boundary i) = Sum.elim (bits x a) (bits y b) i := by
  cases i <;> simp [boundary, outer, exterior, read_end]

include p in
theorem exposed_card : Fintype.card (S.exposed r) = wd x + wd y := by
  rw [← Fintype.card_congr p.boundary, Fintype.card_sum, card_slots, card_slots]

include p in
theorem fits {V k : ℕ} (h : 2 ^ S.m + wd x + wd y ≤ V) (hl : ∀ i, S.load r i ≤ 2 ^ k) :
    S.Fits r V k := by
  refine ⟨le_trans ?_ h, hl⟩
  have he : ∑ i, S.load r i = wd x + wd y := by
    rw [← p.exposed_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (S.owner r))]
    exact Fintype.card_sigma.symm
  calc
    _ ≤ ∑ i, (1 + S.load r i) := Finset.sum_le_sum fun i _ => by omega
    _ = _ := by simp [Finset.sum_add_distrib, he, add_assoc]

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end
