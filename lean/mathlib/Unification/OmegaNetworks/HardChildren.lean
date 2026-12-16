-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardWaves

/-! Recover adjacency from the two node addresses and data local to their roots. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Children
open Classical Unification.OmegaNetworks.Sphere.Layout

variable {V : Type} {d : ℕ}

private abbrev shape (x : Node V d) := lift (fun _ => ()) x

private abbrev tip (v : V) (c : Address d) : Node V d := .inr (v, Fin.last d, c)

private def prev (f : Prop) (j : Fin (d + 1)) (c : Address d) : Node Unit d :=
  Fin.cases (.inl ()) (fun i => .inr ((), i.castSucc, if f then c else Trie.mask c i)) j

private def internal (f : Prop) : Node Unit d → Node Unit d → Prop
  | .inl _, y => ∃ c, y = .inr ((), 0, c) ∧ (f ∨ c = fun _ => false)
  | .inr (_, j, c), y => y = prev f j c ∨
      ∃ (i : Fin d) (b : Bool), j = i.castSucc ∧
        y = .inr ((), i.succ, if f then c else Function.update c i b)

/-- Endpoints either lie on the same tree or join two fully addressed leaves. -/
def traceAdj (same fx fy : Prop) (xy yx : Address d) (x y : Node Unit d) : Prop :=
  (same ∧ internal fx x y ∧ internal fy y x) ∨ (x = tip () xy ∧ y = tip () yx)

private theorem split_node (x y : Node V d) :
    x = y ↔ root y = root x ∧ shape x = shape y :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h, k⟩ => lift_eq (fun _ => h.symm) k⟩

private theorem tip_eq (x : Node V d) {c : Address d} (h : shape x = tip () c) :
    x = tip (root x) c :=
  (split_node _ _).mpr ⟨rfl, h⟩

private theorem no_tip (f : Prop) (c e : Address d) :
    ¬ internal f (tip () c) (tip () e) := by
  rintro (h | ⟨i, b, h, _⟩)
  · have aux (j : Fin (d + 1)) : tip () e ≠ prev f j c := by
      induction j using Fin.cases with
      | zero => simp [prev, tip]
      | succ i =>
        intro h
        simp only [prev, Fin.cases_succ] at h
        exact Fin.castSucc_ne_last i (congrArg (fun t => t.2.1) (Sum.inr.inj h)).symm
    exact aux _ h
  · exact Fin.castSucc_ne_last i h.symm

variable (T : Trie V d)

private theorem eq_up (v : V) (j : Fin (d + 1)) (c : Address d) (y : Node V d) :
    y = Trie.up T v j c ↔ v = root y ∧ shape y = prev (T.frozen v) j c := by
  rw [split_node]
  induction j using Fin.cases with
  | zero => rfl
  | succ i => simp only [Trie.up, prev, Fin.cases_succ]; rfl

private theorem at_root (v : V) (y : Node V d) :
    y ∈ Trie.possible T (.inl v) ↔ v = root y ∧ internal (T.frozen v) (.inl ()) (shape y) := by
  have he (c : Address d) :
      y = .inr (v, 0, c) ↔ v = root y ∧ shape y = .inr ((), 0, c) := split_node _ _
  by_cases hf : T.frozen v
  · simp only [Trie.possible, hf, ite_true, Finset.mem_image, Finset.mem_univ, true_and,
      internal, true_or, and_true, eq_comm (b := y), he, exists_and_left]
  · simp only [Trie.possible, hf, ite_false, Finset.mem_singleton, he, internal, false_or,
      exists_eq_right]

private theorem of_internal {x y : Node V d} (h : root x = root y)
    (hi : internal (T.frozen (root x)) (shape x) (shape y)) : y ∈ Trie.possible T x := by
  rcases x with v | ⟨v, j, c⟩
  · exact (at_root T v y).mpr ⟨h, hi⟩
  simp only [Trie.possible, Finset.mem_insert, Finset.mem_singleton]
  rcases hi with hu | ⟨i, b, rfl, he⟩
  · exact .inl ((eq_up T _ _ _ _).mpr ⟨h, hu⟩)
  have hd : y = Trie.down T v i.castSucc c b := by
    rw [Trie.down, Fin.lastCases_castSucc, split_node]
    exact ⟨h, he⟩
  cases b
  · exact .inr (.inl hd)
  · exact .inr (.inr hd)

/-- A one-way candidate ending at another leaf always has the target
address. Its source may have been an unused address. -/
private theorem cases_possible {x y : Node V d} (h : y ∈ Trie.possible T x) :
    (root x = root y ∧ internal (T.frozen (root x)) (shape x) (shape y)) ∨
    ∃ c, shape x = tip () c ∧ shape y = tip () (T.code (root y) (root x)) ∧
      root y = T.peer (root x) c := by
  rcases x with v | ⟨v, j, c⟩
  · exact .inl ((at_root T v y).mp h)
  simp only [Trie.possible, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with hu | hd
  · obtain ⟨hr, he⟩ := (eq_up T _ _ _ _).mp hu
    exact .inl ⟨hr, .inl he⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = Trie.down T v j c b := hd.elim (fun e => ⟨false, e⟩) (fun e => ⟨true, e⟩)
  induction j using Fin.lastCases with
  | last =>
    simp only [Trie.down, Fin.lastCases_last, Trie.branch, Trie.address_last]
    exact .inr ⟨c, rfl, rfl, rfl⟩
  | cast i =>
    simp only [Trie.down, Fin.lastCases_castSucc]
    exact .inl ⟨rfl, .inr ⟨i, b, rfl, rfl⟩⟩

theorem adj_near (hs : ∀ v, v ∈ T.near v) {x y : Node V d} (h : y ∈ T.adj x) :
    root y ∈ T.near (root x) := by
  rcases cases_possible T (Finset.mem_filter.mp h).1 with ⟨hr, _⟩ | ⟨c, _, _, he⟩
  · rw [hr]; exact hs _
  · rw [he, Trie.peer]
    split
    · rename_i he
      exact he.choose_spec.1
    · exact hs _

theorem adj_iff {x y : Node V d} (h : root y ∈ T.near (root x)) :
    y ∈ T.adj x ↔ traceAdj (root x = root y) (T.frozen (root x)) (T.frozen (root y))
      (T.code (root x) (root y)) (T.code (root y) (root x))
      (lift (fun _ => ()) x) (lift (fun _ => ()) y) := by
  constructor
  · intro he
    obtain ⟨hx, hy⟩ := Finset.mem_filter.mp he
    rcases cases_possible T hx with ⟨e, hx⟩ | ⟨c, hx, hy', _⟩ <;>
      rcases cases_possible T hy with ⟨_, hy⟩ | ⟨b, hy, hx', _⟩
    · exact .inl ⟨e, hx, hy⟩
    · rw [hx', hy] at hx
      exact (no_tip _ _ _ hx).elim
    · rw [hy', hx] at hy
      exact (no_tip _ _ _ hy).elim
    · exact .inr ⟨hx', hy'⟩
  · rintro (⟨e, hx, hy⟩ | ⟨hx, hy⟩)
    · exact Finset.mem_filter.mpr ⟨of_internal T e hx, of_internal T e.symm hy⟩
    · have he := T.join h
      simp only [Trie.branch, Trie.address_last] at he
      exact (tip_eq x hx).symm ▸ (tip_eq y hy).symm ▸ he

end Unification.OmegaNetworks.Sphere.Print.Children
end

/-!
# Short intrinsic names for bundles

A key alias can be reused in distant footprints. Seam and station
names need only distinguish the contacts of a single cell.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Unification.OmegaNetworks.Sphere.Layout
open Unification.OmegaNetworks.Sphere.Order (Rules Signal)

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

def uses (v : V) (e : E) := S.src e = v ∨ S.dst e = v

structure Marking (J Z A : Type) where
  mark : V → J
  number : Place C → Z
  key : K → A
  atCell : ∀ i j, i.1 = j.1 → number i = number j → i = j
  atKey : ∀ v, Set.InjOn key (S.seen v)
  across : ∀ e i j, i ∈ S.seen (S.src e) → j ∈ S.seen (S.dst e) → key i = key j → i = j
  marks : ∀ e, mark (S.src e) = mark (S.dst e) → S.src e = S.dst e
  seams : ∀ v e f, uses S v e → uses S v f →
    (mark (S.src e), mark (S.dst e)) = (mark (S.src f), mark (S.dst f)) → e = f
  ports : ∀ v e, uses S v e → ∃ z, (e, z) ∈ (C v).ports

abbrev Spot (J Z : Type) (M : ℕ) := J × (Z ⊕ (Bool ⊕ (Fin M ⊕ Fin M)))
abbrev Lane (J Z A : Type) (M : ℕ) :=
  (A × (J ⊕ (J × J) ⊕ (J × Z))) ⊕ ((J × J) × Fin M) ⊕ Layout.Grid M (J × Z)

namespace Marking
variable {S} (m : Marking S J Z A)

def edge (e : E) := (m.mark (S.src e), m.mark (S.dst e))
def row (i : Place C) := (m.mark i.1, m.number i)

def spot : S.Position → Spot J Z M
  | .inl (.inl i) => (m.mark i.1, .inl (m.number i))
  | .inl (.inr (.inl v)) => (m.mark v, .inr (.inl false))
  | .inl (.inr (.inr v)) => (m.mark v, .inr (.inl true))
  | .inr (.inl (v, j)) => (m.mark v, .inr (.inr (.inl j)))
  | .inr (.inr (v, j)) => (m.mark v, .inr (.inr (.inr j)))

def ordinary {k : K} : S.Line k → J ⊕ (J × J) ⊕ (J × Z)
  | .inl v => .inl (m.mark v.val)
  | .inr (.inl e) => .inr (.inl (m.edge e.val))
  | .inr (.inr i) => .inr (.inr (m.row i.val))

def lane : Rules.Line S → Lane J Z A M
  | .inl ⟨k, v⟩ => .inl (m.key k, m.ordinary v)
  | .inr (.inl (e, j)) => .inr (.inl (m.edge e, j))
  | .inr (.inr i) => .inr (.inr (Layout.Grid.map m.row i))

def contains (v : V) : Rules.Line S → Prop
  | .inl ⟨_, .inl i⟩ => i.val = v
  | .inl ⟨_, .inr (.inl i)⟩ => uses S v i.val
  | .inl ⟨_, .inr (.inr i)⟩ => i.val.1 = v
  | .inr (.inl (e, _)) => uses S v e
  | .inr (.inr i) => (Layout.Grid.point i).1 = v

theorem known (v : V) (k : K) (i : S.Line k) (h : contains v (.inl ⟨k, i⟩)) : k ∈ S.seen v := by
  rcases i with i|i|i
  · exact h ▸ i.property
  · rcases h with h|h
    · exact h ▸ i.property.1
    · exact h ▸ i.property.2
  · exact h ▸ S.within i.val i.property

private theorem same_row {v : V} {i j : Place C} (hi : i.1 = v) (hj : j.1 = v)
    (h : m.row i = m.row j) : i = j :=
  m.atCell _ _ (hi.trans hj.symm) (congrArg Prod.snd h)

theorem lane_inj (v : V) (e f : Rules.Line S) (he : contains v e) (hf : contains v f)
    (eq : m.lane e = m.lane f) : e = f := by
  rcases e with ⟨k, e⟩|⟨i, j⟩|i <;> rcases f with ⟨l, f⟩|⟨u, v'⟩|u
  all_goals simp only [lane, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at eq
  · have hk : k = l := m.atKey v (known v k e he) (known v l f hf) eq.1
    subst l
    have h := eq.2
    rcases e with i|i|i <;> rcases f with j|j|j
    all_goals simp only [ordinary, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rw [Subtype.ext (he.trans hf.symm)]
    · rw [Subtype.ext (m.seams v _ _ he hf h)]
    · rw [Subtype.ext (m.same_row he hf h)]
  · rw [m.seams v _ _ he hf eq.1, eq.2]
  · rcases i with ⟨i, j⟩|⟨i, j⟩ <;> rcases u with ⟨u, w⟩|⟨u, w⟩
    all_goals simp [Layout.Grid.map] at eq
    all_goals rw [m.same_row (i := i) (j := u) he hf eq.1, eq.2]

theorem home_mark (v : S.Position) : (m.spot v).1 = m.mark (S.home v) := by
  rcases v with ((i|i|i)|(i|i)) <;> rfl

theorem spot_inj {v w : S.Position} (hv : S.home v = S.home w) (he : m.spot v = m.spot w) : v = w := by
  rcases v with ((v|v|v)|(⟨v, i⟩|⟨v, i⟩)) <;> rcases w with ((w|w|w)|(⟨w, j⟩|⟨w, j⟩))
  all_goals simp only [spot, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] at he
  · rw [m.atCell _ _ hv he.2]
  · exact congrArg (fun z => Sum.inl (Sum.inr (Sum.inl z))) hv
  · exact congrArg (fun z => Sum.inl (Sum.inr (Sum.inr z))) hv
  · change v = w at hv
    rw [hv, he.2]
  · change v = w at hv
    rw [hv, he.2]

variable [Field F] [Fintype E] [Fintype V] [Fintype K] {e : E → ℕ} (p : Profile C e) (P : ℕ)

theorem contains_iff (v : V) (i : Rules.Line S) :
    contains v i ↔ S.home ((S.backdrop.emitted p P).src i) = v ∨
      S.home ((S.backdrop.emitted p P).dst i) = v := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · rfl
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · rfl
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · exact ⟨Or.inl, fun h => h.elim id id⟩

theorem of_touch (v : S.Position) (i : Rules.Line S) (h : touches (S.backdrop.emitted p P) v i) :
    contains (S.home v) i :=
  (contains_iff p P _ _).mpr (h.imp (congrArg S.home) (congrArg S.home))

theorem unique : Unique (S.backdrop.emitted p P) m.lane :=
  fun v i j hi hj => m.lane_inj (S.home v) i j (of_touch p P v i hi) (of_touch p P v j hj)

private theorem ends_mark (i : Rules.Line S) :
    m.mark (S.home ((S.backdrop.emitted p P).src i)) = m.mark (S.home ((S.backdrop.emitted p P).dst i)) →
      S.home ((S.backdrop.emitted p P).src i) = S.home ((S.backdrop.emitted p P).dst i) := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact fun _ => rfl
  · exact m.marks _
  · exact fun _ => rfl
  · exact m.marks _
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem reflect (v : S.Position) (i : Rules.Line S) (hi : contains (S.home v) i) (s : Bool)
    (he : m.spot (side (S.backdrop.emitted p P) s i) = m.spot v) :
    side (S.backdrop.emitted p P) s i = v := by
  refine m.spot_inj ?_ he
  have hh := congrArg Prod.fst he
  rw [home_mark, home_mark] at hh
  rcases (contains_iff p P _ _).mp hi with hi|hi <;> cases s
  · exact hi
  · exact (m.ends_mark p P i ((congrArg m.mark hi).trans hh.symm)).symm.trans hi
  · exact (m.ends_mark p P i (hh.trans (congrArg m.mark hi).symm)).trans hi
  · exact hi

theorem same (v : S.Position) : Same (G := S.backdrop.emitted p P) m.spot v :=
  fun i hi => m.reflect p P v i (of_touch p P v i hi)

end Marking
end Unification.OmegaNetworks.Sphere.Print
end

/-! Both endpoints of a logical bundle are encoded in its short name. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Unification.OmegaNetworks.Sphere.Layout
open Unification.OmegaNetworks.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}

namespace Spot
def station (j : J) (z : Z) : Spot J Z M := (j, .inl z)
def hub (j : J) : Spot J Z M := (j, .inr (.inl false))
def storage (j : J) : Spot J Z M := (j, .inr (.inl true))
def first (j : J) (k : Fin M) : Spot J Z M := (j, .inr (.inr (.inl k)))
def second (j : J) (k : Fin M) : Spot J Z M := (j, .inr (.inr (.inr k)))
end Spot

namespace Lane
def store (k : A) (v : J) : Lane J Z A M := .inl (k, .inl v)
def relay (k : A) (e : J × J) : Lane J Z A M := .inl (k, .inr (.inl e))
def reader (k : A) (v : J) (i : Z) : Lane J Z A M := .inl (k, .inr (.inr (v, i)))
def seam (e : J × J) (j : Fin M) : Lane J Z A M := .inr (.inl (e, j))
def left (v : J) (i : Z) (j : Fin M) : Lane J Z A M := .inr (.inr (.inl ((v, i), j)))
def right (v : J) (i : Z) (j : Fin M) : Lane J Z A M := .inr (.inr (.inr ((v, i), j)))

def ends : Lane J Z A M → Spot J Z M × Spot J Z M
  | .inl (_, .inl v) => (.hub v, .storage v)
  | .inl (_, .inr (.inl (v, w))) => (.hub v, .hub w)
  | .inl (_, .inr (.inr (v, i))) => (.hub v, .station v i)
  | .inr (.inl ((v, w), j)) => (.first v j, .first w j)
  | .inr (.inr (.inl ((v, i), j))) => (.station v i, .first v j)
  | .inr (.inr (.inr ((v, i), j))) => (.station v i, .second v j)

def side (l : Lane J Z A M) (b : Bool) := cond b l.ends.2 l.ends.1

end Lane

abbrev Details (α : Type) := ℕ × Decoder α
abbrev Item (M r t : ℕ) (J Z A : Type) := Lane J Z A M × Details (Signal M r t)

def Item.arc (i : Item M r t J Z A) : Arc (Signal M r t) (Lane J Z A M) (Spot J Z M) :=
  ⟨i.1, i.1.side, i.2.1, i.2.2⟩

def keyInfo (k : Details (Surface.Stage.Symbol (M * t))) : Details (Signal M r t) :=
  (k.1, k.2.map Signal.key)

def frontInfo (e : ℕ) : Details (Signal M r t) := (Chunk.width r e, frontDecode M r t e)
def backInfo (e : ℕ) : Details (Signal M r t) := (Chunk.width t e, backDecode M r t e)

namespace Marking
variable {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e) (P : ℕ)

def info : Rules.Line S → Details (Signal M r t)
  | .inl i => keyInfo (Y.width i.1, L.signal i.1)
  | .inr (.inl (i, j)) => frontInfo ((p.1 (.inl i)).val j)
  | .inr (.inr (.inl (i, j))) => frontInfo ((p.1 (.inr i)).val j)
  | .inr (.inr (.inr (i, j))) => backInfo ((p.2 i).val j)

def record (i : Rules.Line S) : Item M r t J Z A := (m.lane i, info L p i)

variable [Field F] [Fintype E] [Fintype V] [Fintype K]

theorem side_eq (i : Rules.Line S) (b : Bool) :
    (m.lane i).side b = m.spot (side (S.backdrop.emitted p P) b i) := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ <;> cases b <;> rfl

theorem arc_eq (i : Rules.Line S) :
    (m.record L p i).arc = arc (L.script p P) m.lane m.spot i := by
  have h : info L p i = ((S.backdrop.emitted p P).width i, (L.script p P).signal i) := by
    rcases i with i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
    · exact Prod.ext rfl (decode_comp (Y.code i.1) (L.tag i.1) Signal.key).symm
    all_goals rfl
  unfold record Item.arc
  rw [h]
  exact congrArg (fun f => Arc.mk _ f _ _) (funext (m.side_eq p P i))

end Marking
end Unification.OmegaNetworks.Sphere.Print
end

/-!
# Terminal cell data

One cell's station and seam lists are in their original order. The
only extra variable information from outside that cell is membership
of key aliases in the footprints of neighboring cells.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Unification.OmegaNetworks.Sphere.Layout
open Unification.OmegaNetworks.Sphere.Order

structure Row (F Z A : Type) (M r t : ℕ) where
  number : Z
  point : F
  ext : Bool → ℕ
  reads : List A
  visible : Finset A
  label : Surface.Stage.Label F (M * r) (M * t)
  first : Fin M → ℕ
  second : Fin M → ℕ

structure Port (F J : Type) (M : ℕ) where
  edge : J × J
  point : F
  energy : Fin M → ℕ

structure Sheet (F J Z A : Type) (M r t : ℕ) where
  mark : J
  rows : List (Row F Z A M r t)
  ports : List (Port F J M)
  catalog : Finset (A × Details (Surface.Stage.Symbol (M * t)))

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)

def rowData (i : Place C) : Row F Z A M r t :=
  ⟨m.number i, (item C i).pos, fun s => cond s (L.right.ports i).length (L.left.ports i).length,
    (L.reads i).map m.key, (S.reads i).image m.key, L.label i,
    fun j => ((p.1 (.inr i)).val j).val, fun j => ((p.2 i).val j).val⟩

def portData (i : E × F) : Port F J M :=
  ⟨m.edge i.1, i.2, fun j => ((p.1 (.inl i.1)).val j).val⟩

def entry (k : K) := (m.key k, Y.width k, L.signal k)

def sheet (v : V) : Sheet F J Z A M r t :=
  ⟨m.mark v, (secondList C v).map (m.rowData L p), (C v).ports.map (m.portData p),
    (S.seen v).image (m.entry L)⟩

theorem row_mem (i : Place C) : m.rowData L p i ∈ (m.sheet L p i.1).rows := by
  apply List.mem_map_of_mem
  exact List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩

theorem row_spec {v} {i : Row F Z A M r t} (h : i ∈ (m.sheet L p v).rows) :
    ∃ j, j.1 = v ∧ m.rowData L p j = i := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
  exact ⟨_, rfl, rfl⟩

def Observes (v : V) (known : J → A → Prop) : Prop :=
  ∀ i, uses S v i → ∀ k ∈ S.seen v,
    (known (m.mark (S.src i)) (m.key k) ↔ k ∈ S.seen (S.src i)) ∧
    (known (m.mark (S.dst i)) (m.key k) ↔ k ∈ S.seen (S.dst i))

theorem observes (v : V) (known : J → A → Prop)
    (h : ∀ i, uses S v i → ∀ u, uses S u i → ∀ x, known (m.mark u) x ↔ x ∈ (S.seen u).image m.key) :
    m.Observes v known := by
  intro i hi k hk
  have one (u : V) (hu : uses S u i) : known (m.mark u) (m.key k) ↔ k ∈ S.seen u := by
    rw [h i hi u hu, Finset.mem_image]
    refine ⟨fun ⟨j, hj, he⟩ => ?_, fun h => ⟨k, h, rfl⟩⟩
    have hx : k = j := by
      rcases hi with rfl | rfl <;> rcases hu with rfl | rfl
      · exact m.atKey _ hk hj he.symm
      · exact m.across i _ _ hk hj he.symm
      · exact (m.across i _ _ hj hk he).symm
      · exact m.atKey _ hk hj he.symm
    rwa [hx]
  exact ⟨one _ (.inl rfl), one _ (.inr rfl)⟩

end Marking

namespace Sheet
variable (c : Sheet F J Z A M r t) (known : J → A → Prop)

inductive Holds : Item M r t J Z A → Prop
  | store (k) : k ∈ c.catalog → Holds (.store k.1 c.mark, keyInfo k.2)
  | relay (k z) : k ∈ c.catalog → z ∈ c.ports → known z.edge.1 k.1 → known z.edge.2 k.1 →
      Holds (.relay k.1 z.edge, keyInfo k.2)
  | reader (k i) : k ∈ c.catalog → i ∈ c.rows → k.1 ∈ i.visible →
      Holds (.reader k.1 c.mark i.number, keyInfo k.2)
  | seam (z j) : z ∈ c.ports → Holds (.seam z.edge j, frontInfo (z.energy j))
  | left (i j) : i ∈ c.rows → Holds (.left c.mark i.number j, frontInfo (i.first j))
  | right (i j) : i ∈ c.rows → Holds (.right c.mark i.number j, backInfo (i.second j))

end Sheet
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Exact coverage of the incident logical wires by the cell data -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Unification.OmegaNetworks.Sphere.Layout
open Unification.OmegaNetworks.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.lines (c : Sheet F J Z A M r t) (known : J → A → Prop) (s : Spot J Z M) :=
  {w | ∃ i, c.Holds known i ∧ i.arc = w ∧ (w.side false = s ∨ w.side true = s)}

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)
  (v : V) (known : J → A → Prop) (hk : m.Observes v known)

include hk

private theorem holds_of_contains (i : Rules.Line S) (he : contains v i) :
    (m.sheet L p v).Holds known (m.record L p i) := by
  have km (k : K) (h : k ∈ S.seen v) : m.entry L k ∈ (m.sheet L p v).catalog :=
    Finset.mem_image_of_mem _ h
  have pm (i : E) (h : uses S v i) : ∃ z, m.portData p (i, z) ∈ (m.sheet L p v).ports := by
    obtain ⟨z, hz⟩ := m.ports v i h
    exact ⟨z, List.mem_map_of_mem hz⟩
  rcases i with ⟨k, j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · have hu := Marking.known v k j he
    rcases j with j | j | j
    · change j.val = v at he
      subst v
      exact .store (m.entry L k) (km k hu)
    · obtain ⟨z, hz⟩ := pm _ he
      obtain ⟨hs, ht⟩ := hk _ he k hu
      exact .relay (m.entry L k) (m.portData p (j.val, z)) (km k hu) hz
        (hs.mpr j.property.1) (ht.mpr j.property.2)
    · change j.val.1 = v at he
      subst v
      exact .reader (m.entry L k) (m.rowData L p j.val) (km k hu) (m.row_mem L p j.val)
        (Finset.mem_image_of_mem m.key j.property)
  · obtain ⟨z, hz⟩ := pm _ he
    exact .seam (m.portData p (i, z)) x hz
  · change i.1 = v at he
    subst v
    exact .left (m.rowData L p i) x (m.row_mem L p i)
  · change i.1 = v at he
    subst v
    exact .right (m.rowData L p i) x (m.row_mem L p i)

theorem holds (i : Item M r t J Z A) :
    (m.sheet L p v).Holds known i ↔ ∃ j, contains v j ∧ m.record L p j = i := by
  refine ⟨fun h => ?_, fun ⟨j, hj, he⟩ => he ▸ m.holds_of_contains L p v known hk j hj⟩
  cases h with
  | store k hm =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨.inl ⟨i, .inl ⟨v, hi⟩⟩, rfl, rfl⟩
  | relay k z hm hz h₁ h₂ =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    have hs := S.meets v j hj
    obtain ⟨hs', ht'⟩ := hk _ hs i hi
    exact ⟨.inl ⟨i, .inr (.inl ⟨j.1, hs'.mp h₁, ht'.mp h₂⟩)⟩, hs, rfl⟩
  | reader k x hm hx hr =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    obtain ⟨l, hl, hli⟩ := Finset.mem_image.mp hr
    have he : l = i := m.atKey _ (S.within j hl) hi hli
    subst l
    exact ⟨.inl ⟨i, .inr (.inr ⟨j, hl⟩)⟩, rfl, rfl⟩
  | seam z k hz =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    exact ⟨.inr (.inl (j.1, k)), S.meets v j hj, rfl⟩
  | left x k hx =>
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    exact ⟨.inr (.inr (.inl (j, k))), rfl, rfl⟩
  | right x k hx =>
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    exact ⟨.inr (.inr (.inr (j, k))), rfl, rfl⟩

omit hk
variable [Field F] [Fintype E] [Fintype V] [Fintype K]

theorem lines (P : ℕ) (z : S.Position) (hz : m.Observes (S.home z) known) :
    (m.sheet L p (S.home z)).lines known (m.spot z) = cloud (L.script p P) m.lane m.spot z := by
  ext c
  constructor
  · rintro ⟨i, hi, rfl, h⟩
    obtain ⟨j, hj, rfl⟩ := (m.holds L p _ _ hz _).mp hi
    rw [m.arc_eq L p P] at h ⊢
    exact ⟨j, h.imp (m.reflect p P z j hj false) (m.reflect p P z j hj true), rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨_, m.holds_of_contains L p _ _ hz _ (of_touch p P _ _ h), m.arc_eq L p P i,
      h.imp (congrArg m.spot) (congrArg m.spot)⟩

end Marking
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Printing equality constraints on all the hub's ordinary wires -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Unification.OmegaNetworks.Sphere.Layout
open Unification.OmegaNetworks.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.hub (c : Sheet F J Z A M r t) (known : J → A → Prop) :
    Set (Lane J Z A M × Lane J Z A M) :=
  {p | ∃ k j data, c.Holds known (.inl (k, j), data) ∧ p = (.inl (k, j), Lane.store k c.mark)}

namespace Marking
variable [Fintype E] [Fintype V] [Fintype K]

private theorem contacts_iff (v : V) (i : S.Edge) :
    i ∈ contacts S v ↔ contains v (.inl i : Rules.Line S) := by
  simp only [contacts, Finset.mem_filter, Finset.mem_univ, true_and]
  have eq : S.source i = .inr (.inl v) ∨ S.target i = .inr (.inl v) ↔
      contains v (.inl i : Rules.Line S) := by
    rcases i with ⟨k, j|j|j⟩ <;> simp [Sharing.source, Sharing.start, Sharing.target, contains, uses]
  rw [eq]
  exact ⟨And.right, fun h => ⟨known v i.1 i.2 h, h⟩⟩

variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)
  (v : V) (seen : J → A → Prop) (hk : m.Observes v seen)

private def keyLane (i : S.Edge) := m.lane (.inl i)

include hk in
private theorem pairs_eq :
    {i | ∃ j ∈ (contacts S v).attach.toList.map (mates S v), Prod.map m.keyLane m.keyLane j = i} =
      (m.sheet L p v).hub seen := by
  ext i
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨⟨⟨k, j⟩, hj⟩, _, rfl⟩ := List.mem_map.mp h
    refine ⟨m.key k, m.ordinary j, keyInfo (Y.width k, L.signal k), ?_, rfl⟩
    exact (m.holds L p _ _ hk _).mpr ⟨.inl ⟨k, j⟩, (contacts_iff v _).mp hj, rfl⟩
  · rintro ⟨k, j, data, he, rfl⟩
    obtain ⟨e, hc, eq⟩ := (m.holds L p _ _ hk _).mp he
    have h : m.lane e = .inl (k, j) := congrArg Prod.fst eq
    rcases e with ⟨a, e⟩ | ⟨i, j'⟩ | i
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
      let t : ↥(contacts S v) := ⟨⟨a, e⟩, (contacts_iff v _).mpr hc⟩
      exact ⟨mates S v t, List.mem_map_of_mem (by simp), rfl⟩
    all_goals cases h

include hk in
theorem hub_eq [Field F] (P : ℕ) :
    policy (L.script p P) m.lane (.inl (.inr (.inl v))) = tests ((m.sheet L p v).hub seen) := by
  change operation checkPairs (((hubReads S v).map Sum.inl).map m.lane) = _
  rw [List.map_map]
  change operation checkPairs ((pairs _).map m.keyLane) = _
  rw [reindex_pairs, m.pairs_eq L p v seen hk]

end Marking
end Unification.OmegaNetworks.Sphere.Print
end

/-!
# Shape ownership

Store the two station shapes at the station's cell. A seam shape
belongs to its source cell and is indexed by its destination color.
The other end reads this same value.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Unification.OmegaNetworks.Sphere.Layout Classical

abbrev Axis (J Z : Type) := J ⊕ (Bool × Z)

variable {F U X E V K J Z A I : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

abbrev ShapeID (C : V → Surface.Cell F (M * r) (M * t) U E X) := First C ⊕ Place C

def cost (C : V → Surface.Cell F (M * r) (M * t) U E X) (e : E → ℕ) : ShapeID C → ℕ :=
  Sum.elim (firstEnergy C e) (secondEnergy C)

def halves (C : V → Surface.Cell F (M * r) (M * t) U E X) (e : E → ℕ) :
    Layout.Shapes M (cost C e) ≃ Profile C e := Equiv.sumPiEquivProdPi _

namespace Marking
variable (m : Marking S J Z A)

def address : ShapeID C → V × Axis J Z
  | .inl (.inl i) => (S.src i, .inl (m.mark (S.dst i)))
  | .inl (.inr i) => (i.1, .inr (false, m.number i))
  | .inr i => (i.1, .inr (true, m.number i))

theorem address_injective : Function.Injective m.address := by
  rintro ((i|i)|i) ((j|j)|j) h
  all_goals simp only [address, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    true_and, false_and, and_false] at h
  · have := m.seams (S.src j) i j (.inl h.1) (.inl rfl) (Prod.ext (congrArg m.mark h.1) h.2)
    rw [this]
  · rw [m.atCell _ _ h.1 h.2]
  · rw [m.atCell _ _ h.1 h.2]

variable (loc : V ↪ I) (e : E → ℕ) {z : ℕ} (hz : ∀ j, cost C e j < 2 ^ z)

def shapeSeat : ShapeID C ↪ I × Axis J Z :=
  (show ShapeID C ↪ V × Axis J Z from ⟨m.address, m.address_injective⟩).trans
    (loc.prodMap (.refl _))

def select : Transcript.Selector (Profile C e) (I × Axis J Z → Digits M z) where
  write p := Pick.write (m.shapeSeat loc) _ hz ((halves C e).symm p)
  read c := ((Pick.selector (m.shapeSeat loc) _ hz).read c).map (halves C e)
  valid c p := by
    simp only [Option.map_eq_some_iff, Transcript.Selector.valid, ← Equiv.eq_symm_apply]
    simp [Pick.selector]

theorem select_some (c : I × Axis J Z → Digits M z) :
    ((m.select loc e hz).read c).isSome ↔ Pick.accepts (m.shapeSeat loc) (cost C e) c := by
  simp [select, Pick.selector]

theorem select_seam (p : Profile C e) (i : E) (j : Fin M) :
    ((m.select loc e hz).write p (loc (S.src i), .inl (m.mark (S.dst i))) j).val =
      ((p.1 (.inl i)).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inl (.inl i)) j

theorem select_first (p : Profile C e) (i : Place C) (j : Fin M) :
    ((m.select loc e hz).write p (loc i.1, .inr (false, m.number i)) j).val =
      ((p.1 (.inr i)).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inl (.inr i)) j

theorem select_second (p : Profile C e) (i : Place C) (j : Fin M) :
    ((m.select loc e hz).write p (loc i.1, .inr (true, m.number i)) j).val =
      ((p.2 i).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inr i) j

end Marking
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Matching the printed pattern to an ordered physical table -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Frame
open Classical Unification.OmegaNetworks.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

private def applyBits (q : Assembly.Pattern F U.d 0 U.e) (j : B 0) (f : B U.e → ℕ → Bool) :=
  q.value j (fun s i => f s i.val)

private def tape (z : U.scheme.Pin r → Bool) (v : G.V) (s : B U.e) (k : ℕ) :=
  if h : k < U.scheme.width r (H.vertex v, s) then z ⟨(H.vertex v, s), ⟨k, h⟩⟩ else false

private theorem table_output (z : U.scheme.Pin r → Bool) (v : G.V) :
    U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      (N.star p v).output U.ix u (H.tape z v) := by
  have h : U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      applyBits (U := U) (U.scheme.pattern r (H.vertex v)) (H.vertex v).2.2 (H.tape z v) := by
    unfold Scheme.table applyBits
    congr 1
    funext s i
    unfold tape
    rw [dite_eq_left (show i.val < U.scheme.width r (H.vertex v, s) from i.isLt)]
    rfl
  rw [h, H.active]
  simp only [applyBits, Star.pattern]
  apply congrArg ((N.star p v).output U.ix u)
  funext s i
  have he : U.scheme.width r (H.vertex v, s) = ((N.star p v).desc U.ix u s).1 := by
    unfold Scheme.width; rw [H.active]; rfl
  unfold tape
  split_ifs <;> first | rfl | omega

theorem left (v : G.V) (j : Fin (p.left.ports v).length) :
    H.ends (.inl (.inl (p.left.enum.get v j))) = H.outer v false j :=
  H.at_end ⟨false, .inl ⟨v, j⟩⟩

theorem right (v : G.V) (j : Fin (p.right.ports v).length) :
    H.ends (.inr (.inl (p.right.enum.get v j))) = H.outer v true j :=
  H.at_end ⟨true, .inl ⟨v, j⟩⟩

theorem lbit (t : G.Bit) : H.ends (.inl (.inr t)) = H.inner false t.1 t.2 :=
  H.at_end ⟨false, .inr t⟩

theorem rbit (t : G.Bit) : H.ends (.inr (.inr t)) = H.inner true t.1 t.2 :=
  H.at_end ⟨true, .inr t⟩

private theorem read_out (z : U.scheme.Pin r → Bool) (v : G.V) (s : Bool) :
    (List.ofFn fun i : Fin ((N.star p v).ext s) => H.tape z v (U.ix (s, none)) i) =
      List.ofFn (fun i => z (H.outer v s i)) := by
  apply congrArg List.ofFn
  funext i
  rw [tape, dite_eq_left (show i.val < U.scheme.width r (H.exterior v s) by
    rw [(H.exterior_info v s).1]; exact i.isLt)]
  rfl

private def contents (z : U.scheme.Pin r → Bool) (v : G.V) :=
  (N.star p v).body U.ix u (H.tape z v)

private theorem contents_at (z : U.scheme.Pin r → Bool) (s : Bool) (e : G.E) :
    H.contents z (side G s e) s (N.lane e) = List.ofFn (fun i => z (H.inner s e i)) := by
  unfold contents Star.body
  rw [N.link_at]
  apply congrArg List.ofFn
  funext i
  rw [dite_eq_left ((H.unit_lt e i).trans_le (H.bound e))]
  change H.tape z _ (H.unit s e (H.unitIndex e i)).2 _ = _
  have hj := (H.inner s e i).2.isLt
  unfold tape
  split_ifs with hh
  swap
  · exact (hh hj).elim
  rfl

private theorem local_congr (s : Order.Script G α) (v : G.V) (x y : List Bool) (f g : G.E → Option α)
    (h : ∀ e, G.src e = v ∨ G.dst e = v → f e = g e) :
    s.localValue v x y f = s.localValue v x y g := by
  have hc : (∀ e, G.src e = v → f e ≠ none) ↔ ∀ e, G.src e = v → g e ≠ none :=
    forall₂_congr fun e he => by rw [h e (.inl he)]
  have hr : (∀ e ∈ s.reads v, f e ≠ none) ↔ ∀ e ∈ s.reads v, g e ≠ none :=
    forall₂_congr fun e he => by rw [h e (s.incident _ _ he)]
  have hv : (s.reads v).filterMap f = (s.reads v).filterMap g :=
    List.filterMap_congr fun e he => h e (s.incident _ _ he)
  simp only [Order.Script.localValue, hc, hr, hv]

theorem value (z : U.scheme.Pin r → Bool) (v : G.V) :
    U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      p.drawing.diagram.weight v ((z ∘ H.ends) ∘ .inl) ((z ∘ H.ends) ∘ .inr) := by
  rw [H.table_output, p.weight_eq]
  unfold Star.output
  simp only [H.read_out]
  have hl : List.ofFn (fun i => z (H.outer v false i)) =
      (p.left.ports v).map (fun i => z (H.ends (.inl (.inl i)))) := by
    rw [← p.left.values]
    exact congrArg List.ofFn (funext fun i => congrArg z (H.left v i).symm)
  have hr : List.ofFn (fun i => z (H.outer v true i)) =
      (p.right.ports v).map (fun i => z (H.ends (.inr (.inl i)))) := by
    rw [← p.right.values]
    exact congrArg List.ofFn (funext fun i => congrArg z (H.right v i).symm)
  rw [hl, hr]
  apply local_congr
  intro e he
  change p.signal e (H.contents z v (decide (G.src e ≠ v)) (N.lane e)) = _
  by_cases h : G.src e = v
  · subst v
    have hh := H.contents_at z false e
    change H.contents z (G.src e) false _ = _ at hh
    simp only [Order.Script.token, ne_eq, not_true_eq_false, decide_false, ite_true, hh, Function.comp_apply, H.lbit]
  · have hv := he.resolve_left h
    subst v
    have hh := H.contents_at z true e
    change H.contents z (G.dst e) true _ = _ at hh
    simp only [Order.Script.token, ne_eq, h, not_false_eq_true, decide_true, ite_false, hh, Function.comp_apply, H.rbit]

end Unification.OmegaNetworks.Sphere.Print.Frame
end

/-! # Capacity and energy bounds for indexed station tables -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input.FinalBounds
open Sphere SphereScale Surface
open Sphere.Layout (Alphabet Key Sharing Place)
open scoped Classical

variable {F Z X : Type} [Field F] {x y : Wire} {h D T b d g M r t σ j : ℕ} {W : ℝ}
  {P : Input F x y h D T (d * b) g W} {Y : Alphabet P.Occupied}
  {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X} {Q : Key.Source Y x y s}
  (bound : P.FinalBounds Q σ j) (sc : Scales g σ D T j b d)

omit [Field F] in
include bound sc in
theorem shape_bound (i : Print.ShapeID s.scene.cell) : Print.cost s.scene.cell s.scene.level i ≤
    depth σ D g j (d * b) := by
  rcases i with ((i|i)|i)
  · exact (bound.seamEnergy i).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ sc.pos))
  · exact ((Nat.le_mul_of_pos_left _ sc.pos).trans (Nat.le_add_right _ _)).trans (bound.energy i)
  · exact (Nat.le_add_left _ _).trans (bound.energy i)

end Unification.OmegaNetworks.Rounds.Input.FinalBounds

namespace Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo
open Classical Rounds
variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k σ j B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  [Fintype E] [Fintype V] [Fintype K]

omit [Fintype K] in
theorem Raw.with_steer (hr : G.Raw σ j B m e thin selector) (s : Steering P.adj (D ^ k)) :
    ({G with steer := s} : S.Geo P k).Raw σ j B m e thin selector :=
  ⟨hr.occupied, hr.seams, hr.seamEnergy, hr.energy, hr.collected, hr.collectors, hr.exterior, hr.square,
    hr.light, hr.heavy, hr.auxiliary, hr.residue, hr.keys, hr.keyWidth, hr.selectorWidth, hr.reads⟩

variable [Field F] {n u A : ℕ} (hD : D = 2 ^ n) (hd : 4 ≤ D) (hu : 0 < u)
  (p : Profile C e) (hs : Concentrated P (G.output hD hd p j hu) A n σ)

include hs in
theorem capacity (hA : 1 ≤ A) {cap : ℕ} (hc : A * D * T ≤ u * cap) (i : (S.backdrop.emitted p j).E) :
    Diagram.padWidth u ((S.backdrop.emitted p j).width i) / u ≤ cap := by
  let H := G.layout hD hd p j
  let B := S.backdrop.emitted p j
  have he := H.arity_max (G.external hD hd p j) hu hs (by omega) hA (.inl (B.src i))
  have h₁ := Fanout.source_arity (B.pad u) i
  have h₂ := Routes.old_arity (H.pad u).route (B.src i)
  have hw : Diagram.padWidth u (B.width i) ≤ u * cap := h₁.trans (h₂.ge.trans (he.trans hc))
  exact (Nat.div_le_div_right hw).trans_eq (Nat.mul_div_cancel_left _ hu)

end Unification.OmegaNetworks.Sphere.Layout.Sharing.Geo
end

/-! # A directed, unit-width presentation of the full ordered diagram -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Frame
open Classical Unification.OmegaNetworks.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

def seating : Seating U.scheme r p.drawing.diagram where
  vertex := H.vertex
  ends := H.ends
  station := H.owner
  value := H.value
  empty v hv t := by
    have he (q : Assembly.Pattern F U.d 0 U.e) (h : q = Star.vacant)
        (x : ∀ s, Fin (q.width v.2.2 s) → Bool) : q.value v.2.2 x = 1 := by subst q; rfl
    exact he _ (H.inactive v hv) _

def presentation : U.scheme.Presentation r p.drawing.diagram where
  toSeating := H.seating.seat
  proper := H.proper
  internal e := by
    rw [H.seating.ends_eq]
    change U.scheme.Joins r (H.ends (.inl (.inr e))) (H.ends (.inr (.inr e)))
    rw [H.lbit, H.rbit]
    exact ⟨(H.unit_info false e.1 _ (H.unit_lt _ e.2)).2.2, rfl⟩
  input i := by
    obtain ⟨⟨v, j⟩, rfl⟩ := p.left.enum.full.surjective i
    rw [H.seating.ends_eq]
    change U.scheme.peer r (H.ends (.inl (.inl (p.left.enum.get v j)))).1 = none
    rw [H.left v j]
    exact (H.exterior_info v false).2.2
  output i := by
    obtain ⟨⟨v, j⟩, rfl⟩ := p.right.enum.full.surjective i
    rw [H.seating.ends_eq]
    change U.scheme.peer r (H.ends (.inr (.inl (p.right.enum.get v j)))).1 = none
    rw [H.right v j]
    exact (H.exterior_info v true).2.2

theorem vertex_eq : H.presentation.vertex = H.vertex := rfl

theorem ends_eq : H.presentation.toSeating.ends = H.ends := H.seating.ends_eq

theorem directed : H.presentation.Directed := by
  intro q
  rw [H.ends_eq]
  exact H.directed_end q

include H in
theorem uniform (i : U.scheme.Span) (hi : (U.scheme.peer r i).isSome) : U.scheme.width r i = u := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨s, e, t, ht, rfl, _⟩ := H.peer_spec _ _ hj
  exact (H.unit_info s e t ht).1

theorem neighbor (v w : G.V) (i j : B U.e)
    (h : U.scheme.peer r (H.vertex v, i) = some (H.vertex w, j)) :
    (U.scheme.pattern r (H.vertex v)).peer 0 i = some (N.near v w, 0, j) := by
  obtain ⟨s, e, l, hl, hi, hj⟩ := H.peer_spec _ _ h
  obtain ⟨hv, rfl⟩ := Prod.mk.inj hi
  obtain ⟨hw, rfl⟩ := Prod.mk.inj hj
  rw [H.vertex.injective hv, H.vertex.injective hw]
  exact H.unit_local s e l hl

end Unification.OmegaNetworks.Sphere.Print.Frame
end

/-! # A local printer for all the physical descendants of a station -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Unification.OmegaNetworks.Sphere.Layout Coloring Classical

structure Inventory (F α A X : Type) where
  ext : Bool → ℕ
  lines : Set (Arc α A X)
  command : Policy F α A

variable {F X A α I V : Type} [Field F] {a b : Wire} {d z : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def describe (p : Order.Script G α) (lane : G.E → A) (name : G.V → X) (v : G.V) :
    Inventory F α A X := ⟨Names.extSize p v, cloud p lane name v, policy p lane v⟩

def Inventory.star (c : Inventory F α A X) (x : Node X d) (u : ℕ) (w : Branch X d)
    (near : Node X d → Node X d → B z) : Star F (Layer A d) z :=
  printStar x (channels x w u c.lines) near (if x.isLeft then c.ext else fun _ => 0)
    (routePolicy x w c.lines c.command)

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A) (hu : Unique G lane)
  (idx : Node G.V d → Node G.V d → B z)

abbrev routeNames : Names (H.pad u).route.net (Layer A d) z := Unique.names (layer H u lane) (unique_layer H u lane hu) idx

/-- The inventory, branch assignments on its endpoints and neighbor
indices suffice for the whole star on any of the station's host slots. -/
theorem printed (p : Order.Script G α) (name : G.V → X) (v : Node G.V d)
    (hs : Same name (root v)) (w : Branch X d)
    (hf : ∀ e, touches G (root v) e → Follows H name w e)
    (near : Node X d → Node X d → B z)
    (hn : ∀ b e, side (H.pad u).route.net b e = v →
      near (lift name v) (lift name (side (H.pad u).route.net (!b) e)) =
        idx v (side (H.pad u).route.net (!b) e)) :
    (routeNames H u lane hu idx).star ((p.pad u).route (H.pad u).route) v =
      (describe p lane name (root v)).star (lift name v) u w near := by
  let N := routeNames H u lane hu idx
  let q := (p.pad u).route (H.pad u).route
  have h : Names.extSize q v = if (lift name v).isLeft then Names.extSize p (root v) else fun _ => 0 := by
    cases v <;> funext s <;> cases s <;> rfl
  calc
    _ = printStar (lift name v) (cloud q (layer H u lane) (lift name) v) near
        (Names.extSize q v) (policy q (layer H u lane) v) := by
      apply star_eq N q v (lift name) (unique_layer H u lane hu) (same_layer H u name v hs)
      intro b e he
      change _ = idx (side _ b e) (side _ (!b) e)
      rw [he]
      exact hn b e he
    _ = _ := by
      rw [h]
      unfold q
      rw [routed_cloud H u lane p name w v hs hf, policy_routed H u lane p name w hu v hs hf]
      rfl

end Unification.OmegaNetworks.Sphere.Print
end

/-!
# Static local navigation

A guide remembers no long host names. It stores the short branch
addresses and neighbor indices between the possible slots of a cell
and its neighbors. These functions are shared across all blocks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Unification.OmegaNetworks.Sphere.Layout Coloring

variable {F V X Y I α A : Type} {d z : ℕ}

structure Guide (X : Type) (d z : ℕ) where
  branch : Branch X d
  next : Node X d → Node X d → B z

def Guide.make (T : Trie V d) (index : Node V d → Node V d → B z) (find : X → V) :
    Guide X d z where
  branch x y := T.address (find x) (find y)
  next x y := index (lift find x) (lift find y)

def Guide.emit [Field F] (W : Guide X d z) (v : Node X d) (u : ℕ)
    (p : Option (Inventory F α A X)) : Option (Star F (Layer A d) z) :=
  p.map (fun s => s.star v u W.branch W.next)

variable {a b : Wire} {G : Bundled F a b} {T : Trie V d} (H : Fanout G T I)
  (idx : Node V d → Node V d → B z)

def pointer (v w : Node G.V d) := idx (H.place v).1 (H.place w).1

def Locates (name : G.V → X) (find : X → V) (v : G.V) :=
  ∀ w, (w = v ∨ ∃ e, touches G v e ∧ touches G w e) → find (name w) = (H.site w).1

private theorem lift_name (name : G.V → X) (find : X → V) (v : Node G.V d)
    (h : find (name (root v)) = (H.site (root v)).1) :
    lift find (lift name v) = (H.place v).1 := by
  cases v with
  | inl v => exact congrArg Sum.inl h
  | inr v => exact congrArg (fun x => Sum.inr (x, v.2)) h

variable [Field F]

theorem print_local (u : ℕ) (lane : G.E → A) (hu : Unique G lane) (p : Order.Script G α)
    (name : G.V → X) (v : Node G.V d) (hs : Same name (root v))
    (find : X → V) (hf : Locates H name find (root v)) :
    (Guide.make T idx find).emit (lift name v) u (some (describe p lane name (root v))) =
      some ((routeNames H u lane hu (pointer H idx)).star ((p.pad u).route (H.pad u).route) v) := by
  let W := Guide.make T idx find
  have follows (e : G.E) (he : touches G (root v) e) : Follows H name W.branch e := by
    intro s
    change T.address (find (name _)) (find (name _)) = _
    have ht (s : Bool) := hf _ (.inr ⟨e, he, touches_side _ s e⟩)
    rw [ht, ht]
  have step b i (h : side (H.pad u).route.net b i = v) :
      W.next (lift name v) (lift name (side (H.pad u).route.net (!b) i)) =
        pointer H idx v (side (H.pad u).route.net (!b) i) := by
    let w := side (H.pad u).route.net (!b) i
    have hv : touches G (root v) i.1 := h ▸ end_root H u b i
    change idx (lift find (lift name v)) (lift find (lift name w)) = _
    rw [lift_name H name find v (hf _ (.inl rfl)),
      lift_name H name find w (hf _ (.inr ⟨i.1, hv, end_root H u (!b) i⟩))]
    rfl
  exact congrArg some (printed H u lane hu (pointer H idx) p name v hs W.branch follows W.next step).symm

end Unification.OmegaNetworks.Sphere.Print
end

/-! Local programs, including the order of all station and sphere operands. -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Unification.OmegaNetworks.Sphere.Layout
open Unification.OmegaNetworks.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.get (c : Sheet F J Z A M r t) (z : Z) :=
  if h : ∃ i ∈ c.rows, i.number = z then some h.choose else none

theorem Sheet.get_spec (c : Sheet F J Z A M r t) {z : Z} {i} (h : c.get z = some i) :
    i ∈ c.rows ∧ i.number = z := by
  unfold get at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec

def Row.operands (i : Row F Z A M r t) (v : J) : List (Lane J Z A M) :=
  i.reads.map (fun k => .reader k v i.number) ++ List.ofFn (Lane.left v i.number) ++
    List.ofFn (Lane.right v i.number)

namespace Sheet
variable [Field F] (c : Sheet F J Z A M r t) (P : ℕ)

def first (j : Fin M) : Policy F (Signal M r t) (Lane J Z A M) :=
  operation (chamber Signal.first
    (c.rows.map (fun i => i.point ^ P) ++ c.ports.map (fun i => i.point ^ P)))
    (c.rows.map (fun i => Lane.left c.mark i.number j) ++ c.ports.map (fun i => Lane.seam i.edge j))

def second (j : Fin M) : Policy F (Signal M r t) (Lane J Z A M) :=
  operation (chamber Signal.second (c.rows.map Row.point))
    (c.rows.map (fun i => Lane.right c.mark i.number j))

def job (known : J → A → Prop) (z : Spot J Z M) :
    Option ((Bool → ℕ) × Policy F (Signal M r t) (Lane J Z A M)) :=
  match z.2 with
  | .inl i => (c.get i).map (fun j => (j.ext, operation (load j.label) (j.operands c.mark)))
  | .inr (.inl false) => some (fun _ => 0, tests (c.hub known))
  | .inr (.inl true) => some (fun _ => 0, operation (fun _ _ _ => 1) [])
  | .inr (.inr (.inl j)) => some (fun _ => 0, c.first P j)
  | .inr (.inr (.inr j)) => some (fun _ => 0, c.second j)

def inventory (known : J → A → Prop) (z : Spot J Z M) :
    Option (Inventory F (Signal M r t) (Lane J Z A M) (Spot J Z M)) :=
  if z.1 = c.mark then (c.job P known z).map (fun x => ⟨x.1, c.lines known z, x.2⟩) else none

end Sheet

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)

theorem get_eq (i : Place C) :
    (m.sheet L p i.1).get (m.number i) = some (m.rowData L p i) := by
  have h : ∃ j ∈ (m.sheet L p i.1).rows, j.number = m.number i :=
    ⟨_, m.row_mem L p i, rfl⟩
  rw [Sheet.get, dite_eq_left h]
  obtain ⟨j, hj, he⟩ := m.row_spec L p h.choose_spec.1
  have hn := h.choose_spec.2
  rw [← he] at hn ⊢
  rw [m.atCell j i hj hn]

variable [Field F] [Fintype E] [Fintype V] [Fintype K] (P : ℕ)

omit [Field F] in
private theorem row_operands (i : Place C) :
    (L.operands (.inl (.inl i))).map m.lane = (m.rowData L p i).operands (m.mark i.1) := by
  simp only [Rules.operands, Row.operands, rowData, List.map_append, List.map_map, List.map_ofFn]
  congr 2
  rw [← List.attach_map_val (l := L.reads i)]
  rfl

theorem first_eq (v : V) (j : Fin M) :
    policy (L.script p P) m.lane (.inr (.inl (v, j))) = (m.sheet L p v).first P j := by
  change operation (chamber Signal.first ((firstList C v).map (firstPoint C P)))
    (((firstList C v).map (Rules.first j)).map m.lane) = _
  unfold Sheet.first sheet
  simp only [firstList, secondList, List.map_append, List.map_map]
  rfl

theorem second_eq (v : V) (j : Fin M) :
    policy (L.script p P) m.lane (.inr (.inr (v, j))) = (m.sheet L p v).second j := by
  change operation (chamber Signal.second ((secondList C v).map (secondPoint C)))
    (((secondList C v).map (fun i => Rules.back i j)).map m.lane) = _
  unfold Sheet.second sheet
  simp only [secondList, List.map_map]
  rfl

private theorem job_eq (known : J → A → Prop) (s : S.Position) (h : m.Observes (S.home s) known) :
    (m.sheet L p (S.home s)).job P known (m.spot s) =
      some (Names.extSize (L.script p P) s, policy (L.script p P) m.lane s) := by
  rcases s with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · change ((m.sheet L p i.1).get (m.number i)).map _ = _
    rw [m.get_eq, Option.map_some]
    change some ((m.rowData L p i).ext, operation (load (L.label i))
      ((m.rowData L p i).operands (m.mark i.1))) = _
    rw [← m.row_operands]
    rfl
  · rw [m.hub_eq L p v known h]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · rw [m.first_eq]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · rw [m.second_eq]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl

theorem inventory_eq (known : J → A → Prop) (s : S.Position) (h : m.Observes (S.home s) known) :
    (m.sheet L p (S.home s)).inventory P known (m.spot s) =
      some (describe (L.script p P) m.lane m.spot s) := by
  have he : (m.spot s).1 = (m.sheet L p (S.home s)).mark := m.home_mark s
  rw [Sheet.inventory, ite_eq_left he, m.job_eq L p P known s h, Option.map_some]
  rw [m.lines L p known P s h]
  rfl

omit [Fintype E] [Fintype V] [Fintype K] in
theorem inventory_live (known : J → A → Prop) (v : V) (s : Spot J Z M)
    (h : ((m.sheet L p v).inventory P known s).isSome) :
    ∃ z, S.home z = v ∧ m.spot z = s := by
  unfold Sheet.inventory at h
  split_ifs at h with he
  swap
  · contradiction
  obtain ⟨j, i | (_ | _) | i | i⟩ := s
  all_goals change j = m.mark v at he
  all_goals subst j
  · change ((m.sheet L p v).get i |>.map _ |>.map _).isSome at h
    obtain ⟨u, hu⟩ : ∃ u, (m.sheet L p v).get i = some u := by
      cases eq : (m.sheet L p v).get i
      · simp [eq] at h
      · exact ⟨_, rfl⟩
    obtain ⟨hm, hn⟩ := (m.sheet L p v).get_spec hu
    obtain ⟨z, hz, rfl⟩ := m.row_spec L p hm
    exact ⟨.inl (.inl z), hz, Prod.ext (congrArg m.mark hz) (congrArg Sum.inl hn)⟩
  · exact ⟨.inl (.inr (.inl v)), rfl, rfl⟩
  · exact ⟨.inl (.inr (.inr v)), rfl, rfl⟩
  · exact ⟨.inr (.inl (v, i)), rfl, rfl⟩
  · exact ⟨.inr (.inr (v, i)), rfl, rfl⟩

end Marking
end Unification.OmegaNetworks.Sphere.Print
end

/-!
# Local requests for printed patterns

A cell has one sheet for all its descendants. Footprints of neighbor
cells are addressed by color rather than by absolute position.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Unification.OmegaNetworks.Sphere.Layout Coloring Assembly

structure Request (F J Z A : Type) (M r t d z : ℕ) where
  sheet : Sheet F J Z A M r t
  footprint : Finset (J × A)
  guide : Guide (Spot J Z M) d z
  seat : Node (Spot J Z M) d

variable {F J Z A : Type} [Field F] {M r t d z c s : ℕ}

def Request.known (q : Request F J Z A M r t d z) (v : J) (k : A) := (v, k) ∈ q.footprint

def Request.emit (q : Request F J Z A M r t d z) (P u : ℕ) :=
  q.guide.emit q.seat u (q.sheet.inventory P q.known (root q.seat))

def pattern (x : Option (Request F J Z A M r t d z)) (P u : ℕ)
    (ix : Band (Layer (Lane J Z A M) d) c ↪ B s) :=
  ((x.bind fun q => q.emit P u).map fun b => b.pattern ix u).getD Star.vacant

theorem root_lift {V X : Type} (f : V → X) (v : Node V d) : root (lift f v) = f (root v) := by
  cases v <;> rfl

namespace Marking
variable {U X E V K : Type} [Fintype E] [Fintype V] [Fintype K]
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (m : Marking S J Z A) (L : Order.Rules S) {e : E → ℕ} (p : Profile C e)
  (P u : ℕ) {I V' : Type} {T : Trie V' d} (H : Fanout (S.backdrop.emitted p P) T I)
  (idx : Node V' d → Node V' d → B z)

abbrev names := routeNames H u m.lane (m.unique p P) (pointer H idx)

theorem emit_eq (v : Node S.Position d) (x : Request F J Z A M r t d z)
    (h : x.sheet = m.sheet L p (S.home (root v)))
    (hobs : m.Observes (S.home (root v)) x.known) (hseat : x.seat = lift m.spot v)
    (find : Spot J Z M → V') (hloc : Locates H m.spot find (root v))
    (hg : x.guide = Guide.make T idx find) :
    x.emit P u = some ((m.names p P u H idx).star (((L.script p P).pad u).route (H.pad u).route) v) := by
  rw [Request.emit, hseat, hg, h, root_lift, m.inventory_eq L p P _ _ hobs]
  exact print_local H idx u m.lane (m.unique p P) (L.script p P) m.spot v (m.same p P _) find hloc

omit [Fintype E] [Fintype V] [Fintype K] in
theorem emit_live (v : V) (x : Request F J Z A M r t d z) (h : x.sheet = m.sheet L p v)
    (hx : (x.emit P u).isSome) :
    ∃ w : Node S.Position d, S.home (root w) = v ∧ lift m.spot w = x.seat := by
  have hr : ((m.sheet L p v).inventory P x.known (root x.seat)).isSome := by
    simpa [Request.emit, Guide.emit, h] using hx
  obtain ⟨w, hw, he⟩ := m.inventory_live L p P _ _ _ hr
  cases eq : x.seat with
  | inl s =>
    rw [eq] at he
    exact ⟨.inl w, hw, congrArg Sum.inl he⟩
  | inr s =>
    rw [eq] at he
    exact ⟨.inr (w, s.2), hw, congrArg (fun t => Sum.inr (t, s.2)) he⟩

end Marking
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Static host information for one colored cell -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Coloring Rounds
open Unification.OmegaNetworks.Sphere.Layout (Sharing Place Profile Alphabet Node)

abbrev Number (D k : ℕ) := Bool × Fin (D ^ k)
abbrev Bench (V : Type) (M D k : ℕ) := V × Sharing.Slot M D k
abbrev Host (V : Type) (M D k d : ℕ) := Node (Bench V M D k) (Sharing.radius k * d)

variable {F U X E V K J A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d z : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  (G : S.Geo P k) (m : Marking S J (Number D k) A)

structure Compass where
  color : P.V → J
  distinct : ∀ v, Set.InjOn color (insert v (P.adj v) : Finset P.V)
  cell : ∀ v, m.mark v = color (G.site v).1
  row : ∀ i, m.number i = (decide (G.frozen i), Fin.castLE (G.count i.1) i.2)

namespace Compass
variable {G m} (B : Compass G m)

def find (v : P.V) (j : J) :=
  if h : ∃ w ∈ insert v (P.adj v), B.color w = j then h.choose else v

theorem location (v w : P.V) (hw : w ∈ insert v (P.adj v)) : B.find v (B.color w) = w := by
  have h : ∃ i ∈ insert v (P.adj v), B.color i = B.color w := ⟨w, hw, rfl⟩
  rw [find, dite_eq_left h]
  exact B.distinct v h.choose_spec.1 hw h.choose_spec.2

abbrev paint : Bench P.V M D k → Spot J (Number D k) M := Prod.map B.color id
abbrev resolve (v : P.V) : Spot J (Number D k) M → Bench P.V M D k := Prod.map (B.find v) id

def seat (v : Host P.V M D k d) := lift B.paint v

theorem spot (i : S.Position) : m.spot i = B.paint (G.place i).1 := by
  rcases i with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  all_goals simp [Marking.spot, paint, Sharing.Geo.place, Sharing.Geo.slot, Sharing.home,
    Layout.Grid.point, B.row, B.cell]

variable (hD : D = 2 ^ d) (hd : 4 ≤ D)
  (idx : Host P.V M D k d → Host P.V M D k d → Coloring.B z)

def guide (v : P.V) := Guide.make (G.tree hD hd) idx (B.resolve v)

variable [Field F] [Fintype E] [Fintype V] [Fintype K]
  {e : E → ℕ} (p : Profile C e) (L : ℕ)

theorem seat_eq (v : Node S.Position (Sharing.radius k * d)) :
    B.seat ((G.layout hD hd p L).place v).1 = lift m.spot v := by
  cases v with
  | inl v => exact congrArg Sum.inl (B.spot v).symm
  | inr v => exact congrArg (fun i => Sum.inr (i, v.2)) (B.spot v.1).symm

theorem home_eq (v : Node S.Position (Sharing.radius k * d)) :
    ((root ((G.layout hD hd p L).place v).1).1, ((G.layout hD hd p L).place v).2) =
      G.site (S.home (root v)) := by cases v <;> rfl

theorem locates (v : S.Position) :
    Locates (G.layout hD hd p L) m.spot (B.resolve (G.site (S.home v)).1) v := by
  intro w hw
  have hnear {x y : S.Position} (i : (S.backdrop.emitted p L).E)
      (hx : (S.backdrop.emitted p L).src i = x) (hy : (S.backdrop.emitted p L).dst i = y) :
      (G.site (S.home y)).1 ∈ insert (G.site (S.home x)).1 (P.adj (G.site (S.home x)).1) := by
    have h := (G.layout hD hd p L).near i
    change (G.place _).1 ∈ G.neighbors (G.place _).1 at h
    rw [hx, hy] at h
    exact (Finset.mem_product.mp h).1
  have hit : (G.site (S.home w)).1 ∈ insert (G.site (S.home v)).1 (P.adj (G.site (S.home v)).1) := by
    rcases hw with rfl | ⟨i, hv, hv'⟩
    · simp
    rcases hv with hv|hv <;> rcases hv' with hw|hw
    · rw [← hw, hv]; simp
    · exact hnear i hv hw
    · exact Finset.mem_insert.mpr ((Finset.mem_insert.mp (hnear i hw hv)).imp Eq.symm (P.sym _ _))
    · rw [← hw, hv]; simp
  rw [B.spot]
  exact Prod.ext (B.location _ _ hit) rfl

end Compass
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Active and vacant slots in a local emission -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Rounds
open Unification.OmegaNetworks.Sphere.Layout (Sharing Place Profile Alphabet Node)

abbrev Page (F J Z A : Type) (M r t : ℕ) := Sheet F J Z A M r t × Finset (J × A)

namespace Compass
variable {F U X E V K J A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d z : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {m : Marking S J (Number D k) A}
  (B : Compass G m) (hD : D = 2 ^ d) (hd : 4 ≤ D)
  (idx : Host P.V M D k d → Host P.V M D k d → Coloring.B z)

def request (v : Host P.V M D k d) (pg : Page F J (Number D k) A M r t) :
    Request F J (Number D k) A M r t (Sharing.radius k * d) z :=
  ⟨pg.1, pg.2, B.guide hD hd idx (root v).1, B.seat v⟩

def requestAt (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))
    (v : Host P.V M D k d × Packing.Cell h) :=
  (pages ((root v.1).1, v.2)).map (B.request hD hd idx v.1)

private theorem seat_inj {x y : Host P.V M D k d} (hh : (root x).1 = (root y).1)
    (he : B.seat x = B.seat y) : x = y :=
  lift_eq (fun h => Prod.ext hh (congrArg (fun i : Spot J (Number D k) M => i.2) h)) he

variable [Field F] [Fintype E] [Fintype V] [Fintype K]
  {e : E → ℕ} (p : Profile C e) (L u : ℕ) (q : Order.Rules S)
  (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))

structure Ready : Prop where
  active : ∀ v, ∃ f, pages (G.site v) = some (m.sheet q p v, f) ∧
    m.Observes v (fun j a => (j, a) ∈ f)
  inactive : ∀ v ∉ Set.range G.site, pages v = none

local notation "H" => G.layout hD hd p L

theorem print_active (hs : Ready (G := G) (m := m) p q pages) (v : Node S.Position (Sharing.radius k * d)) :
    ((B.requestAt hD hd idx pages ((H).place v)).bind fun a => a.emit L u) =
      some ((m.names p L u H idx).star ((H).routed (q.script p L) u) v) := by
  obtain ⟨f, hf, ha⟩ := hs.active (S.home (root v))
  have hh := home_eq (G := G) hD hd p L v
  rw [requestAt, hh, hf, Option.map_some, Option.bind_some]
  apply m.emit_eq q p L u H idx v (B.request hD hd idx ((H).place v).1 (_, f)) rfl ha (B.seat_eq hD hd p L v)
    _ (B.locates hD hd p L (root v))
  exact congrArg (B.guide hD hd idx) (congrArg Prod.fst hh)

theorem print_vacant (hs : Ready (G := G) (m := m) p q pages)
    (x : Host P.V M D k d × Packing.Cell h) (hx : x ∉ Set.range (H).place) :
    ((B.requestAt hD hd idx pages x).bind fun a => a.emit L u) = none := by
  by_cases hv : ((root x.1).1, x.2) ∈ Set.range G.site
  swap
  · simp [requestAt, hs.inactive _ hv]
  obtain ⟨v, he⟩ := hv
  obtain ⟨f, hf, _⟩ := hs.active v
  rw [requestAt, ← he, hf, Option.map_some, Option.bind_some]
  by_contra hne
  obtain ⟨w, hw, ha⟩ := m.emit_live q p L u v (B.request hD hd idx x.1 (m.sheet q p v, f))
    rfl (Option.isSome_iff_ne_none.mpr hne)
  have hh := home_eq (G := G) hD hd p L w
  rw [hw, he] at hh
  exact hx ⟨w, Prod.ext (B.seat_inj (Prod.mk.inj hh).1 ((B.seat_eq hD hd p L w).trans ha))
    (Prod.mk.inj hh).2⟩

end Compass
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Building a directed presentation from printed occurrence rows -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Rounds Coloring
open Unification.OmegaNetworks.Sphere.Layout (Sharing Place Profile Alphabet Node)

def Engine.seat {F A V I : Type} (U : Engine F A) (host : V ↪ B U.m) (block : I ↪ B U.h) :
    V × I ↪ U.scheme.Vtx :=
  ⟨fun x => (host x.1, block x.2, 0), fun _ _ h =>
    Prod.ext (host.injective (congrArg Prod.fst h)) (block.injective (congrArg (fun y => y.2.1) h))⟩

namespace Compass
variable {F T X E V K J A : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D W₀ R g k d : ℕ} {W : ℝ} {P : Input F a b h D W₀ R g W}
  {G : S.Geo P k} {m : Marking S J (Number D k) A} (T : Compass G m)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) {e : E → ℕ} (p : Profile C e) (L u : ℕ) (q : Order.Rules S)

abbrev FinalLane (J A : Type) (M D k d : ℕ) := Layer (Lane J (Number D k) A M) (Sharing.radius k * d)

variable {U : Engine F (FinalLane J A M D k d)}
  (host : Host P.V M D k d ↪ B U.m) (block : Packing.Cell h ↪ B U.h)
  (idx : Host P.V M D k d → Host P.V M D k d → B U.d)
  (rows : U.scheme.format.obj)
  (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))

local notation "H" => G.layout hD hd p L

def vertex : Node S.Position (Sharing.radius k * d) ↪ U.scheme.Vtx :=
  (show Node S.Position (Sharing.radius k * d) ↪ _ from ⟨(H).place, (H).injective⟩).trans
    (U.seat host block)

structure Prints : Prop where
  pattern : ∀ i, U.scheme.pattern rows (U.seat host block i) =
    Print.pattern (T.requestAt hD hd idx pages i) L u U.ix
  padding : ∀ i ∉ Set.range (U.seat host block), U.scheme.pattern rows i = Star.vacant
  nav : ∀ v w, w ∈ (G.tree hD hd).adj v → (rows (host v)).1 (idx v w) = host w

def frame (hu : 0 < u) (hw : ∀ i, Diagram.padWidth u ((S.backdrop.emitted p L).width i) / u ≤ U.cap)
    (hs : Ready (G := G) (m := m) p q pages)
    (hr : T.Prints hD hd L u host block idx rows pages) :
    Frame U rows (m.names p L u H idx) ((H).routed (q.script p L) u) u where
  vertex := vertex (G := G) hD hd p L host block
  pos := hu
  width i := Diagram.dvd_padWidth hu _
  bound i := hw i.1
  active v := by
    change U.scheme.pattern rows (U.seat host block ((H).place v)) = _
    rw [hr.pattern, Print.pattern, T.print_active hD hd idx p L u q pages hs]
    rfl
  inactive v hv := by
    by_cases hx : v ∈ Set.range (U.seat host block)
    · obtain ⟨z, rfl⟩ := hx
      have hz : z ∉ Set.range (H).place := fun ⟨w, h⟩ => hv ⟨w, congrArg (U.seat host block) h⟩
      rw [hr.pattern, Print.pattern, T.print_vacant hD hd idx p L u q pages hs _ hz]
      rfl
    · exact hr.padding v hx
  address s i := by
    let x := (H).place (side ((H).pad u).route.net s i)
    let y := (H).place (side ((H).pad u).route.net (!s) i)
    have he : x.2 = y.2 ∧ y.1 ∈ (G.tree hD hd).adj x.1 := by
      have hi := ((H).pad u).edges i
      have hp (v : Node S.Position (Sharing.radius k * d)) : ((H).pad u).place v = (H).place v := by
        cases v <;> rfl
      simp only [Layout.Fanout.linked, hp] at hi
      unfold x y
      cases s
      · exact hi
      · exact ⟨hi.1.symm, (G.tree hD hd).adj_symm hi.2⟩
    change ((rows (host x.1)).1 (idx x.1 y.1), block x.2, (0 : B 0)) = (host y.1, block y.2, 0)
    rw [hr.nav _ _ he.2, he.1]

end Compass
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Addressing child hosts by a parent and a fixed trie slot -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Sphere.Layout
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

end Unification.OmegaNetworks.Sphere.Print.Children
end

/-! # Reading one-hop contacts and their return columns from short masks -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Sphere.Layout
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

end Unification.OmegaNetworks.Sphere.Print.Children
end

/-! # Testing a trie edge from two slots and a pair of short hop codes -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Sphere.Layout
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

end Unification.OmegaNetworks.Sphere.Print.Children
end

/-! # Graph headers of the expanded trie -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Sphere.Layout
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

end Unification.OmegaNetworks.Sphere.Print.Children
end

/-! # The enabled columns are exactly the incident trie edges -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Sphere.Layout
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

end Unification.OmegaNetworks.Sphere.Print.Children
end

/-! # Replicating each block label with its static child address -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Sphere.Layout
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

end Unification.OmegaNetworks.Sphere.Print.Children
end

/-! # Correctness of the printed host graph -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Sphere.Layout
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

end Unification.OmegaNetworks.Sphere.Print.Children
end

/-! # Short bundle names from a colored atlas and local key aliases -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Surface Surface.Local
open Unification.OmegaNetworks.Sphere.Layout (Alphabet Key Place item)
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

end Unification.OmegaNetworks.Sphere.Print
end
