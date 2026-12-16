-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardChildren

/-!
# Reading a short neighbor address from colors

Only occupied cells have a color. Colors can repeat between blocks
and outside the neighborhood of a cell.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print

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

end Unification.OmegaNetworks.Sphere.Print
end

/-!
# Cell data recovered from the terminal motion record

The exterior widths are read at the original immobile marks. The
new information consists of two chunk shapes per station and one per
seam end. Absolute motion-history indices are replaced by aliases.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Surface Surface.Local
open Unification.OmegaNetworks.Sphere.Layout (Alphabet Key Place item Profile secondList)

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

end Unification.OmegaNetworks.Sphere.Print
end

/-!
# Local tests for a global profile

Only the source records the shape of a seam. Unused selector fields
have quota zero, so their only possible assignment is zero.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical
open Unification.OmegaNetworks.Sphere.Layout (Alphabet Sharing Profile Place secondList item)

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
end Unification.OmegaNetworks.Sphere.Print
end

/-! # Extracting shape budgets, shapes and their scalar signs locally -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Surface Surface.Local Finset
open Unification.OmegaNetworks.Sphere.Layout (Alphabet Key Place item Profile secondList)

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

end Unification.OmegaNetworks.Sphere.Print
end

/-!
# A single window for the final shape selection

A window contains the indicated station widths, the terminal records
and the proposed shape digits. Its score rejects invalid digits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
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

end Unification.OmegaNetworks.Sphere.Print
end

/-! # Agreement between terminal labels and the physical drawing -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print

open Surface Surface.Local Coloring Finset
open Unification.OmegaNetworks.Sphere.Layout (Alphabet Key Profile)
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
end Unification.OmegaNetworks.Sphere.Print
end

/-!
# Recovering relay addresses from a two-step view

The origin has index zero. Every other neighboring host occurs
once after deduplication. This determines both orientations of a link.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Print
open Classical Coloring Assembly Surface.Local
open Unification.OmegaNetworks.Sphere.Layout (Sharing Node)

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
end Unification.OmegaNetworks.Sphere.Print
end

/-!
# Carrying the two exterior lists to a frozen collector

Concentration moves the exterior of each input station as two
ordered lists, within the same block of a child of the old host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Payload
open Assembly Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {G H : Diagram F x y}
  {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation t H) {z : ℕ}
  (child : B U.m ≃ B S.m × B z) (outer : Bool ↪ B U.e)

structure Carrier (v : G.V) (w : H.V) : Prop where
  parent : (child (q.vertex w).1).1 = (p.vertex v).1
  block : (q.vertex w).2.1.val = (p.vertex v).2.1.val
  seat : (q.vertex w).2.2 = 0
  left : ∀ j : Fin (G.extLeft v).length, let a := (q.boundary (.inl ((G.extLeft v).get j))).val
    a.1 = (q.vertex w, outer false) ∧ a.2.val = j.val
  right : ∀ j : Fin (G.extRight v).length, let a := (q.boundary (.inr ((G.extRight v).get j))).val
    a.1 = (q.vertex w, outer true) ∧ a.2.val = j.val

def Retains := ∀ i : slots x ⊕ slots y, ∃ w, Carrier p q child outer (portEnd G i) w

theorem owner (i : slots x ⊕ slots y) : (p.boundary i).val.1.1 = p.vertex (portEnd G i) := by
  cases i <;> exact p.end_station _

variable {p q child outer} {v : G.V} {w : H.V}

theorem Carrier.owns (c : Carrier p q child outer v w) (i : slots x ⊕ slots y) (h : portEnd G i = v) :
    (q.boundary i).val.1 = (q.vertex w, outer i.isRight) := by
  cases i with
  | inl i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((G.mem_extLeft v i).mpr h)
    exact (c.left _).1
  | inr i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((G.mem_extRight v i).mpr h)
    exact (c.right _).1

namespace Retains
variable (f : Retains p q child outer)
include f

theorem parent (i : slots x ⊕ slots y) :
    (child (q.boundary i).val.1.1.1).1 = (p.boundary i).val.1.1.1 := by
  obtain ⟨w, c⟩ := f i
  rw [c.owns i rfl, owner]
  exact c.parent

theorem load_le (i : B U.m) : U.load t i ≤ S.load r (child i).1 := by
  let e := q.boundary.symm.trans p.boundary
  have he (j : U.exposed t) : S.owner r (e j) = (child (U.owner t j)).1 := by
    obtain ⟨s, rfl⟩ := q.boundary.surjective j
    rw [show e (q.boundary s) = p.boundary s by simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]]
    exact (f.parent s).symm
  let g (x : U.fiber t i) : S.fiber r (child i).1 := ⟨e x.val, by rw [he, x.property]⟩
  exact Fintype.card_le_of_injective g fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))

theorem fits {k V : ℕ} (h : S.Fits r V k) : U.Fits t (2 ^ U.m + wd x + wd y) k :=
  q.fits le_rfl (fun i => (f.load_le i).trans (h.2 _))

end Retains
end Unification.OmegaNetworks.Sphere.Payload
end

/-! # The initial tile as a function of the occupied cell's ordered ports -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Surface Surface.Local Routing.Private SphereScale
open scoped Classical
variable {F K A B : Type} [Field F] [Field K] [Algebra K F]
  {x y : Wire} {q h ℓ D T b d g m : ℕ} {W : ℝ}

def seamName (color : ℕ → Fin q) (k : ℕ) := (color k.unpair.1, color k.unpair.2)

namespace Seed

private def drawRow (s : Seed F) (names : ℕ → A) (n i : ℕ) (pos : F) (e : ℕ) :
    Entry F (d * b) d B A :=
  let row := s.rows.getD i (0, ⟨⟨.unit, .unit, fun _ _ => 0⟩, false, []⟩)
  ⟨pos, e, 0, if row.2.mobile then .active 0 else .collector,
    if row.2.mobile then none else some (names row.1), [],
    row.2.label (d * b) d n (Nat.pair s.color row.1)⟩

private def draw (s : Seed F) (p : Pattern K D g (probes ℓ D)) (hK : Ready K ℓ D g m b d)
    (name : ℕ → A) (color : ℕ → Fin q) (stamp : B) (shape : Shape (probes ℓ D) b d) :
    Tile F (d * b) d q B A :=
  let u := p.template F (d * b)
  let w := p.patch (F := F) hK
  let head : Entry F (d * b) d B A :=
    ⟨w.pos (.inr none), 0, 0, .collector, none, [stamp], auxLabel w.program shape none⟩
  let aux : Fin (probes ℓ D) → Entry F (d * b) d B A := fun j =>
    ⟨w.pos (.inr (some j)), (shape.1 j).val, (shape.2 j).val, .residue, none, [stamp], auxLabel w.program shape (some j)⟩
  let rows := List.ofFn fun i : Fin u.stations =>
    s.drawRow name (probes ℓ D) i.val (w.pos (.inl (u.old i))) (u.level (u.old i))
  let ports := List.ofFn fun i : Fin u.ports =>
    (seamName color ((s.ordered (d * b)).getD i.val 0), w.pos (.inl (u.edge i)), u.level (u.edge i))
  ⟨⟨head :: (List.ofFn aux ++ rows), ports, {stamp}⟩, {(stamp, .inl w.program.labels)}⟩

/-- Every quantity used to construct the tile is local. The default
on malformed data is irrelevant to the contraction. -/
def tile (s : Seed F) (hK : Ready K ℓ D g m b d)
    (name : ℕ → A) (color : ℕ → Fin q) (stamp : B) (shape : Shape (probes ℓ D) b d) :
    Tile F (d * b) d q B A :=
  if h : ∃ p : Pattern K D g (probes ℓ D), s.Identifies (d * b) p then
    s.draw h.choose hK name color stamp shape
  else ⟨⟨[], [], ∅⟩, ∅⟩

end Seed

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d) (hK : Ready K ℓ D g m b d)
  (H : P.LocalRanks) (name : ℕ → A) (color : ℕ → Fin q) (stamp : P.Occupied → B)
  (shape : P.Occupied → Shape (probes ℓ D) b d) (c : P.Occupied)
include H

private theorem row_eq (i : Fin (P.grid.stations c).card) :
    let p := P.kit sc hK
    let a := Template.originalAt p P.tag c i
    (P.seed c).drawRow (B := B) name (probes ℓ D) i.val a.pos a.a =
      P.initialCopy p (P.maxPackets sc) (name ∘ P.stationRank) c i := by
  intro p a
  let v := P.grid.label c i
  have key : Nat.pair (P.seed c).color (P.stationRank v) = P.nodeRank v := by
    have h := congrArg (fun c : P.Occupied => c.val.1) (P.grid.label_cell c i)
    unfold nodeRank
    exact congrArg (fun x => Nat.pair (P.hostRank x) _) h.symm
  have hrow (w) : (P.seed c).rows.getD i.val w = P.entry v := by
    simp [seed, List.getD_eq_getElem?_getD, v]
  unfold Seed.drawRow
  rw [hrow]
  simp only [entry, key, P.inspect_label H sc.Rpos (P.maxPackets sc)]
  have hr : a.label = P.tag (n := probes ℓ D) c (.inl v) := rfl
  change _ = (⟨a.pos, a.a, 0, a.label.role, a.label.name.map _, [], _⟩ : Entry F (d * b) d B A)
  rw [hr]
  by_cases h : P.mobile v <;> simp [inspect, tag, h, v]

def initialTile : Tile F (d * b) d q B A :=
  let p := P.kit sc hK
  let row := P.originRecord p (P.maxPackets sc) (name ∘ P.stationRank) stamp shape
  ⟨row.body (seamName color ∘ P.grid.seamRank) c, {(stamp c, .inl (p c).program.labels)}⟩

theorem initial_tile :
    (P.seed c).tile hK name color (stamp c) (shape c) = P.initialTile sc hK name color stamp shape c := by
  let p := P.kit sc hK
  let u := P.grid.template K P.weight c
  let a := P.planAt sc K c
  have ha := P.seed_identifies (K := K) sc H c
  have he : ∃ q : Pattern K D g (probes ℓ D), (P.seed c).Identifies (d * b) q := ⟨a, ha⟩
  rw [Seed.tile, dite_eq_left he, he.choose_spec.unique ha]
  have rows (i : Fin (P.grid.stations c).card) :
      (P.seed c).drawRow (B := B) name (probes ℓ D) i.val ((p c).pos (.inl (u.old i))) (u.level (u.old i)) =
      P.initialCopy p (P.maxPackets sc) (name ∘ P.stationRank) c i := P.row_eq sc hK H name c i
  have ports (i : Fin (P.grid.ports c).card) :
      (seamName color (((P.seed c).ordered (d * b)).getD i.val 0), (p c).pos (.inl (u.edge i)), u.level (u.edge i)) =
      (seamName color (P.grid.seamRank (P.grid.seam c i)), (p c).pos (.inl (u.edge i)), P.grid.energy (d * b) (P.grid.seam c i)) := by
    rw [P.ordered_seams H sc.Rpos, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
    change (_, _, (d * b) * (8 * (P.grid.mark c (Fin.natAdd _ i)).card ^ 2)) = _
    rw [Grid.mark_seam]
    rfl
  dsimp only [Seed.draw, initialTile, Record.body, originRecord]
  congr 2
  · change P.initialAux p stamp shape c none :: (List.ofFn (fun i => P.initialAux p stamp shape c (some i)) ++
      List.ofFn (fun i : Fin (P.grid.stations c).card => (P.seed c).drawRow name (probes ℓ D) i.val
        ((p c).pos (.inl (u.old i))) (u.level (u.old i)))) = _
    rw [funext rows]
  · change List.ofFn (fun i : Fin (P.grid.ports c).card =>
      (seamName color (((P.seed c).ordered (d * b)).getD i.val 0), (p c).pos (.inl (u.edge i)), u.level (u.edge i))) =
      (List.ofFn (fun i => (P.grid.seam c i, (p c).pos (.inl (u.edge i))))).map _
    rw [funext ports, List.map_ofFn]
    rfl

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Local initialization on a common host

An occurrence reads its own pattern and the patterns at its neighbors.
The mobile flags and short colors are additional local data. Vacant
slots can be detected because every actual station has positive arity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Assembly Coloring Sphere
open scoped Classical

variable {F : Type} [Field F] {m d k e : ℕ}

/-- The route may specify arbitrarily wide bundles. It is a function
of the pattern labels, not a separate tape of individual bit addresses. -/
def localView (p : Assembly.Pattern F d k e) (near : B d → Assembly.Pattern F d k e) (tone : B d → ℕ)
    (mobile : B k → Bool) (j : B k) : StationView F :=
  ⟨p.orderedTable j, mobile j, Scheme.Presentation.route p j near (fun i j => Nat.pair (tone i) j.val)⟩

def localSeed (p : Assembly.Pattern F d k e) (color : ℕ) (near : B d → Assembly.Pattern F d k e) (tone : B d → ℕ)
    (mobile : B k → Bool) : Seed F :=
  arrange color ((univ.filter fun j => Nonempty (p.Pin j)).image fun j =>
    (j.val, localView p near tone mobile j))

variable {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)
    {S : Scheme F} {s : S.format.obj} (p : S.Presentation s P.diagram)

/-- Relation between the diagram placement and its ordered presentation. -/
structure Placed (addr : P.Occupied ↪ B S.m × B S.h) (tone : B S.m → ℕ)
    (mobile : S.Vtx → Bool) : Prop where
  standard : p.Canonical
  location : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = addr (P.grid.cell v)
  color : ∀ c, P.hostRank c.val.1 = tone (addr c).1
  name : ∀ v, P.stationRank v = (p.vertex v).2.2.val
  flag : ∀ v, decide (P.mobile v) = mobile (p.vertex v)

theorem occupied_slot (v : S.Vtx) : Nonempty (S.LocalPin s v) ↔ v ∈ Set.range p.vertex := by
  constructor
  · rintro ⟨x⟩
    exact p.cover (S.port s v x)
  · rintro ⟨i, rfl⟩
    let l := P.diagram.table i
    let j := (Transcript.positions (.pair l.1 l.2.1)).symm ⟨0, P.positive i⟩
    exact ⟨p.pin i j⟩

variable {P p} {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ}
  {mobile : S.Vtx → Bool} (H : P.Placed p addr tone mobile)
include H

theorem Placed.inspect (v : P.diagram.V) :
    let i := p.vertex v
    P.inspect v = localView (S.pattern s i) (fun j => S.pattern s ((s i.1).1 j, i.2.1, i.2.2))
      (fun j => tone ((s i.1).1 j)) (fun j => mobile (i.1, i.2.1, j)) i.2.2 := by
  intro i
  let f (j : S.Vtx) := Nat.pair (tone j.1) j.2.2.val
  have key : P.nodeRank = f ∘ p.vertex := by
    funext v
    unfold nodeRank
    have := H.color (P.grid.cell v)
    rw [← H.location] at this
    change P.hostRank (P.place v).1 = tone (p.vertex v).1 at this
    rw [this, H.name]; rfl
  unfold Input.inspect localView
  rw [key, (H.standard v).2 f, H.flag]
  congr 1
  exact (H.standard v).1

/-- Initial data depend only on local pattern records and short colors. -/
theorem Placed.seed_eq (hr : P.LocalRanks) (c : P.Occupied) :
    let i := addr c
    P.seed c = localSeed (S.decode ((s i.1).2 i.2)) (tone i.1)
      (fun j => S.decode ((s ((s i.1).1 j)).2 i.2)) (fun j => tone ((s i.1).1 j))
      (fun j => mobile (i.1, i.2, j)) := by
  intro i
  let A := S.decode ((s i.1).2 i.2)
  let row := localView A (fun j => S.decode ((s ((s i.1).1 j)).2 i.2))
    (fun j => tone ((s i.1).1 j)) (fun j => mobile (i.1, i.2, j))
  have e (v : P.diagram.V) (k : B S.k) (h : p.vertex v = (i.1, i.2, k)) :
      P.entry v = (k.val, row k) := by
    rw [entry, H.name, H.inspect, h]
    rfl
  have eq : (P.grid.stations c).image P.entry =
      (univ.filter fun j => Nonempty (A.Pin j)).image (fun k => (k.val, row k)) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : P.grid.cell v = c := by simpa [Grid.stations] using hv
      let k := (p.vertex v).2.2
      have he : p.vertex v = (i.1, i.2, k) := by
        have := H.location v
        rw [hv'] at this
        change ((p.vertex v).1, (p.vertex v).2.1) = (i.1, i.2) at this
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj this
        exact Prod.ext h₁ (Prod.ext h₂ rfl)
      exact ⟨k, (P.occupied_slot p _).mpr ⟨v, he⟩, (e v k he).symm⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨v, hv⟩ := (P.occupied_slot p (i.1, i.2, k)).mp hk
      have he : P.grid.cell v = c := by
        apply addr.injective
        rw [← H.location v, hv]
      exact ⟨v, by simp [Grid.stations, he], e v k hv⟩
  rw [P.seed_arrange hr, H.color, eq]
  rfl

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Putting a presented local input in canonical order -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {s : S.format.obj} {G : Diagram F x y}
  (p : S.Presentation s G) (h : p.Directed)

theorem ordered_source : (p.ordered h).source = G.source := rfl
theorem ordered_target : (p.ordered h).target = G.target := rfl
theorem ordered_portEnd : Packing.portEnd (p.ordered h) = Packing.portEnd G := rfl

theorem ordered_arity : (p.ordered h).arity = G.arity := by
  funext v
  have e := Fintype.card_congr ((p.stationPin v).trans (p.pin v).symm)
  simp only [Transcript.Ports, Fintype.card_sum, card_slots] at e
  exact e

end Unification.OmegaNetworks.Assembly.Scheme.Presentation

namespace Unification.OmegaNetworks.Rounds.Input

open Finset Assembly Coloring Sphere
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {s : S.format.obj}
  {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)
  (p : S.Presentation s P.diagram) (direct : p.Directed) (host : P.V → ℕ)

/-- Retain every port endpoint, station and host position. -/
def normalize : Input F x y h D T r g W where
  V := P.V
  diagram := p.ordered direct
  place := P.place
  adj := P.adj
  sym := P.sym
  degree := P.degree
  edge := P.edge
  loopless := P.loopless
  positive := by rw [p.ordered_arity direct]; exact P.positive
  width := P.width
  mobile := P.mobile
  ext := P.ext
  occupied := P.occupied
  immobile := P.immobile
  count := P.count
  mass := by rw [p.ordered_arity direct]; exact P.mass
  squares := by rw [p.ordered_arity direct]; exact P.squares
  ranks := some (fun v => (p.vertex v).2.2.val, host)

theorem normalize_eval : (P.normalize p direct host).diagram.eval = P.diagram.eval :=
  funext fun x => funext fun y => p.ordered_eval direct x y

theorem normalize_order : (P.normalize p direct host).diagram.PortOrder (2 ^ (S.e + 1)) :=
  p.ordered_order direct

theorem normalize_placed (addr : P.Occupied ↪ B S.m × B S.h) (tone : B S.m → ℕ)
    (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = addr (P.grid.cell v))
    (color : ∀ c, host c.val.1 = tone (addr c).1)
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) :
    (P.normalize p direct host).Placed (p.toOrdered direct) addr tone mobile :=
  ⟨p.canonical_ordered direct, loc, color, fun _ => rfl, mob⟩

variable {P p}
theorem Placed.ranks {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ}
    {mobile : S.Vtx → Bool} (hp : P.Placed p addr tone mobile)
    (supplied : P.ranks.isSome) (inj : ∀ u, Set.InjOn P.hostRank (insert u (P.adj u) : Finset P.V)) :
    P.LocalRanks := by
  refine ⟨supplied, ?_, inj⟩
  intro u v h₁ h₂
  have cell : P.grid.cell u = P.grid.cell v := Subtype.ext h₁
  have eq := (hp.location u).trans ((congrArg addr cell).trans (hp.location v).symm)
  obtain ⟨ha, hb⟩ := Prod.mk.inj eq
  rw [hp.name, hp.name] at h₂
  exact p.vertex.injective (Prod.ext ha (Prod.ext hb (Fin.ext h₂)))

end Unification.OmegaNetworks.Rounds.Input
end

/-! # A common host chart for the initial sphere layout -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Assembly Coloring Sphere.Surface.Local
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W) (S : Scheme F) (s : S.format.obj)

structure HostChart where
  host : P.V ↪ B S.m
  block : Packing.Cell h ↪ B S.h
  adjacent : ∀ i j, j ∈ P.adj i → i ≠ j → ∃ k, (s (host i)).1 k = host j
  reciprocal : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) s

namespace HostChart
variable {P S s} (A : P.HostChart S s)

def coord : P.Occupied ↪ B S.m × B S.h :=
  ⟨fun c => (A.host c.val.1, A.block c.val.2), fun _ _ e =>
    Subtype.ext (Prod.ext (A.host.injective (congrArg Prod.fst e)) (A.block.injective (congrArg Prod.snd e)))⟩

def graph (_ : P.HostChart S s) (v : B S.m) := (s v).1

theorem sym : ∀ i j, A.graph i j ≠ i → ∃ k, A.graph (A.graph i j) k = i :=
  fun i j h => (A.reciprocal i j h).exists

def atlas (hr : 0 < r) : Atlas P.Occupied P.grid.Seam S.m S.d S.h where
  coord := A.coord
  graph := A.graph
  reciprocal := A.sym
  src j := j.val.1
  dst j := j.val.2
  links := Subtype.val_injective
  adjacent j := by
    obtain ⟨n, hn, hm⟩ := j.property.2
    have ne := j.property.1
    rw [← hn, ← hm] at ne ⊢
    obtain ⟨eq, hadj⟩ := P.contact hr n
    have dif : (P.place (P.grid.src n)).1 ≠ (P.place (P.grid.dst n)).1 :=
      fun he => ne (Subtype.ext (Prod.ext he eq.symm))
    exact ⟨congrArg A.block eq.symm, A.adjacent _ _ (hadj.resolve_left dif.symm) dif⟩

def tone (R : ℕ) := Neighborhood.tone A.graph R

def palette (hr : 0 < r) (R : ℕ) : Palette (A.atlas hr) R (Neighborhood.paletteSize S.d R) :=
  ⟨A.tone R, Neighborhood.tone_separates _ R A.sym⟩

def rank (R : ℕ) (v : P.V) := (A.tone R (A.host v)).val

theorem distinguishes (R : ℕ) (hR : 2 ≤ R) (v : P.V) :
    Set.InjOn (A.rank R) (insert v (P.adj v) : Finset P.V) := by
  have one (w : P.V) (h : w ∈ insert v (P.adj v)) : Neighborhood.Reach A.graph 1 (A.host v) (A.host w) := by
    by_cases e : w = v
    · subst w; exact .refl ..
    exact ⟨_, .inr (A.adjacent _ _ ((mem_insert.mp h).resolve_left e) (Ne.symm e)), rfl⟩
  intro i hi j hj he
  have two := ((one i hi).symm A.sym).join (one j hj)
  have e := two.join (Neighborhood.Reach.refl A.graph (R - 2) (A.host j))
  rw [show 1 + 1 + (R - 2) = R by omega] at e
  exact A.host.injective (Neighborhood.tone_separates _ _ A.sym _ _ e (Fin.ext he))

variable [Field F] (p : S.Presentation s P.diagram) (dir : p.Directed) (R : ℕ)

/-- Add short local ranks after putting the stations in span order. -/
def normalized := P.normalize p dir (A.rank R)

def next : (A.normalized p dir R).HostChart S s :=
  ⟨A.host, A.block, A.adjacent, A.reciprocal⟩

theorem normalized_placed (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = A.coord (P.grid.cell v))
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) :
    (A.normalized p dir R).Placed (p.toOrdered dir) (A.next p dir R).coord (fun i => (A.tone R i).val) mobile :=
  P.normalize_placed p dir (A.rank R) A.coord _ mobile loc (fun _ => rfl) mob

theorem normalized_ranks (hR : 2 ≤ R) (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = A.coord (P.grid.cell v))
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) : (A.normalized p dir R).LocalRanks :=
  (A.normalized_placed p dir R mobile loc mob).ranks rfl (A.distinguishes R hR)

end HostChart
end Unification.OmegaNetworks.Rounds.Input
end

/-! # The initial frame of a colored, planted local concentration -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Finset Sphere Surface Surface.Local Assembly Coloring Routing.Private SphereScale
open scoped Classical

variable {F K : Type}

/-- Parameters shared across host records and all initial energy shapes. -/
abbrev design (S : Scheme F) (g ℓ D b d p l : ℕ) : Surface.Local.Design :=
  let U := D ^ 5
  let M := room ℓ D g
  let R := Neighborhood.paletteSize S.d (2 * U + 2)
  let Q := Neighborhood.paletteSize S.d (horizon U (R * M) 0)
  ⟨d * b, d, S.m, S.d, S.h, U, R, Q, M, 2 * g, SphereScale.energy ℓ D (d * b), depth ℓ D g (p ^ l) (d * b), p, l⟩

abbrev finiteName (j : ℕ) (v : ℕ) : B j := Fin.ofNat _ v

variable [Field F] [Field K] [Algebra K F] {x y : Wire} {h g ℓ D T b d p l : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) {S : Scheme F} {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "Cfg" => design S g ℓ D b d p l
local notation "kit" => P.kit sc hK

def scheduling := A.palette sc.Rpos (2 * (Cfg).U + 2)
def aliases := A.palette sc.Rpos (horizon (Cfg).U (Cfg).waves 0)

def bootMark (v : P.Occupied) : Stamp (Cfg).Q (Cfg).waves (Cfg).U :=
  ((P.aliases A sc).mark v, none)

def bootRecord := P.originRecord kit (P.maxPackets sc) (finiteName S.k ∘ P.stationRank)
  (P.bootMark A sc) s

def localWorld : Scenario F (B S.k) (B S.ℓ) Cfg x y where
  V := P.Occupied
  E := P.grid.Seam
  T := P.diagram.V
  X := P.Parameters kit
  J := P.Occupied
  L := P.grid.Seam
  atlas := A.atlas sc.Rpos
  π := P.scheduling A sc
  c := P.aliases A sc
  ref := P.reference kit (finiteName S.k ∘ P.stationRank)
  origin := P.plant kit s
  pos := (P.bootRecord A sc hK s).positions
  size v := (kit v).program.labels
  header j := (z j.1).2 j.2
  controls := ⟨_, _, P.plant_controls kit s⟩
  room _ reach := P.moved_room kit s sc reach
  close a b :=
    { toFun := fun f => ∑ k, f ((a, b), k)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }

def start : (P.localWorld A sc hK s).At 0 := by
  have : NeZero (Cfg).Q := ⟨by unfold design Neighborhood.paletteSize; positivity⟩
  have mat := P.matches_origin kit (P.maxPackets sc) (finiteName S.k ∘ P.stationRank)
    (P.bootMark A sc) s (startName (P.aliases A sc)) (fun _ => rfl)
  refine Frame.initial (P.scheduling A sc) (P.aliases A sc) mat (fun _ => rfl)
    ?_ (P.plant_layout kit s sc.Rpos) (P.plant_valid kit s _) (P.plant_clock kit s)
  intro v
  exact ((P.moved_room kit s sc (U := D ^ 5) .refl).length v)

theorem start_sum (a : Val x) (b : Val y) :
    P.diagram.eval a b = ∑ s, (P.localWorld A sc hK s).eval (P.start A sc hK s) a b :=
  (P.eval_plant kit a b).symm

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Reading the initial wave records from the local input -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Surface Surface.Local Assembly Coloring Routing.Private SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h g ℓ D T b d p l : ℕ} {W : ℝ}

def live (S : Scheme F) (own : B S.ℓ) : Prop := ∃ j, Nonempty ((S.decode own).Pin j)

theorem Placed.live_iff {r : ℕ} {P : Input F x y h D T r g W}
    {S : Scheme F} {z : S.format.obj} {t : S.Presentation z P.diagram}
    {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
    (H : P.Placed t addr tone mobile) (w : B S.m × B S.h) :
    live S ((z w.1).2 w.2) ↔ w ∈ Set.range addr := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨v, hv⟩ := (P.occupied_slot t (w.1, w.2, j)).mp hj
    exact ⟨P.grid.cell v, by rw [← H.location v, hv]⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨v, _, hv⟩ := mem_image.mp c.property
    have he : P.grid.cell v = c := Subtype.ext hv
    rw [← he, ← H.location v]
    exact ⟨(t.vertex v).2.2, (P.occupied_slot t _).mpr ⟨v, rfl⟩⟩

variable (S : Scheme F)

local notation "Cfg" => design S g ℓ D b d p l
local notation "colorAt" => finiteName ((S.d + 1) * (2 * (Surface.Local.Design.U Cfg) + 2) + 1)

/-- The data of an occupied occurrence, using only its own pattern,
short colors, and the patterns at neighboring hosts. -/
def viewStart (hK : Ready K ℓ D g (p ^ l) b d) (own : B S.ℓ)
    (tone : Fin (Cfg).R) (keyTone : Fin (Cfg).Q) (near : B S.d → B S.ℓ)
    (colors : B S.d → Fin (Cfg).R) (mobile : B S.k → Bool)
    (shape : Shape (probes ℓ D) b d) : B S.ℓ × (Cfg).row F (B S.k) :=
  let v := localSeed (S.decode own) tone.val (fun j => S.decode (near j))
    (fun j => (colors j).val) mobile
  let stamp : Stamp (Cfg).Q (Cfg).waves (Cfg).U := (keyTone, none)
  let tile := v.tile hK (finiteName S.k) colorAt stamp shape
  (own, some (tone, keyTone, (fun i : Fin (Cfg).M => (tile.rows[i.val]?.map Entry.pos).getD 0), tile))

variable {S} (P : Input F x y h D T (d * b) g W) {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "world" => P.localWorld A sc hK s
local notation "frame" => P.start A sc hK s
local notation "schedulingTone" => A.tone (2 * (Surface.Local.Design.U Cfg) + 2)
local notation "aliasTone" => A.tone (horizon (Surface.Local.Design.U Cfg) (Surface.Local.Design.waves Cfg) 0)

theorem start_away (w : B S.m × B S.h) (hw : w ∉ Set.range A.coord) :
    (world).stored frame w = ((z w.1).2 w.2, none) := by
  unfold Scenario.stored
  rw [Palette.records_away _ _ _ _ _ hw]
  rfl

variable {t : S.Presentation z P.diagram} {mobile : S.Vtx → Bool}
  (H : P.Placed t A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val) mobile)
include H

private theorem edge_start :
    seamName colorAt ∘ P.grid.seamRank = (P.scheduling A sc).edge := by
  have h (v : P.Occupied) : colorAt (P.grid.cellRank v) = (P.scheduling A sc).mark v := by
    change colorAt (P.hostRank v.val.1) = schedulingTone (A.coord v).1
    rw [H.color]
    exact Fin.ext (Nat.mod_eq_of_lt (schedulingTone (A.coord v).1).isLt)
  funext j
  simp only [Function.comp_apply, Grid.seamRank, seamName, Nat.unpair_pair, h]
  rfl

theorem start_at (hr : P.LocalRanks) (c : P.Occupied) :
    let i := A.coord c
    (world).stored frame i = viewStart S hK ((z i.1).2 i.2)
      (schedulingTone i.1) (aliasTone i.1) (fun j => (z ((z i.1).1 j)).2 i.2)
      (fun j => schedulingTone ((z i.1).1 j)) (fun j => mobile (i.1, i.2, j)) (s c) := by
  intro i
  have info : (frame).info (world).size c = {(P.bootMark A sc c, .inl ((P.kit sc hK c).program.labels))} := by
    unfold Frame.info catalog
    rw [show (frame).stage.footprint c = {.inl c} from rfl, image_singleton]
    rfl
  have tile := P.initial_tile sc hK hr (finiteName S.k) colorAt (P.bootMark A sc) s c
  rw [H.seed_eq hr c, initialTile, P.edge_start A sc H] at tile
  unfold Scenario.stored
  erw [(world).π.records_at (world).c (world).pos (frame).record ((frame).info (world).size) c]
  unfold Record.tile
  rw [info]
  dsimp only [viewStart]
  erw [tile]
  rfl

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Exterior widths and port order at the named collectors -/

noncomputable section
namespace Unification.OmegaNetworks
open Coloring Assembly Sphere
open scoped Classical

namespace Assembly.Scheme
variable {F : Type} (S : Scheme F)

/-- Width of the exposed part of a requested station and side. -/
def extWidth (own : B S.ℓ) (slot : Option (B S.k)) (b : Bool) :=
  slot.elim 0 fun j => Fintype.card {i : (S.decode own).Pin j //
    (S.decode own).peer j i.1 = none ∧ (S.decode own).direction j i.1 = b}

private abbrev Outside (r : S.format.obj) (v : S.Vtx) (b : Bool) :=
  {w : S.exposed r // w.val.1.1 = v ∧ S.direction r w.val.1 = b}

private theorem extWidth_eq (r : S.format.obj) (v : S.Vtx) (b : Bool) :
    S.extWidth ((r v.1).2 v.2.1) (some v.2.2) b = Fintype.card (S.Outside r v b) := by
  let Y := {i : S.LocalPin r v // (S.pattern r v).peer v.2.2 i.1 = none ∧
      (S.pattern r v).direction v.2.2 i.1 = b}
  let f (i : Y) : S.Outside r v b :=
    ⟨⟨S.port r v i.val, by simp [port, peer, i.property.1]⟩, rfl, i.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have h₁ : i.val.1 = j.val.1 := congrArg (fun w : S.Outside r v b => w.val.val.1.2) he
      have h₂ : i.val.2.val = j.val.2.val := congrArg (fun w : S.Outside r v b => w.val.val.2.val) he
      exact Subtype.ext (Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg _ h₁)).mpr h₂))
    · rintro ⟨⟨⟨⟨u, i⟩, j⟩, he⟩, hv, hd⟩
      change u = v at hv
      subst u
      have hp : (S.pattern r v).peer v.2.2 i = none := by simpa [peer] using he
      exact ⟨⟨⟨i, j⟩, hp, hd⟩, rfl⟩
  exact Fintype.card_congr (Equiv.ofBijective f bij)

namespace Presentation
variable {S} [Field F] {x y : Wire} {G : Diagram F x y} {r : S.format.obj}
  (p : S.Presentation r G) (hd : p.Directed)
include hd

private theorem side_length {α : Type} (v : G.V) (b : Bool) (lift : α → slots x ⊕ slots y)
    (l : List α) (hi : Function.Injective lift) (side : ∀ a, (lift a).isRight = b)
    (onto : ∀ j, j.isRight = b → ∃ a, lift a = j)
    (hn : l.Nodup) (hm : ∀ a, a ∈ l ↔ Packing.portEnd G (lift a) = v) :
    l.length = Fintype.card (S.Outside r (p.vertex v) b) := by
  have dir (i : slots x ⊕ slots y) : S.direction r (p.boundary i).val.1 = i.isRight := by
    cases i <;> exact hd _
  let f (i : Fin l.length) : S.Outside r (p.vertex v) b :=
    ⟨p.boundary (lift (l.get i)), by rw [Sphere.Payload.owner, (hm _).mp (l.get_mem i)], (dir _).trans (side _)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have eq : l.get i = l.get j := hi (p.boundary.injective (congrArg Subtype.val he))
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact ((List.pairwise_iff_get.mp hn) i j lt eq).elim
      · rfl
      · exact ((List.pairwise_iff_get.mp hn) j i gt eq.symm).elim
    · rintro ⟨w, hv, hb⟩
      obtain ⟨j, rfl⟩ := p.boundary.surjective w
      obtain ⟨a, rfl⟩ := onto j ((dir j).symm.trans hb)
      rw [Sphere.Payload.owner] at hv
      obtain ⟨i, rfl⟩ := List.get_of_mem ((hm a).mpr (p.vertex.injective hv))
      exact ⟨i, rfl⟩
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (Equiv.ofBijective f bij))

theorem exterior_width (v : G.V) (b : Bool) :
    cond b (G.extRight v).length (G.extLeft v).length =
      S.extWidth ((r (p.vertex v).1).2 (p.vertex v).2.1) (some (p.vertex v).2.2) b := by
  rw [S.extWidth_eq]
  cases b
  · exact p.side_length hd v false Sum.inl _ Sum.inl_injective (fun _ => rfl)
      (by rintro (a|b) <;> simp) (G.extLeft_nodup v) (G.mem_extLeft v)
  · exact p.side_length hd v true Sum.inr _ Sum.inr_injective (fun _ => rfl)
      (by rintro (a|b) <;> simp) (G.extRight_nodup v) (G.mem_extRight v)

end Presentation
end Assembly.Scheme

namespace Rounds.Input
open Surface Routing.Private
open Sphere.Layout (Place item)

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)
  {S : Scheme F} {r : S.format.obj} {portal : S.Presentation r P.diagram}
  {loc : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
  (placed : P.Placed portal loc tone mobile)
include placed

/-- An exterior wire stays with both of its station's ordered lists in the same cell. -/
theorem keeps (e : slots x ⊕ slots y) :
    let v := Packing.portEnd P.diagram e
    ∃ i : Place z.scene.cell, loc i.1 = ((portal.vertex v).1, (portal.vertex v).2.1) ∧
      (P.inputPorts p s hz).ports i = P.diagram.extLeft v ∧
      (P.outputPorts p s hz).ports i = P.diagram.extRight v := by
  intro v
  let i := P.draw p s hz e
  have name : (item z.scene.cell i).label.name = some v := P.draw_name p s hz e
  have pos : P.grid.cell v = i.1 := (P.reached_name p s hz (List.get_mem _ i.2) name).2
  refine ⟨i, by rw [← pos, placed.location], ?_⟩
  change (item z.scene.cell i).label.name.elim [] P.diagram.extLeft = _ ∧
    (item z.scene.cell i).label.name.elim [] P.diagram.extRight = _
  simp only [name, Option.elim_some, and_self]

theorem portsWidth (hd : portal.Directed) (i : Place z.scene.cell) (bit : Bool) :
    cond bit ((P.outputPorts p s hz).ports i).length ((P.inputPorts p s hz).ports i).length =
      S.extWidth ((r (loc i.1).1).2 (loc i.1).2)
        ((item z.scene.cell i).label.name.map (finiteName S.k ∘ P.stationRank)) bit := by
  let n := (item z.scene.cell i).label.name
  change cond bit (n.elim [] P.diagram.extRight).length (n.elim [] P.diagram.extLeft).length =
    S.extWidth _ (n.map _) bit
  cases he : n with
  | none => cases bit <;> rfl
  | some v =>
    have pos : P.grid.cell v = i.1 := (P.reached_name p s hz (List.get_mem _ i.2) he).2
    have name : finiteName S.k (P.stationRank v) = (portal.vertex v).2.2 := by
      rw [placed.name]
      exact Fin.ext (Nat.mod_eq_of_lt (portal.vertex v).2.2.isLt)
    simp only [Option.elim_some, Option.map_some, Function.comp_apply, name, ← pos, ← placed.location]
    exact portal.exterior_width hd v bit

end Rounds.Input
end Unification.OmegaNetworks
end

/-! # The records consumed by the printer at the end of the waves -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {h g ℓ D T b d p l j : ℕ} {W : ℝ} (S : Scheme F)

local notation "Cfg" => design S g ℓ D b d p l

abbrev panelKeys (a : Surface.Local.Design) := Stamp a.Q a.waves a.U

/-- Retain the initial exterior widths and the final station and seam data. -/
def panelFaces (menu : (Cfg).Menu F (B S.k) (B S.ℓ) j) (i : B j) :
    Option (Print.Face F (d * b) d (Cfg).R (panelKeys Cfg) (B S.k)) :=
  (menu i).2.map fun v => ⟨S.extWidth (menu i).1, v.1, v.2.2.2⟩

def printMenu (menu : (Cfg).Menu F (B S.k) (B S.ℓ) j) {M r t : ℕ}
    (ha : d * b = M * r) (hb : d = M * t) (i : B j) :
    Option (Print.Face F (M * r) (M * t) (Cfg).R (panelKeys Cfg) (B S.k)) :=
  cast (congrArg₂ (fun v w => Option (Print.Face F v w (Cfg).R (panelKeys Cfg) (B S.k))) ha hb)
    (panelFaces S menu i)

variable {S} (P : Input F x y h D T (d * b) g W)
    {z : S.format.obj} (A : P.HostChart S z)
    (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
    (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "kit" => P.kit sc hK
local notation "world" => P.localWorld A sc hK s

abbrev finalSource (f : (world).At (Cfg).waves) := P.shared kit s f.reach sc.Rpos

theorem panelBounds (f : (world).At (Cfg).waves) :
    P.FinalBounds (P.finalSource A sc hK s f) ℓ (p ^ l) :=
  P.final_bounds kit sc s f.stage f.reach f.stopped

def panelExt (i : P.Occupied) := S.extWidth ((z (A.coord i).1).2 (A.coord i).2)

def panelIndex (v : P.Occupied) : (P.selectors kit).state v ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

def panelFace (f : (world).At (Cfg).waves) (i : (world).V) :
    Print.Face F (d * b) d (Cfg).R (panelKeys Cfg) (B S.k) :=
  ⟨P.panelExt A i, (world).π.mark i, f.record.tile (world).π.edge (f.info (world).size) i⟩

theorem panel_read {menu : (Cfg).Menu F (B S.k) (B S.ℓ) j}
    (f : (world).Code (Cfg).waves menu) (i : B S.m × B S.h) :
    panelFaces S menu ((f.tape i.1).2 i.2) = (world).atlas.fill (P.panelFace A sc hK s f.frame) i := by
  unfold panelFaces
  rw [f.read]
  unfold Scenario.stored
  by_cases hi : i ∈ Set.range (world).atlas.coord
  · obtain ⟨v, rfl⟩ := hi
    erw [Palette.records_at, Atlas.fill_at]
    rfl
  · erw [Palette.records_away _ _ _ _ _ hi, Atlas.fill_away _ _ hi]
    rfl

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Receiving origin labels from neighboring hosts

Relay one dictionary and one short mark per span. The upper half
of the hop bank contains the record at the static parent itself.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Assembly Coloring
open scoped Classical

variable {F : Type} {S U : Scheme F} {h d e : ℕ}

abbrev source (S : Scheme F) (h d e : ℕ) := S.format.pair (format S h d e)
abbrev bank (S : Scheme F) (h d e : ℕ) := Fmt.bank S.m S.d (rowFormat S h d e)
private abbrev mail (S : Scheme F) (h d e : ℕ) := receipts S S S.d h d e

private def rebank (x : (source S h d e).obj) : (bank S h d e).obj :=
  fun i => ((x.1 i).1, x.2.row i)

private def dispatch (parent : B U.m → B S.m) (x : (bank S h d e).obj × (mail S h d e).obj) :
    (receipts S U (S.d + 1) h d e).obj :=
  fun i j => if hj : j.val < 2 ^ S.d then x.2 (parent i) ⟨j.val, hj⟩ else (x.1 (parent i)).2

def gatherBound (S U : Scheme F) (h d e v n : ℕ) :=
  gatherCost S.m S.d v n + 64 * ((source S h d e).width + (bank S h d e).width +
    (mail S h d e).width + (receipts S U (S.d + 1) h d e).width)

variable [Field F] {I : Type*} {u v n : ℕ} {L : Set (Table F)}

private theorem rebank_net :
    Circuit F (source S h d e) (bank S h d e) rebank
      ((source S h d e).width + 2 * (bank S h d e).width) := by
  let read : (bank S h d e).pins → (source S h d e).pins
    | (i, .inl p) => .inl (i, .inl p)
    | (i, .inr (.inl (j, p))) => .inr (.inl (locate i j, p))
    | (i, .inr (.inr p)) => .inr (.inr (i, p))
  apply Circuit.project read
  rintro x ⟨i, p | ⟨j, p⟩ | p⟩ <;> rfl

private theorem dispatch_net (parent : B U.m → B S.m) :
    Circuit F (.pair (bank S h d e) (mail S h d e)) (receipts S U (S.d + 1) h d e) (dispatch parent)
      ((Format.pair (bank S h d e) (mail S h d e)).width + 2 * (receipts S U (S.d + 1) h d e).width) := by
  let read : (receipts S U (S.d + 1) h d e).pins → (Format.pair (bank S h d e) (mail S h d e)).pins
    | (i, j, p) => if hj : j.val < 2 ^ S.d then .inr (parent i, ⟨j.val, hj⟩, p)
        else .inl (parent i, .inr p)
  apply Circuit.project read
  rintro x ⟨i, j, p⟩
  change dispatch parent x i j p = _
  unfold dispatch read
  dsimp only
  split <;> rfl

theorem gather (hu : 3 ≤ u) (ht : Access F u L (S.m + S.d) v n) (hv : (rowFormat S h d e).width ≤ v)
    (r : I → S.format.obj) (a : I → Record S h d e) (M : I → Move S U (S.d + 1))
    (parent : B U.m → B S.m)
    (hr : ∀ i, Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) (r i))
    (hn : ∀ i, (M i).nav = subroundNav (U := U) parent (r i)) :
    Computes F u L (source S h d e) (receipts S U (S.d + 1) h d e) (fun i => (r i, a i))
      (fun i => (M i).received (a i)) (fun _ => 1) (gatherBound S U h d e v n) := by
  let Y (i : I) := rebank (S := S) (r i, a i)
  let A := rowFormat S h d e
  have start := Computes.of_map (L := L) (x := fun i => (r i, a i)) (y := Y)
    (Map.circuit hu (rebank_net (S := S))) (fun _ => rfl)
  have keep := Computes.of_map (L := L) (x := Y) (y := Y)
    (Map.circuit hu (Circuit.id F (bank S h d e))) (fun _ => rfl)
  have send := gather_neighbors A hu ht hv Y hr
  have post := Computes.of_map (L := L) (x := fun i => (Y i, Fmt.gather A (Y i)))
    (y := fun i => (M i).received (a i)) (Map.circuit hu (dispatch_net (U := U) parent)) (by
      intro i
      funext j k
      unfold dispatch Move.received
      rw [hn]
      unfold subroundNav
      split <;> rfl)
  have all := (start.comp (keep.pair hu send)).comp post
  simp only [one_mul] at all
  refine all.mono ?_
  simp only [gatherBound, Format.width_pair]
  omega

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-!
# Carrying exterior data through a weighted step

The ordinary transition produces the return pointers. In parallel,
the previous origins are gathered and then compacted using those pointers.
Only the ordinary transition supplies a weight.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Assembly Coloring

variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

def carryCost (S U : Scheme F) (k h d d' e : ℕ) (A T : Format) :=
  20 * A.width + 16 * (T.width + (feed S U k h d e).width) + 4 * cost S U k h d d' e

variable [Field F] {I : Type*} {u m n : ℕ} {L : Set (Table F)}
  {A T : Format} {x : I → A.obj} {y : I → T.obj} {w : I → F}

theorem carry (hu : 3 ≤ u) (d' : ℕ) (M : I → Move S U k) (a : I → Record S h d e)
    (commands : Computes F u L A (.pair T (controls S U k))
      x (fun i => (y i, (M i).commands)) w m)
    (mail : Computes F u L A (receipts S U k h d e)
      x (fun i => (M i).received (a i)) (fun _ => 1) n) :
    Computes F u L A (.pair T (format U h d' e))
      x (fun i => (y i, (M i).update d' (a i))) w (m + n + carryCost S U k h d d' e A T) := by
  let C := controls S U k
  let R := receipts S U k h d e
  let X := (T.pair C).pair R
  let Y := T.pair (R.pair C)
  have order : Circuit F X Y (fun z => (z.1.1, z.2, z.1.2)) (X.width + 2 * Y.width) := by
    apply Circuit.project (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))
    rintro _ (i|i|i) <;> rfl
  obtain ⟨f, hf, he⟩ := execute_net F S U k h d d' e
  have post := Map.circuit (L := L) hu (order.comp ((Circuit.id F T).par hf))
  have run := (commands.pair hu mail).comp (Computes.of_map post
    (y := fun i => (y i, (M i).update d' (a i))) (by intro i; exact congrArg (Prod.mk (y i)) (he (M i) (a i))))
  simp only [mul_one] at run
  refine run.mono ?_
  simp only [carryCost, feed, X, Y, C, R, Format.width_pair]
  omega

theorem propagate {v s : ℕ} (hu : 3 ≤ u) (d' : ℕ)
    (ht : Access F u L (S.m + S.d) v s) (hv : (rowFormat S h d e).width ≤ v)
    (r : I → S.format.obj) (a : I → Record S h d e) (M : I → Move S U (S.d + 1))
    (parent : B U.m → B S.m)
    (hr : ∀ i, Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) (r i))
    (hn : ∀ i, (M i).nav = subroundNav (U := U) parent (r i))
    (commands : Computes F u L A (.pair T (controls S U (S.d + 1)))
      x (fun i => (y i, (M i).commands)) w m)
    (read : Computes F u L A (source S h d e) x (fun i => (r i, a i)) (fun _ => 1) n) :
    Computes F u L A (.pair T (format U h d' e))
      x (fun i => (y i, (M i).update d' (a i))) w
      (m + n + gatherBound S U h d e v s + carryCost S U (S.d + 1) h d d' e A T) := by
  have mail := read.comp (gather hu ht hv r a M parent hr hn)
  simp only [one_mul] at mail
  simpa only [add_assoc] using carry hu d' M a commands mail

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-! # A reset gathers origin marks only at the static parent -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} [Field F] {S U : Scheme F} {I : Type*} {h d d' e u m : ℕ}
  {L : Set (Table F)} {A T : Format} {x : I → A.obj} {y : I → T.obj} {w : I → F}

theorem one (hu : 3 ≤ u) (M : I → Move S U 0) (a : I → Record S h d e)
    (parent : B U.m → B S.m) (hp : ∀ i j b, (M i).nav j b = parent j)
    (commands : Computes F u L A (.pair T (controls S U 0))
      x (fun i => (y i, (M i).commands)) w m) :
    Computes F u L (.pair A (format S h d e)) (.pair T (format U h d' e))
      (fun i => (x i, a i)) (fun i => (y i, (M i).update d' (a i))) w
      (m + 2 * carryCost S U 0 h d d' e (.pair A (format S h d e)) T) := by
  let D := A.pair (format S h d e)
  let R := receipts S U 0 h d e
  let old : I → D.obj := fun i => (x i, a i)
  have read : Circuit F D A Prod.fst (D.width + 2 * A.width) := Circuit.project Sum.inl fun _ _ => rfl
  let f (s : D.obj) : R.obj := fun j _ => s.2.row (parent j)
  let pins : R.pins → D.pins
    | (j, _, .inl (i, b)) => .inr (.inl (locate (parent j) i, b))
    | (j, _, .inr p) => .inr (.inr (parent j, p))
  have send : Circuit F D R f (D.width + 2 * R.width) := by
    apply Circuit.project pins
    rintro b ⟨j, k, i|p⟩ <;> rfl
  have step := (Computes.of_map (x := old) (y := x) (Map.circuit (L := L) hu read)
    (fun _ => rfl)).comp commands
  have mail := Computes.of_map (x := old) (y := fun i => (M i).received (a i))
    (Map.circuit (L := L) hu send) (by
      intro i; funext j k; simp only [f, old, Move.received, hp])
  simp only [one_mul] at step
  refine (carry hu d' M a step mail).mono ?_
  simp only [carryCost, feed, D, R, Format.width_pair]
  omega

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-! # Preparing the common pattern and host chart for local concentration -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (D : Template F)

structure Binning (a H T R : ℕ) (θ : ℝ) : Prop where
  ha : a < D.scheme.h
  hH : (4 * 5) ^ 300 < H
  hT : 0 < T
  hR : 0 < R
  hRT : R * H ^ 2 ≤ T
  floor : 0 < θ

namespace Binning
variable {D} {a H T R : ℕ} {θ L : ℝ} (B : D.Binning a H T R θ)

omit [Field F] in
theorem pos (B : D.Binning a H T R θ) : 0 < H := (Nat.zero_le _).trans_lt B.hH

abbrev depth (_ : D.Binning a H T R θ) := Presents.Plan.depth H θ
abbrev raw := Parcel.scheme D.scheme (D.childM a) (D.childD a 5) a (Sheet.slots H) B.depth
abbrev target := B.raw.padded R
abbrev frame (r : D.format.obj) := D.childFrame a B.ha 5 H T r B.pos B.depth
abbrev data (r : D.format.obj) : B.target.format.obj := Parcel.encode D.scheme (B.frame r)

variable {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)

/-- A branch of the input family with a grouping elected by the controller. -/
structure Trial (L : ℝ) where
  ready : P.Ready 5 H T L θ
  slack : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a)
  ext : ((wd x + wd y : ℕ) : ℝ) * H ≤ L
  neutral : ∀ v, P.diagram.arity v = 0 → ∀ t, Transcript.sample (P.diagram.table v) t = 1
  loopless : ∀ i, P.diagram.source i ≠ P.diagram.target i
  plan : p.Plan B.ha 5 H T

namespace Trial
variable {B p} (t : B.Trial p L)

private theorem five : 0 < 5 := by decide
abbrev cells := t.plan.cells five B.pos B.hT t.ready t.slack
abbrev bin := t.plan.bin five B.pos B.hT t.ready t.slack

theorem sep : (Cells.before P).Separated (t.cells.seat t.bin) :=
  t.plan.separated five B.pos B.hT t.ready t.slack t.loopless
theorem room : t.plan.Room B.depth := t.plan.room five B.pos B.hT t.ready t.slack B.floor

abbrev layout := t.plan.manifest B.pos five B.hT t.ready t.slack t.room
abbrev input := t.plan.input five B.pos B.hT t.ready t.slack B.hH B.hR B.hRT t.ext
abbrev post : B.target.Presentation (B.data r) t.input.diagram :=
  t.layout.padded t.sep t.neutral p.directed R

theorem directed : t.post.Directed := t.layout.padded_directed t.sep t.neutral p.directed R

def chart : t.input.HostChart B.target (B.data r) where
  host := Child.host p.host (D.scheme.h - a)
  block := (cellIndex a).toEmbedding
  adjacent _ _ hij _ := ⟨_, Presents.Plan.reach (p := p) (ha := B.ha) five hij⟩
  reciprocal := (Presents.Plan.childPresent p B.ha).reciprocal five P.sym _ _

def mobile (B : D.Binning a H T R θ) (v : B.target.Vtx) := decide (v.2.2 ≠ 0)

theorem location (v : t.input.diagram.V) :
    ((t.post.vertex v).1, (t.post.vertex v).2.1) = t.chart.coord (t.input.grid.cell v) := rfl

theorem flag (v : t.input.diagram.V) : decide (t.input.mobile v) = mobile B (t.post.vertex v) := by
  unfold mobile
  apply decide_eq_decide.mpr
  change v.val.2 ≠ none ↔ Sheet.number H v.val.2 ≠ 0
  rw [← Sheet.number_none H, (Sheet.number H).injective.ne_iff]

abbrev normal (q : ℕ) := t.chart.normalized t.post t.directed q
abbrev order := t.post.toOrdered t.directed
abbrev atlas (q : ℕ) := t.chart.next t.post t.directed q

theorem placed (q : ℕ) : (t.normal q).Placed t.order (t.atlas q).coord
    (fun i => ((t.atlas q).tone q i).val) (mobile B) :=
  t.chart.normalized_placed t.post t.directed q (mobile B) t.location t.flag

theorem ranks (q : ℕ) (h : 2 ≤ q) : (t.normal q).LocalRanks :=
  t.chart.normalized_ranks t.post t.directed q h (mobile B) t.location t.flag

theorem eval (q : ℕ) : (t.normal q).diagram.eval = P.diagram.eval :=
  (t.input.normalize_eval _ _ _).trans
    (t.plan.input_eval five B.pos B.hT t.ready t.slack t.loopless B.hH B.hR B.hRT t.ext t.neutral)

theorem seats (q : ℕ) : Fintype.card (t.normal q).V * 2 ^ a ≤ 2 * P.seats := t.cells.seats

end Trial
end Binning
end Unification.OmegaNetworks.Assembly.Template
end

/-! # Size of the grouped station records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Binning
open Coloring

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

theorem fields :
    b.target.ℓ = 2 ^ b.depth * (Sheet.slots H + (D.scheme.ℓ + 2 ^ D.scheme.e * (b.target.d + (Sheet.slots H + b.depth)))) :=
  Parcel.width D.scheme _ _ _

theorem shape : b.target.m = D.scheme.m + (D.scheme.h - a + 1) ∧ b.target.h = a ∧
    b.target.d = D.childD a 5 ∧ b.target.k = Sheet.slots H ∧ b.target.e = b.depth + D.scheme.e + 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem capacity : 2 ^ b.target.m * 2 ^ b.target.h = 2 * (2 ^ D.scheme.m * 2 ^ D.scheme.h) := by
  rw [b.shape.1, b.shape.2.1, ← pow_add, ← pow_add, ← pow_succ']
  have := b.ha
  congr 1; omega

private theorem clog_bound (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  cases h : Nat.clog 2 n with
  | zero => rw [pow_zero]; omega
  | succ i =>
    have he : ¬ n ≤ 2 ^ i := by
      intro hn
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
      omega
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)

private theorem large (n : ℕ) (h : 2 ≤ n) : 64 ≤ (4 * 5 : ℕ) ^ n :=
  (by decide : 64 ≤ (4 * 5 : ℕ) ^ 2).trans (Nat.pow_le_pow_right (by decide) h)

private theorem bounded_slots {N K : ℕ} (n : ℕ) (h : N < K) :
    2 ^ min n (Nat.clog 2 N) ≤ 2 * K :=
  (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans
    ((clog_bound N).trans (Nat.mul_le_mul_left 2 h))

theorem nav_bound (hd : D.scheme.d ≤ 4) : 2 ^ (b.target.d + 1) ≤ H ^ 10 := by
  have hH : 64 ≤ H := (large 300 (by decide)).trans b.hH.le
  have hw : 2 ^ Child.width (D.scheme.h - a) 5 ≤ 2 * H := bounded_slots _ b.hH
  have hs : 2 ^ (D.scheme.d + Child.width (D.scheme.h - a) 5 + 1) ≤ H ^ 2 := calc
    _ = (2 ^ D.scheme.d * 2 ^ Child.width (D.scheme.h - a) 5) * 2 := by rw [pow_succ, pow_add]
    _ ≤ (2 ^ 4 * (2 * H)) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) hw)
    _ = 64 * H := by ring
    _ ≤ H ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right H hH
  change 2 ^ ((D.scheme.d + Child.width (D.scheme.h - a) 5 + 1) * 3 + 1) ≤ _
  rw [pow_succ, pow_mul]
  calc
    _ ≤ (H ^ 2) ^ 3 * H := Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (by omega)
    _ = H ^ 7 := by rw [← pow_mul, ← pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right b.pos (by decide)

end Unification.OmegaNetworks.Assembly.Template.Binning
end

/-!
# Recovering the predecessor of an exterior span

The new host address includes the old host as a prefix. Within
that host the active-row rank determines the old suffix and the
span number retains the old stub.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Binning
open Coloring Packing Rounds BatchDescent
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {a H T R : ℕ} {θ L : ℝ}
    (b : D.Binning a H T R θ)

local notation "n" => D.scheme.h - a
local notation "parent" => Match.rowIndex D.scheme.m (n + 1)

def pointer (q : (D.Sheet n).obj) (z : B (n + 1)) (l : B a) (e : B b.target.e) : Option (B 0 × Trail.Stub D.scheme) :=
  let u := (Parcel.index b.depth D.scheme.e).symm ((Pattern.tag b.raw.e).symm e).2
  (Sheet.find D q b.depth z u.2.1).map (fun j => (0, D.position a b.ha.le l j, 0, u.2.2))

def marked (q : (D.Sheet n).obj) (z : B (n + 1)) (l : B a) (s : B b.target.ℓ)
    (v : B b.target.k) (e : B b.target.e) :=
  if 0 < (b.target.decode s).width v e ∧ (b.target.decode s).peer v e = none
  then b.pointer q z l e else none

def move (r : D.format.obj) : Trail.Move D.scheme b.target 0 where
  nav i _ := (parent i).1
  read q :=
    let i := parent q.1.1
    b.marked (D.sheet a b.ha 5 H T r i.1 q.1.2.1) i.2 q.1.2.1 ((b.data r q.1.1).2 q.1.2.1)
      q.1.2.2 q.2

theorem read_eq (r : D.format.obj) (q : b.target.Span) :
    (b.move r).read q =
      if 0 < b.target.width (b.data r) q ∧ b.target.peer (b.data r) q = none then
        b.pointer (D.sheet a b.ha 5 H T r (parent q.1.1).1 q.1.2.1) (parent q.1.1).2 q.1.2.1 q.2
      else none := by
  simp only [move, marked, Scheme.width, Scheme.peer, Scheme.pattern, Option.map_eq_none_iff]

namespace Trial
variable {b} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  (t : b.Trial p L)

private theorem outer_eq {S : Scheme F} {r : S.format.obj} {G : Diagram F x y} (p : S.Presentation r G)
    (i : slots x ⊕ slots y) : (p.boundary i).val = p.toSeating.ends (boundaryEnd G i) := by cases i <;> rfl

theorem outer (i : slots x ⊕ slots y) :
    (t.order.boundary i).val = b.raw.liftPad (b.data r) R false (t.layout.route (Parcel.copy P.diagram false i)) := by
  rw [outer_eq, order, Scheme.Presentation.ordered_ends]
  exact t.layout.padded_end t.sep t.neutral p.directed R i

def dest (v : P.diagram.V) (s : B D.scheme.e) :=
  b.raw.seatPad R false (t.layout.span (some false) v s)

theorem outer_span (i : slots x ⊕ slots y) :
    (t.order.boundary i).val.1 = t.dest (portEnd P.diagram i) (p.pres.boundary i).val.1.2 := by
  rw [t.outer, outer_eq]
  exact congrArg (b.raw.seatPad R false) (t.layout.copy_span false i)

private theorem dest_eq (v : P.diagram.V) (s : B D.scheme.e) :
    t.dest v s = (((t.plan.addr v).1, (t.plan.addr v).2, 0),
      Pattern.tag b.raw.e (false, Parcel.index b.depth D.scheme.e (false, t.plan.rank b.depth v, s))) := rfl

private theorem pointer_eq (v : P.diagram.V) (hv : 0 < P.diagram.arity v) (s : B D.scheme.e) :
    let q := t.dest v s
    b.pointer (D.sheet a b.ha 5 H T r (parent q.1.1).1 q.1.2.1) (parent q.1.1).2 q.1.2.1 q.2 =
      some (0, (p.pres.vertex v).2.1, 0, s) := by
  simp only [dest_eq, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply, pointer, Equiv.symm_apply_apply]
  rw [t.plan.found t.room v hv, Option.map_some, Presents.Plan.given (ha := b.ha)]

theorem follows : (b.move r).Agrees p.pres t.order where
  mapped i := by
    let v := portEnd P.diagram i
    let s := (p.pres.boundary i).val.1.2
    have he : (p.pres.boundary i).val.1 = (p.pres.vertex v, s) := by
      refine Prod.ext ?_ rfl
      rw [outer_eq, p.pres.end_station, station_boundary]
    have hp : 0 < P.diagram.arity v := Parcel.Manifest.positive (he ▸ (p.pres.boundary i).val.2.pos)
    have hz := (t.order.boundary i).property
    have hw := (t.order.boundary i).val.2.pos
    refine ⟨?_, ?_, ?_⟩
    · rw [Trail.Move.previous, read_eq, ite_eq_left ⟨hw, hz⟩, t.outer_span, t.pointer_eq v hp, Option.map_some, he]
      simp only [move, dest_eq, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply, Trail.locate]
      rw [p.vertex]
    · rw [t.outer_span, dest, Scheme.width_pad, he]
      exact t.layout.width_eq hp s (some false) (fun _ => he ▸ (p.pres.boundary i).property)
    · rw [t.outer, outer_eq]
      exact (t.layout.offset _).trans (by rw [Parcel.axis_copy])
  active s hs := by
    rw [read_eq] at hs
    split at hs
    · rename_i ht
      obtain ⟨q, hq⟩ := t.order.boundary.surjective ⟨⟨s, ⟨0, ht.1⟩⟩, ht.2⟩
      exact ⟨q, congrArg (fun x => x.val.1) hq⟩
    · contradiction

end Trial
end Unification.OmegaNetworks.Assembly.Template.Binning
end

/-! # Grouping and padding do not increase the set of origins at a host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Binning
open Coloring Packing Rounds BatchDescent
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {a H T R : ℕ} {θ L : ℝ}
    (b : D.Binning a H T R θ)

abbrev parent (i : B b.target.m) := (Match.rowIndex D.scheme.m (D.scheme.h - a + 1) i).1

namespace Trial
variable {b} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  (t : b.Trial p L)

theorem ancestor_owner (i : slots x ⊕ slots y) :
    b.parent (t.order.boundary i).val.1.1.1 = (p.pres.boundary i).val.1.1.1 := by
  have h := (t.follows.mapped i).1
  obtain ⟨s, _, he⟩ := Option.map_eq_some_iff.mp h
  exact congrArg (fun v : D.scheme.Span => v.1.1) he

include t in
theorem load_le (i : B b.target.m) :
    b.target.load (b.data r) i ≤ D.scheme.load r.1 (b.parent i) := by
  let f := t.order.boundary.symm.trans p.pres.boundary
  have he (j : b.target.exposed (b.data r)) :
      D.scheme.owner r.1 (f j) = b.parent (b.target.owner (b.data r) j) := by
    obtain ⟨s, rfl⟩ := t.order.boundary.surjective j
    rw [show f (t.order.boundary s) = p.pres.boundary s by simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]]
    exact (t.ancestor_owner s).symm
  let g (x : b.target.fiber (b.data r) i) : D.scheme.fiber r.1 (b.parent i) :=
    ⟨f x.val, by rw [he, x.property]⟩
  exact Fintype.card_le_of_injective g fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))

include t in
theorem fits {k v : ℕ} (h : D.scheme.Fits r.1 v k) :
    b.target.Fits (b.data r) (2 ^ b.target.m + wd x + wd y) k :=
  t.order.fits le_rfl (fun i => (t.load_le i).trans (h.2 _))

variable {h u : ℕ} {Q : Rounds.Board F (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) D.scheme.h}
  {q : D.Presents r Q} (s : b.Trial q L)

theorem origins_le (i : B b.target.m) :
    Trail.origins s.order i ⊆ Trail.origins q.pres (b.parent i) := by
  intro j hj
  obtain ⟨_, u, v, he⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, (s.ancestor_owner _).symm.trans (congrArg b.parent he)⟩

theorem tracks {d e : ℕ} {name : Stack.Outer x y ↪ (Fin e → Bool)}
    {z : Trail.Record D.scheme h d e} (hu : 0 < u) (hd : 0 < d)
    (cap : ∀ i, (Trail.origins q.pres i).card ≤ d) (hT : Trail.Tracks q.pres name z) :
    Trail.Tracks s.order name ((b.move r).update d z) :=
  hT.update s.follows hu hd fun i => (Finset.card_le_card (s.origins_le i)).trans (cap _)

end Trial
end Unification.OmegaNetworks.Assembly.Template.Binning
end

/-!
# Host status and the exact one-step graph

Routing uses the third neighborhood. The shorter list of actual
neighbors is marked in this list by a Boolean column per host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Binning
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => b.target.m
local notation "d" => b.target.d

abbrev Flags := Format.vec m (.pair .bit (.vec d .bit))

abbrev step (r : D.format.obj) := Child.step n 5 (D.childInput a b.ha r)
def status (r : D.format.obj) : b.Flags.obj := fun v =>
  (D.childLive a r v, Child.coreFlags (D.binNav a b.ha 5 r) (b.step r) v)

namespace Trial
variable {b} {x y : Wire} {L : ℝ} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h}
    {p : D.Presents r P} (t : b.Trial p L) (q : ℕ)

local notation "host" => (Input.HostChart.host (t.atlas q))
local notation "nav" => (Input.HostChart.graph (t.atlas q))

theorem nonempty (h : Nonempty P.V) : Nonempty (t.normal q).V :=
  ⟨(h.some, ⟨0, 0⟩)⟩

theorem live_status (i : B m) : (b.status r i).1 = true ↔ i ∈ Set.range host := by
  change D.childLive a r i = true ↔ i ∈ Set.range (Child.host p.host n)
  simp only [childLive, Bool.and_eq_true, decide_eq_true_eq, p.live]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨s, hs⟩⟩
    refine ⟨(v, s), (Match.rowIndex D.scheme.m (n + 1)).injective ?_⟩
    rw [Child.host_parts]
    exact Prod.ext hv hs
  · rintro ⟨v, rfl⟩
    rw [Child.host_parts]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem closed (v : (t.normal q).V) (k : B d) : nav (host v) k ∈ Set.range host := by
  obtain ⟨u, _, hu⟩ := ((Presents.Plan.childPresent p b.ha).mem (by decide : 0 < 5) v _).mp ⟨k, rfl⟩
  exact ⟨u, hu⟩

theorem edge_status (v w : (t.normal q).V) (hne : v ≠ w) :
    w ∈ (t.normal q).adj v ↔ ∃ k, nav (host v) k = host w ∧ (b.status r (host v)).2 k = true := by
  have h := (Presents.Plan.childPresent p b.ha).step_mem (by decide : 0 < 5) v (host w)
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := (t.atlas q).adjacent v w hw hne
    refine ⟨k, hk, ?_⟩
    unfold status Child.coreFlags; dsimp only
    apply decide_eq_true
    obtain ⟨j, hj⟩ := (h.mpr ⟨w, hw, rfl⟩).resolve_left ((host).injective.ne hne.symm)
    exact ⟨j, hj.trans hk.symm⟩
  · rintro ⟨k, hk, hf⟩
    unfold status Child.coreFlags at hf; dsimp only at hf
    obtain ⟨j, hj⟩ := of_decide_eq_true hf
    obtain ⟨u, hu, he⟩ := h.mp (.inr ⟨j, hj.trans hk⟩)
    exact (host).injective he ▸ hu

end Trial
end Unification.OmegaNetworks.Assembly.Template.Binning
end
