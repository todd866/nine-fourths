-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceParcels

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Recording a sequence with few interruptions

It suffices to name the first entry and the position and value just
after each interruption of the deterministic successor rule.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Control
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

end Unification.OmegaNetworks.Compression.Sphere.Control
end

/-! # Recovering occupied rows and their ranks -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a u : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "old" => P.diagram
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "colony" => G.group.Colony
local notation "page" => D.sheet a ha g H T r

abbrev parent (i : (old).V) := p.host (P.place i).1
abbrev prefixOf (i : (old).V) := cellIndex _ (ancestor ha.le (P.place i).2)
abbrev sheetAt (i : (old).V) := page (parent (p := p) i) (prefixOf (ha := ha) i)
abbrev rank (u : ℕ) (i : (old).V) := Sheet.list u (G.weight (G.col i)) (suffixOf i)

def cellAddr : colony ↪ B (D.childM a) × B a :=
  ((⟨G.group.site, G.group.site_injective⟩ : colony ↪ _).trans splitSite.toEmbedding).trans
    ((Child.host p.host n).prodMap (cellIndex _).toEmbedding)

local notation "base" => (parent (p := p))
local notation "top" => (prefixOf (P := P) (ha := ha))
local notation "atSheet" => (sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))

theorem cell_parts (i : (old).V) :
    G.cellAddr (G.col i) = ((Match.rowIndex D.scheme.m (n + 1)).symm (base i, G.interval (G.col i)), top i) := rfl

omit [Field F] in
private theorem position_inj : Function.Injective
    (fun t : B a × B n => D.position a ha.le t.1 t.2) :=
  ((cellIndex _).injective.comp (splitCell a ha.le).symm.injective).comp
    (((cellIndex a).symm.prodCongr (cellIndex n).symm).injective)

theorem given (i : (old).V) : p.pres.vertex i = (base i, D.position a ha.le (top i) (suffixOf i), 0) := by
  rw [p.vertex]
  have ht : D.position a ha.le (top i) (suffixOf i) = cellIndex _ (P.place i).2 := by
    unfold position prefixOf row
    simp only [Equiv.symm_apply_apply]
    exact congrArg (cellIndex _) ((splitCell a ha.le).symm_apply_apply (P.place i).2)
  rw [ht]

theorem row_label (i : (old).V) : D.scheme.decode (atSheet i (suffixOf i)).1 =
    D.scheme.pattern r.1 (p.pres.vertex i) := by rw [given (ha := ha)]; rfl

theorem row_interval (i : (old).V) :
    (atSheet i (suffixOf i)).2.2 = G.interval (G.col i) :=
  G.tag (occurrence (ha := ha) i).1 (occurrence (ha := ha) i).2

theorem row_weights (i : (old).V) :
    Sheet.weights D (atSheet i) (suffixOf i) = G.weight (G.col i) := by
  rw [← G.profile_eq]
  funext j
  unfold Sheet.weights
  rw [G.row_interval]
  rfl

theorem row_rank (i : (old).V) :
    Sheet.rank D (atSheet i) u (suffixOf i) = G.rank u i := congrArg (fun l => Sheet.list _ l _) (G.row_weights i)

theorem row_live (i : (old).V) (hi : 0 < (old).arity i) : Sheet.live D (atSheet i) (suffixOf i) := by
  have h : Nonempty ((old).Port i) := Fintype.card_pos_iff.mp (by simpa [Diagram.Port, Diagram.arity] using hi)
  have h' : Nonempty (D.scheme.LocalPin r.1 (p.pres.vertex i)) := h.map (p.pres.pin i)
  rw [given (ha := ha)] at h'
  exact h'

theorem live_row (v : B D.scheme.m) (l : B a) (j : B n) (hw : Sheet.live D (page v l) j) :
    ∃ i, 0 < (old).arity i ∧ base i = v ∧ top i = l ∧ suffixOf i = j := by
  let v' : D.scheme.Vtx := (v, D.position a ha.le l j, 0)
  have hv : Nonempty (D.scheme.LocalPin r.1 v') := hw
  obtain ⟨z⟩ := hv
  obtain ⟨i, hi⟩ := p.pres.cover (D.scheme.port r.1 v' z)
  change p.pres.vertex i = v' at hi
  have h₁ : 0 < (old).arity i := Parcel.Manifest.positive (s := z.1) (by rw [hi]; exact z.2.pos)
  rw [given (ha := ha)] at hi
  have he := Prod.mk.inj hi
  have h₂ : (top i, suffixOf i) = (l, j) := position_inj (ha := ha) (Prod.mk.inj he.2).1
  exact ⟨i, h₁, he.1, Prod.mk.inj h₂⟩

variable (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

theorem row_bin (i : (old).V) :
    Sheet.bins D (atSheet i) H T hH (suffixOf i) = G.bin hg hH hT ok hs i :=
  congrArg (fun l => Cells.chooseBin H T hH l (suffixOf i)) (G.row_weights i)

abbrev depth (H : ℕ) (θ : ℝ) := Nat.clog 2 ⌈(H : ℝ) / θ⌉₊

def Room (u : ℕ) : Prop := ∀ c, (active (G.weight c)).card ≤ 2 ^ u

include hg hH hT ok hs in
theorem room (hθ : 0 < θ) : G.Room (depth H θ) := fun c =>
  (G.active_card hg hH hT ok hs hθ c).trans (Nat.le_pow_clog (by decide) _)

theorem unique_rank (hw : G.Room u) (i j : (old).V) (hi : 0 < (old).arity i) (hj : 0 < (old).arity j)
    (he : G.col i = G.col j) (hr : G.rank u i = G.rank u j) : i = j := by
  have mem i (h : 0 < (old).arity i) : suffixOf i ∈ active (G.weight (G.col i)) :=
    mem_filter.mpr ⟨mem_univ _, (G.weight_at i).symm ▸ (Nat.cast_pos.mpr h).trans_le (P.cover i)⟩
  unfold rank at hr
  rw [he] at hr
  exact G.one (Prod.ext he (Sheet.list_inj u _ (hw _) (he ▸ mem i hi) (mem j hj) hr))

theorem eligible (v : B D.scheme.m) (l : B a) (z : B (n + 1)) (b : B u) (j : B n) :
    Sheet.eligible D (page v l) u z b j ↔
      ∃ i, 0 < (old).arity i ∧ G.cellAddr (G.col i) = ((Match.rowIndex _ _).symm (v, z), l) ∧
        G.rank u i = b ∧ suffixOf i = j := by
  constructor
  · rintro ⟨hl, hz, hr⟩
    obtain ⟨i, hi, rfl, rfl, rfl⟩ := live_row (p := p) _ _ _ hl
    refine ⟨i, hi, ?_, (G.row_rank i).symm.trans hr, rfl⟩
    rw [G.cell_parts, ← G.row_interval]
    exact congrArg (fun z => ((Match.rowIndex _ _).symm (base i, z), top i)) hz
  · rintro ⟨i, hi, he, rfl, rfl⟩
    rw [G.cell_parts] at he
    obtain ⟨hp, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Match.rowIndex _ _).symm.injective hp)
    exact ⟨row_live i hi, G.row_interval i, G.row_rank i⟩

theorem found (hw : G.Room u) (i : (old).V) (hi : 0 < (old).arity i) :
    Sheet.find D (atSheet i) u (G.interval (G.col i)) (G.rank u i) = some (suffixOf i) := by
  have ht := G.eligible (base i) (top i) (G.interval (G.col i)) (G.rank u i)
  have ex : ∃ j, Sheet.eligible D (atSheet i) u (G.interval (G.col i)) (G.rank u i) j :=
    ⟨suffixOf i, (ht _).mpr ⟨i, hi, rfl, rfl, rfl⟩⟩
  rw [Sheet.find, dite_eq_left ex]
  obtain ⟨v, hv, he, hr, hl⟩ := (ht _).mp ex.choose_spec
  have hh := G.unique_rank hw v i hv hi (G.cellAddr.injective he) hr
  subst v
  exact congrArg some hl.symm

end Unification.OmegaNetworks.Compression.Assembly.Template.Presents.Plan
end

/-! # Reading old and copied bits from the merged tables -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

def bit {F : Type} (S : Scheme F) (s : S.format.obj) (t : S.Pin s → Bool) (p : S.Span) (i : ℕ) :=
  if h : i < S.width s p then t ⟨p, ⟨i, h⟩⟩ else false

theorem bit_at {F : Type} (S : Scheme F) (s : S.format.obj) (t : S.Pin s → Bool) (p : S.Pin s) :
    bit S s t p.1 p.2.val = t p := by rw [bit, dite_eq_left p.2.isLt]

private def value {d k e : ℕ} (A : Pattern F d k e) (j : B k) (w : B e → ℕ → Bool) :=
  A.value j (fun s l => w s l.val)

omit [Field F] in
private theorem table_bit {S : Scheme F} (r : S.format.obj) (t : S.Pin r → Bool) (v : S.Vtx) :
    S.table r v (t ∘ S.port r v) = value (S.pattern r v) v.2.2 (fun s => bit S r t (v, s)) := by
  apply congrArg ((S.pattern r v).value v.2.2)
  funext j i
  exact (bit_at S r t ⟨(v, j), i⟩).symm

abbrev atRow (v : (N).Vtx) := rowAt w (v.1, v.2.1)
def bitsAt (v : (N).Vtx) (t : (N).Pin out → Bool) (b : Bool) (i : B u) (s : B S.e) :=
  bit (N) out t (v, Parcel.index _ _ (b, i, s))

theorem table_factor (v : (N).Vtx) (t : (N).Pin out → Bool) :
    (N).table out v (t ∘ (N).port out v) =
      ∏ i, factor S (atRow (w := w) v) v.2.2 (bitsAt v t) i := by
  rw [table_bit, pattern_encode]
  let R := atRow (w := w) v
  let f := fun s (i : Fin (size S R v.2.2 s)) => bit (N) out t (v, s) i.val
  change (∏ i, factor S R v.2.2 (read S R v.2.2 f) i) = _
  have h : read S R v.2.2 f = bitsAt v t := by
    funext b i s j
    let q := Parcel.index _ _ (b, i, s)
    have he : (N).width out (v, q) = size S R v.2.2 q := by rw [Scheme.width, pattern_encode]; rfl
    change (if h : j < size S R v.2.2 q then f q ⟨j, h⟩ else false) = bit (N) out t (v, q) j
    split
    · rfl
    · rename_i hh
      unfold bit
      rw [dite_eq_right (fun hj => hh (hj.trans_eq he))]
  rw [h]

variable (t : (scheme S m d a k u).Pin (encode S w) → Bool)

theorem real_at (q : (G).End) :
    bitsAt (A.place none ((G).station q)) t false (A.rank ((G).station q)) (stub p q) (p.toSeating.ends q).2.val =
      t (A.route (real G q)) := by
  have h := bit_at (N) out t (A.route (real G q))
  rw [offset, axis_real, real_span] at h
  exact h

theorem copy_at (q : slots x ⊕ slots y) (b : Bool) :
    bitsAt (A.place (some false) (portEnd G q)) t b (A.rank (portEnd G q))
       (stub p (boundaryEnd G q)) (p.toSeating.ends (boundaryEnd G q)).2.val =
      t (A.route (copy G b q)) := by
  have h := bit_at (N) out t (A.route (copy G b q))
  rw [offset, axis_copy, copy_span] at h
  exact h

def contribution (i : (E).V) := (E).weight i (t ∘ A.route ∘ .inl) (t ∘ A.route ∘ .inr)

theorem row_value (i : (G).V) (hi : 0 < (G).arity i) :
    factor S (A.row i) (A.mobile i) (bitsAt (A.place none i) t) (A.rank i) =
      A.contribution t (.inl i) := by
  have hn : slot S (A.row i) (A.rank i) = A.mobile i := A.slot_eq i hi
  rw [factor, hn, ite_eq_right (A.mobile_ne i), ite_eq_right (A.mobile_ne i), ite_eq_left rfl]
  change value (label S (A.row i) (A.rank i)) 0 (bitsAt (A.place none i) t false (A.rank i)) =
    (E).weight (.inl i) ((t ∘ A.route) ∘ .inl) ((t ∘ A.route) ∘ .inr)
  rw [A.pattern_eq _ hi, ← A.first i, factor_real]
  let w' := t ∘ A.route ∘ real G ∘ p.toSeating.ends.symm
  have eq : w' ∘ p.toSeating.ends = t ∘ A.route ∘ real G :=
    funext fun j => congrArg (t ∘ A.route ∘ real G) (p.toSeating.ends.symm_apply_apply j)
  have he := p.weight_at w' i
  rw [← Function.comp_assoc w', ← Function.comp_assoc w', eq] at he
  refine Eq.trans ?_ he
  apply congrArg ((S.pattern r (p.vertex i)).value (p.vertex i).2.2)
  funext s l
  let q := p.toSeating.ends.symm ⟨(p.vertex i, s), l⟩
  have hp : p.toSeating.ends q = ⟨(p.vertex i, s), l⟩ := p.toSeating.ends.apply_symm_apply _
  have hs : (G).station q = i := p.vertex.injective ((p.end_station q).symm.trans
    (congrArg (fun z : S.Pin r => z.1.1) hp))
  have h := A.real_at t q
  rw [hs, stub, hp] at h
  exact h

def equal (i : slots x ⊕ slots y) : Prop := t (A.route (copy G false i)) = t (A.route (copy G true i))

theorem copy_value (q : slots x ⊕ slots y) :
    A.contribution t (.inr q) = if A.equal t q then 1 else 0 := by
  have he := factor_copy G q (t ∘ A.route)
  change A.contribution t (.inr q) = _ at he
  rw [he]
  by_cases h : A.equal t q
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem check_value (i : (G).V) (hi : 0 < (G).arity i) :
    factor S (A.row i) 0 (bitsAt (A.place (some false) i) t) (A.rank i) =
      if ∀ q, portEnd G q = i → A.equal t q then 1 else 0 := by
  let w' := bitsAt (A.place (some false) i) t
  have h : (∀ s, external S (A.row i) (A.rank i) s →
      ∀ l : Fin ((label S (A.row i) (A.rank i)).width 0 s), w' false (A.rank i) s l = w' true (A.rank i) s l) ↔
      ∀ q, portEnd G q = i → A.equal t q := by
    have read' (q : slots x ⊕ slots y) (hq : portEnd G q = i) (b : Bool) :
        w' b (A.rank i) (stub p (boundaryEnd G q)) (p.toSeating.ends (boundaryEnd G q)).2.val =
          t (A.route (copy G b q)) := by
      unfold w'
      rw [← hq]
      exact A.copy_at t q b
    constructor
    · intro hc q hq
      let s := stub p (boundaryEnd G q)
      have hs : (p.toSeating.ends (boundaryEnd G q)).1 = (p.vertex i, s) := by
        rw [old, station_boundary, hq]
      have hn : external S (A.row i) (A.rank i) s := (A.raw_external hi s).mpr (by
        rw [← hs]; exact (p.no_peer _).mpr ⟨q, rfl⟩)
      let j := (p.toSeating.ends (boundaryEnd G q)).2.cast
        ((congrArg (S.width r) hs).trans (A.raw_length hi s).symm)
      exact (read' q hq false).symm.trans ((hc s hn j).trans (read' q hq true))
    · intro hc s hs j
      let z : S.Pin r := ⟨(p.vertex i, s), j.cast (A.raw_length hi s)⟩
      obtain ⟨q, hq⟩ := (p.no_peer (p.toSeating.ends.symm z)).mp (by
        rw [Equiv.apply_symm_apply]; exact (A.raw_external hi s).mp hs)
      have he := p.toSeating.ends.eq_symm_apply.mp hq
      have hiq : portEnd G q = i := by
        apply p.vertex.injective
        rw [← station_boundary, ← p.end_station, he]
      have eq := (read' q hiq false).trans ((hc q hiq).trans (read' q hiq true).symm)
      rw [stub, he] at eq
      exact eq
  have hn : slot S (A.row i) (A.rank i) ≠ 0 := (A.slot_eq i hi).trans_ne (A.mobile_ne i)
  unfold factor
  simp only [ite_eq_right hn, ite_true]
  exact if_congr h rfl rfl

end Unification.OmegaNetworks.Compression.Assembly.Parcel.Manifest
end

/-! # Evaluating all the rows of a group -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w
open Finset

variable (t : (scheme S m d a k u).Pin (encode S w) → Bool)
  (hn : ∀ v, P.diagram.arity v = 0 → ∀ z, Transcript.sample (P.diagram.table v) z = 1)

private theorem copy_prod (i : (G).V) :
    (∏ q : {q // portEnd G q = i}, A.contribution t (.inr q.val)) =
      if ∀ q, portEnd G q = i → A.equal t q then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun q _ => (A.copy_value t _).trans (ite_eq_left (h _ q.2))
  · rename_i h
    push Not at h
    obtain ⟨q, hq, he⟩ := h
    refine prod_eq_zero (mem_univ (⟨q, hq⟩ : {q // portEnd G q = i})) ?_
    exact (A.copy_value t q).trans (ite_eq_right he)

abbrev position (q : (E).V) := A.seat (C.seat bin q)

theorem pos_real (i : (G).V) : A.position (.inl i) = A.place none i := rfl
theorem pos_copy (q : slots x ⊕ slots y) : A.position (.inr q) = A.place (some false) (portEnd G q) :=
  congrArg (fun k => ((A.address (portEnd G q)).1, (A.address (portEnd G q)).2, k)) A.zero

def piece (v : (N).Vtx) (q : (E).V) : F := if A.position q = v then A.contribution t q else 1
def block (v : (N).Vtx) (i : (G).V) : F :=
  A.piece t v (.inl i) * ∏ q : {q // portEnd G q = i}, A.piece t v (.inr q.val)

private theorem pieces (v : (N).Vtx) :
    (∏ i, A.block t v i) = ∏ q, A.piece t v q := by
  unfold block
  rw [prod_mul_distrib, Fintype.prod_fiberwise (portEnd G) (fun q => A.piece t v (.inr q))]
  exact (Fintype.prod_sum_type (A.piece t v)).symm

private theorem block_eq (v : (N).Vtx) (i : (G).V) : A.block t v i =
    (if A.place none i = v then A.contribution t (.inl i) else 1) *
    (if A.place (some false) i = v then if ∀ q, portEnd G q = i → A.equal t q then 1 else 0 else 1) := by
  unfold block piece
  rw [pos_real]
  congr 1
  have he (q : {q // portEnd G q = i}) : A.position (.inr q.val) = A.place (some false) i := by
    rw [pos_copy, q.property]
  simp only [he, prod_ite_irrel, prod_const_one, A.copy_prod]

include hn in
theorem neutral {q : (E).V} (h : (E).arity q = 0) : A.contribution t q = 1 := by
  rcases q with i|q
  · unfold contribution
    rw [← Function.comp_assoc t, ← Function.comp_assoc t, factor_real]
    exact hn i h (fun u => t (A.route (real G ((G).portEquiv ⟨i, u⟩))))
  · exact ((by decide : 2 ≠ 0) h).elim

private theorem eq_place {v : (N).Vtx} {i : (G).V} {b : Option Bool}
    (ha : A.address i = (v.1, v.2.1)) : A.place b i = v ↔ A.idSlot b i = v.2.2 :=
  ⟨fun h => congrArg (fun q : (N).Vtx => q.2.2) h, fun h =>
    Prod.ext (Prod.mk.inj ha).1 (Prod.ext (Prod.mk.inj ha).2 h)⟩

include hn in
private theorem active {v : (N).Vtx} {i : (G).V} (hi : A.block t v i ≠ 1) :
    0 < (G).arity i ∧ A.address i = (v.1, v.2.1) := by
  constructor
  · by_contra! h
    have hz : (G).arity i = 0 := Nat.eq_zero_of_le_zero h
    have he : ∀ q, portEnd G q = i → A.equal t q := by
      intro q hq
      have hpos := live p (boundaryEnd G q)
      rw [station_boundary, hq, hz] at hpos
      exact (lt_irrefl _ hpos).elim
    rw [A.block_eq, A.neutral t hn (q := .inl i) hz, ite_eq_left he, ite_self, ite_self, one_mul] at hi
    exact hi rfl
  · by_contra h
    have hv b : A.place b i ≠ v := fun e => h (congrArg (fun q : (N).Vtx => (q.1, q.2.1)) e)
    exact hi (by rw [A.block_eq, ite_eq_right (hv _), ite_eq_right (hv _), one_mul])

private theorem block_factor {v : (N).Vtx} {i : (G).V} (hi : 0 < (G).arity i)
    (ha : A.address i = (v.1, v.2.1)) :
    A.block t v i = factor S (atRow (w := w) v) v.2.2 (bitsAt v t) (A.rank i) := by
  rw [block_eq]
  have h : A.place none i ≠ A.place (some false) i := fun h =>
    A.mobile_ne i (congrArg (fun v : (N).Vtx => v.2.2) h)
  by_cases hf : A.place (some false) i = v
  · subst v
    rw [ite_eq_right h, ite_eq_left rfl, one_mul]
    exact (A.check_value t i hi).symm
  rw [ite_eq_right hf, mul_one]
  by_cases he : A.place none i = v
  · subst v
    rw [ite_eq_left rfl]
    exact (A.row_value t i hi).symm
  rw [ite_eq_right he]
  have h₁ : v.2.2 ≠ 0 := fun e => hf ((A.eq_place ha).mpr e.symm)
  have h₂ : v.2.2 ≠ A.mobile i := fun e => he ((A.eq_place ha).mpr e.symm)
  have h₃ : slot S (atRow (w := w) v) (A.rank i) = A.mobile i := by
    unfold atRow
    rw [← ha]
    exact A.slot_eq i hi
  simp only [factor, h₃, ite_eq_right (A.mobile_ne i), ite_eq_right h₁, ite_eq_right h₂]

include hn in
theorem product (v : (N).Vtx) : (N).table out v (t ∘ (N).port out v) = ∏ q, A.piece t v q := by
  rw [table_factor, ← pieces]
  symm
  refine prod_bij_ne_one (fun i _ _ => A.rank i) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro i _ hi j _ hj he
    obtain ⟨h₁, h₂⟩ := A.active t hn hi
    obtain ⟨k₁, k₂⟩ := A.active t hn hj
    exact A.one i j h₁ k₁ (A.cell.injective (h₂.trans k₂.symm)) he
  · intro j _ hj
    have h : slot S (atRow (w := w) v) j ≠ 0 := fun h => hj (ite_eq_left h)
    obtain ⟨i, hi, hv, rfl⟩ := A.appears _ _ h
    exact ⟨i, mem_univ _, (A.block_factor t hi hv).trans_ne hj, rfl⟩
  · intro i _ hi
    obtain ⟨h₁, h₂⟩ := A.active t hn hi
    exact A.block_factor t h₁ h₂

end Unification.OmegaNetworks.Compression.Assembly.Parcel.Manifest
end

/-! # Presenting the merged diagram -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

open Finset

variable (sep : (Cells.before P).Separated (C.seat bin))
  (hn : ∀ v, P.diagram.arity v = 0 → ∀ z, Transcript.sample (P.diagram.table v) z = 1)

include hn in
private theorem occupied (v : (C.stations bin).V) (t : (N).Pin out → Bool) :
    (N).table out (A.vertex v) (t ∘ (N).port out (A.vertex v)) =
      (C.stations bin).weight v (t ∘ A.ends sep ∘ .inl) (t ∘ A.ends sep ∘ .inr) := by
  rw [A.product t hn]
  let l : (C.grouped bin).End → Bool := t ∘ A.ends sep
  have he : l ∘ sep.ends = t ∘ A.route := funext fun q => congrArg t (A.ends_at sep q)
  have h := sep.weight v.val l
  simp only [← Function.comp_assoc l, he] at h
  refine Eq.trans ?_ h.symm
  unfold piece
  rw [← prod_filter]
  refine prod_subtype _ (fun q => ?_) (A.contribution t)
  simp only [mem_filter, mem_univ, true_and]
  exact A.seat.injective.eq_iff

include hn sep in
private theorem vacant (v : (N).Vtx) (hv : v ∉ Set.range A.vertex) (t : (N).LocalPin out v → Bool) :
    (N).table out v t = 1 := by
  let z : (N).Pin out → Bool := fun _ => false
  have ht : t = z ∘ (N).port out v := by
    funext i
    obtain ⟨j, hj⟩ := (A.ends sep).surjective ((N).port out v i)
    exact (hv ⟨_, (A.station sep j).symm.trans (congrArg (fun q : (N).Pin out => q.1.1) hj)⟩).elim
  rw [ht, A.product z hn]
  refine prod_eq_one fun q _ => ?_
  unfold piece
  split
  · rename_i he
    apply A.neutral z hn
    apply sep.zero
    by_contra! hc
    exact hv ⟨⟨_, Nat.pos_of_ne_zero hc⟩, he⟩
  · rfl

def seating : Sphere.Print.Seating (N) out (C.stations bin) where
  vertex := A.vertex
  ends := A.ends sep
  station := A.station sep
  value t v := A.occupied sep hn v t
  empty v hv t := A.vacant sep hn v hv t

variable (hd : p.Directed)

private theorem at_ends (q : (E).End) :
    (A.seating sep hn).seat.ends (sep.ends q) = A.route q := by
  rw [Sphere.Print.Seating.ends_eq]
  exact A.ends_at sep q

def present : (N).Presentation out (C.stations bin) where
  toSeating := (A.seating sep hn).seat
  proper := A.proper hd
  input i := by
    change (N).peer out ((A.seating sep hn).seat.ends (sep.ends (boundaryEnd E (.inl i)))).1 = none
    rw [at_ends]
    exact A.outside (.inl i)
  output i := by
    change (N).peer out ((A.seating sep hn).seat.ends (sep.ends (boundaryEnd E (.inr i)))).1 = none
    rw [at_ends]
    exact A.outside (.inr i)
  internal i := by
    obtain ⟨e, rfl⟩ := sep.edges.surjective i
    change (N).Joins out ((A.seating sep hn).seat.ends (sep.ends (.inl (.inr e))))
      ((A.seating sep hn).seat.ends (sep.ends (.inr (.inr e))))
    rw [at_ends, at_ends]
    exact ⟨(A.internal e).1.1, (A.internal e).2.2.2⟩

theorem directed : (A.present sep hn hd).Directed := by
  intro i
  obtain ⟨q, rfl⟩ := sep.ends.surjective i
  rw [show (A.present sep hn hd).toSeating.ends (sep.ends q) = A.route q from A.at_ends sep hn q, A.direction hd]
  cases q <;> rfl

variable (R : ℕ)
def padded := (A.present sep hn hd).pad (A.directed sep hn hd) A.resolved R (C.loopless bin)

theorem padded_directed : (A.padded sep hn hd R).Directed :=
  (A.present sep hn hd).pad_directed (A.directed sep hn hd) A.resolved R (C.loopless bin)

theorem padded_end (i : slots x ⊕ slots y) :
    (A.padded sep hn hd R).toSeating.ends (boundaryEnd _ i) = (N).liftPad out R false (A.route (copy G false i)) := by
  have he : boundaryEnd ((C.stations bin).pad R) i = (C.stations bin).insertEnds R (sep.ends (copy G false i)) := by
    cases i <;> rfl
  rw [he, padded, Scheme.Presentation.pad_ends, Scheme.Presentation.pad_old]
  exact congrArg _ (A.at_ends sep hn (copy G false i))

end Unification.OmegaNetworks.Compression.Assembly.Parcel.Manifest
end

/-! # Resolving original contacts on the child host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a u : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "old" => P.diagram
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "colony" => G.group.Colony
local notation "page" => D.sheet a ha g H T r
local notation "base" => (parent (p := p))
local notation "top" => (prefixOf (P := P) (ha := ha))
local notation "atSheet" => (sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))

theorem childPresent (p : D.Presents r P) (ha : a < D.scheme.h) :
    Child.Presents P.adj p.host (D.childInput a ha r) := by
  have h : Group.Presents (D.groups a ha.le r) p.host P.adj P.adj (P.groupLoad a ha.le) D.load :=
    ⟨p.live, p.closed, p.edge, p.core, p.group_load ha⟩
  exact Child.presents h false

local notation "nav" => D.binNav a ha g r
local notation "host" => Child.host p.host n

theorem reach (hg : 0 < g) {v w : Site P.V n} (hw : w ∈ near P.adj g v) :
    nav (host v) (Child.index nav (host v) (host w)) = host w :=
  (childPresent p ha).nav hg v w ((mem_cube ..).mpr ⟨v, near_self .., v, near_self .., hw⟩)

variable (hH : 0 < H)
local notation "frame" => D.childFrame a ha g H T r hH u
local notation "back" => Equiv.symm (Match.rowIndex D.scheme.m (n + 1))

abbrev addr (v : (old).V) := G.cellAddr (G.col v)

abbrev rewriteTarget (v : (old).V) : B D.scheme.e → (Parcel.destination (D.childD a g) (Sheet.slots H) u).obj :=
  Sheet.target D (atSheet v) H T hH u _ (fun s => page (D.nav r (base v) s) (top v))
    (fun l s l' => Child.index nav (back (base v, l)) (back (D.nav r (base v) s, l'))) (suffixOf v)

theorem entry (hroom : G.Room u) (i : (old).V) (hi : 0 < (old).arity i) :
    Parcel.rowAt frame (G.addr i) (G.rank u i) =
      (Sheet.number H (some (Sheet.bins D (atSheet i) H T hH (suffixOf i))),
        (atSheet i (suffixOf i)).1, rewriteTarget (p := p) (ha := ha) (g := g) (T := T) hH i) := by
  simp only [addr, cell_parts, Parcel.rowAt, childFrame, Equiv.apply_symm_apply, Sheet.record]
  rw [G.found hroom i hi]

theorem appears (v : B (D.childM a) × B a) (b : B u)
    (hb : Parcel.slot D.scheme (Parcel.rowAt frame v) b ≠ 0) :
    ∃ i, 0 < (old).arity i ∧ G.addr i = v ∧ G.rank u i = b := by
  obtain ⟨v, l⟩ := v
  obtain ⟨⟨v, z⟩, rfl⟩ := (back).surjective v
  simp only [Parcel.slot, Parcel.rowAt, childFrame, Equiv.apply_symm_apply, Sheet.record] at hb
  cases h : Sheet.find D (page v l) u z b with
  | none => rw [h] at hb; exact (hb rfl).elim
  | some j =>
    obtain ⟨i, hi, he, hr, _⟩ := (G.eligible v l z b j).mp (Sheet.find_spec _ _ _ _ _ _ h)
    exact ⟨i, hi, he, hr⟩

variable {i j : P.diagram.V} {s t : B D.scheme.e}

theorem adjacency (hp : 0 < D.scheme.width r.1 (p.pres.vertex i, s))
    (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    (∃ e, (old).source e = i ∧ (old).target e = j) ∨ (∃ e, (old).source e = j ∧ (old).target e = i) := by
  obtain ⟨e, b, hb⟩ := p.pres.linked (q := ⟨(p.pres.vertex i, s), ⟨0, hp⟩⟩) (by simp [he])
  have h : (p.pres.tip e b).1 = (p.pres.vertex i, s) := congrArg Sigma.fst hb
  have h' : (p.pres.tip e (!b)).1 = (p.pres.vertex j, t) :=
    Option.some.inj ((p.pres.link_tip e b).1.symm.trans (h ▸ he))
  have h₁ := p.pres.vertex.injective ((p.pres.at_tip e b).symm.trans (congrArg Prod.fst h))
  have h₂ := p.pres.vertex.injective ((p.pres.at_tip e (!b)).symm.trans (congrArg Prod.fst h'))
  cases b
  · exact .inl ⟨e, h₁, h₂⟩
  · exact .inr ⟨e, h₂, h₁⟩

private theorem old_target (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    ∃ b, (D.scheme.decode (atSheet i (suffixOf i)).1).peer 0 s = some (b, 0, t) ∧
      D.nav r (base i) b = base j ∧ top i = top j ∧ suffixOf i = suffixOf j := by
  rw [p.vertex i, p.vertex j] at he
  obtain ⟨⟨b, c, l⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hv, hl⟩ := Prod.mk.inj h₂
  have hc := (Prod.mk.inj (Prod.mk.inj hv).2).2
  have hp := (cellIndex D.scheme.h).injective ((Prod.mk.inj (Prod.mk.inj hv).2).1)
  change c = 0 at hc
  change l = t at hl
  subst c; subst l
  refine ⟨b, ?_, (Prod.mk.inj hv).1, congrArg (fun j => cellIndex _ (ancestor ha.le j)) hp,
    congrArg (fun j => cellIndex _ (suffix a j)) hp⟩
  rw [row_label, p.vertex i]
  exact h₁

variable (hg : 0 < g) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))
local notation "C" => G.cells hg hH hT ok hs
local notation "bin" => G.bin hg hH hT ok hs

theorem target_eq (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    rewriteTarget (p := p) (ha := ha) (g := g) (T := T) hH i s =
      (Child.index nav (G.addr i).1 (G.addr j).1, Sheet.number H (some (bin j)), G.rank u j) := by
  obtain ⟨b, h₁, h₂, h₃, h₄⟩ := old_target (ha := ha) (g := g) (H := H) (T := T) he
  unfold rewriteTarget Sheet.target
  rw [h₁]
  dsimp only
  rw [G.row_interval i, h₂, h₃, h₄]
  change (Child.index nav (G.addr i).1 (back (base j, (atSheet j (suffixOf j)).2.2)),
    Sheet.number H (some (Sheet.bins D (atSheet j) H T hH (suffixOf j))), Sheet.rank D (atSheet j) u (suffixOf j)) = _
  rw [G.row_interval j, G.row_rank j, G.row_bin hg hH hT ok hs j]
  rfl

def manifest (hroom : G.Room u) : Parcel.Manifest (C) p.pres bin frame where
  cell := G.cellAddr
  number := Sheet.number H
  zero := Sheet.number_none H
  rank := G.rank u
  one := G.unique_rank hroom
  first i := by rw [p.vertex]
  slot_eq i hi := by
    change (Parcel.rowAt frame (G.addr i) (G.rank u i)).1 = _
    rw [G.entry hH hroom i hi, G.row_bin hg hH hT ok hs]
  pattern_eq i hi := by
    change D.scheme.decode (Parcel.rowAt frame (G.addr i) (G.rank u i)).2.1 = _
    rw [G.entry hH hroom i hi]
    exact row_label (g := g) (H := H) (T := T) i
  appears := G.appears hH
  index := Child.index nav
  stay i := by
    have h : nav i 0 = i := Neighborhood.origin
    simp only [Child.index, Child.select, h, decide_true, ite_true]
  self _ := Neighborhood.origin
  peer i s j t hp he := by
    change (Parcel.rowAt frame (G.addr i) (G.rank u i)).2.2 s = _ ∧ _
    rw [G.entry hH hroom i (Parcel.Manifest.positive hp)]
    refine ⟨G.target_eq hH hg hT ok hs he, ?_⟩
    have hloc : ((C).site ((C).cell j)).1 ∈ near P.adj g ((C).site ((C).cell i)).1 ∧
        ((C).site ((C).cell i)).2 = ((C).site ((C).cell j)).2 := by
      rcases adjacency hp he with ⟨e, rfl, rfl⟩|⟨e, rfl, rfl⟩
      · exact ⟨((C).edge e).2, ((C).edge e).1.symm⟩
      · exact ⟨(C).sym _ _ ((C).edge e).2, ((C).edge e).1⟩
    exact ⟨reach (p := p) (ha := ha) hg hloc.1, congrArg (cellIndex a) hloc.2⟩

end Unification.OmegaNetworks.Compression.Assembly.Template.Presents.Plan
end

/-!
# The finite alphabet of each ordinary key

A local catalog translates short key names to selector cardinalities
and residual energies. Updating a region requires only the incoming
catalogs, the new footprint, and the fresh keys of that region.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F T V E X K N : Type} {r t P g H U M D n Q W : ℕ}

def kind (size : V → ℕ) (ns : List ℕ) : V ⊕ ℕ → ℕ ⊕ ℕ
  | .inl j => .inl (size j)
  | .inr j => .inr (degree ns (.inr j : V ⊕ ℕ))

theorem degree_order (ns : List ℕ) (j : Fin ns.length) :
    degree ns (.inr j.val : V ⊕ ℕ) = Layout.Key.order ns j := by
  induction ns with
  | nil => exact j.elim0
  | cons n ns ih =>
    induction j using Fin.lastCases with
    | last => simp [degree, Layout.Key.order]
    | cast i =>
      simp only [degree, Fin.val_castSucc, List.reverse_cons, Layout.Key.order, Fin.snoc_castSucc]
      rw [List.getElem?_append_left (by simp)]
      exact ih i

def catalog [DecidableEq K] (size : V → ℕ) (β : V ⊕ ℕ → K) (s : Stage F r t T V E X) (v : V) :=
  (s.footprint v).image (fun j => (β j, kind size s.hidden j))

theorem kind_congr (size : V → ℕ) {ns ms : List ℕ} {j : V ⊕ ℕ}
    (h : degree ns j = degree ms j) : kind size ns j = kind size ms j := by
  cases j with
  | inl => rfl
  | inr => exact congrArg Sum.inr h

namespace Wave
variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key} {a : Index C}

/-- A fresh key and any preexisting key have different wave numbers.
Inside one region older names cannot collide either. -/
theorem Origins.catalog (o : Origins C a s q β γ) (sep : Separate C)
    {near : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean near s β wave.val)
    (room : ∀ v w x, Together C v w → Together C v x → near w x)
    (root : Fin n → V) (fresh : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U)
    (size : V → ℕ) (v : V) (j : Stamp Q W U) (w : ℕ ⊕ ℕ) :
    (j, w) ∈ Local.catalog size γ q v ↔ j ∈ (q.footprint v).image γ ∧
      ((∃ x, Together C v x ∧ (j, w) ∈ Local.catalog size β s x) ∨
        ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ h, w = .inr h ∧
          (j, h) ∈ (C i).action.fresh (a i)) := by
  classical
  let possible (k : ℕ ⊕ ℕ) :=
    (∃ x, Together C v x ∧ (j, k) ∈ Local.catalog size β s x) ∨
      ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ h, k = .inr h ∧ (j, h) ∈ (C i).action.fresh (a i)
  have forward (k : ℕ ⊕ ℕ) (hm : (j, k) ∈ Local.catalog size γ q v) :
      j ∈ (q.footprint v).image γ ∧ possible k := by
    obtain ⟨z, hz, he⟩ := mem_image.mp hm
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    refine ⟨mem_image.mpr ⟨z, hz, he₁⟩, ?_⟩
    obtain ⟨offset, ho⟩ := o
    rcases ho v z hz with ⟨x, hx, hz', hj, hkind⟩|⟨i, hi, l, hl, hk⟩
    · refine .inl ⟨x, hx, mem_image.mpr ⟨z, hz', ?_⟩⟩
      exact Prod.ext (hj.symm.trans he₁) ((kind_congr size hkind).symm.trans he₂)
    · refine .inr ⟨i, hi, degree q.hidden z, ?_, ?_⟩
      · rw [← he₂, hl]; rfl
      · rw [← he₁, hk]
        exact List.get_mem ..
  have named (i) (u : ℕ) (hu : (j, u) ∈ (C i).action.fresh (a i)) :
      ∃ k : Fin ((C i).action.fresh (a i)).length,
        k.val < U ∧ j = created color wave (root i) k.val ∧
          u = (((C i).action.fresh (a i)).get k).2 := by
    obtain ⟨k, hk⟩ := List.get_of_mem hu
    obtain ⟨hl, he⟩ := fresh i (a i)
    simp only [zero_add] at hl he
    exact ⟨k, k.isLt.trans_le hl, (congrArg Prod.fst hk).symm.trans (he k), (congrArg Prod.snd hk).symm⟩
  have mixed {x i l h} (hx : (j, l) ∈ Local.catalog size β s x)
      (hi : (j, h) ∈ (C i).action.fresh (a i)) : False := by
    obtain ⟨z, hz, he⟩ := mem_image.mp hx
    obtain ⟨k, _, he', _⟩ := named i h hi
    exact earlier.ne_created color wave (old.old _ _ hz) _ _ ((congrArg Prod.fst he).trans he')
  have uniq {k l} (hk : possible k) (hl : possible l) : k = l := by
    rcases hk with ⟨x, hx, hm⟩|⟨i, hi, u, rfl, hu⟩ <;>
      rcases hl with ⟨y, hy, hn⟩|⟨i', hi', u', rfl, hu'⟩
    · obtain ⟨z, hz, he⟩ := mem_image.mp hm
      obtain ⟨w, hw, he'⟩ := mem_image.mp hn
      have e := old.distinct _ _ (room v x y hx hy) z hz w hw
        ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm)
      subst w
      exact (congrArg Prod.snd he).symm.trans (congrArg Prod.snd he')
    · exact (mixed hm hu').elim
    · exact (mixed hn hu).elim
    · have e : i = i' := by
        by_contra hn
        exact Set.disjoint_left.mp (sep.vertex i i' hn) hi hi'
      subst i'
      obtain ⟨k, hk, hj, he⟩ := named i u hu
      obtain ⟨k', hk', hj', he'⟩ := named i u' hu'
      have hu := congrArg (fun p => p.2.val) (Option.some.inj (congrArg Prod.snd (hj.symm.trans hj')))
      change min k.val U = min k'.val U at hu
      rw [min_eq_left hk.le, min_eq_left hk'.le] at hu
      rw [he, he', Fin.ext hu]
  refine ⟨forward _, fun ⟨h, hp⟩ => ?_⟩
  obtain ⟨z, hz, hj⟩ := mem_image.mp h
  have hm : (j, kind size q.hidden z) ∈ Local.catalog size γ q v :=
    mem_image.mpr ⟨z, hz, Prod.ext hj rfl⟩
  rwa [uniq (forward _ hm).2 hp] at hm

end Wave
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-! # Distributing updated key catalogs after a wave -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X K N J L : Type} {r t P g H U M D n Q W : ℕ}

abbrev Catalog (K : Type) := Finset (K × (ℕ ⊕ ℕ))

/-- Only the old catalogs of the region and its own newly allocated
keys are needed to construct any output catalog. -/
def collect [Fintype J] (seen : Finset K) (old : J → Catalog K) (fresh : List (K × ℕ)) :
    Catalog K :=
  ((univ.biUnion old) ∪ (fresh.toFinset.image (fun k => (k.1, .inr k.2)))).filter
    (fun p => p.1 ∈ seen)

theorem mem_collect [Fintype J] (seen : Finset K) (old : J → Catalog K) (fresh : List (K × ℕ))
    (k : K) (w : ℕ ⊕ ℕ) :
    (k, w) ∈ collect seen old fresh ↔ k ∈ seen ∧
      ((∃ j, (k, w) ∈ old j) ∨ ∃ h, w = .inr h ∧ (k, h) ∈ fresh) := by
  simp only [collect, mem_filter, mem_union, mem_biUnion, mem_univ, true_and, mem_image,
    List.mem_toFinset, Prod.exists, Prod.mk.injEq]
  aesop

namespace Wave
variable [Field F] {key : V → X → ℕ}
  {C : Fin n → Command F r t T V E X K N P g H U M D key} {a : Index C}

theorem Separate.index (h : Separate C) {i j : Fin n} {v : V}
    (hi : v ∈ Set.range (C i).ref.vertex) (hj : v ∈ Set.range (C j).ref.vertex) : i = j := by
  by_contra hn
  exact Set.disjoint_left.mp (h.vertex i j hn) hi hj

theorem Separate.together (h : Separate C) {i : Fin n} {v w : V} (hi : v ∈ Set.range (C i).ref.vertex) :
    Together C v w ↔ w ∈ Set.range (C i).ref.vertex := by
  constructor
  · rintro (rfl|⟨j, hj, hj'⟩)
    · exact hi
    · rwa [h.index hi hj]
  · exact fun hw => .inr ⟨i, hi, hw⟩

variable (C) [∀ i, Fintype (C i).vertices]

def carryInfo (a : Index C) (q : V → Catalog K) : V → Catalog K :=
  write (fun i => (C i).ref.vertex) q (fun i v =>
    collect (((C i).action.result (a i)).footprint v) (q ∘ (C i).ref.vertex)
      ((C i).action.fresh (a i)))

end Wave
namespace Wave

variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key}
  [∀ i, Fintype (C i).vertices] {a : Index C}

theorem Finish.catalog (h : Finish C s q β γ a) (sep : Separate C) (o : Origins C a s q β γ)
    {near : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean near s β wave.val)
    (room : ∀ v w x, Together C v w → Together C v x → near w x)
    (root : Fin n → V) (new : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U)
    (valid : Known s) (size : V → ℕ) :
    Local.catalog size γ q = carryInfo C a (Local.catalog size β s) := by
  funext v
  unfold carryInfo
  by_cases hv : v ∈ vertices C
  · obtain ⟨i, z, rfl⟩ := hv
    let v := (C i).ref.vertex z
    have hv : v ∈ Set.range (C i).ref.vertex := ⟨z, rfl⟩
    rw [write_at _ _ _ sep.vertex i z]
    ext ⟨j, w⟩
    rw [mem_collect, o.catalog sep color wave old room root new size]
    have e := (h.result i).footprint z
    simp only [← e, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨he, ⟨x, hx, hm⟩|⟨l, hl, hc⟩⟩
      · obtain ⟨x, rfl⟩ := (sep.together hv).mp hx
        exact ⟨he, .inl ⟨x, hm⟩⟩
      · have := sep.index hv hl
        subst l
        exact ⟨he, .inr hc⟩
    · rintro ⟨he, ⟨x, hx⟩|hc⟩
      · exact ⟨he, .inl ⟨_, (sep.together hv).mpr ⟨x, rfl⟩, hx⟩⟩
      · exact ⟨he, .inr ⟨i, hv, hc⟩⟩
  · rw [write_away _ _ _ v hv]
    unfold Local.catalog
    rw [h.outside.footprint v hv]
    apply image_congr
    intro j hj
    have hj' := valid v j hj
    exact Prod.ext (h.outside.old j hj') (kind_congr size (h.outside.degree_old hj'))

end Wave
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# A station's route through its packet coordinates

A port needs its side and either an exterior marker or a packet and
species index. Within an ordered run, the next port is predictable
except at the last species of a packet.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Finset Sphere
open scoped Classical

abbrev PathStep (A r : ℕ) := Bool × Option (Fin A × Fin r)

def nextStep {A r : ℕ} (p : PathStep A r) : PathStep A r :=
  (p.1, p.2.map fun t => (t.1, finRotate r t.2))

variable {F : Type} {x y : Wire} {h D T r g A : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

theorem packet_mem (v : P.diagram.V) (i : Fin (P.diagram.arity v)) {e : P.diagram.E}
    (he : P.diagram.wireAt v i = .inr e) : (P.packets.bits e).1 ∈ P.grid.uses v := by
  simp only [Grid.uses, mem_filter, mem_univ, true_and]
  simpa only [grid, P.packets.left, P.packets.right] using P.diagram.wireAt_incident v i he

variable (ha : ∀ v, (P.grid.uses v).card ≤ A) (v : P.diagram.V)

def path (i : Fin (P.diagram.arity v)) : PathStep A r :=
  ((P.diagram.peer v i).1, (P.diagram.wireAt v i).elim (fun _ => none) fun e =>
    if he : (P.packets.bits e).1 ∈ P.grid.uses v then
      some (Fin.castLE (ha v) ((Grid.number P.grid.packetRank (P.grid.uses v)).symm ⟨(P.packets.bits e).1, he⟩),
        (P.packets.bits e).2) else none)

theorem path_internal (i : Fin (P.diagram.arity v)) {e : P.diagram.E}
    (he : P.diagram.wireAt v i = .inr e) :
    P.path ha v i = ((P.diagram.peer v i).1,
      some (Fin.castLE (ha v) ((Grid.number P.grid.packetRank (P.grid.uses v)).symm
        ⟨(P.packets.bits e).1, P.packet_mem v i he⟩), (P.packets.bits e).2)) := by
  simp only [path, he, Sum.elim_inr, dite_eq_left (P.packet_mem v i he)]

theorem path_exterior (i : Fin (P.diagram.arity v)) {z : Transcript.Boundary x y}
    (he : P.diagram.wireAt v i = .inl z) :
    P.path ha v i = ((P.diagram.peer v i).1, none) := by
  simp only [path, he, Sum.elim_inl]

private theorem runs {n R : ℕ} (f : Fin n → Fin R) (hf : Monotone f) :
    ∃ s : Finset (Fin n), s.card ≤ R ∧ ∀ i j, i.val + 1 = j.val → i ∉ s → f i = f j := by
  let s := univ.filter fun i => ∀ j, i < j → f i < f j
  have inj : Set.InjOn f ↑s := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((mem_filter.mp hi).2 j h).ne he |>.elim
    · exact h
    · exact ((mem_filter.mp hj).2 i h).ne he.symm |>.elim
  refine ⟨s, ?_, ?_⟩
  · simpa only [card_univ, Fintype.card_fin] using
      card_le_card_of_injOn f (fun _ _ => mem_univ _) inj
  · intro i j hij hn
    simp only [s, mem_filter_univ] at hn
    push Not at hn
    obtain ⟨k, hk, hk'⟩ := hn
    exact le_antisymm (hf (by omega)) ((hf (by omega : j ≤ k)).trans hk')

private def packetEnds := univ.filter fun i : Fin (P.diagram.arity v) =>
  ∃ e, P.diagram.wireAt v i = .inr e ∧ (P.packets.bits e).2.val + 1 = r

private theorem ends_le : (P.packetEnds v).card ≤ (P.grid.uses v).card := by
  let s := P.packetEnds v
  choose edge wire last using fun i : s => (mem_filter.mp i.property).2
  let pkt (i : s) : P.grid.uses v := ⟨(P.packets.bits (edge i)).1, P.packet_mem v i.val (wire i)⟩
  have inj : Function.Injective pkt := by
    intro i j he
    have heq : edge i = edge j := P.packets.bits.injective (Prod.ext (congrArg Subtype.val he)
      (Fin.ext (Nat.add_right_cancel ((last i).trans (last j).symm))))
    apply Subtype.ext
    apply P.diagram.wireAt_inj P.loopless
    rw [wire i, wire j, heq]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pkt inj

theorem path_sparse {R : ℕ} (ho : P.diagram.PortOrder R) (v : P.diagram.V) :
    Sphere.Control.Sparse nextStep (P.path ha v) (R + A) := by
  obtain ⟨b, hb, hstep⟩ := ho v
  obtain ⟨s, hs, same⟩ := runs b hb
  refine ⟨s ∪ P.packetEnds v, (card_union_le _ _).trans
    (Nat.add_le_add hs ((P.ends_le v).trans (ha v))), ?_⟩
  intro i j hij hi
  have hpeer := hstep _ _ hij (same i j hij (fun hi' => hi (mem_union_left _ hi')))
  have side : (P.diagram.peer v j).1 = (P.diagram.peer v i).1 := by rw [hpeer]; rfl
  rcases P.diagram.wireAt_next v hij hpeer with ⟨_, _, he, hf⟩ | ⟨e, f, he, hf, hu, hv, ht⟩
  · rw [P.path_exterior ha v i he, P.path_exterior ha v j hf, side]
    rfl
  · have hh : (P.packets.bits e).2.val + 1 < r := by
      have hn : (P.packets.bits e).2.val + 1 ≠ r := fun eq =>
        hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e, he, eq⟩))
      have := (P.packets.bits e).2.isLt
      omega
    obtain ⟨ep, es⟩ := P.packets_succ hu hv ht hh
    have er : finRotate r (P.packets.bits e).2 = (P.packets.bits f).2 := by
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add]
      change (_ + 1 % r) % r = _
      rw [Nat.mod_eq_of_lt (show 1 < r by omega), Nat.mod_eq_of_lt hh, es]
    rw [P.path_internal ha v i he, P.path_internal ha v j hf, side]
    simp only [nextStep, Option.map_some, ep, er]

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Computing a sphere station weight from local packet labels -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Finset Sphere Plant
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g A : ℕ} {W : ℝ}

private def packetReadFromPathLabel {w : ℕ} (s : bitsAt w r) (i : Fin A × Fin r) : Bool :=
  if h : i.1.val < w then s i.2 ⟨i.1.val, h⟩ else false

/-- The station table, local path and exterior strings suffice. A wedge
outside the range of the packet code contributes zero. -/
def pathLabel [Field F] (w : ℕ) (S : Table F)
    (p : Fin (wd S.1 + wd S.2.1) → PathStep A r) (l t : List Bool) (v : Wedge r) : F :=
  ∑ z : bitsAt w r, if (markCode w r z).val = v then
    Diagram.fromList S (Diagram.restore (packetReadFromPathLabel z) (List.ofFn p) l t) else 0

variable (P : Input F x y h D T r g W) (ha : ∀ v, (P.grid.uses v).card ≤ A)

private theorem weight_restore (j : P.diagram.V) (s : Finset P.Edges) (hs : s = P.grid.uses j)
    (q : Val x × Val y) (z : bitsAt s.card r) :
    P.weight j q (fun e t => Grid.read P.grid.packetRank s (z t) e) =
      Diagram.fromList (P.diagram.table j)
        (Diagram.restore (packetReadFromPathLabel z) (List.ofFn (P.path ha j))
          ((P.diagram.extLeft j).map (bits x q.1)) ((P.diagram.extRight j).map (bits y q.2))) := by
  subst s
  apply P.diagram.vertex_restore
  · intro i e he
    rw [P.path_internal ha j i he]
    refine ⟨_, rfl, ?_⟩
    change Grid.read P.grid.packetRank (P.grid.uses j) (z (P.packets.bits e).2) (P.packets.bits e).1 = _
    simp [Grid.read, P.packet_mem j i he, packetReadFromPathLabel]
  · intro i a he
    rw [P.path_exterior ha j i he, P.diagram.exterior_side j i he]

theorem pathLabel_eq [Field F] (K : Type) [Field K] (v : P.Occupied)
    (i : Fin (P.grid.stations v).card) (q : Val x × Val y)
    (s : Level r ((P.grid.template K P.weight v).level ((P.grid.template K P.weight v).old i))) :
    (P.grid.template K P.weight v).stationWeight q i s =
      pathLabel (P.grid.uses (P.grid.label v i)).card (P.diagram.table (P.grid.label v i))
        (P.path ha (P.grid.label v i)) ((P.diagram.extLeft (P.grid.label v i)).map (bits x q.1))
        ((P.diagram.extRight (P.grid.label v i)).map (bits y q.2)) s.val := by
  rw [← P.grid.mark_label v i]
  unfold Template.stationWeight pathLabel
  apply sum_congr rfl
  intro z _
  apply if_congr Subtype.ext_iff _ rfl
  exact P.weight_restore ha _ _ (P.grid.mark_label v i) q z

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # The symbolic alphabet of a named ordinary key -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout.Key

open Surface.Stage
open scoped Classical

variable {V X : Type} {t : ℕ}

private theorem copy_val {k j : ℕ} (h : k = j) (x : Level t k) :
    (Equiv.cast (congrArg (Level t) h) x).val = x.val := by subst j; rfl

private theorem left_nest (key : V → X → ℕ) (x : X) (v : V) (ns : List ℕ) (z : Values t ns) :
    lookup key ns (.inl v) (nest x ns z) = .inl (key v x) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [lookup_previous key (ns := ns) (.inl v) trivial]; exact ih _

private theorem right_nest (key : V → X → ℕ) (x : X) (ns : List ℕ)
    (z : Values t ns) (j : Fin ns.length) :
    lookup key ns (.inr j.val) (nest x ns z) = .inr (z j).val := by
  induction ns with
  | nil => exact j.elim0
  | cons n ns ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.val_last, lookup_fresh]
      exact congrArg Sum.inr (copy_val (by simp [order]) (z (Fin.last ns.length)))
    | cast j =>
      rw [Fin.val_castSucc, lookup_previous key (ns := ns) (.inr j.val) j.isLt]
      change lookup key ns (.inr j.val) (nest x ns (cut n ns z).1) = _
      rw [ih]
      exact congrArg Sum.inr (copy_val (by simp [order]) (z j.castSucc))

variable {Y : Alphabet V} (index : ∀ v, Y.state v ↪ ℕ) (t : ℕ) (ns : List ℕ)

def symbol : (k : Key V ns) → (alphabet Y t ns).state k ↪ Symbol t
  | .inl v => (index v).trans ⟨.inl, Sum.inl_injective⟩
  | .inr _ => ⟨fun x => .inr x.val, Sum.inr_injective.comp Subtype.val_injective⟩

theorem lookup_stack (key : V → X → ℕ) (init : Y.State → X)
    (hi : ∀ v a, key v (init a) = index v (a v)) (z : (alphabet Y t ns).State) (k : Key V ns) :
    lookup key ns (name ns k) (stack Y t ns init z) = symbol index t ns k (z k) := by
  cases k with
  | inl i =>
    exact (left_nest key _ i ns _).trans (congrArg Sum.inl (hi i (old Y t ns z)))
  | inr j => exact right_nest key _ ns _ j

def residueDecoder (k : ℕ) : Order.Decoder (Symbol t) :=
  Order.decode (Level t k) (Chunk.width t k)
    (binaryCode _ _ (Chunk.card_le _ _)) (fun x => .inr x.val)

def decoders (N : ℕ) (D : Finset (Order.Decoder ℕ)) : Finset (Order.Decoder (Symbol t)) :=
  D.image (.map Sum.inl ·) ∪ (Finset.range (N + 1)).image (residueDecoder t)

theorem card_decoders (N : ℕ) (D : Finset (Order.Decoder ℕ)) :
    (decoders t N D).card ≤ D.card + (N + 1) := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem decode_symbol (N : ℕ) (D : Finset (Order.Decoder ℕ))
    (hd : ∀ i, Order.decode _ _ (Y.code i) (index i) ∈ D) (hk : ∀ i ∈ ns, i ≤ N)
    (k : Key V ns) :
    Order.decode _ _ ((alphabet Y t ns).code k) (symbol index t ns k) ∈ decoders t N D := by
  cases k with
  | inl v =>
    apply Finset.mem_union_left
    change Order.decode _ _ (Y.code v) (Sum.inl ∘ index v) ∈ _
    rw [Order.decode_comp]
    exact Finset.mem_image_of_mem _ (hd v)
  | inr i =>
    apply Finset.mem_union_right
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _ (order_mem ns i))))

end Unification.OmegaNetworks.Compression.Sphere.Layout.Key
end

/-! # Translating station descriptions into local wire-reading rules -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout.Key

open scoped Classical
open Surface Stage
variable {V X E T F : Type} {r t M : ℕ} {a b : Wire} {Y : Alphabet V}

private theorem lift_names (ns : List ℕ) (u : List (V ⊕ ℕ))
    (h : ∀ j ∈ u, Surface.available ns.length j) :
    ∃ q : List (Key V ns), q.map (name ns) = u := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons j u ih =>
    obtain ⟨i, hi⟩ := exists_name ns j (h _ (by simp))
    obtain ⟨l, hl⟩ := ih (fun k hk => h k (.tail _ hk))
    exact ⟨i::l, by simp [hi, hl]⟩

/-- A common label menu, the exterior order, and the address convention
for the original selectors. No chunk shape needs to be fixed yet. -/
structure Book (s : Stage F r t T V E X) (Q : Source Y a b s)
    (labels : Finset (Label F r t)) (dec : Finset (Order.Decoder ℕ)) (n : ℕ) where
  left : Order.Exterior Q.left
  right : Order.Exterior Q.right
  key : V → X → ℕ
  ext : Option T → X → List Bool × List Bool
  index : ∀ v, Y.state v ↪ ℕ
  key_init : ∀ v x y z, key v (Q.init x y z) = index v (z v)
  ext_init : ∀ i x y z, ext (item s.scene.cell i).label.name (Q.init x y z) =
    ((left.ports i).map (bits a x), (right.ports i).map (bits b y))
  decoder : ∀ v, Order.decode _ _ (Y.code v) (index v) ∈ dec
  recorded : ∀ i, Tabulated key ext s.hidden (item s.scene.cell i) labels n

variable [Fintype V] {s : Stage F (M * r) (M * t) T V E X} {Q : Source Y a b s}
  {labels : Finset (Label F (M * r) (M * t))} {dec : Finset (Order.Decoder ℕ)} {n N : ℕ}

theorem rules_of_describes (left : Order.Exterior Q.left) (right : Order.Exterior Q.right)
    (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool)
    (index : ∀ v, Y.state v ↪ ℕ) (key_init : ∀ v x y z, key v (Q.init x y z) = index v (z v))
    (ext_init : ∀ i x y z, ext (item s.scene.cell i).label.name (Q.init x y z) =
      ((left.ports i).map (bits a x), (right.ports i).map (bits b y)))
    (f : Place s.scene.cell → Label F (M * r) (M * t)) (u : Place s.scene.cell → List (V ⊕ ℕ))
    (hd : ∀ i, Describes key ext s.hidden (item s.scene.cell i) (f i) (u i)) :
    ∃ W : Order.Rules (share s Q), W.left = left ∧ W.right = right ∧
      W.tag = symbol index (M * t) s.hidden ∧ W.label = f ∧
        ∀ i, (W.reads i).map (name s.hidden) = u i := by
  have valid (i : Place s.scene.cell) (j) (hj : j ∈ u i) : Surface.available s.hidden.length j := by
    have hv := (Q.controls i.1 _ (List.get_mem _ i.2)).within
    apply (Q.tracks.present _).mp
    exact ⟨_, hv ((hd i).1 ▸ List.mem_toFinset.mpr hj)⟩
  choose k hk using fun i => lift_names s.hidden (u i) (valid i)
  let W : Order.Rules (share s Q) :=
    { left := left, right := right, tag := symbol index (M * t) s.hidden, label := f
      reads := k
      seen := by
        intro i j hj
        apply mem_filter.mpr
        rw [← (hd i).1, ← hk i, List.mem_toFinset]
        exact List.mem_map_of_mem hj
      run := by
        intro i x y z a' b'
        change (item s.scene.cell i).table (stack Y (M * t) s.hidden (Q.init x y) z) a' b' = _
        rw [(hd i).2, base_stack, ext_init, ← hk i, List.map_map]
        simp only [Function.comp_def, lookup_stack index (M * t) s.hidden key (Q.init x y)
          (fun j w => key_init j x y w)] }
  exact ⟨W, rfl, rfl, rfl, rfl, hk⟩

theorem Book.rules (L : Book s Q labels dec n) (hN : ∀ j ∈ s.hidden, j ≤ N) :
    ∃ W : Order.Rules (share s Q),
      (∀ i, W.label i ∈ labels) ∧ (∀ i, (W.reads i).length ≤ n) ∧
        ∀ j, W.signal j ∈ decoders (M * t) N dec := by
  choose f hf u hn hd using L.recorded
  obtain ⟨W, _, _, ht, hl, hr⟩ := rules_of_describes L.left L.right L.key L.ext L.index
    L.key_init L.ext_init f u hd
  refine ⟨W, hl.symm ▸ hf, fun i => ?_, ?_⟩
  · have h := hn i
    rwa [← hr i, List.length_map] at h
  · intro j
    rw [Order.Rules.signal, ht]
    exact decode_symbol _ _ _ _ _ L.decoder hN j

end Unification.OmegaNetworks.Compression.Sphere.Layout.Key
end

/-! # Emitting the specific labels selected by a local script -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

open Surface Surface.Stage Surface.Local
open scoped Classical
variable {F T V E X J L K N : Type} {r t M : ℕ}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}

namespace Surface.Local.Matches

variable {G : Record F r t V E K N} {s : Stage F r t T V E X}
  (h : Matches R.world β s G)

def row (i : Layout.Place s.scene.cell) : Entry F r t K N :=
  (G.rows i.1).get ⟨i.2.val, (h.rows i.1).length_eq ▸ i.2.isLt⟩

theorem represents (i : Layout.Place s.scene.cell) :
    Represents R.world β s.hidden (Layout.item s.scene.cell i) (h.row i) :=
  (h.rows i.1).get i.2.isLt _

end Surface.Local.Matches
namespace Layout.Key

variable {Y : Alphabet V} (index : ∀ v, Y.state v ↪ ℕ)

/-- Alphabet width and exact decoder determined by the key's kind. -/
def info (t : ℕ) : ℕ ⊕ ℕ → ℕ × Order.Decoder (Symbol t)
  | .inl n => (Nat.clog 2 n, Order.decode (Fin n) (Nat.clog 2 n)
      (binaryCode _ _ (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) n))
      (fun v => .inl v.val))
  | .inr n => (Chunk.width t n, residueDecoder t n)

theorem symbol_info (size : V → ℕ)
    (sel : ∀ v, (Y.width v, Order.decode _ _ (Y.code v) (Sum.inl ∘ index v)) =
      info t (.inl (size v)))
    (ns : List ℕ) (j : Key V ns) :
    ((alphabet Y t ns).width j, Order.decode _ _ ((alphabet Y t ns).code j) (symbol index t ns j)) =
      info t (kind size ns (name ns j)) := by
  cases j with
  | inl v => exact sel v
  | inr i =>
    change _ = info t (.inr (Local.degree ns (.inr i.val : V ⊕ ℕ)))
    rw [degree_order]
    rfl

variable [Fintype V] {a b : Wire} {G : Record F (M * r) (M * t) V E K N}
  {s : Stage F (M * r) (M * t) T V E X} {A : Source Y a b s}

theorem intrinsic (h : Matches R.world β s G)
    (left : Order.Exterior A.left) (right : Order.Exterior A.right)
    (hi : ∀ v x y z, R.key v (A.init x y z) = index v (z v))
    (he : ∀ i x y z, R.ext (item s.scene.cell i).label.name (A.init x y z) =
      ((left.ports i).map (bits a x), (right.ports i).map (bits b y))) :
    ∃ W : Order.Rules (share s A), W.left = left ∧ W.right = right ∧
      W.tag = symbol index (M * t) s.hidden ∧ ∀ i, W.label i = (h.row i).label ∧
        (W.reads i).map (β ∘ name s.hidden) = (h.row i).reads := by
  choose u hu hv using fun i => (h.represents i).label
  obtain ⟨W, hw, hw', hk, hl, hr⟩ := rules_of_describes left right R.key R.ext index hi he _ _ hv
  exact ⟨W, hw, hw', hk, fun i => ⟨congrFun hl i, by rw [← List.map_map, hr, hu]⟩⟩

end Layout.Key
end Unification.OmegaNetworks.Compression.Sphere
end

/-! # Labels of auxiliary insertion tables -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Finset Sphere Surface Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ n : ℕ} {W : ℝ} {ε : ℝ} (P : Input F x y h D T (d * b) g W)

def kit (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) : P.Tools K ℓ m :=
  fun v => SphereScale.canonical hK (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)

theorem kit_mem [Fintype K] (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) (v : P.Occupied) :
    (P.kit sc hK v).program ∈ SphereScale.pool F hK :=
  mem_image_of_mem _ (mem_univ (SphereScale.pattern (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)))

variable (p : P.Kits K m n ε)

def key (v : P.Occupied) (s : P.Parameters p) := (s.2 v).val

def external (v : Option P.diagram.V) (s : P.Parameters p) : List Bool × List Bool :=
  match v with
  | none => ([], [])
  | some v => ((P.diagram.extLeft v).map (bits x s.1.1), (P.diagram.extRight v).map (bits y s.1.2))

def auxLabel (q : Program F n b d) (s : Shape n b d) (j : Option (Fin n)) :
    Stage.Label F (d * b) d := fun _ _ u a b =>
  match u with
  | [.inl i] =>
      if h : i < q.labels then
        match j with
        | none => q.scalar s ⟨i, h⟩
        | some j =>
            if he : Sphere.energy a.val = (s.1 j).val ∧ Sphere.energy b.val = (s.2 j).val then
              q.table s ⟨i, h⟩ j ⟨a, he.1⟩ ⟨b, he.2⟩
            else 0
      else 0
  | _ => 0

def auxMenu (S : Finset (Program F n b d)) : Finset (Stage.Label F (d * b) d) :=
  univ.image fun i : ↥S × Shape n b d × Option (Fin n) => auxLabel i.1.val i.2.1 i.2.2

theorem card_auxMenu (S : Finset (Program F n b d)) :
    (auxMenu S).card ≤ S.card * (((d * b + 1) * (d * (energyConstant * b ^ 2) + 1)) ^ n * (n + 1)) := by
  unfold auxMenu
  refine card_image_le.trans_eq ?_
  simp only [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_option,
    Fintype.card_fun, Fintype.card_fin, mul_pow]

theorem mem_auxMenu (S : Finset (Program F n b d)) (q : Program F n b d) (hq : q ∈ S)
    (e : Shape n b d) (i : Option (Fin n)) : auxLabel q e i ∈ auxMenu S :=
  mem_image_of_mem _ (mem_univ ((⟨q, hq⟩ : ↥S), e, i))

variable (s : P.Occupied → Shape n b d) (v : P.Occupied)

theorem collector_label :
    Stage.Describes (P.key p) (P.external p) [] (Template.collectorAt p P.tag s v)
      (auxLabel (p v).program (s v) none) [.inl v] := by
  refine ⟨by simp; rfl, fun a u w => ?_⟩
  change (p v).program.scalar (s v) (a.2 v) =
    auxLabel (p v).program (s v) none [] [] [.inl (a.2 v).val] u.val w.val
  simp [auxLabel]

theorem auxiliary_label (j : Fin n) :
    Stage.Describes (P.key p) (P.external p) [] (Template.auxAt p P.tag s v j)
      (auxLabel (p v).program (s v) (some j)) [.inl v] := by
  refine ⟨by simp; rfl, fun a u w => ?_⟩
  change Level (d * b) ((s v).1 j).val at u
  change Level d ((s v).2 j).val at w
  change (p v).program.table (s v) (a.2 v) j u w =
    auxLabel (p v).program (s v) (some j) [] [] [.inl (a.2 v).val] u.val w.val
  simp [auxLabel, u.property, w.property]

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-!
# Exterior port order at the terminal collectors

Each named station retains its two original lists of exterior bits
in local port order. Unnamed stations carry no exterior bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Sphere Surface Routing.Private
open Sphere.Layout (Place item)

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

private def collectPorts {X : Type} (side : X → slots x ⊕ slots y)
    (l : P.diagram.V → List X) (nd : ∀ v, (l v).Nodup)
    (hm : ∀ v i, i ∈ l v ↔ Packing.portEnd P.diagram (side i) = v) :
    Order.Exterior (P.draw p s hz ∘ side) where
  ports i := (item z.scene.cell i).label.name.elim [] l
  nodup i := by cases (item z.scene.cell i).label.name <;> simp [nd]
  mem i j := by
    have hd : P.draw p s hz (side j) = i ↔
        (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram (side j)) :=
      ⟨fun h => h ▸ P.draw_name p s hz (side j), P.draw_eq p s hz (side j) i⟩
    rw [Function.comp_apply, hd]
    cases (item z.scene.cell i).label.name <;> simp [hm, eq_comm]

def inputPorts : Order.Exterior (P.draw p s hz ∘ Sum.inl) :=
  P.collectPorts p s hz Sum.inl P.diagram.extLeft P.diagram.extLeft_nodup P.diagram.mem_extLeft

def outputPorts : Order.Exterior (P.draw p s hz ∘ Sum.inr) :=
  P.collectPorts p s hz Sum.inr P.diagram.extRight P.diagram.extRight_nodup P.diagram.mem_extRight

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # A finite menu for the original station insertions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere Surface
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ n : ℕ} {W ε : ℝ}

private abbrev Route (L : Table F) (r n R : ℕ) :=
  {p : Fin (wd L.1 + wd L.2.1) → PathStep n r // Control.Sparse nextStep p (R + n)}

private def fromPath (L : Table F) (r t n R : ℕ) (v : Fin (n + 1) × Route L r n R) :
    Stage.Label F r t :=
  fun x y _ a _ => pathLabel v.1.val L v.2.val x y a

/-- Only tables below the cell arity bound are needed. Each can use
any ordered route with a bounded number of interruptions. -/
def oldMenu (S : Finset (Table F)) (r t n R Z : ℕ) : Finset (Stage.Label F r t) :=
  (S.filter fun L => wd L.1 + wd L.2.1 ≤ Z).biUnion fun L => univ.image (fromPath L r t n R)

theorem card_oldMenu (S : Finset (Table F)) (r t n R Z : ℕ) :
    (oldMenu S r t n R Z).card ≤ S.card * ((n + 1) * (Z * (2 * (n * r + 1)) + 1) ^ (R + n + 1)) := by
  let a := S.filter fun L => wd L.1 + wd L.2.1 ≤ Z
  unfold oldMenu
  calc
    _ ≤ ∑ L ∈ a, (univ.image (fromPath L r t n R)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ a, (n + 1) * (Z * (2 * (n * r + 1)) + 1) ^ (R + n + 1) := by
      apply sum_le_sum
      intro L hL
      have h := Control.card_sparse (@nextStep n r) (wd L.1 + wd L.2.1) (R + n)
      have hz := (mem_filter.mp hL).2
      have he : Fintype.card (PathStep n r) = 2 * (n * r + 1) := by simp [PathStep]
      rw [he] at h
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (h.trans (by gcongr))
    _ ≤ _ := by
      rw [sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le ..)

variable (P : Input F x y h D T (d * b) g W) (p : P.Kits K m n ε)

theorem external_original (v : P.Occupied) (j : P.diagram.V) (s : P.Parameters p) :
    P.external p (P.tag (n := n) v (.inl j)).name s =
      ((P.diagram.extLeft j).map (bits x s.1.1), (P.diagram.extRight j).map (bits y s.1.2)) := by
  by_cases hm : P.mobile j
  · have hl : P.diagram.extLeft j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun i hi => P.ext (.inl i) ((P.diagram.mem_extLeft _ _).mp hi ▸ hm)
    have hr : P.diagram.extRight j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun i hi => P.ext (.inr i) ((P.diagram.mem_extRight _ _).mp hi ▸ hm)
    simp [tag, hm, external, hl, hr]
  · simp [tag, hm, external]

theorem original_label (ha : ∀ v, (P.grid.uses v).card ≤ n) (S : Finset (Table F))
    (hS : ∀ v, P.diagram.table v ∈ S) {R Z : ℕ} (ho : P.diagram.PortOrder R)
    (hZ : ∀ v, P.diagram.arity v ≤ Z) (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    ∃ L ∈ oldMenu S (d * b) d n R Z,
      Stage.Describes (P.key p) (P.external p) [] (Template.originalAt p P.tag c i) L [] := by
  let j := P.grid.label c i
  let t := P.diagram.table j
  let v : Fin (n + 1) × Route t (d * b) n R :=
    (⟨_, Nat.lt_succ_of_le (ha j)⟩, ⟨P.path ha j, P.path_sparse ha ho j⟩)
  refine ⟨fromPath t (d * b) d n R v, ?_, ?_, ?_⟩
  · apply mem_biUnion.mpr
    exact ⟨t, mem_filter.mpr ⟨hS j, hZ j⟩, mem_image_of_mem _ (mem_univ v)⟩
  · change ∅ = (P.tag (n := n) c (.inl j)).reads
    by_cases hm : P.mobile j <;> simp [tag, hm]
  · intro x a b
    change (P.grid.template K P.weight c).stationWeight x.1 i a =
      pathLabel (P.grid.uses j).card t (P.path ha j)
        (P.external p (P.tag (n := n) c (.inl j)).name x).1
        (P.external p (P.tag (n := n) c (.inl j)).name x).2 a.val
    rw [external_original]
    exact P.pathLabel_eq ha K c i _ _

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Initial table descriptions uniform across all ordered input diagrams -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere Surface SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] [Fintype K] {x y : Wire}
  {h D T b d g m ℓ R : ℕ} {W : ℝ}

def initialMenu (hK : Ready K ℓ D g m b d) (S : Finset (Table F)) (T R : ℕ) :=
  oldMenu S (d * b) d (probes ℓ D) R (100 * D * T) ∪ auxMenu (pool F hK)

theorem card_initialMenu (hK : Ready K ℓ D g m b d) (S : Finset (Table F)) (T R : ℕ) :
    let n := probes ℓ D
    (initialMenu hK S T R).card ≤
      S.card * ((n + 1) * (100 * D * T * (2 * (n * (d * b) + 1)) + 1) ^ (R + n + 1)) +
      Fintype.card (Pattern K D g n) *
        (((d * b + 1) * (d * (Routing.Private.energyConstant * b ^ 2) + 1)) ^ n * (n + 1)) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_oldMenu ..)
  exact (card_auxMenu _).trans (Nat.mul_le_mul_right _ (pool_bound F hK))

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d)

omit [Field F] in
theorem maxArity (v : P.diagram.V) : P.diagram.arity v ≤ 100 * D * T := by
  have hb : (P.diagram.arity v : ℝ) ≤ 100 * D * T := by
    refine le_trans ?_ (P.mass (P.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if P.place w = P.place v then (P.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)
  exact_mod_cast hb

omit [Field F] in
theorem maxPackets (sc : Scales g ℓ D T m b d) (v : P.diagram.V) :
    (P.grid.uses v).card ≤ probes ℓ D := by
  apply Nat.le_of_mul_le_mul_left _ sc.Rpos
  calc
    _ ≤ P.diagram.arity v := P.uses_card v
    _ ≤ 100 * D * T := P.maxArity v
    _ ≤ 100 * D * (2 * (d * b * size ℓ D)) := Nat.mul_le_mul_left _ sc.upper
    _ = d * b * (200 * D * size ℓ D) := by ring
    _ ≤ _ := by unfold probes; gcongr; decide

theorem plant_tabulated (hK : Ready K ℓ D g m b d) (S : Finset (Table F))
    (hS : ∀ v, P.diagram.table v ∈ S) (ho : P.diagram.PortOrder R)
    (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d) :
    let p := P.kit sc hK
    ∀ c, ∀ u ∈ ((P.plant p s).scene.cell c).stations,
      Stage.Tabulated (P.key p) (P.external p) [] u (initialMenu hK S T R) 1 := by
  intro p c u hu
  have aux (i : Option (Fin (probes ℓ D))) :
      auxLabel (p c).program (s c) i ∈ initialMenu hK S T R :=
    mem_union_right _ (mem_auxMenu _ _ (P.kit_mem sc hK c) (s c) i)
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, aux none, _, le_rfl, P.collector_label p s c⟩
  · exact ⟨_, aux (some i), _, le_rfl, P.auxiliary_label p s c i⟩
  · obtain ⟨L, hL, h⟩ := P.original_label p (P.maxPackets sc) S hS ho P.maxArity c i
    exact ⟨L, mem_union_left _ hL, [], Nat.zero_le _, h⟩

end Unification.OmegaNetworks.Compression.Rounds.Input
end
