-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardParcel

/-! # Recovering occupied rows and their ranks -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Presents.Plan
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

end Unification.OmegaNetworks.Assembly.Template.Presents.Plan
end

/-! # Reading old and copied bits from the merged tables -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel.Manifest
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

end Unification.OmegaNetworks.Assembly.Parcel.Manifest
end

/-! # Evaluating all the rows of a group -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel.Manifest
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

end Unification.OmegaNetworks.Assembly.Parcel.Manifest
end

/-! # Presenting the merged diagram -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel.Manifest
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

end Unification.OmegaNetworks.Assembly.Parcel.Manifest
end

/-! # Resolving original contacts on the child host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Presents.Plan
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

end Unification.OmegaNetworks.Assembly.Template.Presents.Plan
end

/-!
# The finite alphabet of each ordinary key

A local catalog translates short key names to selector cardinalities
and residual energies. Updating a region requires only the incoming
catalogs, the new footprint, and the fresh keys of that region.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local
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
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Distributing updated key catalogs after a wave -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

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
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# A station's route through its packet coordinates

A port needs its side and either an exterior marker or a packet and
species index. Within an ordered run, the next port is predictable
except at the last species of a packet.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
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

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Computing a sphere station weight from local packet labels -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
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

end Unification.OmegaNetworks.Rounds.Input
end

/-! # The symbolic alphabet of a named ordinary key -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Key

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

end Unification.OmegaNetworks.Sphere.Layout.Key
end

/-! # Translating station descriptions into local wire-reading rules -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Layout.Key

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

end Unification.OmegaNetworks.Sphere.Layout.Key
end

/-! # Emitting the specific labels selected by a local script -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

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
end Unification.OmegaNetworks.Sphere
end

/-! # Labels of auxiliary insertion tables -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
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

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Exterior port order at the terminal collectors

Each named station retains its two original lists of exterior bits
in local port order. Unnamed stations carry no exterior bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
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

end Unification.OmegaNetworks.Rounds.Input
end

/-! # A finite menu for the original station insertions -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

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

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Initial table descriptions uniform across all ordered input diagrams -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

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

end Unification.OmegaNetworks.Rounds.Input
end

/-!
# Ordering initial data by local keys

Station numbers only need to distinguish one occupied cell, and host
numbers one closed neighborhood. A packet is then identified by its
two endpoint keys and its quotient index in the parallel bundle.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

structure LocalRanks : Prop where
  supplied : P.ranks.isSome
  stations : ∀ a b, P.place a = P.place b → P.stationRank a = P.stationRank b → a = b
  hosts : ∀ u, Set.InjOn P.hostRank (insert u (P.adj u) : Finset P.V)

def atHost (c : P.Occupied) (v : P.diagram.V) :=
  (P.place v).2 = c.val.2 ∧ (P.place v).1 ∈ insert c.val.1 (P.adj c.val.1)

def incidentPacket (c : P.Occupied) (e : P.Edges) :=
  P.grid.cell (P.grid.src e) = c ∨ P.grid.cell (P.grid.dst e) = c

theorem endpoints_atHost (hr : 0 < r) (c : P.Occupied) (e : P.Edges) (he : P.incidentPacket c e) :
    P.atHost c (P.grid.src e) ∧ P.atHost c (P.grid.dst e) := by
  obtain ⟨block, edge⟩ := P.contact hr e
  rcases he with h|h
  · have h' : P.place (P.grid.src e) = c.val := congrArg Subtype.val h
    rw [h'] at edge block
    simp only [atHost, h', mem_insert]
    exact ⟨⟨True.intro, .inl True.intro⟩, block, edge⟩
  · have h' : P.place (P.grid.dst e) = c.val := congrArg Subtype.val h
    rw [h'] at edge block
    simp only [atHost, h', mem_insert]
    exact ⟨⟨block.symm, edge.imp Eq.symm (P.sym _ _)⟩, True.intro, .inl True.intro⟩

variable {P}

theorem LocalRanks.node (H : P.LocalRanks) {c : P.Occupied} {a b : P.diagram.V}
    (ha : P.atHost c a) (hb : P.atHost c b) (he : P.nodeRank a = P.nodeRank b) : a = b := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp he
  exact H.stations a b (Prod.ext (H.hosts _ ha.2 hb.2 h₁) (ha.1.trans hb.1.symm)) h₂

theorem LocalRanks.station (H : P.LocalRanks) (c : P.Occupied) :
    Set.InjOn P.grid.stationRank (P.grid.stations c) := by
  intro a ha b hb h
  simp only [Grid.stations, mem_coe, mem_filter, mem_univ, true_and] at ha hb
  exact H.stations a b (congrArg Subtype.val (ha.trans hb.symm)) h

variable (P)

private def first (hr : 0 < r) (e : P.Edges) := P.packets.bits.symm (e, ⟨0, hr⟩)

private theorem first_eq (hr : 0 < r) (e : P.Edges) : (P.packets.bits (P.first hr e)).1 = e :=
  congrArg Prod.fst (P.packets.bits.apply_symm_apply _)

theorem packetRank_eq (hr : 0 < r) (hs : P.ranks.isSome) (e : P.diagram.E) :
    P.packetRank (P.packets.bits e).1 = Nat.pair (P.nodeRank (P.diagram.source e))
      (Nat.pair (P.nodeRank (P.diagram.target e)) (ordinal P.diagram e / r)) := by
  let u := P.first hr (P.packets.bits e).1
  have hp : (P.packets.bits u).1 = (P.packets.bits e).1 := P.first_eq hr _
  have h₁ : P.diagram.source u = P.diagram.source e := by rw [← P.packets.left, hp, P.packets.left]
  have h₂ : P.diagram.target u = P.diagram.target e := by rw [← P.packets.right, hp, P.packets.right]
  have he := (P.packets_numbered.2 u e h₁ h₂).mp hp
  unfold packetRank
  rw [dite_eq_left (And.intro hs hr)]
  dsimp only
  rw [P.packets.left, P.packets.right, ← he]
  rfl

variable {P}

theorem LocalRanks.packet (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) :
    Set.InjOn P.grid.packetRank {e | P.incidentPacket c e} := by
  intro i hi j hj he
  obtain ⟨a, b⟩ := P.endpoints_atHost hr c i hi
  obtain ⟨a', b'⟩ := P.endpoints_atHost hr c j hj
  change P.packetRank i = P.packetRank j at he
  unfold packetRank at he
  simp only [dite_eq_left (And.intro H.supplied hr), Nat.pair_eq_pair] at he
  have hs := H.node a a' he.1
  have ht := H.node b b' he.2.1
  let u := P.first hr i
  let v := P.first hr j
  have h₁ : P.diagram.source u = P.diagram.source v := by
    rw [← P.packets.left u, ← P.packets.left v, P.first_eq, P.first_eq]
    exact hs
  have h₂ : P.diagram.target u = P.diagram.target v := by
    rw [← P.packets.right u, ← P.packets.right v, P.first_eq, P.first_eq]
    exact ht
  have hh := (P.packets_numbered.2 u v h₁ h₂).mpr he.2.2
  simpa only [u, v, first_eq] using hh

theorem LocalRanks.mark (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) (i : P.grid.Index c) :
    Set.InjOn P.grid.packetRank (P.grid.mark c i) :=
  (H.packet hr c).mono (fun _ h => P.grid.touches c i h)

theorem LocalRanks.seam (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied) :
    Set.InjOn P.grid.seamRank (P.grid.ports c) := by
  let next (v : P.Occupied) := v.val.2 = c.val.2 ∧ v.val.1 ∈ insert c.val.1 (P.adj c.val.1)
  have eq {u v : P.Occupied} (hu : next u) (hv : next v) (h : P.grid.cellRank u = P.grid.cellRank v) :
      u = v := Subtype.ext (Prod.ext (H.hosts _ hu.2 hv.2 h) (hu.1.trans hv.1.symm))
  have inside (i : P.grid.Seam) (hi : i ∈ P.grid.ports c) : next i.val.1 ∧ next i.val.2 := by
    obtain ⟨e, he, he'⟩ := i.property.2
    simp only [Grid.ports, mem_filter, mem_univ, true_and, ← he, ← he'] at hi
    rw [← he, ← he']
    exact P.endpoints_atHost hr c e hi
  intro i hi j hj e
  obtain ⟨a, b⟩ := inside i hi
  obtain ⟨a', b'⟩ := inside j hj
  obtain ⟨e, e'⟩ := Nat.pair_eq_pair.mp e
  exact Subtype.ext (Prod.ext (eq a a' e) (eq b b' e'))

end Unification.OmegaNetworks.Rounds.Input

namespace Unification.OmegaNetworks.Sphere.Grid
open Finset
open scoped Classical
theorem number_idxOf {A : Type} {s : Finset A} {f : A → ℕ} (hf : Set.InjOn f s) (x : s) :
    ((number f s).symm x).val = ((s.image f).sort (· ≤ ·)).idxOf (f x.val) := by
  let g i := f (number f s i).val
  have h : (List.ofFn g).Nodup := by rw [number_keys hf]; exact Finset.sort_nodup _ _
  have h' := h.idxOf_getElem ((number f s).symm x).val
    (by simp : ((number f s).symm x).val < (List.ofFn g).length)
  simp only [List.getElem_ofFn] at h'
  rw [← number_keys hf]
  simpa [g] using h'.symm

end Unification.OmegaNetworks.Sphere.Grid
end

/-! # Reading a parallel bundle using only its endpoint keys and offsets -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Packing
open scoped Classical

abbrev Peer := Bool × Option (ℕ × ℕ)
abbrev Line := (ℕ × ℕ) × ℕ

def line (v i : ℕ) (p : Peer) : Option Line :=
  p.2.map fun t => if p.1 then ((t.1, v), t.2) else ((v, t.1), i)

structure StationView (F : Type) where
  table : Table F
  mobile : Bool
  route : List Peer

def StationView.pin {F : Type} (v : StationView F) (i : ℕ) : Peer :=
  v.route[i]?.getD (false, none)

def StationView.line {F : Type} (v : StationView F) (k i : ℕ) := Input.line k i (v.pin i)

def rankEdge (i : Line) := Nat.pair i.1.1 (Nat.pair i.1.2 i.2)

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)

def inspect (v : P.diagram.V) : StationView F where
  table := P.diagram.table v
  mobile := decide (P.mobile v)
  route := List.ofFn (fun i => ((P.diagram.peer v i).1,
    (P.diagram.peer v i).2.map (Prod.map P.nodeRank id)))

theorem inspect_pin (v : P.diagram.V) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).pin i = ((P.diagram.peer v i).1, (P.diagram.peer v i).2.map (Prod.map P.nodeRank id)) := by
  simp [inspect, StationView.pin]

def wireKey (e : P.diagram.E) : Line :=
  ((P.nodeRank (P.diagram.source e), P.nodeRank (P.diagram.target e)), P.diagram.srcOffset e)

private theorem at_port (v : P.diagram.V) (j : Transcript.Ports (P.diagram.table v)) :
    let G := P.diagram
    let i := Transcript.positions (.pair (G.table v).1 (G.table v).2.1) j
    (P.inspect v).line (P.nodeRank v) i.val =
      (Transcript.wires G v j).elim (fun _ => none) (fun e => some (P.wireKey e)) := by
  intro G i
  unfold StationView.line
  rw [inspect_pin P v i]
  have h : G.peer v i = G.portPeer v j := by simp [Diagram.peer, i]
  rw [h]
  cases j with
  | inl j =>
    cases he : G.src ⟨v, j⟩ with
    | inl a => simp [Diagram.portPeer, Transcript.wires, he, line]
    | inr e =>
      have h : G.src.symm (.inr e) = ⟨v, j⟩ := G.src.symm_apply_eq.mpr he.symm
      simp only [Diagram.portPeer, Transcript.wires, he, line, Sum.map_inr, Sum.elim_inr, Option.map_some,
        Bool.false_eq_true, ↓reduceIte, id_eq]
      unfold wireKey Diagram.source Diagram.srcOffset
      rw [h]
      rfl
  | inr j =>
    cases he : G.dst ⟨v, j⟩ with
    | inl a => simp [Diagram.portPeer, Transcript.wires, he, line]
    | inr e =>
      have h : G.dst.symm (.inr e) = ⟨v, j⟩ := G.dst.symm_apply_eq.mpr he.symm
      simp only [Diagram.portPeer, Transcript.wires, he, line, Sum.map_inr, Sum.elim_inr, Option.map_some,
        ↓reduceIte, id_eq]
      unfold wireKey Diagram.target
      rw [h]
      rfl

theorem inspect_line (v : P.diagram.V) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).line (P.nodeRank v) i =
      (P.diagram.wireAt v i).elim (fun _ => none) (fun e => some (P.wireKey e)) := by
  let a := Transcript.positions (.pair (P.diagram.table v).1 (P.diagram.table v).2.1)
  have h := P.at_port v (a.symm i)
  dsimp only at h
  rw [show Transcript.positions (.pair (P.diagram.table v).1 (P.diagram.table v).2.1) (a.symm i) = i from a.apply_symm_apply i] at h
  exact h

theorem has_slot (v : P.diagram.V) (e : P.diagram.E)
    (he : P.diagram.source e = v ∨ P.diagram.target e = v) :
    ∃ i, P.diagram.wireAt v i = .inr e := by
  have go (z : P.diagram.End) (h : P.diagram.station z = v) (hz : P.diagram.endWire z = .inr e) :
      ∃ i, P.diagram.wireAt v i = .inr e := by
    obtain ⟨⟨w, i⟩, hi⟩ := P.diagram.endAt.surjective z
    rw [← hi, P.diagram.station_endAt] at h
    change w = v at h
    subst w
    exact ⟨i, by rw [Diagram.wireAt_eq, hi, hz]⟩
  exact he.elim (fun h => go (.inl (.inr e)) h rfl) (fun h => go (.inr (.inr e)) h rfl)

def earlier (a b : Option Line) : Prop :=
  ∃ i j, a = some i ∧ b = some j ∧ i.1 = j.1 ∧ i.2 < j.2

def StationView.arity (v : StationView F) := wd v.table.1 + wd v.table.2.1

def StationView.ord (v : StationView F) (k i : ℕ) :=
  (univ.filter (fun j : Fin v.arity => earlier (v.line k j.val) (v.line k i))).card

theorem inspect_ord (H : P.LocalRanks) (hr : 0 < r) (v : P.diagram.V) (i : Fin (P.diagram.arity v))
    {e : P.diagram.E} (he : P.diagram.wireAt v i = .inr e) :
    (P.inspect v).ord (P.nodeRank v) i = ordinal P.diagram e := by
  let earlier' (j : Fin (P.diagram.arity v)) :=
    earlier ((P.inspect v).line (P.nodeRank v) j) ((P.inspect v).line (P.nodeRank v) i)
  let before (f : P.diagram.E) := (P.diagram.source f, P.diagram.target f) =
    (P.diagram.source e, P.diagram.target e) ∧ P.diagram.srcOffset f < P.diagram.srcOffset e
  have inside (t : Fin (P.diagram.arity v)) (f : P.diagram.E) (hf : P.diagram.wireAt v t = .inr f) :
      P.atHost (P.grid.cell v) (P.diagram.source f) ∧ P.atHost (P.grid.cell v) (P.diagram.target f) := by
    have h := P.endpoints_atHost hr (P.grid.cell v) (P.packets.bits f).1
      (by simpa [incidentPacket, grid, P.packets.left, P.packets.right] using
        (P.diagram.wireAt_incident v t hf).imp (congrArg P.grid.cell) (congrArg P.grid.cell))
    simpa only [grid, P.packets.left, P.packets.right] using h
  have iff' (j) : earlier' j ↔ ∃ f, P.diagram.wireAt v j = .inr f ∧ before f := by
    unfold earlier'
    rw [inspect_line, inspect_line, he]
    cases hf : P.diagram.wireAt v j with
    | inl _ => simp [earlier]
    | inr f =>
      have h₁ := inside _ _ he
      have h₂ := inside _ _ hf
      have hk : (P.wireKey f).1 = (P.wireKey e).1 ↔
          (P.diagram.source f, P.diagram.target f) = (P.diagram.source e, P.diagram.target e) := by
        constructor
        · intro h
          exact Prod.ext (H.node h₂.1 h₁.1 (congrArg Prod.fst h)) (H.node h₂.2 h₁.2 (congrArg Prod.snd h))
        · exact fun h => congrArg (Prod.map P.nodeRank P.nodeRank) h
      simp [earlier, before, hk]
      intro _ _; rfl
  change (univ.filter earlier').card = (univ.filter before).card
  let f (j) (h : j ∈ univ.filter earlier') := ((iff' j).mp (mem_filter.mp h).2).choose
  have spec j h : P.diagram.wireAt v j = .inr (f j h) ∧ before (f j h) :=
    ((iff' j).mp (mem_filter.mp h).2).choose_spec
  refine card_bij f (fun j h => mem_filter.mpr ⟨mem_univ _, (spec j h).2⟩) ?_ ?_
  · intro a ha b hb h
    apply P.diagram.wireAt_inj P.loopless
    rw [(spec a ha).1, (spec b hb).1, h]
  · intro z hz
    have h := (mem_filter.mp hz).2
    obtain ⟨j, hj⟩ := P.has_slot v z (by
      obtain ⟨a, b⟩ := Prod.mk.inj h.1
      rw [a, b]; exact P.diagram.wireAt_incident _ _ he)
    have hm : j ∈ univ.filter earlier' := mem_filter.mpr ⟨mem_univ _, (iff' j).mpr ⟨z, hj, h⟩⟩
    exact ⟨j, hm, Sum.inr.inj ((spec j hm).1.symm.trans hj)⟩

end Unification.OmegaNetworks.Rounds.Input
end

/-! # An explicit initial record of a planted surface -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Surface Surface.Local Routing.Private
open scoped Classical
variable {F K B A : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m n : ℕ} {W ε : ℝ} (P : Input F x y h D T (d * b) g W) (p : P.Kits K m n ε)

def reference (name : P.diagram.V → A) :
    Reference P.Occupied P.grid.Seam A P.Occupied P.grid.Seam P.diagram.V (P.Parameters p) :=
  ⟨.refl _, .refl _, name, P.key p, P.external p, fun _ => rfl⟩

variable (ha : ∀ v, (P.grid.uses v).card ≤ n)

def stationLabel (j : P.diagram.V) : Stage.Label F (d * b) d :=
  fun x y _ a _ => pathLabel (P.grid.uses j).card (P.diagram.table j) (P.path ha j) x y a

private theorem stationLabel_spec (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    Stage.Describes (P.key p) (P.external p) [] (Template.originalAt p P.tag c i)
      (P.stationLabel ha (P.grid.label c i)) [] := by
  let j := P.grid.label c i
  constructor
  · change ∅ = (P.tag (n := n) c (.inl j)).reads
    by_cases hm : P.mobile j <;> simp [tag, hm]
  · intro x a _
    change (P.grid.template K P.weight c).stationWeight x.1 i a =
      pathLabel (P.grid.uses j).card (P.diagram.table j) (P.path ha j)
        (P.external p (P.tag (n := n) c (.inl j)).name x).1
        (P.external p (P.tag (n := n) c (.inl j)).name x).2 a.val
    rw [external_original]
    exact P.pathLabel_eq ha K c i _ _

variable (name : P.diagram.V → A) (code : P.Occupied → B) (s : P.Occupied → Shape n b d)

def initialCopy (c : P.Occupied) (i : Fin (P.grid.stations c).card) : Entry F (d * b) d B A :=
  let j := P.grid.label c i
  let u := Template.originalAt p P.tag c i
  ⟨u.pos, u.a, 0, u.label.role, u.label.name.map name, [], P.stationLabel ha j⟩

def initialAux (c : P.Occupied) (i : Option (Fin n)) : Entry F (d * b) d B A :=
  match i with
  | none => ⟨(p c).pos (.inr none), 0, 0, .collector, none, [code c], auxLabel (p c).program (s c) none⟩
  | some j => ⟨(p c).pos (.inr (some j)), ((s c).1 j).val, ((s c).2 j).val, .residue, none, [code c],
      auxLabel (p c).program (s c) (some j)⟩

def originRecord : Record F (d * b) d P.Occupied P.grid.Seam B A where
  rows c := P.initialAux p code s c none ::
    (List.ofFn (fun i => P.initialAux p code s c (some i)) ++ List.ofFn (P.initialCopy p ha name c))
  ports := (P.plant p s).ports
  level := (P.plant p s).scene.level
  footprint c := {code c}

private theorem rel_ofFn {α β : Type} {R : α → β → Prop} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  simp only [List.forall₂_iff_get, List.length_ofFn, List.get_ofFn, true_and]
  exact fun i _ _ => h ⟨i, by assumption⟩

theorem matches_origin (β : P.Occupied ⊕ ℕ → B) (hb : ∀ c, β (.inl c) = code c) :
    Matches (P.reference p name).world β (P.plant p s) (P.originRecord p ha name code s) := by
  let R := (P.reference p name).world
  let G := P.originRecord p ha name code s
  refine ⟨fun v => ?_, fun v => ?_, fun _ => rfl, fun v => ?_, fun v j hj => ?_⟩
  · change List.Forall₂ (Represents R β []) ((P.plant p s).scene.cell v).stations (G.rows v)
    rw [plant_stations]
    refine .cons ?_ (List.rel_append (rel_ofFn fun i => ?_) (rel_ofFn fun i => ?_))
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j hj => by
          change j ∈ {Sum.inl v} at hj; rw [mem_singleton.mp hj]; trivial,
        [.inl v], by simp [hb, initialAux], P.collector_label p s v⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j hj => by
          change j ∈ {Sum.inl v} at hj; rw [mem_singleton.mp hj]; trivial,
        [.inl v], by simp [hb, initialAux], P.auxiliary_label p s v i⟩
    · have e := P.stationLabel_spec p ha v i
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, [], rfl, e⟩
      · change (P.tag (n := n) v (.inl (P.grid.label v i))).role ≠ .collector →
          (P.tag (n := n) v (.inl (P.grid.label v i))).name = none
        by_cases h : P.mobile (P.grid.label v i) <;> simp [tag, h]
      · intro j hj
        rw [← e.1] at hj
        simp at hj
  · change (P.plant p s).ports v = ((P.plant p s).ports v).map id
    rw [List.map_id]
  · change ({.inl v} : Finset _).image β = {code v}
    rw [image_singleton, hb]
  · change j ∈ {Sum.inl v} at hj
    rw [mem_singleton.mp hj]; trivial

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Recovering packet names and station labels from a local port sequence -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g n : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

def StationView.address (s : StationView F) (r k i : ℕ) : Option (ℕ × ℕ) :=
  (s.line k i).map fun p => (rankEdge (p.1, s.ord k i / r), s.ord k i % r)

def StationView.packets (s : StationView F) (r k : ℕ) : Finset ℕ :=
  ((List.finRange s.arity).filterMap fun i => (s.address r k i.val).map Prod.fst).toFinset

def StationView.step (s : StationView F) (r k n i : ℕ) : PathStep n r :=
  ((s.pin i).1, (s.address r k i).bind fun p =>
    let j := ((s.packets r k).sort (· ≤ ·)).idxOf p.1
    if h : j < n ∧ p.2 < r then some (⟨j, h.1⟩, ⟨p.2, h.2⟩) else none)

variable (H : P.LocalRanks) (hr : 0 < r) (v : P.diagram.V)
include H hr

theorem inspect_address (i : Fin (P.diagram.arity v)) :
    (P.inspect v).address r (P.nodeRank v) i =
      (P.diagram.wireAt v i).elim (fun _ => none)
        (fun e => some (P.packetRank (P.packets.bits e).1, (P.packets.bits e).2.val)) := by
  unfold StationView.address
  rw [inspect_line]
  cases he : P.diagram.wireAt v i with
  | inl _ => rfl
  | inr e =>
    simp only [Sum.elim_inr, Option.map_some, P.inspect_ord H hr _ _ he,
      P.packets_numbered.1, P.packetRank_eq hr H.supplied, rankEdge, wireKey]

theorem inspect_packets :
    (P.inspect v).packets r (P.nodeRank v) = (P.grid.uses v).image P.packetRank := by
  ext k
  simp only [StationView.packets, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and, mem_image]
  constructor
  · rintro ⟨i, hi⟩
    change Fin (P.diagram.arity v) at i
    rw [P.inspect_address H hr v i] at hi
    cases he : P.diagram.wireAt v i with
    | inl x => simp [he] at hi
    | inr e =>
      exact ⟨_, P.packet_mem v i he, by simpa [he] using hi⟩
  · rintro ⟨p, hp, rfl⟩
    let e := P.packets.bits.symm (p, ⟨0, hr⟩)
    have he : (P.packets.bits e).1 = p := congrArg Prod.fst (P.packets.bits.apply_symm_apply _)
    obtain ⟨i, hi⟩ := P.has_slot v e (by
      rw [← P.packets.left, ← P.packets.right, he]
      exact (mem_filter.mp hp).2)
    exact ⟨i, by rw [P.inspect_address H hr, hi, Sum.elim_inr, Option.map_some, he]⟩

theorem LocalRanks.uses : Set.InjOn P.packetRank (P.grid.uses v) := by
  apply (H.packet hr (P.grid.cell v)).mono
  intro i hi
  exact ((mem_filter.mp hi).2).imp (congrArg P.grid.cell) (congrArg P.grid.cell)

theorem inspect_step (ha : ∀ v, (P.grid.uses v).card ≤ n) (i : Fin (P.diagram.arity v)) :
    (P.inspect v).step r (P.nodeRank v) n i = P.path ha v i := by
  unfold StationView.step
  simp only [inspect_pin, inspect_address P H hr, inspect_packets P H hr]
  cases he : P.diagram.wireAt v i with
  | inl _ => rw [P.path_exterior _ _ _ he]; rfl
  | inr e =>
    rw [P.path_internal _ _ _ he]
    have key := Grid.number_idxOf (H.uses P hr v) ⟨_, P.packet_mem v i he⟩
    have bound := ((Grid.number P.packetRank (P.grid.uses v)).symm ⟨_, P.packet_mem v i he⟩).isLt
    simp only [Sum.elim_inr, Option.bind_some, ← key, dite_eq_left (And.intro (bound.trans_le (ha v))
      (P.packets.bits e).2.isLt)]
    rfl

omit H hr
variable [Field F]

def StationView.label (s : StationView F) (r t n k : ℕ) : Surface.Stage.Label F r t :=
  fun x y _ a _ => pathLabel (s.packets r k).card s.table (fun i => s.step r k n i.val) x y a

theorem inspect_label {b d : ℕ} (P : Input F x y h D T (d * b) g W)
    (H : P.LocalRanks) (hr : 0 < d * b) (ha : ∀ v, (P.grid.uses v).card ≤ n) (v : P.diagram.V) :
    (P.inspect v).label (d * b) d n (P.nodeRank v) = P.stationLabel ha v := by
  have step : (fun i : Fin (P.diagram.arity v) => (P.inspect v).step (d * b) (P.nodeRank v) n i.val) =
      P.path ha v := funext (P.inspect_step H hr _ ha)
  unfold StationView.label
  rw [P.inspect_packets H hr, card_image_iff.mpr (H.uses P hr v)]
  change (fun x y _ a _ => pathLabel _ (P.diagram.table v)
    (fun i : Fin (P.diagram.arity v) => (P.inspect v).step (d * b) (P.nodeRank v) n i.val) x y a) = _
  rw [step]
  rfl

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Recovering every seam and its ordered packets from a cell's stations -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

structure Seed (F : Type) where
  color : ℕ
  rows : List (ℕ × StationView F)

def Seed.use (s : Seed F) (r : ℕ) (v : ℕ × StationView F) :=
  v.2.packets r (Nat.pair s.color v.1)

def Seed.pool (s : Seed F) (r : ℕ) := s.rows.toFinset.biUnion (s.use r)

def homes (e : ℕ) := (e.unpair.1.unpair.1, e.unpair.2.unpair.1.unpair.1)

def seamKey (e : ℕ) := Nat.pair (homes e).1 (homes e).2

def Seed.seams (s : Seed F) (r : ℕ) :=
  ((s.pool r).filter fun e => (homes e).1 ≠ (homes e).2).image seamKey

def Seed.carry (s : Seed F) (r i : ℕ) := (s.pool r).filter fun e => seamKey e = i

variable (P : Input F x y h D T r g W)

def entry (v : P.diagram.V) := (P.stationRank v, P.inspect v)

def seed (c : P.Occupied) : Seed F :=
  ⟨P.hostRank c.val.1, List.ofFn fun i => P.entry (P.grid.label c i)⟩

theorem seed_rows (c : P.Occupied) : (P.seed c).rows.toFinset = (P.grid.stations c).image P.entry := by
  ext v
  simp only [seed, List.mem_toFinset, List.mem_ofFn, mem_image]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, (Grid.number _ _ i).property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(Grid.number P.grid.stationRank _).symm ⟨i, hi⟩, by simp [Grid.label]⟩

private theorem carried (e : P.Edges) (j : P.grid.Seam) : e ∈ P.grid.carries j ↔
    P.grid.cell (P.grid.src e) = j.val.1 ∧ P.grid.cell (P.grid.dst e) = j.val.2 := by
  simp [Grid.carries]

private theorem belongs (e : P.grid.Seam) (c : P.Occupied) :
    e ∈ P.grid.ports c ↔ e.val.1 = c ∨ e.val.2 = c := by simp [Grid.ports]

variable (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied)
include H hr

theorem seed_use (v : P.diagram.V) (hv : P.grid.cell v = c) :
    (P.seed c).use r (P.entry v) = (P.grid.uses v).image P.packetRank := by
  subst c
  exact P.inspect_packets H hr v

theorem seed_pool (e : ℕ) :
    e ∈ (P.seed c).pool r ↔ ∃ i, P.incidentPacket c i ∧ P.packetRank i = e := by
  simp only [Seed.pool, seed_rows, mem_biUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, he⟩
    have eq : P.grid.cell v = c := by simpa [Grid.stations] using hv
    rw [P.seed_use H hr c v eq] at he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    refine ⟨i, ?_, rfl⟩
    rcases (mem_filter.mp hi).2 with ht|ht
    · exact .inl ((congrArg P.grid.cell ht).trans eq)
    · exact .inr ((congrArg P.grid.cell ht).trans eq)
  · rintro ⟨i, hi, rfl⟩
    have go (v : P.diagram.V) (hv : P.grid.cell v = c) (ht : i ∈ P.grid.uses v) :
        ∃ z, (∃ j ∈ P.grid.stations c, P.entry j = z) ∧ P.packetRank i ∈ (P.seed c).use r z := by
      refine ⟨P.entry v, ⟨v, by simp [Grid.stations, hv], rfl⟩, ?_⟩
      rw [P.seed_use H hr _ _ hv]; exact mem_image_of_mem _ ht
    exact hi.elim (fun h => go _ h (by simp [Grid.uses])) (fun h => go _ h (by simp [Grid.uses]))

theorem packet_homes (e : P.Edges) : homes (P.packetRank e) =
    (P.grid.cellRank (P.grid.cell (P.grid.src e)), P.grid.cellRank (P.grid.cell (P.grid.dst e))) := by
  simp [homes, packetRank, nodeRank, H.supplied, hr, grid]

private theorem seam_nodes {i j : P.Edges} (hi : P.incidentPacket c i) (hj : P.incidentPacket c j)
    (e : seamKey (P.packetRank i) = seamKey (P.packetRank j)) :
    P.grid.cell (P.grid.src i) = P.grid.cell (P.grid.src j) ∧ P.grid.cell (P.grid.dst i) = P.grid.cell (P.grid.dst j) := by
  simp only [seamKey, P.packet_homes H hr, Nat.pair_eq_pair] at e
  obtain ⟨a, b⟩ := P.endpoints_atHost hr c i hi
  obtain ⟨a', b'⟩ := P.endpoints_atHost hr c j hj
  exact ⟨Subtype.ext (Prod.ext (H.hosts _ a.2 a'.2 e.1) (a.1.trans a'.1.symm)),
    Subtype.ext (Prod.ext (H.hosts _ b.2 b'.2 e.2) (b.1.trans b'.1.symm))⟩

theorem packet_seam {i : P.Edges} {e : P.grid.Seam} (hi : i ∈ P.grid.carries e) :
    seamKey (P.packetRank i) = P.grid.seamRank e := by
  obtain ⟨h₁, h₂⟩ := ((P.carried _ _).mp hi)
  simp only [seamKey, P.packet_homes H hr, h₁, h₂, Grid.seamRank]

theorem seed_seams : (P.seed c).seams r = (P.grid.ports c).image P.grid.seamRank := by
  ext i
  simp only [Seed.seams, mem_image, mem_filter, seed_pool P H hr c]
  constructor
  · rintro ⟨_, ⟨⟨e, he, rfl⟩, ne⟩, rfl⟩
    rw [P.packet_homes H hr] at ne
    let v := P.grid.cell (P.grid.src e)
    let w := P.grid.cell (P.grid.dst e)
    let j : P.grid.Seam := ⟨(v, w), fun eq => ne (congrArg P.grid.cellRank eq), e, rfl, rfl⟩
    exact ⟨j, (P.belongs _ _).mpr he, (P.packet_seam H hr ((P.carried _ _).mpr ⟨rfl, rfl⟩)).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hj, hj'⟩ := e.property.2
    have use : P.incidentPacket c j := by
      unfold incidentPacket; rw [hj, hj']; exact (P.belongs _ _).mp he
    refine ⟨_, ⟨⟨j, use, rfl⟩, ?_⟩, P.packet_seam H hr ((P.carried _ _).mpr ⟨hj, hj'⟩)⟩
    obtain ⟨a, b⟩ := P.endpoints_atHost hr c j use
    rw [P.packet_homes H hr]
    intro eq
    apply e.property.1
    rw [← hj, ← hj']
    exact Subtype.ext (Prod.ext (H.hosts _ a.2 b.2 eq) (a.1.trans b.1.symm))

theorem seed_carry (e : P.grid.Seam) (he : e ∈ P.grid.ports c) :
    (P.seed c).carry r (P.grid.seamRank e) = (P.grid.carries e).image P.packetRank := by
  have hit (i : P.Edges) (hi : i ∈ P.grid.carries e) : P.incidentPacket c i := by
    unfold incidentPacket
    rw [((P.carried _ _).mp hi).1, ((P.carried _ _).mp hi).2]
    exact (P.belongs _ _).mp he
  ext x
  simp only [Seed.carry, mem_filter, seed_pool P H hr c, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    obtain ⟨j, hj, hj'⟩ := e.property.2
    have hm : j ∈ P.grid.carries e := (P.carried _ _).mpr ⟨hj, hj'⟩
    obtain ⟨a, b⟩ := P.seam_nodes H hr c hi (hit j hm) (h.trans (P.packet_seam H hr hm).symm)
    exact ⟨i, (P.carried _ _).mpr ⟨a.trans hj, b.trans hj'⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hit i hi, rfl⟩, P.packet_seam H hr hi⟩

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Canonical station order from an unordered set of local records -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Sphere Finset
open scoped Classical
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

def arrange (color : ℕ) (rows : Finset (ℕ × StationView F)) : Seed F :=
  ⟨color, List.ofFn fun i => (Grid.number Prod.fst rows i).val⟩

theorem seed_arrange (P : Input F x y h D T r g W) (H : P.LocalRanks) (c : P.Occupied) :
    P.seed c = arrange (P.hostRank c.val.1) ((P.grid.stations c).image P.entry) := by
  let A := (P.grid.stations c).image P.entry
  let f := Grid.number Prod.fst A
  have inj : Set.InjOn Prod.fst (↑A : Set (ℕ × StationView F)) := by
    intro x hx y hy e
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact congrArg P.entry (H.station c hi hj e)
  have h₁ : (P.seed c).rows.Pairwise (fun x y => x.1 < y.1) := by
    apply List.pairwise_ofFn.mpr
    exact fun _ _ h => (Grid.number_lt (H.station c) _ _).mpr h
  have h₂ : (List.ofFn fun i => (f i).val).Pairwise (fun x y => x.1 < y.1) :=
    List.pairwise_ofFn.mpr fun _ _ h => (Grid.number_lt inj _ _).mpr h
  have eqn : (P.seed c).rows = List.ofFn (fun i => (f i).val) := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (h.asymm k).elim) h₁ h₂
    apply (List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).mpr
    intro x
    rw [← List.mem_toFinset, seed_rows, List.mem_ofFn]
    exact ⟨fun h => ⟨f.symm ⟨x, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (f i).property⟩
  exact congrArg (Seed.mk _) eqn

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Deterministic recovery of the one-species wiring pattern -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input
open Finset Sphere SphereScale
open scoped Classical
variable {F K : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

def Seed.ordered (s : Seed F) (r : ℕ) := (s.seams r).sort (· ≤ ·)

def Seed.lists (s : Seed F) (r : ℕ) :=
  s.rows.map (s.use r) ++ (s.ordered r).map (s.carry r)

def Seed.names (s : Seed F) (r i : ℕ) := ((s.lists r).getD i ∅).sort (· ≤ ·)

def Seed.agree (s : Seed F) (r : ℕ) {k : ℕ} (w : Fin k → ℕ) (f : Plant.Bits w) : Prop :=
  ∀ i j (u : Fin (w i)) (v : Fin (w j)),
    (s.names r i).getD u 0 = (s.names r j).getD v 0 → f i u = f j v

variable (P : Input F x y h D T r g W) (H : P.LocalRanks) (hr : 0 < r) (c : P.Occupied)
include H hr

theorem ordered_seams : (P.seed c).ordered r = List.ofFn (fun i => P.grid.seamRank (P.grid.seam c i)) := by
  rw [Seed.ordered, P.seed_seams H hr c, ← Grid.number_keys (H.seam hr c)]
  rfl

private theorem seed_lists : (P.seed c).lists r = List.ofFn (fun i => (P.grid.mark c i).image P.packetRank) := by
  unfold Seed.lists
  rw [P.ordered_seams H hr c]
  simp only [seed, List.map_ofFn, ← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Grid.mark_label]
    exact P.seed_use H hr c _ (P.grid.label_cell c i)
  | right i =>
    rw [Fin.append_right, Grid.mark_seam]
    exact P.seed_carry H hr c _ (Grid.number _ _ i).property

theorem seed_names (i : P.grid.Index c) :
    (P.seed c).names r i = List.ofFn (fun j => P.packetRank (Grid.number P.packetRank (P.grid.mark c i) j).val) := by
  rw [Seed.names, P.seed_lists H hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt,
    Option.getD_some]
  exact (Grid.number_keys (H.mark hr c i)).symm

theorem seed_width (i : P.grid.Index c) :
    ((P.seed c).names r i).length = P.grid.width c i := by
  rw [P.seed_names H hr, List.length_ofFn]; rfl

theorem seed_agree (f : Plant.Bits (P.grid.width c)) :
    P.grid.Agree c f ↔ (P.seed c).agree r (P.grid.width c) f := by
  let n (i : P.grid.Index c) := Grid.number P.grid.packetRank (P.grid.mark c i)
  have key (i : P.grid.Index c) (u : Fin (P.grid.width c i)) :
      ((P.seed c).names r i).getD u 0 = P.grid.packetRank (n i u).val := by
    have he : u.val < (P.grid.mark c i).card := u.isLt
    rw [P.seed_names H hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left he, Option.getD_some]
    rfl
  have read (i : P.grid.Index c) (u : Fin (P.grid.width c i)) :
      Grid.read P.grid.packetRank (P.grid.mark c i) (f i) (n i u).val = f i u := by
    unfold Grid.read
    erw [dite_eq_left (n i u).property]
    exact congrArg (f i) ((n i).symm_apply_apply u)
  constructor
  · intro h i j u v e
    rw [key, key] at e
    have eq : (n i u).val = (n j v).val := H.packet hr c
      (P.grid.touches c i (n i u).property) (P.grid.touches c j (n j v).property) e
    rw [← read i u, ← read j v, ← eq]
    exact h _ _ _ (n i u).property (eq.symm ▸ (n j v).property)
  · intro h i j e he hf
    simp only [Grid.read, dite_eq_left he, dite_eq_left hf]
    apply h
    erw [key, key]
    simp [n]

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Choosing a planting program from local data -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Finset Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g ℓ n m : ℕ} {W : ℝ}

structure Seed.Identifies (s : Seed F) (r : ℕ) (p : Pattern K D g n) : Prop where
  stations : p.1.val = s.rows.length
  ports : p.2.1.val = (s.ordered r).length
  width : ∀ i, (p.2.2.1.val i).val = (s.names r i.val).length
  rule : ∀ x, p.2.2.2 x = if s.agree r _ x then 1 else 0

omit [Field F] [Algebra K F] in
theorem Seed.Identifies.unique {s : Seed F} {r : ℕ} {p q : Pattern K D g n}
    (a : s.Identifies r p) (c : s.Identifies r q) : p = q := by
  obtain ⟨i, j, u, f⟩ := p
  obtain ⟨k, l, v, h⟩ := q
  have e : i = k := Fin.ext (a.stations.trans c.stations.symm)
  subst k
  have e : j = l := Fin.ext (a.ports.trans c.ports.symm)
  subst l
  have e : u = v := Subtype.ext (funext fun i => Fin.ext ((a.width i).trans (c.width i).symm))
  subst v
  have e : f = h := funext fun x => (a.rule x).trans (c.rule x).symm
  rw [e]

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d)

def planAt (K : Type) [Field K] (c : P.Occupied) : Pattern K D g (probes ℓ D) :=
  pattern (P.grid.template K P.weight c) (P.probe_width sc c)
    (P.stations_bound c) (P.ports_bound sc.Rpos c)

omit [Field F] [Algebra K F] in
theorem seed_identifies (hc : P.LocalRanks) (c : P.Occupied) :
    (P.seed c).Identifies (d * b) (P.planAt sc K c) := by
  refine ⟨?_, ?_, fun i => (P.seed_width hc sc.Rpos c i).symm, ?_⟩
  · exact List.length_ofFn.symm
  · rw [P.ordered_seams hc sc.Rpos, List.length_ofFn]; rfl
  · intro f
    change (if P.grid.Agree c f then (1 : K) else 0) = _
    simp only [P.seed_agree hc sc.Rpos c f]
    rfl

end Unification.OmegaNetworks.Rounds.Input
end
