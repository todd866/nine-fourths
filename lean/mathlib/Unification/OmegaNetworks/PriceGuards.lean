-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PricePrefixes

open Unification.OmegaNetworks.Compression.Rounds


/-!
# Accounting for old histories

There is at most one old station at an occurrence. Each next
contraction receives a disjoint set of the old labels, even if
many of its local pointers refer to the same label.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet
open Finset
open scoped Classical

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u) {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix)
  (col : Bool) (w : Site G.V h)

theorem receipts_live (a : G.Atom g m) (h : a ∈ G.receipts g m col w) : G.live g m a :=
  (mem_filter.mp h).2.1

def previous (cost : G.V × Cell h → ℝ) : G.Atom g m → ℝ :=
  Sum.elim (cost ∘ G.units.place) (fun _ => 0)

theorem carried_size (one : Function.Injective G.units.place)
    (cost : G.V × Cell h → ℝ) (hc : ∀ t, 0 ≤ cost t)
    (sizes : ↥(G.receipts g m col w) → ℕ)
    (hsizes : ∀ i : ↥(G.receipts g m col w), (sizes i : ℝ) ≤ G.previous g m cost i) :
    (∑ i, sizes i : ℕ) ≤ push (fun t => g.route m col t.1 t.2) cost w := by
  let f (t : G.V × Cell h) := if g.route m col t.1 t.2 = w then cost t else 0
  have hf (t) : 0 ≤ f t := by unfold f; split <;> first | exact hc t | exact le_rfl
  have he (i : ↥(G.receipts g m col w)) : G.previous g m cost i = G.previous g m f i := by
    obtain ⟨a, h⟩ := i
    have hw := (mem_filter.mp h).2.2
    cases a with
    | inl v =>
      change cost _ = if _ then cost _ else 0
      exact (ite_eq_left hw).symm
    | inr q => rfl
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i : ↥(G.receipts g m col w), G.previous g m f i :=
      sum_le_sum fun i _ => (hsizes i).trans_eq (he i)
    _ ≤ ∑ i, G.previous g m f i := by
      rw [sum_coe_sort]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      rintro (v|j) _ _
      · exact hf _
      · exact le_rfl
    _ = ∑ i, f (G.units.place i) := by
      rw [Fintype.sum_sum_type]
      simp only [previous, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, sum_const_zero, add_zero]
    _ ≤ _ := by
      let e : G.diagram.V ↪ G.V × Cell h := ⟨_, one⟩
      have hh : push (fun t => g.route m col t.1 t.2) cost w = ∑ t, f t := by
        apply sum_congr rfl
        intro i _
        unfold f; congr
      rw [hh]
      change (∑ i, f (e i)) ≤ ∑ t, f t
      rw [← sum_map univ e]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

end Unification.OmegaNetworks.Compression.Packing.HostNet
end

/-!
# One selector per selected thin row

At an active seat the word is a zero-based index into the fixed
gadget menu. Every unused seat must contain zero, so padding
introduces no extra multiplicity in the sum over selectors.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing Transcript Finset
open scoped Classical

namespace Branches

abbrev Slot (m a n : ℕ) := (B m × B a) × B n

abbrev format (m a n b : ℕ) := Fmt.pi (fun _ : Slot m a n => Format.addr b)

variable {I J A : Type} [Fintype A] {b : ℕ}
    (row : I ↪ J) (hb : Fintype.card A ≤ 2 ^ b)

def selector : Transcript.Selector (I → A) (J → B b) where
  write f := Function.extend row (fun i => Fin.castLE hb (Fintype.equivFin A (f i))) (fun _ => 0)
  read x :=
    if h : (∀ i, (x (row i)).val < Fintype.card A) ∧ (∀ j ∉ Set.range row, x j = 0) then
      some (fun i => (Fintype.equivFin A).symm ⟨(x (row i)).val, h.1 i⟩) else none
  valid x f := by
    constructor
    · split
      · rename_i h
        intro he
        cases Option.some.inj he
        funext j
        by_cases hj : j ∈ Set.range row
        · obtain ⟨i, rfl⟩ := hj
          rw [row.injective.extend_apply, Equiv.apply_symm_apply]
          rfl
        · rw [Function.extend_apply' _ _ _ hj, h.2 j hj]
      · simp
    · rintro rfl
      split
      · congr 1
        funext i
        apply (Fintype.equivFin A).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [row.injective.extend_apply, Fin.val_castLE]
      · rename_i h
        exfalso
        apply h
        exact ⟨fun i => by rw [row.injective.extend_apply]; exact (Fintype.equivFin A (f i)).isLt,
          fun j hj => Function.extend_apply' _ _ _ hj⟩

theorem write_at (f : I → A) (i : I) :
    (selector row hb).write f (row i) = Fin.castLE hb (Fintype.equivFin A (f i)) :=
  by simp only [selector, row.injective.extend_apply]

theorem write_pad (f : I → A) (j : J) (hj : j ∉ Set.range row) :
    (selector row hb).write f j = 0 := by simp only [selector, Function.extend_apply' _ _ _ hj]

def valid (N : ℕ) (mark : Bool) (x : B b) : Prop :=
  if mark then x.val < N else x = 0

theorem valid_iff (mask : J → Bool) (hm : ∀ j, mask j = true ↔ j ∈ Set.range row)
    (x : J → B b) :
    ((selector row hb).read x).isSome ↔ ∀ j, valid (Fintype.card A) (mask j) (x j) := by
  unfold selector
  dsimp only
  split
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    intro j
    unfold valid
    split_ifs with hj
    · obtain ⟨i, rfl⟩ := (hm j).mp hj
      exact h.1 i
    · exact h.2 j (mt (hm j).mpr hj)
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hx
    apply h
    constructor
    · intro i
      simpa only [valid, ite_eq_left ((hm _).mpr ⟨i, rfl⟩)] using hx (row i)
    · intro j hj
      simpa only [valid, ite_eq_right (mt (hm j).mp hj)] using hx j

def test (F : Type) [Field F] (N : ℕ) (mark : Bool) (x : B b) : F :=
  if valid N mark x then 1 else 0

theorem guard [Fintype J] (F : Type) [Field F] (mask : J → Bool)
    (hm : ∀ j, mask j = true ↔ j ∈ Set.range row) (x : J → B b) :
    (∏ j, test F (Fintype.card A) (mask j) (x j)) = ((selector row hb).read x).elim 0 (fun _ => 1) := by
  have hv := valid_iff row hb mask hm x
  cases hr : (selector row hb).read x with
  | some f =>
    have ht := hv.mp (by simp [hr])
    simp [test, ht]
  | none =>
    have ht := mt hv.mpr (show ¬((selector row hb).read x).isSome by simp [hr])
    push Not at ht
    obtain ⟨j, hj⟩ := ht
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

variable {F : Type} [Field F] (P : Gadget F)

abbrev Tag := Fin P.copies × ↥P.shapes

def read (x : B b) : ChoiceTag P :=
  if h : x.val < Fintype.card (Tag P) then some ((Fintype.equivFin (Tag P)).symm ⟨x.val, h⟩) else none

theorem read_write (hb : Fintype.card (Tag P) ≤ 2 ^ b) (f : I → Tag P) (i : I) :
    read P ((selector row hb).write f (row i)) = some (f i) := by
  rw [write_at]
  unfold read
  simp only [Fin.val_castLE, Fin.is_lt, dite_eq_left, Fin.eta, Equiv.symm_apply_apply]

end Branches

namespace Scheme.Posting
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m)

def placeGroup : G.V × Cell a ↪ B S.m × B a := p.host.prodMap (cellIndex a).toEmbedding

def seats : m.items ↪ Branches.Slot S.m a (h - a + S.e) :=
  (p.chart hu a ha g m ctl).marked.trans ((p.placeGroup a).prodMap (.refl _))

theorem seats_iff (mask : Branches.Slot S.m a (h - a + S.e) → Bool)
    (live : ∀ v j, mask (p.placeGroup a v, j) = (Match.rows (p.records a ha g m.color v)).control.1 j)
    (pad : ∀ v ∉ Set.range (p.placeGroup a), ∀ j, mask (v, j) = false)
    (j : Branches.Slot S.m a (h - a + S.e)) :
    mask j = true ↔ j ∈ Set.range (p.seats hu a ha g m ctl) := by
  let c := p.chart hu a ha g m ctl
  rcases j with ⟨v, j⟩
  constructor
  · intro hm
    have hv : v ∈ Set.range (p.placeGroup a) := by
      by_contra hn
      rw [pad v hn j] at hm
      cases hm
    obtain ⟨w, rfl⟩ := hv
    rw [live] at hm
    obtain ⟨i, hi⟩ := (c.marks (w, j)).mp hm
    exact ⟨i, congrArg (fun t => (p.placeGroup a t.1, t.2)) hi⟩
  · rintro ⟨i, hi⟩
    rw [← hi]
    change mask (p.placeGroup a (c.marked i).1, (c.marked i).2) = true
    rw [live]
    exact (c.marks _).mpr ⟨i, rfl⟩

variable (P : Gadget F) {b : ℕ} (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

def branches : Transcript.Selector (g.Choice m P) (Branches.format S.m a (h - a + S.e) b).obj :=
  Branches.selector (p.seats hu a ha g m ctl) hb

theorem read_branch (i : g.Choice m P) (j : m.items) :
    Branches.read P ((p.branches hu a ha g m ctl P hb).write i (p.seats hu a ha g m ctl j)) =
      some (i j) :=
  Branches.read_write _ P hb i j

theorem guard_branch (mask : Branches.Slot S.m a (h - a + S.e) → Bool)
    (hm : ∀ j, mask j = true ↔ j ∈ Set.range (p.seats hu a ha g m ctl))
    (word : (Branches.format S.m a (h - a + S.e) b).obj) :
    (∏ j, Branches.test F (Fintype.card (Branches.Tag P)) (mask j) (word j)) =
      ((p.branches hu a ha g m ctl P hb).read word).elim 0 (fun _ => 1) :=
  Branches.guard _ hb F mask hm word

end Scheme.Posting
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Ordering the incidences of an untouched-wire checker

Order by side and local stub number. No global host or edge identifier
occurs in this order. Both ends of a loop use its source's hidden key.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

abbrev Occurrence := u.H.V × Cell (h - a)
abbrev CheckRow (o : u.Occurrence) := History.Subround.CheckRow u.g u.m o

def checkName (o : u.Occurrence) : u.CheckRow o ↪ Lex (Bool × B S.e) where
  toFun j := toLex (j.val.2, u.q.stub j.val.1.val j.val.2)
  inj' := by
    rintro ⟨⟨e, s⟩, he⟩ ⟨⟨f, t⟩, hf⟩ h
    obtain ⟨rfl, hk⟩ := Prod.mk.inj (toLex.injective h)
    have hv := Prod.mk.inj (he.trans hf.symm)
    exact Subtype.ext (Prod.ext (Subtype.ext (u.q.separate _ _ _ hv.1 hv.2 hk)) rfl)

theorem check_size (o : u.Occurrence) : Fintype.card (u.CheckRow o) ≤ 2 ^ (S.e + 1) := by
  let f := (u.checkName o).trans ofLex.toEmbedding
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ'] using
    Fintype.card_le_of_injective f f.injective

def checkOrder (o : u.Occurrence) : Fin (Fintype.card (u.CheckRow o)) ≃ u.CheckRow o :=
  let s := univ.map (u.checkName o)
  let f : u.CheckRow o ≃ ↥s := Equiv.ofBijective
    (fun i => ⟨u.checkName o i, mem_map_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ h => (u.checkName o).injective (congrArg Subtype.val h), fun j => by
      obtain ⟨i, _, hi⟩ := mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩
  (s.orderIsoOfFin (by simp [s])).toEquiv.trans f.symm

theorem check_index (o : u.Occurrence) (i : u.CheckRow o) :
    ((u.checkOrder o).symm i).val =
      @List.idxOf _ instBEqOfDecidableEq (u.checkName o i) (univ.map (u.checkName o)).sort := by
  let s := univ.map (u.checkName o)
  have hc : s.card = Fintype.card (u.CheckRow o) := by simp [s]
  exact orderIsoOfFin_symm_apply s hc ⟨u.checkName o i, mem_map_of_mem _ (mem_univ i)⟩

def loop (e : u.H.E) : Bool :=
  decide (u.g.route u.m u.col (u.H.src e) (u.H.ix e) = u.g.route u.m u.col (u.H.dst e) (u.H.ix e))

def checkTips {o : u.Occurrence} (i : u.CheckRow o) := u.q.tip u.g u.m u.col i.val.1.val

def checkPtr {o : u.Occurrence} (i : u.CheckRow o) :=
  check (b := P.b) (u.checkTips i) (u.loop i.val.1.val) i.val.2

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Checker ordering and pointers are determined by the receiving window -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'}
  (same : u.Same v n) (hn : 4 ≤ n)
  {x : u.Occurrence} {y : v.Occurrence}
  (hx : u.g.route u.m u.col x.1 x.2 = u.v) (hy : v.g.route v.m v.col y.1 y.2 = v.v)
  (hs : u.q.stamp u.g u.m u.col x = v.q.stamp v.g v.m v.col y)

include same hn hx hy hs

private theorem check_match (i : u.CheckRow x) :
    ∃ j : v.CheckRow y, u.checkName x i = v.checkName y j ∧
      i.val.2 = j.val.2 ∧ u.checkTips i = v.checkTips j ∧
      u.loop i.val.1.val = v.loop j.val.1.val := by
  obtain ⟨⟨e, b⟩, hi⟩ := i
  let r := u.c.row e.val
  let w := same.agree.restrict hn
  have he : u.g.route u.m u.col (Scheme.side u.H e.val b) (u.H.ix e.val) = u.v :=
    (congrArg (fun t : u.Occurrence => u.g.route u.m u.col t.1 t.2) hi).trans hx
  have win : r.1 ∈ u.env.issuers := by
    have h := u.q.window_end u.g u.m u.col e.val b
    have ht : (u.g.route u.m u.col (Scheme.side u.H e.val b) (u.H.ix e.val)).1 = u.v.1 :=
      congrArg Prod.fst he
    exact (congrArg (fun v => u.H.src e.val ∈ u.q.neighborhood v) ht).mp h
  obtain ⟨p, _, rel⟩ := Window.Related.issuers (β := v.env) win
  have unt : Match.untouched v.env.data (p, r.2) = true :=
    (w.untouched rel r.2).symm.trans ((u.c.untouched_iff r).mpr ⟨e, rfl⟩)
  obtain ⟨f, hf⟩ := (v.c.untouched_iff (p, r.2)).mp unt
  have tip (s : Bool) : u.q.tip u.g u.m u.col e.val s = v.q.tip v.g v.m v.col f.val s := by
    have h := w.tip rel (by decide) u.col r.2 s
    have h' : u.env.tip u.col r.1 r.2 s = v.env.tip v.col (v.c.row f.val).1 (v.c.row f.val).2 s := by
      rw [hf, ← same.layout]
      exact h
    exact (u.p.tip_eq u.hu a u.ha u.g u.m u.ctl u.col e.val s).trans
      (h'.trans (v.p.tip_eq v.hu a v.ha v.g v.m v.ctl v.col f.val s).symm)
  have loc (s : Bool) : Window.Names u.env v.env
      (u.c.site (u.g.route u.m u.col (Scheme.side u.H e.val s) (u.H.ix e.val)))
      (v.c.site (v.g.route v.m v.col (Scheme.side v.H f.val s) (v.H.ix f.val))) := by
    have h' : Window.Names u.env v.env (oldAt u.env.nav u.env.data u.col r s)
        (oldAt v.env.nav v.env.data v.col (v.c.row f.val) s) := by
      rw [hf, ← same.layout]
      exact w.oldAt rel u.col r.2 s
    exact (u.p.oldAt_eq u.hu a u.ha u.g u.m u.ctl u.i e.val s) ▸
      (v.p.oldAt_eq v.hu a v.ha v.g v.m v.ctl v.i f.val s) ▸ h'
  have center : Window.Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨Window.related_root.widen (by decide), same.key⟩
  have hf' := v.c.site.injective ((w.identical (loc b) center).mp (congrArg u.c.site he))
  have hh : (Scheme.side v.H f.val b, v.H.ix f.val) = y := by
    have hstamp := (congrArg Prod.fst (tip b)).symm.trans
      ((congrArg (u.q.stamp u.g u.m u.col) hi).trans hs)
    have ha : v.H.anchor v.g v.m v.col (Navigation.stubAtom v.g v.m f.val b) =
        v.H.anchor v.g v.m v.col (.inr (.inr y)) := hf'.trans hy.symm
    have ha' := v.q.atom_unique v.g v.m v.col ha (congrArg (checker (w := S.e)) hstamp)
    exact Sum.inr.inj (Sum.inr.inj ha')
  refine ⟨⟨(f, b), hh⟩, ?_, rfl, funext tip, ?_⟩
  · exact congrArg (fun t : Tip S.d S.e (h - a) => toLex (b, t.2)) (tip b)
  · have heq := w.identical (loc false) (loc true)
    rw [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] at heq
    exact decide_eq_decide.mpr heq

private theorem check_names : univ.map (u.checkName x) = univ.map (v.checkName y) := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp ht
    obtain ⟨j, hj, _⟩ := check_match same hn hx hy hs i
    exact mem_map.mpr ⟨j, mem_univ _, hj.symm⟩
  · intro ht
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    obtain ⟨i, hi, _⟩ := check_match same.symm hn hy hx hs.symm j
    exact mem_map.mpr ⟨i, mem_univ _, hi.symm⟩

theorem Same.checkCount : Fintype.card (u.CheckRow x) = Fintype.card (v.CheckRow y) := by
  simpa only [card_map, card_univ] using congrArg Finset.card (check_names same hn hx hy hs)

theorem Same.check_eq (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) :
    let t := u.checkOrder x i
    let t' := v.checkOrder y j
    t.val.2 = t'.val.2 ∧ u.checkTips t = v.checkTips t' ∧ u.loop t.val.1.val = v.loop t'.val.1.val := by
  obtain ⟨t, ht, hh⟩ := check_match same hn hx hy hs (u.checkOrder x i)
  have hij : (v.checkOrder y).symm t = j := by
    apply Fin.ext
    rw [v.check_index, ← check_names same hn hx hy hs, ← ht, ← u.check_index, Equiv.symm_apply_apply, he]
  rwa [(v.checkOrder y).symm_apply_eq.mp hij] at hh

theorem Same.checkPtr_eq (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) :
    u.checkPtr (u.checkOrder x i) = v.checkPtr (v.checkOrder y j) := by
  obtain ⟨a, b, c⟩ := same.check_eq hn hx hy hs i j he
  simp only [checkPtr, a, b, c]

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Recovering a gadget selector and its endpoint designations -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing Match Window Navigation.Emission
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

private theorem locate_party (i : u.m.items) (j : Fin 6) :
    let r := u.c.marked i
    readPath u.env.nav r.1 (localParties u.env.nav u.env.data u.col r.1 r.2 j) =
      u.c.site (u.g.party u.m u.col i j) := u.c.gadget u.col i j

private theorem local_tips (i : u.m.items) :
    u.q.tips u.g u.m u.col i = u.env.tips u.col (u.c.marked i).1 (u.c.marked i).2 :=
  u.p.tips_eq u.hu a u.ha u.g u.m u.ctl u.col i

variable {u} {v : State S P a h z Δ D k B'}

private theorem Same.center (e : u.Same v n) : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
  ⟨related_root.widen (by decide), e.key⟩

/-- An aligned selected row has the same selector, tips and contact
pattern, even if the two instances use different global host numbers. -/
theorem Same.gadget (e : u.Same v n) (hn : 4 ≤ n) {i : u.m.items} {j : v.m.items} {r t : Fin 6}
    (hu : u.g.party u.m u.col i r = u.v) (hv : v.g.party v.m v.col j t = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inr (.inl ⟨i, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, t⟩))) :
    u.i i = v.i j ∧ r = t ∧ u.q.tips u.g u.m u.col i = v.q.tips v.g v.m v.col j ∧
      ∀ t, Names u.env v.env (u.c.site (u.g.party u.m u.col i t))
        (v.c.site (v.g.party v.m v.col j t)) := by
  have he : r = t := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj hk).2))).2
  subst t
  let row := u.c.marked i
  have hr : row.1 ∈ u.env.issuers := by
    change u.H.src i.val ∈ u.q.neighborhood u.v.1
    have ht : u.H.src i.val ∈ u.q.neighborhood (u.g.party u.m u.col i r).1 :=
      u.q.window_party u.g u.m u.col i r
    rwa [hu] at ht
  obtain ⟨w, _, hw⟩ := Related.issuers (β := v.env) hr
  have a := e.agree.restrict hn
  obtain ⟨hd, _, hs⟩ := a.records hw (by decide)
  have hm : (rows (u.env.data row.1)).control.1 row.2 = true := (u.c.marks row).mpr ⟨i, rfl⟩
  rw [hd] at hm
  obtain ⟨f, hf⟩ := (v.c.marks (w, row.2)).mp hm
  have selector : u.i i = v.i f := by
    have he := congrArg (fun t => t.2 row.2) hs
    change u.selector row = v.selector (w, row.2) at he
    rw [← hf] at he
    exact Option.some.inj ((u.selected i).symm.trans (he.trans (v.selected f)))
  have tips : u.q.tips u.g u.m u.col i = v.q.tips v.g v.m v.col f := by
    rw [local_tips, local_tips, hf, e.layout]
    exact a.tips hw (by decide) _ _
  have dest (t : Fin 6) : Names u.env v.env (u.c.site (u.g.party u.m u.col i t))
      (v.c.site (v.g.party v.m v.col f t)) := by
    rw [← u.locate_party, ← v.locate_party, hf, e.layout]
    exact a.gadget hw _ _ _
  have hl : v.g.party v.m v.col f r = v.v :=
    v.c.site.injective ((a.identical (dest r) e.center).mp (congrArg u.c.site hu))
  have hkey : v.q.atomKey v.g v.m v.col (.inr (.inl ⟨f, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, r⟩)) := by
    refine (v.q.atom_party v.g v.m v.col f r).trans (Eq.trans ?_
      ((u.q.atom_party u.g u.m u.col i r).symm.trans hk))
    exact congrArg₂ (fun c t => Navigation.Emission.party c t r) e.layout.symm tips.symm
  have eq : f = j := by
    have he := v.q.atom_unique v.g v.m v.col (i := .inr (.inl ⟨f, r⟩)) (j := .inr (.inl ⟨j, r⟩))
      (hl.trans hv.symm) hkey
    exact congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj he))
  subst j
  exact ⟨selector, rfl, tips, dest⟩

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Checking all selector seats without changing the records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Branches

open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {u b : ℕ} {L : Set (Table F)}

abbrev Marked (J : Type) [Fintype J] (b : ℕ) := Fmt.pi (fun _ : J => Side.Entry b)

def charge (b : ℕ) := 32 * 2 ^ (2 * b + 2)

private theorem one (hu : 3 ≤ u) (N : ℕ) :
    Action F u L (Side.Entry b) (Side.Entry b) id (fun q => test F N q.1 q.2) (charge b) := by
  intro a c i j
  let : DecidableEq (Side.Entry b).obj := Classical.typeDecidableEq _
  let k (x : Val a) (y : Val c) :=
    let q := view (Side.Entry b) i x
    if q = view (Side.Entry b) j y then test F N q.1 q.2 else 0
  obtain ⟨s, hs, hb⟩ := Net.dense a c k
  obtain ⟨t, ht, hw⟩ := hs.includeWide (L := L) hu
  refine ⟨t, ht.trans ?_, hw⟩
  have hi := Fintype.card_congr i
  have hj := Fintype.card_congr j
  rw [card_slots] at hi hj
  have he : (Side.Entry b).width = 1 + b := by simp [Side.Entry]
  change Fintype.card (Side.Entry b).pins = _ at he
  rw [show wd a + wd c = 2 * b + 2 by omega] at hb
  unfold charge
  omega

theorem check {J : Type} [Fintype J] (hu : 3 ≤ u) (N : ℕ) :
    Action F u L (Marked J b) (Marked J b) id (fun x => ∏ j, test F N (x j).1 (x j).2)
      (Fintype.card J * charge b) := by
  have hw := Kernel.family (fun _ : J => one (L := L) (b := b) hu N)
  rw [sum_const, card_univ, Nat.nsmul_eq_mul] at hw
  unfold Action
  convert hw using 1
  funext x y
  by_cases h : x = y
  · subst y; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [id_eq, ite_eq_right h]
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

end Unification.OmegaNetworks.Compression.Assembly.Branches
end

/-! # Recovering gadget and checker links from a local window -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Packing History.Subround Navigation.Emission Spectral.Tensor
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

private def rolePtr {d w l : ℕ} (col : Bool) (tips : Fin 2 → Bool → Tip d w l)
    (loop : Fin 8 → Bool) (r : History.Role P) : r.Port → Bool × Navigation.SpanKey d w l P.b
  | .inl p => (true, demand (tips p.val.1 p.val.2) p.val.2)
  | .inr p => pointer col tips (.inl (p.val.1, p.val.2.castLE (by
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.val.1)).trans
        (P.cost _ r.1.2.property).le))) (loop p.val.1) (r.side p)

private def roleLoop (i : u.m.items) (q : Fin 8) :=
  decide (u.g.party u.m u.col i (sixPair q).1 = u.g.party u.m u.col i (sixPair q).2)

private theorem role_key (i : u.m.items) (j : Fin 6)
    (hv : u.g.party u.m u.col i j = u.v) (q : (role u.g u.m P u.i i j).Port) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (matchLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v i j hv q) =
      rolePtr u.col (u.q.tips u.g u.m u.col i) (u.roleLoop i) (u.i i, j) q := by
  cases q with
  | inl q =>
    exact u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v _ _
      ((match_demand u.g u.m P u.i i j q).trans hv)
  | inr q =>
    refine (u.q.portKey_supply P u.g u.m u.i u.p.toPresentation u.v _ _
      (match_site u.g u.m P u.i u.v i j hv q)).trans ?_
    simp only [rolePtr, roleLoop, roleEdge, Navigation.eventTips, Navigation.eventKind, Grouping.contact]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private theorem checker_key (o : u.Occurrence) (hv : u.g.route u.m u.col o.1 o.2 = u.v)
    (i : Fin (Fintype.card (u.CheckRow o))) (t : Option (Fin P.b)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (checkLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v o hv (u.checkOrder o) (i, t)) =
      u.checkPtr (u.checkOrder o i) t := by
  cases t with
  | none =>
    exact u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v _ _
      (check_demand u.g u.m P u.i u.v o hv (u.checkOrder o i))
  | some t =>
    refine (u.q.portKey_supply P u.g u.m u.i u.p.toPresentation u.v _ _
      (check_site u.g u.m P u.i u.v o hv (u.checkOrder o i) t)).trans ?_
    simp only [checkPtr, check, checkTips, loop, checkEdge, Navigation.eventTips, Navigation.eventKind, Grouping.contact]
    apply congrArg (fun d => pointer false (fun _ => u.checkTips (u.checkOrder o i))
      (.inr t) d (u.checkOrder o i).val.2)
    exact decide_eq_decide.mpr Iff.rfl

variable {u} {v : State S P a h z Δ D k B'}

theorem Same.check_key (same : u.Same v n) (hn : 4 ≤ n) {x : u.Occurrence} {y : v.Occurrence}
    (hx : u.g.route u.m u.col x.1 x.2 = u.v) (hy : v.g.route v.m v.col y.1 y.2 = v.v)
    (hs : u.q.stamp u.g u.m u.col x = v.q.stamp v.g v.m v.col y)
    (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) (t : Option (Fin P.b)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (checkLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v x hx (u.checkOrder x) (i, t)) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
        (checkLinks v.g v.m P v.H.units v.i v.p.toPresentation v.v y hy (v.checkOrder y) (j, t)) := by
  rw [checker_key, checker_key, same.checkPtr_eq hn hx hy hs i j he]

private theorem rolePtr_eq {d w l : ℕ} (col : Bool) (tips : Fin 2 → Bool → Tip d w l)
    (loop : Fin 8 → Bool) {r s : History.Role P} (h : r = s)
    {q : r.Port} {t : s.Port} (he : HEq q t) :
    rolePtr col tips loop r q = rolePtr col tips loop s t := by
  subst s
  rw [eq_of_heq he]

theorem Same.match_key (same : u.Same v n) (hn : 4 ≤ n) {i : u.m.items} {j : v.m.items} {r t : Fin 6}
    (hu : u.g.party u.m u.col i r = u.v) (hv : v.g.party v.m v.col j t = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inr (.inl ⟨i, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, t⟩)))
    (q : (role u.g u.m P u.i i r).Port) (w : (role v.g v.m P v.i j t).Port) (he : HEq q w) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (matchLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v i r hu q) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
        (matchLinks v.g v.m P v.H.units v.i v.p.toPresentation v.v j t hv w) := by
  obtain ⟨hi, hj, ht, hl⟩ := same.gadget hn hu hv hk
  have loop : u.roleLoop i = v.roleLoop j := by
    funext a
    have h := (same.agree.restrict hn).identical (hl (sixPair a).1) (hl (sixPair a).2)
    rw [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] at h
    exact decide_eq_decide.mpr h
  rw [role_key, role_key, loop, ht, same.layout]
  exact rolePtr_eq _ _ _ (Prod.ext hi hj) he

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Recovering the original local pattern by a reverse hop -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def oldTag (w : u.G.diagram.V) :=
  ((u.r (u.p.vertex w).1).2 (u.p.vertex w).2.1, (u.p.vertex w).2.2)

private theorem tag_value (w : u.G.diagram.V) :
    let t := u.H.units.place w
    u.oldTag w = ((u.env.extra t.1).1 (cellIndex _ t.2), 0) := by
  let r := u.G.units.place w
  rw [oldTag, u.p.vertex_eq]
  change ((u.r (u.p.host r.1)).2 (u.p.block r.2), 0) =
    ((u.r (u.p.host r.1)).2 (u.p.block ((splitCell a u.ha).symm
      (ancestor u.ha r.2, (cellIndex _).symm (cellIndex _ (suffix a r.2))))), 0)
  rw [Equiv.symm_apply_apply, show (ancestor u.ha r.2, suffix a r.2) = splitCell a u.ha r.2 from rfl,
    Equiv.symm_apply_apply]

variable {u} {v : State S P a h z Δ D k B'}

theorem related_occurrence {l : u.H.V × Cell (h - a)} {r : v.H.V × Cell (h - a)}
    (hu : u.g.route u.m u.col l.1 l.2 = u.v) (hv : v.g.route v.m v.col r.1 r.2 = v.v)
    (he : u.q.stamp u.g u.m u.col l = v.q.stamp v.g v.m v.col r) :
    Window.Related u.env v.env 1 l.1 r.1 ∧ l.2 = r.2 := by
  refine ⟨?_, (cellIndex _).injective (Prod.mk.inj he).2⟩
  have he₁ := u.q.recover_reverse u.g u.m u.col l.1 l.2
  have he₂ := v.q.recover_reverse v.g v.m v.col r.1 r.2
  let j := (u.q.stamp u.g u.m u.col l).1
  have h₁ : j.elim u.env.root (u.env.nav u.env.root) = l.1 := by
    exact (congrArg (fun v => u.q.recover v.1 j) hu.symm).trans he₁
  have h₂ : j.elim v.env.root (v.env.nav v.env.root) = r.1 := by
    change v.q.recover v.v.1 ((u.q.stamp u.g u.m u.col l).1) = _
    rw [he]
    exact (congrArg (fun w => v.q.recover w.1 (v.q.stamp v.g v.m v.col r).1) hv.symm).trans he₂
  rw [←h₁, ←h₂]
  cases j
  · exact Window.related_root.widen (by decide)
  · exact Window.related_root.next _

theorem Same.oldTag (e : u.Same v n) (hn : 4 ≤ n) {i : u.G.diagram.V} {j : v.G.diagram.V}
    (hu : u.H.anchor u.g u.m u.col (.inl i) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j) = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inl i) = v.q.atomKey v.g v.m v.col (.inl j)) :
    u.oldTag i = v.oldTag j := by
  obtain ⟨hr, hb⟩ := related_occurrence (l := u.H.units.place i) (r := v.H.units.place j)
    hu hv (congrArg Prod.fst hk)
  have h := (e.agree.records hr (by omega)).2.2
  rw [tag_value, tag_value, h, hb]

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # The dictionary tag of an individual atom in a wire-saving contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def checkTag (o : u.Occurrence) : B (S.e + 2) :=
  ⟨Fintype.card (u.CheckRow o), (u.check_size o).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))⟩

def kind : u.H.Atom u.g u.m → History.Kind S P (S.e + 2)
  | .inl v => .inl (u.oldTag v)
  | .inr (.inl ⟨i, j⟩) => .inr (.inl (u.i i, j))
  | .inr (.inr v) => .inr (.inr (u.checkTag v))

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-!
# The bit length inherited by a contracted occurrence
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring History History.Subround Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B') (o : B S.ℓ ≃ B S.ℓ)

local notation "c" => (S.e + 2)
local notation "J" => Receipt P u.H u.g u.m u.i u.v

def inherited := ∑ i : J, Kind.carried S P c o (u.kind i.val)

theorem inherited_le (mass : u.H.V × Cell (h - a) → ℝ) (hm : ∀ p, 0 ≤ mass p)
    (hc : ∀ v, 0 < u.G.diagram.arity v →
      (Dense.used (o (u.oldTag v).1).val : ℝ) ≤ mass (u.H.units.place v)) :
    (u.inherited o : ℝ) ≤ push (fun t => u.g.route u.m u.col t.1 t.2) mass u.v := by
  apply u.H.carried_size u.g u.m u.col u.v u.q.one mass hm
  rintro ⟨v | (j | q), hv⟩
  · exact hc v (u.H.receipts_live _ _ _ _ _ hv)
  · simp [kind, HostNet.previous]
  · simp [kind, HostNet.previous]

local notation "U" => Hidden u.g u.m P u.i u.v

/-- The decoded value is unchanged. Only the effective lengths of
live old tags are added to the local bookkeeping cost. -/
theorem stored {m e d s n l : ℕ} (p : Packed J U e (S.ℓ + Kind.width S P c) s n)
    (ha : ∀ i, p.tag i = Kind.names S P c o (u.kind i.val)) (ix : J ↪ B m) (f : U ↪ B e)
    (hl : Post.bookkeeping m e s n S.ℓ (Kind.width S P c) + u.inherited o ≤ l)
    (v : (Post.record d e n (.addr l)).obj) (hv : v.2.2 = Dense.encode l (p.encode ix f)) :
    Dense.unpack l v.2.2 = p.encode ix f ∧
    Dense.used (Post.order d e n l ((Post.record d e n (.addr l)).serial v)).val ≤
      (Post.headerFmt d e n).width + Post.bookkeeping m e s n S.ℓ (Kind.width S P c) + u.inherited o :=
  Post.stored_length S P o p ix f _ (funext ha) le_rfl hl v hv

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Atom tags are invariant under local renaming of hosts -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.kind (e : u.Same v n) (hn : 4 ≤ n)
    {i : u.H.Atom u.g u.m} {j : v.H.Atom v.g v.m}
    (hu : u.H.anchor u.g u.m u.col i = u.v) (hv : v.H.anchor v.g v.m v.col j = v.v)
    (hk : u.q.atomKey u.g u.m u.col i = v.q.atomKey v.g v.m v.col j) :
    u.kind i = v.kind j := by
  have hr := (Prod.mk.inj hk).2
  rcases i with i|⟨i, r⟩|i <;> rcases j with j|⟨j, t⟩|j <;>
    simp only [Navigation.role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · exact congrArg Sum.inl (e.oldTag hn hu hv hk)
  · obtain ⟨h₁, h₂, _⟩ := e.gadget hn hu hv hk
    exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext h₁ h₂)
  · have he := e.checkCount hn hu hv (congrArg Prod.fst hk)
    exact congrArg (fun p => Sum.inr (Sum.inr p)) (show u.checkTag i = v.checkTag j from Fin.ext he)

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Recovering old station links from their tag and stamp -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing History.Subround Navigation.Emission
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}

def Navigation.Emission.oldPointer {h b : ℕ} (S : Scheme F) (label : B S.ℓ × B S.k)
    (t : Stamp S.d h) (j : B S.e) : Bool × Navigation.SpanKey S.d S.e h b :=
  let A := S.decode label.1
  if A.peer label.2 j = none then (false, exterior t j)
  else (true, demand (t, j) (A.direction label.2 j))

namespace State

variable {a h z Δ D k n : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

private theorem origin_key (w : u.G.diagram.V) (j : B S.e)
    {t : PortMap.Port u.g u.m P u.H.units u.i u.p.toPresentation u.v}
    (ht : u.p.Origin a u.ha u.g u.m u.i u.v w j t) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v t =
      oldPointer S (u.oldTag w) (u.q.stamp u.g u.m u.col (u.H.units.place w)) j := by
  have peer : (S.decode (u.oldTag w).1).peer (u.oldTag w).2 j = none ↔
      S.peer u.r (u.p.vertex w, j) = none := by simp [oldTag, Scheme.peer, Scheme.pattern]
  unfold oldPointer
  cases ht with
  | outside q hq he =>
    have h := q.property.2
    rw [hq] at h
    rw [ite_eq_left (peer.mpr h)]
    erw [u.q.portKey_exterior P u.g u.m u.i u.p.toPresentation u.v q he, hq]
    rfl
  | inside e t he hs =>
    have h : S.peer u.r (u.p.vertex w, j) ≠ none := by
      rw [← he]
      unfold Scheme.Posting.span Scheme.peer
      rw [u.p.link]
      simp
    have d : (S.decode (u.oldTag w).1).direction (u.oldTag w).2 j = t := by
      change S.direction u.r (u.p.vertex w, j) = t
      rw [← he]
      exact u.p.dir e t
    have entry : u.q.stub e t = j := congrArg Prod.snd he
    rw [ite_eq_right (mt peer.mp h), d]
    erw [u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v e t hs]
    change (true, demand (u.q.stamp u.g u.m u.col (Scheme.side u.H e t, u.H.ix e), u.q.stub e t) t) = _
    erw [entry, u.p.station_place a u.ha w he]

theorem oldMap_key (w : u.G.diagram.V)
    (hw : u.H.anchor u.g u.m u.col (.inl w) = u.v) (j : B S.e)
    (hj : 0 < S.width u.r (u.p.vertex w, j)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
      ((u.p.oldMap a u.ha u.g u.m u.i u.v w hw u.hz).slot j hj) =
      oldPointer S (u.oldTag w) (u.q.stamp u.g u.m u.col (u.H.units.place w)) j :=
  u.origin_key w j (u.p.station_origin a u.ha u.g u.m u.i u.v w hw j hj)

variable {u} {v : State S P a h z Δ D k B'}

theorem Same.oldMap_key (e : u.Same v n) (hn : 4 ≤ n) {i : u.G.diagram.V} {j : v.G.diagram.V}
    (hu : u.H.anchor u.g u.m u.col (.inl i) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j) = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inl i) = v.q.atomKey v.g v.m v.col (.inl j))
    (s : B S.e) (hi : 0 < S.width u.r (u.p.vertex i, s)) (hj : 0 < S.width v.r (v.p.vertex j, s)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
      ((u.p.oldMap a u.ha u.g u.m u.i u.v i hu u.hz).slot s hi) =
    v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
      ((v.p.oldMap a v.ha v.g v.m v.i v.v j hv v.hz).slot s hj) := by
  have hs : u.q.stamp u.g u.m u.col (u.H.units.place i) =
      v.q.stamp v.g v.m v.col (v.H.units.place j) := congrArg Prod.fst hk
  rw [u.oldMap_key, v.oldMap_key, e.oldTag hn hu hv hk, hs]

end State
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Identifying the predecessor of an exterior span -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing Window

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev borderKey (i : u.p.toPresentation.BorderSpan) :=
  Navigation.faceKey P u.H u.g u.m u.i u.p.toPresentation u.q (.inl i)

abbrev relativePointer (i : u.p.toPresentation.BorderSpan) :=
  (u.q.stamp u.g u.m u.col (u.H.units.place i.val.1), i.val.2)

abbrev predecessor (i : u.p.toPresentation.BorderSpan) :=
  ((u.relativePointer i).1.1, (u.p.vertex i.val.1).2.1, i.val.2)

private theorem group_node (p : List (B S.d)) : (u.env.node p).2 = u.v.1.2 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  {i : u.p.toPresentation.BorderSpan} {j : v.p.toPresentation.BorderSpan}

theorem relativePointer_eq (he : u.borderKey i = v.borderKey j) :
    u.relativePointer i = v.relativePointer j := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (Sum.inl.inj he)
  exact Prod.ext (congrArg (fun x => x.1.1) hk) hs

theorem Same.exterior (e : u.Same v n) (hn : 4 ≤ n)
    (hu : u.H.anchor u.g u.m u.col (.inl i.val.1) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j.val.1) = v.v) (he : u.borderKey i = v.borderKey j) :
    u.p.toPresentation.borderWidth i = v.p.toPresentation.borderWidth j ∧
      S.direction u.r (u.p.vertex i.val.1, i.val.2) = S.direction v.r (v.p.vertex j.val.1, j.val.2) := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (Sum.inl.inj he)
  have ht := e.oldTag hn hu hv (congrArg Prod.fst hk)
  exact ⟨congrArg₂ (fun (t : B S.ℓ × B S.k) s => (S.decode t.1).width t.2 s) ht hs,
    congrArg₂ (fun (t : B S.ℓ × B S.k) s => (S.decode t.1).direction t.2 s) ht hs⟩

variable (hu : u.H.anchor u.g u.m u.col (.inl i.val.1) = u.v)
  (hv : v.H.anchor v.g v.m v.col (.inl j.val.1) = v.v) (he : u.borderKey i = v.borderKey j)
include hu hv he

/-- Equal relative pointers translate to equal absolute pointers when
the group and the block numbering agree. -/
theorem predecessor_eq (hg : u.v.1.2 = v.v.1.2) (hb : u.p.block = v.p.block) :
    u.predecessor i = v.predecessor j := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (relativePointer_eq he)
  obtain ⟨⟨p, _, hp, hp'⟩, ht⟩ := related_occurrence hu hv hk
  have ha : (u.H.units.place i.val.1).1.2 = (v.H.units.place j.val.1).1.2 :=
    (congrArg Prod.snd hp).symm.trans ((u.group_node p).trans
      (hg.trans ((v.group_node p).symm.trans (congrArg Prod.snd hp'))))
  have hc : (u.G.units.place i.val.1).2 = (v.G.units.place j.val.1).2 :=
    (splitCell a u.ha).injective (Prod.ext ha ht)
  have hh := congrArg Prod.fst hk
  refine Prod.ext hh (Prod.ext ?_ hs)
  change (u.p.vertex i.val.1).2.1 = (v.p.vertex j.val.1).2.1
  rw [u.p.vertex_eq, v.p.vertex_eq, hb, hc]

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-!
# The opposite end of an emitted wire

A visible supply was issued within two hops, and both endpoints are
within two hops of that issuer. Four more hops recover the compact
dictionary at the opposite end.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly

open Coloring Packing
open scoped Classical

namespace Window

private theorem node_append {V X : Type} {d h e ℓ : ℕ} (α : Env V X d h e ℓ) (p q : List (B d)) :
    α.node (q ++ p) = ({ α with root := α.node p } : Env V X d h e ℓ).node q := by
  simp only [Env.node, visit, List.foldr_append]

theorem Agree.reroot {V W X : Type} {d h e ℓ n m : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}
    {v : V} {w : W} (h : Agree α β (m + n)) (hr : Related α β n v w) :
    Agree { α with root := v } { β with root := w } m := by
  obtain ⟨p, hp, rfl, rfl⟩ := hr
  have bound (q : List (B d)) (hq : q.length ≤ m) : (q ++ p).length ≤ m + n := by
    rw [List.length_append]; exact Nat.add_le_add hq hp
  constructor
  · intro q r hq hr
    simpa only [node_append] using h.same _ _ (bound q hq) (bound r hr)
  · intro q hq
    simpa only [node_append] using h.data _ (bound q hq)
  · intro q hq
    simpa only [node_append] using h.recv _ (bound q hq)
  · intro q hq
    simpa only [node_append] using h.extra _ (bound q hq)

end Window

namespace State
open Window Navigation.Emission

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev endAt (t : u.g.Supply u.m P u.i) (s : Bool) :=
  cond s (u.g.contact u.m u.col t).2 (u.g.contact u.m u.col t).1

abbrev nameAt (t : u.g.Supply u.m P u.i) (s : Bool) := u.q.supplyKey u.g u.m u.col P u.i t s

private theorem in_window (t : u.g.Supply u.m P u.i) (s : Bool) (he : u.endAt t s = u.v) :
    (u.c.event P u.i t).1.1 ∈ u.env.issuers := by
  have hw := u.q.window_supply u.g u.m u.col P u.i t s
  change _ ∈ u.q.neighborhood (u.endAt t s).1 at hw
  rw [he] at hw
  rcases t with ⟨t, j, i⟩ | ⟨t, i⟩ <;> exact hw

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}

private theorem Same.matched (e : u.Same v n) (hn : 4 ≤ n)
    (s : u.g.Supply u.m P u.i) (b : Bool) (hs : u.endAt s b = u.v) :
    ∃ t : v.g.Supply v.m P v.i, v.endAt t b = v.v ∧ ∀ c,
      u.nameAt s c = v.nameAt t c ∧ Names u.env v.env (u.c.site (u.endAt s c)) (v.c.site (v.endAt t c)) := by
  let A := e.agree.restrict hn
  let j := u.c.event P u.i s
  obtain ⟨w, _, hw⟩ := Related.issuers (β := v.env) (u.in_window s b hs)
  let j' := ((w, j.1.2), j.2)
  have enable := A.enabled hw (fun x i => profileOf P (x.2 i)) j.1.2 j.2
  have ok := (u.c.enabled_iff P u.i (profileOf P ∘ u.selector) u.code j).mpr ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := (v.c.enabled_iff P v.i (profileOf P ∘ v.selector) v.code j').mp (enable.symm.trans ok)
  have keys (c) : u.nameAt s c = v.nameAt t c := by
    have H := A.supplies hw (by decide) u.col j.1.2 j.2
    change u.env.supplies u.col j = v.env.supplies u.col j' at H
    refine (u.p.supply_key u.hu a u.ha u.g u.m u.ctl u.i s c).trans ?_
    refine Eq.trans ?_ (v.p.supply_key v.hu a v.ha v.g v.m v.ctl v.i t c).symm
    change supply u.col (u.env.supplies u.col j) j.2 c =
      supply v.col (v.env.supplies v.col (v.c.event P v.i t)) (v.c.event P v.i t).2 c
    rw [ht, H, e.layout]
  have sites (c) : Names u.env v.env (u.c.site (u.endAt s c)) (v.c.site (v.endAt t c)) := by
    have hu := u.p.newAt_eq u.hu a u.ha u.g u.m u.ctl u.i s c
    have hv := v.p.newAt_eq v.hu a v.ha v.g v.m v.ctl v.i t c
    change newAt u.env.nav u.env.data u.col j c = u.c.site (u.endAt s c) at hu
    change newAt v.env.nav v.env.data v.col (v.c.event P v.i t) c = v.c.site (v.endAt t c) at hv
    rw [← hu, ← hv, ht, ← e.layout]
    exact A.newAt hw u.col j.1.2 j.2 c
  have root : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨related_root.widen (by decide), e.key⟩
  exact ⟨t, v.c.site.injective ((A.identical (sites b) root).mp (congrArg u.c.site hs)),
    fun c => ⟨keys c, sites c⟩⟩

/-- Keep the diagram and its choices fixed, changing only the queried site. -/
abbrev recenter (u : State S P a h z Δ D k B') (x : Site (u.G.V × Cell a) (h - a)) :=
  { u with v := x }

theorem Same.supply_remote (e : u.Same v n) (hn : 8 ≤ n)
    {s : u.g.Supply u.m P u.i} {t : v.g.Supply v.m P v.i} {b : Bool}
    (hs : u.endAt s b = u.v) (ht : v.endAt t b = v.v) (he : u.nameAt s b = v.nameAt t b) :
    u.nameAt s (!b) = v.nameAt t (!b) ∧
      Related u.env v.env 4 (u.endAt s (!b)).1 (v.endAt t (!b)).1 ∧
      (u.recenter (u.endAt s (!b))).Same (v.recenter (v.endAt t (!b))) 4 := by
  obtain ⟨q, hq, h⟩ := e.matched (by omega) s b hs
  have ha : v.H.anchor v.g v.m v.col (Navigation.supplyAtom (G := v.H) v.g v.m P v.i q b) =
      v.H.anchor v.g v.m v.col (Navigation.supplyAtom (G := v.H) v.g v.m P v.i t b) := by
    have eq := Navigation.supply_anchor (G := v.H) v.g v.m v.col P v.i
    exact (eq q b).trans ((hq.trans ht.symm).trans (eq t b).symm)
  have hqt := v.q.supply_unique v.g v.m v.col P v.i ha ((h b).1.symm.trans he)
  have : q = t := congrArg Prod.fst hqt
  subst q
  obtain ⟨hk, hr, hi⟩ := h (!b)
  exact ⟨hk, hr, (e.agree.restrict hn).reroot (m := 4) hr, e.layout, hi⟩

end State
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Local determination of emitted headers and peer seats -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State

open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev Faces := Face u.g u.m P u.i u.p.toPresentation
abbrev faceName := Navigation.faceKey P u.H u.g u.m u.i u.p.toPresentation u.q
abbrev faceWidth := visibleWidth u.g u.m P u.i u.p.toPresentation z
abbrev localFaces := Visible u.g u.m P u.H.units u.i u.p.toPresentation u.v

variable {m' d' a' e' ℓ n' l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
    {unpack : Y.obj → (History.code n' e' l s ℓ).obj}

abbrev Assignment (hle : Δ ≤ D) (Z : Scheme F) :=
  Allocation P u.H u.g u.m u.i u.p.toPresentation (u.G.project a u.ha Δ D hle) Z

variable {hle : Δ ≤ D}

/-- A compact seat is the rank of the face key in the local list. -/
def Ranked {Z : Scheme F} (A : u.Assignment hle Z) : Prop :=
  ∀ w t, (A.seat w t).val = Navigation.index (u.recenter w).lists.2.2 (u.faceName t.val)

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  (e : u.Same v n) (hn : 8 ≤ n) (α : u.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
  (β : v.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
  (sizeA : u.Faces → B ℓ) (sizeB : v.Faces → B ℓ)
  (hsize : ∀ i j, u.faceWidth i = v.faceWidth j → sizeA i = sizeB j)
  (hindex : ∀ (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a)),
    Window.Related u.env v.env 4 x.1 y.1 → intervalCode _ x.2 = intervalCode _ y.2 →
    α.index (u.v.1.1, u.v.2) (x.1.1, x.2) = β.index (v.v.1.1, v.v.2) (y.1.1, y.2))
  (ha : u.Ranked α) (hb : v.Ranked β)

include ha hb in
private theorem seats {x : Site (u.G.V × Cell a) (h - a)} {y : Site (v.G.V × Cell a) (h - a)}
    (hlist : (u.recenter x).lists = (v.recenter y).lists)
    (i : (u.recenter x).localFaces) (j : (v.recenter y).localFaces)
    (hij : u.faceName i.val = v.faceName j.val) : α.seat x i = β.seat y j := by
  apply Fin.ext
  have hl := congrArg (fun t : Window.Lists S.d S.e (h - a) P.b => t.2.2) hlist
  have hi := ha x i
  have hj := hb y j
  exact hi.trans ((congrArg₂ Navigation.index hl hij).trans hj.symm)

private theorem face_mem (u : State S P a h z Δ D k B') (t : Navigation.SpanKey S.d S.e (h - a) P.b) :
    t ∈ u.lists.2.2 ↔ ∃ i : u.localFaces, u.faceName i.val = t := by
  change t ∈ Finset.univ.map (Navigation.visibleNames P u.H u.g u.m u.i u.p.toPresentation u.v u.q) ↔ _
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  rfl

include e hn ha hb in
theorem match_seat (i : u.localFaces) :
    ∃ j : v.localFaces, u.faceName i.val = v.faceName j.val ∧ α.seat u.v i = β.seat v.v j := by
  have hl := e.lists (by omega)
  have hm := (face_mem u _).mpr ⟨i, rfl⟩
  rw [hl] at hm
  obtain ⟨j, hj⟩ := (face_mem v _).mp hm
  exact ⟨j, hj.symm, seats α β ha hb (x := u.v) (y := v.v) hl i j hj.symm⟩

include e hn hsize hindex ha hb

theorem Same.header {i : u.localFaces} {j : v.localFaces}
    (he : u.faceName i.val = v.faceName j.val) : α.header sizeA i.val = β.header sizeB j.val := by
  rcases i with ⟨i | ⟨i, b⟩, hi⟩ <;> rcases j with ⟨j | ⟨j, c⟩, hj⟩
  · obtain ⟨hw, hd⟩ := e.exterior (by omega) hi hj he
    exact Prod.ext (hsize (.inl i) (.inl j) hw) (Prod.ext hd rfl)
  · cases he
  · cases he
  · have key : u.nameAt i.val b = v.nameAt j.val c := Sum.inr.inj he
    have dir := congrArg Prod.fst key
    change b = c at dir
    subst c
    obtain ⟨hk, hr, h⟩ := e.supply_remote hn hi hj key
    have hs := h.lists le_rfl
    let x := u.endAt i.val (!b)
    let y := v.endAt j.val (!b)
    have seat : α.unitSeat i (!b) = β.unitSeat j (!b) := by
      have he : u.faceName (.inr (i, !b)) = v.faceName (.inr (j, !b)) := congrArg Sum.inr hk
      exact seats α β ha hb (x := x) (y := y) hs ⟨.inr (i, !b), rfl⟩ ⟨.inr (j, !b), rfl⟩ he
    have idx := hindex x y hr h.key
    change u.endAt i.val b = u.v at hi
    change v.endAt j.val b = v.v at hj
    have heq : α.index ((u.endAt i.val b).1.1, (u.endAt i.val b).2) (x.1.1, x.2) =
        β.index ((v.endAt j.val b).1.1, (v.endAt j.val b).2) (y.1.1, y.2) := by
      rw [hi, hj]
      exact idx
    exact Prod.ext (hsize (.inr (i, b)) (.inr (j, b)) rfl) (Prod.ext rfl (Prod.ext rfl (Prod.ext heq seat)))

/-- Equal keys occupy equal seats, with the same unused-seat default. -/
theorem Same.fields : α.fields sizeA u.v = β.fields sizeB v.v := by
  funext r
  unfold Allocation.fields
  by_cases hr : r ∈ Set.range (α.seat u.v)
  · obtain ⟨i, rfl⟩ := hr
    obtain ⟨j, hj, he⟩ := match_seat e hn α β ha hb i
    rw [(α.seat u.v).injective.extend_apply, he]
    refine (e.header hn α β sizeA sizeB hsize hindex ha hb hj).trans ?_
    exact ((β.seat v.v).injective.extend_apply (fun t => β.header sizeB t.val) (fun _ => Post.unused) j).symm
  · have hr' : r ∉ Set.range (β.seat v.v) := by
      rintro ⟨j, hj⟩
      obtain ⟨i, _, he⟩ := match_seat e.symm hn β α hb ha j
      exact hr ⟨i, he.symm.trans hj⟩
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr']

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # The actual atomic factors in a wire-saving step -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def atomMap (j : u.H.Atom u.g u.m) (hj : u.H.anchor u.g u.m u.col j = u.v) :
    AtomMap u.g u.m P u.H.units u.hz u.i u.p.toPresentation u.v (History.kind S P z u.hz (u.kind j)) j :=
  match j, hj with
  | .inl w, hw => u.p.oldMap a u.ha u.g u.m u.i u.v w hw u.hz
  | .inr (.inl ⟨t, i⟩), ht => matchMap u.g u.m P u.H.units u.i u.p.toPresentation u.v t i ht u.hz
  | .inr (.inr w), hw => checkMap u.g u.m P u.H.units u.i u.p.toPresentation u.v w hw (u.checkOrder w) u.hz

def bundle : Bundle P u.H u.g u.m u.i u.p.toPresentation u.hz u.v (S.e + 2) where
  label t := u.kind t.val
  arg t := u.atomMap t.val ((anchor_eq _).trans (includeAtom u.hz t).property)

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # The packed code of a contracted occurrence -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k e l s d : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

structure Room (e : ℕ) : Prop where
  budget : Navigation.Budget P u.H Δ k B' e
  contacts : ∀ t, P.b * z ≤ u.H.tetherLoad (u.H.far t)
  floor : ∀ t, z ≤ u.p.toPresentation.borderWidth t

def hiddenSize (old new : B d) (q : Hidden u.g u.m P u.i u.v) : B d :=
  if (u.q.hiddenKey u.g u.m P u.i q.val).isRight then new else old

theorem hiddenSize_spec (old new : B d) (len : B d → ℕ)
    (ho : len old = P.b * z) (hn : len new = z) (q : Hidden u.g u.m P u.i u.v) :
    len (u.hiddenSize old new q) = segmentWidth u.g u.m P u.i z q.val := by
  rcases q with ⟨q|q|q, _⟩
  · exact ho
  · exact ho
  · exact hn

namespace Room
variable {u} (R : u.Room e)

include R in
theorem recenter (x : Site (u.G.V × Cell a) (h - a)) : (u.recenter x).Room e :=
  ⟨R.budget, R.contacts, R.floor⟩

abbrev atoms := u.q.atoms u.g u.m u.i R.budget R.contacts u.v
abbrev hidden := u.q.hidden u.g u.m u.i R.budget u.v
abbrev visible := u.q.visible u.g u.m u.i u.p.toPresentation R.budget R.floor u.v
end Room

def packedCode (R : u.Room e) (names : History.Kind S P (S.e + 2) ↪ B l)
    (index : ∀ j : History.Kind S P (S.e + 2), (History.kind S P z u.hz j).Span ↪ B s)
    (old new : B d) : (History.code e e l s d).obj :=
  (u.bundle.packed names index R.visible (u.hiddenSize old new)).encode R.atoms R.hidden

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-!
# The common dictionary and record of a contracted occurrence

Indices and length codes are chosen once, independently of the
number of hosts, the occurrence, and the local packet choices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {z : ℕ} {hz : 0 < z}

namespace History

structure Book (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z) where
  ord : B S.ℓ ≃ B S.ℓ
  s : ℕ
  index : ∀ j : Kind S P (S.e + 2), (kind S P z hz j).Span ↪ B s
  d : ℕ
  len : B d → ℕ
  put : ℕ → B d
  zero : len 0 = 0
  old : len (put (P.b * z)) = P.b * z
  unit : len (put z) = z

namespace Book
variable (b : Book S P z hz)

abbrev names := Kind.names S P (S.e + 2) b.ord
abbrev menu := History.menu (kind S P z hz) b.names b.index b.len
abbrev scheme (m d h e cap : ℕ) := Post.scheme m d h e (.addr cap) b.menu (Dense.unpack (m := e) cap)
abbrev overhead (e : ℕ) := Post.bookkeeping e e b.s b.d S.ℓ (Kind.width S P (S.e + 2))

end Book
end History

namespace State
variable {a h Δ D k e m' d' h' : ℕ} {B' : ℝ} {hle : Δ ≤ D}
    (u : State S P a h z Δ D k B') (b : Book S P z hz) (r : u.Room e)

abbrev codeAt := u.packedCode r b.names b.index (b.put (P.b * z)) (b.put z)

def data (cap : ℕ) : B cap := Dense.encode cap (u.codeAt b r)

theorem unpack_data (cap : ℕ) (h : b.overhead e + u.inherited b.ord ≤ cap) :
    Dense.unpack cap (u.data b r cap) = u.codeAt b r := by
  apply Dense.unpack_encode
  exact (Post.packed_length S P b.ord _ _ _ _ rfl).trans h

abbrev sizes (j : Face u.g u.m P u.i u.p.toPresentation) :=
  b.put (visibleWidth u.g u.m P u.i u.p.toPresentation z j)

def payload (cap : ℕ) (v : Site u.H.V (h - a)) : B cap :=
  (u.recenter v).data b (r.recenter v) cap

variable (cap : ℕ)
    (A : Allocation P u.H u.g u.m u.i u.p.toPresentation (u.G.project a u.ha Δ D hle)
      (b.scheme m' d' h' e cap))

def localRecord : (Post.record d' e b.d (.addr cap)).obj :=
  (true, A.fields (u.sizes b) u.v, u.data b r cap)

abbrev records := A.records (u.sizes b) (u.payload b r cap)

theorem record_at (v : Site u.H.V (h - a)) :
    u.records b r cap A (A.vertex v).1 (A.vertex v).2.1 =
      (u.recenter v).localRecord b (r.recenter v) cap A := A.record_at _ _ _

end State
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Common dictionaries of factor spans and lengths

Exterior widths use a fixed palette. The two interior lengths and the
idle length cost at most three further entries.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Book
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z)

abbrev spanBits := S.e + 2 + Nat.clog 2 (P.b + 1)

private theorem role_card (t : Role P) : Fintype.card t.Port ≤ 4 * (P.b + 1) := by
  have hd : Fintype.card t.Demand ≤ 4 :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  have hs : Fintype.card t.Supply ≤ ∑ j, t.1.2.val j :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  have hb := P.cost t.1.2.val t.1.2.property
  change Fintype.card (t.Demand ⊕ t.Supply) ≤ _
  rw [Fintype.card_sum]
  omega

private theorem exists_index (j : Kind S P (S.e + 2)) :
    Nonempty ((kind S P z hz j).Span ↪ B (spanBits S P)) := by
  have h : 2 ^ (S.e + 2) * (P.b + 1) ≤ 2 ^ spanBits S P := by
    rw [spanBits, pow_add 2 (S.e + 2)]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  have hf : 4 ≤ 2 ^ (S.e + 2) := by
    rw [pow_add]
    have hpos : 0 < 2 ^ S.e := by positivity
    omega
  rcases j with t|t|q
  · exact ⟨Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (by unfold spanBits; omega))⟩
  · change Nonempty (t.Port ↪ B (spanBits S P))
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (role_card P t).trans ((Nat.mul_le_mul_right _ hf).trans h)
  · change Nonempty (Fin q.val × Option (Fin P.b) ↪ B (spanBits S P))
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ q.isLt.le).trans h

abbrev lenBits (W : Finset ℕ) := Nat.clog 2 (W.card + 3)

private theorem exists_lengths (W : Finset ℕ) :
    ∃ f : (ℕ → B (lenBits W)) × (B (lenBits W) → ℕ), f.2 0 = 0 ∧
      f.2 (f.1 (P.b * z)) = P.b * z ∧ f.2 (f.1 z) = z ∧ ∀ j ∈ W, f.2 (f.1 j) = j := by
  let U := insert 0 (insert z (insert (P.b * z) W))
  have hc : U.card ≤ W.card + 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))))
  obtain ⟨i⟩ : Nonempty (↥U ↪ B (lenBits W)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_coe, Fintype.card_fin]
      exact hc.trans (Nat.le_pow_clog (by decide) _))
  let a : ↥U := ⟨0, by simp [U]⟩
  let e := i.trans (Equiv.swap (i a) 0).toEmbedding
  have he : e a = 0 := Equiv.swap_apply_left _ _
  let len := Function.extend e Subtype.val (fun _ => 0)
  let put (j : ℕ) := if h : j ∈ U then e ⟨j, h⟩ else 0
  have hu (j : ℕ) (h : j ∈ U) : len (put j) = j := by
    simp only [put, dite_eq_left h, len, e.injective.extend_apply]
  have h0 : len 0 = 0 := by
    rw [← he]
    exact e.injective.extend_apply _ _ a
  exact ⟨(put, len), h0, hu _ (by simp [U]), hu _ (by simp [U]), fun j hj => hu j (by simp [U, hj])⟩

variable (ord : B S.ℓ ≃ B S.ℓ) (W : Finset ℕ)

def make : Book S P z hz where
  ord := ord
  s := spanBits S P
  index j := Classical.choice (exists_index S P z hz j)
  d := lenBits W
  len := (exists_lengths P z W).choose.2
  put := (exists_lengths P z W).choose.1
  zero := (exists_lengths P z W).choose_spec.1
  old := (exists_lengths P z W).choose_spec.2.1
  unit := (exists_lengths P z W).choose_spec.2.2.1

theorem represent {j : ℕ} (hj : j ∈ W) :
    let b := make S P z hz ord W
    b.len (b.put j) = j :=
  (exists_lengths P z W).choose_spec.2.2.2 _ hj

end Unification.OmegaNetworks.Compression.Assembly.History.Book
end

/-! # Locality of every nonempty atom argument in the packed history -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing
open scoped Classical

private theorem pair_eq {m n : ℕ} {A : Type} (h : m = n)
    (i : Fin m × A) (j : Fin n × A) (e : HEq i j) : i.1.val = j.1.val ∧ i.2 = j.2 := by
  subst n
  rw [eq_of_heq e]
  exact ⟨rfl, rfl⟩

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.atom_slot (e : u.Same v n) (hn : 4 ≤ n)
    {i : u.H.Atom u.g u.m} {j : v.H.Atom v.g v.m}
    (hu : u.H.anchor u.g u.m u.col i = u.v) (hv : v.H.anchor v.g v.m v.col j = v.v)
    (hk : u.q.atomKey u.g u.m u.col i = v.q.atomKey v.g v.m v.col j)
    (x : (History.kind S P z u.hz (u.kind i)).Span)
    (y : (History.kind S P z v.hz (v.kind j)).Span)
    (he : HEq x y) (hx : 0 < (History.kind S P z u.hz (u.kind i)).width x)
    (hy : 0 < (History.kind S P z v.hz (v.kind j)).width y) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v ((u.atomMap i hu).slot x hx) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v ((v.atomMap j hv).slot y hy) := by
  have hr := (Prod.mk.inj hk).2
  rcases i with i|⟨i, r⟩|i <;> rcases j with j|⟨j, t⟩|j <;>
    simp only [Navigation.role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · change B S.e at x y
    have eq : x = y := eq_of_heq he
    subst y
    exact e.oldMap_key hn hu hv hk x hx hy
  · exact e.match_key hn hu hv hk x y he
  · have hs := congrArg Prod.fst hk
    have hc := e.checkCount hn hu hv hs
    change Fin (Fintype.card (u.CheckRow i)) × Option (Fin P.b) at x
    change Fin (Fintype.card (v.CheckRow j)) × Option (Fin P.b) at y
    obtain ⟨b, l⟩ := x
    obtain ⟨c, r⟩ := y
    obtain ⟨h₁, h₂⟩ := pair_eq hc (b, l) (c, r) he
    change l = r at h₂
    subst r
    exact e.check_key hn hu hv hs b c h₁ l

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-!
# Equal local windows emit identical packed histories

Compact each of the three name dictionaries in its fixed order.
Raw key equality then gives equality of numerical labels and links.
The padding conventions agree also on unused keys and empty spans.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing History.Subround Navigation Finset
open scoped Classical

private theorem compact_extend {A T K Z : Type} [Fintype A] [Fintype T] [Encodable K] {e : ℕ}
    {f : A ↪ K} {g : T ↪ K} {hf : Fintype.card A ≤ 2 ^ e} {hg : Fintype.card T ≤ 2 ^ e}
    (h : univ.map f = univ.map g) (a : A → Z) (t : T → Z) (base : B e → Z)
    (he : ∀ i j, f i = g j → a i = t j) :
    Function.extend (compact f hf) a base = Function.extend (compact g hg) t base := by
  funext x
  by_cases hx : x ∈ Set.range (compact f hf)
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, _, hj⟩ := mem_map.mp (h ▸ mem_map_of_mem f (mem_univ i))
    rw [(compact f hf).injective.extend_apply, compact_eq (hg := hg) h hj.symm,
      (compact g hg).injective.extend_apply]
    exact he i j hj.symm
  have hy : x ∉ Set.range (compact g hg) := by
    rintro ⟨j, rfl⟩
    obtain ⟨i, _, hi⟩ := mem_map.mp (h.symm ▸ mem_map_of_mem g (mem_univ j))
    exact hx ⟨i, compact_eq h hi⟩
  rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hy]

private theorem extend_slot {F L X Y Z : Type} {s : ℕ} (a : L → History.Atom F)
    (index : ∀ i, (a i).Span ↪ B s) {i j : L} (e : i = j)
    (f : ∀ x, 0 < (a i).width x → X) (g : ∀ y, 0 < (a j).width y → Y)
    (p : X → Z) (q : Y → Z) (x : X) (y : Y) (he : p x = q y)
    (hs : ∀ b c, HEq b c → ∀ h h', p (f b h) = q (g c h')) (t : B s) :
    p (Function.extend (index i) (fun b => if h : 0 < (a i).width b then f b h else x) (fun _ => x) t) =
    q (Function.extend (index j) (fun c => if h : 0 < (a j).width c then g c h else y) (fun _ => y) t) := by
  subst j
  by_cases h : t ∈ Set.range (index i)
  · obtain ⟨b, rfl⟩ := h
    simp only [(index i).injective.extend_apply]
    by_cases hb : 0 < (a i).width b
    · rw [dite_eq_left hb, dite_eq_left hb]
      exact hs _ _ HEq.rfl _ _
    · simpa only [dite_eq_right hb] using he
  simpa only [Function.extend_apply' _ _ _ h] using he

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n e l s d : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'}

private theorem compact_val {A K : Type} [Fintype A] [Encodable K]
    (f : A ↪ K) (h : Fintype.card A ≤ 2 ^ e) (x : A) :
    (compact f h x).val = Navigation.index (univ.map f) (f x) := rfl

theorem visible_index (R : u.Room e) (x : Visible u.g u.m P u.H.units u.i u.p.toPresentation u.v) :
    (R.visible x).val = Navigation.index u.lists.2.2 (u.q.faceKey P u.H u.g u.m u.i u.p.toPresentation x.val) := by
  unfold Room.visible Navigation.visible lists Scheme.Posting.dictionaries
  erw [@compact_val]
  congr 3
  exact Subsingleton.elim _ _

private theorem Same.link (same : u.Same v n) (hn : 4 ≤ n) (R : u.Room e) (T : v.Room e)
    {x : PortMap.Port u.g u.m P u.H.units u.i u.p.toPresentation u.v}
    {y : PortMap.Port v.g v.m P v.H.units v.i v.p.toPresentation v.v}
    (he : u.q.portKey P u.g u.m u.i u.p.toPresentation u.v x =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v y) :
    History.Packed.link R.hidden (x.map R.visible id, (0 : B d)) =
      History.Packed.link T.hidden (y.map T.visible id, (0 : B d)) := by
  have hs := same.lists hn
  rcases x with x|x <;> rcases y with y|y
  · have hv : R.visible x = T.visible y := by
      apply Fin.ext
      rw [visible_index, visible_index]
      exact congrArg₂ Navigation.index (congrArg (fun p => p.2.2) hs) (congrArg Prod.snd he)
    exact congrArg (fun i => (false, i, (0 : B d))) hv
  · exact (Bool.false_ne_true (congrArg Prod.fst he)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst he.symm)).elim
  · have hv : R.hidden x = T.hidden y :=
      compact_eq (congrArg (fun p => p.2.1) hs) (congrArg Prod.snd he)
    exact congrArg (fun i => (true, i, (0 : B d))) hv

theorem Same.packedCode (same : u.Same v n) (hn : 4 ≤ n) (R : u.Room e) (T : v.Room e)
    (names : History.Kind S P (S.e + 2) ↪ B l)
    (index : ∀ j : History.Kind S P (S.e + 2), (History.kind S P z u.hz j).Span ↪ B s)
    (old new : B d) :
    u.packedCode R names index old new = v.packedCode T names index old new := by
  have keys := same.lists hn
  apply Prod.ext
  · apply compact_extend (congrArg (fun p => p.2.1) keys)
    intro i j hij
    exact congrArg (fun x => if x.isRight then new else old) hij
  · unfold State.packedCode History.Packed.encode Room.atoms Navigation.atoms
    dsimp only
    refine compact_extend (congrArg Prod.fst keys) _ _ _ ?_
    intro i j hij
    have hu : u.H.anchor u.g u.m u.col i.val = u.v :=
      (anchor_eq _).trans (includeAtom u.hz i).property
    have hv : v.H.anchor v.g v.m v.col j.val = v.v :=
      (anchor_eq _).trans (includeAtom v.hz j).property
    have he := same.kind hn hu hv hij
    refine Prod.ext rfl (Prod.ext (congrArg names he) (funext fun q => ?_))
    refine extend_slot (History.kind S P z u.hz) index he
      (fun x h => ((u.atomMap i.val hu).slot x h).map R.visible id)
      (fun x h => ((v.atomMap j.val hv).slot x h).map T.visible id)
      (fun x => History.Packed.link R.hidden (x, (0 : B d)))
      (fun x => History.Packed.link T.hidden (x, (0 : B d)))
      (.inl 0) (.inl 0) rfl ?_ q
    intro x y hxy hx hy
    exact same.link hn R T (same.atom_slot hn hu hv hij x y hxy hx hy)

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Local determination of a complete contraction record -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing History

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'} {m' d' h' e n : ℕ} {hz : 0 < z} {hle : Δ ≤ D}

theorem Same.localRecord (same : u.Same v n) (hn : 8 ≤ n) (b : Book S P z hz)
    (ru : u.Room e) (rv : v.Room e) (cap : ℕ)
    (α : u.Assignment hle (b.scheme m' d' h' e cap)) (β : v.Assignment hle (b.scheme m' d' h' e cap))
    (hindex : ∀ (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a)),
      Window.Related u.env v.env 4 x.1 y.1 → intervalCode _ x.2 = intervalCode _ y.2 →
      α.index (u.v.1.1, u.v.2) (x.1.1, x.2) = β.index (v.v.1.1, v.v.2) (y.1.1, y.2))
    (ha : u.Ranked α) (hb : v.Ranked β) :
    u.localRecord b ru cap α = v.localRecord b rv cap β := by
  have hp := same.packedCode (by omega) ru rv b.names b.index (b.put (P.b * z)) (b.put z)
  have hf := same.fields hn α β (u.sizes b) (v.sizes b) (fun _ _ he => congrArg b.put he) hindex ha hb
  exact Prod.ext rfl (Prod.ext hf (congrArg (Dense.encode cap) hp))

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Posting a contracted host from its local histories -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  {hz : 0 < z} {e m' d' h' : ℕ}
  (u : State S P a h z Δ D k B') (b : Book S P z hz) (r : u.Room e) (cap : ℕ)
  (hle : Δ ≤ D)

abbrev allocate (host : Site u.G.V (h - a) ↪ B m') (block : Cell a ↪ B h')
    (slot : Site u.G.V (h - a) → Site u.G.V (h - a) → B d') :
    u.Assignment hle (b.scheme m' d' h' e cap) :=
  ⟨host, block, slot, fun v => (r.recenter v).visible⟩

variable {hle} (A : u.Assignment hle (b.scheme m' d' h' e cap)) (nav : B m' → B d' → B m')

abbrev output := Post.write b.menu (Dense.unpack (m := e) cap) nav (u.records b r cap A)

/-- The bounds necessary to store this family of local histories. -/
structure Ready : Prop where
  seat : ∀ v, A.seat v = (r.recenter v).visible
  sizes : ∀ j, b.len (b.put (u.p.toPresentation.borderWidth j)) = u.p.toPresentation.borderWidth j
  hop : ∀ v w, w ∈ (u.G.project a u.ha Δ D hle).C v → nav (A.host v) (A.index v w) = A.host w
  neutral : ∀ v, u.G.diagram.arity v = 0 → ∀ x, Transcript.sample (u.G.diagram.table v) x = 1
  budget : ∀ v, b.overhead e + (u.recenter v).inherited b.ord ≤ cap

private theorem offsets {e : ℕ} (w : B e → ℕ) {x y : B e} (he : x = y)
    {n : ℕ} (i : Fin n) (hx : n = w x) (hy : n = w y) :
    (⟨x, i.cast hx⟩ : Σ j, Fin (w j)) = ⟨y, i.cast hy⟩ := by subst y; rfl

namespace Ready

variable {u b r cap A nav} (H : Ready u b r cap A nav)

include H in
theorem emitted : A.Emitted (u.sizes b) nav (u.records b r cap A) := by
  refine A.emitted _ _ _ b.zero ?_ (A.end_nav nav H.hop)
  rintro (j|j)
  · exact H.sizes j
  · exact b.unit

include H in
theorem ranked : u.Ranked A := by
  intro v j
  rw [H.seat v]
  exact visible_index (r.recenter v) j

local notation "Z" => b.scheme m' d' h' e cap
local notation "out" => u.output b r cap A nav
local notation "len" => H.emitted.lengths

include H in
set_option maxHeartbeats 800000 in
theorem agrees : A.Agrees len u.hz := by
  apply H.emitted.agrees
  intro v t
  rw [u.record_at b r cap A v]
  let u' := u.recenter v
  let r' := r.recenter v
  let w := fun j => (Z).width out (A.vertex v, j)
  change b.menu.decode w (Dense.unpack (m := e) cap (u'.data b r' cap)) t = _
  rw [u'.unpack_data b r' cap (H.budget v)]
  have ho (j : Visible u.g u.m P u.H.units u.i u.p.toPresentation v) :
      w (r'.visible j) = visibleWidth u.g u.m P u.i u.p.toPresentation z j.val := by
    rw [show r'.visible = A.seat v from (H.seat v).symm]
    exact A.length_at len v j
  let pin := A.pin len u.hz v
  have hp (j : Visible u.g u.m P u.H.units u.i u.p.toPresentation v)
      (k : Fin (visibleWidth u.g u.m P u.i u.p.toPresentation z j.val)) :
      pin (visibleBits u.g u.m P u.H.units u.hz u.i u.p.toPresentation v ⟨j, k⟩) =
        ⟨r'.visible j, k.cast (ho j).symm⟩ := by
    refine (A.pin_at len u.hz v j k).trans ?_
    exact offsets w (congrArg (· j) (H.seat v)) k _ _
  exact u'.bundle.decode b.names b.index r'.visible (u'.hiddenSize (b.put (P.b * z)) (b.put z))
    b.len w b.zero (u'.hiddenSize_spec _ _ b.len b.old b.unit) ho pin hp H.neutral r'.atoms r'.hidden t

include H in
def posting : (Z).Posting out (HostNet.contracted (u.G.project a u.ha Δ D hle) u.g u.m u.hz hle u.i) :=
  A.posting len u.hz H.agrees hle

theorem floor {w : ℕ} (hw : ∀ j, w ≤ u.p.toPresentation.borderWidth j) :
    ∀ j, w ≤ H.posting.toPresentation.borderWidth j :=
  H.emitted.floor u.hz H.agrees hw

theorem palette (W : Finset ℕ) (hw : ∀ j, u.p.toPresentation.borderWidth j ∈ W) :
    ∀ j, H.posting.toPresentation.borderWidth j ∈ W := by
  let p' := A.presentation len u.hz H.agrees
  intro j
  let x : p'.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  obtain ⟨t, ht⟩ := u.p.toPresentation.exteriorBits.surjective (p'.exteriorBits x)
  have h := (H.emitted.boundary u.hz H.agrees (p'.exteriorBits x)).1
  rw [p'.border_pin, ← ht] at h
  have h := h.trans (congrArg (fun q : S.Pin u.r => S.width u.r q.1) (u.p.toPresentation.border_pin t))
  exact Eq.mp (congrArg (· ∈ W) h.symm) (hw t.1)

include H in
theorem stored (v : Site u.H.V (h - a)) :
    Dense.used (Post.order d' e b.d cap ((out (A.vertex v).1).2 (A.vertex v).2.1)).val ≤
      (Post.headerFmt d' e b.d).width + b.overhead e + (u.recenter v).inherited b.ord := by
  let u' := u.recenter v
  let r' := r.recenter v
  let p := u'.bundle.packed b.names b.index r'.visible (u'.hiddenSize (b.put (P.b * z)) (b.put z))
  let q := u'.localRecord b r' cap A
  have h := u'.stored b.ord p (fun _ => rfl) r'.atoms r'.hidden (H.budget v) q rfl
  change Dense.used (Post.order d' e b.d cap ((Post.record _ _ _ _).serial
    (u.records b r cap A (A.vertex v).1 (A.vertex v).2.1))).val ≤ _
  rw [u.record_at]
  exact h.2

end Ready
end Unification.OmegaNetworks.Compression.Assembly.State
end

/-!
# Amortizing the length of a contraction history

Charge an old table name just once against its occurrence's current
and retired ports. In particular, the previous maximum name length
is not multiplied by the number of contributing stations.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression
open Packing
open scoped Classical

namespace Packing.HostNet

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ} (G : HostNet F L h u)

theorem active_floor (he : ∀ t, u ≤ G.tetherLoad (G.far t)) (w : G.V × Cell h)
    (hp : 0 < G.tetherLoad w + degree G.pair w * u) : u ≤ G.footprint w := by
  by_cases hx : G.tetherLoad w = 0
  · have hh : 0 < degree G.pair w := by
      by_contra! hz
      simp [hx, Nat.eq_zero_of_le_zero hz] at hp
    have := Nat.le_mul_of_pos_left u hh
    unfold footprint
    omega
  · have hf : ∃ t, G.far t = w := by
      by_contra! hn
      have hv : (G.tetherLoad w : ℝ) = 0 := by
        rw [tetherLoad, port_load]
        change push G.far (fun _ => 1) w = 0
        simp [push, hn]
      exact hx (Nat.cast_eq_zero.mp hv)
    obtain ⟨t, rfl⟩ := hf
    have := he t
    unfold footprint
    omega

theorem arity_active [Fintype T] (v : G.diagram.V) (hv : 0 < G.diagram.arity v) :
    0 < G.tetherLoad (G.units.place v) + degree G.pair (G.units.place v) * u := by
  let w := G.units.place v
  have ht : (G.diagram.arity v : ℝ) ≤ push G.units.place (fun i => (G.diagram.arity i : ℝ)) w := by
    unfold push
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ v))
    simp [w]
  have he := G.load_eq w
  simp only [load, Prod.mk.eta] at he
  have hp : (0 : ℝ) < (G.diagram.arity v : ℝ) := Nat.cast_pos.mpr hv
  have h : 0 < (G.tetherLoad w : ℝ) + degree G.pair w * (u : ℝ) := by linarith only [ht, he, hp]
  exact_mod_cast h

end Packing.HostNet

namespace Assembly.State
open Coloring History

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B') (o : B S.ℓ ≃ B S.ℓ) (unit cost : ℕ)

def Charged := ∀ w : u.G.V × Cell h, 0 < u.G.tetherLoad w + degree u.G.pair w * (P.b * z) →
  Dense.used (o ((u.r (u.p.host w.1)).2 (u.p.block w.2))).val * unit ≤ cost * u.G.footprint w

variable {o unit cost} (hc : Δ ≤ D)

local notation "pr" => u.G.project a u.ha Δ D hc
local notation "Q" => HostNet.contracted pr u.g u.m u.hz hc u.i

theorem inherited_charge (tag : u.Charged o unit cost) (hu : 0 < unit) :
    u.inherited o * unit ≤ cost * (Q).footprint ((pr).place u.v) := by
  let c : ℝ := (cost : ℝ) / unit
  have hc' : 0 ≤ c := by unfold c; positivity
  have hu' : (0 : ℝ) < unit := Nat.cast_pos.mpr hu
  let mass (p : u.H.V × Cell (h - a)) := c * (u.H.footprint p : ℝ)
  have hh := u.inherited_le o mass (fun t => mul_nonneg hc' (Nat.cast_nonneg _)) (by
    intro v hv
    let w := u.G.units.place v
    have ht := tag w (u.G.arity_active v hv)
    rw [oldTag, u.p.vertex_eq]
    change (Dense.used (o ((u.r (u.p.host w.1)).2 (u.p.block w.2))).val : ℝ) ≤
      (cost : ℝ) / unit * (u.G.regroup a u.ha).footprint (splitAddr u.G.V a u.ha w)
    rw [u.G.regroup_footprint, div_mul_eq_mul_div, le_div_iff₀ hu']
    exact_mod_cast ht)
  have hf := HostNet.footprint_route pr u.g u.m u.hz hc u.i u.v
  have hm : push (fun t => u.g.route u.m u.col t.1 t.2) mass u.v ≤ c * (Q).footprint ((pr).place u.v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hc')
    have ee := push_div (Function.uncurry (u.g.route u.m u.col))
      (fun t => (u.H.footprint t : ℝ)) c⁻¹ u.v
    simp only [div_inv_eq_mul, mul_comm _ c] at ee
    exact ee.le
  have hh := hh.trans hm
  rw [show c = (cost : ℝ) / unit from rfl, div_mul_eq_mul_div, le_div_iff₀ hu'] at hh
  exact_mod_cast hh

theorem inherited_bound (tag : u.Charged o unit cost) (hu : 0 < unit) (B : ℕ)
    (hm : (Q).mass ≤ u.L.cap) (hl : ∀ v i, (Q).load v i ≤ (B : ℝ) * unit) :
    u.inherited o ≤ cost * (2 ^ u.L.discount * B) := by
  let w := (pr).place u.v
  have hp : (Q).footprint w ≤ 2 ^ u.L.discount * B * unit := by
    have he := ((Q).footprint_le hm w).trans (mul_le_mul_of_nonneg_left (hl w.1 w.2) (by positivity))
    rw [← mul_assoc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (u.inherited_charge hc tag hu).trans (Nat.mul_le_mul_left _ hp)

end Assembly.State
end Unification.OmegaNetworks.Compression
end
