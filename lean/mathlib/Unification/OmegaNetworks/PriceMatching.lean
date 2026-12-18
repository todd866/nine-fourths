-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceBoundaries

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Local movement of thin occurrences

The column contraction moves a whole occurrence to its matched
destination if any of its outgoing rows is selected. Select one
such row from the padded array and recover the destination from
the thick mate. The row contraction leaves all occurrences in place.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Match

open Coloring Packing

variable {d h e k ℓ : ℕ} (x : (Input d h e k ℓ).obj)

def motion (b : B h) : Bool × B (Labels h ℓ d).width :=
  let y := rows x
  let i := sampleRow y.control.1 b
  (y.control.1 i, y.dest (y.control.2 i))

theorem cheap_motion (F : Type) [Field F] (d h e k ℓ t : ℕ)
    (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Input d h e k ℓ)
      (.vec h (.pair .bit (.addr (Labels h ℓ d).width))) motion 160 := by
  have hi := ht
  unfold Rows.overhead at hi
  let A := Format.addr (Labels h ℓ d).width
  have ha : (Format.pair .bit A).width ≤ t := by
    unfold A; rw [Format.width_pair, Format.width_bit, Format.width_addr]; omega
  have ctl := cheap_match F d h e k ℓ t ht hw hd
  have remote := (cheap_rows F d h e k ℓ t ht hw hd).snd.snd.snd.snd
  have get := Cheap.lookup F (h + e) t A (by omega) (by rw [Format.width_pair] at ha; omega)
  have addr := (remote.pair ctl.snd).comp get
  have sample := cheap_sample (h := h) (e := e) F (by omega) (.pair .bit A) ha
  exact ((ctl.fst.pair (ctl.fst.pair addr).zip).comp sample).mono (by decide)

private theorem mask_active {h k : ℕ} (x : Rows h k) {i : B h} (hi : x.control.1 i = true) :
    x.active i = true := by
  have := ((x.gather x.perm).mask_iff (x.perm.symm i)).mp hi
  simpa only [Rows.gather, Rows.active, Function.comp_apply, Equiv.apply_symm_apply] using this.1.1

namespace Stubs
variable {P V E : Type} {r : ℕ} {src dst : E → P} {ix : E → Cell r} {owner : P → V}
  (f : Stubs src dst ix owner d h e ℓ)
  (data : V → (Input d h e k ℓ).obj) (m : Matching src dst ix)
  (enc : f.Records data m.color)
  (ctl : Rows.Controls (fun p => rows (data (owner p))) f.pos m)

include enc ctl

/-- The read address is the neighbor slot and colony key of the
specific thick mate. Inactive rows need no dummy destination. -/
theorem motion_spec (p : P) (b : Cell r) (key : ((data (owner p)).2.1 (f.block b)).1 = f.tag p) :
    let y := motion (data (owner p)) (f.block b)
    y.1 = (m.plan p b).isSome ∧
      (y.1 = true → ∃ i, src i = p ∧ m.plan p b = some (dst i) ∧
        y.2 = (Labels h ℓ d).serial (0, f.tag (dst i), f.near i)) := by
  let X := rows (data (owner p))
  let i := sampleRow X.control.1 (f.block b)
  let y := motion (data (owner p)) (f.block b)
  have hr : (rowIndex h e i).1 = f.block b := sampleRow_block _ _
  have hc : X.src i = f.key p := by simp only [X, Rows.src, rows, hr, key, Stubs.key]
  have ok := f.represents data m.color enc p
  have spec (hi : y.1 = true) :
      ∃ j, src j = p ∧ m.plan p b = some (dst j) ∧
        y.2 = (Labels h ℓ d).serial (0, f.tag (dst j), f.near j) := by
    change X.control.1 i = true at hi
    obtain ⟨j, hj, hp⟩ := ok.onto i (mask_active X hi) hc
    have hb : ix j = b := by
      apply f.block.injective
      simpa [← hp, pos] using hr
    have hh : (m.plan (src j) (ix j)).isSome := by rw [ctl.mask, hj, hp]; exact hi
    let t := m.mate ⟨j, hh⟩
    obtain ⟨_, ht, hd⟩ := m.spec ⟨j, hh⟩
    have hs : src t = p := ht.trans hj
    have ha : f.pos t = X.control.2 i := by simpa only [hj, hp] using ctl.mate ⟨j, hh⟩
    refine ⟨t, hs, by simpa only [hj, hb] using hd, ?_⟩
    change X.dest (X.control.2 i) = _
    rw [← ha]
    simp only [X, Rows.dest, rows, pos, Equiv.apply_symm_apply, ← hs, enc.slot, enc.remote]
  refine ⟨Bool.eq_iff_iff.mpr ⟨?_, ?_⟩, spec⟩
  · intro hi
    obtain ⟨_, _, ht, _⟩ := spec hi
    simp [ht]
  · intro hp
    obtain ⟨j, hj, hb⟩ := m.used p b hp
    have hh : X.control.1 (f.pos j) = true := by
      have := ctl.mask j
      rw [hj, hb] at this
      exact this.symm.trans hp
    change X.control.1 i = true
    simpa [i, pos, hb] using sampleRow_marked _ hh

end Stubs
end Unification.OmegaNetworks.Compression.Assembly.Match
end

/-!
# Short addresses for contracted sites

A moved station specifies a neighbor index and a colony label. From the
source of an original edge, both of its new endpoint addresses are at
most two local hops away. All six gadget parties use these same addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Match
open Coloring Packing
variable {d h e k ℓ : ℕ}

abbrev Move (d ℓ : ℕ) := Format.pair .bit (.pair (.addr ℓ) (.addr d))

/-- After the motion query, only the local label and one decision bit
are needed to determine the destination of the occurrence. -/
def step (col : Bool) (own : B ℓ) (q : Bool × B (Labels h ℓ d).width) : (Move d ℓ).obj :=
  if col && q.1 then (true, ((Labels h ℓ d).serial.symm q.2).2) else (false, own, 0)

def action (col : Bool) (x : (Input d h e k ℓ).obj) (b : B h) :=
  step (h := h) col (x.2.1 b).1 (motion x b)

variable {V : Type} (nav : V → B d → V)

def follow (v : V) (a : (Move d ℓ).obj) : V × B ℓ :=
  (if a.1 then nav v a.2.2 else v, a.2.1)

namespace Stubs
variable {P E : Type} {r : ℕ} {src dst : E → P} {ix : E → Cell r} {owner : P → V}
  (f : Stubs src dst ix owner d h e ℓ)
  (data : V → (Input d h e k ℓ).obj) (m : Matching src dst ix)
  (enc : f.Records data m.color)
  (ctl : Rows.Controls (fun p => rows (data (owner p))) f.pos m)
  (contacts : ∀ i, nav (owner (src i)) (f.near i) = owner (dst i))

include enc ctl contacts

theorem action_spec (p : P) (b : Cell r) (col : Bool)
    (own : ((data (owner p)).2.1 (f.block b)).1 = f.tag p) :
    let q := if col then (m.plan p b).getD p else p
    follow nav (owner p) (action col (data (owner p)) (f.block b)) = (owner q, f.tag q) := by
  obtain ⟨hm, he⟩ := f.motion_spec data m enc ctl p b own
  cases col
  · simp [action, step, follow, own]
  cases h : m.plan p b with
  | none => simp [action, step, follow, own, hm, h]
  | some q =>
    have ha : (motion (data (owner p)) (f.block b)).1 = true := by rw [hm, h]; rfl
    obtain ⟨i, hs, ht, hp⟩ := he ha
    have eq : dst i = q := Option.some.inj (ht.symm.trans h)
    have hv : nav (owner p) (f.near i) = owner q := by rw [← hs, contacts, eq]
    simp [action, step, follow, ha, hp, hv, eq]
end Stubs

/-- The first hop is optional. It precedes the movement of the endpoint. -/
abbrev Path (d ℓ : ℕ) := Format.pair (.pair .bit (.addr d)) (Move d ℓ)

def readPath (v : V) (q : (Path d ℓ).obj) :=
  follow nav (if q.1.1 then nav v q.1.2 else v) q.2

def ends (x : (Input d h e k ℓ).obj) (localMove : B h → (Move d ℓ).obj)
    (remote : B d → B h → (Move d ℓ).obj) (i : B (h + e)) : (Path d ℓ).obj × (Path d ℓ).obj :=
  let b := (rowIndex h e i).1
  let j := (rowIndex h e i).2
  let w := ((x.2.1 b).2 j).2.1
  (((false, 0), localMove b), ((true, w), remote w b))

def parties (col : Bool) {A : Type} (a b : A × A) : Fin 6 → A :=
  ![a.1, a.2, b.1, b.2, if col then b.2 else a.1, if col then a.2 else b.2]

end Unification.OmegaNetworks.Compression.Assembly.Match
end

/-! # Recovering the physical replacement endpoints from local records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Match
open Coloring Packing
variable {d h e k ℓ : ℕ} {V : Type}
  (nav : V → B d → V) (data : V → (Input d h e k ℓ).obj)

def localEnds (col : Bool) (v : V) :=
  ends (data v) (action col (data v)) (fun j => action col (data (nav v j)))

def localParties (col : Bool) (v : V) (i : B (h + e)) :=
  let f := localEnds nav data col v
  parties col (f ((rows (data v)).control.2 i)) (f i)

variable [Fintype V] {E : Type} {N C : V → Finset V} {Δ D u r : ℕ}
  {L : ℝ} {l : V → Cell r → ℝ} (g : Grouping N C Δ D u L l)
  {src dst : E → V} {ix : E → Cell r}

/-- The encoded site name stores a host position and a local interval key. -/
structure Chart (m : Matching (g.ends src ix) (g.ends dst ix) ix) where
  stubs : Stubs (g.ends src ix) (g.ends dst ix) ix (fun p => p.1) d h e ℓ
  records : stubs.Records data m.color
  controls : Rows.Controls (fun p => rows (data p.1)) stubs.pos m
  contacts : ∀ i, nav (src i) (stubs.near i) = dst i
  labels : ∀ v j, ((data v).2.1 (stubs.block j)).1 = stubs.tag (g.loc v j)
  site : Site V r ↪ V × B ℓ
  key : ∀ p, site (g.site p) = (p.1, stubs.tag p)

namespace Chart

variable {g nav data} {m : Matching (g.ends src ix) (g.ends dst ix) ix}
  (p : Chart nav data g m)

theorem moved (col : Bool) (v : V) (j : Cell r) :
    follow nav v (action col (data v) (p.stubs.block j)) = p.site (g.route m col v j) := by
  have h := p.stubs.action_spec nav data m p.records p.controls p.contacts (g.loc v j) j col
    (p.labels v j)
  cases col <;> exact h.trans (p.key _).symm

theorem endpoints (col : Bool) (i : E) :
    let f := readPath nav (src i)
    Prod.map f f (localEnds nav data col (src i) (p.stubs.pos i)) =
      (p.site (g.route m col (src i) (ix i)), p.site (g.route m col (dst i) (ix i))) := by
  have hs : (((data (src i)).2.1 (p.stubs.block (ix i))).2 (p.stubs.stub i)).2.1 =
      p.stubs.near i := p.records.slot i
  simp only [localEnds, ends, Stubs.pos, Equiv.apply_symm_apply, Prod.map, readPath,
    Bool.false_eq_true, ite_false, ite_true, hs, p.contacts]
  exact Prod.ext (p.moved col _ _) (p.moved col _ _)

theorem gadget (col : Bool) (i : m.items) (j : Fin 6) :
    readPath nav (src i.val) (localParties nav data col (src i.val) (p.stubs.pos i.val) j) =
      p.site (g.party m col i j) := by
  have ptr : (rows (data (src i.val))).control.2 (p.stubs.pos i.val) = p.stubs.pos (m.mate i) :=
    (p.controls.mate i).symm
  have origin : src (m.mate i) = src i.val := congrArg Sigma.fst (m.spec i).2.1
  let a := localEnds nav data col (src i.val) (p.stubs.pos (m.mate i))
  let b := localEnds nav data col (src i.val) (p.stubs.pos i.val)
  let f := readPath (ℓ := ℓ) nav (src i.val)
  have ha : Prod.map f f a =
      (p.site (g.party m col i 0), p.site (g.party m col i 1)) := by
    unfold f a
    rw [← origin]
    exact p.endpoints col _
  have hb : Prod.map f f b =
      (p.site (g.party m col i 2), p.site (g.party m col i 3)) := p.endpoints col _
  unfold localParties
  rw [ptr]
  change f (parties col a b j) = _
  have h₀ := congrArg Prod.fst ha
  have h₁ := congrArg Prod.snd ha
  have h₂ := congrArg Prod.fst hb
  have h₃ := congrArg Prod.snd hb
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · cases col
    · exact h₀
    · exact h₃
  · cases col
    · exact h₃
    · exact h₁

end Chart
end Unification.OmegaNetworks.Compression.Assembly.Match
end

/-! # Stub and colony numbering for grouped host positions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing
open scoped Classical

variable {V : Type} {h : ℕ}

def cellIndex (h : ℕ) : Cell h ≃ B h := Fintype.equivOfCardEq (by simp [Cell])

def intervalCode (h : ℕ) : (Σ d : Fin (h + 1), Cell d.val) ↪ B (h + 1) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    have ht := Site.card Unit h
    simpa only [Site, Fintype.card_prod, Fintype.card_unit, one_mul, mul_one, B,
      Fintype.card_fin, pow_succ'] using ht))

def siteCode (V : Type) (h : ℕ) : Site V h ↪ V × B (h + 1) :=
  (Function.Embedding.refl V).prodMap (intervalCode h)

namespace Scheme.Posting

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u)

/-- Follow a short neighbor index, defaulting to home for an empty seat. -/
def nav (v : G.V) (i : B S.d) : G.V :=
  if h : ∃ w, p.host w = (r (p.host v)).1 i then h.choose else v

include hu in
theorem nav_target (i : G.E) : p.nav (G.src i) (p.index (G.src i) (G.dst i)) = G.dst i := by
  have h : ∃ w, p.host w = (r (p.host (G.src i))).1 (p.index (G.src i) (G.dst i)) :=
    ⟨G.dst i, (p.target hu i).symm⟩
  rw [nav, dite_eq_left h]
  exact p.host.injective (h.choose_spec.trans (p.target hu i))

variable (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  {l : G.V × Cell a → Cell (h - a) → ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' l)

abbrev gSrc := g.ends (G.regroup a ha).src (G.regroup a ha).ix
abbrev gDst := g.ends (G.regroup a ha).dst (G.regroup a ha).ix

def groupNav (v : G.V × Cell a) (i : B S.d) := (p.nav v.1 i, v.2)

def stubs : Match.Stubs (gSrc a ha g) (gDst a ha g) (G.regroup a ha).ix
    (fun v => v.1) S.d (h - a) S.e (h - a + 1) where
  block := (cellIndex _).toEmbedding
  tag q := intervalCode _ (g.site q).2
  separate _ _ hv hi := g.site_injective (Prod.ext hv ((intervalCode _).injective hi))
  stub i := p.stub i false
  unique i j he hb hi := by
    have hs : (G.src i, ancestor ha (G.ix i)) = (G.src j, ancestor ha (G.ix j)) :=
      congrArg Sigma.fst he
    obtain ⟨hv, hx⟩ := Prod.mk.inj hs
    have hl : G.ix i = G.ix j := (splitCell a ha).injective (Prod.ext hx hb)
    apply p.distinct hu
    change ((p.host (G.src i), p.block (G.ix i), 0), p.stub i false) =
      ((p.host (G.src j), p.block (G.ix j), 0), p.stub j false)
    rw [hv, hl, hi]
  near i := p.index (G.src i) (G.dst i)
  neighbor i j he := by
    have hs : (G.src i, ancestor ha (G.ix i)) = (G.src j, ancestor ha (G.ix j)) :=
      congrArg Sigma.fst he
    obtain ⟨hv, hx⟩ := Prod.mk.inj hs
    change _ ↔ (G.dst i, ancestor ha (G.ix i)) = (G.dst j, ancestor ha (G.ix j))
    constructor
    · intro hi
      have ht : G.dst i = G.dst j := by rw [← p.nav_target hu i, hi, hv, p.nav_target hu j]
      exact Prod.ext ht hx
    · intro ht
      rw [hv, (Prod.mk.inj ht).1]

end Scheme.Posting
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Extracting the outgoing records from local station patterns -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly

open Coloring Packing
open scoped Classical

variable {F : Type} {d k e : ℕ}

def Pattern.outgoing (P : Pattern F d k e) (j : B e) : Bool × B d × B e :=
  let q := P.peer 0 j
  let active := decide (0 < P.width 0 j ∧ P.direction 0 j = false ∧ q.isSome)
  (active, (q.getD (0, 0, 0)).1, (q.getD (0, 0, 0)).2.2)

namespace Scheme.Posting

variable [Field F] {T : Type} {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u)

def localStub (v : G.V) (t : Cell h) :=
  (S.decode ((r (p.host v)).2 (p.block t))).outgoing

include hu in
theorem active (v : G.V) (t : Cell h) (i : B S.e) :
    (p.localStub v t i).1 = true ↔ ∃ q, G.src q = v ∧ G.ix q = t ∧ p.stub q false = i := by
  trans S.outgoing r ((p.host v, p.block t, 0), i)
  · simp [localStub, Pattern.outgoing, outgoing, width, direction, peer, pattern]
  rw [p.enumerates hu]
  simp [span, spanAt, side, p.host.injective.eq_iff, p.block.injective.eq_iff, and_assoc]

theorem local_slot (i : G.E) :
    (p.localStub (G.src i) (G.ix i) (p.stub i false)).2 =
      (p.index (G.src i) (G.dst i), p.stub i true) := by
  have ht := p.link i false
  change (S.decode ((r (p.host (G.src i))).2 (p.block (G.ix i)))).peer 0 (p.stub i false) =
    some (p.index (G.src i) (G.dst i), 0, p.stub i true) at ht
  simp [localStub, Pattern.outgoing, ht]

variable (a : ℕ) (ha : a ≤ h) {Δ D j : ℕ} {B' : ℝ}
  {l : G.V × Cell a → Cell (h - a) → ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D j B' l)

def label (v : G.V × Cell a) (i : Cell (h - a)) := intervalCode _ (g.here v i).2

def records (c : Color (h - a)) (v : G.V × Cell a) :
    (Match.Input S.d (h - a) S.e S.e (h - a + 1)).obj :=
  let old i := (cellIndex (h - a)).symm i
  (fun i => decide (thick c (old i)),
   fun i => (label a g v (old i), p.localStub v.1 ((splitCell a ha).symm (v.2, old i))),
   fun i t => label a g (p.groupNav a v t) (old i))

theorem record_label (c : Color (h - a)) (v : G.V × Cell a) (i : Cell (h - a)) :
    ((p.records a ha g c v).2.1 ((p.stubs hu a ha g).block i)).1 =
      (p.stubs hu a ha g).tag (g.loc v i) := by
  change label a g v ((cellIndex _).symm (cellIndex _ i)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem records_correct (c : Color (h - a)) :
    (p.stubs hu a ha g).Records (p.records a ha g c) c := by
  constructor
  · intro v i j
    change (p.localStub v.1 ((splitCell a ha).symm (v.2, (cellIndex _).symm i)) j).1 = true ↔
      ∃ q : G.E, (G.src q, ancestor ha (G.ix q)) = v ∧ cellIndex _ (suffix a (G.ix q)) = i ∧
        p.stub q false = j
    rw [p.active hu]
    apply exists_congr
    intro q
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
    change (G.src q = v.1 ∧ (ancestor ha (G.ix q) = v.2 ∧
      suffix a (G.ix q) = (cellIndex _).symm i) ∧ _) ↔ _
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
    tauto
  · intro i
    change G.E at i
    change decide (thick c ((cellIndex _).symm (cellIndex _ (suffix a (G.ix i))))) = true ↔ _
    rw [decide_eq_true_eq, Equiv.symm_apply_apply]
    rfl
  · intro i
    change G.E at i
    exact p.record_label hu a ha g c _ _
  · intro i
    change G.E at i
    let q := G.ix i
    change (p.localStub (G.src i) ((splitCell a ha).symm
      (ancestor ha q, (cellIndex _).symm (cellIndex _ (suffix a q)))) (p.stub i false)).2.1 = _
    rw [Equiv.symm_apply_apply, show (ancestor ha q, suffix a q) = splitCell a ha q from rfl,
      Equiv.symm_apply_apply]
    exact congrArg Prod.fst (p.local_slot i)
  · intro i
    change G.E at i
    change label a g (p.nav (G.src i) (p.index (G.src i) (G.dst i)), ancestor ha (G.ix i))
      ((cellIndex _).symm (cellIndex _ (suffix a (G.ix i)))) = _
    rw [Equiv.symm_apply_apply, p.nav_target hu]
    rfl

end Scheme.Posting
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Counting selector seats by the local mask bits -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Match.Chart
open Coloring Packing
open scoped Classical

variable {d h e k ℓ : ℕ} {V E : Type} [Fintype V]
  {nav : V → B d → V} {data : V → (Input d h e k ℓ).obj}
  {N C : V → Finset V} {Δ D u r : ℕ}
  {L : ℝ} {l : V → Cell r → ℝ} {g : Grouping N C Δ D u L l}
  {src dst : E → V} {ix : E → Cell r}
  {m : Matching (g.ends src ix) (g.ends dst ix) ix}
  (p : Chart nav data g m)

def row : E ↪ V × B (h + e) where
  toFun i := (src i, p.stubs.pos i)
  inj' := by
    intro i j he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    have he := (rowIndex h e).symm.injective hb
    have hi := p.stubs.block.injective (Prod.mk.inj he).1
    exact p.stubs.unique i j (by unfold Grouping.ends; rw [ha, hi]) hi (Prod.mk.inj he).2

def marked : m.items ↪ V × B (h + e) :=
  (Function.Embedding.subtype _).trans p.row

theorem active (j : V × B (h + e)) :
    (rows (data j.1)).active j.2 = true ↔ j ∈ Set.range p.row := by
  constructor
  · intro hj
    obtain ⟨i, hs, hb, he⟩ := (p.records.active _ _ _).mp hj
    exact ⟨i, Prod.ext hs ((rowIndex h e).symm_apply_eq.mpr (Prod.ext hb he))⟩
  · rintro ⟨i, rfl⟩
    exact (p.stubs.represents data _ p.records _).active i rfl

theorem marks (j : V × B (h + e)) :
    (rows (data j.1)).control.1 j.2 = true ↔ j ∈ Set.range p.marked := by
  constructor
  · intro hj
    let x := rows (data j.1)
    have hh := ((x.gather x.perm).mask_iff (x.perm.symm j.2)).mp hj
    have he : x.active j.2 = true := by
      simpa only [Rows.gather, Rows.active, Function.comp_apply, Equiv.apply_symm_apply] using hh.1.1
    obtain ⟨i, rfl⟩ := (p.active j).mp he
    exact ⟨⟨i, (p.controls.mask i).trans hj⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (p.controls.mask i.val).symm.trans i.property

include p in
theorem mark_count [Fintype E] :
    (∑ v, (Finset.univ.filter fun i => (rows (data v)).control.1 i).card) = m.count := by
  let s := Finset.univ.filter fun j : V × B (h + e) => (rows (data j.1)).control.1 j.2
  have hs : s = Finset.univ.map p.marked := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, p.marks, Finset.mem_map, Set.mem_range]
  have he : s.card = m.count := by rw [hs, Finset.card_map, Finset.card_univ, m.card_items]
  rw [← he]
  simp only [s, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

end Unification.OmegaNetworks.Compression.Assembly.Match.Chart
end

/-!
# Candidate wires for an entire subround

A fixed bank of slots accompanies each possible old row. The forward
and reciprocal mask bits distinguish the two members of a matched
pair from an untouched unit. Test for loops after reading the addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Match
open Coloring Packing Spectral.Tensor
open scoped Classical

abbrev Kind (b : ℕ) := (Fin 8 × Fin (4 * b)) ⊕ Fin b
abbrev Candidate (V : Type) (n b : ℕ) := (V × B n) × Kind b

variable {V : Type} {d h e k ℓ b : ℕ}
  (nav : V → B d → V) (data : V → (Input d h e k ℓ).obj)

def untouched (j : V × B (h + e)) :=
  let x := rows (data j.1)
  x.active j.2 && !(x.control.1 j.2) && !(x.control.1 (x.control.2 j.2))

def enabled (shape : V × B (h + e) → Fin 8 → ℕ) (q : Candidate V (h + e) b) : Bool :=
  match q.2 with
  | .inl (j, t) => (rows (data q.1.1)).control.1 q.1.2 && decide (t.val < shape q.1 j)
  | .inr _ => untouched data q.1

def paths (col : Bool) (q : Candidate V (h + e) b) : (Path d ℓ).obj × (Path d ℓ).obj :=
  let (v, i) := q.1
  match q.2 with
  | .inl (j, _) => Prod.map (localParties nav data col v i) (localParties nav data col v i) (sixPair j)
  | .inr _ => localEnds nav data col v i

namespace Chart
variable {nav data} {E F : Type} [Field F] [Fintype V] {N C : V → Finset V} {Δ D u r : ℕ}
  {L : ℝ} {l : V → Cell r → ℝ} {g : Grouping N C Δ D u L l}
  {src dst : E → V} {ix : E → Cell r}
  {m : Matching (g.ends src ix) (g.ends dst ix) ix}
  (p : Chart nav data g m)

private theorem paired (i : E) : i ∈ Set.range m.pairEdge ↔
    (m.plan (g.ends src ix i) (ix i)).isSome ∨ ∃ t, m.mate t = i := by
  constructor
  · rintro ⟨⟨t, j⟩, rfl⟩
    fin_cases j
    · exact .inr ⟨t, rfl⟩
    · exact .inl t.property
  · rintro (hi | ⟨t, rfl⟩)
    · exact ⟨(⟨i, hi⟩, 1), rfl⟩
    · exact ⟨(t, 0), rfl⟩

theorem untouched_iff (j : V × B (h + e)) :
    untouched data j = true ↔ ∃ i : m.unpaired, p.row i.val = j := by
  have onRow (i : E) : untouched data (p.row i) = true ↔ i ∉ Set.range m.pairEdge := by
    have ha := (p.active (p.row i)).mpr ⟨i, rfl⟩
    have hm := p.controls.mask i
    have ht := p.controls.used_iff (p.stubs.represents data _ p.records) i
    change (m.plan _ _).isSome = (rows (data (p.row i).1)).control.1 (p.row i).2 at hm
    change (rows (data (p.row i).1)).control.1
      ((rows (data (p.row i).1)).control.2 (p.row i).2) = true ↔ _ at ht
    simp only [untouched, Bool.and_eq_true, Bool.not_eq_true', ha, true_and, ← hm,
      paired, not_or, ← ht, Bool.not_eq_true]
  constructor
  · intro hj
    have ha := hj
    simp only [untouched, Bool.and_eq_true] at ha
    obtain ⟨i, rfl⟩ := (p.active j).mp ha.1.1
    exact ⟨⟨i, (onRow i).mp hj⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (onRow _).mpr i.property

variable (P : Gadget F) (i : g.Choice m P)

private theorem profile_le (t : m.items) (j : Fin 8) : g.profile m i t j ≤ 4 * P.b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (P.cost _ (i t).2.property).le

def event : g.Supply m P i ↪ Candidate V (h + e) P.b where
  toFun
    | .inl ⟨t, j, k⟩ => (p.marked t, .inl (j, Fin.castLE (profile_le P i t j) k))
    | .inr (t, k) => (p.row t.val, .inr k)
  inj' := by
    rintro (⟨t, j, k⟩ | ⟨t, k⟩) (⟨a, z, w⟩ | ⟨a, w⟩) he
    · obtain ⟨hr, hj⟩ := Prod.mk.inj he
      cases p.marked.injective hr
      obtain ⟨rfl, hk⟩ := Prod.mk.inj (Sum.inl.inj hj)
      have hk' : k = w := Fin.castLE_injective _ hk
      rw [hk']
    · cases (Prod.mk.inj he).2
    · cases (Prod.mk.inj he).2
    · obtain ⟨hr, hw⟩ := Prod.mk.inj he
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (p.row.injective hr)) (Sum.inr.inj hw))

variable (shape : V × B (h + e) → Fin 8 → ℕ)
  (code : ∀ t, shape (p.marked t) = g.profile m i t)

include code in
theorem enabled_iff (q : Candidate V (h + e) P.b) :
    enabled data shape q = true ↔ q ∈ Set.range (p.event P i) := by
  constructor
  · rcases q with ⟨x, ⟨j, k⟩ | k⟩
    · simp only [enabled, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨hx, hk⟩
      obtain ⟨t, rfl⟩ := (p.marks x).mp hx
      rw [code] at hk
      exact ⟨.inl ⟨t, j, ⟨k.val, hk⟩⟩, rfl⟩
    · intro h
      obtain ⟨t, rfl⟩ := (p.untouched_iff x).mp h
      exact ⟨.inr (t, k), rfl⟩
  · rintro ⟨⟨t, j, k⟩ | ⟨t, k⟩, rfl⟩
    · change ((rows (data (p.marked t).1)).control.1 (p.marked t).2 &&
        decide (k.val < shape (p.marked t) j)) = true
      simp only [Bool.and_eq_true, decide_eq_true_eq, code]
      exact ⟨(p.marks _).mpr ⟨t, rfl⟩, k.isLt⟩
    · exact (p.untouched_iff _).mpr ⟨t, rfl⟩

theorem read_event (col : Bool) (s : g.Supply m P i) :
    let q := p.event P i s
    let f := readPath nav q.1.1
    Prod.map f f (paths nav data col q) = Prod.map p.site p.site (g.contact m col s) := by
  rcases s with ⟨t, j, k⟩ | ⟨t, k⟩
  · exact Prod.ext (p.gadget col t (sixPair j).1) (p.gadget col t (sixPair j).2)
  · exact p.endpoints col t.val

variable [Fintype E]

def survivor : g.Survivors m P i ↪ Candidate V (h + e) P.b :=
  (Function.Embedding.subtype _).trans (p.event P i)

include code in
theorem survives_iff (collision : V → (Path d ℓ).obj → (Path d ℓ).obj → Bool)
    (test : ∀ v a b, collision v a b = true ↔ readPath nav v a = readPath nav v b)
    (q : Candidate V (h + e) P.b) :
    let z := paths nav data (g.layout m P i) q
    (enabled data shape q && !(collision q.1.1 z.1 z.2)) = true ↔
      q ∈ Set.range (p.survivor P i) := by
  have cross (s : g.Supply m P i) :
      let q := p.event P i s
      let z := paths nav data (g.layout m P i) q
      collision q.1.1 z.1 z.2 = false ↔
        (g.contact m (g.layout m P i) s).1 ≠ (g.contact m (g.layout m P i) s).2 := by
    have he := p.read_event P i (g.layout m P i) s
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp only [Prod.map_fst, Prod.map_snd] at h₁ h₂
    simp only [← Bool.not_eq_true, test, h₁, h₂, p.site.injective.eq_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', p.enabled_iff P i shape code]
  constructor
  · rintro ⟨⟨s, rfl⟩, hs⟩
    exact ⟨⟨s, (cross s).mp hs⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨⟨s.val, rfl⟩, (cross s.val).mpr s.property⟩

theorem pick_layout {n a : ℕ} (index : B n ≃ V × B (h + e))
    (profile : B a → Fin 8 → ℕ) (x : (Side.Input n a).obj)
    (active : ∀ j, (x j).1 = (rows (data (index j).1)).control.1 (index j).2)
    (value : ∀ t, profile (x (index.symm (p.marked t))).2 = g.profile m i t) :
    Side.pick profile x = g.layout m P i := by
  apply Side.pick_eq_side profile (g.profile m i) x (p.marked.trans index.symm.toEmbedding) _ value
  intro j
  rw [active, p.marks]
  exact exists_congr fun t => index.symm_apply_eq.symm

/-- This version allows the host index set itself to be padded. -/
theorem extract_layout {n a : ℕ} (host : V ↪ B n) (profile : B a → Fin 8 → ℕ)
    (x : B n → (Side.Tagged d h e k ℓ a).obj)
    (read : ∀ v, (x (host v)).1 = data v)
    (pad : ∀ v, v ∉ Set.range host → ∀ j, (rows (x v).1).control.1 j = false)
    (value : ∀ t, profile ((x (host (p.marked t).1)).2 (p.marked t).2) = g.profile m i t) :
    Side.pick profile (Side.extract x) = g.layout m P i := by
  let places := rowIndex n (h + e)
  let addr := (host.prodMap (.refl (B (h + e)))).trans places.symm.toEmbedding
  have hread (j : V × B (h + e)) : Side.extract x (addr j) =
      Side.clean ((rows (data j.1)).control.1 j.2, (x (host j.1)).2 j.2) := by
    change Side.collect (x (places (places.symm (host j.1, j.2))).1)
      (places (places.symm (host j.1, j.2))).2 = _
    simp only [Equiv.apply_symm_apply, Side.collect, read]
  apply Side.pick_eq_side profile (g.profile m i) _ (p.marked.trans addr)
  · intro j
    constructor
    · intro hj
      have hv : (places j).1 ∈ Set.range host := by
        by_contra hn
        exact Bool.noConfusion ((pad _ hn (places j).2).symm.trans hj)
      obtain ⟨v, hv⟩ := hv
      have he : addr (v, (places j).2) = j := places.symm_apply_eq.mpr (Prod.ext hv rfl)
      rw [← he, hread] at hj
      obtain ⟨t, ht⟩ := (p.marks _).mp hj
      exact ⟨t, (congrArg addr ht).trans he⟩
    · rintro ⟨t, rfl⟩
      rw [Function.Embedding.trans_apply, hread]
      exact (p.marks _).mpr ⟨t, rfl⟩
  · intro t
    rw [Function.Embedding.trans_apply, hread]
    simp only [Side.clean, (p.marks _).mpr ⟨t, rfl⟩, ite_true, value]

end Chart
end Unification.OmegaNetworks.Compression.Assembly.Match
end

/-! # A subround matching determined by fixed-width arrays -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
open Finset Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

abbrev rowData (c : Color (h - a)) (q : g.Colony) := Match.rows (p.records a ha g c q.1)

abbrev Matchings := Matching (gSrc a ha g) (gDst a ha g) (G.regroup a ha).ix

def Controls (m : Matchings a ha g) :=
  Rows.Controls (p.rowData a ha g m.color) (p.stubs hu a ha g).pos m

def chart (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) :
    Match.Chart (p.groupNav a) (p.records a ha g m.color) g m where
  stubs := p.stubs hu a ha g
  records := p.records_correct hu a ha g m.color
  controls := ctl
  contacts e := Prod.ext (p.nav_target hu e) rfl
  labels := p.record_label hu a ha g m.color
  site := siteCode _ _
  key _ := rfl

theorem all_colors (c : Color (h - a)) :
    ∃ m : Matchings a ha g, m.color = c ∧ p.Controls hu a ha g m := by
  let r := p.rowData a ha g c
  let b := p.stubs hu a ha g
  obtain ⟨m, hc, hh, _⟩ := Rows.controlled_matching r b.pos
    (b.represents _ _ (p.records_correct hu a ha g c)) (Fintype.card G.E) (coreBins Δ)
    (fun _ _ => card_le_univ _) (g.destinations _ _ _ (G.regroup a ha).edge)
  exact ⟨m, hc, by unfold Controls; rw [hc]; exact hh⟩

theorem matching (σ : ℝ) (hB : 0 < B') (bounds : G.Bounded Δ D B')
    (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * B' * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    ∃ m : Matchings a ha g, p.Controls hu a ha g m ∧
      (G.X : ℝ) / 4 - (L.Z + σ) ≤ u * (m.count : ℝ) := by
  let H := G.regroup a ha
  let b := p.stubs hu a ha g
  have hb := G.regroup_bounded a ha bounds
  obtain ⟨m, hc, hm⟩ := Rows.controlled_subround (gSrc a ha g) (gDst a ha g) H.ix
    (p.rowData a ha g) (fun _ => b.pos) (fun _ => b.key)
    (fun c => b.represents _ _ (p.records_correct hu a ha g c)) u B' (coreBins Δ)
    (Nat.cast_pos.mpr hu) hB.le
    (fun q t => (g.outgoing H.src H.ix u (Nat.cast_nonneg _) H.outgoing q t).trans (hb.2.2 _ _))
    (g.destinations _ _ _ H.edge)
  have hs : (2 : ℝ) ^ k * B' * Fintype.card (G.V × Cell a) ≤ σ := by
    rwa [Fintype.card_prod, card_cell]
  have hl : (∑ v, ∑ i, H.load v i) ≤ 2 * ((G.X : ℝ) + L.Z) := by
    rw [mul_add]; exact H.sum_load
  have hk : (256 : ℝ) * (coreBins Δ + 1) ≤ 2 ^ k := by exact_mod_cast hbins
  have hσ : 0 ≤ σ := (show 0 ≤ (2 : ℝ) ^ k * B' * Fintype.card (G.V × Cell a) by positivity).trans hs
  have h := bin_charge hB (by positivity) (Nat.cast_nonneg _) L.total_nonneg hσ hk hs hl g.card_bound
  have he : (u : ℝ) * Fintype.card H.E = G.X := by
    change (u : ℝ) * Fintype.card G.E = ↑(Fintype.card G.E * u)
    rw [Nat.cast_mul, mul_comm]
  refine ⟨m, hc, ?_⟩
  rw [he] at hm
  linarith only [h, hm]

def score (c : Color (h - a)) :=
  ∑ v : G.V × Cell a, (univ.filter fun i => (Match.rows (p.records a ha g c v)).control.1 i).card

theorem match_score (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) :
    p.score a ha g m.color = m.count :=
  (p.chart hu a ha g m ctl).mark_count

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Posting
end

/-! # Retaining the original ordering of exposed spans -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

def boundaryEnd (G : Diagram F x y) : slots x ⊕ slots y ↪ G.End where
  toFun := Sum.map Sum.inl Sum.inl
  inj' := by rintro (i|i) (j|j) h <;> cases h <;> rfl

omit [Field F] in
theorem station_boundary (G : Diagram F x y) (i : slots x ⊕ slots y) :
    G.station (boundaryEnd G i) = portEnd G i := by cases i <;> rfl

namespace Scheme.Presentation
variable {S : Scheme F} {r : S.format.obj} {G : Diagram F x y} (p : S.Presentation r G)

abbrev BorderSpan := {q : G.V × B S.e //
  0 < S.width r (p.vertex q.1, q.2) ∧ S.peer r (p.vertex q.1, q.2) = none}

def borderWidth (q : p.BorderSpan) := S.width r (p.vertex q.val.1, q.val.2)

abbrev BorderBit := Σ q : p.BorderSpan, Fin (p.borderWidth q)

def borderPin (b : p.BorderBit) : S.Pin r := ⟨(p.vertex b.1.val.1, b.1.val.2), b.2⟩

private theorem injective : Function.Injective p.borderPin := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  obtain ⟨hs, ht⟩ := Sigma.mk.inj he
  obtain ⟨hv, hi⟩ := Prod.mk.inj hs
  have h : i = j := Subtype.ext (Prod.ext (p.vertex.injective hv) hi)
  subst j
  exact Sigma.ext rfl ht

theorem no_peer (e : G.End) :
    S.peer r (p.toSeating.ends e).1 = none ↔ e ∈ Set.range (boundaryEnd G) := by
  rcases e with (i|j)|(i|j)
  · exact iff_of_true (p.input i) ⟨.inl i, rfl⟩
  · refine iff_of_false (by rw [(p.internal j).1]; simp) ?_
    rintro ⟨_|_, h⟩ <;> cases h
  · exact iff_of_true (p.output i) ⟨.inr i, rfl⟩
  · refine iff_of_false (by rw [(p.proper _ _ (p.internal j).1).1]; simp) ?_
    rintro ⟨_|_, h⟩ <;> cases h

private theorem side_bijection :
    ∃ e : p.BorderBit ≃ slots x ⊕ slots y, ∀ b,
      p.toSeating.ends (boundaryEnd G (e b)) = p.borderPin b := by
  have ex (b : p.BorderBit) : ∃ t, p.toSeating.ends (boundaryEnd G t) = p.borderPin b := by
    let i := p.toSeating.ends.symm (p.borderPin b)
    have hp : S.peer r (p.toSeating.ends i).1 = none := by
      rw [show p.toSeating.ends i = p.borderPin b from p.toSeating.ends.apply_symm_apply _]
      exact b.1.property.2
    obtain ⟨t, ht⟩ := (p.no_peer i).mp hp
    exact ⟨t, p.toSeating.ends.eq_symm_apply.mp ht⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      apply p.injective
      rw [← hf, ← hf, he]
    · intro i
      have cover (a : S.Pin r) (ha : S.peer r a.1 = none) : ∃ b, p.borderPin b = a := by
        obtain ⟨⟨v, n⟩, j⟩ := a
        obtain ⟨w, rfl⟩ := p.cover ⟨(v, n), j⟩
        exact ⟨⟨⟨(w, n), j.pos, ha⟩, j⟩, rfl⟩
      obtain ⟨b, hb⟩ := cover _ ((p.no_peer _).mpr ⟨i, rfl⟩)
      exact ⟨b, (boundaryEnd G).injective (p.toSeating.ends.injective ((hf b).trans hb))⟩
  exact ⟨Equiv.ofBijective f bij, hf⟩

def exteriorBits : p.BorderBit ≃ slots x ⊕ slots y := p.side_bijection.choose

theorem border_pin (b : p.BorderBit) :
    p.toSeating.ends (boundaryEnd G (p.exteriorBits b)) = p.borderPin b :=
  p.side_bijection.choose_spec b

theorem border_station (b : p.BorderBit) : portEnd G (p.exteriorBits b) = b.1.val.1 := by
  have he (i : G.End) : p.vertex (G.station i) = (p.toSeating.ends i).1.1 := by
    obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
    rw [G.station_port, p.toSeating.ends_at]
    rfl
  apply p.vertex.injective
  rw [← station_boundary, he, p.border_pin]
  rfl

end Scheme.Presentation
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Anchors for a local history

Slots of an old table, a matched gadget or an unmatched equality
constraint are identified before the contraction. This lets a
short description name slots by bundle and offset.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround
open Packing Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)

abbrev before := G.expanded (g.expansion m P s hz) i

abbrev cluster :=
  (before g m P s hz i).partition (Sum.elim (g.assign m P s i) (g.locate m (g.layout m P i)))

def old : G.End → (before g m P s hz i).End
  | .inl t => .inl (t.map id Sum.inl)
  | .inr t => .inr (t.map id (fun e => .inr (.inl e)))

def left (e : G.E) : (before g m P s hz i).End := .inr (.inr (.inl e))
def right (e : G.E) : (before g m P s hz i).End := .inl (.inr (.inr (.inl e)))

def supply (v : g.Parties m) (j : g.Supply m P i × Fin z) : (before g m P s hz i).End :=
  if (g.supplies m j.1).1 = v then .inl (.inr (.inr (.inr j))) else .inr (.inr (.inr (.inr j)))

variable (w : Bit (cluster g m P s hz i) → Bool)

abbrev read := w ∘ address (cluster g m P s hz i)

theorem old_factor (v : G.V) :
    factor (cluster g m P s hz i) (.inl v) w =
      Transcript.sample (G.table v) (read g m P s hz i w ∘ old g m P s hz i ∘ named G v) := by
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry Diagram.weight Transcript.sample
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext t
  · change Sum.elim _ _ (G.src ⟨v, t⟩) = read g m P s hz i w (old g m P s hz i (.inl (G.src ⟨v, t⟩)))
    cases G.src ⟨v, t⟩ <;> rfl
  · change Sum.elim _ _ (G.dst ⟨v, t⟩) = read g m P s hz i w (old g m P s hz i (.inr (G.dst ⟨v, t⟩)))
    cases G.dst ⟨v, t⟩ <;> rfl

theorem new_factor (v : g.Parties m) :
    factor (cluster g m P s hz i) (.inr v) w =
      (g.expansion m P s hz).entry i v (read g m P s hz i w ∘ left g m P s hz i)
        (read g m P s hz i w ∘ right g m P s hz i) (read g m P s hz i w ∘ supply g m P s hz i v) := by
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry
  apply congrArg ((g.expansion m P s hz).entry i v (read g m P s hz i w ∘ left g m P s hz i)
    (read g m P s hz i w ∘ right g m P s hz i))
  funext j
  unfold supply
  simp only [Function.comp_apply]
  split_ifs <;> rfl

def original (e : m.items) (q : Fin 2 × Fin (P.b * z)) :=
  s.bits.symm (m.pairEdge (e, q.1), q.2)

def inserted (e : m.items) (r : Σ j : Fin 8, Fin ((i e).2.1 j * z)) : g.Supply m P i × Fin z :=
  (.inl ⟨e, r.1, (finProdFinEquiv.symm r.2).1⟩, (finProdFinEquiv.symm r.2).2)

theorem paired_factor (e : m.items) (j : Fin 6) :
    factor (cluster g m P s hz i) (.inr (.inl ⟨e, j⟩)) w =
      (P.packet z hz).rule.entry (i e) j
        (read g m P s hz i w ∘ left g m P s hz i ∘ original g m P s e)
        (read g m P s hz i w ∘ right g m P s hz i ∘ original g m P s e)
        (read g m P s hz i w ∘ supply g m P s hz i (.inl ⟨e, j⟩) ∘ inserted g m P i e) := by
  rw [new_factor, g.expansion_pair]
  rfl

def carry (r : m.unpaired × Fin (P.b * z)) : g.Supply m P i × Fin z :=
  (.inr (r.1, (finProdFinEquiv.symm r.2).1), (finProdFinEquiv.symm r.2).2)

theorem unpaired_factor (v : V × Cell h) :
    factor (cluster g m P s hz i) (.inr (.inr v)) w =
      Spectral.Packet.checkAt F (fun r : m.unpaired × Fin (P.b * z) => (src r.1, ix r.1)) v
        (fun r => read g m P s hz i w (left g m P s hz i (s.bits.symm (r.1, r.2))))
        (read g m P s hz i w ∘ supply g m P s hz i (.inr v) ∘ carry g m P i) *
      Spectral.Packet.checkAt F (fun r : m.unpaired × Fin (P.b * z) => (dst r.1, ix r.1)) v
        (fun r => read g m P s hz i w (right g m P s hz i (s.bits.symm (r.1, r.2))))
        (read g m P s hz i w ∘ supply g m P s hz i (.inr v) ∘ carry g m P i) := by
  rw [new_factor, g.expansion_single]
  rfl

theorem unpaired_idle (v : V × Cell h) (hs : ∀ e : m.unpaired, (src e, ix e) ≠ v)
    (ht : ∀ e : m.unpaired, (dst e, ix e) ≠ v) :
    factor (cluster g m P s hz i) (.inr (.inr v)) w = 1 := by
  rw [unpaired_factor]
  simp [Spectral.Packet.checkAt, hs, ht]

end Unification.OmegaNetworks.Compression.Assembly.History.Subround
end

/-!
# Hidden spans of a wire-saving subround

The two halves of each old bundle are internal at their own station.
A supply bundle is internal only if its two parties have merged.
Both kinds retain their original offset ordering.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround

open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)

abbrev Segment := E ⊕ E ⊕ g.Supply m P i

def segmentWidth (z : ℕ) : Segment g m P i → ℕ
  | .inl _ | .inr (.inl _) => P.b * z
  | .inr (.inr _) => z

def ends : Segment g m P i → Site V h × Site V h
  | .inl e => let v := g.route m (g.layout m P i) (src e) (ix e); (v, v)
  | .inr (.inl e) => let v := g.route m (g.layout m P i) (dst e) (ix e); (v, v)
  | .inr (.inr e) => g.contact m (g.layout m P i) e

def segmentBits : (Σ j, Fin (segmentWidth g m P i z j)) ≃ (before g m P s hz i).E :=
  let e := (Equiv.sigmaEquivProd E (Fin (P.b * z))).trans s.bits.symm
  (Equiv.sumSigmaDistrib _).trans (e.sumCongr
    ((Equiv.sumSigmaDistrib _).trans (e.sumCongr (Equiv.sigmaEquivProd _ (Fin z)))))

theorem endpoints (j : Σ q, Fin (segmentWidth g m P i z q)) :
    let D := before g m P s hz i
    let H := cluster g m P s hz i
    let e := segmentBits g m P s hz i j
    (H.owner (D.source e), H.owner (D.target e)) = ends g m P i j.1 := by
  let col := g.layout m P i
  have old (e : E × Fin (P.b * z)) :
      g.assign m P s i (G.source (s.bits.symm e)) = g.route m col (src e.1) (ix e.1) ∧
      g.assign m P s i (G.target (s.bits.symm e)) = g.route m col (dst e.1) (ix e.1) := by
    simp only [Grouping.assign, s.left, s.right, Equiv.apply_symm_apply, col, and_self]
  rcases j with ⟨j|j|j, t⟩
  · let e : E × Fin (P.b * z) := (j, t)
    change (g.assign m P s i (G.source (s.bits.symm e)),
      g.locate m col (g.demand m (s.bits (s.bits.symm e))).1) = _
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (old e).1 (congrArg Prod.fst (g.locate_demand m col e))
  · let e : E × Fin (P.b * z) := (j, t)
    change (g.locate m col (g.demand m (s.bits (s.bits.symm e))).2,
      g.assign m P s i (G.target (s.bits.symm e))) = _
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (congrArg Prod.snd (g.locate_demand m col e)) (old e).2
  · exact g.locate_supply m col j

abbrev Hidden (v : Site V h) := {q : Segment g m P i // ends g m P i q = (v, v)}

def hiddenBits (v : Site V h) :
    (Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) ≃
      (cluster g m P s hz i).hidden v := by
  let D := before g m P s hz i
  let H := cluster g m P s hz i
  let E := segmentBits g m P s hz i
  let f (j : Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) := E ⟨j.1.val, j.2⟩
  have he (j : Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) :
      H.owner (D.source (f j)) = v ∧ H.owner (D.target (f j)) = v :=
    Prod.mk.inj ((endpoints g m P s hz i _).trans j.1.property)
  refine Equiv.ofBijective (fun j => ⟨⟨f j, (he j).1.trans (he j).2.symm⟩, (he j).1⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨q, hq⟩, t⟩ ⟨⟨r, hr⟩, u⟩ hh
    have eq := E.injective (congrArg (fun x => x.val.val) hh)
    cases eq
    rfl
  · rintro ⟨⟨j, hj⟩, hv⟩
    obtain ⟨⟨q, t⟩, rfl⟩ := E.surjective j
    have ht : ends g m P i q = (v, v) :=
      (endpoints g m P s hz i ⟨q, t⟩).symm.trans (Prod.ext hv (hj.symm.trans hv))
    exact ⟨⟨⟨q, ht⟩, t⟩, rfl⟩

end Unification.OmegaNetworks.Compression.Assembly.History.Subround
end

/-!
# Exposed spans of a contracted station

A surviving unit supplies one new span at each end. The old exterior
spans keep all their own offsets. These are exactly the arguments of
the new station, up to reordering.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Subround

open Packing
open scoped Classical

def endIndex {F : Type} {a b : Wire} (G : Diagram F a b) :
    (slots a ⊕ slots b) ⊕ (G.E × Bool) ≃ G.End where
  toFun
    | .inl p => boundaryEnd G p
    | .inr (e, t) => cond t (.inr (.inr e)) (.inl (.inr e))
  invFun
    | .inl (.inl p) => .inl (.inl p)
    | .inr (.inl p) => .inl (.inr p)
    | .inl (.inr e) => .inr (e, false)
    | .inr (.inr e) => .inr (e, true)
  left_inv := by rintro ((_|_)|⟨_, _|_⟩) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)

abbrev Face := p.BorderSpan ⊕ (g.Survivors m P i × Bool)

def visibleWidth (z : ℕ) : Face g m P i p → ℕ := Sum.elim p.borderWidth (fun _ => z)

def whereAt : Face g m P i p → Site V h
  | .inl q => g.assign m P s i q.val.1
  | .inr (e, t) => cond t (g.ends' m P i e).2 (g.ends' m P i e).1

def faceBits : (Σ q, Fin (visibleWidth g m P i p z q)) ≃ (g.contract m P s hz i).End :=
  let swap : (g.Survivors m P i × Bool) × Fin z ≃ (g.Survivors m P i × Fin z) × Bool :=
    ⟨fun q => ((q.1.1, q.2), q.1.2), fun q => ((q.1.1, q.2), q.1.2), fun _ => rfl, fun _ => rfl⟩
  let cut := ((Equiv.sigmaEquivProd _ _).trans swap).trans
    ((g.remaining m P s hz i).prodCongr (Equiv.refl Bool))
  ((Equiv.sumSigmaDistrib _).trans (p.exteriorBits.sumCongr cut)).trans (endIndex _)

theorem face_location (q : Σ j, Fin (visibleWidth g m P i p z j)) :
    (g.contract m P s hz i).station (faceBits g m P s hz i p q) = whereAt g m P s i p q.1 := by
  rcases q with ⟨q|⟨e, t⟩, j⟩
  · let b : p.BorderBit := ⟨q, j⟩
    have he (b : slots a ⊕ slots _) :
        (g.contract m P s hz i).station (boundaryEnd _ b) = g.assign m P s i (portEnd G b) := by
      cases b <;> rfl
    exact (he (p.exteriorBits b)).trans (congrArg _ (p.border_station b))
  · have he := g.contact_contract m P s hz i (e, j)
    cases t
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he

abbrev Visible (v : Site V h) := {q : Face g m P i p // whereAt g m P s i p q = v}

def visibleBits (v : Site V h) :
    (Σ q : Visible g m P s i p v, Fin (visibleWidth g m P i p z q.val)) ≃
      (g.contract m P s hz i).Port v := by
  let D := g.contract m P s hz i
  let e := faceBits g m P s hz i p
  let f (j : Σ q : Visible g m P s i p v, Fin (visibleWidth g m P i p z q.val)) :
      {q : D.End // D.station q = v} :=
    ⟨e ⟨j.1.val, j.2⟩, (face_location g m P s hz i p _).trans j.1.property⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).trans (D.incident v).symm
  · rintro ⟨⟨q, hq⟩, t⟩ ⟨⟨r, hr⟩, u⟩ hh
    have eq := e.injective (congrArg Subtype.val hh)
    cases eq
    rfl
  · rintro ⟨j, hj⟩
    obtain ⟨⟨q, t⟩, rfl⟩ := e.surjective j
    have hq := (face_location g m P s hz i p ⟨q, t⟩).symm.trans hj
    exact ⟨⟨⟨q, hq⟩, t⟩, rfl⟩

theorem visible_pin (v : Site V h) (j : Σ q : Visible g m P s i p v,
    Fin (visibleWidth g m P i p z q.val)) :
    named (g.contract m P s hz i) v (visibleBits g m P s hz i p v j) =
      faceBits g m P s hz i p ⟨j.1.val, j.2⟩ := by
  let D := g.contract m P s hz i
  change ((D.incident v) ((D.incident v).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end Unification.OmegaNetworks.Compression.Assembly.History.Subround
end

/-! # Positive occurrences contain a whole unit or a full tether span -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet
open Finset
open scoped Classical

variable {T F : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)

theorem parallel_le_tether (i : slots x ⊕ slots y) : G.parallelBits i ≤ G.tetherLoad (G.far i) := by
  let _ : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  apply (Nat.cast_le (α := ℝ)).mp
  rw [tetherLoad, port_load]
  change (G.parallelBits i : ℝ) ≤ push G.far (fun _ => 1) (G.far i)
  simp only [parallelBits, Fintype.card_subtype, push, sum_boole, Nat.cast_le]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.2

theorem incident_floor [Fintype T] (p : G.V × Cell h) (i : G.E)
    (hi : (G.pair i).1 = p ∨ (G.pair i).2 = p) : (u : ℝ) ≤ G.load p.1 p.2 := by
  have hd : 1 ≤ degree G.pair p := by
    rw [degree_sum]
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    rcases hi with hi|hi <;> simp [arityCost, hi]
  have hh : (u : ℝ) ≤ (degree G.pair p : ℝ) * u :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd)
  exact hh.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _))

theorem station_floor [Fintype T] (contacts : ∀ i, u ≤ G.tetherLoad (G.far i))
    (v : G.diagram.V) (hv : 0 < G.diagram.arity v) :
    (u : ℝ) ≤ G.load (G.units.place v).1 (G.units.place v).2 := by
  let p := G.units.place v
  have port (i : slots x ⊕ slots y) (hi : portEnd G.diagram i = v) :
      (u : ℝ) ≤ G.load p.1 p.2 := by
    have hs : G.far i = p := congrArg G.units.place hi
    have hh := contacts i
    rw [hs] at hh
    exact (Nat.cast_le.mpr hh).trans
      ((le_add_of_nonneg_right (by positivity)).trans (G.core_le_load _ _))
  rw [← G.diagram.degree] at hv
  obtain ⟨⟨q, hq⟩⟩ := Fintype.card_pos_iff.mp hv
  rcases q with (i|e)|(i|e)
  · exact port (.inl i) hq
  · exact G.incident_floor p _ (.inl ((G.units.left e).symm.trans (congrArg G.units.place hq)))
  · exact port (.inr i) hq
  · exact G.incident_floor p _ (.inr ((G.units.right e).symm.trans (congrArg G.units.place hq)))

end Unification.OmegaNetworks.Compression.Packing.HostNet
end

/-!
# Counting the active atoms at a contracted station

A nonempty old station and an unmatched equality constraint each
consume at least one unit of the old load. Each role of a matched
gadget charges to a distinct wire incidence. Scalar stations may
instead be evaluated when their last port is removed.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet
open Finset
open scoped Classical

private theorem sum_embedding {A B : Type} [Fintype A] [Fintype B]
    (e : A ↪ B) (f : B → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (e i) ≤ ∑ i, f i := by
  rw [← sum_map univ e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)
  {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix)

abbrev Atom := G.diagram.V ⊕ g.Parties m

def live : G.Atom g m → Prop
  | .inl v => 0 < G.diagram.arity v
  | .inr (.inl _) => True
  | .inr (.inr p) => ∃ i : m.unpaired, (G.pair i.val).1 = p ∨ (G.pair i.val).2 = p

def receipt (col : Bool) : G.Atom g m → G.V × Cell h
  | .inl v => G.units.place v
  | .inr (.inl q) => g.rep m col q.1 q.2
  | .inr (.inr p) => p

def anchor (col : Bool) (i : G.Atom g m) :=
  let p := G.receipt g m col i
  g.route m col p.1 p.2

def roleCode (col : Bool) : Fin 6 → Fin 2 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true),
    if col then (1, true) else (0, false), if col then (0, true) else (1, true)]

def via (col : Bool) (j : Fin 6) : m.items ↪ G.E where
  toFun i := m.pairEdge (i, (roleCode col j).1)
  inj' _ _ h := (Prod.mk.inj (m.pairEdge.injective h)).1

theorem role (col : Bool) (j : Fin 6) (i : m.items) :
    g.rep m col i j = cond (roleCode col j).2 (G.pair (G.via g m col j i)).2
      (G.pair (G.via g m col j i)).1 := by
  fin_cases j <;> cases col <;> rfl

def receipts (col : Bool) (z : Site G.V h) :=
  univ.filter fun i => G.live g m i ∧ G.anchor g m col i = z

theorem receipts_bound (contacts : ∀ i, u ≤ G.tetherLoad (G.far i))
    (one : Function.Injective G.units.place) (hB : 0 ≤ B) (col : Bool) (z : Site G.V h) :
    (G.receipts g m col z).card * (u : ℝ) ≤ 8 * (near G.C Δ z).card * ((2 : ℝ) ^ k * B) := by
  let f (t : G.V × Cell h) := g.route m col t.1 t.2
  let load t := if f t = z then G.load t.1 t.2 else 0
  let hit t := if f t = z then (u : ℝ) else 0
  let value (i : G.Atom g m) := if G.live g m i then hit (G.receipt g m col i) else 0
  have h₀ t : 0 ≤ load t := by unfold load; split_ifs <;> first | exact G.load_nonneg _ _ | rfl
  have h₁ t : 0 ≤ hit t := by unfold hit; split_ifs <;> positivity
  have hl t (ht : (u : ℝ) ≤ G.load t.1 t.2) : hit t ≤ load t := by
    unfold hit load; split_ifs <;> first | exact ht | rfl
  have old : ∑ v, value (.inl v) ≤ ∑ t, load t := by
    refine le_trans ?_ (sum_embedding ⟨G.units.place, one⟩ load h₀)
    apply sum_le_sum
    intro v _
    unfold value
    split_ifs with hv
    · exact hl _ (G.station_floor contacts v hv)
    · exact h₀ _
  have check : ∑ t, value (.inr (.inr t)) ≤ ∑ t, load t := by
    apply sum_le_sum
    intro t _
    unfold value
    split_ifs with ht
    · obtain ⟨e, he⟩ := ht
      exact hl _ (G.incident_floor _ _ he)
    · exact h₀ _
  let endpt (p : G.E × Bool) := cond p.2 (G.pair p.1).2 (G.pair p.1).1
  have all : ∑ i, hit (endpt i) ≤ ∑ t, load t := by
    have hb t : push endpt (fun _ => (u : ℝ)) t ≤ G.load t.1 t.2 := by
      rw [show push endpt _ t = degree G.pair t * (u : ℝ) from
        (degree_push (fun i s => endpt (i, s)) u t).symm]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
    unfold hit load
    rw [← test_push endpt (fun _ => (u : ℝ)) (fun t => f t = z)]
    exact sum_le_sum fun t _ => by split_ifs <;> first | exact hb t | rfl
  have gadget (j : Fin 6) : ∑ i, value (.inr (.inl ⟨i, j⟩)) ≤ ∑ t, load t := by
    let e := G.via g m col j
    let s := (roleCode col j).2
    have he := G.role g m col j
    let q : m.items ↪ G.E × Bool := ⟨fun i => (e i, s), fun _ _ eq => e.injective (Prod.mk.inj eq).1⟩
    refine le_trans ?_ ((sum_embedding q (fun i => hit (endpt i)) (fun i => h₁ _)).trans all)
    exact sum_le_sum fun i _ => by simp only [value, live, ite_true, receipt, he]; exact le_rfl
  have hsum : (∑ i, value i) ≤ 8 * (∑ t, load t) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, sum_comm]
    have hh := sum_le_sum (s := univ) (fun j _ => gadget j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hh
    linarith only [old, check, hh]
  have eq : (G.receipts g m col z).card * (u : ℝ) = ∑ i, value i := by
    simp only [receipts, ← nsmul_eq_mul, ← sum_const, sum_filter, ite_and]
    rfl
  rw [eq, mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_left (g.route_load m G.cs G.sub G.edge G.load_nonneg hB col z)
    (by norm_num))

end Unification.OmegaNetworks.Compression.Packing.HostNet
end

/-! # Short names for wire ends across adjacent host positions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ}

/-- The short names at a core occurrence need not be unique elsewhere. -/
structure Navigation (G : HostNet F L h u) (d w : ℕ) where
  one : Function.Injective G.units.place
  stub : G.E → Bool → B w
  separate : ∀ i j b, Scheme.side G i b = Scheme.side G j b → G.ix i = G.ix j →
    stub i b = stub j b → i = j
  slot : G.V → G.V → B d
  nav : G.V → B d → G.V
  back : ∀ i, nav (G.dst i) (slot (G.dst i) (G.src i)) = G.src i

namespace Scheme.Posting
variable [Field F] {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u)

include hu

theorem return_target (i : G.E) :
    (r (p.host (G.dst i))).1 (p.index (G.dst i) (G.src i)) = p.host (G.src i) := by
  let t : Fin u := ⟨0, hu⟩
  have he := (p.internal (G.units.bits.symm (i, t))).1
  change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
    some (p.toSeating.ends (endBit G i true t)).1 at he
  rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1] at he
  have ht := (p.proper _ _ he).1
  rw [peer, p.link] at ht
  exact congrArg (fun q : S.Span => q.1.1) (Option.some.inj ht)

theorem return_nav (i : G.E) : p.nav (G.dst i) (p.index (G.dst i) (G.src i)) = G.src i := by
  have hh : ∃ w, p.host w = (r (p.host (G.dst i))).1 (p.index (G.dst i) (G.src i)) :=
    ⟨G.src i, (p.return_target hu i).symm⟩
  rw [nav, dite_eq_left hh]
  exact p.host.injective (hh.choose_spec.trans (p.return_target hu i))

theorem stub_unique (i j : G.E) (b : Bool) (hs : side G i b = side G j b)
    (hb : G.ix i = G.ix j) (he : p.stub i b = p.stub j b) : i = j := by
  have eq : p.span i b = p.span j b := by simp only [span, spanAt, hs, hb, he]
  cases b
  · exact p.distinct hu eq
  · let t : Fin u := ⟨0, hu⟩
    have peer (i : G.E) : S.peer r (p.span i true) = some (p.span i false) := by
      have he := (p.internal (G.units.bits.symm (i, t))).1
      change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
        some (p.toSeating.ends (endBit G i true t)).1 at he
      rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1] at he
      exact (p.proper _ _ he).1
    exact p.distinct hu (Option.some.inj ((peer i).symm.trans ((congrArg _ eq).trans (peer j))))

def navigation (a : ℕ) (ha : a ≤ h) : Navigation (G.regroup a ha) S.d S.e where
  one v w eq := by
    have ht := (splitAddr G.V a ha).injective eq
    apply p.vertex.injective
    change G.diagram.V at v w
    rw [p.vertex_eq, p.vertex_eq, ht]
  stub := p.stub
  separate i j b hv hx he := by
    have ht : (side G i b, ancestor ha (G.ix i)) = (side G j b, ancestor ha (G.ix j)) := by
      cases b <;> exact hv
    exact p.stub_unique hu _ _ b (Prod.mk.inj ht).1
      ((splitCell a ha).injective (Prod.ext (Prod.mk.inj ht).2 hx)) he
  slot v w := p.index v.1 w.1
  nav := p.groupNav a
  back i := Prod.ext (p.return_nav hu i) rfl

end Scheme.Posting
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Local identifiers inside a contracted cell

An atom is specified by a reverse hop to the occurrence that paid for
it, its block, and either a station tag, a gadget role and stub, or
an equality tag. The same short names can be reused at other cells.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Navigation
open Coloring Packing HostNet
open scoped Classical

abbrev Role (w : ℕ) := Unit ⊕ (B w × Fin 6) ⊕ Unit
abbrev AtomKey (d w h : ℕ) := (Option (B d) × B h) × Role w

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def reverse (v v' : G.V) : Option (B d) :=
  if v = v' then none else some (p.slot v v')

def recover (v : G.V) (i : Option (B d)) := i.elim v (p.nav v)

theorem recover_reverse (v : G.V) (b : Cell h) :
    let z := (g.route m col v b).1
    p.recover z (p.reverse z v) = v := by
  rcases g.route_cases m col v b with he | ⟨i, hi, _, hs, ht⟩
  · rw [he]
    change p.recover v (p.reverse v v) = v
    simp [reverse, recover]
  · have hh : G.src (m.mate i) = v := congrArg Prod.fst hs
    rw [ht, ← hh]
    change p.recover (G.dst (m.mate i)) (p.reverse (G.dst (m.mate i)) (G.src (m.mate i))) = _
    unfold reverse
    split_ifs with eq
    · exact eq
    · exact p.back _

def role : G.Atom g m → Role w
  | .inl _ => .inl ()
  | .inr (.inl i) => .inr (.inl (p.stub (G.via g m col i.2 i.1) (roleCode col i.2).2, i.2))
  | .inr (.inr _) => .inr (.inr ())

def atomKey (i : G.Atom g m) : AtomKey d w h :=
  let origin := G.receipt g m col i
  let toSite := G.anchor g m col i
  ((p.reverse toSite.1 origin.1, cellIndex h origin.2), p.role g m col i)

theorem atom_unique {i j : G.Atom g m} (ha : G.anchor g m col i = G.anchor g m col j)
    (hk : p.atomKey g m col i = p.atomKey g m col j) : i = j := by
  obtain ⟨hc, hr⟩ := Prod.mk.inj hk
  obtain ⟨hv, hb⟩ := Prod.mk.inj hc
  have hrec (i : G.Atom g m) : p.recover (G.anchor g m col i).1
      (p.reverse (G.anchor g m col i).1 (G.receipt g m col i).1) = (G.receipt g m col i).1 :=
    p.recover_reverse g m col _ _
  have hs : G.receipt g m col i = G.receipt g m col j := by
    refine Prod.ext ?_ ((cellIndex h).injective hb)
    rw [← hrec i, ← hrec j, hv, ha]
  rcases i with i|⟨i, a⟩|i <;> rcases j with j|⟨j, b⟩|j <;>
    simp only [role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · exact congrArg Sum.inl (p.one hs)
  · obtain ⟨ht, rfl⟩ := hr
    have hd (t : m.items) : g.rep m col t a =
        (Scheme.side G (G.via g m col a t) (roleCode col a).2, G.ix (G.via g m col a t)) := by
      rw [G.role]
      cases (roleCode col a).2 <;> rfl
    change g.rep m col i a = g.rep m col j a at hs
    rw [hd, hd] at hs
    have he := p.separate _ _ _ (Prod.mk.inj hs).1 (Prod.mk.inj hs).2 ht
    rw [(G.via g m col a).injective he]
  · exact congrArg (fun v => Sum.inr (Sum.inr v)) hs

def atomNames (z : Site G.V h) : ↥(G.receipts g m col z) ↪ AtomKey d w h where
  toFun i := p.atomKey g m col i.val
  inj' i j he := Subtype.ext (p.atom_unique g m col
    ((Finset.mem_filter.mp i.property).2.2.trans (Finset.mem_filter.mp j.property).2.2.symm) he)

end Unification.OmegaNetworks.Compression.Assembly.Navigation
end

/-! # Short local names for incident and hidden spans -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Navigation
open Coloring Packing HostNet History.Subround Spectral.Tensor

abbrev StubKey (d w h : ℕ) := (AtomKey d w h × Bool) × B w
abbrev SupplyKey (d w h b : ℕ) :=
  Bool × ((AtomKey d w h × Fin 8 × Fin (4 * b)) ⊕ (StubKey d w h × Fin b))
abbrev SpanKey (d w h b : ℕ) := StubKey d w h ⊕ SupplyKey d w h b

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def stubAtom (e : G.E) (b : Bool) : G.Atom g m := .inr (.inr (Scheme.side G e b, G.ix e))

def stubKey (e : G.E) (b : Bool) : StubKey d w h :=
  ((p.atomKey g m col (stubAtom g m e b), b), p.stub e b)

theorem stub_unique {e f : G.E} {a b : Bool}
    (hs : G.anchor g m col (stubAtom g m e a) = G.anchor g m col (stubAtom g m f b))
    (he : p.stubKey g m col e a = p.stubKey g m col f b) : (e, a) = (f, b) := by
  obtain ⟨he, ht⟩ := Prod.mk.inj he
  obtain ⟨he, rfl⟩ := Prod.mk.inj he
  have hv := p.atom_unique g m col hs he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hv))
  rw [p.separate e f _ h₁ h₂ ht]

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def supplyAtom (e : g.Supply m P i) (b : Bool) : G.Atom g m :=
  .inr (cond b (g.supplies m e).2 (g.supplies m e).1)

theorem supply_anchor (e : g.Supply m P i) (b : Bool) :
    G.anchor g m col (supplyAtom g m P i e b) =
      cond b (g.contact m col e).2 (g.contact m col e).1 := by
  cases b <;> rcases e with ⟨t, j, k⟩ | ⟨z, k⟩ <;> rfl

private theorem profile_bound (e : m.items) (j : Fin 8) : g.profile m i e j ≤ 4 * P.b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (P.cost _ (i e).2.property).le

def supplyKey (e : g.Supply m P i) (b : Bool) : SupplyKey d w h P.b :=
  (b, match e with
    | .inl ⟨t, j, k⟩ => .inl (p.atomKey g m col (supplyAtom g m P i (.inl ⟨t, j, k⟩) b),
        j, k.castLE (profile_bound g m P i t j))
    | .inr (e, k) => .inr (p.stubKey g m col e.val b, k))

theorem supply_unique {e f : g.Supply m P i} {a b : Bool}
    (hs : G.anchor g m col (supplyAtom g m P i e a) =
      G.anchor g m col (supplyAtom g m P i f b))
    (he : p.supplyKey g m col P i e a = p.supplyKey g m col P i f b) : (e, a) = (f, b) := by
  obtain ⟨rfl, he⟩ := Prod.mk.inj he
  rcases e with ⟨r, j, k⟩ | ⟨r, k⟩ <;> rcases f with ⟨t, j', k'⟩ | ⟨t, k'⟩
  · obtain ⟨ha, hj⟩ := Prod.mk.inj (Sum.inl.inj he)
    have ht := p.atom_unique g m col hs ha
    have hrt : r = t := by
      cases a <;> exact congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj ht))
    subst t
    obtain ⟨rfl, hk⟩ := Prod.mk.inj hj
    have hkk : k = k' := Fin.ext (congrArg (fun j : Fin (4 * P.b) => j.val) hk)
    subst k'
    rfl
  · cases he
  · cases he
  · obtain ⟨ha, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
    have hh : G.anchor g m col (stubAtom g m r.val a) =
        G.anchor g m col (stubAtom g m t.val a) := by cases a <;> exact hs
    have hrt : r = t := Subtype.ext (Prod.mk.inj (p.stub_unique g m col hh ha)).1
    subst t
    rfl

def hiddenKey : Segment g m P i → SpanKey d w h P.b
  | .inl e => .inl (p.stubKey g m (g.layout m P i) e false)
  | .inr (.inl e) => .inl (p.stubKey g m (g.layout m P i) e true)
  | .inr (.inr e) => .inr (p.supplyKey g m (g.layout m P i) P i e false)

def hiddenNames (v : Site G.V h) : Hidden g m P i v ↪ SpanKey d w h P.b where
  toFun e := p.hiddenKey g m P i e.val
  inj' := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ hk
    have hs := congrArg Prod.fst (he.trans hf.symm)
    apply Subtype.ext
    change e = f
    let col := g.layout m P i
    rcases e with e|e|e <;> rcases f with f|f|f
    · rw [(Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := false) (b := false) hs
        (Sum.inl.inj hk))).1]
    · have h := (Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := false) (b := true) hs
        (Sum.inl.inj hk))).2
      cases h
    · cases hk
    · have h := (Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := true) (b := false) hs
        (Sum.inl.inj hk))).2
      cases h
    · rw [(Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := true) (b := true) hs
        (Sum.inl.inj hk))).1]
    · cases hk
    · cases hk
    · cases hk
    · have hr : G.anchor g m col (supplyAtom g m P i e false) =
          G.anchor g m col (supplyAtom g m P i f false) := by
        rw [supply_anchor, supply_anchor]
        exact hs
      rw [(Prod.mk.inj (p.supply_unique g m col P i hr (Sum.inr.inj hk))).1]

end Unification.OmegaNetworks.Compression.Assembly.Navigation
end

/-! # Naming and counting output spans in a local record -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing HostNet History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
    (P : Gadget F) (G : HostNet F L h (P.b * z))
    {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
    (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
    {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
    (v : Site G.V h)

namespace Navigation

variable (q : Navigation G d S.e)

def faceKey : Face g m P i p → SpanKey d S.e h P.b
  | .inl e => .inl ((q.atomKey g m (g.layout m P i) (.inl e.val.1), false), e.val.2)
  | .inr (e, t) => .inr (q.supplyKey g m (g.layout m P i) P i e.val t)

def visibleNames : Visible g m P G.units i p v ↪ SpanKey d S.e h P.b where
  toFun e := faceKey P G g m i p q e.val
  inj' := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ hkey
    apply Subtype.ext
    change e = f
    let col := g.layout m P i
    rcases e with e|⟨e, a⟩ <;> rcases f with f|⟨f, b⟩
    · obtain ⟨hk, hl⟩ := Prod.mk.inj (Sum.inl.inj hkey)
      have ha : G.anchor g m col (.inl e.val.1) = G.anchor g m col (.inl f.val.1) := he.trans hf.symm
      have h := q.atom_unique g m col ha (Prod.mk.inj hk).1
      exact congrArg Sum.inl (Subtype.ext (Prod.ext (Sum.inl.inj h) hl))
    · cases hkey
    · cases hkey
    · have ha : G.anchor g m col (supplyAtom g m P i e.val a) =
          G.anchor g m col (supplyAtom g m P i f.val b) := by
        rw [supply_anchor, supply_anchor]
        exact he.trans hf.symm
      obtain ⟨hh, rfl⟩ := Prod.mk.inj (q.supply_unique g m col P i ha (Sum.inr.inj hkey))
      rw [Subtype.ext hh]

end Navigation

namespace History.Subround

theorem visible_bound (hz : 0 < z) (hB : 0 ≤ B') (hw : ∀ q, z ≤ p.borderWidth q) :
    Fintype.card (Visible g m P G.units i p v) * (z : ℝ) ≤ 9 * (near G.C Δ v).card * ((2 : ℝ) ^ k * B') := by
  let A := Visible g m P G.units i p v
  let C := g.contract m P G.units hz i
  have hlen (q : A) : z ≤ visibleWidth g m P i p z q.val := by
    rcases q with ⟨q|q, _⟩
    · exact hw q
    · exact le_rfl
  have he : Fintype.card A * z ≤ C.arity v := by
    have eq := Fintype.card_congr (visibleBits g m P G.units hz i p v)
    simp only [Fintype.card_sigma, Fintype.card_fin, Diagram.Port, Fintype.card_sum, card_slots] at eq
    have := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hlen q)
    rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at this
    exact this.trans_eq eq
  have hi (t : G.V × Cell h) : (P.b * z : ℕ) * (degree G.pair t : ℝ) ≤ G.load t.1 t.2 := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
  have ho (t : G.V × Cell h) : (exterior G.diagram G.units.place t : ℝ) ≤ G.load t.1 t.2 :=
    (le_add_of_nonneg_right (by positivity)).trans (G.core_le_load _ _)
  refine le_trans ?_ (g.load_contract m P G.units hz G.cs G.sub G.edge G.load_nonneg hB hi ho i v)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr he

end History.Subround
end Unification.OmegaNetworks.Compression.Assembly
end
