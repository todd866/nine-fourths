-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardObserved

/-!
# Local movement of thin occurrences

The column contraction moves a whole occurrence to its matched
destination if any of its outgoing rows is selected. Select one
such row from the padded array and recover the destination from
the thick mate. The row contraction leaves all occurrences in place.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match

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
end Unification.OmegaNetworks.Assembly.Match
end

/-!
# Short addresses for contracted sites

A moved station specifies a neighbor index and a colony label. From the
source of an original edge, both of its new endpoint addresses are at
most two local hops away. All six gadget parties use these same addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match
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

end Unification.OmegaNetworks.Assembly.Match
end

/-! # Computing the local movement record without long addresses -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match
open Coloring

variable (F : Type) [Field F] {d h e k ℓ t : ℕ}

private theorem unpack (A : Format) (ha : A.width ≤ t) :
    Cheap F 0 t (.addr A.width) A A.serial.symm 2 := by
  have aux (f : slots (word A.width) ≃ A.pins) :
      Cheap F 0 t (.addr A.width) A
        ((A.code.trans (f.symm.arrowCongr (.refl _))).trans (Format.addr _).code.symm).symm 2 := by
    have hw : A.width ≤ 2 ^ 0 * (100 + t) ^ 1 := by simp; omega
    have hd : (Format.addr A.width).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by rwa [Format.width_addr]
    apply Cheap.project F hd hw f.symm
    intro x i
    rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rfl
  exact aux _

private abbrev Step (d h ℓ : ℕ) :=
  Format.pair .bit (.pair (.addr ℓ) (.pair .bit (.addr (Labels h ℓ d).width)))

private theorem cheap_step (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) :
    Cheap F 0 t (Step d h ℓ) (Move d ℓ) (fun x => step x.1 x.2.1 x.2.2) 20 := by
  have hw : (Step d h ℓ).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
    simp only [Step, Format.width_pair, Format.width_addr, pow_zero, one_mul, pow_one]
    rw [Format.width_bit]
    rw [Rows.overhead, width_labels] at ht
    omega
  have hi := ht
  rw [Rows.overhead, width_labels] at hi
  have key := unpack F (Labels h ℓ d) (t := t) (by rw [width_labels]; omega)
  have gate : Cheap F 0 t (.pair .bit .bit) .bit (fun x => x.1 && x.2) 2 := by
    refine ⟨_, Coloring.small (A := .pair .bit .bit) (by simp) _, ?_⟩
    change 2 + 1 + 200 ≤ _
    ring_nf; omega
  have x := Cheap.id F hw
  have take := (x.fst.pair x.snd.snd.fst).comp gate
  have data := (x.snd.snd.snd.comp key).snd
  have zero := Cheap.const F hw (D := .addr d) (by simp; omega) (0 : B d)
  have own := ((data.fst.pair x.snd.fst).pair take).comp ((cheap_select F ℓ).widen (l := t) (by omega))
  have idx := ((data.snd.pair zero).pair take).comp ((cheap_select F d).widen (l := t) (by omega))
  convert (take.pair (own.pair idx)).mono (d := 20) (by decide) using 1
  funext x
  simp only [step, Function.comp_apply, id_eq]
  cases x.1 && x.2.2.1 <;> simp

theorem cheap_lift {n p t c : ℕ} {A D : Format} {f : A.obj → D.obj}
    (hf : Cheap F n t A D f c) (hn : n ≤ p) : Cheap F p t A D f c := by
  obtain ⟨m, hf, hb⟩ := hf
  exact ⟨m, hf, hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn))⟩

private theorem zip {n c : ℕ} {A D E : Format}
    {f : A.obj → (B h → D.obj) × (B h → E.obj)}
    (hf : Cheap F n t A (.pair (.vec h D) (.vec h E)) f c) :
    Cheap F n t A (.vec h (.pair D E)) (fun x i => ((f x).1 i, (f x).2 i)) (c + 1) := by
  let x := Format.pair (.vec h D) (.vec h E)
  let y := Format.vec h (.pair D E)
  have hz : Circuit F x y (fun p i => (p.1 i, p.2 i)) (x.width + 2 * y.width) :=
    Circuit.project (Equiv.prodSumDistrib _ _ _) (by rintro p ⟨i, j | j⟩ <;> rfl)
  obtain ⟨m, hm, hb⟩ := hf
  refine ⟨_, hm.comp hz, ?_⟩
  have he : x.width = y.width := by simp [x, y, mul_add]
  have hg : 5 * (2 ^ n * (100 + t) ^ c) ≤ 2 ^ n * (100 + t) ^ (c + 1) := by
    rw [mul_comm 5, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  change A.width + x.width + m ≤ _ at hb
  change A.width + y.width + (m + (x.width + 2 * y.width)) ≤ _
  omega

abbrev Directed (d h e k ℓ : ℕ) := Format.pair .bit (Input d h e k ℓ)

theorem cheap_action (d h e k ℓ t : ℕ)
    (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Directed d h e k ℓ) (.vec h (Move d ℓ)) (fun x => action x.1 x.2) 180 := by
  have hi := ht
  rw [Rows.overhead, width_labels] at hi
  let A := Directed d h e k ℓ
  have ha : A.width ≤ 2 ^ (h + e) * (100 + t) ^ 31 := by
    obtain ⟨m, _, hm⟩ := cheap_rows F d h e k ℓ t ht hw hd
    rw [Format.width_pair, Format.width_bit, pow_succ (100 + t) 30, ← mul_assoc]
    have := lt_mul_of_one_lt_right (by positivity : 0 < 2 ^ (h + e) * (100 + t) ^ 30)
      (by omega : 1 < 100 + t)
    omega
  have small (U : Format) (hs : U.width ≤ t) :
      (Format.vec h U).width ≤ 2 ^ (h + e) * (100 + t) ^ 31 := by
    rw [Format.width_vec]
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    exact (show U.width ≤ (100 + t) ^ 1 by simp; omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have col : Cheap F (h + e) t A (.vec h .bit) (fun x _ => x.1) 32 :=
    Cheap.project F ha (small .bit (by simp; omega)) (fun i => .inl i.2) (fun _ _ => rfl)
  have label : Cheap F (h + e) t A (.vec h (.addr ℓ)) (fun x i => (x.2.2.1 i).1) 32 :=
    Cheap.project F ha (small (.addr ℓ) (by simp; omega))
      (fun i => .inr (.inr (.inl (i.1, .inl i.2)))) (fun _ _ => rfl)
  have moved := (Cheap.id F ha).snd.comp (cheap_motion F d h e k ℓ t ht hw hd)
  have send := cheap_lift F (Cheap.map (A := Step d h ℓ) (D := Move d ℓ) (fun _ => _) (fun _ : B h => cheap_step F ht)) (Nat.le_add_right h e)
  have inp := zip F (col.pair (zip F (label.pair moved)))
  exact (inp.comp send).mono (by decide)

end Unification.OmegaNetworks.Assembly.Match
end

/-! # Recovering the physical replacement endpoints from local records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match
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
end Unification.OmegaNetworks.Assembly.Match
end

/-! # Stub and colony numbering for grouped host positions -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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
end Unification.OmegaNetworks.Assembly
end

/-! # Extracting the outgoing records from local station patterns -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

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
end Unification.OmegaNetworks.Assembly
end

/-! # Counting selector seats by the local mask bits -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match.Chart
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

end Unification.OmegaNetworks.Assembly.Match.Chart
end

/-!
# Candidate wires for an entire subround

A fixed bank of slots accompanies each possible old row. The forward
and reciprocal mask bits distinguish the two members of a matched
pair from an untouched unit. Test for loops after reading the addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match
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
end Unification.OmegaNetworks.Assembly.Match
end

/-! # A subround matching determined by fixed-width arrays -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Posting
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

end Unification.OmegaNetworks.Assembly.Scheme.Posting
end

/-!
# Freezing hosts

A retained station keeps all its arguments in order. A span
previously paired to a removed host becomes exterior. The only
additional data per block are one status bit per neighbor and
one for the host itself.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {d k e : ℕ}

def Pattern.cut (p : Pattern F d k e) (live : Bool) (nbr : B d → Bool) : Pattern F d k e :=
  if live then { p with peer := fun v i => (p.peer v i).filter (fun j => nbr j.1) }
  else ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩

namespace Scheme
variable (S : Scheme F)

abbrev cutCode := Format.pair (.addr S.ℓ) (.pair .bit (.vec S.d .bit))

abbrev cut : Scheme F :=
  { S with ℓ := S.cutCode.width,
           decode := fun c => let v := S.cutCode.serial.symm c
             (S.decode v.1).cut v.2.1 v.2.2 }

theorem cut_length : S.cut.ℓ = S.ℓ + 1 + 2 ^ S.d := by simp [cutCode, add_assoc]

variable (r : S.format.obj) (live : B S.m → Bool)

def remove : S.cut.format.obj :=
  fun v => ((r v).1, fun i => S.cutCode.serial ((r v).2 i, live v, live ∘ (r v).1))

local notation "cutR" => S.remove r live

theorem pattern_cut (v : S.Vtx) :
    S.cut.pattern cutR v = (S.pattern r v).cut (live v.1) (live ∘ (r v.1).1) := by
  simp only [pattern, remove, cut, Equiv.symm_apply_apply]

theorem width_cut (a : S.Span) : S.cut.width cutR a = if live a.1.1 then S.width r a else 0 := by
  unfold width
  rw [pattern_cut]
  unfold Pattern.cut
  split <;> rfl

theorem dir_cut (a : S.Span) (h : live a.1.1 = true) :
    S.cut.direction cutR a = S.direction r a := by
  unfold direction
  rw [pattern_cut, Pattern.cut, ite_eq_left h]

theorem peer_cut (a : S.Span) :
    S.cut.peer cutR a = if live a.1.1 then (S.peer r a).filter (fun v => live v.1.1) else none := by
  unfold peer
  rw [pattern_cut, Pattern.cut]
  split
  · cases h : (S.pattern r a.1).peer a.1.2.2 a.2 with
    | none => simp only [h]; rfl
    | some z =>
      simp only [h, Option.map_some, Option.filter, Function.comp_apply]
      split <;> rfl
  · rfl

theorem proper_cut (h : S.Proper r) : S.cut.Proper cutR := by
  intro a b he
  rw [peer_cut] at he
  split at he
  swap
  · contradiction
  rename_i ha
  have hb : live b.1.1 = true ∧ S.peer r a = some b := by
    cases e : S.peer r a with
    | none => simp [e] at he
    | some t =>
      simp only [e, Option.filter] at he
      split at he
      · cases Option.some.inj he; exact ⟨by assumption, rfl⟩
      · contradiction
  obtain ⟨hk, hl, hd⟩ := h _ _ hb.2
  rw [peer_cut, ite_eq_left hb.1, hk, width_cut, width_cut, ite_eq_left ha, ite_eq_left hb.1,
    S.dir_cut r live a ha, S.dir_cut r live b hb.1]
  exact ⟨by simp [Option.filter, ha], hl, hd⟩

def cutPin (v : S.Vtx) (h : live v.1 = true) : S.LocalPin r v ≃ S.cut.LocalPin cutR v :=
  Equiv.sigmaCongrRight fun i => finCongr ((S.width_cut r live (v, i)).trans (ite_eq_left h)).symm

omit [Field F] in
private theorem preserved (p q : Pattern F d k e) (j : B k) (links : B k → B e → Option (B d × B k × B e))
    (h : q = {p with peer := links})
    (he : ∀ i, p.width j i = q.width j i) (x : ∀ i, Fin (q.width j i) → Bool) :
    q.value j x = p.value j (fun i u => x i (u.cast (he i))) := by
  subst q
  rfl

theorem table_cut (v : S.Vtx) (h : live v.1 = true) (x : S.cut.LocalPin cutR v → Bool) :
    S.cut.table cutR v x = S.table r v (x ∘ S.cutPin r live v h) := by
  have he := S.pattern_cut r live v
  rw [Pattern.cut, ite_eq_left h] at he
  exact preserved _ _ v.2.2 _ he (fun i => ((S.width_cut r live (v, i)).trans (ite_eq_left h)).symm)
    (fun j t => x ⟨j, t⟩)

theorem table_removed (v : S.Vtx) (h : live v.1 ≠ true) (x : S.cut.LocalPin cutR v → Bool) :
    S.cut.table cutR v x = 1 := by
  have he := S.pattern_cut r live v
  rw [Pattern.cut, ite_eq_right h] at he
  have hh (q : Pattern F S.d S.k S.e)
      (hq : q = ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩)
      (x : ∀ i, Fin (q.width v.2.2 i) → Bool) : q.value v.2.2 x = 1 := by cases hq; rfl
  exact hh _ he _

end Scheme
end Unification.OmegaNetworks.Assembly
end

/-!
# Retaining all bit ordinals in the core of a frozen diagram
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
  (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)

local notation "R" => S.remove r live

def seats : S.cut.Seating R Z.core where
  vertex := (Function.Embedding.subtype _).trans p.vertex
  pin v := (p.pin v.val).trans (S.cutPin r live (p.vertex v.val) ((hl _).mpr v.property))
  cover q := by
    have h : 0 < S.cut.width R q.1 := Nat.zero_lt_of_lt q.2.isLt
    rw [S.width_cut] at h
    split at h
    next hn =>
      obtain ⟨v, hv⟩ := p.cover ⟨q.1, ⟨0, h⟩⟩
      change p.vertex v = q.1.1 at hv
      exact ⟨⟨v, (hl v).mp (by rw [hv]; exact hn)⟩, hv⟩
    next => omega
  sample v t := by
    exact (S.table_cut r live _ ((hl v.val).mpr v.property) t).trans (p.sample _ _)
  vacant v hv t := by
    by_cases h : live v.1 = true
    · refine (S.table_cut r live _ h t).trans (p.vacant _ ?_ _)
      rintro ⟨i, rfl⟩
      exact hv ⟨⟨i, (hl _).mp h⟩, rfl⟩
    · exact S.table_removed r live _ h t

def fullEnd : Z.core.End → G.End
  | .inl (.inl i) => .inl (.inr (Z.input i).val)
  | .inl (.inr e) => .inl (.inr e.val)
  | .inr (.inl i) => .inr (.inr (Z.output i).val)
  | .inr (.inr e) => .inr (.inr e.val)

local notation "q" => p.seats Z live hl

theorem span_full (t : Z.core.End) : ((q).ends t).1 = (p.toSeating.ends (fullEnd Z t)).1 := by
  rcases t with (i|e)|(i|e) <;> rfl

theorem ordinal_full (t : Z.core.End) : ((q).ends t).2.val = (p.toSeating.ends (fullEnd Z t)).2.val := by
  rcases t with (i|e)|(i|e) <;> rfl

include hl in
theorem live_wire (e : G.E) (b : Bool) :
    live (p.wirePin e b).1.1.1 = true ↔ ¬Z.frozen (cond b (G.target e) (G.source e)) := by
  rw [wirePin_at]
  exact hl _

def freeze : S.cut.Presentation R Z.core where
  toSeating := q
  proper := S.proper_cut r live p.proper
  internal e := by
    change Z.Internal at e
    have hs := (p.live_wire Z live hl e.val false).mpr e.property.1
    have ht := (p.live_wire Z live hl e.val true).mpr e.property.2
    refine ⟨?_, (p.internal e.val).2⟩
    change S.cut.peer R (p.wirePin e.val false).1 = some (p.wirePin e.val true).1
    rw [S.peer_cut, ite_eq_left hs, wirePin_peer]
    simp [Option.filter, ht]
  input i := by
    let e := (Z.input i).val
    have hs := (p.live_wire Z live hl e false).mpr (fun h => Z.separate e ⟨h, (Z.input i).property⟩)
    have ht : live (p.wirePin e true).1.1.1 ≠ true :=
      fun h => (p.live_wire Z live hl e true).mp h (Z.input i).property
    rw [span_full]
    change S.cut.peer R (p.wirePin e false).1 = none
    rw [S.peer_cut, ite_eq_left hs, wirePin_peer]
    simp [Option.filter, ht]
  output i := by
    let e := (Z.output i).val
    have ht := (p.live_wire Z live hl e true).mpr (fun h => Z.separate e ⟨(Z.output i).property, h⟩)
    have hs : live (p.wirePin e false).1.1.1 ≠ true :=
      fun h => (p.live_wire Z live hl e false).mp h (Z.output i).property
    rw [span_full]
    change S.cut.peer R (p.wirePin e true).1 = none
    rw [S.peer_cut, ite_eq_left ht, wirePin_peer]
    simp [Option.filter, hs]

theorem freeze_span (e : Z.Internal) (t : Bool) :
    ((p.freeze Z live hl).wirePin e t).1 = (p.wirePin e.val t).1 := by cases t <;> rfl

theorem freeze_directed (hd : p.Directed) : (p.freeze Z live hl).Directed := by
  intro t
  have ha : live ((q).ends t).1.1.1 = true := by
    have h : 0 < S.cut.width R ((q).ends t).1 := Nat.zero_lt_of_lt ((q).ends t).2.isLt
    rw [S.width_cut] at h
    split at h <;> first | assumption | omega
  change S.cut.direction R ((q).ends t).1 = _
  rw [S.dir_cut _ _ _ ha, span_full, hd]
  rcases t with (i|e)|(i|e) <;> rfl

theorem freeze_uniform {u : ℕ} (h : ∀ e : Z.Internal, S.width r (p.wirePin e.val false).1 = u) :
    (p.freeze Z live hl).Uniform u := by
  intro e
  rw [freeze_span, S.width_cut, ite_eq_left ((p.live_wire Z live hl _ false).mpr e.property.1)]
  exact h e

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

/-!
# Starting wire-saving subrounds with ordered core packets
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F V : Type} [Field F] [Fintype V] {S : Scheme F} {r : S.format.obj} {x y : Wire}
    {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
    (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)
    {u h : ℕ} (hd : p.Directed) (hw : ∀ e : Z.Internal, S.width r (p.wirePin e.val false).1 = u)
    (H : Z.Frame V h) (hu : 0 < u) (L : Fringe Z.x Z.y Z.Fixed) (hL : L.tensor = Z.border.tensor)

local notation "q" => p.freeze Z live hl
local notation "dir" => p.freeze_directed Z live hl hd
local notation "size" => p.freeze_uniform Z live hl hw

abbrev coreHost : HostNet F L h u := H.hostOf hu L hL ((q).packets dir size)

local notation "Q" => p.coreHost Z live hl hd hw H hu L hL
local notation "R" => S.remove r live

def freezePosting (host : V ↪ B S.m) (block : Cell h ↪ B S.h) (idx : V → V → B S.d)
    (hv : ∀ v, p.vertex v = (host (H.place v).1, block (H.place v).2, 0))
    (hi : ∀ v w i j, S.peer r (p.vertex v, i) = some (p.vertex w, j) →
      (S.pattern r (p.vertex v)).peer 0 i = some (idx (H.place v).1 (H.place w).1, 0, j)) :
    S.cut.Posting R Q := by
  let P := (q).packets dir size
  let root : (Q).E → Z.Internal := (q).root
  let v (i : (Q).E) (t : Bool) := cond t (G.target (root i).val) (G.source (root i).val)
  let stub (i : (Q).E) (t : Bool) := (p.wirePin (root i).val t).1.2
  have near (i : (Q).E) (t : Bool) : Scheme.side Q i t = (H.place (v i t)).1 := by
    cases t <;> rfl
  have here (i : (Q).E) (t : Bool) :
      S.cut.spanAt Q host block stub i t = (p.vertex (v i t), stub i t) := by
    unfold spanAt
    erw [near, hv]
    cases t
    · rfl
    · rw [show (H.place (v i true)).2 = _ from (H.group (root i).val).symm]
      rfl
  have full (i : (Q).E) (t : Bool) :
      (p.wirePin (root i).val t).1 = (p.vertex (v i t), stub i t) :=
    Prod.ext (p.wirePin_at _ _) rfl
  have tag (i : (Q).E) (t : Bool) :
      S.cut.spanAt Q host block stub i t = ((q).wirePin (root i) t).1 :=
    (here i t).trans ((full i t).symm.trans (p.freeze_span _ _ _ _ t).symm)
  have kept (i : (Q).E) (t : Bool) : live (p.vertex (v i t)).1 = true := by
    apply (hl _).mpr
    cases t
    · exact (root i).property.1
    · exact (root i).property.2
  refine ⟨q, host, block, stub, idx, fun v => hv v.val, ?_, ?_, ?_, ?_⟩
  · intro i t j
    let e := P.bits.symm (i, j)
    have he : (q).locate size e = (i, j) := P.bits.apply_symm_apply (i, j)
    have hs := (q).located size e t
    rw [he] at hs
    rw [tag]
    exact hs
  · intro i t
    rw [tag]
    exact (q).wirePin_width size _ _
  · intro i t
    rw [tag]
    exact (q).wirePin_dir dir _ _
  · intro i t
    have he := p.wirePin_peer (root i).val t
    rw [full, full] at he
    have hh := hi _ _ _ _ he
    have hd' : (p.vertex (v i t)).2.2 = 0 := by rw [hv]
    have hk : (r (p.vertex (v i t)).1).1 (idx (H.place (v i t)).1 (H.place (v i (!t))).1) =
        (p.vertex (v i (!t))).1 := by
      unfold Scheme.peer at he
      simp only [hd', hh, Option.map_some, Option.some.injEq] at he
      exact congrArg (fun p => p.1.1) he
    rw [here, near, near]
    dsimp only
    rw [hd', S.pattern_cut, Pattern.cut, ite_eq_left (kept i t)]
    simp [hh, Option.filter, hk, kept]

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

/-! # Looking up short movement records at the other end of each stub -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match
open Coloring

abbrev Inbox (d h e k ℓ : ℕ) :=
  Format.pair (Directed d h e k ℓ) (.vec d (.vec h (Move d ℓ)))

abbrev PairPath (d ℓ : ℕ) := Format.pair (Path d ℓ) (Path d ℓ)

variable {d h e k ℓ t : ℕ}

def hereEnds (x : (Inbox d h e k ℓ).obj) := ends x.1.2 (action x.1.1 x.1.2) x.2

theorem pairPath_width (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) :
    (PairPath d ℓ).width ≤ t := by
  rw [Rows.overhead, width_labels] at ht
  simp only [PairPath, Path, Move, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  omega

theorem inbox_bound (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t)
    (hd : 2 ^ d ≤ t) : (Inbox d h e k ℓ).width ≤ 2 ^ (h + e) * (100 + t) ^ 4 := by
  rw [Rows.overhead, width_labels] at ht
  have ha := input_bound (h := h) (e := e) t (show d ≤ t by omega) hw (show ℓ ≤ t by omega) hd
  have hm : (Move d ℓ).width ≤ t := by
    rw [Format.width_pair, Format.width_bit, Format.width_pair, Format.width_addr, Format.width_addr]
    omega
  have hs := Nat.mul_le_mul hd (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right h e)) hm)
  rw [Format.width_pair, Format.width_pair, Format.width_bit, Format.width_vec, Format.width_vec]
  have hp := Nat.two_pow_pos (h + e)
  ring_nf at hs ha hp ⊢
  omega

theorem cheap_ends (F : Type) [Field F] (d h e k ℓ t : ℕ)
    (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Inbox d h e k ℓ) (.vec (h + e) (PairPath d ℓ)) hereEnds 200 := by
  let A := Inbox d h e k ℓ
  let U := Move d ℓ
  let b i := (rowIndex h e i).1
  let j i := (rowIndex h e i).2
  have hi := ht
  rw [Rows.overhead, width_labels] at hi
  have ha := inbox_bound ht hw hd
  have hm : U.width ≤ t := by
    rw [Format.width_pair, Format.width_bit, Format.width_pair, Format.width_addr, Format.width_addr]
    omega
  have small (X : Format) (hx : X.width ≤ (100 + t) ^ 2) :
      (Format.vec (h + e) X).width ≤ 2 ^ (h + e) * (100 + t) ^ 4 := by
    rw [Format.width_vec]
    exact Nat.mul_le_mul_left _ (hx.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hmove := small U (by nlinarith only [hm])
  have hremote := small (.vec d U) (by
    rw [Format.width_vec]; nlinarith only [Nat.mul_le_mul hd hm])
  have haddr := small (.addr d) (by rw [Format.width_addr]; nlinarith only [hi])
  have hhop := small (.pair .bit (.addr d)) (by
    rw [Format.width_pair, Format.width_bit, Format.width_addr]; nlinarith only [hi])
  have hbit := small .bit (by rw [Format.width_bit]; exact Nat.one_le_pow _ _ (by omega))
  have near : Cheap F (h + e) t A (.vec (h + e) (.addr d)) (fun x i => ((x.1.2.2.1 (b i)).2 (j i)).2.1) 5 :=
    Cheap.project F ha haddr
      (fun z => .inl (.inr (.inr (.inl (b z.1, .inr (j z.1, .inr (.inl z.2))))))) (fun _ _ => rfl)
  have seats : Cheap F (h + e) t A (.vec (h + e) (.vec d U)) (fun x i w => x.2 w (b i)) 5 :=
    Cheap.project F ha hremote (fun z => .inr (z.2.1, b z.1, z.2.2)) (fun _ _ => rfl)
  have get := (near.pair seats).zip.comp
    (Cheap.map (fun _ => _) (fun _ : B (h + e) => read_one F U (by omega) hm hd))
  have act := (Cheap.id F ha).fst.comp (cheap_action F d h e k ℓ t ht hw hd)
  have lift : Cheap F (h + e) t (.vec h U) (.vec (h + e) U) (fun x i => x (b i)) 5 := by
    apply Cheap.project F _ hmove (fun z => (b z.1, z.2)) (fun _ _ => rfl)
    apply le_trans _ hmove
    rw [Format.width_vec, Format.width_vec]
    gcongr; omega
  have own := (Cheap.const F ha hhop (fun _ => (false, 0))).pair (act.comp lift)
  have other := ((Cheap.const F ha hbit (fun _ => true)).pair near).zip.pair get
  exact (own.zip.pair other.zip).zip.mono (by decide)

end Unification.OmegaNetworks.Assembly.Match
end

/-! # Selecting six party addresses from the two paired endpoint records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match
open Coloring
open scoped Classical

def partyIndex (j : B 3) : Fin 6 := ⟨j.val % 6, by omega⟩

private abbrev Both (A : Format) := Format.pair .bit (.pair (.pair A A) (.pair A A))

private def bankParties (A : Format) (p : (Both A).obj) (j : B 3) :=
  parties p.1 p.2.1 p.2.2 (partyIndex j)

private def choice (A : Format) (c : Bool) (j : Fin 6) (i : A.pins) : (Both A).pins :=
  Sum.inr (parties c (.inl (.inl i), .inl (.inr i)) (.inr (.inl i), .inr (.inr i)) j)

private theorem choice_spec (A : Format) (x : (Both A).obj) (j : Fin 6) (i : A.pins) :
    A.code (parties x.1 x.2.1 x.2.2 j) i = (Both A).code x (choice A x.1 j i) := by
  obtain ⟨c, a, b⟩ := x
  cases c <;> fin_cases j <;> rfl

theorem cheap_parties (F : Type) [Field F] (A : Format) {t : ℕ} (hw : A.width ≤ t) :
    Cheap F 0 t (Both A) (.vec 3 A) (fun x i => parties x.1 x.2.1 x.2.2 (partyIndex i)) 3 := by
  let f := (Format.vec 3 A).code ∘ bankParties A ∘ (Both A).code.symm
  have rule (x : (Both A).pins → Bool) (j : B 3) (i : A.pins) :
      f x (j, i) = x (choice A (x (.inl ())) (partyIndex j) i) := by
    let y := (Both A).code.symm x
    change A.code (parties y.1 y.2.1 y.2.2 (partyIndex j)) i = _
    rw [choice_spec, show (Both A).code y = x from Equiv.apply_symm_apply _ _]
    rfl
  have H : Install.Depends f 3 := by
    rintro ⟨j, i⟩
    let a c := choice A c (partyIndex j) i
    refine ⟨{.inl (), a true, a false}, ?_, ?_⟩
    · exact Finset.card_le_three
    · intro x y he
      have b := he (.inl ()) (by simp)
      rw [rule, rule, b]
      apply he
      cases y (.inl ()) <;> simp [a]
  refine ⟨_, H.bnet F, ?_⟩
  change (Both A).width + (Format.vec 3 A).width + ((Both A).width + 134 * (Format.vec 3 A).width) ≤ _
  simp only [Both, Format.width_pair, Format.width_vec]
  rw [Format.width_bit]
  ring_nf
  omega

abbrev Report (d ℓ : ℕ) :=
  Format.pair .bit (.pair .bit (.pair (PairPath d ℓ) (.vec 3 (Path d ℓ))))

variable {d h e k ℓ : ℕ}

def report (x : (Inbox d h e k ℓ).obj) (i : B (h + e)) : (Report d ℓ).obj :=
  let y := rows x.1.2
  let ptr := y.control.2 i
  (y.control.1 i, y.active i && !(y.control.1 i) && !(y.control.1 ptr),
    hereEnds x i, fun j => parties x.1.1 (hereEnds x ptr) (hereEnds x i) (partyIndex j))

private theorem cheap_free (F : Type) [Field F] (t : ℕ) :
    Cheap F 0 t (.pair (.pair .bit .bit) .bit) .bit
      (fun x => x.1.1 && !x.1.2 && !x.2) 2 := by
  refine ⟨_, Coloring.small (A := .pair (.pair .bit .bit) .bit) (by simp) _, ?_⟩
  change 3 + 1 + 200 ≤ _
  ring_nf; omega

theorem cheap_report (F : Type) [Field F] (d h e k ℓ t : ℕ)
    (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Inbox d h e k ℓ) (.vec (h + e) (Report d ℓ)) report 220 := by
  let A := Inbox d h e k ℓ
  have ha := inbox_bound ht hw hd
  have hi := ht
  unfold Rows.overhead at hi
  have hp := pairPath_width ht
  have hp' : (Path d ℓ).width ≤ t := (Nat.le_add_right _ _).trans
    (by simpa only [PairPath, Format.width_pair] using hp)
  have hbit : (Format.vec (h + e) .bit).width ≤ 2 ^ (h + e) * (100 + t) ^ 4 := by
    rw [Format.width_vec, Format.width_bit]
    exact Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  have col : Cheap F (h + e) t A (.vec (h + e) .bit) (fun x _ => x.1.1) 5 :=
    Cheap.project F ha hbit (fun i => .inl (.inl i.2)) (fun _ _ => rfl)
  have data := (Cheap.id F ha).fst.snd
  have ctl := data.comp (cheap_match F d h e k ℓ t ht hw hd)
  have active := (data.comp (cheap_rows F d h e k ℓ t ht hw hd)).fst
  have mask := ctl.fst
  have back := ctl.comp (Cheap.lookup F (h + e) t .bit (by omega) (by simp; omega))
  have free := ((active.pair mask).zip.pair back).zip.comp
    (Cheap.map _ (fun _ : B (h + e) => cheap_free F t))
  have here := cheap_ends F d h e k ℓ t ht hw hd
  have there := (here.pair ctl.snd).comp (Cheap.lookup F (h + e) t (PairPath d ℓ) (by omega) hp)
  have six := (col.pair (there.pair here).zip).zip.comp
    (Cheap.map _ (fun _ : B (h + e) => cheap_parties F (Path d ℓ) hp'))
  exact (mask.pair (free.pair (here.pair six).zip).zip).zip.mono (by decide)

end Unification.OmegaNetworks.Assembly.Match
end

/-! # Lexicographic rank of a span at a host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F) {l : ℕ}

def row (hl : S.k + S.e ≤ l) (t : S.Span) : B (S.h + l) :=
  (Match.rowIndex S.h l).symm (t.1.2.1, ((Match.rowIndex S.k S.e).symm
    (t.1.2.2, t.2)).castLE (Nat.pow_le_pow_right (by decide) hl))

abbrev spanOrd := S.row le_rfl

def spanItem (v : B S.m) (j : B (S.h + (S.k + S.e))) : S.Span :=
  let p := Match.rowIndex S.h (S.k + S.e) j
  let q := Match.rowIndex S.k S.e p.2
  ((v, p.1, q.1), q.2)

def borderLen (r : S.format.obj) (t : S.Span) :=
  if S.peer r t = none then S.width r t else 0

def borderStart (r : S.format.obj) (t : S.Span) :=
  ∑ i with i < S.spanOrd t, S.borderLen r (S.spanItem t.1.1 i)

@[simp] theorem spanItem_spanOrd (t : S.Span) : S.spanItem t.1.1 (S.spanOrd t) = t := by
  simp [spanItem, spanOrd, row]

@[simp] theorem spanOrd_spanItem (v : B S.m) (j : B (S.h + (S.k + S.e))) :
    S.spanOrd (S.spanItem v j) = j := by
  simp [spanItem, spanOrd, row]

theorem ext_span {t v : S.Span} (hh : t.1.1 = v.1.1) (he : S.spanOrd t = S.spanOrd v) : t = v := by
  rw [← S.spanItem_spanOrd t, hh, he, S.spanItem_spanOrd]

theorem rowIndex_lt {h e : ℕ} (i j : B h × B e) :
    (Match.rowIndex h e).symm i < (Match.rowIndex h e).symm j ↔
      i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2 := by
  have hlt (x y : B h × B e) (hxy : x.1 < y.1) :
      (Match.rowIndex h e).symm x < (Match.rowIndex h e).symm y := by
    change x.2.val + 2 ^ e * x.1.val < y.2.val + 2 ^ e * y.1.val
    have := Nat.mul_le_mul_left (2 ^ e) (show x.1.val + 1 ≤ y.1.val from hxy)
    rw [mul_add, mul_one] at this
    have := x.2.isLt
    omega
  rcases lt_trichotomy i.1 j.1 with hh|hh|hh
  · exact iff_of_true (hlt _ _ hh) (.inl hh)
  · change i.2.val + 2 ^ e * i.1.val < j.2.val + 2 ^ e * j.1.val ↔ _
    simp [hh]
  · exact iff_of_false (hlt _ _ hh).not_gt (fun h => h.elim hh.not_gt (fun e => hh.ne e.1.symm))

theorem row_less (hl : S.k + S.e ≤ l) (t u : S.Span) :
    S.row hl t < S.row hl u ↔ S.spanOrd t < S.spanOrd u := by
  simp [spanOrd, row, rowIndex_lt]

variable (r : S.format.obj)

theorem len_at (q : S.exposed r) : S.borderLen r q.val.1 = S.width r q.val.1 :=
  ite_eq_left q.property

theorem border_le (t : S.Span) : S.borderLen r t ≤ S.load r t.1.1 := by
  unfold borderLen
  split_ifs with ht
  · let f (i : Fin (S.width r t)) : S.fiber r t.1.1 := ⟨⟨⟨t, i⟩, ht⟩, rfl⟩
    have hi : Function.Injective f := fun _ _ h =>
      Fin.ext (congrArg (fun q : S.fiber r t.1.1 => q.val.val.2.val) h)
    simpa only [load, Fintype.card_fin] using Fintype.card_le_of_injective f hi
  · exact Nat.zero_le _

variable {S r} [Field F] {a b : Wire} {G : Diagram F a b}

theorem Presentation.border_pos (p : S.Presentation r G) (t : S.Span) :
    0 < S.borderLen r t ↔ ∃ i, (p.boundary i).val.1 = t := by
  constructor
  · intro h
    unfold borderLen at h
    split_ifs at h with he
    · obtain ⟨i, hi⟩ := p.boundary.surjective ⟨⟨t, ⟨0, h⟩⟩, he⟩
      exact ⟨i, congrArg (fun z : S.exposed r => z.val.1) hi⟩
    · omega
  · rintro ⟨i, rfl⟩
    rw [S.len_at]
    exact Nat.zero_lt_of_lt (p.boundary i).val.2.isLt

end Unification.OmegaNetworks.Assembly.Scheme
end

/-!
# A stage boundary with exposed bits

The data are a short record per occurrence, any auxiliary state
needed by the next step, and a dyadic bank for the actual payload.
At initialization the records are constants and each position of the
bank reads at most one exterior bit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I : Type v}

structure Encoding (G : I → Diagram F x y) where
  scheme : Scheme F
  volume : ℕ
  height : ℕ
  extra : Format
  data : I → extra.obj
  rows : I → scheme.format.obj
  presents : ∀ i, scheme.Presentation (rows i) (G i)
  fits : ∀ i, scheme.Fits (rows i) volume height

namespace Encoding

variable {G : I → Diagram F x y} (E : Encoding G)

abbrev control := Format.pair E.scheme.format E.extra
abbrev payload := Fmt.payload E.scheme.m E.volume E.height
abbrev port := E.control.pair E.payload

def frame (i : I) (a : Val x) (b : Val y) : E.port.obj :=
  ((E.rows i, E.data i), E.scheme.store (E.rows i) (E.fits i) ((E.presents i).exterior a b))

def snapshot : Snapshot.{v} F x y :=
  ⟨I, fun i => (G i).eval, E.port, E.frame⟩

theorem width : E.port.width ≤ 2 ^ E.scheme.m * (2 ^ E.scheme.d * E.scheme.m + 2 ^ E.scheme.h * E.scheme.ℓ)
    + E.extra.width + (E.height + 1) * (2 * E.volume) := by
  rw [port, Format.width_pair, control, Format.width_pair, Scheme.format, Fmt.width_rows, Format.width_addr]
  exact Nat.add_le_add_left (Fmt.width_payload _ _ _) _

private theorem projected (i : I) :
    Install.Depends (E.port.code ∘ (fun p => E.frame i p.1 p.2) ∘ (bits (.pair x y)).symm) 1 := by
  let S := E.scheme
  let r := E.rows i
  let h := E.fits i
  let p := E.presents i
  rintro (u|u)
  · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  by_cases he : u ∈ Set.range (S.payload r h).wire
  · obtain ⟨j, rfl⟩ := he
    let z := p.boundary.symm ((S.index r h).symm j)
    have hz (t : slots (.pair x y) → Bool) :
        E.port.code (E.frame i ((bits (.pair x y)).symm t).1 ((bits (.pair x y)).symm t).2)
          (.inr ((S.payload r h).wire j)) = t z := by
      change (S.payload r h).store _ ((S.payload r h).wire j) = _
      rw [Payload.read_store, Function.comp_apply, ← p.boundary.apply_symm_apply ((S.index r h).symm j),
        p.exterior_boundary]
      exact congrFun ((bits (.pair x y)).apply_symm_apply t) z
    exact ⟨{z}, by simp, fun a b hab => (hz a).trans ((hab z (by simp)).trans (hz b).symm)⟩
  · refine ⟨∅, by simp, fun a b _ => ?_⟩
    exact ((S.payload r h).padding _ _ he).trans ((S.payload r h).padding _ _ he).symm

theorem start {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (i : I) :
    Map F u L (.wire (.pair x y)) E.port (fun p => E.frame i p.1 p.2)
      (4 * (wd x + wd y + 34 * E.port.width)) := by
  apply Map.circuit hu
  have h := (E.projected i).bnet F
  rw [card_slots] at h
  exact h

theorem finishes {u m : ℕ} {L : Set (Table F)} {k : E.port.obj → F}
    (hk : Kernel F u L E.port (.wire .unit) (fun x _ => k x) m)
    (he : ∀ i t, k ((E.rows i, E.data i), E.scheme.store (E.rows i) (E.fits i) t) =
      E.scheme.eval (E.rows i) t) : Finishes F u L E.snapshot m :=
  ⟨k, hk, fun i a b => (he i _).trans ((E.presents i).eval a b)⟩

end Encoding

end Unification.OmegaNetworks.Assembly
end

/-!
# Grouped announcements

Groups sharing a neighbor list exchange their messages in one record.
Processing within each group uses its own map, so assembling the record
does not require a lookup table spanning the whole processor.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u v n m d a s t : ℕ} {L : Set (Table F)}
  {I : Type*} {A H O : Format}

abbrev Fmt.groups (m d a : ℕ) (A : Format) := Fmt.bank m d (.vec a A)

def announce (msg : A.obj → H.obj) (reply : A.obj × (B d → H.obj) → O.obj)
    (x : (Fmt.groups m d a A).obj) : (Fmt.groups m d a O).obj :=
  fun i => ((x i).1, fun j => reply ((x i).2 j, fun w => msg ((x ((x i).1 w)).2 j)))

def announceCost (m d a v n : ℕ) (A H : Format) (s t : ℕ) :=
  gatherCost m d v n + 60 * (Fmt.groups m d a A).width +
    20 * (Format.vec m (.vec d (.vec a H))).width + 2 ^ m * 2 ^ a * (s + t)

private theorem process (hu : 3 ≤ u) {f : A.obj → H.obj} (hf : Map F u L A H f s) :
    Map F u L (Fmt.groups m d a A) (Fmt.groups m d a H)
      (fun x i => ((x i).1, fun j => f ((x i).2 j)))
      (2 ^ m * (4 * (Format.vec d (.addr m)).width + 2 ^ a * s)) := by
  have keep := Map.circuit (L := L) hu (Circuit.id F (.vec d (.addr m)))
  exact Map.vec _ (fun _ => keep.par (Map.vec _ (fun _ : B a => hf)))

theorem computes_announce (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a H).width ≤ v)
    (X : I → (Fmt.groups m d a A).obj) (hx : ∀ i, Fmt.Reciprocal (.vec a A) (X i))
    {msg : A.obj → H.obj} {reply : A.obj × (B d → H.obj) → O.obj}
    (send : Map F u L A H msg s) (recv : Map F u L (.pair A (.vec d H)) O reply t) :
    Computes F u L (Fmt.groups m d a A) (Fmt.groups m d a O) X
      (fun i => announce (A := A) (H := H) (O := O) msg reply (X i)) (fun _ => 1)
      (announceCost m d a v n A H s t) := by
  let B₀ := Fmt.groups m d a A
  let R := Format.vec m (.vec d (.vec a H))
  let Z := Fmt.groups m d a (.pair A (.vec d H))
  let Y (j : I) : (Fmt.groups m d a H).obj :=
    fun i => ((X j i).1, fun k => msg ((X j i).2 k))
  have first := Computes.of_map (x := X) (y := Y) (process hu send) (fun _ => rfl)
  have relay := gather_neighbors (L := L) (.vec a H) hu ht hh Y hx
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F B₀))
    (fun _ => rfl)
  let zip (x : (Format.pair B₀ R).obj) : Z.obj :=
    fun i => ((x.1 i).1, fun j => ((x.1 i).2 j, fun w => x.2 i w j))
  have stage : Circuit F (.pair B₀ R) Z zip ((Format.pair B₀ R).width + 2 * Z.width) := by
    let pins : Z.pins → (Format.pair B₀ R).pins
      | (i, .inl q) => .inl (i, .inl q)
      | (i, .inr (j, .inl q)) => .inl (i, .inr (j, q))
      | (i, .inr (j, .inr (w, q))) => .inr (i, w, j, q)
    apply Circuit.project pins
    rintro x ⟨i, q | ⟨j, q | ⟨w, q⟩⟩⟩ <;> rfl
  have post := (Map.circuit hu stage).comp (process (m := m) (a := a) (d := d) hu recv)
  have mid := keep.pair hu (first.comp relay)
  have h := mid.comp (Computes.of_map post (y := fun i =>
    announce (A := A) (H := H) (O := O) msg reply (X i)) (fun _ => rfl))
  simp only [one_mul] at h
  refine h.mono ?_
  simp only [announceCost, B₀, R, Z, Fmt.groups, Fmt.bank, Format.width_pair, Format.width_vec]
  ring_nf
  omega

namespace Match
variable {h e k ℓ : ℕ}

abbrev Initial (d h e k ℓ : ℕ) :=
  Format.pair .bit (.pair (.vec h .bit) (.vec h (Fmt.occ d h e k ℓ)))

abbrev Tags (h ℓ : ℕ) := Format.vec h (.addr ℓ)

def tags (x : (Initial d h e k ℓ).obj) : (Tags h ℓ).obj := fun i => (x.2.2 i).1

def prepare (x : (Initial d h e k ℓ).obj × (B d → (Tags h ℓ).obj)) :
    (Format.pair .bit (Input d h e k ℓ)).obj :=
  (x.1.1, x.1.2.1, x.1.2.2, fun i j => x.2 j i)

def prepared (x : (Fmt.groups m d a (Initial d h e k ℓ)).obj) :=
  announce (A := Initial d h e k ℓ) (H := Tags h ℓ) (O := .pair .bit (Input d h e k ℓ))
    tags prepare x

def prepareCost (m d a h e k ℓ v n : ℕ) :=
  let A := Initial d h e k ℓ
  let H := Tags h ℓ
  let O := Format.pair .bit (Input d h e k ℓ)
  announceCost m d a v n A H (4 * (A.width + 2 * H.width))
    (4 * ((Format.pair A (.vec d H)).width + 2 * O.width))

theorem computes_prepared (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a (Tags h ℓ)).width ≤ v)
    (X : I → (Fmt.groups m d a (Initial d h e k ℓ)).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec a (Initial d h e k ℓ)) (X i)) :
    Computes F u L (Fmt.groups m d a (Initial d h e k ℓ))
      (Fmt.groups m d a (.pair .bit (Input d h e k ℓ))) X (prepared ∘ X) (fun _ => 1)
      (prepareCost m d a h e k ℓ v n) := by
  let A := Initial d h e k ℓ
  let H := Tags h ℓ
  let D := Format.pair A (.vec d H)
  let O := Format.pair .bit (Input d h e k ℓ)
  have send : Circuit F A H tags (A.width + 2 * H.width) :=
    Circuit.project (fun i => .inr (.inr (i.1, .inl i.2))) (fun _ _ => rfl)
  have recv : Circuit F D O prepare (D.width + 2 * O.width) := by
    let idx : O.pins → D.pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inl (.inr (.inl i))
      | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
      | .inr (.inr (.inr (j, l, i))) => .inr (l, j, i)
    apply Circuit.project idx
    rintro x (i | i | i | ⟨j, l, i⟩) <;> rfl
  exact computes_announce hu ht hh X hx (Map.circuit hu send) (Map.circuit hu recv)

abbrev Messages (d h ℓ : ℕ) := Format.vec h (Move d ℓ)
abbrev Reports (d h e ℓ : ℕ) := Format.vec (h + e) (Report d ℓ)

def announced (x : (Fmt.groups m d a (Directed d h e k ℓ)).obj) :=
  announce (A := Directed d h e k ℓ) (H := Messages d h ℓ) (O := Reports d h e ℓ)
    (fun y => action y.1 y.2) report x

def reportCost (m d a h e k ℓ v n t : ℕ) :=
  announceCost m d a v n (Directed d h e k ℓ) (Messages d h ℓ)
    (4 * (2 ^ (h + e) * (100 + t) ^ 180)) (4 * (2 ^ (h + e) * (100 + t) ^ 220))

private theorem of_cheap {s t c : ℕ} {f : A.obj → H.obj} (hu : 3 ≤ u)
    (hc : Cheap F s t A H f c) : Map F u L A H f (4 * (2 ^ s * (100 + t) ^ c)) := by
  obtain ⟨q, hq, hb⟩ := hc
  exact (Map.circuit hu hq).mono (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans hb))

theorem computes_announced (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a (Messages d h ℓ)).width ≤ v)
    (ho : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t)
    (X : I → (Fmt.groups m d a (Directed d h e k ℓ)).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec a (Directed d h e k ℓ)) (X i)) :
    Computes F u L (Fmt.groups m d a (Directed d h e k ℓ)) (Fmt.groups m d a (Reports d h e ℓ))
      X (announced ∘ X) (fun _ => 1) (reportCost m d a h e k ℓ v n t) :=
  computes_announce hu ht hh X hx (of_cheap hu (cheap_action F d h e k ℓ t ho hw hd))
    (of_cheap hu (cheap_report F d h e k ℓ t ho hw hd))

/-- Agreement on the layout bit within a group suffices. The output
contains the forward and untouched masks, both old ends and all parties. -/
theorem announced_eq (x : (Fmt.groups m d a (Directed d h e k ℓ)).obj) (j : B a)
    (col : Bool) (hc : ∀ v, ((x v).2 j).1 = col) (v : B m) (i : B (h + e)) :
    let nav := fun w => (x w).1
    let data := fun w => ((x w).2 j).2
    let q := rows (data v)
    (announced x v).2 j i =
      (q.control.1 i, q.active i && !(q.control.1 i) && !(q.control.1 (q.control.2 i)),
        localEnds nav data col v i, fun z => localParties nav data col v i (partyIndex z)) := by
  simp only [announced, announce, report, hereEnds, hc, localParties, localEnds]

/-- Two whole-record transfers suffice for all groups at once. The
processing between transfers is trivalent. -/
theorem computes_reports (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a (Messages d h ℓ)).width ≤ v)
    (ho : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t) (hw : k ≤ t) (hd : 2 ^ d ≤ t)
    (X : I → (Fmt.groups m d a (Initial d h e k ℓ)).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec a (Initial d h e k ℓ)) (X i)) :
    Computes F u L (Fmt.groups m d a (Initial d h e k ℓ)) (Fmt.groups m d a (Reports d h e ℓ))
      X (announced ∘ prepared ∘ X) (fun _ => 1)
      (prepareCost m d a h e k ℓ v n + reportCost m d a h e k ℓ v n t) := by
  have htags : (Format.vec a (Tags h ℓ)).width ≤ v := by
    refine le_trans ?_ hh
    simp only [Tags, Messages, Format.width_vec, Move, Format.width_pair, Format.width_addr]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have labels := computes_prepared (L := L) hu ht htags X hx
  have result := computes_announced (L := L) hu ht hh ho hw hd (prepared ∘ X) hx
  simpa only [mul_one] using labels.comp result

end Match
end Unification.OmegaNetworks.Assembly
end

section
/-!
# Gathering pointers for packed intervals

Each record gives an inclusive start, exclusive end, and translation
modulo the address space. Empty or reversed intervals are inactive.
After sorting the starts, all queries run a parallel binary search.
-/

namespace Unification.OmegaNetworks.Assembly.Intervals
open Coloring
noncomputable section
variable {h j k : ℕ}

abbrev span (k : ℕ) := Format.pair (.addr k) (.pair (.addr k) (.addr k))

def contains (v : (span k).obj) (b : B k) : Prop := v.1 ≤ b ∧ b < v.2.1

def key (v : (span k).obj) : B k := if v.1 < v.2.1 then v.1 else ⊤

def get (q pad : B k) (v : (span k).obj) : B k :=
  if q < v.1 then pad else if q < v.2.1 then q + v.2.2 else pad

def jump (d : ℕ) (i : B h) : B h :=
  if e : i.val + 2 ^ d < 2 ^ h then ⟨i.val + 2 ^ d, e⟩ else i

def seek (a : B h → B k) (q : B k) : ℕ → B h → B h
  | 0, i => i
  | d + 1, i => seek a q d (if q < a (jump d i) then i else jump d i)

private theorem seek_ok (a : B h → B k) (ha : Monotone a) (q : B k) (i : B h) (hi : a i ≤ q)
    (hb : ∀ t, a t ≤ q → t ≤ i) (d : ℕ) (l : B h) (hl : l ≤ i) (hu : i.val < l.val + 2 ^ d) :
    seek a q d l = i := by
  induction d generalizing l with
  | zero =>
    change l.val ≤ i.val at hl
    change l = i
    exact Fin.ext (by rw [pow_zero] at hu; omega)
  | succ d ih =>
    rw [seek]
    by_cases hlow : i.val < l.val + 2 ^ d
    · by_cases hj : l.val + 2 ^ d < 2 ^ h
      · have e : q < a (jump d l) := lt_of_not_ge fun h => by
          have := hb _ h
          simp only [jump, dite_eq_left hj, Fin.le_def] at this
          omega
        rw [ite_eq_left e]
        exact ih l hl hlow
      · simpa [jump, hj] using ih l hl hlow
    · have hj : l.val + 2 ^ d < 2 ^ h := (le_of_not_gt hlow).trans_lt i.isLt
      have hj' : jump d l ≤ i := by simpa [jump, hj, Fin.le_def] using le_of_not_gt hlow
      rw [ite_eq_right ((ha hj').trans hi).not_gt]
      refine ih _ hj' ?_
      rw [pow_succ] at hu
      simp only [jump, dite_eq_left hj]
      omega

def order (x : B h → (span k).obj) : Equiv.Perm (B h) :=
  permutation (key ∘ x) (fun _ => true)

def packed (q : B h → B k) (pad : B k) (x : B h → (span k).obj) : B h → B k :=
  let y := x ∘ order x
  fun b => get (q b) pad (y (seek (key ∘ y) (q b) h 0))

private theorem packed_at (q : B h → B k) (pad : B k) (x : B h → (span k).obj)
    (b i : B h) (hc : contains (x i) (q b))
    (unique : ∀ u, (x i).1 ≤ (x u).1 → (x u).1 ≤ q b → (x u).1 < (x u).2.1 → x u = x i) :
    packed q pad x b = q b + (x i).2.2 := by
  let y := x ∘ order x
  let a := key ∘ y
  have ha : Monotone a := fun _ _ h => rankAt_le (key ∘ x) _ _ h
  let s := Finset.univ.filter fun t => a t ≤ q b
  let i' := (order x).symm i
  have hei : a i' = (x i).1 := by simp [a, y, key, i', lt_of_le_of_lt hc.1 hc.2]
  have hi : i' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei.le.trans hc.1⟩
  let m := s.max' ⟨_, hi⟩
  have hm : a m ≤ q b := (Finset.mem_filter.mp (s.max'_mem _)).2
  have hmax (t : B h) (h : a t ≤ q b) : t ≤ m :=
    s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have he : seek a (q b) h 0 = m := seek_ok a ha _ m hm hmax h 0 (Fin.zero_le _) (by simp)
  have hvalid : (y m).1 < (y m).2.1 := by
    by_contra h
    have e : a m = ⊤ := ite_eq_right h
    exact (hc.2.trans_le le_top).not_ge (e ▸ hm)
  have e : a m = (y m).1 := ite_eq_left hvalid
  have eq : y m = x i :=
    unique _ (hei.ge.trans ((ha (s.le_max' _ hi)).trans_eq e)) (e.ge.trans hm) hvalid
  change get (q b) pad (y (seek a (q b) h 0)) = _
  rw [he, eq, get, ite_eq_right hc.1.not_gt, ite_eq_left hc.2]

def extend {j t : ℕ} (h : j ≤ t) : B j → B t := Fin.castLE (Nat.pow_le_pow_right (by decide) h)

def shrink (j : ℕ) (i : B h) : B j := ⟨i.val % 2 ^ j, Nat.mod_lt _ (by positivity)⟩

@[simp] theorem shrink_extend {t : ℕ} (h : j ≤ t) (a : B j) : shrink j (extend h a) = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

def eval (query : B h → B k) (pad : B k) (x : B j → (span k).obj) (b : B h) : B k :=
  packed (query ∘ shrink h) pad (x ∘ shrink j) (extend (le_max_right j h) b)

theorem eval_at (query : B h → B k) (pad : B k) (x : B j → (span k).obj) (b : B h) (i : B j)
    (hc : contains (x i) (query b))
    (hu : ∀ u v, contains (x i) v → contains (x u) v → x u = x i) :
    eval query pad x b = query b + (x i).2.2 := by
  have he := packed_at (query ∘ shrink h) pad (x ∘ shrink j)
    (extend (le_max_right j h) b) (extend (le_max_left j h) i)
  simp only [Function.comp_apply, shrink_extend] at he
  exact he hc (fun u h₁ h₂ h₃ => hu _ _ ⟨h₁, h₂.trans_lt hc.2⟩ ⟨le_rfl, h₃⟩)

theorem eval_pad (query : B h → B k) (pad : B k) (x : B j → (span k).obj) (b : B h)
    (hc : ∀ i, ¬ contains (x i) (query b)) : eval query pad x b = pad := by
  have hg (i) : get (query b) pad (x i) = pad := by
    by_cases hi : query b < (x i).1
    · exact ite_eq_left hi
    · rw [get, ite_eq_right hi, ite_eq_right (fun h => hc i ⟨le_of_not_gt hi, h⟩)]
  simp only [eval, packed, Function.comp_apply, shrink_extend, hg]

end
end Unification.OmegaNetworks.Assembly.Intervals
end

/-!
# Carrying a public tape across the entire computation

Some protocols transport the physical payload only at termination.
Compose the control kernels first, and add a *single* identity on
the public tape. Its cost is independent of the number of stages.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire}
  {X Y : Snapshot.{v} F x y} {u s : ℕ} {L : Set (Table F)}

def Snapshot.hold (X : Snapshot.{v} F x y) (D : Format) (f : Val x → Val y → D.obj) :
    Snapshot.{v} F x y where
  state := X.state
  eval := X.eval
  port := X.port.pair D
  encode i a b := (X.encode i a b, f a b)

abbrev Snapshot.public (X : Snapshot.{v} F x y) : Snapshot.{v} F x y :=
  X.hold (.wire (.pair x y)) (fun a b => (a, b))

theorem Transforms.hold (h : Transforms F u L X Y s) (hu : 3 ≤ u) (D : Format)
    (f : Val x → Val y → D.obj) :
    Transforms F u L (X.hold D f) (Y.hold D f) (s + 4 * D.width) := by
  obtain ⟨k, hk, he⟩ := h
  have hid := Map.circuit (L := L) hu (Circuit.id F D)
  refine ⟨_, hk.par hid, fun i => ?_⟩
  change X.state at i
  obtain ⟨I, _, q, c, hq, hs⟩ := he i
  refine ⟨I, inferInstance, q, c, hq, ?_⟩
  rintro a b ⟨t, v⟩
  change k (X.encode i a b) t * (if f a b = v then 1 else 0) =
    ∑ j, @ite F ((Y.encode (q j) a b, f a b) = (t, v)) (Classical.propDecidable _) (c j) 0
  rw [hs]
  by_cases h : f a b = v <;> simp [h, Prod.mk.injEq]

/-- There is no extra identity charge at each step of the iteration. -/
theorem Transforms.stages (X : ℕ → Snapshot.{v} F x y) (cost : ℕ → ℕ)
    (j : ℕ) (hj : 0 < j)
    (steps : ∀ i < j, Transforms F u L (X i) (X (i + 1)) (cost i)) :
    Transforms F u L (X 0) (X j) (∑ i ∈ Finset.range j, cost i) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using steps 0 (by decide)
  | succ j hj ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => steps i (Nat.lt_succ_of_lt hi)).comp (steps j (by omega))

theorem Finishes.widen (h : Finishes F u L X s) {v : ℕ} {T : Set (Table F)}
    (hu : u ≤ v) (hL : L ⊆ T) : Finishes F v T X s :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen hu hL, he⟩

theorem Snapshot.public_start (X : Snapshot.{v} F x y) (i : X.state)
    (c : X.port.obj) (hc : ∀ a b, X.encode i a b = c) (hu : 3 ≤ u) :
    Map F u L (.wire (.pair x y)) X.public.port (fun z => X.public.encode i z.1 z.2)
      (4 * (wd x + wd y + 34 * X.public.port.width)) := by
  have h : Install.Depends (X.public.port.code ∘ (fun z => X.public.encode i z.1 z.2) ∘
      (bits (.pair x y)).symm) 1 := by
    rintro (j|j)
    · refine ⟨∅, by simp, fun a b _ => ?_⟩
      change X.port.code (X.encode i _ _) j = X.port.code (X.encode i _ _) j
      rw [hc, hc]
    · refine ⟨{j}, by simp, fun a b he => ?_⟩
      change bits (.pair x y) ((bits (.pair x y)).symm a) j = bits (.pair x y) ((bits (.pair x y)).symm b) j
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact he _ (by simp)
  apply Map.circuit hu
  have hk := h.bnet F
  rw [card_slots] at hk
  exact hk

theorem Transforms.public_end (h : Transforms F u L X Y s) {m : ℕ} (hu : 3 ≤ u)
    (stop : Finishes F u L Y.public m) (i : X.state) (c : X.port.obj)
    (hc : ∀ a b, X.encode i a b = c) :
    ∃ n ≤ 150 * (X.port.width + wd x + wd y) + s + m, Wide F u L x y (X.eval i) n := by
  have held := h.hold hu (.wire (.pair x y)) fun a b => (a, b)
  obtain ⟨n, hn, hnet⟩ := Finishes.start (X := X.public) hu i (X.public_start i c hc hu) (held.finish stop)
  refine ⟨n, hn.trans ?_, hnet⟩
  change 4 * (wd x + wd y + 34 * (X.port.pair (.wire (.pair x y))).width) +
    (s + 4 * (Format.wire (.pair x y)).width + m) + 4 * wd y ≤ _
  rw [Format.width_pair]
  rw [show (Format.wire (.pair x y)).width = wd x + wd y from card_slots (.pair x y)]
  omega

end Unification.OmegaNetworks.Assembly
end

section
/-! Parallel binary search on a vector of sorted addresses. -/

namespace Unification.OmegaNetworks.Assembly.Intervals
open Coloring
noncomputable section
variable (F : Type) [Field F] {h k t : ℕ}

theorem cheap_compare (hk : k ≤ t) :
    Cheap F 0 t (.pair (.addr k) (.addr k)) .bit (fun z => decide (z.1 < z.2)) 3 := by
  refine ⟨_, numeric_lt F k, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  ring_nf
  omega

abbrev Col (h k : ℕ) := Format.vec h (.addr k)

theorem vec_bound (h : ℕ) {A : Format} (hw : A.width ≤ 100 + t) :
    (Format.vec h A).width ≤ 2 ^ h * (100 + t) ^ 1 := by
  rw [Format.width_vec, pow_one]
  exact Nat.mul_le_mul_left _ hw

private theorem col_bound (h : ℕ) (hk : k ≤ t) : (Col h k).width ≤ 2 ^ h * (100 + t) ^ 1 :=
  vec_bound _ (by rw [Format.width_addr]; omega)

private abbrev State (h k : ℕ) := Format.pair (Col h k) (Col h h)

private def step (q : B h → B k) (d : ℕ) (x : (State h k).obj) : (State h k).obj :=
  (x.1, fun i => if q i < x.1 (jump d (x.2 i)) then x.2 i else jump d (x.2 i))

private def steps (q : B h → B k) (d : ℕ) (x : (State h k).obj) : (State h k).obj :=
  (x.1, fun i => seek x.1 (q i) d (x.2 i))

private theorem cheap_step (q : B h → B k) (d : ℕ) (hk : h + k ≤ t) :
    Cheap F h t (State h k) (State h k) (step q d) 20 := by
  have hl : (State h k).width ≤ 2 ^ h * (100 + t) ^ 1 := by
    simp only [State, Col, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have ha : k ≤ t := by omega
  have hb : h ≤ t := by omega
  have x := Cheap.id F hl
  have trial := ((Cheap.const F hl (col_bound h hb) (jump d)).pair x.snd).comp
    (Cheap.lookup F h t (.addr h) hb (by simp [hb]))
  have val := (x.fst.pair trial).comp (Cheap.lookup F h t (.addr k) hb (by simp [ha]))
  have query := Cheap.const F hl (col_bound h ha) q
  have lt := (query.pair val).zip.comp (Cheap.map _ fun _ : B h => cheap_compare F ha)
  have sel := ((x.snd.pair trial).zip.pair lt).zip.comp
    (Cheap.map _ fun _ : B h => (cheap_select F h).widen hb)
  convert (x.fst.pair sel).mono (d := 20) (by decide) using 1
  funext x
  apply Prod.ext
  · rfl
  · funext i
    by_cases he : q i < x.1 (jump d (x.2 i)) <;> simp [step, he]

private theorem cheap_steps (q : B h → B k) (hk : h + k ≤ t) :
    Cheap F h t (State h k) (State h k) (steps q h) 21 := by
  let A := State h k
  let C := 2 ^ h * (100 + t) ^ 20
  have run (d) : Circuit F A A (steps q d) (A.width + d * C) := by
    induction d with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact Circuit.id F A
    | succ d ih =>
      obtain ⟨m, h₁, h₂⟩ := cheap_step F q d hk
      have he : steps q (d + 1) = steps q d ∘ step q d := rfl
      rw [he, Nat.succ_mul]
      exact (h₁.comp ih).mono (by omega)
  obtain ⟨m, _, hm⟩ := cheap_step F q 0 hk
  refine ⟨_, run h, ?_⟩
  rw [pow_succ, ← mul_assoc (2 ^ h)]
  have ht := Nat.mul_le_mul_right C (show h ≤ t by omega)
  change A.width + A.width + (A.width + h * C) ≤ C * (100 + t)
  rw [mul_add, mul_comm C 100, mul_comm C t]
  change A.width + A.width + m ≤ C at hm
  omega

theorem cheap_seek (q : B h → B k) (hk : h + k ≤ t) :
    Cheap F h t (Col h k) (Perm h) (fun a b => seek a (q b) h 0) 23 := by
  have hb := col_bound h (show k ≤ t by omega)
  have hz := Cheap.const F hb (col_bound h (show h ≤ t by omega)) (fun _ => 0)
  exact (((Cheap.id F hb).pair hz).comp (cheap_steps F q hk)).snd

end
end Unification.OmegaNetworks.Assembly.Intervals
end

/-!
# Computing the status masks for a frozen core

Read the status of each neighbor once, then duplicate the short
mask at each block. The label serialization only permutes bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme
open Coloring

variable {F : Type} [Field F] (S : Scheme F)

private theorem serial_bits (A : Format) :
    ∃ e : (Format.addr A.width).pins → A.pins,
      ∀ x i, (Format.addr A.width).code (A.serial x) i = A.code x (e i) := by
  have h (k : slots (word A.width) ≃ A.pins) :
      ∃ e : (Format.addr A.width).pins → A.pins,
        ∀ x i, (Format.addr A.width).code
          (((A.code.trans (k.symm.arrowCongr (.refl _))).trans (Format.addr A.width).code.symm) x) i =
            A.code x (e i) := by
    refine ⟨k, fun x i => ?_⟩
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  exact h _

abbrev cutInput := S.format.pair (.vec S.m .bit)
private abbrev query := Format.pair (.vec S.m .bit) (.vec S.d (Perm S.m))
private abbrev statuses := Format.vec S.m (.vec S.d .bit)

private def labels (x : S.cutInput.obj) : (query S).obj :=
  (x.2, fun j i => (x.1 i).1 j)

private def emit (x : (S.cutInput.pair (statuses S)).obj) : S.cut.format.obj :=
  fun v => ((x.1.1 v).1, fun i => S.cutCode.serial ((x.1.1 v).2 i, x.1.2 v, x.2 v))

private theorem emit_net :
    Circuit F (S.cutInput.pair (statuses S)) S.cut.format (emit S)
      ((S.cutInput.pair (statuses S)).width + 2 * S.cut.format.width) := by
  obtain ⟨k, hk⟩ := serial_bits S.cutCode
  let pins (i : B S.m) (j : B S.h) : S.cutCode.pins → (S.cutInput.pair (statuses S)).pins
    | .inl a => .inl (.inl (i, .inr (j, a)))
    | .inr (.inl a) => .inl (.inr (i, a))
    | .inr (.inr a) => .inr (i, a)
  let read : S.cut.format.pins → (S.cutInput.pair (statuses S)).pins
    | (i, .inl j) => .inl (.inl (i, .inl j))
    | (i, .inr (j, a)) => pins i j (k a)
  refine Circuit.project read ?_
  rintro x ⟨i, j|⟨j, a⟩⟩
  · rfl
  · refine (hk ((x.1.1 i).2 j, x.1.2 i, x.2 i) a).trans ?_
    change _ = (S.cutInput.pair (statuses S)).code x (pins i j (k a))
    rcases k a with a | (a|a) <;> rfl

def cutCost := 4 * (10 * S.cutInput.width + 2 * S.cut.format.width + 3 * 2 ^ S.m * (100 + (S.m + 2 ^ S.d)) ^ 12)

theorem map_remove {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L S.cutInput S.cut.format (fun x => S.remove x.1 x.2) S.cutCost := by
  have a : Circuit F S.cutInput (query S) (labels S) (S.cutInput.width + 2 * (query S).width) :=
    Circuit.project (Sum.elim Sum.inr (fun z => Sum.inl (z.2.1, .inl (z.1, z.2.2))))
      (by rintro _ (i|j) <;> rfl)
  obtain ⟨m, h, hb⟩ := Cheap.neighbors F .bit S.m (S.m + 2 ^ S.d) S.d (Nat.le_add_right _ _)
    (Format.width_bit.le.trans ((Nat.two_pow_pos S.d).trans_le (Nat.le_add_left _ _))) (Nat.le_add_left _ _)
  let x := Circuit.id F S.cutInput
  have out := (x.pair (a.comp h)).comp (S.emit_net)
  simp only [Function.comp_def, id_eq] at out
  refine (Map.circuit hu out).mono ?_
  change (query S).width + (statuses S).width + m ≤ _ at hb
  rw [Format.width_pair S.cutInput (statuses S)]
  unfold cutCost
  rw [mul_assoc 3]
  omega

end Unification.OmegaNetworks.Assembly.Scheme
end

/-!
# Deterministic grouping and coloring

The chosen mixer minimizes the number of splits. The affine coloring
maximizes the number of matched units for this grouping. Unused
host positions have score zero.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Packing Coloring Finset
open scoped Classical

variable {X : Type} [Fintype X] {b k d : ℕ}

def ballots (f : X ↪ B b) (s : B k → X → B d) (i : B k) (j : B b) :=
  Function.extend f (s i) (fun _ => 0) j

theorem ballots_total (f : X ↪ B b) (s : B k → X → B d) (i : B k) :
    (∑ j, (ballots f s i j).val) = ∑ x, (s i x).val := by
  rw [← sum_subset (subset_univ (univ.map f)), sum_map]
  · simp [ballots, f.injective.extend_apply]
  · intro z _ hz
    have h : z ∉ Set.range f := by simpa using hz
    simp only [ballots, Function.extend_apply' _ _ _ h, Fin.val_zero]

def splitScore (N : X → Finset X) (delay : X → X → ℕ) (l : X → Cell k → ℝ)
    (i : B k) (x : X) : B k := ⟨splits N delay l i x, splits_le _ _ _ _ _⟩

theorem elected_best (N : X → Finset X) (delay : X → X → ℕ) (l : X → Cell k → ℝ)
    (f : X ↪ B b) :
    best N delay l (elect ⊥ (ballots f (splitScore N delay l))) := by
  intro q
  simpa only [ballots_total, splitScore] using elect_min (ballots f (splitScore N delay l)) q

def colorIndex (k : ℕ) : B (k + 1) ≃ Color k :=
  Fintype.equivOfCardEq (by simp [Color, Cell, pow_succ])

namespace Scheme.Posting

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

def colorScore (c : B (h - a + 1)) (v : G.V × Cell a) : B (h - a + S.e + 1) :=
  let row := Match.rows (p.records a ha g (colorIndex _ c) v)
  ⟨(univ.filter fun i => row.control.1 i).card, by
    refine (card_filter_le _ _).trans_lt ?_
    rw [card_univ, Fintype.card_fin, pow_succ]
    have : 0 < (2 : ℕ) ^ (h - a + S.e) := by positivity
    omega⟩

def color (f : G.V × Cell a ↪ B b) :=
  colorIndex (h - a) (elect ⊤ (ballots f (p.colorScore a ha g)))

theorem score_optimal (f : G.V × Cell a ↪ B b) (c : Color (h - a)) :
    p.score a ha g c ≤ p.score a ha g (p.color a ha g f) := by
  have he := elect_max (ballots f (p.colorScore a ha g)) ((colorIndex (h - a)).symm c)
  rw [ballots_total, ballots_total] at he
  change p.score a ha g ((colorIndex (h - a)) ((colorIndex (h - a)).symm c)) ≤ _ at he
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem elected_matching (f : G.V × Cell a ↪ B b) (σ : ℝ) (hB : 0 < B')
    (bounds : G.Bounded Δ D B') (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * B' * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    ∃ m : Matchings a ha g, m.color = p.color a ha g f ∧ p.Controls hu a ha g m ∧
      (G.X : ℝ) / 4 - (L.Z + σ) ≤ u * (m.count : ℝ) := by
  obtain ⟨m, hm, hc⟩ := p.matching hu a ha g σ hB bounds hbins slack
  obtain ⟨t, ht, ctl⟩ := p.all_colors hu a ha g (p.color a ha g f)
  refine ⟨t, ht, ctl, hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  rw [Nat.cast_le, ← p.match_score hu a ha g m hm, ← p.match_score hu a ha g t ctl, ht]
  exact p.score_optimal a ha g f _

end Scheme.Posting
end Unification.OmegaNetworks.Assembly
end

/-! The bucket ordinal is the occurrence rank in the vector of dyadic levels. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.PackRank

open Coloring
variable {h k V l : ℕ}

def code (x : B k) : B k :=
  ⟨Nat.clog 2 x.val, (Nat.clog_le_of_le_pow x.isLt.le).trans_lt Nat.lt_two_pow_self⟩

def assign (x : B h → B k) (i : B h) := (code (x i), groupRank (code ∘ x) i)

private theorem ranked {n : ℕ} (z : B h → Fin n) (i : B h) :
    ((Fintype.orderIsoFinOfCardEq {u // z u = z i} rfl).symm ⟨i, rfl⟩).val =
      Control.rank z i := by
  let S := {u // z u = z i}
  let f (x : S) : Fin (Fintype.card S) := ⟨Control.rank z x.val, by
    rw [show Fintype.card S = Control.histogram z (z i) none by
      unfold S; rw [Fintype.card_subtype, Control.histogram_none]]
    exact (Control.rank_lt z x.val).trans_eq (congrArg (fun w => Control.histogram z w none) x.2)⟩
  have hf : StrictMono f := fun u v h => Control.rank_mono z (u.2.trans v.2.symm) h
  let e := Fintype.orderIsoFinOfCardEq S rfl
  have he := congrFun (hf.comp e.strictMono).eq_id (e.symm ⟨i, rfl⟩)
  simp only [Function.comp_apply, OrderIso.apply_symm_apply, id_eq] at he
  exact (congrArg Fin.val he).symm

theorem correct (p : Payload h V l) (x : B h → B k) (hx : ∀ i, (x i).val = p.length i)
    (i : B h) :
    (assign x i).1.val = (p.seat.write i).1.val ∧
      (assign x i).2.val = (p.seat.write i).2.val := by
  let z (j : B h) := (p.seat.write j).1
  have hz (j : B h) : (code (x j)).val = (z j).val := by
    change Nat.clog 2 (x j).val = Nat.clog 2 (max 1 (p.length j))
    rw [hx]
    rcases le_total 1 (p.length j) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Nat.clog_of_right_le_one h, Nat.clog_of_right_le_one le_rfl]
  refine ⟨hz i, ?_⟩
  change (groupRank (code ∘ x) i).val =
    ((Fintype.orderIsoFinOfCardEq {u // z u = z i} rfl).symm ⟨i, rfl⟩).val
  rw [ranked, groupRank_val, Control.rank, Control.rank, Control.histogram_some, Control.histogram_some]
  congr 1
  ext j
  simp [Fin.ext_iff, hz]

end Unification.OmegaNetworks.Assembly.PackRank
end

/-! Near-linear circuit for assigning the ordered slots of a payload bank. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.PackRank
open Coloring

variable {k : ℕ}

private def scan (x : B k) : ℕ → B k
  | 0 => 0
  | m + 1 => if h : m < k then
      if 2 ^ m < x.val then ⟨m + 1, (Nat.succ_le_of_lt h).trans_lt Nat.lt_two_pow_self⟩ else scan x m
    else scan x m

private theorem scan_eq (x : B k) (n : ℕ) (hn : n ≤ k) (hx : x.val ≤ 2 ^ n) :
    (scan x n).val = Nat.clog 2 x.val := by
  have h := Nat.clog_le_of_le_pow hx
  induction n with
  | zero => simp only [scan, Fin.val_zero]; omega
  | succ m ih =>
    rw [scan, dite_eq_left (by omega)]
    by_cases hm : 2 ^ m < x.val
    · rw [ite_eq_left hm]
      have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hm
      change m + 1 = _
      omega
    · rw [ite_eq_right hm]
      exact ih (by omega) (le_of_not_gt hm) (Nat.clog_le_of_le_pow (le_of_not_gt hm))

variable (F : Type) [Field F]

private abbrev Cell (k : ℕ) := Format.pair (.addr k) (.addr k)

private theorem step (key level : B k) : Cheap F 0 k (Cell k) (Cell k)
    (fun y => (y.1, if key < y.1 then level else y.2)) 12 := by
  have hi : (Cell k).width ≤ 2 ^ 0 * (100 + k) ^ 2 := by simp [Cell]; ring_nf; omega
  have hw : (Format.addr k).width ≤ 2 ^ 0 * (100 + k) ^ 2 := by simp; ring_nf; omega
  have x := Cheap.id F hi
  have lt := ((Cheap.const F hi hw key).pair x.fst).comp (Intervals.cheap_compare F le_rfl)
  have sel := (((Cheap.const F hi hw level).pair x.snd).pair lt).comp (cheap_select F k)
  convert (x.fst.pair sel).mono (d := 12) (by decide) using 1
  funext y
  by_cases h : key < y.1 <;> simp [h]

theorem cheap_code (k : ℕ) : Cheap F 0 k (.addr k) (.addr k) code 16 := by
  let C := 2 ^ 0 * (100 + k) ^ 12
  have hw : (Format.addr k).width ≤ 2 ^ 0 * (100 + k) ^ 1 := by simp
  have net (n : ℕ) (hn : n ≤ k) :
      Circuit F (.addr k) (Cell k) (fun x => (x, scan x n)) ((n + 1) * C) := by
    induction n with
    | zero =>
      obtain ⟨m, hm, hb⟩ := ((Cheap.id F hw).pair (Cheap.const F hw hw 0)).mono (d := 12) (by decide)
      change Circuit F (.addr k) (Cell k) (fun x => (x, 0)) (1 * C)
      exact hm.mono (by unfold C; omega)
    | succ n ih =>
      have hh : n < k := hn
      let a : B k := ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) hh⟩
      let b : B k := ⟨n + 1, hn.trans_lt Nat.lt_two_pow_self⟩
      obtain ⟨m, hm, hb⟩ := step F a b
      have he : (fun x : B k => (x, scan x (n + 1))) =
          (fun y : (Cell k).obj => (y.1, if a < y.1 then b else y.2)) ∘ (fun x => (x, scan x n)) := by
        funext x
        rw [scan, dite_eq_left hh]
        rfl
      rw [he, Nat.succ_mul]
      exact ((ih hh.le).comp hm).mono (Nat.add_le_add_left (by unfold C; omega) _)
  have he : (fun x : B k => (x, scan x k)) = fun x => (x, code x) :=
    funext fun x => Prod.ext rfl (Fin.ext (scan_eq x k le_rfl x.isLt.le))
  have hn := net k le_rfl
  rw [he] at hn
  have hc : Cheap F 0 k (.addr k) (Cell k) (fun x => (x, code x)) 13 := by
    refine ⟨_, hn, ?_⟩
    simp only [Cell, Format.width_pair, Format.width_addr]
    have hk : k ≤ C := by
      unfold C
      simpa using (show k ≤ 100 + k by omega).trans (Nat.le_pow (by decide : 0 < 12))
    rw [pow_succ, ← mul_assoc (2 ^ 0)]
    change k + (k + k) + (k + 1) * C ≤ C * (100 + k)
    nlinarith
  exact hc.snd.mono (by decide)

theorem cheap (h k : ℕ) :
    Cheap F h (h + k) (.vec h (.addr k)) (.vec h (.pair (.addr k) (.addr h))) assign 110 := by
  have levels := Cheap.map _ (fun _ : B h => (cheap_code F k).widen (show k ≤ h + k by omega))
  have rank := levels.comp (cheap_groupRank F h k)
  exact (levels.pair rank).zip.mono (by decide)

end Unification.OmegaNetworks.Assembly.PackRank
end

/-!
# Distributing host records to dyadic slots

At each level, sort a one-bit key stably. The hosts of that level
come first, in increasing input order. Replace all inactive rows
by the padding value and retain the physical bucket's prefix.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Redistribute

open Coloring Transcript

variable {m w V k : ℕ}

abbrev input (m w : ℕ) (A : Format) := Format.pair (.vec m (.addr w)) (.vec m A)
abbrev output (m V k : ℕ) (A : Format) := Fmt.pi (fun _ : Slot (2 ^ m) V k => A)

def flag (l : ℕ) (x : B w) : B 1 := if (PackRank.code x).val = l then 0 else 1

def index (s : Slot (2 ^ m) V k) : B m := s.2.castLE (min_le_left _ _)

def mask (A : Format) (pad : A.obj) (x : (input m 1 A).obj) (i : B m) : A.obj :=
  if x.1 i = 0 then x.2 i else pad

def bucket (l : ℕ) (A : Format) (pad : A.obj) (x : (input m w A).obj) :=
  let f := flag l ∘ x.1
  mask A pad (f, x.2) ∘ Coloring.order f

def eval (A : Format) (pad : A.obj) (x : (input m w A).obj) : (output m V k A).obj :=
  fun s => bucket s.1.val A pad x (index s)

private theorem zero_rank (f : B m → B 1) (i : B m) (h : f i = 0) :
    ((Coloring.order f).symm i).val = Control.rank f i := by
  let a := f ∘ Coloring.order f
  let j := (Coloring.order f).symm i
  have hj : a j = 0 := by simp [a, j, h]
  have hz : a 0 = a j := le_antisymm (order_mono f (Fin.zero_le _)) (by rw [hj]; exact Fin.zero_le _)
  have hl : leader a j = 0 :=
    le_antisymm ((leader_spec a (order_mono f) j).2 0 hz) (Fin.zero_le _)
  rw [← groupRank_val]
  change j.val = (j - leader a j).val
  rw [hl, sub_zero]

private theorem position (p : Payload m V k) (x : B m → B w) (hx : ∀ i, (x i).val = p.length i)
    (s : Slot (2 ^ m) V k) (i : B m) :
    p.seat.write i = s ↔ (flag s.1.val ∘ x) i = 0 ∧ Coloring.order (flag s.1.val ∘ x) (index s) = i := by
  let f := flag s.1.val ∘ x
  have hk (j : B m) : f j = 0 ↔ (PackRank.code (x j)).val = s.1.val := by
    simp [f, flag]
  obtain ⟨hl, hr⟩ := PackRank.correct p x hx i
  change (PackRank.code (x i)).val = _ at hl
  have he : f i = 0 ↔ (p.seat.write i).1 = s.1 := by rw [hk, hl, Fin.ext_iff]
  have hpos (h : f i = 0) : ((Coloring.order f).symm i).val = (p.seat.write i).2.val := by
    rw [zero_rank f i h, ← hr]
    change _ = (groupRank (PackRank.code ∘ x) i).val
    rw [groupRank_val, Control.rank, Control.rank, Control.histogram_some, Control.histogram_some]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, h, hk, Fin.ext_iff,
      (hk i).mp h]
  change p.seat.write i = s ↔ f i = 0 ∧ Coloring.order f (index s) = i
  constructor
  · intro h
    have hf := he.mpr (congrArg Sigma.fst h)
    refine ⟨hf, (Coloring.order f).eq_symm_apply.mp (Fin.ext ?_)⟩
    rw [hpos hf, h]
    rfl
  · rintro ⟨hf, hi⟩
    have hr' := (hpos hf).symm.trans (congrArg Fin.val ((Coloring.order f).eq_symm_apply.mpr hi).symm)
    have he' := he.mp hf
    change (p.seat.write i).2.val = s.2.val at hr'
    generalize p.seat.write i = u at *
    obtain ⟨l, a⟩ := u
    obtain ⟨r, b⟩ := s
    change l = r at he'
    subst r
    exact congrArg (Sigma.mk l) (Fin.ext hr')

theorem correct (p : Payload m V k) (A : Format) (pad : A.obj) (x : (input m w A).obj)
    (hx : ∀ i, (x.1 i).val = p.length i) :
    eval A pad x = fun s => (p.seat.read s).elim pad x.2 := by
  funext s
  let f := flag s.1.val ∘ x.1
  let i := Coloring.order f (index s)
  change (if f i = 0 then x.2 i else pad) = _
  cases hr : p.seat.read s with
  | none =>
    have hf : f i ≠ 0 := by
      intro h
      have he := (p.seat.valid s i).mpr ((position p x.1 hx s i).mpr ⟨h, rfl⟩).symm
      rw [hr] at he
      contradiction
    simp [hf]
  | some j =>
    obtain ⟨hj, hi⟩ := (position p x.1 hx s j).mp ((p.seat.valid s j).mp hr).symm
    change i = j at hi
    rw [hi, ite_eq_left hj]
    rfl

end Unification.OmegaNetworks.Assembly.Redistribute
end

/-! Only the address metadata passes through comparison sorting. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Redistribute
open Coloring
open scoped Classical

variable (F : Type) [Field F] {m w : ℕ}

private theorem cheap_flag (l w : ℕ) : Cheap F 0 (w + 1) (.addr w) (.addr 1) (flag l) 24 := by
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + (w + 1)) ^ 1 := by simp; omega
  have hb : (Format.addr 1).width ≤ 2 ^ 0 * (100 + (w + 1)) ^ 1 := by rw [Format.width_addr]; simp; omega
  by_cases h : l < 2 ^ w
  · let y : B w := ⟨l, h⟩
    have lev := (PackRank.cheap_code F w).widen (show w ≤ w + 1 by omega)
    have eq := (lev.pair (Cheap.const F hw hw y)).comp (cheap_eq F (show w ≤ w + 1 by omega))
    have choices := (Cheap.const F hw hb 0).pair (Cheap.const F hw hb 1)
    have send := (choices.pair eq).comp ((cheap_select F 1).widen (show 1 ≤ w + 1 by omega))
    convert send.mono (d := 24) (by decide) using 1
    funext x
    by_cases h : (PackRank.code x).val = l <;> simp [flag, Fin.ext_iff, y, h]
  · convert (Cheap.const F hw hb 1).mono (d := 24) (by decide) using 1
    funext x
    exact ite_eq_right (ne_of_lt ((PackRank.code x).isLt.trans_le (le_of_not_gt h)))

private theorem mask_cost (A : Format) (pad : A.obj) (m : ℕ) :
    Circuit F (input m 1 A) (.vec m A) (mask A pad) (2 ^ m * (1 + 69 * A.width)) := by
  let R := input m 1 A
  let D := Format.vec m A
  have h : Install.Depends (D.code ∘ mask A pad ∘ R.code.symm) 2 := by
    rintro ⟨i, j⟩
    let fromKey (k : (Format.addr 1).pins) : R.pins := .inl (i, k)
    let out : R.pins := .inr (i, j)
    let S := Finset.univ.image fromKey
    have hS : S.card ≤ 1 := Finset.card_image_le.trans_eq (Format.width_addr 1)
    refine ⟨insert out S, (Finset.card_insert_le _ _).trans (by omega), fun x y he => ?_⟩
    let a := R.code.symm x
    let b := R.code.symm y
    have hk : a.1 i = b.1 i := by
      apply (Format.addr 1).code.injective
      funext k
      change R.code a (fromKey k) = R.code b (fromKey k)
      simpa only [a, b, Equiv.apply_symm_apply] using he (fromKey k)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem fromKey (Finset.mem_univ _)))
    have hb : A.code (a.2 i) j = A.code (b.2 i) j := by
      change R.code a out = R.code b out
      simpa only [a, b, Equiv.apply_symm_apply] using he out (Finset.mem_insert_self _ _)
    change A.code (mask A pad a i) j = A.code (mask A pad b i) j
    unfold mask
    rw [hk]
    split <;> first | exact hb | rfl
  refine (h.bnet F).mono ?_
  change R.width + 68 * D.width ≤ _
  simp only [R, D, input, Format.width_pair, Format.width_vec]
  rw [Format.width_addr]
  exact le_of_eq (by ring)

def budget (m w v : ℕ) := 2 ^ m * (v + (101 + m + w) ^ 60)

theorem bound_width {v : ℕ} (A : Format) (ha : A.width ≤ v) (m w : ℕ) :
    (input m w A).width ≤ budget m w v := by
  simp only [input, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, budget]
  have h := Nat.le_pow (a := 101 + m + w) (by decide : 0 < 60)
  exact Nat.mul_le_mul_left _ (by omega)

def prepare (A : Format) (l : ℕ) (pad : A.obj) (x : (input m w A).obj) : (exchangeIn A m).obj :=
  (Coloring.order (flag l ∘ x.1), mask A pad (flag l ∘ x.1, x.2))

theorem prepare_cost {v : ℕ} (A : Format) (ha : A.width ≤ v) (l : ℕ) (pad : A.obj) :
    Circuit F (input m w A) (exchangeIn A m) (prepare A l pad) (100 * budget m w v) := by
  let B := budget m w v
  have hC := Nat.le_pow (a := 101 + m + w) (by decide : 0 < 60)
  have hb (k c) (hk : k ≤ m + w + 1) (hc : c ≤ 60) : 2 ^ m * (100 + k) ^ c ≤ B := by
    unfold B budget
    exact Nat.mul_le_mul_left _ (((Nat.pow_le_pow_left (by omega : 100 + k ≤ 101 + m + w) _).trans
      (Nat.pow_le_pow_right (by omega) hc)).trans (Nat.le_add_left _ _))
  have h₀ : (input m 1 A).width ≤ B := by
    simp only [input, Format.width_pair, Format.width_vec, ← mul_add]
    exact Nat.mul_le_mul_left _ (by omega : 1 + A.width ≤ v + (101 + m + w) ^ 60)
  have h₁ : (Format.vec m A).width ≤ B := (by rw [Format.width_pair] at h₀; omega)
  have h₂ : (Column m 1).width ≤ B := (by rw [Format.width_pair] at h₀; exact (Nat.le_add_right _ _).trans h₀)
  obtain ⟨r, hr, hr'⟩ := Cheap.map _ (fun _ : Coloring.B m => cheap_flag F l w)
  obtain ⟨s, hs, hs'⟩ := cheap_order F m 1
  have pre := hr.par (Circuit.id F (.vec m A))
  have take := Circuit.project (F := F) (A := input m 1 A) (D := Column m 1) (f := Prod.fst)
    Sum.inl (fun _ _ => rfl)
  have ord := take.comp hs
  have hmask : 2 ^ m * (1 + 69 * A.width) ≤ 69 * B := by
    unfold B budget
    rw [mul_left_comm 69]
    exact Nat.mul_le_mul_left _ (by omega)
  have h := pre.comp (ord.pair (mask_cost F A pad m))
  have hr'' := hr'.trans (hb _ _ (by omega) (by decide))
  have hs'' := hs'.trans (hb _ _ (by omega) (by decide))
  exact h.mono (by omega)

end Unification.OmegaNetworks.Assembly.Redistribute
end

/-! Each level uses a single controlled exchange of whole records. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Redistribute
open Coloring Transcript
open scoped Classical

variable {F : Type} [Field F] {m w V k u v c : ℕ} {L : Set (Table F)}

def cost (m k w v c : ℕ) := 10000 * (k + 1) * (c + budget m w v)

private theorem one (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (A : Format) (ha : A.width ≤ v)
    (pad : A.obj) (l : ℕ) :
    Map F u L (input m w A) (.vec m A) (bucket l A pad) (4 * c + 1400 * budget m w v) := by
  have p := Map.circuit (L := L) hu (prepare_cost F A ha l pad (m := m) (w := w))
  have h := p.then_kernel (permutation_kernel A hu ht ha)
  have he (x : (input m w A).obj) (y : (Format.vec m A).obj) :
      exchange A F (prepare A l pad x) y = if bucket l A pad x = y then 1 else 0 := by
    change (if Function.Bijective (Coloring.order (flag l ∘ x.1)) ∧ y = bucket l A pad x
      then (1 : F) else 0) = _
    simp [eq_comm]
  simp only [he] at h
  have hb : 2 ^ m * (m + v + 1) ≤ budget m w v := by
    have := Nat.le_pow (a := 101 + m + w) (by decide : 0 < 60)
    exact Nat.mul_le_mul_left _ (by omega)
  have hg := h.mono (n := 4 * c + 1400 * budget m w v) (by linarith only [hb])
  unfold Map
  convert hg using 1
  funext x y
  split_ifs <;> rfl

private theorem output_width (A : Format) :
    (output m V k A).width ≤ (k + 1) * (2 ^ m * A.width) := by
  have hc : Fintype.card (Slot (2 ^ m) V k) ≤ (k + 1) * 2 ^ m := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin (k + 1), 2 ^ m := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_fin]; exact min_le_left _ _
      _ = _ := by simp
  simp only [output, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

/-- Total redistribution, including when a bucket has too many entries.
In that case only the entries in its physical seats are retained. -/
theorem realize (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (A : Format) (ha : A.width ≤ v)
    (pad : A.obj) :
    Map F u L (input m w A) (output m V k A) (eval A pad) (cost m k w v c) := by
  let I := input m w A
  let J := Fmt.pi (fun _ : Fin (k + 1) => I)
  let K := Fmt.pi (fun _ : Fin (k + 1) => Format.vec m A)
  let D := output m V k A
  have copy : Circuit F I J (fun x _ => x) (I.width + 2 * J.width) :=
    Circuit.project (fun a => a.2) (fun _ _ => rfl)
  have p := Map.family (fun i : Fin (k + 1) => one (L := L) (w := w) hu ht A ha pad i.val)
  have cut : Circuit F K D (fun x s => x s.1 (index s)) (K.width + 2 * D.width) :=
    Circuit.project (fun j => ⟨j.1.1, index j.1, j.2⟩) (fun _ _ => rfl)
  have h := ((Map.circuit hu copy).comp p).comp (Map.circuit hu cut)
  let b := budget m w v
  have hi : I.width ≤ b := bound_width A ha m w
  have hv : 2 ^ m * A.width ≤ b := Nat.mul_le_mul_left _ (ha.trans (Nat.le_add_right _ _))
  have hj : J.width ≤ (k + 1) * b := by simpa [J] using Nat.mul_le_mul_left (k + 1) hi
  have hk : K.width ≤ (k + 1) * b := by simpa [K] using Nat.mul_le_mul_left (k + 1) hv
  have hd : D.width ≤ (k + 1) * b := (output_width A).trans (Nat.mul_le_mul_left _ hv)
  refine h.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  change 4 * (I.width + 2 * J.width) + (k + 1) * (4 * c + 1400 * b) + 4 * (K.width + 2 * D.width) ≤
    10000 * (k + 1) * (c + b)
  linarith only [hi, hj, hk, hd, Nat.zero_le b, Nat.zero_le c, Nat.zero_le (k * b), Nat.zero_le (k * c)]

end Unification.OmegaNetworks.Assembly.Redistribute
end
