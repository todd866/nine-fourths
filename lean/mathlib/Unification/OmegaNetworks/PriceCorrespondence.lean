-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceRepost

open Unification.OmegaNetworks.Compression.Rounds

/-! # Consistency of the reserved slot of a matched good unit -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {t : Bool} {e : U.G.E} {f : V.G.E}

private theorem addr_aux {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) (p q : Cell h) (he : i = j) (hp : p = q) :
    (⟨i, ancestor hi p⟩ : Chart.Address) = ⟨j, ancestor hj q⟩ := by cases he; cases hp; rfl

theorem Agree.address (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.address (U.Z.link e) = Chart.address (V.Z.link f) := by
  have hd := (c.contact r he hf).1.depth
  have hm : U.Z.π (U.G.ix e) = V.Z.π (V.G.ix f) := by rw [c.mix, r.ix]
  exact addr_aux _ _ _ _ hd hm

private theorem drop_addr {k l : ℕ} (b : ℕ) (hg : l = k - b) (x : Cell k) :
    (⟨l, fun i => suffix b x (Fin.cast hg i)⟩ : Chart.Address) = ⟨k - b, suffix b x⟩ := by
  subst l; rfl

theorem Agree.drop_address (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.address (dropContact a (U.Z.link e)) = Chart.address (dropContact a (V.Z.link f)) := by
  let d (p : Chart.Address) : Chart.Address := ⟨p.1 - a, suffix a p.2⟩
  calc
    _ = d (Chart.address (U.Z.link e)) := drop_addr a _ _
    _ = d (Chart.address (V.Z.link f)) := congrArg d (c.address r he hf)
    _ = _ := (drop_addr a _ _).symm

abbrev Fiber (U : Setup S h u a Δ D Y w B') (e : U.G.E) :=
  Dispatch.LinkFiber U.Z.good U.Z.link (U.Z.link e)

private theorem Agree.link_maps (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z)
    (hg : U.Z.good e) (hs : U.Z.group (U.G.ix e) = σ) (p : U.Fiber e) :
    ∃ q : V.Fiber f, linkName U.post p.val.val = linkName V.post q.val.val := by
  obtain ⟨⟨b, hb⟩, hl⟩ := p
  change U.Z.link b = U.Z.link e at hl
  have hc : U.contact b = U.contact e := congrArg Sigma.fst hl
  have hroot : Scheme.side U.G b t = v := by rw [← U.ends, hc, U.ends, he]
  have hleaf : U.Z.leaf ((demands U.G).point b t) = U.Z.leaf ((demands U.G).point e t) := by
    rw [U.Z.routes b hb, U.Z.routes e hg, hl]
  have hgroup : U.Z.group (U.G.ix b) = σ := by
    exact ((U.Z.group_end b t).symm.trans ((congrArg (Site.group a) hleaf).trans
      (U.Z.group_end e t))).trans hs
  obtain ⟨j, hj, hroot', r'⟩ := c.fwd b t hb hgroup hroot
  have heq : V.Z.link j = V.Z.link f := by
    apply Chart.address_inj
    · change V.contact j = V.contact f
      apply unique_contact ((V.ends j t).trans hroot') ((V.ends f t).trans hf)
      rw [V.ends, V.ends, ← r'.label, ← r.label, ← U.ends, ← U.ends, hc]
    · rw [← c.address r' hroot hroot', ← c.address r he hf, hl]
  exact ⟨⟨⟨j, hj⟩, heq⟩, r'.name false⟩

variable [NeZero Y] [NeZero w]

theorem Agree.slot (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z)
    (hg : U.Z.good e) (hg' : V.Z.good f) (hs : U.Z.group (U.G.ix e) = σ) :
    (U.delivery.slot ⟨e, hg⟩).val = (V.delivery.slot ⟨f, hg'⟩).val := by
  have hs' : V.Z.group (V.G.ix f) = σ := by rw [← r.ix, ← c.group, hs]
  let i : U.Fiber e := ⟨⟨e, hg⟩, rfl⟩
  let j : V.Fiber f := ⟨⟨f, hg'⟩, rfl⟩
  have h₁ := linkName_inj U.post U.hu U.Z (U.Z.link e)
  have h₂ := linkName_inj V.post V.hu V.Z (V.Z.link f)
  obtain ⟨p, hp⟩ := Dispatch.equivalent _ _ h₁ h₂ (c.link_maps r he hf hg hs)
    (c.symm.link_maps r.symm hf he hg' hs')
  have hij : p i = j := h₂ ((hp i).trans (r.name false))
  have heq := U.local_delivery.slot_congr V.local_delivery p hp (c.contact r he hf).2 i
  rw [hij] at heq
  exact heq

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # A reset label consists of span headers and one encoded contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset

open Coloring
variable {F : Type} [Field F] {m d h e ℓ cap : ℕ}

/-- Outside the stated span length the decoder sees zeros. -/
def totalize (w : B e → ℕ) (x : Positions w → Bool) (s : B e) (i : ℕ) :=
  if H : i < w s then x ⟨s, ⟨i, H⟩⟩ else false

def pattern (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F)
    (r : (Post.record d e ℓ (.addr cap)).obj) : Pattern F d 0 e where
  width _ t := len (r.2.1 t).1
  direction _ t := (r.2.1 t).2.1
  peer _ t := if (r.2.1 t).2.2.1 then some ((r.2.1 t).2.2.2.1, 0, (r.2.1 t).2.2.2.2) else none
  value _ x := if r.1 then decode r.2.2
    (totalize (fun t => len (r.2.1 t).1) (fun i => x i.1 i.2)) else 1

abbrev scheme (m d h e ℓ cap : ℕ) (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F) : Scheme F :=
  ⟨m, d, h, 0, e, Post.width d e ℓ cap, pattern len decode ∘ (Post.record d e ℓ (.addr cap)).serial.symm⟩

variable (len : B ℓ → ℕ) (decode : B cap → (B e → ℕ → Bool) → F)
local notation "U" => scheme m d h e ℓ cap len decode

theorem table_eq (out : (U).format.obj) (v : (U).Vtx) (r : (Post.record d e ℓ (.addr cap)).obj)
    (hr : (U).pattern out v = pattern len decode r) (x : (U).LocalPin out v → Bool) :
    (U).table out v x = if r.1 then
      decode r.2.2 (totalize (fun t => (U).width out (v, t)) x) else 1 := by
  have eq (P : Pattern F d 0 e) (he : P = pattern len decode r) (j : B 0)
      (z : Positions (P.width j) → Bool) :
      P.value j (fun s i => z ⟨s, i⟩) =
        if r.1 then decode r.2.2 (totalize (P.width j) z) else 1 := by
    subst P
    rfl
  exact eq _ hr _ x

end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-! # Dictionaries shared by all occurrences in one reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset
open Coloring Packing
open scoped Classical

variable {F : Type} (S : Scheme F) (u e cap : ℕ)

structure Book (S : Scheme F) (u e cap : ℕ) where
  ord : B S.ℓ ≃ B S.ℓ
  d : ℕ
  len : B d → ℕ
  put : ℕ → B d
  zero : len 0 = 0
  unit : len (put u) = u

namespace Book

abbrev lenBits (W : Finset ℕ) := Nat.clog 2 (W.card + 3)

private theorem dictionary (W : Finset ℕ) :
    ∃ f : (ℕ → B (lenBits W)) × (B (lenBits W) → ℕ), f.2 0 = 0 ∧
      f.2 (f.1 u) = u ∧ ∀ j ∈ W, f.2 (f.1 j) = j := by
  let U := insert 0 (insert u W)
  have hc : U.card ≤ W.card + 3 :=
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))).trans
      (Nat.le_succ _)
  obtain ⟨i⟩ : Nonempty (↥U ↪ B (lenBits W)) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_coe, Fintype.card_fin]
    exact hc.trans (Nat.le_pow_clog (by decide) _))
  let a : ↥U := ⟨0, by simp [U]⟩
  let k := i.trans (Equiv.swap (i a) 0).toEmbedding
  let len := Function.extend k Subtype.val (fun _ => 0)
  let put (j : ℕ) := if h : j ∈ U then k ⟨j, h⟩ else 0
  have hl (j : ℕ) (h : j ∈ U) : len (put j) = j := by
    simp only [put, dite_eq_left h, len, k.injective.extend_apply]
  have hz : len 0 = 0 := by
    rw [← show k a = 0 from Equiv.swap_apply_left _ _]
    exact k.injective.extend_apply _ _ a
  exact ⟨(put, len), hz, hl _ (by simp [U]), fun j hj => hl j (by simp [U, hj])⟩

variable (ord : B S.ℓ ≃ B S.ℓ) (W : Finset ℕ)

def make : Book S u e cap where
  ord := ord
  d := lenBits W
  len := (dictionary u W).choose.2
  put := (dictionary u W).choose.1
  zero := (dictionary u W).choose_spec.1
  unit := (dictionary u W).choose_spec.2.1

theorem represent {j : ℕ} (hj : j ∈ W) :
    let b := make S u e cap ord W
    b.len (b.put j) = j :=
  (dictionary u W).choose_spec.2.2 _ hj

variable {S u e cap} [Field F] [Fintype F] (b : Book S u e cap)

abbrev scheme (m' d' h' : ℕ) :=
  Reset.scheme m' d' h' e b.d cap b.len (decoder b.ord u cap)

variable {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h a : ℕ}
  {G : HostNet F L h u} {r : S.format.obj} (p : S.Posting r G)
  {B' W' : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D)

def size : Face p q → B b.d := b.put ∘ visibleWidth p q

def payload (v : Cell a × q.vertex) (seat : Visible p q v ↪ B e) : B cap :=
  canonical b.ord u cap (localEval p q v seat)

end Book
end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-! # Matching reset deliveries on corresponding leaves -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)

abbrev Occ := Dispatch.Base U.Z.leaf (v, x)
abbrev End := GoodEnd U.Z.leaf (demands U.G).point U.Z.good (v, x)

theorem end_root (q : U.End v x) : Scheme.side U.G q.val.1.val q.val.2 = v :=
  (point_side ..).symm.trans (congrArg (fun y : Site U.G.V h => y.1) q.2)

theorem end_group (q : U.End v x) :
    U.Z.group (U.G.ix q.val.1.val) = Site.group a (v, x) :=
  (U.Z.group_end ..).symm.trans (congrArg (Site.group a) q.2)

variable [NeZero Y] [NeZero w]

def data : Dispatch.Site (U.Occ v x) (U.End v x) Y :=
  Dispatch.site U.delivery (occName (G := U.G)) (endName U.post) (v, x)

private def port (q : U.End v x) :=
  dropSlot (hb := U.Z.depth) (cap := U.Z.capacity) (Y := Y) a U.Z.lo (v, x)
    (portOf U.Z.leaf (demands U.G).point U.Z.good U.Z.link U.Z.outlet
      (fun z => U.Z.capacity z.1) Y U.delivery.agree U.delivery.slot q)

private theorem port_key (q : U.End v x) :
    U.chart.plugKey U.G.cs (relHi a U.Z.depth) U.Z.capacity _ (U.port v x q) =
      (q.val.2, U.chart.label v (Scheme.side U.G q.val.1.val (!q.val.2)),
       Chart.address (dropContact a (U.Z.link q.val.1.val)), (U.delivery.slot q.val.1).val) := by
  rw [← U.ends]
  rfl

variable {U v x} {V : Setup S h u a Δ D Y w B'} {σ : Cell a} {z : V.G.V}
  (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)

include c hx in
theorem Agree.output {q : U.End v x} {q' : V.End z x}
    (ht : q.val.2 = q'.val.2) (r : Related U V v z q.val.2 q.val.1.val q'.val.1.val) :
    (U.data v x).output q = (V.data z x).output q' := by
  have he := U.end_root v x q
  have hf := V.end_root z x q'
  rw [← ht] at hf
  have haddr := c.drop_address r he hf
  have hslot := c.slot r he hf q.val.1.property q'.val.1.property ((U.end_group v x q).trans hx)
  have hp : U.chart.plugKey U.G.cs (relHi a U.Z.depth) U.Z.capacity _ (U.port v x q) =
      V.chart.plugKey V.G.cs (relHi a V.Z.depth) V.Z.capacity _ (V.port z x q') := by
    rw [port_key, port_key, ← ht, r.label, haddr, hslot]
  exact U.chart.plugs_eq U.G.cs (relHi a U.Z.depth) U.Z.capacity
    V.chart V.G.cs (relHi a V.Z.depth) V.Z.capacity c.relative c.symm.relative
    U.bound V.bound (Site.drop a (v, x)).2 (U.port v x q) (V.port z x q') hp

include c hx in
private theorem Agree.occ_map (p : U.Occ v x) :
    ∃ p' : V.Occ z x, (U.data v x).occurrence p = (V.data z x).occurrence p' ∧
      (U.data v x).load p = (V.data z x).load p' := by
  obtain ⟨⟨t, j⟩, he⟩ := p
  have ht : t = v := congrArg (fun p : Site U.G.V h => p.1) he
  subst t
  have hj : U.Z.group j = σ := (U.Z.leaf_group (v, j)).symm.trans
    ((congrArg (Site.group a) he).trans hx)
  have hy := (c.leaf j hj).symm.trans (congrArg Prod.snd he)
  exact ⟨⟨(z, j), Prod.ext rfl hy⟩, rfl, congrArg (· / B') (c.load j hj)⟩

include c hx in
omit [NeZero Y] [NeZero w] in
theorem Agree.end_map (p : U.End v x) :
    ∃ q : V.End z x, p.val.2 = q.val.2 ∧ Related U V v z p.val.2 p.val.1.val q.val.1.val := by
  have hv := U.end_root v x p
  have hs := (U.end_group v x p).trans hx
  obtain ⟨f, hf, hz, hr⟩ := c.fwd _ _ p.val.1.property hs hv
  have he : (demands U.G).point p.val.1.val p.val.2 = (v, U.G.ix p.val.1.val) :=
    Prod.ext ((point_side ..).trans hv) rfl
  have he' : (demands V.G).point f p.val.2 = (z, U.G.ix p.val.1.val) :=
    Prod.ext ((point_side ..).trans hz) hr.ix.symm
  have hleaf : V.Z.leaf ((demands V.G).point f p.val.2) = (z, x) := by
    rw [he']
    apply Prod.ext
    · rfl
    rw [← c.leaf _ hs, ← he, p.2]
  exact ⟨⟨(⟨f, hf⟩, p.val.2), hleaf⟩, rfl, hr⟩

private def occKey (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)
    (p : U.Occ v x) := ((U.data v x).occurrence p, (U.data v x).load p)

private def endKey (U : Setup S h u a Δ D Y w B') (v : U.G.V) (x : Schedule.Address h)
    (p : U.End v x) := ((U.data v x).contact p, (U.data v x).input p, (U.data v x).output p)

private theorem occ_inj : Function.Injective (U.occKey v x) :=
  fun _ _ h => occName_inj U.Z (v, x) (Prod.mk.inj h).1

private theorem end_inj : Function.Injective (U.endKey v x) :=
  fun _ _ h => endName_inj U.post U.hu U.Z (v, x) (Prod.mk.inj h).1

include c hx in
private theorem Agree.endKey_map (p : U.End v x) : ∃ q : V.End z x, U.endKey v x p = V.endKey z x q := by
  obtain ⟨q, ht, hr⟩ := c.end_map hx p
  refine ⟨q, Prod.ext ?_ (Prod.ext ?_ (c.output hx ht hr))⟩
  · change endName U.post _ _ = endName V.post _ _
    rw [← ht, hr.name]
  · exact congrArg (fun j : Cell h => (cellIndex h j).val) hr.ix

include c hx in
/-- Matching sibling blocks and incident units identify all local
inputs to the deterministic routing schedule. -/
theorem Agree.matching :
    ∃ e : U.Occ v x ≃ V.Occ z x, ∃ f : U.End v x ≃ V.End z x,
      Dispatch.Match (U.data v x) (V.data z x) e f := by
  have hx' : Site.group a (z, x) = σ := hx
  have ho := c.occ_map hx
  have ho' := c.symm.occ_map hx'
  obtain ⟨e, he⟩ := Dispatch.equivalent (U.occKey v x) (V.occKey z x) occ_inj occ_inj
    (by simpa only [occKey, Prod.mk.injEq] using ho) (by simpa only [occKey, Prod.mk.injEq] using ho')
  obtain ⟨f, hf⟩ := Dispatch.equivalent (U.endKey v x) (V.endKey z x) end_inj end_inj
    (c.endKey_map hx) (c.symm.endKey_map hx')
  simp only [occKey, endKey, Prod.mk.injEq] at he hf
  exact ⟨e, f, fun p => (he p).1, fun q => (hf q).1, fun p => (he p).2,
    fun q => (hf q).2.1, fun q => (hf q).2.2⟩

include c hx in
theorem Agree.route : Dispatch.schedule U.delivery (occName (G := U.G)) (endName U.post) (v, x) =
    Dispatch.schedule V.delivery (occName (G := V.G)) (endName V.post) (z, x) := by
  obtain ⟨e, f, he⟩ := c.matching hx
  exact Dispatch.schedule_eq he

include c hx in
theorem Agree.layers : U.delivery.layers (v, x) = V.delivery.layers (z, x) := by
  rw [U.local_delivery.layers_eq, V.local_delivery.layers_eq]
  exact congrArg Dispatch.Route.layers (c.route hx)

include c hx in
theorem Agree.config (i : Fin (U.delivery.layers (v, x))) (j : Fin (V.delivery.layers (z, x)))
    (hij : i.val = j.val) : U.delivery.config (v, x) i = V.delivery.config (z, x) j := by
  rw [U.local_delivery.config_eq, V.local_delivery.config_eq, hij]
  exact congrArg (fun r : Dispatch.Route Y w => r.config j.val) (c.route hx)

include c hx in
theorem Agree.lane {q : U.End v x} {q' : V.End z x} (ht : q.val.2 = q'.val.2)
    (r : Related U V v z q.val.2 q.val.1.val q'.val.1.val) :
    ((U.delivery.lane (v, x) q).1.val, (U.delivery.lane (v, x) q).2) =
      ((V.delivery.lane (z, x) q').1.val, (V.delivery.lane (z, x) q').2) := by
  rw [U.local_delivery.lane_eq, V.local_delivery.lane_eq, ← ht, r.name]
  exact congrArg (fun k : Dispatch.Route Y w => k.lane (endName V.post q'.val.1.val q.val.2))
    (c.route hx)

include c in
theorem Agree.terminal (j : Cell h) (hj : U.Z.group j = σ) :
    U.delivery.terminal (v, j) = V.delivery.terminal (z, j) := by
  let x := (U.Z.leaf (v, j)).2
  let p : U.Occ v x := ⟨(v, j), rfl⟩
  let q : V.Occ z x := ⟨(z, j), Prod.ext rfl (c.leaf j hj).symm⟩
  have hx : Site.group a (v, x) = σ := (U.Z.leaf_group (v, j)).trans hj
  change U.delivery.terminal p.val = V.delivery.terminal q.val
  rw [U.local_delivery.terminal_eq (v, x) p, V.local_delivery.terminal_eq (z, x) q]
  exact congrArg (fun k : Dispatch.Route Y w => k.terminal (cellIndex h j).val) (c.route hx)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Naming reset wires at each incident host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c)

abbrev Raw := U.Z.Wires (L := terminalWidth Δ Y) U.delivery R
abbrev Coord (R : Rotor F Y w) (h a Δ : ℕ) := R.Host (Schedule.Address (h - a)) (terminalWidth Δ Y)

def place : Cell a × (U.result R fit).vertex ≃ Cell a × U.G.V × Coord R h a Δ :=
  (Equiv.refl _).prodCongr (Schedule.splitHost R a h _)

def rawPlace (e : U.Raw R) (t : Bool) :=
  U.place R fit (cond t ((U.result R fit).supply e).2 ((U.result R fit).supply e).1)

inductive RawId (R : Rotor F Y w) (h : ℕ) where
  | path (x : Schedule.Address h) (out : Bool) (step name : ℕ)
  | layer (x : Schedule.Address h) (j : ℕ) (e : R.E)
  | direct (name : ℕ)
  | detour (step name : ℕ)

def localKey (x : Site U.G.V h) : U.delivery.LocalWires R x → RawId R h
  | .inl (j, q) => .path x.2 false j.val (endName U.post q.val.1.val q.val.2)
  | .inr (.inl v) => .layer x.2 v.1.val v.2
  | .inr (.inr (j, q)) => .path x.2 true j.val (endName U.post q.val.1.val q.val.2)

def step (j : ℕ) (t : Bool) := if t then j + 1 else j

def rawKey (e : U.Raw R) (t : Bool) : RawId R h :=
  match e with
  | .inl (.inl ⟨x, b⟩) => U.localKey R x b
  | .inl (.inr q) => .direct (endName U.post q.val t)
  | .inr (j, q) => .detour j.val
      (endName U.post q.val (Detour.Switch.side (terminalWidth Δ Y) (step j.val t)))

theorem local_place (x : Site U.G.V h) (b : U.delivery.LocalWires R x) (t : Bool) :
    let p := R.supply (U.delivery.inputAt x) (U.delivery.outputAt x) (U.delivery.lane x) b
    U.rawPlace R fit (.inl (.inl ⟨x, b⟩)) t = (x.group a, x.1, .inl ((x.drop a).2, cond t p.2 p.1)) := by
  cases t <;> rfl

theorem direct_place (q : {e // U.Z.good e}) (t : Bool) :
    let x := U.Z.leaf ((demands U.G).point q.val t)
    U.rawPlace R fit (.inl (.inr q)) t = (U.Z.group (U.G.ix q.val), Scheme.side U.G q.val t,
      .inl ((x.drop a).2, R.root true (U.delivery.plug q t).2)) := by
  have he : Site.group a (U.Z.leaf ((demands U.G).point q.val t)) = U.Z.group (U.G.ix q.val) :=
    U.Z.group_end q.val t
  rw [← point_side, ← he]
  cases t <;> rfl

def switch : Detour.Switch (Site U.G.V (h - a) × Fin Y) (terminalWidth Δ Y) :=
  ⟨terminalNear U.G.C Δ Y, terminal_symm U.G.cs _ _, U.pins⟩

abbrev endTerm (e : U.G.E) (t : Bool) := U.Z.terminal U.delivery ((demands U.G).point e t)

theorem reaches (e : U.G.E) : U.endTerm e true ∈ U.switch.near (U.endTerm e false) :=
  Finset.mem_product.mpr ⟨U.Z.leaf_near U.G.cs U.G.sub (fun _ _ he => by simp [he])
    (U.G.edge e) (U.G.ix e), Finset.mem_univ _⟩

def stop (e : U.G.E) (j : ℕ) : U.G.V × Coord R h a Δ :=
  Schedule.splitHost R a h _ (R.hub (U.switch.path (U.reaches e) j))

theorem detour_place (j : Fin (Detour.steps (terminalWidth Δ Y))) (q : U.Z.Exceptional) (t : Bool) :
    U.rawPlace R fit (.inr (j, q)) t = (U.Z.group (U.G.ix q.val), U.stop R q.val (step j.val t)) := by
  cases t <;> rfl

theorem stop_side (e : U.G.E) (j : ℕ) :
    (U.stop R e j).1 = Scheme.side U.G e (Detour.Switch.side (terminalWidth Δ Y) j) := by
  have h (x : Detour.Hub (Site U.G.V (h - a) × Fin Y) (terminalWidth Δ Y)) :
      (Schedule.splitHost R a h _ (R.hub x)).1 = (Detour.owner x).1.1 := by cases x <;> rfl
  unfold stop
  rw [h, U.switch.path_owner]
  cases Detour.Switch.side (terminalWidth Δ Y) j <;> rfl

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Uniqueness of raw supply names at a fixed host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

theorem end_inj_at {e f : U.G.E} {t : Bool} (hz : Scheme.side U.G e t = Scheme.side U.G f t)
    (hk : endName U.post e t = endName U.post f t) : e = f := by
  obtain ⟨hi, hj⟩ := Prod.mk.inj (Encodable.encode_injective hk)
  exact U.post.stub_unique U.hu _ _ t hz ((cellIndex h).injective hi) (Prod.mk.inj hj).1

variable [NeZero Y] [NeZero w] (fit : U.Fits R c)

private def category : RawId R h → Option (Schedule.Address h) ⊕ Unit
  | .path x .. | .layer x .. => .inl (some x)
  | .direct _ => .inl none
  | .detour .. => .inr ()

private theorem local_category (x : Site U.G.V h) (b : U.delivery.LocalWires R x) :
    category R (U.localKey R x b) = .inl (some x.2) := by
  rcases b with b|b|b <;> rfl

theorem localKey_injective (x : Site U.G.V h) : Function.Injective (U.localKey R x) := by
  have he := endName_inj U.post U.hu U.Z x
  rintro (⟨j, e⟩|⟨j, e⟩|⟨j, e⟩) (⟨k, f⟩|⟨k, f⟩|⟨k, f⟩) hk <;>
    simp [localKey] at hk
  · rw [Fin.ext hk.1, he hk.2]
  · rw [hk.2, Fin.ext hk.1]
  · rw [Fin.ext hk.1, he hk.2]

/-- Together with the endpoint flag the local name distinguishes
all incident wires, including both ends of loops. -/
theorem raw_inj {e f : U.Raw R} {t : Bool}
    (hv : (U.rawPlace R fit e t).2.1 = (U.rawPlace R fit f t).2.1)
    (he : U.rawKey R e t = U.rawKey R f t) : e = f := by
  have hc := congrArg (category R) he
  rcases e with (⟨x, e⟩|e)|⟨i, e⟩ <;> rcases f with (⟨y, f⟩|f)|⟨j, f⟩ <;>
    simp only [rawKey, local_category] at hc <;> try {simp [category] at hc; done}
  · rw [local_place, local_place] at hv
    have hxy : x = y := Prod.ext hv (Option.some.inj (Sum.inl.inj hc))
    subst y
    rw [U.localKey_injective R x he]
  · rw [direct_place, direct_place] at hv
    have : e = f := Subtype.ext (U.end_inj_at hv (RawId.direct.inj he))
    rw [this]
  · obtain ⟨h, h'⟩ := RawId.detour.inj he
    have heq := Fin.ext h
    subst j
    simp only [detour_place, stop_side] at hv
    have : e = f := Subtype.ext (U.end_inj_at hv h')
    rw [this]

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Matching an old unit and the terminals at both ends -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {e : U.G.E} {f : V.G.E}

structure UnitPair (Q : Relation U V) (σ : Cell a) (k : ℕ) (e : U.G.E) (f : V.G.E) : Prop where
  ix : U.G.ix e = V.G.ix f
  stub : ∀ b, U.post.stub e b = V.post.stub f b
  hosts : ∀ b, Q k (Scheme.side U.G e b) (Scheme.side V.G f b)
  group : U.Z.group (U.G.ix e) = σ
  good : U.Z.good e ↔ V.Z.good f

theorem Region.unit_pair (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)
    (e : U.G.E) (b : Bool) (z : V.G.V) (hg : U.Z.group (U.G.ix e) = σ)
    (hr : Q k (Scheme.side U.G e b) z) :
    ∃ f, Scheme.side V.G f b = z ∧ UnitPair Q σ (k + 1) e f := by
  obtain ⟨f, hs, he, ho⟩ := p.fwd.hits _ _ _ hr (by omega) e b hg rfl
  have ht : Q k (Scheme.side U.G e b) (Scheme.side V.G f b) := hs ▸ hr
  refine ⟨f, hs, he.ix, he.stub, ?_, hg, p.toSurvey.good hk he.ix ht ho hg⟩
  intro t
  by_cases h : t = b
  · subst t; exact p.widen (by omega) ht
  · have h' : t = !b := by cases b <;> cases t <;> first | rfl | contradiction
    rwa [h']

theorem point_eq (U : Setup S h u a Δ D Y w B') (e : U.G.E) (t : Bool) :
    (demands U.G).point e t = (Scheme.side U.G e t, U.G.ix e) :=
  Prod.ext (point_side ..) rfl

namespace UnitPair
variable (r : UnitPair Q σ k e f) (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)

include p r in
theorem group' : V.Z.group (V.G.ix f) = σ := by rw [← r.ix, ← p.fwd.group, r.group]

include r in
theorem name (b : Bool) : endName U.post e b = endName V.post f b := by
  rw [endName, endName, r.ix, r.stub]

include p hk r in
theorem related (b : Bool) :
    Related U V (Scheme.side U.G e b) (Scheme.side V.G f b) b e f :=
  ⟨r.ix, r.stub, p.labels (by omega) (r.hosts b) (p.widen (by omega) (r.hosts (!b)))⟩

include p hk r in
theorem leaf (b : Bool) :
    (U.Z.leaf ((demands U.G).point e b)).2 = (V.Z.leaf ((demands V.G).point f b)).2 := by
  rw [point_eq, point_eq, ← r.ix]
  exact p.toSurvey.leaf (by omega) (r.hosts b) r.group

variable [NeZero Y] [NeZero w]

include p hk r in
theorem terminal (b : Bool) :
    U.delivery.terminal ((demands U.G).point e b) =
      V.delivery.terminal ((demands V.G).point f b) := by
  rw [point_eq, point_eq, ← r.ix]
  exact (p.toSurvey.agree hk (r.hosts b)).terminal _ r.group

include p hk r in
theorem drop (b : Bool) : (U.endTerm e b).1.2 = (V.endTerm f b).1.2 :=
  congrArg (fun x => (Site.drop a ((), x)).2) (r.leaf p hk b)

end UnitPair

variable [NeZero Y] [NeZero w]

theorem endTerm_host (U : Setup S h u a Δ D Y w B') (e : U.G.E) (b : Bool) :
    (U.endTerm e b).1.1 = Scheme.side U.G e b := point_side e b

private theorem output_plug {x : Site U.G.V h}
    (t : GoodEnd U.Z.leaf (demands U.G).point U.Z.good x) :
    U.delivery.outputAt x t = (U.delivery.plug t.val.1 t.val.2).2 := by
  obtain ⟨⟨j, b⟩, rfl⟩ := t
  rfl

theorem UnitPair.plug (r : UnitPair Q σ k e f) (p : Region U V σ Q n) (hk : k + (h - a) + 2 ≤ n)
    (he : U.Z.good e) (hf : V.Z.good f) (b : Bool) :
    (U.delivery.plug ⟨e, he⟩ b).2 = (V.delivery.plug ⟨f, hf⟩ b).2 := by
  let v := Scheme.side U.G e b
  let z := Scheme.side V.G f b
  let x := (U.Z.leaf ((demands U.G).point e b)).2
  have h₁ : U.Z.leaf ((demands U.G).point e b) = (v, x) := Prod.ext (point_side ..) rfl
  have h₂ : V.Z.leaf ((demands V.G).point f b) = (z, x) :=
    Prod.ext (point_side ..) (r.leaf p hk b).symm
  let i : U.End v x := ⟨(⟨e, he⟩, b), h₁⟩
  let j : V.End z x := ⟨(⟨f, hf⟩, b), h₂⟩
  have hx : Site.group a (v, x) = σ := (U.end_group v x i).symm.trans r.group
  have hh := (p.toSurvey.agree hk (r.hosts b)).output hx (q := i) (q' := j) rfl (r.related p hk b)
  change U.delivery.outputAt _ i = V.delivery.outputAt _ j at hh
  rwa [output_plug, output_plug] at hh

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Correspondence of rotor paths and layers within one leaf -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {σ : Cell a}
  {v : U.G.V} {z : V.G.V} {x : Schedule.Address h}

theorem Agree.input (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)
    {q : U.End v x} {q' : V.End z x} (hi : U.G.ix q.val.1.val = V.G.ix q'.val.1.val) :
    U.delivery.inputAt (v, x) q = V.delivery.inputAt (z, x) q' := by
  unfold Delivery.inputAt
  rw [point_eq, point_eq, U.end_root, V.end_root, ← hi]
  exact c.terminal _ ((U.end_group v x q).trans hx)

def localSupply (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (x : Site U.G.V h) :=
  R.supply (U.delivery.inputAt x) (U.delivery.outputAt x) (U.delivery.lane x)

theorem Agree.local_wire (c : Agree U V σ v z) (hx : Site.group a (v, x) = σ)
    (R : Rotor F Y w) (e : U.delivery.LocalWires R (v, x)) :
    ∃ f : V.delivery.LocalWires R (z, x),
      U.localKey R (v, x) e = V.localKey R (z, x) f ∧
      U.localSupply R (v, x) e = V.localSupply R (z, x) f := by
  have matchEnd (q : U.End v x) : ∃ q' : V.End z x,
      endName U.post q.val.1.val q.val.2 = endName V.post q'.val.1.val q'.val.2 ∧
      (U.delivery.lane (v, x) q).2 = (V.delivery.lane (z, x) q').2 ∧
      U.delivery.inputAt (v, x) q = V.delivery.inputAt (z, x) q' ∧
      U.delivery.outputAt (v, x) q = V.delivery.outputAt (z, x) q' := by
    obtain ⟨q', ht, hr⟩ := c.end_map hx q
    refine ⟨q', ?_, (Prod.mk.inj (c.lane hx ht hr)).2, c.input hx hr.ix, c.output hx ht hr⟩
    rw [← ht, hr.name]
  rcases e with ⟨i, q⟩ | ⟨i, q⟩ | ⟨i, q⟩
  · obtain ⟨p, hn, hl, hi, _⟩ := matchEnd q
    refine ⟨.inl (i, p), ?_, ?_⟩
    · simp only [localKey, hn]
    · simp only [localSupply, Rotor.supply, Sum.elim_inl, Rotor.pathEdge, hi, hl]
  · refine ⟨.inr (.inl ⟨i.cast (c.layers hx), q⟩), rfl, rfl⟩
  · obtain ⟨p, hn, hl, _, ho⟩ := matchEnd q
    refine ⟨.inr (.inr (i, p)), ?_, ?_⟩
    · simp only [localKey, hn]
    · simp only [localSupply, Rotor.supply, Sum.elim_inr, Rotor.pathEdge, ho, hl]

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Matching pins and stops on the two arms of a detour -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {e : U.G.E} {f : V.G.E}

theorem Region.neighbors (p : Region U V σ Q n) (hk : k < n)
    {v : U.G.V} {z : V.G.V} (hr : Q k v z) : U.chart.Maps V.chart v z := by
  intro x hx
  obtain ⟨c, hc, _, hl, _⟩ := p.fwd.siblings _ _ _ hr hk ⟨(v, x), hx⟩ false rfl
  exact ⟨unitEnds c true, hc ▸ Chart.partner_mem V.G.cs c false, hl⟩

abbrev Terminal (U : Setup S h u a Δ D Y w B') := Site U.G.V (h - a) × Fin Y

def tipKey (x : U.Terminal) := (x.1.2, x.2)

theorem Region.pins_eq (p : Region U V σ Q n) (hk : k < n)
    {x y : U.Terminal} {x' y' : V.Terminal} (hxy : y ∈ terminalNear U.G.C Δ Y x)
    (hxy' : y' ∈ terminalNear V.G.C Δ Y x')
    (hx : Q k x.1.1 x'.1.1) (hy : Q n y.1.1 y'.1.1)
    (h₁ : tipKey x = tipKey x') (h₂ : tipKey y = tipKey y') :
    U.pins x ⟨y, hxy⟩ = V.pins x' ⟨y', hxy'⟩ := by
  rcases x with ⟨⟨v, a⟩, j⟩
  rcases x' with ⟨⟨v', b⟩, j'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  exact U.chart.treePin_eq V.chart (p.neighbors hk hx) (p.symm.neighbors hk hx)
    U.hΔ U.deg V.deg _ _ _ _ (Prod.ext (p.labels hk hx hy) h₂)

variable [NeZero Y] [NeZero w] (r : UnitPair Q σ k e f) (p : Region U V σ Q n)
  (hk : k + (h - a) + 2 ≤ n)

include r p hk in
theorem UnitPair.tip (t : Bool) : tipKey (U.endTerm e t) = tipKey (V.endTerm f t) :=
  Prod.ext (r.drop p hk t) (r.terminal p hk t)

def pinAt (U : Setup S h u a Δ D Y w B') (e : U.G.E) (b : Bool) :=
  U.pins (U.endTerm e b) ⟨U.endTerm e (!b), by
    cases b
    · exact U.reaches e
    · exact U.switch.sym _ _ (U.reaches e)⟩

include r p hk in
theorem UnitPair.pin (b : Bool) : U.pinAt e b = V.pinAt f b := by
  unfold pinAt
  apply p.pins_eq (k := k) (by omega)
  · rw [endTerm_host, endTerm_host]; exact r.hosts b
  · rw [endTerm_host, endTerm_host]; exact p.widen (by omega) (r.hosts (!b))
  · exact r.tip p hk b
  · exact r.tip p hk (!b)

variable (R : Rotor F Y w)
local notation "L" => terminalWidth Δ Y
local notation "m" => Nat.clog 2 L

private def arm (x : Schedule.Address (h - a) × Fin Y) (pin : Fin L) (k : ℕ) : Coord R h a Δ :=
  if k ≤ m then .inr (x, Tree.climb pin k) else .inl (x.1, R.root false x.2)

private theorem stop_coord (U : Setup S h u a Δ D Y w B') (e : U.G.E) (j : ℕ) :
    (U.stop R e j).2 =
      if j ≤ m + 1 then arm R (tipKey (U.endTerm e false)) (U.pinAt e false) (m + 1 - j)
      else arm R (tipKey (U.endTerm e true)) (U.pinAt e true) (j - (m + 2)) := by
  have aux (x : U.Terminal) (i : Fin L) (t : ℕ) :
      (Schedule.splitHost R a h L (R.hub (if t ≤ m then .inr (x, Tree.climb i t) else .inl x))).2 =
        arm R (tipKey x) i t := by unfold arm; split <;> rfl
  unfold stop Detour.Switch.path
  split
  · exact aux _ _ _
  · exact aux _ _ _

include r p hk in
theorem UnitPair.stop (j : ℕ) : (U.stop R e j).2 = (V.stop R f j).2 := by
  simp only [stop_coord, r.tip p hk, r.pin p hk]

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Comparing bit assignments at a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (fit' : V.Fits R c)

abbrev Value := (U.G.E × Bool) ⊕ U.Raw R → Bool

def oldPlace (e : U.G.E) (t : Bool) :=
  U.place R fit ((U.result R fit).owner ((demands U.G).point e t))

def valueAt (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) (x : U.Value R) :=
  (U.result R fit).rule.entry () ((U.place R fit).symm (σ, v, loc))
    (fun i => x (.inl (i, false))) (fun i => x (.inl (i, true))) (x ∘ Sum.inr)

theorem old_place (e : U.G.E) (t : Bool) :
    let x := U.Z.leaf ((demands U.G).point e t)
    U.oldPlace R fit e t = (U.Z.group (U.G.ix e), Scheme.side U.G e t,
      .inl ((x.drop a).2, R.root false (U.delivery.terminal ((demands U.G).point e t)))) := by
  rw [← point_side]
  rfl

variable {U V}
structure Alignment (σ : Cell a) (v : U.G.V) (z : V.G.V) (loc : Coord R h a Δ)
    (x : U.Value R) (y : V.Value R) : Prop where
  old : ∀ i j t, U.oldPlace R fit i t = (σ, v, loc) → V.oldPlace R fit' j t = (σ, z, loc) →
    endName U.post i t = endName V.post j t → x (.inl (i, t)) = y (.inl (j, t))
  wire : ∀ i j t, U.rawPlace R fit i t = (σ, v, loc) → V.rawPlace R fit' j t = (σ, z, loc) →
    U.rawKey R i t = V.rawKey R j t → x (.inr i) = y (.inr j)

variable {R fit fit'} {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {x : U.Value R} {y : V.Value R}

theorem Alignment.symm (e : Alignment R fit fit' σ v z loc x y) :
    Alignment R fit' fit σ z v loc y x :=
  ⟨fun i j t h h' he => (e.old j i t h' h he.symm).symm,
    fun i j t h h' he => (e.wire j i t h' h he.symm).symm⟩

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-!
# Separating the programmed rotor from the exceptional contacts

A site receives a product from the rotor stations mapped there.
For each exceptional path, consecutive bits must agree whenever
the path passes through this site.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Packet.Rule
open scoped Classical
open Finset

variable {F S E T : Type} [Field F] [Fintype S] [Fintype E] [Fintype T] {n : ℕ}

def through (x y : E → Bool) (z : Fin n × E → Bool) (i : Fin (n + 1)) (e : E) : Prop :=
  Fin.cons (α := fun _ => E → Bool) x (Function.curry z) i e =
    Fin.snoc (α := fun _ => E → Bool) (Function.curry z) y i e

theorem path_place (D : ℕ → E → S) (g : S → T) (v : T)
    (x y : E → Bool) (z : Fin n × E → Bool) :
    ((Rule.path F D n).place g).entry () v x y z =
      if ∀ (i : Fin (n + 1)) e, g (D i.val e) = v → through x y z i e then 1 else 0 := by
  change (∏ w ∈ univ.filter (fun w => g w = v), (Rule.path F D n).entry () w x y z) = _
  simp only [path_entry, prod_ite_zero, prod_const_one, mem_filter, mem_univ, true_and]
  congr! 1
  constructor
  · exact fun h i e he => h _ he i e rfl
  · rintro h w hw i e rfl; exact h i e hw

end Unification.OmegaNetworks.Compression.Spectral.Packet.Rule

namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Spectral.Packet Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) (x : U.Value R)

local notation "L" => terminalWidth Δ Y

def rotorWeight (t : Site U.G.V h × R.Hardware) :=
  (U.delivery.deployRule R).entry () t (fun e => x (.inl (e.val, false)))
    (fun e => x (.inl (e.val, true))) (fun i => x (.inr (.inl i)))

def joins (i : Fin (Detour.steps L + 1)) (e : U.Z.Exceptional) :=
  Rule.through (fun e => x (.inl (e.val, false))) (fun e => x (.inl (e.val, true)))
    (fun j => x (.inr (.inr j))) i e

def detours : Prop :=
  ∀ (i : Fin (Detour.steps L + 1)) (e : U.Z.Exceptional),
    (U.Z.group (U.G.ix e.val), U.stop R e.val i.val) = (σ, v, loc) → U.joins R x i e

def selected (q : Schedule.Address h) (t : R.Hardware) : Prop :=
  Site.group a ((), q) = σ ∧ Sum.inl ((Site.drop a ((), q)).2, t) = loc

def mainValue :=
  ∏ q : Schedule.Address h, ∏ t : R.Hardware,
    if selected R σ loc q t then U.rotorWeight R x ((v, q), t) else 1

private theorem main_eq :
    (∏ t ∈ univ.filter (fun t => Schedule.mainPlace R t = (U.place R fit).symm (σ, v, loc)),
      U.rotorWeight R x t) = U.mainValue R σ v loc x := by
  have he (z : U.G.V) (q : Schedule.Address h) (t : R.Hardware) :
      Schedule.mainPlace R ((z, q), t) = (U.place R fit).symm (σ, v, loc) ↔
        z = v ∧ selected R σ loc q t := by
    refine (U.place R fit).eq_symm_apply.trans ?_
    change (Site.group a ((), q), z, Sum.inl ((Site.drop a ((), q)).2, t)) = (σ, v, loc) ↔ _
    simp only [Prod.mk.injEq, selected, and_left_comm]
  rw [prod_filter, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [he, ite_and, prod_ite_irrel, prod_const_one, prod_ite_eq', mem_univ, ite_true, mainValue]

private def treeWalk (i : ℕ) (e : U.Z.Exceptional) :=
  (U.Z.group (U.G.ix e.val), U.switch.path (U.reaches e.val) i)

private theorem detour_eq :
    ((Rule.path F U.treeWalk (Detour.steps L)).place (Schedule.treePlace R)).entry ()
      ((U.place R fit).symm (σ, v, loc)) (fun e => x (.inl (e.val, false)))
      (fun e => x (.inl (e.val, true))) (fun j => x (.inr (.inr j))) =
      if U.detours R σ v loc x then 1 else 0 := by
  have he (i : ℕ) (e : U.Z.Exceptional) :
      Schedule.treePlace R (U.treeWalk i e) = (U.place R fit).symm (σ, v, loc) ↔
        (U.Z.group (U.G.ix e.val), U.stop R e.val i) = (σ, v, loc) :=
    (U.place R fit).eq_symm_apply
  refine (Rule.path_place U.treeWalk (Schedule.treePlace R) _ _ _ _).trans ?_
  congr! 1
  simp only [he, detours, joins]

theorem value_eq :
    U.valueAt R fit σ v loc x = U.mainValue R σ v loc x * if U.detours R σ v loc x then 1 else 0 := by
  rw [← U.main_eq R fit, ← U.detour_eq R fit]
  rfl

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Transporting the equality checks of exceptional paths -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Spectral.Packet
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
local notation "L" => terminalWidth Δ Y
local notation "m" => Detour.steps L

theorem old_start (e : U.G.E) :
    U.oldPlace R fit e false = (U.Z.group (U.G.ix e), U.stop R e 0) := by
  unfold stop
  rw [Detour.Switch.path_zero]
  rfl

theorem old_end (e : U.G.E) :
    U.oldPlace R fit e true = (U.Z.group (U.G.ix e), U.stop R e m) := by
  unfold stop
  rw [Detour.Switch.path_last]
  rfl

variable {U V R fit} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {x : U.Value R} {y : V.Value R}
  (al : Alignment R fit fit' σ v z loc x y) {e : U.Z.Exceptional} {f : V.Z.Exceptional}

include al in
theorem Alignment.joins (i : Fin (m + 1))
    (he : (U.Z.group (U.G.ix e.val), U.stop R e.val i.val) = (σ, v, loc))
    (hf : (V.Z.group (V.G.ix f.val), V.stop R f.val i.val) = (σ, z, loc))
    (hn : ∀ b, endName U.post e.val b = endName V.post f.val b) :
    U.joins R x i e ↔ V.joins R y i f := by
  have wire (j : Fin m) (b : Bool) (hj : step j.val b = i.val) :
      x (.inr (.inr (j, e))) = y (.inr (.inr (j, f))) := by
    apply al.wire _ _ b
    · rw [detour_place, hj]; exact he
    · rw [detour_place, hj]; exact hf
    · simp only [rawKey, hn]
  unfold Setup.joins Rule.through
  apply Iff.of_eq
  apply congrArg₂ Eq
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact al.old _ _ false ((U.old_start R fit e.val).trans he) ((V.old_start R fit' f.val).trans hf) (hn false)
    | succ j =>
      simp only [Fin.cons_succ]
      exact wire j true rfl
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact al.old _ _ true ((U.old_end R fit e.val).trans he) ((V.old_end R fit' f.val).trans hf) (hn true)
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact wire j false rfl

variable {Q : Relation U V} {k n : ℕ} (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
include al p hk hr

private theorem pull_detours (hy : V.detours R σ z loc y) : U.detours R σ v loc x := by
  intro i e he
  let t := Detour.Switch.side L i.val
  have hv : Scheme.side U.G e.val t = v := (U.stop_side R e.val i).symm.trans (Prod.mk.inj (Prod.mk.inj he).2).1
  obtain ⟨g, hg, r⟩ := p.unit_pair (k := k) (by omega) e.val t z (Prod.mk.inj he).1 (hv ▸ hr)
  let f : V.Z.Exceptional := ⟨g, mt r.good.mpr e.property⟩
  have hf : (V.Z.group (V.G.ix f.val), V.stop R f.val i.val) = (σ, z, loc) :=
    Prod.ext (r.group' p) (Prod.ext ((V.stop_side R g i).trans hg)
      ((r.stop p (by omega) R i).symm.trans (Prod.mk.inj (Prod.mk.inj he).2).2))
  exact (al.joins i he hf r.name).mpr (hy i f hf)

theorem Alignment.detours : U.detours R σ v loc x ↔ V.detours R σ z loc y :=
  ⟨pull_detours al.symm p.symm hk hr, pull_detours al p hk hr⟩

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Corresponding ports of two programmed rotor copies -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Spectral.Packet
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {q : Schedule.Address h} {t : R.Hardware}

theorem old_selected (e : U.End v q) (hs : selected R σ loc q t)
    (he : R.root false (U.delivery.inputAt (v, q) e) = t) :
    U.oldPlace R fit e.val.1.val e.val.2 = (σ, v, loc) := by
  rw [old_place, e.property, U.end_root]
  exact Prod.ext ((U.end_group v q e).trans hs.1) (Prod.ext rfl (he ▸ hs.2))

theorem direct_selected (e : U.End v q) (hs : selected R σ loc q t)
    (he : R.root true (U.delivery.outputAt (v, q) e) = t) :
    U.rawPlace R fit (.inl (.inr e.val.1)) e.val.2 = (σ, v, loc) := by
  have aux {x : Site U.G.V h} (p : GoodEnd U.Z.leaf (demands U.G).point U.Z.good x) :
      U.delivery.outputAt x p = (U.delivery.plug p.val.1 p.val.2).2 := by
    obtain ⟨⟨j, b⟩, rfl⟩ := p
    rfl
  rw [direct_place, e.property, U.end_root, ← aux e, he]
  exact Prod.ext ((U.end_group v q e).trans hs.1) (Prod.ext rfl hs.2)

theorem inside_selected (e : U.delivery.LocalWires R (v, q)) (b : Bool) (hs : selected R σ loc q t)
    (he : cond b (U.localSupply R (v, q) e).2 (U.localSupply R (v, q) e).1 = t) :
    U.rawPlace R fit (.inl (.inl ⟨(v, q), e⟩)) b = (σ, v, loc) := by
  rw [local_place]
  unfold localSupply at he
  rw [he]
  exact Prod.ext hs.1 (Prod.ext rfl hs.2)

variable {U V R}

structure Program (v : U.G.V) (z : V.G.V) (q : Schedule.Address h)
    (e : U.End v q ≃ V.End z q) : Prop where
  side : ∀ i, i.val.2 = (e i).val.2
  name : ∀ i, endName U.post i.val.1.val i.val.2 = endName V.post (e i).val.1.val (e i).val.2
  input : ∀ i, U.delivery.inputAt (v, q) i = V.delivery.inputAt (z, q) (e i)
  output : ∀ i, U.delivery.outputAt (v, q) i = V.delivery.outputAt (z, q) (e i)
  layers : U.delivery.layers (v, q) = V.delivery.layers (z, q)
  lane : ∀ i, ((U.delivery.lane (v, q) i).1.cast layers, (U.delivery.lane (v, q) i).2) =
    V.delivery.lane (z, q) (e i)
  config : ∀ j, U.delivery.config (v, q) j = V.delivery.config (z, q) (j.cast layers)

theorem Agree.program (p : Agree U V σ v z) (hq : Site.group a (v, q) = σ) :
    ∃ e, Program (U := U) (V := V) v z q e := by
  obtain ⟨m, e, hm⟩ := p.matching hq
  have name (i : U.End v q) :
      endName U.post i.val.1.val i.val.2 = endName V.post (e i).val.1.val (e i).val.2 := (hm.contact i).symm
  have he (i : U.End v q) : i.val.2 = (e i).val.2 ∧
      Related U V v z i.val.2 i.val.1.val (e i).val.1.val := by
    obtain ⟨j, hj, hr⟩ := p.end_map hq i
    have eq : j = e i := endName_inj V.post V.hu V.Z (z, q) (by
      change endName V.post j.val.1.val j.val.2 = _
      rw [← hj, ← hr.name]
      exact name i)
    subst j
    exact ⟨hj, hr⟩
  refine ⟨e, fun i => (he i).1, name, fun i => p.input hq (he i).2.ix, fun i => (hm.output i).symm, p.layers hq, ?_,
    fun j => p.config hq _ _ rfl⟩
  intro i
  obtain ⟨hl, ht⟩ := Prod.mk.inj (p.lane hq (he i).1 (he i).2)
  exact Prod.ext (Fin.ext hl) ht

theorem Program.wire {e : U.End v q ≃ V.End z q} (p : Program v z q e) (R : Rotor F Y w)
    (i : U.delivery.LocalWires R (v, q)) :
    U.localKey R (v, q) i = V.localKey R (z, q) (R.supplyMap e p.layers i) ∧
    U.localSupply R (v, q) i = V.localSupply R (z, q) (R.supplyMap e p.layers i) := by
  have hl (i : U.End v q) := (Prod.mk.inj (p.lane i)).2
  rcases i with ⟨j, b⟩|⟨j, b⟩|⟨j, b⟩
  · simp only [Rotor.supplyMap, localKey, p.name, localSupply, Rotor.supply, Sum.elim_inl,
      Rotor.pathEdge, p.input, hl, and_self]
  · exact ⟨rfl, rfl⟩
  · simp only [Rotor.supplyMap, localKey, p.name, localSupply, Rotor.supply, Sum.elim_inr,
      Rotor.pathEdge, p.output, hl, and_self]

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Corresponding stations implement the same reset packet -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {x : U.Value R} {y : V.Value R}
  (al : Alignment R fit fit' σ v z loc x y)

private theorem pair_read {T : Type} (f : T × Bool → Bool) (i : T) (b : Bool) :
    (if b then f (i, true) else f (i, false)) = f (i, b) := by cases b <;> rfl

variable (U R) (q : Schedule.Address h)

private def rotorIn (v : U.G.V) (x : U.Value R) (i : U.End v q) :=
  if i.val.2 then x (.inl (i.val.1.val, true)) else x (.inl (i.val.1.val, false))

private def rotorOut (v : U.G.V) (x : U.Value R) (i : U.End v q) :=
  x (.inr (.inl (.inr i.val.1)))

private def rotorRead (v : U.G.V) (x : U.Value R) (i : U.delivery.LocalWires R (v, q)) :=
  x (.inr (.inl (.inl ⟨(v, q), i⟩)))

-- Use the same enumeration of incident ends as the abstract delivery.
local instance {V : Type} {h : ℕ} : DecidableEq (Site V h) := Classical.decEq _

local instance {A : Type} [Fintype A] {n : ℕ} : Fintype (R.Supply A n) := inferInstance

private theorem rotor_eval (v : U.G.V) (x : U.Value R) (t : R.Hardware) :
    U.rotorWeight R x ((v, q), t) =
    (R.deployRule (U.delivery.inputAt (v, q)) (U.delivery.outputAt (v, q))
      (U.delivery.config (v, q)) (U.delivery.lane (v, q)) (U.delivery.input (v, q)) (U.delivery.routes (v, q))).entry () t
      (U.rotorIn R q v x) (U.rotorOut R q v x) (U.rotorRead R q v x) := by
  unfold rotorWeight rotorIn rotorOut rotorRead
  rw [Delivery.deploy_entry]

variable {U R q} {t : R.Hardware} {e : U.End v q ≃ V.End z q}
  (prog : Program v z q e) (hs : selected R σ loc q t)

include al prog hs in
private theorem input_eq (i : U.End v q) (hi : R.root false (U.delivery.inputAt (v, q) i) = t) :
    U.rotorIn R q v x i = V.rotorIn R q z y (e i) := by
  unfold rotorIn
  have h := U.old_selected R fit i hs hi
  have h' := V.old_selected R fit' (e i) hs ((congrArg (R.root false) (prog.input i)).symm.trans hi)
  have hn := prog.name i
  rw [← prog.side i] at h' hn
  have eq := al.old _ _ _ h h' hn
  have a := pair_read (x ∘ Sum.inl) i.val.1.val i.val.2
  have b := pair_read (y ∘ Sum.inl) (e i).val.1.val (e i).val.2
  rw [prog.side i] at eq
  rw [prog.side i] at a
  simp only [prog.side i]
  exact a.trans (eq.trans b.symm)

include al prog hs in
private theorem output_eq (i : U.End v q) (hi : R.root true (U.delivery.outputAt (v, q) i) = t) :
    U.rotorOut R q v x i = V.rotorOut R q z y (e i) := by
  have h := U.direct_selected R fit i hs hi
  have h' := V.direct_selected R fit' (e i) hs ((congrArg (R.root true) (prog.output i)).symm.trans hi)
  have hn := prog.name i
  rw [← prog.side i] at h' hn
  exact al.wire _ _ _ h h' (congrArg RawId.direct hn)

include al prog hs in
private theorem inside_eq (i : U.delivery.LocalWires R (v, q))
    (hi : (U.localSupply R (v, q) i).1 = t ∨ (U.localSupply R (v, q) i).2 = t) :
    U.rotorRead R q v x i = V.rotorRead R q z y (R.supplyMap e prog.layers i) := by
  obtain ⟨hkey, heq⟩ := prog.wire R i
  have hs' : ∃ b : Bool, cond b (U.localSupply R (v, q) i).2 (U.localSupply R (v, q) i).1 = t :=
    hi.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨b, hb⟩ := hs'
  exact al.wire _ _ _ (U.inside_selected R fit i b hs hb)
    (V.inside_selected R fit' (R.supplyMap e prog.layers i) b hs (heq ▸ hb)) hkey

include al in
theorem Alignment.rotor (p : Agree U V σ v z) {q : Schedule.Address h} {t : R.Hardware}
    (hs : selected R σ loc q t) :
    U.rotorWeight R x ((v, q), t) = V.rotorWeight R y ((z, q), t) := by
  obtain ⟨e, prog⟩ := p.program (q := q) hs.1
  rw [rotor_eval, rotor_eval]
  exact R.deploy_map _ _ _ _ _ _ _ _ _ _ _ _ e prog.layers prog.input prog.output
    prog.lane prog.config t _ _ _ _ _ _
    (input_eq al prog hs) (output_eq al prog hs) (inside_eq al prog hs)

include al in
theorem Alignment.main (p : Agree U V σ v z) :
    U.mainValue R σ v loc x = V.mainValue R σ z loc y := by
  unfold mainValue
  refine prod_congr rfl fun q _ => prod_congr rfl fun t _ => ?_
  split
  · exact al.rotor p ‹_›
  · rfl

include al in
theorem Alignment.value {Q : Relation U V} {k n : ℕ} (p : Region U V σ Q n)
    (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z) :
    U.valueAt R fit σ v loc x = V.valueAt R fit' σ z loc y := by
  simp only [value_eq, al.main (p.toSurvey.agree (by omega) hr), al.detours p hk hr]

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Correspondence of both endpoints of each reset supply wire -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c c' : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'}
  (R : Rotor F Y w) (fit : U.Fits R c) (fit' : V.Fits R c')
  (Q : Relation U V) (σ : Cell a) (k : ℕ)

inductive RawMode : U.Raw R → V.Raw R → Prop
  | inside (x : Schedule.Address h) (v z)
      (e : U.delivery.LocalWires R (v, x)) (f : V.delivery.LocalWires R (z, x)) :
      RawMode (.inl (.inl ⟨(v, x), e⟩)) (.inl (.inl ⟨(z, x), f⟩))
  | direct (e : {i // U.Z.good i}) (f : {j // V.Z.good j}) (r : UnitPair Q σ k e.val f.val) :
      RawMode (.inl (.inr e)) (.inl (.inr f))
  | detour (j : Fin (Detour.steps (terminalWidth Δ Y))) (e : U.Z.Exceptional) (f : V.Z.Exceptional)
      (r : UnitPair Q σ k e.val f.val) : RawMode (.inr (j, e)) (.inr (j, f))

structure RawPair (e : U.Raw R) (f : V.Raw R) : Prop where
  mode : RawMode R Q σ k e f
  key : ∀ t, U.rawKey R e t = V.rawKey R f t
  group : ∀ t, (U.rawPlace R fit e t).1 = σ
  group' : ∀ t, (V.rawPlace R fit' f t).1 = σ
  host : ∀ t, Q k (U.rawPlace R fit e t).2.1 (V.rawPlace R fit' f t).2.1
  coord : ∀ t, (U.rawPlace R fit e t).2.2 = (V.rawPlace R fit' f t).2.2

variable {Q σ k} {n : ℕ} (p : Region U V σ Q n)

include p in
theorem RawPair.direct (hk : k + (h - a) + 2 ≤ n)
    (e : {i // U.Z.good i}) (f : {j // V.Z.good j}) (r : UnitPair Q σ k e.val f.val) :
    RawPair R fit fit' Q σ k (.inl (.inr e)) (.inl (.inr f)) := by
  refine ⟨.direct _ _ r, fun t => congrArg RawId.direct (r.name t), ?_, ?_, ?_, ?_⟩
  · intro t; rw [direct_place]; exact r.group
  · intro t; rw [direct_place]; exact r.group' p
  · intro t; rw [direct_place, direct_place]; exact r.hosts t
  · intro t
    rw [direct_place, direct_place]
    exact congrArg Sum.inl (Prod.ext (r.drop p hk t)
      (congrArg (R.root true) (r.plug p hk e.property f.property t)))

include p in
theorem RawPair.detour (hk : k + (h - a) + 2 ≤ n)
    (j : Fin (Detour.steps (terminalWidth Δ Y))) (e : U.Z.Exceptional) (f : V.Z.Exceptional)
    (r : UnitPair Q σ k e.val f.val) :
    RawPair R fit fit' Q σ k (.inr (j, e)) (.inr (j, f)) := by
  refine ⟨.detour _ _ _ r, fun t => congrArg (RawId.detour j.val) (r.name _), ?_, ?_, ?_, ?_⟩
  · intro t; rw [detour_place]; exact r.group
  · intro t; rw [detour_place]; exact r.group' p
  · intro t; simp only [detour_place, stop_side]; exact r.hosts _
  · intro t; rw [detour_place, detour_place]; exact r.stop p hk R _

include p in
/-- A hit at one endpoint identifies a supply at both endpoints.
The peer can use one extra step in the neighborhood relation. -/
theorem Region.raw (hk : k + (h - a) + 3 ≤ n) (e : U.Raw R) (t : Bool) (z : V.G.V)
    (hg : (U.rawPlace R fit e t).1 = σ) (hv : Q k (U.rawPlace R fit e t).2.1 z) :
    ∃ f, (V.rawPlace R fit' f t).2.1 = z ∧ RawPair R fit fit' Q σ (k + 1) e f := by
  rcases e with (⟨⟨v, x⟩, b⟩|j)|⟨i, j⟩
  · simp only [local_place] at hg hv
    obtain ⟨d, hd, hl⟩ := (p.toSurvey.agree (by omega) hv).local_wire hg R b
    refine ⟨.inl (.inl ⟨(z, x), d⟩), by rw [local_place], .inside .., fun _ => hd, ?_, ?_, ?_, ?_⟩
    · intro t; rw [local_place]; exact hg
    · intro t; rw [local_place]; exact hg
    · intro t; rw [local_place, local_place]; exact p.widen (by omega) hv
    · intro t
      simp only [local_place]
      unfold localSupply at hl
      rw [hl]
      rfl
  · simp only [direct_place] at hg hv
    obtain ⟨f, hf, hr⟩ := p.unit_pair (by omega) j.val t z hg hv
    let g := Subtype.mk f (hr.good.mp j.2)
    exact ⟨.inl (.inr g), by rw [direct_place]; exact hf,
      RawPair.direct R fit fit' p (by omega) j g hr⟩
  · simp only [detour_place, stop_side] at hg hv
    obtain ⟨f, hf, hr⟩ := p.unit_pair (by omega) j.val _ z hg hv
    let g : V.Z.Exceptional := ⟨f, mt hr.good.mpr j.2⟩
    exact ⟨.inr (i, g), by simp only [detour_place, stop_side]; exact hf,
      RawPair.detour R fit fit' p (by omega) i j g hr⟩

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Visible and hidden span names at a reset station -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c)

abbrev At := Cell a × (U.result R fit).vertex
abbrev station (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) :=
  (U.place R fit).symm (σ, v, loc)

inductive PortId (R : Rotor F Y w) (h : ℕ) where
  | border (b : Cell h) (j : ℕ)
  | demand (t : Bool) (name : ℕ)
  | line (visible t : Bool) (id : RawId R h)

variable (v : U.At R fit)
local notation "Dlv" => U.result R fit

def portKey : Reset.Port U.post Dlv v → PortId R h
  | .inl ⟨.inl q, _⟩ => .border (U.G.units.place q.val.1).2 q.val.2.val
  | .inl ⟨.inr (e, t), _⟩ => .line true t (U.rawKey R e.val t)
  | .inr ⟨.inl e, _⟩ => .demand false (endName U.post e false)
  | .inr ⟨.inr (.inl e), _⟩ => .demand true (endName U.post e true)
  | .inr ⟨.inr (.inr e), _⟩ => .line false false (U.rawKey R e false)

theorem exterior_key (j : U.post.toPresentation.BorderSpan) (hj) :
    U.portKey R fit v (exterior U.post Dlv v j hj) =
      .border (U.G.units.place j.val.1).2 j.val.2.val := rfl

theorem demand_key (e : U.G.E) (t : Bool) (he) :
    U.portKey R fit v (demand U.post Dlv v e t he) = .demand t (endName U.post e t) := by
  cases t <;> rfl

theorem supply_key (e : U.Raw R) (t : Bool) (he) :
    U.portKey R fit v (supply U.post Dlv v e t he) =
      if ((Dlv).supply e).1 = ((Dlv).supply e).2 then .line false false (U.rawKey R e false)
      else .line true t (U.rawKey R e t) := by
  unfold supply
  split <;> rfl

theorem supply_place (e : U.Raw R) (t : Bool) :
    U.place R fit (supplySite Dlv e t) = U.rawPlace R fit e t := rfl

theorem demand_place (e : U.G.E) (t : Bool) :
    U.place R fit (demandSite Dlv e t) = U.oldPlace R fit e t := by rw [oldPlace, point_eq]

theorem owner_place (p : U.G.V × Cell h) :
    U.place R fit ((Dlv).owner p) = (U.Z.group p.2, p.1,
      .inl (((U.Z.leaf p).drop a).2, R.root false (U.delivery.terminal p))) := rfl

private theorem unique_border {j k : U.post.toPresentation.BorderSpan}
    (he : (Dlv).owner (U.G.units.place j.val.1) = (Dlv).owner (U.G.units.place k.val.1))
    (hb : (U.G.units.place j.val.1).2 = (U.G.units.place k.val.1).2) (hs : j.val.2.val = k.val.2.val) :
    j = k := by
  have hp := congrArg (U.place R fit) he
  rw [owner_place, owner_place] at hp
  have hplace : U.G.units.place j.val.1 = U.G.units.place k.val.1 :=
    Prod.ext (congrArg (fun p => p.2.1) hp) hb
  apply Subtype.ext
  refine Prod.ext ?_ (Fin.ext hs)
  apply U.post.vertex.injective
  rw [U.post.vertex_eq, U.post.vertex_eq, hplace]

private theorem unique_demand {e f : U.G.E} (t : Bool)
    (he : demandSite Dlv e t = demandSite Dlv f t) (hh : endName U.post e t = endName U.post f t) : e = f := by
  apply U.end_inj_at _ hh
  have hp := congrArg (U.place R fit) he
  simp only [demand_place, old_place] at hp
  exact congrArg (fun p => p.2.1) hp

theorem portKey_injective : Function.Injective (U.portKey R fit v) := by
  rintro (⟨j|⟨e, t⟩, he⟩ | ⟨e|e|e, he⟩) (⟨k|⟨f, b⟩, hf⟩ | ⟨f|f|f, hf⟩) hh <;>
    simp [portKey] at hh
  · have : j = k := unique_border U R fit (he.trans hf.symm) hh.1 hh.2
    subst k; rfl
  · obtain ⟨rfl, hk⟩ := hh
    have hp : U.rawPlace R fit e.val t = U.rawPlace R fit f.val t :=
      congrArg (U.place R fit) (he.trans hf.symm)
    have : e = f := Subtype.ext (U.raw_inj R fit (congrArg (fun p => p.2.1) hp) hk)
    subst f; rfl
  · have : e = f := unique_demand U R fit false (congrArg Prod.fst (he.trans hf.symm)) hh
    subst f; rfl
  · have : e = f := unique_demand U R fit true (congrArg Prod.fst (he.trans hf.symm)) hh
    subst f; rfl
  · have hp : U.rawPlace R fit e false = U.rawPlace R fit f false :=
      congrArg (fun p => U.place R fit p.1) (he.trans hf.symm)
    have : e = f := U.raw_inj R fit (congrArg (fun p => p.2.1) hp) hh
    subst f; rfl

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Resident wires and their peer endpoints -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {Q : Relation U V} {k n : ℕ} {t : Bool}

theorem RawPair.loop {e : U.Raw R} {f : V.Raw R} (r : RawPair R fit fit' Q σ k e f)
    (p : Region U V σ Q n) (hk : k ≤ n) :
    ((U.result R fit).supply e).1 = ((U.result R fit).supply e).2 ↔
      ((V.result R fit').supply f).1 = ((V.result R fit').supply f).2 := by
  have eqn : U.rawPlace R fit e false = U.rawPlace R fit e true ↔
      V.rawPlace R fit' f false = V.rawPlace R fit' f true := by
    have ha := p.same (p.widen hk (r.host false)) (p.widen hk (r.host true))
    simp only [Prod.ext_iff, r.group, r.group', r.coord, ha]
  simpa only [rawPlace, Bool.cond_false, Bool.cond_true, Equiv.apply_eq_iff_eq] using eqn

theorem old_at {e : U.G.E} : demandSite (U.result R fit) e t = U.station R fit σ v loc ↔
    U.oldPlace R fit e t = (σ, v, loc) := by
  rw [station, Equiv.eq_symm_apply, demand_place]

theorem raw_at {e : U.Raw R} : supplySite (U.result R fit) e t = U.station R fit σ v loc ↔
    U.rawPlace R fit e t = (σ, v, loc) := (U.place R fit).eq_symm_apply

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
include p hk hr

theorem Region.old_here {e : U.G.E} (he : U.oldPlace R fit e t = (σ, v, loc)) :
    ∃ f, V.oldPlace R fit' f t = (σ, z, loc) ∧ UnitPair Q σ (k + 1) e f := by
  simp only [old_place, Prod.mk.injEq] at he
  obtain ⟨f, hf, r⟩ := p.unit_pair (by omega) e t z he.1 (he.2.1 ▸ hr)
  refine ⟨f, ?_, r⟩
  simp only [old_place, Prod.mk.injEq]
  refine ⟨r.group' p, hf, ?_⟩
  rw [← he.2.2]
  exact congrArg Sum.inl (Prod.ext (r.drop p (by omega) t).symm
    (congrArg (R.root false) (r.terminal p (by omega) t).symm))

theorem Region.raw_here {e : U.Raw R} (he : U.rawPlace R fit e t = (σ, v, loc)) :
    ∃ f, V.rawPlace R fit' f t = (σ, z, loc) ∧ RawPair R fit fit' Q σ (k + 1) e f := by
  obtain ⟨f, hf, r⟩ := p.raw R fit fit' hk e t z (by rw [he]) (by rwa [he])
  exact ⟨f, Prod.ext (r.group' t) (Prod.ext hf ((r.coord t).symm.trans (by rw [he]))), r⟩

theorem Region.raw_pair {e : U.Raw R} {f : V.Raw R}
    (he : U.rawPlace R fit e t = (σ, v, loc)) (hf : V.rawPlace R fit' f t = (σ, z, loc))
    (hn : U.rawKey R e t = V.rawKey R f t) : RawPair R fit fit' Q σ (k + 1) e f := by
  obtain ⟨j, hj, r⟩ := p.raw_here (fit' := fit') hk hr he
  have : j = f := V.raw_inj R fit' (by rw [hj, hf]) ((r.key t).symm.trans hn)
  rwa [this] at r

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # The scheduled reset has a short local factorization -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Spectral.Packet Classical

namespace Delivery
variable {P U X W F : Type} [Fintype P] [Field F] [Fintype X] [Fintype U]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

theorem deploy_simple : (d.deployRule R).Simple := by
  unfold deployRule
  apply Rule.Simple.join_outputs
  apply Rule.Simple.select
  apply Rule.Simple.place
  apply Rule.Simple.parallel
  intro x
  exact R.deploy_simple _ _ _ _ _ _

end Delivery

namespace Schedule
variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
  {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
  {l : V → Cell h → ℝ} {u g ε : ℝ}
  (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
  (D : Z.Dispatch o w) (R : Rotor F Y w)
  (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
  (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

theorem rule_simple : (Z.rule D R sw ok).Simple := by
  unfold rule
  apply Rule.Simple.partition
  · apply Rule.Simple.congr
    · exact (D.deploy_simple R).place _
    · rfl
  · apply Rule.Simple.place
    unfold Detour.Switch.rule
    apply Rule.Simple.congr
    · exact Rule.path_simple _ _
    · rfl

end Schedule
end Unification.OmegaNetworks.Compression.Packing

namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)

theorem result_simple (fits : U.Fits R c) : (U.result R fits).rule.Simple :=
  U.Z.rule_simple U.delivery R _ _

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # Serializing the outgoing spans and local tensor after a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Allocation

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D}
  {m d h' e ℓ cap : ℕ} {len : B ℓ → ℕ} {decode : B cap → (B e → ℕ → Bool) → F}

local notation "U" => scheme m d h' e ℓ cap len decode
local notation "Host" => endHost (q := q)
local notation "R" => Post.record d e ℓ (Format.addr cap)

variable (A : Allocation p q (scheme m d h' e ℓ cap len decode)) (size : Face p q → B ℓ)
  (payload : Cell a × q.vertex → B cap) (nav : B m → B d → B m)

def header : Face p q → (Post.field d e ℓ).obj
  | .inl j => (size (.inl j), S.direction r (p.vertex j.val.1, j.val.2), false, 0, 0)
  | .inr (b, t) => (size (.inr (b, t)), t, true, A.index (Host b t) (Host b (!t)), A.unitSeat b (!t))

def fields (v : Cell a × q.vertex) : B e → (Post.field d e ℓ).obj :=
  Function.extend (A.seat v) (fun j => A.header size j.val) (fun _ => Post.unused)

def localRecord (v : Cell a × q.vertex) : (R).obj :=
  (true, A.fields size v, payload v)

def records (x : B m) (y : B h') : (R).obj :=
  Function.extend A.vertex (A.localRecord size payload) (fun _ => Post.vacant) (x, y, 0)

def output : (U).format.obj := fun v => (nav v, (R).serial ∘ A.records size payload v)

local notation "out" => A.output size payload nav

theorem read_output (v : (U).Vtx) :
    (U).pattern out v = pattern len decode (A.records size payload v.1 v.2.1) :=
  congrArg (pattern len decode) ((R).serial.symm_apply_apply _)

theorem record_at (v : Cell a × q.vertex) :
    A.records size payload (A.vertex v).1 (A.vertex v).2.1 = A.localRecord size payload v :=
  A.vertex.injective.extend_apply _ _ v

theorem record_vacant (v : (U).Vtx) (hv : v ∉ Set.range A.vertex) :
    A.records size payload v.1 v.2.1 = Post.vacant := by
  have he : (v.1, v.2.1, (0 : B 0)) = v := Prod.ext rfl (Prod.ext rfl (Fin.eq_zero _).symm)
  unfold records
  rw [he]
  exact Function.extend_apply' _ _ _ hv

theorem stored (v : Cell a × q.vertex) :
    Dense.used (Post.order d e ℓ cap ((out (A.host v.2)).2 (A.block v.1))).val ≤
      Dense.used (payload v).val + (Post.headerFmt d e ℓ).width := by
  change Dense.used (Post.order d e ℓ cap
    ((R).serial (A.records size payload (A.vertex v).1 (A.vertex v).2.1))).val ≤ _
  rw [record_at]
  exact Post.order_length (A.localRecord size payload v)

theorem used (j : Face p q) :
    (A.records size payload (A.span j).1.1 (A.span j).1.2.1).2.1 (A.span j).2 = A.header size j := by
  let v := whereAt p q j
  change (A.records size payload (A.vertex v).1 (A.vertex v).2.1).2.1 (A.slot j) = _
  rw [record_at]
  let t : Visible p q v := ⟨j, rfl⟩
  change A.fields size v (A.seat v t) = A.header size t.val
  rw [fields, (A.seat v).injective.extend_apply]

theorem idle (t : (U).Span) (ht : t ∉ Set.range A.span) :
    (A.records size payload t.1.1 t.1.2.1).2.1 t.2 = Post.unused := by
  rcases t with ⟨v, j⟩
  by_cases hv : v ∈ Set.range A.vertex
  · obtain ⟨w, rfl⟩ := hv
    rw [record_at]
    have hn : j ∉ Set.range (A.seat w) := by
      rintro ⟨t, rfl⟩
      exact ht ⟨t.val, Prod.ext (congrArg A.vertex t.property) (A.slot_eq w t)⟩
    change A.fields size w j = _
    rw [fields, Function.extend_apply' _ _ _ hn]
  · rw [record_vacant _ _ _ _ hv]
    rfl

theorem exposed_direction (j : p.toPresentation.BorderSpan) :
    (U).direction out (A.span (.inl j)) = S.direction r (p.vertex j.val.1, j.val.2) := by
  rw [Scheme.direction, read_output]
  simp only [pattern, used, header]

variable (h₀ : len 0 = 0) (hlen : ∀ j, len (size j) = visibleWidth p q j)

include h₀ hlen in
theorem lengths : A.Lengths out where
  used j := by
    rw [Scheme.width, read_output]
    change len ((A.records _ _ _ _).2.1 _).1 = _
    rw [A.used]
    rcases j with j|⟨b, t⟩ <;> exact hlen _
  idle t ht := by
    rw [Scheme.width, read_output]
    change len ((A.records _ _ _ _).2.1 _).1 = _
    rw [A.idle _ _ _ ht]
    exact h₀

local notation "l" => A.lengths size payload nav h₀ hlen

theorem agrees
    (hop : ∀ (b : q.Survivors) t,
      nav (A.host (Host b t)) (A.index (Host b t) (Host b (!t))) = A.host (Host b (!t)))
    (H : ∀ v (x : B e → ℕ → Bool), decode (payload v) x =
      Transcript.sample ((q.contract G.units).table v)
        (fun j => let y := (visibleBits p q v).symm j; x (A.seat v y.1) y.2.val)) :
    A.Agrees l where
  sample v t := by
    rw [table_eq len decode out _ _ (A.read_output size payload nav _), record_at]
    change decode (payload v) _ = _
    rw [H]
    apply congrArg
    funext i
    obtain ⟨⟨j, b⟩, rfl⟩ := (visibleBits p q v).surjective i
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply, A.pin_at]
    have ht : b.val < (U).width out (A.vertex v, A.seat v j) := by
      rw [A.length_at l]
      exact b.isLt
    exact dite_eq_left ht
  vacant v hv t := by
    rw [table_eq len decode out _ _ (A.read_output size payload nav _), record_vacant _ _ _ _ hv]
    rfl
  outside j := by
    rw [Scheme.peer, read_output]
    simp only [pattern, used, header, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  idle t ht := by
    rw [Scheme.peer, read_output]
    simp only [pattern, A.idle _ _ t ht, Post.unused, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  dir b t := by
    rw [Scheme.direction, read_output]
    simp only [pattern, used, header]
  link b t := by
    dsimp only
    rw [read_output]
    simp only [pattern, used, header, ↓reduceIte]
  nav b t := hop b t

theorem boundary (H : A.Agrees l) (t : slots x ⊕ slots y) :
    let b := p.toSeating.ends (boundaryEnd _ t)
    let b' := (A.presentation l H).toSeating.ends (boundaryEnd _ t)
    (U).width out b'.1 = S.width r b.1 ∧ (U).direction out b'.1 = S.direction r b.1 ∧
      b'.2.val = b.2.val := by
  obtain ⟨j, rfl⟩ := p.toPresentation.exteriorBits.surjective t
  dsimp only [presentation]
  rw [p.toPresentation.border_pin, A.exposed_pin]
  exact ⟨(l).used (.inl j.1), A.exposed_direction size payload nav j.1, rfl⟩

theorem floor (H : A.Agrees l) {w : ℕ} (hw : ∀ b, w ≤ p.toPresentation.borderWidth b) :
    ∀ b, w ≤ (A.presentation l H).borderWidth b := by
  let p' := A.presentation l H
  intro b
  let j : p'.BorderBit := ⟨b, ⟨0, b.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.toPresentation.exteriorBits.surjective (p'.exteriorBits j)
  have h := (A.boundary size payload nav h₀ hlen H (p'.exteriorBits j)).1
  rw [p'.border_pin, ← ht, p.toPresentation.border_pin] at h
  exact (hw _).trans_eq h.symm

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Allocation
end

/-! # Posting a reset network from descriptions of the local tensors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Book

open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W' : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D}
  {m d h' e cap : ℕ} (b : Book S u e cap)
  (A : Allocation p q (b.scheme m d h')) (nav : B m → B d → B m)

abbrev data (v : Cell a × q.vertex) := b.payload p q v (A.seat v)

abbrev output := A.output (b.size p q) (b.data A) nav

local notation "Host" => Allocation.endHost (q := q)

/-- A recipe witnesses the length bound. Only its decoded function
determines the emitted label. -/
structure Ready : Prop where
  sizes : ∀ j, b.len (b.put (p.toPresentation.borderWidth j)) = p.toPresentation.borderWidth j
  hop : ∀ (t : q.Survivors) i,
    nav (A.host (Host t i)) (A.index (Host t i) (Host t (!i))) = A.host (Host t (!i))
  describe : ∀ v, ∃ c : Recipe S e,
    run b.ord u c = localEval p q v (A.seat v) ∧ Dense.cost c.2 = inherited p q v b.ord
  budget : ∀ v, overhead S e + inherited p q v b.ord ≤ cap

namespace Ready

variable {b A nav} (H : b.Ready A nav)
local notation "out" => b.output A nav
local notation "U" => b.scheme m d h'

include H in
theorem length (j : Face p q) : b.len (b.size p q j) = visibleWidth p q j := by
  cases j with
  | inl j => exact H.sizes j
  | inr _ => exact b.unit

include H in
theorem lengths : A.Lengths out := A.lengths (b.size p q) (b.data A) nav b.zero H.length

include H in
theorem data_spec (v : Cell a × q.vertex) :
    decoder b.ord u cap (b.data A v) = localEval p q v (A.seat v) ∧
      Dense.used (b.data A v).val ≤ overhead S e + inherited p q v b.ord := by
  obtain ⟨c, hc, hl⟩ := H.describe v
  rw [← hl]
  exact canonical_spec c hc (by rw [hl]; exact H.budget v)

theorem agrees : A.Agrees H.lengths :=
  A.agrees (b.size p q) (b.data A) nav b.zero H.length H.hop (fun v t => congrFun (H.data_spec v).1 t)

def posting : (U).Posting out (G.afterReset q) := A.posting H.lengths H.agrees

theorem boundary (t : slots x ⊕ slots y) :
    let i := p.toSeating.ends (boundaryEnd _ t)
    let j := H.posting.toSeating.ends (boundaryEnd _ t)
    (U).width out j.1 = S.width r i.1 ∧ (U).direction out j.1 = S.direction r i.1 ∧
      j.2.val = i.2.val :=
  A.boundary (b.size p q) (b.data A) nav b.zero H.length H.agrees t

theorem floor {w : ℕ} (hw : ∀ j, w ≤ p.toPresentation.borderWidth j) :
    ∀ j, w ≤ H.posting.toPresentation.borderWidth j :=
  A.floor (b.size p q) (b.data A) nav b.zero H.length H.agrees hw

theorem palette (W : Finset ℕ) (hw : ∀ j, p.toPresentation.borderWidth j ∈ W) :
    ∀ j, H.posting.toPresentation.borderWidth j ∈ W := by
  let p' := H.posting.toPresentation
  intro j
  let x : p'.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.toPresentation.exteriorBits.surjective (p'.exteriorBits x)
  have hh := (H.boundary (p'.exteriorBits x)).1
  rw [p'.border_pin, ← ht, p.toPresentation.border_pin] at hh
  exact Eq.mp (congrArg (· ∈ W) hh.symm) (hw t.1)

include H in
theorem stored (v : Cell a × q.vertex) :
    Dense.used (Post.order d e b.d cap ((out (A.host v.2)).2 (A.block v.1))).val ≤
      (Post.headerFmt d e b.d).width + overhead S e + inherited p q v b.ord := by
  refine (A.stored (b.size p q) (b.data A) nav v).trans ?_
  have := (H.data_spec v).2
  omega

end Ready
end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Book
end
