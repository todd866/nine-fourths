-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PricePush

open Unification.OmegaNetworks.Compression.Rounds

/-! # Uniqueness of the moved span corresponding to a given old span -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F T : Type} [Field F] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}

namespace Scheme.Posting
variable {S : Scheme F} {w : S.format.obj} (p : S.Posting w G)

theorem end_zero (j : G.diagram.End) : (p.toSeating.ends j).1.1.2.2 = 0 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.diagram.portEquiv.surjective j
  rw [p.toSeating.ends_at]
  exact congrArg (fun x => x.2.2) (p.vertex_eq v)

theorem boundary_zero (j : slots x ⊕ slots y) : (p.toPresentation.boundary j).val.1.1.2.2 = 0 := by
  cases j <;> exact p.end_zero _

end Scheme.Posting

namespace Attachment.Relocation.Moves
variable [Fintype T] {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "Sp" => Scheme.Span (scheme U)
local notation "src" => q.core.post.toPresentation.boundary
local notation "dst" => p.post.toPresentation.boundary

include h move in
private theorem previous_cases {j : Sp} {w : A.scheme.Span} (he : R.previous r M j = some w) :
    (∃ i, j = (U).fromCore (dst i).val.1 ∧ w = A.fromCore (src i).val.1) ∨
    (∃ t l, j = (frozen p slot t, A.outer Y l) ∧ w = (q.pres.vertex (.inr t), l)) := by
  rcases j with ⟨⟨v, c, d⟩, z⟩
  by_cases hd : d = 0
  · subst d
    simp only [previous, ↓reduceIte] at he
    by_cases hz : z ∈ Set.range (A.inner Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.inner Y).injective.extend_apply] at he
      let x : Y.scheme.Span := ((v, c, 0), l)
      have hx : (M.read x).isSome := by
        by_contra! hn
        have he' : (M.previous x).map A.fromCore = some w := he
        cases hm : M.read x <;> simp [Trail.Move.previous, hm] at he' hn
      obtain ⟨i, hi⟩ := move.active _ hx
      change (M.previous x).map A.fromCore = some w at he
      rw [← hi, (move.mapped i).1] at he
      exact .inl ⟨i, congrArg (U).fromCore hi.symm, (Option.some.inj he).symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he
  · simp only [previous, ite_eq_right hd] at he
    by_cases hz : z ∈ Set.range (A.outer Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.outer Y).injective.extend_apply] at he
      obtain ⟨i, hi, hw⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨t, rfl⟩ := R.active q _ _ hi
      exact .inr ⟨t, l, Prod.ext ((R.kept_iff q p slot h _ t).mp hi) rfl, hw.symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he

private theorem separate (t : T) (l : B A.e) (x : D.scheme.Span) :
    (q.pres.vertex (.inr t), l) ≠ A.fromCore x := by
  rw [q.frozen]
  exact fun he => q.positive t (congrArg (fun y => y.1.2.2) he)

include h move in
theorem previous_inner (i : slots x ⊕ slots y) (j : Sp) :
    R.previous r M j = some (A.fromCore (src i).val.1) ↔ j = (U).fromCore (dst i).val.1 := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨u, rfl, hu⟩ | ⟨t, l, _, ht⟩
    · have hs : (src i).val.1 = (src u).val.1 := by
        have h₁ := congrArg (fun t => t.1.1) hu
        have h₂ := congrArg (fun t => t.1.2.1) hu
        have h₃ := (q.core.post.boundary_zero i).trans (q.core.post.boundary_zero u).symm
        exact Prod.ext (Prod.ext h₁ (Prod.ext h₂ h₃)) (A.coreSpan.injective (congrArg Prod.snd hu))
      exact congrArg (U).fromCore (move.same hs).symm
    · exact (separate t l _ ht.symm).elim
  · rintro rfl
    rw [R.previous_core _ _ _ (p.post.boundary_zero i), (move.mapped i).1]
    rfl

include h move in
theorem previous_outer (t : T) (l : B A.e) (j : Sp) :
    R.previous r M j = some (q.pres.vertex (.inr t), l) ↔ j = (frozen p slot t, A.outer Y l) := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨i, _, hi⟩ | ⟨w, z, rfl, eqw⟩
    · exact (separate t l _ hi).elim
    · obtain ⟨hv, rfl⟩ := Prod.mk.inj eqw
      rw [Sum.inr.inj (q.pres.vertex.injective hv)]
  · rintro rfl
    rw [R.previous_frozen r M (frozen p slot t) l (h.positive t), h.kept_at]
    rfl

end Attachment.Relocation.Moves
end Unification.OmegaNetworks.Compression.Assembly
end

/-! # Reading the old peer through canonical neighboring stations -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}

namespace Relocation
variable {live : B Y.scheme.m → B Y.scheme.h → Bool} {M : Trail.Move D.scheme Y.scheme m}
local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)

theorem peer_pin (j : (W).Pin out) :
    (W).peer out j.1 = (edges j.1).2.map (resolve s j.1.1) := by
  rw [peer_at, ite_eq_left (Nat.zero_lt_of_lt j.2.isLt)]

def Hops (s : Y.format.obj) (j l : (W).Span) : Prop := ∃ i, resolve s j.1 i = l

private theorem hops (full : Y.full = true) (c t : H.V × Cell Y.scheme.h) (ht : t.1 ∈ H.N c.1)
    (eq : c.2 = t.2) {j l : (W).Span}
    (hj : (j.1.1, j.1.2.1) = (p.post.host c.1, p.post.block c.2))
    (hl : (l.1.1, l.1.2.1) = (p.post.host t.1, p.post.block t.2)) : Hops s j l := by
  have hn : t.1 ∈ Y.adj H c.1 := by simpa only [Template.adj, full, ↓reduceIte] using ht
  obtain ⟨n, he, _⟩ := (p.edge _ _).mp hn
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hj
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj hl
  refine ⟨(n, l.1.2.2, l.2), ?_⟩
  simp only [resolve, h₁, h₂, eq, he, ← h₃, ← h₄, Prod.mk.eta]

namespace Moves
variable (h : R.Moves q p slot) (ok : WriteActive p live)
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "old" => q.pres.toSeating.ends

include move in
theorem old_outer (i : Border.Ends a b x y) (j : (W).Span) :
    R.previous r M j = some (old (Z.outerEnd G.diagram i)).1 ↔ j = (new (Z.outerEnd H.diagram i)).1 := by
  rw [(h.outer_end ok edges i).1]
  have hw := q.outer_end i
  conv_lhs => rhs; arg 1; rw [← Prod.mk.eta (p := (old (Z.outerEnd G.diagram i)).1), hw]
  exact h.previous_outer move _ _ _

include move in
theorem old_inner (i : slots x ⊕ slots y) (j : (W).Span) :
    R.previous r M j = some (old (Z.coreEnd G.diagram (boundaryEnd G.diagram i))).1 ↔
      j = (new (Z.coreEnd H.diagram (boundaryEnd H.diagram i))).1 := by
  rw [(q.core_end _).1, (h.core_end ok edges _).1]
  have hh := h.previous_inner move i j
  cases i <;> exact hh

theorem tether_hops (full : Y.full = true) (i : slots x ⊕ slots y) :
    let c := (new (Z.coreEnd H.diagram (boundaryEnd H.diagram i))).1
    let t := (new (Z.outerEnd H.diagram (Border.other i))).1
    Hops s c t ∧ Hops s t c := by
  intro c t
  let v := H.units.place (portEnd H.diagram i)
  let w := H.park (L.tensor i)
  have hv : (c.1.1, c.1.2.1) = (p.post.host v.1, p.post.block v.2) := by
    have ht (j : H.diagram.End) : (p.post.toSeating.ends j).1.1 = p.post.vertex (H.diagram.station j) := by
      obtain ⟨⟨u, z⟩, rfl⟩ := H.diagram.portEquiv.surjective j
      rw [p.post.toSeating.ends_at, H.diagram.station_port]
      rfl
    unfold c
    rw [(h.core_end ok edges _).1]
    simp only [fromCore, ht, station_boundary, p.post.vertex_eq]
    rfl
  have hw : (t.1.1, t.1.2.1) = (p.post.host w.1, p.post.block w.2) := by
    unfold t
    rw [(h.outer_end ok edges _).1, Z.owner_other, ← q.tether]
    rfl
  obtain ⟨_, he, hn⟩ := H.tether i
  exact ⟨hops full v w hn he hv hw, hops full w v (H.ns _ _ hn) he.symm hw hv⟩

end Moves
end Relocation
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Internal connections are read directly from the new core -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Relocation.Moves
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)
local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "orig" => p.post.toSeating.ends

include move in
private theorem forward {i j : H.diagram.End}
    (hp : Y.scheme.Joins s.1 (orig i) (orig j)) :
    (W).Joins out (new (Z.coreEnd H.diagram i)) (new (Z.coreEnd H.diagram j)) ∧
      (W).direction out (new (Z.coreEnd H.diagram i)).1 = Y.scheme.direction s.1 (orig i).1 := by
  have hn : M.previous (orig i).1 = none := by
    cases he : M.read (orig i).1 with
    | none => rw [Trail.Move.previous, he]; rfl
    | some x =>
      obtain ⟨t, ht⟩ := move.active _ (show (M.read (orig i).1).isSome = true by rw [he]; rfl)
      have hh := (p.post.toPresentation.boundary t).property
      rw [ht, hp.1] at hh
      cases hh
  obtain ⟨hd, he⟩ := R.native r s M _ (p.post.end_zero i) hn
  have hi := h.core_end ok edges i
  have hj := h.core_end ok edges j
  refine ⟨⟨?_, hi.2.trans (hp.2.trans hj.2.symm)⟩, ?_⟩
  · rw [peer_pin, hi.1, hj.1, he, hp.1]
    rfl
  · rw [R.direction_at, hi.1]
    exact hd

include move in
theorem core_bond (j : H.diagram.E) :
    (seated).Bond (.inl (.inr (.inl j))) (.inr (.inr (.inl j))) := by
  have hp := p.post.internal j
  have a := h.forward ok move hp
  have b := h.forward ok move (hp.symm p.post.proper)
  have hd (t : Bool) : Y.scheme.direction s.1 (orig (cond t (.inr (.inr j)) (.inl (.inr j)))).1 = t := by
    obtain ⟨⟨i, l⟩, rfl⟩ := H.units.bits.symm.surjective j
    change Y.scheme.direction s.1 (orig (Scheme.endBit H i t l)).1 = t
    rw [(p.post.ordered i t l).1, p.post.dir]
  exact ⟨a.1, b.1, a.2.trans (hd false), b.2.trans (hd true)⟩

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Relocation.Moves
end

/-!
# A compact code for transported attachment labels

The station mask determines where to read each old selector. Only
occupied frozen seats need space for selectors. The core selector,
station numbers, and link fields remain unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment

open Coloring Packing
open scoped Classical

variable {k N ℓ : ℕ}

private def seats (s : Finset (B k)) (h : s.card ≤ N) : s ↪ Fin N :=
  s.equivFin.toEmbedding.trans (Fin.castLEEmb h)

private def save (N : ℕ) (s : Finset (B k)) (f : B k → B ℓ) : Fin N → B ℓ :=
  if h : s.card ≤ N then Function.extend (seats s h) (fun i => f i.val) (fun _ => 0) else fun _ => 0

private def loadSeats (s : Finset (B k)) (f : Fin N → B ℓ) (i : B k) : B ℓ :=
  if h : s.card ≤ N ∧ i ∈ s then f (seats s h.1 ⟨i, h.2⟩) else 0

private theorem load_save (s : Finset (B k)) (f : B k → B ℓ) (h : s.card ≤ N)
    (hz : ∀ i ∉ s, f i = 0) (i : B k) : loadSeats s (save N s f) i = f i := by
  by_cases hi : i ∈ s
  · simp only [loadSeats, dite_eq_left (And.intro h hi), save, dite_eq_left h]
    exact (seats s h).injective.extend_apply _ _ _
  · simp [loadSeats, hi, hz i hi]

variable {F : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k N : ℕ)

abbrev shortRecord :=
  Format.pair (.addr Y.scheme.ℓ) (.pair (Fmt.pi (fun _ : Fin N => Format.addr A.ℓ))
    (.vec k (.pair (.pair .bit (.addr A.k)) (.vec (A.spanBits Y) (A.contact Y k)))))

theorem short_width :
    (A.shortRecord Y k N).width = Y.scheme.ℓ + N * A.ℓ +
      2 ^ k * (1 + A.k + 2 ^ (A.spanBits Y) * (2 + Y.scheme.d + k + A.spanBits Y)) := by
  simp only [shortRecord, contact, endpoint, Format.width_pair, Format.width_addr,
    Format.width_vec, Fmt.width_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Format.width_bit]
  ring

private def storeRow (r : (A.record Y k).obj) : (A.shortRecord Y k N).obj :=
  (r.1, save N (occupiedSeats fun j => (r.2 j).1.1) (fun j => (r.2 j).1.2.1),
   fun j => (((r.2 j).1.1, (r.2 j).1.2.2), (r.2 j).2))

private def readRow (r : (A.shortRecord Y k N).obj) : (A.record Y k).obj :=
  (r.1, fun j => (((r.2.2 j).1.1, loadSeats (occupiedSeats fun j => (r.2.2 j).1.1) r.2.1 j,
    (r.2.2 j).1.2), (r.2.2 j).2))

def fitsRow (r : (A.record Y k).obj) : Prop :=
  let s := occupiedSeats fun j => (r.2 j).1.1
  s.card ≤ N ∧ ∀ j ∉ s, (r.2 j).1.2.1 = 0

private theorem read_store (r : (A.record Y k).obj) (h : A.fitsRow Y k N r) :
    A.readRow Y k N (A.storeRow Y k N r) = r := by
  refine Prod.ext rfl (funext fun j => Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl)
  exact load_save _ _ h.1 h.2 j

def writeShort :=
  (A.shortRecord Y k N).serial ∘ A.storeRow Y k N ∘ (A.record Y k).serial.symm

def readShort :=
  (A.record Y k).serial ∘ A.readRow Y k N ∘ (A.shortRecord Y k N).serial.symm

variable [Field F]

abbrev shrink : Attachment Y := (A.transport Y k).recode (A.shortRecord Y k N).width (A.readShort Y k N)

def shorten (r : (A.transport Y k).format.obj) : (A.shrink Y k N).format.obj :=
  (r.1, fun i j => A.writeShort Y k N (r.2 i j))

def Sparse (r : (A.transport Y k).format.obj) : Prop :=
  ∀ i j, A.fitsRow Y k N ((A.record Y k).serial.symm (r.2 i j))

variable {A Y k N} {r : (A.transport Y k).format.obj}

theorem Sparse.restore (h : A.Sparse Y k N r) :
    r.2 = fun i j => A.readShort Y k N ((A.shorten Y k N r).2 i j) := by
  funext i j
  simp only [shorten, readShort, writeShort, Function.comp_apply, Equiv.symm_apply_apply,
    read_store _ _ _ _ _ (h i j), Equiv.apply_symm_apply]

variable {T : Type} [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
  {G : HostNet F L Y.scheme.h u} {Z : Border F T a b x y}

def Encloses.shrink (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (A.shrink Y k N).Encloses (A.shorten Y k N r) G Z := q.recode h.restore

@[simp] theorem Encloses.shrink_core (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).core = q.core := q.recode_core h.restore

@[simp] theorem Encloses.shrink_vertex (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).pres.vertex = q.pres.vertex := q.recode_vertex h.restore

@[simp] theorem Encloses.shrink_slot (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).slot = q.slot := q.recode_slot h.restore

theorem Relocation.sparse (R : A.Relocation Y k) {src : A.format.obj} {s : Y.format.obj}
    {live : B Y.scheme.m → B Y.scheme.h → Bool} {links : A.Links Y k}
    (q : (A.transport Y k).Encloses (R.write src s live links) G Z)
    {δ : ℝ} (hd : 0 < δ) (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, G.load v i ≤ (N : ℝ) * δ) :
    A.Sparse Y k N (R.write src s live links) := by
  intro i j
  refine ⟨q.slot_count hd charge bound i j, ?_⟩
  simp only [write, Equiv.symm_apply_apply, localRecord]
  intro t ht
  change (R.origin src live (i, j, t)).2.1 = 0
  by_cases hzero : t = 0
  · simp [origin, hzero]
  have hoff : (R.origin src live (i, j, t)).1 ≠ true := by
    intro h
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero, h⟩)
  unfold origin at hoff ⊢
  cases he : R.kept src (i, j, t) <;> simp [hzero, he] at hoff ⊢

namespace Data
variable (s : (A.transport Y k).Data a b u) (h : A.Sparse Y k N s.raw)

def shrink : (A.shrink Y k N).Data a b u :=
  ⟨s.T, s.a, s.b, s.L, s.G, s.Z, A.shorten Y k N s.raw, s.q.shrink h⟩

theorem shrink_fits {t : ℕ} (fit : s.Fits t) : (s.shrink h).Fits t :=
  recode_fits h.restore fit

theorem shrink_data {t : ℕ} (fit : s.Fits t) (i : Val a) (j : Val b) :
    (s.shrink h).data (s.shrink_fits h fit) i j = s.data fit i j :=
  s.q.recode_store h.restore fit i j

end Data
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # One common label-compression table for a whole frame -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment

open Coloring

variable {F : Type} [Field F] {D : Template F}
  (A : Attachment D) (Y : Template F) (k N : ℕ)

def shrinkWidth := (A.transport Y k).ℓ + (A.shrink Y k N).ℓ

def shrinkGate :=
  weightTable (A := .addr (A.transport Y k).ℓ) (D := .addr (A.shrink Y k N).ℓ)
    (A.writeShort Y k N) (fun _ => (1 : F))

theorem shrink_arity : wd (A.shrinkGate Y k N).1 + wd (A.shrinkGate Y k N).2.1 = A.shrinkWidth Y k N := by
  simp only [shrinkGate, shrinkWidth, weightTable, lookup, wd_word, Format.width_addr]

def shortenCost :=
  4 * Y.format.width + 2 ^ Y.scheme.m * (2 ^ Y.scheme.h * (1 + A.shrinkWidth Y k N))

def shrinkCost (x y : Wire) (height : ℕ) :=
  A.shortenCost Y k N + 4 * (payload x y height Y.scheme.m).width

variable {A Y k N} {u v : ℕ} {L : Set (Table F)}
  (hu : 3 ≤ u) (hf : A.shrinkWidth Y k N ≤ u) (hl : A.shrinkGate Y k N ∈ L)

include hu hf hl

theorem shorten_net : Map F u L (A.transport Y k).format (A.shrink Y k N).format
    (A.shorten Y k N) (A.shortenCost Y k N) := by
  let X := Format.addr (A.transport Y k).ℓ
  let W := Format.addr (A.shrink Y k N).ℓ
  have he : X.width + W.width = A.shrinkWidth Y k N := by
    rw [Format.width_addr, Format.width_addr]
    rfl
  have row : Map F u L X W (A.writeShort Y k N) (1 + A.shrinkWidth Y k N) := by
    rw [← he, ← add_assoc]
    exact Kernel.lookup (he.le.trans hf) hl
  have codes := Map.vec (t := Y.scheme.m) _ (fun _ => Map.vec (t := Y.scheme.h) _ (fun _ => row))
  exact (Map.circuit hu (Circuit.id F Y.format)).par codes

/-- The payload stays in its original order and the diagram is unchanged. -/
theorem shrink_frames {x y : Wire} {height : ℕ}
    {P : (A.transport Y k).Data x y v → Prop} {Q : (A.shrink Y k N).Data x y v → Prop}
    (hs : ∀ s, P s → A.Sparse Y k N s.raw)
    (hq : ∀ s (h : P s), Q (s.shrink (hs s h))) :
    Transforms F u L ((A.transport Y k).frame x y v height P) ((A.shrink Y k N).frame x y v height Q)
      (A.shrinkCost Y k N x y height) := by
  let X := (A.transport Y k).frame x y v height P
  let W := (A.shrink Y k N).frame x y v height Q
  let send (s : X.state) : W.state :=
    ⟨s.val.shrink (hs s.val s.property.1), hq s.val s.property.1,
      s.val.shrink_fits (hs s.val s.property.1) s.property.2⟩
  have net := (shorten_net hu hf hl).par (Map.circuit hu (Circuit.id F (payload x y height Y.scheme.m)))
  refine Transforms.of_map _ send net (fun _ => rfl) (fun s i j => Prod.ext rfl ?_)
  exact (s.val.shrink_data (hs s.val s.property.1) s.property.2 i j).symm

end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Locating the predecessor of a span using only short indices -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) {k p : ℕ}

structure Source (p : ℕ) where
  hop : B p
  block : B D.scheme.h
  seat : B A.k
  label : B A.ℓ

abbrev Key (p : ℕ) := A.Source p × B A.e

variable (self : B p) (x : (A.bundle Y k p).obj)

def frozen (j : B k) : Option (A.Source p) :=
  let w := x.1.2.2.2 j
  let z := x.2 (request Y k (.inr j))
  if w.1 = true ∧ A.live z w.2.2 = true ∧ w.2.2 ≠ 0 then some ⟨self, w.2.1, w.2.2, z⟩ else none

def coreKey (j : B Y.scheme.e) : Option (A.Key p) :=
  let w := x.1.2.2.1 j
  let z := x.2 (request Y k (.inl j))
  if w.1 then some (⟨w.2.1, w.2.2.1, 0, z⟩, A.coreSpan w.2.2.2.2) else none

def key (i : B k) (j : B (A.spanBits Y)) : Option (A.Key p) :=
  if i = 0 then Function.extend (A.inner Y) (A.coreKey x) (fun _ => none) j
  else Function.extend (A.outer Y) (fun t => (A.frozen self x i).map (fun s => (s, t))) (fun _ => none) j

def memberAt (i : B k) : A.member.obj :=
  if i = 0 then (x.1.2.1, 0, 0)
  else (A.frozen self x i).elim (false, 0, 0) (fun t => (true, t.label, t.seat))

namespace Query
variable {A} (q : Query A Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h)

def relocate (o : A.Source p) : A.scheme.Vtx := (q.M.nav i o.hop, o.block, o.seat)

def name (w : A.Key p) : A.scheme.Span := (q.relocate i w.1, w.2)

def letter (j : A.scheme.Vtx) := q.old.2 j.1 j.2.1

local notation "X" => q.received self i j

theorem frozen_eq (hs : q.M.nav i self = q.R.parent i) (l : B k) :
    (A.frozen self X l).map (fun w => (q.relocate i w, w.label)) =
      (q.R.kept q.old (i, j, l)).map (fun v => (v, q.letter v)) := by
  have key : (X).1.2.2.2 l = A.tag (q.R.prev i j l) := rfl
  unfold frozen Relocation.kept Relocation.back
  rw [key]
  cases hw : q.R.prev i j l with
  | none => simp [tag]
  | some w =>
    rw [q.answer_slot self i j hs l w hw]
    simp only [tag, true_and, Option.map_some]
    by_cases h : A.live (q.old.2 (q.R.parent i) w.1) w.2 = true ∧ w.2 ≠ 0
    · simp [h.1, h.2, hs, relocate, letter]
      exact ⟨w.1, w.2, ⟨rfl, h⟩, rfl, rfl⟩
    · simp [h]
      exact fun u => not_ne_iff.mp (fun v => h ⟨u, v⟩)

theorem core_eq (l : B Y.scheme.e) :
    (A.coreKey X l).map (fun w => (q.name i w, w.1.label)) =
      ((q.M.previous ((i, j, 0), l)).map A.fromCore).map (fun w => (w, q.letter w.1)) := by
  have key : (X).1.2.2.1 l = Trail.point D.scheme (q.M.read ((i, j, 0), l)) := rfl
  unfold coreKey Trail.Move.previous
  rw [key]
  cases hw : q.M.read ((i, j, 0), l) with
  | none => rfl
  | some w => rw [q.answer_core self i j l w hw]; rfl

variable [Field F] (hs : q.M.nav i self = q.R.parent i)

include hs in
theorem key_eq (t : B k) (l : B (A.spanBits Y)) :
    (A.key self X t l).map (fun w => (q.name i w, w.1.label)) =
      (q.R.previous q.old q.M ((i, j, t), l)).map (fun w => (w, q.letter w.1)) := by
  unfold key Relocation.previous
  by_cases ht : t = 0
  · simp only [ht, ite_true]
    by_cases h : l ∈ Set.range (A.inner Y)
    · obtain ⟨v, rfl⟩ := h
      erw [(A.inner Y).injective.extend_apply, (A.inner Y).injective.extend_apply]
      exact q.core_eq self i j v
    · erw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl
  · simp only [ht, ite_false]
    by_cases h : l ∈ Set.range (A.outer Y)
    · obtain ⟨v, rfl⟩ := h
      erw [(A.outer Y).injective.extend_apply, (A.outer Y).injective.extend_apply]
      have hh := congrArg (Option.map (fun z : A.scheme.Vtx × B A.ℓ => ((z.1, v), z.2)))
        (q.frozen_eq self i j hs t)
      simp only [Option.map_map] at hh ⊢
      exact hh
    · erw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl

omit [Field F] in
include hs in
theorem member_eq (t : B k) : A.memberAt self X t = q.R.origin q.old q.active (i, j, t) := by
  unfold memberAt Relocation.origin
  by_cases ht : t = 0
  · rw [ite_eq_left ht, ite_eq_left ht]; rfl
  · rw [ite_eq_right ht, ite_eq_right ht]
    have hh := q.frozen_eq self i j hs t
    cases h : A.frozen self X t <;> cases h' : q.R.kept q.old (i, j, t)
    all_goals simp only [h, h', Option.map_none, Option.map_some, Option.some.injEq] at hh
    · rfl
    · cases hh
    · cases hh
    · exact congrArg (fun z : A.scheme.Vtx × B A.ℓ => (true, z.2, z.1.2.2)) hh

end Query
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Inspecting endpoint labels without long host names in any block -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring
variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev Review := Inspect.Row D.scheme.d Y.scheme.d p (A.bundle Y k p)

variable {A Y k p}

def Query.review (q : A.Query Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h) : (A.Review Y k p).obj :=
  (Alias.mask ((fun t => D.nav q.old.1 (q.M.nav i t)), (fun t => q.M.nav (Y.nav q.fresh i t))),
    q.received self i j, fun t => q.received self (Y.nav q.fresh i t) j)

end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-!
# Identifying the remote tether endpoint

A shared Boolean mask compares the old host names. Block, seat
and span comparisons take place entirely on the short records.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Packing Coloring Compression.BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p : ℕ}
    (self : B p) (x : (A.Review Y k p).obj)

abbrev OldEnd (A : Attachment D) := B D.scheme.d × B A.k × B A.e

def detect (w : A.Source p) (dst : A.OldEnd) (t : (A.endpoint Y k).obj) : Bool :=
  match A.key self (x.2.2 t.1) t.2.1 t.2.2 with
  | none => false
  | some u => x.1 w.hop dst.1 t.1 u.1.hop && decide ((u.1.block, u.1.seat, u.2) = (w.block, dst.2))

def contactAt (v : B k) (j : B (A.spanBits Y)) : Bool × Option (A.endpoint Y k).obj :=
  match A.key self x.2.1 v j with
  | none =>
    let r := Y.scheme.decode x.2.1.1.1
    Function.extend (A.inner Y) (fun t =>
      (r.direction 0 t, (r.peer 0 t).map (fun p => (p.1, 0, A.inner Y p.2.2)))) (fun _ => (false, none)) j
  | some w =>
    let r := A.decode w.1.label
    (r.direction w.1.seat w.2, (r.peer w.1.seat w.2).bind (fun dst => Relocation.seek (detect self x w.1 dst)))

def rebuild : (A.record Y k).obj :=
  (x.2.1.1.1, fun j => (A.memberAt self x.2.1 j, fun l => A.point Y k (contactAt self x j l)))

namespace Query
variable (q : Query A Y k p) (self : B p) (hs : ∀ i, q.M.nav i self = q.R.parent i)
    (i : B Y.scheme.m) (j : B Y.scheme.h)

local notation "X" => q.review self i j
local notation "W" => q.received self i j

include hs in
theorem previous_eq (v : B k) (l : B (A.spanBits Y)) :
    q.R.previous q.old q.M ((i, j, v), l) = (A.key self W v l).map (q.name i) := by
  have h := congrArg (Option.map Prod.fst) (q.key_eq self i j (hs i) v l)
  simpa only [Option.map_map, Function.comp_def, Option.map_id'] using h.symm

def remote (w : A.Source p) (dst : A.OldEnd) : A.scheme.Span :=
  ((D.nav q.old.1 (q.M.nav i w.hop) dst.1, w.block, dst.2.1), dst.2.2)

include hs in
theorem detect_eq (w : A.Source p) (dst : A.OldEnd) (v : B k) (t : (A.endpoint Y k).obj) :
    detect self X w dst t =
      decide (q.R.previous q.old q.M (Relocation.resolve q.fresh (i, j, v) t) = some (q.remote i w dst)) := by
  unfold Relocation.resolve
  rw [q.previous_eq self hs]
  unfold detect review
  dsimp only
  cases A.key self (q.received self (Y.nav q.fresh i t.1) j) t.2.1 t.2.2 with
  | none => simp
  | some u =>
    obtain ⟨h, s, l⟩ := dst
    apply Bool.eq_iff_iff.mpr
    simp only [Alias.mask, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Option.map_some,
      Option.some.injEq, name, relocate, remote]
    tauto

include hs in
theorem contact_eq (v : B k) (l : B (A.spanBits Y)) :
    contactAt self X v l = q.R.links q.old q.fresh q.M ((i, j, v), l) := by
  unfold contactAt Relocation.links
  have hk := q.key_eq self i j (hs i) v l
  have hr := q.previous_eq self hs i j v l
  rw [hr] at hk ⊢
  change (match A.key self W v l with | none => _ | some t => _) = _
  cases h : A.key self W v l with
  | none => rfl
  | some w =>
    simp only [h, Option.map_some, Option.some.injEq] at hk
    have hv : w.1.label = q.letter (q.name i w).1 := congrArg Prod.snd hk
    let r := A.decode w.1.label
    have hd : A.scheme.direction (A.rows q.old) (q.name i w) = r.direction w.1.seat w.2 :=
      congrArg (fun t => (A.decode t).direction w.1.seat w.2) hv.symm
    have hp : A.scheme.peer (A.rows q.old) (q.name i w) =
        (r.peer w.1.seat w.2).map (q.remote i w.1) :=
      congrArg (fun t => ((A.decode t).peer w.1.seat w.2).map (q.remote i w.1)) hv.symm
    simp only [Option.map_some, hd, hp]
    refine Prod.ext ?_ ?_
    · rfl
    change (r.peer w.1.seat w.2).bind _ = ((r.peer w.1.seat w.2).map _).bind _
    cases r.peer w.1.seat w.2 with
    | none => rfl
    | some dst => exact congrArg Relocation.seek (funext fun t => q.detect_eq self hs i j w.1 dst v t)

include hs in
theorem rebuild_eq :
    rebuild self X = q.R.localRecord q.old q.fresh q.active (q.R.links q.old q.fresh q.M) i j := by
  unfold rebuild Relocation.localRecord
  refine Prod.ext rfl (funext fun v => Prod.ext (q.member_eq self i j (hs i) v) ?_)
  exact funext fun l => congrArg (A.point Y k) (q.contact_eq self hs i j v l)

end Query
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Tether connections and untouched exterior pins after reattachment -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}

private theorem Encloses.bond (q : A.Encloses r G Z) (j : (Z.attach G.diagram).E) :
    q.pres.toSeating.Bond (.inl (.inr j)) (.inr (.inr j)) :=
  ⟨q.pres.internal j, (q.pres.internal j).symm q.pres.proper, q.directed _, q.directed _⟩

private theorem Encloses.tether_bond (q : A.Encloses r G Z) (i : slots x ⊕ slots y) :
    q.pres.toSeating.Bond (Z.coreEnd G.diagram (boundaryEnd G.diagram i)) (Z.outerEnd G.diagram (Border.other i)) := by
  cases i with
  | inl i => exact q.bond (.inr (.inl i))
  | inr i => exact (q.bond (.inr (.inr i))).swap

namespace Relocation.Moves
variable (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)
local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "old" => q.pres.toSeating.ends

private theorem transfer {j l : (Z.attach H.diagram).End} {w t : (Z.attach G.diagram).End}
    (bond : q.pres.toSeating.Bond w t)
    (hj : ∀ z, R.previous r M z = some (old w).1 ↔ z = (new j).1)
    (hl : ∀ z, R.previous r M z = some (old t).1 ↔ z = (new l).1)
    (ej : (new j).2.val = (old w).2.val) (el : (new l).2.val = (old t).2.val)
    (dj : w.isRight = j.isRight) (dl : t.isRight = l.isRight)
    (hop : Hops s (new j).1 (new l).1 ∧ Hops s (new l).1 (new j).1) : (seated).Bond j l := by
  have a := R.linked r s M ((hj _).mpr rfl) bond.1.1 hl hop.1
  have b := R.linked r s M ((hl _).mpr rfl) bond.2.1.1 hj hop.2
  have offset := ej.trans (bond.1.2.trans el.symm)
  exact ⟨⟨(peer_pin _).trans a.2, offset⟩, ⟨(peer_pin _).trans b.2, offset.symm⟩,
    (R.direction_at _ _ _ _ _).trans (a.1.trans (bond.2.2.1.trans dj)),
    (R.direction_at _ _ _ _ _).trans (b.1.trans (bond.2.2.2.trans dl))⟩

include move in
theorem tether_bond (full : Y.full = true) (i : slots x ⊕ slots y) :
    (seated).Bond (Z.coreEnd H.diagram (boundaryEnd H.diagram i)) (Z.outerEnd H.diagram (Border.other i)) := by
  apply h.transfer ok (q.tether_bond i) (h.old_inner ok move i) (h.old_outer ok move (Border.other i)) _
    (h.outer_end ok edges _).2 (by cases i <;> rfl) (by cases i <;> rfl) (h.tether_hops ok full i)
  rw [(h.core_end ok edges _).2, (q.core_end _).2]
  have eq := (move.mapped i).2.2
  cases i <;> exact eq

include move in
theorem outer_free (i : Border.Ends a b x y)
    (hi : A.scheme.peer (A.rows r) (old (Z.outerEnd G.diagram i)).1 = none) :
    (seated).Free (Z.outerEnd H.diagram i) := by
  have he := R.detached r s M ((h.old_outer ok move i _).mpr rfl) hi
  constructor
  · rw [peer_pin, he]
    rfl
  · rw [R.direction_at, he, q.directed]
    rcases i with (i|i)|(i|i) <;> rfl

end Relocation.Moves
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Reattaching the unchanged border after moving the core -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Relocation.Moves
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation) (full : Y.full = true)

local notation "links" => R.links r s M

include move full in
theorem connected : (h.seating ok links).Connected where
  used j he := by
    rw [R.peer_at] at he
    by_contra! hn
    exact he (ite_eq_right (not_lt.mpr hn))
  bond
    | .inl e => h.core_bond ok move e
    | .inr (.inl i) => h.tether_bond ok move full (.inl i)
    | .inr (.inr i) => (h.tether_bond ok move full (.inr i)).swap
  input i := h.outer_free ok move (.inl (.inl i)) (q.pres.input i)
  output i := h.outer_free ok move (.inr (.inl i)) (q.pres.output i)

/-- The emitted attachment presents exactly the new core and the old
border, with the same exterior bit order and the same parked charges. -/
def enclose : (A.transport Y k).Encloses (R.write r s live links) H Z where
  full := full
  tether := q.tether
  core := p
  pres := (h.connected ok move full).presentation
  directed := (h.connected ok move full).directed
  occupied j := by rw [R.live_at]; exact h.in_range ok j
  slot := slot
  positive := h.positive
  internal _ := rfl
  frozen _ := rfl
  charge := h.charge links
  ordered := h.core_pin ok links

theorem exterior_pin (i : slots a ⊕ slots b) :
    let j := ((h.enclose ok move full).pres.boundary i).val
    let z := (q.pres.boundary i).val
    R.kept r j.1.1 = some z.1.1 ∧ j.1.2 = A.outer Y z.1.2 ∧ j.2.val = z.2.val := by
  have aux (i : Border.Ends a b x y) :
      let j := (h.seating ok links).ends (Z.outerEnd H.diagram i)
      let z := q.pres.toSeating.ends (Z.outerEnd G.diagram i)
      R.kept r j.1.1 = some z.1.1 ∧ j.1.2 = A.outer Y z.1.2 ∧ j.2.val = z.2.val := by
    have ht := h.outer_end ok links i
    refine ⟨?_, congrArg Prod.snd ht.1, ht.2⟩
    rw [ht.1, q.outer_end, h.kept_at]
  cases i with
  | inl i => exact aux (.inl (.inl i))
  | inr i => exact aux (.inr (.inl i))

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Relocation.Moves
end

/-!
# Preserving the height of the exterior bit bank

Each exterior bit belongs to a frozen member. All the bits stored
at a new host came from its one parent, so the old height suffices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Relocation
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation) (full : Y.full = true)

omit [Field F] in
theorem parent_of_kept (j : Place Y k) (w : A.scheme.Vtx) (hw : R.kept r j = some w) :
    R.parent j.1 = w.1 := by
  have hh := (Option.filter_eq_some_iff.mp hw).1
  obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp hh
  exact congrArg Prod.fst ht

namespace Moves
local notation "U" => A.transport Y k
local notation "r'" => R.write r s live (R.links r s M)

include h ok move full in
theorem volume_le (i : B Y.scheme.m) :
    (U).scheme.load ((U).rows r') i ≤ A.scheme.load (A.rows r) (R.parent i) := by
  let p' := (h.enclose ok move full).pres
  let e := p'.boundary.symm.trans q.pres.boundary
  have he (j : (U).scheme.exposed ((U).rows r')) :
      R.parent ((U).scheme.owner _ j) = A.scheme.owner _ (e j) := by
    obtain ⟨x, rfl⟩ := p'.boundary.surjective j
    rw [show e (p'.boundary x) = q.pres.boundary x from congrArg q.pres.boundary (p'.boundary.symm_apply_apply x)]
    exact parent_of_kept _ _ (h.exterior_pin ok move full x).1
  let f (j : (U).scheme.fiber ((U).rows r') i) : A.scheme.fiber (A.rows r) (R.parent i) :=
    ⟨e j.val, (he j.val).symm.trans (congrArg R.parent j.property)⟩
  exact Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

include h ok move full in
theorem fits {V height : ℕ} (fit : A.scheme.Fits (A.rows r) V height) :
    (U).scheme.Fits ((U).rows r') (volume a b Y.scheme.m) height :=
  (h.enclose ok move full).pres.fits le_rfl (fun i => (h.volume_le ok move full i).trans (fit.2 _))

end Moves
end Unification.OmegaNetworks.Compression.Assembly.Attachment.Relocation
end

/-! # Recovering both projected graph masks on the child address list -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (Δ C : ℕ)

abbrev ChildHeader := Format.vec (D.size a) (.pair (.pair .bit .bit) (Group.Flags (D.degree a Δ C)))

def childHeader (r : D.format.obj) : (D.ChildHeader a Δ C).obj :=
  fun i => ((D.childLive a r i, D.childFrozen a r i),
    fun j => (true, Child.coreFlags (D.childNav a ha Δ C r) (D.childCore a ha Δ r) i j))

variable [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G) (hd : 0 < Δ) (hc : Δ ≤ C)

local notation "H" => Child.host p.post.host (D.scheme.h - a)
local notation "nav" => D.childNav a ha Δ C r
local notation "meta" => D.childHeader a ha Δ C r
local notation "Q" => G.project a ha Δ C hc

theorem child_frozen (v : Site G.V (D.scheme.h - a)) :
    D.childFrozen a r (H v) = true ↔ G.frozen v.1 := by
  rw [childFrozen, Child.host_parts]
  exact p.frozen v.1

include hd hc in
theorem child_closed (v : Site G.V (D.scheme.h - a)) (j : B (D.degree a Δ C)) :
    nav (H v) j ∈ Set.range H := by
  obtain ⟨w, _, hw⟩ := ((D.child_presents a ha p).mem (D.bound_pos Δ C hd hc) v _).mp ⟨j, rfl⟩
  exact ⟨w, hw⟩

include hd in
theorem child_edge (v w : Site G.V (D.scheme.h - a)) :
    w ∈ (if D.full then (Q).N else (Q).C) v ↔
      ∃ j, nav (H v) j = H w ∧ ((meta (H v)).2 j).1 = true := by
  have he : (∃ j, nav (H v) j = H w) ↔ w ∈ cube (near (D.adj G) (D.bound Δ C)) v := by
    refine ((D.child_presents a ha p).mem (D.bound_pos Δ C hd hc) v _).trans ?_
    simp
  simp only [childHeader, and_true]
  rw [he]
  by_cases ht : D.full = true
  · rw [adj, bound, ite_eq_left ht, ite_eq_left ht, ite_eq_left ht]
    rfl
  · rw [adj, bound, ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
    rfl

include hd in
theorem child_core (v w : Site G.V (D.scheme.h - a)) :
    w ∈ (Q).C v ↔ ∃ j, nav (H v) j = H w ∧ ((meta (H v)).2 j).2 = true := by
  have he : (∃ j, D.childCore a ha Δ r (H v) j = H w) ↔ w ∈ (Q).C v := by
    refine ((D.core_presents a ha p).mem hd v _).trans ?_
    change (∃ u ∈ cube (near G.C Δ) v, H u = H w) ↔ w ∈ cube (near G.C Δ) v
    simp
  simp only [childHeader, Child.coreFlags, decide_eq_true_eq]
  constructor
  · intro hw
    have hh := D.child_hop a ha Δ C p hd hc v w hw
    exact ⟨_, hh, by rw [hh]; exact he.mpr hw⟩
  · rintro ⟨j, hj, k, hk⟩
    exact he.mp ⟨k, hk.trans hj⟩

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-!
# Computing the common affine color on grouped records

The first pass only reads the interval tags and outgoing stubs. Each
group at a live host votes for all the colors at once. Unused hosts
always give a zero ballot.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)

abbrev Candidate := Branches.format D.scheme.m a ((D.scheme.h - a) + D.scheme.e) b

abbrev Source := Window.Source D.scheme (D.scheme.h - a) b
abbrev Batch := Fmt.groups D.scheme.m D.scheme.d a (D.Source a b)

def light (i : B ((D.scheme.h - a) + 1)) (j : B (D.scheme.h - a)) := decide (thick (colorIndex (D.scheme.h - a) i) ((cellIndex (D.scheme.h - a)).symm j))

def recolor (x : (D.Source a b).obj) (c : B ((D.scheme.h - a) + 1)) : (D.Source a b).obj :=
  (x.1, x.2.1, D.light a c, x.2.2.2)

def score (x : (D.Source a b).obj) (c : B ((D.scheme.h - a) + 1)) : B ((D.scheme.h - a) + D.scheme.e + 1) :=
  let row := Match.rows (D.recolor a b x c).2.2
  ⟨(Finset.univ.filter fun i => row.control.1 i).card, by
    refine (Finset.card_filter_le _ _).trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin, pow_succ]
    have : 0 < (2 : ℕ) ^ ((D.scheme.h - a) + D.scheme.e) := by positivity
    omega⟩

abbrev Vote := Format.vec ((D.scheme.h - a) + 1) (.addr ((D.scheme.h - a) + D.scheme.e + 1))
def vote (x : Bool × (D.Source a b).obj) : (D.Vote a).obj :=
  if x.1 then D.score a b x.2 else fun _ => 0

def sample (r : D.format.obj) (X : (D.Batch a b).obj) (i : B (D.scheme.m + a)) :=
  let y := Match.rowIndex D.scheme.m a i
  (D.live r y.1, (X y.1).2 y.2)

def winner (r : D.format.obj) (X : (D.Batch a b).obj) : B ((D.scheme.h - a) + 1) :=
  elect ⊤ (fun c i => D.vote a b (D.sample a b r X i) c)

def scout (r : D.format.obj) (labels : (Window.Tags D.scheme a (D.scheme.h - a)).obj)
    (x : (D.Candidate a b).obj) : (D.Batch a b).obj :=
  Window.gather D.scheme a (D.scheme.h - a) b (D.position a ha) (r.1, labels, fun _ => false, x)

variable [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G)
  {Δ C k : ℕ} {cost : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ C k cost (G.regroup a ha).load)

theorem nav_eq (v : G.V) (t : B D.scheme.d) :
    p.post.host (p.post.nav v t) = D.nav r (p.post.host v) t := by
  have h : ∃ w, p.post.host w = (r.1 (p.post.host v)).1 t := p.closed v t
  rw [Scheme.Posting.nav, dite_eq_left h]
  exact h.choose_spec

variable (labels : (Window.Tags D.scheme a (D.scheme.h - a)).obj) (z : (D.Candidate a b).obj)
  (hl : ∀ v i j, labels (p.post.host v) (cellIndex a i) (cellIndex (D.scheme.h - a) j) = intervalCode (D.scheme.h - a) (g.here (v, i) j).2)

include hl in
theorem records (c : B ((D.scheme.h - a) + 1)) (v : G.V) (i : Cell a) :
    (D.recolor a b ((D.scout a ha b r labels z (p.post.host v)).2 (cellIndex a i)) c).2.2 =
      p.post.records a ha g (colorIndex (D.scheme.h - a) c) (v, i) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    obtain ⟨j, rfl⟩ := (cellIndex (D.scheme.h - a)).surjective j
    let w := (splitCell a ha).symm (i, j)
    simp only [recolor, scout, Window.gather, Scheme.Posting.records, position, Equiv.symm_apply_apply]
    exact Prod.ext (hl v i j) (by rw [Scheme.Posting.localStub, p.block])
  · funext j t
    obtain ⟨j, rfl⟩ := (cellIndex (D.scheme.h - a)).surjective j
    simp only [recolor, scout, Window.gather, Scheme.Posting.records, Equiv.symm_apply_apply]
    change labels (D.nav r (p.post.host v) t) _ _ = _
    rw [← D.nav_eq p]
    exact hl _ _ _

include hl in
theorem winner_eq : colorIndex (D.scheme.h - a) (D.winner a b r (D.scout a ha b r labels z)) =
    p.post.color a ha g (Group.embed p.post.host a) := by
  let X := D.scout a ha b r labels z
  let f := Group.embed p.post.host a
  have he : (fun c i => D.vote a b (D.sample a b r X i) c) = ballots f (p.post.colorScore a ha g) := by
    funext c i
    by_cases h : i ∈ Set.range f
    · obtain ⟨⟨v, j⟩, rfl⟩ := h
      simp only [ballots, f.injective.extend_apply, sample, f, Group.row_embed, vote,
        (p.live _).mpr ⟨v, rfl⟩, ↓reduceIte]
      apply Fin.ext
      simp only [score, Scheme.Posting.colorScore]
      erw [D.records a ha b p g labels z hl c v j]
    · have hz : D.live r (Match.rowIndex D.scheme.m a i).1 ≠ true := by
        intro h'
        obtain ⟨v, hv⟩ := (p.live _).mp h'
        let j := (cellIndex a).symm (Match.rowIndex D.scheme.m a i).2
        refine h ⟨(v, j), (Match.rowIndex _ _).injective ?_⟩
        simp only [f, Group.row_embed, hv, j, Equiv.apply_symm_apply]
      simp only [ballots, Function.extend_apply' _ _ _ h, sample, vote]
      erw [ite_eq_right hz]
  exact congrArg (fun x => colorIndex (D.scheme.h - a) (elect ⊤ x)) he

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Recovering both projected graph masks on the child address list -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (Δ C : ℕ)

local notation "m" => D.size a
local notation "d" => D.degree a Δ C
local notation "q" => Child.nextWidth (D.scheme.h - a) Δ D.scheme.d

private abbrev Lists := Format.pair (.pair (D.Status a) (D.Status a)) (.vec m (.vec d .bit))

private def collate (x : (D.Lists a Δ C).obj) : (D.ChildHeader a Δ C).obj :=
  fun i => ((x.1.1 i, x.1.2 i), fun j => (true, x.2 i j))

private theorem collate_net : Circuit F (D.Lists a Δ C) (D.ChildHeader a Δ C)
    (D.collate a Δ C) ((D.Lists a Δ C).width + 34 * (D.ChildHeader a Δ C).width) := by
  have h : Install.Depends ((D.ChildHeader a Δ C).code ∘ D.collate a Δ C ∘ (D.Lists a Δ C).code.symm) 1 := by
    rintro ⟨i, (⟨⟩ | ⟨⟩) | ⟨j, ⟨⟩ | ⟨⟩⟩⟩
    · exact ⟨{.inl (.inl (i, ()))}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
    · exact ⟨{.inl (.inr (i, ()))}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨{.inr (i, j, ())}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
  exact h.bnet F

def headerCost :=
  5 * D.format.width + (5 * D.format.width + D.statusCost a + (D.format.width + 2 * (D.Status a).width)) +
    (5 * D.format.width + D.navCost a d + D.navCost a q + 2 ^ m * (100 + (m + 2 ^ d + 2 ^ q)) ^ 16) +
    ((D.Lists a Δ C).width + 34 * (D.ChildHeader a Δ C).width)

theorem header_net : Circuit F D.format (D.ChildHeader a Δ C)
    (D.childHeader a ha Δ C) (D.headerCost a Δ C) := by
  have hf : Circuit F D.format (D.Status a) (D.childFrozen a) (D.format.width + 2 * (D.Status a).width) :=
    Circuit.project (fun i => .inr ((Match.rowIndex _ _ i.1).1, .inl (.inr i.2))) (fun _ _ => rfl)

  obtain ⟨k, hk, h⟩ := Child.cheap_coreFlags F (t := m + 2 ^ d + 2 ^ q)
    ((Nat.le_add_right m (2 ^ d)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left (2 ^ d) m).trans (Nat.le_add_right _ _)) (Nat.le_add_left (2 ^ q) _)
  have flags := hk.mono (show k ≤ 2 ^ m * (100 + (m + 2 ^ d + 2 ^ q)) ^ 16 from le_trans (Nat.le_add_left _ _) h)
  have nav : Circuit F D.format (Neighborhood.Rows m d) (D.childNav a ha Δ C) (D.navCost a d) :=
    D.nav_net a ha false (D.bound Δ C)
  have core : Circuit F D.format (Neighborhood.Rows m q) (D.childCore a ha Δ) (D.navCost a q) :=
    D.nav_net a ha true Δ
  have lists := nav.pair core
  have all := (((D.status_net a).pair hf).pair (lists.comp flags)).comp (D.collate_net a Δ C)
  unfold headerCost
  exact all

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-!
# Cost of the common color decision

Only a local group is inspected by a lookup. The large array
of ballots is then reduced by a trivalent integer summation tree.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ)
  {u : ℕ} {L : Set (Table F)}
local notation "j" => (D.scheme.m + a)
local notation "n" => (D.scheme.h - a)
local notation "c" => (n + 1)
local notation "w" => (n + D.scheme.e + 1)

abbrev Poll := D.format.pair (D.Batch a b)
abbrev PollRow := Format.pair .bit (D.Source a b)
abbrev Polls := Format.vec j (D.PollRow a b)
abbrev Votes := Format.vec j (D.Vote a)

def voteTable := weightTable (A := D.PollRow a b) (D := D.Vote a) (D.vote a b) (fun _ => (1 : F))

def pollCost := 4 * ((D.Poll a b).width + 2 * (D.Polls a b).width) +
  2 ^ j * (1 + (D.PollRow a b).width + (D.Vote a).width) +
  4 * (3 * (D.Votes a).width + 2 ^ c * (2 ^ j * (100 + w) ^ 5 + (100 + (c + (w + j))) ^ 42))

theorem sampling :
    Circuit F (D.Poll a b) (D.Polls a b) (fun x => D.sample a b x.1 x.2)
      ((D.Poll a b).width + 2 * (D.Polls a b).width) := by
  let pins : (D.Polls a b).pins → (D.Poll a b).pins
    | (i, .inl t) => .inl (.inr ((Match.rowIndex D.scheme.m a i).1, .inl (.inl t)))
    | (i, .inr t) => .inr ((Match.rowIndex D.scheme.m a i).1, .inr ((Match.rowIndex D.scheme.m a i).2, t))
  exact Circuit.project pins (by rintro _ ⟨i, t|t⟩ <;> rfl)

private theorem tally :
    Circuit F (D.Votes a) (.addr c) (fun x => elect ⊤ fun y t => x t y)
      (3 * (D.Votes a).width + 2 ^ c * (2 ^ j * (100 + w) ^ 5 + (100 + (c + (w + j))) ^ 42)) := by
  let X := Format.vec c (.vec j (.addr w))
  have flip : Circuit F (D.Votes a) X (fun x i t => x t i) ((D.Votes a).width + 2 * X.width) :=
    Circuit.project (fun t => (t.2.1, t.1, t.2.2)) fun _ _ => rfl
  have eq : X.width = (D.Votes a).width := by
    simp only [X, Votes, Vote, Format.width_vec, mul_left_comm]
  rw [eq, show (D.Votes a).width + 2 * (D.Votes a).width = 3 * (D.Votes a).width by omega] at flip
  have hk := flip.comp (election F j c w ⊤)
  simp only [Function.comp_def] at hk
  exact hk

theorem map_winner (hu : 3 ≤ u) (hw : (D.PollRow a b).width + (D.Vote a).width ≤ u)
    (hl : D.voteTable a b ∈ L) :
    Map F u L (D.Poll a b) (.addr c) (fun x => D.winner a b x.1 x.2) (D.pollCost a b) := by
  have lk : Map F u L (D.PollRow a b) (D.Vote a) (D.vote a b)
      (1 + (D.PollRow a b).width + (D.Vote a).width) := Kernel.lookup hw hl
  have v := Map.vec _ (fun _ : B j => lk)
  exact ((Map.circuit hu (D.sampling a b)).comp v).comp (Map.circuit hu (D.tally a))

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Retaining the parent counters in each grouped window -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)

abbrev WithCount := Format.pair (D.Source a b) (.vec (D.scheme.h - a) (.addr D.count))

abbrev Counted := Fmt.groups D.scheme.m D.scheme.d a (D.WithCount a b)

def counted (x : (D.Poll a b).obj) : (D.Counted a b).obj :=
  fun i => ((x.2 i).1, fun j => ((x.2 i).2 j, fun k => D.counter x.1 i (D.position a ha j k)))

theorem counted_circuit : Circuit F (D.Poll a b) (D.Counted a b) (D.counted a ha b)
    ((D.Poll a b).width + 2 * (D.Counted a b).width) := by
  let pins : (D.Counted a b).pins → (D.Poll a b).pins
    | (i, .inl q) => .inr (i, .inl q)
    | (i, .inr (j, .inl q)) => .inr (i, .inr (j, q))
    | (i, .inr (j, .inr (k, q))) => .inl (.inr (i, .inr (.inr (D.position a ha j k, q))))
  exact Circuit.project pins (by rintro x ⟨i, q | ⟨j, q | ⟨k, q⟩⟩⟩ <;> rfl)

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-!
# Preparing the color ballot

Group labels are already determined when the selector seats are
inspected. The first collection uses a dummy color column.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)
local notation "S" => D.scheme
local notation "n" => (D.scheme.h - a)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "q" => ((d + 1) * n)
abbrev Request := D.format.pair (D.Candidate a b)
abbrev Elected := Format.vec (m + a) (Group.Labels n)

def columns (y : (D.Elected a).obj) : (Window.Tags S a n).obj :=
  fun v i => y ((Match.rowIndex m a).symm (v, i))

def setup (x : (D.Request a b).obj × (D.Elected a).obj) : (Window.Fields S a n b).obj :=
  (x.1.1.1, D.columns a x.2, fun _ => false, x.1.2)

private theorem setup_net :
    Circuit F ((D.Request a b).pair (D.Elected a)) (Window.Fields S a n b) (D.setup a b)
      (((D.Request a b).pair (D.Elected a)).width + 34 * (Window.Fields S a n b).width) := by
  let A := (D.Request a b).pair (D.Elected a)
  let B := Window.Fields S a n b
  have h : Install.Depends (B.code ∘ D.setup a b ∘ A.code.symm) 1 := by
    have pin (v : B.pins) (t : A.pins) (ht : ∀ x, B.code (D.setup a b x) v = A.code x t) :
        ∃ s : Finset A.pins, s.card ≤ 1 ∧ ∀ x y, (∀ i ∈ s, x i = y i) →
          (B.code ∘ D.setup a b ∘ A.code.symm) x v = (B.code ∘ D.setup a b ∘ A.code.symm) y v := by
      refine ⟨{t}, by simp, fun x y he => ?_⟩
      simp only [Function.comp_apply, ht, Equiv.apply_symm_apply]
      exact he t (by simp)
    rintro (i | (⟨v, i, j⟩ | (j | k)))
    · exact pin _ (.inl (.inl (.inl i))) fun _ => rfl
    · exact pin _ (.inr ((Match.rowIndex m a).symm (v, i), j)) fun _ => rfl
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact pin _ (.inl (.inr k)) fun _ => rfl
  exact h.bnet F

variable (k : ℕ) (B' : ℝ) (Δ C : ℕ)

def tags (r : D.format.obj) := D.columns a (D.intervals a ha k B' Δ C r)

def collect (z : (D.Request a b).obj) :=
  D.scout a ha b z.1 (D.tags a ha k B' Δ C z.1) z.2

def collectCost (v N v' N' p : ℕ) :=
  200 * ((D.Request a b).width + (D.groupInput a).width + (D.Elected a).width +
    (Window.Fields S a n b).width) +
  Group.patchCost m d a n D.count v N + Group.cost (m + a) q n D.count +
    Window.collectCost S a n b v' N' p

variable {v N v' N' p u : ℕ} {L : Set (Table F)} {I : Type*}

theorem computes_collect (hu : 3 ≤ u) (hn : 0 < n)
    (hg : Access F u L (m + q) v N) (hv : (Group.Parcel d a n D.count).width ≤ v)
    (hc : Access F u L (m + d) v' N') (hv' : (Window.LabelSet a n).width ≤ v')
    (hb : Group.arity q n D.count ≤ u)
    (hL : (Group.keys F q n D.count Δ C (D.relative k B') : Set _) ⊆ L)
    (out : Map F u L (.addr D.scheme.ℓ) (Window.Outgoing S) (fun i => (D.scheme.decode i).outgoing) p)
    (X : I → (D.Request a b).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1.1) :
    Computes F u L (D.Request a b) (D.Batch a b) X (D.collect a ha b k B' Δ C ∘ X)
      (fun _ => 1) (D.collectCost a b v N v' N' p) := by
  let A := D.Request a b
  have pr : Circuit F A D.format Prod.fst (A.width + 2 * D.format.width) :=
    Circuit.project Sum.inl fun _ _ => rfl
  let Y i := D.groups a ha (X i).1
  have g := Computes.of_map (L := L) (x := X) (y := Y)
    (Map.circuit hu (pr.comp (D.groups_circuit a ha))) (fun _ => rfl)
  have h := g.comp (Group.labels_net hu hn hg hv Y hx hb hL)
  have keep := Computes.of_map (L := L) (x := X) (y := X) (Map.circuit hu (Circuit.id F A)) (fun _ => rfl)
  let Z i := D.setup a b (X i, D.intervals a ha k B' Δ C (X i).1)
  have fields := (keep.pair hu h).comp
    (Computes.of_map (y := Z) (Map.circuit hu (D.setup_net a b)) (fun _ => rfl))
  have hit := fields.comp (Window.computes_gather S a n b hu hc hv' out (D.position a ha) Z hx)
  simp only [one_mul] at hit
  refine hit.mono ?_
  have hA : D.format.width ≤ A.width := by simp [A, Request]
  unfold collectCost
  rw [Format.width_pair (D.Request a b) (D.Elected a)]
  unfold A at *
  omega

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-!
# A common grouping and matching decision

Inactive hosts cast a zero ballot. The score uses only outgoing
stubs and interval labels. Branch selectors cannot affect it.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b k : ℕ)
  (cost : ℝ) (Δ C : ℕ)
local notation "n" => (D.scheme.h - a)

def chosen (r : D.format.obj) : B (n + 1) :=
  D.winner a b r (D.collect a ha b k cost Δ C (r, fun _ => 0))

omit [Field F] in
theorem choose_eq (v : (D.Request a b).obj) :
    D.chosen a ha b k cost Δ C v.1 = D.winner a b v.1 (D.collect a ha b k cost Δ C v) := by
  unfold chosen winner
  apply congrArg (elect ⊤)
  funext c i
  unfold vote sample
  split <;> rfl

def prepared (v : (D.Request a b).obj) : (D.Poll a b).obj :=
  (v.1, Window.gather D.scheme a n b (D.position a ha)
    (v.1.1, D.tags a ha k cost Δ C v.1, D.light a (D.chosen a ha b k cost Δ C v.1), v.2))

variable [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G) (σ : ℝ) (hu : 0 < u)

structure Selection where
  group : Grouping (inGroup a G.N) (inGroup a G.C) Δ C k cost (G.regroup a ha).load
  tags : ∀ v i j, D.tags a ha k cost Δ C r (p.post.host v) (cellIndex a i) (cellIndex n j) =
    intervalCode n (group.here (v, i) j).2
  matching : Scheme.Posting.Matchings a ha group
  color : matching.color = colorIndex n (D.chosen a ha b k cost Δ C r)
  control : p.post.Controls hu a ha group matching
  saving : (G.X : ℝ) / 4 - (L.Z + σ) ≤ u * (matching.count : ℝ)

theorem selection (hΔ : 0 < Δ) (hC : 0 < C) (hk : 1 ≤ k) (hn : k ≤ n) (hb : 0 < cost)
    (hG : G.Bounded Δ C cost) (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * cost * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ)
    (delayed : D.full = false → n ≤ 32 * Nat.clog 2 (2 * C)) :
    Nonempty (D.Selection a ha b k cost Δ C p σ hu) := by
  obtain ⟨g, hg⟩ := D.grouping a ha p k cost Δ C hΔ hC hk hn hb hG delayed
  have ht v i j : D.tags a ha k cost Δ C r (p.post.host v) (cellIndex a i) (cellIndex n j) =
      intervalCode n (g.here (v, i) j).2 := hg (v, i) j
  obtain ⟨t, hc, hctl, hshrink⟩ :=
    p.post.elected_matching hu a ha g (Group.embed p.post.host a) σ hb hG hbins slack
  exact ⟨⟨g, ht, t, hc.trans (D.winner_eq a ha b p g _ _ ht).symm, hctl, hshrink⟩⟩

namespace Selection
variable {a ha b k cost Δ C p σ hu}

theorem prepared_at (s : D.Selection a ha b k cost Δ C p σ hu)
    (z : (D.Candidate a b).obj) (v : G.V) (i : Cell a) :
    Window.matching D.scheme
      (((D.prepared a ha b k cost Δ C (r, z)).2 (p.post.host v)).2 (cellIndex a i)) =
        p.post.records a ha s.group s.matching.color (v, i) := by
  rw [s.color]
  exact D.records a ha b p s.group _ z s.tags _ v i

end Selection
end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Reading the elected grouping and matching at every child host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Selection
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {D : Template F} {P : Gadget F} {z a b k Δ C : ℕ} {ha : a ≤ D.scheme.h}
  {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)} {p : D.Encodes r G}
  {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

local notation "n" => (D.scheme.h - a)

abbrev choices := s.group.Choice s.matching P

def selector : Transcript.Selector s.choices (D.Candidate a b).obj :=
  p.post.branches hu a ha s.group s.matching s.control P hb

variable (i : s.choices) (v : Site (G.V × Cell a) (D.scheme.h - a))

def state : State D.scheme P a D.scheme.h z Δ C k B' where
  T := T
  x := x
  y := y
  L := L
  G := G
  r := r.1
  p := p.post
  ha := ha
  hz := Nat.pos_of_mul_pos_left hu
  g := s.group
  m := s.matching
  ctl := s.control
  i := i
  selector j := Branches.read P ((s.selector hb).write i (p.post.placeGroup a j.1, j.2))
  selected t := p.post.read_branch hu a ha s.group s.matching s.control P hb i t
  v := v

def fields : (Window.Fields D.scheme a n b).obj :=
  (r.1, D.tags a ha k B' Δ C r, D.light a (D.chosen a ha b k B' Δ C r), (s.selector hb).write i)

theorem supplied : (s.state hb i v).Supplied (D.position a ha) (s.fields hb i) where
  old := rfl
  closed := p.closed
  index t j := by
    change D.position a ha (cellIndex a t) j = p.post.block _
    rw [position, Equiv.symm_apply_apply, p.block]
  label v c j := by
    obtain ⟨j, rfl⟩ := (cellIndex n).surjective j
    rw [Equiv.symm_apply_apply]
    exact s.tags v c j
  color j := by
    change decide (thick (colorIndex _ (D.chosen a ha b k B' Δ C r)) ((cellIndex _).symm j)) =
      decide (thick s.matching.color _)
    rw [s.color]
  choice _ _ := rfl

abbrev parents := D.counted a ha b (D.prepared a ha b k B' Δ C (r, (s.selector hb).write i))

def board {d : ℕ} (child : (Neighborhood.Rows (D.scheme.m + (n + 1)) d).obj)
    (live : B (D.scheme.m + (n + 1)) → Bool) (self : ∀ j, child j 0 = j) :
    (s.state hb i v).Board d (D.WithCount a b) Prod.fst where
  parent := s.parents hb i
  child := child
  live := live
  self := self
  view := by
    have H := (s.supplied hb i v).view
    exact ⟨H.nav, H.data, H.recv, H.extra⟩

end Unification.OmegaNetworks.Compression.Assembly.Template.Selection
end

/-!
# Selecting a common contraction and checking its branch encoding

At a vacant parent the seat mask is zero. The selector word itself
is retained even there, since nonzero padding must fail the guard.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ) (P : Gadget F)

local notation "n" => (D.scheme.h - a + D.scheme.e)
local notation "M" => D.scheme.m

abbrev Slots := Branches.Slot M a n

def seatIndex : B ((M + a) + n) ≃ D.Slots a :=
  (Match.rowIndex (M + a) n).trans ((Match.rowIndex M a).prodCongr (.refl _))

def mark (x : (D.PollRow a b).obj) : (Side.Input n b).obj :=
  fun i => (x.1 && (Match.rows (Window.matching D.scheme x.2)).control.1 i, x.2.2.1 i)

def marks (x : (D.Poll a b).obj) : (Branches.Marked (D.Slots a) b).obj :=
  fun t => D.mark a b (D.live x.1 t.1.1, (x.2 t.1.1).2 t.1.2) t.2

def layout (x : (D.Poll a b).obj) : Bool :=
  Side.pick (profileOf P ∘ Branches.read P) (D.marks a b x ∘ D.seatIndex a)

def valid (x : (D.Poll a b).obj) : F :=
  ∏ i, Branches.test F (Fintype.card (Branches.Tag P)) (D.marks a b x i).1 (D.marks a b x i).2

namespace Selection

variable {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T}
  {D a b P} {z k Δ C : ℕ} {ha : a ≤ D.scheme.h}
  {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)} {p : D.Encodes r G}
  {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

local notation "seats" => p.post.seats hu a ha s.group s.matching s.control

theorem mask (t : (D.Candidate a b).obj) (j : D.Slots a) :
    (D.marks a b (D.prepared a ha b k B' Δ C (r, t)) j).1 = true ↔
      j ∈ Set.range seats := by
  let y := D.prepared a ha b k B' Δ C (r, t)
  apply p.post.seats_iff hu a ha s.group s.matching s.control (fun i => (D.marks a b y i).1)
  · rintro ⟨v, i⟩ j
    have hl := (p.live _).mpr ⟨v, rfl⟩
    change (D.live r (p.post.host v) &&
      (Match.rows (Window.matching D.scheme ((y.2 (p.post.host v)).2 (cellIndex a i)))).control.1 j) = _
    rw [hl, Bool.true_and, show Window.matching _ _ = _ from prepared_at D s t v i]
  · rintro ⟨v, i⟩ hv j
    have hl : D.live r v = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨w, hw⟩ := (p.live v).mp he
      exact hv ⟨(w, (cellIndex a).symm i), Prod.ext hw ((cellIndex _).apply_symm_apply _)⟩
    change (D.live r v && _) = false
    rw [hl, Bool.false_and]

theorem valid_eq (t : (D.Candidate a b).obj) :
    D.valid a b P (D.prepared a ha b k B' Δ C (r, t)) = ((s.selector hb).read t).elim 0 (fun _ => 1) :=
  p.post.guard_branch hu a ha s.group s.matching s.control P hb _ (s.mask t) t

theorem layout_eq (i : s.choices) :
    D.layout a b P (D.prepared a ha b k B' Δ C (r, (s.selector hb).write i)) =
      s.group.layout s.matching P i := by
  let t := (s.selector hb).write i
  let j := D.seatIndex a
  let w := (seats).trans j.symm.toEmbedding
  unfold layout Grouping.layout
  apply Side.pick_eq_side _ (s.group.profile s.matching i) _ w
  · intro z
    refine (s.mask t (j z)).trans ?_
    exact ⟨fun ⟨x, he⟩ => ⟨x, j.symm_apply_eq.mpr he⟩,
      fun ⟨x, he⟩ => ⟨x, j.symm_apply_eq.mp he⟩⟩
  · intro z
    change profileOf P (Branches.read P (t (j (j.symm ((seats) z))))) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (profileOf P) (p.post.read_branch hu a ha s.group s.matching s.control P hb i z)

end Selection
end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Checking gadget seats and computing the layout on the same records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ)
local notation "n" => (D.scheme.h - a + D.scheme.e)
local notation "j" => (D.scheme.m + a)

abbrev Entries := Branches.Marked (D.Slots a) b
private abbrev Groups := Format.vec j (Side.Input n b)

def markTable := weightTable (A := D.PollRow a b) (D := Side.Input n b) (D.mark a b) (fun _ => (1 : F))

def markCost :=
  4 * ((D.Poll a b).width + 2 * (D.Polls a b).width) +
    2 ^ j * (1 + (D.PollRow a b).width + (Side.Input n b).width) +
    4 * ((D.Groups a b).width + 2 * (D.Entries a b).width)

variable {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (size : (D.PollRow a b).width + (Side.Input (D.scheme.h - a + D.scheme.e) b).width ≤ u) (allowed : D.markTable a b ∈ L)

include hu size allowed in
theorem map_marks :
    Map F u L (D.Poll a b) (D.Entries a b) (D.marks a b) (D.markCost a b) := by
  let f (x : (D.Groups a b).obj) (i : D.Slots a) := x ((Match.rowIndex _ _).symm i.1) i.2
  have post : Circuit F (D.Groups a b) (D.Entries a b) f
      ((D.Groups a b).width + 2 * (D.Entries a b).width) :=
    Circuit.project (fun t => ((Match.rowIndex _ _).symm t.1.1, t.1.2, t.2)) (fun _ _ => rfl)
  have lk : Map F u L (D.PollRow a b) (Side.Input n b) (D.mark a b)
      (1 + (D.PollRow a b).width + (Side.Input n b).width) := Kernel.lookup size allowed
  have H := ((Map.circuit hu (D.sampling a b)).comp (Map.vec _ (fun _ : B j => lk))).comp
    (Map.circuit hu post)
  convert H using 1
  · funext x i
    simp only [Function.comp_apply, marks, f, sample, Equiv.apply_symm_apply]
  · rfl

def layoutCost (t : ℕ) :=
  D.markCost a b + Fintype.card (D.Slots a) * Branches.charge b +
    4 * ((D.Entries a b).width + 2 * (Side.Input (j + n) b).width) + 4 * (2 ^ (j + n) * (100 + t) ^ 8)

include hu size allowed in
theorem layout_net (P : Gadget F) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t) :
    Action F u L (D.Poll a b) .bit (D.layout a b P) (D.valid a b P) (D.layoutCost a b t) := by
  let profile (i : B b) := profileOf P (Branches.read P i)
  have bound (i : B b) : ∑ s, profile i s < 2 ^ t := by
    unfold profile
    cases Branches.read P i with
    | none => simp [profileOf]
    | some q => exact (P.cost _ q.2.property).trans_le hp
  have perm : Circuit F (D.Entries a b) (Side.Input (j + n) b) (fun x => x ∘ D.seatIndex a)
      ((D.Entries a b).width + 2 * (Side.Input (j + n) b).width) :=
    Circuit.project (fun i => ⟨D.seatIndex a i.1, i.2⟩) (fun _ _ => rfl)
  have mask := D.map_marks a b hu size allowed
  have valid := (Branches.check (J := D.Slots a) (b := b) hu (Fintype.card (Branches.Tag P))).pre mask
  exact (valid.post (Map.circuit hu perm)).post (Side.map_pick profile F hu L _ t hw bound)

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-!
# Broadcasting the elected color
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ) {u : ℕ} {L : Set (Table F)}
local notation "n" => (D.scheme.h - a)

abbrev Colors := Format.vec n .bit
abbrev Colored := (D.Poll a b).pair (D.Colors a)

def relight (x : (D.Colored a b).obj) : (D.Poll a b).obj :=
  (x.1.1, fun i => ((x.1.2 i).1, fun j =>
    let r := (x.1.2 i).2 j
    (r.1, r.2.1, x.2, r.2.2.2)))

def lightTable := weightTable (A := .addr (n + 1)) (D := D.Colors a) (D.light a) (fun _ => (1 : F))

theorem relight_net :
    Circuit F (D.Colored a b) (D.Poll a b) (D.relight a b)
      ((D.Colored a b).width + 2 * (D.Poll a b).width) := by
  let read : (D.Poll a b).pins → (D.Colored a b).pins
    | .inr (_, .inr (_, .inr (.inr (.inl k)))) => .inr k
    | i => .inl i
  exact Circuit.project read (by rintro x (i | ⟨i, j|⟨j, k|(k|(k|k))⟩⟩) <;> rfl)

def lightCost := D.pollCost a b + 1 + (n + 1) + (D.Colors a).width +
  40 * (D.Colored a b).width

theorem computes_relight {I : Type*} (hu : 3 ≤ u)
    (hw : (D.PollRow a b).width + (D.Vote a).width ≤ u) (hl : D.voteTable a b ∈ L)
    (hd : n + 1 + (D.Colors a).width ≤ u) (hk : D.lightTable a ∈ L)
    (X : I → (D.Poll a b).obj) :
    Computes F u L (D.Poll a b) (D.Poll a b) X
      (fun i => D.relight a b (X i, D.light a (D.winner a b (X i).1 (X i).2)))
      (fun _ => 1) (D.lightCost a b) := by
  have he : Map F u L (.addr (n + 1)) (D.Colors a) (D.light a)
      (1 + (Format.addr (n + 1)).width + (D.Colors a).width) :=
    Kernel.lookup (by rwa [Format.width_addr]) hk
  have hm := (D.map_winner a b hu hw hl).comp he
  have ht := Computes.of_map (x := X) hm (fun _ => rfl)
  have hi := Computes.of_map (L := L) (x := X) (y := X)
    (Map.circuit hu (Circuit.id F (D.Poll a b))) (fun _ => rfl)
  have h := (hi.pair hu ht).comp (Computes.of_map (Map.circuit hu (D.relight_net a b)) (fun _ => rfl))
  simp only [one_mul, Function.comp_apply] at h
  refine h.mono ?_
  unfold lightCost
  rw [Format.width_addr]
  have hp : (D.Poll a b).width ≤ (D.Colored a b).width := by simp [Colored]
  omega

end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-!
# Grouping and coloring cost from a common input template
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b k : ℕ)
  (cost : ℝ) (Δ C : ℕ)
local notation "S" => D.scheme
local notation "n" => (D.scheme.h - a)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "q" => ((d + 1) * n)
local notation "X₀" => D.Request a b

def stubTable := weightTable (A := .addr D.scheme.ℓ) (D := Window.Outgoing S)
  (fun i => (D.scheme.decode i).outgoing) (fun _ => (1 : F))

def tableWidth := D.scheme.ℓ + (Window.Outgoing S).width

def keys : Finset (Table F) :=
  insert D.stubTable (insert (D.lightTable a) (insert (D.voteTable a b)
    (Group.keys F q n D.count Δ C (D.relative k cost))))

theorem card_keys : (D.keys a b k cost Δ C).card ≤ 5 := by
  unfold keys
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right (Group.card_keys F) _

def arity := D.tableWidth + Group.arity q n D.count + (n + 1 + (D.Colors a).width) +
  ((D.PollRow a b).width + (D.Vote a).width)

def prepareCost (v N v' N' : ℕ) :=
  40 * (X₀).width + D.collectCost a b v N v' N' (1 + D.tableWidth) + D.lightCost a b

variable {v N v' N' u : ℕ} {L : Set (Table F)} {I : Type*}

theorem prepare_net (hu : 3 ≤ u) (hn : 0 < n)
    (hg : Access F u L (m + q) v N) (hv : (Group.Parcel d a n D.count).width ≤ v)
    (hc : Access F u L (m + d) v' N') (hv' : (Window.LabelSet a n).width ≤ v')
    (hb : D.arity a b ≤ u) (hL : (D.keys a b k cost Δ C : Set _) ⊆ L)
    (X : I → (X₀).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1.1) :
    Computes F u L X₀ (D.Poll a b) X (D.prepared a ha b k cost Δ C ∘ X)
      (fun _ => 1) (D.prepareCost a b v N v' N') := by
  unfold arity at hb
  simp only [keys, Finset.coe_insert, Set.insert_subset_iff] at hL
  have out : Map F u L (.addr D.scheme.ℓ) (Window.Outgoing S)
      (fun i => (D.scheme.decode i).outgoing) (1 + D.tableWidth) := by
    have he : (Format.addr D.scheme.ℓ).width + (Window.Outgoing S).width = D.tableWidth := by
      simp [tableWidth]
    rw [← he, ← add_assoc]
    exact Kernel.lookup (by rw [he]; omega) hL.1
  have h := D.computes_collect a ha b k cost Δ C hu hn hg hv hc hv' (by omega) hL.2.2.2 out X hx
  have pr : Circuit F X₀ D.format Prod.fst ((X₀).width + 2 * D.format.width) :=
    Circuit.project Sum.inl fun _ _ => rfl
  have keep := Computes.of_map (L := L) (x := X) (Map.circuit hu pr) (fun _ => rfl)
  let Y i := ((X i).1, D.collect a ha b k cost Δ C (X i))
  have step := D.computes_relight a b hu (by omega) hL.2.2.1 (by omega) hL.2.1 Y
  have val : (fun i => D.relight a b (Y i, D.light a (D.winner a b (Y i).1 (Y i).2))) =
      D.prepared a ha b k cost Δ C ∘ X := by
    funext i
    simp only [Function.comp_apply, prepared, D.choose_eq a ha b k cost Δ C (X i)]
    rfl
  rw [val] at step
  have all := (keep.pair hu h).comp step
  simp only [mul_one] at all
  refine all.mono ?_
  unfold prepareCost
  have he : D.format.width ≤ (X₀).width := by simp [Request]
  omega

end Unification.OmegaNetworks.Compression.Assembly.Template
end
