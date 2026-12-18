-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardContract
import Unification.OmegaNetworks.HardIssue

/-! # Fetching ordered labels after changing the host and block sets -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment.Receive
open Coloring

abbrev Input (m d n l m' d' a p t : ℕ) (A : Format) :=
  Format.pair (Fmt.rows m d n (.addr l))
    (Fmt.bank m' d' (.vec a (A.pair (.vec t (.pair (.addr p) (.addr n))))))

abbrev Output (m d _n l m' d' a p t : ℕ) (A : Format) :=
  Fmt.bank m' d' (.pair (.vec p (.addr m))
    (.pair (.vec p (.vec d (.addr m))) (.vec a (A.pair (.vec t (.addr l))))))

def cost (m d n l m' d' a p t : ℕ) (A : Format) (v c : ℕ) :=
  gatherCost m d v c + 500 * ((Input m d n l m' d' a p t A).width +
    (Output m d n l m' d' a p t A).width + 2 ^ (m + d) * (2 ^ d * m + 2 ^ n * l) +
    2 ^ m' * (2 ^ p * (2 ^ n * l) + 2 ^ n * (100 + n + 2 ^ p + 2 ^ t + l) ^ 100))

variable {m d n l m' d' a p t : ℕ} {A : Format}
variable (parent : B m' → B m) (step : B p → Option (B d))

local notation "X" => Input m d n l m' d' a p t A
local notation "Y" => Output m d n l m' d' a p t A

def nav (x : (X).obj) (i : B m') (j : B p) : B m :=
  (step j).elim (parent i) (x.1 (parent i)).1

def receive (x : (X).obj) : (Y).obj := fun i =>
  ((x.2 i).1, nav parent step x i, fun j => (x.1 (nav parent step x i j)).1,
   fun k => (((x.2 i).2 k).1, fun b =>
     let e := ((x.2 i).2 k).2 b
     (x.1 (nav parent step x i e.1)).2 e.2))

local notation "R" => Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))
local notation "G" => Format.vec m (Format.vec d R)
local notation "Side" => Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m))
  (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A)))
local notation "Ask" => Format.vec m' (Format.pair (Format.vec p (Format.vec n (Format.addr l)))
  (Format.vec a (Format.vec t (Format.pair (Format.addr p) (Format.addr n)))))
local notation "Got" => Format.vec m' (Format.vec a (Format.vec t (Format.addr l)))

private def prep (x : (X).obj) : ((X).pair (Fmt.bank m d R)).obj :=
  (x, fun i => ((x.1 i).1, x.1 i))

private def remote (x : ((X).pair G).obj) (i : B m') (j : B p) : (R).obj :=
  (step j).elim (x.1.1 (parent i)) (x.2 (parent i))

private def spread (x : ((X).pair G).obj) : ((Side).pair Ask).obj :=
  (fun i => ((x.1.2 i).1, nav parent step x.1 i, fun j => (remote parent step x i j).1,
     fun k => ((x.1.2 i).2 k).1),
   fun i => (fun j => (remote parent step x i j).2, fun k => ((x.1.2 i).2 k).2))

private def join (x : ((Side).pair Got).obj) : (Y).obj := fun i =>
  ((x.1 i).1, (x.1 i).2.1, (x.1 i).2.2.1, fun k => ((x.1 i).2.2.2 k, x.2 i k))

variable {F : Type} [Field F]

private theorem prep_net : Circuit F X ((X).pair (Fmt.bank m d R)) prep
    ((X).width + 2 * ((X).pair (Fmt.bank m d R)).width) := by
  let tap : ((X).pair (Fmt.bank m d R)).pins → (X).pins
    | .inl z => z
    | .inr (i, .inl z) => .inl (i, .inl z)
    | .inr (i, .inr z) => .inl (i, z)
  exact Circuit.project tap (by rintro x (z|⟨i, z|z⟩) <;> rfl)

private theorem spread_net : Circuit F ((X).pair G) ((Side).pair Ask) (spread parent step)
    (((X).pair G).width + 34 * ((Side).pair Ask).width) := by
  have tap (i : B m') (j : B p) (z : (R).pins) :
      ∃ w, ∀ x, (R).code (remote parent step x i j) z = ((X).pair G).code x w := by
    cases h : step j with
    | none => exact ⟨.inl (.inl (parent i, z)), fun _ => by rw [remote, h]; rfl⟩
    | some k => exact ⟨.inr (parent i, k, z), fun _ => by rw [remote, h]; rfl⟩
  apply Window.Tile.project_const
  rintro (⟨i, z|⟨j, z⟩|⟨j, z⟩|⟨k, z⟩⟩|⟨i, ⟨j, z⟩|⟨k, z⟩⟩)
  · exact .inl ⟨.inl (.inr (i, .inl z)), fun _ => rfl⟩
  · change (∃ w, ∀ x, (Format.addr m).code (nav parent step x.1 i j) z = ((X).pair G).code x w) ∨
      ∃ b, ∀ x : ((X).pair G).obj, (Format.addr m).code (nav parent step x.1 i j) z = b
    cases h : step j with
    | none => exact .inr ⟨(Format.addr m).code (parent i) z, fun _ => by rw [nav, h]; rfl⟩
    | some k => exact .inl ⟨.inl (.inl (parent i, .inl (k, z))), fun _ => by rw [nav, h]; rfl⟩
  · exact .inl (tap i j (.inl z))
  · exact .inl ⟨.inl (.inr (i, .inr (k, .inl z))), fun _ => rfl⟩
  · exact .inl (tap i j (.inr z))
  · exact .inl ⟨.inl (.inr (i, .inr (k, .inr z))), fun _ => rfl⟩

private theorem join_net : Circuit F ((Side).pair Got) Y join
    (((Side).pair Got).width + 2 * (Y).width) := by
  let tap : (Y).pins → ((Side).pair Got).pins
    | (i, .inl z) => .inl (i, .inl z)
    | (i, .inr (.inl z)) => .inl (i, .inr (.inl z))
    | (i, .inr (.inr (.inl z))) => .inl (i, .inr (.inr (.inl z)))
    | (i, .inr (.inr (.inr (k, .inl z)))) => .inl (i, .inr (.inr (.inr (k, z))))
    | (i, .inr (.inr (.inr (k, .inr z)))) => .inr (i, k, z)
  exact Circuit.project tap (by rintro x ⟨i, z|z|z|⟨k, z|z⟩⟩ <;> rfl)


variable {u v c : ℕ} {L : Set (Table F)} {I : Type*}

/-- Only the old graph needs to be reciprocal. Each old host sends its neighbor
list and block labels together. The fixed parent and step maps then place the
required lists at the new hosts before any block requests are resolved. -/
theorem run (hu : 3 ≤ u) (ha : a ≤ n) (ht : Access F u L (m + d) v c)
    (hv : 2 ^ d * m + 2 ^ n * l ≤ v) (x : I → (X).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec n (.addr l)) (x i).1) :
    Computes F u L X Y x (fun i => receive parent step (x i)) (fun _ => 1)
      (cost m d n l m' d' a p t A v c) := by
  have start := Computes.of_map (L := L) (x := x) (Map.circuit hu (prep_net (F := F))) (fun _ => rfl)
  have keep := Computes.of_map (L := L) (x := x) (Map.circuit hu (Circuit.id F X)) (fun _ => rfl)
  have move := gather_neighbors R hu ht (by simpa using hv)
    (fun i => (prep (x i)).2) hx
  let y (i : I) : ((X).pair G).obj := (x i, Fmt.gather R (prep (x i)).2)
  have pick (i : I) (j : B m') (k : B p) :
      remote parent step (y i) j k = (x i).1 (nav parent step (x i) j k) := by
    unfold remote nav
    cases step k <;> rfl
  have read := Circuit.map (fun _ : B m' => _) (fun _ => local_read F n a p t l ha)
  have endNet := ((spread_net (F := F) (d' := d') (A := A) parent step).comp
    ((Circuit.id F Side).par read)).comp (join_net (n := n))
  have stop := Computes.of_map (L := L) (x := y) (y := fun i => receive parent step (x i))
    (Map.circuit hu endNet) (by
      intro i
      simp only [Function.comp_apply, Prod.map, id_eq, spread, pick]
      rfl)
  have done := (start.comp (keep.par move)).comp stop
  simp only [mul_one] at done
  refine done.mono ?_
  have hb : (Fmt.bank m d R).width ≤ 2 * (X).width := by
    simp only [Input, Fmt.bank, Fmt.rows, Format.width_pair, Format.width_vec, mul_add]
    omega
  have hg : (G).width = 2 ^ (m + d) * (2 ^ d * m + 2 ^ n * l) := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr, pow_add, mul_assoc]
  have hs : (Side).width + (Got).width = (Y).width := by
    simp only [Output, Fmt.bank, Format.width_pair, Format.width_vec, mul_add]
    omega
  have hq : (Ask).width ≤ 2 ^ m' * (2 ^ p * (2 ^ n * l)) + (X).width := by
    simp only [Input, Fmt.bank, Format.width_pair, Format.width_vec, Format.width_addr, mul_add]
    omega
  unfold cost
  rw [Format.width_pair X (Fmt.bank m d R), Format.width_pair X G, Format.width_pair Side Ask,
    Format.width_pair Side Got, mul_add (2 ^ m')]
  omega

end Unification.OmegaNetworks.Assembly.Attachment.Receive
end

/-! # Wiring the requests for old attachment labels -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev Requests := A.format.pair
  (Y.format.pair (.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))))

abbrev Inputs := Receive.Input D.scheme.m D.scheme.d D.scheme.h A.ℓ
  Y.scheme.m Y.scheme.d Y.scheme.h p (depth Y k) (A.ticket Y k p)

variable {A Y k p}

private theorem question_pin (self : B p) (b : (ask (D := D) Y k p).pins) :
    (∃ w, ∀ x, (ask (D := D) Y k p).code (A.question self x) b =
      (A.ticket Y k p).code x w) ∨
    ∃ c, ∀ x : (A.ticket Y k p).obj, (ask (D := D) Y k p).code (A.question self x) b = c := by
  let H := Format.pair (.addr p) (.addr D.scheme.h)
  obtain ⟨i, z⟩ := b
  change (∃ w, ∀ x, H.code (A.question self x i) z = (A.ticket Y k p).code x w) ∨
    ∃ c, ∀ x : (A.ticket Y k p).obj, H.code (A.question self x i) z = c
  by_cases hi : ∃ j, request Y k j = i
  · obtain ⟨l|l, rfl⟩ := hi
    · simp only [question, (request Y k).injective.extend_apply, Sum.elim_inl]
      rcases z with z|z
      · exact .inl ⟨.inr (.inr (.inl (l, .inr (.inl z)))), fun _ => rfl⟩
      · exact .inl ⟨.inr (.inr (.inl (l, .inr (.inr (.inl z))))), fun _ => rfl⟩
    · simp only [question, (request Y k).injective.extend_apply, Sum.elim_inr]
      rcases z with z|z
      · exact .inr ⟨(Format.addr p).code self z, fun _ => rfl⟩
      · exact .inl ⟨.inr (.inr (.inr (l, .inr (.inl z)))), fun _ => rfl⟩
  · exact .inr ⟨H.code (self, 0) z, fun _ => by rw [question, Function.extend_apply' _ _ _ hi]⟩

namespace Query
variable (q : Query A Y k p) (self : B p)

def requests : (A.Requests Y k p).obj := (q.old, q.fresh, fun i j => (q.ticketAt i j).2)

def inputs : (A.Inputs Y k p).obj :=
  (A.rows q.old, fun i => (Y.nav q.fresh i, fun j => (q.ticketAt i j, A.question self (q.ticketAt i j))))

theorem inputs_net [Field F] {u : ℕ} {L : Set (Table F)} {I : Type*}
    (hu : 3 ≤ u) (q : I → Query A Y k p) (self : B p) :
    Computes F u L (A.Requests Y k p) (A.Inputs Y k p)
      (fun i => (q i).requests) (fun i => (q i).inputs self) (fun _ => 1)
      (4 * ((A.Requests Y k p).width + 34 * (A.Inputs Y k p).width)) := by
  let X := A.Requests Y k p
  let Z := A.Inputs Y k p
  let T := A.ticket Y k p
  let pull (i : B Y.scheme.m) (j : B Y.scheme.h) (x : X.obj) : T.obj :=
    ((x.2.1.1 i).2 j, x.2.2 i j)
  let f (x : X.obj) : Z.obj :=
    (A.rows x.1, fun i => (Y.nav x.2.1 i, fun j => (pull i j x, A.question self (pull i j x))))
  have ht (i : B Y.scheme.m) (j : B Y.scheme.h) (z : T.pins) :
      ∃ w, ∀ x, T.code (pull i j x) z = X.code x w := by
    rcases z with z|z
    · exact ⟨.inr (.inl (.inl (i, .inr (j, z)))), fun _ => rfl⟩
    · exact ⟨.inr (.inr (i, j, z)), fun _ => rfl⟩
  have net : Circuit F X Z f (X.width + 34 * Z.width) := by
    apply Window.Tile.project_const
    rintro (⟨i, z|z⟩ | ⟨i, z|⟨j, z|z⟩⟩)
    · exact .inl ⟨.inl (.inl (.inl (i, .inl z))), fun _ => rfl⟩
    · exact .inl ⟨.inl (.inr (i, z)), fun _ => rfl⟩
    · exact .inl ⟨.inr (.inl (.inl (i, .inl z))), fun _ => rfl⟩
    · exact .inl (ht i j z)
    · rcases question_pin (A := A) (Y := Y) (k := k) self z with ⟨w, hw⟩ | ⟨b, hb⟩
      · obtain ⟨l, hl⟩ := ht i j w
        exact .inl ⟨l, fun x => (hw (pull i j x)).trans (hl x)⟩
      · exact .inr ⟨b, fun x => hb (pull i j x)⟩
  exact Computes.of_map (Map.circuit hu net) (fun _ => rfl)

end Query
end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Computing the inspection records for a family of attachment queries -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

def reviewCost (v c v' c' : ℕ) :=
  4 * ((A.Requests Y k p).width + 34 * (A.Inputs Y k p).width) +
  Receive.cost D.scheme.m D.scheme.d D.scheme.h A.ℓ Y.scheme.m Y.scheme.d Y.scheme.h p
    (depth Y k) (A.ticket Y k p) v c +
  Inspect.cost D.scheme.m D.scheme.d Y.scheme.m Y.scheme.d p Y.scheme.h (A.bundle Y k p) v' c'

variable {A Y k p} [Field F] {u v c v' c' : ℕ} {L : Set (Table F)} {I : Type*}

/-- The two exchanges use the old and new host graphs respectively.
The parent map and the choice of steps are fixed across the family. -/
theorem Query.review_net (hu : 3 ≤ u) (ha : Y.scheme.h ≤ D.scheme.h)
    (ht : Access F u L (D.scheme.m + D.scheme.d) v c)
    (hv : 2 ^ D.scheme.d * D.scheme.m + 2 ^ D.scheme.h * A.ℓ ≤ v)
    (ht' : Access F u L (Y.scheme.m + Y.scheme.d) v' c')
    (hv' : (Inspect.Packet D.scheme.m D.scheme.d p Y.scheme.h (A.bundle Y k p)).width ≤ v')
    (parent : B Y.scheme.m → B D.scheme.m) (step : B p → Option (B D.scheme.d))
    (Q : I → Query A Y k p) (self : B p)
    (nav : ∀ i j l, (Q i).M.nav j l = (step l).elim (parent j) (D.nav (Q i).old.1 (parent j)))
    (oldRecip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (Q i).old.1.1)
    (newRecip : ∀ i, Fmt.Reciprocal (.vec Y.scheme.h (.addr Y.scheme.ℓ)) (Q i).fresh.1) :
    Computes F u L (A.Requests Y k p) (.vec Y.scheme.m (.vec Y.scheme.h (A.Review Y k p)))
      (fun i => (Q i).requests) (fun i => (Q i).review self) (fun _ => 1)
      (A.reviewCost Y k p v c v' c') := by
  let X i := (Q i).inputs self
  let Z i := Receive.receive parent step (X i)
  have pre := Query.inputs_net (L := L) hu Q self
  have fetch := Receive.run parent step hu ha ht hv X oldRecip
  have post := Inspect.run hu ht' hv' Z newRecip
  have he (i : I) : Inspect.view (Z i) = (Q i).review self := by
    have hn : (Q i).M.nav = Receive.nav parent step (X i) :=
      funext fun j => funext fun l => nav i j l
    funext j l
    unfold Query.review Query.received
    rw [hn]
    rfl
  have done := (pre.comp fetch).comp post
  simp only [he, mul_one] at done
  exact done

end Unification.OmegaNetworks.Assembly.Attachment
end

/-!
# Rebuilding the attached network with one short dictionary

The same dictionary reads the two local records and the shared
address mask at each occurrence. Its arity does not include the
width of a global host name.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

def rebuildWidth := (A.Review Y k p).width + (A.transport Y k).ℓ

def rebuildLabel (self : B p) (x : (A.Review Y k p).obj) : B (A.transport Y k).ℓ :=
  (A.record Y k).serial (rebuild self x)

def rebuildGate (self : B p) :=
  weightTable (A := A.Review Y k p) (D := .addr (A.transport Y k).ℓ)
    (A.rebuildLabel Y k p self) (fun _ => (1 : F))

def rebuildCost (v c v' c' : ℕ) :=
  24 * (A.Requests Y k p).width + 8 * Y.format.width + A.reviewCost Y k p v c v' c' +
    2 ^ Y.scheme.m * (2 ^ Y.scheme.h * (1 + A.rebuildWidth Y k p))

theorem rebuild_arity (self : B p) : wd (A.rebuildGate Y k p self).1 + wd (A.rebuildGate Y k p self).2.1 =
    A.rebuildWidth Y k p := by
  simp only [rebuildGate, weightTable, lookup, wd_word, rebuildWidth]
  rw [Format.width_addr]

variable {A Y k p}

abbrev Query.result (q : Query A Y k p) := q.R.write q.old q.fresh q.active (q.R.links q.old q.fresh q.M)

theorem Query.rebuild_net {u v c v' c' : ℕ} {L : Set (Table F)} {I : Type*}
    (hu : 3 ≤ u) (ha : Y.scheme.h ≤ D.scheme.h)
    (ht : Access F u L (D.scheme.m + D.scheme.d) v c)
    (hv : 2 ^ D.scheme.d * D.scheme.m + 2 ^ D.scheme.h * A.ℓ ≤ v)
    (ht' : Access F u L (Y.scheme.m + Y.scheme.d) v' c')
    (hv' : (Inspect.Packet D.scheme.m D.scheme.d p Y.scheme.h (A.bundle Y k p)).width ≤ v')
    (parent : B Y.scheme.m → B D.scheme.m) (step : B p → Option (B D.scheme.d))
    (Q : I → Query A Y k p) (self : B p)
    (nav : ∀ i j l, (Q i).M.nav j l = (step l).elim (parent j) (D.nav (Q i).old.1 (parent j)))
    (oldRecip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (Q i).old.1.1)
    (newRecip : ∀ i, Fmt.Reciprocal (.vec Y.scheme.h (.addr Y.scheme.ℓ)) (Q i).fresh.1)
    (back : ∀ i j, (Q i).M.nav j self = (Q i).R.parent j)
    (fit : A.rebuildWidth Y k p ≤ u) (allow : A.rebuildGate Y k p self ∈ L) :
    Computes F u L (A.Requests Y k p) (A.transport Y k).format
      (fun i => (Q i).requests) (fun i => (Q i).result) (fun _ => 1)
      (A.rebuildCost Y k p v c v' c') := by
  let X := A.Requests Y k p
  let E := A.Review Y k p
  let H := Format.addr (A.transport Y k).ℓ
  let μ := A.rebuildLabel Y k p self
  have hwidth : E.width + H.width = A.rebuildWidth Y k p := by rw [show H.width = _ from Format.width_addr _]; rfl
  have localMap : Map F u L E H μ (1 + A.rebuildWidth Y k p) := by
    rw [← hwidth, ← add_assoc]
    exact Kernel.lookup (hwidth.le.trans fit) allow
  have inspect := review_net hu ha ht hv ht' hv' parent step Q self nav oldRecip newRecip
  have decode := Map.vec (t := Y.scheme.m) _ (fun _ =>
    Map.vec (t := Y.scheme.h) _ (fun _ => localMap))
  have codes := inspect.comp (Computes.of_map decode (y := fun i => (Q i).result.2) (by
    intro i
    funext j t
    exact congrArg (A.record Y k).serial ((Q i).rebuild_eq self (back i) j t)))
  have keep : Circuit F X Y.format (fun r => r.2.1) (X.width + 2 * Y.format.width) :=
    Circuit.project (Sum.inr ∘ Sum.inl) (fun _ _ => rfl)
  have view := Computes.of_map (x := fun i => (Q i).requests) (L := L) (Map.circuit hu keep) (fun _ => rfl)
  have h := view.pair hu codes
  simp only [mul_one] at h
  exact h.mono (by unfold rebuildCost; unfold X; omega)

end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Withdrawing core scalars while preserving attachment requests -/

noncomputable section
namespace Unification.OmegaNetworks
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F]

namespace BatchDescent.Trail.Move
variable {S U : Scheme F} {k : ℕ}

abbrev sweep (M : Move S U k) : Move S U.sweep k := ⟨M.nav, M.read⟩

theorem Agrees.sweep {x y : Wire} {G H : Diagram F x y}
    {r : S.format.obj} {s : U.format.obj} {M : Move S U k}
    {p : S.Presentation r G} {q : U.Presentation s H}
    (h : M.Agrees p q) : M.sweep.Agrees p q.sweep := by
  have hb (j : slots x ⊕ slots y) : (q.sweep.boundary j).val = (q.boundary j).val := by
    cases j with
    | inl i => exact q.sweep_end (.inl (.inl i))
    | inr i => exact q.sweep_end (.inr (.inl i))
  constructor
  · intro j
    rw [hb]
    exact h.mapped j
  · intro w hw
    obtain ⟨j, hj⟩ := h.active w hw
    exact ⟨j, by rw [hb]; exact hj⟩

end BatchDescent.Trail.Move

namespace Assembly.Attachment
variable {D Y : Template F} {A : Attachment D} {k p : ℕ}

namespace Relocation

abbrev sweep (R : A.Relocation Y k) : A.Relocation Y.sweep k := ⟨R.parent, R.prev⟩

variable {T : Type} [Fintype T] {x y a b : Wire} {u v : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y}
  {r : A.format.obj} {s : Y.format.obj} {q : A.Encloses r G Z} {e : Y.Encodes s H}

theorem Moves.sweep {R : A.Relocation Y k} {slot : T → B k} (h : R.Moves q e slot) :
    R.sweep.Moves q e.sweep slot := ⟨h.positive, h.iff⟩

theorem WriteActive.sweep {live : B Y.scheme.m → B Y.scheme.h → Bool} (h : WriteActive e live) :
    WriteActive e.sweep live := h

end Relocation

abbrev Query.sweep (q : A.Query Y k p) : A.Query Y.sweep k p :=
  ⟨q.R.sweep, q.M.sweep, q.old, q.fresh, q.active⟩

def Query.sweep_weight (q : A.Query Y k p) : F := Fmt.weight Y.scheme.scalar q.fresh.1

def sweepCost (A : Attachment D) (Y : Template F) (k p : ℕ) :=
  4 * A.format.width +
    (updateCost Y.scheme.m Y.scheme.d Y.scheme.h (.addr Y.scheme.ℓ) (.addr Y.scheme.ℓ) +
      4 * (Format.vec Y.scheme.m Y.header).width +
      4 * (Format.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))).width)

theorem Query.sweep_net {u : ℕ} {L : Set (Table F)} {I : Type*}
    (q : I → A.Query Y k p) (hu : 3 ≤ u) (ha : 2 * Y.scheme.ℓ ≤ u)
    (hl : BatchDescent.Snapshot.sweepTable Y ∈ L) :
    Computes F u L (A.Requests Y k p) (A.Requests Y.sweep k p)
      (fun i => (q i).requests) (fun i => (q i).sweep.requests)
      (fun i => (q i).sweep_weight) (A.sweepCost Y k p) := by
  let B := Format.addr Y.scheme.ℓ
  let V := Format.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))
  have step := update (m := Y.scheme.m) (d := Y.scheme.d) (h := Y.scheme.h) (A := B) (D := B)
    id Y.scheme.scalar hu (by simpa [B, two_mul] using ha) hl
  have keep (X : Format) := Action.of_map (Map.circuit (L := L) hu (Circuit.id F X))
  have run := (keep A.format).par ((step.par (keep (.vec Y.scheme.m Y.header))).par (keep V))
  simp only [one_mul, mul_one] at run
  exact Computes.of_action run (fun _ => rfl) (fun _ => rfl)

end Assembly.Attachment
end Unification.OmegaNetworks
end

/-! # Applying a validated move and core sweep to an attached frame -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment.Query
open Packing Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {T : Type} [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D}
  {k m u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v}
  {Z : Border F T a b x y} (q : A.Query Y k m)
  {old : A.Encloses q.old G Z} {fresh : Y.Encodes q.fresh H} {slot : T → B k}
  (h : q.R.Moves old fresh slot) (ok : Relocation.WriteActive fresh q.active)
  (move : q.M.Agrees old.core.post.toPresentation fresh.post.toPresentation) (full : Y.full = true)

def apply : (A.transport Y.sweep k).Data a b v :=
  ⟨T, x, y, L, H.sweep, Z, q.sweep.result, h.sweep.enclose ok.sweep move.sweep full⟩

theorem fits {height : ℕ} (fit : A.scheme.Fits (A.rows q.old) (volume a b D.scheme.m) height) :
    (q.apply h ok move full).Fits height :=
  h.sweep.fits ok.sweep move.sweep full fit

theorem floor {w : ℕ} (low : ∀ j, w ≤ fresh.post.toPresentation.borderWidth j) :
    ∀ j, w ≤ (q.apply h ok move full).q.core.post.toPresentation.borderWidth j := low

theorem spare {δ : ℝ} {N : ℕ} (hd : 0 < δ) (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, H.load v i ≤ (N : ℝ) * δ) :
    A.Sparse Y.sweep k N (q.apply h ok move full).raw :=
  q.sweep.R.sparse (q.apply h ok move full).q hd charge bound

theorem exterior (j : slots a ⊕ slots b) :
    let v := ((q.apply h ok move full).q.pres.boundary j).val
    let w := (old.pres.boundary j).val
    q.sweep.R.kept q.old v.1.1 = some w.1.1 ∧ v.1.2 = A.outer Y.sweep w.1.2 ∧ v.2.val = w.2.val :=
  h.sweep.exterior_pin ok.sweep move.sweep full j

end Unification.OmegaNetworks.Assembly.Attachment.Query
end

/-! # Control and contraction share the same three cost scales -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal.Rates
open Coloring

private theorem localWidth : Short (fun i => Prepare.arity i.S i.w) := by
  have base : Short Size.T := BatchDescent.Phase.Poly.of_le Size.t_two fun _ => le_rfl
  refine ((num 64).short.mul base).mono fun i => ?_
  have h := arity_le i
  unfold arity Dictionary.arity at h
  omega

private theorem key : Short (fun i => (Prepare.key i.S).width) :=
  localWidth.mono fun _ => Nat.le_add_right ..
private theorem answer : Short (fun i => (Prepare.answer i.S i.w).width) :=
  localWidth.mono fun _ => Nat.le_add_left ..

private theorem pair {A D : Size → Format}
    (a : Work (fun i => (A i).width)) (b : Work (fun i => (D i).width)) :
    Work (fun i => ((A i).pair (D i)).width) :=
  (a.add b).mono fun _ => (Format.width_pair ..).le

private theorem grid {A : Size → Format} (h : Short (fun i => (A i).width)) :
    Work (fun i => (Format.vec i.S.m (.vec i.n (A i))).width) :=
  (Work.spans h).mono fun _ => by rw [Format.width_vec, Format.width_vec, Size.spans, mul_assoc]

private theorem bothWidths : Work (fun i => (Prepare.both i.S i.w).width) := by
  have split (A D : Format) : A.width ≤ (A.pair (A.pair D)).width ∧
      D.width ≤ (A.pair (A.pair D)).width := by simp only [Format.width_pair]; omega
  have left : Short (fun i => (SpanPlan.header i.w i.p i.n).width) :=
    answer.mono fun _ => (split _ _).1
  have right : Short (fun i => (SpanPlan.header i.w 0 i.n).width) :=
    answer.mono fun _ => (split _ _).2
  exact pair (pair names (pair (grid left) (grid left))) (pair (grid left) (grid right))

private theorem traffic : Work (fun i => linkCost i.S) := by
  have f := ((num 100).long.add (m.add links.long)).pow 24
  exact format.add ((Work.hosts f).scale (num 512))

private theorem prepare : Work (fun i => Prepare.cost i.S i.w (linkCost i.S)) := by
  have mask : Work (fun i => (Flags i.S).width) :=
    (Work.hosts neighbors.long).mono fun _ => by
      rw [Flags, Format.width_vec, Format.width_vec, Format.width_bit, mul_one]
  have src := (pair format (pair names mask)).add ((pair names (grid key)).scale (num 34))
  have q := (((format.scale (num 5)).add format).add traffic).add src
  have slot := Work.spans (((num 1).short.add key).add answer)
  refine ((q.scale (num 4)).add ((names.scale (num 4)).add slot)).mono fun i => ?_
  unfold Prepare.cost Size.spans
  rw [mul_assoc i.hosts]

theorem order : Work orderCost := by
  have stage := ((pair names (grid answer)).add (bothWidths.scale (num 2))).add (emit.add project)
  exact ((format.scale (num 20)).add (prepare.add (stage.scale (num 4)))).add header

theorem terminal : Work (fun i => 8 * i.S.format.width + orderCost i + i.price) :=
  ((format.scale (num 8)).add order).add price

end Unification.OmegaNetworks.Assembly.Terminal.Rates
end

/-! # Checking internal and exterior wires when contracting the terminal network -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {t V V' k' w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  {b : SpanPlan.Entries S.m w 0 S.spanRows}

local notation "I" => PeerLayout.S S.m V (height S t) S.m V (height S t) (2 ^ z)
local notation "O" => PeerLayout.S S.m V (height S t) S.m V' k' 1
local notation "P" => Payload.Script.decode le_rfl (SpanPlan.emit peer (send, take))
local notation "Q" => Payload.Script.decode le_rfl (Outer.script (send, b))

theorem shipment (h : Fits S r V t) (hx : S.Fits r V' k') (ok : S.Proper r) (hn : Neutral S r)
    (hw : height S t < w) (hw' : k' < w) (inner : Inner S r t peer send take)
    (hb : ∀ i j, (b i j).2.1.val = S.extent r i j) (ho : ∀ i j, (b i j).2.2 = j)
    (x : S.exposed r → Bool) :
    ∑ a, ((I).kernel F (P, a) a * (O).kernel F (Q, a) (S.store r hx x)) * localValue h a = S.eval r x := by
  apply contract h hn x
  · intro a ha
    have hh : (I).Carries P a a := by
      by_contra he
      simp only [Channels.kernel, ite_eq_right he, zero_mul, ne_eq, not_true_eq_false] at ha
    exact ((inner.carries ok h hw a).mp hh).1
  · intro v
    have hi := inner.carries_store ok h hw v
    have he := Outer.correct h hx send b hw hw' inner.lengths hb ho v x
    simp only [Channels.kernel, hi, he, Scheme.Agrees]
    by_cases hext : ∀ i : S.exposed r, v i.val = x i
    · simp [hext]
    · simp only [hext, false_and, ite_false, mul_zero]

end Unification.OmegaNetworks.Assembly.Terminal
end

/-! # Evaluating the generated command on a valid presentation -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Terminal
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {V t w V' k : ℕ}

theorem value_orders (h : Fits S r V t) (hx : S.Fits r V' k)
    (hp : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
    (hn : Neutral S r) (hw : height S t < w) (hk : k < w) (x : S.exposed r → Bool) :
    value S V t V' k (S.d + 1) w S.spanRows (orders S V t w r) (S.store r hx x) = S.eval r x := by
  have ht : t < w := (by unfold height at hw; omega)
  have he := shipment h hx hp hn hw hk (inner_plan S r hp hr ht) (outer_length S r h ht)
    (fun _ _ => rfl) x
  unfold value orders
  simp only [Header.correct h, Dictionary.weight_encode]
  exact he

end Unification.OmegaNetworks.Assembly.Terminal
end

/-!
# Frozen station addresses in a grouping

A frozen station stays in its own colony. The old within-group block
suffix and the old seat identify the station even if its colony has
many blocks. Zero remains reserved for the new core station.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Packing Coloring History
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu) (M : Book D.scheme P z hz) (e cap : ℕ) (K : Template.Meter)

local notation "n" => (D.scheme.h - a)
local notation "Y" => D.after a Δ C M e cap K

def lookupSeat (g : B a) (iv : B (n + 1)) (live : Bool) (tags : B n → B (n + 1))
    (l : B (n + A.k)) : Option (B D.scheme.h × B A.k) :=
  let p := Match.rowIndex n A.k l
  if live = true ∧ tags p.1 = iv then some (D.position a ha g p.1, p.2) else none

def grouped : A.Relocation Y (n + A.k) where
  parent := D.parent a
  prev i j := A.lookupSeat (ha := ha) j (Match.rowIndex _ _ i).2 (D.childLive a t.r i)
    (D.tags a ha k cost Δ C t.r (D.parent a i) j)

def newSlot (s : t.T → B A.k) (i : t.T) : B (n + A.k) :=
  (Match.rowIndex n A.k).symm (cellIndex _ (suffix a (t.G.park i).2), s i)

theorem slot_pos (s : t.T → B A.k) (hs : ∀ i, s i ≠ 0) (i : t.T) : A.newSlot t s i ≠ 0 := by
  intro he
  have hf : (Match.rowIndex n A.k 0).2 = 0 := by apply Fin.ext; simp [Match.rowIndex]
  have hit := congrArg (fun w => (Match.rowIndex n A.k w).2) he
  rw [newSlot, Equiv.apply_symm_apply, hf] at hit
  exact hs i hit

omit [Field F] in
private theorem position_iff (i : B a) (j : B n) (t : Cell D.scheme.h) :
    D.position a ha i j = cellIndex _ t ↔
      i = cellIndex _ (ancestor ha t) ∧ j = cellIndex _ (suffix a t) := by
  unfold Template.position
  rw [(cellIndex _).injective.eq_iff, Equiv.symm_apply_eq]
  change (_, _) = (ancestor ha t, suffix a t) ↔ _
  rw [Prod.mk.injEq, Equiv.symm_apply_eq, Equiv.symm_apply_eq]

private theorem sameHost (i : t.T) :
    let w := splitAddr t.G.V a ha (t.G.park i)
    t.s.group.route t.s.matching (t.s.group.layout t.s.matching P t.i) w.1 w.2 =
      t.s.group.here w.1 w.2 := by
  intro w
  rcases t.s.group.route_cases t.s.matching (t.s.group.layout t.s.matching P t.i) w.1 w.2 with h|⟨f, h, _⟩
  · exact h
  · have hfixed : (t.G.regroup a ha).frozen w.1 := t.G.kept i
    exact (((t.G.regroup a ha).core f.val).1 (h.symm ▸ hfixed)).elim

variable (hc : Δ ≤ C)

theorem frozen_address (i : t.T) :
    let w := t.G.park i
    let g := ancestor ha w.2
    let j := suffix a w.2
    (t.layout hc).park i = ((w.1, (t.s.group.here (w.1, g) j).2), g) := by
  intro w g j
  exact congrArg (t.G.project a ha Δ C hc).place (sameHost t i)

theorem back_iff (slot : t.T → B A.k) (i : t.T) (u : B (D.size a)) (g : B a) (l : B (n + A.k)) :
    (A.grouped t M e cap K).back (u, g, l) =
      some (t.p.post.host (t.G.park i).1, t.p.post.block (t.G.park i).2, slot i) ↔
    (u, g, l) = (Child.host t.p.post.host n ((t.layout hc).park i).1,
      cellIndex a ((t.layout hc).park i).2, A.newSlot t slot i) := by
  let w := t.G.park i
  let host := t.p.post.host w.1
  let block := cellIndex _ (ancestor ha w.2)
  let suf := cellIndex _ (suffix a w.2)
  let iv := (t.s.group.here (w.1, ancestor ha w.2) (suffix a w.2)).2
  let dest := Child.host t.p.post.host n (w.1, iv)
  let s := Match.rowIndex n A.k
  let r := Match.rowIndex D.scheme.m (n + 1)
  have he : r dest = (host, intervalCode n iv) := Child.host_parts _ _
  have ht : D.tags a ha k cost Δ C t.r host block suf = intervalCode n iv := t.s.tags _ _ _
  have hv : D.childLive a t.r dest = true := (D.child_live a t.p _).mpr ⟨_, rfl⟩
  rw [frozen_address t hc i, t.p.block]
  change Option.map (Prod.mk (r u).1)
    (if D.childLive a t.r u = true ∧ D.tags a ha k cost Δ C t.r (r u).1 g (s l).1 = (r u).2
     then some (D.position a ha g (s l).1, (s l).2) else none) =
      some (host, cellIndex _ w.2, slot i) ↔ (u, g, l) = (dest, block, s.symm (suf, slot i))
  constructor
  · intro h
    split_ifs at h with hh
    · obtain ⟨hu, hg, hslot⟩ := (by simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq] using h)
      obtain ⟨hg', hs'⟩ := (position_iff g _ _).mp hg
      have hi : (r u).2 = intervalCode n iv := by rw [← hh.2, hu, hg', hs']; exact ht
      exact Prod.ext (r.injective ((Prod.ext hu hi).trans he.symm))
        (Prod.ext hg' (s.eq_symm_apply.mpr (Prod.ext hs' hslot)))
    · cases h
  · intro eq
    simp only [Prod.mk.injEq] at eq
    rw [eq.1, eq.2.1, eq.2.2, he, Equiv.apply_symm_apply]
    simp only [ht, hv, and_self, ite_true, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    exact (position_iff _ _ _).mpr ⟨rfl, rfl⟩

variable (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hd : 0 < Δ)
    (rm : (t.state hb).Room e) (ready : t.Ready hb hc M rm cap) (valid : K.Valid (t.layout hc))
    {x y : Wire} {Z : Border F t.T x y t.x t.y} {labels : A.label.obj}
    (q : A.Encloses (t.r, labels) t.G Z)

theorem grouped_moves (h : q.core = t.p) :
    (A.grouped t M e cap K).Moves q (t.encodes hb hc M rm cap K hd ready valid) (A.newSlot t q.slot) where
  positive := A.slot_pos t q.slot q.positive
  iff := by
    rintro ⟨u, g, l⟩ i
    rw [q.frozen, h]
    exact A.back_iff t M e cap K hc q.slot i u g l

end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Issuing the frozen predecessor and the core predecessor together -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Packing Coloring History Window State.Board
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (M : Book D.scheme P z hz) (cap : ℕ) (K : Template.Meter)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)

local notation "n" => (D.scheme.h - a)
local notation "Y" => D.after a Δ C M e cap K
local notation "I" => D.Branch P a ha b k cost Δ C z σ hu

abbrev Supplement (a e : ℕ) := (D.Pointers e).pair (.vec (D.scheme.h - a + A.k) A.pointer)

def supplement (t : I) (rm : (t.state hb).Room e) :
    (Tile.output D.scheme.m a n (A.Supplement a e)).obj :=
  fun i j => ((t.move hb hc M rm cap).commands i j, (A.grouped t M e cap K).flags i j)

private theorem tag_eq (s t : I) (v : Site (s.G.V × Cell a) n) (w : Site (t.G.V × Cell a) n)
    (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) :
    D.tags a ha k cost Δ C s.r (s.p.post.host v.1.1) (cellIndex a v.1.2) =
      D.tags a ha k cost Δ C t.r (t.p.post.host w.1.1) (cellIndex a w.1.2) := by
  have hh := source_eq he (related_root.widen (by decide : 0 ≤ 2))
  exact congrArg (fun z : (D.WithCount a b).obj => fun i => (z.1.2.2.2.1 i).1) hh

theorem flags_eq (s t : I) (v : Site (s.G.V × Cell a) n) (w : Site (t.G.V × Cell a) n)
    (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) :
    (A.grouped s M e cap K).flags (Child.host s.p.post.host n (v.1.1, v.2)) (cellIndex a v.1.2) =
      (A.grouped t M e cap K).flags (Child.host t.p.post.host n (w.1.1, w.2)) (cellIndex a w.1.2) := by
  have hv := (D.child_live a s.p _).mpr ⟨(v.1.1, v.2), rfl⟩
  have hw := (D.child_live a t.p _).mpr ⟨(w.1.1, w.2), rfl⟩
  have hblock : v.1.2 = w.1.2 := (agrees he).2
  have hiv : intervalCode n v.2 = intervalCode n w.2 := (agrees he).1.key
  funext l
  simp only [Relocation.flags, grouped, Template.parent, Child.host_parts, hv, hw]
  rw [tag_eq hb s t v w he, hblock, hiv]

theorem flags_vacant (t : I) (i : B (D.size a)) (j : B a) (hi : D.childLive a t.r i = false) :
    (A.grouped t M e cap K).flags i j = fun _ => A.tag none := by
  funext l
  simp [Relocation.flags, grouped, lookupSeat, hi]

variable {J : Type*} (ts : J → D.Branch P a ha b k cost Δ C z σ hu)
    (rm : ∀ i, ((ts i).state hb).Room e)
local notation "W" => A.Supplement a e

theorem issue (ready : ∀ i, (ts i).Ready hb hc M (rm i) cap) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K W ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K W ≤ u →
      Access F u L (D.scheme.m + D.scheme.d) v N → 2 ^ a * (Walks 8 D.scheme.d (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius D.scheme.d + ((D.scheme.h - a) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Computes F u L (D.Headed a b Δ C) (D.Issued a Δ C M e cap K W)
        (fun i => (ts i).head hb)
        (fun i => ((ts i).output hb hc M (rm i) cap K, A.supplement M cap K hb hc (ts i) (rm i)))
        (fun _ => 1) (D.issueCost a b Δ C M e cap K W v N l) :=
  D.issue_net hb M cap K W hc ts rm ready (fun i => A.supplement M cap K hb hc (ts i) (rm i))
    ((fun _ _ => BatchDescent.Trail.point D.scheme none), fun _ => A.tag none)
    (fun i j v w he => Prod.ext (Template.Branch.commands_eq (ready i) (ready j) he)
      (A.flags_eq M cap K hb _ _ v w he))
    (fun i x y hi => Prod.ext ((ts i).commands_vacant hb hc M (rm i) cap x y hi)
      (A.flags_vacant M cap K (ts i) x y hi))

end Unification.OmegaNetworks.Assembly.Attachment
end

/-! # Preparing a grouped query from the issued labels and predecessors -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Attachment
open Packing Coloring History Window
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (M : Book D.scheme P z hz) (cap : ℕ) (K : Template.Meter)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)

local notation "Y" => D.after a Δ C M e cap K
local notation "I" => D.Branch P a ha b k cost Δ C z σ hu
local notation "W" => A.Supplement a e
local notation "Z" => A.Requests Y (D.scheme.h - a + A.k) (D.scheme.d + 1)

def query (t : I) (rm : (t.state hb).Room e) (labels : A.label.obj) :
    Query A Y (D.scheme.h - a + A.k) (D.scheme.d + 1) where
  R := A.grouped t M e cap K
  M := t.move hb hc M rm cap
  old := (t.r, labels)
  fresh := t.output hb hc M rm cap K
  active i _ := D.childLive a t.r i

def groupedCost (a b Δ C : ℕ) (M : Book D.scheme P z hz) (e cap : ℕ)
    (K : Template.Meter) (v N l : ℕ) :=
  4 * A.format.width + D.issueCost a b Δ C M e cap K (A.Supplement a e) v N l +
    4 * ((A.format.pair (D.Issued a Δ C M e cap K (A.Supplement a e))).width +
      2 * (A.Requests (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1)).width)

theorem grouped_net {J : Type*} (ts : J → I) (rm : ∀ i, ((ts i).state hb).Room e) (f : J → A.label.obj)
    (ready : ∀ i, (ts i).Ready hb hc M (rm i) cap) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K W ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K W ≤ u →
      Access F u L (D.scheme.m + D.scheme.d) v N → 2 ^ a * (Walks 8 D.scheme.d (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius D.scheme.d + ((D.scheme.h - a) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Computes F u L (A.format.pair (D.Headed a b Δ C)) Z
        (fun i => (((ts i).r, f i), (ts i).head hb))
        (fun i => (A.query M cap K hb hc (ts i) (rm i) (f i)).requests)
        (fun _ => 1) (A.groupedCost a b Δ C M e cap K v N l) := by
  obtain ⟨t, wt, run⟩ := A.issue M cap K hb hc ts rm ready
  refine ⟨t, wt, ?_⟩
  intro u v N l L h₃ ht hw access hv size radius degree
  have send := run h₃ ht hw access hv size radius degree
  let old (i : J) : A.format.obj := ((ts i).r, f i)
  have keep := Computes.of_map (x := old) (L := L) (Map.circuit h₃ (Circuit.id F A.format))
    (fun _ => rfl)
  let X := A.format.pair (D.Issued a Δ C M e cap K W)
  let wire (x : X.obj) : (Z).obj :=
    (x.1, x.2.1, fun i j => ((Y).live x.2.1 i, (x.2.2 i j).1 0, (x.2.2 i j).2))
  have pack : Circuit F X Z wire (X.width + 2 * (Z).width) := by
    let pin : (Z).pins → X.pins
      | .inl w => .inl w
      | .inr (.inl w) => .inr (.inl w)
      | .inr (.inr (i, _, .inl w)) => .inr (.inl (.inr (i, .inl (.inl w))))
      | .inr (.inr (i, j, .inr (.inl w))) => .inr (.inr (i, j, .inl (0, w)))
      | .inr (.inr (i, j, .inr (.inr w))) => .inr (.inr (i, j, .inr w))
    exact Circuit.project pin (by rintro x (w|w|⟨i, j, w|w|w⟩) <;> rfl)
  have h := (keep.par send).comp (Computes.of_map (Map.circuit h₃ pack)
    (y := fun i => (A.query M cap K hb hc (ts i) (rm i) (f i)).requests) (fun _ => rfl))
  simp only [one_mul] at h
  exact h

end Unification.OmegaNetworks.Assembly.Attachment
end

section
/-! # Joining stages with their own arity and table budgets -/

namespace Unification.OmegaNetworks.Assembly.Transforms

universe v
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {X Y Z : Snapshot.{v} F x y}
  {u w m n : ℕ} {L M : Finset (Table F)}

theorem comp_union (f : Transforms F u L X Y m) (g : Transforms F w M Y Z n) :
    Transforms F (max u w) (↑(L ∪ M) : Set (Table F)) X Z (m + n) := by
  classical
  exact (f.widen (Nat.le_max_left _ _) (fun t ht => Finset.mem_union_left _ ht)).comp
    (g.widen (Nat.le_max_right _ _) (fun t ht => Finset.mem_union_right _ ht))

end Unification.OmegaNetworks.Assembly.Transforms
end

/-! # Local concentration with arbitrary integral scales and bundles -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds

open Filter

/-- Apply concentration after zero-padding the actual ordered bundles.
The caller supplies a positive loopless diagram and its host, with no
condition on the divisibility of the old bundle widths. -/
theorem LocalLaw.with_padding {k : Type} [Field k] {ℓ : ℕ}
    (law : LocalLaw k (ℓ + 1)) (g : ℕ) (hg : 0 < g) :
    ∃ C : ℕ, ∀ᶠ D : ℕ in atTop,
      ∃ (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L),
        ∀ᶠ T : ℕ in atTop, ∃ r u : ℕ, 0 < r ∧ r * D ^ 2 ≤ 2 * T ∧ 0 < u ∧ T ≤ u * D ^ (2 * C + 1) ∧
          ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
            A * (1 + 2 * T) ^ A ≤ Fintype.card K →
            ∀ (x y : Wire) (h R : ℕ) (W : ℝ) (P : Input K x y h D T R g W),
              LocalExpansion P u (202 * (2 * C)) (Nat.clog 2 D) ℓ (2 * A) := by
  obtain ⟨C, hC⟩ := law.arbitrary g hg
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (400 * (g + 1))] with D hD scope
  obtain ⟨A, L, _, _, _, hT⟩ := hD
  refine ⟨A, L, inferInstance, inferInstance, inferInstance, ?_⟩
  have twice : Tendsto (fun T : ℕ => 2 * T) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with T ht
    omega
  filter_upwards [twice.eventually hT] with T h
  obtain ⟨r, u, hr, hr', hu, hlo, run⟩ := h
  refine ⟨r, u, hr, hr', hu, (show T ≤ 2 * T by omega).trans hlo, ?_⟩
  intro K _ _ _ field x y h R W P
  exact LocalExpansion.of_packetize P hr scope hr'
    (run K inferInstance inferInstance inferInstance field x y h (101 * W)
      (P.packetize r hr scope hr'))

end Unification.OmegaNetworks.Rounds
end

/-! # Fitting the charged stations into the terminal evaluator -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Layer
open Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {D T V t : ℕ} {L θ : ℝ}
  (i : Q.State)

local notation "S" => Q.template.scheme
local notation "r" => Prod.fst (Q.data i)
local notation "G" => Q.graph i
local notation "pr" => Template.Presents.pres (Q.presents i)

private theorem local_size (v : (G).V) :
    Fintype.card ((S).LocalPin r ((pr).vertex v)) = (G).arity v := by
  rw [← Fintype.card_congr ((pr).pin v)]
  simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]

private theorem active (v : (G).V) :
    Terminal.Active S r ((pr).vertex v) ↔ 0 < (G).arity v := by
  rw [Terminal.Active, ← Fintype.card_pos_iff, local_size]

private theorem live :
    Fintype.card (Terminal.Live S r) = Fintype.card {v : (G).V // 0 < (G).arity v} := by
  let f : {v : (G).V // 0 < (G).arity v} → Terminal.Live S r :=
    fun v => ⟨(pr).vertex v.val, (active i v.val).mpr v.property⟩
  symm
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · exact fun _ _ he => Subtype.ext ((pr).vertex.injective (Subtype.mk.inj he))
  · rintro ⟨v, ⟨j⟩⟩
    obtain ⟨w, hw⟩ := (pr).cover ((S).port r v j)
    change (pr).vertex w = v at hw
    subst v
    exact ⟨⟨w, (active i w).mp ⟨j⟩⟩, rfl⟩

theorem Neutral.terminal (h : Q.Neutral) : Terminal.Neutral S r := by
  intro v hn t
  by_cases hv : v ∈ Set.range (pr).vertex
  · obtain ⟨w, rfl⟩ := hv
    rw [(pr).sample]
    exact h i w (Nat.eq_zero_of_not_pos (mt (active i w).mpr hn)) _
  · exact (pr).vacant v hv t

theorem Ready.live_bound (h : Q.Ready D T L θ) :
    (Fintype.card (Terminal.Live S r) : ℝ) * (θ * T) ≤ L := by
  rw [live]
  let f := (Q.board i).charge
  have nonneg (v : (G).V) : 0 ≤ f v := (by positivity : (0 : ℝ) ≤ (G).arity v) |>.trans ((Q.board i).cover v)
  let s := Finset.univ.filter (fun v : (G).V => 0 < (G).arity v)
  have he : Fintype.card {v : (G).V // 0 < (G).arity v} = s.card := Fintype.card_subtype _
  rw [he, ← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ v ∈ s, f v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hp := (Finset.mem_filter.mp hv).2
      have hg := (Nat.cast_pos.mpr hp).trans_le ((Q.board i).cover v)
      exact ((h.2.2 i).2.2.2 v).2.resolve_left hg.ne'
    _ ≤ ∑ v, f v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => nonneg v)
    _ ≤ _ := (h.2.2 i).2.1

private theorem Ready.span_bound (h : Q.Ready D T L θ) (w : (S).Span) : (S).width r w ≤ D * T := by
  rcases w with ⟨v, j⟩
  by_cases hw : 0 < (S).width r (v, j)
  swap
  · exact (Nat.eq_zero_of_not_pos hw).le.trans (Nat.zero_le _)
  obtain ⟨a, ha⟩ := (pr).cover ⟨(v, j), ⟨0, hw⟩⟩
  change (pr).vertex a = v at ha
  subst v
  have hcard := local_size i a
  simp only [Scheme.LocalPin, Fintype.card_sigma, Fintype.card_fin] at hcard
  apply le_trans (b := (G).arity a)
  · rw [← hcard]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · have hp := ((Q.board i).cover a).trans ((h.2.2 i).2.2.2 a).1
    have ht : ((G).arity a : ℝ) ≤ (D : ℝ) * T := hp.trans (div_le_self (by positivity) (by norm_num))
    exact_mod_cast ht

theorem Ready.terminal (h : Q.Ready D T L θ) (hθ : 0 < θ) (hT : 0 < T) (ht : D * T ≤ 2 ^ t)
    (cap : 2 ^ Q.template.scheme.m + ⌊L / (θ * T)⌋₊*2 ^ (Q.template.scheme.e + t) ≤ V)
    (i : Q.State) : Terminal.Fits S (Q.data i).1 V t ∧ Terminal.Neutral S (Q.data i).1 := by
  refine ⟨⟨fun w => (h.span_bound i w).trans ht, ?_⟩, h.2.1.terminal i⟩
  have hc := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < θ * (T : ℝ))).mpr (h.live_bound i))
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans cap

end Unification.OmegaNetworks.Rounds.Layer
end

/-!
# Accounting for a sequence of encoded rounds

Each round carries its own finite dictionary. Their union suffices for
the entire sequence, and the network cost is the sum of the round costs.
The initialization and terminal contraction are paid separately.
-/

noncomputable section
namespace Unification.OmegaNetworks
open Assembly Finset
open scoped Classical

namespace Assembly.Transforms
universe v
variable {F : Type} [Field F] {x y : Wire}

/-- Compose a nonempty sequence, with one arity ceiling for the whole
sequence. No copy of the intermediate wires is charged at composition. -/
theorem sequence (X : ℕ → Snapshot.{v} F x y) (keys : ℕ → Finset (Table F))
    (cost : ℕ → ℕ) {cap n : ℕ} (hn : 0 < n)
    (step : ∀ i < n, Transforms F cap (keys i) (X i) (X (i + 1)) (cost i)) :
    Transforms F cap (↑((range n).biUnion keys) : Set (Table F))
      (X 0) (X n) (∑ i ∈ range n, cost i) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ, range_add_one, biUnion_insert]
    have last := (step n (by omega)).widen le_rfl
      (show (↑(keys n) : Set (Table F)) ⊆ ↑(keys n ∪ (range n).biUnion keys) from
        fun t ht => mem_union_left _ ht)
    by_cases hz : n = 0
    · subst n
      simpa using last
    · have first := (ih (Nat.pos_of_ne_zero hz) (fun i hi => step i (by omega))).widen le_rfl
        (show (↑((range n).biUnion keys) : Set (Table F)) ⊆ ↑(keys n ∪ (range n).biUnion keys) from
          fun t ht => mem_union_right _ ht)
      exact first.comp last

end Assembly.Transforms

namespace Rounds
variable {F : Type} [Field F] {x y : Wire}

/-- Install the rounds between initialization and the terminal evaluator,
keeping the original exact tensor power and accounting for every label. -/
theorem Layer.install_sequence {k : Val x → Val y → F} {d cap j m : ℕ}
    (P : ℕ → Layer F (copies x d) (copies y d))
    (keys : ℕ → Finset (Table F)) (endKeys : Finset (Table F))
    (cost : ℕ → ℕ) (hj : 0 < j) (hu : 3 ≤ cap)
    (i : (P 0).State) (scalar : F)
    (exactPower : (fun a b => scalar * ((P 0).graph i).eval a b) = power k d)
    (step : ∀ l < j, Transforms F cap (keys l) (P l).snapshot (P (l + 1)).snapshot (cost l))
    (finish : Finishes F cap endKeys (P j).snapshot m) :
    ∃ I : Installation k d, I.u = cap ∧
      I.labels = (range j).biUnion keys ∪ endKeys ∧
      I.labels.card ≤ (∑ l ∈ range j, (keys l).card) + endKeys.card ∧
      I.cost ≤ 140 * ((P 0).snapshot.port.width + d * (wd x + wd y)) +
        (∑ l ∈ range j, cost l) + m + 1 := by
  classical
  let L := (range j).biUnion keys ∪ endKeys
  have run := (Transforms.sequence (fun l => (P l).snapshot) keys cost hj step).widen le_rfl
    (show (↑((range j).biUnion keys) : Set (Table F)) ⊆ ↑L from fun t ht => mem_union_left _ ht)
  have stop := finish.widen (v := cap) (T := (↑L : Set (Table F))) le_rfl
    (fun t ht => mem_union_right _ ht)
  obtain ⟨I, hL, hU, hcost⟩ := (P 0).installation (P j) i scalar exactPower hu run stop
  refine ⟨I, hU, hL, ?_, hcost⟩
  rw [hL]
  exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)

end Rounds
end Unification.OmegaNetworks
end

/-!
# Iteration of bounded round constructions

Each step may choose the next representation and its tables from the
current representation. This packages those choices into one
installation, with the cost and vocabulary bounded by the given sums.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Layer

open Assembly Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

private theorem choose_rounds {cap j : ℕ} (P : Layer F x y)
    (good : ℕ → Layer F x y → Prop) (start : good 0 P)
    (cost limit : ℕ → ℕ)
    (next : ∀ i < j, ∀ Q : Layer F x y, good i Q →
      ∃ (R : Layer F x y) (L : Finset (Table F)), good (i + 1) R ∧ L.card ≤ limit i ∧
        Transforms F cap L Q.snapshot R.snapshot (cost i)) :
    ∃ (R : ℕ → Layer F x y) (keys : ℕ → Finset (Table F)), R 0 = P ∧
      (∀ i ≤ j, good i (R i)) ∧
      ∀ i < j, (keys i).card ≤ limit i ∧
        Transforms F cap (keys i) (R i).snapshot (R (i + 1)).snapshot (cost i) := by
  induction j with
  | zero =>
    exact ⟨fun _ => P, fun _ => ∅, rfl, fun i hi => (Nat.eq_zero_of_le_zero hi) ▸ start,
      fun i hi => by omega⟩
  | succ j ih =>
    obtain ⟨R, keys, hzero, hgood, hstep⟩ := ih (fun i hi => next i (Nat.lt_succ_of_lt hi))
    obtain ⟨Q, L, hQ, hL, step⟩ := next j (Nat.lt_succ_self _) (R j) (hgood j le_rfl)
    refine ⟨Function.update R (j + 1) Q, Function.update keys j L, ?_, ?_, ?_⟩
    · simpa using hzero
    · intro i hi
      by_cases he : i = j + 1
      · subst i
        simpa using hQ
      · rw [Function.update_of_ne he]
        exact hgood i (by omega)
    · intro i hi
      by_cases he : i = j
      · subst i
        simpa [Function.update_of_ne (show j ≠ j + 1 by omega)] using And.intro hL step
      · rw [Function.update_of_ne he, Function.update_of_ne (show i ≠ j + 1 by omega),
          Function.update_of_ne (show i + 1 ≠ j + 1 by omega)]
        exact hstep i (by omega)

theorem install_rounds {a b : Wire} {k : Val a → Val b → F} {d cap j : ℕ}
    (P : Layer F (copies a d) (copies b d)) (good : ℕ → Layer F (copies a d) (copies b d) → Prop)
    (start : good 0 P) (hj : 0 < j) (hcap : 3 ≤ cap)
    (state : P.State) (z : F)
    (exactPower : (fun x y => z * (P.graph state).eval x y) = power k d)
    (cost limit : ℕ → ℕ)
    (next : ∀ i < j, ∀ Q : Layer F (copies a d) (copies b d), good i Q →
      ∃ (R : Layer F (copies a d) (copies b d)) (L : Finset (Table F)),
        good (i + 1) R ∧ L.card ≤ limit i ∧ Transforms F cap L Q.snapshot R.snapshot (cost i))
    (endCost endLimit : ℕ)
    (terminal : ∀ Q : Layer F (copies a d) (copies b d), good j Q →
      ∃ L : Finset (Table F), L.card ≤ endLimit ∧ Finishes F cap L Q.snapshot endCost) :
    ∃ I : Installation k d, I.u = cap ∧
      I.labels.card ≤ (∑ i ∈ range j, limit i) + endLimit ∧
      I.cost ≤ 140 * (P.snapshot.port.width + d * (wd a + wd b)) +
        (∑ i ∈ range j, cost i) + endCost + 1 := by
  classical
  obtain ⟨R, keys, hzero, hgood, hstep⟩ := choose_rounds P good start cost limit next
  obtain ⟨L, hL, finish⟩ := terminal (R j) (hgood j le_rfl)
  have hin : ∃ state : (R 0).State, (fun x y => z * ((R 0).graph state).eval x y) = power k d := by
    rw [hzero]
    exact ⟨state, exactPower⟩
  obtain ⟨i, hi⟩ := hin
  obtain ⟨I, hu, _, hk, hc⟩ := Layer.install_sequence R keys L cost hj hcap i z hi
    (fun l hl => (hstep l hl).2) finish
  refine ⟨I, hu, hk.trans (Nat.add_le_add ?_ hL), ?_⟩
  · exact sum_le_sum (fun l hl => (hstep l (mem_range.mp hl)).1)
  · simpa only [hzero] using hc

end Unification.OmegaNetworks.Rounds.Layer
end

/-!
# Separating the cost of addresses, controls and payloads

The long-address cost is charged per host. Retaining enough blocks at
the end pays for this cost from the occurrence budget. Short records
may use a fixed power of the grouping size, with a polylogarithmic
factor. The exponent on the terminal payload and the exterior can be
arbitrarily small.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds

open Filter
variable {δ : ℝ} {p : Design δ} {R : ℕ}

/-- Raw cost before absorbing fixed constants and logarithmic factors. -/
def Levels.expense (v : Levels p R) (h : ℝ) (m e q : ℕ) : ℝ :=
  ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) *
    ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) +
    v.finalBudget m + (v.batch * e : ℕ)

theorem Levels.expense_le {v : Levels p R} {n T₀ m e q : ℕ} {a b ξ : ℝ}
    (ha : 0 ≤ a) (ok : v.Suits n T₀ a b ξ) :
    let h : ℝ := Nat.clog 2 n
    v.expense h m e q ≤ ((2 : ℝ) ^ (2 * p.groupRate * q) + 1) * v.work m e h a (p.groupRate * q) := by
  let h : ℝ := Nat.clog 2 n
  let A : ℝ := (2 : ℝ) ^ (2 * p.groupRate * q) + 1
  have hpos : 0 < h := zero_lt_one.trans ok.2.1
  have hh : 1 ≤ h := ok.2.1.le
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity : 0 ≤ (2 : ℝ) ^ (2 * p.groupRate * q))
  have hheight : h ≤ (2 : ℝ) ^ v.height := ok.2.2.1
  have hgroup : (2 : ℝ) ^ v.group ≤ 2 ^ (2 * p.groupRate) * h ^ (p.groupRate * a) := by
    rcases ok with ⟨_, _, _, _, _, _, _, _, _, _, _, hg, _⟩
    exact hg
  have long : h ^ R / (2 : ℝ) ^ v.remaining ≤ 1 := by
    apply (div_le_one (by positivity)).2
    unfold Levels.remaining
    rw [mul_comm R, pow_mul]
    exact pow_le_pow_left₀ hpos.le hheight _
  have short : (2 : ℝ) ^ (q * v.group) ≤ (2 : ℝ) ^ (2 * p.groupRate * q) * h ^ ((p.groupRate * q : ℕ) * a) := calc
    _ = ((2 : ℝ) ^ v.group) ^ q := by rw [mul_comm, pow_mul]
    _ ≤ ((2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a)) ^ q :=
      pow_le_pow_left₀ (by positivity) hgroup _
    _ = _ := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hpos.le]
      congr 1
      push_cast
      ring_nf
  have scale : 1 ≤ h ^ ((p.groupRate * q : ℕ) * a) := Real.one_le_rpow hh (by positivity)
  have controls : (2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining ≤ A * h ^ ((p.groupRate * q : ℕ) * a) := by
    unfold A
    rw [add_mul, one_mul]
    exact add_le_add short (long.trans scale)
  let N : ℝ := ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ)
  have hctrl :
      N * ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) ≤
        A * (N * h ^ ((p.groupRate * q : ℕ) * a)) :=
    (mul_le_mul_of_nonneg_left controls (by unfold N; positivity)).trans_eq (by ring)
  change N * _ + v.finalBudget m + (v.batch * e : ℕ) ≤
    A * (N * h ^ ((p.groupRate * q : ℕ) * a) + v.finalBudget m + (v.batch * e : ℕ))
  have hfinal : 0 ≤ v.finalBudget m := by unfold Levels.finalBudget; positivity
  calc
    _ ≤ A * (N * h ^ ((p.groupRate * q : ℕ) * a)) + A * v.finalBudget m + A * (v.batch * e : ℕ) :=
      add_le_add (add_le_add hctrl (le_mul_of_one_le_left hfinal hA))
        (le_mul_of_one_le_left (by positivity) hA)
    _ = _ := by ring

end Unification.OmegaNetworks.Rounds
end

/-!
# Absorbing the implementation overhead

The logarithmic slack pays for fixed factors and powers of the logarithm
of the height. The vocabulary budget accommodates any fixed polynomial
in the height.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds

open Filter

theorem dictionary_dominates (C s : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (Nat.clog 2 n) ^ s ≤ Shaving.dictionary n := by
  let S := C + s + 1
  have hS := Shaving.tendsto_height.eventually_ge_atTop ((2 : ℕ) ^ S : ℝ)
  filter_upwards [hS] with n hn
  let h := Nat.clog 2 n
  let t := Nat.clog 2 h
  have hh : h ≤ 2 ^ t := Nat.le_pow_clog (by decide : 1 < 2) _
  have ht : S ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (show (2 : ℕ) ^ S ≤ h by exact_mod_cast hn).trans hh
  have hC : C ≤ (2 : ℕ) ^ t := by
    exact (show C ≤ S by unfold S; omega).trans (ht.trans Nat.lt_two_pow_self.le)
  calc
    _ ≤ (2 : ℕ) ^ t * ((2 : ℕ) ^ t) ^ s := Nat.mul_le_mul hC (Nat.pow_le_pow_left hh _)
    _ = (2 : ℕ) ^ (t * (s + 1)) := by rw [pow_mul, pow_succ']
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change t * (s + 1) ≤ t ^ 2
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (by unfold S at ht; omega)

variable {δ : ℝ} {p : Design δ} {R T₀ : ℕ}
theorem Levels.installed_of_expense {a b ξ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (C : ℝ) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p R) (m : ℕ),
      v.Suits n T₀ a b ξ →
      ∀ (K : Type) [Field K] (x y : Wire) (k : Val x → Val y → K),
      let h : ℝ := Nat.clog 2 n
      let σ := a * δ / 12
      ∀ I : Installation k v.batch,
        I.labels.card ≤ B * (Nat.clog 2 n) ^ s →
        (I.cost : ℝ) ≤ |C| *(Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q →
        (I.u : ℝ) ≤ |C| *(Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ)) →
        v.Installed n m (p.groupRate * q) a k := by
  let A : ℝ := (2 : ℝ) ^ (2 * p.groupRate * q) + 1
  let σ := a * δ / 12
  have hσ : 0 < σ := by unfold σ; positivity
  have ht := Shaving.tendsto_height
  filter_upwards [dictionary_dominates B s,
    ht.eventually (Shaving.polylog_le (|C| *A) r hσ),
    ht.eventually (Shaving.polylog_le |C| r hσ)] with n hd hc hu v m hv K _ x y k
  dsimp only
  intro I hb hcost harity
  let h : ℝ := Nat.clog 2 n
  let e := wd x + wd y
  have hh : 1 < h := hv.2.1
  have hpos : 0 < h := zero_lt_one.trans hh
  have hlog := (Real.log_pos hh).le
  have hwork : 0 ≤ v.work m e h a (p.groupRate * q) := by
    unfold Levels.work Levels.finalBudget
    positivity
  have hw : 0 ≤ (p.D : ℝ) * v.finalWidth := by positivity
  have he := v.expense_le (q:=q) (m:=m) (e:=e) ha.le hv
  change v.expense h m e q ≤ A * _ at he
  have hsc : h ^ σ * h ^ σ = h ^ (a * δ / 6) := by
    rw [← Real.rpow_add hpos]
    congr 1
    unfold σ
    ring
  refine ⟨I, hb.trans hd, ?_, ?_⟩
  · calc
      _ ≤ _ := hcost
      _ ≤ |C| *(Real.log h) ^ r * h ^ σ * (A * v.work m e h a (p.groupRate * q)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = ((|C| *A) * (Real.log h) ^ r) * h ^ σ * v.work m e h a (p.groupRate * q) := by ring
      _ ≤ h ^ σ * h ^ σ * v.work m e h a (p.groupRate * q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hwork
      _ = _ := by rw [hsc]
  · calc
      _ ≤ _ := harity
      _ ≤ h ^ σ * h ^ σ * (p.D * (v.finalWidth : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) hw
      _ = _ := by rw [hsc]

end Unification.OmegaNetworks.Rounds
end

/-! # The overhead of summing the rounds -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds

open Filter
variable {δ : ℝ} {p : Design δ} {R n T₀ : ℕ} {a b ξ : ℝ} {v : Levels p R}

theorem Levels.Suits.rounds_pow (ok : v.Suits n T₀ a b ξ) (ha : a ≤ 1) :
    2 ^ v.j ≤ (Nat.clog 2 n) ^ 2 := by
  let h : ℝ := Nat.clog 2 n
  have hh : 1 ≤ h := ok.2.1.le
  have hD : 1 ≤ (p.D : ℝ) := by have := p.large; exact_mod_cast (show 1 ≤ p.D by omega)
  obtain ⟨_, _, _, _, _, _, _, _, hw, _, _, _, _⟩ := ok
  have hj : (2 : ℝ) ^ v.j ≤ h ^ 2 := calc
    _ ≤ (2 : ℝ) ^ (p.gain * v.j) := pow_le_pow_right₀ (by norm_num)
      (Nat.le_mul_of_pos_left _ p.gain_pos)
    _ ≤ (p.D : ℝ) * (2 : ℝ) ^ (p.gain * v.j) := le_mul_of_one_le_left (by positivity) hD
    _ ≤ h ^ (2 * a) := hw
    _ ≤ h ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by linarith)
    _ = _ := Real.rpow_two h
  unfold h at hj
  exact_mod_cast hj

theorem Levels.Suits.rounds_log (ok : v.Suits n T₀ a b ξ) (ha : a ≤ 1) :
    (v.j : ℝ) ≤ 2 / (Real.log 2) * Real.log (Nat.clog 2 n) := by
  have hp : (2 : ℝ) ^ v.j ≤ (Nat.clog 2 n : ℝ) ^ 2 := by exact_mod_cast ok.rounds_pow ha
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  exact hl

/-- The total cost allows one estimate per round and two more for the
initial and terminal stages. The vocabulary counts include the terminal
evaluator. All eventual bounds are uniform in the working field. -/
theorem Levels.installed_of_round_budget (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (C : ℝ) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p R) (m : ℕ),
      v.Suits n T₀ a b ξ →
      ∀ (K : Type) [Field K] (x y : Wire) (k : Val x → Val y → K),
      let h : ℝ := Nat.clog 2 n
      let σ := a * δ / 12
      ∀ I : Installation k v.batch,
        I.labels.card ≤ (v.j + 1) * (B * (Nat.clog 2 n) ^ s) →
        (I.cost : ℝ) ≤ (v.j + 2) * (|C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q) →
        (I.u : ℝ) ≤ (v.j + 2) * (|C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ))) →
        v.Installed n m (p.groupRate * q) a k := by
  let J : ℝ := 2 / (Real.log 2) + 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : 0 ≤ J := by unfold J; positivity
  have h := (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1
  filter_upwards [h, Levels.installed_of_expense (p:=p) (R:=R) (T₀:=T₀)
    (b:=b) (ξ:=ξ) ha hδ (J*|C|) (r + 1) q B (s + 2)] with n hn go v m ok K _ x y k
  dsimp only
  intro I keys size arity
  let h : ℝ := Nat.clog 2 n
  let σ := a * δ / 12
  have hh : 0 < h := zero_lt_one.trans ok.2.1
  change 1 ≤ Real.log h at hn
  have hlogh : 0 ≤ Real.log h := zero_le_one.trans hn
  have hs : (v.j : ℝ) + 2 ≤ J * Real.log h := by
    have ht := ok.rounds_log ha'
    have htwo := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)
    unfold J
    rw [add_mul]
    exact add_le_add ht (by simpa only [mul_one] using htwo)
  have hcard : (v.j + 1) * (B * (Nat.clog 2 n) ^ s) ≤ B * (Nat.clog 2 n) ^ (s + 2) := calc
    _ ≤ (Nat.clog 2 n) ^ 2 * (B * (Nat.clog 2 n) ^ s) := Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self.trans_le (ok.rounds_pow ha'))
    _ = _ := by rw [pow_add]; ring
  refine go v m ok K x y k I (keys.trans hcard) ?_ ?_
  · have hexp : 0 ≤ v.expense h m (wd x + wd y) q := by
      unfold Levels.expense Levels.finalBudget
      positivity
    calc
      _ ≤ _ := size
      _ ≤ J * Real.log h * (|C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hJ (abs_nonneg C)), pow_succ]; ring
  · calc
      _ ≤ _ := arity
      _ ≤ J * Real.log h * (|C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ))) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hJ (abs_nonneg C)), pow_succ]; ring

end Unification.OmegaNetworks.Rounds
end

/-! # Charging phase operations to the shared compression budget -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds

variable {δ : ℝ} {p : Design δ} {R : ℕ} (v : Levels p R)

/-- Keeping at least the prescribed number of blocks pays for long
addresses out of a budget on occurrences. -/
theorem Levels.host_budget {m addr blocks : ℕ}
    (remain : v.remaining ≤ blocks)
    (seats : 2 ^ (addr + blocks) ≤ p.overhead ^ v.j * v.allocation m) :
    (2 : ℝ) ^ addr ≤ ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) / (2 : ℝ) ^ v.remaining := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← pow_add]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_left remain addr)).trans seats

/-- A phase may use a separate layout for long addresses, for short
records at each occurrence, and for the full exposed payload. -/
theorem Levels.phase_expense {h W : ℝ} {m e q addr blocks long short ext cost : ℕ}
    (hh : 0 ≤ h) (hW : 0 ≤ W) (remain : v.remaining ≤ blocks)
    (seats : 2 ^ (addr + blocks) ≤ p.overhead ^ v.j * v.allocation m)
    (size : cost ≤ 2 ^ addr * long + 2 ^ (addr + blocks) * short + v.batch * e * ext)
    (hc₁ : (long : ℝ) ≤ W * h ^ R) (hc₂ : (short : ℝ) ≤ W * (2 : ℝ) ^ (q * v.group))
    (hc₃ : (ext : ℝ) ≤ W) :
    (cost : ℝ) ≤ W * v.expense h m e q := by
  let N : ℝ := ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ)
  have ht : 0 ≤ h ^ R := by positivity
  have a : (2 : ℝ) ^ addr * (long : ℝ) ≤ W * (N * (h ^ R / (2 : ℝ) ^ v.remaining)) := calc
    _ ≤ (N / (2 : ℝ) ^ v.remaining) * (W * h ^ R) :=
      mul_le_mul (v.host_budget remain seats) hc₁ (by positivity) (by positivity)
    _ = _ := by ring
  have b : (2 : ℝ) ^ (addr + blocks) * (short : ℝ) ≤ W * (N * (2 : ℝ) ^ (q * v.group)) := calc
    _ ≤ N * (W * (2 : ℝ) ^ (q * v.group)) :=
      mul_le_mul (by dsimp only [N]; exact_mod_cast seats) hc₂ (by positivity) (by positivity)
    _ = _ := by ring
  have c : ((v.batch * e : ℕ) : ℝ) * (ext : ℝ) ≤ W * ((v.batch * e : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hc₃ (by positivity)).trans_eq (mul_comm _ _)
  have hfin : 0 ≤ v.finalBudget m := by unfold Levels.finalBudget; positivity
  calc
    _ ≤ (2 : ℝ) ^ addr * (long : ℝ) + (2 : ℝ) ^ (addr + blocks) * (short : ℝ) + ((v.batch * e : ℕ) : ℝ) * (ext : ℝ) := by
      exact_mod_cast size
    _ ≤ W * (N * (h ^ R / (2 : ℝ) ^ v.remaining)) + W * (N * (2 : ℝ) ^ (q * v.group)) +
        W * ((v.batch * e : ℕ) : ℝ) := add_le_add (add_le_add a b) c
    _ ≤ W * v.expense h m e q := by
      change _ ≤ W * (N * ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) +
        v.finalBudget m + ((v.batch * e : ℕ) : ℝ))
      nlinarith only [mul_nonneg hW hfin]

/-- The terminal evaluator uses the final charge of the live graph and
the exposed bits. Control and wiring costs can also use the phase budget. -/
theorem Levels.terminal_expense {h W : ℝ} {m e q cost : ℕ}
    (hh : 0 ≤ h) (hW : 0 ≤ W)
    (size : (cost : ℝ) ≤ W * (v.finalBudget m + (v.batch * e : ℕ))) :
    (cost : ℝ) ≤ W * v.expense h m e q := by
  apply size.trans
  apply mul_le_mul_of_nonneg_left _ hW
  unfold Levels.expense
  have hp : 0 ≤ ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) *
      ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) := by positivity
  linarith only [hp]

end Unification.OmegaNetworks.Rounds
end

/-! # Installing a sequence with a uniform per-stage cost -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Layer

open Assembly Finset

variable {F : Type} [Field F] {x y : Wire}

theorem install_with_bounds {k : Val x → Val y → F} {d cap j labelLimit : ℕ}
    (P : Layer F (copies x d) (copies y d))
    (good : ℕ → Layer F (copies x d) (copies y d) → Prop)
    (start : good 0 P) (hj : 0 < j) (hcap : 3 ≤ cap)
    (state : P.State) (z : F)
    (exactPower : (fun a b => z * (P.graph state).eval a b) = power k d)
    (budget : ℝ) (hb : 0 ≤ budget)
    (startCost : ((140 * (P.snapshot.port.width + d * (wd x + wd y)) + 1 : ℕ) : ℝ) ≤ budget)
    (next : ∀ i < j, ∀ Q : Layer F (copies x d) (copies y d), good i Q →
      ∃ (R : Layer F (copies x d) (copies y d)) (L : Finset (Table F)) (u m : ℕ),
        good (i + 1) R ∧ L.card ≤ labelLimit ∧ u ≤ cap ∧ (m : ℝ) ≤ budget ∧
        Transforms F u L Q.snapshot R.snapshot m)
    (terminal : ∀ Q : Layer F (copies x d) (copies y d), good j Q →
      ∃ (L : Finset (Table F)) (u m : ℕ),
        L.card ≤ labelLimit ∧ u ≤ cap ∧ (m : ℝ) ≤ budget ∧ Finishes F u L Q.snapshot m) :
    ∃ I : Installation k d, I.u = cap ∧ I.labels.card ≤ (j + 1) * labelLimit ∧
      (I.cost : ℝ) ≤ (j + 2) * budget := by
  let w := ⌊budget⌋₊
  have next' i (hi : i < j) Q (hQ : good i Q) :
      ∃ (R : Layer F (copies x d) (copies y d)) (L : Finset (Table F)),
        good (i + 1) R ∧ L.card ≤ labelLimit ∧ Transforms F cap L Q.snapshot R.snapshot w := by
    obtain ⟨R, L, u, m, hr, hl, hu, hm, ht⟩ := next i hi Q hQ
    exact ⟨R, L, hr, hl, (ht.mono (Nat.le_floor hm)).widen hu Set.Subset.rfl⟩
  have terminal' Q (hQ : good j Q) :
      ∃ L : Finset (Table F), L.card ≤ labelLimit ∧ Finishes F cap L Q.snapshot w := by
    obtain ⟨L, u, m, hl, hu, hm, ht⟩ := terminal Q hQ
    obtain ⟨f, hf, he⟩ := ht.widen hu Set.Subset.rfl
    exact ⟨L, hl, f, hf.mono (Nat.le_floor hm), he⟩
  obtain ⟨I, hi, hl, hcost⟩ := install_rounds P good start hj hcap state z exactPower
    (fun _ => w) (fun _ => labelLimit) next' w labelLimit terminal'
  simp only [sum_const, card_range, nsmul_eq_mul] at hl hcost
  change I.labels.card ≤ j * labelLimit + labelLimit at hl
  change I.cost ≤ _ + j * w + w + 1 at hcost
  refine ⟨I, hi, hl.trans_eq (by rw [add_mul, one_mul]), ?_⟩
  have hf : (w : ℝ) ≤ budget := Nat.floor_le hb
  have hprod := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ j by positivity)
  have hc : (I.cost : ℝ) ≤ (140 : ℝ) * (P.snapshot.port.width + d * (wd x + wd y)) +
      (j : ℝ) * w + w + 1 := by exact_mod_cast hcost
  push_cast at startCost
  nlinarith only [hc, startCost, hf, hprod]

end Unification.OmegaNetworks.Rounds.Layer
end

/-! # Removing scalar-only entries from presented boards -/

noncomputable section
namespace Unification.OmegaNetworks
open Assembly

variable {F : Type} [Field F] {x y : Wire}

abbrev Rounds.Board.sweep {h : ℕ} (B : Rounds.Board F x y h) : Rounds.Board F x y h :=
  { B with diagram := B.diagram.sweep }

namespace Assembly.Template.Presents
variable {D : Template F} {r : D.format.obj} {B : Rounds.Board F x y D.scheme.h} (p : D.Presents r B)

def sweep : D.sweep.Presents r B.sweep where
  pres := p.pres.sweep
  host := p.host
  vertex := p.vertex
  directed t := by
    change D.scheme.direction r.1 (p.pres.sweepSeats.ends t).1 = t.isRight
    rw [p.pres.sweep_end]
    exact p.directed t
  live := p.live
  closed := p.closed
  reciprocal := p.reciprocal
  edge := p.edge
  core := p.core
  load := p.load

/-- Presentation of a single board, with a separate initial scalar. -/
abbrev singleton {t : ℕ} (bound : ∀ v, B.diagram.arity v ≤ 2 ^ t) : Rounds.Layer F x y where
  template := D.sweep
  volume := 2 ^ D.scheme.m + wd x + wd y
  height := D.scheme.h + t
  State := PUnit.{2}
  board _ := B.sweep
  data _ := r
  presents _ := p.sweep
  fits _ := p.fits bound

end Assembly.Template.Presents
end Unification.OmegaNetworks
end

/-! # A terminal circuit for a ready layer -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Layer
open Assembly Coloring Contraction
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} (Q : Layer F a b) (W : Prices F)
  (V t w : ℕ)
local notation "S" => Q.template.scheme
local notation "J" => Terminal.instruction Q.template.scheme V t (Q.template.scheme.d + 1) w Q.template.scheme.spanRows
local notation "Y" => Q.encoding.payload

def finishCost (c : ℕ) :=
  4 * (Q.template.format.width + 2 * (S).format.width) + c + 4 * (Y).width +
    Terminal.price W (S) V t Q.volume Q.height ((S).d + 1) w (S).spanRows

theorem finish {u c : ℕ} {K : Set (Table F)}
    (hu : 3 ≤ u) (hm : 1 ≤ (S).m)
    (ht : 2 ^ ((S).d + 1) * ((max (Terminal.height (S) t) Q.height + 1) * (2 ^ (S).m + 2 ^ (S).m)) < 2 ^ W.w)
    (size : Terminal.Dictionary.arity (S) t ≤ u) (label : Terminal.Dictionary.label (S) t ∈ K)
    (ok : ∀ i, Terminal.Fits (S) (Q.data i).1 V t ∧ Terminal.Neutral (S) (Q.data i).1)
    (hw : Terminal.height (S) t < w) (hk : Q.height < w)
    (generate : Map F u K (S).format J (Terminal.orders (S) V t w) c) :
    Finishes F u K Q.snapshot (Q.finishCost W V t w c) := by
  have read : Circuit F Q.template.format (S).format Prod.fst
      (Q.template.format.width + 2 * (S).format.width) := Circuit.project Sum.inl (fun _ _ => rfl)
  have start := ((Map.circuit (L := K) hu read).comp generate).par
    (Map.circuit (L := K) hu (Circuit.id F Y))
  have stop := Terminal.evaluate (S) V t Q.volume Q.height ((S).d + 1) w (S).spanRows W hu hm ht size label
  let f (z : Q.encoding.port.obj) :=
    Terminal.value (S) V t Q.volume Q.height ((S).d + 1) w (S).spanRows
      (Terminal.orders (S) V t w z.1.1) z.2
  have go : Kernel F u K Q.encoding.port (.wire .unit) (fun z _ => f z) (Q.finishCost W V t w c) :=
    start.then_kernel stop
  refine Q.encoding.finishes go fun i x => ?_
  exact Terminal.value_orders (ok i).1 (Q.fits i) (Q.presents i).pres.proper (Q.presents i).reciprocal
    (ok i).2 hw hk x

end Unification.OmegaNetworks.Rounds.Layer
end

/-!
# Uniform termination of a layer

One choice of the three labels serves every summand of the layer.
All hidden assignments are summed inside the same network.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Layer
open Assembly Coloring Contraction

theorem terminal : ∃ K : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (Q : Layer F x y)
    (W : Prices F) (V t : ℕ),
    let i := Terminal.Rates.Size.mk F Q.template.scheme W V t Q.volume Q.height
    1 ≤ i.S.m → 2 ^ i.p * (i.w * (2 ^ i.S.m + 2 ^ i.S.m)) < 2 ^ W.w →
    (∀ j, Terminal.Fits i.S (Q.data j).1 V t ∧ Terminal.Neutral i.S (Q.data j).1) →
    ∀ (u : ℕ) (L : Set (Table F)), 3 ≤ u → Terminal.arity i.S t i.w ≤ u →
      (↑(Terminal.labels i.S t i.w) : Set (Table F)) ⊆ L →
      Finishes F u L Q.snapshot (4 * Q.snapshot.port.width + i.bound K) := by
  classical
  obtain ⟨K, hK⟩ := Terminal.Rates.terminal
  refine ⟨K, ?_⟩
  intro F _ x y Q W V t i hm hw ok u L hu ha hl
  have room : i.S.m ≤ W.w := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine (Nat.le_add_right _ (2 ^ i.S.m)).trans ?_
    exact ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hw.le
  have size : Terminal.Dictionary.arity i.S t ≤ u := by unfold Terminal.arity at ha; omega
  have label : Terminal.Dictionary.label i.S t ∈ L := hl (by simp [Terminal.labels])
  have build := Terminal.generate i hm room hu ha hl
  obtain ⟨f, hf, he⟩ := Q.finish W V t i.w hu hm hw size label ok
    (Nat.lt_succ_of_le (le_max_left ..)) (Nat.lt_succ_of_le (le_max_right ..)) build
  refine ⟨f, hf.mono ?_, he⟩
  have b : 8 * i.S.format.width + Terminal.orderCost i + i.price ≤ i.bound K := hK i
  change 4 * (Q.template.format.width + 2 * i.S.format.width) + Terminal.orderCost i+
    4 * Q.encoding.payload.width + i.price ≤ 4 * (Q.template.format.pair Q.encoding.payload).width + i.bound K
  rw [Format.width_pair Q.template.format Q.encoding.payload]
  omega

end Unification.OmegaNetworks.Rounds.Layer
end

/-! # Restarting a controlled round with bounded degree and load -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Coloring Packing Finset Rounds
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {a b : Wire}
  {N r s u : ℕ} (X : Data A N r s u a b)

structure Feasible (Y : A.Data a b u) (N r s : ℕ) : Prop where
  allocation : Nonempty (Y.G.Restore N r s)
  core : ∀ v, (Y.G.C v).card ≤ 3
  loopless : ∀ i, Y.G.src i ≠ Y.G.dst i

abbrev Feasible.data {Y : A.Data a b u} (ok : Feasible Y N r s) : Data A N r s u a b :=
  ⟨Y.T, Y.a, Y.b, Y.L, Y.G, Y.Z, Y.raw, Y.q, Classical.choice ok.allocation, ok.core, ok.loopless⟩

abbrev Data.board := Restore.board X.q X.e

namespace Data

theorem charge_le (hB : ∀ t, (X.old.arity (.inr t) : ℝ) ≤ X.L.charge t)
    (hc : ∀ i, (u : ℝ) ≤ X.G.parallelBits i) (hf : ∀ i, (u : ℝ) ≤ X.L.charge i) (z : X.Space) :
    X.board.charge z ≤ X.e.charge z :=
  amount_le _ _ ((X.e.board X.border X.q.tether hB).cover z) (X.e.floor _ le_rfl hc hf z)

theorem ready {p : Rounds.Plan} (X : Data A p.full p.slots p.slots u a b)
    (hp : p.Fits) {T : ℕ} {L : ℝ} (hL : 0 ≤ L) (ht : T ≤ u * p.M)
    (hB : ∀ t, (X.old.arity (.inr t) : ℝ) ≤ X.L.charge t)
    (hc : ∀ i, (u : ℝ) ≤ X.G.parallelBits i) (hf : ∀ i, (u : ℝ) ≤ X.L.charge i)
    (bound : X.G.Bounded 3 p.full T)
    (hw : (X.G.X : ℝ) ≤ (p.ρ * p.A * (1 + (p.d : ℝ)) ^ 2 + p.loss * ((p.A + 1) / Real.sqrt p.D)) * L)
    (hZ : X.L.Z ≤ p.A / Real.sqrt p.D * L)
    (hsq : (∑ i, X.L.charge i ^ 2) ≤ (p.A : ℝ) * L * T)
    (hmax : ∀ i, X.L.charge i ≤ (p.A : ℝ) * p.D * T) :
    X.board.Ready 5 p.D (2 ^ p.p * T) (L / (2 : ℝ) ^ p.v) p.floor := by
  obtain ⟨mass, sq, mx⟩ := Rounds.Plan.restored hp X.e hL bound hw hZ hsq hmax
  have he := X.charge_le hB hc hf
  refine ⟨fun v => (Tether.adj_degree _ _ X.core v).trans (by decide : 4 ≤ 5), ?_, ?_, ?_⟩
  · exact (sum_le_sum fun z _ => he z).trans mass
  · refine le_trans ?_ sq
    exact sum_le_sum fun z _ => pow_le_pow_left₀ ((Nat.cast_nonneg _).trans (X.board.cover z)) (he z) 2
  · intro z
    refine ⟨(he z).trans (mx z), ?_⟩
    change amount u _ = 0 ∨ _ ≤ amount u _
    unfold amount
    split
    · exact .inl rfl
    · exact .inr ((p.floor_le T u ht).trans (le_max_right _ _))

end Data

variable {I : Type 1} (xs : I → Data A N r s u a b) (t : ℕ)
    (cap : ∀ i v, (xs i).board.diagram.arity v ≤ 2 ^ t)
local notation "P" => result A N r s u

abbrev rawLayer : Layer F a b where
  template := P
  volume := 2 ^ (P).scheme.m + wd a + wd b
  height := D.scheme.h + t
  State := I
  board i := (xs i).board
  data i := (xs i).frame
  presents i := (xs i).pres
  fits i := (xs i).pres.fits (cap i)

private abbrev swept (Z : Layer F a b) : Layer F a b :=
  { Z with
    template := Z.template.sweep
    board := fun i => (Z.board i).sweep
    presents := fun i => (Z.presents i).sweep }

abbrev layer := swept (rawLayer xs t cap)

theorem ready {g T : ℕ} {L θ : ℝ} (hr : ∀ i, (xs i).board.Ready 5 g T L θ) :
    (layer xs t cap).Ready g T L θ ∧ (layer xs t cap).Loopless := by
  refine ⟨⟨rfl, ?_, hr⟩, ?_⟩
  · intro i v hv z
    exact (xs i).board.diagram.sweep_neutral v hv z
  · intro i e
    exact (xs i).e.route_loopless (xs i).border (xs i).q.tether (xs i).loopless e

private theorem sweep_stage (Z : Layer F a b) {w : ℕ} {K : Set (Table F)} (hw : 3 ≤ w)
    (hfit : 2 * Z.template.scheme.ℓ ≤ w) (ok : Z.encoding.sweepTable ∈ K) :
    Transforms F w K Z.snapshot (swept Z).snapshot Z.encoding.sweepCost :=
  Z.encoding.sweep_stage hw hfit ok

theorem withdraw {w : ℕ} {K : Set (Table F)} (hw : 3 ≤ w) (hfit : 2 * (script A.scheme).width ≤ w)
    (ok : (rawLayer xs t cap).encoding.sweepTable ∈ K) :
    Transforms F w K (rawLayer xs t cap).snapshot (layer xs t cap).snapshot
      (rawLayer xs t cap).encoding.sweepCost :=
  sweep_stage (rawLayer xs t cap) hw hfit ok

end Unification.OmegaNetworks.Assembly.Restore
end

/-! # Commands for the exterior spans of a restored board -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "S" => A.scheme
local notation "z" => bits r s (Tether.width N r s)

abbrev lineBits := A.k + (1 + A.e)
abbrev Line := B A.k × B A.e

def code {a b l : ℕ} (h : a + b ≤ l) : B a × B b ↪ B l :=
  (Match.rowIndex a b).symm.toEmbedding.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) h))

def fromLine : Line A ↪ B (lineBits A) := code (by unfold lineBits; omega)

def toLine (x : B A.ℓ) (i : Line A) : B z × B (lineBits A) :=
  (destination A N r s x i.1, code (a := 0) (b := 1 + A.e) (by unfold lineBits; omega)
    (0, Chain.Frame.pair A.e ((A.decode x).direction i.1 i.2, i.2)))

def lineSize (x : B A.ℓ) (i : Line A) :=
  if (A.decode x).peer i.1 i.2 = none then (A.decode x).width i.1 i.2 else 0

def line (t : (S).Span) : Line A := (t.1.2.2, t.2)

def text (raw : A.format.obj) (t : (S).Span) : B A.ℓ := raw.2 t.1.1 t.1.2.1

omit [Field F] in
theorem size_eq (raw : A.format.obj) (t : (S).Span) :
    lineSize A (text A raw t) (line A t) = (S).borderLen (A.rows raw) t := by
  unfold Scheme.borderLen Scheme.peer
  simp only [Option.map_eq_none_iff]
  rfl

abbrev oldRow := (S).row (l := lineBits A) (show A.k + A.e ≤ A.k + (1 + A.e) by omega)

def newRow (u : ℕ) (raw : A.format.obj) :=
  (result A N r s u).scheme.row (l := lineBits A) (show 0 + (1 + A.e) ≤ A.k + (1 + A.e) by omega) ∘
    shift A N r s u raw

theorem unpack (u : ℕ) (raw : A.format.obj) (t : (S).Span) :
    let tag := toLine A N r s (text A raw t) (line A t)
    Match.rowIndex D.scheme.m z (shift A N r s u raw t).1.1 = (t.1.1, tag.1) ∧
      Match.rowIndex D.scheme.h (lineBits A) (oldRow A t) = (t.1.2.1, fromLine A (line A t)) ∧
      Match.rowIndex D.scheme.h (lineBits A) (newRow A N r s u raw t) = (t.1.2.1, tag.2) :=
  ⟨(Match.rowIndex _ _).apply_symm_apply _, (Match.rowIndex _ _).apply_symm_apply _,
    (Match.rowIndex _ _).apply_symm_apply _⟩

def header (w : ℕ) (x : B A.ℓ) (k : B D.scheme.h) (t : Bool) (i : Line A) :
    (SpanPlan.header w z (D.scheme.h + lineBits A)).obj :=
  (if t then 0 else (toLine A N r s x i).1, Fin.ofNat _ (lineSize A x i),
    (Match.rowIndex _ _).symm (k, fromLine A i))

def program (w : ℕ) : SpanProgram (S) z w (lineBits A) := fun x k =>
  (fun q => if h : ∃ i, 0 < lineSize A x i ∧ fromLine A i = q then header A N r s w x k false h.choose
    else (0, 0, 0),
   fun p q => if h : ∃ i, 0 < lineSize A x i ∧ toLine A N r s x i = (p, q) then header A N r s w x k true h.choose
    else (0, 0, 0))

namespace Data
variable {A N r s} {a b : Wire} {u : ℕ} (X : Data A N r s u a b)
local notation "U" => Template.scheme (result A N r s u)
local notation "R" => A.rows X.raw

theorem shift_inj {t t' : (S).Span} (ht : 0 < (S).borderLen R t) (ht' : 0 < (S).borderLen R t')
    (eq : shift A N r s u X.raw t = shift A N r s u X.raw t') : t = t' := by
  have zero (t : (S).Span) (ht : 0 < (S).borderLen R t) :
      ∃ j, (X.p.boundary j).val.1 = t ∧ (X.p.boundary j).val.2.val = 0 := by
    unfold Scheme.borderLen at ht
    split at ht
    · rename_i ha
      obtain ⟨j, hj⟩ := X.p.boundary.surjective ⟨⟨t, ⟨0, ht⟩⟩, ha⟩
      exact ⟨j, by rw [hj], by rw [hj]⟩
    · contradiction
  obtain ⟨i, rfl, hi⟩ := zero t ht
  obtain ⟨j, rfl, hj⟩ := zero t' ht'
  have ha := X.boundary_shift i
  have hb := X.boundary_shift j
  have es := ha.1.trans (eq.trans hb.1.symm)
  have en := ha.2.1.trans (hi.trans (hj.symm.trans hb.2.1.symm))
  have hw := (Fin.heq_ext_iff (congrArg ((U).width X.frame.1) es)).mpr en
  rw [X.pres.pres.boundary.injective (Subtype.ext (Sigma.ext es hw))]

theorem target_inj (v : B D.scheme.m) (k : B D.scheme.h) {i j : Line A}
    (hi : 0 < lineSize A (X.raw.2 v k) i) (hj : 0 < lineSize A (X.raw.2 v k) j)
    (he : toLine A N r s (X.raw.2 v k) i = toLine A N r s (X.raw.2 v k) j) : i = j := by
  let t (x : Line A) : (S).Span := ((v, k, x.1), x.2)
  have pos (x : Line A) (h : 0 < lineSize A (X.raw.2 v k) x) : 0 < (S).borderLen R (t x) :=
    h.trans_eq (size_eq A X.raw (t x))
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  have eq : shift A N r s u X.raw (t i) = shift A N r s u X.raw (t j) := by
    have hp := (code (show 0 + (1 + A.e) ≤ lineBits A by unfold lineBits; omega)).injective hb
    have hk := congrArg Prod.snd hp
    exact Prod.ext (Prod.ext (congrArg (combine v) ha) rfl) hk
  exact congrArg (line A) (X.shift_inj (pos i hi) (pos j hj) eq)

end Data
end Unification.OmegaNetworks.Assembly.Restore
end

/-! # Reading the source and destination headers at every active span -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b) (w : ℕ)
local notation "z" => bits r s (Tether.width N r s)
local notation "S" => A.scheme
local notation "R" => A.rows X.raw
local notation "n" => lineBits A
local notation "g" => program A N r s w
local notation "f" => shift A N r s u X.raw

theorem outbound (t : (S).Span) (ht : 0 < (S).borderLen R t) :
    (g).send R t.1.1 (oldRow A t) = header A N r s w (text A X.raw t) t.1.2.1 false (line A t) := by
  have h := (unpack A N r s u X.raw t).2.1
  let q := Match.rowIndex D.scheme.h n (oldRow A t)
  change (g (X.raw.2 t.1.1 q.1) q.1).1 q.2 = _
  unfold q
  rw [h]
  let l := text A X.raw t
  let i := line A t
  have he : ∃ j, 0 < lineSize A l j ∧ fromLine A j = fromLine A i :=
    ⟨i, by rwa [size_eq], rfl⟩
  have eq : he.choose = i := (fromLine A).injective he.choose_spec.2
  exact (dite_eq_left he).trans (congrArg (header A N r s w l t.1.2.1 false) eq)

theorem inbound (t : (S).Span) (ht : 0 < (S).borderLen R t) :
    (g).take R (f t).1.1 (newRow A N r s u X.raw t) =
      header A N r s w (text A X.raw t) t.1.2.1 true (line A t) := by
  obtain ⟨hp, _, hq⟩ := unpack A N r s u X.raw t
  let p := Match.rowIndex D.scheme.m z (f t).1.1
  let q := Match.rowIndex D.scheme.h n (newRow A N r s u X.raw t)
  change (g (X.raw.2 p.1 q.1) q.1).2 p.2 q.2 = _
  unfold p q
  rw [hp, hq]
  let l := text A X.raw t
  let i := line A t
  have pos : 0 < lineSize A l i := ht.trans_eq (size_eq A X.raw t).symm
  have he : ∃ j, 0 < lineSize A l j ∧ toLine A N r s l j = toLine A N r s l i := ⟨i, pos, rfl⟩
  have eq : he.choose = i := X.target_inj t.1.1 t.1.2.1 he.choose_spec.1 pos he.choose_spec.2
  exact (dite_eq_left he).trans (congrArg (header A N r s w l t.1.2.1 true) eq)

theorem out_used (v : B D.scheme.m) (i : B (D.scheme.h + n)) (h : 0 < ((g).send R v i).2.1.val) :
    ∃ t, 0 < (S).borderLen R t ∧ t.1.1 = v ∧ oldRow A t = i := by
  let q := Match.rowIndex D.scheme.h n i
  let l := X.raw.2 v q.1
  have hp : ∃ j, 0 < lineSize A l j ∧ fromLine A j = q.2 := by
    by_contra he
    have hz : (g).send R v i = (0, 0, 0) := dite_eq_right he
    rw [hz] at h
    exact Nat.lt_irrefl 0 h
  obtain ⟨j, hj, he⟩ := hp
  let t : (S).Span := ((v, q.1, j.1), j.2)
  refine ⟨t, hj.trans_eq (size_eq A X.raw t), rfl, (Match.rowIndex _ _).injective ?_⟩
  exact ((unpack A N r s u X.raw t).2.1).trans (Prod.ext rfl he)

theorem in_used (v : B (D.scheme.m + z)) (i : B (D.scheme.h + n)) (h : 0 < ((g).take R v i).2.1.val) :
    ∃ t, 0 < (S).borderLen R t ∧ (f t).1.1 = v ∧ newRow A N r s u X.raw t = i := by
  let p := Match.rowIndex D.scheme.m z v
  let q := Match.rowIndex D.scheme.h n i
  let l := X.raw.2 p.1 q.1
  have hp : ∃ j, 0 < lineSize A l j ∧ toLine A N r s l j = (p.2, q.2) := by
    by_contra he
    have hz : (g).take R v i = (0, 0, 0) := dite_eq_right he
    rw [hz] at h
    exact Nat.lt_irrefl 0 h
  obtain ⟨j, hj, he⟩ := hp
  let t : (S).Span := ((p.1, q.1, j.1), j.2)
  obtain ⟨ha, _, hb⟩ := unpack A N r s u X.raw t
  obtain ⟨ha', hb'⟩ := Prod.mk.inj he
  exact ⟨t, hj.trans_eq (size_eq A X.raw t),
    (Match.rowIndex _ _).injective (ha.trans (Prod.ext rfl ha')),
    (Match.rowIndex _ _).injective (hb.trans (Prod.ext rfl hb'))⟩

end Unification.OmegaNetworks.Assembly.Restore.Data
end

/-! # The emitted contact rows realize the named exterior bijection -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b)
local notation "z" => bits r s (Tether.width N r s)
local notation "S" => A.scheme
local notation "U" => Template.scheme (result A N r s u)
local notation "R" => A.rows X.raw

theorem certifies {V k w : ℕ} (fit : (S).Fits R V k) (hw : k < w) :
    SpanPlan.Spec X.p X.pres.pres (Match.rowIndex D.scheme.m z) (shift A N r s u X.raw)
      (fun _ => 0) (oldRow A) (newRow A N r s u X.raw)
      ((program A N r s w).send R) ((program A N r s w).take R) := by
  have width (t : (S).Span) (b : Bool) :
      (header A N r s w (text A X.raw t) t.1.2.1 b (line A t)).2.1.val = (S).borderLen R t := by
    change lineSize A (text A X.raw t) (line A t) % 2 ^ w = _
    rw [size_eq, Nat.mod_eq_of_lt]
    exact ((S).border_le _ _).trans_lt ((fit.2 _).trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, X.out_used _, X.in_used _⟩
  · intro t _
    exact congrArg Prod.fst (unpack A N r s u X.raw t).1
  · intro i
    obtain ⟨ht, hi, _⟩ := X.boundary_shift i
    exact ⟨ht, hi.trans (zero_add _).symm⟩
  · intro t t' _ _ _ he
    exact ((S).row_less _ _ _).mpr he
  · intro t t' _ _ _ he
    left
    exact ((U).row_less (show 0 + (1 + A.e) ≤ A.k + (1 + A.e) by omega) _ _).mp he
  · intro t ht
    rw [X.outbound _ _ ht]
    exact ⟨(congrArg Prod.snd (unpack A N r s u X.raw t).1).symm, width _ false, rfl⟩
  · intro t ht
    rw [X.inbound _ _ ht]
    exact ⟨rfl, width _ true, rfl⟩

end Unification.OmegaNetworks.Assembly.Restore.Data
end

/-! # Joint computation of restored records and exterior commands -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s w : ℕ)
local notation "p" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h

abbrev Commands := Payload.Script m (m + p) p w (h + lineBits A)

def commands (raw : A.format.obj) : (Commands A N r s w).obj :=
  (program A N r s w).commands (A.rows raw)

def commandSize := SpanProgram.size A.scheme p w (lineBits A)

def commandCost (u v c : ℕ) :=
  20 * A.format.width + (cost A N r s u v c +
    (4 * (A.format.width + 2 * A.scheme.format.width) + SpanProgram.cost A.scheme p w (lineBits A)))

private theorem rows_net :
    Circuit F A.format A.scheme.format A.rows (A.format.width + 2 * A.scheme.format.width) := by
  let tap : A.scheme.format.pins → A.format.pins
    | (i, .inl j) => .inl (.inl (i, .inl j))
    | (i, .inr j) => .inr (i, j)
  exact Circuit.project tap (by rintro _ ⟨i, j|j⟩ <;> rfl)

variable {A N r s w} {u : ℕ} {a b : Wire}

theorem joint :
    ∃ gate : Table F, ∀ {t v c : ℕ} {L : Set (Table F)}, 3 ≤ t → gate ∈ L →
      (program A N r s w).gate ∈ L → gateWidth A N r s ≤ t → commandSize A N r s w ≤ t →
      Access F t L (m + D.scheme.d) v c → 2 ^ h * (Letters A).width ≤ v →
      Computes F t L A.format ((result A N r s u).format.pair (Commands A N r s w))
        (fun X : Data A N r s u a b => X.raw) (fun X => (X.frame, commands A N r s w X.raw))
        (fun _ => 1) (commandCost A N r s w u v c) := by
  obtain ⟨gate, hg⟩ := control (A := A) (N := N) (r := r) (s := s) (a := a) (b := b) (u := u)
  refine ⟨gate, ?_⟩
  intro t v c L ht ha hb hf hk hw hr
  have step := hg ht ha hf hw hr
  have part := (Map.circuit (L := L) ht (rows_net A)).comp
    ((program A N r s w).action ht hk hb)
  have cmd := Computes.of_map (x := fun X : Data A N r s u a b => X.raw)
    (y := fun X => commands A N r s w X.raw) part (fun _ => rfl)
  have k := Computes.pair ht step cmd
  simp only [one_mul] at k
  exact k

end Unification.OmegaNetworks.Assembly.Restore
end

/-! # The separate costs of long host addresses and short block records -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Coloring Packing

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "d" => D.scheme.d
local notation "L" => (script A.scheme)
local notation "a" => A.ℓ

def maskWidth (j : ℕ) := 2 ^ radius j * (2 ^ radius j + 2 ^ j * 2)

theorem mask_eq (j : ℕ) : (Preview j).width = maskWidth j := by
  simp only [Preview, Equalities, Group.Flags, Format.width_pair, Format.width_vec]
  rw [Format.width_bit, maskWidth]; ring

theorem hint_eq (i j : ℕ) : (Hint i j).width = 2 + i + j := by
  simp only [Hint, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]; omega

omit [Field F] in
theorem letters_eq : (Letters A).width = 2 ^ radius d * a := by
  rw [Letters, Window.Walks, Format.width_vec, Format.width_addr]

omit [Field F] in
theorem query_eq : (Query A N r s).width = h + l + 1 + maskWidth d + 2 ^ radius d * a := by
  rw [Query, Question, Format.width_pair, Format.width_pair, Format.width_pair, Format.width_pair,
    Format.width_addr, Format.width_addr, Format.width_bit, mask_eq, letters_eq]
  omega

omit [Field F] in
theorem reply_eq : (Reply A N r s).width = (L).width + 1 + 8 * (2 + d + l) := by
  rw [Reply, Output, Format.width_pair, Format.width_pair Format.bit (.vec 3 _),
    Format.width_addr, Format.width_bit, Format.width_vec, hint_eq]
  omega

omit [Field F] in
private theorem source_eq :
    (Source A).width = 2 ^ m * (1 + 2 ^ d * (2 * m + 2) + 2 ^ h * a) := by
  simp only [Source, Raw, Neighborhood.Rows, Group.Flags, Scheme.format, Format.width_pair,
    Format.width_vec, Format.width_addr]
  rw [Format.width_bit]; ring

omit [Field F] in
private theorem gathered_eq :
    (Gathered A).width = 2 ^ m * (1 + maskWidth d + 2 ^ d * m + 2 ^ h * (Letters A).width) := by
  unfold Gathered
  rw [Format.width_pair, Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec, mask_eq,
    Fmt.width_rows]
  ring

omit [Field F] in
private theorem prepare_eq :
    (ReadyQueries A N r s).width = 2 ^ m * (2 ^ d * m) + 2 ^ (m + l) * 2 ^ h * (Query A N r s).width := by
  rw [ReadyQueries, Queries, Neighborhood.Rows, Format.width_pair, Format.width_vec, Format.width_vec,
    Format.width_addr, Format.width_vec, Format.width_vec, mul_assoc]

omit [Field F] in
private theorem answer_eq :
    (RawReply A N r s).width = 2 ^ m * (2 ^ d * m) + 2 ^ (m + l) * 2 ^ h * (Reply A N r s).width := by
  rw [RawReply, Replies, Neighborhood.Rows, Format.width_pair, Format.width_vec, Format.width_vec,
    Format.width_addr, Format.width_vec, Format.width_vec, mul_assoc]

def hostWork (M₀ D₀ z : ℕ) :=
  28 * (2 ^ D₀ * (M₀ + 2) + 2) + 8 * (1 + 2 ^ D₀ * (2 * M₀ + 2)) + 4 + 4 * (100 + (M₀ + 2 ^ radius D₀)) ^ 60 +
    4 * (1 + maskWidth D₀ + 39 * (2 ^ D₀ * M₀)) + 4 * Install.localCost (2 ^ D₀ + (2 + D₀ + z)) * 2 ^ z * (8 * (M₀ + z + 2) + 2)

def blockWork :=
  28 * (D.scheme.ℓ + D.count + a) + 16 * a + 4 * (Letters A).width +
    2 ^ l * (1 + 137 * (Query A N r s).width + 5 * (Reply A N r s).width +
      8 * Install.localCost (2 ^ d + (2 + d + l)) * (L).width)

theorem command_price (u w v c : ℕ) :
    commandCost A N r s w u v c = 2 ^ m * hostWork m d l + 2 ^ (m + h) * blockWork A N r s +
      3 * Window.readCost m d v c + SpanProgram.cost A.scheme l w (lineBits A) := by
  have hu := (result A N r s u).width
  change _ = 2 ^ (m + l) * (8 * (m + l + 2) + 2 + 2 ^ h * ((L).width + (L).width)) at hu
  have hm : (Neighborhood.Rows m d).width = 2 ^ m * (2 ^ d * m) := by
    rw [Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr]
  have hs : A.scheme.format.width = 2 ^ m * (2 ^ d * m + 2 ^ h * a) := by
    rw [Scheme.format, Fmt.width_rows, Format.width_addr]
  unfold commandCost cost queryCost hostWork blockWork
  rw [source_eq, gathered_eq, prepare_eq, answer_eq, A.width, D.width, hu, hm, hs, readsBound, hint_eq,
    Format.width_vec, Format.width_bit]
  generalize (100 + (m + 2 ^ radius d)) ^ 60 = M
  simp only [pow_add]
  ring

end Unification.OmegaNetworks.Assembly.Restore
end

/-!
# The three parts of the restoration cost

Charge the long addresses per host, the label arithmetic per
occurrence, and the actual boundary transfer per exterior bit.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Coloring Packing Rounds.Contraction

def hostRate (m d l W v : ℕ) :=
  hostWork m d l + 3 * (4000 * (1 + W) * 2 ^ d * (1 + v) +
    4 * 2 ^ d * (100 + (m + d + 3 * m + 1)) ^ 200 + 1100 * 2 ^ d * (m + d + 1) + 1000 * 2 ^ d * m) +
    4 * 2 ^ d * m + 136 * 2 ^ l * (m + l + l) + 4 * 2 ^ l * (8 * (m + l + 2) + 2)

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "d" => D.scheme.d
local notation "n" => lineBits A

def stageCost (u w : ℕ) (a b : Wire) (k t : ℕ) (W : Prices F) :=
  let v := 2 ^ h * (Letters A).width
  commandCost A N r s w u v (W.fee (m + D.scheme.d) v) +
    W.shipment (result A N r s u).format.width m (Attachment.volume a b m) k (m + l) (Attachment.volume a b (m + l)) (h + t) l w (h + lineBits A)

def blockRate (w W : ℕ) :=
  blockWork A N r s +
    3 * ((4000 * (1 + W) + 2100) * 2 ^ d + 1000) * (Letters A).width +
    (1 + 4 * A.ℓ + 137 * (A.ℓ + h) + 13 * (1 + 2 ^ l) * 2 ^ n * (l + w + (h + n))) +
    4 * (1 + 2 ^ l) * (2 ^ (n + l) * (100 + (2 * (h + n) + l + w)) ^ 140 + 35 * (w + 2 ^ l * w + 2 ^ n * (l + 3 * w))) +
    8 * 2 ^ l * (script A.scheme).width

theorem price (u w : ℕ) (W : Prices F) :
    let v := 2 ^ h * (Letters A).width
    commandCost A N r s w u v (W.fee (m + d) v) + 4 * (result A N r s u).format.width ≤
      2 ^ m * hostRate m d l W.W (W.w ^ W.power) + 2 ^ (m + h) * blockRate A N r s w W.W := by
  dsimp only
  have he := (result A N r s u).width
  change _ = 2 ^ (m + l) * (8 * (m + l + 2) + 2 + 2 ^ h * ((script A.scheme).width + (script A.scheme).width)) at he
  rw [command_price, SpanProgram.price, SpanPlan.emit_price, he]
  unfold hostRate blockRate Window.readCost gatherCost Prices.fee
  simp only [pow_add]
  generalize (100 + (m + d + 3 * m + 1)) ^ 200 = C
  generalize (100 + (2 * (h + n) + l + w)) ^ 140 = R
  have pad : 140 * (2 ^ m + 2 ^ m * 2 ^ l) * (w + 2 ^ l * w) ≤ 2 ^ h * (140 * (2 ^ m + 2 ^ m * 2 ^ l) * (w + 2 ^ l * w)) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  ring_nf at pad ⊢
  omega

end Unification.OmegaNetworks.Assembly.Restore
end

/-! # Uniform parameters for the cost of restoring an attached core -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Packing Rounds.Contraction

structure Measure where
  F : Type
  [field : Field F]
  D : Template F
  A : Attachment D
  N : ℕ
  r : ℕ
  s : ℕ
  c : Prices F
  w : ℕ
  fst : ℕ
  snd : ℕ

attribute [instance] Measure.field

namespace Measure
open BatchDescent.Phase

variable (i : Measure)
abbrev m := i.D.scheme.m
abbrev d := i.D.scheme.d
abbrev h := i.D.scheme.h
abbrev n := lineBits i.A
abbrev l := bits i.r i.s (Tether.width i.N i.r i.s)

/-- Only the side lengths and the field-independent price multiplier
occur in the coefficient of the number of exterior bits. -/
def outer := 1000 + i.c.W + i.fst + (i.h + i.snd) + i.l + i.w + (i.h + i.n)
def short := i.outer + (i.A.ℓ + i.D.scheme.ℓ + i.D.count) +
  2 ^ i.d + 2 ^ i.n + 2 ^ i.l + Install.localCost (2 ^ i.d + (2 + i.d + i.l))
def long := i.short + i.m + (i.m + i.l) + i.c.w + i.c.w ^ i.c.power

theorem two : 2 ≤ i.outer := by unfold outer; omega
theorem small : i.outer ≤ i.short := by
  unfold short
  have h₁ := Nat.zero_le (2 ^ i.d)
  have h₂ := Nat.zero_le (2 ^ i.l)
  have h₃ := Nat.zero_le (2 ^ i.n)
  omega
theorem large : i.short ≤ i.long := by
  unfold long
  have := Nat.zero_le (i.c.w ^ i.c.power)
  omega
theorem short_two : 2 ≤ i.short := i.two.trans i.small
theorem long_two : 2 ≤ i.long := i.short_two.trans i.large

abbrev Fast (f : Measure → ℕ) := Poly short f
abbrev Slow (f : Measure → ℕ) := Poly long f

variable {f : Measure → ℕ}

theorem Fast.slow (h : Fast f) : Slow f := h.grow large
theorem constant (c : ℕ) : Fast (fun _ => c) := Poly.const short_two c
theorem small_num (h : ∀ i, f i ≤ i.outer) : Fast f := Poly.of_le short_two (fun i => (h i).trans i.small)
theorem priceW : Fast (fun i => i.c.W) := small_num fun i => by unfold outer; omega
theorem codeBits : Fast w := small_num fun i => by unfold outer; omega
theorem height : Fast h := small_num fun i => by unfold outer; omega
theorem names : Fast n := small_num fun i => by unfold outer; omega
theorem seats : Fast (fun i => i.A.k) := names.mono fun i => by unfold n lineBits; omega
theorem spans : Fast (fun i => i.A.e) := names.mono fun i => by unfold n lineBits; omega
theorem hardware : Fast l := small_num fun i => by unfold outer; omega

private theorem terms : 0 ≤ 2 ^ i.d ∧ 0 ≤ 2 ^ i.n ∧ 0 ≤ 2 ^ i.l := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
theorem branches : Fast (fun i => 2 ^ i.d) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem degree : Fast d := branches.of_exp
theorem lines : Fast (fun i => 2 ^ i.n) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem copies : Fast (fun i => 2 ^ i.l) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem control : Fast (fun i => Install.localCost (2 ^ i.d + (2 + i.d + i.l))) :=
  Poly.of_le short_two fun _ => Nat.le_add_left ..
theorem labels : Fast (fun i => i.A.ℓ + i.D.scheme.ℓ + i.D.count) :=
  Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem label : Fast (fun i => i.A.ℓ) := labels.mono fun i => by omega
theorem hosts : Slow m := Poly.of_le long_two fun i => by unfold long; have := Nat.zero_le (i.c.w ^ i.c.power); omega
theorem padding : Slow (fun i => i.c.w ^ i.c.power) := Poly.of_le long_two fun _ => Nat.le_add_left ..

end Measure
end Unification.OmegaNetworks.Assembly.Restore
end

/-! # Uniform polynomial overhead of short records and long addresses -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Measure
open BatchDescent.Phase
open Coloring

private theorem circle : Fast (fun i => 2 ^ radius i.d) := by
  have h := (Poly.exp_add (g := fun _ => 1) branches (constant 2)).pow 2
  simpa only [radius, pow_mul] using h

private theorem mask : Fast (fun i => maskWidth i.d) := circle.mul (circle.add (branches.mul (constant 2)))

theorem script_size : Fast (fun i => (script i.A.scheme).width) := by
  have w : Fast (fun i => 2 ^ (1 + i.A.e)) := lines.mono fun i =>
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have h := (constant 1).add ((label.add seats).add (w.mul
    ((constant 1).add ((constant 1).add ((constant 3).add ((constant 1).add spans))))))
  exact h.mono (fun i => (script_width _).le)

private theorem question : Fast (fun i => (Query i.A i.N i.r i.s).width) :=
  ((((height.add hardware).add (constant 1)).add mask).add (circle.mul label)).mono (fun _ => (query_eq ..).le)

private theorem reply : Fast (fun i => (Reply i.A i.N i.r i.s).width) :=
  ((script_size.add (constant 1)).add ((constant 8).mul (((constant 2).add degree).add hardware))).mono
    (fun _ => (reply_eq ..).le)

private theorem letters : Fast (fun i => (Letters i.A).width) :=
  (circle.mul label).mono fun _ => (letters_eq ..).le

private theorem coordinates : Fast (fun i => i.l + i.w + (i.h + i.n)) := (hardware.add codeBits).add (height.add names)

theorem gates : Fast (fun i => gateWidth i.A i.N i.r i.s + commandSize i.A i.N i.r i.s i.w +
    2 * (script i.A.scheme).width) := by
  have q := (label.add height).add ((((constant 1).add copies).mul lines).mul coordinates)
  have mount : Fast (fun i => commandSize i.A i.N i.r i.s i.w) :=
    q.mono fun _ => (SpanProgram.size_eq ..).le
  exact ((question.add reply).add mount).add ((constant 2).mul script_size)

private theorem work : Fast (fun i => blockWork i.A i.N i.r i.s) := by
  have lp : Fast (fun i => i.D.scheme.ℓ + i.D.count + i.A.ℓ) := labels.mono fun _ => by omega
  have x := (((constant 28).mul lp).add ((constant 16).mul label)).add ((constant 4).mul letters)
  have y := ((constant 1).add ((constant 137).mul question)).add ((constant 5).mul reply)
  exact x.add (copies.mul (y.add (((constant 8).mul control).mul script_size)))

theorem blocks : Fast (fun i => blockRate i.A i.N i.r i.s i.w i.c.W) := by
  have C := constant
  have x := (((C 4000).mul ((C 1).add priceW)).add (C 2100)).mul branches
  have x := ((C 3).mul (x.add (C 1000))).mul letters
  have per := ((C 1).add ((C 4).mul label)).add ((C 137).mul (label.add height))
  have y := per.add ((((C 13).mul ((C 1).add copies)).mul lines).mul coordinates)
  have pow := ((C 100).add ((((C 2).mul (height.add names)).add hardware).add codeBits)).pow 140
  have body := (codeBits.add (copies.mul codeBits)).add (lines.mul (hardware.add ((C 3).mul codeBits)))
  have t := ((C 4).mul ((C 1).add copies)).mul (((lines.exp_add copies).mul pow).add ((C 35).mul body))
  exact (((work.add x).add y).add t).add (((C 8).mul copies).mul script_size)

private theorem skeleton : Slow (fun i => hostWork i.m i.d i.l) := by
  have C n := (constant n).slow
  have D := branches.slow
  have a := (C 28).mul ((D.mul (hosts.add (C 2))).add (C 2))
  have b := (C 8).mul ((C 1).add (D.mul (((C 2).mul hosts).add (C 2))))
  have c := (C 4).mul (((C 100).add (hosts.add circle.slow)).pow 60)
  have d := (C 4).mul (((C 1).add mask.slow).add ((C 39).mul (D.mul hosts)))
  have e := (((C 4).mul control.slow).mul copies.slow).mul
    (((C 8).mul ((hosts.add hardware.slow).add (C 2))).add (C 2))
  exact ((((a.add b).add (C 4)).add c).add d).add e

theorem addresses : Slow (fun i => hostRate i.m i.d i.l i.c.W (i.c.w ^ i.c.power)) := by
  have C n := (constant n).slow
  have D := branches.slow
  have M := hosts.add degree.slow
  have a := (((C 4000).mul ((C 1).add priceW.slow)).mul D).mul ((C 1).add padding)
  have b := ((C 4).mul D).mul (((C 100).add ((M.add ((C 3).mul hosts)).add (C 1))).pow 200)
  have c := ((C 1100).mul D).mul (M.add (C 1))
  have t := (C 3).mul (((a.add b).add c).add (((C 1000).mul D).mul hosts))
  have size := hosts.add hardware.slow
  have s := ((C 136).mul copies.slow).mul (size.add hardware.slow)
  have tail := ((C 4).mul copies.slow).mul (((C 8).mul (size.add (C 2))).add (C 2))
  exact (((skeleton.add t).add (((C 4).mul D).mul hosts)).add s).add tail

end Unification.OmegaNetworks.Assembly.Restore.Measure
end

/-! # Uniform gate and network bounds for degree restoration -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore.Measure
open BatchDescent.Phase Rounds.Contraction

variable (i : Measure)

private def host (j : ℕ) :=
  hostRate i.m i.d i.l i.c.W (i.c.w ^ i.c.power) + (1 + 2 ^ i.l) * 2 ^ i.l * i.long ^ j + (1 + 2 ^ i.l) * i.outer ^ j

private def block (j : ℕ) :=
  blockRate i.A i.N i.r i.s i.w i.c.W + (1 + 2 ^ i.l) * 2 ^ i.l * 2 ^ i.n * i.outer ^ j

private theorem certificate : ∃ j, ∀ (i : Measure) u a b,
    stageCost i.A i.N i.r i.s u i.w a b i.fst i.snd i.c ≤
      2 ^ i.m * i.host j + 2 ^ (i.m + i.h) * i.block j + (wd a + wd b) * (2 * i.outer ^ j) := by
  obtain ⟨j, hj⟩ := Prices.shipment_bound
  refine ⟨j, fun i u a b => ?_⟩
  let n := (result i.A i.N i.r i.s u).format.width
  let B := Attachment.volume a b
  let S := i.outer
  let T := S + i.m + (i.m + i.l) + i.c.w + i.c.w ^ i.c.power
  have he := hj i.F i.c n i.m (B i.m) i.fst (i.m + i.l) (B (i.m + i.l)) (i.h + i.snd) i.l i.w (i.h + i.n)
  let N := (2 ^ i.m + 2 ^ (i.m + i.l)) * 2 ^ i.l
  have h : i.c.shipment n i.m (B i.m) i.fst (i.m + i.l) (B (i.m + i.l)) (i.h + i.snd) i.l i.w (i.h + i.n) ≤
      4 * n + N * (i.long ^ j + 2 ^ (i.h + i.n) * S ^ j) + (B i.m + B (i.m + i.l)) * S ^ j := by
    refine he.trans ?_
    change 4 * n + N * (T ^ j + 2 ^ (i.h + i.n) * S ^ j) + (B i.m + B (i.m + i.l)) * S ^ j ≤ _
    have : T ≤ i.long := by unfold T S long; gcongr; exact i.small
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.pow_le_pow_left this _) _)) _) _
  have cost := price i.A i.N i.r i.s u i.w i.c
  unfold stageCost
  dsimp only
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← add_assoc, ← add_assoc]
  refine (Nat.add_le_add_right (Nat.add_le_add_right cost _) _).trans_eq ?_
  unfold N B S host block Attachment.volume
  simp only [pow_add]
  ring

private theorem bounds (j : ℕ) : Slow (fun i => i.host j) ∧ Fast (fun i => i.block j) := by
  have n := (constant 1).add copies
  have m := n.mul copies
  have f : Fast outer := Poly.of_le short_two small
  have s : Slow long := Poly.of_le long_two fun _ => le_rfl
  have hh : Slow (fun i => i.host j) := by
    have hn : Slow _ := Fast.slow n
    have hm : Slow _ := Fast.slow m
    exact (addresses.add (hm.mul (s.pow j))).add (hn.mul (f.slow.pow j))
  exact ⟨hh, blocks.add ((m.mul lines).mul (f.pow j))⟩

theorem bound : ∃ K : ℕ, ∀ (i : Measure) (u : ℕ) (a b : Wire),
    gateWidth i.A i.N i.r i.s + commandSize i.A i.N i.r i.s i.w + 2 * (script i.A.scheme).width ≤ i.short ^ K ∧
    stageCost i.A i.N i.r i.s u i.w a b i.fst i.snd i.c ≤
      2 ^ i.m * i.long ^ K + 2 ^ (i.m + i.h) * i.short ^ K + (wd a + wd b) * i.outer ^ K := by
  obtain ⟨j, hj⟩ := certificate
  obtain ⟨f, hf⟩ := gates.bound
  obtain ⟨t, ht⟩ := (bounds j).1.bound
  obtain ⟨s, hs⟩ := (bounds j).2.bound
  refine ⟨f + t + s + j + 1, fun i u a b => ?_⟩
  have hl := i.long_two
  have hb := i.short_two
  have he := i.two
  refine ⟨(hf i).trans (Nat.pow_le_pow_right (by omega) (by omega)), (hj i u a b).trans ?_⟩
  gcongr
  · exact (ht i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (hs i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · calc
      _ ≤ i.outer ^ (j + 1) := by rw [pow_succ']; gcongr
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end Unification.OmegaNetworks.Assembly.Restore.Measure
end

/-! # Composing the restoration controller and the payload network -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Restore
open Coloring Packing Rounds.Contraction

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
  (N r s u w : ℕ) (a b : Wire) (k t : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "vol" => Attachment.volume a b
local notation "O" => result A N r s u

abbrev channels (_ : Attachment D) (N r s : ℕ) (a b : Wire) (k t : ℕ) :=
  let p := bits r s (Tether.width N r s)
  PeerLayout.S D.scheme.m (Attachment.volume a b D.scheme.m) k
    (D.scheme.m + p) (Attachment.volume a b (D.scheme.m + p)) (D.scheme.h + t) (2 ^ p)

theorem Data.moves (X : Data A N r s u a b) (hk : k < w) (ht : h + t < w)
    (hx : A.scheme.Fits (A.rows X.raw) (vol m) k)
    (hy : (O).scheme.Fits X.frame.1 (vol (m + l)) (h + t)) (i : Val a) (j : Val b) (v : (Attachment.payload a b (h + t) (m + l)).obj) :
    (channels A N r s a b k t).Carries (Payload.Script.decode le_rfl (commands A N r s w X.raw))
        (A.scheme.store _ hx (X.p.exterior i j)) v ↔
      (O).scheme.store _ hy (X.pres.pres.exterior i j) = v := by
  have e := (X.certifies hx hk).supplies hx hy hk ht
  simp only [Equiv.symm_apply_apply] at e
  exact e.carries i j v

variable {A N r s u w a b k t}
private theorem Data.fitted (X : Data A N r s u a b) (hi : ∀ z, X.board.diagram.arity z ≤ 2 ^ t) :
    (O).scheme.Fits X.frame.1 (vol (m + l)) (h + t) := X.pres.fits hi

private theorem issue {J : Type 1} (xs : J → Data A N r s u a b)
    (src : J → (Attachment.payload a b k m).obj)
    (dst : J → (Attachment.payload a b (h + t) (m + l)).obj)
    (hok : ∀ z v, (channels A N r s a b k t).Carries
      (Payload.Script.decode le_rfl (commands A N r s w (xs z).raw)) (src z) v ↔ dst z = v)
    (W : Prices F) (hm : 1 ≤ m) (hd : m + D.scheme.d ≤ W.w)
    (hc : 2 ^ l * ((max k (h + t) + 1) * (2 ^ m + 2 ^ (m + l))) < 2 ^ W.w) :
    ∃ gate : Table F, ∀ {U : ℕ} {K : Set (Table F)}, 3 ≤ U →
      gate ∈ K → (program A N r s w).gate ∈ K → gateWidth A N r s ≤ U → commandSize A N r s w ≤ U →
      Computes F U K (A.format.pair (Attachment.payload a b k m))
        ((O).format.pair (Attachment.payload a b (h + t) (m + l))) (fun z => ((xs z).raw, src z))
        (fun z => ((xs z).frame, dst z)) (fun _ => 1) (stageCost A N r s u w a b k t W) := by
  obtain ⟨gate, hg⟩ := joint (A := A) (N := N) (r := r) (s := s) (u := u) (w := w) (a := a) (b := b)
  refine ⟨gate, ?_⟩
  intro U K hu h₁ h₂ hw hw'
  have ha := W.access (L := K) hu (hm.trans (Nat.le_add_right ..)) hd (2 ^ h * (Letters A).width)
  have ctrl := (hg hu h₁ h₂ hw hw' ha le_rfl).restrict xs
  have done := W.ship (X := A.format) (Y := (O).format)
    (y := fun i : J => (xs i).frame) (cmd := fun i : J => commands A N r s w (xs i).raw)
    (f := src) (g := dst) (V := vol m) (V' := vol (m + l)) hu hm (hm.trans (Nat.le_add_right ..)) hc ctrl hok
  exact done

variable (P : A.Data a b u → Prop)
abbrev Input (k : ℕ) := {X : A.Data a b u // P X ∧ X.Fits k}

variable (R : ∀ X : Input P k, Feasible X.val N r s)
  (cap : ∀ (i : Input P k) (v : (R i).data.board.diagram.V), (R i).data.board.diagram.arity v ≤ 2 ^ t)
abbrev unmerged : Rounds.Layer F a b := rawLayer (A := A) (u := u) (fun i : Input P k => Feasible.data (R i)) t cap
local notation "C" => channels A N r s a b k t

theorem stage (W : Prices F) (hm : 1 ≤ m) (hd : m + D.scheme.d ≤ W.w)
    (hc : 2 ^ l * ((max k (h + t) + 1) * (2 ^ m + 2 ^ (m + l))) < 2 ^ W.w)
    (hk : k < w) (ht : h + t < w) :
    ∃ gate : Table F, ∀ {U : ℕ} {K : Set (Table F)}, 3 ≤ U →
      gate ∈ K → (program A N r s w).gate ∈ K → gateWidth A N r s ≤ U → commandSize A N r s w ≤ U →
      Transforms F U K (A.frame a b u k P) (unmerged P R cap).snapshot (stageCost A N r s u w a b k t W) := by
  let J := Input P k × Val a × Val b
  let X (z : J) := (R z.1).data
  have hx (z : J) : A.scheme.Fits (A.rows (X z).raw) (vol m) k := z.1.property.2
  have hy (z : J) : (O).scheme.Fits (X z).frame.1 (vol (m + l)) (h + t) := (X z).fitted (cap z.1)
  let src (z : J) := A.scheme.store _ (hx z) ((X z).p.exterior z.2.1 z.2.2)
  let dst (z : J) := (O).scheme.store _ (hy z) ((X z).pres.pres.exterior z.2.1 z.2.2)
  have hok (z : J) (v : (Attachment.payload a b (h + t) (m + l)).obj) :
      (C).Carries (Payload.Script.decode le_rfl (commands A N r s w (X z).raw)) (src z) v ↔ dst z = v :=
    Data.moves A N r s u w a b k t (X z) hk ht (hx z) (hy z) z.2.1 z.2.2 v
  obtain ⟨gate, hg⟩ := issue X src dst hok W hm hd hc
  refine ⟨gate, fun hu h₁ h₂ hw hw' => ?_⟩
  have run := hg hu h₁ h₂ hw hw'
  exact Transforms.deterministic (X := A.frame a b u k P) (Y := (unmerged P R cap).snapshot) id
    (fun i => (R i).data.route.eval.symm) run

end Unification.OmegaNetworks.Assembly.Restore
end
