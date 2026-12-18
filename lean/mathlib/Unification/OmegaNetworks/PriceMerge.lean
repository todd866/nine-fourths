-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceLabels

open Unification.OmegaNetworks.Compression.Rounds

/-! # Attaching the frozen border to the elected reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (R : Rotor F Y w) (hc : 1 ≤ κ)
    (cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w)
local notation "X" => (frame A L u z payload Δ C P)
local notation "b" => book T u t z B
local notation "M" => meter L t z B
local notation "N" => raw R T L u t z Δ C B r

abbrev Choice := History.Reset.Setup.Selection (poll h s hC hk) R (fun q => fits h s hC hk q R hc cost)
  (board h s hC hk) b M (Nat.sub_le T.scheme.h r)

def choose : Choice h s hC hk R hc cost :=
  History.Reset.Setup.select (poll h s hC hk) R (fun q => fits h s hC hk q R hc cost)
    (board h s hC hk) b M (Nat.sub_le T.scheme.h r) (fun q => room h s hC hk q R hc cost)

namespace Choice
variable {h s hC hk R hc cost} (E : Choice h s hC hk R hc cost) (q : (frame A L u z payload Δ C P).state)
local notation "U" => poll h s hC hk q
local notation "hf" => fits h s hC hk q R hc cost
local notation "G" => History.Reset.Setup.graph U R hf
local notation "g" => E.graph q
local notation "S" => E.layout q

theorem valid : (b).Ready S (g).1 :=
  ready h s hC hk q R hc cost S (g).1 (History.Reset.Setup.hop S g (E.describes q))

abbrev query : A.Query N (slots A r) 0 := History.Reset.Setup.query A M S g q.val.raw

abbrev posted : (N).Encodes (E.query q).fresh G := History.Reset.Setup.outputEncodes M S g (E.valid q) (E.placed q).block (E.describes q)
  (Reset.valid h s hC hk q R hc cost)

end Choice
end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Budgets for selecting, printing and attaching a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing History.Reset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y w : ℕ} {T : Template F}
    (R : Rotor F Y w) (A : Attachment T) (L : BorderLimit F x y)
    (u t z Δ C B r : ℕ) (p : Prices F)

local notation "a" => (T.scheme.h - r)
local notation "k" => Nat.clog 2 (T.scheme.h + 1)
local notation "n" => (T.scheme.h - (T.scheme.h - r) + 8)
local notation "j" => History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))
local notation "Y₀" => raw R T L u t z Δ C B r
local notation "Y₁" => next R T L u t z Δ C B r
local notation "s" => slots A r

def width := Template.Mix.arity T k (indices T Δ z B) + Tile.attachedWidth T Y₀ A k n j s +
  2 * (Y₀).scheme.ℓ + A.rebuildWidth Y₁ s 0

def setupCost := 40 * A.format.width + Template.Mix.cost T k (indices T Δ z B) (T.scheme.h - t - a)
def decideCost := Tile.attachedCost T Y₀ A k n j s (p.fee (T.scheme.m + T.scheme.d) (Tile.volume T Y₀ k n))
def controlCost := setupCost A t z Δ B r + decideCost R A L u t z Δ C B r p + A.sweepCost Y₀ s 0

def rebuildCost :=
  let v := 2 ^ T.scheme.d * T.scheme.m + 2 ^ T.scheme.h * A.ℓ
  let v' := (Attachment.Inspect.Packet T.scheme.m T.scheme.d 0 a (A.bundle Y₁ s 0)).width
  A.rebuildCost Y₁ s 0 v (p.fee (T.scheme.m + T.scheme.d) v) v' (p.fee ((Y₁).scheme.m + (Y₁).scheme.d) v')

def params (P : Bound) : Template.Mix.Params :=
  ⟨a, u, Δ, C, denominator L, Template.Encodes.margin Δ, (2 : ℝ) ^ t * P.load⟩

def labels (P : Bound) (gates : Finset (Table F)) :=
  insert (BatchDescent.Snapshot.sweepTable Y₀) (insert (A.rebuildGate Y₁ s 0 0)
    (gates ∪ Template.Mix.keys T k (indices T Δ z B) (params (T := T) L u t Δ C r P)))

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Attaching the frozen border to the elected reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (R : Rotor F Y w) (hc : 1 ≤ κ)
    (cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w)
local notation "X" => (frame A L u z payload Δ C P)
local notation "b" => book T u t z B
local notation "M" => meter L t z B
local notation "N" => raw R T L u t z Δ C B r

namespace Choice
variable {h s hC hk R hc cost} (E : Choice h s hC hk R hc cost) (q : (frame A L u z payload Δ C P).state)
local notation "U" => poll h s hC hk q
local notation "hf" => fits h s hC hk q R hc cost
local notation "G" => History.Reset.Setup.graph U R hf
local notation "g" => E.graph q
local notation "S" => E.layout q

local notation "Z" => E.query q
local notation "e" => E.posted q

theorem active : Attachment.Relocation.WriteActive e (Z).active :=
  History.Reset.Setup.query_active A M S g q.val.raw e rfl

theorem moves : (Z).R.Moves q.val.q e (History.Reset.Setup.resetSlot A U q.val.q.slot) :=
  (E.placed q).moves A M q.val.q e rfl rfl

theorem agrees : (Z).M.Agrees q.val.q.core.post.toPresentation (e).post.toPresentation :=
  (S).move_agrees (E.valid q).lengths (E.valid q).agrees _ (E.placed q).parent

def result := (Z).apply (E.moves q) (E.active q) (E.agrees q) (show (N).full = true from h.full)

theorem fits : (E.result q).Fits payload :=
  (Z).fits (E.moves q) (E.active q) (E.agrees q) (show (N).full = true from h.full) q.property.2

theorem spare : A.Sparse (N).sweep (slots A r) (copies t B) (E.result q).raw := by
  obtain ⟨δ, hδ, hl, hb⟩ := charges h q (gain t) G (estimates h s hC hk q R hc cost).2.1.2.2
  exact (Z).spare (E.moves q) (E.active q) (E.agrees q) (show (N).full = true from h.full) hδ hl hb

theorem exterior (l : Unification.OmegaNetworks.slots x ⊕ Unification.OmegaNetworks.slots y) :
    let j := ((E.result q).q.pres.boundary l).val
    let old := (q.val.q.pres.boundary l).val
    (Z).sweep.R.kept q.val.raw j.1.1 = some old.1.1 ∧ j.1.2 = A.outer (N).sweep old.1.2 ∧ j.2.val = old.2.val :=
  by unfold result; apply Attachment.Query.exterior

end Choice
end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # One reset writer shared by all states of the attached network -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset.Choice
open Assembly Packing History.Reset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    {h : Input A L P p r 1 u u z payload d B K H σ} {s : Slice Δ Y w t}
    {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)
local notation "X" => (frame A L u z payload Δ C P)
local notation "k" => Nat.clog 2 (T.scheme.h + 1)
local notation "n" => (T.scheme.h - (T.scheme.h - r) + 8)
local notation "j" => History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))
local notation "N" => raw R T L u t z Δ C B r
local notation "M" => meter L t z B
local notation "Tapes" => (fun i : (frame A L u z payload Δ C P).state => Board.tape (board h s hC hk i))

theorem selected : Tile.Local T N k n j (Nat.sub_le ..) rfl Tapes
    (fun i => ((E.query i).fresh, (E.query i).M.commands)) := by
  exact E.fields (by have := s.core; omega) (by simp [h.full])
    (fun i => i.property.1.neutral) (fun i => E.valid i)

theorem attached : Tile.QueryLocal T N A k n j (slots A r) (Nat.sub_le ..) rfl Tapes E.query := by
  intro q q' v v' i i' eq
  exact Board.query_eq A M (E.placed q) (E.placed q') (by omega)
    (by have := s.core; omega) (by simp [h.full]) eq q.val.raw q'.val.raw
    (E.selected q q' v v' i i' eq)

theorem local_net :
    ∃ gates : Finset (Table F), gates.card ≤ 3 ∧
      (∀ f ∈ gates, Processor.arity f ≤ Tile.attachedWidth T N A k n j (slots A r)) ∧
      ∀ {v m : ℕ} {W : Set (Table F)}, 3 ≤ v → Tile.attachedWidth T N A k n j (slots A r) ≤ v →
        (∀ f ∈ gates, f ∈ W) → Access F v W (T.scheme.m + T.scheme.d) (Tile.volume T N k n) m →
        Computes F v W (A.format.pair (Tile.pair T k)) (A.Requests N (slots A r) 0)
          (fun i : (X).state => (i.val.raw, (board h s hC hk i).tape))
          (fun i => (E.query i).requests) (fun _ => 1) (Tile.attachedCost T N A k n j (slots A r) m) := by
  exact Tile.attached_net T N A k n j (slots A r) (Nat.sub_le ..) rfl Tapes E.query E.headers
    E.selected E.control (fun i => E.build i) E.attached (fun i => i.val.q.core.reciprocal) (by omega)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset.Choice
end

/-! # Width, degree and evaluation of the reattached reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Query
open Packing Coloring
variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D}
  {k m u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v}
  {Z : Border F T a b x y} (q : A.Query Y k m)
  {old : A.Encloses q.old G Z} {fresh : Y.Encodes q.fresh H} {slot : T → B k}
  (h : q.R.Moves old fresh slot) (ok : Relocation.WriteActive fresh q.active)
  (move : q.M.Agrees old.core.post.toPresentation fresh.post.toPresentation) (full : Y.full = true)

theorem apply_eq (he : ∀ i j, H.diagram.eval i j = G.diagram.eval i j) (i : Val a) (j : Val b) :
    (Z.attach G.diagram).eval i j = q.sweep_weight * (q.apply h ok move full).diagram.eval i j := by
  refine Eq.trans ?_ (Z.attach_factor fresh.post.toPresentation i j)
  rw [Z.eval_attach, Z.eval_attach]
  simp only [he]

end Unification.OmegaNetworks.Compression.Assembly.Attachment.Query

namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset.Choice
open Assembly Packing
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    {h : Input A L P p r 1 u u z payload d B K H σ} {s : Slice Δ Y w t}
    {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost) (q : (frame A L u z payload Δ C P).state)
local notation "U" => poll h s hC hk q
local notation "hf" => Reset.fits h s hC hk q R hc cost
local notation "Q" => History.Reset.Setup.result U R hf
local notation "G" => History.Reset.Setup.graph U R hf
local notation "N" => raw R T L u t z Δ C B r
local notation "Z" => A.transport (Template.sweep N) (slots A r)

theorem eval (v : Val x) (j : Val y) :
    q.val.diagram.eval v j = (E.query q).sweep_weight * (E.result q).diagram.eval v j := by
  unfold result
  apply Attachment.Query.apply_eq
  exact (estimates h s hC hk q R hc cost).1

set_option maxHeartbeats 750000 in
theorem preserved (hg : gain t ≤ K) :
    Ready Z L z 3 (C ^ (900 + Y + 1)) (after L P K (2 * resetWidth κ w) (2 * resetWidth κ w) σ) (E.result q) := by
  obtain ⟨_, bounds, width, moves, mass⟩ := estimates h s hC hk q R hc cost
  have ha := q.property.1
  unfold result
  refine moved_ready q.val (E.query q) G q.val.q (E.posted q) _
    (E.moves q) (E.active q) (E.agrees q) (show (N).full = true from h.full) ha
    ⟨((Q).owner (Classical.choice ha.live, 0)).2⟩ ?_ ?_ moves ⟨bounds.1, ?_, ?_⟩ width mass
  · intro _ j eq
    exact j.property (Prod.ext ((Q).support j.val).1 eq)
  · exact (E.valid q).floor ha.span
  · exact fun j => (bounds.2.1 j).trans (Reduction.degree_reset (s.core.trans hC))
  · intro v j
    change (G).load v j ≤ (K : ℝ) * P.load
    exact (bounds.2.2 v j).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) ((Nat.cast_nonneg _).trans h.load))

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset.Choice
end

/-! # Selecting the mixer while retaining the old border labels -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ : ℝ}
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (R : Rotor F Y w) (gates : Finset (Table F))
local notation "X" => (frame A L u z payload Δ C P)
local notation "k" => Nat.clog 2 (T.scheme.h + 1)
local notation "keys" => labels R A L u t z Δ C B r P gates
local notation "D" => indices T Δ z B
local notation "Z" => params (T := T) L u t Δ C r P
local notation "N" => raw R T L u t z Δ C B r

theorem few (hg : gates.card ≤ 3) : (keys).card ≤ 17 := by
  unfold labels
  iterate 2
    apply (Finset.card_insert_le ..).trans
    apply Nat.add_le_add_right
  exact (Finset.card_union_le ..).trans (Nat.add_le_add hg (Template.Mix.few T k D Z))

theorem start {v : ℕ} (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v) :
    Computes F v keys A.format (A.format.pair (History.Reset.Tile.pair T k))
      (fun i : (X).state => i.val.raw) (fun i => (i.val.raw, (board h s hC hk i).tape))
      (fun _ => 1) (setupCost A t z Δ B r) := by
  let L' : Set (Table F) := keys
  have hk' : T.scheme.h < 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
  have hkeys : (Template.Mix.keys T k D Z : Set (Table F)) ⊆ L' :=
    fun _ hj => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))
  have hf : Template.Mix.arity T k D ≤ v := by unfold width at hw; omega
  have select : Circuit F A.format T.format Prod.fst (A.format.width + 2 * T.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have init := (Map.circuit hu select).comp (Template.Mix.prepare_net T k D Z hf hkeys t hk')
  let data := fun i : (X).state => i.val.raw
  have pre := Computes.of_map (x := data) (y := fun i => (board h s hC hk i).tape) init (fun _ => rfl)
  have cp := Computes.of_map (x := data) (Map.circuit (L := L') hu (Circuit.id F A.format)) (fun _ => rfl)
  have net := cp.pair hu pre
  simp only [one_mul] at net
  refine net.mono ?_
  have ha : T.format.width ≤ A.format.width := by rw [Attachment.width]; exact Nat.le_add_right ..
  change _ + (_ + (_ + Template.Mix.cost T k D (T.scheme.h - t - (T.scheme.h - r)))) ≤ _
  unfold setupCost
  omega

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Combining the shared reset dictionaries and withdrawing scalar factors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset.Choice
open Assembly Packing Coloring History.Reset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    {h : Input A L P p r 1 u u z payload d B K H σ} {s : Slice Δ Y w t}
    {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)

local notation "X" => (frame A L u z payload Δ C P)
local notation "k" => Nat.clog 2 (T.scheme.h + 1)
local notation "n" => (T.scheme.h - (T.scheme.h - r) + 8)
local notation "j" => History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))
local notation "N" => raw R T L u t z Δ C B r
local notation "N'" => next R T L u t z Δ C B r
local notation "s'" => slots A r

theorem device {v : ℕ} (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v)
    (lo : 1 ≤ T.scheme.m) (hi : T.scheme.m + T.scheme.d ≤ p.w) :
    ∃ W : Finset (Table F), W.card ≤ 17 ∧ A.rebuildGate N' s' 0 0 ∈ W ∧
      Computes F v W A.format (A.Requests N' s' 0)
        (fun i : (X).state => i.val.raw) (fun i => (E.query i).sweep.requests)
        (fun i => (E.query i).sweep_weight) (controlCost R A L u t z Δ C B r p) := by
  obtain ⟨gates, card, _, net⟩ := E.local_net
  let keys := labels R A L u t z Δ C B r P gates
  have hpre := start h s hC hk R gates hu hw
  have ha : Tile.attachedWidth T N A k n j s' ≤ v := by unfold width at hw; omega
  have hs : 2 * (N).scheme.ℓ ≤ v := by unfold width at hw; omega
  have small (f) (hf : f ∈ gates) : f ∈ (keys : Set _) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hf))
  have ready := net hu ha small (p.access hu (lo.trans (Nat.le_add_right ..)) hi _)
  have sweep := Attachment.Query.sweep_net (L := (keys : Set (Table F))) E.query hu hs
    (Finset.mem_insert_self ..)
  have run := (hpre.comp ready).comp sweep
  simp only [one_mul] at run
  exact ⟨keys, few R gates card, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), run⟩

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset.Choice
end

/-! # Reattaching old records to the selected reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing Coloring History.Reset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}

def supplyCost (R : Rotor F Y w) (A : Attachment T) (L : BorderLimit F x y)
    (u t z Δ C B r : ℕ) (p : Prices F) :=
  let N := next R T L u t z Δ C B r
  controlCost R A L u t z Δ C B r p + 24 * (A.Requests N (slots A r) 0).width +
    rebuildCost R A L u t z Δ C B r p

namespace Choice
variable [NeZero Y] [NeZero w] {h : Input A L P p r 1 u u z payload d B K H σ}
    {s : Slice Δ Y w t} {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)

local notation "X" => (frame A L u z payload Δ C P)
local notation "shift" => History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))
local notation "N" => next R T L u t z Δ C B r
local notation "s'" => slots A r
local notation "V" => A.Requests N s' 0
local notation "U" => A.transport N s'
local notation "Wiring" => Format.pair V (Attachment.format U)

abbrev swept (i : (X).state) := (E.query i).sweep

theorem rebuild {v : ℕ} {W : Set (Table F)}
    (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v)
    (lo : 1 ≤ T.scheme.m) (hi : T.scheme.m + T.scheme.d ≤ p.w) (end' : (N).scheme.m + (N).scheme.d ≤ p.w)
    (allow : A.rebuildGate N s' 0 0 ∈ W) :
    Computes F v W V (U).format (fun i => (E.swept i).requests) (fun i => (E.swept i).result)
      (fun _ => 1) (rebuildCost R A L u t z Δ C B r p) := by
  have first := lo.trans (Nat.le_add_right _ T.scheme.d)
  have last : 1 ≤ (N).scheme.m + (N).scheme.d :=
    (lo.trans (Nat.le_add_right _ shift)).trans (Nat.le_add_right ..)
  exact Attachment.Query.rebuild_net hu (Nat.sub_le ..)
    (p.access hu first hi _) le_rfl (p.access hu last end' _) le_rfl
    (Setup.parent T shift) (fun _ => none) E.swept 0 (fun _ _ _ => rfl)
    (fun i => i.val.q.core.reciprocal) (fun i => (E.posted i).reciprocal)
    (fun _ _ => rfl) ((Nat.le_add_left ..).trans hw) allow

def pending (i : (X).state) : (Wiring).obj := ((E.swept i).requests, (E.swept i).result)

theorem supply {v : ℕ} (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v)
    (lo : 1 ≤ T.scheme.m) (hi : T.scheme.m + T.scheme.d ≤ p.w) (end' : (N).scheme.m + (N).scheme.d ≤ p.w) :
    ∃ W : Finset (Table F), W.card ≤ 17 ∧
      Computes F v W A.format Wiring (fun i : (X).state => i.val.raw) E.pending
        (fun i => (E.query i).sweep_weight) (supplyCost R A L u t z Δ C B r p) := by
  obtain ⟨W, hw', ok, net⟩ := E.device hu hw lo hi
  have decode := E.rebuild (W := ↑W) hu hw lo hi end' ok
  have keep := Computes.of_map (L := (W : Set (Table F))) (x := fun i => (E.swept i).requests)
    (Map.circuit hu (Circuit.id F V)) (fun _ => rfl)
  have run := net.comp (keep.pair hu decode)
  simp only [mul_one] at run
  refine ⟨W, hw', run.mono ?_⟩
  unfold supplyCost
  dsimp only
  omega

end Choice
end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Total transformation with an attached payload and sparse frozen labels -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}

omit [Fintype F] in
private theorem raise {I : Type*} {X Y : Format} {v n : ℕ} {W L : Set (Table F)}
    {x : I → X.obj} {y : I → Y.obj} {c : I → F}
    (h : Computes F v L X Y x y c n) (hl : L ⊆ W) : Computes F v W X Y x y c n :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen le_rfl hl, he⟩

omit [Fintype F] in
private theorem send {X Y : Snapshot.{1} F x y} {v n : ℕ} {W : Set (Table F)}
    (dest : X.state → Y.state) (weight : X.state → F)
    (ev : ∀ i a b, X.eval i a b = weight i * Y.eval (dest i) a b)
    (net : Computes F v W X.port Y.port
      (fun i : X.state × Val x × Val y => X.encode i.1 i.2.1 i.2.2)
      (fun i => Y.encode (dest i.1) i.2.1 i.2.2) (fun i => weight i.1) n) :
    Transforms F v W X Y n := by
  obtain ⟨f, hf, he⟩ := net
  refine ⟨f, hf, fun i => ⟨Unit, inferInstance, fun _ => dest i, fun _ => weight i, ?_, ?_⟩⟩
  · intro a b
    rw [Fintype.sum_unique]
    exact ev i a b
  · intro a b j
    rw [Fintype.sum_unique]
    exact he (i, a, b) j

def runCost (R : Rotor F Y w) (A : Attachment T) (L : BorderLimit F x y)
    (u t z Δ C B r payload : ℕ) (p : Prices F) :=
  supplyCost R A L u t z Δ C B r p + 4 * (Attachment.payload x y payload T.scheme.m).width +
    A.shrinkCost (next R T L u t z Δ C B r) (slots A r) (copies t B) x y payload

namespace Choice
variable [NeZero Y] [NeZero w] {h : Input A L P p r 1 u u z payload d B K H σ}
    {s : Slice Δ Y w t} {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)

local notation "src" => (frame A L u z payload Δ C P)
local notation "N" => Template.sweep (raw R T L u t z Δ C B r)
local notation "k'" => slots A r
local notation "U" => A.transport N k'
local notation "Wiring" => Format.pair (A.Requests (next R T L u t z Δ C B r) (slots A r) 0)
  (Attachment.format (A.transport (next R T L u t z Δ C B r) (slots A r)))
local notation "D" => Attachment.payload x y payload T.scheme.m
local notation "B'" => after L P K (2 * resetWidth κ w) (2 * resetWidth κ w) σ
local notation "C'" => (C ^ (900 + Y + 1))
local notation "I" => (Assembly.Snapshot.state src × Val x × Val y)

def oldBits (i : I) := i.1.val.data i.1.property.2 i.2.1 i.2.2

def output (i : I) :=
  ((E.result i.1).raw, (E.result i.1).data (E.fits i.1) i.2.1 i.2.2)

def Carries (v : ℕ) (L' : Set (Table F)) (n : ℕ) :=
  Computes F v L' ((Wiring).pair D) ((U).port x y payload)
    (fun i : I => (E.pending i.1, oldBits i)) E.output (fun _ => 1) n

set_option maxHeartbeats 500000 in
private theorem transform {v n : ℕ} {W : Set (Table F)} (hg : gain t ≤ K)
    (net : Computes F v W (src).port ((U).port x y payload)
      (fun i : I => (src).encode i.1 i.2.1 i.2.2) E.output
      (fun i => (E.query i.1).sweep_weight) n) :
    Transforms F v W src (interim A N k' (copies t B) L u z payload 3 C' B') n := by
  let Y' := interim A (raw R T L u t z Δ C B r).sweep k' (copies t B) L u z payload 3 C' B'
  let dest (i : (src).state) : Y'.state :=
    Subtype.mk (E.result i) (And.intro (And.intro (E.preserved i hg) (E.spare i)) (E.fits i))
  refine send (X := src) (Y := Y') dest (fun i => (E.query i).sweep_weight) ?_ ?_
  · intro i a b
    exact E.eval i a b
  · exact net

theorem controller {v : ℕ} (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v)
    (lo : 1 ≤ T.scheme.m) (hi : T.scheme.m + T.scheme.d ≤ p.w) (end' : (N).scheme.m + (N).scheme.d ≤ p.w)
    (hg : gain t ≤ K) (fit : A.shrinkWidth N k' (copies t B) ≤ v) :
    ∃ labels : Finset (Table F), labels.card ≤ 18 ∧ ∀ {W : Set (Table F)} {n : ℕ},
      (labels : Set _) ⊆ W → E.Carries v W n →
      Transforms F v W src (frame (A.shrink N k' (copies t B)) L u z payload 3 C' B')
        (runCost R A L u t z Δ C B r payload p + n) := by
  obtain ⟨old, hcard, net⟩ := E.supply hu hw lo hi end'
  let gate := A.shrinkGate N k' (copies t B)
  refine ⟨insert gate old, (Finset.card_insert_le ..).trans (by omega), ?_⟩
  intro W n include' ship
  have inc : (old : Set (Table F)) ⊆ W := fun _ hx => include' (Finset.mem_insert_of_mem hx)
  have first := raise net inc
  have keep := Computes.of_map (x := fun i : I => oldBits i) (L := W) (Map.circuit hu (Circuit.id F D))
    (fun _ => rfl)
  have run := ((first.restrict Prod.fst).par keep).comp ship
  simp only [mul_one, Function.comp_apply] at run
  have lift := transform E hg run
  have all := lift.comp (Contraction.shrink hu fit (include' (Finset.mem_insert_self ..)))
  exact all.mono (by unfold runCost next; omega)

end Choice
end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Width of a local reset decision -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Packing Assembly Assembly.History.Reset Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B

theorem height_short : Short (fun i : I => i.height) := levels.short

theorem data_short : Short (fun i : I => (Tile.data i.T).width) := by
  refine (Case.bits.add counters).mono fun i => ?_
  rw [Format.width_pair, Format.width_addr, Format.width_addr]

theorem walks_bound : Short (fun i : I => 2 ^ ((i.T.scheme.d + 1) * depth d B i)) := by
  have h : Short (fun i : I => 2 ^ (i.n + 8)) := tiles.short.exp_add (short_const (2 ^ 8))
  refine (h.pow (d + 1)).mono fun i => ?_
  rw [← pow_mul, mul_comm (i.n + 8)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_right i.h.degree 1))

theorem mask_bound : Short (fun i : I => (Tile.coincides i.T.scheme.d (depth d B i)).width) := by
  refine ((walks_bound (F := F) d B).mul (walks_bound d B)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_bit, mul_one]

theorem stats_bound : Short (fun i : I => (i.T.Statistics (keyBits d B i)).width) := by
  have hc : Short (fun i : I => i.T.CountBits) :=
    (spans.short.of_exp.add (short_const 1)).add (height_short d B)
  refine ((((height_short d B).add (short_const 1)).clog).add (Case.slots.short.mul hc)).mono fun i => ?_
  rw [Format.width_pair, Format.width_vec, Format.width_addr, Format.width_addr]

theorem row_bound : Short (fun i : I => (Tile.row i.T i.a (keyBits d B i)).width) := by
  have hf : Short (fun i : I => (Group.Flags i.T.scheme.d).width) := by
    refine (Case.slots.short.mul (short_const 2)).mono fun i => ?_
    rw [Format.width_vec, Format.width_pair, Format.width_bit]
  refine ((stats_bound d B).add (hf.add (tiles.short.mul (data_short d B)))).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair (Group.Flags _), Format.width_vec (i.T.scheme.h - i.a)]

theorem history_bound :
    Short (fun i : I => (Window.Walks (depth d B i) i.T.scheme.d (Tile.row i.T i.a (keyBits d B i))).width) := by
  refine ((walks_bound d B).mul (row_bound d B)).mono fun i => ?_
  rw [Format.width_vec]

theorem sample_bound : Short (fun i : I =>
    (Tile.sample i.T i.a (keyBits d B i) (depth d B i) (shift P Δ d B i)).width) := by
  have extra := (child_factor P Δ d B).short.of_exp
  have start := (short_const 1).add extra
  have end' := (mask_bound (F := F) d B).add (history_bound d B)
  refine (start.add (((height_short d B).add Case.groups.short).add end')).mono fun i => ?_
  simp only [Tile.sample, Format.width_pair, Format.width_addr]
  rfl

theorem answer_bound : Short (fun i : I => (Tile.output i.T (child P Δ C t d B i)).width) := by
  have h := child_bound P Δ C t d B
  have s : Short (fun i : I => (BatchDescent.Trail.pointer i.T.scheme 0).width) := by
    refine ((short_const 1).add ((height_short d B).add spans.short.of_exp)).mono fun i => ?_
    simp only [BatchDescent.Trail.pointer, Format.width_pair, Format.width_addr, i.h.single]
    rw [Format.width_bit, Format.width_addr 0, zero_add, zero_add]
  refine ((h.bits.add h.count).add (h.spans.mul s)).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr,
    Format.width_vec, Format.width_vec, show (child P Δ C t d B i).scheme.k = 0 from rfl, pow_zero, one_mul]

theorem printWidth_bound : Short (fun i : I =>
    Tile.printWidth i.T (child P Δ C t d B i) (keyBits d B i) (depth d B i) (shift P Δ d B i)) :=
  (sample_bound P Δ d B).add (answer_bound P Δ C t d B)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Width of reset summaries over varying coefficient fields -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Coloring Template Case

variable {F : Type} [Field F] (Δ d B : ℕ)
local notation "I" => Case F 1 d B
local notation "K" => keyBits d B
abbrev digits (i : I) := indices i.T Δ i.z B
local notation "D" => digits Δ d B

theorem apply_bound : Cost (fun i : I => Mixing.applyCost i.height (History.Reset.Tile.data i.T) i.m) := by
  have h := (height_short (F := F) d B).add (data_short d B)
  have p := ((short_const 100).mul (((short_const 1).add h).pow 2)).add (((short_const 100).add h).pow 8)
  refine (Mixed.short Case.m (Short.block p)).mono fun i => ?_
  have hm : i.height ≤ i.m := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans i.h.four
  simpa only [add_assoc] using BatchDescent.Restore.application i.height i.m (History.Reset.Tile.data i.T) hm

theorem indices_bound : Short (fun i : I => indices i.T Δ i.z B) := by
  let c := 4 * (Template.Encodes.margin Δ) ^ 2 + 4
  refine (((short_const c).add (height_short d B)).add
    ((short_const (B ^ 3)).add units.short)).mono fun i => ?_
  apply Nat.add_le_add_left
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  calc
    _ ≤ (B ^ 3 + 1) * (1 + i.z) := by simp only [add_mul, mul_add, one_mul, mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _)

theorem keys_bound : Short (fun i : I => 2 ^ (K i)) :=
  ((height_short d B).add (short_const 1)).exp_clog

theorem cols_bound : Short (fun i : I => 2 ^ i.T.widthCols) :=
  Case.slots.short.exp_add (short_const (2 ^ 1))

theorem precision_bound : Short (fun i : I => Mixing.precision i.height (D i)) :=
  ((short_const 2).mul ((height_short d B).add (indices_bound Δ d B))).add (short_const 1)

theorem profile_arity : Short (fun i : I =>
    Mixing.arity i.T.widthCols i.height (K i) i.T.profileBits (D i)) := by
  have hh := indices_bound (F := F) Δ d B
  have hk := keys_bound (F := F) d B
  have a := (short_const 4).mul (precision_bound (F := F) Δ d B)
  have b := (Case.bits.add counters).add ((cols_bound d B).mul hh)
  have c := ((short_const 2).add hk.of_exp).add (hk.mul hh)
  refine (a.add (b.add c)).mono fun i => ?_
  unfold Mixing.arity profileBits digits
  omega

theorem counterBits : Short (fun i : I => i.T.CounterBits) :=
  spans.short.of_exp.add (short_const 1)

theorem headWidth : Short (fun i : I => (Mix.Heads i.T (K i)).width) := by
  refine ((cols_bound d B).mul ((short_const 1).add ((short_const 1).add (keys_bound d B).of_exp))).mono
    fun i => ?_
  simp only [Mix.Heads, Mixing.Header, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

theorem windowWidth : Short (fun i : I => (Mix.Window i.T (K i)).width) := by
  have s : Short (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.short
  have k := (keys_bound (F := F) d B).of_exp
  refine ((short_const 1).add ((s.mul (short_const 2)).add (k.add (s.mul k)))).mono fun i => ?_
  simp only [Mix.Window, Group.Flags, Mixing.Num, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

theorem summandWidth : Short (fun i : I => (i.T.Summand (D i)).width) := by
  refine ((indices_bound Δ d B).add (Case.slots.short.mul (counterBits d B))).mono fun i => ?_
  rw [Format.width_pair, Format.width_addr, Format.width_vec, Format.width_addr]

theorem summaryWidth : Short (fun i : I => Mix.arity i.T (K i) (indices i.T Δ i.z B)) := by
  have a := ((short_const 3).add (data_short (F := F) d B)).add (summandWidth Δ d B)
  have b := (a.add ((indices_bound Δ d B).add (height_short d B))).add (keys_bound d B).of_exp
  exact (((b.add (windowWidth d B)).add (headWidth d B)).add (Case.bits.add counters)).add
    (profile_arity Δ d B)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Paying for profile tests once and short arithmetic at each host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Coloring Case

variable {F : Type} [Field F] (Δ d B : ℕ)
local notation "I" => Case F 1 d B
local notation "K" => keyBits d B
local notation "D" => digits Δ d B

private theorem twice {g : I → ℕ} (hg : Long g) : Cost (fun i : I => 2 ^ i.height * (2 ^ i.height * g i)) := by
  refine (Mixed.long Case.m hg).mono fun i => ?_
  rw [← mul_assoc, ← pow_add]
  have hf : 4 * i.height ≤ i.m := i.h.four
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem once {g : I → ℕ} (hg : Long g) : Cost (fun i : I => 2 ^ i.height * g i) :=
  (twice d B hg).mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

private theorem rowCost : Row (fun i : I => Mixing.rowCost i.height (K i) (D i)) := by
  have p := (precision_bound (F := F) Δ d B).block
  have a := (height_short (F := F) d B).block
  have k := (keys_bound (F := F) d B).block
  have g := (indices_bound (F := F) Δ d B).block
  let x (j) := block_const (k := F) (b := 1) (d := d) (B := B) j
  have hcorr : Row (fun i : I => Mixing.corrCost i.height (D i)) :=
    Block.blocks ((((x 1).add g).add p).add ((((x 2).mul a).add (x 3)).mul
      ((x 1).add ((x 4).mul p))) |>.add (((x 1).add p).add p))
  have small := Long.row (Block.long (k.mul g))
  have hp : Row (fun i : I => Mixing.pairCost i.height (K i) (Mixing.precision i.height (D i)) (D i)) := by
    refine ((p.blocks.add small).add (((Block.blocks (p.add g)).left k).scale 2)).mono fun i => ?_
    simp only [Mixing.pairCost, pow_add, mul_assoc]
    exact le_rfl
  have hword := p.add g
  have last := (Block.blocks (((x 1).add hword).add hword)).left k
  refine (((hcorr.add (small.scale 4)).add (hp.scale 4)).add last).mono fun i => ?_
  simp only [Mixing.rowCost, Mixing.wordLength, pow_add, mul_assoc]
  exact le_rfl

private theorem testCost {g : I → ℕ} (hg : Case.Block g) :
    Cost (fun i : I => Mixing.testCost (i.m + i.T.widthCols) (K i + i.height) (g i) i.height) := by
  have hk := (keys_bound (F := F) d B).block
  have he := (cols_bound (F := F) d B).block
  have l := hg.long.add (hosts.add he.long.of_exp)
  have hc : Cost (fun i : I => Mixing.collectCost (i.m + i.T.widthCols) (K i + i.height) (g i)) := by
    have a := ((block_const 3).mul hg).add (((block_const 100).add hg).pow 5)
    refine ((Block.blocks a).expand he |>.left hk).mono fun i => ?_
    unfold Mixing.collectCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  have hm : Cost (fun i : I => Mixing.maskCost (K i + i.height) i.height (g i + (i.m + i.T.widthCols))) := by
    refine (((once d B l).left hk).add (((twice d B l).left hk).scale (Install.localCost 1))).mono fun i => ?_
    unfold Mixing.maskCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  have t := (height_short (F := F) d B).long
  have h₁ := (twice d B (((long_const 100).add l).pow 5)).left hk
  have h₂ := once d B (((long_const 100).add (t.add (l.add (hk.long.of_exp.add t)))).pow 42)
  refine ((hc.add hm).add (h₁.add h₂)).mono fun i => ?_
  unfold Mixing.testCost
  rw [mul_add, pow_add]
  exact le_of_eq (by ac_rfl)

theorem profile_cost : Cost (fun i : I =>
    Mixing.extractionCost i.m i.T.widthCols i.height (K i) i.T.profileBits (D i)
      + Mixing.cost (i.m + i.T.widthCols) i.height (K i) (D i)) := by
  have hk := (keys_bound (F := F) d B).block
  have he := (cols_bound (F := F) d B).block
  have hg := (indices_bound (F := F) Δ d B).block
  have w := (precision_bound (F := F) Δ d B).block.add hg
  have cost : Cost (fun i : I => Mixing.cost (i.m + i.T.widthCols) i.height (K i) (D i)) :=
    ((rowCost Δ d B).expand he).add ((testCost d B w).scale 4)
  refine Mixed.add ?_ cost
  have a := (block_const 1).add (profile_arity (F := F) Δ d B).block
  have hd := Long.row (Block.long (hk.mul hg))
  have h₁ := (he.long.row.add ((block_const 1).blocks)).mul a
  have h₂ := (hd.left he).add (Block.blocks (he.mul hg))
  have h₃ := Row.expand (hg.blocks.add hd) he
  refine ((Row.hosts h₁).add (((Row.hosts h₂).add (h₃.scale 2)).scale 4)).mono fun i => ?_
  change _ + 4 * ((Format.vec i.m (.pair (Mixing.Matrix i.T.widthCols (K i) (D i))
    (Mixing.Matrix i.height i.T.widthCols (D i)))).width + 2 * (Mixing.Rows _ _ _ _).width) ≤ _
  simp only [Mixing.Matrix, Mixing.Rows, Mixing.Input, Mixing.Num, Format.width_vec, Format.width_pair,
    Format.width_addr, mul_one]
  exact le_rfl

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Bounds for gathering a reset window -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Packing Assembly Assembly.History.Reset Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "keys" => keyBits d B
local notation "walk" => depth d B

theorem pair_budget {A Z : I → Format}
    (h : Cost (fun i => (A i).width)) (k : Cost (fun i => (Z i).width)) :
    Cost (fun i => ((A i).pair (Z i)).width) :=
  (h.add k).mono fun _ => (Format.width_pair ..).le

private theorem vec_budget {A : I → Format} (h : Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec i.m (A i)).width) :=
  h.hosts.mono fun _ => (Format.width_vec ..).le

private theorem height_budget : Cost (fun i : I => (Format.addr i.height).width) := by
  refine (height_short (F := F) d B).long.row.cost.mono fun i => ?_
  rw [Format.width_addr]

theorem pair_bound : Cost (fun i : I => (Tile.pair i.T (keys i)).width) :=
  pair_budget d B Case.Child.parent.format (pair_budget d B (height_budget d B) (vec_budget d B (stats_bound d B).long.row))

theorem window_groups {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Fmt.groups i.m i.T.scheme.d i.a (A i)).width) := by
  have hc : Long (fun i : I => 2 ^ i.T.scheme.d * i.m) := Case.slots.short.long.mul hosts
  refine (Row.hosts (hc.row.add h.block.groups)).mono fun i => ?_
  exact (Fmt.width_rows ..).le

private theorem data_budget : Cost (fun i : I => (Mixing.Data i.height (Tile.data i.T) i.m).width) := by
  refine ((data_short (F := F) d B).block.blocks.hosts).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem groups_budget : Cost (fun i : I => (Mixing.Groups i.height i.a (Tile.data i.T) i.m).width) := by
  refine (Row.hosts (Block.groups (tiles.short.block.mul (data_short d B).block))).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_vec]

theorem packet_bound : Cost (fun i : I => Tile.packetCost i.T i.a (keys i)) := by
  have h₁ := pair_budget d B (height_budget (F := F) d B) (data_budget d B)
  have h₂ := window_groups d B (row_bound (F := F) d B)
  exact (((((pair_bound d B).scale 10).add (h₁.scale 2)).add (groups_budget d B)).add (h₂.scale 2)).add (apply_bound d B)

theorem maskCost_bound : Cost (fun i : I => Tile.maskCost i.T (walk i)) := by
  have h : Long (fun i : I => (100 + (i.m + 2 ^ ((i.T.scheme.d + 1) * walk i))) ^ 50) :=
    ((long_const 100).add (hosts.add (walks_bound d B).long)).pow 50
  exact Case.Child.parent.format.add (Mixed.long Case.m h)

local notation "dest" => child P Δ C t d B
local notation "growBy" => Reset.shift P Δ d B

theorem carry_blocks {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Format.vec (dest i).scheme.m (.vec (dest i).scheme.h (A i))).width) := by
  have H := child_bound P Δ C t d B
  refine (H.cost (H.layer h.block)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

def readCost (i : I) := i.p.fee (i.m + i.T.scheme.d) (Tile.volume i.T (dest i) (keys i) (walk i))

theorem windowCost_bound : Cost (fun i : I =>
    Tile.windowCost i.T (dest i) (keys i) (walk i) (growBy i) (readCost P Δ C t d B i)) := by
  have hc : Cost (fun i : I => (Tile.gathered i.T (dest i) (keys i) (walk i)).width) :=
    pair_budget d B (pair_bound d B) (pair_budget d B (vec_budget d B (mask_bound d B).long.row)
      (window_groups d B (history_bound d B)))
  have hpre := (((pair_bound d B).add (packet_bound d B)).add (maskCost_bound d B)).add hc
  have hquery := carry_blocks P Δ C t d B (sample_bound P Δ d B)
  have hv : Row (fun i : I => Tile.volume i.T (dest i) (keys i) (walk i)) :=
    (history_bound d B).block.groups
  have hread := Case.Child.parent.read Case.slots.short hv
  have hsteps : Short (fun i : I => walk i + 1) :=
    (tiles.short.of_exp.add (short_const 8)).add (short_const 1)
  exact ((hpre.scale 100).add (hquery.scale 136)).add (hread.left hsteps.block)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-!
# Concatenating spans at one station

The channel and direction identify the new lane. The two ends of
each contact order old spans by the lane at the source. Exposed spans
retain their old relative order on each side.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} {d k e : ℕ}

abbrev Key (d : ℕ) := Option (B d) × Bool

def code (d : ℕ) : Key d ↪ B (d + 2) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Key, Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, pow_add]
    have := Nat.one_le_pow d 2 (by decide)
    omega))

def parse (i : B (d + 2)) : Key d := Function.invFun (code d) i

@[simp] theorem parse_code (p : Key d) : parse (code d p) = p :=
  Function.leftInverse_invFun (code d).injective _

variable (P : Pattern F d k e) (v : B k)

def lane (i : B e) := code d ((P.peer v i).map Prod.fst, P.direction v i)

def mate (i : B e) := ((P.peer v i).map fun z => z.2.2).getD i

def order (i : B e) := if P.direction v i then mate P v i else i

def length (s : B (d + 2)) := ∑ i with lane P v i = s, P.width v i

def offset (i : B e) :=
  ∑ j with lane P v j = lane P v i ∧ order P v j < order P v i, P.width v j

private theorem prefix_le (i : B e) (a : Finset (B e)) (ha : i ∈ a)
    (hall : ∀ j, lane P v j = lane P v i → order P v j < order P v i → j ∈ a) :
    offset P v i + P.width v i ≤ ∑ j ∈ a, P.width v j := by
  unfold offset
  rw [add_comm, ← sum_insert (by simp)]
  refine sum_le_sum_of_subset (insert_subset ha ?_)
  intro j hj
  exact hall j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2

theorem inside (i : B e) : offset P v i + P.width v i ≤ length P v (lane P v i) :=
  prefix_le P v i _ (by simp) (fun _ h _ => mem_filter.mpr ⟨mem_univ _, h⟩)

theorem before {i j : B e} (h : lane P v i = lane P v j) (h' : order P v i < order P v j) :
    offset P v i + P.width v i ≤ offset P v j :=
  prefix_le P v i _ (mem_filter.mpr ⟨mem_univ _, h, h'⟩)
    (fun _ a b => mem_filter.mpr ⟨mem_univ _, a.trans h, b.trans h'⟩)

def index (p : P.Pin v) : Σ s, Fin (length P v s) :=
  ⟨lane P v p.1, offset P v p.1 + p.2.val,
    (Nat.add_lt_add_left p.2.isLt _).trans_le (inside P v p.1)⟩

theorem bijective (uniq : ∀ i j, 0 < P.width v i → 0 < P.width v j →
    lane P v i = lane P v j → order P v i = order P v j → i = j) :
    Function.Bijective (index P v) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hc : lane P v i = lane P v j := congrArg Sigma.fst he
    have hw : offset P v i + x.val = offset P v j + y.val :=
      congrArg (fun p => p.2.val) he
    have hi := x.isLt
    have hj := y.isLt
    rcases lt_trichotomy (order P v i) (order P v j) with h|h|h
    · have := before P v hc h; omega
    · have h' := uniq _ _ (by omega) (by omega) hc h
      subst j
      rw [show x = y from Fin.ext (by omega)]
    · have := before P v hc.symm h; omega
  · simp only [Pattern.Pin, Fintype.card_sigma, Fintype.card_fin, length, sum_filter]
    rw [sum_comm]; simp

variable (back : B d → B d)

def pattern : Pattern F d k (d + 2) where
  width := length P
  direction _ s := (parse s).2
  peer v s := if length P v s = 0 then none else (parse s).1.map fun c =>
    (c, 0, code d (some (back c), !(parse s).2))
  value v x := P.value v fun i j => x (index P v ⟨i, j⟩).1 (index P v ⟨i, j⟩).2

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Short labels for merging spans. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F)

abbrev key := Format.pair (.addr S.ℓ) (.vec S.d (.addr S.d))

abbrev scheme : Scheme F :=
  { S with e := S.d + 2, ℓ := (key S).width,
           decode := fun c => let a := (key S).serial.symm c
             pattern (S.decode a.1) a.2 }

theorem label_width : (scheme S).ℓ = S.ℓ + 2 ^ S.d * S.d := by simp [key]

def back (r : S.format.obj) (i : B S.m) (j : B S.d) : B S.d :=
  ∑ k, if (r ((r i).1 j)).1 k = i then k else 0

def rows (r : S.format.obj) : (scheme S).format.obj :=
  fun i => ((r i).1, fun z => (key S).serial ((r i).2 z, back S r i))

abbrev template (D : Template F) : Template F :=
  { D with scheme := scheme D.scheme, order := Equiv.refl _ }

def record (D : Template F) (r : D.format.obj) : (template D).format.obj :=
  (rows D.scheme r.1, r.2)

variable (r : S.format.obj)

theorem at_row (v : S.Vtx) :
    (scheme S).pattern (rows S r) v = pattern (S.pattern r v) (back S r v.1) := by
  simp only [Scheme.pattern, rows, scheme, Equiv.symm_apply_apply]

theorem width (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).width (rows S r) (v, c) = length (S.pattern r v) v.2.2 c := by
  rw [Scheme.width, at_row]; rfl

theorem direction (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).direction (rows S r) (v, c) = (parse c).2 := by
  rw [Scheme.direction, at_row]; rfl

theorem peer (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).peer (rows S r) (v, c) =
      if length (S.pattern r v) v.2.2 c = 0 then none else
      (parse c).1.map fun j => (((r v.1).1 j, v.2.1, 0),
        code S.d (some (back S r v.1 j), !(parse c).2)) := by
  rw [Scheme.peer, at_row]
  simp only [pattern]
  split
  · rfl
  · cases (parse c).1 <;> rfl

abbrev Recip := Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r

theorem back_eq (hr : Recip S r) {i l : B S.m} {j k : B S.d}
    (hj : (r i).1 j = l) (hk : (r l).1 k = i) (hne : i ≠ l) : back S r i j = k := by
  have hu := hr i j (by rw [hj]; exact hne.symm)
  rw [hj] at hu
  have eq a : (r l).1 a = i ↔ a = k := ⟨fun h => hu.unique h hk, fun h => h ▸ hk⟩
  simp only [back, hj, eq, sum_ite_eq', mem_univ, ite_true]

abbrev band (v : S.Vtx) (i : B S.e) := lane (S.pattern r v) v.2.2 i
abbrev priority (v : S.Vtx) (i : B S.e) := order (S.pattern r v) v.2.2 i
abbrev start (v : S.Vtx) (i : B S.e) := offset (S.pattern r v) v.2.2 i

/-- On the destination side the source lane is unique by reciprocity. -/
theorem distinct (h : S.Proper r) (v : S.Vtx) (i j : B S.e)
    (hc : band S r v i = band S r v j) (hp : priority S r v i = priority S r v j)
    (hk : S.k = 0) : i = j := by
  have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨he, hd⟩ := Prod.mk.inj ((code S.d).injective hc)
  unfold priority order at hp
  rw [hd] at hp
  split at hp
  · unfold mate at hp
    cases hi : (S.pattern r v).peer v.2.2 i with
    | none =>
      have hj : (S.pattern r v).peer v.2.2 j = none := by simpa [hi] using he.symm
      simpa [hi, hj] using hp
    | some a =>
      cases hj : (S.pattern r v).peer v.2.2 j with
      | none => simp [hi, hj] at he
      | some b =>
        have hab : a = b := Prod.ext (by simpa [hi, hj] using he)
          (Prod.ext (Subsingleton.elim ..) (by simpa [hi, hj] using hp))
        subst b
        have hi' : S.peer r (v, i) = some (((r v.1).1 a.1, v.2.1, a.2.1), a.2.2) := by simp [Scheme.peer, hi]
        have hj' : S.peer r (v, j) = some (((r v.1).1 a.1, v.2.1, a.2.1), a.2.2) := by simp [Scheme.peer, hj]
        exact congrArg Prod.snd (Option.some.inj ((h _ _ hi').1.symm.trans (h _ _ hj').1))
  · exact hp

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Matching the two ordered lists of spans on a contact -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {v w : S.Vtx} {c d : B S.d}

private abbrev other (S : Scheme F) (r : S.format.obj) (v : S.Vtx) := mate (S.pattern r v) v.2.2

structure Contact (S : Scheme F) (r : S.format.obj) (v w : S.Vtx) (c d : B S.d) : Prop where
  left : (r v.1).1 c = w.1
  right : (r w.1).1 d = v.1
  block : v.2.1 = w.2.1
  ne : v.1 ≠ w.1

theorem Contact.symm (h : Contact S r v w c d) : Contact S r w v d c :=
  ⟨h.right, h.left, h.block.symm, h.ne.symm⟩

variable {i j : B S.e}

theorem contact (pr : S.Proper r) (h : S.peer r (v, i) = some (w, j)) (ne : v.1 ≠ w.1) :
    ∃ c d, Contact S r v w c d := by
  have hw := (pr _ _ h).1
  unfold Scheme.peer at h hw
  obtain ⟨q, _, hq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨z, _, hz⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨q.1, z.1, congrArg (fun x => x.1.1) hq, congrArg (fun x => x.1.1) hz,
    congrArg (fun x => x.1.2.1) hq, ne⟩

namespace Contact
variable (h : Contact S r v w c d) (pr : S.Proper r) (hr : Recip S r) (hk : S.k = 0)
include h

include hr in
theorem band_of (he : S.peer r (v, i) = some (w, j)) :
    band S r v i = code S.d (some c, S.direction r (v, i)) ∧ other S r v i = j := by
  obtain ⟨q, hq, ep⟩ := Option.map_eq_some_iff.mp he
  have ea : (r v.1).1 q.1 = w.1 := congrArg (fun x => x.1.1) ep
  have ej : q.2.2 = j := congrArg Prod.snd ep
  have ec : q.1 = c := (back_eq S r hr h.right ea h.ne.symm).symm.trans
    (back_eq S r hr h.right h.left h.ne.symm)
  simp [band, lane, other, mate, Scheme.direction, hq, ec, ej]

include hk in
private theorem peer_of {b : Bool} (hi : band S r v i = code S.d (some c, b)) :
    S.peer r (v, i) = some (w, other S r v i) ∧ S.direction r (v, i) = b := by
  have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨hp, hd⟩ := Prod.mk.inj ((code S.d).injective hi)
  obtain ⟨q, hq, hc⟩ := Option.map_eq_some_iff.mp hp
  refine ⟨?_, hd⟩
  simp only [Scheme.peer, other, mate, hq, Option.map_some, Option.getD_some, hc, h.left, h.block,
    Subsingleton.elim q.2.1 w.2.2]

include pr hr hk in
private theorem pair {b : Bool} (hi : band S r v i = code S.d (some c, b)) :
    let j := other S r v i
    band S r w j = code S.d (some d, !b) ∧ other S r w j = i ∧
      priority S r v i = priority S r w j ∧ S.width r (v, i) = S.width r (w, j) := by
  intro j
  obtain ⟨hv, hd⟩ := h.peer_of hk hi
  obtain ⟨hw, he, hne⟩ := pr _ _ hv
  obtain ⟨hb, hm⟩ := h.symm.band_of hr hw
  have hs : S.direction r (w, j) = !b := by
    rw [hd] at hne
    change b ≠ S.direction r (w, j) at hne
    cases b <;> simpa using hne.symm
  refine ⟨hb.trans (by rw [hs]), hm, ?_, he⟩
  change (if S.direction r (v, i) then j else i) = (if S.direction r (w, j) then other S r w j else j)
  rw [hd, hs, hm]
  cases b <;> rfl

include pr hr hk in
private theorem sums (b : Bool) (f : B S.e → Prop) [DecidablePred f] :
    (∑ i with band S r v i = code S.d (some c, b) ∧ f (priority S r v i), S.width r (v, i)) =
    (∑ j with band S r w j = code S.d (some d, !b) ∧ f (priority S r w j), S.width r (w, j)) := by
  apply sum_bij' (fun i _ => other S r v i) (fun j _ => other S r w j)
  · intro i hi
    obtain ⟨hc, hf⟩ := (mem_filter.mp hi).2
    obtain ⟨ha, _, he, _⟩ := h.pair pr hr hk hc
    exact mem_filter.mpr ⟨mem_univ _, ha, he ▸ hf⟩
  · intro j hj
    obtain ⟨hd, hf⟩ := (mem_filter.mp hj).2
    obtain ⟨ha, _, he, _⟩ := h.symm.pair pr hr hk hd
    rw [Bool.not_not] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha, he ▸ hf⟩
  · intro i hi; exact (h.pair pr hr hk (mem_filter.mp hi).2.1).2.1
  · intro j hj; exact (h.symm.pair pr hr hk (mem_filter.mp hj).2.1).2.1
  · intro i hi; exact (h.pair pr hr hk (mem_filter.mp hi).2.1).2.2.2

include pr hr hk in
theorem agree (hi : S.peer r (v, i) = some (w, j)) :
    band S r w j = code S.d (some d, !(S.direction r (v, i))) ∧
    length (S.pattern r v) v.2.2 (band S r v i) = length (S.pattern r w) w.2.2 (band S r w j) ∧
    start S r v i = start S r w j := by
  obtain ⟨hc, hj⟩ := h.band_of hr hi
  obtain ⟨hd, _, he, _⟩ := h.pair pr hr hk hc
  rw [hj] at hd he
  refine ⟨hd, ?_, ?_⟩
  · rw [hc, hd]
    have eq := h.sums pr hr hk (S.direction r (v, i)) (fun _ => True)
    simp only [and_true] at eq
    exact eq
  · have eq := h.sums pr hr hk (S.direction r (v, i)) (fun k => k < priority S r v i)
    rw [←hc, ←hd] at eq
    conv at eq => rhs; rw [he]
    exact eq

end Contact
end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Reciprocal contacts and payload offsets after merging -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

/-- Every nonempty internal span crosses to a different host. -/
def Across := ∀ v w i j, 0 < S.width r (v, i) → S.peer r (v, i) = some (w, j) → v.1 ≠ w.1

def span (q : S.Span) : (scheme S).Span := (q.1, band S r q.1 q.2)

local notation "M" => scheme S
local notation "R" => rows S r

theorem side (q : S.Span) : (M).direction R (span S r q) = S.direction r q := by
  rw [span, direction, band, lane, parse_code]; rfl

theorem exterior {q : S.Span} (he : S.peer r q = none) : (M).peer R (span S r q) = none := by
  have h := Option.map_eq_none_iff.mp he
  rw [span, peer]
  simp [band, lane, h]

variable (pr : S.Proper r) (hr : Recip S r) (hk : S.k = 0) (ne : Across S r)
include pr hr hk ne

theorem linked {p q : S.Span} (hp : 0 < S.width r p) (he : S.peer r p = some q) :
    (M).peer R (span S r p) = some (span S r q) ∧
    (M).width R (span S r p) = (M).width R (span S r q) ∧
    start S r p.1 p.2 = start S r q.1 q.2 := by
  obtain ⟨v, i⟩ := p
  obtain ⟨w, j⟩ := q
  obtain ⟨c, d, h⟩ := contact pr he (ne v w i j hp he)
  obtain ⟨hb, hsize, hoff⟩ := h.agree pr hr hk he
  have ha := (h.band_of hr he).1
  refine ⟨?_, ?_, hoff⟩
  · have hn : length (S.pattern r v) v.2.2 (band S r v i) ≠ 0 := by
      have ht := inside (S.pattern r v) v.2.2 i
      change start S r v i + S.width r (v, i) ≤ length (S.pattern r v) v.2.2 (band S r v i) at ht
      omega
    have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
    rw [span, peer, ite_eq_right hn, ha, parse_code]
    simp only [span, Option.map_some, h.left, h.block, back_eq S r hr h.left h.right h.ne, hb,
      Subsingleton.elim (0 : B S.k) w.2.2]
  · exact (width S r _ _).trans (hsize.trans (width S r _ _).symm)

theorem proper : (M).Proper R := by
  rintro ⟨v, c⟩ y hy
  have hp : length (S.pattern r v) v.2.2 c ≠ 0 := by
    intro h
    have hh := (peer S r v c).symm.trans hy
    rw [ite_eq_left h] at hh; cases hh
  obtain ⟨i, hi, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hl : band S r v i = c := (mem_filter.mp hi).2
  have hw : 0 < S.width r (v, i) := Nat.pos_of_ne_zero hpos
  have hx : (v, c) = span S r (v, i) := by simp only [span, hl]
  rw [hx] at hy ⊢
  cases he : S.peer r (v, i) with
  | none => rw [exterior S r he] at hy; cases hy
  | some q =>
    obtain ⟨hq, hl, _⟩ := linked S r pr hr hk ne hw he
    have hb := pr _ _ he
    have heq := Option.some.inj (hy.symm.trans hq)
    rw [heq]
    refine ⟨(linked S r pr hr hk ne (hw.trans_eq hb.2.1) hb.1).1, hl, ?_⟩
    simpa only [side] using hb.2.2

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Local pin bijections and table values after merging -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ} (P : Pattern F d k e) (Q : Pattern F d k (d + 2))
  (b : B d → B d) (h : Q = pattern P b)

private def rename (j : B k) (p : P.Pin j) : Q.Pin j :=
  ⟨lane P j p.1, offset P j p.1 + p.2.val, by
    rw [h]; exact (index P j p).2.isLt⟩

private theorem rename_bijective (j : B k) (hu : Function.Bijective (index P j)) :
    Function.Bijective (rename P Q b h j) := by subst Q; exact hu

private theorem rename_table (j : B k) (t : Q.Pin j → Bool) :
    Q.value j (fun q i => t ⟨q, i⟩) =
    P.value j (fun q i => t (rename P Q b h j ⟨q, i⟩)) := by subst Q; rfl

variable (S : Scheme F) (r : S.format.obj) (pr : S.Proper r) (hk : S.k = 0)
local notation "M" => scheme S
local notation "R" => rows S r

def pins (v : S.Vtx) : S.LocalPin r v ≃ (M).LocalPin R v :=
  Equiv.ofBijective (rename _ _ _ (at_row S r v) v.2.2)
    (rename_bijective _ _ _ (at_row S r v) v.2.2
      (bijective _ _ (fun i j _ _ hl ho => distinct S r pr v i j hl ho hk)))

theorem table (v : S.Vtx) (t : (M).LocalPin R v → Bool) :
    (M).table R v t = S.table r v (t ∘ pins S r pr hk v) :=
  rename_table _ _ _ (at_row S r v) v.2.2 t

variable [Field F] {x y : Wire} {G : Diagram F x y}
  (a : S.Seating r G)

def seat : (M).Seating R G where
  vertex := a.vertex
  pin v := (a.pin v).trans (pins S r pr hk (a.vertex v))
  cover p := a.cover (S.port r p.1.1 ((pins S r pr hk p.1.1).symm ⟨p.1.2, p.2⟩))
  sample v t := (table S r pr hk _ t).trans (a.sample v _)
  vacant v hv t := (table S r pr hk _ t).trans (a.vacant v hv _)

/-- All offsets refer to the original source lane, including at a
destination with a different local lane enumeration. -/
theorem seat_ends (t : G.End) :
    let p := a.ends t
    let q := (seat S r pr hk a).ends t
    q.1 = span S r p.1 ∧ q.2.val = start S r p.1.1 p.1.2 + p.2.val := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  dsimp only
  rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at]
  exact ⟨rfl, rfl⟩

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Merging the bundles of a loopless board -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {r : D.format.obj}
  {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)
  (hl : ∀ e, P.diagram.source e ≠ P.diagram.target e)

local notation "S" => D.scheme
local notation "M" => scheme D.scheme
local notation "R" => rows D.scheme (Prod.fst r)

private theorem ends_host (t : P.diagram.End) :
    (p.pres.toSeating.ends t).1.1.1 = p.host (P.place (P.diagram.station t)).1 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := P.diagram.portEquiv.surjective t
  rw [p.pres.toSeating.ends_at, Diagram.station_port]
  exact congrArg Prod.fst (p.vertex v)

include p hl in
theorem across : Across (S) r.1 := by
  have sep (e : P.diagram.E) :
      (p.pres.toSeating.ends (.inl (.inr e))).1.1.1 ≠
      (p.pres.toSeating.ends (.inr (.inr e))).1.1.1 := by
    rw [ends_host, ends_host]
    exact fun he => hl e (P.one (Prod.ext (p.host.injective he) (P.edge e).1.symm))
  intro v w i j hp he
  obtain ⟨t, ht⟩ := p.pres.toSeating.ends.surjective ⟨(v, i), 0, hp⟩
  have h : (p.pres.toSeating.ends t).1 = (v, i) := congrArg Sigma.fst ht
  rw [← h] at he
  rcases t with (q|q)|(q|q)
  · rw [p.pres.input] at he; cases he
  · have hw := Option.some.inj ((p.pres.internal q).1.symm.trans he)
    simpa only [h, hw] using sep q
  · rw [p.pres.output] at he; cases he
  · have hw := Option.some.inj (((p.pres.internal q).symm p.pres.proper).1.symm.trans he)
    simpa only [h, hw] using (sep q).symm

variable (hk : D.scheme.k = 0)

def presentation : (M).Presentation R P.diagram where
  toSeating := seat (S) r.1 p.pres.proper hk p.pres.toSeating
  proper := proper (S) r.1 p.pres.proper p.reciprocal hk (across p hl)
  internal e := by
    obtain ⟨h, h'⟩ := p.pres.internal e
    obtain ⟨he, _, ho⟩ := linked (S) r.1 p.pres.proper p.reciprocal hk (across p hl)
      (Nat.zero_lt_of_lt (p.pres.toSeating.ends (.inl (.inr e))).2.isLt) h
    have a := seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating (.inl (.inr e))
    have b := seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating (.inr (.inr e))
    exact ⟨by rw [a.1, b.1, he], by rw [a.2, b.2, ho, h']⟩
  input i := by
    rw [(seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating _).1]
    exact exterior (S) r.1 (p.pres.input i)
  output i := by
    rw [(seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating _).1]
    exact exterior (S) r.1 (p.pres.output i)

def present : (template D).Presents (record D r) P where
  pres := presentation p hl hk
  host := p.host
  vertex := p.vertex
  directed t := by
    have he := (seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating t).1
    exact (congrArg ((M).direction R) he).trans ((side (S) r.1 _).trans (p.directed t))
  live := p.live
  closed := p.closed
  reciprocal := p.reciprocal
  edge := p.edge
  core := p.core
  load := p.load

theorem ends (t : P.diagram.End) :
    let x := p.pres.toSeating.ends t
    let y := (present p hl hk).pres.toSeating.ends t
    y.1 = span (S) r.1 x.1 ∧ y.2.val = start (S) r.1 x.1.1 x.1.2 + x.2.val :=
  seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating t

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Preparing the reciprocal channel array once per host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring Finset

variable (F : Type) [Field F] {m d t : ℕ} (hm : m ≤ t) (hd : 2 ^ d ≤ t)
include hm hd

private theorem check_code (k : B d) :
    Cheap F 0 t (.pair (.addr m) (.addr m)) (.addr d)
      (fun x => if x.1 = x.2 then k else 0) 7 := by
  have hw : d ≤ t := Nat.lt_two_pow_self.le.trans hd
  have ha : (Format.pair (.addr m) (.addr m)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have hb : (Format.pair (.addr d) (.addr d)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have kk := Cheap.const F ha hb (k, 0)
  have h := (kk.pair (cheap_eq F hm)).comp ((cheap_select F d).widen hw)
  convert h.mono (d := 7) (by decide) using 1
  funext x
  simp

abbrev Masks (m d : ℕ) := Format.vec m (.vec d (.addr d))

def reverse (x : (Neighborhood.Rows m d).obj) : (Masks m d).obj :=
  fun i j => ∑ k, if x (x i j) k = i then k else 0

theorem cheap_reverse : Cheap F m t (Neighborhood.Rows m d) (Masks m d) reverse 24 := by
  have hw : d ≤ t := Nat.lt_two_pow_self.le.trans hd
  have hp : (Perm m).width ≤ 2 ^ m * (100 + t) ^ 2 :=
    (column_width m hm).trans (by gcongr; omega)
  have pos := Cheap.const F (Neighborhood.width hm hd) hp id
  have get := Cheap.lookup F m t (.addr m) hm (by simpa)
  have pair (j k : B d) : Cheap F m t (Neighborhood.Rows m d) (Column m d)
      (fun x i => if x (x i j) k = i then k else 0) 14 := by
    have col := ((Neighborhood.column F hm hd k).pair (Neighborhood.column F hm hd j)).comp get
    exact ((col.pair pos).zip.comp (Cheap.map _ fun _ => check_code F hm hd k)).mono (by decide)
  let D := Format.vec d (.vec d (.vec m (.addr d)))
  let A := Format.vec m (.vec d (.vec d (.addr d)))
  have ha : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [A, Format.width_vec, Format.width_addr]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (t * t) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have eq : D.width = A.width := by simp only [D, A, Format.width_vec]; ring
  have all := Cheap.share _ (fun j => Cheap.share _ (pair j) hd) hd
  have swap : Cheap F m t D A (fun x i j k => x j k i) 4 :=
    Cheap.project F (eq.le.trans ha) ha (fun i => (i.2.1, i.2.2.1, i.1, i.2.2.2)) (fun _ _ => rfl)
  have sums : Cheap F 0 t (.vec d (Column d d)) (Column d d) (fun x j => ∑ k, x j k) 12 := by
    have lift {A D : Format} {f : A.obj → D.obj} {c} (h : Cheap F d t A D f c) :
        Cheap F 0 t A D f (c + 1) := by
      obtain ⟨n, hn, hc⟩ := h
      refine ⟨n, hn, hc.trans ?_⟩
      rw [pow_zero, one_mul, pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    exact lift (Cheap.map _ fun _ => lift (SpanPlan.cheap_sum F hw))
  exact ((all.comp swap).comp (Cheap.map _ fun _ => sums)).mono (by decide)

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-! # Local relabeling after reciprocal channels have been computed -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring

variable {F : Type} [Field F] (D : Template F)

local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "Q" => Masks m d
local notation "A" => D.format.pair Q

private def nav (r : D.format.obj) : (Neighborhood.Rows m d).obj := D.nav r

private def emit (x : (A).obj) : (template D).format.obj :=
  (fun i => ((x.1.1 i).1, fun z => (key D.scheme).serial ((x.1.1 i).2 z, x.2 i)), x.1.2)

private theorem emit_net : Circuit F (A) (template D).format (emit D)
    ((A).width + 2 * (template D).format.width) := by
  let K := key D.scheme
  let e : slots (word K.width) ≃ K.pins :=
    @Fintype.equivOfCardEq _ _ (slotsFintype _) K.finite ((card_slots _).trans (wd_word _))
  have he (x : K.obj) (i) : (Format.addr K.width).code (K.serial x) i = K.code x (e i) := by
    rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  let pick (i : B m) (j : B D.scheme.h) : K.pins → (A).pins
    | .inl a => .inl (.inl (i, .inr (j, a)))
    | .inr a => .inr (i, a)
  let read : (template D).format.pins → (A).pins
    | .inl (i, .inl a) => .inl (.inl (i, .inl a))
    | .inl (i, .inr (j, a)) => pick i j (e a)
    | .inr a => .inl (.inr a)
  refine Circuit.project read ?_
  rintro x (⟨i, j | ⟨j, a⟩⟩ | z)
  · rfl
  · refine (he ((x.1.1 i).2 j, x.2 i) a).trans ?_
    change _ = (A).code x (pick i j (e a))
    cases e a <;> rfl
  · rfl

def cost := 8 * D.format.width + 2 * (template D).format.width + 2 * (2 ^ m * (100 + m + 2 ^ d) ^ 24)

/-- Long-address comparisons are shared by all blocks. Per occurrence
only the old label and the short reciprocal array are copied. -/
theorem record_net : Circuit F D.format (template D).format (record D) (cost D) := by
  have get : Circuit F D.format (Neighborhood.Rows m d) (nav D)
      (D.format.width + 2 * (Neighborhood.Rows m d).width) :=
    Circuit.project (fun q => .inl (q.1, .inl q.2)) (fun _ _ => rfl)
  obtain ⟨n, hn, hc⟩ := cheap_reverse F (Nat.le_add_right m (2 ^ d)) (Nat.le_add_left (2 ^ d) m)
  have c := ((Circuit.id F D.format).pair (get.comp hn)).comp (emit_net D)
  refine c.mono ?_
  unfold cost
  rw [show (A).width = D.format.width + (Q).width from Format.width_pair .., add_assoc 100]
  omega

end Unification.OmegaNetworks.Compression.Assembly.Merge
end

/-!
# Merged exterior payloads

Each old span is one fragment. At the sending end use the old order.
At the receiving end group by destination lane, then old lane. Both
lists name each fragment by its sending index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

theorem ordered {v : S.Vtx} {i j : B S.e}
    (hi : S.peer r (v, i) = none) (hj : S.peer r (v, j) = none)
    (hc : band S r v i = band S r v j) (ho : i < j) :
    start S r v i + S.width r (v, i) ≤ start S r v j := by
  apply before _ _ hc
  have hi' := Option.map_eq_none_iff.mp hi
  have hj' := Option.map_eq_none_iff.mp hj
  simpa [order, mate, hi', hj'] using ho

abbrev dim := S.k + (S.d + 2 + S.e)

abbrev cat {i j : ℕ} (a : B i) (b : B j) : B (i + j) := (Match.rowIndex i j).symm (a, b)

def slot (b : Bool) (P : Pattern F S.d S.k S.e) (v : B S.k) (i : B S.e) :=
  cat v (cat (if b then lane P v i else 0) i)

def pos (b : Bool) (t : S.Span) : B (S.h + dim S) :=
  cat t.1.2.1 (slot S b (S.pattern r t.1) t.1.2.2 t.2)

def fragment (w : ℕ) (b : Bool) (P : Pattern F S.d S.k S.e)
    (z : B S.h) (j : B (dim S)) : (SpanPlan.header w 0 (S.h + dim S)).obj :=
  let v := (Match.rowIndex S.k (S.d + 2 + S.e) j).1
  let i := (Match.rowIndex (S.d + 2) S.e (Match.rowIndex S.k (S.d + 2 + S.e) j).2).2
  let n := if P.peer v i = none ∧ j = slot S b P v i then P.width v i else 0
  (0, Fin.ofNat (2 ^ w) n, cat z (slot S false P v i))

def program (w : ℕ) : SpanProgram S 0 w (dim S) :=
  fun l z => (fragment S w false (S.decode l) z, fun _ => fragment S w true (S.decode l) z)

def list (w : ℕ) (b : Bool) (i : B S.m) (j : B (S.h + dim S)) :=
  let z := Match.rowIndex S.h (dim S) j
  fragment S w b (S.decode ((r i).2 z.1)) z.1 z.2

theorem send (w : ℕ) : (program S w).send r = list S r w false := rfl

theorem no_suffix {m : ℕ} (v : B m) : Match.rowIndex m 0 v = (v, 0) := by
  apply (Match.rowIndex m 0).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  change v.val = 0 + 1 * v.val
  omega

theorem take (w : ℕ) : (program S w).take r = list S r w true := by
  funext i j
  simp only [SpanProgram.take, SpanProgram.plan, SpanProgram.reorder, no_suffix, program, list]

theorem row_entry (w : ℕ) (b : Bool) (q : S.Span) :
    list S r w b q.1.1 (pos S r b q) =
      (0, Fin.ofNat (2 ^ w) (S.borderLen r q), pos S r false q) := by
  simp only [list, fragment, pos, slot, cat, Equiv.apply_symm_apply, Scheme.pattern, and_true]
  simp only [Scheme.borderLen, Scheme.peer, Scheme.pattern, Scheme.width, Option.map_eq_none_iff]

theorem row_cover (w : ℕ) (b : Bool) (i : B S.m) (j : B (S.h + dim S))
    (hj : 0 < (list S r w b i j).2.1.val) :
    ∃ q, 0 < S.borderLen r q ∧ q.1.1 = i ∧ pos S r b q = j := by
  obtain ⟨⟨z, a⟩, rfl⟩ := (Match.rowIndex S.h (dim S)).symm.surjective j
  let p := S.decode ((r i).2 z)
  let v := (Match.rowIndex S.k (S.d + 2 + S.e) a).1
  let n := (Match.rowIndex (S.d + 2) S.e (Match.rowIndex S.k (S.d + 2 + S.e) a).2).2
  simp only [list, Equiv.apply_symm_apply, fragment] at hj
  change 0 < (Fin.ofNat (2 ^ w) (if p.peer v n = none ∧ a = slot S b p v n then p.width v n else 0)).val at hj
  split at hj
  · rename_i he
    refine ⟨((i, z, v), n), ?_, rfl, ?_⟩
    · have hw := lt_of_lt_of_le hj (Nat.mod_le _ _)
      simp only [Scheme.borderLen, Scheme.peer, Option.map_eq_none_iff, Scheme.width]
      change 0 < if p.peer v n = none then p.width v n else 0
      rwa [ite_eq_left he.1]
    · exact congrArg (cat z) he.2.symm
  · simp at hj

end Unification.OmegaNetworks.Compression.Assembly.Merge
end
