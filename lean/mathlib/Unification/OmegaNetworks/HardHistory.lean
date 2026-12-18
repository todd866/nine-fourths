-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardTrail

/-! # Retaining the original ordering of exposed spans -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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
end Unification.OmegaNetworks.Assembly
end

/-!
# Anchors for a local history

Slots of an old table, a matched gadget or an unmatched equality
constraint are identified before the contraction. This lets a
short description name slots by bundle and offset.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Subround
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

end Unification.OmegaNetworks.Assembly.History.Subround
end

/-!
# Hidden spans of a wire-saving subround

The two halves of each old bundle are internal at their own station.
A supply bundle is internal only if its two parties have merged.
Both kinds retain their original offset ordering.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Subround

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

end Unification.OmegaNetworks.Assembly.History.Subround
end

/-!
# Exposed spans of a contracted station

A surviving unit supplies one new span at each end. The old exterior
spans keep all their own offsets. These are exactly the arguments of
the new station, up to reordering.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.History.Subround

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

end Unification.OmegaNetworks.Assembly.History.Subround
end

/-! # Positive occurrences contain a whole unit or a full tether span -/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet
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

end Unification.OmegaNetworks.Packing.HostNet
end

/-!
# Counting the active atoms at a contracted station

A nonempty old station and an unmatched equality constraint each
consume at least one unit of the old load. Each role of a matched
gadget charges to a distinct wire incidence. Scalar stations may
instead be evaluated when their last port is removed.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing.HostNet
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

end Unification.OmegaNetworks.Packing.HostNet
end

/-! # Short names for wire ends across adjacent host positions -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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
end Unification.OmegaNetworks.Assembly
end

/-!
# Local identifiers inside a contracted cell

An atom is specified by a reverse hop to the occurrence that paid for
it, its block, and either a station tag, a gadget role and stub, or
an equality tag. The same short names can be reused at other cells.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Navigation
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

end Unification.OmegaNetworks.Assembly.Navigation
end

/-! # Short local names for incident and hidden spans -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Navigation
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

end Unification.OmegaNetworks.Assembly.Navigation
end

/-! # Naming and counting output spans in a local record -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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
end Unification.OmegaNetworks.Assembly
end

/-!
# Emitting raw history keys

A stamp contains the block and the optional return hop to the original
host. One stub number completes the record for an old wire end. For a
matched pair the two rows are in thick, thin order.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Navigation
open Coloring Packing HostNet History.Subround Spectral.Tensor
open scoped Classical

namespace Emission

abbrev Stamp (d h : ℕ) := Option (B d) × B h
abbrev Tip (d w h : ℕ) := Stamp d h × B w

variable {d w h b : ℕ}

def station (x : Stamp d h) : AtomKey d w h := (x, .inl ())
def checker (x : Stamp d h) : AtomKey d w h := (x, .inr (.inr ()))

def party (col : Bool) (tips : Fin 2 → Bool → Tip d w h) (j : Fin 6) : AtomKey d w h :=
  let c := roleCode col j
  let x := tips c.1 c.2
  (x.1, .inr (.inl (x.2, j)))

def stub (x : Tip d w h) (side : Bool) : StubKey d w h := ((checker x.1, side), x.2)

def exterior (x : Stamp d h) (j : B w) : SpanKey d w h b := .inl ((station x, false), j)

def demand (x : Tip d w h) (side : Bool) : SpanKey d w h b := .inl (stub x side)

def supply (col : Bool) (tips : Fin 2 → Bool → Tip d w h) (kind : Match.Kind b) (side : Bool) :
    SupplyKey d w h b :=
  (side, match kind with
    | .inl (j, k) => .inl (party col tips (cond side (sixPair j).2 (sixPair j).1), j, k)
    | .inr k => .inr (stub (tips 1 side) side, k))

/-- A loop has one hidden name. Both of its ends refer to its source. -/
def pointer (col : Bool) (tips : Fin 2 → Bool → Tip d w h)
    (kind : Match.Kind b) (loop side : Bool) : Bool × SpanKey d w h b :=
  (loop, .inr (supply col tips kind (if loop then false else side)))

/-- An equality constraint reads its old full-width end and one
separate span per replacement bundle. All reads start at offset zero. -/
def check (tips : Bool → Tip d w h) (loop side : Bool) :
    Option (Fin b) → Bool × SpanKey d w h b
  | none => (true, demand (tips side) side)
  | some k => pointer false (fun _ => tips) (.inr k) loop side

end Emission

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (q : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def stamp (v : G.V × Cell h) : Emission.Stamp d h :=
  (q.reverse (g.route m col v.1 v.2).1 v.1, cellIndex h v.2)

def tip (e : G.E) (side : Bool) : Emission.Tip d w h :=
  (q.stamp g m col (Scheme.side G e side, G.ix e), q.stub e side)

def tips (t : m.items) (j : Fin 2) := q.tip g m col (m.pairEdge (t, j))

theorem atom_station (v : G.diagram.V) :
    q.atomKey g m col (.inl v) = Emission.station (q.stamp g m col (G.units.place v)) := rfl

theorem atom_checker (v : G.V × Cell h) :
    q.atomKey g m col (.inr (.inr v)) = Emission.checker (q.stamp g m col v) := rfl

theorem atom_party (t : m.items) (j : Fin 6) :
    q.atomKey g m col (.inr (.inl ⟨t, j⟩)) = Emission.party col (q.tips g m col t) j := by
  have he : g.rep m col t j = (Scheme.side G (G.via g m col j t) (roleCode col j).2,
      G.ix (G.via g m col j t)) := by rw [G.role]; cases (roleCode col j).2 <;> rfl
  change (q.stamp g m col (g.rep m col t j), _) = _
  rw [he]
  rfl

theorem stub_eq (e : G.E) (s : Bool) :
    q.stubKey g m col e s = Emission.stub (q.tip g m col e s) s := rfl

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def eventTips : g.Supply m P i → Fin 2 → Bool → Emission.Tip d w h
  | .inl ⟨t, _, _⟩ => q.tips g m col t
  | .inr (e, _) => fun _ => q.tip g m col e.val

def eventKind : g.Supply m P i → Match.Kind P.b
  | .inl ⟨t, j, k⟩ => .inl (j, k.castLE (by
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (P.cost _ (i t).2.property).le))
  | .inr (_, j) => .inr j

theorem supply_eq (e : g.Supply m P i) (s : Bool) :
    q.supplyKey g m col P i e s =
      Emission.supply col (q.eventTips g m col P i e) (eventKind g m P i e) s := by
  rcases e with ⟨t, j, a⟩ | ⟨t, a⟩
  · cases s <;> simp only [supplyKey, supplyAtom, Grouping.supplies, eventKind, eventTips,
      Emission.supply, Bool.cond_false, Bool.cond_true, atom_party]
  · rfl

theorem hidden_old (e : G.E) (s : Bool) :
    q.hiddenKey g m P i (cond s (.inr (.inl e)) (.inl e)) =
      Emission.demand (q.tip g m (g.layout m P i) e s) s := by cases s <;> rfl

theorem hidden_new (e : g.Supply m P i) (s : Bool) :
    let c := g.layout m P i
    (true, q.hiddenKey g m P i (.inr (.inr e))) =
      Emission.pointer c (q.eventTips g m c P i e) (eventKind g m P i e) true s := by
  simp only [hiddenKey, Emission.pointer, ite_true, supply_eq]

end Unification.OmegaNetworks.Assembly.Navigation

namespace Unification.OmegaNetworks.Assembly.Navigation
open Coloring Packing History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
    (P : Gadget F) (G : HostNet F L h (P.b * z))
    {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
    (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
    {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
    (q : Navigation G d S.e)

theorem visible_old (e : p.BorderSpan) :
    q.faceKey P G g m i p (.inl e) =
      Emission.exterior (q.stamp g m (g.layout m P i) (G.units.place e.val.1)) e.val.2 := rfl

theorem visible_new (e : g.Survivors m P i) (s : Bool) :
    let c := g.layout m P i
    (false, q.faceKey P G g m i p (.inr (e, s))) =
      Emission.pointer c (q.eventTips g m c P i e.val) (eventKind g m P i e.val) false s := by
  simp only [faceKey, Emission.pointer, Bool.false_eq_true, ite_false, supply_eq]

end Unification.OmegaNetworks.Assembly.Navigation
end

/-! # Reading the stub and reverse hop of an emitted contact -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Posting
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha

theorem record_stub (c : Color (h - a)) (e : (H).E) :
    (((p.records a ha g c ((H).src e)).2.1 (cellIndex _ ((H).ix e))).2 ((q).stub e false)).2 =
      ((q).slot ((H).src e) ((H).dst e), (q).stub e true) := by
  change G.E at e
  change (p.localStub (G.src e) ((splitCell a ha).symm
    (ancestor ha (G.ix e), (cellIndex _).symm (cellIndex _ (suffix a (G.ix e)))))
    (p.stub e false)).2 = _
  rw [Equiv.symm_apply_apply, show (ancestor ha _, suffix a _) = splitCell a ha (G.ix e) from rfl,
    Equiv.symm_apply_apply]
  exact p.local_slot e

/-- Read the opposite stub at a given grouped occurrence. -/
def receiving (v : G.V × Cell a) (b : B (h - a)) (s : B S.e) :=
  (S.decode ((r (p.host v.1)).2 (p.block ((splitCell a ha).symm
    (v.2, (cellIndex _).symm b))))).peer 0 s

omit [Fintype T] in
theorem receiving_eq (e : (H).E) :
    p.receiving a ha ((H).dst e) (cellIndex _ ((H).ix e)) ((q).stub e true) =
      some ((q).slot ((H).dst e) ((H).src e), 0, (q).stub e false) := by
  change G.E at e
  unfold receiving
  rw [Equiv.symm_apply_apply]
  change (S.decode ((r (p.host (G.dst e))).2
    (p.block ((splitCell a ha).symm (splitCell a ha (G.ix e)))))).peer 0 (p.stub e true) = _
  rw [Equiv.symm_apply_apply]
  exact p.link e true

omit [Fintype T] in
theorem reverse_eq (e : (H).E) :
    (q).reverse ((H).dst e) ((H).src e) =
      if (H).dst e = (H).src e then none else
        (p.receiving a ha ((H).dst e) (cellIndex _ ((H).ix e)) ((q).stub e true)).map Prod.fst := by
  rw [receiving_eq]
  rfl

variable (m : Matchings a ha g) (ctl : p.Controls hu a ha g m)

local notation "data" => p.records a ha g m.color

/-- Locate the receiving stub of the thick mate of a sampled thin row. -/
def mateAddress {d n e l : ℕ} (x : (Match.Input d n e e l).obj) (b : B n) : B n × B e :=
  let ctrl := (Match.rows x).control
  let i := Match.rowIndex n e (ctrl.2 (Match.sampleRow ctrl.1 b))
  (i.1, ((x.2.1 i.1).2 i.2).2.2)

include ctl in
theorem mateAddress_eq (col : Bool) (v : (H).V) (b : Cell (h - a))
    (hm : (g.route m col v b).1 ≠ v) :
    ∃ e : (H).E, (H).src e = v ∧ (H).dst e = (g.route m col v b).1 ∧
      mateAddress (data v) (cellIndex _ b) = (cellIndex _ ((H).ix e), (q).stub e true) := by
  cases col
  · exact (hm rfl).elim
  let chart := p.chart hu a ha g m ctl
  let row := Match.rows (data v)
  let i := Match.sampleRow row.control.1 (cellIndex _ b)
  have hs : row.control.1 i = true := by
    have hh := (chart.stubs.motion_spec _ _ chart.records chart.controls
      (g.loc v b) b (chart.labels v b)).1
    change row.control.1 i = _ at hh
    rw [hh]
    cases he : m.plan (g.loc v b) b with
    | none =>
      exfalso
      apply hm
      change ((m.plan (g.loc v b) b).getD (g.loc v b)).1 = v
      rw [he]
      rfl
    | some _ => rfl
  obtain ⟨j, hj⟩ := (chart.marks (v, i)).mp hs
  have hjv : (H).src j.val = v := congrArg Prod.fst hj
  have hji : chart.stubs.pos j.val = i := congrArg Prod.snd hj
  have hjb : (H).ix j.val = b := by
    apply (cellIndex _).injective
    have hb := Match.sampleRow_block row.control.1 (cellIndex _ b)
    change (Match.rowIndex _ _ i).1 = _ at hb
    rw [← hji, Match.Stubs.pos, Equiv.apply_symm_apply] at hb
    exact hb
  let e := m.mate j
  have he : (H).src e = v := (congrArg Sigma.fst (m.spec j).2.1).trans hjv
  have hd : (H).dst e = (g.route m true v b).1 := by
    rw [← hjv, ← hjb, g.route_thin m true j]
    rfl
  refine ⟨e, he, hd, ?_⟩
  have hp := chart.controls.mate j
  change chart.stubs.pos e = (Match.rows (data ((H).src j.val))).control.2 (chart.stubs.pos j.val) at hp
  rw [hjv, hji] at hp
  unfold mateAddress
  dsimp only
  rw [← hp, Match.Stubs.pos, Equiv.apply_symm_apply, ← he]
  have hr := congrArg Prod.snd (p.record_stub hu a ha g m.color e)
  exact Prod.ext rfl hr

include ctl in
theorem reverse_move (col : Bool) (v : (H).V) (b : Cell (h - a)) :
    let t := (g.route m col v b).1
    let addr := mateAddress (data v) (cellIndex _ b)
    (q).reverse t v = if t = v then none else (p.receiving a ha t addr.1 addr.2).map Prod.fst := by
  dsimp only
  by_cases hm : (g.route m col v b).1 = v
  · rw [ite_eq_left hm]
    exact ite_eq_left hm
  obtain ⟨e, hs, hd, he⟩ := p.mateAddress_eq hu a ha g m ctl col v b hm
  rw [he, ← hd, ← hs]
  exact p.reverse_eq hu a ha e

end Unification.OmegaNetworks.Assembly.Scheme.Posting
end

/-!
# Reading the raw history keys from row and movement records

A moved occurrence needs the return stub of the sampled row's mate.
The other three fields are the block, orientation and stub in an old
edge record. The computation uses no global edge identifier.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Packing
open scoped Classical

namespace Navigation.Emission

variable {V : Type} {d h w ℓ : ℕ}
    (nav : V → B d → V) (data : V → (Match.Input d h w w ℓ).obj)
    (recv : V → B h → B w → Option (B d)) (col : Bool)

def stampAt (v : V) (t : B h) : Stamp d h :=
  let dst := (Match.follow nav v (Match.action col (data v) t)).1
  let addr := Scheme.Posting.mateAddress (data v) t
  (if dst = v then none else recv dst addr.1 addr.2, t)

def tipAt (v : V) (i : B (h + w)) (side : Bool) : Tip d w h :=
  let (b, j) := Match.rowIndex h w i
  let dst := (((data v).2.1 b).2 j).2
  let host := cond side (nav v dst.1) v
  (stampAt nav data recv col host b, cond side dst.2 j)

def partyTips (v : V) (i : B (h + w)) (j : Fin 2) :=
  tipAt nav data recv col v (if j = 0 then (Match.rows (data v)).control.2 i else i)

def supplyTips {b : ℕ} (e : Match.Candidate V (h + w) b) : Fin 2 → Bool → Tip d w h :=
  match e.2 with
  | .inl _ => partyTips nav data recv col e.1.1 e.1.2
  | .inr _ => fun _ => tipAt nav data recv col e.1.1 e.1.2

end Navigation.Emission

namespace Scheme.Posting
open Navigation.Emission

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (col : Bool)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "data" => p.records a ha g m.color

def recv (v : (H).V) (t : B (h - a)) (i : B S.e) : Option (B S.d) :=
  (p.receiving a ha v t i).map Prod.fst

include ctl in
theorem stamp_eq (v : (H).V) (t : Cell (h - a)) :
    (q).stamp g m col (v, t) =
      stampAt (p.groupNav a) data (p.recv a ha) col v (cellIndex _ t) := by
  have he := congrArg Prod.fst ((c).moved col v t)
  change (Match.follow _ v (Match.action col (data v) (cellIndex _ t))).1 = (g.route m col v t).1 at he
  let addr := mateAddress (data v) (cellIndex _ t)
  let f (w : (H).V) := if w = v then none else p.recv a ha w addr.1 addr.2
  have hr : (q).reverse (g.route m col v t).1 v = f (g.route m col v t).1 :=
    p.reverse_move hu a ha g m ctl col v t
  exact Prod.ext (hr.trans (congrArg f he.symm)) rfl

theorem tip_eq (e : (H).E) (b : Bool) :
    (q).tip g m col e b =
      tipAt (p.groupNav a) data (p.recv a ha) col ((H).src e) ((c).stubs.pos e) b := by
  have hpos : Match.rowIndex _ _ ((c).stubs.pos e) =
      (cellIndex _ ((H).ix e), (q).stub e false) := Equiv.apply_symm_apply _ _
  have hdst : p.groupNav a ((H).src e) ((q).slot ((H).src e) ((H).dst e)) = (H).dst e :=
    (c).contacts e
  unfold tipAt
  rw [hpos]
  simp only [p.record_stub hu a ha g m.color e, hdst]
  cases b <;> simp only [Navigation.tip, Scheme.side, Bool.cond_false, Bool.cond_true,
    p.stamp_eq hu a ha g m ctl] <;> rfl

theorem tips_eq (t : m.items) :
    (q).tips g m col t =
      partyTips (p.groupNav a) data (p.recv a ha) col ((H).src t.val) ((c).stubs.pos t.val) := by
  have hp : (Match.rows (data ((H).src t.val))).control.2 ((c).stubs.pos t.val) =
      (c).stubs.pos (m.mate t) := ((c).controls.mate t).symm
  have hs : (H).src (m.mate t) = (H).src t.val := congrArg Sigma.fst (m.spec t).2.1
  funext j b
  fin_cases j
  · change (q).tip g m col (m.mate t) b = tipAt _ _ _ _ _ _ _
    rw [p.tip_eq hu a ha g m ctl, hs, ← hp]
    rfl
  · exact p.tip_eq hu a ha g m ctl col t.val b

variable (P : Gadget F) (i : g.Choice m P)

theorem eventTips_eq (e : g.Supply m P i) :
    (q).eventTips g m col P i e =
      supplyTips (p.groupNav a) data (p.recv a ha) col ((c).event P i e) := by
  rcases e with ⟨t, j, s⟩ | ⟨t, s⟩
  · exact p.tips_eq hu a ha g m ctl col t
  · funext j b
    exact p.tip_eq hu a ha g m ctl col t.val b

theorem eventKind_eq (e : g.Supply m P i) :
    Navigation.eventKind (G := H) g m P i e = ((c).event P i e).2 := by
  rcases e with ⟨t, j, s⟩ | ⟨t, s⟩ <;> rfl

/-- Both endpoints use their old offset, even if the occurrence moves. -/
theorem old_offset (e : (H).E) (s : Bool) (t : Fin u) :
    let name := tipAt (p.groupNav a) data (p.recv a ha) col ((H).src e) ((c).stubs.pos e) s
    let j := p.toSeating.ends (endBit G e s t)
    j.1.2 = name.2 ∧ j.2.val = t.val := by
  dsimp only
  rw [← p.tip_eq hu a ha g m ctl]
  obtain ⟨he, ht⟩ := p.ordered e s t
  exact ⟨congrArg Prod.snd he, ht⟩

/-- Reading either address gives the anchor of the corresponding factor,
so the opposite endpoint can be located from this same event. -/
theorem event_anchor (e : g.Supply m P i) (s : Bool) :
    let j := (c).event P i e
    let path := Match.paths (p.groupNav a) data col j
    (c).site ((H).anchor g m col (Navigation.supplyAtom (G := H) g m P i e s)) =
      Match.readPath (p.groupNav a) j.1.1 (cond s path.2 path.1) := by
  have he := (c).read_event P i col e
  dsimp only
  rw [Navigation.supply_anchor (G := H) g m col P i e s]
  cases s
  · exact (congrArg Prod.fst he).symm
  · exact (congrArg Prod.snd he).symm

end Scheme.Posting
end Unification.OmegaNetworks.Assembly
end

/-!
# Comparing rooted neighborhoods by short addresses

A walk is recorded last hop first. Equality of two neighborhoods
requires the same local records along every bounded walk and the
same coincidence pattern of visited hosts. Absolute names may differ.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window
open Coloring Match Navigation.Emission
open scoped Classical

variable {V W X : Type} {d h e ℓ : ℕ}

def visit (nav : V → B d → V) (root : V) (path : List (B d)) :=
  path.foldr (fun i v => nav v i) root

structure Env (V X : Type) (d h e ℓ : ℕ) where
  nav : V → B d → V
  data : V → (Input d h e e ℓ).obj
  recv : V → B h → B e → Option (B d)
  extra : V → X
  root : V

namespace Env
variable (α : Env V X d h e ℓ)
def node := visit α.nav α.root
abbrev stamp := stampAt α.nav α.data α.recv
abbrev tip := tipAt α.nav α.data α.recv
abbrev tips := partyTips α.nav α.data α.recv
abbrev supplies {b : ℕ} := supplyTips (b := b) α.nav α.data α.recv
end Env

variable (α : Env V X d h e ℓ) (β : Env W X d h e ℓ)

def Related (n : ℕ) (v : V) (w : W) : Prop :=
  ∃ path, path.length ≤ n ∧ α.node path = v ∧ β.node path = w

structure Agree (n : ℕ) : Prop where
  same : ∀ p q, p.length ≤ n → q.length ≤ n →
    (α.node p = α.node q ↔ β.node p = β.node q)
  data : ∀ p, p.length ≤ n → α.data (α.node p) = β.data (β.node p)
  recv : ∀ p, p.length ≤ n → α.recv (α.node p) = β.recv (β.node p)
  extra : ∀ p, p.length ≤ n → α.extra (α.node p) = β.extra (β.node p)

variable {α β} {v v' : V} {w w' : W} {n k : ℕ}

theorem Agree.symm (a : Agree α β n) : Agree β α n :=
  ⟨fun p q h h' => (a.same p q h h').symm, fun p h => (a.data p h).symm,
    fun p h => (a.recv p h).symm, fun p h => (a.extra p h).symm⟩

theorem related_root : Related α β 0 α.root β.root := ⟨[], le_rfl, rfl, rfl⟩

variable (a : Agree α β n) (r : Related α β k v w)

theorem Related.widen (h : k ≤ n) (r : Related α β k v w) : Related α β n v w := by
  obtain ⟨p, hp, hv, hw⟩ := r
  exact ⟨p, hp.trans h, hv, hw⟩

include r in
theorem Related.next (j : B d) : Related α β (k + 1) (α.nav v j) (β.nav w j) := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨j::p, Nat.succ_le_succ hp, rfl, rfl⟩

include a in
theorem Agree.equal (r : Related α β n v w) (s : Related α β n v' w') :
    v = v' ↔ w = w' := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  obtain ⟨q, hq, rfl, rfl⟩ := s
  exact a.same p q hp hq

include a r

theorem Agree.records (hk : k ≤ n) :
    α.data v = β.data w ∧ α.recv v = β.recv w ∧ α.extra v = β.extra w := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨a.data p (hp.trans hk), a.recv p (hp.trans hk), a.extra p (hp.trans hk)⟩

omit a in
theorem Related.follow (x : (Move d ℓ).obj) :
    Related α β (k + 1) (follow α.nav v x).1 (follow β.nav w x).1 := by
  unfold Match.follow
  split_ifs
  · exact r.next _
  · exact r.widen (by omega)

omit a in
theorem Related.path (x : (Match.Path d ℓ).obj) :
    Related α β (k + 2) (readPath α.nav v x).1 (readPath β.nav w x).1 := by
  unfold readPath
  split_ifs
  · exact (r.next _).follow _
  · exact (r.follow _).widen (by omega)

theorem Agree.ends (hk : k + 1 ≤ n) (c : Bool) :
    localEnds α.nav α.data c v = localEnds β.nav β.data c w := by
  have remote : (fun i => action c (α.data (α.nav v i))) =
      (fun i => action c (β.data (β.nav w i))) := by
    funext i
    rw [(a.records (r.next i) hk).1]
  unfold localEnds
  rw [remote, (a.records r (by omega)).1]

theorem Agree.parties (hk : k + 1 ≤ n) (c : Bool) :
    localParties α.nav α.data c v = localParties β.nav β.data c w := by
  funext i
  unfold localParties
  rw [a.ends r hk c, (a.records r (by omega)).1]

theorem Agree.paths (hk : k + 1 ≤ n) (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    Match.paths α.nav α.data c ((v, i), j) = Match.paths β.nav β.data c ((w, i), j) := by
  rcases j with ⟨j, t⟩|t
  · simp only [Match.paths, a.parties r hk c]
  · exact congrFun (a.ends r hk c) i

theorem Agree.stamp (hk : k + 1 ≤ n) (c : Bool) (i : B h) :
    α.stamp c v i = β.stamp c w i := by
  have hd := (a.records r (by omega)).1
  let x := action c (β.data w) i
  have t := r.follow x
  unfold Env.stamp stampAt
  rw [hd]
  change (if (follow α.nav v x).1 = v then none else _, i) =
    (if (follow β.nav w x).1 = w then none else _, i)
  have hr := (a.records t hk).2.1
  have he := a.equal (t.widen hk) (r.widen (by omega))
  dsimp only [x] at *
  simp only [he, hr]

theorem Agree.tip (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) (s : Bool) :
    α.tip c v i s = β.tip c w i s := by
  have hd := (a.records r (by omega)).1
  unfold Env.tip tipAt
  rw [hd]
  cases s
  · exact Prod.ext (a.stamp r (by omega) c _) rfl
  · exact Prod.ext (a.stamp (r.next _) hk c _) rfl

theorem Agree.tips (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) :
    α.tips c v i = β.tips c w i := by
  funext j s
  unfold Env.tips partyTips
  rw [(a.records r (by omega)).1]
  exact a.tip r hk c _ s

theorem Agree.supplies (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    α.supplies c ((v, i), j) = β.supplies c ((w, i), j) := by
  cases j
  · exact a.tips r hk c _
  · exact funext fun _ => funext fun s => a.tip r hk c _ s

end Unification.OmegaNetworks.Assembly.Window
end

/-!
# Gathering histories along bounded walks

Each announcement exchanges all groups in a single payload. Paths
are indexed independently of their endpoints, including when many
paths end at the same host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Window
open Coloring Neighborhood

variable {m d a r : ℕ} {A : Format}

abbrev Walks (r d : ℕ) (A : Format) := Format.vec ((d + 1) * r) A

def reads (r : ℕ) (X : (Fmt.groups m d a A).obj) : (Fmt.groups m d a (Walks r d A)).obj :=
  fun i => ((X i).1, fun j k => (X (walks r (fun x => (X x).1) i k)).2 j)

private def previous (k : B ((d + 1) * (r + 1))) : B ((d + 1) * r) :=
  (path_surjective d r (path d (r + 1) k).2).choose

private def advance (d r : ℕ) (A : Format) (x : (Walks r d A).obj × (B d → (Walks r d A).obj)) :
    (Walks (r + 1) d A).obj :=
  fun k => ((path d (r + 1) k).1.elim x.1 x.2) (previous k)

private theorem continuation (X : (Fmt.groups m d a A).obj) :
    announce (A := Walks r d A) (H := Walks r d A) (O := Walks (r + 1) d A)
      id (advance d r A) (reads r X) = reads (r + 1) X := by
  funext i
  refine Prod.ext (show _ = _ from rfl) ?_
  funext j k
  have hk : path d r (previous k) = (path d (r + 1) k).2 :=
    (path_surjective d r (path d (r + 1) k).2).choose_spec
  simp only [announce, advance, id_eq, reads, walks, Neighborhood.run]
  cases (path d (r + 1) k).1 <;> simp only [Option.elim_none, Option.elim_some, hk]

variable {F : Type} [Field F] {u v n : ℕ} {L : Set (Table F)}

private theorem advance_net :
    let Z := Walks r d A
    let W := Walks (r + 1) d A
    Circuit F (.pair Z (.vec d Z)) W (advance d r A)
      ((Format.pair Z (.vec d Z)).width + 2 * W.width) := by
  intro Z W
  let pin (q : W.pins) : (Format.pair Z (.vec d Z)).pins :=
    (path d (r + 1) q.1).1.elim (.inl (previous q.1, q.2)) (fun z => .inr (z, previous q.1, q.2))
  apply Circuit.project pin
  rintro x ⟨i, j⟩
  change A.code (advance d r A x i) j = _
  simp only [advance, pin]
  cases (path d (r + 1) i).1 <;> rfl

def readCost (m d v n : ℕ) := gatherCost m d v n + 1000 * (2 ^ m * (2 ^ d * (m + v) + v))

private theorem cost_bound (Z W : Format) (hz : 2 ^ a * Z.width ≤ v) (hw : 2 ^ a * W.width ≤ v) :
    announceCost m d a v n Z Z (4 * Z.width)
      (4 * ((Format.pair Z (.vec d Z)).width + 2 * W.width)) ≤ readCost m d v n := by
  have h₁ := Nat.mul_le_mul_left (2 ^ m) hz
  have h₂ := Nat.mul_le_mul_left (2 ^ m * 2 ^ d) hz
  have h₃ := Nat.mul_le_mul_left (2 ^ m) hw
  simp only [announceCost, readCost, Fmt.groups, Fmt.bank, Format.width_vec, Format.width_pair, Format.width_addr]
  ring_nf at h₁ h₂ h₃ ⊢
  omega

theorem reads_net {I : Type*} (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (X : I → (Fmt.groups m d a A).obj) (hx : ∀ i, Fmt.Reciprocal (.vec a A) (X i))
    (hr : 2 ^ a * (Walks r d A).width ≤ v) :
    Computes F u L (Fmt.groups m d a A) (Fmt.groups m d a (Walks r d A))
      X (fun i => reads r (X i)) (fun _ => 1) ((r + 1) * readCost m d v n) := by
  induction r with
  | zero =>
    let E := Fmt.groups m d a A
    let O := Fmt.groups m d a (Walks 0 d A)
    have c : Circuit F E O (reads 0) (E.width + 2 * O.width) := by
      let pin : O.pins → E.pins
        | (i, .inl j) => (i, .inl j)
        | (i, .inr (j, _, k)) => (i, .inr (j, k))
      apply Circuit.project pin
      rintro x ⟨i, j|⟨j, k, l⟩⟩ <;> rfl
    refine (Computes.of_map (Map.circuit hu c) (fun _ => rfl)).mono ?_
    simp only [E, O, Fmt.groups, Fmt.bank, Walks, Format.width_vec, Format.width_pair, Format.width_addr,
      mul_zero, pow_zero, one_mul, readCost, zero_add] at hr ⊢
    have hh := Nat.mul_le_mul_left (2 ^ m) hr
    ring_nf at hh ⊢
    omega
  | succ r ih =>
    let Z := Walks r d A
    let W := Walks (r + 1) d A
    have hz : 2 ^ a * Z.width ≤ v := le_trans (Nat.mul_le_mul_left _ (by
      unfold Z Walks
      simp only [Format.width_vec]
      gcongr; omega)) hr
    have h := computes_announce (L := L) hu ht (show (Format.vec a Z).width ≤ v by simpa using hz)
      (fun i => reads r (X i)) hx (Map.circuit hu (Circuit.id F Z))
      (Map.circuit hu (advance_net (r := r) (d := d) (A := A)))
    have hk := (ih hz).comp (h.mono (cost_bound Z W hz hr))
    rw [show (fun i => announce id (advance d r A) (reads r (X i))) = (fun i => reads (r + 1) (X i)) from funext (fun i => continuation (X i))] at hk
    simpa only [one_mul, Nat.succ_mul] using hk

end Unification.OmegaNetworks.Assembly.Window
end

/-! # Local adjacency from slot equality masks and edge flags -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Group
open Coloring

abbrev Checks (q d : ℕ) := Format.pair (.vec q (.vec d (.vec q .bit))) (.vec q (Flags d))
abbrev Adjacency (q : ℕ) := Format.vec q (Flags q)

variable {q d t : ℕ}

def adjacency (x : (Checks q d).obj) (i k : B q) : Bool × Bool :=
  (decide (∃ j, x.1 i j k = true ∧ (x.2 i j).1 = true),
   decide (∃ j, x.1 i j k = true ∧ (x.2 i j).2 = true))

variable (F : Type) [Field F]

private theorem any_flags (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (Flags d) .bit
      (fun a => decide (∃ j, (a j).1 = true ∧ (a j).2 = true)) 3 := by
  let f (z : Bool × Bool) := z.1 && z.2
  have both := Circuit.map (A := .pair .bit .bit) (D := .bit) (fun _ : B d => f)
    (fun _ => Coloring.small (F := F) (A := .pair .bit .bit) (by simp) f)
  have one : Circuit F (.vec d .bit) .bit (fun x => decide (∃ j, x j = true)) (5 * 2 ^ d + 1) := by
    have net := (Install.BNet.any F (B d)).pull (fun i => (i, ()))
    unfold Circuit
    convert net using 1
    · funext a i
      change decide (∃ j, a (j, ()) = true) = _
      simp [Function.comp_apply]
    · simp
      omega
  have net : Circuit F (Flags d) .bit
      (fun a => decide (∃ j, (a j).1 = true ∧ (a j).2 = true))
      (2 ^ d * 200 + (5 * 2 ^ d + 1)) := by
    convert both.comp one using 1
    funext x
    simp [f]
  refine ⟨_, net, ?_⟩
  simp only [Flags, Format.width_vec, Format.width_pair]
  rw [Format.width_bit]
  ring_nf
  omega

theorem cheap_adjacency (hq : 2 ^ q ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (Checks q d) (Adjacency q) adjacency 16 := by
  have ha : (Checks q d).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    simp only [Checks, Flags, Format.width_pair, Format.width_vec]
    rw [Format.width_bit]
    calc
      _ ≤ t * (t * (t * 1)) + t * (t * (1 + 1)) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have hb : (Flags d).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    simp only [Flags, Format.width_pair, Format.width_vec]
    rw [Format.width_bit]
    ring_nf
    omega
  have edge (i k : B q) : Cheap F 0 t (Checks q d) (.pair .bit .bit) (fun x => adjacency x i k) 6 := by
    have l : Cheap F 0 t (Checks q d) (Flags d) (fun x j => (x.1 i j k, (x.2 i j).1)) 4 :=
      Cheap.project F ha hb (fun p => p.2.elim (fun z => .inl (i, p.1, k, z))
        (fun z => .inr (i, p.1, .inl z))) (by rintro x ⟨j, z|z⟩ <;> rfl)
    have r : Cheap F 0 t (Checks q d) (Flags d) (fun x j => (x.1 i j k, (x.2 i j).2)) 4 :=
      Cheap.project F ha hb (fun p => p.2.elim (fun z => .inl (i, p.1, k, z))
        (fun z => .inr (i, p.1, .inr z))) (by rintro x ⟨j, z|z⟩ <;> rfl)
    exact (l.comp (any_flags F hd)).pair (r.comp (any_flags F hd))
  exact (Cheap.share _ (fun i => Cheap.share _ (edge i) hq) hq).mono (by decide)

end Unification.OmegaNetworks.Assembly.Group
end

/-! # Graph and core flags for child hosts -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Child

open Coloring Install Packing
open scoped Classical

variable {m d a h b q t : ℕ} {V : Type}

/-- Select a graph mask and suppress every slot of an idle parent. -/
def fromGroup (X : (Group.Input m d a h b).obj) (core : Bool) : (Input m d).obj :=
  fun i j => ((X i).2.1 && (if core then ((X i).2.2.1 j).2 else ((X i).2.2.1 j).1), (X i).1 j)

theorem presents {X : (Group.Input m d a h b).obj} {g : V ↪ B m}
    {E C : V → Finset V} {l : V × Cell a → Cell h → ℝ} {f : B b → ℝ}
    (H : Group.Presents X g E C l f) (core : Bool) :
    Presents (if core then C else E) g (fromGroup X core) := by
  constructor
  · intro v u
    have live := (H.live (g v)).mpr ⟨v, rfl⟩
    have mask (y : V) : y ∈ (if core then C else E) v ↔
        ∃ j, (X (g v)).1 j = g y ∧ (fromGroup X core (g v) j).1 = true := by
      cases core
      · simpa [fromGroup, live] using H.edge v y
      · simpa [fromGroup, live] using H.core v y
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨y, hy⟩ := H.closed v j
      exact ⟨y, (mask y).mpr ⟨j, hy.symm, congrArg Prod.fst hj⟩, hy.trans (congrArg Prod.snd hj)⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, he, hj⟩ := (mask y).mp hy
      exact ⟨j, Prod.ext hj he⟩
  · intro v hv j
    have he : (X v).2.1 = false := Bool.eq_false_iff.mpr (fun h => hv ((H.live v).mp h))
    simp [fromGroup, he]

private theorem mask_depends (core : Bool) :
    Depends ((Input m d).code ∘ (fun x => fromGroup x core) ∘ (Group.Input m d a h b).code.symm) 2 := by
  let T := Group.Input m d a h b
  rintro ⟨i, j, k | k⟩
  · let live : T.pins := (i, .inr (.inl ()))
    let bit : T.pins := (i, .inr (.inr (.inl (j, if core then .inr () else .inl ()))))
    refine ⟨{live, bit}, Finset.card_le_two, fun x y he => ?_⟩
    have hl := he live (by simp)
    have hb := he bit (by simp)
    cases core <;> exact congrArg₂ (· && ·) hl hb
  · let pin : T.pins := (i, .inl (j, k))
    refine ⟨{pin}, by simp, fun x y he => ?_⟩
    exact (congrFun (T.code.apply_symm_apply x) pin).trans
      ((he pin (by simp)).trans (congrFun (T.code.apply_symm_apply y) pin).symm)

variable (F : Type) [Field F]

theorem fromGroup_circuit (core : Bool) :
    Circuit F (Group.Input m d a h b) (Input m d) (fun X => fromGroup X core)
      ((Group.Input m d a h b).width + 68 * (Input m d).width) :=
  (mask_depends core).bnet F

theorem cheap_fromGroup (core : Bool) (hm : m ≤ t) (hd : 2 ^ d ≤ t)
    (ha : 2 ^ a ≤ t) (hh : 2 ^ h ≤ t) (hb : b ≤ t) :
    Cheap F m t (Group.Input m d a h b) (Input m d) (fun X => fromGroup X core) 5 := by
  refine ⟨_, fromGroup_circuit F core, ?_⟩
  let A := Group.Input m d a h b
  let E := Input m d
  change A.width + E.width + (A.width + 68 * E.width) ≤ _
  have hi : A.width ≤ 2 ^ m * (100 + t) ^ 4 := by
    simp only [A, Group.Input, Fmt.bank, Group.Parcel, Group.Flags,
      Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * t + (1 + (t * (1 + 1) + t * (t * t))) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have ho : E.width ≤ 2 ^ m * (100 + t) ^ 4 := by
    simp only [E, Input, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (1 + t) := by gcongr
      _ ≤ _ := by ring_nf; omega
  calc
    _ ≤ 100 * (2 ^ m * (100 + t) ^ 4) := by omega
    _ ≤ _ := by
      rw [mul_comm 100, pow_succ (100 + t) 4, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right 100 t)

/-- The short core list and the full list need not use the same slot indices. -/
def coreFlags (g : B m → B d → B m) (c : B m → B q → B m) (x : B m) (i : B d) :=
  decide (∃ k, c x k = g x i)

private theorem any_net (hq : 2 ^ q ≤ t) :
    Cheap F 0 t (.vec q .bit) .bit (fun x => decide (∃ i, x i = true)) 2 := by
  have net := (BNet.any F (B q)).rename (Equiv.prodUnique (B q) Unit).symm (.refl _)
  refine ⟨2 * Fintype.card (B q) + 1, ?_, ?_⟩
  · unfold Circuit
    convert net using 1
    funext x u
    change decide (∃ i, x (i, ()) = true) = _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
    rfl
  · rw [Format.width_vec, Format.width_bit, Fintype.card_fin]
    ring_nf
    omega

theorem cheap_coreFlags (hm : m ≤ t) (hd : 2 ^ d ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (.pair (Neighborhood.Rows m d) (Neighborhood.Rows m q))
      (.vec m (.vec d .bit)) (fun x => coreFlags x.1 x.2) 16 := by
  let A := Format.pair (.vec d (.addr m)) (.vec q (.addr m))
  have ha : A.width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_vec, Format.width_vec, Format.width_addr]
    calc
      _ ≤ t * t + t * t := by gcongr
      _ ≤ _ := by ring_nf; omega
  have hb : (Format.pair (.addr m) (.addr m)).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_addr]
    ring_nf
    omega
  have cmp (i : B d) (j : B q) :
      Cheap F 0 t A .bit (fun x => decide (x.2 j = x.1 i)) 5 := by
    have h : Cheap F 0 t A (.pair (.addr m) (.addr m)) (fun x => (x.2 j, x.1 i)) 4 :=
      Cheap.project F ha hb (Sum.elim (fun k => .inr (j, k)) (fun k => .inl (i, k)))
        (by rintro x (k | k) <;> rfl)
    exact h.comp (cheap_eq F hm)
  have one (i : B d) : Cheap F 0 t A .bit (fun x => decide (∃ j, x.2 j = x.1 i)) 8 := by
    have h := (Cheap.share _ (cmp i) hq).comp (any_net F hq)
    convert h using 1 <;> try rfl
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
  have pairWidth : (Format.pair (Neighborhood.Rows m d) (Neighborhood.Rows m q)).width ≤
      2 ^ m * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_vec m, Format.width_vec m, ← mul_add, ← Format.width_pair]
    exact Nat.mul_le_mul_left _ (by simpa only [pow_zero, one_mul] using ha)
  have net := (Cheap.id F pairWidth).zip.comp
    (Cheap.map (h := m) _ (fun _ => Cheap.share _ one hd))
  exact net.mono (by decide)

end Unification.OmegaNetworks.Assembly.Child
end

/-!
# Resolving short child contacts from an old window

Both endpoints are specified relative to a common old host by a
window index and an interval code. Only the mask preparation reads
long host names. The same mask works for every block of that host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Child

open Coloring hiding Rows
open Install Neighborhood
open scoped Classical
variable {m e q k t : ℕ}

def extend (e : ℕ) (u : (Rows m q).obj) : (Rows (m + e) (q + e)).obj :=
  fun x i => (Match.rowIndex m e).symm
    (u (Match.rowIndex m e x).1 (Match.rowIndex q e i).1, (Match.rowIndex q e i).2)

def mask (u : (Rows m q).obj) (g : (Rows (m + e) k).obj) : (Mask m (q + e) k).obj :=
  fun x => maskRows (extend e u) g ((Match.rowIndex m e).symm (x, 0))

theorem index_eq (u : (Rows m q).obj) (g : (Rows (m + e) k).obj) (x : B m) (i j : B q) (v w : B e) :
    index g ((Match.rowIndex m e).symm (u x i, v)) ((Match.rowIndex m e).symm (u x j, w)) =
      select (fun s => mask u g x ((Match.rowIndex q e).symm (i, v)) s ((Match.rowIndex q e).symm (j, w))) := by
  simp only [index, mask, maskRows, extend, Equiv.apply_symm_apply]

private theorem extend_depends :
    Depends ((Rows (m + e) (q + e)).code ∘ extend e ∘ (Rows m q).code.symm) 1 := by
  rintro ⟨x, i, b⟩
  obtain ⟨z, hz⟩ := Match.append_pin m e b
  let p := (Match.rowIndex m e x).1
  let j := Match.rowIndex q e i
  have key (a : (Rows m q).pins → Bool) :
      ((Rows (m + e) (q + e)).code ∘ extend e ∘ (Rows m q).code.symm) a (x, i, b) =
        Sum.elim (fun l => a (p, j.1, l)) ((Format.addr e).code j.2) z := by
    refine (hz _ _).trans ?_
    cases z with
    | inl l => exact congrFun ((Rows m q).code.apply_symm_apply a) (p, j.1, l)
    | inr _ => rfl
  cases z with
  | inl l =>
    refine ⟨{(p, j.1, l)}, by simp, fun a b h => ?_⟩
    rw [key, key]
    exact h _ (by simp)
  | inr l => exact ⟨∅, by simp, fun a b _ => (key a).trans (key b).symm⟩

private theorem mask_width (hq : 2 ^ q ≤ t) (hk : 2 ^ k ≤ t) :
    (Mask m q k).width ≤ 2 ^ m * (100 + t) ^ 3 := by
  simp only [Mask, Format.width_vec]
  rw [Format.width_bit, mul_one]
  rw [pow_succ, pow_two, mul_assoc]
  gcongr <;> omega

/-- Cost is independent of the number of blocks per child site. -/
theorem cheap_mask (F : Type) [Field F] (hm : m + e ≤ t) (hq : 2 ^ (q + e) ≤ t) (hk : 2 ^ k ≤ t) :
    Cheap F (m + e) t (.pair (Rows m q) (Rows (m + e) k)) (Mask m (q + e) k)
      (fun x => mask x.1 x.2) 40 := by
  let M := m + e
  let Q := q + e
  have hQ : 2 ^ Q ≤ t := hq
  have hp : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hq' : 2 ^ q ≤ t := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans hq
  have h₁ : (Rows m q).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have h₂ : (Rows M Q).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have h₃ : (Rows M k).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have ha : Cheap F M t (Rows m q) (Rows M Q) (extend e) 3 := by
    refine ⟨_, extend_depends.bnet F, ?_⟩
    change (Rows m q).width + (Rows M Q).width +
      ((Rows m q).width + 34 * (Rows M Q).width) ≤ _
    have hb : 100 * (2 ^ M * (100 + t) ^ 2) ≤ 2 ^ M * (100 + t) ^ 3 := by
      rw [pow_succ' (100 + t) 2, mul_left_comm 100]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    omega
  let A := Mask M Q k
  let D := Mask m Q k
  have hd : D.width ≤ 2 ^ M * (100 + t) ^ 3 := (mask_width hq hk).trans (Nat.mul_le_mul_right _ hp)
  have pr : Cheap F M t A D (fun a x => a ((Match.rowIndex m e).symm (x, 0))) 4 :=
    Cheap.project F (mask_width hq hk) hd (fun j => ((Match.rowIndex m e).symm (j.1, 0), j.2))
      (fun _ _ => rfl)
  have mid := cheap_maskRows F hm hq hk
  have hi : (Format.pair (Rows m q) (Rows M k)).width ≤ 2 ^ M * (100 + t) ^ 3 := by
    rw [Format.width_pair, pow_succ (100 + t) 2, ← mul_assoc]
    have hle := Nat.mul_le_mul_left (2 ^ M * (100 + t) ^ 2) (show 2 ≤ 100 + t by omega)
    omega
  let base := Cheap.id F hi
  exact ((((base.fst.comp ha).pair base.snd).comp mid).comp pr).mono (by decide)

end Unification.OmegaNetworks.Assembly.Child
end

/-! # Comparing child IDs along two short paths -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Child
open Coloring hiding Rows
open Neighborhood Window

variable {d r : ℕ}

private theorem walkOfList (p : List (B d)) (hp : p.length ≤ r) :
    ∃ u : Walk d r, ∀ m (g : (Rows m d).obj) x, run g r u x = visit g x p := by
  induction r generalizing p with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact ⟨(), fun _ _ _ => rfl⟩
  | succ r ih =>
    induction p using List.reverseRecOn with
    | nil =>
      obtain ⟨u, hu⟩ := ih [] (by simp)
      exact ⟨(none, u), fun m g x => hu m g x⟩
    | append_singleton p i _ =>
      obtain ⟨u, hu⟩ := ih p (by simpa using hp)
      refine ⟨(some i, u), fun m g x => ?_⟩
      simpa [Neighborhood.run, visit] using hu m g (g x i)

/-- The slot for each path is independent of the navigation table. -/
theorem visit_slot (p : List (B d)) (hp : p.length ≤ r) :
    ∃ j : B ((d + 1) * r), ∀ m (g : (Rows m d).obj) x, walks r g x j = visit g x p := by
  obtain ⟨u, hu⟩ := walkOfList p hp
  obtain ⟨j, hj⟩ := path_surjective d r u
  exact ⟨j, fun m g x => by rw [walks, hj, hu]⟩

variable {m m' e k : ℕ} {g : (Rows m d).obj} {g' : (Rows m' d).obj}
  {a : (Rows (m + e) k).obj} {a' : (Rows (m' + e) k).obj} {x : B m} {x' : B m'}
  (he : mask (walks r g) a x = mask (walks r g') a' x')
  {p q : List (B d)} (hp : p.length ≤ r) (hq : q.length ≤ r)
include he hp hq

theorem index_agree (v w : B e) :
    index a ((Match.rowIndex m e).symm (visit g x p, v)) ((Match.rowIndex m e).symm (visit g x q, w)) =
      index a' ((Match.rowIndex m' e).symm (visit g' x' p, v)) ((Match.rowIndex m' e).symm (visit g' x' q, w)) := by
  obtain ⟨i, hi⟩ := visit_slot p hp
  obtain ⟨j, hj⟩ := visit_slot q hq
  rw [← hi, ← hj, ← hi, ← hj, index_eq, index_eq, he]

/-- Slot zero names the host itself, so the mask also remembers
equality of parent names along arbitrary short walks. -/
theorem visit_agree (ha : ∀ i, a i 0 = i) (ha' : ∀ i, a' i 0 = i) :
    visit g x p = visit g x q ↔ visit g' x' p = visit g' x' q := by
  obtain ⟨i, hi⟩ := visit_slot p hp
  obtain ⟨j, hj⟩ := visit_slot q hq
  let u := (Match.rowIndex ((d + 1) * r) e).symm (i, 0)
  let v := (Match.rowIndex ((d + 1) * r) e).symm (j, 0)
  have hv := congrFun (congrFun (congrFun he u) 0) v
  simpa only [mask, maskRows, ha, ha', extend, u, v, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, and_true, decide_eq_decide, hi, hj] using hv

end Unification.OmegaNetworks.Assembly.Child
end

/-!
# Delivering patches

The expensive long-address masks are shared across groups. The load
records for all groups are sent together in a single tagged exchange.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Group
open Coloring

variable {F : Type} [Field F] {m d a h b : ℕ}
local notation "Q" => ((d + 1) * h)
local notation "X₀" => Input m d a h b
local notation "Y₀" => Patches m d a h b
local notation "P₀" => Parcel d a h b
local notation "Mask" => Neighborhood.Mask m Q d
local notation "Bank" => Fmt.bank m Q P₀
local notation "Views" => Format.vec m (Format.vec Q P₀)
local notation "Overhead" => (2 ^ m * (100 + (m + 2 ^ Q)) ^ 220)

private def preview (x : (X₀).obj) := Neighborhood.mask h (fun i => (x i).1)
private def rebank (x : (X₀).obj) : (Bank).obj := fun i => (hosts x i, (x i).2)

private theorem prepare (hh : 0 < h) :
    (Mask).width ≤ Overhead ∧ Circuit F X₀ (.pair Mask Bank)
      (fun x => (preview x, rebank x)) (40 * ((X₀).width + Overhead)) := by
  let U := Neighborhood.Rows m d
  let V := Neighborhood.Rows m Q
  let L := Format.vec m P₀
  have l : Circuit F X₀ U (fun x i => (x i).1) ((X₀).width + 2 * U.width) :=
    Circuit.project (fun z => (z.1, .inl z.2)) (fun _ _ => rfl)
  have r : Circuit F X₀ L (fun x i => (x i).2) ((X₀).width + 2 * L.width) :=
    Circuit.project (fun z => (z.1, .inr z.2)) (fun _ _ => rfl)
  have zip : Circuit F (.pair V L) Bank (fun x i => (x.1 i, x.2 i))
      ((V.pair L).width + 2 * (Bank).width) :=
    Circuit.project (Equiv.prodSumDistrib _ _ _) (by rintro x ⟨i, j|j⟩ <;> rfl)
  obtain ⟨s, hs, h₁⟩ := (Neighborhood.cheap F m d h hh).mono (d := 220) (by decide)
  obtain ⟨t, ht, h₂⟩ := Neighborhood.cheap_mask F m d h hh
  change U.width + V.width + s ≤ Overhead at h₁
  change U.width + (Mask).width + t ≤ Overhead at h₂
  have hX : (X₀).width = U.width + L.width := by
    simp only [Input, Fmt.bank, U, L, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  have hB : (Bank).width = V.width + L.width := by
    simp only [Fmt.bank, V, L, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  refine ⟨by omega, ((l.comp ht).pair (((l.comp hs).pair r).comp zip)).mono ?_⟩
  rw [Format.width_pair]
  omega

private abbrev Source (m d a h b : ℕ) :=
  Format.pair (Neighborhood.Mask m ((d + 1) * h) d) (.vec m (.vec ((d + 1) * h) (Parcel d a h b)))

local notation "Z₀" => Source m d a h b

private def inspect (x : (Z₀).obj) (i : B m) : (Checks Q d).obj :=
  (x.1 i, fun j => (x.2 i j).2.1)

private def arrange (x : (Format.pair (.vec m (Adjacency Q)) Views).obj) : (Y₀).obj := fun t =>
  let i := Match.rowIndex m a t
  ((x.2 i.1 0).1, x.1 i.1, fun j => (x.2 i.1 j).2.2 i.2)

private def finish (x : (Z₀).obj) : (Y₀).obj := arrange (fun i => adjacency (inspect x i), x.2)

private theorem finish_eq (x : (X₀).obj) :
    finish (preview x, Fmt.gather P₀ (rebank x)) = patches x := by
  funext t
  apply Prod.ext
  · change (x (hosts x (Match.rowIndex m a t).1 0)).2.1 = _
    rw [hosts, Neighborhood.origin]
    rfl
  apply Prod.ext
  · funext i k
    apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [finish, arrange, inspect, adjacency, preview, Neighborhood.mask, Neighborhood.maskRows,
        Fmt.gather, rebank, patches, hosts, links, decide_eq_true_eq] <;>
      exact ⟨decide_eq_true, of_decide_eq_true⟩
  · rfl

private theorem post (hh : 0 < h) (hm : (Mask).width ≤ Overhead) :
    Circuit F Z₀ Y₀ finish (40 * ((Views).width + (Y₀).width + Overhead)) := by
  let C := Format.vec m (Checks Q d)
  let D := Format.vec m (Adjacency Q)
  have first : Circuit F Z₀ C inspect ((Z₀).width + 2 * C.width) :=
    Circuit.project (fun z => z.2.elim (fun p => .inl (z.1, p))
      (fun p => .inr (z.1, p.1, .inr (.inl p.2)))) (by rintro x ⟨i, j|j⟩ <;> rfl)
  have b' : Circuit F Z₀ Views Prod.snd ((Z₀).width + 2 * (Views).width) :=
    Circuit.project Sum.inr fun _ _ => rfl
  have c : Circuit F (.pair D Views) Y₀ arrange ((D.pair Views).width + 2 * (Y₀).width) := by
    let pin (p : (Y₀).pins) : (D.pair Views).pins :=
      let i := Match.rowIndex m a p.1
      p.2.elim (fun z => .inr (i.1, 0, .inl z))
        (Sum.elim (fun z => .inl (i.1, z))
          (fun z => .inr (i.1, z.1, .inr (.inr (i.2, z.2)))))
    exact Circuit.project pin (by rintro x ⟨i, j|(j|j)⟩ <;> rfl)
  have hq : 2 ^ Q ≤ m + 2 ^ Q := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ m + 2 ^ Q := (Nat.pow_le_pow_right (by decide)
    ((Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hh))).trans hq
  obtain ⟨t, ht, he⟩ := (Cheap.map _ (fun _ : B m => cheap_adjacency F hq hd)).mono
    (d := 220) (by decide)
  change C.width + D.width + t ≤ Overhead at he
  refine (((first.comp ht).pair b').comp c).mono ?_
  rw [Format.width_pair D Views, show (Z₀).width = (Mask).width + (Views).width from Format.width_pair _ _]
  omega

def patchCost (m d a h b v n : ℕ) :=
  1000 * ((Input m d a h b).width + (Patches m d a h b).width +
    (Format.vec m (.vec ((d + 1) * h) (Parcel d a h b))).width + 2 ^ m * (100 + (m + 2 ^ ((d + 1) * h))) ^ 220) +
      gatherCost m ((d + 1) * h) v n

theorem compute_patches {u v n : ℕ} {L : Set (Table F)} {I : Type*} (hu : 3 ≤ u)
    (hh : 0 < h) (ht : Access F u L (m + Q) v n) (hv : (P₀).width ≤ v)
    (X : I → (X₀).obj) (hx : ∀ i, Fmt.Reciprocal P₀ (X i)) :
    Computes F u L X₀ Y₀ X (fun i => patches (X i)) (fun _ => 1) (patchCost m d a h b v n) := by
  obtain ⟨hm, hp⟩ := prepare (F := F) (m := m) (d := d) (a := a) (b := b) hh
  have h₁ := Computes.of_map (L := L) (x := X) (Map.circuit hu hp) (fun _ => rfl)
  have hg := gather_neighbors (L := L) P₀ hu ht hv (fun i => rebank (X i))
    (fun i => Neighborhood.reciprocal (hx i) h (fun j => (X i j).2))
  have hi := Computes.of_map (L := L) (x := fun i => preview (X i))
    (Map.circuit hu (Circuit.id F Mask)) (fun _ => rfl)
  have h₂ := h₁.comp (hi.par hg)
  have k := h₂.comp (Computes.of_map (Map.circuit hu (post hh hm)) (fun i => finish_eq (X i)))
  simp only [one_mul] at k
  refine k.mono ?_
  unfold patchCost
  omega

end Unification.OmegaNetworks.Assembly.Group
end

/-! # Grouping from the shared contact array and short loads -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Group

open Coloring Packing
variable {m d a h b : ℕ}

def labels (Δ D : ℕ) (f : B b → ℝ) (x : (Input m d a h b).obj) :=
  decideAll Δ D f (patches x)

theorem labels_net {F : Type} [Field F] {I : Type*} {Δ D v n u : ℕ}
    {L : Set (Table F)} {f : B b → ℝ} (hu : 3 ≤ u) (hh : 0 < h)
    (ht : Access F u L (m + (d + 1) * h) v n) (hv : (Parcel d a h b).width ≤ v)
    (X : I → (Input m d a h b).obj) (hx : ∀ i, Fmt.Reciprocal (Parcel d a h b) (X i))
    (hb : arity ((d + 1) * h) h b ≤ u) (hL : (keys F ((d + 1) * h) h b Δ D f : Set _) ⊆ L) :
    Computes F u L (Input m d a h b) (.vec (m + a) (Labels h)) X
      (fun i => labels Δ D f (X i)) (fun _ => 1)
      (patchCost m d a h b v n + cost (m + a) ((d + 1) * h) h b) := by
  have H := (compute_patches (L := L) hu hh ht hv X hx).comp
    (Computes.of_map (compute F (m + a) hu hb hL) (fun _ => rfl))
  simpa only [one_mul, labels] using H

theorem Presents.grouping {V : Type} [Fintype V] {E C : V → Finset V} {Δ D k : ℕ}
    {x : (Input m d a h b).obj} {host : V ↪ B m}
    {l : V × Cell a → Cell h → ℝ} {B' : ℝ} {f : B b → ℝ}
    (H : Presents x host E C (relative k B' l) f)
    (hΔ : 0 < Δ) (hD : 0 < D) (hk : 1 ≤ k) (hkh : k ≤ h) (hB : 0 < B')
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hl : ∀ v i, 0 ≤ l v i ∧ l v i ≤ B') :
    ∃ g : Grouping (inGroup a E) (inGroup a C) Δ D k B' l, ∀ v i,
      labels Δ D f x (embed host a v) (cellIndex h i) = intervalCode h (g.here v i).2 := by
  have sym (N : V → Finset V) (hs : ∀ v u, u ∈ N v → v ∈ N u)
      (v u : V × Cell a) (hu : u ∈ inGroup a N v) : v ∈ inGroup a N u := by
    simp only [mem_inGroup] at hu ⊢
    exact ⟨hs _ _ hu.1, hu.2.symm⟩
  apply (H.represents hΔ hD).grouping hΔ hD hk hkh hB (sym E eSym) (sym C cSym) _ _ _ hl
  · intro v u hu
    simp only [mem_inGroup] at hu ⊢
    exact ⟨sub _ hu.1, hu.2⟩
  · intro v
    simpa [inGroup] using eDeg v.1
  · intro v
    simpa [inGroup] using cDeg v.1

end Unification.OmegaNetworks.Assembly.Group
end
