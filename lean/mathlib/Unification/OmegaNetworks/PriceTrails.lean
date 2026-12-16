-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMixer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Reading contact loads from local patterns

The neighbor list may repeat the host itself. Choose one column per
oriented core contact, using the occupied column whenever there are
demands. All other columns contribute zero to the mixer score.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Finset Coloring Packing
open scoped Classical

def Pattern.uses {F : Type} {d k e : ℕ} (P : Pattern F d k e) (j : B d) :
    Finset (B e) := univ.filter fun s => (P.outgoing s).1 = true ∧ (P.outgoing s).2.1 = j

namespace Template.Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u)

def contactCol (c : CoreContact G.C) : B D.scheme.d :=
  let j := p.post.index c.val.1 c.val.2
  if D.nav r (p.post.host c.val.1) j = p.post.host c.val.2 then j
  else ((p.core _ _).mp c.property).choose

theorem nav_contact (c : CoreContact G.C) :
    D.nav r (p.post.host c.val.1) (p.contactCol c) = p.post.host c.val.2 := by
  unfold contactCol
  dsimp only
  split_ifs with he
  · exact he
  · exact ((p.core _ _).mp c.property).choose_spec.1

def contactLoc (c : CoreContact G.C) := (p.post.host c.val.1, p.contactCol c)

theorem contact_inj : Function.Injective p.contactLoc := by
  intro c z he
  obtain ⟨hs, ht⟩ := Prod.mk.inj he
  have hp := p.nav_contact c
  rw [hs, ht, p.nav_contact] at hp
  exact Subtype.ext (Prod.ext (p.post.host.injective hs) (p.post.host.injective hp.symm))

include hu in
theorem col_unit (i : G.E) : p.contactCol ((coreDemands G.ix G.edge).contact i) =
    p.post.index (G.src i) (G.dst i) := ite_eq_left (p.post.target hu i)

def usedCol (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d) :=
  (D.scheme.decode ((r.1 (p.post.host v)).2 (cellIndex _ b))).uses j

include hu in
theorem used_iff (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d) (s : B D.scheme.e) :
    s ∈ p.usedCol v b j ↔ ∃ i, G.src i = v ∧ G.ix i = b ∧ p.post.stub i false = s ∧
      p.contactCol ((coreDemands G.ix G.edge).contact i) = j := by
  unfold usedCol Pattern.uses
  rw [mem_filter, ← p.block]
  simp only [mem_univ, true_and]
  change (p.post.localStub v b s).1 = true ∧ (p.post.localStub v b s).2.1 = j ↔ _
  rw [p.post.active hu]
  constructor
  · rintro ⟨⟨i, rfl, rfl, rfl⟩, hh⟩
    rw [p.post.local_slot] at hh
    exact ⟨i, rfl, rfl, rfl, (p.col_unit hu i).trans hh⟩
  · rintro ⟨i, rfl, rfl, rfl, hc⟩
    exact ⟨⟨i, rfl, rfl, rfl⟩, (congrArg Prod.fst (p.post.local_slot i)).trans
      ((p.col_unit hu i).symm.trans hc)⟩

include hu in
theorem unused (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d)
    (idle : (p.post.host v, j) ∉ Set.range p.contactLoc) : p.usedCol v b j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨i, hv, _, _, hj⟩ := (p.used_iff hu _ _ _ _).mp hs
  exact idle ⟨(coreDemands G.ix G.edge).contact i, Prod.ext (congrArg p.post.host hv) hj⟩

include hu in
theorem contact_load (c : CoreContact G.C) (b : Cell D.scheme.h) (w : ℝ) :
    (coreDemands G.ix G.edge).amounts w c b = (p.usedCol c.val.1 b (p.contactCol c)).card * w := by
  let J := coreDemands G.ix G.edge
  let A := univ.filter fun i => J.edge i = (c, b)
  have hi (i : G.E) (he : i ∈ A) : G.src i = c.val.1 ∧ G.ix i = b := by
    obtain ⟨hc, hb⟩ := Prod.mk.inj (mem_filter.mp he).2
    exact ⟨congrArg (fun t => t.val.1) hc, hb⟩
  have hs : A.card = (p.usedCol c.val.1 b (p.contactCol c)).card := by
    apply card_bij (fun i _ => p.post.stub i false)
    · intro i he
      apply (p.used_iff hu _ _ _ _).mpr
      exact ⟨i, (hi i he).1, (hi i he).2, rfl, congrArg p.contactCol (Prod.mk.inj (mem_filter.mp he).2).1⟩
    · intro i h₁ j h₂ he
      apply p.post.distinct hu
      simp only [Scheme.Posting.span, Scheme.spanAt, Scheme.side, Bool.cond_false,
        (hi i h₁).1, (hi i h₁).2, (hi j h₂).1, (hi j h₂).2, he]
    · intro s hs
      obtain ⟨i, hv, hb, he, hc⟩ := (p.used_iff hu _ _ _ _).mp hs
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ hb⟩, he⟩
      exact p.contact_inj (Prod.ext (congrArg p.post.host hv) hc)
  unfold Demands.amounts push
  rw [← hs, ← nsmul_eq_mul, ← sum_const]
  unfold A J
  rw [sum_filter]
  exact sum_congr rfl (fun i _ => by split_ifs <;> rfl)

end Template.Encodes
end Unification.OmegaNetworks.Compression.Assembly
end

/-!
# Position and contact rows for the reset

Flatten a host and a short column index. Reserve one column for
the load of the position and one per neighboring host for outgoing
demands. All duplicate and unused contact columns have zero load.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template
open Coloring Packing Finset
open scoped Classical

variable {F : Type} (D : Template F)

abbrev widthCols := D.scheme.d + 1
abbrev profileBits := D.scheme.ℓ + D.count
abbrev profileShape (k : ℕ) := Mixing.Records D.scheme.m D.widthCols D.scheme.h k D.profileBits

def heads {k : ℕ} (on : Bool) (a : B k) (near : B D.scheme.d → B k)
    (i : B D.widthCols) : (Mixing.Header k).obj :=
  ((halves D.scheme.d).symm i).elim (fun j => (on && decide (j = 0), false, a))
    (fun j => (on, true, max a (near j)))

def profile {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) : (D.profileShape k).obj :=
  fun v => (D.heads (D.live r v) (base v) (base ∘ D.nav r v),
    fun i => (Match.rowIndex D.scheme.ℓ D.count).symm ((r.1 v).2 i, D.counter r v i))

def getLoad (u Z d : ℕ) (x : B D.profileBits) (i : B D.widthCols) : B d :=
  let p := Match.rowIndex D.scheme.ℓ D.count x
  Fin.ofNat _ <| ((halves D.scheme.d).symm i).elim
    (fun _ => ⌊D.load p.2 * Z⌋₊)
    (fun j => ((D.scheme.decode p.1).uses j).card * u * Z)

def col (v : B D.scheme.m) (j : B D.scheme.d ⊕ B D.scheme.d) :=
  (Match.rowIndex D.scheme.m D.widthCols).symm (v, halves D.scheme.d j)

theorem header_col {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) v j :
    Mixing.header (D.profile r base) (D.col v j) =
      j.elim (fun i => (D.live r v && decide (i = 0), false, base v))
        (fun i => (D.live r v, true, max (base v) (base (D.nav r v i)))) := by
  simp [Mixing.header, profile, col, heads]

theorem digit_col {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) u Z d v j b :
    (Mixing.digit (D.getLoad u Z d) (D.profile r base) (D.col v j) b).val =
      (j.elim (fun _ => ⌊D.load (D.counter r v b) * Z⌋₊)
        (fun i => ((D.scheme.decode ((r.1 v).2 b)).uses i).card * u * Z)) % 2 ^ d := by
  simp [Mixing.digit, profile, col, getLoad]

namespace Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)

def rowId : G.V ⊕ CoreContact G.C ↪ B (D.scheme.m + D.widthCols) where
  toFun := Sum.elim (fun v => D.col (p.post.host v) (.inl 0))
    (fun c => D.col (p.contactLoc c).1 (.inr (p.contactLoc c).2))
  inj' := by
    rintro (v|c) (w|e) he <;>
      simp only [Sum.elim_inl, Sum.elim_inr, col, Equiv.symm_apply_eq, Equiv.apply_symm_apply,
        Prod.mk.injEq, (halves D.scheme.d).injective.eq_iff, reduceCtorEq, and_false] at he
    · exact congrArg Sum.inl (p.post.host.injective he.1)
    · exact congrArg Sum.inr (p.contact_inj (Prod.ext he.1 (Sum.inr.inj he.2)))

def depth (b : B D.scheme.m → B k) (v : G.V) := (b (p.post.host v)).val

theorem header_node (b : B D.scheme.m → B k) (v : G.V) :
    Mixing.header (D.profile r b) (p.rowId (.inl v)) = (true, false, b (p.post.host v)) := by
  change Mixing.header _ (D.col (p.post.host v) (.inl 0)) = _
  simp [D.header_col, (p.live _).mpr ⟨v, rfl⟩]

theorem header_link (b : B D.scheme.m → B k) (c : CoreContact G.C) :
    Mixing.header (D.profile r b) (p.rowId (.inr c)) =
      (true, true, max (b (p.post.host c.val.1)) (b (p.post.host c.val.2))) := by
  change Mixing.header _ (D.col (p.post.host c.val.1) (.inr (p.contactCol c))) = _
  simp [D.header_col, (p.live _).mpr ⟨c.val.1, rfl⟩, p.nav_contact]

theorem idle_col (hu : 0 < u) (b : B D.scheme.m → B k) (Z d : ℕ) (i : B (D.scheme.m + D.widthCols))
    (hi : i ∉ Set.range p.rowId) :
    (Mixing.header (D.profile r b) i).1 = false ∨
      ∀ z, (Mixing.digit (D.getLoad u Z d) (D.profile r b) i (cellIndex _ z)).val = 0 := by
  obtain ⟨⟨v, j⟩, rfl⟩ := (Match.rowIndex _ _).symm.surjective i
  obtain ⟨q, rfl⟩ := (halves _).surjective j
  change D.col v q ∉ Set.range p.rowId at hi
  change (Mixing.header _ (D.col v q)).1 = false ∨ _
  rw [D.header_col]
  by_cases hl : D.live r v = true
  swap
  · left
    cases q <;> simp [Bool.eq_false_iff.mpr hl]
  obtain ⟨w, rfl⟩ := (p.live _).mp hl
  cases q with
  | inl j =>
    have hn : j ≠ 0 := by rintro rfl; exact hi ⟨.inl w, rfl⟩
    left; simp [hn]
  | inr j =>
    right
    intro z
    have hn : (p.post.host w, j) ∉ Set.range p.contactLoc := by
      rintro ⟨c, hc⟩
      exact hi ⟨.inr c, congrArg (fun t : B D.scheme.m × B D.scheme.d => D.col t.1 (.inr t.2)) hc⟩
    change (Mixing.digit _ _ (D.col _ (.inr j)) _).val = _
    rw [D.digit_col]
    change ((p.usedCol w z j).card * u * Z) % 2 ^ d = 0
    simp [p.unused hu _ _ _ hn]

end Encodes
end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Correctness of load extraction from a posting -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
open Coloring Packing Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k d Z : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u) (b : B D.scheme.m → B k)

omit [Field F] in
include hu in
theorem amounts_le (c : CoreContact G.C) (z : Cell D.scheme.h) :
    (coreDemands G.ix G.edge).amounts u c z ≤ G.load c.val.1 z := by
  refine ((coreDemands G.ix G.edge).amount_le u (by positivity) c false z).trans ?_
  unfold Demands.incident
  rw [← degree_push]
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)

theorem digit_self (v : G.V) (z : Cell D.scheme.h)
    (bound : ∃ n : B d, G.load v z * Z = n.val) :
    (Mixing.digit (D.getLoad u Z d) (D.profile r b) (p.rowId (.inl v)) (cellIndex _ z)).val =
      G.load v z * Z := by
  obtain ⟨n, hn⟩ := bound
  change ((Mixing.digit _ _ (D.col _ (.inl 0)) _).val : ℝ) = _
  rw [D.digit_col, Sum.elim_inl, ← p.block, p.load, hn, Nat.floor_natCast, Nat.mod_eq_of_lt n.isLt]

include hu in
theorem digit_link (c : CoreContact G.C) (z : Cell D.scheme.h)
    (bound : ∃ n : B d, G.load c.val.1 z * Z = n.val) :
    (Mixing.digit (D.getLoad u Z d) (D.profile r b) (p.rowId (.inr c)) (cellIndex _ z)).val =
      (coreDemands G.ix G.edge).amounts u c z * Z := by
  obtain ⟨n, hn⟩ := bound
  let j := (p.usedCol c.val.1 z (p.contactCol c)).card
  have hc : (coreDemands G.ix G.edge).amounts u c z = j * (u : ℝ) := p.contact_load hu c z u
  have hj : j * u * Z < 2 ^ d := by
    have h' := mul_le_mul_of_nonneg_right (amounts_le hu c z) (Nat.cast_nonneg (α := ℝ) Z)
    rw [hc, hn] at h'
    have : j * u * Z ≤ n.val := by exact_mod_cast h'
    exact this.trans_lt n.isLt
  change ((Mixing.digit _ _ (D.col _ (.inr (p.contactCol c))) _).val : ℝ) = _
  rw [D.digit_col, Sum.elim_inr, hc]
  change ((j * u * Z % 2 ^ d : ℕ) : ℝ) = _
  simp only [Nat.mod_eq_of_lt hj, Nat.cast_mul]

include hu in
theorem profiled (hk : D.scheme.h < 2 ^ k) (depths : ∀ v, p.depth b v ≤ D.scheme.h)
    (g : ℕ) (hg : 4 * g ^ 2 < 2 ^ d) (hw : 6 * 2 ^ D.scheme.h < 2 ^ d) (hZ : 0 < Z)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val) (W : ℝ) (hW : 0 < W) :
    let E := coreDemands G.ix G.edge
    Mixing.Encodes (p.depth b) (contactDepth (p.depth b) E.ends) (fun v z => G.load v z / W)
      (E.amounts (u / W)) g hk (Mixing.rows g (D.getLoad u Z d) (D.profile r b)) p.rowId (1 / (Z * W)) := by
  intro E
  have hq c : contactDepth (p.depth b) E.ends c ≤ D.scheme.h := max_le (depths _) (depths _)
  apply Mixing.encodes _ _ _ _ _ _ _ _ _ _ depths hq hg hw
  · intro v
    exact p.header_node b v
  · intro c
    exact p.header_link b c
  · exact p.idle_col hu b Z d
  · intro i z
    have ht : (Z : ℝ) ≠ 0 := by positivity
    cases i with
    | inl v =>
      rw [p.digit_self b v z (bound v z)]
      change G.load v z / W = _
      field_simp
    | inr c =>
      rw [p.digit_link hu b c z (bound c.val.1 z)]
      change E.amounts (u / W) c z = _
      unfold Demands.amounts
      rw [push_div]
      dsimp only [E]
      field_simp

end Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
end

/-!
# Computing base depths from the navigation masks

A port may repeat its own host address. Take the maximum of all
reported lower bounds. Missing tethers are harmless when their
delay exceeds the entire range of possible base depths.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Mixing
open Coloring Packing Finset
open scoped Classical

variable {m d k : ℕ}

def update (Δ D : ℕ) (marks : (Group.Flags d).obj) (start : ℕ) (neighbor : B d → ℕ) :=
  max start (univ.sup fun j => if (marks j).2 then neighbor j - 32 * Nat.clog 2 (2 * Δ)
    else if (marks j).1 then neighbor j - 32 * Nat.clog 2 (2 * D) else 0)

def wave (Δ D : ℕ) (nav : B m → B d → B m) (flags : B m → (Group.Flags d).obj)
    (start : B m → B k) : ℕ → B m → B k
  | 0 => start
  | n + 1 => fun v => Fin.ofNat _ (update Δ D (flags v) (start v).val
      (fun j => (wave Δ D nav flags start n (nav v j)).val))

end Unification.OmegaNetworks.Compression.Assembly.Mixing

namespace Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
open Coloring Packing Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)
  {a Δ D : ℕ}

private theorem update_eq (hle : Δ ≤ D) (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (v : G.V) (l : ℕ) (lo : a ≤ l) (f : B A.scheme.m → ℕ) (high : ∀ w, f (p.post.host w) ≤ A.scheme.h) :
    Mixing.update Δ D (A.flags r (p.post.host v)) l (f ∘ A.nav r (p.post.host v)) =
      max l ((G.N v).sup fun z => f (p.post.host z) - 8 * resetDelay G.C Δ D v z) := by
  let M := A.flags r (p.post.host v)
  let N := A.nav r (p.post.host v)
  let cost j := if (M j).2 then f (N j) - 32 * Nat.clog 2 (2 * Δ)
    else if (M j).1 then f (N j) - 32 * Nat.clog 2 (2 * D) else 0
  let due z := f (p.post.host z) - 8 * resetDelay G.C Δ D v z
  change max l (univ.sup cost) = max l ((G.N v).sup due)
  have edge i z (hz : N i = p.post.host z) (hi : (M i).1 = true) : z ∈ G.N v := by
    have he := (p.edge v z).mpr ⟨i, hz, hi⟩
    unfold Template.adj at he
    split_ifs at he
    · exact he
    · exact G.sub _ he
  have core i z (hz : N i = p.post.host z) (hi : (M i).2 = true) : z ∈ G.C v :=
    (p.core v z).mpr ⟨i, hz, hi⟩
  have low := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hle)
  apply le_antisymm
  · refine max_le_max_left l (Finset.sup_le fun i _ => ?_)
    obtain ⟨z, hz⟩ := p.closed v i
    have eq : N i = p.post.host z := hz.symm
    unfold cost
    rw [eq]
    split_ifs with hc he
    · have hh := core i z eq hc
      apply le_trans _ (le_sup (f := due) (G.sub _ hh))
      simp only [due, resetDelay, ite_eq_left hh]
      omega
    · apply le_trans _ (le_sup (f := due) (edge i z eq he))
      unfold due resetDelay
      split_ifs <;> omega
    · exact Nat.zero_le _
  refine max_le (le_max_left _ _) (Finset.sup_le fun z hz => ?_)
  by_cases hc : z ∈ G.C v
  · obtain ⟨i, hi, hm⟩ := (p.core v z).mp hc
    refine le_trans ?_ ((le_sup (f := cost) (mem_univ i)).trans (le_max_right _ _))
    change N i = _ at hi
    change (M i).2 = true at hm
    simp only [due, resetDelay, ite_eq_left hc, cost, hm, ite_true, hi]
    omega
  by_cases full : A.full = true
  · obtain ⟨i, hi, hm⟩ := (p.edge v z).mp (by simpa [Template.adj, full] using hz)
    refine le_trans ?_ ((le_sup (f := cost) (mem_univ i)).trans (le_max_right _ _))
    change N i = _ at hi
    change (M i).1 = true at hm
    simp only [due, resetDelay, ite_eq_right hc, cost, hm, ite_true, hi]
    split_ifs <;> omega
  · apply le_max_of_le_left
    have ht := late (Bool.eq_false_iff.mpr full)
    have := high z
    simp only [due, resetDelay, ite_eq_right hc]
    omega

theorem wave_eq (hle : Δ ≤ D) (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hk : A.scheme.h < 2 ^ k) (l : G.V → ℕ) (s : B A.scheme.m → B k)
    (bounds : ∀ v, a ≤ l v ∧ l v ≤ A.scheme.h) (init : ∀ v, (s (p.post.host v)).val = l v)
    (n : ℕ) (v : G.V) :
    (Mixing.wave Δ D (A.nav r) (A.flags r) s n (p.post.host v)).val =
      iterateDepth G.N (resetDelay G.C Δ D) l n v := by
  let iter := iterateDepth G.N (resetDelay G.C Δ D) l
  have bound n v : iter n v ≤ A.scheme.h :=
    depth_bounded _ _ _ (fun _ => A.scheme.h) (fun v => (bounds v).2)
      (fun _ _ _ => Nat.le_add_right _ _) n v
  induction n generalizing v with
  | zero => exact init v
  | succ n ih =>
    let f j := (Mixing.wave Δ D (A.nav r) (A.flags r) s n j).val
    have hm := p.update_eq hle late v (l v) (bounds v).1 f (fun w => (ih w).trans_le (bound n w))
    change Mixing.update Δ D _ _ (f ∘ _) % 2 ^ k = _
    rw [init, hm]
    simp only [f, ih]
    exact Nat.mod_eq_of_lt ((bound (n + 1) v).trans_lt hk)

end Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
end

/-!
# Exact summaries of a posted network

The counter and the pattern of a single occurrence determine its
scaled load and its unit counts by outgoing contact. The initial
base depth is read from the sum of these short load words.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template

open Coloring Packing Finset
open scoped Classical

variable {F : Type} (A : Template F)

abbrev CounterBits := A.scheme.e + 1
abbrev CountBits := A.CounterBits + A.scheme.h
abbrev MixSource := Format.pair (.addr A.scheme.ℓ) (.addr A.count)
abbrev Summand (d : ℕ) := Format.pair (.addr d) (Mixing.Num A.scheme.d A.CounterBits)
abbrev Statistics (k : ℕ) := Format.pair (.addr k) (Mixing.Num A.scheme.d A.CountBits)

def source (r : A.format.obj) (v : B A.scheme.m) (i : B A.scheme.h) : A.MixSource.obj :=
  ((r.1 v).2 i, A.counter r v i)

def summand (Z d : ℕ) (t : A.MixSource.obj) : (A.Summand d).obj :=
  (Fin.ofNat _ ⌊A.load t.2 * Z⌋₊, fun j => ⟨((A.scheme.decode t.1).uses j).card, by
    refine (card_le_univ _).trans_lt ?_
    rw [Fintype.card_fin, CounterBits, pow_succ]
    have : 0 < (2 : ℕ) ^ A.scheme.e := by positivity
    omega⟩)

def request (a Z k : ℕ) (W : ℝ) {d : ℕ} (t : B d) : B k :=
  Fin.ofNat _ (requested a (t.val / ((Z : ℝ) * W)))

def summary (a Z k d : ℕ) (W : ℝ) (x : B A.scheme.h → A.MixSource.obj) : (A.Statistics k).obj :=
  (request a Z k W (total A.scheme.h d (fun i => (A.summand Z d (x i)).1)),
   Mixing.collect fun i => (A.summand Z d (x i)).2)

def unitCount (r : A.format.obj) (v : B A.scheme.m) (j : B A.scheme.d) : B A.CountBits :=
  (A.summary 0 0 0 0 0 (A.source r v)).2 j

def startDepth (a Z k d : ℕ) (W : ℝ) (r : A.format.obj) (v : B A.scheme.m) :=
  (A.summary a Z k d W (A.source r v)).1

def baseDepth (a t Δ D Z k d : ℕ) (W : ℝ) (r : A.format.obj) :=
  Mixing.wave Δ D (A.nav r) (A.flags r) (A.startDepth a Z k d W r) (A.scheme.h - t - a)

namespace Encodes
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k d Z : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)

theorem unit_count (v : G.V) (j : B A.scheme.d) :
    (A.unitCount r (p.post.host v) j).val = ∑ b, (p.usedCol v b j).card := by
  change (∑ b, ((A.scheme.decode ((r.1 (p.post.host v)).2 b)).uses j).card) = _
  rw [← (cellIndex _).sum_comp]
  rfl

theorem amount_total (hu : 0 < u) (c : CoreContact G.C) (w : ℝ) :
    (∑ z, (coreDemands G.ix G.edge).amounts w c z) =
      (A.unitCount r (p.post.host c.val.1) (p.contactCol c)).val * w := by
  rw [p.unit_count, Nat.cast_sum, sum_mul]
  exact sum_congr rfl (fun z _ => p.contact_load hu c z w)

theorem requested_eq (a : ℕ) (hk : A.scheme.h < 2 ^ k) (hZ : 0 < Z) (W : ℝ) (hW : 0 < W)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val)
    (req : ∀ v, requested a (∑ z, G.load v z / W) ≤ A.scheme.h) (v : G.V) :
    (A.startDepth a Z k d W r (p.post.host v)).val = requested a (∑ z, G.load v z / W) := by
  let s b := (A.summand Z d (A.source r (p.post.host v) b)).1
  have eq z : ((s (cellIndex _ z)).val : ℝ) = G.load v z * Z := by
    obtain ⟨n, hn⟩ := bound v z
    change ((⌊A.load (A.counter r _ (cellIndex _ z)) * Z⌋₊ % 2 ^ d : ℕ) : ℝ) = _
    rw [← p.block, p.load, hn, Nat.floor_natCast, Nat.mod_eq_of_lt n.isLt]
  have he : (total _ d s).val / ((Z : ℝ) * W) = ∑ z, G.load v z / W := by
    change (↑(∑ i, (s i).val) : ℝ) / _ = _
    rw [Nat.cast_sum, ← (cellIndex _).sum_comp, sum_div]
    apply sum_congr rfl
    intro z _
    rw [eq]
    field_simp
  change requested a ((total _ d s).val / ((Z : ℝ) * W)) % 2 ^ k = _
  rw [he, Nat.mod_eq_of_lt ((req _).trans_lt hk)]

theorem depths_eq {a t Δ D : ℕ} (hΔ : 0 < Δ) (hle : Δ ≤ D)
    (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hk : A.scheme.h < 2 ^ k) (gap : a + t ≤ A.scheme.h) (hZ : 0 < Z) (W : ℝ) (hW : 0 < W)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val)
    (caps : ∀ v z, G.load v z / W ≤ 1 / (2 : ℝ) ^ t)
    (hc : ∀ v, (G.C v).card ≤ Δ) (hd : ∀ v, (G.N v).card ≤ D) :
    p.depth (A.baseDepth a t Δ D Z k d W r) =
      Mixing.depths G.N (resetDelay G.C Δ D) a t (fun v z => G.load v z / W) := by
  let l := fun v z => G.load v z / W
  have hb := (Mixing.depths_spec (delay := resetDelay G.C Δ D)
    (edge_weight_sum G.N G.C Δ D 4 hΔ (hΔ.trans_le hle) G.ns G.cs hd hc (by decide))
    gap l (fun v z => ⟨div_nonneg (G.load_nonneg v z) hW.le, caps v z⟩)).1
  have up v : requested a (∑ z, l v z) ≤ A.scheme.h :=
    ((requested_le _ _ _).mpr ⟨(hb v).1, (hb v).2.2⟩).trans ((hb v).2.1.trans (Nat.sub_le _ _))
  funext v
  exact p.wave_eq hle late hk _ _ (fun v => ⟨le_max_left _ _, up v⟩)
    (p.requested_eq a hk hZ W hW bound up) _ _

end Encodes
end Unification.OmegaNetworks.Compression.Assembly.Template
end

/-! # Selecting a valid reset schedule from a template -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template

open Packing Coloring Finset
open scoped Classical

variable {F : Type} (A : Template F)

def mixerChoice (a t Δ D u g Z k d : ℕ) (hk : A.scheme.h < 2 ^ k) (W : ℝ) (r : A.format.obj) :=
  Mixing.choose hk (Mixing.rows g (A.getLoad u Z d) (A.profile r (A.baseDepth a t Δ D Z k d W r)))

namespace Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)

/-- Number-format and graph bounds required by the reset controller. -/
structure Fits (a t Δ D g Z k d : ℕ) (W ε : ℝ) : Prop where
  corePos : 0 < Δ
  full : Δ ≤ D
  late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D)
  gap : a + t ≤ A.scheme.h
  depth : A.scheme.h < 2 ^ k
  integer : ∀ v z, ∃ n : B d, G.load v z * Z = n.val
  denominator : 0 < Z
  width : 0 < u
  margin : 0 < g
  widthLimit : 4 * g ^ 2 < 2 ^ d
  weightLimit : 6 * 2 ^ A.scheme.h < 2 ^ d
  capacity : 0 < W
  bound : ∀ v z, G.load v z / W ≤ 1 / (2 : ℝ) ^ t
  cdeg : ∀ v, (G.C v).card ≤ Δ
  ndeg : ∀ v, (G.N v).card ≤ D
  small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * (g : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ ε

variable {a t Δ D g Z k d : ℕ} {W ε : ℝ}
  (ok : Fits (G := G) a t Δ D g Z k d W ε)

def resetSchedule : Schedule (coreDemands G.ix G.edge) G.N (resetDelay G.C Δ D) a t
    (fun v z => G.load v z / W) ((u : ℝ) / W) g ε := by
  let b := A.baseDepth a t Δ D Z k d W r
  let l := fun v z => G.load v z / W
  let delay := resetDelay G.C Δ D
  have budget := edge_weight_sum G.N G.C Δ D 4 ok.corePos (ok.corePos.trans_le ok.full)
    G.ns G.cs ok.ndeg ok.cdeg (by decide)
  have hl v z : 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t :=
    ⟨div_nonneg (G.load_nonneg v z) ok.capacity.le, ok.bound v z⟩
  have hb := (Mixing.depths_spec (delay := delay) budget ok.gap l hl).1
  have eq := p.depths_eq ok.corePos ok.full ok.late ok.depth ok.gap ok.denominator W ok.capacity
    ok.integer ok.bound ok.cdeg ok.ndeg
  have depth v : p.depth b v ≤ A.scheme.h :=
    (congrFun eq v).trans_le ((hb v).2.1.trans (Nat.sub_le _ _))
  have enc := p.profiled ok.width b ok.depth depth g ok.widthLimit ok.weightLimit
    ok.denominator ok.integer W ok.capacity
  rw [show p.depth b = _ from eq] at enc
  refine Mixing.schedule _ G.N delay a t l _ _ ε ok.depth _ enc budget ok.gap hl
    ?_ (div_pos (Nat.cast_pos.mpr ok.width) ok.capacity) (Nat.cast_pos.mpr ok.margin) ok.small
  intro v z
  unfold Demands.incident
  rw [push_div, ← degree_push]
  exact div_le_div_of_nonneg_right
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load v z)) ok.capacity.le

theorem reset_mixer : (p.resetSchedule ok).π = menu _ (A.mixerChoice a t Δ D u g Z k d ok.depth W r) :=
  rfl

theorem reset_depth (v : G.V) :
    (p.resetSchedule ok).base v = (A.baseDepth a t Δ D Z k d W r (p.post.host v)).val :=
  congrFun (p.depths_eq ok.corePos ok.full ok.late ok.depth ok.gap ok.denominator W ok.capacity
    ok.integer ok.bound ok.cdeg ok.ndeg).symm v

theorem reset_capacity (c : CoreContact G.C) :
    (p.resetSchedule ok).capacity c =
      (A.unitCount r (p.post.host c.val.1) (p.contactCol c)).val * (u / W) /
        (2 : ℝ) ^ (contactDepth (p.resetSchedule ok).base unitEnds c) + 1 / g := by
  unfold Schedule.capacity mean
  rw [p.amount_total ok.width]
  rfl

end Encodes
end Unification.OmegaNetworks.Compression.Assembly.Template
end

section
/-! # Uniform polynomial bounds with a variable base -/

namespace Unification.OmegaNetworks.Compression.BatchDescent.Phase

structure Poly {I : Type*} (s f : I → ℕ) : Prop where
  two : ∀ i, 2 ≤ s i
  bound : ∃ k : ℕ, ∀ i, f i ≤ s i ^ k

namespace Poly
variable {I : Type*} {s t f g : I → ℕ}

theorem const (h : ∀ i, 2 ≤ s i) (n : ℕ) : Poly s (fun _ => n) :=
  ⟨h, n, fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (h i) n)⟩

theorem of_le (h : ∀ i, 2 ≤ s i) (hf : ∀ i, f i ≤ s i) : Poly s f :=
  ⟨h, 1, by simpa using hf⟩

theorem mono (h : Poly s f) (hg : ∀ i, g i ≤ f i) : Poly s g :=
  let ⟨k, hk⟩ := h.bound
  ⟨h.two, k, fun i => (hg i).trans (hk i)⟩

theorem grow (h : Poly s f) (ht : ∀ i, s i ≤ t i) : Poly t f :=
  let ⟨k, hk⟩ := h.bound
  ⟨fun i => (h.two i).trans (ht i), k, fun i => (hk i).trans (Nat.pow_le_pow_left (ht i) k)⟩

theorem pow_sum {n : ℕ} (h : 2 ≤ n) (i j : ℕ) : n ^ i + n ^ j ≤ n ^ (max i j + 1) := by
  have hi := Nat.pow_le_pow_right (show 0 < n by omega) (le_max_left i j)
  have hj := Nat.pow_le_pow_right (show 0 < n by omega) (le_max_right i j)
  rw [pow_succ]
  exact (Nat.add_le_add hi hj).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h)

theorem add (h : Poly s f) (h' : Poly s g) : Poly s (fun i => f i + g i) :=
  let ⟨j, hj⟩ := h.bound
  let ⟨k, hk⟩ := h'.bound
  ⟨h.two, max j k + 1, fun i => (Nat.add_le_add (hj i) (hk i)).trans (pow_sum (h.two i) ..)⟩

theorem mul (h : Poly s f) (h' : Poly s g) : Poly s (fun i => f i * g i) :=
  let ⟨j, hj⟩ := h.bound
  let ⟨k, hk⟩ := h'.bound
  ⟨h.two, j + k, fun i => (Nat.mul_le_mul (hj i) (hk i)).trans_eq (pow_add ..).symm⟩

theorem pow (h : Poly s f) (n : ℕ) : Poly s (fun i => f i ^ n) :=
  let ⟨j, hj⟩ := h.bound
  ⟨h.two, j * n, fun i => (Nat.pow_le_pow_left (hj i) n).trans_eq (pow_mul ..).symm⟩

theorem of_exp (h : Poly s (fun i => 2 ^ f i)) : Poly s f :=
  h.mono (fun _ => Nat.lt_two_pow_self.le)

theorem exp_add (h : Poly s (fun i => 2 ^ f i)) (h' : Poly s (fun i => 2 ^ g i)) :
    Poly s (fun i => 2 ^ (f i + g i)) := by
  simpa only [pow_add] using h.mul h'

theorem clog (h : Poly s f) : Poly s (fun i => Nat.clog 2 (f i)) :=
  h.mono (fun _ => (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le)

theorem exp_clog (h : Poly s f) : Poly s (fun i => 2 ^ Nat.clog 2 (f i)) := by
  refine ((h.add (const h.two 1)).mul (const h.two 2)).mono fun i => ?_
  cases he : Nat.clog 2 (f i) with
  | zero => rw [pow_zero]; omega
  | succ k =>
    have ht : ¬ f i ≤ 2 ^ k := fun hn => by
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
      omega
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (by omega)

end Poly
end Unification.OmegaNetworks.Compression.BatchDescent.Phase
end

/-!
# Tracking the incoming exterior spans at a new host

A host receives a bounded bank of old names. Each occupied exterior
span points into that bank and selects one old span. Pointwise
preservation of offsets and widths implies preservation of entire
stacks, by injectivity of the two boundary maps.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.BatchDescent.Trail
open Assembly Coloring Packing Classical
variable {F : Type} {S U : Scheme F} {k : ℕ}

abbrev Stub (S : Scheme F) := B S.h × B S.k × B S.e

def locate (i : B S.m) (q : Stub S) : S.Span := ((i, q.1, q.2.1), q.2.2)
def stub (x : S.Span) : Stub S := (x.1.2.1, x.1.2.2, x.2)

structure Move (S U : Scheme F) (k : ℕ) where
  nav : B U.m → B k → B S.m
  read : U.Span → Option (B k × Stub S)

namespace Move
variable (M : Move S U k)

def previous (q : U.Span) := (M.read q).map (fun p => locate (M.nav q.1.1 p.1) p.2)

variable [Field F] {x y : Wire} {G G' : Diagram F x y} {r : S.format.obj} {R : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation R G')

structure Agrees : Prop where
  mapped : ∀ j,
    let a := (p.boundary j).val
    let b := (q.boundary j).val
    M.previous b.1 = some a.1 ∧ U.width R b.1 = S.width r a.1 ∧ b.2.val = a.2.val
  active : ∀ w, (M.read w).isSome → ∃ j, (q.boundary j).val.1 = w

variable {M p q}

theorem Agrees.same (h : M.Agrees p q) {a b : slots x ⊕ slots y}
    (hs : (p.boundary a).val.1 = (p.boundary b).val.1) :
    (q.boundary a).val.1 = (q.boundary b).val.1 := by
  let n := (p.boundary b).val.2.val
  have hn : n < U.width R (q.boundary a).val.1 := by
    rw [(h.mapped a).2.1, hs]
    exact (p.boundary b).val.2.isLt
  let t : U.exposed R := ⟨⟨_, ⟨n, hn⟩⟩, (q.boundary a).property⟩
  obtain ⟨c, hc⟩ := q.boundary.surjective t
  have hc' : (q.boundary c).val.1 = (q.boundary a).val.1 := congrArg (fun x => x.val.1) hc
  have he : (p.boundary c).val.1 = (p.boundary b).val.1 := by
    apply Eq.trans _ hs
    apply Option.some.inj
    rw [← (h.mapped c).1, ← (h.mapped a).1, hc']
  have hd : (p.boundary c).val.2.val = (p.boundary b).val.2.val := by
    rw [← (h.mapped c).2.2, hc]
  have : c = b := p.boundary.injective (Subtype.ext (Sigma.ext he
    ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr hd)))
  exact this ▸ hc'.symm

end Move
end Unification.OmegaNetworks.Compression.BatchDescent.Trail
end

section
/-! # A short return hop and predecessor-span address -/

namespace Unification.OmegaNetworks.Compression.BatchDescent.Trail
open Coloring Assembly

variable {F : Type}

abbrev pointer (S : Scheme F) (k : ℕ) :=
  Format.pair .bit (.pair (.addr k) (.pair (.addr S.h) (.pair (.addr S.k) (.addr S.e))))

def point {k : ℕ} (S : Scheme F) : Option (B k × Stub S) → (pointer S k).obj
  | none => (false, 0, 0, 0, 0)
  | some p => (true, p)

end Unification.OmegaNetworks.Compression.BatchDescent.Trail
end

/-! # Long and short fields of an exterior-tracking step -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

abbrev localCommands (S U : Scheme F) (k : ℕ) : Format :=
  .vec U.h (.vec U.k (.vec U.e (pointer S k)))

abbrev controls (S U : Scheme F) (k : ℕ) := (localCommands S U k).vec U.m

def Move.commands (M : Move S U k) : (controls S U k).obj :=
  fun a b c d => point S (M.read ((a, b, c), d))

theorem width_controls (S U : Scheme F) (k : ℕ) :
    (controls S U k).width = 2 ^ U.m * 2 ^ (U.h + U.k + U.e) * (1 + k + S.h + S.k + S.e) := by
  simp only [controls, localCommands, pointer, Format.width_vec, Format.width_pair,
    Format.width_addr, pow_add]
  rw [Format.width_bit]
  ring

end Unification.OmegaNetworks.Compression.BatchDescent.Trail
end

section
namespace Unification.OmegaNetworks.Compression.BatchDescent.Trail
open Coloring Assembly

def hop (k : ℕ) : Option (B k) → B (k + 1)
  | some i => ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩
  | none => ⟨2 ^ k, by have := Nat.two_pow_pos k; rw [pow_succ]; omega⟩

def subroundNav {F : Type} {S U : Scheme F} (parent : B U.m → B S.m) (r : S.format.obj)
    (i : B U.m) (j : B (S.d + 1)) : B S.m :=
  if hj : j.val < 2 ^ S.d then (r (parent i)).1 ⟨j.val, hj⟩ else parent i

theorem nav_hop {F : Type} {S U : Scheme F} (parent : B U.m → B S.m) (r : S.format.obj)
    (i : B U.m) (j : Option (B S.d)) :
    subroundNav (U := U) parent r i (hop S.d j) = j.elim (parent i) (r (parent i)).1 := by
  cases j <;> simp [subroundNav, hop]

end Unification.OmegaNetworks.Compression.BatchDescent.Trail
end

/-! # Addressing the hardware attached to each parent host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Child
open Coloring Packing

abbrev Suffix (d k l : ℕ) :=
  Format.pair (.pair .bit .bit) (.vec l (.pair (.pair .bit .bit) (.pair (.addr (d + 1)) (.addr k))))

abbrev Input (m d k l : ℕ) := Format.pair (Neighborhood.Rows m d) (.vec (m + k) (Suffix d k l))
abbrev Graph (m l : ℕ) :=
  Format.pair (Neighborhood.Rows m l) (.vec m (.pair (.pair .bit .bit) (Group.Flags l)))

def follow {m d : ℕ} (nav : (Neighborhood.Rows m d).obj) (parent : B m) (hop : B (d + 1)) :=
  if h : hop.val < 2 ^ d then nav parent ⟨hop.val, h⟩ else parent

def build (m d k l : ℕ) (r : (Input m d k l).obj) : (Graph (m + k) l).obj :=
  (fun i j =>
    let parent := (Match.rowIndex m k i).1
    let q := ((r.2 i).2 j).2
    (Match.rowIndex m k).symm (follow r.1 parent q.1, q.2),
   fun i => ((r.2 i).1, fun j => ((r.2 i).2 j).1))

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Child
end

section
/-! # Information represented by the graph header after a reset -/

namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Child
open Packing Coloring

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {a u m d : ℕ}

structure Describes (full : Bool) (G : HostNet F L a u) (host : G.V ↪ B m)
    (index : G.V → G.V → B d) (g : (Graph m d).obj) : Prop where
  live : ∀ i, (g.2 i).1.1 = true ↔ i ∈ Set.range host
  frozen : ∀ v, (g.2 (host v)).1.2 = true ↔ G.frozen v
  closed : ∀ v j, g.1 (host v) j ∈ Set.range host
  reciprocal : ∀ i j, g.1 i j ≠ i → ∃! l, g.1 (g.1 i j) l = i
  edge : ∀ v z, z ∈ (if full then G.N else G.C) v ↔
    ∃ j, g.1 (host v) j = host z ∧ ((g.2 (host v)).2 j).1 = true
  core : ∀ v z, z ∈ G.C v ↔ ∃ j, g.1 (host v) j = host z ∧ ((g.2 (host v)).2 j).2 = true
  hop : ∀ v z, z ∈ G.C v → g.1 (host v) (index v z) = host z

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Child
end

/-! # Certifying the graph header from the active and vacant columns -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Child
open Packing Coloring
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {a u m d : ℕ}
  (full : Bool) (G : HostNet F L a u) (host : G.V ↪ B m)
  (index : G.V → G.V → B d) (g : (Graph m d).obj)
local notation "adj" => (ite (full = true) G.N G.C)

theorem describes_of_columns
    (live : ∀ i, (g.2 i).1.1 = true ↔ i ∈ Set.range host)
    (frozen : ∀ v, (g.2 (host v)).1.2 = true ↔ G.frozen v)
    (idle : ∀ i ∉ Set.range host, ∀ j, g.1 i j = i)
    (used : ∀ v w, w ∈ adj v → g.1 (host v) (index v w) = host w ∧
      (g.2 (host v)).2 (index v w) = (true, decide (w ∈ G.C v)))
    (spare : ∀ v j, (∀ w ∈ adj v, index v w ≠ j) →
      g.1 (host v) j = host v ∧ (g.2 (host v)).2 j = (false, false)) :
    Describes full G host index g := by
  have sym : ∀ v w, w ∈ adj v → v ∈ adj w := by
    cases full
    · exact G.cs
    · exact G.ns
  have sub : ∀ v, G.C v ⊆ adj v := by
    cases full
    · exact fun _ _ h => h
    · exact G.sub
  have split (v j) :
      (∃ w ∈ adj v, index v w = j) ∨ (g.1 (host v) j = host v ∧ (g.2 (host v)).2 j = (false, false)) := by
    by_cases h : ∃ w ∈ adj v, index v w = j
    · exact .inl h
    exact .inr (spare v j (fun w hw he => h ⟨w, hw, he⟩))
  refine ⟨live, frozen, ?_, ?_, ?_, ?_, fun v w hw => (used v w (sub v hw)).1⟩
  · intro v j
    rcases split v j with ⟨w, hw, rfl⟩|⟨he, _⟩
    · exact ⟨w, (used _ _ hw).1.symm⟩
    · exact ⟨v, he.symm⟩
  · intro i j hn
    by_cases hi : i ∈ Set.range host
    swap
    · exact (hn (idle i hi j)).elim
    obtain ⟨v, rfl⟩ := hi
    rcases split v j with ⟨w, hw, rfl⟩|⟨he, _⟩
    swap
    · exact (hn he).elim
    rw [(used v w hw).1] at hn ⊢
    refine ⟨index w v, (used _ _ (sym _ _ hw)).1, fun l hl => ?_⟩
    rcases split w l with ⟨z, hz, rfl⟩|⟨he, _⟩
    · exact congrArg (index w) (host.injective ((used w z hz).1.symm.trans hl))
    · exact (hn (he.symm.trans hl)).elim
  · intro v w
    constructor
    · intro h
      exact ⟨index v w, (used v w h).1, congrArg Prod.fst (used v w h).2⟩
    rintro ⟨j, hj, h⟩
    rcases split v j with ⟨z, hz, rfl⟩|⟨_, he⟩
    · exact host.injective ((used v z hz).1.symm.trans hj) ▸ hz
    · rw [he] at h; cases h
  · intro v w
    constructor
    · intro h
      obtain ⟨he, hf⟩ := used v w (sub v h)
      exact ⟨index v w, he, by simp [hf, h]⟩
    rintro ⟨j, hj, h⟩
    rcases split v j with ⟨z, hz, rfl⟩|⟨_, he⟩
    · have : z = w := host.injective ((used v z hz).1.symm.trans hj)
      subst z
      simpa only [(used _ _ hz).2, decide_eq_true_eq] using h
    · rw [he] at h; cases h

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Child
end

/-! # Encoding the hardware at each reset host by a common suffix -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {Y w : ℕ}

namespace Child

abbrev Part (R : Rotor F Y w) (Δ n : ℕ) := R.Host (Schedule.Address n) (terminalWidth Δ Y)

def code (R : Rotor F Y w) (Δ n : ℕ) : Part R Δ n ↪ B (extra R Δ n) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  have h := Fintype.card_le_of_embedding (intervalCode n)
  rw [Fintype.card_fin, pow_succ] at h
  have ht := Nat.le_pow_clog (by decide : 1 < 2) (resetPositions R Δ)
  rw [Fintype.card_fin, extra, pow_add 2 n]
  refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
  unfold Part Rotor.Host resetPositions
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rw [mul_assoc, ← mul_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

end Child
namespace Setup

variable {S : Scheme F} {h u a Δ D : ℕ} {B' c : ℝ} [NeZero Y] [NeZero w]
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fits : U.Fits R c)

abbrev parts : (U.graph R fits).V ≃ U.G.V × Child.Part R Δ (h - a) :=
  Schedule.splitHost R a h (terminalWidth Δ Y)

abbrev neighbors (full : Bool) := if full then (U.graph R fits).N else (U.graph R fits).C

def host : (U.graph R fits).V ↪ B (S.m + Child.extra R Δ (h - a)) :=
  (U.parts R fits).toEmbedding.trans ((U.post.host.prodMap (Child.code R Δ (h - a))).trans
    (Match.rowIndex S.m (Child.extra R Δ (h - a))).symm.toEmbedding)

@[simp] theorem host_parts (i : (U.graph R fits).V) :
    Match.rowIndex S.m (Child.extra R Δ (h - a)) (U.host R fits i) =
      (U.post.host (U.parts R fits i).1, Child.code R Δ (h - a) (U.parts R fits i).2) :=
  (Match.rowIndex _ _).apply_symm_apply _

theorem frozen_parts (i : (U.graph R fits).V) :
    (U.graph R fits).frozen i = U.G.frozen (U.parts R fits i).1 := by
  rcases i with a|b <;> rfl

end Setup
end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-! # Numbering reset neighbors from the previous header -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset
open Packing Coloring Finset
open scoped Classical

variable {V W : Type} {C : V → Finset V} {d : ℕ}

def hops (nav : V → B d → V) (v w : V) : Finset (B d) :=
  univ.filter fun i => nav v i = w

def label (nav : V → B d → V) (v w : V) : Option (B d) :=
  if v = w then none else if h : (hops nav v w).Nonempty then some h.choose else none

theorem label_spec (nav : V → B d → V) {v w : V} (h : w = v ∨ ∃ i, nav v i = w) :
    (label nav v w).elim v (nav v) = w := by
  unfold label
  by_cases he : v = w
  · simp [he]
  obtain ⟨i, hi⟩ := h.resolve_left (Ne.symm he)
  have hh : (hops nav v w).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  rw [ite_eq_right he, dite_eq_left hh]
  exact (mem_filter.mp hh.choose_spec).2

theorem label_eq {nav : V → B d → V} {nav' : W → B d → W} {v t : V} {w z : W}
    (he : v = t ↔ w = z) (ht : ∀ j, nav v j = t ↔ nav' w j = z) :
    label nav v t = label nav' w z := by
  have hh : hops nav v t = hops nav' w z := by ext i; simp [hops, ht]
  simp only [label, he, hh]

def chart (nav : V → B d → V) (ok : ∀ v w, w ∈ C v → ∃ i, nav v i = w) : Chart C d where
  label := label nav
  self v := by simp [label]
  inj v i hi j hj he := by
    have decode (i : V) (h : i ∈ insert v (C v)) : (label nav v i).elim v (nav v) = i :=
      label_spec nav ((mem_insert.mp h).imp_right (ok v i))
    rw [← decode i hi, he, decode j hj]

end Unification.OmegaNetworks.Compression.Assembly.History.Reset

namespace Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
open Packing Coloring
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)

theorem host_nav (v : G.V) (j : B D.scheme.d) :
    p.post.host (p.post.nav v j) = D.nav r (p.post.host v) j := by
  have hh : ∃ w, p.post.host w = (r.1 (p.post.host v)).1 j := p.closed v j
  rw [Scheme.Posting.nav, dite_eq_left hh]
  exact hh.choose_spec

def resetChart : History.Reset.Chart G.C D.scheme.d :=
  History.Reset.chart p.post.nav fun v w he => by
    obtain ⟨i, hi, _⟩ := (p.core v w).mp he
    exact ⟨i, p.post.host.injective ((p.host_nav v i).trans hi)⟩

end Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
end

/-!
# Summing over repeated neighbor columns

All padding columns have zero demand. Their presence makes a sum
over the whole neighbor fiber independent of which column was chosen
for an unused contact.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
open Packing Coloring History.Reset Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u) (c : CoreContact G.C)

abbrev columns := hops p.post.nav c.val.1 c.val.2

theorem contact_mem : p.contactCol c ∈ p.columns c := by
  exact mem_filter.mpr ⟨mem_univ _, p.post.host.injective ((p.host_nav _ _).trans (p.nav_contact c))⟩

include hu in
private theorem no_units (j : B D.scheme.d) (hj : j ∈ p.columns c) (hn : j ≠ p.contactCol c)
    (b : Cell D.scheme.h) : p.usedCol c.val.1 b j = ∅ := by
  apply p.unused hu
  rintro ⟨c', he⟩
  obtain ⟨hv, hj'⟩ := Prod.mk.inj he
  have hs : c'.val.1 = c.val.1 := p.post.host.injective hv
  have ht : p.post.nav c'.val.1 (p.contactCol c') = c'.val.2 := (mem_filter.mp (p.contact_mem c')).2
  rw [hs, hj'] at ht
  have eq : c' = c := Subtype.ext (Prod.ext hs (ht.symm.trans (mem_filter.mp hj).2))
  exact hn (hj'.symm.trans (congrArg p.contactCol eq))

include hu in
theorem column_load (b : Cell D.scheme.h) (w : ℝ) :
    (coreDemands G.ix G.edge).amounts w c b =
      (∑ j ∈ p.columns c, (p.usedCol c.val.1 b j).card : ℕ) * w := by
  rw [p.contact_load hu, sum_eq_single_of_mem _ (p.contact_mem c)]
  exact fun j hj hn => by rw [p.no_units hu c j hj hn, card_empty]

include hu in
theorem column_total (w : ℝ) :
    (∑ b, (coreDemands G.ix G.edge).amounts w c b) =
      (∑ j ∈ p.columns c, (D.unitCount r (p.post.host c.val.1) j).val : ℕ) * w := by
  rw [p.amount_total hu, sum_eq_single_of_mem _ (p.contact_mem c)]
  intro j hj hn
  simp only [p.unit_count, p.no_units hu c j hj hn, card_empty, sum_const_zero]

end Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
end

/-! # Recovering both stubs of a unit from a local posting -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B')

abbrev tag (v : U.G.V) (x : Cell h) := (U.r (U.post.host v)).2 (U.post.block x)
abbrev pat (v : U.G.V) (x : Cell h) := S.decode (U.tag v x)

theorem stub_link (i : U.G.E) (t : Bool) :
    let v := Scheme.side U.G i t
    let q := Scheme.side U.G i (!t)
    (U.pat v (U.G.ix i)).peer 0 (U.post.stub i t) = some (U.post.index v q, 0, U.post.stub i (!t)) :=
  U.post.link i t

theorem endpoint (v : U.G.V) (x : Cell h) (t : Bool) (i : B S.e)
    (hp : 0 < (U.pat v x).width 0 i) (hd : (U.pat v x).direction 0 i = t)
    (he : ((U.pat v x).peer 0 i).isSome) :
    ∃ f, Scheme.side U.G f t = v ∧ U.G.ix f = x ∧ U.post.stub f t = i := by
  let p := U.post
  let z : S.Span := ((p.host v, p.block x, 0), i)
  have used : (S.peer U.r z).isSome := by simpa [Scheme.peer, Scheme.pattern, z, p, pat, tag] using he
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨z, ⟨0, hp⟩⟩
  have hit := congrArg Sigma.fst hq
  have key (i' : U.G.E) (b : Bool) (j : Fin u)
      (hs : (p.toSeating.ends (Scheme.endBit U.G i' b j)).1 = z) :
      ∃ f, Scheme.side U.G f t = v ∧ U.G.ix f = x ∧ U.post.stub f t = i := by
    have hspan := (p.ordered i' b j).1.symm.trans hs
    have hb : b = t := (p.dir i' b).symm.trans ((congrArg (S.direction U.r) hspan).trans hd)
    subst b
    obtain ⟨ha, hi⟩ := Prod.mk.inj hspan
    exact ⟨i', p.host.injective (Prod.mk.inj ha).1, p.block.injective (Prod.mk.inj (Prod.mk.inj ha).2).1, hi⟩
  change (p.toSeating.ends q).1 = z at hit
  rcases q with (i|e)|(i|e)
  · rw [← hit, p.input] at used
    cases used
  · obtain ⟨⟨f, j⟩, rfl⟩ := U.G.units.bits.symm.surjective e
    exact key f false j hit
  · rw [← hit, p.output] at used
    cases used
  · obtain ⟨⟨f, j⟩, rfl⟩ := U.G.units.bits.symm.surjective e
    exact key f true j hit

theorem stub_nav (e : U.G.E) (t : Bool) :
    let x := Scheme.side U.G e t
    let y := Scheme.side U.G e (!t)
    U.post.nav x (U.post.index x y) = y := by
  cases t
  · exact U.post.nav_target U.hu e
  · exact U.post.return_nav U.hu e

theorem transfer {e : U.G.E} {t : Bool} {v : U.G.V} {z : V.G.V}
    (hv : Scheme.side U.G e t = v) (ht : U.tag v (U.G.ix e) = V.tag z (U.G.ix e)) :
    ∃ f : V.G.E, Scheme.side V.G f t = z ∧ U.G.ix e = V.G.ix f ∧
      (∀ b, U.post.stub e b = V.post.stub f b) ∧
      U.post.index v (Scheme.side U.G e (!t)) = V.post.index z (Scheme.side V.G f (!t)) := by
  subst v
  let i := U.post.stub e t
  let x := U.G.ix e
  let v := Scheme.side U.G e t
  have pat : U.pat v x = V.pat z x := congrArg S.decode ht
  have eq := U.stub_link e t
  change (U.pat v x).peer 0 i = some _ at eq
  obtain ⟨f, hf, hx, hi⟩ := V.endpoint z x t i
    (by rw [← pat]; exact U.hu.trans_eq (U.post.length e t).symm)
    (by rw [← pat]; exact U.post.dir e t)
    (by rw [← pat, eq]; rfl)
  have other := V.stub_link f t
  dsimp only at other
  rw [hf, hx, hi, ← pat, eq, Option.some.injEq] at other
  refine ⟨f, hf, hx.symm, ?_, (Prod.mk.inj other).1⟩
  intro b
  by_cases hb : b = t
  · rw [hb]; exact hi.symm
  have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
  rw [this]
  exact (Prod.mk.inj (Prod.mk.inj other).2).2

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-!
# Common information read from a template header

A graph with very large full degree can omit its noncore edges
when they cannot affect a split at the present height.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (full : Bool)

abbrev adj := if full then U.G.N else U.G.C

structure Reading where
  flags : U.G.V → (Group.Flags S.d).obj
  counts : U.G.V → B S.d → ℕ
  chart : U.chart.label = label U.post.nav
  links : ∀ v z, z ∈ U.adj full v ↔ ∃ j, U.post.nav v j = z ∧ (flags v j).1 = true
  core : ∀ v z, z ∈ U.G.C v ↔ ∃ j, U.post.nav v j = z ∧ (flags v j).2 = true
  weight : ∀ (c : CoreContact U.G.C) x,
    U.amount c x = (∑ j ∈ hops U.post.nav c.val.1 c.val.2, ((U.pat c.val.1 x).uses j).card : ℕ) * ((u : ℝ) / B')
  total : ∀ c : CoreContact U.G.C,
    (∑ x, U.amount c x) = (∑ j ∈ hops U.post.nav c.val.1 c.val.2, counts c.val.1 j : ℕ) * ((u : ℝ) / B')

def reading {T : Template F} (U : Setup T.scheme T.scheme.h u a Δ D Y w B')
    (b : (Format.vec T.scheme.m T.header).obj) (p : T.Encodes (U.r, b) U.G)
    (he : p.post = U.post) (hc : U.chart = p.resetChart) : U.Reading T.full where
  flags v := T.flags (U.r, b) (U.post.host v)
  counts v j := (T.unitCount (U.r, b) (U.post.host v) j).val
  chart := by rw [hc, ← he]; rfl
  links v z := by
    change z ∈ T.adj U.G v ↔ _
    rw [p.edge, ← he]
    apply exists_congr
    intro j
    rw [← p.host_nav, p.post.host.injective.eq_iff]
  core v z := by
    rw [p.core, ← he]
    apply exists_congr
    intro j
    rw [← p.host_nav, p.post.host.injective.eq_iff]
  weight c x := by
    simp only [pat, tag, ← he, p.block]
    exact p.column_load U.hu c x _
  total c := by
    rw [← he]
    exact p.column_total U.hu c _

variable {U V full} (P : U.Reading full) (Q : V.Reading full)
  (σ : Cell a) (R : Relation U V) (n : ℕ)

structure Look : Prop where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  next : ∀ {k v z}, R k v z → ∀ j, R (k + 1) (U.post.nav v j) (V.post.nav z j)
  margin : U.g = V.g
  mix : U.Z.π = V.Z.π
  flags : ∀ {v z}, R n v z → P.flags v = Q.flags z
  counts : ∀ {v z}, R n v z → P.counts v = Q.counts z
  base : ∀ {v z}, R n v z → U.Z.base v = V.Z.base z
  tag : ∀ {v z}, R n v z → ∀ j, U.Z.group j = σ → U.tag v j = V.tag z j
  load : ∀ {v z}, R n v z → ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j

namespace Look
variable {P Q σ R n} (p : Look P Q σ R n)
  {v v' : U.G.V} {z z' : V.G.V} {k : ℕ}
include p

theorem group (x : Cell h) : U.Z.group x = V.Z.group x := by unfold Schedule.group; rw [p.mix]

theorem symm : Look Q P σ (flip R) n :=
  ⟨fun h r => p.widen h r, fun r s => (p.same r s).symm, fun r j => p.next r j,
   p.margin.symm, p.mix.symm, fun r => (p.flags r).symm, fun r => (p.counts r).symm,
   fun r => (p.base r).symm, fun r x h => (p.tag r x ((p.group x).trans h)).symm,
   fun r x h => (p.load r x ((p.group x).trans h)).symm⟩

variable (hk : k < n) (hr : R k v z) (ht : R n v' z')
include hk hr ht

theorem reach (j : B S.d) : U.post.nav v j = v' ↔ V.post.nav z j = z' :=
  p.same (p.widen hk (p.next hr j)) ht

theorem labels : U.chart.label v v' = V.chart.label z z' := by
  rw [P.chart, Q.chart]
  exact label_eq (p.same (p.widen hk.le hr) ht) (p.reach hk hr ht)

theorem columns : hops U.post.nav v v' = hops V.post.nav z z' := by
  ext j
  simp only [hops, mem_filter, mem_univ, true_and, p.reach hk hr ht]

theorem links : v' ∈ U.adj full v ↔ z' ∈ V.adj full z := by
  simp only [P.links, Q.links, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

theorem core : v' ∈ U.G.C v ↔ z' ∈ V.G.C z := by
  simp only [P.core, Q.core, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

end Look
end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # From matching records to a matching reset region -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup.Look
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w k n : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {full : Bool} {P : U.Reading full} {Q : V.Reading full}
  {σ : Cell a} {R : Relation U V} (p : Look P Q σ R n)
  {v v' : U.G.V} {z z' : V.G.V} {c : CoreContact U.G.C} {c' : CoreContact V.G.C}

include p in
theorem amounts (hk : k < n) (hr : R k c.val.1 c'.val.1) (ht : R k c.val.2 c'.val.2) :
    U.Z.capacity c = V.Z.capacity c' ∧ ∀ j, U.Z.group j = σ → U.amount c j = V.amount c' j := by
  have ha := p.widen hk.le hr
  have hb := p.widen hk.le ht
  have hs := p.columns hk hr hb
  have hc : (∑ j, U.amount c j) = (∑ j, V.amount c' j) := by
    rw [P.total, Q.total, hs, p.counts ha]
  have hd : contactDepth U.Z.base unitEnds c = contactDepth V.Z.base unitEnds c' :=
    congrArg₂ max (p.base ha) (p.base hb)
  constructor
  · change (∑ j, U.amount c j) / 2 ^ (contactDepth U.Z.base unitEnds c) + 1 / U.g =
      (∑ j, V.amount c' j) / 2 ^ (contactDepth V.Z.base unitEnds c') + 1 / V.g
    rw [hc, hd, p.margin]
  · intro j hj
    rw [P.weight, Q.weight, hs]
    simp only [pat, p.tag ha j hj]

include p in
theorem siblings (hk : k + 1 < n) (hr : R k v z) : Siblings U V σ R k v z := by
  intro c t he
  have hm : unitEnds c (!t) ∈ U.G.C v := he ▸ Chart.partner_mem U.G.cs c t
  obtain ⟨j, hj, _⟩ := (P.core _ _).mp hm
  let w := V.post.nav z j
  have ht : R (k + 1) (unitEnds c (!t)) w := hj ▸ p.next hr j
  have hm' := (p.core (by omega) hr (p.widen hk.le ht)).mp hm
  have hl := p.labels (by omega) hr (p.widen hk.le ht)
  have hv : R (k + 1) (unitEnds c t) z := he.symm ▸ p.widen (by omega) hr
  cases t
  · let c' : CoreContact V.G.C := ⟨(z, w), hm'⟩
    exact ⟨c', rfl, ht, hl, p.amounts (c' := c') hk hv ht⟩
  · let c' : CoreContact V.G.C := ⟨(w, z), V.G.cs _ _ hm'⟩
    exact ⟨c', rfl, ht, hl, p.amounts (c' := c') hk ht hv⟩

include p in
theorem side (hn : k < n) (hD : 0 < D) (delayed : full = false → h - a ≤ 32 * Nat.clog 2 (2 * D)) :
    SurveySide U V σ R k := by
  refine ⟨p.mix, fun _ _ _ hr hi => p.base (p.widen (hi.trans hn.le) hr),
    fun _ _ _ hr hi => p.load (p.widen (hi.trans hn.le) hr), ?_, ?_, ?_⟩
  · intro i v z hr hi t ht hd
    have hm : t ∈ U.adj full v := by
      by_cases he : full = true
      · simpa [adj, he] using ht
      have h' := delayed (by simpa using he)
      have hc : t ∈ U.G.C v := by
        by_contra hbad
        simp only [delay, resetDelay, hbad, ite_false] at hd
        omega
      simpa [adj, he] using hc
    obtain ⟨j, hj, _⟩ := (P.links _ _).mp hm
    let t' := V.post.nav z j
    have ht' : R (i + 1) t t' := hj ▸ p.next hr j
    have hh := p.widen (by omega : i + 1 ≤ n) ht'
    have he := (p.links (by omega) hr hh).mp hm
    have hc := p.core (by omega) hr hh
    refine ⟨?_, t', ?_, ?_, ht'⟩
    · unfold delay resetDelay
      apply Nat.mul_pos (by decide)
      apply Nat.clog_pos (by decide)
      have := U.hΔ
      split_ifs <;> omega
    · unfold adj at he
      split at he <;> first | exact he | exact V.G.sub _ he
    · simp only [delay, resetDelay, hc]
  · intro i v z hr hi
    exact p.siblings (by omega) hr
  · intro i v z hr hi e t hx hv
    obtain ⟨f, hz, hb, hs, he⟩ := U.transfer V hv (p.tag (p.widen (by omega) hr) _ hx)
    have ht := p.next hr (U.post.index v (Scheme.side U.G e (!t)))
    have eh := U.stub_nav e t
    have fh := V.stub_nav f t
    dsimp only at eh fh
    rw [hv] at eh
    rw [hz] at fh
    rw [eh, he, fh] at ht
    exact ⟨f, hz, ⟨hb, hs, p.labels (by omega) hr (p.widen (by omega) ht)⟩, ht⟩

include p in
theorem region (hn : k < n) (hD : 0 < D) (delayed : full = false → h - a ≤ 32 * Nat.clog 2 (2 * D)) :
    Region U V σ R k :=
  ⟨⟨p.side hn hD delayed, p.symm.side hn hD delayed⟩, p.widen,
    fun r s => p.same (p.widen hn.le r) (p.widen hn.le s),
    fun h r s => p.labels (h.trans hn) r (p.widen hn.le s)⟩

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup.Look
end

/-! # The explicit reset selected by a template's controller -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
open Packing History.Reset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj}
  (p : A.Encodes r G) {a t Δ D Y w Z k d : ℕ} {W ε : ℝ}

def margin (Δ : ℕ) := 2 * Δ * 2 ^ (32 * Nat.clog 2 (2 * Δ))

theorem margin_eq (Δ : ℕ) : (margin Δ : ℝ) = reserveCount Δ := by simp [margin, reserveCount]

variable (ok : Fits (G := G) a t Δ D (margin Δ) Z k d W ε) (enough : 4 * coreBins Δ ≤ Y)
  (space : Y ^ 2 * w ≤ 2 ^ t) (unit : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t)

def elected : Setup A.scheme A.scheme.h u a Δ D Y w W where
  T := T
  x := x
  y := y
  L := L
  G := G
  r := r.1
  post := p.post
  chart := p.resetChart
  k := t
  g := margin Δ
  ε := ε
  Z := p.resetSchedule ok
  bound := (p.resetSchedule ok).reserve G.cs G.sub ok.corePos ok.cdeg enough (margin_eq _)
  hu := ok.width
  hB := ok.capacity
  hΔ := ok.corePos
  deg := ok.cdeg
  space := space
  unit := unit

def reading : (p.elected ok enough space unit).Reading A.full :=
  Setup.reading _ r.2 p rfl rfl

end Unification.OmegaNetworks.Compression.Assembly.Template.Encodes
end

/-!
# Short records for the reset controller

The mixer and full contact totals are selected once. A subsequent
lookup uses one group of blocks at every host reached by a short
walk, with a Boolean mask for coincidences of host names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring
open scoped Classical
variable {F : Type} (A : Template F) (a k : ℕ) (ha : a ≤ A.scheme.h)
local notation "S" => A.scheme

abbrev summary := Format.pair (.addr A.scheme.h) (.vec A.scheme.m (A.Statistics k))
abbrev pair := A.format.pair (summary A k)
abbrev data := Format.pair (.addr A.scheme.ℓ) (.addr A.count)
abbrev row := (A.Statistics k).pair ((Group.Flags A.scheme.d).pair (.vec (A.scheme.h - a) (data A)))
abbrev bank := Fmt.groups A.scheme.m A.scheme.d a (row A a k)

def packet (x : (pair A k).obj) : (bank A a k).obj :=
  fun v => (A.nav x.1 v, fun i => (x.2.2 v, A.flags x.1 v, fun j =>
    let b := cellIndex _ (Mixing.original A.scheme.h a ha x.2.1 i j)
    ((x.1.1 v).2 b, A.counter x.1 v b)))

abbrev coincides (d n : ℕ) := Format.vec ((d + 1) * n) (.vec ((d + 1) * n) .bit)

def mask (n : ℕ) (r : A.format.obj) (v : B A.scheme.m) : (coincides A.scheme.d n).obj :=
  fun i j => decide (Neighborhood.walks n (A.nav r) v i = Neighborhood.walks n (A.nav r) v j)

abbrev sample (n t : ℕ) :=
  Format.pair (.pair .bit (.addr t)) (.pair (.pair (.addr A.scheme.h) (.addr a))
    (.pair (coincides A.scheme.d n) (Window.Walks n A.scheme.d (row A a k))))

def look (n t : ℕ) (x : (pair A k).obj) (v : B (A.scheme.m + t)) (i : B a) :
    (sample A a k n t).obj :=
  let p := Match.rowIndex A.scheme.m t v
  ((A.live x.1 p.1, p.2), (x.2.1, i), mask A n x.1 p.1, (Window.reads n (packet A a k ha x) p.1).2 i)

abbrev output (D : Template F) :=
  (data D).pair (.vec D.scheme.k (.vec D.scheme.e (BatchDescent.Trail.pointer S 0)))

abbrev whole (D : Template F) := D.format.pair (BatchDescent.Trail.controls S D.scheme 0)

def part (D : Template F) (x : (whole A D).obj) (v : B D.scheme.m) (i : B D.scheme.h) :
    (output A D).obj :=
  (((x.1.1 v).2 i, D.counter x.1 v i), x.2 v i)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # Representation of an elected reset by its short and long records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset
open Coloring Packing
open scoped Classical
variable {F : Type} [Field F] (A : Template F) {u a Δ D Y w : ℕ} {W : ℝ}
  (U : Setup A.scheme A.scheme.h u a Δ D Y w W)

structure Board (k : ℕ) where
  read : U.Reading A.full
  tape : (Tile.pair A k).obj
  nav : ∀ v i, U.post.host (U.post.nav v i) = A.nav tape.1 (U.post.host v) i
  live : ∀ i, A.live tape.1 i = true ↔ i ∈ Set.range U.post.host
  frozen : ∀ v, A.frozen tape.1 (U.post.host v) = true ↔ U.G.frozen v
  flags : ∀ v, read.flags v = A.flags tape.1 (U.post.host v)
  counts : ∀ v j, read.counts v j = ((tape.2.2 (U.post.host v)).2 j).val
  depth : ∀ v, U.Z.base v = (tape.2.2 (U.post.host v)).1.val
  mix : U.Z.π = menu A.scheme.h tape.2.1
  margin : U.g = reserveCount Δ
  block : ∀ x, U.post.block x = cellIndex _ x
  tag : ∀ v x, U.tag v x = (tape.1.1 (U.post.host v)).2 (cellIndex _ x)
  load : ∀ v x, U.G.load v x = A.load (A.counter tape.1 (U.post.host v) (cellIndex _ x))
  park : ∀ v x, push U.G.park U.L.charge (v, x) = A.park (A.counter tape.1 (U.post.host v) (cellIndex _ x))
  past : ∀ v x, U.G.past (v, x) = A.past (A.counter tape.1 (U.post.host v) (cellIndex _ x))

variable {A} {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {G : HostNet F L A.scheme.h u}
  {r : A.format.obj} (p : A.Encodes r G) {t Z k d : ℕ} {ε : ℝ}
  (ok : Template.Encodes.Fits (G := G) a t Δ D (Template.Encodes.margin Δ) Z k d W ε)
  (enough : 4 * coreBins Δ ≤ Y) (space : Y ^ 2 * w ≤ 2 ^ t) (unit : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t)

def electedBoard : Board A (p.elected ok enough space unit) k where
  read := p.reading ok enough space unit
  tape := (r, A.mixerChoice a t Δ D u _ Z k d ok.depth W r,
    fun v => (A.baseDepth a t Δ D Z k d W r v, A.unitCount r v))
  nav := p.host_nav
  live := p.live
  frozen := p.frozen
  flags _ := rfl
  counts _ _ := rfl
  depth := p.reset_depth ok
  mix := p.reset_mixer ok
  margin := Template.Encodes.margin_eq Δ
  block := p.block
  tag v x := congrArg (r.1 (p.post.host v)).2 (p.block x)
  load v x := (p.load v x).symm.trans (by rw [p.block]; rfl)
  park v x := (p.park v x).symm.trans (by rw [p.block]; rfl)
  past v x := (p.past v x).symm.trans (by rw [p.block]; rfl)

namespace Board
variable {U} (b : Board A U k) (v : U.G.V)

def node (p : List (B A.scheme.d)) := Window.visit U.post.nav v p

include b in
theorem at_node (p : List (B A.scheme.d)) :
    U.post.host (node v p) = Window.visit (A.nav b.tape.1) (U.post.host v) p := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    rw [show node v (j::p) = U.post.nav (node v p) j from rfl, b.nav, ih]
    rfl

def localRow (σ : Cell a) :=
  ((Tile.packet A a k U.groups b.tape) (U.post.host v)).2 (cellIndex a σ)

theorem original (x : Cell A.scheme.h) :
    Mixing.original A.scheme.h a U.groups b.tape.2.1 (cellIndex _ (U.Z.group x))
      (cellIndex _ (splitCell a U.groups (U.Z.π x)).2) = x := by
  simp only [Mixing.original, Mixing.merge, Equiv.symm_apply_apply, ← b.mix]
  change U.Z.π.symm ((splitCell a U.groups).symm (splitCell a U.groups (U.Z.π x))) = x
  simp

end Board
end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-! # Decoding a short parent hop and appending a hardware address -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset
open Coloring Packing Finset
open scoped Classical

namespace Child
variable {m d k l : ℕ} (r : (Input m d k l).obj)

theorem follow_hop (x : B m) (p : Option (B d)) :
    follow r.1 x (BatchDescent.Trail.hop d p) = p.elim x (r.1 x) := by
  cases p <;> simp [follow, BatchDescent.Trail.hop]

theorem build_hop (x : B (m + k)) (j : B l) (p : Option (B d)) (z : B k)
    (he : ((r.2 x).2 j).2 = (BatchDescent.Trail.hop d p, z)) :
    let v := (Match.rowIndex m k x).1
    (build m d k l r).1 x j = (Match.rowIndex m k).symm (p.elim v (r.1 v), z) := by
  simp only [build, he, follow_hop]

theorem build_stay (x : B (m + k)) (j : B l)
    (he : ((r.2 x).2 j).2 = (BatchDescent.Trail.hop d none, (Match.rowIndex m k x).2)) :
    (build m d k l r).1 x j = x :=
  (build_hop r x j none _ he).trans ((Match.rowIndex m k).symm_apply_apply _)

end Child

namespace Board
variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k : ℕ} {W : ℝ}
  {U : Setup A.scheme A.scheme.h u a Δ D Y w W} (b : Board A U k)

theorem parent_hop (v z : U.G.V) (h : z ∈ insert v (U.adj A.full v)) :
    (U.chart.label v z).elim (U.post.host v) (A.nav b.tape.1 (U.post.host v)) = U.post.host z := by
  have ht : z = v ∨ ∃ i, U.post.nav v i = z := by
    rcases mem_insert.mp h with he|he
    · exact .inl he
    obtain ⟨i, hi, _⟩ := (b.read.links _ _).mp he
    exact .inr ⟨i, hi⟩
  have he := label_spec U.post.nav ht
  rw [← b.read.chart] at he
  cases hm : U.chart.label v z with
  | none => simp only [hm, Option.elim_none] at he; exact congrArg U.post.host he
  | some i =>
    simp only [hm, Option.elim_some] at he
    exact (b.nav _ i).symm.trans (congrArg U.post.host he)

end Board
end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end
