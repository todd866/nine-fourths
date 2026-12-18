-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardLedger
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Nat.Pairing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Logic.Relation
import Mathlib.Tactic.GCongr

/-!
# Connectivity of the ordinary information carried by moving stations

Selectors are indexed by their cell, and the fresh wire created by a
crossing is indexed by the current stack length. Carrying information
to the neighboring cell extends each footprint along a seam.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface
open Relation
open scoped Classical
variable {V E : Type}

abbrev TraceSet (V : Type) := V → Finset (V ⊕ ℕ)

def available (n : ℕ) : V ⊕ ℕ → Prop
  | .inl _ => True
  | .inr j => j < n

def path (src dst : E → V) (u : TraceSet V) (j : V ⊕ ℕ) :=
  EqvGen (fun a b => j ∈ u a ∧ j ∈ u b ∧ ∃ e, src e = a ∧ dst e = b)

structure Tracks (src dst : E → V) (u : TraceSet V) (n : ℕ) : Prop where
  present : ∀ j, (∃ v, j ∈ u v) ↔ available n j
  connected : ∀ j v w, j ∈ u v → j ∈ u w → path src dst u j v w

def carry (u : TraceSet V) (n : ℕ) (s : Finset (V ⊕ ℕ)) (v w : V) : TraceSet V :=
  fun z => if z = v ∨ z = w then insert (.inr n) (u z ∪ s) else u z

variable {src dst : E → V} {u : TraceSet V} {n : ℕ} {s : Finset (V ⊕ ℕ)} {v w : V}

theorem carry_mono (z : V) : u z ⊆ carry u n s v w z := by
  unfold carry
  split_ifs
  · exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  · exact Finset.Subset.refl _

theorem tracks_init : Tracks src dst (fun v => {Sum.inl v}) 0 := by
  constructor
  · rintro (v|j)
    · exact ⟨fun _ => trivial, fun _ => ⟨v, by simp⟩⟩
    · simp [available]
  · intro j v w hv hw
    have : v = w := Sum.inl_injective ((Finset.mem_singleton.mp hv).symm.trans
      (Finset.mem_singleton.mp hw))
    subst w
    exact .refl _

theorem Tracks.carry (h : Tracks src dst u n) (hs : s ⊆ u v) (e : E)
    (adj : (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v)) :
    Tracks src dst (carry u n s v w) (n + 1) := by
  let u' := Surface.carry u n s v w
  have entered (j : V ⊕ ℕ) (z : V) (hz : j ∈ u' z) :
      j ∈ u z ∨ (z = v ∨ z = w) ∧ (j = .inr n ∨ j ∈ s) := by
    unfold u' Surface.carry at hz
    split_ifs at hz with ht
    · simp only [Finset.mem_insert, Finset.mem_union] at hz
      tauto
    · exact Or.inl hz
  have both (j : V ⊕ ℕ) (hj : j = .inr n ∨ j ∈ s) : j ∈ u' v ∧ j ∈ u' w := by
    simp only [u', Surface.carry, true_or, or_true, ↓reduceIte, Finset.mem_insert, Finset.mem_union]
    tauto
  have along (j : V ⊕ ℕ) (hj : j = .inr n ∨ j ∈ s) (z : V) (hz : z = v ∨ z = w) :
      path src dst u' j z v := by
    rcases hz with rfl|rfl
    · exact .refl _
    · obtain ⟨hv, hw⟩ := both j hj
      rcases adj with f|f
      · exact .symm _ _ (.rel _ _ ⟨hv, hw, e, f⟩)
      · exact .rel _ _ ⟨hw, hv, e, f⟩
  have earlier (j : V ⊕ ℕ) (x y : V) (hx : j ∈ u x) (hy : j ∈ u y) :
      path src dst u' j x y :=
    EqvGen.mono (fun a b h => ⟨carry_mono _ h.1, carry_mono _ h.2.1, h.2.2⟩) _ _
      (h.connected j x y hx hy)
  have fresh (z : V) : Sum.inr n ∉ u z := fun hj =>
    Nat.lt_irrefl n ((h.present _).mp ⟨z, hj⟩)
  constructor
  · intro j
    have hc : available (n + 1) j ↔ available n j ∨ j = .inr n := by
      cases j <;> simp [available]; omega
    rw [hc, ← h.present]
    constructor
    · rintro ⟨z, hz⟩
      rcases entered j z hz with hh|⟨_, hh|hh⟩
      · exact .inl ⟨z, hh⟩
      · exact .inr hh
      · exact .inl ⟨v, hs hh⟩
    · rintro (⟨z, hz⟩|hj)
      · exact ⟨z, carry_mono z hz⟩
      · exact ⟨v, (both _ (.inl hj)).1⟩
  · intro j x y hx hy
    by_cases hj : j = .inr n ∨ j ∈ s
    · have toSource (z : V) (hz : j ∈ u' z) : path src dst u' j z v := by
        rcases entered j z hz with hh|⟨hh, _⟩
        · rcases hj with rfl|hj
          · exact (fresh z hh).elim
          · exact earlier _ _ _ hh (hs hj)
        · exact along _ hj _ hh
      exact .trans _ _ _ (toSource x hx) (.symm _ _ (toSource y hy))
    · exact earlier _ _ _ ((entered _ _ hx).resolve_right (fun h => hj h.2))
        ((entered _ _ hy).resolve_right (fun h => hj h.2))

end Unification.OmegaNetworks.Sphere.Surface
end

/-! # Cells of a network and their nonempty oriented seams -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

structure Grid (V E C : Type) where
  src : E → V
  dst : E → V
  cell : V → C
  stationRank : V → ℕ := fun _ => 0
  cellRank : C → ℕ := fun _ => 0
  packetRank : E → ℕ := fun _ => 0

namespace Grid
open Finset
open scoped Classical

variable {V E C : Type} (g : Grid V E C)

abbrev Seam := {p : C × C // p.1 ≠ p.2 ∧ ∃ e, g.cell (g.src e) = p.1 ∧ g.cell (g.dst e) = p.2}

def seamRank (v : g.Seam) := Nat.pair (g.cellRank v.val.1) (g.cellRank v.val.2)

def stations [Fintype V] (c : C) := univ.filter fun v => g.cell v = c

def ports [Fintype C] (c : C) := univ.filter fun s : g.Seam => s.val.1 = c ∨ s.val.2 = c

def uses [Fintype E] (v : V) := univ.filter fun e => g.src e = v ∨ g.dst e = v

def carries [Fintype E] (s : g.Seam) :=
  univ.filter fun e => g.cell (g.src e) = s.val.1 ∧ g.cell (g.dst e) = s.val.2

end Grid
end Unification.OmegaNetworks.Sphere
end

/-! # Counting port incidences in a grid of stations -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Grid
open Finset
open scoped Classical

variable {V E C : Type} [Fintype C] (g : Grid V E C)

/-- Each crossing wire along a port charges its unique endpoint in this cell. -/
theorem carries_le_uses [Fintype V] [Fintype E] (c : C) :
    ∑ s ∈ g.ports c, (g.carries s).card ≤ ∑ v ∈ g.stations c, (g.uses v).card := by
  rw [← card_sigma, ← card_sigma]
  let charge (p : Σ _ : g.Seam, E) : Σ _ : V, E :=
    ⟨if p.1.val.1 = c then g.src p.2 else g.dst p.2, p.2⟩
  apply card_le_card_of_injOn charge
  · rintro ⟨s, e⟩ he
    obtain ⟨hs, ha, hb⟩ : (s.val.1 = c ∨ s.val.2 = c) ∧
        g.cell (g.src e) = s.val.1 ∧ g.cell (g.dst e) = s.val.2 := by
      simpa only [mem_coe, mem_sigma, ports, carries, mem_filter_univ] using he
    by_cases hd : s.val.1 = c
    · simp [charge, hd, stations, uses, ha]
    · simp [charge, hd, stations, uses, hb, hs.resolve_left hd]
  · rintro ⟨s, e⟩ he ⟨t, a⟩ ha eq
    have ee : e = a := congrArg (fun p => p.2) eq
    subst a
    have hs := (mem_filter.mp (mem_sigma.mp he).2).2
    have ht := (mem_filter.mp (mem_sigma.mp ha).2).2
    have st : s = t := Subtype.ext (Prod.ext (hs.1.symm.trans ht.1) (hs.2.symm.trans ht.2))
    cases st
    rfl

/-- Each neighboring cell contributes at most two oriented ports. -/
theorem ports_bound (N : C → Finset C) (sym : ∀ c d, d ∈ N c → c ∈ N d)
    (adj : ∀ e, g.cell (g.src e) ≠ g.cell (g.dst e) → g.cell (g.dst e) ∈ N (g.cell (g.src e)))
    (c : C) : (g.ports c).card ≤ 2 * (N c).card := by
  calc
    _ ≤ (({c} ×ˢ N c) ∪ (N c ×ˢ {c})).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro s hs
      obtain ⟨hne, e, ha, hb⟩ := s.property
      have hn : s.val.2 ∈ N s.val.1 := by rw [← ha, ← hb] at hne ⊢; exact adj e hne
      rcases (mem_filter.mp hs).2 with rfl | rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, hn⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨sym _ _ hn, mem_singleton_self _⟩)
    _ ≤ _ := by simpa [Nat.two_mul] using card_union_le ({c} ×ˢ N c) (N c ×ˢ {c})

end Unification.OmegaNetworks.Sphere.Grid
end

/-! # Numbering a finite set by a local key -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Grid

open Finset
open scoped Classical
variable {A B : Type}

/-- Use increasing key order where the keys distinguish the elements.
Unordered inputs still allow the same contraction proofs. -/
def number (f : A → ℕ) (s : Finset A) : Fin s.card ≃ ↥s :=
  if h : Function.Injective (fun v : s => f v.val) then
    letI := LinearOrder.lift' (fun v : s => f v.val) h
    (Fintype.orderIsoFinOfCardEq s (by simp)).toEquiv
  else Fintype.equivOfCardEq (by simp)

theorem number_lt {f : A → ℕ} {s : Finset A} (hf : Set.InjOn f s) (i j : Fin s.card) :
    f (number f s i).val < f (number f s j).val ↔ i < j := by
  have h : Function.Injective (fun v : s => f v.val) :=
    fun i j e => Subtype.ext (hf i.property j.property e)
  unfold number
  rw [dite_eq_left h]
  let _ := LinearOrder.lift' (fun v : s => f v.val) h
  exact (Fintype.orderIsoFinOfCardEq s (by simp)).lt_iff_lt

/-- Absolute element names disappear after numbering. The ordered
list of keys depends only on the unordered set of keys. -/
theorem number_keys {f : A → ℕ} {s : Finset A} (hf : Set.InjOn f s) :
    List.ofFn (fun i => f (number f s i).val) = (s.image f).sort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
  · rw [List.pairwise_ofFn]
    intro i j h
    exact ((number_lt hf i j).mpr h).le
  · exact pairwise_sort _ _
  · apply (List.perm_ext_iff_of_nodup ?_ (sort_nodup _ _)).mpr
    · intro k
      simp only [List.mem_ofFn, mem_sort, mem_image]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, (number f s i).property, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨(number f s).symm ⟨x, hx⟩, by simp⟩
    exact List.nodup_ofFn.mpr fun i j h => (number f s).injective
      (Subtype.ext (hf (number f s i).property (number f s j).property h))

end Unification.OmegaNetworks.Sphere.Grid
end

section
/-! # Transporting stationwise properties through a scene update -/

namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Function
open scoped Classical
variable {F T V E X : Type} [Field F] {r t P : ℕ} {s : Stage F r t T V E X}

omit [Field F] in
theorem all_put {v : V} {c : s.Ct} {Q : V → s.St → Prop}
    (old : ∀ z, ∀ x ∈ (s.scene.cell z).stations, Q z x)
    (new : ∀ x ∈ c.stations, Q v x) :
    ∀ z, ∀ x ∈ ((s.put v c).scene.cell z).stations, Q z x := by
  intro z
  change ∀ x ∈ (update s.scene.cell v c z).stations, Q z x
  by_cases h : z = v
  · subst z; rw [update_self]; exact new
  · rw [update_of_ne h]; exact old z

theorem all_advance {u : s.St} {a : Passage P u} {v w : V} {j : E} {L R : s.Sock}
    {S : Lower F r} {i : a.Branch}
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    {Q : V → Station F r t (Tag V T) (Stack X t s.hidden × Level t u.b) → Prop}
    (old : ∀ z, ∀ x ∈ (s.scene.cell z).stations, Q z (x.pull Prod.fst id))
    (leave : Q v (a.leaves (Tag.leave s.hidden.length) i))
    (take : Q w (a.arrives (u.label.take s.hidden.length) S i)) :
    ∀ z, ∀ x ∈ ((s.advance a v w j L R S i).scene.cell z).stations, Q z x := by
  intro z
  change ∀ x ∈ (update (update (fun z => (s.scene.cell z).pull Prod.fst id) v
    (a.left L j (Tag.leave s.hidden.length) i)) w
    (a.right R j (u.label.take s.hidden.length) S i) z).stations, Q z x
  by_cases h : z = w
  · subst z
    rw [update_self]
    simp only [Passage.right, Cell.insert, Cell.pull, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨take, fun x hx => old w x (by rwa [hw])⟩
  rw [update_of_ne h]
  by_cases h' : z = v
  · subst z
    rw [update_self]
    simp only [Passage.left, Cell.insert, Cell.pull, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨leave, fun x hx => old v x (by rw [hv]; exact List.mem_cons_of_mem _ hx)⟩
  simp only [update_of_ne h', Cell.pull, List.forall_mem_map]
  exact old z

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-! # Information that a station may read -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} {r t : ℕ}

def base : (ns : List ℕ) → Stack X t ns → X
  | [], x => x
  | _ :: ns, x => base ns x.1

/-- Agreement on one ordinary key. Natural-number keys are introduced
sequentially and their values are homogeneous states. -/
def Observe (keys : V → X → X → Prop) :
    (ns : List ℕ) → V ⊕ ℕ → Stack X t ns → Stack X t ns → Prop
  | [], .inl i, x, y => keys i x y
  | [], .inr _, _, _ => True
  | _ :: ns, j, x, y => Observe keys ns j x.1 y.1 ∧ (j = .inr ns.length → x.2 = y.2)

structure Reads (keys : V → X → X → Prop) (ext : T → X → X → Prop)
    (l : List ℕ) (seen : Finset (V ⊕ ℕ)) (a : Station F r t (Tag V T) (Stack X t l)) : Prop where
  named : a.label.name ≠ none → a.label.role = .collector
  within : a.label.reads ⊆ seen
  respects : ∀ x y, (∀ j ∈ a.label.reads, Observe keys l j x y) →
    (∀ i, a.label.name = some i → ext i (base l x) (base l y)) → a.table x = a.table y

def Controls (s : Stage F r t T V E X) (keys : V → X → X → Prop) (ext : T → X → X → Prop) : Prop :=
  ∀ v, ∀ a ∈ (s.scene.cell v).stations, Reads keys ext s.hidden (s.footprint v) a

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-!
# Propagation of ordinary information

Merging takes the union of the reads. A crossing transfers those reads
and creates one independent key for the mover's former private state.
The near-side residue needs only that new key.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] {r t P g H U : ℕ}
  {s s' : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}
  {l : List ℕ} {u v : Station F r t (Tag V T) (Stack X t l)} {seen : Finset (V ⊕ ℕ)}

omit [Field F] in
theorem Reads.unnamed (h : Reads keys ext l seen u) (h' : u.label.role ≠ .collector) :
    u.label.name = none := by
  by_contra hn
  exact h' (h.named hn)

omit [Field F] in
theorem Reads.join_name (h : Reads keys ext l seen u) (k : Reads keys ext l seen v)
    (hv : v.label.role ≠ .collector) : (u.label.join v.label).name = u.label.name := by
  unfold Tag.join
  split_ifs with hu
  · rfl
  · exact (k.unnamed hv).trans (h.unnamed hu).symm

theorem Reads.merge (h : Reads keys ext l seen u) (k : Reads keys ext l seen v)
    (hv : v.label.role ≠ .collector) (q : ℤ × ℤ) :
    Reads keys ext l seen (mergeAt u v (u.label.join v.label) q) := by
  have join := h.join_name k hv
  have union : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.label.join v.label).name ≠ none → (u.label.join v.label).role = .collector
    rw [join]
    intro hn
    simp [Tag.join, h.named hn]
  · change (u.label.join v.label).reads ⊆ seen
    rw [union]
    exact union_subset h.within k.within
  · intro x y hr he
    change ∀ j ∈ (u.label.join v.label).reads, _ at hr
    rw [union] at hr
    change ∀ i, (u.label.join v.label).name = some i → _ at he
    rw [join] at he
    have h₁ := h.respects x y (fun j hj => hr j (mem_union_left _ hj)) he
    have h₂ := k.respects x y (fun j hj => hr j (mem_union_right _ hj))
      (by simp [k.unnamed hv])
    unfold mergeAt Surface.merge
    simp only [jointWeight, h₁, h₂]

theorem Step.controls (h : Step P g H U s s') (hc : s.Controls keys ext) :
    s'.Controls keys ext := by
  cases h with
  | perm v ls hv => exact all_put hc (fun a ha => hc v a (hv.mem_iff.mpr ha))
  | expire v c u hv ha ready =>
    refine all_put (Q := fun z => Reads keys ext s.hidden (s.footprint z)) (c := c.insert {u with label := {u.label with role := .collector}}) hc ?_
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h ⊢
    exact ⟨⟨fun _ => rfl, h.1.within, h.1.respects⟩, h.2⟩
  | merge v c a b n hv ha ready j q hq bound =>
    refine all_put (Q := fun z => Reads keys ext s.hidden (s.footprint z)) hc ?_
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h ⊢
    exact ⟨h.1.merge h.2.1 (by simp [ha]) q, h.2.2⟩
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    let f := carry s.footprint s.hidden.length u.label.reads v w
    have hu := hc v u (by simp [hv, Cell.insert])
    have hn' := hu.unnamed (by simp [ha])
    refine all_advance hv hw (Q := fun z => Reads keys ext (u.b :: s.hidden) (f z)) ?_ ?_ ?_
    · intro z b hb
      have h := hc z b hb
      refine ⟨h.named, h.within.trans (carry_mono z), ?_⟩
      intro x y hr he
      exact h.respects x.1 y.1 (fun j hj => (hr j hj).1) he
    · refine ⟨fun h => (h rfl).elim, ?_, ?_⟩
      · change {Sum.inr s.hidden.length} ⊆ f v
        simp [f, carry]
      · intro x y hr _
        have e := (hr (.inr s.hidden.length) (mem_singleton_self _)).2 rfl
        unfold Passage.leaves residue
        simp only [e]
    · refine ⟨fun h => (h hn').elim, ?_, ?_⟩
      · change insert (.inr s.hidden.length) u.label.reads ⊆ f w
        simp [f, carry]
      · intro x y hr he
        have e := (hr (.inr s.hidden.length) (mem_insert_self _ _)).2 rfl
        have e' := hu.respects x.1 y.1 (fun j hj => (hr j (mem_insert_of_mem hj)).1) he
        unfold Passage.arrives transfer
        simp only [e, e']

theorem Step.tracks {src dst : E → V} (h : Step P g H U s s')
    (hs : s.Layout src dst g) (hc : s.Controls keys ext)
    (hp : Tracks src dst s.footprint s.hidden.length) :
    Tracks src dst s'.footprint s'.hidden.length := by
  cases h with
  | perm => exact hp
  | expire => exact hp
  | merge => exact hp
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    have hu := hc v u (by simp [hv, Cell.insert])
    apply hp.carry hu.within j
    have hl := (hs.incident v j).mp (by simp [ports, hv, Cell.insert, Socket.plug])
    have hr := (hs.incident w j).mp (by simp [ports, hw, Socket.plug])
    grind

theorem Reach.controls (h : s.Reach P g H U s') (hc : s.Controls keys ext) :
    s'.Controls keys ext := by
  induction h with
  | refl => exact hc
  | tail _ step ih => exact step.controls ih

theorem Reach.tracks {src dst : E → V} (h : s.Reach P g H U s') (hs : s.Layout src dst g)
    (hc : s.Controls keys ext) (hp : Tracks src dst s.footprint s.hidden.length) :
    Tracks src dst s'.footprint s'.hidden.length := by
  suffices s'.Layout src dst g ∧ Tracks src dst s'.footprint s'.hidden.length from this.2
  induction h with
  | refl => exact ⟨hs, hp⟩
  | tail h step ih => exact ⟨step.layout ih.1, step.tracks ih.1 (Reach.controls h hc) ih.2⟩

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-!
# Bounding the number of ordinary keys at a cell

A fresh private state becomes local to the departure cell. The only
non-collector allowed to carry keys from elsewhere is the current
mover. Its number of nonlocal keys grows linearly in its crossing
count, independently of the number of untouched auxiliary marks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U L : ℕ}
  {s s' : Stage F r t T V E X}

def visits (s : Stage F r t T V E X) (v : V) := ∑ e ∈ s.edges v, s.hits e

def loadLimit (U L : ℕ) := (U + 1) * (L + 2) + 1

private def Watch (L : ℕ) (home : Finset (V ⊕ ℕ)) (tag : Tag V T) :=
  tag.role ≠ .collector → (tag.reads \ home).card ≤ tag.role.clock * (L + 2)

def Load (s : Stage F r t T V E X) (U L : ℕ) : Prop :=
  ∃ home : TraceSet V,
    (∀ v, (home v).card ≤ s.visits v + 1) ∧
    (∀ v, (s.footprint v).card ≤ s.visits v * loadLimit U L + 1) ∧
    ∀ v, ∀ a ∈ (s.scene.cell v).stations, Watch L (home v) a.label

variable {home home' : Finset (V ⊕ ℕ)} {a b : Tag V T}

private theorem Watch.mono (h : Watch L home a) (hh : home ⊆ home') : Watch L home' a :=
  fun hn => (card_le_card (sdiff_subset_sdiff (Subset.refl _) hh)).trans (h hn)

private theorem Watch.merge (ha : Watch L home a) (hb : Watch L home b)
    (h : a.role.clock = 0) : Watch L home (a.join b) := by
  by_cases hn : a.role = .collector
  · simp [Watch, Tag.join, hn]
  have he : a.reads \ home = ∅ := card_eq_zero.mp (by simpa [h] using ha hn)
  have hs : (a.reads ∪ b.reads) \ home = b.reads \ home := by
    ext x
    have h := sdiff_eq_empty_iff_subset.mp he
    simp only [mem_sdiff, mem_union]
    grind
  simpa only [Watch, Tag.join, hn, ↓reduceIte, hs] using hb

private theorem Watch.size (h : Watch L home a) (hn : a.role ≠ .collector)
    (hh : home.card ≤ L + 1) : a.reads.card + 1 ≤ (a.role.clock + 1) * (L + 2) := by
  have he : a.reads ⊆ (a.reads \ home) ∪ home := by intro x hx; simp [hx]
  have := (card_le_card he).trans (card_union_le _ _)
  have := h hn
  rw [add_mul, one_mul]
  omega

theorem init_load {keys : V → X → X → Prop} {ext : T → X → X → Prop}
    (hc : s.Controls keys ext) (hi : ∀ v, s.footprint v = {Sum.inl v}) : s.Load U L := by
  refine ⟨s.footprint, fun v => ?_, fun v => ?_, fun v a ha _ => ?_⟩
  · simp [hi]
  · simp [hi]
  · simp [sdiff_eq_empty_iff_subset.mpr (hc v a ha).within]

variable [Field F]

theorem Step.load (h : Step P g H U s s') (hc : s.Load U L)
    (hvis : ∀ v, s.visits v ≤ L) : s'.Load U L := by
  obtain ⟨pool, hp, hseen, hw⟩ := hc
  have visits' (v) : s'.visits v = ∑ e ∈ s.edges v, s'.hits e := by rw [visits, h.edges_eq]
  cases h with
  | perm v ls hs =>
    refine ⟨pool, fun z => ?_, fun z => ?_, all_put hw (fun a ha => hw v a (hs.mem_iff.mpr ha))⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
  | expire v c u hv =>
    refine ⟨pool, fun z => ?_, fun z => ?_, ?_⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
    · refine all_put (Q := fun z a => Watch L (pool z) a.label)
        (c := c.insert {u with label := {u.label with role := .collector}}) hw ?_
      have h := hw v
      rw [hv] at h
      simp only [Cell.insert, List.forall_mem_cons] at h ⊢
      exact ⟨fun hn => (hn rfl).elim, h.2⟩
  | merge v c a b n hv ha ready j q hq bound =>
    refine ⟨pool, fun z => ?_, fun z => ?_, ?_⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
    · refine all_put (Q := fun z a => Watch L (pool z) a.label) hw ?_
      have h := hw v
      rw [hv] at h
      simp only [Cell.insert, List.forall_mem_cons] at h ⊢
      exact ⟨h.1.merge h.2.1 (ready.1 a (by simp)), h.2.2⟩
  | cross v w j A B u a S i n hv hw' ne he hh ha hn ready =>
    let s₁ := s.advance a v w j A B S i
    let next := update pool v (insert (.inr s.hidden.length) (pool v))
    have inc (z : V) : s₁.visits z = s.visits z + if j ∈ s.edges z then 1 else 0 := by
      rw [visits']
      have e (k) : s₁.hits k = s.hits k + if k = j then 1 else 0 := by
        by_cases h : k = j <;> simp [s₁, advance, h]
      change (∑ k ∈ s.edges z, s₁.hits k) = _
      simp only [e, sum_add_distrib, sum_ite_eq', visits]
    have near (z : V) (hz : z = v ∨ z = w) : s₁.visits z = s.visits z + 1 := by
      rw [inc, ite_eq_left]
      rcases hz with rfl|rfl
      · simp [edges, hv, Socket.plug, Cell.insert]
      · simp [edges, hw', Socket.plug]
    have mono (z : V) : s.visits z ≤ s₁.visits z := by rw [inc]; omega
    have hu := (hw v u (by simp [hv, Cell.insert])).size (by simp [ha])
      ((hp v).trans (Nat.add_le_add_right (hvis v) 1))
    have hu' : u.label.reads.card + 1 ≤ loadLimit U L := by
      rw [ha, Role.clock] at hu
      unfold loadLimit
      exact hu.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hn.le)).trans (Nat.le_succ _))
    change s₁.Load U L
    refine ⟨next, ?_, ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z; dsimp only [next]; rw [update_self, near v (.inl rfl)]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right (hp v) 1)
      · dsimp only [next]; rw [update_of_ne hz]
        exact (hp z).trans (Nat.add_le_add_right (mono z) 1)
    · intro z
      change (carry _ _ _ v w z).card ≤ _
      unfold carry
      split_ifs with hz
      · rw [near z hz, add_mul, one_mul]
        have h₀ := card_insert_le (Sum.inr s.hidden.length) (s.footprint z ∪ u.label.reads)
        have h₁ := card_union_le (s.footprint z) u.label.reads
        have h₂ := hseen z
        omega
      · exact (hseen z).trans (by gcongr; exact mono z)
    · refine all_advance hv hw' (Q := fun z x => Watch L (next z) x.label) ?_ ?_ ?_
      · intro z x hx
        refine (hw z x hx).mono ?_
        by_cases h : z = v <;> simp [next, h]
      · change Watch L (next v) (Tag.leave _)
        have he : {Sum.inr s.hidden.length} ⊆ next v := by simp [next]
        simp [Watch, Tag.leave, sdiff_eq_empty_iff_subset.mpr he]
      · intro _
        change ((insert (Sum.inr s.hidden.length) u.label.reads) \ next w).card ≤ _
        exact ((card_le_card sdiff_subset).trans (card_insert_le _ _)).trans hu

theorem Reach.footprint_bound (h : s.Reach P g H U s') (hc : s.Load U L)
    (hvis : ∀ a, s.Reach P g H U a → ∀ v, a.visits v ≤ L) (v : V) :
    (s'.footprint v).card ≤ L * loadLimit U L + 1 := by
  have hs : s'.Load U L := by
    induction h with
    | refl => exact hc
    | tail h step ih => exact step.load ih (hvis _ h)
  exact (hs.choose_spec.2.1 v).trans (by gcongr; exact hvis _ h _)

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-!
# Station names stay in their original cells

Only collectors carry names. Moving a station can therefore neither
displace a name nor duplicate one.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Function
open scoped Classical

variable {F T V E X Y : Type} {r t P g H U : ℕ}

private def labels (c : Cell F r t (Tag V T) E X) :=
  c.stations.filterMap (fun a => a.label.name)

private theorem labels_insert (c : Cell F r t (Tag V T) E X) (a : Station F r t (Tag V T) X) :
    labels (c.insert a) = a.label.name.toList ++ labels c := by
  unfold labels Cell.insert
  simp only [List.filterMap_cons]
  cases a.label.name <;> rfl

private theorem labels_pull (c : Cell F r t (Tag V T) E X) (π : Y → X) :
    labels (c.pull π id) = labels c := by
  simp only [labels, Cell.pull, List.filterMap_map]
  rfl

def names (s : Stage F r t T V E X) (v : V) := labels (s.scene.cell v)

theorem mem_names (s : Stage F r t T V E X) (v : V) (i : T) :
    i ∈ s.names v ↔ ∃ a ∈ (s.scene.cell v).stations, a.label.name = some i :=
  List.mem_filterMap

variable {s s' : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}

private theorem names_put {v : V} {c : s.Ct} (z : V)
    (h : (labels c).Perm (s.names v)) : ((s.put v c).names z).Perm (s.names z) := by
  change (labels (update s.scene.cell v c z)).Perm _
  by_cases e : z = v
  · subst z; rwa [update_self]
  · rw [update_of_ne e]; exact .refl _

variable [Field F]

theorem Step.names (h : s.Step P g H U s') (hc : s.Controls keys ext) (z : V) :
    (s'.names z).Perm (s.names z) := by
  cases h with
  | perm v ls hl =>
    apply names_put
    exact hl.symm.filterMap _
  | expire v c u hv ha ready =>
    change ((s.put v _).names z).Perm _
    apply names_put
    rw [Stage.names, hv, labels_insert, labels_insert]
  | merge v c a b n hv ha ready j q hq bound =>
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h
    have hn := h.2.1.unnamed (by simp [ha])
    have hj := h.1.join_name h.2.1 (by simp [ha])
    apply names_put
    rw [Stage.names, hv, labels_insert, labels_insert, labels_insert]
    change ((a.label.join b.label).name.toList ++ _).Perm _
    rw [hj, hn]
    rfl
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    have hu := hc v u (by simp [hv, Cell.insert])
    have hn := hu.unnamed (by simp [ha])
    change (labels (update (update (fun z => (s.scene.cell z).pull Prod.fst id) v
      (a.left L j (Tag.leave s.hidden.length) i)) w
      (a.right R j (u.label.take s.hidden.length) S i) z)).Perm (labels (s.scene.cell z))
    by_cases h : z = w
    · subst z
      rw [update_self, hw, Passage.right, labels_insert, labels_pull]
      change (u.label.name.toList ++ _).Perm _
      rw [hn]
      rfl
    rw [update_of_ne h]
    by_cases h' : z = v
    · subst z
      rw [update_self, hv, Passage.left, labels_insert, labels_insert, labels_pull, hn]
      rfl
    · rw [update_of_ne h', labels_pull]

theorem Reach.names (h : s.Reach P g H U s') (hc : s.Controls keys ext) (z : V) :
    (s'.names z).Perm (s.names z) := by
  induction h with
  | refl => exact .refl _
  | tail h step ih => exact (step.names (Reach.controls h hc) z).trans ih

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-!
# One cell with station and seam marks

The local rule describes one bit in each packet. Different species
use independent assignments to these bits. Table entries can already
lie in an extension of the field of definition of the wiring rule.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere

open Plant
open scoped Classical

structure Template (F B T E X : Type) (r : ℕ) where
  stations : ℕ
  ports : ℕ
  label : Fin stations → T
  seam : Fin ports → E
  width : Fin (stations + ports) → ℕ
  weight : (i : Fin stations) → X → bitsAt (width (Fin.castAdd ports i)) r → B
  rule : Bits width → F

namespace Template

variable {F B T E X : Type} [Field F] [Field B] [Algebra F B] {r : ℕ}
  (u : Template F B T E X r)

def eval (x : X) (h : E → Wedge r) : B :=
  ∑ σ : (i : Fin (u.stations + u.ports)) → bitsAt (u.width i) r,
    (∏ j, algebraMap F B (u.rule (fun i => σ i j))) *
      (∏ i, u.weight i x (σ (Fin.castAdd u.ports i))) *
      (if ∀ i, (markCode (u.width (Fin.natAdd u.stations i)) r
        (σ (Fin.natAdd u.stations i))).val = h (u.seam i) then 1 else 0)

end Template
end Unification.OmegaNetworks.Sphere
end

/-!
# Local packet coordinates

Each mark carries all packets incident to a station or crossing a
seam, in the same fixed order at both ends. The local rule equates
every occurrence of an individual wire, independently in each species.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Grid

open Finset Plant
open scoped Classical

variable {V E C : Type} {r : ℕ}

def read (rank : E → ℕ) (s : Finset E) (x : Fin s.card → Bool) (e : E) : Bool :=
  if h : e ∈ s then x ((number rank s).symm ⟨e, h⟩) else false

def write (rank : E → ℕ) (s : Finset E) (x : E → Fin r → Bool) : bitsAt s.card r :=
  fun j i => x (number rank s i).val j

theorem read_write (rank : E → ℕ) {s : Finset E} (x : E → Fin r → Bool) (j : Fin r) {e : E} (he : e ∈ s) :
    read rank s (write rank s x j) e = x e j := by simp [read, write, he]

theorem read_ext {rank : E → ℕ} {s : Finset E} {x y : Fin s.card → Bool}
    (h : ∀ e ∈ s, read rank s x e = read rank s y e) : x = y := by
  funext i
  let e := number rank s i
  have he := h e.val e.property
  simpa [read, e, (number rank s i).property] using he

variable [Fintype V] [Fintype E] [Fintype C] (g : Grid V E C)

abbrev Index (c : C) := Fin ((g.stations c).card + (g.ports c).card)

def label (c : C) (i : Fin (g.stations c).card) : V := (number g.stationRank (g.stations c) i).val

def seam (c : C) (i : Fin (g.ports c).card) : g.Seam := (number g.seamRank (g.ports c) i).val

def mark (c : C) : g.Index c → Finset E :=
  Fin.append (g.uses ∘ g.label c) (g.carries ∘ g.seam c)

@[simp] theorem mark_label (c : C) (i : Fin (g.stations c).card) :
    g.mark c (Fin.castAdd _ i) = g.uses (g.label c i) := Fin.append_left _ _ _

@[simp] theorem mark_seam (c : C) (i : Fin (g.ports c).card) :
    g.mark c (Fin.natAdd _ i) = g.carries (g.seam c i) := Fin.append_right _ _ _

omit [Fintype E] [Fintype C] in
theorem label_cell (c : C) (i : Fin (g.stations c).card) : g.cell (g.label c i) = c :=
  (mem_filter.mp (number g.stationRank (g.stations c) i).property).2

omit [Fintype V] [Fintype E] in
theorem seam_installed (c : C) (s : g.Seam) (hs : s.val.1 = c ∨ s.val.2 = c) :
    ∃ i, g.seam c i = s := by
  have h : s ∈ g.ports c := mem_filter.mpr ⟨mem_univ _, hs⟩
  exact ⟨(number g.seamRank (g.ports c)).symm ⟨s, h⟩, by simp [seam]⟩

theorem appears (e : E) : ∃ i, e ∈ g.mark (g.cell (g.src e)) i := by
  let c := g.cell (g.src e)
  have h : g.src e ∈ g.stations c := by simp [stations, c]
  refine ⟨Fin.castAdd _ ((number g.stationRank (g.stations c)).symm ⟨g.src e, h⟩), ?_⟩
  simp [c, label, uses]

theorem touches (c : C) (i : g.Index c) {e : E} (he : e ∈ g.mark c i) :
    g.cell (g.src e) = c ∨ g.cell (g.dst e) = c := by
  induction i using Fin.addCases with
  | left i =>
    rw [mark_label] at he
    rcases (mem_filter.mp he).2 with hs | hd
    · exact .inl (hs ▸ g.label_cell _ i)
    · exact .inr (hd ▸ g.label_cell _ i)
  | right i =>
    rw [mark_seam] at he
    obtain ⟨hs, hd⟩ := (mem_filter.mp he).2
    rw [hs, hd]
    exact (mem_filter.mp (number g.seamRank (g.ports c) i).property).2

def width (c : C) (i : g.Index c) := (g.mark c i).card

abbrev Local (r : ℕ) (c : C) := ∀ i, bitsAt (g.width c i) r

def Agree (c : C) (x : Bits (g.width c)) : Prop :=
  ∀ i j e, e ∈ g.mark c i → e ∈ g.mark c j →
    read g.packetRank (g.mark c i) (x i) e = read g.packetRank (g.mark c j) (x j) e

def template (F : Type) [Field F] {B X : Type}
    (weight : V → X → (E → Fin r → Bool) → B) (c : C) : Template F B V g.Seam X r where
  stations := (g.stations c).card
  ports := (g.ports c).card
  label := g.label c
  seam := g.seam c
  width := g.width c
  weight i x z := weight (g.label c i) x (fun e j => read g.packetRank (g.mark c (Fin.castAdd _ i)) (z j) e)
  rule p := if g.Agree c p then 1 else 0

end Unification.OmegaNetworks.Sphere.Grid
end

/-! # Each original station has one mark and each seam has its two ends -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Grid
open Finset
open scoped Classical

variable {V E C : Type} (g : Grid V E C)

def labelEquiv [Fintype V] : (Σ c, Fin (g.stations c).card) ≃ V :=
  Equiv.ofBijective (fun p => g.label p.1 p.2) (by
    constructor
    · rintro ⟨c, i⟩ ⟨d, j⟩ he
      have eq : c = d := (g.label_cell c i).symm.trans
        ((congrArg g.cell he).trans (g.label_cell d j))
      subst d
      have h : i = j := (number g.stationRank (g.stations c)).injective (Subtype.ext he)
      subst j
      rfl
    · intro v
      have h : v ∈ g.stations (g.cell v) := by simp [stations]
      exact ⟨⟨g.cell v, (number g.stationRank _).symm ⟨v, h⟩⟩, by simp [label]⟩)

def endCell (s : g.Seam) (t : Bool) := cond t s.val.2 s.val.1

variable [Fintype C]

def side (c : C) (i : Fin (g.ports c).card) := decide ((g.seam c i).val.2 = c)

theorem endCell_side (c : C) (i : Fin (g.ports c).card) :
    g.endCell (g.seam c i) (g.side c i) = c := by
  have hs : (g.seam c i).val.1 = c ∨ (g.seam c i).val.2 = c :=
    (mem_filter.mp (number g.seamRank (g.ports c) i).property).2
  by_cases h : (g.seam c i).val.2 = c
  · simp [endCell, side, h]
  · simp [endCell, side, h, hs.resolve_right h]

def seamEquiv : (Σ c, Fin (g.ports c).card) ≃ g.Seam × Bool :=
  Equiv.ofBijective (fun p => (g.seam p.1 p.2, g.side p.1 p.2)) (by
    constructor
    · rintro ⟨c, i⟩ ⟨d, j⟩ he
      obtain ⟨hs, ht⟩ := Prod.mk.inj he
      have eq : c = d := (g.endCell_side c i).symm.trans
        ((congrArg₂ g.endCell hs ht).trans (g.endCell_side d j))
      subst d
      have h : i = j := (number g.seamRank (g.ports c)).injective (Subtype.ext hs)
      subst j
      rfl
    · rintro ⟨q, _|_⟩
      · obtain ⟨i, hi⟩ := g.seam_installed q.val.1 q (.inl rfl)
        exact ⟨⟨_, i⟩, Prod.ext hi (by simp [side, hi, q.property.1.symm])⟩
      · obtain ⟨i, hi⟩ := g.seam_installed q.val.2 q (.inr rfl)
        exact ⟨⟨_, i⟩, Prod.ext hi (by simp [side, hi])⟩)

end Unification.OmegaNetworks.Sphere.Grid
end

/-!
# Globally consistent seam assignments

The support of the product of the wiring rules is in bijection with
the original independent packet bits. Both directions of this
bijection matter in positive characteristic.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Grid
open Finset Plant
open scoped Classical

variable {V E C : Type} {r : ℕ}

private theorem code_read {rank : E → ℕ} {s t : Finset E} (x : bitsAt s.card r) (y : bitsAt t.card r)
    (h : s = t) (he : (markCode _ r x).val = (markCode _ r y).val) (j : Fin r) (e : E) :
    read rank s (x j) e = read rank t (y j) e := by
  subst t
  rw [(markCode _ r).injective (Subtype.ext he)]

variable [Fintype V] [Fintype E] [Fintype C] (g : Grid V E C)

def energy (r : ℕ) (s : g.Seam) := r * (8 * (g.carries s).card ^ 2)

abbrev State (r : ℕ) := ∀ s, Level r (g.energy r s)
abbrev Profile (r : ℕ) := g.State r × (∀ c, g.Local r c)

def Fits (h : g.State r) (c : C) (x : g.Local r c) : Prop :=
  ∀ i, (markCode (g.width c (Fin.natAdd _ i)) r (x (Fin.natAdd _ i))).val = (h (g.seam c i)).val

def Valid (z : g.Profile r) : Prop :=
  ∀ c, (∀ j, g.Agree c (fun i => z.2 c i j)) ∧ g.Fits z.1 c (z.2 c)

def record (x : E → Fin r → Bool) : g.Profile r :=
  (fun s => markCode _ r (write g.packetRank (g.carries s) x), fun c i => write g.packetRank (g.mark c i) x)

theorem valid_record (x : E → Fin r → Bool) : g.Valid (g.record x) := by
  intro c
  constructor
  · intro j i i' e hi hi'
    exact (read_write g.packetRank x j hi).trans (read_write g.packetRank x j hi').symm
  · intro i
    exact congrArg (fun s : Finset E => (markCode _ r (write g.packetRank s x)).val) (g.mark_seam c i)

theorem record_injective : Function.Injective (g.record (r := r)) := by
  intro x y he
  funext e j
  let c := g.cell (g.src e)
  obtain ⟨i, hi⟩ := g.appears e
  rw [← read_write g.packetRank x j hi, ← read_write g.packetRank y j hi]
  exact congrArg (fun z : g.Profile r => read g.packetRank (g.mark c i) (z.2 c i j) e) he

private theorem across {z : g.Profile r} (hz : g.Valid z) (e : E) (j : Fin r)
    (i : g.Index (g.cell (g.src e))) (i' : g.Index (g.cell (g.dst e)))
    (hi : e ∈ g.mark _ i) (hi' : e ∈ g.mark _ i')
    (hne : g.cell (g.src e) ≠ g.cell (g.dst e)) :
    read g.packetRank (g.mark _ i) (z.2 _ i j) e = read g.packetRank (g.mark _ i') (z.2 _ i' j) e := by
  let c := g.cell (g.src e)
  let d := g.cell (g.dst e)
  let s : g.Seam := ⟨(c, d), hne, e, rfl, rfl⟩
  obtain ⟨u, hu⟩ := g.seam_installed c s (.inl rfl)
  obtain ⟨v, hv⟩ := g.seam_installed d s (.inr rfl)
  let k := Fin.natAdd (g.stations c).card u
  let l := Fin.natAdd (g.stations d).card v
  have hk : g.mark c k = g.carries s := by rw [mark_seam, hu]
  have hl : g.mark d l = g.carries s := by rw [mark_seam, hv]
  have he : e ∈ g.carries s := mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩
  have eq := ((hz c).2 u).trans
    ((congrArg (fun s => (z.1 s).val) (hu.trans hv.symm)).trans ((hz d).2 v).symm)
  exact ((hz c).1 j i k e hi (hk.symm ▸ he)).trans
    ((code_read _ _ (hk.trans hl.symm) eq j e).trans ((hz d).1 j l i' e (hl.symm ▸ he) hi'))

theorem valid_range {z : g.Profile r} (hz : g.Valid z) : ∃ x, g.record x = z := by
  choose i hi using g.appears
  let x e j := read g.packetRank (g.mark _ (i e)) (z.2 _ (i e) j) e
  have hx c k j e (he : e ∈ g.mark c k) : x e j = read g.packetRank (g.mark c k) (z.2 c k j) e := by
    by_cases h : g.cell (g.src e) = c
    · subst c
      exact (hz _).1 j _ k e (hi e) he
    · have ht := (g.touches c k he).resolve_left h
      subst c
      exact g.across hz e j _ _ (hi e) he h
  have local_eq : (g.record x).2 = z.2 := by
    funext c k j
    exact read_ext fun e he => (read_write g.packetRank x j he).trans (hx c k j e he)
  refine ⟨x, Prod.ext ?_ local_eq⟩
  funext s
  obtain ⟨p, hp⟩ := g.seam_installed s.val.1 s (.inl rfl)
  have h₁ := (g.valid_record x s.val.1).2 p
  have h₂ := (hz s.val.1).2 p
  rw [local_eq] at h₁
  exact Subtype.ext ((congrArg (fun t => ((g.record x).1 t).val) hp.symm).trans
    ((h₁.symm.trans h₂).trans (congrArg (fun t => (z.1 t).val) hp)))

end Unification.OmegaNetworks.Sphere.Grid
end

/-! # Sewing a grid of local wiring rules -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Grid
open Finset Plant
open scoped Classical

variable {V E C X B : Type} [Fintype V] [Fintype E] [Fintype C] {r : ℕ}
  (g : Grid V E C) (F : Type) [Field F] [Field B] [Algebra F B]
  (w : V → X → (E → Fin r → Bool) → B)

instance stateFintype : Fintype (g.State r) := inferInstance

def LocalWeight := ∀ v x s t, (∀ e ∈ g.uses v, s e = t e) → w v x s = w v x t

private def term (x : X) (s : g.State r) (c : C) (t : g.Local r c) : B :=
  (∏ j, algebraMap F B ((g.template F w c).rule (fun i => t i j))) *
    (∏ i, (g.template F w c).weight i x (t (Fin.castAdd _ i))) *
      if g.Fits s c t then 1 else 0

private theorem term_valid {z : g.Profile r} (x : X)
    (h : (∏ c, g.term F w x z.1 c (z.2 c)) ≠ 0) : g.Valid z := by
  intro c
  have hc := prod_ne_zero_iff.mp h c (mem_univ _)
  unfold term at hc
  refine ⟨?_, ?_⟩
  · intro j
    have hj := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hc).1).1 j (mem_univ _)
    by_contra hn
    simp [template, hn] at hj
  · by_contra hn
    rw [ite_eq_right hn, mul_zero] at hc
    exact hc rfl

private theorem term_record (hw : g.LocalWeight w) (x : X) (s : E → Fin r → Bool) (c : C) :
    g.term F w x (g.record s).1 c ((g.record s).2 c) = ∏ v ∈ g.stations c, w v x s := by
  have hv := g.valid_record s c
  unfold term
  rw [ite_eq_left hv.2, mul_one]
  have he (j : Fin r) : (g.template F w c).rule (fun i => (g.record s).2 c i j) = 1 :=
    ite_eq_left (hv.1 j)
  simp_rw [he, map_one]
  rw [prod_const_one, one_mul]
  trans ∏ i : Fin (g.stations c).card, w (g.label c i) x s
  · refine prod_congr rfl fun i _ => ?_
    apply hw
    intro e he
    funext j
    exact read_write g.packetRank s j ((g.mark_label c i).symm ▸ he)
  · rw [prod_subtype (g.stations c) (fun _ => Iff.rfl)]
    exact Equiv.prod_comp (number g.stationRank (g.stations c)) (fun v => w v.val x s)

theorem sew (hw : g.LocalWeight w) (x : X) :
    (∑ s : g.State r, ∏ c, (g.template F w c).eval x (fun e => (s e).val)) =
      ∑ t : E → Fin r → Bool, ∏ v, w v x t := by
  let value (p : g.Profile r) := ∏ c, g.term F w x p.1 c (p.2 c)
  trans ∑ p, value p
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro s _
    trans ∏ c, ∑ t, g.term F w x s c t
    · apply prod_congr rfl
      intro c _
      unfold Template.eval term
      apply sum_congr rfl
      intro t _
      congr! 2
    · rw [Fintype.prod_sum]
  · rw [← sum_subset (subset_univ (univ.image (g.record (r := r)))) (by
        intro p _ hp
        by_contra h
        obtain ⟨t, ht⟩ := g.valid_range (g.term_valid F w x h)
        exact hp (mem_image.mpr ⟨t, mem_univ _, ht⟩)),
      sum_image g.record_injective.injOn]
    apply sum_congr rfl
    intro t _
    simp only [value, term_record g F w hw]
    exact prod_fiberwise _ _ _

end Unification.OmegaNetworks.Sphere.Grid
end

/-! # Using a fixed wiring program over a larger field -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Private

open Sphere Plant Finset
variable {F B : Type} [Field F] [Field B] [Algebra F B] {m n b d r : ℕ}

def Program.lift (B : Type) [Field B] [Algebra F B] (p : Program F n b d) :
    Program B n b d where
  labels := p.labels
  scalar e i := algebraMap F B (p.scalar e i)
  table e i j x y := algebraMap F B (p.table e i j x y)

private def push (u : Site F r) : Site B r := (algebraMap F B u.1, u.2)

private theorem push_bundle (z : Fin m → F) (V : Fin m → Wedge r) (l : List (Fin m)) :
    (bundle z V l).map push = bundle (algebraMap F B ∘ z) V l := by
  simp [bundle, List.map_flatMap, Function.comp_def, push]

private theorem push_sphere (xs : List (Site F r)) :
    algebraMap F B (wick fieldKernel xs) = wick fieldKernel (xs.map push) := by
  rw [wick_hom, wick_map]
  simp only [map_kernel, push]

theorem lift_eval (p : Program F n b d) (z : Fin m → F) (y q : Fin n → F)
    {w : Fin m → ℕ} (X : Marks w (d * b)) :
    algebraMap F B (p.eval q (marked z y X)) =
      (p.lift B).eval (algebraMap F B ∘ q) (marked (algebraMap F B ∘ z) (algebraMap F B ∘ y) X) := by
  simp only [Program.eval, Program.lift, term, marked, map_sum, map_prod, map_mul,
    push_sphere, List.map_append, push_bundle]
  rfl

theorem lift_demand (w : Fin m → ℕ) (L : Bits w → F) (X : Marks w r) :
    algebraMap F B (demand w L X) = demand w (algebraMap F B ∘ L) X := by
  simp only [demand, map_sum, apply_ite (algebraMap F B), map_prod, map_zero, Function.comp_apply]

end Unification.OmegaNetworks.Routing.Private
end

/-! # Applying the station tables to the implanted rule -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Template

open Plant Routing.Private Finset
open scoped Classical

variable {F B T E X : Type} [Field F] [Field B] [Algebra F B] {r : ℕ}
  (u : Template F B T E X r)

abbrev old (i : Fin u.stations) := Fin.castAdd u.ports i
abbrev edge (i : Fin u.ports) := Fin.natAdd u.stations i

abbrev level (i : Fin (u.stations + u.ports)) := r * (8 * (u.width i) ^ 2)

abbrev Local := ∀ i, Level r (u.level (u.old i))

def complete (a : u.Local) (h : E → Wedge r) (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    Marks u.width r :=
  Fin.addCases a (fun j => ⟨h (u.seam j), he j⟩)

def stationWeight (x : X) (i : Fin u.stations) (w : Level r (u.level (u.old i))) : B :=
  ∑ y, if markCode _ r y = w then u.weight i x y else 0

omit [Field F] [Algebra F B] in
theorem stationWeight_code (x : X) (i : Fin u.stations) (y : bitsAt (u.width (u.old i)) r) :
    u.stationWeight x i (markCode _ r y) = u.weight i x y := by
  simp [stationWeight, (markCode (u.width (u.old i)) r).injective.eq_iff]

theorem eval_demand (x : X) (h : E → Wedge r)
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    u.eval x h = ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) *
      demand u.width (algebraMap F B ∘ u.rule) (u.complete a h he) := by
  unfold eval demand
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  let y : u.Local := fun i => markCode _ r (σ (u.old i))
  have agree (v : u.Local) :
      (∀ i, markCode (u.width i) r (σ i) = u.complete v h he i) ↔
        y = v ∧ ∀ i, (markCode (u.width (u.edge i)) r (σ (u.edge i))).val = h (u.seam i) := by
    rw [Fin.forall_fin_add]
    simp only [old, edge, complete, Fin.addCases_left, Fin.addCases_right, funext_iff, y, Subtype.ext_iff]
  simp only [agree, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, y, old, edge,
    stationWeight_code, Function.comp_apply, mul_one]
  split_ifs
  · exact mul_comm _ _
  · rfl

end Unification.OmegaNetworks.Sphere.Template
end

/-! # One surface cell from a wiring template and a private program -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Template

open Plant Surface Routing.Private Finset
open scoped Classical

variable {F B T E X : Type} [Field B] {n b d : ℕ}
  (u : Template F B T E X (d * b))

/-- The original labels, a vacuum collector, and auxiliary slots. -/
abbrev Name (T : Type) (n : ℕ) := T ⊕ Option (Fin n)

variable (p : Program B n b d)

abbrev Atom := Station B (d * b) d (Name T n) (X × Fin p.labels)

variable (s : Shape n b d) (z : Fin (u.stations + u.ports) → B) (y : Fin n → B) (w : B)

def original (i : Fin u.stations) : Atom (T := T) (X := X) p where
  pos := z (u.old i)
  label := .inl (u.label i)
  a := u.level (u.old i)
  b := 0
  table x a _ := u.stationWeight x.1 i a

def aux (i : Fin n) : Atom (T := T) (X := X) p where
  pos := y i
  label := .inr (some i)
  a := (s.1 i).val
  b := (s.2 i).val
  table x := p.table s x.2 i

def collector : Atom (T := T) (X := X) p where
  pos := w
  label := .inr none
  a := 0
  b := 0
  table x _ _ := p.scalar s x.2

def cell : Cell B (d * b) d (Name T n) E (X × Fin p.labels) where
  ports := List.ofFn fun i => (u.seam i, z (u.edge i))
  stations := collector p s w :: (List.ofFn (aux p s y) ++ List.ofFn (u.original p z))

variable (P : ℕ) (x : X) (v : Fin p.labels)

private theorem batch_original (f : Test B (d * b) d) :
    batch P (x, v) (List.ofFn (u.original p z)) f =
      ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) *
        f (bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _)) [] := by
  rw [batch_ofFn]
  change (∑ a : u.Local, ∑ a' : Fin u.stations → Level d 0,
    (∏ i, u.stationWeight x i (a i)) *
      f (bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _))
        (bundle (fun i => z (u.old i)) (fun i => (a' i).val) (List.finRange _))) = _
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_unique]
  have hempty : bundle (fun i => z (u.old i)) (fun _ => (vac d).val)
      (List.finRange u.stations) = [] := by simp [bundle, vac]
  rw [show (default : Fin u.stations → Level d 0) = fun _ => vac d from Subsingleton.elim _ _, hempty]

private theorem bundle_complete (a : u.Local) (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    bundle (fun i => z i ^ P) (fun i => (u.complete a h he i).val) (List.finRange _) =
      bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _) ++
        ends P h (List.ofFn fun i => (u.seam i, z (u.edge i))) := by
  unfold bundle ends modes
  rw [show List.finRange (u.stations + u.ports) =
    (List.finRange u.stations).map u.old ++ (List.finRange u.ports).map u.edge by
    rw [← List.ofFn_id, List.ofFn_add]
    simp [List.ofFn_eq_map, old]; exact fun _ => rfl]
  simp only [List.ofFn_eq_map, List.flatMap_append, List.flatMap_map,
    complete, old, edge, Fin.addCases_left, Fin.addCases_right]

private theorem reverse_sums {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → B) : (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  simp_rw [sum_comm (s := univ (α := J)) (t := univ (α := K))]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem eval_cell (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    (u.cell p s z y w).eval P (x, v) h =
      ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) * p.scalar s v *
        term y s (p.table s v) (marked (fun i => z i ^ P) (fun i => y i ^ P) (u.complete a h he)) := by
  simp only [Cell.eval, cell, batch, collector]
  rw [Fintype.sum_unique, Fintype.sum_unique]
  change p.scalar s v * batch P (x, v) _ (fun l m => forms (l ++ _) m) = _
  rw [batch_append, batch_ofFn]
  simp_rw [batch_original]
  unfold term marked
  simp only [bundle_complete, mul_sum, forms, List.append_nil, List.append_assoc]
  rw [reverse_sums]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro m _
  simp only [aux, modes, bundle]
  ring

/-- Summing the public shapes and internal selectors recovers the
template for every compatible seam assignment. -/
theorem eval_install [Field F] [Algebra F B] (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j))
    (hp : ∀ a : Marks u.width (d * b),
      p.eval y (marked (fun i => z i ^ P) (fun i => y i ^ P) a) =
        demand u.width (algebraMap F B ∘ u.rule) a) :
    (∑ s, ∑ v, (u.cell p s z y w).eval P (x, v) h) = u.eval x h := by
  rw [eval_demand u x h he]
  simp_rw [← hp, Program.eval, mul_sum, eval_cell u _ _ _ _ _ _ _ _ _ he, mul_assoc]
  simp_rw [sum_comm (s := univ (α := Fin p.labels)) (t := univ (α := u.Local))]
  rw [sum_comm]

end Unification.OmegaNetworks.Sphere.Template
end

/-!
# Uniform planting in a cell

Choose regular marks in a fixed finite field. Both the scalar selector
and the local coupling tables then work in every extension, including
one chosen later for the motion procedure.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Template

open Filter
open Routing.Private
open scoped Classical

variable {F K B T E X : Type} [Field F] [Field B] [Algebra F B] {m n b d P : ℕ}

/-- Three disjoint sets of positions on the private sphere. -/
abbrev MarksAt (B : Type) (n m : ℕ) := Fin m ⊕ Option (Fin n) ↪ B

def oldPos (q : MarksAt B n m) : Fin m ↪ B := ⟨fun i => q (.inl i), q.injective.comp Sum.inl_injective⟩

def auxPos (q : MarksAt B n m) : Fin n ↪ B :=
  ⟨fun i => q (.inr (some i)), q.injective.comp (Sum.inr_injective.comp (Option.some_injective _))⟩

structure Patch (u : Template F B T E X (d * b)) (P n : ℕ) (ε : ℝ) where
  pos : MarksAt B n (u.stations + u.ports)
  program : Program B n b d
  small : (program.labels : ℝ) ≤ Real.exp (ε * d * b)
  sound : ∀ a : Marks u.width (d * b),
    program.eval (auxPos pos) (marked (fun i => oldPos pos i ^ P) (fun i => auxPos pos i ^ P) a) =
      demand u.width (algebraMap F B ∘ u.rule) a

def Patch.cell {u : Template F B T E X (d * b)} {ε : ℝ} (p : u.Patch P n ε) (s : Shape n b d) :=
  u.cell p.program s (oldPos p.pos) (auxPos p.pos) (p.pos (.inr none))

theorem Patch.eval {u : Template F B T E X (d * b)} {ε : ℝ} (p : u.Patch P n ε)
    (x : X) (h : E → Wedge (d * b)) (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    (∑ s, ∑ v, (p.cell s).eval P (x, v) h) = u.eval x h :=
  u.eval_install _ _ _ _ _ _ _ he p.sound

/-- Block thresholds are fixed before choosing the working extension,
the characteristic power, or the template. -/
theorem patches [Fintype F] [Field K] [Infinite K] [Algebra F K] [NeZero n]
    (sync : Prices.SharedPrice K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      ∀ (P : ℕ), Function.Injective (fun x : F => x ^ P) →
      ∀ (B T E X : Type) (_ : Field B) (_ : Algebra F B) (u : Template F B T E X (d * b)),
        (∑ i, 4 * u.width i) ≤ n → u.stations + u.ports + n + 1 ≤ Fintype.card F →
        Nonempty (u.Patch P n ε) := by
  filter_upwards [install (n := n) (F := F) sync hε] with b hb
  filter_upwards [hb] with d hd
  intro P hP B T E X _ _ u hw hcard
  let q : MarksAt F n (u.stations + u.ports) := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using hcard))
  let f : F ↪ F := ⟨fun x => x ^ P, hP⟩
  let z := (oldPos q).trans f
  let y := (auxPos q).trans f
  have distinct (i j) : y j ≠ z i := by
    intro h
    have he := q.injective (f.injective h)
    contradiction
  obtain ⟨p, hp, he⟩ := hd _ z y (auxPos q) distinct u.width hw u.rule
  let g : F ↪ B := ⟨algebraMap F B, (algebraMap F B).injective⟩
  refine ⟨⟨q.trans g, p.lift B, hp, fun a => ?_⟩⟩
  have h := congrArg (algebraMap F B) (he a)
  rw [lift_eval, lift_demand] at h
  have hz : algebraMap F B ∘ z = fun i => oldPos (q.trans g) i ^ P :=
    funext fun _ => map_pow _ _ _
  have hy : algebraMap F B ∘ y = fun i => auxPos (q.trans g) i ^ P :=
    funext fun _ => map_pow _ _ _
  rw [hz, hy] at h
  exact h

end Unification.OmegaNetworks.Sphere.Template
end

/-! # Contracting a family of implanted cells along their common seams -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Template

open Finset Routing.Private
open scoped Classical

variable {F B T E X V L : Type} [Field F] [Field B] [Algebra F B]
  {n b d P : ℕ} {ε : ℝ} {u : V → Template F B T E X (d * b)}

abbrev Kits (u : V → Template F B T E X (d * b)) (P n : ℕ) (ε : ℝ) :=
  ∀ i, (u i).Patch P n ε

abbrev Keys (p : Kits u P n ε) := ∀ i, Fin (p i).program.labels

/-- Each auxiliary table sees the private selector of its own cell. -/
def cells (p : Kits u P n ε) (tag : V → Name T n → L) (s : V → Shape n b d) (i : V) :
    Surface.Cell B (d * b) d L E (X × Keys p) :=
  ((p i).cell (s i)).pull (fun x => (x.1, x.2 i)) (tag i)

variable [Fintype V] [Fintype E]

theorem eval_cells (p : Kits u P n ε) (tag : V → Name T n → L) (D : E → ℕ)
    (he : ∀ i j, D ((u i).seam j) = (u i).level ((u i).edge j)) (x : X) :
    (∑ s, ∑ v, Surface.eval P (cells p tag s) D (x, v)) =
      ∑ h : ∀ e, Level (d * b) (D e), ∏ i, (u i).eval x (fun e => (h e).val) := by
  unfold Surface.eval
  simp_rw [sum_comm (s := univ (α := Keys p)) (t := univ (α := ∀ e, Level (d * b) (D e)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  have each (i : V) := (p i).eval x (fun e => (h e).val)
    (fun j => (h ((u i).seam j)).property.trans (he i j))
  simp only [cells, Surface.Cell.eval_pull, ← each]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [Fintype.prod_sum]

end Unification.OmegaNetworks.Sphere.Template
end

/-! # The planted marks and their distinct positions -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Template
open Routing.Private Surface

variable {F B T E X C L : Type} [Field F] [Field B] [Algebra F B]
  {n d b m : ℕ} {ε : ℝ} {u : C → Template F B T E X (d * b)}
  (p : Kits u m n ε) (tag : C → Name T n → L) (s : C → Shape n b d) (c : C)

private def place (v : Atom (T := T) (X := X) (p c).program) :
    Station B (d * b) d L (X × Keys p) :=
  v.pull (fun x => (x.1, x.2 c)) (tag c)

def originalAt (i : Fin (u c).stations) :=
  place p tag c ((u c).original (p c).program (oldPos (p c).pos) i)

def auxAt (i : Fin n) :=
  place p tag c (aux (p c).program (s c) (auxPos (p c).pos) i)

def collectorAt :=
  place p tag c (collector (p c).program (s c) ((p c).pos (.inr none)))

theorem cells_stations :
    (cells p tag s c).stations = collectorAt p tag s c ::
      (List.ofFn (auxAt p tag s c) ++ List.ofFn (originalAt p tag c)) := by
  simp only [cells, Cell.pull, Patch.cell, cell, List.map_cons, List.map_append, List.map_ofFn]
  rfl

theorem cells_ports : (cells p tag s c).ports =
    List.ofFn (fun j => ((u c).seam j, oldPos (p c).pos ((u c).edge j))) := rfl

private theorem marks_nodup {B : Type} {k n : ℕ} (q : MarksAt B n k) :
    (q (.inr none) :: (List.ofFn (auxPos q) ++ List.ofFn (oldPos q))).Nodup := by
  simp only [List.nodup_cons, List.mem_append, List.mem_ofFn, List.nodup_append,
    List.nodup_ofFn]
  refine ⟨?_, (auxPos q).injective, (oldPos q).injective, ?_⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩) <;> cases q.injective h
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    cases q.injective h

theorem cells_positions :
    ((cells p tag s c).stations.map Station.pos ++ (cells p tag s c).ports.map Prod.snd).Nodup := by
  rw [cells_stations, cells_ports]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.cons_append, List.append_assoc]
  have h := marks_nodup (p c).pos
  rw [List.ofFn_add (f := ⇑(oldPos (p c).pos))] at h
  exact h

end Unification.OmegaNetworks.Sphere.Template
end

/-!
# Consecutive packets of parallel wires

Within each ordered pair of endpoints, enumerate the wires by source
offset. Consecutive offsets in this fiber are consecutive species unless
the first wire is at a packet boundary.
-/

noncomputable section
namespace Unification.OmegaNetworks.Packing

open scoped Classical

private theorem ordered_index {A : Type} [Fintype A] (t : A → ℕ) (ht : Function.Injective t)
    (n r : ℕ) (hcard : Fintype.card A = n * r) :
    ∃ f : A ≃ Fin n × Fin r,
      (∀ i, (finProdFinEquiv (f i)).val = (Finset.univ.filter (fun j => t j < t i)).card) ∧
      ∀ i j, t i + 1 = t j → (f i).2.val + 1 < r →
      (f i).1 = (f j).1 ∧ (f i).2.val + 1 = (f j).2.val := by
  let : LinearOrder A := LinearOrder.lift' t ht
  let g := (Fintype.orderIsoFinOfCardEq A hcard).symm
  let f := g.toEquiv.trans finProdFinEquiv.symm
  have index (a : A) : finProdFinEquiv (f a) = g a := finProdFinEquiv.apply_symm_apply _
  refine ⟨f, fun i => ?_, fun i j hij hi => ?_⟩
  · have eq : (Finset.univ.filter (fun j => t j < t i)).image g = Finset.Iio (g i) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · rintro ⟨x, h, rfl⟩
        exact g.lt_iff_lt.mpr h
      · exact fun h => ⟨g.symm j, g.symm_apply_lt.mpr h, g.apply_symm_apply _⟩
    rw [index, ← Fin.card_Iio, ← eq, Finset.card_image_of_injective _ g.injective]
  have hlt : g i < g j := g.strictMono (show t i < t j by omega)
  have hstep : (g i).val + 1 = (g j).val := by
    by_contra hn
    let k : Fin (n * r) := ⟨(g i).val + 1, by omega⟩
    have h₁ : t i < t (g.symm k) := g.lt_symm_apply.mpr (show (g i).val < k.val by simp [k])
    have h₂ : t (g.symm k) < t j := g.symm_apply_lt.mpr (show k.val < (g j).val by dsimp [k]; omega)
    omega
  have he : ((f i).1, ⟨(f i).2.val + 1, hi⟩) = f j := by
    apply finProdFinEquiv.injective
    apply Fin.ext
    rw [index, finProdFinEquiv_apply_val, ← hstep, ← index, finProdFinEquiv_apply_val]
    exact Nat.add_right_comm _ _ _
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun p => p.2.val) he
  exact ⟨h₁, h₂⟩

variable {F : Type} {a b : Wire} {G : Diagram F a b} {r : ℕ}

def Packets.Ordered (p : Packets G r) : Prop :=
  ∀ {e f}, G.source e = G.source f → G.target e = G.target f →
    G.srcOffset e + 1 = G.srcOffset f → (p.bits e).2.val + 1 < r →
      (p.bits e).1 = (p.bits f).1 ∧ (p.bits e).2.val + 1 = (p.bits f).2.val

/-- Position in the ordered bundle, ignoring wires to other destinations. -/
def ordinal (G : Diagram F a b) (i : G.E) :=
  (Finset.univ.filter fun j => (G.source j, G.target j) = (G.source i, G.target i) ∧
    G.srcOffset j < G.srcOffset i).card

def Packets.Numbered (p : Packets G r) : Prop :=
  (∀ i, (p.bits i).2.val = ordinal G i % r) ∧
  ∀ i j, G.source i = G.source j → G.target i = G.target j →
    ((p.bits i).1 = (p.bits j).1 ↔ ordinal G i / r = ordinal G j / r)

theorem ordered_packets (G : Diagram F a b) (r : ℕ)
    (hw : ∀ v w, r ∣ Fintype.card {e // G.source e = v ∧ G.target e = w}) :
    ∃ p : Packets G r, p.Ordered ∧ p.Numbered := by
  let edge e := (G.source e, G.target e)
  let fiber q := {e // edge e = q}
  have div (q : G.V × G.V) : r ∣ Fintype.card (fiber q) := by
    obtain ⟨v, w⟩ := q
    simpa [fiber, edge, Fintype.card_subtype] using hw v w
  choose n hn using div
  let off q (e : fiber q) := G.srcOffset e.val
  have inj q : Function.Injective (off q) := fun i j he =>
    Subtype.ext (G.srcOffset_inj (congrArg Prod.fst (i.property.trans j.property.symm)) he)
  choose idx hrank hidx using fun q => ordered_index (off q) (inj q) (n q) r (by rw [hn, mul_comm])
  let E := Σ q, Fin (n q)
  let flat : (Σ q, Fin (n q) × Fin r) ≃ E × Fin r :=
    { toFun := fun p => (⟨p.1, p.2.1⟩, p.2.2)
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  let p : Packets G r :=
    { E := E
      src := fun i => i.1.1
      dst := fun i => i.1.2
      bits := (Equiv.sigmaFiberEquiv edge).symm.trans ((Equiv.sigmaCongrRight idx).trans flat)
      left _ := rfl
      right _ := rfl }
  have read (q) (e) (he : edge e = q) :
      p.bits e = (⟨q, (idx q ⟨e, he⟩).1⟩, (idx q ⟨e, he⟩).2) := by subst q; rfl
  have rank (q) (e : G.E) (he : edge e = q) :
      (finProdFinEquiv (idx q ⟨e, he⟩)).val = ordinal G e := by
    rw [hrank]
    unfold ordinal
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.trans he.symm, (Finset.mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      obtain ⟨_, h, ho⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, h.trans he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩
  have val (q) (e : G.E) (he : edge e = q) :
      (idx q ⟨e, he⟩).1.val = ordinal G e / r ∧ (idx q ⟨e, he⟩).2.val = ordinal G e % r := by
    rw [← rank q e he]
    have h := finProdFinEquiv.symm_apply_apply (idx q ⟨e, he⟩)
    rw [finProdFinEquiv_symm_apply] at h
    exact ⟨congrArg (fun x => x.1.val) h.symm, congrArg (fun x => x.2.val) h.symm⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro e f hs ht ho hm
    have eq : edge f = edge e := Prod.ext hs.symm ht.symm
    rw [read _ e rfl] at hm ⊢
    rw [read _ f eq]
    obtain ⟨he, hi⟩ := hidx (edge e) ⟨e, rfl⟩ ⟨f, eq⟩ ho hm
    exact ⟨congrArg (Sigma.mk (edge e)) he, hi⟩
  · intro e
    rw [read _ e rfl]
    exact (val _ e rfl).2
  · intro e f hs ht
    have eq : edge f = edge e := Prod.ext hs.symm ht.symm
    rw [read _ e rfl, read _ f eq, ← (val _ e rfl).1, ← (val _ f eq).1]
    exact ⟨congrArg (fun x : E => x.2.val), fun h => congrArg (Sigma.mk _) (Fin.ext h)⟩

end Unification.OmegaNetworks.Packing
end

section
/-! # Polynomial cardinality estimates for local data -/

namespace Unification.OmegaNetworks.Rounds.SphereScale
def Poly (f : ℕ → ℕ) := ∃ k : ℕ, ∀ d, f d ≤ (d + 2) ^ k

theorem Poly.const (a : ℕ) : Poly (fun _ => a) :=
  ⟨a, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) a)⟩

theorem Poly.var : Poly (fun d => d) := ⟨1, by simp⟩

theorem Poly.add {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) : Poly (fun d => f d + g d) := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  refine ⟨max i j + 1, fun d => ?_⟩
  have hf := (hi d).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
  have hg := (hj d).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add hf hg).trans (by rw [← Nat.mul_two]; gcongr; omega)

theorem Poly.mul {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) : Poly (fun d => f d * g d) := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  exact ⟨i + j, fun d => by rw [pow_add]; exact Nat.mul_le_mul (hi d) (hj d)⟩

theorem Poly.pow {f : ℕ → ℕ} (a : Poly f) (n : ℕ) : Poly (fun d => f d ^ n) := by
  obtain ⟨i, hi⟩ := a
  exact ⟨i * n, fun d => by rw [pow_mul]; exact Nat.pow_le_pow_left (hi d) _⟩

end Unification.OmegaNetworks.Rounds.SphereScale
end

/-! # A designated active insertion and its stationary marks -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ}

def width (P g H N K : ℕ) := window P g H N * (N + 1) * K ^ 2

structure Move (s : Stage F r t T V E X) where
  atCell : V
  rest : s.Ct
  mover : s.St
  clock : ℕ
  cell : s.scene.cell atCell = rest.insert mover
  role : mover.label.role = .active clock
  ready : s.Ready atCell rest.stations

namespace Move

variable {s : Stage F r t T V E X} (u : Move s)

theorem distinct (hv : s.Valid U) : u.rest.positions.Nodup ∧ u.mover.pos ∉ u.rest.sites := by
  have h := hv.distinct u.atCell
  rw [u.cell, Cell.positions_insert, List.nodup_cons] at h
  exact ⟨h.2, fun e => h.1 (List.mem_toFinset.mp e)⟩

theorem collector (hv : s.Valid U) : ∃ a ∈ u.rest.stations, a.label.role = .collector := by
  obtain ⟨a, ha, h⟩ := hv.collector u.atCell
  rw [u.cell] at ha
  rcases List.mem_cons.mp ha with rfl|ha
  · simp [u.role] at h
  · exact ⟨a, ha, h⟩

theorem room (hr : s.Room M N) :
    u.rest.sites.card ≤ M ∧ u.mover.a + u.mover.b + u.rest.bigA s.scene.level + sumB u.rest.stations ≤ N := by
  obtain ⟨h, k⟩ := hr u.atCell
  rw [u.cell, Cell.positions_insert, List.length_cons] at h
  refine ⟨u.rest.sizes (by omega), ?_⟩
  rw [u.cell] at k
  simp only [Cell.bigA, Cell.insert, sumA, sumB, List.map_cons, List.sum_cons] at k ⊢
  omega

def threshold (P H : ℕ) := energyOf P u.mover + 2 * P * H

theorem threshold_le (hr : s.Room M N) : u.threshold P H ≤ P * N + N + 2 * P * H := by
  have h := (u.room hr).2
  have e := Nat.mul_le_mul_left P (by omega : u.mover.a ≤ N)
  unfold threshold energyOf
  omega

variable [Field F]

def order (P : ℕ) := poleOrder P ((s.scene.cell u.atCell).orderA s.scene.level)
  (s.scene.cell u.atCell).orderB u.rest.inserts

omit [Field F] in
theorem order_le (hr : s.Room M N) (z : F) : u.order P z ≤ P * N + N := by
  obtain ⟨h₁, h₂⟩ := (s.scene.cell u.atCell).order_bounds s.scene.level (hr u.atCell).2
  have h := Nat.mul_le_mul_left P h₁
  unfold order poleOrder
  split_ifs <;> omega

def test (P : ℕ) (z : F) (j : ℤ) : Test F r t := coefficient P (powered P u.rest.sites) u.rest.inserts z j

end Move
end Unification.OmegaNetworks.Sphere.Surface
end

/-! # Selecting the destination of an insertion collision -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface

open Finset Function Motion Stage
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ} {s : Stage F r t T V E X}

theorem Stage.Room.perm (h : s.Room M N) (v : V) (ls : List s.St) (hl : (s.scene.cell v).stations.Perm ls) :
    (s.put v ⟨(s.scene.cell v).ports, ls⟩).Room M N := by
  intro w
  by_cases hv : w = v
  · subst w
    have hA := (hl.map Station.a).sum_eq
    have hB := (hl.map Station.b).sum_eq
    have hn := hl.length_eq
    simpa only [put, Scene.put, update_self, Cell.positions, List.length_append, List.length_map,
      Cell.bigA, sumA, sumB, hA, hB, hn] using h v
  · simpa only [put, Scene.put, update_of_ne hv] using h w

variable [Field F] [Fintype V] [Fintype E]

theorem Move.absorb (u : Move s) (p l : ℕ) [ExpChar F p]
    (hv : s.Valid U) (hr : s.Room M N) (a : s.St) (ha : a ∈ u.rest.stations) (j : ℤ)
    (hj : j ≤ if a.label.role = .collector then (g * u.threshold (p ^ l) H : ℕ) else 0) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (width (p ^ l) g H N (M * (2 * N) + 1))
      (s.observe (p ^ l) u.atCell (u.test (p ^ l) a.pos j)) := by
  let P := p ^ l
  obtain ⟨ls, rs, hc⟩ := List.append_of_mem ha
  let c : s.Ct := ⟨u.rest.ports, ls ++ rs⟩
  let n := s.reord u.atCell (u.mover :: ls) [a] rs
  have hk : (s.scene.cell u.atCell).stations = (u.mover :: ls) ++ [a] ++ rs := by
    simp [u.cell, Cell.insert, hc]
  have perm : (s.scene.cell u.atCell).stations.Perm ([a] ++ (u.mover :: ls) ++ rs) := by
    rw [hk]
    exact List.perm_append_comm.append_right rs
  have hv' : n.Valid U := hv.perm _ _ perm
  have hr' : n.Room M N := hr.perm _ _ perm
  have e : n.scene.cell u.atCell = (c.insert u.mover).insert a := by
    simp [n, reord, put, Scene.put, u.cell, c, Cell.insert]
  have ready : n.Ready u.atCell (a :: c.stations) := by
    constructor
    · intro b hb
      apply u.ready.1
      rw [hc]
      exact List.perm_middle.mem_iff.mpr hb
    · intro w hw b hb
      apply u.ready.2 w hw
      simp only [n, reord, put, Scene.put, update_of_ne hw] at hb
      exact hb
  have he : u.rest.positions.Perm (a.pos :: c.positions) := by
    simp only [Cell.positions, hc, c, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append]
    exact List.perm_middle
  have h₁ : a.pos ∉ c.sites := fun h =>
    (List.nodup_cons.mp (he.nodup_iff.mp (u.distinct hv).1)).1 (List.mem_toFinset.mp h)
  have h₂ : c.sites ⊆ u.rest.sites := fun i hi =>
    List.mem_toFinset.mpr (he.mem_iff.mpr (.tail _ (List.mem_toFinset.mp hi)))
  have h₃ : c.inserts ⊆ u.rest.inserts.erase a.pos := by
    intro z hz
    refine mem_erase.mpr ⟨fun h => h₁ (h ▸ c.inserts_sub hz), ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    apply u.rest.mem_inserts
    rw [hc]
    exact List.perm_middle.mem_iff.mpr (.tail _ hi)
  let A := powered P u.rest.sites
  let B := u.rest.inserts
  have aB : a.pos ∈ B := u.rest.mem_inserts ha
  have old := merge_terms p l rfl hv' u.atCell c a u.mover u.clock e u.role ready A B
    (mem_image_of_mem _ (u.rest.inserts_sub aB)) aB
    ((powered_iff p l _ _).not.mpr (u.distinct hv).2)
    (fun h => (u.distinct hv).2 (u.rest.inserts_sub h))
    (c.fixed_erase p l a.pos h₁ _ _ h₂ h₃) j hj
  refine rotate_terms u.atCell _ (coefficient_signed _ _ _ _ _) _ _ _ hk (old.mono ?_)
  have bound : j ≤ (g * (P * N + N + 2 * P * H) : ℕ) := by
    have ht := Nat.mul_le_mul_left g (u.threshold_le (P := P) (H := H) hr)
    unfold P at *
    split_ifs at hj <;> omega
  obtain ⟨hA, hB⟩ := (n.scene.cell u.atCell).order_bounds n.scene.level (hr' u.atCell).2
  refine (card_filter_le _ _).trans ((pairs_card hA hB bound).trans ?_)
  unfold width
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))

end Unification.OmegaNetworks.Sphere.Surface
end

/-! # Availability and size of a seam crossing -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface

open Finset Motion Stage
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype E] [Fintype V]
  {r t P g H U M N : ℕ} {s : Stage F r t T V E X}

omit [Field F] [Fintype F] in
theorem hop_card (d e m : ℕ) (j : ℤ) (A B : Finset F) (K : ℕ)
    (ha : A.card ≤ K) (hb : B.card ≤ K) (hd : d ≤ N) (hm : m ≤ N) (hj : j ≤ 0) :
    Fintype.card (Hop P d e m j A B) ≤ width P g H N K := by
  have h : (crossings P d e m j).card ≤ window P g H N :=
    (card_filter_le _ _).trans (pairs_card hd (Nat.zero_le _) (hj.trans (Int.natCast_nonneg _)))
  simp only [Hop, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  calc
    _ ≤ window P g H N * (K * ((N + 1) * K)) :=
      Nat.mul_le_mul h (Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.succ_le_succ hm) hb))
    _ = _ := by unfold width; ring

theorem Move.exit (u : Move s) (p l : ℕ) [ExpChar F p] {src dst : E → V}
    (hl : s.Layout src dst g) (hv : s.Valid U) (hr : s.Room M N) (hc : u.clock < U)
    (hs : M * (2 * N + 1) < Fintype.card F) (i : E) (z : F) (hi : (i, z) ∈ u.rest.ports)
    (j : ℤ) (hj : u.threshold (p ^ l) H ≤ -j) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (width (p ^ l) g H N (M * (2 * N) + 1))
      (s.observe (p ^ l) u.atCell (u.test (p ^ l) z j)) := by
  let P := p ^ l
  have hi' : (i, z) ∈ s.ports u.atCell := by unfold ports; rw [u.cell]; exact hi
  obtain ⟨w, y, R, ne, hw, other⟩ := hl.partner hi'
  obtain ⟨L, hL⟩ := Socket.exists_of_mem hi
  let A := u.rest.sites
  let B := u.rest.inserts
  let C := (s.scene.cell w).sites
  have vz : z ∈ u.rest.seams := u.rest.mem_seams hi
  have vy : y ∈ C := by unfold C; rw [hw, Socket.sites]; exact mem_insert_self _ _
  have hz : z ∉ B := disjoint_right.mp (u.rest.disjoint (u.distinct hv).1) vz
  have hA : A.card ≤ M := (u.room hr).1
  have hB : B.card ≤ M := (card_le_card u.rest.inserts_sub).trans hA
  have hC : C.card ≤ M := (s.scene.cell w).sizes (hr w).1
  obtain ⟨U', hu', hcu⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (fresh_size hA hs))
  obtain ⟨W', hw', hcw⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (fresh_size hC hs))
  let V' := powered P W'
  have hcv : V'.card = M * (2 * N) + 1 := (card_image_of_injective _ (power_injective p l)).trans hcw
  have hAf : M * (2 * N) < U'.card := by omega
  have hCf : M * (2 * N) < V'.card := by omega
  have bound₁ : u.mover.a + u.mover.b + (s.scene.level i + L.base.bigA s.scene.level) +
      sumB L.stations ≤ N := by
    have h := (u.room hr).2
    rw [← hL, Socket.bigA] at h
    exact h
  have bound₂ : s.scene.level i + R.base.bigA s.scene.level ≤ N := by
    have h := (hr w).2
    rw [hw, Socket.bigA] at h
    omega
  choose f hf hf' using fun j : V' => mem_image.mp j.property
  let a : Passage P u.mover :=
    { z := z, y := y, A := powered P A, B := B, C := powered P C, U := U', V := V'
      root := f, hroot := hf'
      hz := mem_image_of_mem _ (u.rest.seams_sub vz)
      hy := mem_image_of_mem _ vy
      hb := hz
      hu := (powered_iff p l A _).not.mpr (u.distinct hv).2
      hu' := fun h => (u.distinct hv).2 (u.rest.inserts_sub h)
      hU := disjoint_left.mpr fun k hk e => (mem_sdiff.mp (hu' hk)).2 (u.rest.inserts_sub e)
      hV := disjoint_left.mpr (by
        intro k hk e
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
        exact (mem_sdiff.mp (hw' hy)).2 ((powered_iff p l C y).mp e))
      e := s.scene.level i, a := L.base.bigA s.scene.level, b := sumB L.stations
      c := R.base.bigA s.scene.level
      sizeU := (Nat.mul_le_mul hB (by omega)).trans_lt hAf
      sizeV := (Nat.mul_le_mul (card_image_le.trans hC) (by omega)).trans_lt hCf
      H := H, j := j, low := hj }
  have fits : a.Fits L.base R.base s.scene.level := by
    refine ⟨?_, ⟨R.base.inserts, ?_⟩, rfl, rfl, rfl⟩
    · have e : A = insert z L.base.sites := by unfold A; rw [← hL, Socket.sites]
      have hz := L.avoids i z (hL.symm ▸ (u.distinct hv).1)
      exact L.base.fixed_erase p l z hz A B (by rw [e]; exact subset_insert _ _)
        (by unfold B; rw [← hL]; rfl)
    · have e : C = insert y R.base.sites := by unfold C; rw [hw, Socket.sites]
      have hy := R.avoids i y (hw ▸ hv.distinct w)
      exact R.base.fixed_erase p l y hy C R.base.inserts (by rw [e]; exact subset_insert _ _) Subset.rfl
  have vhere : s.scene.cell u.atCell = (L.plug i z).insert u.mover := by rw [hL, u.cell]
  have vl : Unused i L.base.ports := L.unused i z (by
    have h := hl.unique u.atCell; rw [ports, vhere] at h; exact h)
  have vr : Unused i R.base.ports := R.unused i y (by
    have h := hl.unique w; rw [ports, hw] at h; exact h)
  have ready : s.Ready u.atCell L.stations := by
    have h := u.ready; rw [← hL] at h; exact h
  have old := cross_terms (g := g) p l rfl hv u.atCell w i L R u.mover a u.clock
    vhere hw ne rfl rfl u.role hc ready fits vl vr other
    (fun k hk => (mem_sdiff.mp (hu' k.2)).2 (List.mem_toFinset.mpr (hL ▸ hk)))
    (fun k hk => (mem_sdiff.mp (hw' (hf k))).2 (List.mem_toFinset.mpr (hw.symm ▸ hk)))
  apply old.mono
  exact hop_card ((s.scene.level i + u.mover.a + L.base.bigA s.scene.level) / 2)
    (s.scene.level i) u.mover.a j U' V' _ hcu.le hcv.le (by omega) (by omega) (by omega)

end Unification.OmegaNetworks.Sphere.Surface
end

/-! # One productive step at any active insertion -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface

open Finset Motion Stage
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype E] [Fintype V]
  {r t g H U M N : ℕ} {s : Stage F r t T V E X} {src dst : E → V}

/-- The number of branches in one step is bounded independently of the
actual field cardinality. -/
def branches (P g H M N : ℕ) := breadth P g H M N (M * (2 * N) + 1)

theorem branches_pos (P g H M N : ℕ) : 0 < branches P g H M N := by
  unfold branches breadth window
  positivity

theorem Move.run (u : Move s) (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : s.Room M N) (hs : M * (2 * N + 1) < Fintype.card F) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (branches (p ^ l) g H M N) (s.value (p ^ l)) := by
  let P := p ^ l
  let K := M * (2 * N) + 1
  by_cases old : u.clock = U
  · exact (freeze_terms hv u.atCell u.rest u.mover u.cell (u.role.trans (by rw [old])) u.ready).mono
      (branches_pos _ _ _ _ _)
  have ht : u.clock < U := by
    have he := hv.bound u.atCell u.mover (by rw [u.cell]; exact List.mem_cons_self)
    rw [u.role] at he
    exact lt_of_le_of_ne he old
  obtain ⟨c, hc, hc'⟩ := u.collector hv
  let Z := u.rest.sites
  let B := u.rest.inserts
  let D := u.rest.seams
  have cz : c.pos ∈ Z := u.rest.inserts_sub (u.rest.mem_inserts hc)
  have cd : c.pos ∉ D := disjoint_left.mp (u.rest.disjoint (u.distinct hv).1) (u.rest.mem_inserts hc)
  have hd : D.card ≤ g := by
    have e := hl.degree u.atCell
    rw [ports, u.cell] at e
    exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans e)
  let L := u.threshold P H
  obtain ⟨w, hw⟩ := s.scene.reconstruct p l u.atCell Z B D u.rest.inserts_sub u.rest.seams_sub
    c.pos cz cd g L hd u.mover.pos (u.distinct hv).2 (by
      rw [u.cell]; intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact .inl rfl
      · exact .inr (u.rest.mem_inserts ha)) (by
      rw [u.cell]; exact fun _ h => u.rest.seams_sub (u.rest.mem_seams h))
  let I := Σ y : Z, Fin (orders D c.pos (u.order P) g L y.val)
  let order (i : I) : ℤ := (i.2.val : ℤ) - u.order P i.1.val
  let term (i : I) := s.observe P u.atCell (u.test P i.1.val (order i))
  have eqn : s.value P = fun x => ∑ i : I, w i * term i x := by
    funext x
    unfold value
    rw [funext hw, trace_sum]
    exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _
  have inter (i : I) : Terms P (s.Gain P g H U) (width P g H N K) (term i) := by
    let z := i.1.val
    have hi : i.2.val < orders D c.pos (u.order P) g L z := i.2.isLt
    change Terms _ _ _ (s.observe P u.atCell (u.test P z (order i)))
    by_cases seam : z ∈ D
    · have he : (L : ℤ) ≤ -(order i) := by
        conv at hi => rhs; rw [orders, ite_eq_left seam]
        dsimp only [order, z] at *
        omega
      obtain ⟨⟨j, y⟩, hj, hy⟩ := List.mem_map.mp (List.mem_toFinset.mp seam)
      exact u.exit p l hl hv hr ht hs j z (hy ▸ hj) _ he
    conv at hi => rhs; rw [orders, ite_eq_right seam]
    by_cases dest : z = c.pos
    · rw [ite_eq_left dest] at hi
      have he : order i ≤ (g * L : ℕ) := by dsimp only [order, z] at *; omega
      rw [dest]
      exact u.absorb p l hv hr c hc _ (by rw [ite_eq_left hc']; exact he)
    rw [ite_eq_right dest] at hi
    have he : order i ≤ 0 := by dsimp only [order, z] at *; omega
    have hz : z ∈ B := by
      have hz : z ∈ u.rest.sites := i.1.property
      rw [Cell.sites_eq] at hz
      exact (mem_union.mp hz).resolve_right seam
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [← heq]
    exact u.absorb p l hv hr a ha _ (by split_ifs <;> omega)
  have bound : Fintype.card I ≤ M * window P g H N :=
    orders_card (u.order_le hr) (u.threshold_le hr) (u.room hr).1
  rw [eqn]
  refine (Terms.combine w term inter).mono ?_
  calc
    _ ≤ (M + 1) * window P g H N * width P g H N K :=
      Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ M)))
    _ = _ := by unfold branches breadth width K P; ring

end Unification.OmegaNetworks.Sphere.Surface
end

/-!
# Elimination of all active insertions

Each productive step lowers an integer potential. The bound counts
only outer choices. All seam states and ordinary residue indices
remain inside the terms.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype V] [Fintype E]
  {r t g H U M N : ℕ} {src dst : E → V} (s : Stage F r t T V E X)

private theorem one_step (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : s.Room M N) (hs : M * (2 * N + 1) < Fintype.card F)
    (active : ¬s.Stopped) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (branches (p ^ l) g H M N) (s.value (p ^ l)) := by
  obtain ⟨v, a, b, u, n, hc, ha, _, hk⟩ := hv.choose active
  let y := s.reord v a [u] b
  have perm : (s.scene.cell v).stations.Perm ([u] ++ a ++ b) := by
    rw [hc]
    exact List.perm_middle
  have step : s.Step (p ^ l) g H U y := .perm s v _ perm
  have valid : y.Valid U := hv.perm v _ perm
  have room : y.Room M N := hr.perm v _ perm
  let c : y.Ct := ⟨(s.scene.cell v).ports, a ++ b⟩
  have he : y.scene.cell v = c.insert u := by simp [y, reord, put, Scene.put, Cell.insert, c]
  have ready : y.Ready v c.stations := by
    refine ⟨hk.1, fun w hw t ht => hk.2 w hw t ?_⟩
    simp only [y, reord, put, Scene.put, Function.update_of_ne hw] at ht
    exact ht
  let m : Move y := ⟨v, c, u, n, he, ha, ready⟩
  have go := m.run (H := H) p l (step.layout hl) valid room hs
  rw [← observe_forms y v] at go
  rw [← observe_forms s v]
  exact rotate_terms v forms forms_signed a [u] b (by simpa using hc) go

/-- Eliminate every mover, uniformly over ordinary inputs. The local
room requirement follows from the initial bounds in `Reach.room`. -/
theorem complete (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g) (hv : s.Valid U)
    (room : ∀ y, s.Reach (p ^ l) g H U y → y.Room M N) (hF : M * (2 * N + 1) < Fintype.card F) :
    Terms (p ^ l) (fun y => s.Reach (p ^ l) g H U y ∧ y.Valid U ∧ y.Stopped)
      (branches (p ^ l) g H M N ^ s.potential U) (s.value (p ^ l)) := by
  let P := p ^ l
  let good (y) := s.Reach P g H U y ∧ y.Valid U ∧ y.Stopped
  let k := branches P g H M N
  have hk : 0 < k := branches_pos _ _ _ _ _
  have layout (y) (h : s.Reach P g H U y) : y.Layout src dst g := by
    induction h with
    | refl => exact hl
    | tail _ h ih => exact h.layout ih
  have go (n : ℕ) (y : Stage F r t T V E X) (hy : s.Reach P g H U y) (valid : y.Valid U)
      (hdecr : y.potential U ≤ n) : Terms P good (k ^ n) (y.value P) := by
    induction n using Nat.strong_induction_on generalizing y with
    | ind n ih =>
      by_cases stop : y.Stopped
      · exact (Terms.one (good := good) ⟨hy, valid, stop⟩).mono (pow_pos hk _)
      obtain ⟨I, fi, c, z, hc, hz, he⟩ :=
        y.one_step (H := H) p l (layout y hy) valid (room y hy) hF stop
      cases n with
      | zero =>
        have e (i : I) : False := by have := (hz i).2.2; omega
        have : IsEmpty I := ⟨e⟩
        exact ⟨I, fi, c, z, by simp, fun i => (e i).elim, he⟩
      | succ n =>
        have h (i : I) : Terms P good (k ^ n) ((z i).value P) := by
          obtain ⟨reach, hv, lt⟩ := hz i
          exact ih n (by omega) (z i) (hy.trans reach) hv (by omega)
        rw [funext he, pow_succ']
        exact (Terms.combine c _ h).mono (Nat.mul_le_mul_right _ hc)
  exact go _ s .refl hv le_rfl

end Unification.OmegaNetworks.Sphere.Surface.Stage
end

/-!
# Scales of one local concentration

The accuracy parameter `q` sets the private-wire rate. There are `d*b`
public species and `d` private ones. Their ratio `b` equals the
characteristic power `P` times `q^4`. Only the number of blocks `d`
grows with the input scale `T`.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.SphereScale

open Routing.Private

def q (ℓ D : ℕ) := D ^ (ℓ + 32)
def size (ℓ D : ℕ) := q ℓ D ^ 8
def chunks (ℓ D : ℕ) := q ℓ D ^ 2
def probes (ℓ D : ℕ) := 1600 * D * size ℓ D
def energy (ℓ D R : ℕ) := R * size ℓ D ^ 2
def budget (g : ℕ) := 10000000 * (1 + 4 * g) * (energyConstant + 1)
def rate (ℓ D : ℕ) := 1 / (4 * (q ℓ D : ℝ))

/-- Enough distinct points for all original and auxiliary marks. -/
def slots (ℓ D g : ℕ) := 100 * D + 2 * g + probes ℓ D + 1

def room (ℓ D g : ℕ) := slots ℓ D g + budget g * D ^ 2
def depth (ℓ D g m R : ℕ) := budget g * D ^ 2 * m * energy ℓ D R

structure Scales (g ℓ D T P b d : ℕ) : Prop where
  large : 2 * budget g ≤ D
  pos : 0 < P
  block : b = P * q ℓ D ^ 4
  divides : chunks ℓ D ∣ d
  many : q ℓ D ^ 4 ≤ d * b
  lower : d * b * size ℓ D ≤ T
  upper : T ≤ 2 * (d * b * size ℓ D)

theorem budget_large (g : ℕ) : 10000000 ≤ budget g := by
  unfold budget
  calc
    10000000 = 10000000 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

namespace Scales
variable {g ℓ D T P b d : ℕ} (h : Scales g ℓ D T P b d)
include h

theorem bound : 10000000 ≤ D := (budget_large _).trans ((Nat.le_mul_of_pos_left _ (by decide)).trans h.large)
theorem Dpos : 0 < D := lt_of_lt_of_le (by decide) h.bound
theorem Dle : D ≤ q ℓ D := by
  simpa only [q, pow_one] using Nat.pow_le_pow_right h.Dpos (by omega : 1 ≤ ℓ + 32)
theorem qpos : 0 < q ℓ D := h.Dpos.trans_le h.Dle
theorem apos : 0 < size ℓ D := pow_pos h.qpos _
theorem Mpos : 0 < chunks ℓ D := pow_pos h.qpos _
theorem Rpos : 0 < d * b := (pow_pos h.qpos _).trans_le h.many
theorem Tpos : 0 < T := (Nat.mul_pos h.Rpos h.apos).trans_le h.lower
theorem Hpos : 0 < energy ℓ D (d * b) := Nat.mul_pos h.Rpos (pow_pos h.apos _)
theorem rate_pos : 0 < rate ℓ D := by have := h.qpos; unfold rate; positivity

theorem smallR : d * b * D ^ 2 ≤ T := by
  refine (Nat.mul_le_mul_left _ ?_).trans h.lower
  exact (Nat.pow_le_pow_left h.Dle 2).trans (Nat.pow_le_pow_right h.qpos (by decide))

theorem smallH : energy ℓ D (d * b) ≤ T * size ℓ D := by
  simpa only [energy, pow_two, mul_assoc] using Nat.mul_le_mul_right (size ℓ D) h.lower

theorem smallM : chunks ℓ D ≤ d * b :=
  (Nat.pow_le_pow_right h.qpos (by decide : 2 ≤ 4)).trans h.many

omit h in
theorem overhead : energyConstant + 1 ≤ budget g := by
  unfold budget
  apply Nat.le_mul_of_pos_left
  positivity

theorem degree : 2 * g ≤ D := by
  have hl := h.large
  have : 10000000 * (1 + 4 * g) ≤ budget g := Nat.le_mul_of_pos_right _ (by omega)
  omega

end Scales
end Unification.OmegaNetworks.Rounds.SphereScale
end

/-! # Polynomial bounds for the local expansion at one occupied cell -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.SphereScale

open Sphere.Surface Routing.Private

def initialChoices (ℓ D b d : ℕ) := ((d * b + 1) * (d * (energyConstant * b ^ 2) + 1)) ^ probes ℓ D
def moveChoices (g ℓ D m b d : ℕ) :=
  branches m (2 * g) (energy ℓ D (d * b)) (room ℓ D g) (depth ℓ D g m (d * b)) ^
    ((2 + 2 * D ^ 5) * (100 * D + probes ℓ D + 1))
def finalChoices (g ℓ D m b d : ℕ) :=
  (depth ℓ D g m (d * b) + 1) ^ (chunks ℓ D * (2 * g + 2 * room ℓ D g))

private theorem polynomial (g ℓ D m b : ℕ) :
    Poly (fun d => room ℓ D g * (2 * depth ℓ D g m (d * b) + 1) + 1 +
      initialChoices ℓ D b d * moveChoices g ℓ D m b d * finalChoices g ℓ D m b d) := by
  let M := room ℓ D g
  let H d := energy ℓ D (d * b)
  let N d := depth ℓ D g m (d * b)
  have he : Poly H := (Poly.var.mul (.const b)).mul (.const _)
  have hd : Poly N := (Poly.const _).mul he
  have hf : Poly (fun d => M * (2 * N d + 1) + 1) :=
    ((Poly.const M).mul (((Poly.const 2).mul hd).add (.const 1))).add (.const 1)
  have h₁ : Poly (initialChoices ℓ D b) :=
    (((Poly.var.mul (.const b)).add (.const 1)).mul
      ((Poly.var.mul (.const _)).add (.const 1))).pow _
  have hr : Poly (fun d => m * N d + N d) := ((Poly.const m).mul hd).add hd
  have hw : Poly (fun d => window m (2 * g) (H d) (N d)) :=
    (hr.add ((Poly.const _).mul (hr.add ((Poly.const _).mul he)))).add (.const 1)
  have hk : Poly (fun d => M * (2 * N d) + 1) :=
    ((Poly.const M).mul ((Poly.const 2).mul hd)).add (.const 1)
  have h₂ : Poly (moveChoices g ℓ D m b) :=
    ((((Poly.const (M + 1)).mul (hw.pow 2)).mul (hd.add (.const 1))).mul (hk.pow 2)).pow _
  have h₃ : Poly (finalChoices g ℓ D m b) := (hd.add (.const 1)).pow _
  exact hf.add ((h₁.mul h₂).mul h₃)

theorem choice_bound (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d : ℕ}, Scales g ℓ D T m b d →
      room ℓ D g * (2 * depth ℓ D g m (d * b) + 1) < A * (1 + T) ^ A ∧
      initialChoices ℓ D b d * moveChoices g ℓ D m b d * finalChoices g ℓ D m b d ≤
        2 ^ (A * (1 + Nat.clog 2 (T + 1))) := by
  obtain ⟨k, hk⟩ := polynomial g ℓ D m b
  refine ⟨2 ^ k, fun {T d} sc => ?_⟩
  have ht : d ≤ T := by
    have := sc.Rpos
    exact (Nat.le_mul_of_pos_right d (Nat.pos_of_mul_pos_left sc.Rpos)).trans
      ((Nat.le_mul_of_pos_right _ sc.apos).trans sc.lower)
  have ub := (hk d).trans (Nat.pow_le_pow_left (by omega : d + 2 ≤ 2 * (1 + T)) k)
  have hb : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  constructor
  · have h : (2 * (1 + T)) ^ k ≤ 2 ^ k * (1 + T) ^ (2 ^ k) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
    exact (Nat.lt_of_succ_le (Nat.le_add_right _ _)).trans_le (ub.trans h)
  · refine (Nat.le_add_left _ _).trans (ub.trans ?_)
    calc
      _ ≤ (2 ^ (1 + Nat.clog 2 (T + 1))) ^ k := by
        apply Nat.pow_le_pow_left
        rw [pow_add, pow_one, Nat.add_comm 1 T]
        exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
      _ ≤ _ := by rw [← pow_mul, Nat.mul_comm]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hb)

end Unification.OmegaNetworks.Rounds.SphereScale
end

/-!
# Choosing a field and block sizes

The planting field, positions, characteristic power and block size can all
be fixed before the width tends to infinity. Rounding the number of
blocks to a multiple of the chunk count loses at most half the width.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.SphereScale

open Filter Finset Sphere

private theorem large_subfield (k : Type) [Field k] [Finite k] (M : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F)
      (_ : Algebra F (AlgebraicClosure k)), M ≤ Fintype.card F := by
  classical
  let x : Fin M ↪ AlgebraicClosure k := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let K := IntermediateField.adjoin k (Set.range x)
  have : Finite (Set.range x) := Set.finite_range _ |>.to_subtype
  have : Module.Finite k K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite K := Module.finite_of_finite k
  let _ : Fintype K := Fintype.ofFinite K
  let f (i : Fin M) : K := ⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa using Fintype.card_le_of_injective f (fun _ _ h => x.injective (congrArg Subtype.val h))⟩

variable {g ℓ D : ℕ}

private theorem scales_eventual (large : 2 * budget g ≤ D)
    (P b : ℕ) (hp : 0 < P) (hb : b = P * q ℓ D ^ 4) (d₀ : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ d ≥ d₀, Scales g ℓ D T P b d := by
  have hd : 0 < D := by have := budget_large g; omega
  have hq : 0 < q ℓ D := pow_pos hd _
  have ha : 0 < size ℓ D := pow_pos hq _
  have hm : 0 < chunks ℓ D := pow_pos hq _
  have hb' : 0 < b := by rw [hb]; positivity
  let v := chunks ℓ D * b * size ℓ D
  have hv : 0 < v := by unfold v; positivity
  filter_upwards [eventually_ge_atTop ((d₀ + 1) * v)] with T hT
  have h : d₀ + 1 ≤ T / v := (Nat.le_div_iff_mul_le hv).mpr hT
  let d := chunks ℓ D * (T / v)
  have h₀ : d₀ + 1 ≤ d := h.trans (Nat.le_mul_of_pos_left _ hm)
  have he : d * b * size ℓ D = T / v * v := by unfold d v; ring
  refine ⟨d, by omega, large, hp, hb, ⟨T / v, rfl⟩, ?_, ?_, ?_⟩
  · exact (show q ℓ D ^ 4 ≤ b by rw [hb]; exact Nat.le_mul_of_pos_left _ hp).trans
      (Nat.le_mul_of_pos_left b (by omega))
  · rw [he]; exact Nat.div_mul_le_self _ _
  · rw [he]
    have hh := Nat.le_mul_of_pos_left v (by omega : 0 < T / v)
    have := Nat.div_add_mod' T v
    have := Nat.mod_lt T hv
    omega

def Ready (F : Type) [Field F] (ℓ D g P b d : ℕ) : Prop :=
  ∀ (B T E X : Type) (_ : Field B) (_ : Algebra F B) (u : Template F B T E X (d * b)),
    (∑ i, 4 * u.width i) ≤ probes ℓ D → u.stations ≤ 100 * D → u.ports ≤ 2 * g →
    Nonempty (u.Patch P (probes ℓ D) (rate ℓ D))

theorem choose (k : Type) [Field k] [Finite k] (sync : Prices.SharedPrice (AlgebraicClosure k))
    (large : 2 * budget g ≤ D) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F)
      (p l b : ℕ) (_ : CharP F p) (_ : Fact p.Prime),
      ∀ᶠ T : ℕ in atTop, ∃ d, Scales g ℓ D T (p ^ l) b d ∧ Ready F ℓ D g (p ^ l) b d := by
  have hd : 0 < D := by have := budget_large g; omega
  have hq : 0 < q ℓ D := pow_pos hd _
  have ha : 0 < size ℓ D := pow_pos hq _
  have : NeZero (probes ℓ D) := ⟨by unfold probes; positivity⟩
  obtain ⟨F, _, _, _, _, hF⟩ := large_subfield k (slots ℓ D g)
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨b₀, hb⟩ := eventually_atTop.mp
    (Template.patches (F := F) (n := probes ℓ D) sync (show 0 < rate ℓ D by unfold rate; positivity))
  let b := p ^ b₀ * q ℓ D ^ 4
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  have big : b₀ ≤ b := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)).trans (Nat.le_mul_of_pos_right _ (pow_pos hq _))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hb b big)
  refine ⟨F, inferInstance, inferInstance, inferInstance, p, b₀, b, hp, inferInstance, ?_⟩
  filter_upwards [scales_eventual large _ b (pow_pos hp' b₀) rfl d₀] with T hT
  obtain ⟨d, hd, hs⟩ := hT
  refine ⟨d, hs, ?_⟩
  intro B V E X _ _ u hw hu hv
  apply hd₀ d hd _ ?_ B V E X inferInstance inferInstance u hw (by unfold slots at hF; omega)
  exact (iterateFrobenius F p b₀).injective

end Unification.OmegaNetworks.Rounds.SphereScale
end
