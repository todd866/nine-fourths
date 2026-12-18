-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardSelect
import Mathlib.Algebra.BigOperators.Fin

section
/-! # Matching by source and occurrence rank -/

namespace Unification.OmegaNetworks.Coloring
open Finset
open scoped Classical

abbrev RowFmt (h k : ℕ) := Format.pair (.vec h .bit) (.pair (.vec h .bit)
  (.pair (.vec h (.addr k)) (.pair (.vec h (.addr k)) (.vec h (.addr k)))))

abbrev Rows (h k : ℕ) :=
  (B h → Bool) × (B h → Bool) × (B h → B k) × (B h → B k) × (B h → B k)

namespace Rows
variable {h k : ℕ} (x : Rows h k)

abbrev active := x.1
abbrev thick := x.2.1
abbrev src := x.2.2.1
abbrev item := x.2.2.2.1
abbrev dest := x.2.2.2.2

def isThin (i : B h) : Prop := x.active i = true ∧ x.thick i = false
def isThick (i : B h) : Prop := x.active i = true ∧ x.thick i = true

def key (i : B h) := (x.active i, x.thick i, x.src i)

/-- Only contiguity of the relevant runs matters, not the order of the runs. -/
structure sorted : Prop where
  source : ∀ i j k, i ≤ j → j ≤ k →
    x.isThin i → x.isThin k → x.src i = x.src k → x.isThin j ∧ x.src j = x.src i
  item : ∀ i j k, i ≤ j → j ≤ k →
    x.isThin i → x.isThin k → x.src i = x.src k → x.item i = x.item k → x.item j = x.item i
  bin : ∀ i j k, i ≤ j → j ≤ k →
    x.isThick i → x.isThick k → x.src i = x.src k → x.dest i = x.dest k → x.dest j = x.dest i

def friends (friend : B h → B h) : Prop :=
  ∀ i, x.isThin i →
    (∀ j, x.isThick j → x.src j = x.src i → Control.rank x.key j = Control.rank x.key i →
      friend i = j) ∧
    (friend i ≠ i → x.isThick (friend i) ∧ x.src (friend i) = x.src i ∧
      Control.rank x.key (friend i) = Control.rank x.key i)

def passes (friend : B h → B h) (i : B h) : Prop :=
  x.isThin i ∧ friend i ≠ i ∧
    ∀ j, x.isThin j → x.src j = x.src i → x.item j = x.item i →
      friend j ≠ j ∧ x.dest (friend j) = x.dest (friend i)

variable {friend : B h → B h}

theorem eligible_iff (hf : x.friends friend) {i : B h} (hi : x.isThin i) :
    friend i ≠ i ↔ Control.rank x.key i < Control.histogram x.key (true, true, x.src i) none := by
  rw [← Control.rank_range]
  constructor
  · intro he
    obtain ⟨ht, hs, hr⟩ := (hf i hi).2 he
    exact ⟨friend i, Prod.ext ht.1 (Prod.ext ht.2 hs), hr⟩
  · rintro ⟨j, he, hr⟩
    obtain ⟨ha, ht, hs⟩ := by simpa only [key, Prod.mk.injEq] using he
    rw [(hf i hi).1 j ⟨ha, ht⟩ hs hr]
    intro e
    rw [e, hi.2] at ht
    cases ht

theorem friend_injective (hf : x.friends friend) : Set.InjOn friend {i | x.passes friend i} := by
  intro i hi j hj he
  obtain ⟨_, si, ri⟩ := (hf i hi.1).2 hi.2.1
  obtain ⟨_, sj, rj⟩ := (hf j hj.1).2 hj.2.1
  rw [he] at si ri
  apply Control.rank_injective x.key
  exact Prod.ext (Prod.ext (hi.1.1.trans hj.1.1.symm)
    (Prod.ext (hi.1.2.trans hj.1.2.symm) (si.symm.trans sj))) (ri.symm.trans rj)

def small (b : ℕ) : Prop :=
  ∀ s t, (univ.filter fun i => x.isThin i ∧ x.src i = s ∧ x.item i = t).card ≤ b

/-- A fixed window suffices to check all occurrences of the thin item. -/
theorem item_span (hs : x.sorted) {b : ℕ} (hb : x.small b) {i j : B h}
    (hi : x.isThin i) (hj : x.isThin j) (he : x.src i = x.src j) (ht : x.item i = x.item j) :
    j.val < i.val + b := by
  by_cases hle : i ≤ j
  · have bound : (Icc i j).card ≤ b := by
      refine le_trans (card_le_card ?_) (hb (x.src i) (x.item i))
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hp
      obtain ⟨htp, hep⟩ := hs.source _ _ _ h₁ h₂ hi hj he
      exact mem_filter.mpr ⟨mem_univ _, htp, hep, hs.item _ _ _ h₁ h₂ hi hj he ht⟩
    rw [Fin.card_Icc] at bound
    omega
  · exact (Nat.lt_of_not_ge hle).trans_le (Nat.le_add_right _ _)

end Rows
end Unification.OmegaNetworks.Coloring
end

section
/-! # Counting eligible rows by source -/

namespace Unification.OmegaNetworks.Coloring.Rows
open Finset Control
open scoped Classical

variable {h k : ℕ} (x : Rows h k) {friend : B h → B h}

/-- Within each source the eligible thin rows are in bijection with
the ranks attained by both thin and thick rows. -/
theorem eligible_count (hf : x.friends friend) (s : B k) :
    min (univ.filter (fun i => x.isThin i ∧ x.src i = s)).card
      (univ.filter (fun i => x.isThick i ∧ x.src i = s)).card =
      (univ.filter (fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s)).card := by
  let S := univ.filter fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s
  let n (t : Bool) := histogram x.key (true, t, s) none
  have hm (i : B h) : i ∈ S ↔ x.key i = (true, false, s) ∧ rank x.key i < n true := by
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi, he⟩, hs⟩
      exact ⟨Prod.ext hi.1 (Prod.ext hi.2 hs), by simpa [n, hs] using (x.eligible_iff hf hi).mp he⟩
    · rintro ⟨hk, hr⟩
      obtain ⟨ha, ht, hs⟩ := by simpa only [key, Prod.mk.injEq] using hk
      exact ⟨⟨⟨ha, ht⟩, (x.eligible_iff hf ⟨ha, ht⟩).mpr (by simpa [hs, n] using hr)⟩, hs⟩
  have hi : Set.InjOn (rank x.key) ↑S := by
    intro i hi j hj e
    exact rank_injective x.key (Prod.ext (((hm i).mp hi).1.trans ((hm j).mp hj).1.symm) e)
  have he : S.image (rank x.key) = range (min (n false) (n true)) := by
    ext r
    simp only [mem_image, hm, mem_range, lt_min_iff]
    constructor
    · rintro ⟨i, ⟨hk, hb⟩, rfl⟩
      exact ⟨(rank_range _ _ _).mp ⟨i, hk, rfl⟩, hb⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨i, hk, rfl⟩ := (rank_range _ _ _).mpr ha
      exact ⟨i, ⟨hk, hb⟩, rfl⟩
  change _ = S.card
  rw [← card_image_of_injOn hi, he, card_range]
  simp only [n, histogram_none, key, Prod.mk.injEq, isThin, isThick, and_assoc]

end Unification.OmegaNetworks.Coloring.Rows
end

section
/-! # A local array encoding the outgoing units of a single source tag -/

namespace Unification.OmegaNetworks.Coloring.Rows
open Packing

variable {E P : Type} {r h k : ℕ}

/-- Tags need only distinguish items and destinations within the colony.
Other source tags may use the same array. -/
structure Represents (x : Rows h k) (src dst : E → P) (ix : E → Cell r)
    (c : Color r) (p : P) (pos : E → B h) (tag : B k) : Prop where
  inj : ∀ e f, src e = p → src f = p → pos e = pos f → e = f
  active : ∀ e, src e = p → x.active (pos e) = true
  onto : ∀ i, x.active i = true → x.src i = tag → ∃ e, src e = p ∧ pos e = i
  source : ∀ e, src e = p → x.src (pos e) = tag
  thick : ∀ e, src e = p → (x.thick (pos e) = true ↔ Packing.thick c (ix e))
  dest : ∀ e f, src e = p → src f = p → (x.dest (pos e) = x.dest (pos f) ↔ dst e = dst f)
  item : ∀ e f, src e = p → src f = p → (x.item (pos e) = x.item (pos f) ↔ ix e = ix f)

namespace Represents
variable {x : Rows h k} {src dst : E → P} {ix : E → Cell r} {c : Color r}
  {p : P} {pos : E → B h} {tag : B k} (z : x.Represents src dst ix c p pos tag)

include z

theorem isThin (e : E) (he : src e = p) : x.isThin (pos e) ↔ ¬Packing.thick c (ix e) := by
  simp only [Rows.isThin, z.active e he, true_and, ← z.thick e he]
  cases x.thick (pos e) <;> decide

theorem isThick (e : E) (he : src e = p) : x.isThick (pos e) ↔ Packing.thick c (ix e) := by
  simp only [Rows.isThick, z.active e he, true_and, z.thick e he]

end Represents
end Unification.OmegaNetworks.Coloring.Rows
end

/-! # Whole-item matching by an ordered list of friends -/

noncomputable section
namespace Unification.OmegaNetworks.Coloring.Rows
open Finset
open scoped Classical

variable {h k : ℕ} (x : Rows h k) {friend : B h → B h}

/-- Within each thin source run, the eligible positions form a prefix,
and their friends occur in order in the thick source run. -/
private theorem earlier (hf : x.friends friend) {i j : B h} (hij : i ≤ j)
    (hi : x.isThin i) (hj : x.isThin j) (he : x.src i = x.src j) (hne : friend j ≠ j) :
    friend i ≠ i ∧ friend i ≤ friend j := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact ⟨hne, le_rfl⟩
  have hk : x.key i = x.key j := Prod.ext (hi.1.trans hj.1.symm) (Prod.ext (hi.2.trans hj.2.symm) he)
  have hr := Control.rank_mono x.key hk hlt
  have hni : friend i ≠ i := by
    rw [x.eligible_iff hf hi, he]
    exact hr.trans ((x.eligible_iff hf hj).mp hne)
  refine ⟨hni, le_of_not_gt ?_⟩
  intro hji
  obtain ⟨ti, si, ri⟩ := (hf i hi).2 hni
  obtain ⟨tj, sj, rj⟩ := (hf j hj).2 hne
  have hfkey : x.key (friend i) = x.key (friend j) :=
    Prod.ext (ti.1.trans tj.1.symm) (Prod.ext (ti.2.trans tj.2.symm) (si.trans (he.trans sj.symm)))
  exact (Control.rank_mono x.key hfkey.symm hji).not_ge (ri.trans_le (hr.le.trans_eq rj.symm))

private abbrev Thin (s : B k) := {i // x.isThin i ∧ x.src i = s}

variable {s : B k}

private def block (i : x.Thin s) := (x.src i.val, x.item i.val)

private def bucket (friend : B h → B h) (i : x.Thin s) :=
  if friend i.val ≠ i.val then some (x.src i.val, x.dest (friend i.val)) else none

private theorem bucket_some (i : x.Thin s) : (x.bucket friend i).isSome ↔ friend i.val ≠ i.val := by
  by_cases he : friend i.val = i.val <;> simp [bucket, he]

private theorem bucket_interval (hs : x.sorted) (hf : x.friends friend)
    (i j k : x.Thin s) (hij : i ≤ j) (hjk : j ≤ k)
    (he : x.bucket friend i = x.bucket friend k) (hi : (x.bucket friend i).isSome) :
    x.bucket friend j = x.bucket friend i := by
  have ni := (x.bucket_some i).mp hi
  have nk := (x.bucket_some k).mp (he ▸ hi)
  simp only [bucket, ite_eq_left ni, ite_eq_left nk, Option.some.injEq, Prod.mk.injEq] at he
  have sj := (hs.source _ _ _ hij hjk i.property.1 k.property.1 he.1).2
  obtain ⟨nj, fjk⟩ := x.earlier hf hjk j.property.1 k.property.1 (sj.trans he.1) nk
  have fij := (x.earlier hf hij i.property.1 j.property.1 sj.symm nj).2
  obtain ⟨ti, si, _⟩ := (hf _ i.property.1).2 ni
  obtain ⟨tk, sk, _⟩ := (hf _ k.property.1).2 nk
  have d := hs.bin _ _ _ fij fjk ti tk (si.trans (he.1.trans sk.symm)) he.2
  simp only [bucket, ite_eq_left ni, ite_eq_left nj, sj, d]

private theorem pass_of_plan (i : x.Thin s) (hp : (Packing.plan x.block (x.bucket friend) i).isSome) :
    x.passes friend i.val := by
  unfold Packing.plan at hp
  split_ifs at hp with hg
  · have hi := (x.bucket_some i).mp hp
    refine ⟨i.property.1, hi, ?_⟩
    intro j hj hs ht
    have e := hg ⟨j, hj, hs.trans i.property.2⟩ (Prod.ext hs ht)
    have hn := (x.bucket_some ⟨j, hj, hs.trans i.property.2⟩).mp (e.symm ▸ hp)
    simp only [bucket, ite_eq_left hi, ite_eq_left hn, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨hn, e.2⟩
  · cases hp

theorem matching_count (hs : x.sorted) (hf : x.friends friend) (s : B k) {b : ℕ}
    (hb : ∀ t, (univ.filter fun i => x.isThin i ∧ x.src i = s ∧ x.item i = t).card ≤ b) :
    min (univ.filter fun i => x.isThin i ∧ x.src i = s).card
      (univ.filter fun i => x.isThick i ∧ x.src i = s).card ≤
      (univ.filter fun i => x.passes friend i ∧ x.src i = s).card +
        b * ((univ.filter fun i => x.isThick i ∧ x.src i = s).image
          fun i => (x.src i, x.dest i)).card := by
  let bins := (univ.filter fun i => x.isThick i ∧ x.src i = s).image fun i => (x.src i, x.dest i)
  let eligible := univ.filter fun i : x.Thin s => (x.bucket friend i).isSome
  have block_interval (i j k : x.Thin s) (hij : i ≤ j) (hjk : j ≤ k)
      (he : x.block i = x.block k) : x.block j = x.block i :=
    Prod.ext (hs.source _ _ _ hij hjk i.property.1 k.property.1 (congrArg Prod.fst he)).2
      (hs.item _ _ _ hij hjk i.property.1 k.property.1 (congrArg Prod.fst he) (congrArg Prod.snd he))
  have pre (i j : x.Thin s) (hij : i ≤ j) (he : x.block i = x.block j)
      (hj : (x.bucket friend j).isSome) : (x.bucket friend i).isSome :=
    (x.bucket_some i).mpr (x.earlier hf hij i.property.1 j.property.1
      (congrArg Prod.fst he) ((x.bucket_some j).mp hj)).1
  have size (p : B k × B k) : (univ.filter fun i : x.Thin s => x.block i = p).card ≤ b := by
    apply le_trans _ (hb p.2)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    have he := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, i.property.1, i.property.2, congrArg Prod.snd he⟩
  have H := Packing.straddles x.block (x.bucket friend) block_interval (x.bucket_interval hs hf)
    pre b size
  have elig : eligible.card = (univ.filter fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ⟨i.property.1, (x.bucket_some i).mp (mem_filter.mp hi).2⟩, i.property.2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro i hi
      obtain ⟨_, ⟨ht, hn⟩, hh⟩ := mem_filter.mp hi
      exact ⟨⟨i, ht, hh⟩, mem_filter.mpr ⟨mem_univ _, (x.bucket_some _).mpr hn⟩, rfl⟩
  have passed : (univ.filter fun i : x.Thin s => (Packing.plan x.block (x.bucket friend) i).isSome).card ≤
      (univ.filter fun i => x.passes friend i ∧ x.src i = s).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, x.pass_of_plan i (mem_filter.mp hi).2, i.property.2⟩
  have used : (eligible.image (x.bucket friend)).card ≤ bins.card := by
    apply le_trans _ (card_image_le (s := bins) (f := some))
    apply card_le_card
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have hn := (x.bucket_some i).mp (mem_filter.mp hi).2
    obtain ⟨ht, he, _⟩ := (hf _ i.property.1).2 hn
    rw [bucket, ite_eq_left hn, ← he]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, ht, he.trans i.property.2⟩))
  rw [x.eligible_count hf s, ← elig]
  exact H.trans (Nat.add_le_add passed (Nat.mul_le_mul_left b used))

end Unification.OmegaNetworks.Coloring.Rows
end

section
/-! # Transferring the array matching bound to one source colony -/

namespace Unification.OmegaNetworks.Coloring.Rows.Represents
open Finset Packing
open scoped Classical

variable {E P : Type} [Fintype E] {r h k : ℕ} {src dst : E → P}
  {ix : E → Cell r} {c : Color r} {p : P} {pos : E → B h} {x : Rows h k}
  {tag : B k} (z : x.Represents src dst ix c p pos tag)

include z

private theorem count (q : B h → Prop) (t : E → Prop) [DecidablePred q] [DecidablePred t]
    (active : ∀ i, q i → x.active i = true ∧ x.src i = tag)
    (spec : ∀ e, src e = p → (q (pos e) ↔ t e)) :
    (univ.filter q).card = (univ.filter fun e => src e = p ∧ t e).card := by
  symm
  apply card_bij (fun e _ => pos e)
  · intro e he
    obtain ⟨_, hs, ht⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, (spec e hs).mpr ht⟩
  · exact fun e he f hf eq => z.inj _ _ (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1 eq
  · intro i hi
    obtain ⟨e, he, rfl⟩ := z.onto _ (active _ (mem_filter.mp hi).2).1
      (active _ (mem_filter.mp hi).2).2
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, he, (spec e he).mp (mem_filter.mp hi).2⟩, rfl⟩

theorem small (b : ℕ)
    (hsize : ∀ t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b) :
    ∀ t, (univ.filter fun i => x.isThin i ∧ x.src i = tag ∧ x.item i = t).card ≤ b := by
  intro t
  let q := fun i => x.isThin i ∧ x.src i = tag ∧ x.item i = t
  change (univ.filter q).card ≤ b
  rw [z.count q (q ∘ pos) (fun _ hi => ⟨hi.1.1, hi.2.1⟩) (fun _ _ => Iff.rfl)]
  by_cases he : ∃ e, src e = p ∧ q (pos e)
  · obtain ⟨e, he, hq⟩ := he
    refine le_trans (card_le_card ?_) (hsize (ix e))
    intro f hf
    obtain ⟨_, hf, hq'⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _, hf, (z.item _ _ hf he).mp (hq'.2.2.trans hq.2.2.symm)⟩
  · simp only [not_exists] at he
    simp [he]

private theorem bins :
    ((univ.filter fun i => x.isThick i ∧ x.src i = tag).image fun i => (x.src i, x.dest i)).card ≤
      ((univ.filter fun e => src e = p).image dst).card := by
  let A := (univ.filter fun i => x.isThick i ∧ x.src i = tag).image fun i => (x.src i, x.dest i)
  let D := (univ.filter fun e => src e = p).image dst
  have repr (a : A) : ∃ e, src e = p ∧ (tag, x.dest (pos e)) = a.val := by
    obtain ⟨i, hi, heq⟩ := mem_image.mp a.property
    obtain ⟨e, he, rfl⟩ := z.onto _ (mem_filter.mp hi).2.1.1 (mem_filter.mp hi).2.2
    exact ⟨e, he, by simpa only [z.source e he] using heq⟩
  choose e he hval using repr
  let f (a : A) : D := ⟨dst (e a), mem_image_of_mem dst (mem_filter.mpr ⟨mem_univ _, he a⟩)⟩
  have hinj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    rw [← hval a, ← hval b, (z.dest _ _ (he a) (he b)).mpr (congrArg Subtype.val eq)]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

theorem local_count {fr : B h → B h} (hs : x.sorted) (hf : x.friends fr) (b K : ℕ)
    (hsize : ∀ t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (hd : ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card ≤
      (univ.filter fun e => src e = p ∧ x.passes fr (pos e)).card + b * K := by
  have H := x.matching_count hs hf tag (z.small b hsize)
  have thin := z.count (fun i => x.isThin i ∧ x.src i = tag) (fun e => ¬Packing.thick c (ix e))
    (fun _ hi => ⟨hi.1.1, hi.2⟩) (fun e he => by simp only [z.source e he, and_true, z.isThin e he])
  have thick := z.count (fun i => x.isThick i ∧ x.src i = tag) (fun e => Packing.thick c (ix e))
    (fun _ hi => ⟨hi.1.1, hi.2⟩) (fun e he => by simp only [z.source e he, and_true, z.isThick e he])
  have passed := z.count (fun i => x.passes fr i ∧ x.src i = tag) (fun e => x.passes fr (pos e))
    (fun _ hi => ⟨hi.1.1.1, hi.2⟩) (fun e he => by simp [z.source e he])
  rw [thin, thick, passed] at H
  exact H.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (z.bins.trans hd)) _)

end Unification.OmegaNetworks.Coloring.Rows.Represents
end

section
/-!
# Occurrence ranks by stable sorting and pointer doubling

In sorted order, each position points to its predecessor with the same
key, or to itself at a boundary. After doubling `h` times all pointers
give the start of their run.
-/

namespace Unification.OmegaNetworks.Coloring
open Finset

variable {h k : ℕ}

def previous (i : B h) : B h := ⟨i.val - 1, by have := i.isLt; omega⟩

def back (f : B h → B k) (i : B h) := if f (previous i) = f i then previous i else i

def leader (f : B h → B k) : B h → B h := (fun g : B h → B h => g ∘ g)^[h] (back f)

theorem leader_eq (f : B h → B k) : leader f = (back f)^[2 ^ h] := by
  have go (n : ℕ) : (fun g : B h → B h => g ∘ g)^[n] (back f) = (back f)^[2 ^ n] := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_two, Function.iterate_add]
  exact go h

theorem leader_spec (f : B h → B k) (hf : Monotone f) (i : B h) :
    f (leader f i) = f i ∧ ∀ j, f j = f i → leader f i ≤ j := by
  let s := univ.filter fun j => f j = f i
  have hn : s.Nonempty := ⟨i, by simp [s]⟩
  let l := s.min' hn
  have he : f l = f i := (mem_filter.mp (min'_mem _ hn)).2
  have hl (j : B h) (hj : f j = f i) : l ≤ j := min'_le _ _ (by simpa [s])
  have range (j : B h) (lo : l ≤ j) (hi : j ≤ i) : f j = f i :=
    le_antisymm (hf hi) (he ▸ hf lo)
  have hb (j : B h) (lo : l ≤ j) (hi : j ≤ i) :
      (back f j).val = max l.val (j.val - 1) := by
    unfold back
    split_ifs with hj
    · have h := hl (previous j) (hj.trans (range j lo hi))
      exact (max_eq_right (show l.val ≤ j.val - 1 from h)).symm
    · have h : previous j < l := by
        by_contra! h
        exact hj ((range (previous j) h (le_trans (show previous j ≤ j from Nat.sub_le _ _) hi)).trans (range j lo hi).symm)
      have hl : l.val ≤ j.val := lo
      have ht : j.val - 1 < l.val := h
      omega
  have li := hl i rfl
  have go (n : ℕ) : ((back f)^[n] i).val = max l.val (i.val - n) := by
    induction n with
    | zero => simpa using (max_eq_right (show l.val ≤ i.val from li)).symm
    | succ n ih =>
      have h₁ : l.val ≤ ((back f)^[n] i).val := ih.symm ▸ le_max_left _ _
      have h₂ : ((back f)^[n] i).val ≤ i.val := ih.symm ▸ max_le li (Nat.sub_le _ _)
      rw [Function.iterate_succ_apply', hb _ h₁ h₂, ih]
      omega
  have eq : leader f i = l := by
    apply Fin.ext
    rw [leader_eq, go]
    have := i.isLt
    omega
  exact eq.symm ▸ ⟨he, hl⟩

theorem rank_sorted (f : B h → B k) (hf : Monotone f) (i : B h) :
    (i - leader f i).val = Control.rank f i := by
  obtain ⟨he, hl⟩ := leader_spec f hf i
  have hz : (univ.filter fun j => f j = f i ∧ j < i) = Ico (leader f i) i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    exact ⟨fun h => ⟨hl j h.1, h.2⟩, fun h => ⟨le_antisymm (hf h.2.le) (he ▸ hf h.1), h.2⟩⟩
  rw [Control.rank, Control.histogram_some, hz, Fin.card_Ico]
  exact Fin.sub_val_of_le (hl _ rfl)

/-- Stably sort all keys. -/
abbrev order (f : B h → B k) := permutation f (fun _ => true)

theorem order_le (f : B h → B k) {i j : B h} (h : i ≤ j) :
    f (order f i) < f (order f j) ∨ (f (order f i) = f (order f j) ∧ order f i ≤ order f j) := by
  have e := Tuple.monotone_sort (fun i => toLex (false, toLex (f i, i))) h
  rcases Prod.Lex.toLex_le_toLex.mp e with he | ⟨_, he⟩
  · exact (lt_irrefl _ he).elim
  · exact Prod.Lex.toLex_le_toLex.mp he

theorem order_mono (f : B h → B k) : Monotone (f ∘ order f) :=
  fun _ _ h => (order_le f h).elim LT.lt.le (fun e => e.1.le)

theorem rank_order (f : B h → B k) (i : B h) :
    Control.rank (f ∘ order f) i = Control.rank f (order f i) := by
  simp only [Control.rank, Control.histogram_some]
  apply card_equiv (order f)
  intro j
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨e, h⟩
    have hle := ((order_le f h.le).resolve_left (not_lt.mpr e.ge)).2
    exact ⟨e, hle.lt_of_ne ((order f).injective.ne h.ne)⟩
  · rintro ⟨e, h⟩
    refine ⟨e, lt_of_not_ge fun hj => ?_⟩
    exact h.not_ge ((order_le f hj).resolve_left (not_lt.mpr e.le)).2

def groupRank (f : B h → B k) : B h → B h :=
  (fun i => i - leader (f ∘ order f) i) ∘ (order f).symm

theorem groupRank_val (f : B h → B k) (i : B h) : (groupRank f i).val = Control.rank f i := by
  simp only [groupRank, Function.comp_apply, rank_sorted _ (order_mono f), rank_order,
    Equiv.apply_symm_apply]

end Unification.OmegaNetworks.Coloring
end

section
/-! # Sorting the two sides of a matching by source, then item or bin -/

namespace Unification.OmegaNetworks.Coloring.Rows

variable {h k : ℕ}

def gather (x : Rows h k) (f : B h → B h) : Rows h k :=
  (x.active ∘ f, x.thick ∘ f, x.src ∘ f, x.item ∘ f, x.dest ∘ f)

private abbrev row (h k : ℕ) :=
  Format.lex (.lex .bit (.lex .bit (.addr k))) (.lex (.addr k) (.addr h))

private def entry (x : Rows h k) (i : B h) : (row h k).obj :=
  toLex (toLex (x.active i, toLex (x.thick i, x.src i)),
    toLex (if x.thick i then x.dest i else x.item i, i))

def perm (x : Rows h k) : Equiv.Perm (B h) := Tuple.sort (entry x)

theorem gather_sorted (x : Rows h k) : (x.gather x.perm).sorted := by
  let z := x.gather x.perm
  let key i := toLex (z.active i, toLex (z.thick i, z.src i))
  let val i := if z.thick i then z.dest i else z.item i
  have order {i j} (hij : i ≤ j) : key i < key j ∨ (key i = key j ∧ val i ≤ val j) := by
    have e := Tuple.monotone_sort (entry x) hij
    rcases Prod.Lex.toLex_le_toLex.mp e with a | ⟨a, b⟩
    · exact .inl a
    · exact .inr ⟨a, (Prod.Lex.toLex_le_toLex.mp b).elim LT.lt.le (fun hb => hb.1.le)⟩
  have between {i j p} (ij : i ≤ j) (jp : j ≤ p)
      (ha : z.active i = z.active p) (hb : z.thick i = z.thick p) (hs : z.src i = z.src p) :
      z.active j = z.active i ∧ z.thick j = z.thick i ∧ z.src j = z.src i ∧
        val i ≤ val j ∧ val j ≤ val p := by
    have e : key i = key p := by unfold key; rw [ha, hb, hs]
    have h₁ := order ij
    have h₂ := order jp
    have he : key j = key i := by grind
    have h₃ : z.key j = z.key i := he
    exact ⟨congrArg Prod.fst h₃, congrArg (fun t => t.2.1) h₃,
      congrArg (fun t => t.2.2) h₃, by grind, by grind⟩
  change z.sorted
  constructor
  · intro i j p ij jp hi hp hs
    obtain ⟨ha, hb, he, _⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    exact ⟨⟨ha.trans hi.1, hb.trans hi.2⟩, he⟩
  · intro i j p ij jp hi hp hs ht
    obtain ⟨_, hb, _, lo, up⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    simp [val, hb, hi.2, hp.2, ←ht] at lo up
    exact le_antisymm up lo
  · intro i j p ij jp hi hp hs ht
    obtain ⟨_, hb, _, lo, up⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    simp [val, hb, hi.2, hp.2, ←ht] at lo up
    exact le_antisymm up lo

private theorem prepared (F : Type) [Field F] (h k : ℕ) :
    Circuit F (RowFmt h k) (.vec h (row h k)) entry
      ((RowFmt h k).width + 134 * (Format.vec h (row h k)).width) := by
  classical
  let enc := (Format.vec h (row h k)).code ∘ entry ∘ (RowFmt h k).code.symm
  have t : Install.Depends enc 3 := by
    rintro ⟨i, (j | j | j) | (j | j)⟩
    · refine ⟨{.inl (i, j)}, by simp, fun x y e => ?_⟩
      exact e (.inl (i, j)) (by simp)
    · refine ⟨{.inr (.inl (i, j))}, by simp, fun x y e => ?_⟩
      exact e (.inr (.inl (i, j))) (by simp)
    · refine ⟨{.inr (.inr (.inl (i, j)))}, by simp, fun x y e => ?_⟩
      change (Format.addr k).code ((Format.addr k).code.symm _) _ =
        (Format.addr k).code ((Format.addr k).code.symm _) _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e (.inr (.inr (.inl (i, j)))) (by simp)
    · let flag : (RowFmt h k).pins := .inr (.inl (i, ()))
      let data (b : Bool) (l : (Format.addr k).pins) : (RowFmt h k).pins :=
        .inr (.inr (.inr (if b then .inr (i, l) else .inl (i, l))))
      have value (x : (RowFmt h k).pins → Bool) :
          enc x (i, .inr (.inl j)) = x (data (x flag) j) := by
        change (Format.addr k).code (if x flag then (Format.addr k).code.symm (x ∘ data true)
          else (Format.addr k).code.symm (x ∘ data false)) j = _
        cases x flag <;> simp
      refine ⟨{flag, data false j, data true j}, Finset.card_le_three, fun x y e => ?_⟩
      rw [value, value, e flag (by simp)]
      cases y flag <;> exact e _ (by simp)
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  exact t.bnet F

theorem cheap_perm (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (h + k + 1) (RowFmt h k) (Perm h) (fun x => ⇑(perm x)) 5 := by
  have flag := Coloring.small (F := F) (A := .pair .bit .bit) (by simp) (fun x => decide (x.1 < x.2))
  have cmp := lex_lt (lex_lt flag (lex_lt flag (numeric_lt F k))) (lex_lt (numeric_lt F k) (numeric_lt F h))
  have out := Circuit.project (F := F) (A := .vec h (row h k)) (D := Perm h)
    (f := fun x i => (x i).2.2) (fun z => (z.1, .inr (.inr z.2))) (fun _ _ => rfl)
  have hs := cmp.sort h
  have net := ((prepared F h k).comp hs).comp out
  refine ⟨_, net, ?_⟩
  simp only [Format.width_pair, Format.width_lex, Format.width_addr, Format.width_vec]
  rw [Format.width_bit]
  ring_nf
  omega

theorem cheap_gather (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (h + k + 1) (.pair (RowFmt h k) (Perm h)) (RowFmt h k)
      (fun x => gather x.1 x.2) 20 := by
  let A := Format.pair (RowFmt h k) (Perm h)
  have hw : A.width ≤ 2 ^ h * (100 + (h + k + 1)) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_bit]
    ring_nf
    omega
  have x := Cheap.id F hw
  have bit := Cheap.lookup F h (h + k + 1) .bit (by omega) (by simp)
  have addr := Cheap.lookup F h (h + k + 1) (.addr k) (by omega) (by simp; omega)
  have a := (x.fst.fst.pair x.snd).comp bit
  have b := (x.fst.snd.fst.pair x.snd).comp bit
  have c := (x.fst.snd.snd.fst.pair x.snd).comp addr
  have d := (x.fst.snd.snd.snd.fst.pair x.snd).comp addr
  have e := (x.fst.snd.snd.snd.snd.pair x.snd).comp addr
  exact (a.pair (b.pair (c.pair (d.pair e)))).mono (by decide)

end Unification.OmegaNetworks.Coloring.Rows
end

section
/-! # Circuits computing one rank per row with no factor for alphabet size -/

namespace Unification.OmegaNetworks.Coloring

variable (F : Type) [Field F] {h k t : ℕ}

abbrev Column (h k : ℕ) := Format.vec h (.addr k)

theorem column_width (h : ℕ) (hk : k ≤ t) : (Column h k).width ≤ 2 ^ h * (100 + t) ^ 1 := by
  simp only [Column, Format.width_vec, Format.width_addr, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

theorem cheap_eq (hk : k ≤ t) :
    Cheap F 0 t (.pair (.addr k) (.addr k)) .bit (fun z => decide (z.1 = z.2)) 2 := by
  refine ⟨_, numeric_eq F k, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_back (hh : h ≤ t) (hk : k ≤ t) :
    Cheap F h t (Column h k) (Perm h) back 10 := by
  let A := Format.pair (.addr k) (.addr k)
  let D := Format.pair (.addr h) (.addr h)
  have ha : A.width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [A]; ring_nf; omega
  have hd : D.width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [D]; ring_nf; omega
  have pick (i : B h) : Cheap F 0 t A (.addr h)
      (fun z => if z.1 = z.2 then previous i else i) 6 := by
    have H := ((Cheap.const F ha hd (previous i, i)).pair (cheap_eq F hk)).comp ((cheap_select F h).widen hh)
    convert H.mono (d := 6) (by decide) using 1
    funext z
    simp
  have hw := column_width h hk
  have prev : Cheap F h t (Column h k) (Column h k) (fun f => f ∘ previous) 2 :=
    Cheap.project F hw hw (fun i => (previous i.1, i.2)) (fun _ _ => rfl)
  exact (((prev.pair (Cheap.id F hw)).zip.comp (Cheap.map _ pick)).mono (by decide))

theorem cheap_leader (hh : h ≤ t) (hk : k ≤ t) :
    Cheap F h t (Column h k) (Perm h) leader 15 := by
  have a := Cheap.id F (column_width h hh)
  have square := (a.pair a).comp (Cheap.lookup F h t (.addr h) hh (by simpa))
  exact ((cheap_back F hh hk).comp (square.iterate hh)).mono (by decide)

private theorem cheap_offset (hh : h ≤ t) :
    Cheap F h t (Perm h) (Perm h) (fun a i => i - a i) 15 := by
  have width := column_width h hh
  have base := Cheap.id F width
  have get := Cheap.lookup F h t (.addr h) hh (by simpa)
  have neg := ((Cheap.const F width width (fun i => -i)).pair base).comp get
  have inp := ((Cheap.const F width width id).pair neg).zip
  have add : Cheap F 0 t (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 4 := by
    refine ⟨_, numeric_add F h, ?_⟩
    simp only [Format.width_pair, Format.width_addr]
    ring_nf
    omega
  convert (inp.comp (Cheap.map (fun _ => _) (fun _ => add))).mono (d := 15) (by decide) using 1
  funext a i
  exact sub_eq_add_neg _ _

theorem cheap_order (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) (fun f => ⇑(order f)) 41 := by
  have ha := column_width h (Nat.le_add_left k h)
  have hb : (Format.vec h .bit).width ≤ 2 ^ h * (100 + (h + k)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have H := ((Cheap.id F ha).pair (Cheap.const F ha hb (fun _ => true))).comp (cheap_permutation F h k)
  exact H.mono (by decide)

theorem cheap_sorted_leader (h k : ℕ) : Cheap F h (h + k) (Column h k) (Perm h)
    (fun f => leader (f ∘ order f)) 44 := by
  have hh := Nat.le_add_right h k
  have hk := Nat.le_add_left k h
  have sorted := ((Cheap.id F (column_width h hk)).pair (cheap_order F h k)).comp
    (Cheap.lookup F h (h + k) (.addr k) hh (by simp))
  exact (sorted.comp (cheap_leader F hh hk)).mono (by decide)

theorem cheap_inverse_order (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) (fun f => ⇑(order f).symm) 101 := by
  obtain ⟨g, hg, he⟩ := cheap_inverse F h
  have H := (cheap_order F h k).comp (hg.widen (Nat.le_add_right h k))
  have eq : g ∘ (fun f : B h → B k => ⇑(order f)) = fun f => ⇑(order f).symm := funext fun f => he _
  rwa [eq] at H

theorem cheap_groupRank (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupRank 103 := by
  have hh := Nat.le_add_right h k
  have a := (cheap_sorted_leader F h k).comp (cheap_offset F hh)
  have H := (a.pair (cheap_inverse_order F h k)).comp (Cheap.lookup F h (h + k) (.addr h) hh (by simp))
  exact H.mono (by decide)

end Unification.OmegaNetworks.Coloring
end

section
/-! # First, last and other occurrences of a key -/

namespace Unification.OmegaNetworks.Coloring
variable {h k : ℕ} (f : B h → B k)

def groupFirst := order f ∘ leader (f ∘ order f) ∘ (order f).symm

def groupLast := Fin.rev ∘ groupFirst (f ∘ Fin.rev) ∘ Fin.rev

def other (i : B h) := if groupFirst f i = i then groupLast f i else groupFirst f i

theorem first_spec (i : B h) :
    f (groupFirst f i) = f i ∧ ∀ j, f j = f i → groupFirst f i ≤ j := by
  let e := order f
  obtain ⟨he, hl⟩ := leader_spec (f ∘ e) (order_mono f) (e.symm i)
  have ht : f (groupFirst f i) = f i := he.trans (congrArg f (e.apply_symm_apply i))
  refine ⟨ht, fun j hj => ?_⟩
  have hle := hl (e.symm j) (by simpa using hj)
  have h := order_le f hle
  change f (groupFirst f i) < f (e (e.symm j)) ∨
    f (groupFirst f i) = f (e (e.symm j)) ∧ groupFirst f i ≤ e (e.symm j) at h
  rw [Equiv.apply_symm_apply, ht, hj] at h
  exact (h.resolve_left (lt_irrefl _)).2

theorem last_spec (i : B h) :
    f (groupLast f i) = f i ∧ ∀ j, f j = f i → j ≤ groupLast f i := by
  obtain ⟨he, hl⟩ := first_spec (f ∘ Fin.rev) i.rev
  refine ⟨by simpa [groupLast] using he, fun j hj => ?_⟩
  simpa [groupLast] using Fin.rev_le_rev.mpr (hl j.rev (by simpa using hj))

theorem other_spec (i : B h) :
    f (other f i) = f i ∧ ∀ j, f j = f i → j ≠ i → other f i ≠ i := by
  obtain ⟨he, hl⟩ := first_spec f i
  obtain ⟨he', hr⟩ := last_spec f i
  unfold other
  split_ifs with h
  · exact ⟨he', fun j hj hn h' => hn (le_antisymm ((hr j hj).trans_eq h')
      (h.symm.trans_le (hl j hj)))⟩
  · exact ⟨he, fun _ _ _ => h⟩

def lastRank := groupRank f ∘ groupLast f

theorem lastRank_val (i : B h) : (lastRank f i).val + 1 = Control.histogram f (f i) none := by
  obtain ⟨he, hr⟩ := last_spec f i
  rw [lastRank, Function.comp_apply, groupRank_val, Control.rank, Control.histogram_some, he,
    Control.histogram_none]
  let S := Finset.univ.filter fun j => f j = f i
  have hi : groupLast f i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  change _ = S.card
  rw [← Finset.card_erase_add_one hi]
  congr 2
  ext j
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun h => ⟨h.2.ne, h.1⟩, fun h => ⟨h.2, (hr j h.2).lt_of_ne h.1⟩⟩

variable (F : Type) [Field F]

theorem cheap_first (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupFirst 103 := by
  have get := Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp)
  have a := ((cheap_order F h k).pair (cheap_sorted_leader F h k)).comp get
  exact ((a.pair (cheap_inverse_order F h k)).comp get).mono (by decide)

theorem cheap_last (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupLast 110 := by
  have hw := column_width h (Nat.le_add_left k h)
  have hi := column_width h (Nat.le_add_right h k)
  have get := Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp)
  have rev : Cheap F h (h + k) (Column h k) (Column h k) (fun f => f ∘ Fin.rev) 2 :=
    Cheap.project F hw hw (fun i => (i.1.rev, i.2)) (fun _ _ => rfl)
  have a := rev.comp (cheap_first F h k)
  have r := Cheap.const F hw hi Fin.rev
  have b := (a.pair r).comp get
  exact ((r.pair b).comp get).mono (by decide)

theorem cheap_other (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) other 120 := by
  have hh := Nat.le_add_right h k
  have i := Cheap.const F (column_width h (Nat.le_add_left k h)) (column_width h hh) id
  have a := cheap_first F h k
  have b := cheap_last F h k
  have eq := (a.pair i).zip.comp (Cheap.map (fun _ => _) (fun _ => cheap_eq F hh))
  have H := (((b.pair a).zip.pair eq).zip.comp (Cheap.map (fun _ => _) (fun _ => (cheap_select F h).widen hh)))
  convert H.mono (d := 120) (by decide) using 1
  funext x i
  simp [other]

theorem cheap_lastRank (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) lastRank 112 :=
  (((cheap_groupRank F h k).pair (cheap_last F h k)).comp
    (Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp))).mono (by decide)

end Unification.OmegaNetworks.Coloring
end

/-! # Treating a tuple of fixed-width fields as one comparison key -/

noncomputable section
namespace Unification.OmegaNetworks.Coloring

variable {h k : ℕ} (A : Format)

private def layout : slots (word A.width) ≃ A.pins :=
  @Fintype.equivOfCardEq _ _ (slotsFintype _) A.finite
    ((card_slots _).trans (wd_word _))

def Format.serial : A.obj ≃ B A.width :=
  (A.code.trans ((layout A).symm.arrowCongr (Equiv.refl _))).trans (Format.addr _).code.symm

def Format.keys (f : B h → A.obj) := A.serial ∘ f

theorem cheap_keys (F : Type) [Field F] (h : ℕ) (ha : A.width ≤ k) :
    Cheap F h k (.vec h A) (Column h A.width) A.keys 2 := by
  have b : (Format.vec h A).width ≤ 2 ^ h * (100 + k) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Cheap.project F b (column_width h ha) (fun i => (i.1, layout A i.2))
  intro f i
  change (Format.addr A.width).code (A.serial (f i.1)) i.2 = _
  rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem keys_rank [DecidableEq A.obj] (f : B h → A.obj) (i : B h) :
    (groupRank (A.keys f) i).val = Control.rank f i := by
  rw [groupRank_val, Control.rank, Control.rank, Control.histogram_some, Control.histogram_some]
  congr 1
  ext j
  simp [Format.keys]

theorem keys_last [DecidableEq A.obj] (f : B h → A.obj) (i : B h) :
    (lastRank (A.keys f) i).val + 1 = (Finset.univ.filter fun j => f j = f i).card := by
  rw [lastRank_val, Control.histogram_none]
  congr 1
  ext j
  simp [Format.keys]

/-- Comparing the counts in two fibers tests whether all rows in the
first fiber agree on their additional field. -/
theorem same_group {D : Format} [DecidableEq A.obj] [DecidableEq D.obj]
    (f : B h → A.obj) (g : B h → D.obj) (i : B h) :
    lastRank (A.keys f) i = lastRank ((A.pair D).keys (fun j => (f j, g j))) i ↔
      ∀ j, f j = f i → g j = g i := by
  have hl := keys_last A f i
  have hr := keys_last (A.pair D) (fun j => (f j, g j)) i
  let s := Finset.univ.filter fun j => f j = f i
  let t := Finset.univ.filter fun j => (f j, g j) = (f i, g i)
  have sub : t ⊆ s := fun j h => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, congrArg Prod.fst (Finset.mem_filter.mp h).2⟩
  constructor
  · intro h j he
    rw [h] at hl
    have eq : t = s := Finset.eq_of_subset_of_card_le sub (hl.symm.trans hr).le
    have hm : j ∈ t := eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    exact congrArg Prod.snd (Finset.mem_filter.mp hm).2
  · intro h
    have eq : s = t := Finset.Subset.antisymm (fun j he => by
      obtain ⟨_, he⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext he (h j he)⟩) sub
    exact Fin.ext (Nat.succ_inj.mp (hl.trans ((congrArg Finset.card eq).trans hr.symm)))

end Unification.OmegaNetworks.Coloring
end

/-!
# Matching rows at equal rank

The first key distinguishes the two colors. The second key erases the
color and adds its within-color rank. Every active fiber of that key
contains at most one row of each color. Comparing two group counts
then tests that a thin item lies entirely in one thick bin.
-/

noncomputable section
namespace Unification.OmegaNetworks.Coloring.Rows

variable {h k : ℕ} (x : Rows h k)

abbrev ColorKey (k : ℕ) := Format.pair .bit (.pair .bit (.addr k))
abbrev RankKey (h k : ℕ) := Format.pair .bit (.pair (.addr k) (.addr h))
abbrev ItemKey (k : ℕ) := (ColorKey k).pair (.addr k)
abbrev BinKey (k : ℕ) := Format.pair .bit (.addr k)

def ordinal := groupRank ((ColorKey k).keys x.key)

def rankKey (i : B h) : (RankKey h k).obj := (x.active i, x.src i, x.ordinal i)

def friend := other ((RankKey h k).keys x.rankKey)

theorem friend_spec : x.friends x.friend := by
  intro i hi
  let f := (RankKey h k).keys x.rankKey
  let a := x.friend i
  have ord j : (x.ordinal j).val = Control.rank x.key j := keys_rank (ColorKey k) x.key j
  have eqn (j : B h) : f j = f i ↔ x.active j = true ∧ x.src j = x.src i ∧
      Control.rank x.key j = Control.rank x.key i := by
    simp only [f, Format.keys, Function.comp_apply, Equiv.apply_eq_iff_eq, rankKey,
      Prod.mk.injEq, hi.1, Fin.ext_iff, ord]
  have ho := other_spec f i
  obtain ⟨active, src, rank⟩ := (eqn a).mp ho.1
  have thick (ha : a ≠ i) : x.isThick a := by
    refine ⟨active, ?_⟩
    cases h : x.thick a
    · apply False.elim
      apply ha
      apply Control.rank_injective x.key
      exact Prod.ext (Prod.ext (active.trans hi.1.symm) (Prod.ext (h.trans hi.2.symm) src)) rank
    · rfl
  refine ⟨?_, fun h => ⟨thick h, src, rank⟩⟩
  intro j hj hs hr
  have ne : j ≠ i := by intro eq; subst j; simp [isThin, isThick] at hi hj; grind
  have ha := thick (ho.2 j ((eqn _).mpr ⟨hj.1, hs, hr⟩) ne)
  apply Control.rank_injective x.key
  exact Prod.ext (Prod.ext (ha.1.trans hj.1.symm) (Prod.ext (ha.2.trans hj.2.symm) (src.trans hs.symm)))
    (rank.trans hr.symm)

def itemKey (i : B h) : (ItemKey k).obj := (x.key i, x.item i)

def binKey (i : B h) : (BinKey k).obj := (decide (x.friend i = i), x.dest (x.friend i))

def sameBin (i : B h) :=
  decide (lastRank ((ItemKey k).keys x.itemKey) i =
    lastRank (((ItemKey k).pair (BinKey k)).keys (fun j => (x.itemKey j, x.binKey j))) i)

def mask (i : B h) := x.active i && !x.thick i && !(x.binKey i).1 && x.sameBin i

theorem mask_iff (i : B h) : x.mask i = true ↔ x.passes x.friend i := by
  have he : x.sameBin i = true ↔ ∀ j, x.itemKey j = x.itemKey i → x.binKey j = x.binKey i := by
    rw [sameBin, decide_eq_true_eq, same_group]
  simp only [mask, Bool.and_eq_true, Bool.not_eq_true', he, itemKey, key, binKey,
    decide_eq_false_iff_not, Prod.mk.injEq, passes, isThin]
  grind

end Unification.OmegaNetworks.Coloring.Rows
end

section
/-!
# Bounded-fan-in costs for ordered matching

Use two rank comparisons per row. The costs depend polynomially on
the address and label widths and linearly on the padded array length.
They do not depend on the number of distinct keys or the item size.
-/

namespace Unification.OmegaNetworks.Coloring.Rows
variable (F : Type) [Field F] (h k : ℕ)

def overhead (h k : ℕ) := 2 * h + 4 * k + 4

private theorem widths :
    h + (ColorKey k).width ≤ overhead h k ∧
    h + (RankKey h k).width ≤ overhead h k ∧
    h + (ItemKey k).width ≤ overhead h k ∧
    h + ((ItemKey k).pair (BinKey k)).width ≤ overhead h k := by
  simp only [ColorKey, RankKey, ItemKey, BinKey, Format.width_pair, Format.width_addr, overhead]
  rw [Format.width_bit]
  omega

theorem row_width : (RowFmt h k).width ≤ 2 ^ h * (100 + overhead h k) ^ 1 := by
  simp only [RowFmt, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
  rw [Format.width_bit]
  exact Nat.mul_le_mul_left _ (by unfold overhead; omega)

private theorem cheap_color :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (ColorKey k)) key 10 := by
  have x := Cheap.id F (row_width h k)
  exact ((x.fst.pair (x.snd.fst.pair x.snd.snd.fst).zip).zip).mono (by decide)

theorem cheap_friend : Cheap F h (overhead h k) (RowFmt h k) (Perm h) friend 122 := by
  have hc := (widths h k).1
  have hr := (widths h k).2.1
  have x := Cheap.id F (row_width h k)
  have key := (cheap_color F h k).comp (cheap_keys (ColorKey k) F h (by omega))
  have rank := key.comp ((cheap_groupRank F h _).widen hc)
  have row := (x.fst.pair (x.snd.snd.fst.pair rank).zip).zip
  have keys := row.comp (cheap_keys (RankKey h k) F h (by omega))
  exact (keys.comp ((cheap_other F h _).widen hr)).mono (by decide)

private theorem cheap_missed :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) (fun x i => decide (friend x i = i)) 125 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have idx := Cheap.const F (row_width h k) (column_width h hh) id
  have eq := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_eq F hh)
  exact (((cheap_friend F h k).pair idx).zip.comp eq).mono (by decide)

private theorem cheap_item :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (ItemKey k)) itemKey 12 := by
  have x := Cheap.id F (row_width h k)
  exact ((cheap_color F h k).pair x.snd.snd.snd.fst).zip.mono (by decide)

private theorem cheap_bin :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (BinKey k)) binKey 127 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have hk : k ≤ overhead h k := by unfold overhead; omega
  have x := Cheap.id F (row_width h k)
  have addr := (x.snd.snd.snd.snd.pair (cheap_friend F h k)).comp
    (Cheap.lookup F h (overhead h k) (.addr k) hh (by simpa))
  exact ((cheap_missed F h k).pair addr).zip.mono (by decide)

private theorem cheap_sameBin :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) sameBin 135 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have count (A : Format) (hw : h + A.width ≤ overhead h k) :=
    (cheap_keys A F h (by omega)).comp ((cheap_lastRank F h _).widen hw)
  have first := cheap_item F h k
  have both := (first.pair (cheap_bin F h k)).zip
  have a := first.comp (count _ (widths h k).2.2.1)
  have b := both.comp (count _ (widths h k).2.2.2)
  have eq := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_eq F hh)
  exact ((a.pair b).zip.comp eq).mono (by decide)

private theorem cheap_bool (f : Bool × Bool → Bool) :
    Cheap F 0 (overhead h k) (.pair .bit .bit) .bit f 2 := by
  refine ⟨_, Coloring.small (A := .pair .bit .bit) (by simp) f, ?_⟩
  change 2 + 1 + 200 ≤ _
  ring_nf
  omega

theorem cheap_mask : Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) mask 140 := by
  have x := Cheap.id F (row_width h k)
  have notAnd := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_bool F h k (fun z => z.1 && !z.2))
  have andNet := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_bool F h k (fun z => z.1 && z.2))
  have thin := (x.fst.pair x.snd.fst).zip.comp notAnd
  have matched := (thin.pair (cheap_missed F h k)).zip.comp notAnd
  exact ((matched.pair (cheap_sameBin F h k)).zip.comp andNet).mono (by decide)

end Unification.OmegaNetworks.Coloring.Rows
end

/-! # Returning the matching mask and mate addresses in the original order -/

noncomputable section
namespace Unification.OmegaNetworks.Coloring.Rows
variable {h k : ℕ}

def control (x : Rows h k) : (B h → Bool) × (B h → B h) :=
  let y := x.gather x.perm
  (y.mask ∘ x.perm.symm, x.perm ∘ y.friend ∘ x.perm.symm)

theorem cheap_control (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (overhead h k) (RowFmt h k) (.pair (.vec h .bit) (Perm h)) control 150 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have hk : h + k + 1 ≤ overhead h k := by unfold overhead; omega
  have forward := (cheap_perm F h k).widen hk
  have backward : Cheap F h (overhead h k) (RowFmt h k) (Perm h)
      (fun x => ⇑(perm x).symm) 101 := by
    obtain ⟨g, hg, he⟩ := cheap_inverse F h
    have H := forward.comp (hg.widen hh)
    have eq : g ∘ (fun x : Rows h k => ⇑(perm x)) = fun x => ⇑(perm x).symm := funext fun x => he _
    rwa [eq] at H
  have sorted := ((Cheap.id F (row_width h k)).pair forward).comp ((cheap_gather F h k).widen hk)
  have bit := Cheap.lookup F h (overhead h k) .bit hh (by rw [Format.width_bit]; omega)
  have addr := Cheap.lookup F h (overhead h k) (.addr h) hh (by simpa)
  have keep := ((sorted.comp (cheap_mask F h k)).pair backward).comp bit
  have mate := ((sorted.comp (cheap_friend F h k)).pair backward).comp addr
  exact (keep.pair ((forward.pair mate).comp addr)).mono (by decide)

end Unification.OmegaNetworks.Coloring.Rows
end

/-!
# The matching decoded from the row circuit

The selected mask is constant on each thin item. On this mask the friend
pointer gives a distinct thick mate, with common destination for the item.
-/

noncomputable section
namespace Unification.OmegaNetworks.Coloring.Rows
open Packing Finset
open scoped Classical

variable {E P : Type} {r h k : ℕ} {src dst : E → P} {ix : E → Cell r}
  (x : P → Rows h k) (pos : E → B h) {tag : P → B k}

/-- Both the mask and the mate address are specified, for every unit. -/
private structure SortedControls (m : Matching src dst ix) : Prop where
  mask : ∀ e, (m.plan (src e) (ix e)).isSome = (x (src e)).mask (pos e)
  mate : ∀ e, pos (m.mate e) = (x (src e.val)).friend (pos e.val)

private theorem decode {c : Color r} (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p)) :
    ∃ m : Matching src dst ix, m.color = c ∧ SortedControls x pos m := by
  let take e := (x (src e)).passes (x (src e)).friend (pos e)
  have pick (e : E) : ∃ d : E, take e → src d = src e ∧
      pos d = (x (src e)).friend (pos e) ∧ Packing.thick c (ix d) := by
    by_cases he : take e
    · have ht := ((x (src e)).friend_spec _ he.1).2 he.2.1
      obtain ⟨d, hd, hp⟩ := (enc _).onto _ ht.1.1 (ht.2.1.trans ((enc _).source e rfl))
      exact ⟨d, fun _ => ⟨hd, hp, ((enc _).isThick d hd).mp (hp.symm ▸ ht.1)⟩⟩
    · exact ⟨e, fun h => (he h).elim⟩
  choose mate hm using pick
  have same (e d : E) (he : take e) (hs : src d = src e) (hi : ix d = ix e) :
      take d ∧ dst (mate d) = dst (mate e) := by
    let z := enc (src e)
    have ht := (z.isThin d hs).mpr (hi.symm ▸ (z.isThin e rfl).mp he.1)
    have hsrc := (z.source d hs).trans (z.source e rfl).symm
    have hit := (z.item d e hs rfl).mpr hi
    obtain ⟨hne, hdst⟩ := he.2.2 (pos d) ht hsrc hit
    have hd : take d := by
      unfold take
      rw [hs]
      refine ⟨ht, hne, fun j hj h₁ h₂ => ?_⟩
      obtain ⟨hn, h⟩ := he.2.2 j hj (h₁.trans hsrc) (h₂.trans hit)
      exact ⟨hn, h.trans hdst.symm⟩
    refine ⟨hd, (z.dest _ _ ((hm d hd).1.trans hs) (hm e he).1).mp ?_⟩
    rw [(hm d hd).2.1, (hm e he).2.1, hs]
    exact hdst
  let plan p t :=
    if h : ∃ e, src e = p ∧ ix e = t ∧ take e then some (dst (mate h.choose)) else none
  have used p t (h : (plan p t).isSome) : ∃ e, src e = p ∧ ix e = t ∧ take e := by
    by_contra hn
    simp only [plan, dite_eq_right hn, Option.isSome_none, Bool.false_eq_true] at h
  have spec (e : E) (he : take e) : plan (src e) (ix e) = some (dst (mate e)) := by
    have h : ∃ d, src d = src e ∧ ix d = ix e ∧ take d := ⟨e, rfl, rfl, he⟩
    unfold plan
    rw [dite_eq_left h, (same e _ he h.choose_spec.1 h.choose_spec.2.1).2]
  have selected (e : E) : (plan (src e) (ix e)).isSome ↔ take e := by
    constructor
    · intro h
      obtain ⟨d, hs, hi, hd⟩ := used _ _ h
      exact (same d e hd hs.symm hi.symm).1
    · intro he
      simp [spec e he]
  let f : {e // (plan (src e) (ix e)).isSome} ↪ E := ⟨fun e => mate e.val, by
    rintro ⟨e, he⟩ ⟨d, hd⟩ eq
    have te := (selected e).mp he
    have td := (selected d).mp hd
    have hs := (hm d td).1.symm.trans ((congrArg src eq.symm).trans (hm e te).1)
    have hp := (hm e te).2.1.symm.trans ((congrArg pos eq).trans (hm d td).2.1)
    unfold take at td
    rw [hs] at hp td
    exact Subtype.ext ((enc _).inj e d rfl hs ((x _).friend_injective (x _).friend_spec te td hp))⟩
  let m : Matching src dst ix := {
    color := c
    plan := plan
    thin p t h := by
      obtain ⟨e, _, rfl, he⟩ := used p t h
      exact ((enc _).isThin e rfl).mp he.1
    used p t h := by
      obtain ⟨e, hs, hi, _⟩ := used p t h
      exact ⟨e, hs, hi⟩
    mate := f
    spec e := by
      have he := (selected e.val).mp e.property
      exact ⟨(hm _ he).2.2, (hm _ he).1, spec _ he⟩ }
  refine ⟨m, rfl, ?_, fun e => (hm _ ((selected _).mp e.property)).2.1⟩
  intro e
  exact Bool.eq_iff_iff.mpr ((selected e).trans ((x _).mask_iff _).symm)

private theorem decoded_count [Fintype E] [Fintype P] {c : Color r}
    (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p)) (sorted : ∀ p, (x p).sorted)
    (b K : ℕ) (size : ∀ p t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (deg : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K)
    {m : Matching src dst ix} (hm : SortedControls x pos m) :
    (∑ p, min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card) ≤
      m.count + b * K * Fintype.card P := by
  let selected := univ.filter fun e => (m.plan (src e) (ix e)).isSome
  have ht (p : P) :
      (univ.filter fun e => src e = p ∧ (x p).passes (x p).friend (pos e)) =
        selected.filter fun e => src e = p := by
    ext e
    simp only [selected, mem_filter, mem_univ, true_and, hm.mask, mask_iff]
    by_cases hp : src e = p <;> simp [hp]
  have h := sum_le_sum (s := univ) fun p _ =>
    (enc p).local_count (sorted p) (x p).friend_spec b K (size p) (deg p)
  simp_rw [ht] at h
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (fun e _ => mem_univ (src e)),
    sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm (Fintype.card P)] at h
  exact h

private theorem gather_enc {c : Color r} (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p))
    (p : P) : ((x p).gather (x p).perm).Represents src dst ix c p
      (fun e => (x (src e)).perm.symm (pos e)) (tag p) := by
  let z := enc p
  constructor
  · intro e f he hf eq
    rw [he, hf] at eq
    exact z.inj e f he hf ((x p).perm.symm.injective eq)
  · intro e he
    simpa only [gather, active, he, Function.comp_apply, Equiv.apply_symm_apply] using z.active e he
  · intro i hi ht
    obtain ⟨e, he, hp⟩ := z.onto _ hi ht
    exact ⟨e, he, by rw [he, hp, Equiv.symm_apply_apply]⟩
  · intro e he
    simpa only [gather, Rows.src, he, Function.comp_apply, Equiv.apply_symm_apply] using z.source e he
  · intro e he
    simpa only [gather, Rows.thick, he, Function.comp_apply, Equiv.apply_symm_apply] using z.thick e he
  · intro e f he hf
    simpa only [gather, dest, he, hf, Function.comp_apply, Equiv.apply_symm_apply] using z.dest e f he hf
  · intro e f he hf
    simpa only [gather, item, he, hf, Function.comp_apply, Equiv.apply_symm_apply] using z.item e f he hf

/-- The controls in original row order determine the entire matching. -/
structure Controls (m : Matching src dst ix) : Prop where
  mask : ∀ e, (m.plan (src e) (ix e)).isSome = (x (src e)).control.1 (pos e)
  mate : ∀ e, pos (m.mate e) = (x (src e.val)).control.2 (pos e.val)

theorem controlled_matching [Fintype E] [Fintype P] {c : Color r}
    (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p))
    (b K : ℕ) (size : ∀ p t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (deg : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix, m.color = c ∧ Controls x pos m ∧
      (∑ p, min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card) ≤
        m.count + b * K * Fintype.card P := by
  let row p := (x p).gather (x p).perm
  let loc e := (x (src e)).perm.symm (pos e)
  have rep := gather_enc x pos enc
  obtain ⟨m, hc, hm⟩ := decode row loc rep
  refine ⟨m, hc, ⟨hm.mask, ?_⟩, decoded_count row loc rep (fun p => (x p).gather_sorted)
    b K size deg hm⟩
  intro e
  have he := hm.mate e
  unfold loc at he
  rw [(m.spec e).2.1] at he
  exact (x _).perm.symm_apply_eq.mp he

/-- Different colonies may share an array, with one source tag per colony.
Array positions and tags may depend on the affine coloring. -/
theorem controlled_subround [Fintype E] [Fintype P] (src dst : E → P) (ix : E → Cell r)
    (rows : Color r → P → Rows h k) (loc : Color r → E → B h) (key : Color r → P → B k)
    (enc : ∀ c p, (rows c p).Represents src dst ix c p (loc c) (key c p))
    (u L : ℝ) (K : ℕ) (hu : 0 < u) (hL : 0 ≤ L)
    (hs : ∀ p t, u * (univ.filter fun e => src e = p ∧ ix e = t).card ≤ L)
    (hd : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix, Controls (rows m.color) (loc m.color) m ∧
      u * Fintype.card E * (3 / 8) ≤ u * m.count + L * (K + 1) * Fintype.card P := by
  apply subround_of_matching src dst ix u L K hu hL hs
  intro c b hb
  obtain ⟨m, hm, hc, hn⟩ := controlled_matching (rows c) (loc c) (enc c) b K hb hd
  exact ⟨m, by rw [hm]; exact hc, hn⟩

end Unification.OmegaNetworks.Coloring.Rows
end

section
/-!
# Reading a matching in either direction

The friend address is an involution even for an unused row. Looking
up the mask at that address therefore identifies all used thick units.
-/

namespace Unification.OmegaNetworks.Coloring.Rows

variable {h k : ℕ} (x : Rows h k)

private theorem equal_of_rankKey {i j : B h}
    (eq : x.rankKey i = x.rankKey j) (he : x.thick i = x.thick j) : i = j := by
  obtain ⟨ha, hs⟩ := Prod.mk.inj eq
  obtain ⟨hs, hr⟩ := Prod.mk.inj hs
  have ord i : (x.ordinal i).val = Control.rank x.key i := keys_rank (ColorKey k) x.key i
  exact Control.rank_injective x.key (Prod.ext (Prod.ext ha (Prod.ext he hs))
    ((ord i).symm.trans ((congrArg Fin.val hr).trans (ord j))))

private theorem friend_key (i : B h) : x.rankKey (x.friend i) = x.rankKey i :=
  (RankKey h k).serial.injective (other_spec ((RankKey h k).keys x.rankKey) i).1

private theorem friend_involutive : Function.Involutive x.friend := by
  intro i
  by_cases he : x.friend i = i
  · rw [he, he]
  let j := x.friend i
  have h₁ := x.friend_key i
  have h₂ := x.friend_key j
  have hn : x.friend j ≠ j :=
    (other_spec ((RankKey h k).keys x.rankKey) j).2 i
      (congrArg (RankKey h k).serial h₁.symm) (Ne.symm he)
  apply x.equal_of_rankKey (h₂.trans h₁)
  have hi : x.thick j ≠ x.thick i := mt (x.equal_of_rankKey h₁) he
  have hj : x.thick (x.friend j) ≠ x.thick j := mt (x.equal_of_rankKey h₂) hn
  cases ha : x.thick j <;> simp [ha] at hi hj <;> exact hj.trans hi.symm

theorem control_involutive : Function.Involutive x.control.2 := by
  intro i
  simp only [control, Function.comp_apply, Equiv.symm_apply_apply,
    friend_involutive (x.gather x.perm) _, Equiv.apply_symm_apply]

theorem control_source (i : B h) :
    x.active (x.control.2 i) = x.active i ∧ x.src (x.control.2 i) = x.src i := by
  let y := x.gather x.perm
  obtain ⟨ha, hs⟩ := Prod.mk.inj (y.friend_key (x.perm.symm i))
  have h := And.intro ha (Prod.mk.inj hs).1
  simpa only [control, y, gather, active, src, Function.comp_apply, Equiv.apply_symm_apply] using h

variable {E P : Type} {r : ℕ} {src dst : E → P} {ix : E → Packing.Cell r}
  {rows : P → Rows h k} {pos : E → B h} {m : Packing.Matching src dst ix}
  (ctl : Controls rows pos m)

include ctl

theorem Controls.back (i : {e // (m.plan (src e) (ix e)).isSome}) :
    (rows (src i.val)).control.2 (pos (m.mate i)) = pos i.val := by
  rw [ctl.mate]
  exact (rows _).control_involutive _

theorem Controls.used_iff {tag : P → B k}
    (enc : ∀ p, (rows p).Represents src dst ix m.color p pos (tag p)) (e : E) :
    (rows (src e)).control.1 ((rows (src e)).control.2 (pos e)) = true ↔
      ∃ i, m.mate i = e := by
  let x := rows (src e)
  constructor
  · intro h
    obtain ⟨ha, hs⟩ := x.control_source (pos e)
    obtain ⟨t, ht, hi⟩ := (enc _).onto _ (ha.trans ((enc _).active e rfl)) (hs.trans ((enc _).source e rfl))
    have hp : (m.plan (src t) (ix t)).isSome := by rw [ctl.mask, ht, hi]; exact h
    refine ⟨⟨t, hp⟩, (enc _).inj _ _ ((m.spec ⟨t, hp⟩).2.1.trans ht) rfl ?_⟩
    rw [ctl.mate]
    change (rows (src t)).control.2 (pos t) = _
    rw [ht, hi]
    exact x.control_involutive _
  · rintro ⟨i, rfl⟩
    rw [(m.spec i).2.1, ctl.back, ← ctl.mask]
    exact i.property

end Unification.OmegaNetworks.Coloring.Rows
end

/-!
# The exterior payload bank of a stage

Only the occupied prefix of each assigned slot stores data.
All other positions are pinned to zero. The physical width
depends on the total length allowance, up to a factor for the
number of dyadic levels.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring Transcript
open scoped Classical

namespace Fmt

abbrev Port (m V k : ℕ) := Σ s : Slot (2 ^ m) V k, Fin (capacity s)

abbrev payload (m V k : ℕ) : Format := ⟨Port m V k → Bool, Port m V k, Equiv.refl _⟩

theorem width_payload (m V k : ℕ) : (payload m V k).width ≤ (k + 1) * (2 * V) := by
  simpa only [Format.width, payload, Fintype.card_sigma, Fintype.card_fin] using
    sum_capacity (2 ^ m) V k

end Fmt

variable {m V k : ℕ}

/-- An empty host takes one unit, so the usual dyadic capacity
bounds apply without an exception at zero. -/
structure Payload (m V k : ℕ) where
  length : B m → ℕ
  total : ∑ i, max 1 (length i) ≤ V
  longest : ∀ i, length i ≤ 2 ^ k

namespace Payload
variable (p : Payload m V k)

abbrev Bit := Σ i, Fin (p.length i)

def seat : Selector (B m) (Slot (2 ^ m) V k) :=
  Selector.packed (fun i => max 1 (p.length i)) (fun _ => lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (by simp)
    p.total (fun i => max_le (Nat.two_pow_pos k) (p.longest i))

theorem fits (i : B m) : p.length i ≤ capacity (p.seat.write i) :=
  (le_max_right 1 _).trans (Selector.packed_size (fun t => max 1 (p.length t)) _ _ _ _ i)

/-- Number each channel's bits in their original order. -/
def wire : p.Bit ↪ Fmt.Port m V k :=
  Function.Embedding.sigmaMap ⟨p.seat.write, p.seat.injective⟩ (fun i => Fin.castLEEmb (p.fits i))

def store (f : p.Bit → Bool) : (Fmt.payload m V k).obj :=
  Function.extend p.wire f (fun _ => false)

@[simp] theorem read_store (f : p.Bit → Bool) (i : p.Bit) : p.store f (p.wire i) = f i :=
  p.wire.injective.extend_apply _ _ _

theorem padding (f : p.Bit → Bool) (i : Fmt.Port m V k) (hi : i ∉ Set.range p.wire) :
    p.store f i = false := Function.extend_apply' _ _ _ hi

theorem store_unique (f : p.Bit → Bool) (x : (Fmt.payload m V k).obj)
    (hr : ∀ i, x (p.wire i) = f i) (hz : ∀ i ∉ Set.range p.wire, x i = false) :
    x = p.store f := by
  funext i
  by_cases hi : i ∈ Set.range p.wire
  · obtain ⟨j, rfl⟩ := hi
    rw [hr, read_store]
  · rw [hz _ hi, padding _ _ _ hi]

theorem store_injective : Function.Injective p.store := by
  intro x y he
  funext i
  simpa using congrFun he (p.wire i)

end Payload
end Unification.OmegaNetworks.Assembly
end

/-!
# Ordered bundles on a common host

Patterns use short neighbor indices at every occurrence. The decoding
table is independent of the global host names and the block number.
Port order inside each span is the same at its two ends. Width zero
permits unused seats, including a scalar with no arguments.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

structure Pattern (F : Type) (d k e : ℕ) where
  width : B k → B e → ℕ
  direction : B k → B e → Bool
  peer : B k → B e → Option (B d × B k × B e)
  value : (j : B k) → (∀ s : B e, Fin (width j s) → Bool) → F

structure Scheme (F : Type) where
  m : ℕ
  d : ℕ
  h : ℕ
  k : ℕ
  e : ℕ
  ℓ : ℕ
  decode : B ℓ → Pattern F d k e

namespace Scheme
variable {F : Type} (S : Scheme F)

abbrev format := Fmt.rows S.m S.d S.h (.addr S.ℓ)
abbrev Vtx := B S.m × B S.h × B S.k
abbrev Span := S.Vtx × B S.e

variable (r : S.format.obj)

def pattern (v : S.Vtx) := S.decode ((r v.1).2 v.2.1)

def width (p : S.Span) := (S.pattern r p.1).width p.1.2.2 p.2

def direction (p : S.Span) := (S.pattern r p.1).direction p.1.2.2 p.2

def peer (p : S.Span) : Option S.Span :=
  ((S.pattern r p.1).peer p.1.2.2 p.2).map
    fun t => (((r p.1.1).1 t.1, p.1.2.1, t.2.1), t.2.2)

def Proper : Prop := ∀ p q, S.peer r p = some q →
  S.peer r q = some p ∧ S.width r p = S.width r q ∧ S.direction r p ≠ S.direction r q

abbrev Pin := Σ p : S.Span, Fin (S.width r p)
abbrev LocalPin (v : S.Vtx) := Σ s : B S.e, Fin (S.width r (v, s))
abbrev exposed := {p : S.Pin r // S.peer r p.1 = none}

def port (v : S.Vtx) (p : S.LocalPin r v) : S.Pin r := ⟨(v, p.1), p.2⟩

def table (v : S.Vtx) (x : S.LocalPin r v → Bool) :=
  (S.pattern r v).value v.2.2 fun s i => x ⟨s, i⟩

def Joins (p q : S.Pin r) : Prop := S.peer r p.1 = some q.1 ∧ p.2.val = q.2.val

def Agrees (x : S.exposed r → Bool) (y : S.Pin r → Bool) : Prop :=
  (∀ p, y p.val = x p) ∧ ∀ p q, S.Joins r p q → y p = y q

def eval [Field F] (x : S.exposed r → Bool) :=
  ∑ y : S.Pin r → Bool, if S.Agrees r x y then ∏ v, S.table r v (y ∘ S.port r v) else 0

end Scheme
end Unification.OmegaNetworks.Assembly
end

/-!
# Station tables in span order

Each side lists the spans in increasing order and the bits of each
span in increasing offset. Only the pattern and local station label
are needed to construct the table.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Pattern
open Coloring Transcript

variable {F : Type} {d k e : ℕ} (P : Pattern F d k e) (j : B k)

abbrev Pin := Σ s, Fin (P.width j s)
private abbrev Side (b : Bool) := {s // P.direction j s = b}
private abbrev lengths (b : Bool) (s : P.Side j b) := P.width j s.1
private abbrev Group (b : Bool) := Σ s, Fin (P.lengths j b s)

def wire (b : Bool) := word (Fintype.card (Lex (P.Group j b)))

private def serial (b : Bool) : slots (P.wire j b) ≃ P.Group j b :=
  ((positions (P.wire j b)).trans (finCongr (wd_word _))).trans
    ((Fintype.orderIsoFinOfCardEq (Lex (P.Group j b)) rfl).toEquiv.trans ofLex)

private def flat (b : Bool) (q : P.Group j b) : P.Pin j := ⟨q.1.1, q.2⟩

private theorem flat_inj (b : Bool) : Function.Injective (P.flat j b) := by
  rintro ⟨⟨s, h⟩, i⟩ ⟨⟨t, h'⟩, l⟩ he
  have eq : s = t := congrArg Sigma.fst he
  subst t
  have : i = l := Fin.ext (congrArg (fun x => x.2.val) he)
  rw [this]

private def sides : P.Group j false ⊕ P.Group j true ≃ P.Pin j :=
  Equiv.ofBijective (Sum.elim (P.flat j false) (P.flat j true)) (by
    constructor
    · rintro (i|i) (l|l) h
      · exact congrArg Sum.inl (P.flat_inj j _ h)
      · have he : i.1.1 = l.1.1 := congrArg Sigma.fst h
        have := i.1.2
        rw [he, l.1.2] at this
        cases this
      · have he : i.1.1 = l.1.1 := congrArg Sigma.fst h
        have := i.1.2
        rw [he, l.1.2] at this
        cases this
      · exact congrArg Sum.inr (P.flat_inj j _ h)
    · rintro ⟨s, i⟩
      cases h : P.direction j s
      · exact ⟨.inl ⟨⟨s, h⟩, i⟩, rfl⟩
      · exact ⟨.inr ⟨⟨s, h⟩, i⟩, rfl⟩)

def orderedPin : slots (P.wire j false) ⊕ slots (P.wire j true) ≃ P.Pin j :=
  ((P.serial j false).sumCongr (P.serial j true)).trans (P.sides j)

theorem pin_side (i : slots (P.wire j false) ⊕ slots (P.wire j true)) :
    P.direction j (P.orderedPin j i).1 = i.isRight := by
  cases i with
  | inl i => exact (P.serial j false i).1.2
  | inr i => exact (P.serial j true i).1.2

def orderedTable : Table F :=
  ⟨P.wire j false, P.wire j true, fun x y => P.value j fun s i =>
    Sum.elim (bits (P.wire j false) x) (bits (P.wire j true) y) ((P.orderedPin j).symm ⟨s, i⟩)⟩

theorem sample_ordered (t : P.Pin j → Bool) :
    sample (P.orderedTable j) (t ∘ P.orderedPin j) = P.value j (fun s i => t ⟨s, i⟩) := by
  unfold sample orderedTable
  apply congrArg (P.value j)
  funext s i
  simp only [Equiv.apply_symm_apply]
  have h (x : slots (P.wire j false) ⊕ slots (P.wire j true)) :
      Sum.elim (t ∘ P.orderedPin j ∘ Sum.inl) (t ∘ P.orderedPin j ∘ Sum.inr) x =
        t (P.orderedPin j x) := by cases x <;> rfl
  rw [← Function.comp_assoc, ← Function.comp_assoc] at h
  rw [h, Equiv.apply_symm_apply]

def start (s : B e) :=
  Processor.start (P.lengths j (P.direction j s)) ⟨s, rfl⟩

private theorem start_eq (b : Bool) (s : P.Side j b) :
    P.start j s.1 = Processor.start (P.lengths j b) s := by
  obtain ⟨s, h⟩ := s
  subst b
  rfl

theorem start_left {s t : B e} (h : P.direction j s = P.direction j t) (ht : s < t) :
    P.start j s + P.width j s ≤ P.start j t := by
  rw [P.start_eq j _ ⟨s, h⟩]
  exact Processor.start_left (P.lengths j _) ⟨s, h⟩ ⟨t, rfl⟩ ht

private theorem serial_position (b : Bool) (i : slots (P.wire j b)) :
    (positions (P.wire j b) i).val = P.start j (P.serial j b i).1.1 + (P.serial j b i).2.val := by
  rw [P.start_eq]
  let g := Fintype.orderIsoFinOfCardEq (Lex (P.Group j b)) rfl
  let x := (finCongr (wd_word (Fintype.card (Lex (P.Group j b))))) (positions (P.wire j b) i)
  calc
    _ = (g.symm (g x)).val := by rw [OrderIso.symm_apply_apply]; rfl
    _ = _ := Processor.serial_rank (P.lengths j b) rfl (g x)

theorem position_left (i : slots (P.wire j false)) :
    (positions (P.wire j false) i).val = P.start j (P.orderedPin j (.inl i)).1 +
      (P.orderedPin j (.inl i)).2.val := P.serial_position j false i

theorem position_right (i : slots (P.wire j true)) :
    (positions (P.wire j true) i).val = P.start j (P.orderedPin j (.inr i)).1 +
      (P.orderedPin j (.inr i)).2.val := P.serial_position j true i

end Unification.OmegaNetworks.Assembly.Pattern
end

/-!
# Computing the matching at one host position

The neighbor list is common to all blocks of the position. Only a
short index into that list and the neighbor's colony key enter a row.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Match
open Coloring

abbrev Input (d h e k ℓ : ℕ) :=
  Format.pair (.vec h .bit) (.pair (.vec h (Fmt.occ d h e k ℓ)) (.vec h (.vec d (.addr ℓ))))

abbrev Labels (h ℓ d : ℕ) := Format.pair (.addr h) (.pair (.addr ℓ) (.addr d))

def rowIndex (h e : ℕ) : B (h + e) ≃ B h × B e :=
  (finCongr (pow_add 2 h e)).trans finProdFinEquiv.symm

variable {d h e k ℓ : ℕ}

def rows (x : (Input d h e k ℓ).obj) : Rows (h + e) (Labels h ℓ d).width :=
  let block i := (rowIndex h e i).1
  let stub i := (x.2.1 (block i)).2 (rowIndex h e i).2
  let code := (Labels h ℓ d).serial
  (fun i => (stub i).1, fun i => x.1 (block i),
   fun i => code (0, (x.2.1 (block i)).1, 0), fun i => code (block i, 0, 0),
   fun i => code (0, x.2.2 (block i) (stub i).2.1, (stub i).2.1))

theorem width_labels (h ℓ d : ℕ) : (Labels h ℓ d).width = h + (ℓ + d) := by simp [Labels]

variable (F : Type) [Field F]

theorem read_one (U : Format) {t : ℕ} (hh : d ≤ t) (hl : U.width ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (.pair (.addr d) (.vec d U)) U (fun x => x.2 x.1) 12 := by
  let A := Format.pair (.addr d) (.vec d U)
  have ha : A.width ≤ 2 ^ d * (100 + t) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    calc
      _ ≤ 2 ^ d * d + 2 ^ d * U.width := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
      _ ≤ _ := by rw [← mul_add]; gcongr; ring_nf; omega
  have hi : (Perm d).width ≤ 2 ^ d * (100 + t) ^ 2 :=
    (column_width _ hh).trans (by gcongr; omega)
  have hv : Cheap F d t A (Perm d) (fun x _ => x.1) 3 :=
    Cheap.project F ha hi (fun j => Sum.inl j.2) (fun _ _ => rfl)
  have hs := ((Cheap.id F ha).snd.pair hv).comp (Cheap.lookup F d t U hh hl)
  have hk : U.width ≤ 2 ^ d * (100 + t) ^ 1 := by
    rw [pow_one]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.mul_le_mul_left _ (by omega))
  have hm : (Format.vec d U).width ≤ 2 ^ d * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have out : Cheap F d t (.vec d U) U (fun x => x 0) 2 :=
    Cheap.project F hm hk (fun j => (0, j)) (fun _ _ => rfl)
  obtain ⟨m, hm, hc⟩ := (hs.comp out).mono (d := 11) (by decide)
  refine ⟨m, hm, hc.trans ?_⟩
  rw [pow_zero, one_mul, show 12 = 11 + 1 from rfl, pow_succ' (100 + t) 11]
  exact Nat.mul_le_mul_right _ (by omega)

theorem input_bound (t : ℕ) (h₁ : d ≤ t) (h₂ : k ≤ t) (h₃ : ℓ ≤ t) (hd : 2 ^ d ≤ t) :
    (Input d h e k ℓ).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
  unfold Input
  rw [Format.width_pair, Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec,
    Fmt.width_occ, Format.width_vec, Format.width_vec, Format.width_addr, ← mul_add, ← mul_add,
    pow_add, mul_assoc]
  apply Nat.mul_le_mul_left
  have he : 0 < 2 ^ e := by positivity
  calc
    _ ≤ 2 ^ e * (1 + (ℓ + (1 + (d + k)) + 2 ^ d * ℓ)) := by
      simp only [mul_add]
      have := Nat.le_mul_of_pos_left ℓ he
      have := Nat.le_mul_of_pos_left (2 ^ d * ℓ) he
      omega
    _ ≤ _ := by gcongr; nlinarith only [h₁, h₂, h₃, Nat.mul_le_mul hd h₃]

theorem cheap_rows (d h e k ℓ t : ℕ) (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t)
    (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Input d h e k ℓ) (RowFmt (h + e) (Labels h ℓ d).width) rows 30 := by
  let A := Input d h e k ℓ
  let b i := (rowIndex h e i).1
  let j i := (rowIndex h e i).2
  let stub (x : A.obj) i := (x.2.1 (b i)).2 (j i)
  have wt := ht
  rw [Rows.overhead, width_labels] at wt
  have ha := input_bound (h := h) (e := e) t (show d ≤ t by omega) hw (show ℓ ≤ t by omega) hd
  have hc (i : ℕ) (hi : i ≤ t) : (Column (h + e) i).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 :=
    (column_width _ hi).trans (by gcongr; omega)
  have hb : (Format.vec (h + e) .bit).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_bit]
    exact Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  have hn : (Format.vec (h + e) (.vec d (.addr ℓ))).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have active : Cheap F (h + e) t A (.vec (h + e) .bit) (fun x i => (stub x i).1) 3 :=
    Cheap.project F ha hb (fun z => .inr (.inl (b z.1, .inr (j z.1, .inl z.2)))) (fun _ _ => rfl)
  have thick : Cheap F (h + e) t A (.vec (h + e) .bit) (fun x i => x.1 (b i)) 3 :=
    Cheap.project F ha hb (fun z => .inl (b z.1, z.2)) (fun _ _ => rfl)
  have label : Cheap F (h + e) t A (Column (h + e) ℓ) (fun x i => (x.2.1 (b i)).1) 3 :=
    Cheap.project F ha (hc ℓ (by omega)) (fun z => .inr (.inl (b z.1, .inl z.2))) (fun _ _ => rfl)
  have near : Cheap F (h + e) t A (Column (h + e) d) (fun x i => (stub x i).2.1) 3 :=
    Cheap.project F ha (hc d (by omega))
      (fun z => .inr (.inl (b z.1, .inr (j z.1, .inr (.inl z.2))))) (fun _ _ => rfl)
  have remote : Cheap F (h + e) t A (.vec (h + e) (.vec d (.addr ℓ))) (fun x i => x.2.2 (b i)) 3 :=
    Cheap.project F ha hn (fun z => .inr (.inr (b z.1, z.2))) (fun _ _ => rfl)
  have addr := (near.pair remote).zip.comp
    (Cheap.map (fun _ => _) (fun _ => read_one (d := d) F (.addr ℓ) (by omega) (by simp; omega) hd))
  have zero (i : ℕ) (hi : i ≤ t) : Cheap F (h + e) t A (Column (h + e) i) (fun _ _ => 0) 3 :=
    Cheap.const F ha (hc i hi) (fun _ => 0)
  have keys := cheap_keys (Labels h ℓ d) F (h + e) (show (Labels h ℓ d).width ≤ t by rw [width_labels]; omega)
  have block := Cheap.const F ha (hc h (by omega)) b
  have src := ((zero h (by omega)).pair (label.pair (zero d (by omega))).zip).zip.comp keys
  have item := (block.pair ((zero ℓ (by omega)).pair (zero d (by omega))).zip).zip.comp keys
  have dest := ((zero h (by omega)).pair (addr.pair near).zip).zip.comp keys
  exact (active.pair (thick.pair (src.pair (item.pair dest)))).mono (by decide)

theorem cheap_match (d h e k ℓ t : ℕ) (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t)
    (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Input d h e k ℓ) (.pair (.vec (h + e) .bit) (Perm (h + e)))
      (fun x => (rows x).control) 151 :=
  ((cheap_rows F d h e k ℓ t ht hw hd).comp ((Rows.cheap_control F _ _).widen ht)).mono (by decide)

end Unification.OmegaNetworks.Assembly.Match
end

/-! # Packing the exterior bits of a scheme by host and occurrence -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme

open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def owner (i : S.exposed r) : B S.m := i.val.1.1.1

abbrev fiber (i : B S.m) := {a : S.exposed r // S.owner r a = i}

def load (i : B S.m) := Fintype.card (S.fiber r i)

def Fits (V k : ℕ) : Prop :=
  (∑ i, max 1 (S.load r i)) ≤ V ∧ ∀ i, S.load r i ≤ 2 ^ k

def spanRows := S.h + S.k + S.e

def hostSpan : B S.m × B S.spanRows ≃ S.Span :=
  ((Equiv.refl _).prodCongr
    ((Match.rowIndex (S.h + S.k) S.e).trans
      ((Match.rowIndex S.h S.k).prodCongr (.refl _)))).trans (Equiv.prodAssoc _ _ _).symm

def spanIndex (p : S.Span) := (S.hostSpan.symm p).2

@[simp] theorem hostSpan_owner (i : B S.m) (t : B S.spanRows) : (S.hostSpan (i, t)).1.1 = i := rfl

@[simp] theorem spanIndex_hostSpan (i : B S.m) (t : B S.spanRows) :
    S.spanIndex (S.hostSpan (i, t)) = t := by rw [spanIndex, Equiv.symm_apply_apply]

@[simp] theorem hostSpan_spanIndex (p : S.Span) : S.hostSpan (p.1.1, S.spanIndex p) = p :=
  S.hostSpan.apply_symm_apply p

def extent (i : B S.m) (t : B S.spanRows) :=
  let p := S.hostSpan (i, t)
  if S.peer r p = none then S.width r p else 0

private def localBits (i : B S.m) : S.fiber r i ≃ Σ t, Fin (S.extent r i t) := by
  have he (a : S.fiber r i) : S.hostSpan (i, S.spanIndex a.val.val.1) = a.val.val.1 :=
    (congrArg (fun z => S.hostSpan (z, S.spanIndex a.val.val.1)) a.2.symm).trans
      (S.hostSpan_spanIndex _)
  let f : S.fiber r i → Σ t, Fin (S.extent r i t) := fun a =>
    ⟨S.spanIndex a.val.val.1, a.val.val.2.val, by
      unfold extent
      rw [he]
      simp only [a.val.property, ite_true]
      exact a.val.val.2.isLt⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b heq
    have h₁ : S.spanIndex a.val.val.1 = S.spanIndex b.val.val.1 := congrArg Sigma.fst heq
    have h₂ : a.val.val.2.val = b.val.val.2.val := congrArg (fun i => i.2.val) heq
    have h₃ : a.val.val.1 = b.val.val.1 := by rw [← he a, ← he b, h₁]
    exact Subtype.ext (Subtype.ext (Sigma.ext h₃ ((Fin.heq_ext_iff (congrArg _ h₃)).mpr h₂)))
  · rintro ⟨t, b⟩
    let u := S.hostSpan (i, t)
    have hb : b.val < if S.peer r u = none then S.width r u else 0 := b.isLt
    split at hb
    swap
    · omega
    rename_i hu
    let p : S.fiber r i := ⟨⟨⟨u, ⟨b.val, hb⟩⟩, hu⟩, rfl⟩
    have hp : (f p).1 = t := S.spanIndex_hostSpan _ _
    exact ⟨p, Sigma.ext hp ((Fin.heq_ext_iff (congrArg _ hp)).mpr rfl)⟩

theorem load_eq (i : B S.m) : S.load r i = ∑ j, S.extent r i j := by
  unfold load
  rw [Fintype.card_congr (S.localBits r i), Fintype.card_sigma]
  simp

/-- Order within one host is lexicographic by block, station, span
and offset within the span. -/
def serial (i : B S.m) : S.fiber r i ≃ Fin (S.load r i) :=
  (S.localBits r i).trans (finSigmaFinEquiv.trans (finCongr (S.load_eq r i).symm))

variable {V k : ℕ} (h : S.Fits r V k)

def payload : Payload S.m V k := ⟨S.load r, h.1, h.2⟩

def index : S.exposed r ≃ (S.payload r h).Bit :=
  (Equiv.sigmaFiberEquiv (S.owner r)).symm.trans (Equiv.sigmaCongrRight (S.serial r))

def start (i : B S.m) (t : B S.spanRows) := ∑ j with j < t, S.extent r i j

private theorem strict_sum {n : ℕ} (f : Fin n → ℕ) (b : Fin n) :
    (∑ i : Fin b.val, f (i.castLE b.isLt.le)) = ∑ i with i < b, f i := by
  let e : Fin b.val ≃ {i // i < b} :=
    { toFun := fun i => ⟨i.castLE b.isLt.le, i.isLt⟩
      invFun := fun i => ⟨i.val.val, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_subtype (p := (· < b)) _ Finset.mem_filter_univ]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem index_val (a : S.exposed r) :
    (S.index r h a).2.val = S.start r (S.owner r a) (S.spanIndex a.val.1) + a.val.2.val := by
  let i := S.owner r a
  let q := S.localBits r i ⟨a, rfl⟩
  change (finSigmaFinEquiv q).val = _
  rw [finSigmaFinEquiv_apply, strict_sum]
  rfl

def wire : S.exposed r ↪ Fmt.Port S.m V k :=
  (S.index r h).toEmbedding.trans (S.payload r h).wire

def store (x : S.exposed r → Bool) : (Fmt.payload S.m V k).obj :=
  (S.payload r h).store (x ∘ (S.index r h).symm)

@[simp] theorem read_store (x : S.exposed r → Bool) (i : S.exposed r) :
    S.store r h x (S.wire r h i) = x i := by
  simp [store, wire]

theorem store_unique (x : S.exposed r → Bool) (y : (Fmt.payload S.m V k).obj)
    (hx : ∀ i, y (S.wire r h i) = x i) (hy : ∀ i ∉ Set.range (S.wire r h), y i = false) :
    y = S.store r h x := by
  apply Payload.store_unique
  · intro i
    simpa [wire] using hx ((S.index r h).symm i)
  · intro i hi
    exact hy i fun ⟨j, hj⟩ => hi ⟨S.index r h j, hj⟩

end Unification.OmegaNetworks.Assembly.Scheme
end

/-!
# Matching reciprocal neighbor names

Sort by the unordered pair of names and return the other row with
that key. A row naming its own host stays fixed, so self-contacts
may have arbitrary multiplicity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring

private abbrev Names (m : ℕ) := Format.pair (.addr m) (.addr m)

private def sorted {m : ℕ} (z : B m × B m) := if z.1 < z.2 then z else z.swap

private theorem sorted_swap {m : ℕ} (a b : B m) : sorted (a, b) = sorted (b, a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [sorted, h, not_lt.mpr h.le]
  · rfl
  · simp [sorted, h, not_lt.mpr h.le]

private theorem cheap_sorted (F : Type) [Field F] {m t : ℕ} (hm : m ≤ t) :
    Cheap F 0 t (Names m) (Names m) sorted 12 := by
  have lt : Cheap F 0 t (Names m) .bit (fun z => decide (z.1 < z.2)) 3 := by
    refine ⟨_, numeric_lt F m, ?_⟩
    simp only [Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    ring_nf
    omega
  have hw : (Names m).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [Names]; ring_nf; omega
  have a := Cheap.id F hw
  have l := (a.pair lt).comp ((cheap_select F m).widen hm)
  have r := ((a.snd.pair a.fst).pair lt).comp ((cheap_select F m).widen hm)
  convert (l.pair r).mono (d := 12) (by decide) using 1
  funext z
  obtain ⟨x, y⟩ := z
  by_cases he : x < y <;> simp [sorted, he]

variable {j m : ℕ} (host p : B j → B m)

private def keys := (Names m).keys (fun i => sorted (host i, p i))

private def neighbor (i : B j) :=
  if host i = p i then i else other (keys host p) i

private theorem reverse_eq
    (h : ∀ i, p i ≠ host i → ∃! l, p i = host l ∧ p l = host i)
    (i l : B j) (hi : p i ≠ host i) (hl : p i = host l ∧ p l = host i) :
    neighbor host p i = l := by
  have hn : l ≠ i := fun he => hi (he ▸ hl.1)
  have he : keys host p l = keys host p i := by
    unfold keys Format.keys
    simp only [Function.comp_apply, ← hl.1, hl.2, sorted_swap]
  rw [neighbor, ite_eq_right hi.symm]
  let t := other (keys host p) i
  obtain ⟨ht, hne⟩ := other_spec (keys host p) i
  have hti : t ≠ i := hne l he hn
  have hh : sorted (host t, p t) = sorted (host i, p i) := (Names m).serial.injective ht
  have hk : (host t = host i ∧ p t = p i) ∨ (p i = host t ∧ p t = host i) := by
    unfold sorted at hh
    split_ifs at hh <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hh <;> tauto
  rcases hk with hk | hk
  · have hn' : p l ≠ host l := by rw [hl.2, ← hl.1]; exact hi.symm
    exact (hti ((h l hn').unique ⟨hl.2.trans hk.1.symm, hk.2.trans hl.1⟩ ⟨hl.2, hl.1⟩)).elim
  · exact (h i hi).unique hk hl

theorem contacts (F : Type) [Field F] (j m : ℕ) (host : B j → B m) :
    ∃ f : (B j → B m) → B j → B j,
      Cheap F j (j + 3 * m + 1) (.vec j (.addr m)) (Perm j) f 200 ∧
      ∀ p, (∀ i, p i ≠ host i → ∃! l, p i = host l ∧ p l = host i) →
        Function.Bijective (f p) ∧ ∀ i, host (f p i) = p i := by
  refine ⟨neighbor host, ?_, fun p h => ?_⟩
  · let t := j + 3 * m + 1
    have hm : m ≤ t := by omega
    have hj : j ≤ t := by omega
    have hw : j + (Names m).width ≤ t := by simp [Names]; omega
    have a := column_width j hm
    have pair := ((Cheap.const F a a host).pair (Cheap.id F a)).zip
    have sort := pair.comp (Cheap.map _ (fun _ => cheap_sorted F hm))
    have key := sort.comp (cheap_keys (Names m) F j (k := t) (by omega))
    have peer := key.comp ((cheap_other F j _).widen hw)
    have eq := pair.comp (Cheap.map _ (fun _ => cheap_eq F hm))
    have self := Cheap.const F a (column_width j hj) id
    have pick := (((self.pair peer).zip.pair eq).zip.comp (Cheap.map _ (fun _ => (cheap_select F j).widen hj)))
    convert pick.mono (d := 200) (by decide) using 1
    funext p i
    simp [neighbor, keys]
  · have both (i : B j) : neighbor host p (neighbor host p i) = i ∧
        host (neighbor host p i) = p i := by
      by_cases he : p i = host i
      · have hi : neighbor host p i = i := ite_eq_left he.symm
        rw [hi, hi]
        exact ⟨rfl, he.symm⟩
      · obtain ⟨l, hl, _⟩ := h i he
        have hn : p l ≠ host l := by rw [hl.2, ← hl.1]; exact Ne.symm he
        rw [reverse_eq host p h i l he hl]
        exact ⟨reverse_eq host p h l i hn ⟨hl.2, hl.1⟩, hl.1.symm⟩
    exact ⟨Function.Involutive.bijective (fun i => (both i).1), fun i => (both i).2⟩

end Unification.OmegaNetworks.Assembly
end

/-!
# Exchanging full block records across a variable host

Long names are routed only once per incident neighbor, independently
of the number of blocks carried by a record. Empty neighbor entries
name their own host. They need not be distinct.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u v n m d : ℕ} {L : Set (Table F)}
  {I : Type*} (A : Format)

abbrev Fmt.bank (m d : ℕ) (A : Format) := Format.vec m (.pair (.vec d (.addr m)) A)

namespace Fmt

def Reciprocal (x : (bank m d A).obj) := ∀ i j, (x i).1 j ≠ i →
  ∃! l, (x ((x i).1 j)).1 l = i

def gather (x : (bank m d A).obj) (i : B m) (j : B d) := (x ((x i).1 j)).2

end Fmt

private abbrev Col (m d : ℕ) := Format.vec (m + d) (.addr m)
private abbrev Vec (m d : ℕ) (A : Format) := Format.vec (m + d) A

private def targets (x : (Fmt.bank m d A).obj) (j : B (m + d)) :=
  (x (Match.rowIndex m d j).1).1 (Match.rowIndex m d j).2

private def hosts (m d : ℕ) (j : B (m + d)) := (Match.rowIndex m d j).1

private theorem reciprocal_edges (x : (Fmt.bank m d A).obj) (h : Fmt.Reciprocal A x)
    (i : B (m + d)) (hi : targets A x i ≠ hosts m d i) :
    ∃! l, targets A x i = hosts m d l ∧ targets A x l = hosts m d i := by
  let e := Match.rowIndex m d
  obtain ⟨t, ht, hu⟩ := h (e i).1 (e i).2 hi
  refine ⟨e.symm (targets A x i, t), ?_, fun j hj => ?_⟩
  · simpa only [targets, hosts, e, Equiv.apply_symm_apply, true_and] using ht
  · apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext hj.1.symm (hu _ ?_)
    change (x (targets A x i)).1 (e j).2 = (e i).1
    rw [hj.1]
    exact hj.2

private theorem packets (hu : 3 ≤ u) (f : (Col m d).obj → (Perm (m + d)).obj)
    (hf : Circuit F (Col m d) (Perm (m + d)) f n) :
    Map F u L (Fmt.bank m d A) (exchangeIn A (m + d))
      (fun x => (f (targets A x), fun j => (x (hosts m d j)).2))
      (4 * (7 * (Fmt.bank m d A).width + 2 * ((Col m d).width + (Vec m d A).width) + n)) := by
  let X := Fmt.bank m d A
  have select : Circuit F X (Col m d) (targets A) (X.width + 2 * (Col m d).width) :=
    Circuit.project (fun p => let q := Match.rowIndex m d p.1; (q.1, .inl (q.2, p.2))) (fun _ _ => rfl)
  have data : Circuit F X (Vec m d A) (fun x j => (x (hosts m d j)).2)
      (X.width + 2 * (Vec m d A).width) :=
    Circuit.project (fun p => (hosts m d p.1, .inr p.2)) (fun _ _ => rfl)
  exact (Map.circuit hu ((select.comp hf).pair data)).mono (by unfold X; omega)

def gatherCost (m d v n : ℕ) :=
  4 * n + 4 * (2 ^ (m + d) * (100 + (m + d + 3 * m + 1)) ^ 200) + 1100 * 2 ^ (m + d) * (m + d + v + 1)

theorem gather_neighbors (hu : 3 ≤ u) (ht : Access F u L (m + d) v n) (ha : A.width ≤ v)
    (X : I → (Fmt.bank m d A).obj) (hx : ∀ i, Fmt.Reciprocal A (X i)) :
    Computes F u L (Fmt.bank m d A) (.vec m (.vec d A)) X (fun i => Fmt.gather A (X i))
      (fun _ => 1) (gatherCost m d v n) := by
  obtain ⟨f, ⟨c, hf, hc⟩, he⟩ := contacts F (m + d) m (hosts m d)
  let out := Format.vec m (.vec d A)
  have post : Map F u L (exchangeOut A (m + d)) out
      (fun x i j => x ((Match.rowIndex m d).symm (i, j)))
      (4 * ((Vec m d A).width + 2 * out.width)) :=
    Map.circuit hu (Circuit.project (fun z => ((Match.rowIndex m d).symm (z.1, z.2.1), z.2.2))
      fun _ _ => rfl)
  have pre := packets (L := L) A hu f hf
  have k := pre.then_kernel (ht A ha)
  let y i j := (X i (targets A (X i) j)).2
  have relay : Computes F u L (Fmt.bank m d A) (exchangeOut A (m + d))
      X y (fun _ => 1) _ := ⟨_, k, fun i z => by
        obtain ⟨hh, hh'⟩ := he _ (reciprocal_edges A (X i) (hx i))
        have hy : (fun j => (X i (hosts m d j)).2) ∘ f (targets A (X i)) = y i :=
          funext fun j => congrArg (fun l => (X i l).2) (hh' j)
        simp only [exchange, hh, true_and, hy, eq_comm]⟩
  have h := relay.comp (Computes.of_map (x := y) post (y := fun i => Fmt.gather A (X i)) (by
    intro i; funext j l
    simp only [y, targets, Fmt.gather, Equiv.apply_symm_apply]))
  simp only [mul_one] at h
  refine h.mono ?_
  have hc' : c ≤ 2 ^ (m + d) * (100 + (m + d + 3 * m + 1)) ^ 200 :=
    (Nat.le_add_left _ _).trans hc
  have hv : 2 ^ m * A.width ≤ 2 ^ (m + d) * v :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)) ha
  have ha' := Nat.mul_le_mul_left (2 ^ (m + d)) ha
  simp only [out, Fmt.bank, Col, Vec, Format.width_vec, Format.width_pair, Format.width_addr,
    gatherCost, mul_add, ← mul_assoc, ← pow_add]
  simp only [mul_assoc]
  omega

end Unification.OmegaNetworks.Assembly
end

/-!
# Closed neighborhoods of a reciprocal host graph

A walk may stay put at any step. A fixed dictionary enumerates all
walk instructions. At each center keep the first occurrence of each
destination and replace every repeated occurrence by the center.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Neighborhood
open Coloring

abbrev Rows (m d : ℕ) := Format.vec m (.vec d (.addr m))

variable {m d : ℕ} (g : B m → B d → B m)

def Reach : ℕ → B m → B m → Prop
  | 0, x, y => x = y
  | r + 1, x, y => ∃ z, (z = x ∨ ∃ i, g x i = z) ∧ Reach r z y

theorem Reach.refl (r : ℕ) (x : B m) : Reach g r x x := by
  induction r with
  | zero => rfl
  | succ r ih => exact ⟨x, Or.inl rfl, ih⟩

variable {g} {r : ℕ} {x y z : B m}

theorem Reach.tail (h : Reach g r x y) (he : z = y ∨ ∃ i, g y i = z) :
    Reach g (r + 1) x z := by
  induction r generalizing x with
  | zero =>
    change x = y at h
    subst x
    exact ⟨z, he, rfl⟩
  | succ r ih =>
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, ih h⟩

theorem Reach.symm (h : Reach g r x y) (hg : ∀ i j, g i j ≠ i → ∃ l, g (g i j) l = i) :
    Reach g r y x := by
  induction r generalizing x with
  | zero => exact Eq.symm h
  | succ r ih =>
    obtain ⟨a, ha, h⟩ := h
    apply (ih h).tail
    by_cases he : a = x
    · exact .inl he.symm
    · obtain ⟨i, rfl⟩ := ha.resolve_left he
      exact .inr (hg _ _ he)

def Walk (d : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => Option (B d) × Walk d r

instance walkFinite (d : ℕ) : (r : ℕ) → Fintype (Walk d r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 =>
    let _ := walkFinite d r
    inferInstanceAs (Fintype (Option (B d) × Walk d r))

private def stay (d : ℕ) : (r : ℕ) → Walk d r
  | 0 => ()
  | r + 1 => (none, stay d r)

instance (d r : ℕ) : Nonempty (Walk d r) := ⟨stay d r⟩

private theorem walk_card (d r : ℕ) : Fintype.card (Walk d r) ≤ 2 ^ ((d + 1) * r) := by
  induction r with
  | zero => exact (Fintype.card_unit).le
  | succ r ih =>
    change Fintype.card (Option (B d) × Walk d r) ≤ _
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.mul_succ, pow_add,
      Nat.mul_comm (2 ^ ((d + 1) * r))]
    apply Nat.mul_le_mul _ ih
    rw [pow_succ]
    have := Nat.two_pow_pos d
    omega

private def code (d r : ℕ) : Walk d r ↪ B ((d + 1) * r) :=
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (walk_card d r))
  e.trans (Equiv.swap (e (stay d r)) 0).toEmbedding

def path (d r : ℕ) := Function.invFun (code d r)

def run (g : B m → B d → B m) : (r : ℕ) → Walk d r → B m → B m
  | 0, _, x => x
  | r + 1, w, x => run g r w.2 (w.1.elim x (g x))

theorem path_surjective (d r : ℕ) : Function.Surjective (path d r) :=
  fun w => ⟨code d r w, Function.leftInverse_invFun (code d r).injective w⟩

def walks (r : ℕ) (g : B m → B d → B m) (x : B m) (i : B ((d + 1) * r)) :=
  run g r (path d r i) x

private theorem reach_iff : Reach g r x y ↔ ∃ w, run g r w x = y := by
  induction r generalizing x with
  | zero => exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  | succ r ih =>
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨w, hw⟩ := ih.mp h
      rcases ha with rfl | ⟨i, rfl⟩
      · exact ⟨(none, w), hw⟩
      · exact ⟨(some i, w), hw⟩
    · rintro ⟨⟨_|i, w⟩, hw⟩
      · exact ⟨x, Or.inl rfl, ih.mpr ⟨w, hw⟩⟩
      · exact ⟨g x i, Or.inr ⟨i, rfl⟩, ih.mpr ⟨w, hw⟩⟩

def dedup {q : ℕ} (x : B m) (a : B q → B m) (i : B q) :=
  if groupFirst a i = i then a i else x

def expand (r : ℕ) (g : B m → B d → B m) (x : B m) : B ((d + 1) * r) → B m :=
  dedup x (fun i => run g r (path d r i) x)

theorem origin : expand r g x 0 = x := by
  have hc : code d r (stay d r) = 0 := Equiv.swap_apply_left _ _
  have he : path d r 0 = stay d r := by
    rw [← hc]
    exact Function.leftInverse_invFun (code d r).injective _
  have hx (n : ℕ) : run g n (stay d n) x = x := by
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  simp only [expand, dedup, he, hx, ite_self]

theorem mem : (∃ i, expand r g x i = y) ↔ Reach g r x y := by
  let a i := run g r (path d r i) x
  constructor
  · rintro ⟨i, rfl⟩
    unfold expand dedup
    split
    · exact reach_iff.mpr ⟨_, rfl⟩
    · exact Reach.refl _ _ _
  · intro h
    obtain ⟨w, hw⟩ := reach_iff.mp h
    let i := code d r w
    have hi : a i = y := by
      unfold a path i
      rw [Function.leftInverse_invFun (code d r).injective]
      exact hw
    let j := groupFirst a i
    have hj : a j = a i := (first_spec a i).1
    have hfix : groupFirst a j = j := le_antisymm ((first_spec a j).2 j rfl)
      ((first_spec a i).2 _ ((first_spec a j).1.trans hj))
    exact ⟨j, (ite_eq_left hfix).trans (hj.trans hi)⟩

theorem unique {i j : B ((d + 1) * r)} (hi : expand r g x i = y) (hj : expand r g x j = y)
    (hy : y ≠ x) : i = j := by
  let a i := run g r (path d r i) x
  have least (t : B ((d + 1) * r)) (ht : expand r g x t = y) :
      a t = y ∧ ∀ v, a v = y → t ≤ v := by
    change (if groupFirst a t = t then a t else x) = y at ht
    split at ht
    next h => exact ⟨ht, fun v hv => h ▸ (first_spec a t).2 v (hv.trans ht.symm)⟩
    next => exact (hy ht.symm).elim
  exact le_antisymm ((least i hi).2 j (least j hj).1) ((least j hj).2 i (least i hi).1)

theorem reciprocal {A D : Format} {a : (Fmt.bank m d A).obj} (ha : Fmt.Reciprocal A a)
    (r : ℕ) (b : B m → D.obj) :
    Fmt.Reciprocal D (fun i => (expand r (fun j => (a j).1) i, b i)) := by
  intro i j h
  let g k := (a k).1
  have he : Reach g r i (expand r g i j) := mem.mp ⟨j, rfl⟩
  obtain ⟨l, hl⟩ := mem.mpr (he.symm fun i j h => (ha i j h).exists)
  exact ⟨l, hl, fun k hk => unique hk hl (Ne.symm h)⟩

end Unification.OmegaNetworks.Assembly.Neighborhood
end
