-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceCanonical

open Unification.OmegaNetworks.Compression.Rounds

section
/-! # Matching by source and occurrence rank -/

namespace Unification.OmegaNetworks.Compression.Coloring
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
end Unification.OmegaNetworks.Compression.Coloring
end

section
/-! # Counting eligible rows by source -/

namespace Unification.OmegaNetworks.Compression.Coloring.Rows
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

end Unification.OmegaNetworks.Compression.Coloring.Rows
end

section
/-! # A local array encoding the outgoing units of a single source tag -/

namespace Unification.OmegaNetworks.Compression.Coloring.Rows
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
end Unification.OmegaNetworks.Compression.Coloring.Rows
end

/-! # Whole-item matching by an ordered list of friends -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring.Rows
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

end Unification.OmegaNetworks.Compression.Coloring.Rows
end

section
/-! # Transferring the array matching bound to one source colony -/

namespace Unification.OmegaNetworks.Compression.Coloring.Rows.Represents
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

end Unification.OmegaNetworks.Compression.Coloring.Rows.Represents
end

section
/-!
# Occurrence ranks by stable sorting and pointer doubling

In sorted order, each position points to its predecessor with the same
key, or to itself at a boundary. After doubling `h` times all pointers
give the start of their run.
-/

namespace Unification.OmegaNetworks.Compression.Coloring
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

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-! # Sorting the two sides of a matching by source, then item or bin -/

namespace Unification.OmegaNetworks.Compression.Coloring.Rows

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

end Unification.OmegaNetworks.Compression.Coloring.Rows
end

section
/-! # Circuits computing one rank per row with no factor for alphabet size -/

namespace Unification.OmegaNetworks.Compression.Coloring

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

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-! # First, last and other occurrences of a key -/

namespace Unification.OmegaNetworks.Compression.Coloring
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

end Unification.OmegaNetworks.Compression.Coloring
end

/-! # Treating a tuple of fixed-width fields as one comparison key -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring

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

end Unification.OmegaNetworks.Compression.Coloring
end

/-!
# Matching rows at equal rank

The first key distinguishes the two colors. The second key erases the
color and adds its within-color rank. Every active fiber of that key
contains at most one row of each color. Comparing two group counts
then tests that a thin item lies entirely in one thick bin.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring.Rows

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

end Unification.OmegaNetworks.Compression.Coloring.Rows
end

section
/-!
# Bounded-fan-in costs for ordered matching

Use two rank comparisons per row. The costs depend polynomially on
the address and label widths and linearly on the padded array length.
They do not depend on the number of distinct keys or the item size.
-/

namespace Unification.OmegaNetworks.Compression.Coloring.Rows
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

end Unification.OmegaNetworks.Compression.Coloring.Rows
end

/-! # Returning the matching mask and mate addresses in the original order -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring.Rows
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

end Unification.OmegaNetworks.Compression.Coloring.Rows
end

/-!
# The matching decoded from the row circuit

The selected mask is constant on each thin item. On this mask the friend
pointer gives a distinct thick mate, with common destination for the item.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring.Rows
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

end Unification.OmegaNetworks.Compression.Coloring.Rows
end

section
/-!
# Reading a matching in either direction

The friend address is an involution even for an unused row. Looking
up the mask at that address therefore identifies all used thick units.
-/

namespace Unification.OmegaNetworks.Compression.Coloring.Rows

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

end Unification.OmegaNetworks.Compression.Coloring.Rows
end
