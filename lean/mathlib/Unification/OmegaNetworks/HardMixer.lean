-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardChannels
import Unification.OmegaNetworks.HardChecks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Joining a controller to its data path

The controller may have a weighted sum of possible outputs. Contract
only its command block against the transfer operation. New metadata
and transferred payload remain available for the next stage.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Kernel

open Coloring
open scoped Classical
variable {F : Type} [Field F] {u m n : ℕ} {L : Set (Table F)}
  {X Y C A B : Format}

/-- Feed the command block across, without copying either payload. -/
theorem with_channels [Fintype C.obj] {f : X.obj → (Y.pair C).obj → F}
    {g : (C.pair A).obj → B.obj → F} (hf : Kernel F u L X (.pair Y C) f n)
    (hg : Kernel F u L (.pair C A) B g m) :
    Kernel F u L (.pair X A) (.pair Y B)
      (fun x y => ∑ t, f x.1 (y.1, t) * g (t, x.2) y.2) (n + m) := by
  let a := word A.width
  let b := word B.width
  let c := word C.width
  let x := word X.width
  let y := word Y.width
  obtain ⟨s, hs, hf⟩ := hf x (.pair y c) (names X) ((names Y).sumCongr (names C))
  obtain ⟨t, ht, hg⟩ := hg (.pair c a) b ((names C).sumCongr (names A)) (names B)
  let pre := (Rewire.assoc x a c).comp ((Rewire.id x).par (Rewire.swap a c))
  let post := ((Rewire.assoc y b c).comp ((Rewire.id y).par (Rewire.swap b c))).comp
    (Rewire.assoc' y c b)
  have h := (((hf.par hg).pre pre).post post).trace
  apply of_layout (a := .pair x a) (b := .pair y b) ((names X).sumCongr (names A))
    ((names Y).sumCongr (names B))
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  convert h using 1
  funext i j
  exact ((view C (names C)).sum_comp (fun w =>
    f (view X (names X) i.1) (view Y (names Y) j.1, w) *
      g (w, view A (names A) i.2) (view B (names B) j.2))).symm

end Unification.OmegaNetworks.Assembly.Kernel
end

/-!
# Computing loads from local span widths

No exterior bit identifier or global neighbor name enters a count.
The two ends of a loop both contribute to the internal degree.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring Packing
open scoped Classical

variable {F T : Type} {m d k e : ℕ}

def Pattern.volume (P : Pattern F d k e) (inside : Bool) :=
  ∑ i, if (P.peer 0 i).isSome = inside then P.width 0 i else 0

namespace Scheme
variable (S : Scheme F) (r : S.format.obj)

private theorem by_span (v : B S.m) (c : B S.h) (inside : Bool) :
    ∑ q : S.Pin r, (if q.1.1 = (v, c, 0) ∧ (S.peer r q.1).isSome = inside then 1 else 0) =
      (S.decode ((r v).2 c)).volume inside := by
  change (∑ q : Σ p : S.Span, Fin (S.width r p), _) = _
  rw [Fintype.sum_sigma]
  change (∑ p : S.Span, ∑ _ : Fin (S.width r p),
    if p.1 = (v, c, 0) ∧ (S.peer r p).isSome = inside then (1 : ℕ) else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single ((v, c, 0) : S.Vtx)]
  · unfold Pattern.volume
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [peer, Option.isSome_map, true_and]
    rfl
  · intro i hi
    simp [hi]

namespace Posting
variable [Field F] {S r} {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {G : HostNet F L h u} (p : S.Posting r G) (v : G.V × Cell h)

def atBlock := S.decode ((r (p.host v.1)).2 (p.block v.2))

private theorem end_at (t : G.diagram.End) :
    (p.toSeating.ends t).1.1 = (p.host v.1, p.block v.2, 0) ↔ G.units.place (G.diagram.station t) = v := by
  obtain ⟨⟨w, i⟩, rfl⟩ := G.diagram.portEquiv.surjective t
  rw [p.toSeating.ends_at, Diagram.station_port]
  change p.vertex w = _ ↔ _
  rw [p.vertex_eq]
  simp only [Prod.mk.injEq, p.host.injective.eq_iff, p.block.injective.eq_iff, and_true]
  exact Prod.ext_iff.symm

private theorem tabs (i : G.diagram.E) :
    (S.peer r (p.toSeating.ends (.inl (.inr i))).1).isSome = true ∧
    (S.peer r (p.toSeating.ends (.inr (.inr i))).1).isSome = true := by
  rw [(p.internal i).1, (p.proper _ _ (p.internal i).1).1]
  exact ⟨rfl, rfl⟩

theorem internal_volume : (p.atBlock v).volume true = degree G.pair v * u := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.false_eq_true, and_false, ite_false, Finset.sum_const_zero, zero_add, and_true, p.end_at]
  rw [← degree_bundle G.pair u v, degree_sum, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv G.units.bits _ _ fun i => ?_
  change (if G.units.place (G.diagram.source i) = v then 1 else 0) +
    (if G.units.place (G.diagram.target i) = v then 1 else 0) = _
  rw [G.units.left, G.units.right]
  unfold arityCost HostNet.pair
  congr

theorem exterior_volume : (p.atBlock v).volume false = G.tetherLoad v := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.true_eq_false, and_false, ite_false, Finset.sum_const_zero, add_zero, and_true, p.end_at]
  unfold HostNet.tetherLoad Packing.exterior
  simp only [Fintype.card_subtype, Finset.card_filter]
  congr

end Posting
end Scheme
end Unification.OmegaNetworks.Assembly
end

/-!
# A weighted stage controller and an independent payload transfer

The controller never reads exterior bits. It writes the new state
and commands, charges the scalar factors, and rejects spare selector
words. Only legal commands need to specify a transfer.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Encoding
open Coloring Transcript
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I J : Type v}
  {G : I → Diagram F x y} {H : J → Diagram F x y}
  (E : Encoding G) (D : Encoding H) {C T : Format} {u m n : ℕ} {L : Set (Table F)}

abbrev info (i : I) : E.control.obj := (E.rows i, E.data i)

def body (i : I) (a : Val x) (b : Val y) : E.payload.obj := (E.frame i a b).2

variable (R : Selected E.snapshot D.snapshot C)

/-- A shared port between the controller and payload check carries
exactly one command record per branch. -/
theorem transfer (hu : 3 ≤ u) (cmd : ∀ i, R.choice i → T.obj)
    {f : (E.control.pair C).obj → (D.control.pair T).obj → F}
    (hk : Kernel F u L (.pair E.control C) (.pair D.control T) f m)
    (he : ∀ i c y, f (E.info i, c) y = ((R.index i).read c).elim 0 fun j =>
      if (D.info (R.next i j), cmd i j) = y then R.scalar i j else 0)
    {g : (T.pair E.payload).obj → D.payload.obj → F}
    (hg : Kernel F u L (.pair T E.payload) D.payload g n)
    (hv : ∀ i j a b y, g (cmd i j, E.body i a b) y =
      if D.body (R.next i j) a b = y then 1 else 0) :
    Transforms F u L E.snapshot D.snapshot (m + 4 * C.width + n) := by
  let _ := Fintype.ofFinite C.obj
  let _ := Fintype.ofFinite T.obj
  have h := (Kernel.sum_hidden hu hk).with_channels hg
  refine ⟨_, h, fun i => ⟨R.choice i, inferInstance, R.next i, R.scalar i, R.expands i, ?_⟩⟩
  rintro a b ⟨z, w⟩
  change I at i
  let _ := R.finite i
  change (∑ t, (∑ c, f (E.info i, c) (z, t)) * g (t, E.body i a b) w) = _
  have hs (t : T.obj) : (∑ c, f (E.info i, c) (z, t)) =
      ∑ j, if (D.info (R.next i j), cmd i j) = (z, t) then R.scalar i j else 0 :=
    (Finset.sum_congr rfl fun c _ => he i c (z, t)).trans ((R.index i).sum _)
  simp only [hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = @ite F ((D.info (R.next i j), D.body (R.next i j) a b) = (z, w))
    (Classical.propDecidable _) (R.scalar i j) 0
  by_cases e : D.info (R.next i j) = z
  · simp only [Prod.mk.injEq, e, true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [hv i j a b w, mul_ite, mul_one, mul_zero]
  · simp only [Prod.mk.injEq, e, false_and, ite_false, zero_mul, Finset.sum_const_zero]

/-- A partially specified computation is enough. On a rejected selector
there is no constraint on its output, since its weight is zero. -/
theorem transfer_of_computes (hu : 3 ≤ u) (cmd : ∀ i, R.choice i → T.obj)
    (out : I × C.obj → (D.control.pair T).obj)
    (ho : ∀ i j, out (i, (R.index i).write j) = (D.info (R.next i j), cmd i j))
    (h : Computes F u L (.pair E.control C) (.pair D.control T)
      (fun z => (E.info z.1, z.2)) out (fun z => ((R.index z.1).read z.2).elim 0 (R.scalar z.1)) m)
    {g : (T.pair E.payload).obj → D.payload.obj → F}
    (hg : Kernel F u L (.pair T E.payload) D.payload g n)
    (hv : ∀ i j a b y, g (cmd i j, E.body i a b) y =
      if D.body (R.next i j) a b = y then 1 else 0) :
    Transforms F u L E.snapshot D.snapshot (m + 4 * C.width + n) := by
  obtain ⟨f, hf, he⟩ := h
  refine E.transfer D R hu cmd hf ?_ hg hv
  intro i c y
  have h := he (i, c) y
  cases e : (R.index i).read c with
  | none => simp only [e, Option.elim_none, ite_self] at h ⊢; exact h
  | some j =>
    have ho' := ho i j
    rw [← ((R.index i).valid _ _).mp e] at ho'
    simp only [ho', e, Option.elim_some] at h
    exact h

end Unification.OmegaNetworks.Assembly.Encoding
end

/-!
# A weighted scalar-withdrawal stage

One common short table is used at every occurrence. Physical labels,
the supplemental record, and all external bits pass through unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I : Type v} {u n : ℕ} {L : Set (Table F)}

theorem Transforms.of_action {X Y : Snapshot.{v} F x y} (q : X.state → Y.state)
    (c : X.state → F) (f : X.port.obj → Y.port.obj) (w : X.port.obj → F)
    (h : Action F u L X.port Y.port f w n)
    (he : ∀ i a b, X.eval i a b = c i * Y.eval (q i) a b)
    (hf : ∀ i a b, f (X.encode i a b) = Y.encode (q i) a b)
    (hw : ∀ i a b, w (X.encode i a b) = c i) : Transforms F u L X Y n := by
  refine ⟨_, h, fun i => ⟨Unit, inferInstance, fun _ => q i, fun _ => c i, ?_, ?_⟩⟩
  · intro a b
    simp only [he, Fintype.sum_unique]
  · intro a b t
    simp only [hf, hw, Fintype.sum_unique]

namespace Encoding
variable {G : I → Diagram F x y} (E : Encoding G)

abbrev sweep : Encoding (fun i => (G i).sweep) :=
  { E with scheme := E.scheme.sweep, presents := fun i => (E.presents i).sweep }

def sweepTable := weightTable (A := .addr E.scheme.ℓ) (D := .addr E.scheme.ℓ) id E.scheme.scalar

def sweepCost := updateCost E.scheme.m E.scheme.d E.scheme.h (.addr E.scheme.ℓ) (.addr E.scheme.ℓ) +
  4 * E.extra.width + 4 * E.payload.width

theorem sweep_stage (hu : 3 ≤ u) (hw : 2 * E.scheme.ℓ ≤ u) (hl : E.sweepTable ∈ L) :
    Transforms F u L E.snapshot E.sweep.snapshot E.sweepCost := by
  let A := Format.addr E.scheme.ℓ
  have h := update (m := E.scheme.m) (d := E.scheme.d) (h := E.scheme.h)
    (A := A) (D := A) id E.scheme.scalar hu (by simpa [A, two_mul] using hw) hl
  have keep (X : Format) := Action.of_map (Map.circuit (L := L) hu (Circuit.id F X))
  have k := (h.par (keep E.extra)).par (keep E.payload)
  simp only [mul_one] at k
  refine Transforms.of_action (X := E.snapshot) (Y := E.sweep.snapshot) (fun i => i)
    (fun i => Fmt.weight E.scheme.scalar (E.rows i)) _ _ k ?_ ?_ ?_
  · exact fun i a b => (E.presents i).sweep_eval a b
  · intro i a b
    rfl
  · exact fun _ _ _ => rfl

end Encoding
end Unification.OmegaNetworks.Assembly
end

/-! # A cut through a bundle exposes its full width -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
  (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)

theorem freeze_borderWidth {u : ℕ} (hw : p.Uniform u) (j : (p.freeze Z live hl).BorderSpan) :
    (p.freeze Z live hl).borderWidth j = u := by
  let q := p.freeze Z live hl
  let b : q.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  let i := q.exteriorBits b
  have ht : S.width r (p.toSeating.ends (fullEnd Z (boundaryEnd Z.core i))).1 = u := by
    cases i with
    | inl t => exact p.wirePin_width hw (Z.input t).val false
    | inr t => exact p.wirePin_width hw (Z.output t).val true
  have he : (p.toSeating.ends (fullEnd Z (boundaryEnd Z.core i))).1 = (q.vertex j.val.1, j.val.2) :=
    (p.span_full Z live hl _).symm.trans (congrArg Sigma.fst (q.border_pin b))
  rw [he] at ht
  unfold borderWidth
  have ha : live ((p.freeze Z live hl).vertex j.val.1).1 = true := (hl _).mpr j.val.1.property
  rw [S.width_cut, ite_eq_left ha]
  exact ht

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

/-!
# Payload and header costs

The field extension is used for station weights. A tagged permutation
over the ground field already gives the required graph over the extension.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring Transcript
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem tag_map {j v m : ℕ} (ht : Radix.Tag F j v m) : Radix.Tag K j v m := by
  unfold Radix.Tag Tagged.tag Tagged.permuted at ht ⊢
  simpa only [apply_ite (algebraMap F K), map_one, map_zero] using ht.map (algebraMap F K)

theorem wide_cost (h : Radix.WideTag F) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j v : ℕ, 1 ≤ j → j ≤ n → n ^ A ≤ v →
      ∃ m ≤ ⌈C * (n : ℝ) ^ ζ⌉₊*(2 ^ j * v), Radix.Tag F j v m := by
  obtain ⟨A, _, C, ht⟩ := h ζ hζ
  refine ⟨A, max C 0, le_max_right _ _, fun n j v hj hle hv => ?_⟩
  obtain ⟨m, hm, hb⟩ := ht j v hj ((Nat.pow_le_pow_left hle _).trans hv)
  refine ⟨m, ?_, hm⟩
  have h' : (m : ℝ) ≤ ⌈max C 0 * (n : ℝ) ^ ζ⌉₊ * ((2 : ℝ) ^ j * v) := by
    calc
      _ ≤ (C * (j : ℝ) ^ ζ) * ((2 : ℝ) ^ j * v) := by linarith only [hb]
      _ ≤ (max C 0 * (n : ℝ) ^ ζ) * ((2 : ℝ) ^ j * v) := by gcongr; exact le_max_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast h'

variable (m V k m' V' k' d : ℕ)

abbrev payloadChannels := (payloadBank m V k m' V' k').channels (max k k') d

theorem bank_capacity : (payloadBank m V k m' V' k').capacity =
    (Fmt.payload m V k).width + (Fmt.payload m' V' k').width := by
  unfold Bank.capacity payloadBank
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fmt.payload, Format.width, Fintype.card_sigma, Fintype.card_fin]
  rfl

theorem bank_slots : Fintype.card (payloadBank m V k m' V' k').Slot ≤
    (max k k' + 1) * (2 ^ m + 2 ^ m') := by
  change Fintype.card (Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k') ≤ _
  rw [Fintype.card_sum, mul_add]
  refine Nat.add_le_add ((Transcript.card_slots ..).trans ?_) ((Transcript.card_slots ..).trans ?_)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_left _ _) _)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_right _ _) _)

private theorem budget {q a b H V d T v : ℕ} (ha : a ≤ 2 * (q + 1) * V) (hb : b ≤ (q + 1) * H) :
    20000 * T * (1 + a + (q + 1) * (10 * a + 4 * d * b * v)) ≤ 500000 * T * (q + 1) ^ 2 * (1 + V + d * H * v) := by
  calc
    _ ≤ 20000 * T * (1 + 2 * (q + 1) * V + (q + 1) * (10 * (2 * (q + 1) * V) + 4 * d * ((q + 1) * H) * v)) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem payload_kernel {L : Set (Table K)} {u H W A : ℕ}
    (hu : 3 ≤ u) (hn : d * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ H)
    (ht : ∀ j v, 1 ≤ j → j ≤ H → H ^ A ≤ v → ∃ s ≤ W * (2 ^ j * v), Radix.Tag F j v s) :
    let S := payloadChannels m V k m' V' k' d
    let ℓ := max k k'
    Kernel K u L (S.control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k') (S.kernel K)
      (500000 * ((102 + ℓ) ^ 8 + W) * (ℓ + 1) ^ 2 * (1 + (V + V') + d * (2 ^ m + 2 ^ m') * (H ^ A + H + 1))) := by
  intro S ℓ
  let P := payloadBank m V k m' V' k'
  let T := (102 + ℓ) ^ 8 + W
  let v := H ^ A + H + 1
  have hdepth (i : P.Slot) : P.depth i ≤ ℓ := by
    rcases i with i | i
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_right _ _)
  have hs := bank_slots m V k m' V' k'
  have hw := P.realize (F := K) (L := L) ℓ d H T v hu hdepth
    ((Nat.mul_le_mul_left d hs).trans_lt hn)
    (Nat.le_add_right _ _) (by unfold v; omega) (by
      intro a b ha hb hbig
      obtain ⟨t, he, ht⟩ := ht a b ha hb (le_trans (by unfold v; omega) hbig)
      exact ⟨t, he.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), tag_map ht⟩)
  have hcap : P.capacity ≤ 2 * (ℓ + 1) * (V + V') := by
    rw [bank_capacity]
    calc
      _ ≤ (k + 1) * (2 * V) + (k' + 1) * (2 * V') := Nat.add_le_add (Fmt.width_payload ..) (Fmt.width_payload ..)
      _ ≤ (ℓ + 1) * (2 * V) + (ℓ + 1) * (2 * V') := by gcongr <;> unfold ℓ <;> omega
      _ = _ := by ring
  intro a b i j
  obtain ⟨s, hs', hnet⟩ := hw a b i j
  refine ⟨s, hs'.trans ?_, hnet⟩
  rw [add_assoc 1, ← bank_capacity]
  exact budget (q := ℓ) (T := T) (v := v) (d := d) hcap hs

end Unification.OmegaNetworks.Assembly
end

/-!
# Exterior transfer between snapshots

An exterior position has a name independent of the snapshot. The
two boundary bijections therefore determine a permutation between
the occupied prefixes of the banks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring
open scoped Classical

namespace Payload
variable {a b c a' b' c' d : ℕ} {x : Payload a b c} {y : Payload a' b' c'}

/-- The two host lists may repeat entries. Use the first matching
slot for each contact. -/
def contacts (f : y.Bit ↪ x.Bit) (left : B a → Fin d → B a') (right : B a' → Fin d → B a)
    (hl : ∀ i, ∃ k, left (f i).1 k = i.1) (hr : ∀ i, ∃ k, right i.1 k = (f i).1) :
    Contacts f d := by
  let E := {e : B a × B a' // ∃ i, ((f i).1, i.1) = e}
  have hs (e : E) : ∃ k, left e.val.1 k = e.val.2 := by
    obtain ⟨i, h⟩ := e.property
    rw [← h]; exact hl i
  have ht (e : E) : ∃ k, right e.val.2 k = e.val.1 := by
    obtain ⟨i, h⟩ := e.property
    rw [← h]; exact hr i
  let l (e : E) := (Finset.univ.filter (fun k => left e.val.1 k = e.val.2)).min'
    (Finset.filter_nonempty_iff.mpr (by simpa using hs e))
  let r (e : E) := (Finset.univ.filter (fun k => right e.val.2 k = e.val.1)).min'
    (Finset.filter_nonempty_iff.mpr (by simpa using ht e))
  have h₁ (e : E) : left e.val.1 (l e) = e.val.2 :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => left e.val.1 k = e.val.2)) _)).2
  have h₂ (e : E) : right e.val.2 (r e) = e.val.1 :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => right e.val.2 k = e.val.1)) _)).2
  refine { E := E
           src := ⟨fun e => (e.val.1, l e), ?_⟩
           dst := ⟨fun e => (e.val.2, r e), ?_⟩
           edge := fun i => ⟨((f i).1, i.1), i, rfl⟩
           from_host := fun _ => rfl
           to_host := fun _ => rfl
           no_repeat := f.injective }
  · intro u v he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext ha ((h₁ u).symm.trans ((congrArg₂ left ha hb).trans (h₁ v))))
  · intro u v he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext ((h₂ u).symm.trans ((congrArg₂ right ha hb).trans (h₂ v))) ha)

end Payload

namespace Encoding

universe v
variable {F : Type} [Field F] {x y : Wire} {I J : Type v}
  {G : I → Diagram F x y} {H : J → Diagram F x y}
  (E : Encoding G) (D : Encoding H)

def relabel (i : I) (j : J) : D.scheme.exposed (D.rows j) ≃ E.scheme.exposed (E.rows i) :=
  (D.presents j).boundary.symm.trans (E.presents i).boundary

def sources (i : I) (j : J) : (D.scheme.payload (D.rows j) (D.fits j)).Bit ≃
    (E.scheme.payload (E.rows i) (E.fits i)).Bit :=
  (D.scheme.index _ _).symm.trans ((E.relabel D i j).trans (E.scheme.index _ _))

abbrev channels (d : ℕ) :=
  payloadChannels E.scheme.m E.volume E.height D.scheme.m D.volume D.height d

/-- Check the payload independently of the controller's branch weights. -/
theorem routed {d : ℕ} (i : I) (j : J) (M : Payload.Contacts (E.sources D i j) d)
    (a : Val x) (b : Val y) (z : D.payload.obj) :
    (E.channels D d).kernel F (M.traffic.links.plan.control, E.body i a b) z =
      if D.body j a b = z then 1 else 0 := by
  let f := E.relabel D i j
  have he : (E.presents i).exterior a b ∘ f = (D.presents j).exterior a b := by
    funext p
    obtain ⟨u, rfl⟩ := (D.presents j).boundary.surjective p
    simp only [Function.comp_apply, f, relabel, Equiv.trans_apply, Equiv.symm_apply_apply,
      Scheme.Presentation.exterior_boundary]
  have hc := Scheme.transfer_kernel E.scheme D.scheme (E.fits i) (D.fits j) f M
    ((E.presents i).exterior a b) z
  rw [he] at hc
  change _ = if D.scheme.store _ _ _ = z then 1 else 0
  refine hc.trans ?_
  exact if_congr eq_comm rfl rfl

end Encoding
end Unification.OmegaNetworks.Assembly
end

/-!
# Contiguous spans in one channel bank

The weighted prefix includes exactly the earlier order indices in the
same contact. Equal order indices are never counted against one
another, so inactive rows can safely duplicate any index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ}

/-- Fields are contact, length, order and bank start. -/
abbrev Entry (w p n : ℕ) := Format.pair (.addr p) (.pair (.addr w) (.pair (.addr n) (.addr w)))
abbrev Input (w p n : ℕ) := Format.vec n (Entry w p n)

def pack (x : (Input w p n).obj) : (Fragments.Input w p n).obj :=
  (fun c => ∑ j with (x j).1 = c, (x j).2.1,
   fun i => ((x i).1, (∑ j with (x j).1 = (x i).1 ∧ (x j).2.2.1 < (x i).2.2.1, (x j).2.1),
      (x i).2.1, (x i).2.2.2))

def Fits (x : (Input w p n).obj) : Prop :=
  ∀ c, (∑ i with (x i).1 = c, (x i).2.1.val) < 2 ^ w

theorem val_sum {I : Type} (S : Finset I) (y : I → B w)
    (h : (∑ i ∈ S, (y i).val) < 2 ^ w) :
    (∑ i ∈ S, y i).val = ∑ i ∈ S, (y i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi] at h
    rw [sum_insert hi, sum_insert hi, Fin.val_add, ih (by omega), Nat.mod_eq_of_lt h]

theorem lengths (x : (Input w p n).obj) (h : Fits x) (c : B p) :
    ((pack x).1 c).val = ∑ j with (x j).1 = c, (x j).2.1.val := val_sum _ _ (h c)

theorem starts (x : (Input w p n).obj) (h : Fits x) (i : B n) :
    ((pack x).2 i).2.1.val = ∑ j with (x j).1 = (x i).1 ∧ (x j).2.2.1 < (x i).2.2.1,
      (x j).2.1.val := by
  apply val_sum
  exact (sum_le_sum_of_subset (by intro j hj; simpa using (mem_filter.mp hj).2.1)).trans_lt (h (x i).1)

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! Compute strict weighted prefixes by looking up the start of the sorted run. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring Finset
variable {w k n : ℕ}

def earlier (f : B n → B k) (x : B n → B w) (i : B n) := ∑ j with f j < f i, x j

private theorem earlier_sorted (f : B n → B k) (x : B n → B w) (i : B n) :
    earlier f x i = ∑ j with j < leader (f ∘ order f) ((order f).symm i), x (order f j) := by
  have hm := order_mono f
  let j := leader (f ∘ order f) ((order f).symm i)
  obtain ⟨he, hl⟩ := leader_spec _ hm ((order f).symm i)
  have hj : f (order f j) = f i := by simpa using he
  have key (t : B n) : f (order f t) < f i ↔ t < j := by
    constructor
    · exact fun h => lt_of_not_ge fun hu => h.not_ge (hj ▸ hm hu)
    · intro h
      refine lt_of_le_of_ne ((hm h.le).trans_eq hj) (fun eq => h.not_ge (hl t ?_))
      simpa using eq
  unfold earlier
  simp only [sum_filter]
  rw [← Equiv.sum_comp (order f) (fun t => if f t < f i then x t else 0)]
  simp only [key, j]

variable (F : Type) [Field F] {t : ℕ}

theorem cheap_prefix (hw : w ≤ t) :
    Cheap F n t (Column n w) (Column n w) (fun x j => ∑ i with i < j, x i) 5 := by
  refine ⟨_, BatchDescent.prefix_sum F n w, ?_⟩
  have he : 2 * w + 100000 * (1 + w) ≤ (100 + t) ^ 5 := by ring_nf; omega
  simp only [Column, Format.width_vec, Format.width_addr]
  linarith only [Nat.mul_le_mul_left (2 ^ n) he]

private abbrev Columns (n k w : ℕ) := Format.pair (Column n k) (Column n w)

theorem cheap_earlier (h : n + k + w ≤ t) :
    Cheap F n t (Columns n k w) (Column n w) (fun z => earlier z.1 z.2) 110 := by
  have hk : n + k ≤ t := by omega
  have hn : n ≤ t := by omega
  have hw : w ≤ t := by omega
  have hi : (Columns n k w).width ≤ 2 ^ n * (100 + t) ^ 1 := by
    simp only [Columns, Column, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have z := Cheap.id F hi
  have σ := z.fst.comp ((cheap_order F n k).widen hk)
  have read := Cheap.lookup F n t (.addr w) hn (by simpa using hw)
  have weights := (z.snd.pair σ).comp read
  have scan := weights.comp (cheap_prefix F hw)
  have l := z.fst.comp ((cheap_sorted_leader F n k).widen hk)
  have inv := z.fst.comp ((cheap_inverse_order F n k).widen hk)
  have key := (l.pair inv).comp (Cheap.lookup F n t (.addr n) hn (by simpa using hn))
  have net := ((scan.pair key).comp read).mono (d := 110) (by decide)
  convert net using 1
  funext z i
  exact earlier_sorted z.1 z.2 i

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-!
# Channel starts

Subtract the prefix in contact order from the prefix in lexicographic
(contact, position) order. Modular arithmetic suffices even if the sum
across different channels overflows.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan

open Coloring Finset
variable {w p n t : ℕ}

private def joint (x : (Entry w p n).obj) : B (p + n) :=
  (Match.rowIndex p n).symm (x.1, x.2.2.1)

private theorem joint_lt (x y : (Entry w p n).obj) :
    joint x < joint y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.2.1 < y.2.2.1) := by
  have h (x y : (Entry w p n).obj) (h : x.1 < y.1) : joint x < joint y := by
    change x.2.2.1.val + 2 ^ n * x.1.val < y.2.2.1.val + 2 ^ n * y.1.val
    have he := Nat.mul_le_mul_left (2 ^ n) (show x.1.val + 1 ≤ y.1.val from h)
    rw [mul_add, mul_one] at he
    have hx := x.2.2.1.isLt
    omega
  rcases lt_trichotomy x.1 y.1 with he | he | he
  · simp [he, h x y he]
  · change (x.2.2.1.val + 2 ^ n * x.1.val < y.2.2.1.val + 2 ^ n * y.1.val) ↔ _
    rw [he]
    simp
  · simp [he.not_gt, he.ne', (h y x he).not_gt]

private theorem start_eq (x : (Input w p n).obj) (i : B n) :
    ((pack x).2 i).2.1 =
      earlier (joint ∘ x) (fun j => (x j).2.1) i -
        earlier (fun j => (x j).1) (fun j => (x j).2.1) i := by
  simp only [pack, earlier, sum_filter, Function.comp_apply, ← sum_sub_distrib, joint_lt]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (x j).1 < (x i).1
  · simp [h, h.ne]
  · simp [h]

variable (F : Type) [Field F]

theorem entry_width (h : 2 * n + p + w ≤ t) : (Entry w p n).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
  simp [Entry]; ring_nf; omega

private theorem cheap_joint (h : 2 * n + p + w ≤ t) :
    Cheap F 0 t (Entry w p n) (.addr (p + n)) joint 10 := by
  have x := Cheap.id F (entry_width h)
  have a : Cheap F 0 t (.pair (.addr p) (.addr n)) (.addr (p + n)) (Match.rowIndex p n).symm 2 := by
    refine ⟨_, Match.append_address F p n, ?_⟩
    simp; ring_nf; omega
  exact ((x.fst.pair x.snd.snd.fst).comp a).mono (by decide)

private theorem cheap_sub (h : w ≤ t) :
    Cheap F 0 t (.pair (.addr w) (.addr w)) (.addr w) (fun y => y.1 - y.2) 20 := by
  have x := Cheap.id F (show (Format.pair (.addr w) (.addr w)).width ≤ 2 ^ 0 * (100 + t) ^ 2 by
    simp; ring_nf; omega)
  have neg := x.snd.comp ((Intervals.cheap_neg F w).widen h)
  convert ((x.fst.pair neg).comp (Intervals.cheap_add F h)).mono (d := 20) (by decide) using 1
  funext y
  exact sub_eq_add_neg _ _

theorem cheap_fragments (h : 2 * n + p + w ≤ t) :
    Cheap F n t (Input w p n) (.vec n (Fragments.Entry w p)) (fun x => (pack x).2) 130 := by
  have x := Cheap.id F (entry_width h)
  have keys := Cheap.map _ (fun _ : B n => cheap_joint F h)
  have contacts := Cheap.map _ (fun _ : B n => x.fst)
  have weights := Cheap.map _ (fun _ : B n => x.snd.fst)
  have banks := Cheap.map _ (fun _ : B n => x.snd.snd.snd)
  have before := (keys.pair weights).comp (cheap_earlier F (show n + (p + n) + w ≤ t by omega))
  have base := (contacts.pair weights).comp (cheap_earlier F (show n + p + w ≤ t by omega))
  have sub := Cheap.map _ (fun _ : B n => cheap_sub F (show w ≤ t by omega))
  have start := (before.pair base).zip.comp sub
  have lenPtr := (weights.pair banks).zip
  have record := (contacts.pair (start.pair lenPtr).zip).zip
  convert record.mono (d := 130) (by decide) using 1
  funext x i
  exact Prod.ext rfl (Prod.ext (start_eq x i) rfl)

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! Generate the channel totals and contiguous fragment runs. -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring Finset
variable (F : Type) [Field F] {w p n t : ℕ}

theorem cheap_sum (h : w ≤ t) :
    Cheap F n t (Column n w) (.addr w) (fun y => ∑ i, y i) 10 := by
  have ha : (Format.addr w).width ≤ 2 ^ n * (100 + t) ^ 1 := by
    rw [Format.width_addr, pow_one]
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  have get := Cheap.project F (A := Column n w) (D := .addr w) (f := fun y => y ⊤)
    (column_width n h) ha (fun j => (⊤, j)) (fun _ _ => rfl)
  have add := Peers.lift F (Intervals.cheap_add F h) (Nat.zero_le n)
  have total := (((cheap_prefix F h).comp get).pair get).comp add
  convert total.mono (d := 10) (by decide) using 1
  funext y
  change (∑ i, y i) = (∑ i with i < ⊤, y i) + y ⊤
  rw [show ({i : B n | i < ⊤} : Finset _) = univ.erase ⊤ by ext; simp [lt_top_iff_ne_top]]
  exact (sum_erase_add _ _ (mem_univ _)).symm

private theorem cheap_amount (h : 2 * n + p + w ≤ t) (a : B p) :
    Cheap F 0 t (Entry w p n) (.addr w) (fun x => if x.1 = a then x.2.1 else 0) 12 := by
  have hi := entry_width h
  have hp : (Format.addr p).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have x := Cheap.id F hi
  have eq := (x.fst.pair (Cheap.const F hi hp a)).comp (cheap_eq F (show p ≤ t by omega))
  have args := (x.snd.fst.pair (Cheap.const F hi hw 0)).pair eq
  have net := args.comp ((cheap_select F w).widen (show w ≤ t by omega))
  convert net.mono (d := 12) (by decide) using 1
  funext z
  simp

private theorem cheap_lengths (h : 2 * n + p + w ≤ t) :
    Cheap F (n + p) t (Input w p n) (Column p w) (fun x => (pack x).1) 15 := by
  let A := Input w p n
  have one (a : B p) : Cheap F n t A (.addr w) (fun x => (pack x).1 a) 13 := by
    have f := (Cheap.map _ (fun _ : B n => cheap_amount F h a)).comp
      (cheap_sum F (show w ≤ t by omega))
    convert f.mono (d := 13) (by decide) using 1
    funext x
    simp only [pack, Function.comp_apply, sum_filter]
  let C := 2 ^ n * (100 + t) ^ 13
  have each (a : B p) : Circuit F A (.addr w) (fun x => (pack x).1 a) C := by
    obtain ⟨m, hm, hb⟩ := one a
    exact hm.mono (by unfold C; omega)
  let D := Format.vec p A
  have copy : Circuit F A D (fun x _ => x) (A.width + 2 * D.width) :=
    Circuit.project (fun i => i.2) (fun _ _ => rfl)
  have k := copy.comp (Circuit.map _ each)
  refine ⟨_, k, ?_⟩
  obtain ⟨m, _, hb⟩ := one 0
  change A.width + (Format.addr w).width + m ≤ C at hb
  have he := Nat.mul_le_mul_left (2 ^ p) hb
  have hc := Nat.le_mul_of_pos_left C (Nat.two_pow_pos p)
  have hu : 10 * (2 ^ p * C) ≤ 2 ^ (n + p) * (100 + t) ^ 15 := by
    rw [show 2 ^ (n + p) * (100 + t) ^ 15 = (2 ^ p * C) * (100 + t) ^ 2 by
      unfold C; rw [pow_add, show 15 = 13 + 2 from rfl, pow_add]; ac_rfl, mul_comm 10]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  change A.width + (Column p w).width + (A.width + 2 * D.width + 2 ^ p * C) ≤ _
  simp only [Column, D, Format.width_vec]
  linarith only [hu, hb, he, hc, Nat.zero_le (2 ^ p * m), Nat.zero_le (2 ^ p * (Format.addr w).width)]

theorem cheap (w p n : ℕ) :
    Cheap F (n + p) (2 * n + p + w) (Input w p n) (Fragments.Input w p n) pack 131 := by
  have h₁ := cheap_lengths F (le_rfl : 2 * n + p + w ≤ 2 * n + p + w)
  have h₂ := Peers.lift F (cheap_fragments F (le_rfl : 2 * n + p + w ≤ 2 * n + p + w)) (Nat.le_add_right n p)
  exact h₁.pair h₂

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! # Computing bank offsets and lengths from the ordered spans -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.SpanPlan
open Coloring Finset

abbrev header (w p n : ℕ) := Format.pair (.addr p) (.pair (.addr w) (.addr n))
abbrev entries (w p n : ℕ) := Format.vec n (header w p n)

variable {w p n : ℕ} (x : (entries w p n).obj)

def total := ∑ i, (x i).2.1

def offsets : (Input w p n).obj := fun i =>
  ((x i).1, (x i).2.1, (x i).2.2, ∑ j with j < i, (x j).2.1)

theorem total_val (hx : (∑ i, (x i).2.1.val) < 2 ^ w) :
    (total x).val = ∑ i, (x i).2.1.val := val_sum _ _ hx

theorem offset_val (hx : (∑ i, (x i).2.1.val) < 2 ^ w) (i : B n) :
    ((offsets x i).2.2.2).val = ∑ j with j < i, (x j).2.1.val :=
  val_sum _ _ ((sum_le_sum_of_subset (subset_univ _)).trans_lt hx)

abbrev Row (w p n : ℕ) := Format.pair (.addr w) (Fragments.Input w p n)

def compile : (Row w p n).obj := (total x, pack (offsets x))

variable (F : Type) [Field F]

theorem cheap_entries (w p n : ℕ) :
    Cheap F (n + p) (2 * n + p + w) (entries w p n) (Row w p n) compile 140 := by
  let t := 2 * n + p + w
  have ht : w ≤ t := Nat.le_add_left _ _
  have h₁ : (header w p n).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
    simp only [header, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    ring_nf
    omega
  have h₂ : (Format.pair (header w p n) (.addr w)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
    simp only [header, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    ring_nf
    omega
  have h₃ : (entries w p n).width ≤ 2 ^ n * (100 + t) ^ 2 := by
    rw [entries, Format.width_vec]
    exact Nat.mul_le_mul_left _ (by simpa using h₁)
  have strip := Cheap.map _ (fun _ : B n => (Cheap.id F h₁).snd.fst)
  have size := strip.comp (cheap_sum F ht)
  have offsets' := strip.comp (cheap_prefix F ht)
  have rekey : Cheap F 0 t (.pair (header w p n) (.addr w)) (Entry w p n)
      (fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)) 3 := by
    let key : (Entry w p n).pins → (Format.pair (header w p n) (.addr w)).pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inl (.inr (.inl i))
      | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
      | .inr (.inr (.inr i)) => .inr i
    exact Cheap.project F h₂ (entry_width le_rfl) key (by rintro _ (i|i|i|i) <;> rfl)
  have h := (((Cheap.id F h₃).pair offsets').zip.comp (Cheap.map _ (fun _ => rekey)))
  have h' := (Peers.lift F h (Nat.le_add_right n p)).comp (cheap F w p n)
  exact ((Peers.lift F size (Nat.le_add_right n p)).pair h').mono (by decide)

end Unification.OmegaNetworks.Assembly.SpanPlan
end

/-! # Recording coincidences among paths from one host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Neighborhood
open Coloring
variable (F : Type) [Field F] {m q t : ℕ}

theorem cheap_equal (hm : m ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (Rows m q) (.vec m (Format.vec q (.vec q .bit)))
      (fun a x i j => decide (a x i = a x j)) 25 := by
  have cols (i j : B q) := ((column F hm hq i).pair (column F hm hq j)).zip
  have test (i j : B q) := (cols i j).comp (Cheap.map _ (fun _ => cheap_eq F hm))
  have all := Cheap.share _ (fun i => Cheap.share _ (test i) hq) hq
  let X := Format.vec q (.vec q (.vec m .bit))
  let Y := Format.vec m (Format.vec q (.vec q .bit))
  have hb : Y.width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simp only [Y, Format.width_vec]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.mul_le_mul hq hq]
  have hc : X.width = Y.width := by simp only [X, Y, Format.width_vec]; ring
  have copy : Cheap F m t X Y (fun a x i j => a i j x) 3 :=
    Cheap.project F (hc.le.trans hb) hb (fun z => (z.2.1, z.2.2.1, z.1, z.2.2.2)) fun _ _ => rfl
  exact (all.comp copy).mono (by decide)

end Unification.OmegaNetworks.Assembly.Neighborhood
end

section
/-!
# Binary autocorrelations

The unnormalized binary character transform doubles at each level under iteration.
It diagonalizes convolution on binary addresses. The identities only
use commutative ring operations, including in characteristic two.
-/

namespace Unification.OmegaNetworks.Mixer
open Packing Finset

variable {K : Type} [CommRing K] {h : ℕ}

def slice (i : ZMod 2) (f : Cell (h + 1) → K) (x : Cell h) := f (Fin.cons i x)

omit [CommRing K] in
theorem slice_ext {f g : Cell (h + 1) → K} (h₀ : slice 0 f = slice 0 g)
    (h₁ : slice 1 f = slice 1 g) : f = g := by
  funext x
  rw [← Fin.cons_self_tail x]
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit (x 0) with h | h
  · rw [h]; exact congrFun h₀ _
  · rw [h]; exact congrFun h₁ _

@[simp] theorem slice_add (i) (f g : Cell (h + 1) → K) :
    slice i (f + g) = slice i f + slice i g := rfl

@[simp] theorem slice_sub (i) (f g : Cell (h + 1) → K) :
    slice i (f - g) = slice i f - slice i g := rfl

@[simp] theorem slice_mul (i) (f g : Cell (h + 1) → K) :
    slice i (f * g) = slice i f * slice i g := rfl

omit [CommRing K] in
@[simp] theorem slice_const (i) (z : K) :
    slice (h := h) i (fun _ => z) = fun _ => z := rfl

def walsh : {h : ℕ} → (Cell h → K) → Cell h → K
  | 0, f, x => f x
  | _ + 1, f, x =>
    let a := walsh (slice 0 f) (Fin.tail x)
    let b := walsh (slice 1 f) (Fin.tail x)
    if x 0 = 0 then a + b else a - b

@[simp] theorem slice₀ (f : Cell (h + 1) → K) :
    slice 0 (walsh f) = walsh (slice 0 f) + walsh (slice 1 f) := by
  funext x
  simp [slice, walsh]

@[simp] theorem slice₁ (f : Cell (h + 1) → K) :
    slice 1 (walsh f) = walsh (slice 0 f) - walsh (slice 1 f) := by
  funext x
  simp [slice, walsh]

@[simp] theorem walsh_add (f g : Cell h → K) : walsh (f + g) = walsh f + walsh g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_add, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

@[simp] theorem walsh_sub (f g : Cell h → K) : walsh (f - g) = walsh f - walsh g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_sub, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

theorem twice (f : Cell h → K) : walsh (walsh f) = (fun _ => (2 : K) ^ h) * f := by
  induction h with
  | zero => funext x; simp [walsh]
  | succ h ih =>
    apply slice_ext <;>
      simp only [slice₀, slice₁, slice_mul, slice_const, walsh_add, walsh_sub, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, pow_succ] <;> ring

def conv (f g : Cell h → K) (z : Cell h) := ∑ x, f x * g (x + z)

private theorem cons_add (i j : ZMod 2) (x y : Cell h) :
    (Fin.cons i x : Cell (h + 1)) + Fin.cons j y = Fin.cons (i + j) (x + y) := by
  funext r
  induction r using Fin.cases <;> simp

theorem split_conv (f g : Cell (h + 1) → K) (i : ZMod 2) :
    slice i (conv f g) = conv (slice 0 f) (slice i g) + conv (slice 1 f) (slice (1 + i) g) := by
  funext z
  let e : ZMod 2 × Cell h ≃ Cell (h + 1) := Fin.consEquiv (fun _ => ZMod 2)
  change (∑ x : Cell (h + 1), f x * g (x + Fin.cons i z)) = _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ j : ZMod 2, ∑ x : Cell h, f (Fin.cons j x) * g (Fin.cons j x + Fin.cons i z)) = _
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [cons_add, zero_add, Pi.add_apply, conv, slice]

theorem walsh_conv (f g : Cell h → K) : walsh (conv f g) = walsh f * walsh g := by
  induction h with
  | zero =>
    funext x
    unfold walsh conv
    rw [Fintype.sum_eq_single x (fun y hy => (hy (Subsingleton.elim _ _)).elim)]
    rw [show x + x = x from Subsingleton.elim _ _]
    rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_mul, split_conv, add_zero,
      show (1 : ZMod 2) + 1 = 0 by decide, walsh_add, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] <;> ring

/-- Two butterfly transforms and entrywise squaring compute the
autocorrelation times the number of blocks. -/
theorem autocorrelation (f : Cell h → K) :
    walsh (walsh f * walsh f) = (fun _ => (2 : K) ^ h) * conv f f := by
  rw [← walsh_conv, twice]

end Unification.OmegaNetworks.Mixer
end

/-!
# Aggregating the reset score by depth and binary difference

Only the uncentered second moments depend on the mixer. Consequently
one array, indexed by depth and by block difference, suffices to
compare all linear mixers. The arrays of the individual positions
and contacts are formed from their autocorrelations.
-/

noncomputable section
namespace Unification.OmegaNetworks.Mixer
open Packing Finset
open scoped Classical

abbrev Perm (h : ℕ) := Cell h ≃ₗ[ZMod 2] Cell h
abbrev Coeff (h : ℕ) := Fin (h + 1) → Cell h → ℝ

variable {h : ℕ} (p : Perm h)

def eval : Coeff h →ₗ[ℝ] ℝ where
  toFun f := ∑ i : Fin (h + 1), ∑ z, if ancestor i.is_le (p z) = 0 then f i z else 0
  map_add' f g := by
    simp only [Pi.add_apply, ← sum_add_distrib, ite_add_ite, add_zero]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, RingHom.id_apply]

def atDepth (l : Cell h → ℝ) (i : ℕ) : Coeff h :=
  fun j z => if j.val = i then conv l l z else 0

private theorem moment (l : Cell h → ℝ) {i : ℕ} (hi : i ≤ h) :
    (∑ z, (load l p.toEquiv i z) ^ 2) =
      ∑ z, if ancestor hi (p z) = 0 then conv l l z else 0 := by
  rw [square_load _ _ _ hi]
  have he (z : Cell h) : (if ancestor hi (p z) = 0 then conv l l z else 0) =
      ∑ x, if ancestor hi (p z) = 0 then l x * l (x + z) else 0 := by
    split_ifs <;> simp [conv]
  simp_rw [he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  apply sum_congr rfl
  intro z _
  change (if ancestor hi (p x) = ancestor hi (p (x + z)) then l x * l (x + z) else 0) = _
  rw [map_add, show ancestor hi (p x + p z) = ancestor hi (p x) + ancestor hi (p z) from rfl]
  simp

theorem eval_atDepth (l : Cell h → ℝ) (i : ℕ) :
    eval p (atDepth l i) = ∑ z, (load l p.toEquiv i z) ^ 2 := by
  change (∑ j : Fin (h + 1), ∑ z, if ancestor j.is_le (p z) = 0 then atDepth l i j z else 0) = _
  by_cases hi : i ≤ h
  · rw [Fintype.sum_eq_single (⟨i, by omega⟩ : Fin (h + 1))]
    · simpa only [atDepth, ite_true] using (moment p l hi).symm
    · intro j hj
      have : j.val ≠ i := fun he => hj (Fin.ext he)
      simp [atDepth, this]
  · have hn (j : Fin (h + 1)) : j.val ≠ i := by have := j.isLt; omega
    simp [atDepth, hn, load, hi]

private theorem estimate_diff (q : Perm h) (l : Cell h → ℝ) (k b j : ℕ) :
    estimate l p.toEquiv k b j - estimate l q.toEquiv k b j =
      2 * (eval p - eval q) (atDepth l (b + j)) := by
  rw [LinearMap.sub_apply, eval_atDepth, eval_atDepth]
  unfold estimate
  split_ifs with hi hk
  · rw [variance_eq _ _ _ hi, variance_eq _ _ _ hi]
    ring
  · rw [sum_cross _ _ _ hi, sum_cross _ _ _ hi]
    ring
  · simp [load, hi]

variable {V A : Type} [Fintype V] [Fintype A]
  (base : V → ℕ) (depth : A → ℕ) (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)

def coefficients : Coeff h :=
  3 • (∑ v, ∑ j ∈ range (h + 1), (2 * resetWeight j) • atDepth (l v) (base v + j)) +
    4 • ∑ c, g ^ 2 • atDepth (y c) (depth c)

/-- The sign of the cost difference is exactly the sign of the difference
of the two tests on the aggregated array. -/
theorem score_diff (q : Perm h) (hd : ∀ c, depth c ≤ h) (k : ℕ) :
    score base depth l y g p.toEquiv k - score base depth l y g q.toEquiv k =
      (eval p - eval q) (coefficients base depth l y g) := by
  let f := eval p - eval q
  have h₁ (v : V) : f (∑ j ∈ range (h + 1), (2 * resetWeight j) • atDepth (l v) (base v + j)) =
      (∑ j ∈ range (h + 1), resetWeight j * estimate (l v) p.toEquiv k (base v) j) -
      (∑ j ∈ range (h + 1), resetWeight j * estimate (l v) q.toEquiv k (base v) j) := by
    rw [map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← mul_sub, estimate_diff]
    unfold f
    ring
  have h₂ c : f (g ^ 2 • atDepth (y c) (depth c)) =
      g ^ 2 * variance (y c) p.toEquiv (depth c) - g ^ 2 * variance (y c) q.toEquiv (depth c) := by
    unfold f
    rw [map_smul, smul_eq_mul, LinearMap.sub_apply, eval_atDepth, eval_atDepth,
      variance_eq _ _ _ (hd c), variance_eq _ _ _ (hd c)]
    ring
  change _ = f _
  rw [coefficients, map_add, map_nsmul, map_nsmul, map_sum, map_sum]
  simp only [h₁, h₂, sum_sub_distrib, score, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end Unification.OmegaNetworks.Mixer
end

/-!
# Butterfly circuits with a fixed dictionary

All arithmetic uses encoded words. One table computes the two butterfly
outputs together. A second table squares a word. The tensor entries of
both tables are zero or one in the network's ground field.
-/

noncomputable section
namespace Unification.OmegaNetworks.Mixer

open Packing
open scoped Classical

variable {a : Wire}

def read : (h : ℕ) → Val (tree h a) → Cell h → Val a
  | 0, x, _ => x
  | h + 1, x, j => if j 0 = 0 then read h x.1 (Fin.tail j) else read h x.2 (Fin.tail j)

private def rows (s : Val a → Val a) : (h : ℕ) → Val (tree h a) → Val (tree h a)
  | 0, x => s x
  | h + 1, x => (rows s h x.1, rows s h x.2)

private def both (g : Val (.pair a a) → Val (.pair a a)) :
    (h : ℕ) → Val (tree (h + 1) a) → Val (tree (h + 1) a)
  | 0, x => g x
  | h + 1, x =>
    let u := both g h (x.1.1, x.2.1)
    let v := both g h (x.1.2, x.2.2)
    ((u.1, v.1), (u.2, v.2))

private theorem read_rows (s : Val a → Val a) (h : ℕ) (x : Val (tree h a)) (j : Cell h) :
    read h (rows s h x) j = s (read h x j) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [read, rows]; split_ifs <;> exact ih _ _

private theorem read_both (g : Val (.pair a a) → Val (.pair a a)) (h : ℕ)
    (x : Val (tree (h + 1) a)) (j : Cell h) :
    (read h (both g h x).1 j, read h (both g h x).2 j) = g (read h x.1 j, read h x.2 j) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [read, both]; split_ifs <;> exact ih _ _

variable {K F : Type} [CommRing K] [Field F] (e : Val a ≃ K)

def step (p : Val (.pair a a)) : Val (.pair a a) :=
  (e.symm (e p.1 + e p.2), e.symm (e p.1 - e p.2))

def square (x : Val a) : Val a := e.symm (e x * e x)

def butterfly : (h : ℕ) → Val (tree h a) → Val (tree h a)
  | 0, x => x
  | h + 1, x => both (step e) h (butterfly h x.1, butterfly h x.2)

def correlation (h : ℕ) (x : Val (tree h a)) :=
  butterfly e h (rows (square e) h (butterfly e h x))

def view (h : ℕ) (x : Val (tree h a)) (j : Cell h) := e (read h x j)

theorem view_butterfly (h : ℕ) (x : Val (tree h a)) :
    view e h (butterfly e h x) = walsh (view e h x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have h₀ : slice 0 (view e (h + 1) x) = view e h x.1 := by funext j; simp [view, read, slice]
    have h₁ : slice 1 (view e (h + 1) x) = view e h x.2 := by funext j; simp [view, read, slice]
    funext j
    rw [walsh, h₀, h₁, ← ih, ← ih]
    have hp := read_both (step e) h (butterfly e h x.1, butterfly e h x.2) (Fin.tail j)
    obtain ⟨hl, hr⟩ := Prod.mk.inj hp
    simp only [view, read, butterfly]
    split_ifs <;> simp only [hl, hr, Equiv.apply_symm_apply]

theorem view_correlation (h : ℕ) (x : Val (tree h a)) :
    view e h (correlation e h x) = (fun _ => (2 : K) ^ h) * conv (view e h x) (view e h x) := by
  have sq y : view e h (rows (square e) h y) = view e h y * view e h y := by
    funext j
    simp [view, read_rows, square]
  rw [correlation, view_butterfly, sq, view_butterfly, autocorrelation]

variable {u m : ℕ} {L : Set (Table F)}

private theorem net_rows {s : Val a → Val a} (hs : DWide F u L a a s m) (h : ℕ) :
    DWide F u L (tree h a) (tree h a) (rows s h) (2 ^ h * m) := by
  induction h with
  | zero => simpa [rows] using hs
  | succ h ih => rw [pow_succ', mul_assoc, two_mul]; exact ih.par ih

private theorem net_both {s : Val (.pair a a) → Val (.pair a a)}
    (hs : DWide F u L (.pair a a) (.pair a a) s m) (h : ℕ) :
    DWide F u L (tree (h + 1) a) (tree (h + 1) a) (both s h) (2 ^ h * m) := by
  induction h with
  | zero => simpa [both] using hs
  | succ h ih =>
    rw [pow_succ', mul_assoc, two_mul]
    exact ((ih.par ih).pre (.middle _ _ _ _)).post (.middle _ _ _ _)

private theorem net_butterfly (hu : 3 ≤ u) (hm : 4 * wd a ≤ m)
    (hs : DWide F u L (.pair a a) (.pair a a) (step e) m) (h : ℕ) :
    DWide F u L (tree h a) (tree h a) (butterfly e h) (2 ^ h * (h + 1) * m) := by
  induction h with
  | zero =>
    exact (DWide.of_dnet hu (DNet.id F a)).mono (by simpa using hm)
  | succ h ih =>
    refine ((ih.par ih).comp (net_both hs h)).mono ?_
    rw [pow_succ]
    nlinarith only [Nat.zero_le (2 ^ h * m)]

private def operation (F : Type) [Field F] (b : Wire) (s : Val b → Val b) : Table F :=
  ⟨b, b, fun x y => if s x = y then 1 else 0⟩

def dictionary (F : Type) [Field F] : Finset (Table F) :=
  {operation F (.pair a a) (step e), operation F a (square e)}

theorem dictionary_size : (dictionary e F).card ≤ 2 := Finset.card_le_two

theorem dictionary_arity {t : Table F} (ht : t ∈ dictionary e F) :
    wd t.1 + wd t.2.1 ≤ 4 * wd a := by
  simp only [dictionary, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> simp only [operation, wd] <;> omega

/-- Quasilinear station and port count, independent of the arithmetic
of the encoded ring. -/
theorem correlation_net (h : ℕ) (hu : 3 ≤ u) (hw : 4 * wd a ≤ u) :
    DWide F u (dictionary e F) (tree h a) (tree h a) (correlation e h)
      (2 ^ h * (2 * h + 3) * (1 + 4 * wd a)) := by
  let m := 1 + 4 * wd a
  have table (b : Wire) (s : Val b → Val b) (hb : wd b + wd b ≤ 4 * wd a)
      (ht : operation F b s ∈ dictionary e F) : DWide F u (dictionary e F) b b s m :=
    ⟨_, Nat.add_le_add_left hb _, .table _ _ _ (hb.trans hw) (.inr ht)⟩
  have t := net_butterfly e hu (by unfold m; omega)
    (table (.pair a a) (step e) (by simp only [wd]; omega) (by simp [dictionary])) h
  have b := net_rows (table a (square e) (by omega) (by simp [dictionary])) h
  exact ((t.comp b).comp t).mono (by unfold m; exact le_of_eq (by ring))

end Unification.OmegaNetworks.Mixer
end

/-!
# Exact integer autocorrelations in bounded binary words

For `2^h` inputs bounded by `2^d` choose `2(h+d)+1` bits per
word. Compute modulo that word size throughout the two transforms.
The final scaled integer is below the modulus. It can therefore be
recovered even though some intermediate operations may wrap.
-/

noncomputable section
namespace Unification.OmegaNetworks.Mixer

open Packing Finset

def wordCode (n : ℕ) : Val (word n) ≃ ZMod (2 ^ n) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_congr (bits (word n)), Fintype.card_fun, card_slots, wd_word,
      Fintype.card_bool, ZMod.card])

def write {a : Wire} : (h : ℕ) → (Cell h → Val a) → Val (tree h a)
  | 0, f => f 0
  | h + 1, f => (write h (slice 0 f), write h (slice 1 f))

theorem read_write {a : Wire} (h : ℕ) (f : Cell h → Val a) : read h (write h f) = f := by
  induction h with
  | zero => funext x; exact congrArg f (Subsingleton.elim _ _)
  | succ h ih =>
    apply slice_ext <;> funext x <;> simp [slice, read, write, ih]

def encode (h n : ℕ) (u : Cell h → ℕ) :=
  write h (fun x => (wordCode n).symm (u x : ZMod (2 ^ n)))

theorem exact_correlation (h d : ℕ) (u : Cell h → ℕ) (hu : ∀ x, u x ≤ 2 ^ d) (z : Cell h) :
    let n := 2 * (h + d) + 1
    let e := wordCode n
    (view e h (correlation e h (encode h n u)) z).val = 2 ^ h * ∑ x, u x * u (x + z) := by
  intro n e
  have he : view e h (encode h n u) = fun x => (u x : ZMod (2 ^ n)) := by
    funext x
    simp only [encode, view, read_write, e, Equiv.apply_symm_apply]
  have hlim : 2 ^ h * (∑ x, u x * u (x + z)) < 2 ^ n := calc
    _ ≤ 2 ^ h * ∑ _x : Cell h, 2 ^ d * 2 ^ d :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x _ => Nat.mul_le_mul (hu x) (hu (x + z)))
    _ = 2 ^ (2 * (h + d)) := by
      rw [sum_const, card_univ, card_cell, Nat.nsmul_eq_mul, two_mul]
      simp only [pow_add]
      ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold n; omega)
  rw [view_correlation, he]
  change ((2 : ZMod (2 ^ n)) ^ h * ∑ x, (u x : ZMod (2 ^ n)) * u (x + z)).val = _
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using ZMod.val_natCast_of_lt hlim

end Unification.OmegaNetworks.Mixer
end

/-!
# Applying a single linear mixer in every host row

Decode the permutation once and broadcast it. Each row then uses
a bitonic gather on its own short records. The output separates
the group index from the within-group address.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing
open Coloring Packing
open scoped Classical

variable (h a : ℕ) (ha : a ≤ h)

def merge (b : B a) (z : B (h - a)) : Cell h :=
  (splitCell a ha).symm ((cellIndex _).symm b, (cellIndex _).symm z)

def original (i : B h) (b : B a) (z : B (h - a)) :=
  (menu h i).symm (merge h a ha b z)

variable (A : Format) (m : ℕ)

abbrev Data := Format.vec m (.vec h A)
abbrev Groups := Format.vec m (.vec a (.vec (h - a) A))

def regroup (x : (Format.pair (.addr h) (Data h A m)).obj) : (Groups h a A m).obj :=
  fun j b z => x.2 j (cellIndex h (original h a ha x.1 b z))

private def perm (i : B h) (z : B h) :=
  cellIndex h ((menu h i).symm ((cellIndex h).symm z))

private def permCost := h + Install.localCost h * (2 ^ h * h)

variable {F : Type} [Field F]

private theorem perm_net : Circuit F (.addr h) (Coloring.Perm h) (perm h) (permCost h) := by
  let A := Format.addr h
  let D := Coloring.Perm h
  have he : Install.Depends (D.code ∘ perm h ∘ A.code.symm) h :=
    fun i => ⟨Finset.univ, by simp [A], fun x y e => by
      rw [funext (fun j => e j (Finset.mem_univ _))]⟩
  have hc : Circuit F A D (perm h) (A.width + Install.localCost h * D.width) := he.bnet F
  simpa only [A, D, Coloring.Perm, permCost, Format.width_addr, Format.width_vec] using hc

private abbrev LocalRow := Format.pair (.vec h A) (Coloring.Perm h)

def applyCost :=
  let w := (Data h A m).width
  permCost h + w + (Coloring.Perm h).width + w + 2 * (Format.vec m (LocalRow h A)).width +
    2 ^ m * (2 ^ h * (100 + (h + A.width)) ^ 8) + 3 * w

theorem apply_mixer :
    Circuit F (.pair (.addr h) (Data h A m)) (Groups h a A m)
      (regroup h a ha A m) (applyCost h A m) := by
  let C := Format.pair (Coloring.Perm h) (Data h A m)
  let D := Format.vec m (LocalRow h A)
  have broadcast : Circuit F C D (fun x j => (x.2 j, x.1)) (C.width + 2 * D.width) :=
    Circuit.project (fun p => p.2.elim (fun q => .inr (p.1, q)) .inl)
      (by rintro x ⟨i, q|q⟩ <;> rfl)
  have copy : Circuit F (Data h A m) (Groups h a A m)
      (fun x j b z => x j (cellIndex h (merge h a ha b z)))
      ((Data h A m).width + 2 * (Groups h a A m).width) :=
    Circuit.project (fun p => (p.1, cellIndex h (merge h a ha p.2.1 p.2.2.1), p.2.2.2))
      (fun _ _ => rfl)
  obtain ⟨s, hs, hb⟩ := Cheap.lookup F h (h + A.width) A (by omega) (by omega)
  have row := Circuit.map (A := LocalRow h A) (D := .vec h A) _ (fun _ : B m => hs)
  have start := (perm_net (F := F) h).par (Circuit.id F (Data h A m))
  have all := ((start.comp broadcast).comp row).comp copy
  have he : (Groups h a A m).width = (Data h A m).width := by
    simp only [Groups, Data, Format.width_vec]
    rw [← mul_assoc (2 ^ a), ← pow_add, Nat.add_sub_of_le ha]
  have limit : 2 ^ m * s ≤ 2 ^ m * (2 ^ h * (100 + (h + A.width)) ^ 8) := Nat.mul_le_mul_left _ (by omega)
  rw [show C.width = (Coloring.Perm h).width + (Data h A m).width from Format.width_pair _ _,
    he] at all
  convert all.mono (n := applyCost h A m) (by dsimp only [applyCost, D]; omega) using 1
  funext x j b z
  simp only [regroup, original, Function.comp_apply, perm, Prod.map_fst, Prod.map_snd, id_eq,
    Equiv.symm_apply_apply]

end Unification.OmegaNetworks.Assembly.Mixing
end

/-! # Reading a butterfly in an indexed record format -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing
open Coloring Packing Mixer

variable {a : Wire}

private def slot : (h : ℕ) → Cell h → slots a → slots (tree h a)
  | 0, _, i => i
  | h + 1, z, i =>
    if z 0 = 0 then .inl (slot h (Fin.tail z) i) else .inr (slot h (Fin.tail z) i)

private theorem read_bit (h : ℕ) (z : Cell h) (x : Val (tree h a)) (i : slots a) :
    bits a (Mixer.read h x z) i = bits (tree h a) x (slot h z i) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [Mixer.read, slot]
    split_ifs
    · exact ih _ x.1
    · exact ih _ x.2

private def coords (a : Wire) (h : ℕ) : Cell h × slots a ≃ slots (tree h a) :=
  Equiv.ofBijective (Function.uncurry (slot h)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [Fintype.card_prod, wd_tree]⟩
    intro p q eq
    let r z := (bits a).symm (fun j => decide (p = (z, j)))
    have test := congrArg (bits (tree h a) (write h r)) eq
    change bits (tree h a) _ (slot h p.1 p.2) = bits (tree h a) _ (slot h q.1 q.2) at test
    simpa only [← read_bit, read_write, r, Equiv.apply_symm_apply, Prod.mk.eta, decide_true,
      eq_comm (a := true), decide_eq_true_eq] using test)

private def layout (a : Wire) (h : ℕ) : (Format.vec h (.wire a)).pins ≃ slots (tree h a) :=
  ((cellIndex h).symm.prodCongr (.refl _)).trans (coords a h)

private theorem layout_read (h : ℕ) (x : Val (tree h a)) :
    Assembly.view _ (layout a h) x = Mixer.read h x ∘ (cellIndex h).symm := by
  apply (Format.vec h (.wire a)).code.injective
  rw [view_apply, Equiv.apply_symm_apply]
  funext ⟨i, j⟩
  exact (read_bit _ _ _ _).symm

def packed (h : ℕ) (f : Val (tree h a) → Val (tree h a)) (x : B h → Val a) :=
  Mixer.read h (f (write h (x ∘ cellIndex h))) ∘ (cellIndex h).symm

theorem packed_map {F : Type} [Field F] {u m h : ℕ} {L : Set (Table F)}
    {f : Val (tree h a) → Val (tree h a)}
    (hf : DWide F u L (tree h a) (tree h a) f m) :
    Map F u L (.vec h (.wire a)) (.vec h (.wire a)) (packed h f) m := by
  apply Map.of_layout (layout a h) (layout a h) hf
  intro x
  have he : write h (Assembly.view _ (layout a h) x ∘ cellIndex h) = x := by
    apply (Assembly.view _ (layout a h)).injective
    rw [layout_read, read_write]
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact (layout_read h _).trans (by unfold packed; rw [he])

end Unification.OmegaNetworks.Assembly.Mixing
end

/-! # Autocorrelations of binary load words -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing
open Coloring Packing Mixer Finset
open scoped Classical

def graph (F : Type) [Field F] (A B : Format) (f : A.obj → B.obj) : Table F :=
  lookup F A B (fun x y => if f x = y then 1 else 0)

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem gate {A B : Format} {f : A.obj → B.obj} (hu : A.width + B.width ≤ u)
    (h : graph F A B f ∈ L) : Map F u L A B f (1 + A.width + B.width) :=
  Kernel.lookup hu h

def precision (h d : ℕ) := 2 * (h + d) + 1

def start (d n : ℕ) (q : B d) : Val (word n) := (wordCode n).symm (q.val : ZMod (2 ^ n))

def finish (h n : ℕ) (x : Val (word n)) : B n :=
  ⟨(wordCode n x).val / 2 ^ h, (Nat.div_le_self _ _).trans_lt (ZMod.val_lt _)⟩

def correlate (h d : ℕ) (x : B h → B d) : B h → B (precision h d) :=
  let n := precision h d
  finish h n ∘ packed h (correlation (wordCode n) h) (start d n ∘ x)

theorem correlate_eq (h d : ℕ) (x : B h → B d) (z : Cell h) :
    (correlate h d x (cellIndex h z)).val =
      ∑ i, (x (cellIndex h i)).val * (x (cellIndex h (i + z))).val := by
  let f := fun i => (x (cellIndex h i)).val
  have hb := exact_correlation h d f (fun i => (x _).isLt.le) z
  unfold correlate finish packed
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change (Mixer.view (wordCode (2 * (h + d) + 1)) h (correlation (wordCode (2 * (h + d) + 1)) h (encode h (2 * (h + d) + 1) f)) z).val / 2 ^ h = _
  rw [hb]
  exact Nat.mul_div_cancel_left _ (by positivity)

def corrKeys (F : Type) [Field F] (h d : ℕ) : Finset (Table F) :=
  let n := precision h d
  insert (graph F (.addr d) (.wire (word n)) (start d n)) <|
    insert (graph F (.wire (word n)) (.addr n) (finish h n)) (dictionary (wordCode n) F)

theorem size_keys (h d : ℕ) : (corrKeys F h d).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (dictionary_size _) 1)) 1)

def corrCost (h d : ℕ) :=
  let n := precision h d
  2 ^ h * ((1 + d + n) + (2 * h + 3) * (1 + 4 * n) + (1 + n + n))

theorem corr_map (h d : ℕ) (hu : 4 * precision h d ≤ u) (hl : (corrKeys F h d : Set _) ⊆ L) :
    Map F u L (.vec h (.addr d)) (.vec h (.addr (precision h d))) (correlate h d) (corrCost h d) := by
  let n := precision h d
  change 4 * n ≤ u at hu
  have hn : 1 ≤ n ∧ d ≤ n := by unfold n precision; omega
  have hw : (Format.wire (word n)).width = n := by simp [Format.width]
  have lead : Map F u L (.addr d) (.wire (word n)) (start d n) (1 + d + n) := by
    apply Kernel.mono (gate (by rw [Format.width_addr, hw]; omega)
      (hl (by simp [corrKeys, n])))
    rw [Format.width_addr, hw]
  have last : Map F u L (.wire (word n)) (.addr n) (finish h n) (1 + n + n) := by
    apply Kernel.mono (gate (by rw [Format.width_addr]; omega)
      (hl (by simp [corrKeys, n])))
    rw [Format.width_addr]
  have net := correlation_net (wordCode n) h (F := F) (u := u) (by omega) (by rwa [wd_word])
  have hh : (dictionary (wordCode n) F : Set _) ⊆ L :=
    fun k hk => hl (mem_insert_of_mem (mem_insert_of_mem hk))
  have mid := Kernel.widen (packed_map net) le_rfl hh
  rw [wd_word] at mid
  have before := Map.vec (t := h) _ (fun _ => lead)
  have after := Map.vec (t := h) _ (fun _ => last)
  exact ((before.comp mid).comp after).mono (by unfold corrCost; exact le_of_eq (by ring))

end Unification.OmegaNetworks.Assembly.Mixing
end

/-! # Weighted autocorrelation tables for one processor -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing
open Coloring Finset
open scoped Classical

abbrev Num (h d : ℕ) := Format.vec h (.addr d)
abbrev Input (h k d : ℕ) := Format.pair (Num h d) (Num k d)
abbrev Both (n d : ℕ) := Format.pair (.addr n) (.addr d)
abbrev wordLength (h d : ℕ) := precision h d + d

def times (n d : ℕ) (v : (Both n d).obj) : B (n + d) :=
  ⟨v.1.val * v.2.val, by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt v.1.isLt v.2.isLt⟩

def pairs (h k n d : ℕ) (v : ((Num h n).pair (Num k d)).obj)
    (i : B (k + h)) : (Both n d).obj :=
  (v.1 (Match.rowIndex k h i).2, v.2 (Match.rowIndex k h i).1)

def products (h k d : ℕ) (x : (Input h k d).obj) (i : B (k + h)) :=
  times (precision h d) d (pairs h k _ _ (correlate h d x.1, x.2) i)

variable {F : Type} [Field F] {L : Set (Table F)} {u : ℕ}

def keys (F : Type) [Field F] (h d : ℕ) :=
  insert (graph F (Both (precision h d) d) (.addr (wordLength h d)) (times _ _)) (corrKeys F h d)

theorem card_keys (h d : ℕ) : (keys F h d).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (size_keys h d) 1)

theorem arity_keys {h d : ℕ} {t : Table F} (ht : t ∈ keys F h d) :
    wd t.1 + wd t.2.1 ≤ 4 * precision h d := by
  have hw : (Format.wire (word (precision h d))).width = precision h d := by
    exact (card_slots _).trans (wd_word _)
  simp only [keys, corrKeys, mem_insert] at ht
  rcases ht with rfl | rfl | rfl | hd
  · simp only [graph, lookup, wd_word, Both, Format.width_pair, Format.width_addr, wordLength]
    unfold precision
    omega
  · simp only [graph, lookup, wd_word, Format.width_addr, hw]
    unfold precision
    omega
  · simp only [graph, lookup, wd_word, hw]
    unfold precision
    omega
  · simpa only [wd_word] using Mixer.dictionary_arity _ hd

def pairCost (h k n d : ℕ) := 2 ^ h * n + 2 ^ k * d + 2 * (2 ^ (k + h) * (n + d))

private theorem pairs_net (h k n d : ℕ) :
    Circuit F ((Num h n).pair (Num k d)) (.vec (k + h) (Both n d)) (pairs h k n d)
      (pairCost h k n d) := by
  let A := (Num h n).pair (Num k d)
  let C := Format.vec (k + h) (Both n d)
  have hp : Circuit F A C (pairs h k n d) (A.width + 2 * C.width) :=
    Circuit.project (fun p => Sum.elim
      (fun j => .inl ((Match.rowIndex k h p.1).2, j))
      (fun j => .inr ((Match.rowIndex k h p.1).1, j)) p.2) (by rintro x ⟨i, j|j⟩ <;> rfl)
  simpa only [A, C, pairCost, Num, Both, Format.width_vec, Format.width_pair, Format.width_addr] using hp

def rowCost (h k d : ℕ) := corrCost h d + 4 * (2 ^ k * d) + 4 * pairCost h k (precision h d) d +
  2 ^ (k + h) * (1 + wordLength h d + wordLength h d)

theorem products_map (h k d : ℕ) (hu : 4 * precision h d ≤ u) (hl : (keys F h d : Set _) ⊆ L) :
    Map F u L (Input h k d) (Num (k + h) (wordLength h d)) (products h k d) (rowCost h k d) := by
  have h₃ : 3 ≤ u := by unfold precision at hu; omega
  have ht : Map F u L (Both (precision h d) d) (.addr (wordLength h d)) (times _ _)
      (1 + wordLength h d + wordLength h d) := by
    apply Kernel.mono (gate ?_ (hl (mem_insert_self _ _)))
    · simp [Both]
    · simp only [Both, Format.width_pair, Format.width_addr, wordLength]
      unfold precision at *
      omega
  have hp := Map.circuit (L := L) h₃ (pairs_net (F := F) h k (precision h d) d)
  have hi := Map.circuit (L := L) h₃ (Circuit.id F (Num k d))
  have hc := corr_map h d hu (fun _ hi => hl (mem_insert_of_mem hi))
  have mult := Map.vec (t := k + h) _ (fun _ => ht)
  refine (((hc.par hi).comp hp).comp mult).mono ?_
  simp only [rowCost, Num, Format.width_vec, Format.width_addr, le_refl]

end Unification.OmegaNetworks.Assembly.Mixing
end

/-!
# Accumulating coefficients before testing mixers

Sum each column over hosts first. The quadratic-size candidate test
on the resulting single table is paid just once. Only the column
sums and the comparisons use long words.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing

open Coloring Finset
open scoped Classical

variable {m k d z : ℕ} (F : Type) [Field F]

abbrev Matrix (m k d : ℕ) := Format.vec m (Num k d)

def collect (x : B m → B k → B d) (i : B k) := total m d (fun j => x j i)

def collectCost (m k d : ℕ) := 2 ^ k * 2 ^ m * (3 * d + (100 + d) ^ 5)

theorem collect_net (m k d : ℕ) :
    Circuit F (Matrix m k d) (Num k (d + m)) collect (collectCost m k d) := by
  let A := Matrix m k d
  let D := Matrix k m d
  have hp : Circuit F A D (fun x i j => x j i) (A.width + 2 * D.width) :=
    Circuit.project (fun t => (t.2.1, t.1, t.2.2)) (fun _ _ => rfl)
  obtain ⟨c, hc, hh⟩ := cheap_total F m d
  have hs := Circuit.map (A := Num m d) (D := .addr (d + m)) (fun _ : B k => total m d)
    (fun _ => hc)
  refine (hp.comp hs).mono ?_
  have ho : c ≤ 2 ^ m * (100 + d) ^ 5 := by omega
  simp only [A, D, Matrix, Num, Format.width_vec, Format.width_addr, collectCost]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ ho) _).trans_eq (by ring)

variable (p : B z → B k → Prop)

def mask (x : B k → B d) (i : B z) (j : B k) : B d := if p i j then x j else 0

def maskCost (k z d : ℕ) := 2 ^ k * d + Install.localCost 1 * (2 ^ z * (2 ^ k * d))

private theorem mask_net (d : ℕ) :
    Circuit F (Num k d) (Matrix z k d) (mask p) (maskCost k z d) := by
  let A := Num k d
  let D := Matrix z k d
  have hm : Install.Depends (D.code ∘ mask p ∘ A.code.symm) 1 := by
    rintro ⟨i, j, t⟩
    refine ⟨{(j, t)}, by simp, fun x y he => ?_⟩
    change (Format.addr d).code (mask p (A.code.symm x) i j) t =
      (Format.addr d).code (mask p (A.code.symm y) i j) t
    unfold mask
    split_ifs
    · change A.code (A.code.symm x) (j, t) = A.code (A.code.symm y) (j, t)
      simpa using he (j, t) (mem_singleton_self _)
    · rfl
  have h : Circuit F A D (mask p) (A.width + Install.localCost 1 * D.width) := hm.bnet F
  simpa only [A, D, Num, Matrix, Format.width_vec, Format.width_addr, maskCost] using h

def minimize (x : B m → B k → B d) := elect ⊥ (mask p (collect x))

def test (x : B m → B k → B d) (i : B z) :=
  ∑ j, if p i j then ∑ v, (x v j).val else 0

theorem minimize_spec (x : B m → B k → B d) (i : B z) :
    test p x (minimize p x) ≤ test p x i := by
  have he q j : (mask p (collect x) q j).val = if p q j then ∑ v, (x v j).val else 0 := by
    unfold mask
    split_ifs <;> rfl
  have hp q : (∑ j, (mask p (collect x) q j).val) = test p x q := sum_congr rfl (fun j _ => he q j)
  rw [← hp, ← hp]
  exact elect_min (mask p (collect x)) i

def testCost (m k d z : ℕ) := collectCost m k d + maskCost k z (d + m) +
  2 ^ z * (2 ^ k * (100 + (d + m)) ^ 5 + (100 + (z + (d + m + k))) ^ 42)

theorem minimize_net (m d : ℕ) :
    Circuit F (Matrix m k d) (.addr z) (minimize p) (testCost m k d z) :=
  ((collect_net F m k d).comp (mask_net F p _)).comp (election F k z (d + m) ⊥)

end Unification.OmegaNetworks.Assembly.Mixing
end

/-!
# Computing the least-cost mixer

Each row carries a nonnegative integer load at each block and an
integer weight for each depth. Zero weights disable unused depths.
The circuit returns a single common choice, breaking ties by index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

variable {m h k d : ℕ}

def location (hk : h < 2 ^ k) : Fin (h + 1) × Cell h ↪ B (k + h) :=
  ((Fin.castLEEmb hk).prodMap (cellIndex h).toEmbedding).trans (Match.rowIndex k h).symm.toEmbedding

def keep (hk : h < 2 ^ k) (i : B h) (u : B (k + h)) : Prop :=
  ∃ z, location hk z = u ∧ ancestor z.1.is_le (menu h i z.2) = 0

abbrev Rows (m h k d : ℕ) := Format.vec m (Input h k d)

def choose (hk : h < 2 ^ k) (x : (Rows m h k d).obj) :=
  minimize (keep hk) (fun j => products h k d (x j))

def coefficients (hk : h < 2 ^ k) (x : (Rows m h k d).obj) : Mixer.Coeff h :=
  fun i z => ∑ j, ((products h k d (x j) (location hk (i, z))).val : ℝ)

theorem product_eq (hk : h < 2 ^ k) (x : (Input h k d).obj) (i : Fin (h + 1)) (z : Cell h) :
    (products h k d x (location hk (i, z))).val = (x.2 (Fin.castLE hk i)).val *
      ∑ j, (x.1 (cellIndex h j)).val * (x.1 (cellIndex h (j + z))).val := by
  have hl : Match.rowIndex k h (location hk (i, z)) = (Fin.castLE hk i, cellIndex h z) :=
    (Match.rowIndex k h).apply_symm_apply _
  simp only [products, pairs, hl, times, correlate_eq, mul_comm]

theorem test_eq (hk : h < 2 ^ k) (x : (Rows m h k d).obj) (i : B h) :
    (test (keep hk) (fun j => products h k d (x j)) i : ℝ) =
      Mixer.eval (menu h i) (coefficients hk x) := by
  unfold test
  rw [← sum_subset (subset_univ (univ.map (location hk))), sum_map, Fintype.sum_prod_type]
  · have eq (u : Fin (h + 1)) z :
        keep hk i (location hk (u, z)) ↔ ancestor u.is_le (menu h i z) = 0 := by
      simp [keep]
    push_cast
    simp only [eq]
    rfl
  · intro v _ hv
    apply ite_eq_right
    rintro ⟨z, he, _⟩
    exact hv (mem_map.mpr ⟨z, mem_univ _, he⟩)

theorem choose_le (hk : h < 2 ^ k) (x : (Rows m h k d).obj) (i : B h) :
    Mixer.eval (menu h (choose hk x)) (coefficients hk x) ≤
      Mixer.eval (menu h i) (coefficients hk x) := by
  rw [← test_eq, ← test_eq, Nat.cast_le]
  exact minimize_spec _ _ _

def cost (m h k d : ℕ) :=
  2 ^ m * rowCost h k d + 4 * testCost m (k + h) (wordLength h d) h

/-- The input-scale work is linear in the number of hosts; the exhaustive
search on the block addresses is done only on the aggregated table. -/
theorem compute {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hk : h < 2 ^ k) (hu : 4 * precision h d ≤ u) (hl : (keys F h d : Set _) ⊆ L) :
    Map F u L (Rows m h k d) (.addr h) (choose hk) (cost m h k d) := by
  have h₃ : 3 ≤ u := by unfold precision at hu; omega
  have r := Map.vec (t := m) _ (fun _ => products_map h k d hu hl)
  exact r.comp (Map.circuit h₃ (minimize_net F (keep hk) m (wordLength h d)))

end Unification.OmegaNetworks.Assembly.Mixing
end

/-!
# Recovering the reset estimate from integer records

All loads may carry a common positive scale. Each position or
contact contributes one record, and unused records carry zero weight.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

variable {m h k d : ℕ} {V A : Type} [Fintype V] [Fintype A]
  (base : V → ℕ) (q : A → ℕ) (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)

def weight (i : Fin (h + 1)) : V ⊕ A → ℝ
  | .inl v => if base v ≤ i.val then 6 * resetWeight (i.val - base v) else 0
  | .inr c => if i.val = q c then 4 * g ^ 2 else 0

def signal := Sum.elim l y

private theorem contribution (i : Fin (h + 1)) (z : Cell h) :
    Mixer.coefficients base q l y g i z =
      ∑ t, weight base q g i t * Mixer.conv (signal l y t) (signal l y t) z := by
  rw [Fintype.sum_sum_type]
  simp only [Mixer.coefficients, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
    Nat.cast_ofNat, smul_eq_mul, mul_sum, Mixer.atDepth, weight, signal, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · apply sum_congr rfl
    intro v _
    by_cases hi : base v ≤ i.val
    · rw [ite_eq_left hi, sum_eq_single (i.val - base v)]
      · rw [ite_eq_left (by omega)]
        ring
      · intro j _ hj
        rw [ite_eq_right (by omega), mul_zero, mul_zero]
      · have := i.isLt
        simp only [mem_range]
        omega
    · rw [ite_eq_right hi, zero_mul]
      exact sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega), mul_zero, mul_zero])
  · apply sum_congr rfl
    intro c _
    split_ifs <;> ring

structure Encodes (hk : h < 2 ^ k) (x : (Rows m h k d).obj)
    (pos : V ⊕ A ↪ B m) (scale : ℝ) : Prop where
  loads : ∀ t z, signal l y t z = scale * ((x (pos t)).1 (cellIndex h z)).val
  weights : ∀ (i : Fin (h + 1)) t,
    weight base q g i t = ((x (pos t)).2 (Fin.castLE hk i)).val
  vacant : ∀ (i : Fin (h + 1)) j, j ∉ Set.range pos → ((x j).2 (Fin.castLE hk i)).val = 0 ∨
    ∀ z, ((x j).1 (cellIndex h z)).val = 0

variable {base q l y g} {hk : h < 2 ^ k} {x : (Rows m h k d).obj}
  {pos : V ⊕ A ↪ B m} {scale : ℝ}

theorem Encodes.coefficients_eq (e : Encodes base q l y g hk x pos scale) :
    Mixer.coefficients base q l y g = scale ^ 2 • coefficients hk x := by
  funext i z
  rw [contribution]
  simp only [coefficients, Pi.smul_apply, smul_eq_mul]
  rw [← sum_subset (subset_univ (univ.map pos)), sum_map, mul_sum]
  · refine sum_congr rfl (fun t _ => ?_)
    rw [product_eq, e.weights]
    simp only [Mixer.conv, e.loads, Nat.cast_mul, Nat.cast_sum, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  · intro j _ hj
    rw [product_eq]
    rcases e.vacant i j (by simpa using hj) with h | h <;> simp [h]

theorem Encodes.optimal (e : Encodes base q l y g hk x pos scale)
    (hq : ∀ c, q c ≤ h) (t : ℕ) (i : B h) :
    score base q l y g (menu h (choose hk x)).toEquiv t ≤
      score base q l y g (menu h i).toEquiv t := by
  apply sub_nonpos.mp
  rw [Mixer.score_diff _ _ _ _ _ _ _ hq, e.coefficients_eq,
    map_smul, smul_eq_mul, LinearMap.sub_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg scale) (sub_nonpos.mpr (choose_le hk x i))

/-- Computing the winner from short control words gives the same bound
as averaging over nonzero field multipliers. -/
theorem Encodes.bad (e : Encodes base q l y g hk x pos scale)
    (E : V → Finset V) (delay : V → V → ℕ)
    (ends : (Σ c, Cell (q c)) → Bool → Σ v, Cell (base v)) (t : ℕ)
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * delay v u)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (delay v u) else 0) ≤ 1 / 2)
    (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t)
    (hy : ∀ c z, 0 ≤ y c z ∧ y c z ≤ 1 / (2 : ℝ) ^ t)
    (hb : ∀ v, ∑ z, l v z ≤ (2 : ℝ) ^ (base v))
    (hq : ∀ c, q c ≤ h) (hg : 0 < g) :
    badLoad E delay base q ends l y g (menu h (choose hk x)).toEquiv ≤
      144 * resetWeight t / (2 : ℝ) ^ t * (∑ v, ∑ z, l v z) +
        4 * g ^ 2 / (2 : ℝ) ^ t * (∑ c, ∑ z, y c z) := by
  obtain ⟨i, hi⟩ := exists_score base q l y g hl hy hb hq
  exact (bad_le_score E delay base q ends l y g _ drop budget hl hb hg).trans
    ((e.optimal hq t i).trans hi)

end Unification.OmegaNetworks.Assembly.Mixing
end

/-!
# From short records to the reset election

A host row carries one header per possible contact and one for its
own load. A header contains a live bit, a contact bit and a depth.
One local record per block suffices to recover all of the loads at
that position. Global host names do not enter the two lookup tables.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

abbrev Header (k : ℕ) := Format.pair .bit (.pair .bit (.addr k))
abbrev Local (e h k s : ℕ) := Format.pair (.vec e (Header k)) (Num h s)
abbrev Records (m e h k s : ℕ) := Format.vec m (Local e h k s)

variable {m e h k s d : ℕ}

def multiplier (g d : ℕ) (r : (Header k).obj) (j : B k) : B d :=
  let i := r.2.2.val
  Fin.ofNat _ (if r.1 then
    if r.2.1 then if j.val = i then 4 * g ^ 2 else 0
    else if i ≤ j.val then 6 * 2 ^ ((j.val - i + 7) / 8) else 0
  else 0)

def header (x : (Records m e h k s).obj) (t : B (m + e)) :=
  (x (Match.rowIndex m e t).1).1 (Match.rowIndex m e t).2

def digit (get : B s → B e → B d) (x : (Records m e h k s).obj) (t : B (m + e)) (z : B h) :=
  get ((x (Match.rowIndex m e t).1).2 z) (Match.rowIndex m e t).2

def rows (g : ℕ) (get : B s → B e → B d) (x : (Records m e h k s).obj) : (Rows (m + e) h k d).obj :=
  fun t => (digit get x t, multiplier g d (header x t))

variable {V A : Type} [Fintype V] [Fintype A] (base : V → ℕ) (q : A → ℕ)
  (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℕ) (hk : h < 2 ^ k)
  (get : B s → B e → B d) (x : (Records m e h k s).obj) (pos : V ⊕ A ↪ B (m + e)) (scale : ℝ)

omit [Fintype V] [Fintype A] in
theorem encodes (hb : ∀ v, base v ≤ h) (hq : ∀ c, q c ≤ h)
    (hg : 4 * g ^ 2 < 2 ^ d) (hw : 6 * 2 ^ h < 2 ^ d)
    (heads : ∀ v, header x (pos (.inl v)) = (true, false, ⟨base v, (hb v).trans_lt hk⟩))
    (edges : ∀ c, header x (pos (.inr c)) = (true, true, ⟨q c, (hq c).trans_lt hk⟩))
    (idle : ∀ j, j ∉ Set.range pos → (header x j).1 = false ∨
      ∀ z, (digit get x j (cellIndex h z)).val = 0)
    (loads : ∀ t z, signal l y t z = scale * (digit get x (pos t) (cellIndex h z)).val) :
    Encodes base q l y g hk (rows g get x) pos scale := by
  refine ⟨loads, ?_, ?_⟩
  · intro i t
    rcases t with v | c
    · have ht : 6 * 2 ^ ((i.val - base v + 7) / 8) < 2 ^ d :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (show (i.val - base v + 7) / 8 ≤ h by have := i.isLt; omega))).trans_lt hw
      by_cases hi : base v ≤ i.val <;> simp [rows, multiplier, heads, weight, hi, resetWeight, Nat.mod_eq_of_lt ht]
    · by_cases hi : i.val = q c <;> simp [rows, multiplier, edges, weight, hi, Nat.mod_eq_of_lt hg]
  · intro i j hj
    rcases idle j hj with h | h
    · left; simp [rows, multiplier, h]
    · exact .inr h

end Unification.OmegaNetworks.Assembly.Mixing
end

/-! # The load- and weight-extraction network -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing

open Coloring Finset
open scoped Classical

variable {m e h k s d : ℕ} (g : ℕ) (get : B s → B e → B d)

private abbrev Temp (e h k d : ℕ) := Format.pair (Matrix e k d) (Matrix h e d)

private def transpose (x : (Format.vec m (Temp e h k d)).obj) : (Rows (m + e) h k d).obj :=
  fun i => let z := Match.rowIndex m e i
    (fun u => (x z.1).2 u z.2, (x z.1).1 z.2)

def rowKeys (F : Type) [Field F] (h k : ℕ) :=
  insert (graph F (.addr s) (Num e d) get)
    (insert (graph F (Header k) (Num k d) (multiplier g d)) (keys F h d))

theorem rowKeys_size (F : Type) [Field F] (h k : ℕ) : (rowKeys g get F h k).card ≤ 7 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_keys h d) 1)) 1)

def arity (e h k s d : ℕ) := max (4 * precision h d) (max (s + 2 ^ e * d) (2 + k + 2 ^ k * d))

def extractionCost (m e h k s d : ℕ) :=
  2 ^ m * ((2 ^ e + 2 ^ h) * (1 + arity e h k s d)) +
    4 * ((Format.vec m (Temp e h k d)).width + 2 * (Rows (m + e) h k d).width)

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem rowKeys_arity {T : Table F} (ht : T ∈ rowKeys g get F h k) :
    wd T.1 + wd T.2.1 ≤ arity e h k s d := by
  unfold arity
  simp only [rowKeys, mem_insert] at ht
  rcases ht with rfl | rfl | ht
  · simp only [graph, lookup, wd_word, Num, Format.width_vec, Format.width_addr]
    omega
  · simp only [graph, lookup, wd_word, Num, Format.width_vec, Format.width_addr, Header, Format.width_pair]
    rw [Format.width_bit]
    omega
  · exact (arity_keys ht).trans (le_max_left _ _)

private theorem transpose_net :
    Circuit F (.vec m (Temp e h k d)) (Rows (m + e) h k d) transpose
      ((Format.vec m (Temp e h k d)).width + 2 * (Rows (m + e) h k d).width) := by
  refine Circuit.project (fun p =>
    ((Match.rowIndex m e p.1).1, p.2.elim
      (fun t => .inr (t.1, (Match.rowIndex m e p.1).2, t.2))
      (fun t => .inl ((Match.rowIndex m e p.1).2, t)))) ?_
  rintro x ⟨i, t|t⟩ <;> rfl

theorem extract (ha : arity e h k s d ≤ u) (hl : (rowKeys g get F h k : Set _) ⊆ L) :
    Map F u L (Records m e h k s) (Rows (m + e) h k d) (rows g get) (extractionCost m e h k s d) := by
  let a := arity e h k s d
  have hu : 3 ≤ u := by unfold arity precision at ha; omega
  have ht (A D : Format) (f : A.obj → D.obj) (hf : graph F A D f ∈ rowKeys g get F h k) :
      Map F u L A D f (1 + a) := by
    have hb : A.width + D.width ≤ a := by
      simpa only [graph, lookup, wd_word] using rowKeys_arity g get hf
    exact (gate (hb.trans ha) (hl hf)).mono (by omega)
  have hd := Map.vec (t := h) _
    (fun _ => ht (.addr s) (Num e d) get (by simp [rowKeys]))
  have hw := Map.vec (t := e) _
    (fun _ => ht (Header k) (Num k d) (multiplier g d) (by simp [rowKeys]))
  have ht' := Map.vec (t := m) _ (fun _ => hw.par hd)
  exact (ht'.comp (Map.circuit hu transpose_net)).mono (by unfold extractionCost; rw [add_mul])

/-- Only the scalar decoder and width parameters enter the seven labels. -/
theorem elect_records (hk : h < 2 ^ k) (ha : arity e h k s d ≤ u)
    (hl : (rowKeys g get F h k : Set _) ⊆ L) :
    Map F u L (Records m e h k s) (.addr h) (choose hk ∘ rows g get)
      (extractionCost m e h k s d + cost (m + e) h k d) :=
  (extract g get ha hl).comp (compute hk ((le_max_left _ _).trans ha)
    (fun _ ht => hl (mem_insert_of_mem (mem_insert_of_mem ht))))

end Unification.OmegaNetworks.Assembly.Mixing
end

/-!
# Constructing the reset schedule from finite control words

The linear permutation and all base depths are determined from
loads, contact totals and the fixed parameters. No minimization over
completed diagrams is required.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing
open Coloring Packing Finset
open scoped Classical

variable {V A U : Type} [Fintype V] [Fintype A] [Fintype U] {h : ℕ}

def depths (E : V → Finset V) (delay : V → V → ℕ) (a k : ℕ) (l : V → Cell h → ℝ) :=
  baseDepths E delay a (h - k) (fun v => ∑ x, l v x)

theorem depths_spec {E : V → Finset V} {delay : V → V → ℕ} {a t : ℕ}
    (budget : ∀ w, ∑ v, (if w ∈ E v then 1 / (2 : ℝ) ^ (delay v w) else 0) ≤ 1 / 2)
    (gap : a + t ≤ h) (l : V → Cell h → ℝ) (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t) :
    let base := depths E delay a t l
    (∀ v, a ≤ base v ∧ base v ≤ h - t ∧ (∑ x, l v x) ≤ (2 : ℝ) ^ (base v)) ∧
    (∀ v u, u ∈ E v → base u ≤ base v + 8 * delay v u) ∧
    (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, ∑ x, l v x) := by
  apply baseDepths_spec E delay budget a (h - t) (by omega)
  intro v
  refine ⟨sum_nonneg (fun x _ => (hl v x).1), ?_⟩
  calc
    _ ≤ ∑ _x : Cell h, 1 / (2 : ℝ) ^ t := sum_le_sum (fun x _ => (hl v x).2)
    _ = _ := by simp only [sum_const, card_univ, card_cell, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div, div_eq_iff (by positivity : (2 : ℝ) ^ t ≠ 0), ← pow_add, Nat.sub_add_cancel (by omega : t ≤ h)]

/-- Any sufficiently large dyadic parameter with the given error margin
works. Both data fields are explicit. The remaining fields certify them. -/
def schedule (T : Demands V A U h) (E : V → Finset V) (delay : V → V → ℕ)
    (a t : ℕ) (l : V → Cell h → ℝ) (u g ε : ℝ)
    {m k d : ℕ} (hk : h < 2 ^ k) (x : (Rows m h k d).obj)
    {pos : V ⊕ A ↪ B m} {scale : ℝ}
    (correct : Encodes (depths E delay a t l) (contactDepth (depths E delay a t l) T.ends)
      l (T.amounts u) g hk x pos scale)
    (budget : ∀ w, ∑ v, (if w ∈ E v then 1 / (2 : ℝ) ^ (delay v w) else 0) ≤ 1 / 2)
    (gap : a + t ≤ h) (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t)
    (inc : ∀ v z, T.incident u v z ≤ l v z) (hu : 0 < u) (hg : 0 < g)
    (small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * g ^ 2 / (2 : ℝ) ^ t ≤ ε) :
    Schedule T E delay a t l u g ε := by
  let base := depths E delay a t l
  have props := depths_spec budget gap l hl
  refine ⟨base, menu h (choose hk x), fun v => (props.1 v).1, fun v => (props.1 v).2.1,
    fun v => (props.1 v).2.2, props.2.1, props.2.2, ?_, hl, inc, gap, hu, hg⟩
  have hy c z : 0 ≤ T.amounts u c z ∧ T.amounts u c z ≤ 1 / (2 : ℝ) ^ t :=
    ⟨push_nonneg _ _ (fun _ => hu.le) _,
      ((T.amount_le u hu.le c false z).trans (inc _ z)).trans (hl _ z).2⟩
  have hq := T.contact_le base (fun v => ((props.1 v).2.1).trans (Nat.sub_le _ _))
  refine (correct.bad E delay (contactEnd base T.ends) t props.2.1 budget hl hy
    (fun v => (props.1 v).2.2) hq hg).trans ?_
  have mass : 0 ≤ ∑ v, ∑ z, l v z := sum_nonneg (fun v _ => sum_nonneg fun z _ => (hl v z).1)
  have hs : (∑ c, ∑ z, T.amounts u c z) ≤ ∑ v, ∑ z, l v z := by
    refine le_trans ?_ (sum_le_sum fun v _ => sum_le_sum fun z _ => inc v z)
    unfold Demands.amounts Demands.incident
    rw [← Fintype.sum_prod_type (push T.edge _), ← Fintype.sum_prod_type (push _ _),
      sum_push, sum_push]
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    gcongr
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right small mass)
  rw [add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _

end Unification.OmegaNetworks.Assembly.Mixing
end

/-!
# Reading contact loads from local patterns

The neighbor list may repeat the host itself. Choose one column per
oriented core contact, using the occupied column whenever there are
demands. All other columns contribute zero to the mixer score.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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
end Unification.OmegaNetworks.Assembly
end

/-!
# Position and contact rows for the reset

Flatten a host and a short column index. Reserve one column for
the load of the position and one per neighboring host for outgoing
demands. All duplicate and unused contact columns have zero load.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template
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
end Unification.OmegaNetworks.Assembly.Template
end

/-! # Correctness of load extraction from a posting -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Encodes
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

end Unification.OmegaNetworks.Assembly.Template.Encodes
end

/-!
# Computing base depths from the navigation masks

A port may repeat its own host address. Take the maximum of all
reported lower bounds. Missing tethers are harmless when their
delay exceeds the entire range of possible base depths.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Mixing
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

end Unification.OmegaNetworks.Assembly.Mixing

namespace Unification.OmegaNetworks.Assembly.Template.Encodes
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

end Unification.OmegaNetworks.Assembly.Template.Encodes
end

/-!
# Exact summaries of a posted network

The counter and the pattern of a single occurrence determine its
scaled load and its unit counts by outgoing contact. The initial
base depth is read from the sum of these short load words.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template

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
end Unification.OmegaNetworks.Assembly.Template
end

/-! # Selecting a valid reset schedule from a template -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template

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
end Unification.OmegaNetworks.Assembly.Template
end
