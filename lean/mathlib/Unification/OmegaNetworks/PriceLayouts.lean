-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceOccupancy
import Unification.OmegaNetworks.CompressKernels
import Unification.OmegaNetworks.CompressWeight
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open Unification.OmegaNetworks.Compression.Rounds

section
/-! # From compositional networks to indexed wiring diagrams -/

namespace Unification.OmegaNetworks

variable {F : Type} [Field F] {a b c d : Wire} {m n : ℕ}

private def Presents (P : Table F → Prop) (price : Table F → ℕ)
    (a b : Wire) (k : Val a → Val b → F) (m : ℕ) : Prop :=
  ∃ G : Diagram F a b, G.eval = k ∧ (∀ v, P (G.table v)) ∧ ∑ v, price (G.table v) = m

namespace Presents

variable {P : Table F → Prop} {price : Table F → ℕ} {k : Val a → Val b → F}

private theorem empty : Presents P price .unit .unit (fun _ _ => 1) 0 :=
  ⟨.empty F, funext fun x => funext (Diagram.eval_empty x), fun v => v.elim, by simp⟩

private theorem table (h : P ⟨a, b, k⟩) : Presents P price a b k (price ⟨a, b, k⟩) :=
  ⟨.single k, funext fun x => funext (Diagram.eval_single k x), fun _ => h, Fintype.sum_unique _⟩

private theorem par {l : Val c → Val d → F}
    (h : Presents P price a b k m) (g : Presents P price c d l n) :
    Presents P price (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n) := by
  obtain ⟨G, rfl, hk, rfl⟩ := h
  obtain ⟨H, rfl, hl, rfl⟩ := g
  refine ⟨G.par H, funext fun x => funext (Diagram.eval_par G H x), ?_, Fintype.sum_sum_type _⟩
  rintro (v | v)
  · exact hk v
  · exact hl v

private theorem trace {l : Val (.pair a c) → Val (.pair b c) → F}
    (h : Presents P price (.pair a c) (.pair b c) l m) :
    Presents P price a b (fun x y => ∑ z : Val c, l (x, z) (y, z)) m := by
  obtain ⟨G, rfl, hp, hm⟩ := h
  exact ⟨G.close, funext fun x => funext (G.eval_close x), hp, hm⟩

private theorem rename {f : Val c → Val a} {g : Val d → Val b}
    (h : Presents P price a b k m) (hf : Rewire c a f) (hg : Rewire d b g) :
    Presents P price c d (fun x y => k (f x) (g y)) m := by
  obtain ⟨G, rfl, hp, hm⟩ := h
  obtain ⟨f, rfl⟩ := hf.reindex_exists
  obtain ⟨g, rfl⟩ := hg.reindex_exists
  exact ⟨G.rename f g, funext fun x => funext (G.eval_rename f g x), hp, hm⟩

private theorem comp {l : Val b → Val c → F}
    (h : Presents P price a b k m) (g : Presents P price b c l n) :
    Presents P price a c (fun x y => ∑ z : Val b, k x z * l z y) (m + n) :=
  ((h.par g).rename (.id _) (.swap _ _)).trace

end Presents

private def arity (A : Table F) := wd A.1 + wd A.2.1

variable {k : Val a → Val b → F}

theorem Net.compressionDiagram (h : Net F a b k m) :
    ∃ G : Diagram F a b, G.eval = k ∧ G.Trivalent ∧ Fintype.card G.V = m := by
  have hp : Presents (fun A => arity A ≤ 3) (fun _ => 1) a b k m := by
    induction h with
    | empty => exact .empty
    | table _ _ _ h => exact .table h
    | par _ _ ih ig => exact ih.par ig
    | comp _ _ ih ig => exact ih.comp ig
    | trace _ ih => exact ih.trace
    | pre _ hr ih => exact ih.rename hr (.id _)
    | post _ hr ih => exact ih.rename (.id _) hr
  obtain ⟨G, hg, ht, hm⟩ := hp
  exact ⟨G, hg, ht, by simpa using hm⟩

end Unification.OmegaNetworks
end

section
/-!
# Canonical dyadic allocation

A slot contains a processor number or a sentinel larger than every
processor number. Ordering the slots of each capacity makes the assignment
unique. Otherwise the contraction could count a transcript several times.
-/

namespace Unification.OmegaNetworks.Compression.Transcript
open Finset

def seats (P V j : ℕ) := min P (2 * V / 2 ^ j)

abbrev Slot (P V k : ℕ) := Σ j : Fin (k + 1), Fin (seats P V j.val)

def capacity {P V k : ℕ} (s : Slot P V k) := 2 ^ s.1.val

theorem card_slots (P V k : ℕ) : Fintype.card (Slot P V k) ≤ (k + 1) * P := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (k + 1), P := sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp

theorem sum_capacity (P V k : ℕ) : ∑ s : Slot P V k, capacity s ≤ (k + 1) * (2 * V) := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : Fin (k + 1), 2 * V := by
      apply sum_le_sum
      intro j _
      simp only [capacity, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    _ = _ := by simp

theorem pow_clog_le_twice {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases h : 1 < x
  · have hlt := Nat.pow_pred_clog_lt_self 2 h
    have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) h
    rw [show Nat.clog 2 x = (Nat.clog 2 x).pred + 1 from (Nat.succ_pred_eq_of_pos hpos).symm, pow_succ']
    omega
  · have : x = 1 := by omega
    subst x
    decide

end Unification.OmegaNetworks.Compression.Transcript
end

section
/-!
# Realizing a weighted sum of products

Each factor receives its own list of argument positions from a common
tape. Positions may be repeated or unused. Summation is over all private
bits, with multiplicity, in the ground field.
-/

namespace Unification.OmegaNetworks.Compression

variable {F : Type} [Field F] {a b : Wire} {u s : ℕ} {L : Set (Table F)}

namespace Transcript

open Install

variable {I : Type} [Fintype I] (A : I → Wire) (k : (i : I) → Val (A i) → F)
variable (cost : I → ℕ)

-- Collect the factor tables first. Duplicating the tape once per factor
-- would charge the entire tape even for a local read.
private theorem collect {c : Wire} (read : (i : I) → slots (A i) → slots c)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ (d : Wire) (r : slots d → slots c) (f : Val d → F) (t : ℕ),
      Wide F u L d .unit (fun x _ => f x) t ∧
      t ≤ ∑ i, cost i ∧ ∀ x, f (project r x) = ∏ i, k i (project (read i) x) := by
  classical
  generalize (Finset.univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => exact ⟨.unit, Empty.elim, fun _ => 1, 0, .empty, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨d, r, f, t, hf, ht, he⟩ := ih
    obtain ⟨n, hn, hk⟩ := h i
    refine ⟨.pair (A i) d, Sum.elim (read i) r, fun x => k i x.1 * f x.2, n + t,
      (hk.par hf).post (.unit' _), by rw [Finset.sum_insert hi]; omega, ?_⟩
    intro x
    rw [Finset.prod_insert hi, ← he]
    rfl

variable {c : Wire} (read : (i : I) → slots (A i) → slots (.pair (.pair a b) c))

def value (x : Val a) (y : Val b) :=
  ∑ z : Val c, ∏ i, k i (project (read i) ((x, y), z))

private theorem close (hu : 3 ≤ u) {v : ℕ} (f : Val (.pair (.pair a b) c) → F)
    (hf : Wide F u L (.pair (.pair a b) c) .unit (fun x _ => f x) v) :
    ∃ s ≤ v + 4 * (wd b + wd c), Wide F u L a b (fun x y => ∑ z : Val c, f ((x, y), z)) s := by
  obtain ⟨t, ht, cup⟩ := (Net.cup F b).includeWide (L := L) hu
  have ones (d : Wire) : Net F .unit d (fun _ _ => 1) (wd d) := by
    induction d with
    | bit => exact .table _ _ _ (by decide)
    | unit => exact .empty
    | pair _ _ ih ig => simpa only [wd, one_mul] using (ih.par ig).pre (.unit' _)
  obtain ⟨q, hq, free⟩ := (ones c).includeWide (L := L) hu
  have h₁ := ((hf.par free).pre (.unit' _)).trace
  have h₂ := (((h₁.par cup).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + q + t, by omega, ?_⟩
  simpa only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h₂

theorem wide (hu : 3 ≤ u)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ s ≤ 8 * (wd a + wd b + wd c) + 9 * ∑ i, cost i, Wide F u L a b (value A k read) s := by
  obtain ⟨d, r, f, t, hf, ht, he⟩ := collect A k cost read h
  obtain ⟨n, hn, hp⟩ := project_net F r
  obtain ⟨v, hv, hp⟩ := hp.includeWide (L := L) hu
  have hall : Wide F u L (.pair (.pair a b) c) .unit
      (fun x _ => ∏ i, k i (project (read i) x)) (v + t) := by
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
      using hp.comp hf
  obtain ⟨s, hs, hw⟩ := close hu _ hall
  have hw' := hf.width
  simp only [wd] at hn hw'
  exact ⟨s, by omega, hw⟩

end Transcript
end Unification.OmegaNetworks.Compression
end

/-! # A fixed weighted transcript on named bits -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Transcript
open Install Classical

variable {F I X Y : Type} [Field F] [Fintype I] [Fintype X] [Fintype Y]
variable {Z : I → Type} [∀ i, Fintype (Z i)]

/-- A value for each possible assignment, obtained by summing over all
hidden bits. Each local factor addresses the public or the hidden tape. -/
def weightedSum (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y)
    (x : X → Bool) : F :=
  ∑ y : Y → Bool, ∏ i, k i (Sum.elim x y ∘ read i)

/-- The cost here counts all ports, including both ends of every wire. -/
def WideWeight (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    {X : Type} (f : (X → Bool) → F) (m : ℕ) : Prop :=
  ∀ (a : Wire) (i : X ≃ slots a), ∃ v ≤ m, Wide F u L a .unit (fun x _ => f (bits a x ∘ i)) v

variable {u : ℕ} {L : Set (Table F)}

omit [Fintype X] in
theorem of_weight {f : (X → Bool) → F} {n : ℕ} (hu : 3 ≤ u) (h : Weight F f n) :
    WideWeight F u L f (4 * n) := by
  intro a i
  obtain ⟨w, hw, h⟩ := h a i
  obtain ⟨v, hv, h⟩ := h.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left 4 hw), h⟩

variable (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y) (cost : I → ℕ)

theorem wide_sum (hu : 3 ≤ u) (h : ∀ i, WideWeight F u L (k i) (cost i)) :
    WideWeight F u L (weightedSum k read)
      (8 * (Fintype.card X + Fintype.card Y) + 9 * ∑ i, cost i) := by
  intro a ix
  let c := word (Fintype.card Y)
  let iy : Y ≃ slots (word (Fintype.card Y)) := Fintype.equivOfCardEq (by simp)
  let A := fun i => word (Fintype.card (Z i))
  let iz (i : I) : Z i ≃ slots (word (Fintype.card (Z i))) := Fintype.equivOfCardEq (by simp)
  let f (i : I) (x : Val (A i)) := k i (bits (A i) x ∘ iz i)
  let place : X ⊕ Y → slots (.pair (.pair a .unit) c) :=
    Sum.elim (fun x => .inl (.inl (ix x))) (fun y => .inr (iy y))
  let r (i : I) := place ∘ read i ∘ (iz i).symm
  obtain ⟨s, hs, hv⟩ := wide A f cost r hu (fun i => h i _ (iz i))
  refine ⟨s, by simpa [wd, c, Fintype.card_congr ix] using hs, ?_⟩
  have he : value (a := a) (b := .unit) (c := c) A f r = fun x _ => weightedSum k read (bits a x ∘ ix) := by
    funext x t
    unfold value weightedSum
    let e := (bits c).trans (iy.symm.arrowCongr (Equiv.refl Bool))
    refine @Fintype.sum_equiv (Val c) (Y → Bool) F (valFintype c) _ _ e _ _ ?_
    intro y
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (k i)
    funext z
    simp only [Function.comp_apply, bits_project, r, Equiv.symm_apply_apply]
    cases read i z <;> rfl
  rwa [he] at hv

end Unification.OmegaNetworks.Compression.Transcript
end

/-! # Indexing independent copies of a bit bundle -/

namespace Unification.OmegaNetworks.Compression.Diagonal

private def nextPort {α β : Type} {d : ℕ} (e : β ≃ Fin d × α) :
    α ⊕ β ≃ Fin (d + 1) × α where
  toFun := Sum.elim (fun i => (0, i)) (fun j => ((e j).1.succ, (e j).2))
  invFun := fun p => Fin.cases (.inl p.2) (fun i => .inr (e.symm (i, p.2))) p.1
  left_inv := by rintro (i | j) <;> simp
  right_inv := by
    rintro ⟨j, i⟩
    induction j using Fin.cases <;> simp

/-- The first copy has index zero. Positions inside each copy are unchanged. -/
def port (a : Wire) : (d : ℕ) → slots (copies a d) ≃ Fin d × slots a
  | 0 => (Equiv.equivEmpty _).symm
  | d + 1 => nextPort (port a d)

def bundle (a : Wire) : (d : ℕ) → (Fin d → Val a) → Val (copies a d)
  | 0, _ => ()
  | d + 1, x => (x 0, bundle a d (fun i => x i.succ))

theorem bits_bundle (a : Wire) (d : ℕ) (x : Fin d → Val a) (i : slots (copies a d)) :
    bits (copies a d) (bundle a d x) i = bits a (x (port a d i).1) (port a d i).2 := by
  induction d with
  | zero => exact i.elim
  | succ d ih =>
    cases i with
    | inl i => rfl
    | inr i => exact ih (fun j => x j.succ) i

theorem power_bundle {F : Type} [Field F] {a b : Wire} (k : Val a → Val b → F)
    (d : ℕ) (x : Fin d → Val a) (y : Fin d → Val b) :
    power k d (bundle a d x) (bundle b d y) = ∏ i, k (x i) (y i) := by
  induction d with
  | zero => simp [power]
  | succ d ih => rw [Fin.prod_univ_succ, bundle, bundle, power, ih]

end Unification.OmegaNetworks.Compression.Diagonal

/-!
# Encoding finite internal states

A bundle has its own finite alphabet and an injective binary code.
The local table gives zero to invalid codes. This preserves the
contraction even when an alphabet is empty or a bundle has width zero.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout
open Classical Finset

def binaryCode (X : Type) [Fintype X] (n : ℕ) (h : Fintype.card X ≤ 2 ^ n) :
    X ↪ (Fin n → Bool) := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

structure Bundled (F : Type) (a b : Wire) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  state : E → Type
  [fs : ∀ e, Fintype (state e)]
  width : E → ℕ
  code : ∀ e, state e ↪ (Fin (width e) → Bool)
  src : E → V
  dst : E → V
  left : slots a → V
  right : slots b → V
  station : V → Val a → Val b → (∀ e, state e) → F
  locality : ∀ v x y z x' y' z',
    (∀ i, left i = v → bits a x i = bits a x' i) →
    (∀ i, right i = v → bits b y i = bits b y' i) →
    (∀ e, src e = v ∨ dst e = v → z e = z' e) →
    station v x y z = station v x' y' z'

attribute [instance] Bundled.fv Bundled.fe Bundled.fs

namespace Bundled
variable {F : Type} {a b : Wire} (G : Bundled F a b)

abbrev Bit := Σ e, Fin (G.width e)
abbrev State := ∀ e, G.state e

def pack (s : G.State) (i : G.Bit) : Bool := G.code i.1 (s i.1) i.2

theorem pack_injective : Function.Injective G.pack := by
  intro x y h
  funext e
  exact (G.code e).injective (funext fun k => congrFun h ⟨e, k⟩)

def eval [Field F] (x : Val a) (y : Val b) := ∑ s : G.State, ∏ v, G.station v x y s

def incoming : slots a ⊕ G.Bit → G.V := Sum.elim G.left (fun i => G.src i.1)
def outgoing : slots b ⊕ G.Bit → G.V := Sum.elim G.right (fun i => G.dst i.1)

private def Valid (v : G.V) (x : slots a ⊕ G.Bit → Bool) (y : slots b ⊕ G.Bit → Bool)
    (s : G.State) : Prop :=
  (∀ i, G.src i.1 = v → G.pack s i = x (.inr i)) ∧
  (∀ i, G.dst i.1 = v → G.pack s i = y (.inr i))

variable [Field F]

def weight (v : G.V) (x : slots a ⊕ G.Bit → Bool) (y : slots b ⊕ G.Bit → Bool) : F :=
  if h : ∃ s, G.Valid v x y s then
    G.station v ((bits a).symm (x ∘ .inl)) ((bits b).symm (y ∘ .inl)) h.choose
  else 0

private theorem weight_read (v : G.V) {x y} {s : G.State} (h : G.Valid v x y s) :
    G.weight v x y = G.station v ((bits a).symm (x ∘ .inl)) ((bits b).symm (y ∘ .inl)) s := by
  have hs : ∃ s, G.Valid v x y s := ⟨s, h⟩
  rw [weight, dite_eq_left hs]
  apply G.locality _ _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  intro e he
  apply (G.code e).injective
  funext i
  rcases he with he | he
  · exact (hs.choose_spec.1 ⟨e, i⟩ he).trans (h.1 ⟨e, i⟩ he).symm
  · exact (hs.choose_spec.2 ⟨e, i⟩ he).trans (h.2 ⟨e, i⟩ he).symm

theorem local_weight : Diagram.Local G.incoming G.outgoing G.weight := by
  intro v x y x' y' hx hy
  have he (s : G.State) : G.Valid v x y s ↔ G.Valid v x' y' s := by
    constructor
    · exact fun h => ⟨fun i hi => (h.1 i hi).trans (hx (.inr i) hi),
        fun i hi => (h.2 i hi).trans (hy (.inr i) hi)⟩
    · exact fun h => ⟨fun i hi => (h.1 i hi).trans (hx (.inr i) hi).symm,
        fun i hi => (h.2 i hi).trans (hy (.inr i) hi).symm⟩
  by_cases h : ∃ s, G.Valid v x y s
  · obtain ⟨s, hs⟩ := h
    rw [G.weight_read v hs, G.weight_read v ((he s).mp hs)]
    apply G.locality
    · simpa [incoming] using fun i hi => hx (.inl i) hi
    · simpa [outgoing] using fun i hi => hy (.inl i) hi
    · exact fun _ _ => rfl
  · simp only [weight, ← he, dite_eq_right h]

abbrev diagram := Diagram.ofLocal G.incoming G.outgoing G.weight

theorem source (e : G.Bit) : G.diagram.source e = G.src e.1 := rfl

theorem target (e : G.Bit) : G.diagram.target e = G.dst e.1 := rfl

theorem vertex (x : Val a) (y : Val b) (s : G.State) (v : G.V) :
    G.diagram.vertex x y (G.pack s) v = G.station v x y s := by
  rw [Diagram.vertex_ofLocal _ _ _ G.local_weight, G.weight_read v (s := s)]
  · simp [Function.comp_def]
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem invalid (x : Val a) (y : Val b) (z : G.Bit → Bool) (h : z ∉ Set.range G.pack) :
    ∏ v : G.V, G.diagram.vertex x y z v = 0 := by
  by_contra! hn
  have he (e : G.E) : ∃ t, ∀ k, G.code e t k = z ⟨e, k⟩ := by
    have hv := prod_ne_zero_iff.mp hn (G.src e) (mem_univ _)
    rw [Diagram.vertex_ofLocal _ _ _ G.local_weight, weight] at hv
    split_ifs at hv with hs
    · exact ⟨hs.choose e, fun k => hs.choose_spec.1 ⟨e, k⟩ rfl⟩
    · contradiction
  choose s hs using he
  exact h ⟨s, funext fun i => hs i.1 i.2⟩

theorem eval_diagram : G.diagram.eval = G.eval := by
  funext x y
  unfold Diagram.eval
  symm
  calc
    G.eval x y = ∑ z ∈ univ.image G.pack, ∏ v : G.V, G.diagram.vertex x y z v := by
      rw [sum_image G.pack_injective.injOn]
      simp only [vertex, eval]
    _ = _ := sum_subset (subset_univ _) (fun z _ hz => G.invalid x y z (by simpa using hz))
    _ = _ := by congr!

omit [Field F] in
theorem card_bits (p : G.E → Prop) [DecidablePred p] :
    Fintype.card {i : G.Bit // p i.1} = ∑ e, if p e then G.width e else 0 := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  by_cases he : p e <;> simp [he]

omit [Field F] in
private theorem card_end {I : Type} [Fintype I] (p : I → G.V) (q : G.E → G.V) (v : G.V) :
    Fintype.card {i : I ⊕ G.Bit // Sum.elim p (fun j => q j.1) i = v} =
      Fintype.card {i // p i = v} + ∑ e, if q e = v then G.width e else 0 := by
  rw [← G.card_bits (fun e => q e = v)]
  simp only [Fintype.card_subtype, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr!

def arity (v : G.V) : ℕ :=
  Fintype.card {i // G.left i = v} + Fintype.card {i // G.right i = v} +
    (∑ e, if G.src e = v then G.width e else 0) + (∑ e, if G.dst e = v then G.width e else 0)

theorem arity_diagram (v : G.V) : G.diagram.arity v = G.arity v := by
  rw [Diagram.arity_ofLocal]
  unfold incoming outgoing arity
  rw [G.card_end, G.card_end]
  omega

theorem divisible (v w : G.V) (u : ℕ) (h : ∀ e, G.src e = v → G.dst e = w → u ∣ G.width e) :
    u ∣ Fintype.card {i : G.diagram.E // G.diagram.source i = v ∧ G.diagram.target i = w} := by
  rw [show Fintype.card {i : G.diagram.E // G.diagram.source i = v ∧ G.diagram.target i = w} =
    ∑ e, if G.src e = v ∧ G.dst e = w then G.width e else 0 from
      G.card_bits (fun e => G.src e = v ∧ G.dst e = w)]
  apply dvd_sum
  intro e _
  split_ifs with he
  · exact h e he.1 he.2
  · exact dvd_zero _

end Bundled
end Unification.OmegaNetworks.Compression.Sphere.Layout

section
/-! # Removing scalar stations from a diagram -/

namespace Unification.OmegaNetworks.Compression.Rounds.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private theorem slot_pos {d : Wire} (i : slots d) : 0 < wd d :=
  (card_slots d) ▸ Fintype.card_pos_iff.mpr ⟨i⟩

private def keepSlots (d : G.V → Wire) (h : ∀ v, wd (d v) ≤ G.arity v) :
    (Σ v : {v // 0 < G.arity v}, slots (d v.val)) ≃ Σ v, slots (d v) where
  toFun i := ⟨i.1.val, i.2⟩
  invFun i := ⟨⟨i.1, (slot_pos i.2).trans_le (h i.1)⟩, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every wire end already belongs to a station of positive arity. -/
abbrev prune : Diagram F a b where
  V := {v : G.V // 0 < G.arity v}
  E := G.E
  table v := G.table v.val
  src := (G.keepSlots (fun v => (G.table v).1) (fun _ => Nat.le_add_right _ _)).trans G.src
  dst := (G.keepSlots (fun v => (G.table v).2.1) (fun _ => Nat.le_add_left _ _)).trans G.dst

theorem arity_prune (v : G.prune.V) : G.prune.arity v = G.arity v.val := rfl

theorem source_prune (e : G.E) : (G.prune.source e).val = G.source e := rfl

theorem target_prune (e : G.E) : (G.prune.target e).val = G.target e := rfl

private theorem scalar_vertex (v : G.V) (hv : ¬0 < G.arity v)
    (x x' : Val a) (y y' : Val b) (z z' : G.E → Bool) :
    G.vertex x y z v = G.vertex x' y' z' v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · exact (hv ((slot_pos i).trans_le (Nat.le_add_right _ _))).elim
  · exact (hv ((slot_pos i).trans_le (Nat.le_add_left _ _))).elim

/-- The product of the removed tables is independent of all bit assignments.
It may vanish, so we factor it out without dividing by it. -/
theorem eval_prune [Field F] : ∃ c : F, ∀ x y, c * G.prune.eval x y = G.eval x y := by
  classical
  let x₀ := (bits a).symm (fun _ => false)
  let y₀ := (bits b).symm (fun _ => false)
  refine ⟨∏ v : {v // ¬0 < G.arity v}, G.vertex x₀ y₀ (fun _ => false) v.val, ?_⟩
  intro x y
  rw [eval, eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_comm, ← Fintype.prod_subtype_mul_prod_subtype (fun v => 0 < G.arity v)
    (G.vertex x y z)]
  apply congrArg
  exact Finset.prod_congr rfl fun v _ => G.scalar_vertex v.val v.property _ _ _ _ _ _

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end

/-! # Independent copies of a directed network -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Diagram
open Classical Compression.Diagonal

variable {F I : Type} {n : ℕ} {a b : Wire} (G : Diagram F a b) (c : I ≃ Fin n)

private def collect (Z : G.V → Type) : (Σ q : I × G.V, Z q.2) ≃ I × (Σ v, Z v) where
  toFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def io (d : Wire) (Z : G.V → Type) (p : (Σ v, Z v) ≃ slots d ⊕ G.E) :
    (Σ q : I × G.V, Z q.2) ≃ slots (copies d n) ⊕ (I × G.E) :=
  (G.collect Z).trans <| ((Equiv.refl I).prodCongr p).trans <|
    (Equiv.prodSumDistrib _ _ _).trans <|
      (((c.prodCongr (.refl _)).trans (port d n).symm).sumCongr (.refl _))

abbrev replicate [Fintype I] : Diagram F (copies a n) (copies b n) where
  V := I × G.V
  E := I × G.E
  table v := G.table v.2
  src := G.io c a (fun v => slots (G.table v).1) G.src
  dst := G.io c b (fun v => slots (G.table v).2.1) G.dst

private theorem read_io (d : Wire) (Z : G.V → Type) (p : (Σ v, Z v) ≃ slots d ⊕ G.E)
    (x : Fin n → Val d) (z : I → G.E → Bool) (i : I) (v : G.V) (t : Z v) :
    Sum.elim (bits (copies d n) (bundle d n x)) (Function.uncurry z)
      (G.io c d Z p ⟨(i, v), t⟩) = Sum.elim (bits d (x (c i))) (z i) (p ⟨v, t⟩) := by
  change Sum.elim _ _ (Sum.map _ _ (Equiv.prodSumDistrib I _ _ (i, p ⟨v, t⟩))) = _
  cases p ⟨v, t⟩ with
  | inl s =>
    change bits (copies d n) (bundle d n x) ((port d n).symm (c i, s)) = _
    simp [bits_bundle]
  | inr e => rfl

private theorem bundle_surj (d : Wire) (n : ℕ) : Function.Surjective (bundle d n) := by
  intro x
  let v := fun i => (bits d).symm (fun s => bits (copies d n) x ((port d n).symm (i, s)))
  refine ⟨v, (bits _).injective (funext fun s => ?_)⟩
  simp only [bits_bundle, v, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]

variable [Fintype I]

@[simp] theorem source_replicate (i : I) (e : G.E) :
    (G.replicate c).source (i, e) = (i, G.source e) := rfl

@[simp] theorem target_replicate (i : I) (e : G.E) :
    (G.replicate c).target (i, e) = (i, G.target e) := rfl

theorem vertex_replicate (x : Fin n → Val a) (y : Fin n → Val b) (z : I → G.E → Bool)
    (i : I) (v : G.V) :
    (G.replicate c).vertex (bundle a n x) (bundle b n y) (Function.uncurry z) (i, v) =
      G.vertex (x (c i)) (y (c i)) (z i) v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext t
  · exact G.read_io c a _ G.src x z i v t
  · exact G.read_io c b _ G.dst y z i v t

private theorem eval_curry [Field F] {E : Type} [Fintype E] (e : G.E ≃ I × E) (x : Val a) (y : Val b) :
    G.eval x y = ∑ z : I → E → Bool, ∏ v, G.vertex x y (Function.uncurry z ∘ e) v := by
  let q := (e.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry I E Bool)
  unfold eval
  rw [← q.symm.sum_comp]
  rfl

theorem eval_replicate [Field F] : (G.replicate c).eval = power G.eval n := by
  funext x y
  obtain ⟨X, rfl⟩ := bundle_surj _ _ x
  obtain ⟨Y, rfl⟩ := bundle_surj _ _ y
  rw [power_bundle, ← c.prod_comp]
  rw [eval_curry (G.replicate c) (I := I) (E := G.E) (Equiv.refl _)]
  unfold eval
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl
    (fun v _ => G.vertex_replicate c X Y z i v))

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end

/-!
# Padding ordered bundles of parallel wires

Collect the bits between each ordered pair of stations, then extend
their binary word by zeros. Empty bundles remain empty.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Diagram

open Finset Sphere.Layout
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b)

def width (v w : G.V) : ℕ := Fintype.card {e // G.source e = v ∧ G.target e = w}

def padWidth (R n : ℕ) : ℕ := n + if R ∣ n then 0 else R - n % R

@[simp] theorem padWidth_zero (R : ℕ) : padWidth R 0 = 0 := by simp [padWidth]

theorem le_padWidth (R n : ℕ) : n ≤ padWidth R n := Nat.le_add_right _ _

theorem padWidth_le (R n : ℕ) : padWidth R n ≤ n + R := by
  unfold padWidth
  split_ifs <;> omega

theorem dvd_padWidth {R : ℕ} (hR : 0 < R) (n : ℕ) : R ∣ padWidth R n := by
  unfold padWidth
  split_ifs with hd
  · simpa using hd
  · refine ⟨n / R + 1, ?_⟩
    rw [mul_add, mul_one]
    have := Nat.mod_add_div n R
    have := Nat.mod_lt n hR
    omega

private abbrev Bundle (p : G.V × G.V) := {e // G.source e = p.1 ∧ G.target e = p.2}

private def padCode (R : ℕ) (p : G.V × G.V) :
    (G.Bundle p → Bool) ↪ (Fin (padWidth R (G.width p.1 p.2)) → Bool) where
  toFun z i := if hi : i.val < G.width p.1 p.2 then
    z ((Fintype.equivFin (G.Bundle p)).symm ⟨i.val, hi⟩) else false
  inj' x y he := by
    funext e
    let i := Fintype.equivFin (G.Bundle p) e
    have hi : i.val < G.width p.1 p.2 := i.isLt
    have h := congrFun he ⟨i.val, hi.trans_le (le_padWidth R _)⟩
    simp only [dite_eq_left hi] at h
    change x ((Fintype.equivFin _).symm i) = y ((Fintype.equivFin _).symm i) at h
    simpa only [i, Equiv.symm_apply_apply] using h

private def bundleBits : (∀ p, G.Bundle p → Bool) ≃ (G.E → Bool) where
  toFun z e := z (G.source e, G.target e) ⟨e, rfl, rfl⟩
  invFun z _ e := z e.val
  left_inv z := by
    funext p e
    rcases p with ⟨v, w⟩
    rcases e with ⟨e, hv, hw⟩
    cases hv
    cases hw
    rfl
  right_inv _ := rfl

private abbrev padded (R : ℕ) : Bundled F a b where
  V := G.V
  E := G.V × G.V
  state p := G.Bundle p → Bool
  width p := padWidth R (G.width p.1 p.2)
  code := G.padCode R
  src := Prod.fst
  dst := Prod.snd
  left i := (G.src.symm (.inl i)).1
  right i := (G.dst.symm (.inl i)).1
  station v x y z := G.vertex x y (G.bundleBits z) v
  locality v x y z x' y' z' hx hy hz := by
    apply G.local_weight
    · rintro (i | e) hi
      · exact hx i hi
      · exact congrFun (hz (G.source e, G.target e) (.inl hi)) ⟨e, rfl, rfl⟩
    · rintro (i | e) hi
      · exact hy i hi
      · exact congrFun (hz (G.source e, G.target e) (.inr hi)) ⟨e, rfl, rfl⟩

variable [Field F]

abbrev pad (R : ℕ) : Diagram F a b := (G.padded R).diagram

theorem eval_pad (R : ℕ) : (G.pad R).eval = G.eval := by
  refine (G.padded R).eval_diagram.trans ?_
  let : DecidableEq (G.V × G.V) := Classical.typeDecidableEq _
  funext x y
  unfold Bundled.eval eval
  apply Fintype.sum_equiv G.bundleBits
  exact fun _ => rfl

theorem width_pad (R : ℕ) (v w : G.V) :
    (G.pad R).width v w = padWidth R (G.width v w) := by
  trans ∑ p : G.V × G.V, if p.1 = v ∧ p.2 = w then padWidth R (G.width p.1 p.2) else 0
  · exact (G.padded R).card_bits (fun p => p.1 = v ∧ p.2 = w)
  · rw [Fintype.sum_prod_type]
    simp [ite_and]

theorem divisible_pad {R : ℕ} (hR : 0 < R) (v w : G.V) : R ∣ (G.pad R).width v w := by
  rw [width_pad]
  exact dvd_padWidth hR _

theorem contact_pad (R : ℕ) (e : (G.pad R).E) :
    ∃ t : G.E, G.source t = (G.pad R).source e ∧ G.target t = (G.pad R).target e := by
  have hp : 0 < G.width e.1.1 e.1.2 := by
    have he : 0 < padWidth R (G.width e.1.1 e.1.2) := Nat.zero_lt_of_lt e.2.isLt
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, padWidth_zero] at he
    exact he.false
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨t.val, t.property⟩

private def outerArity (v : G.V) :=
  Fintype.card {i // (G.src.symm (.inl i)).1 = v} +
  Fintype.card {i // (G.dst.symm (.inl i)).1 = v}

omit [Field F] in
private theorem arity_width (v : G.V) :
    G.arity v = G.outerArity v + ∑ w, (G.width v w + G.width w v) := by
  have row : (∑ w, G.width v w) = ∑ e, if G.source e = v then 1 else 0 := by
    simp only [width, Fintype.card_subtype, card_filter]
    rw [sum_comm]
    simp [and_comm (a := G.source _ = v), ite_and]
  have col : (∑ w, G.width w v) = ∑ e, if G.target e = v then 1 else 0 := by
    simp only [width, Fintype.card_subtype, card_filter]
    rw [sum_comm]
    simp [ite_and]
  rw [sum_add_distrib, row, col, ← G.degree, Fintype.card_subtype, card_filter, Fintype.sum_sum_type]
  simp only [outerArity, Fintype.card_subtype, card_filter, Fintype.sum_sum_type, station,
    Sum.elim_inl, Sum.elim_inr, source, target]
  ac_rfl

private theorem arity_pad_eq (R : ℕ) (v : G.V) :
    (G.pad R).arity v = G.outerArity v +
      ∑ w, (padWidth R (G.width v w) + padWidth R (G.width w v)) := by
  rw [arity_width]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [width_pad, width_pad]

theorem arity_le_pad (R : ℕ) (v : G.V) : G.arity v ≤ (G.pad R).arity v := by
  rw [arity_pad_eq, arity_width]
  exact Nat.add_le_add_left (sum_le_sum fun w _ =>
    Nat.add_le_add (le_padWidth R (G.width v w)) (le_padWidth R (G.width w v))) _

theorem arity_pad (R : ℕ) (v : G.V) :
    (G.pad R).arity v ≤ G.arity v + 2 * R * Fintype.card {w // 0 < G.width v w ∨ 0 < G.width w v} := by
  rw [arity_pad_eq, arity_width, Fintype.card_subtype, card_filter, mul_sum, add_assoc,
    ← sum_add_distrib]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro w _
  split_ifs with hw
  · have := padWidth_le R (G.width v w)
    have := padWidth_le R (G.width w v)
    omega
  · have h₁ : G.width v w = 0 := by omega
    have h₂ : G.width w v = 0 := by omega
    simp [h₁, h₂]

theorem arity_pad_le_twice (R : ℕ) (h : ∀ v w, 0 < G.width v w → R ≤ G.width v w) (v : G.V) :
    (G.pad R).arity v ≤ 2 * G.arity v := by
  have hw (v w : G.V) : padWidth R (G.width v w) ≤ 2 * G.width v w := by
    by_cases hz : G.width v w = 0
    · simp [hz]
    · have := h v w (Nat.pos_of_ne_zero hz)
      have := padWidth_le R (G.width v w)
      omega
  rw [arity_pad_eq, arity_width, mul_add, mul_sum]
  apply Nat.add_le_add (by omega)
  exact sum_le_sum fun w _ => by rw [mul_add]; exact Nat.add_le_add (hw v w) (hw w v)

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end
