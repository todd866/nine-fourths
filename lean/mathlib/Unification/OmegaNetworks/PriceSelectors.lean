-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceLayouts
import Unification.OmegaNetworks.CompressClosed
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Unique codes for expansion choices

Dependent sums concatenate stage codes. Products assign a separate
field to each independent local choice. Out-of-range indices are
rejected and padding gives no extra multiplicity.
-/

namespace Unification.OmegaNetworks.Compression.Transcript

structure Selector (I C : Type) where
  write : I → C
  read : C → Option I
  valid : ∀ c i, read c = some i ↔ c = write i

namespace Selector

variable {I C D : Type}

theorem injective (S : Selector I C) : Function.Injective S.write := by
  intro i j he
  exact Option.some.inj (((S.valid _ i).mpr rfl).symm.trans ((S.valid _ j).mpr he))

def ordinal (n k : ℕ) (h : n ≤ k) : Selector (Fin n) (Fin k) where
  write := Fin.castLE h
  read c := if hc : c.val < n then some ⟨c.val, hc⟩ else none
  valid c i := by
    split
    · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_castLE]
    · rename_i hc
      simp only [reduceCtorEq, false_iff]
      rintro rfl
      exact hc i.isLt

def relabel (S : Selector I C) (e : C ≃ D) : Selector I D where
  write i := e (S.write i)
  read d := S.read (e.symm d)
  valid d i := by rw [S.valid, e.symm_apply_eq]

/-- A branch can determine the next menu. -/
def bind {J : I → Type} (S : Selector I C) (T : ∀ i, Selector (J i) D) :
    Selector (Σ i, J i) (C × D) where
  write i := (S.write i.1, (T i.1).write i.2)
  read c := (S.read c.1).bind fun i => ((T i).read c.2).map (Sigma.mk i)
  valid c i := by
    rcases c with ⟨a, b⟩
    rcases i with ⟨i, j⟩
    constructor
    · intro h
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, he, hij⟩ := Option.map_eq_some_iff.mp hy
      cases hij
      exact Prod.ext ((S.valid _ _).mp hx) (((T i).valid _ _).mp he)
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [(S.valid _ i).mpr rfl, Option.bind_some, ((T i).valid _ j).mpr rfl]
      rfl

/-- Independent local codes may have different lengths. -/
def family {A : Type} [Fintype A] {I C : A → Type} (S : ∀ a, Selector (I a) (C a)) :
    Selector (∀ a, I a) (∀ a, C a) where
  write i a := (S a).write (i a)
  read c := if h : ∀ a, ((S a).read (c a)).isSome
    then some (fun a => ((S a).read (c a)).get (h a)) else none
  valid c i := by
    constructor
    · split
      · rename_i h
        intro eq
        cases Option.some.inj eq
        funext a
        exact ((S a).valid _ _).mp (Option.some_get _).symm
      · simp
    · rintro rfl
      have h (a : A) : (S a).read ((S a).write (i a)) = some (i a) := ((S a).valid _ _).mpr rfl
      simp [h]

noncomputable section
open scoped Classical

theorem sum [Fintype C] [Fintype I] {F : Type} [AddCommMonoid F] (S : Selector I C)
    (f : I → F) : ∑ c, (S.read c).elim 0 f = ∑ i, f i := by
  have he (c : C) : (S.read c).elim 0 f = ∑ i, if c = S.write i then f i else 0 := by
    simp_rw [← S.valid]
    cases S.read c <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

end
end Selector
end Unification.OmegaNetworks.Compression.Transcript

section
/-!
# Long host names and short block records

A host's list of neighbor names is shared between blocks. An
occurrence sees only indices in this list and indices of remote
ports. This avoids charging a global address at every occurrence.
-/

namespace Unification.OmegaNetworks.Compression.Assembly.Fmt

open Coloring

abbrev rows (m d h : ℕ) (A : Format) : Format :=
  .vec m (.pair (.vec d (.addr m)) (.vec h A))

/-- Candidate outgoing stubs at one occurrence. The extra field can
carry a colony key. The block is implicit in the enclosing row. -/
abbrev occ (d _h e k ℓ : ℕ) : Format :=
  .pair (.addr ℓ) (.vec e (.pair .bit (.pair (.addr d) (.addr k))))

theorem width_rows (m d h : ℕ) (A : Format) :
    (rows m d h A).width = 2 ^ m * (2 ^ d * m + 2 ^ h * A.width) := by
  simp [rows]

theorem width_occ (d h e k ℓ : ℕ) :
    (occ d h e k ℓ).width = ℓ + 2 ^ e * (1 + (d + k)) := by
  simp [occ]

end Unification.OmegaNetworks.Compression.Assembly.Fmt
end

/-!
# Realizing local factors on shared tapes

Copying a tape is paid once per actual read, even if the tape is
much larger than any individual factor.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Kernel

open Coloring Transcript
open scoped Classical

variable {F : Type} [Field F] {A B C : Format} {u m : ℕ} {L : Set (Table F)}

theorem of_weight (hu : 3 ≤ u) {f : ((A.pins ⊕ B.pins) → Bool) → F}
    (h : WideWeight F u L f m) :
    Kernel F u L A B (fun x y => f (Sum.elim (A.code x) (B.code y))) (m + 4 * B.width) := by
  intro a b i j
  obtain ⟨s, hs, k⟩ := h (.pair a b) (i.sumCongr j)
  obtain ⟨t, ht, hc⟩ := (Net.cup F b).includeWide (L := L) hu
  have hw := (((k.par hc).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  have hb := (Fintype.card_congr j).trans (card_slots b)
  refine ⟨s + t, Nat.add_le_add hs (by rw [Format.width, hb]; exact ht), ?_⟩
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hw
  convert hw using 1
  funext x y
  simp only [view_apply, Equiv.apply_symm_apply]
  apply congrArg f
  funext p
  cases p <;> rfl

theorem factors {I Y : Type} [Fintype I] [Fintype Y] {Z : I → Type} [∀ i, Fintype (Z i)]
    (k : (i : I) → (Z i → Bool) → F) (r : (i : I) → Z i → (A.pins ⊕ B.pins) ⊕ Y)
    (cost : I → ℕ) (hu : 3 ≤ u) (h : ∀ i, WideWeight F u L (k i) (cost i)) :
    Kernel F u L A B (fun x y => weightedSum k r (Sum.elim (A.code x) (B.code y)))
      (8 * (A.width + B.width + Fintype.card Y) + 9 * (∑ i, cost i) + 4 * B.width) := by
  simpa only [Fintype.card_sum] using of_weight hu (wide_sum k r cost hu h)

private theorem free (a : Wire) : Net F .unit a (fun _ _ => 1) (wd a) := by
  induction a with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact .empty
  | pair a b h k => simpa only [wd, one_mul] using (h.par k).pre (.unit' _)

theorem sum_hidden [Fintype C.obj] {f : (A.obj × C.obj) → B.obj → F}
    (hu : 3 ≤ u) (h : Kernel F u L (.pair A C) B f m) :
    Kernel F u L A B (fun a b => ∑ c, f (a, c) b) (m + 4 * C.width) := by
  intro a b i j
  let c := word C.width
  obtain ⟨s, hs, hk⟩ := h (.pair a c) b (i.sumCongr (names C)) j
  obtain ⟨t, ht, hf⟩ := (free (F := F) c).includeWide (L := L) hu
  have hw := ((hk.par hf).pre (.unit' _)).trace
  refine ⟨s + t, Nat.add_le_add hs (by simpa [c] using ht), ?_⟩
  simp only [mul_one] at hw
  convert hw using 1
  funext x y
  exact ((view C (names C)).sum_comp (fun z => f (view A i x, z) (view B j y))).symm

end Unification.OmegaNetworks.Compression.Assembly.Kernel
end

/-!
# One selector word per branch of an exact expansion

The menu can depend on the entire preceding state. Only the exposed
selector format must stay fixed across the possible preceding states.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly
open Coloring Transcript
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y : Snapshot.{v} F x y} {C : Format}

structure Selected (X Y : Snapshot.{v} F x y) (C : Format) where
  choice : X.state → Type
  [finite : ∀ s, Fintype (choice s)]
  index : ∀ s, Selector (choice s) C.obj
  next : ∀ s, choice s → Y.state
  scalar : ∀ s, choice s → F
  expands : ∀ s a b, X.eval s a b = ∑ i, scalar s i * Y.eval (next s i) a b

attribute [instance] Selected.finite

theorem Transforms.of_selector (hu : 3 ≤ u) (R : Selected X Y C)
    {k : X.port.obj × C.obj → Y.port.obj → F}
    (hk : Kernel F u L (.pair X.port C) Y.port k m)
    (he : ∀ s a b c t, k (X.encode s a b, c) t = ((R.index s).read c).elim 0
      (fun i => if Y.encode (R.next s i) a b = t then R.scalar s i else 0)) :
    Transforms F u L X Y (m + 4 * C.width) := by
  let _ := Fintype.ofFinite C.obj
  refine ⟨_, Kernel.sum_hidden hu hk, fun s =>
    ⟨R.choice s, inferInstance, R.next s, R.scalar s, R.expands s, fun a b t => ?_⟩⟩
  simp only [he, Selector.sum]

/-- The computation can reject invalid words by zero weight. -/
theorem Transforms.of_guard (hu : 3 ≤ u) (R : Selected X Y C)
    (out : X.port.obj × C.obj → Y.port.obj) (weight : X.port.obj × C.obj → F)
    (hk : Kernel F u L (.pair X.port C) Y.port (fun v t => if out v = t then weight v else 0) m)
    (hw : ∀ s a b c, weight (X.encode s a b, c) = ((R.index s).read c).elim 0 (R.scalar s))
    (ho : ∀ s a b i, out (X.encode s a b, (R.index s).write i) = Y.encode (R.next s i) a b) :
    Transforms F u L X Y (m + 4 * C.width) := by
  refine Transforms.of_selector hu R hk fun s a b c t => ?_
  rw [hw]
  cases h : (R.index s).read c with
  | none => simp
  | some i =>
    rw [(R.index s).valid _ _ |>.mp h, ho]
    rfl

end Unification.OmegaNetworks.Compression.Assembly
end

section
/-!
# Numbering within capacity buckets

The decoder at a bucket first range-checks the index, then reads
the entry at that rank in the ordered list for the bucket.
-/

namespace Unification.OmegaNetworks.Compression.Transcript.Selector

variable {I A C : Type}

def domain (S : Selector I C) (e : A ≃ I) : Selector A C where
  write a := S.write (e a)
  read c := (S.read c).map e.symm
  valid c a := by
    rw [Option.map_eq_some_iff]
    simp only [e.symm_apply_eq, exists_eq_right, S.valid]

def fiber {C : A → Type} (k : I → A) (S : ∀ a, Selector {i // k i = a} (C a)) :
    Selector I (Σ a, C a) where
  write i := ⟨k i, (S (k i)).write ⟨i, rfl⟩⟩
  read a := ((S a.1).read a.2).map Subtype.val
  valid a i := by
    rcases a with ⟨a, c⟩
    constructor
    · intro he
      obtain ⟨⟨j, hj⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp he
      change k j = a at hj
      subst a
      exact congrArg (Sigma.mk (k j)) (((S _).valid _ _).mp hc)
    · intro he
      cases he
      rw [((S _).valid _ _).mpr rfl]
      rfl

noncomputable section
open scoped Classical
variable {P V k : ℕ} [Fintype I] [LinearOrder I]

/-- A deterministic ordinal per bucket. -/
def ranked {n : ℕ} (h : Fintype.card I ≤ n) : Selector I (Fin n) :=
  (ordinal _ _ h).domain (Fintype.orderIsoFinOfCardEq I rfl).symm.toEquiv

private def level (f : I → ℕ) (hk : ∀ i, f i ≤ 2 ^ k) (i : I) : Fin (k + 1) :=
  ⟨Nat.clog 2 (f i), Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (hk i))⟩

omit [LinearOrder I] in
private theorem fits (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) (b : Fin (k + 1)) :
    Fintype.card {i // level f hk i = b} ≤ seats P V b.val := by
  rw [Fintype.card_subtype]
  let S := Finset.univ.filter (fun i => level f hk i = b)
  have hb (i : I) (hi : i ∈ S) : 2 ^ b.val ≤ 2 * f i := by
    have he := congrArg Fin.val (Finset.mem_filter.mp hi).2
    rw [← he]
    exact pow_clog_le_twice (hp i)
  refine le_min ((Finset.card_le_univ _).trans hn) ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
  calc
    S.card * 2 ^ b.val = ∑ _ ∈ S, 2 ^ b.val := by simp
    _ ≤ ∑ i ∈ S, 2 * f i := Finset.sum_le_sum hb
    _ ≤ ∑ i, 2 * f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ 2 * V := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hs

def packed (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) : Selector I (Slot P V k) :=
  fiber (level f hk) (fun b => ranked (fits f hp hn hs hk b))

theorem packed_size (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) (i : I) :
    f i ≤ capacity ((packed f hp hn hs hk).write i) :=
  Nat.le_pow_clog (by decide) _

end
end Unification.OmegaNetworks.Compression.Transcript.Selector
end

/-! # Transporting diagram ports on a fixed private tape -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Transcript
open scoped Classical

variable {F : Type} {x y : Wire}

abbrev Boundary (x y : Wire) := Bool ⊕ (slots x ⊕ slots y)

def exterior (a : Val x) (b : Val y) : Boundary x y → Bool :=
  Sum.elim id (Sum.elim (bits x a) (bits y b))

abbrev Ports (T : Table F) := slots T.1 ⊕ slots T.2.1

def sample (T : Table F) (z : Ports T → Bool) :=
  T.2.2 ((bits T.1).symm (z ∘ Sum.inl)) ((bits T.2.1).symm (z ∘ Sum.inr))

def wires (G : Diagram F x y) (v : G.V) : Ports (G.table v) → Boundary x y ⊕ G.E
  | .inl i => Sum.map (fun p => .inr (.inl p)) id (G.src ⟨v, i⟩)
  | .inr i => Sum.map (fun p => .inr (.inr p)) id (G.dst ⟨v, i⟩)

theorem sample_wires (G : Diagram F x y) (v : G.V) (a : Val x) (b : Val y) (z : G.E → Bool) :
    sample (G.table v) (Sum.elim (exterior a b) z ∘ wires G v) = G.vertex a b z v := by
  unfold sample Diagram.vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · simp only [Function.comp_apply, wires]
    cases G.src ⟨v, i⟩ <;> rfl
  · simp only [Function.comp_apply, wires]
    cases G.dst ⟨v, i⟩ <;> rfl

end Unification.OmegaNetworks.Compression.Transcript
end

section
namespace Unification.OmegaNetworks.Compression.Transcript

def positions : (a : Wire) → slots a ≃ Fin (wd a)
  | .unit => Equiv.equivOfIsEmpty Empty (Fin 0)
  | .bit => (Equiv.equivPUnit.{1, 1} Unit).trans (Equiv.equivPUnit (Fin 1)).symm
  | .pair a b => ((positions a).sumCongr (positions b)).trans finSumFinEquiv

end Unification.OmegaNetworks.Compression.Transcript
end

section
/-!
# Ordered bundles at a station

Positions use the left-to-right order of the incoming and then
outgoing ports. An internal bundle occupies a contiguous interval
at each end. Exterior positions may have arbitrary global names.
-/

namespace Unification.OmegaNetworks.Compression.Rounds.Diagram

open Transcript

variable {F : Type} {a b : Wire} (G : Diagram F a b)

/-- Side of the local port and, for an internal edge, the remote
station and the offset on the opposite side of that station. -/
def portPeer (v : G.V) : Ports (G.table v) → Bool × Option (G.V × ℕ)
  | .inl i => (false, (G.src ⟨v, i⟩).elim (fun _ => none) fun e =>
      let p := G.dst.symm (.inr e)
      some (p.1, (positions (G.table p.1).2.1 p.2).val))
  | .inr i => (true, (G.dst ⟨v, i⟩).elim (fun _ => none) fun e =>
      let p := G.src.symm (.inr e)
      some (p.1, (positions (G.table p.1).1 p.2).val))

def peer (v : G.V) (i : Fin (G.arity v)) :=
  G.portPeer v ((positions (.pair (G.table v).1 (G.table v).2.1)).symm i)

def advance {V : Type} (p : Bool × Option (V × ℕ)) : Bool × Option (V × ℕ) :=
  (p.1, p.2.map (fun t => (t.1, t.2 + 1)))

def PortOrder (R : ℕ) : Prop :=
  ∀ v, ∃ block : Fin (G.arity v) → Fin R, Monotone block ∧
    ∀ i j, i.val + 1 = j.val → block i = block j → G.peer v j = advance (G.peer v i)

theorem portOrder_of_arity {R : ℕ} (h : ∀ v, G.arity v ≤ R) : G.PortOrder R := by
  intro v
  refine ⟨Fin.castLE (h v), fun _ _ he => he, fun i j he hh => ?_⟩
  have := congrArg Fin.val hh
  change i.val = j.val at this
  omega

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end

section
/-! # Source offsets in ordered runs of parallel wires -/

namespace Unification.OmegaNetworks.Compression.Rounds.Diagram
open Transcript

variable {F : Type} {a b : Wire} (G : Diagram F a b)

def srcOffset (e : G.E) : ℕ :=
  let p := G.src.symm (.inr e)
  (positions (G.table p.1).1 p.2).val

theorem srcOffset_inj {e f : G.E} (hs : G.source e = G.source f)
    (ho : G.srcOffset e = G.srcOffset f) : e = f := by
  apply Sum.inr.inj
  apply G.src.symm.injective
  unfold source at hs
  unfold srcOffset at ho
  generalize G.src.symm (.inr e) = p, G.src.symm (.inr f) = q at hs ho ⊢
  rcases p with ⟨v, i⟩
  rcases q with ⟨w, j⟩
  change v = w at hs
  subst w
  have he : i = j := (positions (G.table v).1).injective (Fin.ext ho)
  rw [he]

private abbrev indexAt (v : G.V) : Ports (G.table v) ≃ Fin (G.arity v) :=
  positions (.pair (G.table v).1 (G.table v).2.1)

def wireAt (v : G.V) (i : Fin (G.arity v)) : Boundary a b ⊕ G.E :=
  wires G v ((G.indexAt v).symm i)

private theorem port_next (v : G.V) (i j : Ports (G.table v))
    (hs : (positions (.pair (G.table v).1 (G.table v).2.1) i).val + 1 =
      (positions (.pair (G.table v).1 (G.table v).2.1) j).val)
    (hn : G.portPeer v j = advance (G.portPeer v i)) :
    (∃ x y, wires G v i = .inl x ∧ wires G v j = .inl y) ∨
    (∃ e f, wires G v i = .inr e ∧ wires G v j = .inr f ∧
      G.source e = G.source f ∧ G.target e = G.target f ∧ G.srcOffset e + 1 = G.srcOffset f) := by
  rcases i with i | i <;> rcases j with j | j
  · cases hi : G.src ⟨v, i⟩ <;> cases hj : G.src ⟨v, j⟩ <;>
      simp only [portPeer, advance, hi, hj, Sum.elim_inl, Sum.elim_inr, Option.map_none,
        Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and] at hn
    · exact .inl ⟨_, _, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl⟩
    · rename_i e f
      refine .inr ⟨e, f, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl, ?_, hn.1.symm, ?_⟩
      · simp only [source, ←hi, ←hj, Equiv.symm_apply_apply]
      · unfold srcOffset
        rw [←hi, ←hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hs
  · cases congrArg Prod.fst hn
  · cases congrArg Prod.fst hn
  · cases hi : G.dst ⟨v, i⟩ <;> cases hj : G.dst ⟨v, j⟩ <;>
      simp only [portPeer, advance, hi, hj, Sum.elim_inl, Sum.elim_inr, Option.map_none,
        Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and] at hn
    · exact .inl ⟨_, _, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl⟩
    · rename_i e f
      refine .inr ⟨e, f, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl, hn.1.symm, ?_, hn.2.symm⟩
      simp only [target, ←hi, ←hj, Equiv.symm_apply_apply]

/-- On adjacent ports within an ordered block, the side stays fixed
and the source offset of an internal wire advances by one. -/
theorem wireAt_next (v : G.V) {i j : Fin (G.arity v)}
    (hs : i.val + 1 = j.val) (hn : G.peer v j = advance (G.peer v i)) :
    (∃ x y, G.wireAt v i = .inl x ∧ G.wireAt v j = .inl y) ∨
    (∃ e f, G.wireAt v i = .inr e ∧ G.wireAt v j = .inr f ∧
      G.source e = G.source f ∧ G.target e = G.target f ∧ G.srcOffset e + 1 = G.srcOffset f) := by
  apply G.port_next _ _ _ _ hn
  change (G.indexAt v ((G.indexAt v).symm i)).val + 1 = (G.indexAt v ((G.indexAt v).symm j)).val
  simpa only [Equiv.apply_symm_apply] using hs

/-- All indexed positions, including both ends of a loop, are distinct. -/
def endAt : (Σ v, Fin (G.arity v)) ≃ G.End :=
  (Equiv.sigmaCongrRight (fun v => (G.indexAt v).symm)).trans G.portEquiv

theorem station_endAt (p : Σ v, Fin (G.arity v)) : G.station (G.endAt p) = p.1 :=
  G.station_port _

def endWire : G.End → Boundary a b ⊕ G.E
  | .inl i => Sum.map (fun t => .inr (.inl t)) id i
  | .inr j => Sum.map (fun t => .inr (.inr t)) id j

theorem wireAt_eq (v : G.V) (i : Fin (G.arity v)) :
    G.wireAt v i = G.endWire (G.endAt ⟨v, i⟩) := by
  change wires G v _ = G.endWire (G.portEquiv ⟨v, (G.indexAt v).symm i⟩)
  cases (G.indexAt v).symm i <;> rfl

theorem peer_side (v : G.V) (i : Fin (G.arity v)) :
    (G.peer v i).1 = (G.endAt ⟨v, i⟩).isRight := by
  change (G.portPeer v ((G.indexAt v).symm i)).1 = (G.portEquiv ⟨v, (G.indexAt v).symm i⟩).isRight
  cases (G.indexAt v).symm i <;> rfl

theorem wireAt_incident (v : G.V) (i : Fin (G.arity v)) {e : G.E} (h : G.wireAt v i = .inr e) :
    G.source e = v ∨ G.target e = v := by
  have hv := G.station_endAt ⟨v, i⟩
  rw [wireAt_eq] at h
  generalize G.endAt ⟨v, i⟩ = z at hv h
  rcases z with (x|e') | (y|e') <;> cases h
  · exact .inl hv
  · exact .inr hv

theorem wireAt_inj (loopless : ∀ e, G.source e ≠ G.target e) (v : G.V) :
    Function.Injective (G.wireAt v) := by
  intro i j h
  have hi := G.station_endAt ⟨v, i⟩
  have hj := G.station_endAt ⟨v, j⟩
  rw [wireAt_eq, wireAt_eq] at h
  have eq : G.endAt ⟨v, i⟩ = G.endAt ⟨v, j⟩ := by
    generalize G.endAt ⟨v, i⟩ = z at hi h ⊢
    generalize G.endAt ⟨v, j⟩ = w at hj h ⊢
    rcases z with (x|e) | (y|e) <;> rcases w with (x'|e') | (y'|e') <;> cases h <;> try rfl
    · exact (loopless _ (hi.trans hj.symm)).elim
    · exact (loopless _ (hj.trans hi.symm)).elim
  exact eq_of_heq (Sigma.mk.inj (G.endAt.injective eq)).2

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end

section
/-! # Exterior names in station port order -/

namespace Unification.OmegaNetworks.Compression.Rounds.Diagram
open Transcript

variable {F E : Type} {a b : Wire}

def pickLeft : Boundary a b ⊕ E → Option (slots a)
  | .inl (.inr (.inl i)) => some i
  | _ => none

def pickRight : Boundary a b ⊕ E → Option (slots b)
  | .inl (.inr (.inr j)) => some j
  | _ => none

variable (G : Diagram F a b) (v : G.V)

def extLeft := (List.ofFn (G.wireAt v)).filterMap pickLeft
def extRight := (List.ofFn (G.wireAt v)).filterMap pickRight

private theorem exterior_spec {X : Type} (pick : Boundary a b ⊕ G.E → Option X)
    (side : X → G.End) (hs : ∀ e t, pick (G.endWire e) = some t ↔ e = side t) :
    ((List.ofFn (G.wireAt v)).filterMap pick).Nodup ∧
      ∀ t, t ∈ (List.ofFn (G.wireAt v)).filterMap pick ↔ G.station (side t) = v := by
  have he i t : pick (G.wireAt v i) = some t ↔ G.endAt ⟨v, i⟩ = side t := by
    rw [wireAt_eq, hs]
  constructor
  · rw [List.ofFn_eq_map, List.filterMap_map]
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro i j t hi hj
    have h := G.endAt.injective (((he i t).mp hi).trans ((he j t).mp hj).symm)
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro t
    constructor
    · rintro ht
      obtain ⟨w, hw, heq⟩ := List.mem_filterMap.mp ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      rw [← (he i t).mp heq, station_endAt]
    · intro ht
      obtain ⟨⟨w, i⟩, hi⟩ := G.endAt.surjective (side t)
      have hw : w = v := (G.station_endAt ⟨w, i⟩).symm.trans (hi ▸ ht)
      subst w
      exact List.mem_filterMap.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (he i t).mpr hi⟩

private theorem left_spec : (G.extLeft v).Nodup ∧
    ∀ i, i ∈ G.extLeft v ↔ Packing.portEnd G (.inl i) = v := by
  apply G.exterior_spec v pickLeft (fun i => .inl (.inl i))
  rintro ((i|e)|(j|e)) t <;> simp [endWire, pickLeft]

private theorem right_spec : (G.extRight v).Nodup ∧
    ∀ j, j ∈ G.extRight v ↔ Packing.portEnd G (.inr j) = v := by
  apply G.exterior_spec v pickRight (fun j => .inr (.inl j))
  rintro ((i|e)|(j|e)) t <;> simp [endWire, pickRight]

theorem extLeft_nodup : (G.extLeft v).Nodup := (G.left_spec v).1

theorem extRight_nodup : (G.extRight v).Nodup := (G.right_spec v).1

@[simp] theorem mem_extLeft (i : slots a) : i ∈ G.extLeft v ↔ Packing.portEnd G (.inl i) = v :=
  (G.left_spec v).2 i

@[simp] theorem mem_extRight (j : slots b) : j ∈ G.extRight v ↔ Packing.portEnd G (.inr j) = v :=
  (G.right_spec v).2 j

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end

section
/-! # Reading a table from local labels and its two exterior strings -/

namespace Unification.OmegaNetworks.Compression.Rounds.Diagram
open Transcript

variable {F α : Type} {a b : Wire}

/-- A tagged position reads an internal bit. An untagged position
consumes the next exterior bit on its side. -/
def restore (x : α → Bool) : List (Bool × Option α) → List Bool → List Bool → List Bool
  | [], _, _ => []
  | (_, some i) :: ps, l, r => x i :: restore x ps l r
  | (false, none) :: ps, l, r => l.headD false :: restore x ps l.tail r
  | (true, none) :: ps, l, r => r.headD false :: restore x ps l r.tail

def fromList (T : Table F) (l : List Bool) :=
  sample T (fun i => (l[(positions (.pair T.1 T.2.1) i).val]?).getD false)

variable (G : Diagram F a b) (v : G.V)

theorem exterior_side (i : Fin (G.arity v)) {k : slots a ⊕ slots b}
    (he : G.wireAt v i = .inl (.inr k)) : (G.peer v i).1 = k.isRight := by
  rw [peer_side]
  rw [wireAt_eq] at he
  generalize G.endAt ⟨v, i⟩ = j at he ⊢
  rcases j with (u|e)|(t|e) <;> cases he <;> rfl

theorem vertex_restore (p : Fin (G.arity v) → Bool × Option α) (x : α → Bool)
    (s : Val a) (t : Val b) (z : G.E → Bool)
    (hp : ∀ i e, G.wireAt v i = .inr e → ∃ j, (p i).2 = some j ∧ z e = x j)
    (hl : ∀ i k, G.wireAt v i = .inl (.inr k) → p i = (k.isRight, none)) :
    G.vertex s t z v = fromList (G.table v) (restore x (List.ofFn p)
      ((G.extLeft v).map (bits a s)) ((G.extRight v).map (bits b t))) := by
  let read i := Sum.elim (exterior s t) z (G.wireAt v i)
  have go (l : List (Fin (G.arity v))) :
      restore x (l.map p) (((l.map (G.wireAt v)).filterMap pickLeft).map (bits a s))
        (((l.map (G.wireAt v)).filterMap pickRight).map (bits b t)) = l.map read := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases he : G.wireAt v i with
      | inl k =>
        rcases k with c | (u | w)
        · rw [wireAt_eq] at he
          generalize G.endAt ⟨v, i⟩ = j at he
          rcases j with (u|e)|(t|e) <;> cases he
        · simp [he, hl i _ he, restore, read, exterior, pickLeft, pickRight, -List.filterMap_map]
          exact ih
        · simp [he, hl i _ he, restore, read, exterior, pickLeft, pickRight, -List.filterMap_map]
          exact ih
      | inr e =>
        obtain ⟨j, hj, hz⟩ := hp i e he
        obtain ⟨d, hd⟩ : ∃ d, p i = (d, some j) := ⟨_, Prod.ext rfl hj⟩
        simp [he, hd, restore, read, hz, pickLeft, pickRight, -List.filterMap_map]
        exact ih
  have hr : restore x (List.ofFn p) ((G.extLeft v).map (bits a s))
      ((G.extRight v).map (bits b t)) = List.ofFn read := by
    simpa only [extLeft, extRight, List.ofFn_eq_map] using go (List.finRange _)
  rw [hr, ← sample_wires, fromList]
  apply congrArg
  funext i
  let ord : Ports (G.table v) ≃ Fin (G.arity v) := positions (.pair (G.table v).1 (G.table v).2.1)
  change _ = ((List.ofFn read)[(ord i).val]?).getD false
  simp only [List.getElem?_ofFn, dite_eq_left (ord i).isLt, Option.getD_some]
  change _ = Sum.elim (exterior s t) z (wires G v (ord.symm (ord i)))
  rw [Equiv.symm_apply_apply]
  rfl

end Unification.OmegaNetworks.Compression.Rounds.Diagram
end
