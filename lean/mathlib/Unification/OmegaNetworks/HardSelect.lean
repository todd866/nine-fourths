-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.FieldStage
import Unification.OmegaNetworks.HardDictionary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Linarith

section
/-!
# Long host names and short block records

A host's list of neighbor names is shared between blocks. An
occurrence sees only indices in this list and indices of remote
ports. This avoids charging a global address at every occurrence.
-/

namespace Unification.OmegaNetworks.Assembly.Fmt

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

end Unification.OmegaNetworks.Assembly.Fmt
end

/-!
# Networks between typed records

Sequential composition contracts the *entire* intermediate record.
Its two layouts may differ by arbitrary renaming of bit positions.
The gate budget is additive.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring
open scoped Classical

variable {F : Type} [Field F] {A B C D : Format} {u m n : ℕ} {L : Set (Table F)}

instance finiteObj (A : Format) : Finite A.obj := Finite.of_injective A.code A.code.injective

def names (A : Format) : A.pins ≃ slots (word A.width) := Fintype.equivOfCardEq (by simp [Format.width])

def view (A : Format) {a : Wire} (i : A.pins ≃ slots a) : Val a ≃ A.obj :=
  (bits a).trans ((i.symm.arrowCongr (.refl Bool)).trans A.code.symm)

theorem view_apply (A : Format) {a : Wire} (i : A.pins ≃ slots a) (x : Val a) :
    view A i x = A.code.symm (bits a x ∘ i) := rfl

def Kernel (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj → F) (m : ℕ) : Prop :=
  ∀ (a b : Wire) (i : A.pins ≃ slots a) (j : B.pins ≃ slots b),
    ∃ s ≤ m, Wide F u L a b (fun x y => f (view A i x) (view B j y)) s

def Map (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj) (m : ℕ) : Prop :=
  Kernel F u L A B (fun x y => if f x = y then 1 else 0) m

namespace Kernel
variable {f : A.obj → B.obj → F}

theorem mono (h : Kernel F u L A B f m) (hm : m ≤ n) : Kernel F u L A B f n := by
  intro a b i j
  obtain ⟨s, hs, h⟩ := h a b i j
  exact ⟨s, hs.trans hm, h⟩

theorem widen {v : ℕ} {L' : Set (Table F)} (h : Kernel F u L A B f m)
    (hu : u ≤ v) (hl : L ⊆ L') : Kernel F v L' A B f m := by
  intro a b i j
  obtain ⟨s, hs, h⟩ := h a b i j
  exact ⟨s, hs, h.mono hu hl⟩

theorem of_layout {a b : Wire} (i : A.pins ≃ slots a) (j : B.pins ≃ slots b)
    (h : ∃ s ≤ m, Wide F u L a b (fun x y => f (view A i x) (view B j y)) s) :
    Kernel F u L A B f m := by
  intro c d k l
  obtain ⟨s, hs, hw⟩ := h
  refine ⟨s, hs, ?_⟩
  have hp := (hw.pre (rewire_reindex (i.symm.trans k))).post (rewire_reindex (j.symm.trans l))
  simpa [view_apply, reindex, Function.comp_def] using hp

theorem comp [Fintype B.obj] {g : B.obj → C.obj → F}
    (h : Kernel F u L A B f m) (k : Kernel F u L B C g n) :
    Kernel F u L A C (fun x z => ∑ y, f x y * g y z) (m + n) := by
  intro a c i l
  obtain ⟨s, hs, h⟩ := h a _ i (names B)
  obtain ⟨t, ht, k⟩ := k _ c (names B) l
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  have he (x : Val a) (z : Val c) :=
    (view B (names B)).sum_comp (fun y => f (view A i x) y * g y (view C l z))
  simpa only [he] using h.comp k

theorem par {g : C.obj → D.obj → F} (h : Kernel F u L A B f m) (k : Kernel F u L C D g n) :
    Kernel F u L (.pair A C) (.pair B D) (fun x y => f x.1 y.1 * g x.2 y.2) (m + n) := by
  obtain ⟨s, hs, h⟩ := h _ _ (names A) (names B)
  obtain ⟨t, ht, k⟩ := k _ _ (names C) (names D)
  exact of_layout (a := .pair _ _) (b := .pair _ _)
    ((names A).sumCongr (names C)) ((names B).sumCongr (names D))
    ⟨_, Nat.add_le_add hs ht, h.par k⟩

end Kernel

namespace Map
variable {f : A.obj → B.obj}

theorem mono (h : Map F u L A B f m) (hm : m ≤ n) : Map F u L A B f n := Kernel.mono h hm

theorem then_kernel {g : B.obj → C.obj → F} (h : Map F u L A B f m)
    (k : Kernel F u L B C g n) : Kernel F u L A C (fun x y => g (f x) y) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using Kernel.comp h k

theorem comp {g : B.obj → C.obj} (h : Map F u L A B f m) (k : Map F u L B C g n) :
    Map F u L A C (g ∘ f) (m + n) := h.then_kernel k

theorem par {g : C.obj → D.obj} (h : Map F u L A B f m) (k : Map F u L C D g n) :
    Map F u L (.pair A C) (.pair B D) (Prod.map f g) (m + n) := by
  unfold Map
  simpa only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, ite_and, ite_mul, one_mul, zero_mul]
    using Kernel.par h k

theorem of_layout {a b : Wire} (i : A.pins ≃ slots a) (j : B.pins ≃ slots b)
    {g : Val a → Val b} (h : DWide F u L a b g m) (he : ∀ x, view B j (g x) = f (view A i x)) :
    Map F u L A B f m := by
  apply Kernel.of_layout i j
  obtain ⟨s, hs, hw⟩ := h
  refine ⟨s, hs, ?_⟩
  simpa only [← he, Equiv.apply_eq_iff_eq] using hw

theorem circuit (hu : 3 ≤ u) (h : Circuit F A B f m) : Map F u L A B f (4 * m) := by
  apply of_layout (names A) (names B) (DWide.of_dnet hu (h _ _ (names A) (names B)))
  intro x
  exact (view B (names B)).apply_symm_apply _

end Map
end Unification.OmegaNetworks.Assembly
end

/-!
# Composing encoded expansions

A state can carry its host, allocation and proof invariants. Only
the bit record crosses a stage boundary. It may contain payloads
in the stage's own ordering. Distinct terms with the same record
retain their field multiplicities.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring
open scoped Classical

universe v

structure Snapshot (F : Type) (x y : Wire) where
  state : Type v
  eval : state → Val x → Val y → F
  port : Format
  encode : state → Val x → Val y → port.obj

variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y Z : Snapshot.{v} F x y}

def Expands (X Y : Snapshot.{v} F x y) (f : X.port.obj → Y.port.obj → F) : Prop :=
  ∀ s : X.state, ∃ (I : Type) (_ : Fintype I) (q : I → Y.state) (c : I → F),
    (∀ a b, X.eval s a b = ∑ i, c i * Y.eval (q i) a b) ∧
    ∀ a b r, f (X.encode s a b) r = ∑ i, if Y.encode (q i) a b = r then c i else 0

def Transforms (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (X Y : Snapshot.{v} F x y) (m : ℕ) : Prop :=
  ∃ f, Kernel F u L X.port Y.port f m ∧ Expands X Y f

/-- Contracting against a snapshot sums over actual branches, including
when encodings collide. -/
private theorem contract {I R : Type} [Fintype I] [Fintype R] (q : I → R) (c : I → F) (f : R → F) :
    (∑ r, (∑ i, if q i = r then c i else 0) * f r) = ∑ i, c i * f (q i) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem Expands.comp [Fintype Y.port.obj] {f g} (h : Expands X Y f) (k : Expands Y Z g) :
    Expands X Z (fun a b => ∑ y, f a y * g y b) := by
  intro s
  obtain ⟨I, _, q, c, hq, he⟩ := h s
  choose J fJ r d hr hd using fun i => k (q i)
  let _ : ∀ i, Fintype (J i) := fJ
  refine ⟨Σ i, J i, inferInstance, fun v => r v.1 v.2, fun v => c v.1 * d v.1 v.2, ?_, ?_⟩
  · intro a b
    simp only [hq, hr, Finset.mul_sum, Fintype.sum_sigma, mul_assoc]
  · intro a b t
    simp only [he]
    rw [contract, Fintype.sum_sigma]
    simp only [hd, Finset.mul_sum, mul_ite, mul_zero]

namespace Transforms

theorem mono (h : Transforms F u L X Y m) (hm : m ≤ n) : Transforms F u L X Y n :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.mono hm, he⟩

theorem widen {v : ℕ} {L' : Set (Table F)} (h : Transforms F u L X Y m) (hu : u ≤ v)
    (hs : L ⊆ L') : Transforms F v L' X Y m :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen hu hs, he⟩

theorem comp (h : Transforms F u L X Y m) (k : Transforms F u L Y Z n) :
    Transforms F u L X Z (m + n) := by
  let _ := Fintype.ofFinite Y.port.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  exact ⟨_, hf.comp hg, he.comp hg'⟩

theorem of_map (f : X.port.obj → Y.port.obj) (q : X.state → Y.state)
    (hm : Map F u L X.port Y.port f m)
    (he : ∀ s, X.eval s = Y.eval (q s))
    (hc : ∀ s a b, f (X.encode s a b) = Y.encode (q s) a b) :
    Transforms F u L X Y m := by
  refine ⟨_, hm, fun s => ⟨Unit, inferInstance, fun _ => q s, fun _ => 1, ?_, ?_⟩⟩
  · intro a b
    simp only [he, Fintype.sum_unique, one_mul]
  · intro a b r
    simp only [hc, Fintype.sum_unique]

theorem refl (hu : 3 ≤ u) (X : Snapshot.{v} F x y) :
    Transforms F u L X X (4 * X.port.width) :=
  of_map id id (Map.circuit hu (Circuit.id F _)) (fun _ => rfl) (fun _ _ _ => rfl)

end Transforms

def Finishes (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (X : Snapshot.{v} F x y) (m : ℕ) : Prop :=
  ∃ k : X.port.obj → F, Kernel F u L X.port (.wire .unit) (fun a _ => k a) m ∧
    ∀ s a b, k (X.encode s a b) = X.eval s a b

theorem Transforms.finish (h : Transforms F u L X Y m) (k : Finishes F u L Y n) :
    Finishes F u L X (m + n) := by
  let _ := Fintype.ofFinite Y.port.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨fun x => ∑ y, f x y * g y, hf.comp hg, fun s a b => ?_⟩
  obtain ⟨I, _, q, c, hq, hh⟩ := he s
  simp only [hh, contract, hg', hq]

end Unification.OmegaNetworks.Assembly
end

/-!
# Realizing local factors on shared tapes

Copying a tape is paid once per actual read, even if the tape is
much larger than any individual factor.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Kernel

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

end Unification.OmegaNetworks.Assembly.Kernel
end

/-!
# One selector word per branch of an exact expansion

The menu can depend on the entire preceding state. Only the exposed
selector format must stay fixed across the possible preceding states.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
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

theorem Finishes.start (hu : 3 ≤ u) (s : X.state)
    (h : Map F u L (.wire (.pair x y)) X.port (fun p => X.encode s p.1 p.2) m)
    (hf : Finishes F u L X n) :
    ∃ v ≤ m + n + 4 * wd y, Wide F u L x y (X.eval s) v := by
  obtain ⟨k, hk, he⟩ := hf
  obtain ⟨v, hv, hv'⟩ := h.then_kernel hk (.pair x y) .unit (.refl _) (.refl _)
  have viewId (z : Val (.pair x y)) : view (.wire (.pair x y)) (.refl _) z = z :=
    (bits _).symm_apply_apply z
  simp only [viewId, he] at hv'
  obtain ⟨w, hw, hcup⟩ := (Net.cup F y).includeWide (L := L) hu
  have hfin := (((hv'.par hcup).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + w, Nat.add_le_add hv hw, ?_⟩
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hfin

/-- Stage budgets add even when ports, layouts and reachable states
change from round to round. -/
theorem Finishes.stages (X : ℕ → Snapshot.{v} F x y) (cost : ℕ → ℕ) (j : ℕ)
    (steps : ∀ i < j, Transforms F u L (X i) (X (i + 1)) (cost i))
    (stop : Finishes F u L (X j) m) :
    Finishes F u L (X 0) ((∑ i ∈ Finset.range j, cost i) + m) := by
  induction j generalizing m with
  | zero => simpa using stop
  | succ j ih =>
    rw [Finset.sum_range_succ, add_assoc]
    exact ih (fun i hi => steps i (Nat.lt_succ_of_lt hi)) ((steps j (by omega)).finish stop)

end Unification.OmegaNetworks.Assembly
end

/-! # Navigation on a symmetric host -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

/-- Unused entries point to their own host. Flags distinguish padding
from actual self contacts. -/
structure Directory {V : Type} (N : V → Finset V) (m : ℕ) (d : ℕ := 3) where
  host : V ↪ B m
  nav : B m → B d → B m
  index : V → V → B d
  nav_link : ∀ v u, u ∈ N v → nav (host v) (index v u) = host u
  reciprocal : ∀ i j, nav i j ≠ i → ∃! k, nav (nav i j) k = i
  closed : ∀ v j, nav (host v) j ∈ Set.range host
  flags : B m → B d → Bool
  marks : ∀ v u, u ∈ N v ↔ ∃ k, nav (host v) k = host u ∧ flags (host v) k = true

def Directory.numbered {V : Type} (N : V → Finset V) {m d : ℕ}
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (host : V ↪ B m)
    (link : ∀ v, ↥(N v) ↪ B d) : Directory N m d := by
  let index (v u : V) := if h : u ∈ N v then link v ⟨u, h⟩ else 0
  let edge i j u := ∃ v, host v = i ∧ u ∈ N v ∧ index v u = j
  let nav i j := if h : ∃ u, edge i j u then host h.choose else i
  have found {i j} (h : ∃ u, edge i j u) : ∃ u, edge i j u ∧ nav i j = host u :=
    ⟨h.choose, h.choose_spec, dite_eq_left h⟩
  have moving {i j} (h : nav i j ≠ i) : ∃ u, edge i j u ∧ nav i j = host u :=
    found (by by_contra hn; exact h (dite_eq_right hn))
  have follow v u (h : u ∈ N v) : nav (host v) (index v u) = host u := by
    obtain ⟨w, ⟨v', hv, hw, he⟩, hn⟩ := found (i := host v) (j := index v u) ⟨u, v, rfl, h, rfl⟩
    have := host.injective hv
    subst v'
    simp only [index, dite_eq_left hw, dite_eq_left h] at he
    have : w = u := congrArg Subtype.val ((link v).injective he)
    rwa [this] at hn
  refine ⟨host, nav, index, follow, ?_, ?_, fun i j => decide (∃ u, edge i j u), ?_⟩
  · intro i j h
    obtain ⟨u, ⟨v, hv, hu, _⟩, hn⟩ := moving h
    refine ⟨index u v, by rw [hn]; exact (follow _ _ (hs _ _ hu)).trans hv, ?_⟩
    intro k hk
    obtain ⟨w, ⟨z, hz, _, he⟩, hw⟩ := moving (show nav (nav i j) k ≠ nav i j by rw [hk]; exact h.symm)
    rw [host.injective (hz.trans hn), host.injective (hw.symm.trans (hk.trans hv.symm))] at he
    exact he.symm
  · intro v j
    by_cases h : nav (host v) j = host v
    · exact ⟨v, h.symm⟩
    obtain ⟨u, _, hu⟩ := moving h
    exact ⟨u, hu.symm⟩
  · intro v u
    constructor
    · intro h
      exact ⟨index v u, follow _ _ h, decide_eq_true ⟨u, v, rfl, h, rfl⟩⟩
    · rintro ⟨j, hn, hf⟩
      obtain ⟨w, ⟨z, hz, hw, _⟩, he⟩ := found (of_decide_eq_true hf)
      rwa [host.injective hz, host.injective (he.symm.trans hn)] at hw

theorem Directory.numbered_moving {V : Type} (N : V → Finset V) {m d : ℕ}
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (host : V ↪ B m) (link : ∀ v, ↥(N v) ↪ B d) :
    let A := Directory.numbered N hs host link
    ∀ i j, A.nav i j ≠ i → A.flags i j = true := by
  intro A i j h
  dsimp only [A, Directory.numbered] at h ⊢
  apply decide_eq_true
  exact Classical.byContradiction (fun hn => h (dite_eq_right hn))

theorem directory {V : Type} [Fintype V] (N : V → Finset V) (m : ℕ)
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ 8)
    (hm : Fintype.card V ≤ 2 ^ m) : Nonempty (Directory N m) := by
  obtain ⟨host⟩ : Nonempty (V ↪ B m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let link (v : V) : ↥(N v) ↪ B 3 :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hd v))
  exact ⟨Directory.numbered N hs host link⟩

end Unification.OmegaNetworks.Assembly
end

/-!
# Parallel networks on dependent families

Inputs and outputs carry disjoint named bit sets for each component.
Parallel realization uses the sum of the component budgets.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring
open scoped Classical

variable {I : Type} [Fintype I]

abbrev Fmt.pi (A : I → Format) : Format :=
  ⟨∀ i, (A i).obj, Σ i, (A i).pins,
    (Equiv.piCongrRight (fun i => (A i).code)).trans
      (Equiv.piCurry (fun i (_ : (A i).pins) => Bool)).symm⟩

@[simp] theorem Fmt.width_pi (A : I → Format) :
    (Fmt.pi A).width = ∑ i, (A i).width := Fintype.card_sigma

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem Kernel.renamePins {A B C D : Format} {f : A.obj → B.obj → F}
    {g : C.obj → D.obj → F} {n : ℕ} (h : Kernel F u L A B f n)
    (e : A.pins ≃ C.pins) (d : B.pins ≃ D.pins)
    (hg : ∀ x y, f (A.code.symm (x ∘ e)) (B.code.symm (y ∘ d)) =
      g (C.code.symm x) (D.code.symm y)) : Kernel F u L C D g n := by
  intro a b i j
  have k := h a b (e.trans i) (d.trans j)
  simp only [view_apply, Equiv.coe_trans, ← Function.comp_assoc, hg] at k
  exact k

private def optionPins (A : Option I → Format) :
    (A none).pins ⊕ (Σ i, (A (some i)).pins) ≃ Σ i, (A i).pins where
  toFun
    | .inl x => ⟨none, x⟩
    | .inr ⟨i, x⟩ => ⟨some i, x⟩
  invFun
    | ⟨none, x⟩ => .inl x
    | ⟨some i, x⟩ => .inr ⟨i, x⟩
  left_inv := by rintro (x | ⟨i, x⟩) <;> rfl
  right_inv := by rintro ⟨_ | i, x⟩ <;> rfl

theorem Kernel.family {A B : I → Format} {f : (i : I) → (A i).obj → (B i).obj → F}
    {m : I → ℕ} (h : ∀ i, Kernel F u L (A i) (B i) (f i) (m i)) :
    Kernel F u L (Fmt.pi A) (Fmt.pi B) (fun x y => ∏ i, f i (x i) (y i)) (∑ i, m i) := by
  refine Fintype.induction_empty_option (P := fun I => ∀ (A B : I → Format)
    (f : (i : I) → (A i).obj → (B i).obj → F) (m : I → ℕ),
    (∀ i, Kernel F u L (A i) (B i) (f i) (m i)) →
      Kernel F u L (Fmt.pi A) (Fmt.pi B) (fun x y => ∏ i, f i (x i) (y i)) (∑ i, m i))
    ?_ ?_ ?_ I A B f m h
  · intro J I _ e ih A B f m h
    let _ := Fintype.ofEquiv I e.symm
    have k := ih (fun j => A (e j)) (fun j => B (e j)) (fun j => f (e j))
      (fun j => m (e j)) (fun j => h (e j))
    rw [e.sum_comp] at k
    refine k.renamePins (e.sigmaCongrLeft (β := fun i => (A i).pins))
      (e.sigmaCongrLeft (β := fun i => (B i).pins)) ?_
    intro x y
    exact e.prod_comp (fun i => f i ((Fmt.pi A).code.symm x i) ((Fmt.pi B).code.symm y i))
  · intro A B f m h
    let emp (C : PEmpty → Format) : (Fmt.pi C).pins ≃ slots .unit :=
      ⟨fun x => x.1.elim, Empty.elim, fun x => x.1.elim, fun x => Empty.elim x⟩
    refine Kernel.of_layout (emp A) (emp B) ⟨0, Nat.zero_le _, ?_⟩
    simpa using (Wide.empty (K := F) (u := u) (labels := L))
  · intro J _ ih A B f m h
    have k := ih (fun j => A (some j)) (fun j => B (some j)) (fun j => f (some j))
      (fun j => m (some j)) (fun j => h (some j))
    rw [Fintype.sum_option]
    refine ((h none).par k).renamePins (optionPins A) (optionPins B) ?_
    intro x y
    rw [Fintype.prod_option]
    rfl

theorem Map.family {A B : I → Format} {f : (i : I) → (A i).obj → (B i).obj}
    {m : I → ℕ} (h : ∀ i, Map F u L (A i) (B i) (f i) (m i)) :
    Map F u L (Fmt.pi A) (Fmt.pi B) (fun x i => f i (x i)) (∑ i, m i) := by
  unfold Map at h ⊢
  convert Kernel.family h using 1
  funext x y
  by_cases he : (fun i => f i (x i)) = y
  · subst y
    simp
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end Unification.OmegaNetworks.Assembly
end

/-!
# Weighted deterministic maps on a common set of labels

Weights can encode rejection as well as field scalars withdrawn
during intermediate contractions. They multiply under composition.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical
variable {F : Type} [Field F] {A B C D : Format} {u m n : ℕ} {L : Set (Table F)}

def Action (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj) (w : A.obj → F) (m : ℕ) : Prop :=
  Kernel F u L A B (fun x y => if f x = y then w x else 0) m

def lookup (F : Type) (A B : Format) (f : A.obj → B.obj → F) : Table F :=
  ⟨word A.width, word B.width, fun x y => f (view A (names A) x) (view B (names B) y)⟩

theorem Kernel.lookup {f : A.obj → B.obj → F} (hu : A.width + B.width ≤ u)
    (hl : Assembly.lookup F A B f ∈ L) : Kernel F u L A B f (1 + A.width + B.width) := by
  apply Kernel.of_layout (names A) (names B)
  exact ⟨_, by simp [add_assoc], .table _ _ _ (by simpa using hu) (.inr hl)⟩

theorem Kernel.vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj → F)
    (h : ∀ i, Kernel F u L A B (f i) m) :
    Kernel F u L (.vec t A) (.vec t B) (fun x y => ∏ i, f i (x i) (y i)) (2 ^ t * m) := by
  have hs := Kernel.family (A := fun _ => A) (B := fun _ => B) h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hs
  exact hs.renamePins (Equiv.sigmaEquivProd _ _) (Equiv.sigmaEquivProd _ _) fun _ _ => rfl

namespace Action
variable {f : A.obj → B.obj} {w : A.obj → F}

theorem mono (h : Action F u L A B f w m) (hm : m ≤ n) : Action F u L A B f w n :=
  Kernel.mono h hm

theorem of_map (h : Map F u L A B f m) : Action F u L A B f (fun _ => 1) m := h

theorem comp {g : B.obj → C.obj} {v : B.obj → F}
    (h : Action F u L A B f w m) (k : Action F u L B C g v n) :
    Action F u L A C (g ∘ f) (fun x => w x * v (f x)) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  have hh := Kernel.comp h k
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
  simpa only [Action, Function.comp_apply, mul_ite, mul_zero] using hh

theorem par {g : C.obj → D.obj} {v : C.obj → F} (h : Action F u L A B f w m)
    (k : Action F u L C D g v n) :
    Action F u L (.pair A C) (.pair B D) (Prod.map f g) (fun x => w x.1 * v x.2) (m + n) := by
  have hh := Kernel.par h k
  simp only [ite_mul, zero_mul] at hh
  simpa only [Action, Prod.ext_iff, Prod.map_fst, Prod.map_snd, ite_and, mul_ite, mul_zero] using hh

theorem pre {g : C.obj → A.obj} (h : Action F u L A B f w m) (k : Map F u L C A g n) :
    Action F u L C B (f ∘ g) (w ∘ g) (n + m) := k.then_kernel h

theorem post {g : B.obj → C.obj} (h : Action F u L A B f w m) (k : Map F u L B C g n) :
    Action F u L A C (g ∘ f) w (m + n) := by
  simpa only [mul_one] using h.comp (of_map k)

theorem vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj) (w : Coloring.B t → A.obj → F)
    (h : ∀ i, Action F u L A B (f i) (w i) m) :
    Action F u L (.vec t A) (.vec t B) (fun x i => f i (x i)) (fun x => ∏ i, w i (x i)) (2 ^ t * m) := by
  have hk := Kernel.vec _ h
  unfold Action
  convert hk using 1
  funext x y
  by_cases he : (fun i => f i (x i)) = y
  · subst y
    simp
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end Action

theorem Map.vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj) (h : ∀ i, Map F u L A B (f i) m) :
    Map F u L (.vec t A) (.vec t B) (fun x i => f i (x i)) (2 ^ t * m) := by
  have he := Action.vec f _ (fun i => Action.of_map (h i))
  simp only [Finset.prod_const_one] at he
  exact he

end Unification.OmegaNetworks.Assembly
end

/-!
# Partial computation on encoded states

Only reachable records need to be checked. Auxiliary data may be
kept by charging its actual width. Zero weight rejects a branch.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m n : ℕ} {L : Set (Table F)} {I J : Type*}
  {A B C D : Format}

def Computes (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (x : I → A.obj) (y : I → B.obj) (w : I → F) (m : ℕ) : Prop :=
  ∃ f, Kernel F u L A B f m ∧ ∀ i v, f (x i) v = if y i = v then w i else 0

namespace Computes

variable {x : I → A.obj} {y : I → B.obj} {z : I → C.obj}
  {w v : I → F}

theorem restrict (h : Computes F u L A B x y w m) (j : J → I) :
    Computes F u L A B (x ∘ j) (y ∘ j) (w ∘ j) m :=
  let ⟨f, k, he⟩ := h
  ⟨f, k, fun i => he (j i)⟩

theorem mono (h : Computes F u L A B x y w m) (hm : m ≤ n) :
    Computes F u L A B x y w n :=
  let ⟨f, k, he⟩ := h
  ⟨f, k.mono hm, he⟩

theorem comp (h : Computes F u L A B x y w m) (k : Computes F u L B C y z v n) :
    Computes F u L A C x z (fun i => w i * v i) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨_, hf.comp hg, fun i t => ?_⟩
  simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    hg', mul_ite, mul_zero]

theorem par {q : I → D.obj} (h : Computes F u L A B x y w m) (k : Computes F u L C D z q v n) :
    Computes F u L (.pair A C) (.pair B D) (fun i => (x i, z i)) (fun i => (y i, q i))
      (fun i => w i * v i) (m + n) := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨_, hf.par hg, fun i t => ?_⟩
  simp only [he, hg', ite_mul, zero_mul]
  simp only [Prod.ext_iff, ite_and, mul_ite, mul_zero]

theorem of_action {f : A.obj → B.obj} {p : A.obj → F} (h : Action F u L A B f p m)
    (hf : ∀ i, f (x i) = y i) (hp : ∀ i, p (x i) = w i) : Computes F u L A B x y w m :=
  ⟨_, h, fun i t => by simp only [hf, hp]⟩

theorem of_map {f : A.obj → B.obj} (h : Map F u L A B f m)
    (hf : ∀ i, f (x i) = y i) : Computes F u L A B x y (fun _ => 1) m :=
  of_action (Action.of_map h) hf (fun _ => rfl)

theorem pair (hu : 3 ≤ u) (h : Computes F u L A B x y w m) (k : Computes F u L A C x z v n) :
    Computes F u L A (.pair B C) x (fun i => (y i, z i)) (fun i => w i * v i)
      (20 * A.width + (m + n)) := by
  have c : Circuit F A (.pair A A) (fun a => (a, a)) (5 * A.width) := by
    refine (Circuit.project (D := .pair A A) (Sum.elim id id) ?_).mono ?_
    · rintro a (i|i) <;> rfl
    · simp only [Format.width_pair]; omega
  have cp := of_map (L := L) (x := x) (Map.circuit hu c) (fun _ => rfl)
  have hh := cp.comp (h.par k)
  simpa only [one_mul, ← mul_assoc, show 4 * 5 = 20 by decide] using hh

end Computes
end Unification.OmegaNetworks.Assembly
end

/-!
# A controlled permutation of wide records

The tag order on the binary tree may differ from the numerical
order of addresses. A fixed permutation of the source slots
reconciles the two orders without any gates.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring Install
open scoped Classical

variable {F : Type} [Field F] {j v m : ℕ}

theorem labeled_perm {A D : Type} (name : B j ≃ A) (a : B j → A)
    (x y : B j → D) :
    (List.ofFn (fun i => (a i, y i))).Perm (List.ofFn (fun i => (name i, x i))) ↔
      Function.Bijective a ∧ ∀ i, y i = x (name.symm (a i)) := by
  constructor
  · intro h
    have he := h.map Prod.fst
    simp only [List.map_ofFn, Function.comp_def] at he
    have hi := List.nodup_ofFn.mp (he.symm.nodup (List.nodup_ofFn.mpr name.injective))
    have hh : Function.Surjective a := by
      intro k
      exact List.mem_ofFn.mp (he.symm.subset (List.mem_ofFn.mpr ⟨name.symm k, name.apply_symm_apply _⟩))
    refine ⟨⟨hi, hh⟩, fun i => ?_⟩
    obtain ⟨l, hl⟩ := List.mem_ofFn.mp (h.subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [← (Prod.mk.inj hl).1, name.symm_apply_apply]
    exact (Prod.mk.inj hl).2.symm
  · rintro ⟨ha, h⟩
    let e := (Equiv.ofBijective a ha).trans name.symm
    have he : (fun i => (a i, y i)) = (fun i => (name i, x i)) ∘ e := by
      funext i
      exact Prod.ext (name.apply_symm_apply _).symm (h i)
    rw [he]
    exact Equiv.Perm.ofFn_comp_perm _ _

abbrev PermBus (j v : ℕ) :=
  (B j × slots (word v)) ⊕ (B j × (slots (word j) ⊕ slots (word v)))

def PermBus.address (z : PermBus j v → Bool) (i : B j) :=
  Control.decode j (fun p => z (.inr (i, .inl p)))

def PermBus.valid (z : PermBus j v → Bool) : Prop :=
  Function.Bijective (address z) ∧ ∀ i p, z (.inr (i, .inr p)) = z (.inl (address z i, p))

theorem permutation_weight (ht : Radix.Tag F j v m) :
    Weight F (fun z : PermBus j v → Bool => if PermBus.valid z then 1 else 0) m := by
  obtain ⟨A, hA⟩ := Layout.exists_tree (word j) j
  obtain ⟨B, hB⟩ := Layout.exists_tree (word v) j
  obtain ⟨C, hC⟩ := Layout.exists_tree (Tagged.row j (word v)) j
  let a := A.read (Tagged.indices j)
  have hi : Function.Injective a := List.nodup_ofFn.mp (by rw [hA]; exact Tagged.indices_nodup _)
  let π := Equiv.ofBijective (Control.index j ∘ a)
    (Finite.injective_iff_bijective.mp ((Control.index j).injective.comp hi))
  let e := ((π.symm.prodCongr (.refl _)).trans B.positions).sumCongr C.positions
  apply Weight.of_layout (a := Tagged.inputs j (word v)) e
  refine ⟨m, le_rfl, ?_⟩
  unfold Radix.Tag at ht
  convert ht using 1
  funext ⟨x, y⟩ _
  let z := bits (Tagged.inputs j (word v)) (x, y) ∘ e
  let n := π.trans (Control.index j).symm
  let s := fun i => (C.read y i).1
  let t := fun i => (C.read y i).2
  have hn : ⇑n = a := by funext i; exact (Control.index j).symm_apply_apply _
  have hL : flatten j (Tagged.label j x) = List.ofFn (fun i => (n i, B.read x i)) := by
    rw [Tagged.label, Control.flatten_zip, ← hB, ← hA, Control.zip_ofFn, hn]
  have hR : flatten j y = List.ofFn (fun i => (s i, t i)) := (hC y).symm
  have he (i : Coloring.B j) : PermBus.address z i = Control.index j (s i) := rfl
  have hb : Function.Bijective (PermBus.address z) ↔ Function.Bijective s := by
    constructor
    · intro h
      have h' := (Control.index j).symm.bijective.comp h
      simpa only [Function.comp_def, he, Equiv.symm_apply_apply] using h'
    · exact fun h => (Control.index j).bijective.comp h
  have hy (i : Coloring.B j) : (∀ p, z (.inr (i, .inr p)) = z (.inl (PermBus.address z i, p))) ↔
      t i = B.read x (n.symm (s i)) := by
    change _ ↔ (bits (word v)).symm _ = (bits (word v)).symm _
    rw [(bits (word v)).symm.injective.eq_iff, funext_iff]
    rfl
  have hv : PermBus.valid z ↔ (flatten j y).Perm (flatten j (Tagged.label j x)) := by
    rw [hL, hR, labeled_perm, PermBus.valid, hb]
    simp only [hy]
  change (if PermBus.valid z then (1 : F) else 0) = Tagged.tag F j (word v) (x, y) ()
  simp only [Tagged.tag, Tagged.permuted, hv]

end Unification.OmegaNetworks.Assembly
end

/-! # Tagged exchange on a vector of records with an arbitrary bit format -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly

open Coloring Install
open scoped Classical

variable {F : Type} [Field F] {j v m u : ℕ} {L : Set (Table F)} (A : Format)

abbrev exchangeIn (j : ℕ) := (Perm j).pair (.vec j A)
abbrev exchangeOut (j : ℕ) := Format.vec j A

def exchange (F : Type) [Field F] (x : (exchangeIn A j).obj) (y : (exchangeOut A j).obj) : F :=
  if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then 1 else 0

def exchangeCheck (F : Type) [Field F] (z : (exchangeIn A j).pins ⊕ (exchangeOut A j).pins → Bool) :=
  exchange A F ((exchangeIn A j).code.symm (z ∘ Sum.inl)) ((exchangeOut A j).code.symm (z ∘ Sum.inr))

private def namesIn (e : A.pins ↪ slots (word v)) :
    (exchangeIn A j).pins ⊕ (exchangeOut A j).pins ↪ PermBus j v :=
  ((Equiv.sumComm _ _).sumCongr (.refl _)).toEmbedding.trans
    ((Equiv.sumAssoc _ _ _).toEmbedding.trans
      (((Function.Embedding.refl _).prodMap e).sumMap
        ((Equiv.prodSumDistrib _ _ _).symm.toEmbedding.trans
          ((Function.Embedding.refl _).prodMap ((Function.Embedding.refl _).sumMap e)))))

private theorem pad_weight {I T : Type} [Fintype I] [Fintype T] (e : I ↪ T)
    {f : (T → Bool) → F} (h : Weight F f m) :
    Weight F (fun x => f (Function.extend e x (fun _ => false)))
      (Fintype.card I + 34 * Fintype.card T + m) := by
  have hd : Depends (fun x => Function.extend e x (fun _ => false)) 1 := by
    intro k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hk
      exact ⟨{a}, by simp, fun x y h => by simpa [e.injective.extend_apply] using h a (by simp)⟩
    · exact ⟨∅, by simp, fun x y _ => by simp only [Function.extend_apply' _ _ _ hk]⟩
  exact (hd.bnet F).weight h

theorem exchange_weight (ht : Radix.Tag F j v m) (ha : A.width ≤ v) :
    Weight F (exchangeCheck (j := j) A F) (m + 100 * 2 ^ j * (j + v + 1)) := by
  obtain ⟨e⟩ : Nonempty (A.pins ↪ slots (word v)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Format.width] using ha)
  let k := namesIn (j := j) A e
  have h := pad_weight k (permutation_weight ht)
  have hn : Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) +
      34 * Fintype.card (PermBus j v) + m ≤ m + 100 * 2 ^ j * (j + v + 1) := by
    have hh := Fintype.card_le_of_embedding k
    change Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) ≤ Fintype.card (PermBus j v) at hh
    have he : Fintype.card (PermBus j v) = 2 ^ j * v + 2 ^ j * (j + v) := by simp [PermBus]
    rw [he] at hh ⊢
    generalize Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) = n at hh ⊢
    ring_nf at hh ⊢
    omega
  convert h.mono hn using 1
  funext z
  let t := Function.extend k z (fun _ => false)
  let x := (exchangeIn A j).code.symm (z ∘ Sum.inl)
  let y := (exchangeOut A j).code.symm (z ∘ Sum.inr)
  have h₁ (i : B j) (s : A.pins) : t (.inl (i, e s)) = z (.inl (.inr (i, s))) :=
    k.injective.extend_apply _ _ (.inl (.inr (i, s)))
  have h₂ (i : B j) (s : A.pins) : t (.inr (i, .inr (e s))) = z (.inr (i, s)) :=
    k.injective.extend_apply _ _ (.inr (i, s))
  have haddr : PermBus.address t = x.1 := by
    funext i
    apply congrArg (Control.decode j)
    funext s
    exact k.injective.extend_apply _ _ (.inl (.inl (i, s)))
  have hp (i l : B j) :
      y i = x.2 l ↔ ∀ s, t (.inr (i, .inr s)) = t (.inl (l, s)) := by
    change A.code.symm _ = A.code.symm _ ↔ _
    rw [A.code.symm.injective.eq_iff, funext_iff]
    constructor
    · intro he s
      by_cases hs : s ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hs
        rw [h₁, h₂]
        exact he _
      have he₁ : Sum.inr (i, Sum.inr s) ∉ Set.range k := by
        rintro ⟨(a | a) | a, hh⟩ <;> first
          | solve | cases hh
          | exact hs ⟨a.2, Sum.inr.inj (Prod.mk.inj (Sum.inr.inj hh)).2⟩
      have he₂ : Sum.inl (l, s) ∉ Set.range k := by
        rintro ⟨(a | a) | a, hh⟩ <;> first
          | solve | cases hh
          | exact hs ⟨a.2, (Prod.mk.inj (Sum.inl.inj hh)).2⟩
      simp only [t, Function.extend_apply' _ _ _ he₁, Function.extend_apply' _ _ _ he₂]
    · intro h s
      exact (h₂ i s).symm.trans ((h (e s)).trans (h₁ l s))
  have he : PermBus.valid t ↔ Function.Bijective x.1 ∧ y = x.2 ∘ x.1 := by
    simp only [PermBus.valid, haddr, funext_iff, Function.comp_apply, hp]
  change (if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then (1 : F) else 0) =
    if PermBus.valid t then 1 else 0
  simp only [he]

theorem permutation_kernel (hu : 3 ≤ u) (ht : Radix.Tag F j v m) (ha : A.width ≤ v) :
    Kernel F u L (exchangeIn A j) (exchangeOut A j) (exchange A F)
      (4 * m + 1000 * 2 ^ j * (j + v + 1)) := by
  have h := Kernel.of_weight hu (Transcript.of_weight (L := L) hu (exchange_weight A ht ha))
  have hh : 4 * (m + 100 * 2 ^ j * (j + v + 1)) + 4 * (exchangeOut A j).width ≤ 4 * m + 1000 * 2 ^ j * (j + v + 1) := by
    rw [Format.width_vec]
    have := Nat.mul_le_mul_left (2 ^ j) ha
    ring_nf at this ⊢
    omega
  simpa [exchangeCheck, Function.comp_def] using h.mono hh

end Unification.OmegaNetworks.Assembly
end

/-!
# A common interface for exchanging wide records

The compression argument uses a trivalent tagged permutation.
The many-list descent can instead spend a sorting table. Both
realizations have the same bit-level correctness condition.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring

def Access (F : Type) [Field F] (u : ℕ) (L : Set (Table F)) (j v n : ℕ) : Prop :=
  ∀ A : Format, A.width ≤ v →
    Kernel F u L (exchangeIn A j) (exchangeOut A j) (exchange A F) (4 * n + 1000 * 2 ^ j * (j + v + 1))

variable {F : Type} [Field F] {u j v n : ℕ} {L : Set (Table F)}

theorem Access.tag (h : 3 ≤ u) (ht : Radix.Tag F j v n) : Access F u L j v n :=
  fun A => permutation_kernel A h ht

theorem Access.widen {u' : ℕ} {L' : Set (Table F)} (h : Access F u L j v n)
    (hu : u ≤ u') (hL : L ⊆ L') : Access F u' L' j v n :=
  fun A ha => (h A ha).widen hu hL

end Unification.OmegaNetworks.Assembly
end

section
/-! # Budget for packing calls with a common table label -/

namespace Unification.OmegaNetworks.BatchDescent.Label

open Finset

/-- Allow one enable bit per call. The rest of the address can encode
the shared label and the dictionary's enable bit. -/
def cap (w a : ℕ) := (w / 2) / (1 + a)

def blocks (w a n : ℕ) := min n (n / cap w a + 1)

theorem cap_bound (w a : ℕ) : cap w a * (1 + a) ≤ w / 2 := Nat.div_mul_le_self _ _

theorem block_space {w a : ℕ} (hw : 64 ≤ w) (ha : a ≤ w / 4) (n : ℕ) :
    n ≤ blocks w a n * cap w a := by
  have hc : 0 < cap w a := Nat.div_pos (by omega) (by omega)
  unfold blocks
  rcases min_choice n (n / cap w a + 1) with h|h <;> rw [h]
  · exact Nat.le_mul_of_pos_right _ hc
  · rw [mul_comm]; exact (Nat.lt_mul_div_succ n hc).le

private theorem block_cost {w a : ℕ} (hw : 64 ≤ w) (ha : a ≤ w / 4) (n : ℕ) :
    w * blocks w a n ≤ 8 * ((1 + a) * n) + w := by
  have h : w / 2 < (1 + a) * (cap w a + 1) := Nat.lt_mul_div_succ _ (by omega)
  have h' : w ≤ 8 * ((1 + a) * cap w a) := by rw [mul_add, mul_one] at h; omega
  calc
    _ ≤ w * (n / cap w a + 1) := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ ≤ 8 * ((1 + a) * cap w a) * (n / cap w a) + w := by
      rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h') _
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      gcongr
      exact Nat.mul_div_le _ _

theorem choose_rows {I : Type} [Fintype I] {w s : ℕ} (hw : 64 ≤ w)
    (hI : Fintype.card I ≤ 2 ^ (w / 4)) (a n : I → ℕ) (ha : ∀ i, a i ≤ w / 4)
    (hs : ∑ i, (1 + a i) * n i ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1)) :
    ∃ j : ℕ, w ≤ j ∧ j + 1 ≤ 2 * w ∧ (∑ i, blocks w (a i) (n i)) ≤ 2 ^ j ∧
      2 ^ j * (1 + j) ≤ 40 * (s + w * 2 ^ w) := by
  let R := ∑ i, blocks w (a i) (n i)
  have ht : R ≤ s := le_trans (sum_le_sum fun i _ =>
    (min_le_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))) hs
  have hc : w * R ≤ 8 * s + w * 2 ^ w := by
    have h := sum_le_sum (s := univ) fun i _ => block_cost hw (ha i) (n i)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
    have hcard := hI.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show w / 4 ≤ w by omega))
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left 8 hs) (by rw [mul_comm _ w]; gcongr))
  by_cases hR : R ≤ 2 ^ w
  · refine ⟨w, le_rfl, by omega, hR, ?_⟩
    nlinarith [Nat.mul_le_mul_left (2 ^ w) (show 1 ≤ w by omega)]
  let j := Nat.clog 2 R
  have hlo : w < j := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (lt_of_not_ge hR)
  have hhi : j ≤ 2 * w - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (ht.trans hs')
  refine ⟨j, hlo.le, by omega, Nat.le_pow_clog (by decide) _, ?_⟩
  have hp : 2 ^ j ≤ 2 * R := by
    have he : 2 ^ (j - 1) < R := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    omega
  calc
    _ ≤ (2 * R) * (2 * w) := Nat.mul_le_mul hp (by omega)
    _ ≤ _ := by nlinarith only [hc, Nat.zero_le s, Nat.zero_le (w * 2 ^ w)]

end Unification.OmegaNetworks.BatchDescent.Label
end

/-!
# One dictionary for heterogeneous calls

A row contains one table label and several argument tuples for that
same table. Unused positions contribute the scalar one.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Label
open Finset Classical Transcript

variable {F X I R : Type} [Field F] [Fintype I]

private theorem group [Fintype R] {w : ℕ} (hw : 64 ≤ w) (hI : Fintype.card I ≤ w / 4)
    (k : (I → Bool) → F) (r : R → I → X) :
    ∃ (f : (Fin (w / 2) → Bool) → F)
      (q : Fin (blocks w (Fintype.card I) (Fintype.card R)) → Fin (w / 2) → X ⊕ Bool),
      ∀ x : X → Bool, ∏ i, f (Sum.elim x id ∘ q i) = ∏ j, k (x ∘ r j) := by
  let C := Fin (cap w (Fintype.card I))
  let B := Fin (blocks w (Fintype.card I) (Fintype.card R))
  let col : C × Option I ↪ Fin (w / 2) := (Function.Embedding.nonempty_of_card_le
    (by simpa [C, add_comm] using cap_bound w (Fintype.card I))).some
  let idx : R ↪ B × C := (Function.Embedding.nonempty_of_card_le
    (by simpa [B, C] using block_space hw hI (Fintype.card R))).some
  let taps (j : R) (i : Option I) : X ⊕ Bool := i.elim (.inr true) (fun t => .inl (r j t))
  let p := Function.extend idx taps (fun _ _ => .inr false)
  let q (b : B) := Function.extend col (fun i => p (b, i.1) i.2) (fun _ => .inr false)
  let f (y : Fin (w / 2) → Bool) :=
    ∏ c : C, if y (col (c, none)) then k (fun i => y (col (c, some i))) else 1
  refine ⟨f, q, fun x => ?_⟩
  let g (i : B × C) := if Sum.elim x id (p i none)
    then k (fun j => Sum.elim x id (p i (some j))) else 1
  have he (b : B) : f (Sum.elim x id ∘ q b) = ∏ c, g (b, c) := by
    simp only [f, q, Function.comp_apply, col.injective.extend_apply, g]
  simp only [he]
  rw [← Fintype.prod_prod_type g, ← prod_subset (subset_univ (univ.image idx))]
  · rw [prod_image idx.injective.injOn]
    simp [g, p, idx.injective.extend_apply, taps, Function.comp_def]
  · intro i _ hi
    have hn : ¬∃ j, idx j = i := by simpa using hi
    simp [g, p, Function.extend_apply' _ _ _ hn]

variable [Fintype X] {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- The arity bound for the output can be chosen independently of the
labels. It suffices to allow all required sorting tables. -/
theorem packed_calls {w u s : ℕ} (hw : 64 ≤ w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hI : Fintype.card I ≤ 2 ^ (w / 4)) (hA : ∀ i, Fintype.card (A i) ≤ w / 4)
    (hs : ∑ i, (1 + Fintype.card (A i)) * Fintype.card (B i) ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1))
    (k : (i : I) → (A i → Bool) → F) (r : (i : I) → B i → A i → X) :
    WideWeight F u (SortTables F w) (fun x => ∏ i, ∏ j, k i (x ∘ r i j))
      (4 * Fintype.card X + 440000 * (s + w * 2 ^ w)) := by
  obtain ⟨j, hj, hj', hrows, hcost⟩ := choose_rows hw hI _ _ hA hs hs'
  choose f t ht using fun i => group hw (hA i) (k i) (r i)
  let R := Σ i, Fin (blocks w (Fintype.card (A i)) (Fintype.card (B i)))
  let Y := Fin (w / 4) ⊕ Fin (w / 2)
  let name : I ↪ (Fin (w / 4) → Bool) := (Function.Embedding.nonempty_of_card_le (by simpa using hI)).some
  let F₀ (y : Y → Bool) := Function.extend name f (fun _ _ => 1) (y ∘ Sum.inl) (y ∘ Sum.inr)
  let read (a : R) : Y → X ⊕ Bool := Sum.elim (Sum.inr ∘ name a.1) (t a.1 a.2)
  have he (x : X → Bool) (a : R) : F₀ (Sum.elim x id ∘ read a) =
      f a.1 (Sum.elim x id ∘ t a.1 a.2) := by
    change Function.extend name f _ (name a.1) _ = _
    rw [name.injective.extend_apply]
    rfl
  have hu' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj')) (by omega)
  have h := dictionary hj hj' hu hu' (by simp [Y]; omega) (by simpa [R] using hrows) F₀ read
  intro a e
  obtain ⟨n, hn, h⟩ := h a e
  refine ⟨n, by rw [mul_assoc] at hn; omega, ?_⟩
  have eq (x : X → Bool) : (∏ i : R, F₀ (Sum.elim x id ∘ read i)) = ∏ i, ∏ j, k i (x ∘ r i j) := by
    simp only [he, R, Fintype.prod_sigma, ht]
  simpa only [eq] using h

end Unification.OmegaNetworks.BatchDescent.Label
end

/-! # Reading labeled gates on a common tape -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Label
open Classical Finset Transcript Install Processor

variable {F V X : Type} [Field F] [Fintype V] [Fintype X]

abbrev args (T : Table F) := Wire.pair T.1 T.2.1

def applyTable (T : Table F) (x : Val (args T)) : F := T.2.2 x.1 x.2

def tableBits (T : Table F) (x : slots (args T) → Bool) : F :=
  applyTable T ((bits (args T)).symm x)

theorem bend {u : ℕ} {M : Set (Table F)} (hu : 3 ≤ u) (T : Table F)
    (ht : arity T ≤ u) (hk : arity T ≤ 3 ∨ T ∈ M) :
    ∃ s ≤ 9 * (1 + arity T), Wide F u M (args T) .unit (fun x _ => applyTable T x) s := by
  obtain ⟨a, b, k⟩ := T
  let v := Wide.table a b k ht hk
  obtain ⟨m, hm, l⟩ := DNet.id F b
  obtain ⟨n, hn, l⟩ := l.includeWide (L := M) hu
  obtain ⟨p, hp, r⟩ := (Tagged.cap (F := F) b).includeWide (L := M) hu
  have h := (v.par l).comp r
  refine ⟨1 + (wd a + wd b) + n + p, by unfold arity; dsimp; omega, ?_⟩
  convert h using 1
  funext x _
  change k x.1 x.2 = ∑ y : Val b × Val b,
    (k x.1 y.1 * if x.2 = y.2 then 1 else 0) * if y.1 = y.2 then 1 else 0
  simp [Fintype.sum_prod_type, mul_ite]

variable (T : V → Table F) (L : Finset (Table F))

private def regroup : (Σ t : ↥L, {v // T v = t.val}) ≃ {v // T v ∈ L} where
  toFun x := ⟨x.2.val, x.2.property.symm ▸ x.1.property⟩
  invFun x := ⟨⟨T x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  left_inv := by rintro ⟨⟨t, ht⟩, ⟨v, h⟩⟩; change T v = t at h; subst t; rfl
  right_inv _ := rfl

/-- Replace just the labeled factors by one dictionary. -/
theorem tape {w u s : ℕ} (hw : 64 ≤ w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hL : L.card ≤ 2 ^ (w / 4)) (ht : ∀ t ∈ L, arity t ≤ w / 4)
    (hs : ∑ v, (1 + arity (T v)) ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1))
    (r : ∀ v, slots (args (T v)) → X) :
    WideWeight F u (SortTables F w) (fun x => ∏ v : {v // T v ∈ L}, tableBits (T v) (x ∘ r v))
      (4 * Fintype.card X + 440000 * (s + w * 2 ^ w)) := by
  let A (t : ↥L) := slots (args t.val)
  let B (t : ↥L) := {v // T v = t.val}
  let read (t : ↥L) (v : B t) : A t → X := cast (congrArg (fun t => slots (args t) → X) v.property) (r v.val)
  have card (t : ↥L) : Fintype.card (A t) = arity t.val := card_slots _
  have cost : ∑ t, (1 + Fintype.card (A t)) * Fintype.card (B t) ≤ s := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun v => T v ∈ L) (fun v => 1 + arity (T v))
    have h' : (∑ v : {v // T v ∈ L}, (1 + arity (T v))) ≤ s := (Nat.le_add_right _ _).trans (h.le.trans hs)
    rw [← (regroup T L).sum_comp, Fintype.sum_sigma] at h'
    refine le_trans ?_ h'
    apply sum_le_sum
    intro t _
    have he (v : B t) : T ((regroup T L ⟨t, v⟩).val) = t.val := v.property
    simp [he, card, B, mul_comm]
  have H := packed_calls hw hu ha (by simpa using hL) (fun t => by rw [card]; exact ht _ t.property)
    cost hs' (fun t => tableBits t.val) read
  convert H using 1
  funext x
  rw [← (regroup T L).prod_comp, Fintype.prod_sigma]
  apply prod_congr rfl
  intro t _
  apply prod_congr rfl
  intro v _
  obtain ⟨t, ht⟩ := t
  obtain ⟨v, hv⟩ := v
  change T v = t at hv
  subst t
  rfl

end Unification.OmegaNetworks.BatchDescent.Label
end

/-!
# Applying small dictionaries with many output bits

Guess the output bits and check each complete answer with one scalar
dictionary call. The tape then has a unique extension, so the output
can feed a second weighted computation without a multiplicity factor.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Transcript Install Classical

variable {F I J X Y R : Type} [Field F] [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [Fintype R] {w j u m n : ℕ}

variable (f : (I → Bool) → J → Bool) (input : R → I → X ⊕ Bool) (output : R × J ≃ Y)

def applyRows (x : X → Bool) (y : Y) : Bool :=
  let z := output.symm y
  f (Sum.elim x id ∘ input z.1) z.2

theorem transform (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (hI : Fintype.card I + Fintype.card J < j) (hR : Fintype.card R ≤ 2 ^ j) :
    WideWeight F u (SortTables F w)
      (fun x : X ⊕ Y → Bool => if applyRows f input output (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0)
      (4 * Fintype.card (X ⊕ Y) + 11000 * 2 ^ j * (1 + j)) := by
  let k (v : I ⊕ J → Bool) : F := if f (v ∘ Sum.inl) = v ∘ Sum.inr then 1 else 0
  let r (p : R) : I ⊕ J → (X ⊕ Y) ⊕ Bool :=
    Sum.elim (fun i => Sum.map Sum.inl id (input p i)) (fun t => .inl (.inr (output (p, t))))
  have H := dictionary hj hj' hu ha (by simpa using hI) hR k r
  convert H using 1
  funext x
  have hk (p) : k (Sum.elim x id ∘ r p) =
      if ∀ t, applyRows f input output (x ∘ Sum.inl) (output (p, t)) = x (.inr (output (p, t)))
      then 1 else 0 := by
    have e : (Sum.elim x id ∘ r p) ∘ Sum.inl = Sum.elim (x ∘ Sum.inl) id ∘ input p := by
      funext t
      simp only [Function.comp_apply, r, Sum.elim_inl]
      cases input p t <;> rfl
    simp only [k, e, funext_iff, applyRows, Equiv.symm_apply_apply]
    rfl
  simp_rw [hk]
  by_cases he : applyRows f input output (x ∘ Sum.inl) = x ∘ Sum.inr
  · simp [he]
  · rw [ite_eq_right he, eq_comm]
    obtain ⟨y, hy⟩ := Function.ne_iff.mp he
    obtain ⟨⟨p, t⟩, rfl⟩ := output.surjective y
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right (fun h => hy (h t)))

/-- Existentially hide the unique output tape after weighting it. -/
theorem bind {L : Set (Table F)} {f : (X → Bool) → Y → Bool} {k : (X ⊕ Y → Bool) → F}
    (hu : 3 ≤ u)
    (hf : WideWeight F u L (fun x => if f (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0) m)
    (hk : WideWeight F u L k n) :
    WideWeight F u L (fun x => k (Sum.elim x (f x)))
      (8 * (Fintype.card X + Fintype.card Y) + 9 * (m + n)) := by
  let test (x : X ⊕ Y → Bool) : F := if f (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0
  let jobs (b : Bool) := if b then test else k
  let costs (b : Bool) := if b then m else n
  have ready (b : Bool) : WideWeight F u L (jobs b) (costs b) := by
    cases b
    · exact hk
    · exact hf
  have H := wide_sum jobs (fun _ => id) costs hu ready
  convert H using 1
  · funext x
    simp [weightedSum, jobs, test, Function.comp_def]
    change k (Sum.elim x (f x)) = ∑ y, (if f x = y then 1 else 0) * k (Sum.elim x y)
    simp [ite_mul]
  · simp [costs]

end Unification.OmegaNetworks.BatchDescent
end

/-!
# Packet matching with two permitted long sorts

Compare the sorted list before and after reversing active directions.
No distinctness test is needed for the inactive records.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Transcript Messages Install
open scoped Classical

variable (F : Type) [Field F] {X : Type} [Fintype X] {w j u H z : ℕ}

def packetRows (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) (x : X → Bool) :=
  List.ofFn (fun i => (bits (Messages.row H z)).symm (Sum.elim x id ∘ tap i))

def paired (l : List (Val (Messages.row H z))) : Prop := (l.map (reverse H z)).Perm l

theorem sorted_iff {a : Wire} [LinearOrder (Val a)] (x y : Val (tree j a)) :
    sortTree j x = sortTree j y ↔ (flatten j y).Perm (flatten j x) := by
  constructor
  · intro h; exact (sortTree_perm j y).symm.trans (h ▸ sortTree_perm j x)
  · intro h
    exact Tagged.unique_sort j y (sortTree j x) ((sortTree_perm ..).trans h.symm) (sortTree_sorted ..)

theorem packet_with {G : Set (Table F)}
    (allowSort : ∀ (_ : LinearOrder (Val (Messages.row H z))),
      Fast F (Messages.row H z) → sorter F (Messages.row H z) j ∈ G)
    (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hh : H + z + 2 ≤ 4 * w)
    (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) :
    WideWeight F u G (fun x => if paired (packetRows tap x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  let a := Messages.row H z
  let b := tree j a
  have hw : wd a = H + z + 2 := wd_word _
  obtain ⟨o, ho⟩ := Tagged.exists_comparator F a
  let _ := o
  have hf : Fast F a := ho.mono (by omega)
  have hsort : DWide F u G b b (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    rw [← arity_sorter F a j]
    exact ⟨_, le_rfl, Wide.table _ _ _ (by change Processor.arity (sorter F a j) ≤ u; rw [arity_sorter, hw]; exact ha)
      (.inr (allowSort o hf))⟩
  obtain ⟨L, hL⟩ := Layout.exists_tree a j
  let f := Function.uncurry tap
  intro c e
  have read := (tap_depends f).bnet F c b e L.positions
  have prep := (DNet.id F b).pair (Tagged.mapRows_net (reverse_net F H z) j)
  obtain ⟨m, hm, h⟩ := (DWide.of_dnet hu (read.comp prep)).comp (hsort.par hsort)
  obtain ⟨n, hn, cap⟩ := (Tagged.cap (F := F) b).includeWide (L := G) hu
  refine ⟨m + n, ?_, ?_⟩
  · simp only [b, wd_tree, hw, Fintype.card_prod, Fintype.card_fin, localCost] at hm hn
    rw [OmegaNetworks.card_slots, wd_word] at hm
    have hk := Nat.mul_le_mul_left (2 ^ j) hh
    have := Nat.two_pow_pos j
    ring_nf at hm hn hk ⊢
    omega
  · have hc := h.comp cap
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc
    convert hc using 1
    funext x _
    let y := (bits b).symm (Sum.elim (bits c x ∘ e) id ∘ f ∘ L.positions.symm)
    have hy : flatten j y = packetRows tap (bits c x ∘ e) := by
      rw [← hL]
      unfold packetRows
      congr 1
      funext i
      simp only [Layout.read, y, b, Equiv.apply_symm_apply, Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    change (if paired _ then (1 : F) else 0) =
      if sortTree j y = sortTree j (Tagged.mapRows (reverse H z) j y) then 1 else 0
    simp only [sorted_iff, Tagged.flatten_mapRows, hy, paired]
    split <;> simp_all

theorem packet (hj : w ≤ j) (hj' : j ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hl : w ≤ H + z + 2) (hh : H + z + 2 ≤ 4 * w)
    (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) :
    WideWeight F u (SortTables F w) (fun x => if paired (packetRows tap x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  apply packet_with F _ hu ha hh tap
  intro o hf
  have hw : wd (Messages.row H z) = H + z + 2 := wd_word _
  exact ⟨j, Messages.row H z, o, hf, hj, hj', hw.ge.trans' hl, hw.le.trans hh, rfl⟩

end Unification.OmegaNetworks.BatchDescent
end

/-! # A packet plan may have repeated inactive headers -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Transcript.Messages
open scoped Classical

structure PacketPlan (I : Type) (H : ℕ) where
  head : I → Val (word (H + 2))
  peer : Equiv.Perm I
  inactive : ∀ i, (head i).1 = false → peer i = i
  pairs : ∀ i, head (peer i) = opposite (head i)
  unique : ∀ i k, (head i).1 = true → head i = head k → i = k

namespace PacketPlan
variable {I : Type} {H z j : ℕ} (p : PacketPlan I H) (e : I ↪ Fin (2 ^ j))
    (v : I → Val (word z))

def packed : Fin (2 ^ j) → Val (row H z) :=
  Function.extend e (fun i => assemble (p.head i) (v i)) (fun _ => Lookup.zero _)

@[simp] theorem packed_apply (i : I) : p.packed e v (e i) = assemble (p.head i) (v i) :=
  e.injective.extend_apply _ _ _

theorem packed_other (i : Fin (2 ^ j)) (hi : i ∉ Set.range e) :
    p.packed e v i = Lookup.zero _ :=
  Function.extend_apply' _ _ _ hi

/-- The long-sort test now checks exactly one equality of payloads per
active pair. Padded positions and inactive records require no pairing. -/
theorem matching : paired (List.ofFn (p.packed e v)) ↔
    ∀ i, (p.head i).1 = true → v (p.peer i) = v i := by
  unfold paired
  constructor
  · intro hs i hi
    have hh : reverse H z (p.packed e v (e i)) ∈ List.ofFn (p.packed e v) :=
      hs.subset (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨_, rfl⟩))
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hh
    rw [packed_apply, reverse_assemble, ← p.pairs] at hk
    have hp : (p.head (p.peer i)).1 = true := by rw [p.pairs]; exact hi
    by_cases he : k ∈ Set.range e
    · obtain ⟨l, rfl⟩ := he
      rw [packed_apply] at hk
      have he := congrArg (header H z) hk
      simp only [header_assemble] at he
      have := p.unique _ _ hp he.symm
      subst l
      exact assemble_injective _ hk
    · rw [packed_other _ _ _ _ he] at hk
      have h := congrArg Prod.fst hk
      change false = (p.head (p.peer i)).1 at h
      rw [hp] at h
      contradiction
  · intro h
    rw [List.map_ofFn]
    have he : reverse H z ∘ p.packed e v = p.packed e v ∘ p.peer.viaEmbedding e := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hk
        rw [Equiv.Perm.viaEmbedding_apply, packed_apply, packed_apply, reverse_assemble, ← p.pairs]
        cases hi : (p.head i).1
        · rw [p.inactive i hi]
        · rw [h i hi]
      · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hk, packed_other _ _ _ _ hk]
        rfl
    rw [he]
    exact Equiv.Perm.ofFn_comp_perm _ _

end PacketPlan
end Unification.OmegaNetworks.BatchDescent
end

/-! # Hardwired packet layouts for a partial batch -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Transcript Transcript.Messages
open scoped Classical

variable {X I : Type} {H z : ℕ}

private def appendTap (H : ℕ) : (z : ℕ) →
    (slots (word z) → X) → (slots (word H) → X) → slots (word (H + z)) → X
  | 0, _, a => a
  | z + 1, b, a => Sum.elim (b ∘ Sum.inl) (appendTap H z (b ∘ Sum.inr) a)

private theorem decode_append (x : X → Bool) (a : slots (word H) → X)
    (b : slots (word z) → X) :
    (bits (word (H + z))).symm (x ∘ appendTap H z b a) =
      appendWord H z ((bits (word z)).symm (x ∘ b)) ((bits (word H)).symm (x ∘ a)) := by
  induction z with
  | zero => rfl
  | succ z ih => exact Prod.ext rfl (ih _)

def joinTap (a : slots (word (H + 2)) → X) (b : slots (word z) → X) :
    slots (row H z) → X :=
  Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr ∘ Sum.inl)
    (appendTap H z b (a ∘ Sum.inr ∘ Sum.inr)))

theorem decode_join (x : X → Bool) (a : slots (word (H + 2)) → X)
    (b : slots (word z) → X) :
    (bits (row H z)).symm (x ∘ joinTap a b) =
      assemble ((bits (word (H + 2))).symm (x ∘ a)) ((bits (word z)).symm (x ∘ b)) :=
  Prod.ext rfl (Prod.ext rfl (decode_append x _ b))

/-- The tensor is fixed before the headers are known. The semantic
description only requires well-formedness on inputs where it is used. -/
theorem packet_plan_with (F : Type) [Field F] [Fintype X] [Fintype I] {w j u : ℕ}
    {G : Set (Table F)}
    (allowSort : ∀ (_ : LinearOrder (Val (row H z))), Fast F (row H z) → sorter F (row H z) j ∈ G)
    (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hh : H + z + 2 ≤ 4 * w)
    (hi : Fintype.card I ≤ 2 ^ j)
    (head : I → slots (word (H + 2)) → X ⊕ Bool) (body : I → slots (word z) → X ⊕ Bool) :
    ∃ f : (X → Bool) → F, WideWeight F u G f
        (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (p : PacketPlan I H),
        (∀ i, bits (word (H + 2)) (p.head i) = Sum.elim x id ∘ head i) →
        f x = if ∀ i, (p.head i).1 = true →
          Sum.elim x id ∘ body (p.peer i) = Sum.elim x id ∘ body i then 1 else 0 := by
  let e : I ↪ Fin (2 ^ j) := (Function.Embedding.nonempty_of_card_le (by simpa using hi)).some
  let tap := Function.extend e (fun i => joinTap (head i) (body i))
    (fun _ => Sum.inr ∘ bits (row H z) (Lookup.zero _))
  refine ⟨_, packet_with F allowSort hu ha hh tap, ?_⟩
  intro x p hp
  let v := fun i => (bits (word z)).symm (Sum.elim x id ∘ body i)
  have eq : packetRows tap x = List.ofFn (p.packed e v) := by
    unfold packetRows
    congr 1
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      simp only [tap, e.injective.extend_apply, PacketPlan.packed_apply]
      rw [decode_join, ← hp, Equiv.symm_apply_apply]
    · rw [p.packed_other _ _ _ hi]
      unfold tap
      rw [Function.extend_apply' _ _ _ hi]
      exact (bits (row H z)).symm_apply_apply _
  simp only [eq, p.matching, v, Equiv.symm_apply_eq, Equiv.apply_symm_apply]

theorem packet_plan (F : Type) [Field F] [Fintype X] [Fintype I] {w j u : ℕ}
    (hj : w ≤ j) (hj' : j ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hl : w ≤ H + z + 2) (hh : H + z + 2 ≤ 4 * w)
    (hi : Fintype.card I ≤ 2 ^ j)
    (head : I → slots (word (H + 2)) → X ⊕ Bool) (body : I → slots (word z) → X ⊕ Bool) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f
        (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (p : PacketPlan I H),
        (∀ i, bits (word (H + 2)) (p.head i) = Sum.elim x id ∘ head i) →
        f x = if ∀ i, (p.head i).1 = true →
          Sum.elim x id ∘ body (p.peer i) = Sum.elim x id ∘ body i then 1 else 0 := by
  apply packet_plan_with F _ hu ha hh hi head body
  intro o hf
  have hw : wd (Messages.row H z) = H + z + 2 := wd_word _
  exact ⟨j, row H z, o, hf, hj, hj', hw.ge.trans' hl, hw.le.trans hh, rfl⟩

end Unification.OmegaNetworks.BatchDescent
end

/-! # Pairing and padding bit positions on a shared row tape -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Classical

variable {I : Type} {H : ℕ}

theorem PacketPlan.square (a : PacketPlan I H) (i : I) : a.peer (a.peer i) = i := by
  by_cases h : (a.head i).1 = true
  · symm
    apply a.unique _ _ h
    rw [a.pairs, a.pairs]
    simp [Transcript.Messages.opposite, h]
    exact Prod.ext h rfl
  · rw [a.inactive _ (Bool.eq_false_iff.mpr h), a.inactive _ (Bool.eq_false_iff.mpr h)]

namespace Links

def pad {A B : Type} (f : A ↪ B) (x : B → Bool) : Prop :=
  ∀ i, i ∉ Set.range f → x i = false

def put {A B : Type} (f : A ↪ B) (x : A → Bool) : B → Bool :=
  Function.extend f x (fun _ => false)

theorem read_put {A B : Type} (f : A ↪ B) (x : A → Bool) : put f x ∘ f = x :=
  funext fun i => f.injective.extend_apply x (fun _ => false) i

theorem padded {A B : Type} (f : A ↪ B) (x : A → Bool) : pad f (put f x) :=
  fun _ h => Function.extend_apply' _ _ _ h

theorem put_read {A B : Type} (f : A ↪ B) {x : B → Bool} (hx : pad f x) :
    put f (x ∘ f) = x := by
  funext i
  by_cases h : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := h
    exact congrFun (read_put f _) k
  · exact ((padded f _) _ h).trans (hx _ h).symm

end Links
end Unification.OmegaNetworks.BatchDescent
end

/-!
# Naming whole rows by signed identifiers

Several pins can share one header. It suffices that equality of signed
identifiers coincide with equality of rows. Every live row then has a
unique opposite row, even if the unused headers are all identical.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Links
open Classical

variable {A B K : Type} {H : ℕ}

def flipped (x : Bool × K) := (!x.1, x.2)

private theorem flip_twice (x : Bool × K) : flipped (flipped x) = x := by simp [flipped]

variable (place : A → B) (key : A → Bool × K) (code : K ↪ Val (word H))

def header (i : B) : Val (word (H + 2)) :=
  if h : ∃ x, place x = i then (true, (key h.choose).1, code (key h.choose).2)
    else (false, false, Lookup.zero H)

theorem header_at (he : ∀ i j, key i = key j ↔ place i = place j) (p : A) :
    header place key code (place p) = (true, (key p).1, code (key p).2) := by
  have hp : ∃ x, place x = place p := ⟨p, rfl⟩
  rw [header, dite_eq_left hp, (he _ _).mpr hp.choose_spec]

theorem header_other (i : B) (h : i ∉ Set.range place) :
    header place key code i = (false, false, Lookup.zero H) := dite_eq_right h

theorem build_packet (he : ∀ i j, key i = key j ↔ place i = place j)
    (hp : ∀ x, ∃ y, key y = flipped (key x)) :
    ∃ p : PacketPlan B H, p.head = header place key code ∧
      ∀ x y, key y = flipped (key x) → p.peer (place x) = place y := by
  choose mate hm using hp
  let f (i : B) := if h : ∃ x, place x = i then place (mate h.choose) else i
  have route (x y : A) (h : key y = flipped (key x)) : f (place x) = place y := by
    have hh : ∃ a, place a = place x := ⟨x, rfl⟩
    unfold f
    rw [dite_eq_left hh, ← he, hm, (he _ _).mpr hh.choose_spec, h]
  have off (i : B) (hi : i ∉ Set.range place) : f i = i := dite_eq_right hi
  have inv : Function.Involutive f := by
    intro i
    by_cases hi : i ∈ Set.range place
    · obtain ⟨x, rfl⟩ := hi
      rw [route x (mate x) (hm x)]
      exact route _ x (by rw [hm, flip_twice])
    · rw [off i hi, off i hi]
  refine ⟨⟨header place key code, inv.toPerm, ?_, ?_, ?_⟩, rfl, route⟩
  · intro i hi
    apply off
    rintro ⟨x, rfl⟩
    rw [header_at _ _ _ he] at hi
    cases hi
  · intro i
    change header _ _ _ (f i) = _
    by_cases hi : i ∈ Set.range place
    · obtain ⟨x, rfl⟩ := hi
      rw [route x (mate x) (hm x), header_at _ _ _ he, header_at _ _ _ he, hm]
      rfl
    · rw [off i hi, header_other _ _ _ _ hi]
      rfl
  · intro i j hi hj
    have live (i : B) (hi : (header place key code i).1 = true) : i ∈ Set.range place := by
      by_contra hn
      rw [header_other _ _ _ _ hn] at hi
      cases hi
    obtain ⟨x, rfl⟩ := live i hi
    obtain ⟨y, rfl⟩ := live j (hj ▸ hi)
    rw [header_at _ _ _ he, header_at _ _ _ he] at hj
    obtain ⟨hd, heq⟩ := Prod.mk.inj (Prod.mk.inj hj).2
    exact (he x y).mp (Prod.ext hd (code.injective heq))

end Unification.OmegaNetworks.BatchDescent.Links
end

/-!
# Routing arbitrarily wide records by short sorts

Repeat the same permutation test with successive slices of the payload.
Each test compares two sorted arrays of pairs. Source addresses are
constants, and all the tests share a single array of target addresses.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Assembly Coloring Install Transcript
open scoped Classical

variable (F : Type) [Field F] {w j u m : ℕ}

private abbrev RowFromExchange (j m : ℕ) := Wire.pair (word j) (word m)

private def taps : (B j × slots (RowFromExchange j m)) ⊕ (B j × slots (RowFromExchange j m)) → PermBus j m ⊕ Bool
  | .inl (i, .inl p) => .inr ((Control.decode j).symm i p)
  | .inl (i, .inr p) => .inl (.inl (i, p))
  | .inr p => .inl (.inr p)

private theorem taps_perm (L : Layout (RowFromExchange j m) (tree j (RowFromExchange j m)) (B j))
    (hL : ∀ x, List.ofFn (L.read x) = flatten j x) (z : PermBus j m → Bool) :
    let e := L.positions.sumCongr L.positions
    let b := tree j (RowFromExchange j m)
    let x := (bits (.pair b b)).symm (Sum.elim z id ∘ taps ∘ e.symm)
    (flatten j x.2).Perm (flatten j x.1) ↔ PermBus.valid z := by
  intro e b x
  let n := (Control.index j).symm
  let s i := (bits (word m)).symm (fun p => z (.inl (i, p)))
  let t i := (bits (word m)).symm (fun p => z (.inr (i, .inr p)))
  let a := n ∘ PermBus.address z
  have he (i : B j) (r : slots (RowFromExchange j m)) :
      bits (RowFromExchange j m) (L.read x.1 i) r = Sum.elim z id (taps (.inl (i, r))) ∧
      bits (RowFromExchange j m) (L.read x.2 i) r = Sum.elim z id (taps (.inr (i, r))) := by
    simp only [Layout.read, Equiv.apply_symm_apply]
    change bits (.pair b b) x (e (.inl (i, r))) = _ ∧ bits (.pair b b) x (e (.inr (i, r))) = _
    simp [x]
  have h₁ : L.read x.1 = fun i => (n i, s i) := by
    funext i
    apply (bits (RowFromExchange j m)).injective
    funext r
    rw [(he i r).1]
    cases r with
    | inl p => rfl
    | inr p => exact (congrFun ((bits (word m)).apply_symm_apply (fun r => z (.inl (i, r)))) p).symm
  have h₂ : L.read x.2 = fun i => (a i, t i) := by
    funext i
    apply (bits (RowFromExchange j m)).injective
    funext r
    rw [(he i r).2]
    cases r with
    | inl p => exact (congrFun ((Control.decode j).symm_apply_apply (fun r => z (.inr (i, .inl r)))) p).symm
    | inr p => exact (congrFun ((bits (word m)).apply_symm_apply (fun r => z (.inr (i, .inr r)))) p).symm
  have ha : Function.Bijective a ↔ Function.Bijective (PermBus.address z) := by
    constructor
    · intro h
      simpa only [a, Function.comp_def, Equiv.symm_apply_apply] using n.symm.bijective.comp h
    · exact n.bijective.comp
  rw [← hL, ← hL, h₁, h₂, labeled_perm, ha]
  simp only [a, s, t, Function.comp_apply, Equiv.symm_apply_apply,
    (bits (word m)).symm.injective.eq_iff, funext_iff, PermBus.valid]

private theorem slice_weight (hu : 3 ≤ u) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (ha : 2 * 2 ^ j * (4 * w) ≤ u) (hm : m ≤ w) :
    WideWeight F u (SortTables F w)
      (fun z : PermBus j m → Bool => if PermBus.valid z then 1 else 0)
      (2000 * 2 ^ j * (w + 1)) := by
  let a := RowFromExchange j m
  let b := tree j a
  have hw : wd a = j + m := by simp [a, wd]
  obtain ⟨o, ho⟩ := Tagged.exists_comparator F a
  let _ := o
  have hf : Fast F a := ho.mono (by omega)
  have ok : sorter F a j ∈ SortTables F w := ⟨j, a, o, hf, hl, hr, by omega, by omega, rfl⟩
  have small : Processor.arity (sorter F a j) ≤ u := by
    rw [arity_sorter]
    exact (Nat.mul_le_mul_left _ (show wd a ≤ 4 * w by omega)).trans ha
  have hsort : DWide F u (SortTables F w) b b (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    rw [← arity_sorter F a j]
    exact ⟨_, le_rfl, Wide.table _ _ _ small (.inr ok)⟩
  obtain ⟨L, hL⟩ := Layout.exists_tree a j
  intro c e
  let p := L.positions.sumCongr L.positions
  have read := (tap_depends (taps (j := j) (m := m))).bnet F c (.pair b b) e p
  obtain ⟨k, hk, net⟩ := (DWide.of_dnet hu read).comp (hsort.par hsort)
  obtain ⟨l, hl', cap⟩ := (Tagged.cap (F := F) b).includeWide (L := SortTables F w) hu
  refine ⟨k + l, ?_, ?_⟩
  · simp only [b, wd_tree, hw, PermBus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      OmegaNetworks.card_slots, wd_word, localCost] at hk hl'
    have h₁ := Nat.mul_le_mul_left (2 ^ j) hr
    have h₂ := Nat.mul_le_mul_left (2 ^ j) hm
    have := Nat.two_pow_pos j
    ring_nf at hk hl' h₁ h₂ ⊢
    omega
  · have h := net.comp cap
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    convert h using 1
    funext x _
    let y := (bits (.pair b b)).symm (Sum.elim (bits c x ∘ e) id ∘ taps ∘ p.symm)
    change (if PermBus.valid _ then (1 : F) else 0) = if sortTree j y.1 = sortTree j y.2 then 1 else 0
    have he : (flatten j y.2).Perm (flatten j y.1) ↔ PermBus.valid (bits c x ∘ e) := taps_perm L hL _
    simp only [sorted_iff, he]

private theorem cover (A : Format) (v w : ℕ) (hw : 0 < w) (hv : A.width ≤ v) :
    ∃ m ≤ w, ∃ f : Fin (v / w + 1) × slots (word m) → A.pins, Function.Surjective f := by
  cases isEmpty_or_nonempty A.pins with
  | inl h =>
    let _ := h
    exact ⟨0, Nat.zero_le _, fun p => Empty.elim p.2, fun i => isEmptyElim i⟩
  | inr h =>
    let _ := h
    have h' : v ≤ (v / w + 1) * w := by
      have := Nat.mod_lt v hw
      have := Nat.mod_add_div v w
      rw [add_mul, one_mul, mul_comm (v / w) w]
      omega
    obtain ⟨g⟩ : Nonempty (A.pins ↪ Fin (v / w + 1) × slots (word w)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Format.width] using hv.trans h')
    exact ⟨w, le_rfl, Function.invFun g, fun i => ⟨g i, Function.leftInverse_invFun g.injective i⟩⟩

private abbrev Shuttle (A : Format) (j : ℕ) := (exchangeIn A j).pins ⊕ (exchangeOut A j).pins

private def slice {A : Format} (p : slots (word m) → A.pins) : PermBus j m → Shuttle A j
  | .inl (i, t) => .inl (.inr (i, p t))
  | .inr (i, .inl t) => .inl (.inl (i, t))
  | .inr (i, .inr t) => .inr (i, p t)

private theorem slices (A : Format) {c : ℕ} (f : Fin (c + 1) × slots (word m) → A.pins)
    (hf : Function.Surjective f) (z : Shuttle A j → Bool) :
    (∏ i, if PermBus.valid (z ∘ slice (fun t => f (i, t))) then (1 : F) else 0) =
      exchangeCheck A F z := by
  let x := (exchangeIn A j).code.symm (z ∘ Sum.inl)
  let y := (exchangeOut A j).code.symm (z ∘ Sum.inr)
  let pass := fun i => PermBus.valid (z ∘ slice (fun t => f (i, t)))
  have he (i) : pass i ↔ Function.Bijective x.1 ∧
      ∀ l t, z (.inr (l, f (i, t))) = z (.inl (.inr (x.1 l, f (i, t)))) := Iff.rfl
  have hb (l) : y l = x.2 (x.1 l) ↔
      ∀ p, z (.inr (l, p)) = z (.inl (.inr (x.1 l, p))) := by
    change A.code.symm _ = A.code.symm _ ↔ _
    rw [A.code.symm.injective.eq_iff, funext_iff]
    rfl
  have ok : (∀ i, pass i) ↔ Function.Bijective x.1 ∧ y = x.2 ∘ x.1 := by
    constructor
    · intro h
      refine ⟨((he 0).mp (h 0)).1, funext fun l => (hb l).mpr ?_⟩
      intro p
      obtain ⟨⟨i, t⟩, rfl⟩ := hf p
      exact ((he i).mp (h i)).2 l t
    · rintro ⟨ha, hy⟩ i
      exact (he i).mpr ⟨ha, fun l t => (hb l).mp (congrFun hy l) _⟩
  change (∏ i, if pass i then (1 : F) else 0) =
    if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then 1 else 0
  simp only [← ok]
  by_cases h : ∀ i, pass i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem exchange_weight (A : Format) (v : ℕ) (hw : 0 < w) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ j * (4 * w) ≤ u) (hv : A.width ≤ v) :
    WideWeight F u (SortTables F w) (exchangeCheck (j := j) A F) (100000 * 2 ^ j * (j + v + 1)) := by
  obtain ⟨m, hm, f, hf⟩ := cover A v w hw hv
  let test (_ : Fin (v / w + 1)) (z : PermBus j m → Bool) := if PermBus.valid z then (1 : F) else 0
  let read i : PermBus j m → Shuttle A j ⊕ Empty := Sum.inl ∘ slice (fun t => f (i, t))
  have g := wide_sum test read (fun _ => 2000 * 2 ^ j * (w + 1)) hu (fun _ => slice_weight F hu hl hr ha hm)
  have he : weightedSum test read = exchangeCheck A F := by
    funext z
    simpa [weightedSum, test, read, Function.comp_def] using slices F A f hf z
  rw [he] at g
  intro a e
  obtain ⟨l, hk, h⟩ := g a e
  refine ⟨l, hk.trans ?_, h⟩
  have hp : Fintype.card (Shuttle A j) = 2 ^ j * j + 2 ^ j * A.width + 2 ^ j * A.width := by
    rw [Fintype.card_sum]
    change (exchangeIn A j).width + (exchangeOut A j).width = _
    simp [exchangeIn, exchangeOut, Perm]
  have hs : (v / w + 1) * (w + 1) ≤ 2 * v + j + 1 := by
    have := Nat.div_mul_le_self v w
    have := Nat.div_le_self v w
    rw [add_mul, mul_add, mul_one, one_mul]
    omega
  have ht := Nat.mul_le_mul_left (2 ^ j) hs
  have hz := Nat.mul_le_mul_left (2 ^ j) hv
  simp only [hp, Fintype.card_empty, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]
  ring_nf at ht hz ⊢
  omega

theorem exchange (v : ℕ) (hw : 0 < w) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (ha : 2 * 2 ^ j * (4 * w) ≤ u) :
    Access F u (SortTables F w) j v (1000000 * 2 ^ j * (j + v + 1)) := by
  have hu : 3 ≤ u := by
    have := Nat.le_mul_of_pos_left (4 * w) (show 0 < 2 * 2 ^ j by positivity)
    omega
  intro A hv
  have h := Kernel.of_weight hu (exchange_weight F A v hw hl hr hu ha hv)
  have hh : 100000 * 2 ^ j * (j + v + 1) + 4 * (exchangeOut A j).width ≤
      4 * (1000000 * 2 ^ j * (j + v + 1)) + 1000 * 2 ^ j * (j + v + 1) := by
    rw [Format.width_vec]
    have := Nat.mul_le_mul_left (2 ^ j) hv
    ring_nf at this ⊢
    omega
  simpa [exchangeCheck, Function.comp_def] using h.mono hh

end Unification.OmegaNetworks.BatchDescent
end
