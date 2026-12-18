-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardCrossing
import Unification.OmegaNetworks.HardSector
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Positivity

section
/-!
# Signs in the transposition of a matrix of generator blocks

Reordering blocks uses only their lengths modulo two. The formula
therefore also applies with doubled energies in place of lengths.
-/

namespace Unification.OmegaNetworks.Sphere.Plant

variable {R α β γ : Type*} [CommRing R] {k : α → α → R}

private theorem contract_tail (f : α → R) (P Q : List α → R) (xs ys : List α)
    (h : ∀ y ∈ ys, f y = 0)
    (e : ∀ zs : List α, zs.Sublist xs → zs.length + 1 = xs.length → P (zs ++ ys) = Q zs) :
    contract f P (xs ++ ys) = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => exact contract_vanish f P ys h
  | cons x xs ih =>
    rw [List.cons_append, contract_cons, contract_cons, e xs (by simp) rfl]
    congr 1
    exact ih _ _ (fun zs hz he => e (x :: zs) (hz.cons_cons x) (by simp [he]))

/-- If no pair crosses a boundary, the perfect matching sum factors. -/
theorem wick_append (xs ys : List α) (h : ∀ x ∈ xs, ∀ y ∈ ys, k x y = 0) :
    wick k (xs ++ ys) = wick k xs * wick k ys := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, wick_cons, wick_cons, mul_comm, ← contract_scale]
      exact contract_tail _ _ _ _ _ h.1 fun zs hz he =>
        (ih zs.length (by omega) zs (fun z ht => h.2 z (hz.subset ht)) rfl).trans (mul_comm _ _)

private theorem parity_length (l : List β) (f : β → List α) (a : β → ℕ)
    (h : ∀ i, (f i).length % 2 = a i % 2) :
    (l.flatMap f).length % 2 = (l.map a).sum % 2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.ModEq.add (h x) ih

/-- Number of transpositions when interleaving two rows of blocks. -/
def interlace (a b : β → ℕ) : List β → ℕ
  | [] => 0
  | j :: js => (js.map a).sum * b j + interlace a b js

theorem wick_interlace (sk : ∀ x y, k y x = -k x y) (f g : β → List α) (a b : β → ℕ)
    (hf : ∀ i, (f i).length % 2 = a i % 2) (hg : ∀ i, (g i).length % 2 = b i % 2)
    (l : List β) (p q : List α) :
    wick k (p ++ l.flatMap f ++ l.flatMap g ++ q) = (-1 : R) ^ interlace a b l *
      wick k (p ++ l.flatMap (fun i => f i ++ g i) ++ q) := by
  induction l generalizing p with
  | nil => simp [interlace]
  | cons j js ih =>
    have e := wick_swap_blocks sk (p ++ f j) (js.flatMap f) (g j) (js.flatMap g ++ q)
    have t := ih (p ++ f j ++ g j)
    have hs : (-1 : R) ^ ((js.flatMap f).length * (g j).length) = (-1) ^ ((js.map a).sum * b j) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two ((js.map a).sum * b j)]
      congr 1
      exact Nat.ModEq.mul (parity_length js f a hf) (hg j)
    rw [hs] at e
    simp only [List.flatMap_cons, List.append_assoc, interlace, pow_add, mul_assoc] at e t ⊢
    rw [e, t]

/-- Transpositions in changing from site order to species order. -/
def shuffle (a : β → γ → ℕ) (cols : List γ) : List β → ℕ
  | [] => 0
  | i :: is => shuffle a cols is + interlace (a i) (fun j => (is.map (a · j)).sum) cols

theorem wick_shuffle (sk : ∀ x y, k y x = -k x y) (f : β → γ → List α) (a : β → γ → ℕ)
    (h : ∀ i j, (f i j).length % 2 = a i j % 2)
    (rows : List β) (cols : List γ) (p q : List α) :
    wick k (p ++ rows.flatMap (fun i => cols.flatMap (f i)) ++ q) =
      (-1 : R) ^ shuffle a cols rows *
        wick k (p ++ cols.flatMap (fun j => rows.flatMap (f · j)) ++ q) := by
  induction rows generalizing p with
  | nil =>
    have e : cols.flatMap (fun _ => ([] : List α)) = [] := by
      induction cols with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simp [shuffle, e]
  | cons i is ih =>
    have e := ih (p ++ cols.flatMap (f i))
    have t := wick_interlace sk (f i) (fun j => is.flatMap (f · j))
      (a i) (fun j => (is.map (a · j)).sum) (h i)
      (fun j => parity_length is _ _ (fun s => h s j)) cols p q
    simp only [List.flatMap_cons, List.append_assoc, shuffle, pow_add, mul_assoc] at e t ⊢
    rw [e, t]

@[simp] theorem interlace_zero (b : β → ℕ) (l : List β) : interlace (fun _ => 0) b l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [interlace, ih]

@[simp] theorem shuffle_zero (rows : List β) (cols : List γ) : shuffle (fun _ _ => 0) cols rows = 0 := by
  induction rows with
  | nil => rfl
  | cons x xs ih => simp [shuffle, ih]

end Unification.OmegaNetworks.Sphere.Plant
end

section
/-! # Signs within and between blocks of species -/

namespace Unification.OmegaNetworks.Sphere.Plant

variable {A B D : Type*}

private theorem interlace_append (a b : A → ℕ) (x y : List A) :
    interlace a b (x ++ y) = interlace a b x + interlace a b y +
      (y.map a).sum * (x.map b).sum := by
  induction x with
  | nil => simp [interlace]
  | cons i x ih => simp [interlace, ih]; ring

private theorem interlace_map (a b : A → ℕ) (f : B → A) (x : List B) :
    interlace a b (x.map f) = interlace (a ∘ f) (b ∘ f) x := by
  induction x with
  | nil => rfl
  | cons i x ih => simp [interlace, ih]

private theorem interlace_blocks (d k : ℕ) (a b : Fin (d * k) → ℕ) :
    interlace a b (List.finRange (d * k)) =
      interlace (fun i => ∑ j, a (finProdFinEquiv (i, j))) (fun i => ∑ j, b (finProdFinEquiv (i, j)))
        (List.finRange d) +
      ∑ i, interlace (fun j => a (finProdFinEquiv (i, j))) (fun j => b (finProdFinEquiv (i, j)))
        (List.finRange k) := by
  let f (i : Fin d) (j : Fin k) := finProdFinEquiv (i, j)
  let v (i : Fin d) := (List.finRange k).map (f i)
  have hv : List.finRange (d * k) = (List.finRange d).flatMap v := by
    have h := List.ofFn_mul (id : Fin (d * k) → Fin (d * k))
    simp only [List.ofFn_eq_map, List.map_id, id_eq] at h
    rw [h]
    congr 2
    funext i
    apply List.map_congr_left
    intro j _
    apply Fin.ext
    simp [f, mul_comm, add_comm]
  have hs (u : Fin (d * k) → ℕ) (i : Fin d) : ((v i).map u).sum = ∑ j, u (f i j) := by
    simp only [v, List.map_map, Function.comp_def]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have ht (l : List (Fin d)) : ((l.flatMap v).map a).sum = (l.map (fun i => ∑ j, a (f i j))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih, hs]
  have he (l : List (Fin d)) :
      interlace a b (l.flatMap v) =
        interlace (fun i => ∑ j, a (f i j)) (fun i => ∑ j, b (f i j)) l +
          (l.map (fun i => interlace (a ∘ f i) (b ∘ f i) (List.finRange k))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, interlace_append, ih, ht, hs]
      simp only [interlace, List.map_cons, List.sum_cons, v, interlace_map]
      omega
  rw [hv, he]
  simp only [← List.ofFn_eq_map, List.sum_ofFn, Function.comp_def, f]

/-- Once the intra-block signs are known, the remaining sign only
uses the total occupancy of each block at each mark. -/
theorem shuffle_blocks (d b : ℕ) (ε : A → Fin (d * b) → ℕ) (rows : List A) :
    shuffle ε (List.finRange (d * b)) rows =
      shuffle (fun i c => ∑ j : Fin b, ε i (finProdFinEquiv (c, j))) (List.finRange d) rows +
      ∑ c : Fin d, shuffle (fun i j => ε i (finProdFinEquiv (c, j))) (List.finRange b) rows := by
  have commute (f : A → Fin b → ℕ) (l : List A) :
      (∑ j, (l.map (f · j)).sum) = (l.map (fun i => ∑ j, f i j)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  induction rows with
  | nil => simp [shuffle]
  | cons i rows ih =>
    simp only [shuffle, ih, interlace_blocks d b, Finset.sum_add_distrib]
    have h (c : Fin d) := commute (fun i j => ε i (finProdFinEquiv (c, j))) rows
    simp only [h]
    omega

end Unification.OmegaNetworks.Sphere.Plant
end

section
/-!
# One auxiliary probe per coded mode

The covectors are prescribed only on the mode prefixes used in the
fixed-energy codes. The remaining modes have higher normalized weight.
-/

namespace Unification.OmegaNetworks.Sphere.Plant

open Finset

theorem probe_basis {F : Type*} [Field F] {m n : ℕ} (z : Fin m ↪ F) (y : Fin n ↪ F)
    (hz : ∀ i j, y j ≠ z i) (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n) (v : Mode m → F) :
    ∃ c : Fin n → F, ∀ i : Mode m, i.2 < 4 * b i.1 →
      (∑ j, c j * (y j - z i.1)⁻¹ ^ (i.2 + 1)) = v i := by
  classical
  let T := Σ i, Fin (4 * b i)
  let h : T ↪ F × ℕ := ⟨fun x => (z x.1, x.2.val), by
    rintro ⟨i, k⟩ ⟨j, l⟩ e
    have : i = j := z.injective (congrArg Prod.fst e)
    subst j
    rw [show k = l from Fin.ext (congrArg Prod.snd e)]⟩
  let q (x : F) := ∑ i, if z i = x then 4 * b i else 0
  have hq (i) : q (z i) = 4 * b i := by simp [q, z.injective.eq_iff]
  have hd : ∑ x ∈ univ.image z, q x ≤ Fintype.card (Fin n) := by
    simpa only [sum_image z.injective.injOn, hq, Fintype.card_fin] using hn
  let p (j : Fin n) (x : T) := (y j - z x.1)⁻¹ ^ (x.2.val + 1)
  have he : Submodule.span F (Set.range p) = ⊤ :=
    cauchy_span_degrees h y (univ.image z) q
      (fun i => mem_image_of_mem _ (mem_univ i.1))
      (fun i => by change i.2.val < q (z i.1); rw [hq]; exact i.2.isLt)
      (fun j i => hz i.1 j) hd
  have hm : (fun x : T => v (x.1, x.2.val)) ∈ Submodule.span F (Set.range p) := by simp [he]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
  refine ⟨c, fun i hi => ?_⟩
  simpa [p, Finset.sum_apply] using congrFun hc ⟨i.1, ⟨i.2, hi⟩⟩

end Unification.OmegaNetworks.Sphere.Plant
end

section
/-! # Ordered wedges and their single-species components -/

namespace Unification.OmegaNetworks.Sphere.Plant

variable {r : ℕ}

def place (i : Fin r) (x : Mode 1) : Mode r := (i, x.2)

private theorem lt_one {x y : Mode 1} : toLex x < toLex y ↔ x.2 < y.2 := by
  rw [Prod.Lex.toLex_lt_toLex, Subsingleton.elim x.1 y.1]
  simp

def pack (u : Fin r → Wedge 1) : Wedge r := by
  refine ⟨(List.finRange r).flatMap (fun i => (u i).val.map (place i)), ?_⟩
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    refine (u i).property.imp ?_
    intro x y h
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, lt_one.mp h⟩)
  · refine (List.sortedLT_finRange r).pairwise.imp ?_
    intro i j h x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)

def slice (u : Wedge r) (i : Fin r) : Wedge 1 := by
  refine ⟨(u.val.filter (fun x => x.1 = i)).map (fun x => (0, x.2)), ?_⟩
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (u.property.filter _)
  intro x y hx hy h
  apply lt_one.mpr
  simp only [List.mem_filter, decide_eq_true_eq] at hx hy
  simpa [Prod.Lex.toLex_lt_toLex, hx.2, hy.2] using h

theorem wedge_perm {u v : Wedge r} (h : u.val.Perm v.val) : u = v :=
  Subtype.ext (h.eq_of_pairwise (fun _ _ _ _ h ht => (h.asymm ht).elim) u.property v.property)

theorem mem_pack (u : Fin r → Wedge 1) (i : Fin r) (m : ℕ) :
    (i, m) ∈ (pack u).val ↔ (0, m) ∈ (u i).val := by
  simp only [pack, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨j, ⟨k, n⟩, h, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact Subsingleton.elim k 0 ▸ h
  · exact fun h => ⟨i, (0, m), h, rfl⟩

theorem mem_slice (u : Wedge r) (i : Fin r) (m : ℕ) :
    (0, m) ∈ (slice u i).val ↔ (i, m) ∈ u.val := by
  simp [slice]

@[simp] theorem pack_slice (u : Wedge r) : pack (slice u) = u := by
  apply wedge_perm
  apply (List.perm_ext_iff_of_nodup (pack _).nodup u.nodup).mpr
  rintro ⟨i, m⟩
  rw [mem_pack, mem_slice]

@[simp] theorem slice_pack (u : Fin r → Wedge 1) (i : Fin r) : slice (pack u) i = u i := by
  apply wedge_perm
  apply (List.perm_ext_iff_of_nodup (slice _ _).nodup (u i).nodup).mpr
  rintro ⟨j, m⟩
  rw [Subsingleton.elim j 0, mem_slice, mem_pack]

theorem sum_pack {M : Type*} [AddCommMonoid M] (f : Mode r → M) (u : Fin r → Wedge 1) :
    ((pack u).val.map f).sum = ∑ i, ((u i).val.map (fun x => f (place i x))).sum := by
  have h (l : List (Fin r)) :
      ((l.flatMap (fun i => (u i).val.map (place i))).map f).sum =
        (l.map (fun i => ((u i).val.map (fun x => f (place i x))).sum)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [List.map_map, Function.comp_def, ih]
  simp only [pack, h, ← List.ofFn_eq_map, List.sum_ofFn]

theorem energy_pack (u : Fin r → Wedge 1) : energy (pack u).val = ∑ i, energy (u i).val := by
  unfold energy
  rw [sum_pack]
  rfl

theorem length_pack (u : Fin r → Wedge 1) : (pack u).val.length = ∑ i, (u i).val.length := by
  simp [pack, List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]

end Unification.OmegaNetworks.Sphere.Plant
end

section
/-! # Factorization of the sphere form into independent species -/

namespace Unification.OmegaNetworks.Sphere.Plant

variable {F A : Type*} [Field F] {r : ℕ}

def put (j : Fin r) (x : Site F 1) : Site F r := (x.1, place j x.2)

private theorem kernel_put (j : Fin r) (x y : Site F 1) :
    fieldKernel (put j x) (put j y) = fieldKernel x y := by
  simp [fieldKernel, coeff, put, place, Subsingleton.elim x.2.1 y.2.1]

private theorem columns (xs : Fin r → List (Site F 1)) :
    wick fieldKernel ((List.finRange r).flatMap (fun j => (xs j).map (put j))) =
      ∏ j, wick fieldKernel (xs j) := by
  have aux (l : List (Fin r)) (h : l.Nodup) :
      wick fieldKernel (l.flatMap (fun j => (xs j).map (put j))) =
        (l.map (fun j => wick fieldKernel (xs j))).prod := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons, wick_append, ih (List.nodup_cons.mp h).2, wick_map]
      · simp only [kernel_put, List.map_cons, List.prod_cons]
      · intro x hx y hy
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨i, hi, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hy
        have hn : j ≠ i := fun e => (List.nodup_cons.mp h).1 (e ▸ hi)
        simp [put, place, fieldKernel, coeff, hn]
  simpa only [← List.ofFn_eq_map, List.prod_ofFn] using aux _ (List.nodup_finRange r)

def bundle (z : A → F) (X : A → Wedge r) (l : List A) : List (Site F r) :=
  l.flatMap (fun i => (X i).val.map (z i, ·))

private theorem bundle_shuffle (z : A → F) (X : A → Fin r → Wedge 1) (e : A → Fin r → ℕ)
    (h : ∀ i j, (X i j).val.length % 2 = e i j % 2) (l : List A) (p q : List (Site F r)) :
    wick fieldKernel (p ++ bundle z (fun i => pack (X i)) l ++ q) =
      (-1 : F) ^ shuffle e (List.finRange r) l *
        wick fieldKernel (p ++ (List.finRange r).flatMap
          (fun j => (bundle z (X · j) l).map (put j)) ++ q) := by
  let f i j := (X i j).val.map (fun x => (z i, place j x))
  have hm (i j) : (f i j).length % 2 = e i j % 2 := by simpa [f] using h i j
  simpa [bundle, pack, f, put, List.map_flatMap, List.map_map, Function.comp_def] using
    wick_shuffle fieldKernel_skew f e hm l (List.finRange r) p q

/-- The sign only uses the parities of the individual wedges. -/
theorem wick_species (z : A → F) (X : A → Fin r → Wedge 1) (e : A → Fin r → ℕ)
    (h : ∀ i j, (X i j).val.length % 2 = e i j % 2) (l : List A) :
    wick fieldKernel (l.flatMap (fun i => (pack (X i)).val.map (z i, ·))) =
      (-1 : F) ^ shuffle e (List.finRange r) l *
        ∏ j, wick fieldKernel (l.flatMap (fun i => (X i j).val.map (z i, ·))) := by
  have he := bundle_shuffle z X e h l [] []
  simp only [List.nil_append, List.append_nil, columns] at he
  exact he

/-- When the first group has even length in every species, its
shuffle sign and the second group's shuffle sign are independent. -/
theorem wick_two_groups {B : Type*} (z : A → F) (y : B → F)
    (X : A → Fin r → Wedge 1) (Y : B → Fin r → Wedge 1) (l : List A) (m : List B)
    (a : A → Fin r → ℕ) (b : B → Fin r → ℕ)
    (ha : ∀ i j, (X i j).val.length % 2 = a i j % 2)
    (hb : ∀ i j, (Y i j).val.length % 2 = b i j % 2)
    (he : ∀ j, (bundle z (X · j) l).length % 2 = 0) :
    wick fieldKernel (bundle z (fun i => pack (X i)) l ++ bundle y (fun i => pack (Y i)) m) =
      (-1 : F) ^ shuffle a (List.finRange r) l * (-1) ^ shuffle b (List.finRange r) m *
        ∏ j, wick fieldKernel (bundle z (X · j) l ++ bundle y (Y · j) m) := by
  let f j := (bundle z (X · j) l).map (put j)
  let g j := (bundle y (Y · j) m).map (put j)
  have h₁ := bundle_shuffle z X a ha l [] (bundle y (fun i => pack (Y i)) m)
  have h₂ := bundle_shuffle y Y b hb m ((List.finRange r).flatMap f) []
  have h₃ := wick_interlace fieldKernel_skew f g (fun _ => 0) (fun j => (g j).length)
    (fun j => by simp [f, he]) (fun _ => rfl) (List.finRange r) [] []
  simp only [List.nil_append, List.append_nil, interlace_zero, pow_zero, one_mul] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, mul_assoc]
  simp only [f, g, ← List.map_append, columns]

end Unification.OmegaNetworks.Sphere.Plant
end

/-!
# Planting one species with linearly many auxiliary marks

Site `i` carries `b i` coded bits, using the first `4 * b i` modes.
After rescaling weights at each site, all tested modes cost at most
eight and every untested mode costs strictly more. Thus interpolation
of just the tested modes suffices under a total weighted budget.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Plant

open Finset
open scoped Classical
variable {F : Type*} [Field F] {m n d : ℕ}

instance : Fintype (Probe n d) := by
  refine Fintype.ofInjective (fun x : Probe n d => (x.val.val.map Prod.fst).toFinset) ?_
  intro x y h
  apply Subtype.ext
  apply wedge_perm
  apply (List.perm_ext_iff_of_nodup x.val.nodup y.val.nodup).mpr
  have he (x : Probe n d) (i : Fin n) (j : ℕ) :
      (i, j) ∈ x.val.val ↔ i ∈ (x.val.val.map Prod.fst).toFinset ∧ j = 0 := by
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · exact fun h => ⟨⟨_, h, rfl⟩, x.property.1 _ h⟩
    · rintro ⟨⟨⟨k, j⟩, h, rfl⟩, rfl⟩
      exact (show j = 0 from x.property.1 _ h) ▸ h
  rintro ⟨i, j⟩
  dsimp only at h
  rw [he, he, h]

abbrev Bits (b : Fin m → ℕ) := ∀ i, Fin (b i) → Bool

def coded (b : Fin m → ℕ) (x : Bits b) : Wedge m :=
  pack (fun i => (bitCode (b i) (x i)).val)

def unitCost (n : ℕ) : ℝ := if n = 0 then 9 else (n : ℝ)⁻¹

def price (b : Fin m → ℕ) (x : Mode m) : ℝ := (2 * x.2 + 1) * unitCost (b x.1)

def cost (b : Fin m → ℕ) (x : Wedge m) : ℝ := (x.val.map (price b)).sum

def budget (b : Fin m → ℕ) : ℝ := ∑ i, (8 * b i ^ 2 : ℕ) * unitCost (b i)

private theorem price_pos (b : Fin m → ℕ) (x : Mode m) : 0 < price b x := by
  unfold price unitCost
  split_ifs <;> positivity

private theorem small (b : Fin m → ℕ) (x : Mode m) : price b x ≤ 8 ↔ x.2 < 4 * b x.1 := by
  unfold price unitCost
  split_ifs with h
  · have := Nat.cast_nonneg (α := ℝ) x.2
    simp only [h, mul_zero, Nat.not_lt_zero, iff_false]
    linarith
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : 2 * x.2 + 1 ≤ 8 * b x.1 ↔ x.2 < 4 * b x.1 := by omega
    exact_mod_cast this

theorem cost_pack (b : Fin m → ℕ) (x : Fin m → Wedge 1) :
    cost b (pack x) = ∑ i, energy (x i).val * unitCost (b i) := by
  unfold cost
  rw [sum_pack]
  refine sum_congr rfl fun i _ => ?_
  induction (x i).val with
  | nil => simp [energy]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp [energy, place, price, add_mul]

theorem cost_coded (b : Fin m → ℕ) (x : Bits b) : cost b (coded b x) = budget b := by
  rw [coded, cost_pack]
  exact sum_congr rfl fun i _ => by rw [(bitCode _ (x i)).property]

def slots (z : Fin m → F) (i : Mode m) : F × ℕ := (z i.1, i.2)

variable (z : Fin m ↪ F) (y : Fin n ↪ F) (hz : ∀ i j, y j ≠ z i)
variable (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n)

include hz hn in
theorem selector (x : Bits b) :
    ∃ c : Probe n (∑ i, 2 * b i) → F, ∀ w : Wedge m, cost b w ≤ budget b →
      ∑ p, c p * probeEval (slots z) y p w.val = if coded b x = w then 1 else 0 := by
  let delta (i j : Mode m) : F := if i = j then -1 else 0
  choose t ht using fun i => probe_basis z y hz b hn (delta i)
  let row (i j : Mode m) := if price b i ≤ 8 then
    ∑ k, t i k * (y k - z j.1)⁻¹ ^ (j.2 + 1) else delta i j
  have tri (i j) (h : price b j ≤ price b i) : -row i j = if i = j then 1 else 0 := by
    have he : row i j = delta i j := by
      unfold row
      split_ifs with hi
      · exact ht i j ((small b j).mp (h.trans hi))
      · rfl
    rw [he]
    simp only [delta, neg_ite, neg_neg, neg_zero]
  let u := coded b x
  have len : u.val.length = ∑ i, 2 * b i := by simp [u, coded, length_pack, bitCode_length]
  have even : u.val.length % 2 = 0 := by rw [len, ← mul_sum]; omega
  have hc (i : Mode m) (hi : i ∈ u.val) : ∃ c : Fin n → F,
      ∀ j, ∑ k, c k * (y k - (slots z j).1)⁻¹ ^ ((slots z j).2 + 1) = row i j := by
    have hp : price b i ≤ 8 := by
      apply (small b i).mpr
      rcases i with ⟨l, j⟩
      exact bitCode_support (x l) (0, j) ((mem_pack _ l j).mp hi)
    exact ⟨t i, fun j => (ite_eq_left hp).symm⟩
  obtain ⟨c, he⟩ := weighted_probe (slots z) y (price b) (price_pos b) _ u.nodup len.le even row tri hc
  refine ⟨c, fun w hw => ?_⟩
  have h : cost b w ≤ cost b u := by rw [cost_coded]; exact hw
  have key := he w.val (fun h => congrArg Subtype.val (wedge_perm h)) h
  rw [sum_subset (subset_univ _) (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_mul])] at key
  simpa only [show u.val = w.val ↔ u = w from Subtype.ext_iff.symm] using key

/-- Extend a bit table by zero to all unrecognized words. -/
def decoded (L : Bits b → F) (w : Wedge m) : F :=
  ∑ x, if coded b x = w then L x else 0

theorem coded_injective : Function.Injective (coded b) := by
  intro x y h
  funext i
  apply (bitCode _).injective
  apply Subtype.ext
  simpa only [coded, slice_pack] using congrArg (fun z => slice z i) h

@[simp] theorem decoded_coded (L : Bits b → F) (x : Bits b) :
    decoded b L (coded b x) = L x := by
  simp [decoded, (coded_injective b).eq_iff]

theorem exists_code {L : Bits b → F} {w : Wedge m} (h : decoded b L w ≠ 0) :
    ∃ x, coded b x = w := by
  by_contra! hn
  simp [decoded, hn] at h

include hz hn in
theorem plant_one (L : Bits b → F) :
    ∃ c : Probe n (∑ i, 2 * b i) → F, ∀ w : Wedge m, cost b w ≤ budget b →
      ∑ p, c p * probeEval (slots z) y p w.val = decoded b L w := by
  choose t ht using selector z y hz b hn
  refine ⟨fun p => ∑ x, L x * t x p, fun w hw => ?_⟩
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, ht _ w hw, mul_ite, mul_one, mul_zero, decoded]

end Unification.OmegaNetworks.Sphere.Plant
end

/-! # Occupancy words for the auxiliary marks -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Plant

open Finset
open scoped Classical
variable {m n d r : ℕ} {F : Type*} [Field F]

def lowest : Bool → Wedge 1
  | false => ⟨[], by simp⟩
  | true => ⟨[(0, 0)], by simp⟩

@[simp] theorem energy_lowest (x : Bool) : energy (lowest x).val = x.toNat := by cases x <;> rfl
@[simp] theorem length_lowest (x : Bool) : (lowest x).val.length = x.toNat := by cases x <;> rfl

def occupancy (x : Fin r → Bool) : Wedge r := pack (fun j => lowest (x j))

theorem energy_occupancy (x : Fin r → Bool) : energy (occupancy x).val = ∑ j, (x j).toNat := by
  rw [occupancy, energy_pack]
  simp only [energy_lowest]

theorem length_occupancy (x : Fin r → Bool) : (occupancy x).val.length = ∑ j, (x j).toNat := by
  rw [occupancy, length_pack]
  simp only [length_lowest]

theorem occupancy_injective : Function.Injective (occupancy (r := r)) := by
  intro x y h
  funext j
  have he := congrArg (fun p => (slice p j).val.length) h
  simp only [occupancy, slice_pack, length_lowest] at he
  cases hx : x j <;> cases hy : y j <;> simp_all

def probeBit (p : Probe n d) (i : Fin n) := decide ((i, 0) ∈ p.val.val)

theorem occupancy_probe (p : Probe n d) : occupancy (probeBit p) = p.val := by
  apply wedge_perm
  apply (List.perm_ext_iff_of_nodup (occupancy _).nodup p.val.nodup).mpr
  rintro ⟨i, j⟩
  rw [occupancy, mem_pack]
  by_cases h : (i, 0) ∈ p.val.val
  · simp [probeBit, h, lowest]
    exact ⟨fun he => he ▸ h, fun he => p.property.1 _ he⟩
  · simp [probeBit, h, lowest]
    exact fun he => h ((show j = 0 from p.property.1 _ he) ▸ he)

omit [Field F] in
theorem bundle_pack (z : Fin m → F) (x : Fin m → Wedge 1) :
    bundle z x (List.finRange m) = (pack x).val.map (mark (slots z)) := by
  simp only [bundle, pack, List.map_flatMap, List.map_map, Function.comp_def, mark, slots, place]
  congr 1
  funext i
  refine List.map_congr_left fun j _ => ?_
  exact congrArg (z i, ·) (Prod.ext (Subsingleton.elim _ _) rfl)

/-- The contribution of one species of the auxiliary state. -/
def response (z : Fin m → F) (y : Fin n → F) (J : (Fin n → Bool) → F) (w : Wedge m) : F :=
  ∑ x, J x * wick fieldKernel
    ((occupancy x).val.map (mark (slots y)) ++ w.val.map (mark (slots z)))

theorem plant_bits (z : Fin m ↪ F) (y : Fin n ↪ F) (hz : ∀ i j, y j ≠ z i)
    (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n) (L : Bits b → F) :
    ∃ J : (Fin n → Bool) → F,
      (∀ x, J x ≠ 0 → (∑ j, (x j).toNat) ≤ (∑ i, 2 * b i) ∧ (∑ j, (x j).toNat) % 2 = 0) ∧
      ∀ w, cost b w ≤ budget b → response z y J w = decoded b L w := by
  obtain ⟨c, hc⟩ := plant_one z y hz b hn L
  let J x := ∑ p, if x = probeBit p then c p else 0
  refine ⟨J, ?_, fun w hw => ?_⟩
  · intro x hx
    obtain ⟨p, _, h⟩ := exists_ne_zero_of_sum_ne_zero hx
    have : x = probeBit p := by by_contra hn; simp [hn] at h
    rw [← length_occupancy, this, occupancy_probe]
    exact p.property.2
  unfold response J
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, occupancy_probe]
  exact hc w hw

end Unification.OmegaNetworks.Sphere.Plant
end

/-!
# Planting across independent species

Only the total energy at each original mark is fixed. This fixes the
total weight across species. If one species exceeds its budget, a
second is under budget and its selector vanishes. Thus exact levels
at every mark in every species follow without a separate check on
each seam.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Plant

open Finset
open scoped Classical
variable {F : Type*} [Field F] {r m n : ℕ}

def column (X : Fin m → Wedge r) (j : Fin r) := pack (fun i => slice (X i) j)

private theorem total_cost (b : Fin m → ℕ) (X : Fin m → Wedge r)
    (hX : ∀ i, energy (X i).val = r * (8 * b i ^ 2)) :
    ∑ j, cost b (column X j) = ∑ _ : Fin r, budget b := by
  simp only [column, cost_pack]
  rw [sum_comm]
  simp only [← sum_mul, ← Nat.cast_sum, ← energy_pack, pack_slice, hX, Nat.cast_mul, budget,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, mul_assoc]

private theorem budget_guard (b : Fin m → ℕ) (L : Bits b → F) (f : Wedge m → F)
    (hf : ∀ x, cost b x ≤ budget b → f x = decoded b L x)
    (X : Fin m → Wedge r) (hX : ∀ i, energy (X i).val = r * (8 * b i ^ 2)) :
    ∏ j, f (column X j) = ∏ j, decoded b L (column X j) := by
  by_cases he : ∀ j, cost b (column X j) ≤ budget b
  · exact prod_congr rfl fun j _ => hf _ (he j)
  push Not at he
  obtain ⟨j, hj⟩ := he
  obtain ⟨i, hi⟩ : ∃ i, cost b (column X i) < budget b := by
    by_contra! nh
    have h := sum_lt_sum (s := univ) (fun i _ => nh i) ⟨j, mem_univ j, hj⟩
    exact (total_cost b X hX).not_gt h
  have z : decoded b L (column X i) = 0 := by
    by_contra hn
    obtain ⟨v, hv⟩ := exists_code b hn
    rw [← hv, cost_coded] at hi
    exact hi.false
  rw [prod_eq_zero (mem_univ i) ((hf _ hi.le).trans z), prod_eq_zero (mem_univ i) z]

/-- Sign exponent of the auxiliary occupancy table. -/
def auxSign (x : Fin n → Fin r → Bool) :=
  shuffle (fun i j => (x i j).toNat) (List.finRange r) (List.finRange n)

private def originalSign (X : Fin m → Wedge r) :=
  shuffle (fun i j => (slice (X i) j).val.length % 2) (List.finRange r) (List.finRange m)

private theorem on_codes (b : Fin m → ℕ) (L : Bits b → F) (X : Fin m → Wedge r)
    (h : ∏ j, decoded b L (column X j) ≠ 0) : originalSign X = 0 := by
  have e (i j) : (slice (X i) j).val.length % 2 = 0 := by
    obtain ⟨v, hv⟩ := exists_code b (prod_ne_zero_iff.mp h j (mem_univ _))
    have ht := congrArg (fun x => slice x i) hv
    simp only [coded, column, slice_pack] at ht
    rw [← ht, bitCode_length]
    omega
  simp only [originalSign, e, shuffle_zero]

/-- A joint state on auxiliary sites. Each coefficient factors over
species, apart from the known shuffle sign. -/
def joint (J : (Fin n → Bool) → F) (x : Fin n → Fin r → Bool) : F :=
  (-1) ^ auxSign x * ∏ j, J (x · j)

private theorem joint_sphere (J : (Fin n → Bool) → F)
    (hJ : ∀ x, J x ≠ 0 → (∑ i, (x i).toNat) % 2 = 0)
    (z : Fin m → F) (y : Fin n → F) (X : Fin m → Wedge r) :
    (∑ x : Fin n → Fin r → Bool, joint J x * wick fieldKernel
      (bundle y (fun i => occupancy (x i)) (List.finRange n) ++ bundle z X (List.finRange m))) =
      (-1 : F) ^ originalSign X * ∏ j, response z y J (column X j) := by
  let k (j : Fin r) (v : Fin n → Bool) := wick fieldKernel
    ((occupancy v).val.map (mark (slots y)) ++ (column X j).val.map (mark (slots z)))
  have term (x : Fin n → Fin r → Bool) :
      joint J x * wick fieldKernel
        (bundle y (fun i => occupancy (x i)) (List.finRange n) ++ bundle z X (List.finRange m)) =
        (-1 : F) ^ originalSign X * ∏ j, J (x · j) * k j (x · j) := by
    rw [joint, prod_mul_distrib]
    by_cases h : ∏ j, J (x · j) = 0
    · simp [h]
    let U i j := lowest (x i j)
    let V i j := slice (X i) j
    have even (j) : (bundle y (U · j) (List.finRange n)).length % 2 = 0 := by
      rw [bundle_pack, List.length_map, length_pack]
      simp only [U, length_lowest]
      exact hJ (x · j) (prod_ne_zero_iff.mp h j (mem_univ _))
    have he := wick_two_groups y z U V (List.finRange n) (List.finRange m)
      (fun i j => (x i j).toNat) (fun i j => (slice (X i) j).val.length % 2)
      (fun i j => by simp [U]) (fun i j => by simp [V]) even
    simp only [V, pack_slice, bundle_pack] at he
    change wick fieldKernel
      (bundle y (fun i => occupancy (x i)) (List.finRange n) ++ bundle z X (List.finRange m)) =
      (-1 : F) ^ auxSign x * (-1) ^ originalSign X * ∏ j, k j (x · j) at he
    rw [he, mul_mul_mul_comm, ← mul_assoc ((-1 : F) ^ auxSign x) ((-1 : F) ^ auxSign x),
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp only [term, ← mul_sum]
  congr 1
  change _ = ∏ j, ∑ v, J v * k j v
  rw [Fintype.prod_sum]
  let E : (Fin n → Fin r → Bool) ≃ (Fin r → Fin n → Bool) := ⟨fun x j i => x i j,
    fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  exact E.sum_comp (fun x => ∏ j, J (x j) * k j (x j))

/-- Linear-size auxiliary positions and a product state enforce the
prescribed bit table on each species, given only total leg energies.
The same one-species state works for every replication count. -/
theorem plant_joint (z : Fin m ↪ F) (y : Fin n ↪ F) (hz : ∀ i j, y j ≠ z i)
    (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n) (L : Bits b → F) :
    ∃ J : (Fin n → Bool) → F,
      (∀ x, J x ≠ 0 → (∑ j, (x j).toNat) ≤ (∑ i, 2 * b i) ∧ (∑ j, (x j).toNat) % 2 = 0) ∧
      ∀ (r : ℕ) (X : Fin m → Wedge r), (∀ i, energy (X i).val = r * (8 * b i ^ 2)) →
      (∑ x : Fin n → Fin r → Bool, joint J x * wick fieldKernel
        (bundle y (fun i => occupancy (x i)) (List.finRange n) ++ bundle z X (List.finRange m))) =
        ∏ j, decoded b L (column X j) := by
  obtain ⟨J, hJ, he⟩ := plant_bits z y hz b hn L
  refine ⟨J, hJ, fun r X hX => ?_⟩
  rw [joint_sphere J (fun x hx => (hJ x hx).2), budget_guard b L _ he X hX]
  by_cases h : ∏ j, decoded b L (column X j) = 0
  · rw [h, mul_zero]
  · rw [on_codes b L X h, pow_zero, one_mul]

end Unification.OmegaNetworks.Sphere.Plant
end

/-! # Wiring coordinates on the original marks -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Plant

open Finset
open scoped Classical
variable {F : Type*} [Field F] {m n r : ℕ}

abbrev bitsAt (n r : ℕ) := Fin r → Fin n → Bool

/-- Encode one packet for every species at a fixed total energy. -/
def markCode (n r : ℕ) : bitsAt n r ↪ Level r (r * (8 * n ^ 2)) where
  toFun x := ⟨pack (fun j => (bitCode n (x j)).val), by
    rw [energy_pack]
    have h (j : Fin r) := (bitCode n (x j)).property
    simp [h]⟩
  inj' x y h := coded_injective (fun _ => n) (congrArg Subtype.val h)

private theorem eq_pack (u : Fin r → Wedge 1) (w : Wedge r) :
    pack u = w ↔ ∀ i, u i = slice w i := by
  constructor
  · rintro rfl i
    exact (slice_pack u i).symm
  · intro h
    rw [funext h, pack_slice]

private theorem code_iff (b : Fin m → ℕ) (X : ∀ i, Level r (r * (8 * b i ^ 2)))
    (σ : ∀ i, bitsAt (b i) r) :
    (∀ i, markCode (b i) r (σ i) = X i) ↔
      ∀ j, coded b (fun i => σ i j) = column (fun i => (X i).val) j := by
  have e (i) : markCode (b i) r (σ i) = X i ↔
      ∀ j, (bitCode (b i) (σ i j)).val = slice (X i).val j := by
    rw [Subtype.ext_iff]
    exact eq_pack _ _
  simp only [e, coded, eq_pack, column, slice_pack]
  exact forall_comm

/-- Sum over all coded, independently addressable packets. Any assignment
that disagrees with any original mark contributes zero. -/
theorem joint_decoded (z : Fin m ↪ F) (y : Fin n ↪ F) (hz : ∀ i j, y j ≠ z i)
    (b : Fin m → ℕ) (hn : (∑ i, 4 * b i) ≤ n) (L : Bits b → F) :
    ∃ J : (Fin n → Bool) → F,
      (∀ x, J x ≠ 0 → (∑ j, (x j).toNat) ≤ (∑ i, 2 * b i) ∧ (∑ j, (x j).toNat) % 2 = 0) ∧
      ∀ (r : ℕ) (X : ∀ i, Level r (r * (8 * b i ^ 2))),
      (∑ x : Fin n → Fin r → Bool, joint J x * wick fieldKernel
        (bundle y (fun i => occupancy (x i)) (List.finRange n) ++
          bundle z (fun i => (X i).val) (List.finRange m))) =
        ∑ σ : (i : Fin m) → bitsAt (b i) r,
          if ∀ i, markCode (b i) r (σ i) = X i then ∏ j, L (fun i => σ i j) else 0 := by
  obtain ⟨J, hJ, h⟩ := plant_joint z y hz b hn L
  refine ⟨J, hJ, fun r X => ?_⟩
  rw [h _ _ (fun i => (X i).property)]
  unfold decoded
  rw [Fintype.prod_sum]
  let E : (∀ i, bitsAt (b i) r) ≃ (Fin r → Bits b) :=
    ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  rw [← E.sum_comp]
  refine sum_congr rfl fun σ _ => ?_
  simp only [code_iff b X σ]
  change (∏ j, if coded b (fun i => σ i j) = column (fun i => (X i).val) j
    then L (fun i => σ i j) else 0) = _
  split_ifs with hσ
  · exact prod_congr rfl fun j _ => ite_eq_left (hσ j)
  · push Not at hσ
    obtain ⟨j, hj⟩ := hσ
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

end Unification.OmegaNetworks.Sphere.Plant
end

section
/-!
# From one-site distance tests to saturation

A near-maximal level below energy `n` absorbs the logarithmic probe
error. Reusing the optimizing energies at scale `n+1` then gives a lower
bound on the increment of the unnormalized objective.
-/

namespace Unification.OmegaNetworks.Routing
open Sphere Real Filter Finset
open scoped Topology

private theorem probe_bound (U C η : ℝ) (hU : 0 ≤ U) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ w δ : ℝ, 0 ≤ w → w ≤ U → 0 ≤ δ →
      (∀ g ≤ n, δ * log (Fintype.card (Level 1 g)) ≤ w * entropy * sqrt g + C * log n) →
      δ ≤ w + η := by
  have hc := entropy_pos
  let b := entropy * η / 2
  have hb : 0 < b := by unfold b; positivity
  let a := b / (U + η)
  have ha : 0 < a := div_pos hb (by positivity)
  have hprod : a * (U + η) = b := div_mul_cancel₀ _ (by positivity)
  have ha' : a < entropy := by
    apply (div_lt_iff₀ (show 0 < U + η by positivity)).mpr
    unfold b
    nlinarith
  have hlev := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (entropy_attained ha)
  have herr := ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 2)).const_mul_left C).bound hb
  filter_upwards [hlev, tendsto_natCast_atTop_atTop.eventually herr, eventually_gt_atTop 0]
    with n hn hl hn₀
  intro w δ hw hw' hd h
  obtain ⟨g, hg, ht⟩ := hn
  simp only [Function.comp_apply, sq_sqrt (Nat.cast_nonneg n), Nat.cast_le] at hg ht
  have he : C * log n ≤ b * sqrt n := by
    apply le_trans (le_abs_self _)
    simpa only [norm_eq_abs, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] using hl
  have hk : δ * (entropy - a) ≤ w * entropy + b := by
    apply (mul_le_mul_iff_left₀ (show 0 < sqrt (n : ℝ) by positivity)).mp
    calc
      _ ≤ δ * log (Fintype.card (Level 1 g)) := by rw [mul_assoc]; gcongr
      _ ≤ w * entropy * sqrt g + C * log n := h g hg
      _ ≤ w * entropy * sqrt n + b * sqrt n := by gcongr
      _ = _ := (add_mul _ _ _).symm
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr ha')).mp
  have := mul_le_mul_of_nonneg_left hw' ha.le
  unfold b at hprod hk
  linarith

variable {I : Type*} [Fintype I]

/-- The threshold depends only on a bound on the variance, the width cap
and the probe error, independently of the underlying spectral point. -/
theorem uniform_gap (D₀ U C : ℝ) (hU : 0 ≤ U) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : ℝ) (w : ℕ → I → ℝ) (B : ℕ → ℝ), D ≤ D₀ →
      (∀ m ≥ N, 0 ≤ B m) → (∀ m ≥ N, ∀ i, 0 ≤ w m i ∧ w m i ≤ U) →
      (∀ m ≥ N, ∃ δ : I → ℝ, (∀ i, 0 ≤ δ i) ∧ D ≤ ∑ i, δ i ^ 2 ∧
        ∀ i g, g ≤ m → δ i * log (Fintype.card (Level 1 g)) ≤
          w m i * entropy * sqrt g + C * log m) →
      (∀ m ≥ N, (∑ i, w m i ^ 2) * ((m : ℝ) / (m + 1)) ≤ 2 * (B (m + 1) - B m)) →
      D < 2 * (B n / n) + ε := by
  let L := (Fintype.card I : ℝ) * (2 * U + 1)
  have hL : 0 ≤ L := by unfold L; positivity
  let η := min 1 ((ε / 4) / (L + 1))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη' : η ≤ 1 := min_le_left _ _
  have hLη : L * η < ε / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < L + 1)).mp (show η ≤ _ from min_le_right _ _)
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (D₀ / (ε / 4))).and (probe_bound U C η hU hη)))
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (D₀ * M / (ε / 2))] with n hn hn₀ hlarge
  intro D w B hD₀ hB hw ht hstep
  have step (m : ℕ) (hm : M ≤ m) : D - ε / 2 ≤ 2 * (B (m + 1) - B m) := by
    obtain ⟨hN, hm', hb⟩ := hM m hm
    obtain ⟨δ, hδ, hD, hprobe⟩ := ht m hN
    have hi (i : I) : δ i ^ 2 ≤ w m i ^ 2 + (2 * U + 1) * η := by
      have hh := hb _ _ (hw m hN i).1 (hw m hN i).2 (hδ i) (hprobe i)
      have := pow_le_pow_left₀ (hδ i) hh 2
      nlinarith only [this, mul_le_mul_of_nonneg_right (hw m hN i).2 hη.le,
        mul_le_mul_of_nonneg_right hη' hη.le]
    have hh := hD.trans (sum_le_sum (fun i _ => hi i))
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at hh
    have hb' : D - ε / 4 ≤ ∑ i, w m i ^ 2 := by unfold L at hLη; linarith
    refine le_trans ?_ (hstep m hN)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity : 0 < ε / 4)] at hm'
    linarith only [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg m), hε, hm', hD₀]
  have accum (k : ℕ) (hk : M ≤ k) : (D - ε / 2) * (k : ℝ) - D₀ * M ≤ 2 * B k := by
    induction k, hk using Nat.le_induction with
    | base =>
      have := mul_le_mul_of_nonneg_right (show D - ε / 2 ≤ D₀ by linarith) (Nat.cast_nonneg M)
      linarith only [this, hB M (hM M le_rfl).1]
    | succ k hk ih => push_cast; linarith only [ih, step k hk]
  rw [div_lt_iff₀ (half_pos hε)] at hlarge
  rw [← mul_div_assoc, ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)]
  linarith only [hlarge, accum n hn]

theorem optimizer_limits {D U C : ℝ} (hU : 0 ≤ U) (r : I → ℝ)
    (w : ℕ → I → ℝ) (B : ℕ → ℝ)
    (hpos : ∀ᶠ n in atTop, 0 ≤ B n)
    (hw : ∀ᶠ n in atTop, ∀ i, 0 ≤ w n i ∧ w n i ≤ U)
    (ht : ∀ᶠ n : ℕ in atTop, ∃ δ : I → ℝ, (∀ i, 0 ≤ δ i) ∧ D ≤ ∑ i, δ i ^ 2 ∧
      ∀ i g, g ≤ n → δ i * log (Fintype.card (Level 1 g)) ≤
        w n i * entropy * sqrt g + C * log n)
    (hu : ∀ᶠ n : ℕ in atTop, 2 * (B n / n) + ∑ i, (w n i - r i) ^ 2 ≤ D)
    (hl : ∀ᶠ n : ℕ in atTop, (∑ i, w n i ^ 2) * ((n : ℝ) / (n + 1)) ≤ 2 * (B (n + 1) - B n)) :
    (∀ i, Tendsto (fun n => w n i) atTop (𝓝 (r i))) ∧
      Tendsto (fun n => B n / n) atTop (𝓝 (D / 2)) := by
  have hB : Tendsto (fun n => B n / n) atTop (𝓝 (D / 2)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hpos.and (hw.and (ht.and hl)))
      filter_upwards [uniform_gap (I := I) D U C hU N (D - 2 * a) (by linarith)] with n hn
      have := hn D w B le_rfl (fun m hm => (hN m hm).1) (fun m hm => (hN m hm).2.1)
        (fun m hm => (hN m hm).2.2.1) (fun m hm => (hN m hm).2.2.2)
      linarith
    · intro a ha
      filter_upwards [hu] with n hn
      have : 0 ≤ ∑ i, (w n i - r i) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
      linarith
  refine ⟨fun i => ?_, hB⟩
  have h₀ : Tendsto (fun n => D - 2 * (B n / n)) atTop (𝓝 0) := by
    convert (hB.const_mul 2).const_sub D using 1
    congr 1; ring
  have hsq : Tendsto (fun n => (w n i - r i) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h₀
    filter_upwards [hu] with n hn
    have := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (w n j - r j)) (mem_univ i)
    linarith
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_eq_abs, sqrt_sq_eq_abs, sqrt_zero] using hsq.sqrt

end Unification.OmegaNetworks.Routing
end

/-!
# The cost of a separated coefficient array and a linear combination

Use natural logarithms for leg dimensions. Wire prices on binary legs
are distances, so the corresponding array prices are multiplied by
the natural logarithm of two.
-/

noncomputable section

namespace Unification.OmegaNetworks.Routing

open Spectral
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
variable {Y : Type*} [MetricSpace Y] {x : A → Y} {P : Tensor F A → ℝ}

def ExtendsAt (P : Tensor F A → ℝ) (x : A → Y) : Prop :=
  ∀ D : ℝ, 0 < D → (∀ a b, dist (x a) (x b) ≤ D) → Realized x P D

theorem ExtendsAt.prices (h : ExtendsAt P x) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (z : U → Y) :
    ∃ d : ℝ, 0 ≤ d ∧ ∃ f : Tensor F (A ⊕ U) →+* ℝ, Monotone f ∧
      (∀ T, P T * Real.log 2 = d * Real.log (f (Tensor.pad U T))) ∧
      ∀ i j, d * Tensor.dist f i j = dist (Sum.elim x z i) (Sum.elim x z j) := by
  let r (i : (A ⊕ U) × (A ⊕ U)) := dist (Sum.elim x z i.1) (Sum.elim x z i.2)
  obtain ⟨B, hB⟩ := (Set.finite_range r).bddAbove
  let D := max B 1
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb (i j : A ⊕ U) : dist (Sum.elim x z i) (Sum.elim x z j) ≤ D :=
    (hB ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  have hh := h D hd (fun i j => hb (.inl i) (.inl j))
  obtain ⟨_, ⟨d, h₀, f, hf, rfl⟩, he, he'⟩ := hh.2 U z
    (fun i j => (hb i j).trans (by linarith))
  refine ⟨d, h₀.1, f, hf, ?_, he'⟩
  intro T
  rw [← he, Tensor.values, mul_assoc, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']

variable (X : A → Type) [∀ i, Fintype (X i)]

def tablePrice (P : Tensor F A → ℝ) (T : (∀ i, X i) → F) : ℝ :=
  P (Tensor.ofRaw (Raw.ofTable X T)) * Real.log 2

/-- Send the two groups from distinct sites with an intermediate leg
whose dimension is the number of separated summands. -/
theorem ExtendsAt.cut (h : ExtendsAt P x) (T : (∀ i, X i) → F) (B : Finset A)
    {J : Type} [Fintype J] (L R : J → (∀ i, X i) → F)
    (hs : ∀ v, T v = ∑ j, L j v * R j v)
    (hl : ∀ j v w, (∀ i ∈ B, v i = w i) → L j v = L j w)
    (hr : ∀ j v w, (∀ i ∉ B, v i = w i) → R j v = R j w) (m o : Y) :
    tablePrice X P T ≤ dist o m * Real.log (Fintype.card J) +
      ∑ i, dist (if i ∈ B then m else o) (x i) * Real.log (Fintype.card (X i)) := by
  let z (b : Bool) := if b then m else o
  obtain ⟨d, hd, f, hf, he, hw⟩ := h.prices z
  let U := Raw.ofTable X T
  unfold tablePrice
  rw [he]
  by_cases hU : Tensor.ofRaw U = 0
  · rw [show Tensor.ofRaw (Raw.ofTable X T) = 0 from hU, (Tensor.padding Bool).zero,
      map_zero, Real.log_zero, mul_zero]
    positivity
  have hJ : 0 < Fintype.card J := by
    by_contra! hj
    have : IsEmpty J := Fintype.card_eq_zero_iff.mp (by omega)
    apply hU
    refine (Tensor.ofRaw_eq_zero _).mpr ?_
    change ∀ v : (∀ i, X i), (Raw.ofTable X T).coeff v = 0
    simp [hs]
  let a : A ⊕ Bool := .inr true
  let b : A ⊕ Bool := .inr false
  let p (i : A) := if i ∈ B then a else b
  have hm : Tensor.place p (Tensor.ofRaw U) ≤ Tensor.wire F a b (Fintype.card J) :=
    Tensor.separated_le X T (· ∈ B) L R hs hl hr a b
  have hcut := Real.log_le_log (Tensor.price_place_pos f hf p hU) (hf hm)
  rw [Tensor.price_wire f hf _ _ hJ, Real.log_rpow (Nat.cast_pos.mpr hJ)] at hcut
  have hc := mul_le_mul_of_nonneg_left hcut hd
  rw [← mul_assoc, hw, show Sum.elim x z a = m from rfl, show Sum.elim x z b = o from rfl,
    dist_comm m o] at hc
  have ht := (abs_sub_le_iff.mp (Tensor.price_transport f hf U hU p Sum.inl)).2
  rw [Tensor.place_inl] at ht
  have hh := mul_le_mul_of_nonneg_left ht hd
  simp only [mul_sub, Finset.mul_sum, ← mul_assoc, hw, Sum.elim_inl] at hh
  have hp (i : A) : Sum.elim x z (p i) = if i ∈ B then m else o := by
    by_cases hi : i ∈ B <;> simp [p, hi, z, a, b]
  simp only [hp] at hh
  change _ ≤ ∑ i, dist (if i ∈ B then m else o) (x i) * Real.log (Fintype.card (X i)) at hh
  change d * Real.log (f (Tensor.pad Bool (Tensor.ofRaw U))) ≤ _
  linarith only [hc, hh]

/-- In a finite span one summand has cost within the logarithm of the
number of summands, times a fixed scale, of the total cost. -/
theorem ExtendsAt.span (h : ExtendsAt P x) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (X : A → Type) [∀ i, Fintype (X i)]
      (T : (∀ i, X i) → F) (s : Finset ((∀ i, X i) → F)),
      0 < tablePrice X P T → T ∈ Submodule.span F (s : Set _) →
      ∃ v ∈ s, tablePrice X P T ≤ tablePrice X P v + d * Real.log s.card := by
  obtain ⟨d, hd, f, hf, he, _⟩ := h.prices x
  refine ⟨d, hd, fun X _ T s hp ht => ?_⟩
  let V (v : (∀ i, X i) → F) := Tensor.ofRaw (Raw.ofTable X v)
  let val (v : (∀ i, X i) → F) := f (Tensor.pad A (V v))
  have hprice (v) : tablePrice X P v = d * Real.log (val v) := he _
  have hpos : 0 < val T := by
    have hn : 0 ≤ val T := by simpa using hf (Tensor.zero_le (Tensor.pad A (V T)))
    refine lt_of_le_of_ne hn (fun hz => ?_)
    simp [hprice, ← hz] at hp
  obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp ht
  have hrel : V T ≤ ∑ v ∈ s, V v := by
    rw [← Finset.sum_coe_sort]
    apply Tensor.span_le X T Subtype.val (fun v => c v.val)
    intro z
    have hh := congrFun hc z
    rw [Finset.sum_coe_sort s (fun v => c v * v z)]
    simpa [Finset.sum_apply] using hh.symm
  have subadd (u : Finset ((∀ i, X i) → F)) :
      f (Tensor.pad A (∑ v ∈ u, V v)) ≤ ∑ v ∈ u, val v := by
    induction u using Finset.induction with
    | empty => simp [(Tensor.padding A).zero]
    | @insert v u hv ih =>
      rw [Finset.sum_insert hv, Finset.sum_insert hv]
      have ha := hf ((Tensor.padding A).add_le (V v) (∑ w ∈ u, V w))
      rw [map_add] at ha
      exact ha.trans (add_le_add_right ih _)
  have hsum : val T ≤ ∑ v ∈ s, val v :=
    (hf (((Tensor.padding A).le_iff _ _).mpr hrel)).trans (subadd s)
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => by
    rw [he, Finset.sum_empty] at hsum
    exact hpos.not_ge hsum
  obtain ⟨v, hv, hm⟩ := Finset.exists_max_image s val hne
  have hh : val T ≤ s.card * val v := calc
    _ ≤ ∑ u ∈ s, val u := hsum
    _ ≤ ∑ _u ∈ s, val v := Finset.sum_le_sum hm
    _ = _ := by simp
  have hsc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hv' : 0 < val v := (mul_pos_iff_of_pos_left hsc).mp (hpos.trans_le hh)
  have hl := Real.log_le_log hpos hh
  rw [Real.log_mul hsc.ne' hv'.ne'] at hl
  refine ⟨v, hv, ?_⟩
  rw [hprice, hprice, ← mul_add, add_comm]
  exact mul_le_mul_of_nonneg_left hl hd

end Unification.OmegaNetworks.Routing
end

/-! The unit-mass sphere price profile in doubled energy units. -/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Sphere Spectral Filter
open scoped Topology

def width (e : ℕ) := Sphere.entropy * Real.sqrt e

theorem width_nonneg (e : ℕ) : 0 ≤ width e :=
  mul_nonneg entropy_pos.le (Real.sqrt_nonneg _)

theorem width_sq (e : ℕ) : width e ^ 2 = entropy ^ 2 * e := by
  rw [width, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

def sphereForm (z : A → F) (e : A → ℕ) (x : States 1 e) : F :=
  wick (fun i j => fieldKernel (z i.1, i.2) (z j.1, j.2)) (inputs x)

def sphereTensor (z : A → F) (e : A → ℕ) : Tensor F A :=
  Tensor.ofRaw (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e))

def spherePrice (P : Tensor F A → ℝ) (z : A → F) (e : A → ℕ) : ℝ :=
  tablePrice (fun i => Level 1 (e i)) P (sphereForm z e)

/-- Unit-mass saturation at the specified point placement and sphere
positions, with a price compatible with all auxiliary placements. -/
def Saturation (F : Type) [Field F] (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (x : A → Y) (o : Y), Bary x o →
    ∀ z : A → F, Function.Injective z →
    ∃ P : Tensor F A → ℝ, ExtendsAt P x ∧ ∃ e : ℕ → A → ℕ,
      (∀ i, Tendsto (fun n => width (e n i) / (n : ℝ)) atTop (𝓝 (dist o (x i)))) ∧
      Tendsto (fun n => spherePrice P z (e n) / (n : ℝ)) atTop (𝓝 (∑ i, dist o (x i) ^ 2))

variable {Y : Type*} [MetricSpace Y] {x : A → Y} {P : Tensor F A → ℝ}

theorem ExtendsAt.spherePrice_nonneg (h : ExtendsAt P x) (z : A → F) (e : A → ℕ) :
    0 ≤ spherePrice P z e := by
  obtain ⟨d, hd, f, hf, he, _⟩ := h.prices x
  unfold spherePrice tablePrice
  rw [he]
  apply mul_nonneg hd
  generalize Tensor.pad (K := F) (S := A) A _ = T
  by_cases hT : T = 0
  · simp [hT]
  exact Real.log_nonneg (Tensor.value_one_le hf hT)

theorem ExtendsAt.spherePrice_le (h : ExtendsAt P x) (z : A → F) (e : A → ℕ) (o : Y) :
    spherePrice P z e ≤ ∑ i, dist o (x i) * width (e i) := by
  have hc := h.cut (fun i => Level 1 (e i)) (sphereForm z e) ∅
    (fun (_ : Unit) _ => 1) (fun _ v => sphereForm z e v)
    (by simp) (by simp) (fun _ v w he => congrArg _ (funext (fun i => he i (by simp)))) o o
  simp only [dist_self, zero_mul, zero_add, ite_self] at hc
  exact hc.trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (entropy_bound _) dist_nonneg))

theorem ExtendsAt.spherePrice_zero (h : ExtendsAt P x) {z : A → F} {e : A → ℕ}
    (he : sphereForm z e = 0) : spherePrice P z e = 0 := by
  have ht : Tensor.ofRaw (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e)) = 0 := by
    refine (Tensor.ofRaw_eq_zero _).mpr ?_
    change ∀ v : States 1 e, (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e)).coeff v = 0
    simp [he]
  obtain ⟨d, hd, f, hf, hp, _⟩ := h.prices x
  rw [spherePrice, tablePrice, ht, hp, (Tensor.padding A).zero, map_zero, Real.log_zero, mul_zero]

omit [DecidableEq A] [Nonempty A] in
theorem sphereForm_vacuum (z : A → F) : sphereForm z (fun _ => 0) ≠ 0 := by
  let w : States 1 (fun _ : A => 0) := fun _ => ⟨⟨[], by simp⟩, rfl⟩
  intro h
  have he := congrFun h w
  have hw : marksAt w = fun _ => [] := rfl
  have hf (l : List A) : l.flatMap (marksAt w) = [] := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.flatMap_cons, ih, hw]; rfl
  simp [sphereForm, inputs, hf] at he

end Unification.OmegaNetworks.Routing
end

/-! # Quadratic objective and one-site probes for a maximizing sphere -/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Sphere Spectral Filter

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

def objective (P : Tensor F A → ℝ) (z : A → F) (n : ℕ) (e : A → ℕ) : ℝ :=
  spherePrice P z e - (∑ i, width (e i) ^ 2) / (2 * n)

/-- The finite optimizer test uses only a single extra site and probes of
doubled energy at most `n`. -/
def Controlled (F : Type) [Field F] (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (x : A → Y) (o : Y), Bary x o →
    ∀ z : A → F, Function.Injective z →
    ∃ P : Tensor F A → ℝ, ExtendsAt P x ∧ ∀ R : ℝ, 0 < R → ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ e : A → ℕ, (∀ h, objective P z n h ≤ objective P z n e) →
        (∀ i, (e i : ℝ) ≤ R * (n : ℝ) ^ 2) → sphereForm z e ≠ 0 →
        ∃ δ : A → ℝ, (∀ i, 0 ≤ δ i) ∧ (∑ i, dist o (x i) ^ 2) ≤ ∑ i, δ i ^ 2 ∧
          ∀ i g, g ≤ n → δ i * Real.log (Fintype.card (Level 1 g)) ≤
            width (e i) * width g / n + C * Real.log n

end Unification.OmegaNetworks.Routing
end

/-! The product test for sphere forms with one shared moving insertion. -/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Spectral

def BoundedForms (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (f : Tensor F A →+* ℝ),
    Monotone f → ∀ z : A → F, Function.Injective z →
    ∀ (B : ℝ) (t : A ⊕ Unit → ℝ), (∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ())) →
    (∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t (.inl i) * (e i : ℝ))) →
    ∀ s : F, s ∉ Set.range z → ∀ (M : ℕ) (w : List (A ⊕ Unit → ℕ)),
    (∀ e ∈ w, ∀ i, e i ≤ M) → ∀ T, Tensor.pad Unit T ≤
      (w.map (sphereTensor (Sum.elim z (fun _ => s)))).prod →
    f T ≤ (w.map (fun e => ((M : ℝ) + 2) ^ (Fintype.card A + 8) *
      Real.exp (B + ∑ i, t i * (e i : ℝ)))).prod

end Unification.OmegaNetworks.Routing
end

/-! One-site extension conditions for the sphere price argument. -/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral

def VarianceTest (F : Type) [Field F] (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (x : A → Y) (o : Y),
    Bary x o → ∃ d : ℝ, 0 ≤ d ∧ ∃ f : Tensor F A →+* ℝ, Monotone f ∧
      ExtendsAt (Tensor.values d f) x ∧
      ∀ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g →
        (∀ T, g (Tensor.pad Unit T) = f T) →
        (∑ i, dist o (x i) ^ 2) ≤ ∑ i, (d * Tensor.dist g (.inl i) (.inr ())) ^ 2

def BoundedExtension (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (f : Tensor F A →+* ℝ),
    Monotone f → ∀ z : A → F, Function.Injective z →
    ∀ (B t : ℝ), 0 ≤ t →
    (∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t * (e i : ℝ))) →
    ∀ M : ℕ, ∃ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g ∧
      (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ (s : F), s ∉ Set.range z → ∀ e : A ⊕ Unit → ℕ, (∀ i, e i ≤ M) →
        g (sphereTensor (Sum.elim z (fun _ => s)) e) ≤
          ((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t * (e i : ℝ))

def WireProbe (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (z : A → F), Function.Injective z →
    ∀ (e : A → ℕ) (i : A) (q : ℕ),
      let H := ⌊Sphere.width q (e i)⌋₊
      ∃ T : Finset F, (∀ s ∈ T, s ∉ Set.range z) ∧
        T.card ≤ 1 + Fintype.card A * ((∑ j, e j) + H + q) ∧
        Tensor.pad Unit (sphereTensor z e) * Tensor.wire F (.inl i) (.inr ())
          (Fintype.card (Sphere.Level 1 q)) ≤
          ∑ h ∈ Finset.range (H + 1), ∑ s ∈ T,
            sphereTensor (Sum.elim z (fun _ => s)) (Sum.elim (Function.update e i h) (fun _ => q))

end Unification.OmegaNetworks.Routing
end

/-!
# Coordinates for a moving sphere insertion

Site permutations contribute signs that are common to all basis
indices at the specified energies and all positions of the moving site.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Insertion

open Finset Sphere Sphere.Motion
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A]

def marks (z : A → F) : Finset F := univ.image z
def mark (z : A → F) (i : A) : ↥(marks z) := ⟨z i, mem_image_of_mem _ (mem_univ i)⟩

abbrev energy (e : A → ℕ) (g : ℕ) : A ⊕ Unit → ℕ := Sum.elim e (fun _ => g)

def add {e : A → ℕ} (x : States 1 e) {g : ℕ} (w : Level 1 g) : States 1 (energy e g)
  | .inl i => x i
  | .inr _ => w

def changeAt {e : A → ℕ} (i : A) (x : States 1 e) {h : ℕ} (w : Level 1 h) :
    States 1 (Function.update e i h) := fun j =>
  ⟨Function.update (fun l => (x l).val) i w.val j, by
    by_cases hj : j = i
    · subst j
      simpa using w.2
    · simpa [hj] using (x j).2⟩

omit [Fintype A] in
@[simp] theorem changeAt_val {e : A → ℕ} (i : A) (x : States 1 e) {h : ℕ} (w : Level 1 h) (j : A) :
    (changeAt i x w j).val = if j = i then w.val else (x j).val := by
  simp [changeAt, Function.update_apply]

def rest (z : A → F) (i : A) {e : A → ℕ} (x : States 1 e) : List (↥(marks z) × Mode 1) :=
  (univ.erase i).toList.flatMap (fun j => (x j).val.val.map (mark z j, ·))

omit [Field F] in
theorem rest_avoids (z : A → F) (hz : Function.Injective z) (i : A) {e : A → ℕ} (x : States 1 e) :
    ∀ y ∈ rest z i x, y.1 ≠ mark z i := by
  intro y hy eq
  obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
  exact (mem_erase.mp (mem_toList.mp hj)).1 (hz (congrArg Subtype.val eq))

omit [Field F] in
theorem weight_rest (z : A → F) (i : A) {e : A → ℕ} (x : States 1 e) :
    weight (rest z i x) = ∑ j ∈ univ.erase i, e j := by
  have h := weight_list x (univ.erase i).toList
  rw [← List.sum_toFinset e (nodup_toList _), toList_toFinset] at h
  rw [← h]
  simp [weight, rest, List.map_flatMap, marksAt, Function.comp_def]

omit [Field F] in
@[simp] theorem rest_changeAt (z : A → F) (i : A) {e : A → ℕ}
    (x : States 1 e) {h : ℕ} (w : Level 1 h) : rest z i (changeAt i x w) = rest z i x := by
  apply List.flatMap_congr
  intro j hj
  rw [changeAt_val, ite_eq_right (mem_erase.mp (mem_toList.mp hj)).1]

omit [DecidableEq A] in
private theorem order (e : A → ℕ) (l : List A) (hl : univ.toList.Perm l) :
    ∃ c : F, c ≠ 0 ∧ ∀ (z : A → F) (x : States 1 e),
      sphereForm z e x = c * wick fieldKernel
        (l.flatMap fun j => (x j).val.val.map (z j, ·)) := by
  obtain ⟨n, hn⟩ := wick_perm_sites (R := F) (r := 1) e hl
  refine ⟨(-1) ^ n, by simp, fun z x => ?_⟩
  let u (i : A × Mode 1) := (z i.1, i.2)
  have h := hn (fun i j => fieldKernel (u i) (u j))
    (fun i j => fieldKernel_skew _ _) x []
  simp only [List.nil_append] at h
  change sphereForm z e x = _ at h
  rw [h, ← wick_map fieldKernel u]
  simp [u, List.map_flatMap, marksAt, Function.comp_def]

theorem order_base (z : A → F) (i : A) (e : A → ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ x : States 1 e, sphereForm z e x = c *
      wick fieldKernel ((x i).val.val.map (z i, ·) ++ spectators (rest z i x)) := by
  have hp : univ.toList.Perm (i :: (univ.erase i).toList) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [nodup_toList])).mpr
    simp [eq_or_ne]
  obtain ⟨c, hc, h⟩ := order (F := F) e _ hp
  refine ⟨c, hc, fun x => ?_⟩
  rw [h]
  simp [spectators, rest, mark, List.map_flatMap, Function.comp_def]

private theorem added_perm (i : A) :
    (univ : Finset (A ⊕ Unit)).toList.Perm (.inl i :: .inr () :: (univ.erase i).toList.map Sum.inl) := by
  let l : List (A ⊕ Unit) := .inl i :: .inr () :: (univ.erase i).toList.map Sum.inl
  have hp : univ.toList.Perm l := by
    have hn : l.Nodup := by
      simp [l, nodup_toList, List.nodup_map_iff Sum.inl_injective]
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) hn).mpr
    rintro (j | ⟨⟩) <;> simp [l, eq_or_ne]
  exact hp

theorem order_added (z : A → F) (i : A) (e : A → ℕ) (g : ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ (s : F) (x : States 1 e) (w : Level 1 g),
      sphereForm (Sum.elim z (fun _ => s)) (energy e g) (add x w) = c *
        wick fieldKernel ((triple (mark z i) (x i).val.val w.val.val (rest z i x)).map (atPoint s)) := by
  let l : List (A ⊕ Unit) := .inl i :: .inr () :: (univ.erase i).toList.map Sum.inl
  have hp : univ.toList.Perm l := added_perm i
  obtain ⟨c, hc, h⟩ := order (F := F) (energy e g) _ hp
  refine ⟨c, hc, fun s x w => ?_⟩
  rw [h]
  simp [triple, rest, mark, List.map_flatMap, Function.comp_def, l, List.flatMap_map, add, atPoint]

/-- A common numerator in any of the pole orderings. -/
theorem order_polynomial (z : A → F) (e : A ⊕ Unit → ℕ) :
    ∃ P : States 1 e → Polynomial F, ∀ i : A, ∃ t : F, t ≠ 0 ∧
      ∀ x : States 1 e, P x = Polynomial.C t * numerator (marks z)
        (triple (mark z i) (x (.inl i)).val.val (x (.inr ())).val.val
          (rest z i (fun j => x (.inl j)))) := by
  let u (x : (A ⊕ Unit) × Mode 1) : Option ↥(marks z) × Mode 1 :=
    (Sum.elim (fun i => some (mark z i)) (fun _ => none) x.1, x.2)
  let k := polynomialKernel (r := 1) (trajectories (marks z)) (Polynomial.X : Polynomial F) 1
  refine ⟨fun x => wick (fun i j => k (u i) (u j)) (inputs x), fun i => ?_⟩
  let l : List (A ⊕ Unit) := .inl i :: .inr () :: (univ.erase i).toList.map Sum.inl
  have hp : univ.toList.Perm l := added_perm i
  obtain ⟨n, hn⟩ := wick_perm_sites (R := Polynomial F) (r := 1) e hp
  refine ⟨(-1) ^ n, by simp, fun x => ?_⟩
  have h := hn (fun i j => k (u i) (u j)) (fun i j => polynomial_skew _ (u i) (u j)) x []
  simp only [List.nil_append] at h
  change wick (fun i j => k (u i) (u j)) (univ.toList.flatMap (marksAt x)) = _
  rw [h, ← wick_map k u, map_pow, map_neg, map_one]
  simp [numerator, correlatorPoly, k, triple, rest, marksAt, u, List.map_flatMap,
    Function.comp_def, l, List.flatMap_map]

end Unification.OmegaNetworks.Routing.Insertion
end

/-!
# Recovering the entries of a wire at one site

All coefficients of the interpolation and the matrix units are
independent of basis indices held at other sites.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Insertion

open Finset Sphere Sphere.Motion
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A]

private theorem units {q e : ℕ} (a : Level 1 q) (b : Level 1 e) :
    ∃ v : Wedge 1 → F, ∀ (x : Level 1 q) (y : Level 1 e),
      (∑ h ∈ range (⌊Sphere.width q e⌋₊ + 1), ∑ t : Level 1 h,
        v t.val * fusion F t.val.val x.val.val y.val.val) =
          if a = x ∧ b = y then 1 else 0 := by
  obtain ⟨v, hv, he⟩ := fusion_width F a.val b.val
  have hs (t : Wedge 1) (ht : t ∈ v.support) :
      Sphere.energy t.val ∈ range (⌊Sphere.width q e⌋₊ + 1) := by
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
    simpa only [a.2, b.2] using hv t ht
  refine ⟨v, fun x y => ?_⟩
  have hh := he x.val y.val (x.2.trans a.2.symm) (y.2.trans b.2.symm)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, ← Subtype.ext_iff] at hh
  rw [← hh, ← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun h _ => ?_
  symm
  refine sum_bij_ne_zero (fun t ht _ => ⟨t, (mem_filter.mp ht).2⟩)
    (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ he => congrArg Subtype.val he)
    ?_ (fun _ _ _ => rfl)
  intro t _ ht
  have hv' : t.val ∈ v.support := Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul ht)
  exact ⟨t.val, mem_filter.mpr ⟨hv', t.2⟩, ht, rfl⟩

variable (z : A → F) (i : A) (e : A → ℕ) (q : ℕ)

private theorem coefficient (hz : Function.Injective z) (T : Finset F) (hd : Disjoint T (marks z))
    (h : ℕ) (hT : (marks z).card * ((h + q + ∑ j ∈ univ.erase i, e j) / 2) < T.card) :
    ∃ f : T → F, ∀ (x : States 1 e) (a : Level 1 h) (w : Level 1 q),
      (∑ b : Level 1 (e i), fusion F a.val.val w.val.val b.val.val *
        stationary (mark z i) b.val (rest z i x)) =
      ∑ s : T, f s * sphereForm (Sum.elim z (fun _ => s.val))
        (energy (Function.update e i h) q) (add (changeAt i x a) w) := by
  obtain ⟨f, hf⟩ := recover_level (r := 1) (mark z i) T hd h q (e i) _ hT
  obtain ⟨c, hc, hc'⟩ := order_added z i (Function.update e i h) q
  refine ⟨fun s => f s / c, fun x a w => ?_⟩
  rw [hf a w.val _ w.2 (rest_avoids z hz i x) (weight_rest _ _ _)]
  refine sum_congr rfl fun s _ => ?_
  rw [hc', changeAt_val, ite_eq_left rfl, rest_changeAt, ← mul_assoc, div_mul_cancel₀ _ hc]
  rfl

private theorem eval_units (q e : ℕ) (w : Level 1 q) (b : Level 1 e)
    (f : Level 1 e → F) (v : Wedge 1 → F)
    (hv : ∀ (t : Level 1 q) (y : Level 1 e),
      (∑ h ∈ range (⌊Sphere.width q e⌋₊ + 1), ∑ a : Level 1 h,
        v a.val * fusion F a.val.val t.val.val y.val.val) =
          if w = t ∧ b = y then 1 else 0) (t : Level 1 q) :
    (∑ h ∈ range (⌊Sphere.width q e⌋₊ + 1), ∑ a : Level 1 h, v a.val *
      ∑ y, fusion F a.val.val t.val.val y.val.val * f y) =
        if w = t then f b else 0 := by
  have hh (h : ℕ) :
      (∑ a : Level 1 h, v a.val * ∑ y, fusion F a.val.val t.val.val y.val.val * f y) =
      ∑ y, (∑ a : Level 1 h, v a.val * fusion F a.val.val t.val.val y.val.val) * f y := by
    simp only [mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  simp_rw [hh]
  rw [sum_comm]
  simp_rw [← sum_mul, hv]
  by_cases he : w = t <;> simp [he]

theorem recover_wire (hz : Function.Injective z) (T : Finset F) (hd : Disjoint T (marks z))
    (hT : Fintype.card A * ((∑ j, e j) + ⌊Sphere.width q (e i)⌋₊ + q) < T.card) :
    ∃ k : ∀ h : ℕ, T → Level 1 h → Level 1 (e i) → Level 1 q → F,
      ∀ (x : States 1 e) (w t : Level 1 q),
        (if w = t then sphereForm z e x else 0) =
        ∑ h ∈ range (⌊Sphere.width q (e i)⌋₊ + 1), ∑ s : T, ∑ a : Level 1 h,
          k h s a (x i) w * sphereForm (Sum.elim z (fun _ => s.val))
            (energy (Function.update e i h) q) (add (changeAt i x a) t) := by
  let H := ⌊Sphere.width q (e i)⌋₊
  have he (h : ℕ) (hh : h ∈ range (H + 1)) :
      (marks z).card * ((h + q+∑ j ∈ univ.erase i, e j) / 2) < T.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul card_image_le ?_) hT
    have := mem_range.mp hh
    have := sum_erase_add univ e (mem_univ i)
    omega
  choose! f hf using fun h hh => coefficient z i e q hz T hd h (he h hh)
  choose v hv using fun (w : Level 1 q) (b : Level 1 (e i)) => units (F := F) w b
  obtain ⟨c, _, hc⟩ := order_base z i e
  refine ⟨fun h s a b w => c * v w b a.val * f h s, fun x w t => ?_⟩
  let g (y : Level 1 (e i)) := stationary (mark z i) y.val (rest z i x)
  rw [show sphereForm z e x = c * g (x i) from hc x, show (if w = t then c * g (x i) else 0) = c * (if w = t then g (x i) else 0) by simp]
  rw [← eval_units _ _ w (x i) g (v w (x i)) (hv w (x i)) t, mul_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  dsimp only [g]
  rw [hf h hh x a t, mul_sum, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

end Unification.OmegaNetworks.Routing.Insertion
end

/-! Recovery of one full wire by a sum of local tensor restrictions. -/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Spectral Sphere Finset
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A]

/-- A sum whose evaluation varies only at site `i` is one local map. -/
private theorem mix_at {J : Type} [Fintype J] (U V : Raw F A) (i : A)
    (k : J → V.leg i → F) (f : J → ∀ a, V.leg a → U.leg a)
    (h : ∀ u v a, a ≠ i → f u a = f v a) (scale : ∀ a, V.leg a → F) :
    ∃ M : Raw.Local U V, ∀ x, U.applyLocal M x =
      (∏ a, scale a (x a)) * ∑ j, k j (x i) * U.coeff (fun a => f j a (x a)) := by
  let base : Raw.Local U V := if hJ : Nonempty J then
    fun a x z => if z = f hJ.some a x then 1 else 0 else fun _ _ _ => 0
  let N := Function.update base i (fun x z => ∑ j, if z = f j i x then k j x else 0)
  refine ⟨fun a x z => scale a x * N a x z, fun x => ?_⟩
  have hv (t : U.term) :
      ∑ z, N i (x i) z * U.factor t i z = ∑ j, k j (x i) * U.factor t i (f j i (x i)) := by
    simp only [N, Function.update_self, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have hu (t : U.term) (j : J) (a : A) (ha : a ∈ univ.erase i) :
      ∑ z, N a (x a) z * U.factor t a z = U.factor t a (f j a (x a)) := by
    have hai := (mem_erase.mp ha).1
    have hJ : Nonempty J := ⟨j⟩
    simp [N, hai, base, hJ, h hJ.some j a hai, ite_mul]
  have step (t : U.term) :
      (∏ a, ∑ z, N a (x a) z * U.factor t a z) =
      ∑ j, k j (x i) * ∏ a, U.factor t a (f j a (x a)) := by
    rw [← mul_prod_erase _ _ (mem_univ i), hv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_congr rfl (hu t j), mul_assoc, mul_prod_erase _ (fun a => U.factor t a (f j a (x a))) (mem_univ i)]
  simp only [Raw.applyLocal, mul_assoc, ← mul_sum, prod_mul_distrib, step]
  rw [sum_comm]
  simp only [Raw.coeff, ← mul_sum]

private theorem wire_coeff (i : A) (n : ℕ) [NeZero n] (x : A ⊕ Unit → Fin n) :
    (Raw.wire F (.inl i) (.inr ()) n).coeff x =
      (∏ a, if a ∈ ({.inl i, .inr ()} : Finset (A ⊕ Unit)) ∨ x a = 0 then (1 : F) else 0) *
        (if x (.inl i) = x (.inr ()) then 1 else 0) := by
  let U : Finset (A ⊕ Unit) := {.inl i, .inr ()}
  change (∑ j : Fin n, ∏ a, if x a = Raw.port U a j then (1 : F) else 0) = _
  rw [Fintype.sum_eq_single (x (.inr ()))]
  · have eqn (a : A ⊕ Unit) :
        (if x a = Raw.port U a (x (.inr ())) then (1 : F) else 0) =
          (if a ∈ U ∨ x a = 0 then 1 else 0) *
          (if a = .inl i then if x (.inl i) = x (.inr ()) then 1 else 0 else 1) := by
      rcases a with j | ⟨⟩
      · by_cases h : j = i <;> simp [Raw.port, U, h]
      · simp [Raw.port, U]
    simp only [eqn, prod_mul_distrib]
    simp [U]
  · intro j hj
    exact prod_eq_zero (mem_univ (.inr ())) (by simp [Raw.port, U, Ne.symm hj])

open Insertion

variable [Nonempty A]

private def selectWord {e : A → ℕ} (i j : A) {h : ℕ} (v : Level 1 h) (w : Level 1 (e j)) :
    Level 1 (Function.update e i h j) :=
  ⟨if j = i then v.val else w.val, by
    by_cases hj : j = i
    · simpa [hj] using v.2
    · simpa [hj] using w.2⟩

private theorem probe (z : A → F) (hz : Function.Injective z) (e : A → ℕ) (i : A) (q : ℕ)
    (T : Finset F) (hd : Disjoint T (Insertion.marks z))
    (hT : Fintype.card A * ((∑ j, e j) + ⌊Sphere.width q (e i)⌋₊ + q) < T.card) :
    Tensor.pad Unit (sphereTensor z e) * Tensor.wire F (.inl i) (.inr ())
        (Fintype.card (Level 1 q)) ≤
      ∑ h ∈ range (⌊Sphere.width q (e i)⌋₊+1), ∑ s ∈ T,
        sphereTensor (Sum.elim z (fun _ => s)) (Insertion.energy (Function.update e i h) q) := by
  obtain ⟨k, hk⟩ := recover_wire z i e q hz T hd hT
  let n := Fintype.card (Level 1 q)
  let V₀ := Raw.ofTable (fun j => Level 1 (e j)) (sphereForm z e)
  let V := V₀.pad Unit * Raw.wire F (.inl i) (.inr ()) n
  let J := ℕ × ↥T
  let E (h : ℕ) := Insertion.energy (Function.update e i h) q
  let U (j : J) := Raw.ofTable (fun l => Level 1 (E j.1 l))
    (sphereForm (Sum.elim z (fun _ => j.2.val)) (E j.1))
  let D := range (⌊Sphere.width q (e i)⌋₊+1)
  suffices h : Tensor.ofRaw V ≤ ∑ j ∈ D ×ˢ univ, Tensor.ofRaw (U j) by
    rw [sum_product] at h
    simp only [U, E] at h
    refine h.trans_eq (sum_congr rfl fun j _ => ?_)
    exact sum_coe_sort T (fun s => sphereTensor (Sum.elim z (fun _ => s)) (E j))
  apply (Raw.restriction_sum_iff U V _).mpr
  by_cases h : n = 0
  · refine ⟨fun _ _ _ _ => 0, fun x => ?_⟩
    have hx := ((x (.inr ())).2 : Fin n).isLt
    omega
  have : NeZero n := ⟨h⟩
  let w : Fin n ≃ Level 1 q := (Fintype.equivFin _).symm
  let α (l : A ⊕ Unit) (v : V.leg l) :=
    let t : Fin n := v.2
    if l ∈ ({.inl i, .inr ()} : Finset (A ⊕ Unit)) ∨ t = 0 then (1 : F) else 0
  let f (j : J) (t : Level 1 j.1) : ∀ l, V.leg l → (U j).leg l
    | .inl a, v => selectWord i a t v.1
    | .inr _, v => w v.2
  have hf (j : J) (a b : Level 1 j.1) (l : A ⊕ Unit) (hl : l ≠ .inl i) :
      f j a l = f j b l := by
    cases l with
    | inr _ => rfl
    | inl l =>
      have hn : l ≠ i := fun h => hl (congrArg Sum.inl h)
      funext v
      apply Subtype.ext
      simp [f, selectWord, hn]
  let c (j : J) (t : Level 1 j.1) (v : V.leg (.inl i)) := k j.1 j.2 t v.1 (w v.2)
  choose M hM using fun j => mix_at (U j) V (.inl i) (c j) (f j) (hf j) α
  refine ⟨M, fun x => ?_⟩
  let v : States 1 e := fun j => (x (.inl j)).1
  let b : A ⊕ Unit → Fin n := fun j => (x j).2
  have hV : V.coeff x = (∏ l, α l (x l)) *
      (if w (b (.inl i)) = w (b (.inr ())) then sphereForm z e v else 0) := by
    rw [show V.coeff x = _ from Raw.coeff_mul _ _ x, Raw.pad_coeff]
    change V₀.coeff v * (Raw.wire F (.inl i) (.inr ()) n).coeff b = _
    rw [show V₀.coeff v = _ from Raw.coeff_ofTable _ _ _, wire_coeff]
    change sphereForm z e v * ((∏ l, α l (x l)) * _) = _
    simp only [w.injective.eq_iff, mul_ite, mul_one, mul_zero]
    rw [mul_comm (sphereForm z e v)]
  have hU (j : J) (t : Level 1 j.1) :
      (U j).coeff (fun l => f j t l (x l)) =
        sphereForm (Sum.elim z (fun _ => j.2.val)) (E j.1)
          (Insertion.add (changeAt i v t) (w (b (.inr ())))) := by
    have hl : (fun l => f j t l (x l)) = Insertion.add (changeAt i v t) (w (b (.inr ()))) := by
      funext l
      cases l with
      | inr u => cases u; rfl
      | inl a =>
        change selectWord i a t (v a) = changeAt i v t a
        exact Subtype.ext (changeAt_val i v t a).symm
    rw [hl]
    exact Raw.coeff_ofTable _ _ _
  simp only [hM, hU, ← mul_sum]
  rw [hV, hk, sum_product]

theorem wireProbe (F : Type) [Field F] [Infinite F] : WireProbe F := by
  intro A _ _ _ z hz e i q H
  let N := Fintype.card A * ((∑ j, e j) + H + q)
  obtain ⟨T, ht, hcard⟩ := (Set.finite_range z).infinite_compl.exists_subset_card_eq (1 + N)
  have hd : Disjoint T (Insertion.marks z) := by
    refine disjoint_left.mpr fun s hs he => ht hs ?_
    simpa [Insertion.marks] using he
  exact ⟨T, fun _ h => ht h, hcard.le, probe z hz e i q T hd (show N < T.card by omega)⟩

end Unification.OmegaNetworks.Routing
end

/-! # Synchronizing one polynomial parameter at a single new site -/

noncomputable section
namespace Unification.OmegaNetworks.Prices
open Spectral

variable {F S : Type} [Field F] [Fintype S] [Nonempty S]

def evalFamily (X : S → Type) [∀ s, Fintype (X s)]
    (P : (∀ s, X s) → Polynomial F) (z : F) : Tensor F S :=
  Tensor.ofRaw (Raw.ofTable X (fun b => (P b).eval z))

/-- Every finite product is tested at a common parameter outside the given
finite exceptional set. A single ordinary extension must satisfy all the
bounds at once. -/
def SharedPrice (F : Type) [Field F] : Prop :=
  ∀ (S I : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (f : Tensor F S →+* ℝ), Monotone f →
    ∀ (B : Finset F) (X : I → S ⊕ Unit → Type) [∀ i s, Fintype (X i s)]
      (P : ∀ i, (∀ s, X i s) → Polynomial F) (p : I → ℝ),
      (∀ s ∉ B, ∀ w : List I, ∀ T, Tensor.pad Unit T ≤
        (w.map (fun i => evalFamily (X i) (P i) s)).prod → f T ≤ (w.map p).prod) →
      ∃ g : Tensor F (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        (∀ i s, s ∉ B → g (evalFamily (X i) (P i) s) ≤ p i)

/-- A bound for all synchronized assisted costs also bounds the cost with
independently chosen parameters. -/
def Synchronization (F : Type) [Field F] : Prop :=
  ∀ (S I : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (f : Tensor F S →+* ℝ), Monotone f →
    ∀ (B : Finset F) (X : I → S ⊕ Unit → Type) [∀ i s, Fintype (X i s)]
      (P : ∀ i, (∀ s, X i s) → Polynomial F)
      (w : List (I × {z // z ∉ B})) (r : ℝ),
      (∀ s ∉ B, Tensor.assisted f (w.map (fun i => evalFamily (X i.1) (P i.1) s)).prod ≤ r) →
      Tensor.assisted f (w.map (fun i => evalFamily (X i.1) (P i.1) i.2)).prod ≤ r

theorem Synchronization.sharedPrice (hs : Synchronization F) : SharedPrice F := by
  intro S I _ _ _ f hf B X _ P p h
  let ev i z := evalFamily (X i) (P i) z
  have ht (z : F) (hz : z ∉ B) : ∀ w : List I,
      Tensor.assisted f (w.map (fun i => ev i z)).prod ≤ (w.map p).prod :=
    (Tensor.assisted_extension_iff f hf _ p).mp ((Tensor.extension_iff f hf _ p).mpr (h z hz))
  let J := I × {z // z ∉ B}
  let E (i : J) := ev i.1 i.2
  obtain ⟨g, hg, he, ha⟩ := (Tensor.assisted_extension_iff f hf E (fun i => p i.1)).mpr
    (fun w => hs S I f hf B X P w _ fun z hz => by
      simpa only [List.map_map, Function.comp_def] using ht z hz (w.map Prod.fst))
  exact ⟨g, hg, he, fun i z hz => ha (i, ⟨z, hz⟩)⟩

end Unification.OmegaNetworks.Prices

/-!
# A center for prescribed widths

Minimize a smoothed transport cost over ordinary one-site extensions.
Pointwise compactness gives a minimizer. The tangent inequality for
square root makes the same extension minimize a weighted variance.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Center
open Real Spectral Finset

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

abbrev Extended (F A : Type) [Field F] [Fintype A] := Tensor F (A ⊕ Unit)

def radius (g : Extended F A →+* ℝ) (i : A) := Tensor.dist g (.inl i) (.inr ())

private theorem minimize (f : Tensor F A →+* ℝ) (hf : Monotone f) (a : A → ℝ) (τ : ℝ) :
    ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ h : Extended F A →+* ℝ, Monotone h → (∀ T, h (Tensor.pad Unit T) = f T) →
        (∑ i, a i * sqrt (radius g i ^ 2 + τ ^ 2)) ≤ ∑ i, a i * sqrt (radius h i ^ 2 + τ ^ 2) := by
  let T := Extended F A
  let S : Set (T → ℝ) :=
    {v | ∃ g : T →+* ℝ, Monotone g ∧ (∀ t, g (Tensor.pad Unit t) = f t) ∧ ⇑g = v}
  have closed : IsClosed S := by
    have eq : S = {v | v 0 = 0 ∧ v 1 = 1 ∧ (∀ x y, v (x + y) = v x + v y) ∧
        (∀ x y, v (x * y) = v x * v y) ∧ Monotone v ∧ (∀ t, v (Tensor.pad Unit t) = f t)} := by
      ext v
      constructor
      · rintro ⟨g, hg, he, rfl⟩
        exact ⟨g.map_zero, g.map_one, g.map_add, g.map_mul, hg, he⟩
      · rintro ⟨h₀, h₁, ha, hm, hg, he⟩
        exact ⟨{toFun := v, map_zero' := h₀, map_one' := h₁, map_add' := ha, map_mul' := hm},
          hg, he, rfl⟩
    rw [eq]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter <|
      (isClosed_eq (continuous_apply 1) continuous_const).inter <|
        IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_monotone.inter ?_))
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have comp : IsCompact S := by
    choose N hN using fun t : T => Tensor.exists_bound t
    have hc : IsCompact {v : T → ℝ | ∀ t, v t ∈ Set.Icc 0 (N t : ℝ)} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    refine hc.of_isClosed_subset closed ?_
    rintro v ⟨g, hg, _, rfl⟩ t
    exact ⟨by simpa using hg (Tensor.zero_le t), by simpa using hg (hN t)⟩
  have ne : S.Nonempty := by
    let y (_ : Unit) := Classical.arbitrary A
    exact ⟨_, f.comp (Tensor.foldSites y), hf.comp (Tensor.foldSites_mono y),
      fun t => congrArg f (Tensor.foldSites_pad y t), rfl⟩
  let wire (i : A) : T := Tensor.wire F (.inl i) (.inr ()) 2
  let J (v : T → ℝ) := ∑ i, a i * sqrt ((log (max 1 (v (wire i))) / log 2) ^ 2 + τ ^ 2)
  have cont : Continuous J := by
    apply continuous_finsetSum
    intro i _
    have h : Continuous (fun v : T → ℝ => max 1 (v (wire i))) := by fun_prop
    have hl := h.log (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')
    exact continuous_const.mul (((hl.div_const _).pow 2).add continuous_const).sqrt
  have eval (g : T →+* ℝ) (hg : Monotone g) : J g = ∑ i, a i * sqrt (radius g i ^ 2 + τ ^ 2) := by
    apply sum_congr rfl
    intro i _
    have hw : 1 ≤ g (wire i) := by simpa using hg (Tensor.one_le_wire F (.inl i) (.inr ()) (by decide : 0 < 2))
    rw [max_eq_right hw]
    rfl
  obtain ⟨_, ⟨g, hg, he, rfl⟩, hm⟩ := comp.exists_isMinOn ne cont.continuousOn
  refine ⟨g, hg, he, fun h hh he' => ?_⟩
  rw [← eval g hg, ← eval h hh]
  exact hm ⟨h, hh, he', rfl⟩

private def smooth (τ d : ℝ) := sqrt (d ^ 2 + τ ^ 2)

private theorem smooth_sq (τ d : ℝ) : smooth τ d ^ 2 = d ^ 2 + τ ^ 2 := sq_sqrt (by positivity)

private theorem smooth_bounds {τ d : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    τ ≤ smooth τ d ∧ smooth τ d ≤ 2 ∧ d + τ ^ 2 / 3 ≤ smooth τ d := by
  have hs : 0 ≤ smooth τ d := sqrt_nonneg _
  have h := smooth_sq τ d
  have hu : smooth τ d ≤ 2 := by nlinarith
  have hl : d ≤ smooth τ d := by nlinarith
  refine ⟨by nlinarith, hu, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3 - (smooth τ d + d) by linarith)]

private theorem tangent {a τ d μ : ℝ} (hp : 0 < μ) (hμ : a * μ ^ 2 = smooth τ d) (x : ℝ) :
    2 * (a * smooth τ x - a * smooth τ d) ≤ (x / μ) ^ 2 - (d / μ) ^ 2 := by
  rw [div_pow, div_pow, ← sub_div, le_div_iff₀ (sq_pos_of_pos hp)]
  have he : 2 * (a * smooth τ x - a * smooth τ d) * μ ^ 2 =
      2 * smooth τ d * (smooth τ x - smooth τ d) := by rw [← hμ]; ring
  rw [he]
  nlinarith only [sq_nonneg (smooth τ x - smooth τ d), smooth_sq τ x, smooth_sq τ d]

private theorem lower {a τ d μ : ℝ} (hp : 0 < μ) (hμ : a * μ ^ 2 = smooth τ d)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    a * d - τ * a ≤ (d / μ) ^ 2 := by
  obtain ⟨h₁, _, h₂⟩ := smooth_bounds ht ht' hd hd'
  have hs : d ≤ smooth τ d := by nlinarith
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hp)]
  have he : (a * d - τ * a) * μ ^ 2 = (d - τ) * smooth τ d := by rw [← hμ]; ring
  rw [he]
  nlinarith only [smooth_sq τ d, mul_le_mul_of_nonneg_left h₁ ht.le,
    mul_le_mul_of_nonneg_right hs (ht.le.trans h₁)]

/-- A common positive compact range of weights works for every
ordinary spectral point. -/
theorem choose_weights (a : A → ℝ) (ha : ∀ i, 0 < a i) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ f : Tensor F A →+* ℝ, Monotone f →
      ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ t, g (Tensor.pad Unit t) = f t) ∧
        ∃ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) ∧
          (∀ i, radius g i + τ ^ 2 / 3 ≤ a i * μ i ^ 2) ∧
          (∑ i, a i * radius g i) - τ * (∑ i, a i) ≤ ∑ i, (radius g i / μ i) ^ 2 ∧
          ∀ h : Extended F A →+* ℝ, Monotone h → (∀ t, h (Tensor.pad Unit t) = f t) →
            (∑ i, (radius g i / μ i) ^ 2) ≤ ∑ i, (radius h i / μ i) ^ 2 := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image a univ_nonempty
  obtain ⟨k, _, hk⟩ := univ.exists_max_image a univ_nonempty
  refine ⟨sqrt (τ / a k), sqrt (2 / a j), sqrt_pos.mpr (div_pos ht (ha k)),
    sqrt_pos.mpr (div_pos (by norm_num) (ha j)), fun f hf => ?_⟩
  obtain ⟨g, hg, he, hm⟩ := minimize f hf a τ
  let d := radius g
  have h₀ (i : A) : 0 ≤ d i := Tensor.dist_nonneg g hg _ _
  have h₁ (i : A) : d i ≤ 1 := Tensor.dist_le_one g hg _ _
  have hs (i : A) := smooth_bounds ht ht' (h₀ i) (h₁ i)
  let μ (i : A) := sqrt (smooth τ (d i) / a i)
  have hp (i : A) : 0 < smooth τ (d i) / a i := div_pos (ht.trans_le (hs i).1) (ha i)
  have hμ (i : A) : a i * μ i ^ 2 = smooth τ (d i) := by
    unfold μ
    rw [sq_sqrt (hp i).le, mul_div_cancel₀ _ (ha i).ne']
  refine ⟨g, hg, he, μ, fun i => ?_, fun i => ?_, ?_, fun h hh he' => ?_⟩
  · constructor
    · exact sqrt_le_sqrt (div_le_div₀ (ht.le.trans (hs i).1) (hs i).1 (ha i) (hk i (mem_univ i)))
    · exact sqrt_le_sqrt (div_le_div₀ (by norm_num) (hs i).2.1 (ha j) (hj i (mem_univ i)))
  · rw [hμ]
    exact (hs i).2.2
  · rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => lower (sqrt_pos.mpr (hp i)) (hμ i) ht ht' (h₀ i) (h₁ i)
  · have hi := sum_le_sum (fun i (_ : i ∈ univ) =>
      tangent (sqrt_pos.mpr (hp i)) (hμ i) (radius h i))
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib] at hi
    have hmin : (∑ i, a i * smooth τ (d i)) ≤ ∑ i, a i * smooth τ (radius h i) := hm h hh he'
    exact sub_nonneg.mp ((mul_nonneg (by norm_num) (sub_nonneg.mpr hmin)).trans hi)

end Unification.OmegaNetworks.Routing.Center
end

/-!
# Weighted quadratic budgets

A transport bound implies coercivity, hence a maximizing nonzero form at
every positive scale. The normalized deficit dominates the sum of squared
distances of the rescaled widths from their targets.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Budget
open Sphere Spectral Filter Finset

variable {A F : Type} [Fintype A] [Field F]

def value (p : (A → ℕ) → ℝ) (μ : A → ℝ) (n : ℕ) (e : A → ℕ) : ℝ :=
  p e - (∑ i, (μ i * Routing.width (e i)) ^ 2) / (2 * n)

variable {p : (A → ℕ) → ℝ} {μ r : A → ℝ}

theorem normalize (n : ℕ) (e : A → ℕ) :
    value p μ n e / n = p e / n - (∑ i, (μ i * Routing.width (e i) / n) ^ 2) / 2 := by
  unfold value
  simp only [div_pow, ← sum_div]
  ring

theorem increment (e : A → ℕ) (n : ℕ) (hn : 0 < n) :
    (∑ i, (μ i * Routing.width (e i) / n) ^ 2) * ((n : ℝ) / (n + 1)) =
      2 * (value p μ (n + 1) e - value p μ n e) := by
  simp only [value, div_pow, ← sum_div, Nat.cast_add, Nat.cast_one]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable (ht : ∀ e, p e ≤ ∑ i, r i * (μ i * Routing.width (e i)))
include ht

theorem squares (n : ℕ) (e : A → ℕ) :
    2 * (value p μ n e / n) + ∑ i, (μ i * Routing.width (e i) / n - r i) ^ 2 ≤ ∑ i, r i ^ 2 := by
  rw [normalize]
  have hb : p e / n ≤ ∑ i, r i * (μ i * Routing.width (e i) / n) := by
    simp only [← mul_div_assoc, ← sum_div]
    exact div_le_div_of_nonneg_right (ht e) (by positivity)
  have he : (∑ i, (μ i * Routing.width (e i) / n - r i) ^ 2) =
      (∑ i, (μ i * Routing.width (e i) / n) ^ 2) -
        2 * (∑ i, r i * (μ i * Routing.width (e i) / n)) + ∑ i, r i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith only [he, hb]

variable {D l : ℝ} (hD : ∑ i, r i ^ 2 ≤ D) (hl : 0 < l) (hμ : ∀ i, l ≤ μ i)
include hD hl hμ

theorem bounds (n : ℕ) (hn : 0 < n) (e : A → ℕ) (he : 0 ≤ value p μ n e) (i : A) :
    μ i * Routing.width (e i) / n ≤ 2 * (D + 1) ∧
      (e i : ℝ) ≤ (4 * (D + 1) / (l * entropy) ^ 2) * (n : ℝ) ^ 2 := by
  have hs := (squares ht n e).trans hD
  have hp : 0 ≤ value p μ n e / n := div_nonneg he (by positivity)
  have hd := (single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (r j)) (mem_univ i)).trans hD
  have hw := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (μ j * Routing.width (e j) / n - r j))
    (mem_univ i)
  have hb : (μ i * Routing.width (e i) / (n : ℝ)) ^ 2 ≤ 4 * D := by
    nlinarith only [hs, hp, hd, hw, sq_nonneg (μ i * Routing.width (e i) / n - 2 * r i)]
  constructor
  · nlinarith only [hb, sq_nonneg (μ i * Routing.width (e i) / n - 1)]
  · rw [div_pow, mul_pow, width_sq, div_le_iff₀ (by positivity)] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (mul_pos hl entropy_pos))]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (hμ i) 2)
      (show 0 ≤ entropy ^ 2 * (e i : ℝ) by positivity)
    nlinarith only [hb, h, sq_nonneg (n : ℝ)]

theorem maximizer (z : A → F) (hp : 0 ≤ p (fun _ => 0))
    (hzero : ∀ e, sphereForm z e = 0 → p e = 0) (n : ℕ) :
    ∃ e : A → ℕ, 0 < n → 0 ≤ value p μ n e ∧ sphereForm z e ≠ 0 ∧
      ∀ a, value p μ n a ≤ value p μ n e := by
  by_cases hn : 0 < n
  swap
  · exact ⟨fun _ => 0, fun hh => (hn hh).elim⟩
  let N := ⌊(4 * (D + 1) / (l * entropy) ^ 2) * (n : ℝ) ^ 2⌋₊
  let S := {e | 0 ≤ value p μ n e ∧ sphereForm z e ≠ 0}
  have hS : S.Finite := by
    apply (Set.Finite.pi' (fun _ : A => Set.finite_Iic N)).subset
    exact fun e he i => Nat.le_floor (bounds ht hD hl hμ n hn e he.1 i).2
  have he : S.Nonempty := by
    refine ⟨fun _ => 0, ?_, sphereForm_vacuum z⟩
    simpa [value, Routing.width] using hp
  obtain ⟨e, ⟨hpos, hne⟩, hmax⟩ := S.exists_max_image (value p μ n) hS he
  refine ⟨e, fun _ => ⟨hpos, hne, fun a => ?_⟩⟩
  by_cases ha : 0 ≤ value p μ n a
  swap
  · exact (le_of_not_ge ha).trans hpos
  by_cases hz : sphereForm z a = 0
  · refine le_trans ?_ hpos
    rw [value, hzero a hz, zero_sub, neg_nonpos]
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  · exact hmax _ ⟨ha, hz⟩

end Unification.OmegaNetworks.Routing.Budget
end

/-!
# Distance tests from a synchronized extension and wire recovery

Use the same extended price for all site probes. A cubic energy cutoff
absorbs the bounded quadratic optimizer budgets. The logarithm of the
polynomial overhead in the recovered wire is then logarithmic in the
optimizer scale.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Sphere Spectral Real Filter Finset

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
  {Y : Type*} [MetricSpace Y]

theorem probe_cost (R : ℝ) (hR : 0 < R) {n a q : ℕ} (hn : 1 ≤ (n : ℝ))
    (ha : (a : ℝ) ≤ R * n ^ 2) (hq : q ≤ n) :
    Sphere.width q a ≤ (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ∧
      entropy ^ 2 * (Sphere.width q a + q - a) ≤
        2 * width a * width q + entropy ^ 2 * (sqrt R + 3) * n := by
  have hnq : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hs : sqrt (a : ℝ) ≤ sqrt R * n :=
    sqrt_le_iff.mpr ⟨by positivity, by rwa [mul_pow, sq_sqrt hR.le]⟩
  have ht : sqrt (q : ℝ) ≤ (n : ℝ) := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hh := pow_le_pow_left₀ (show 0 ≤ sqrt (q : ℝ) + sqrt (a : ℝ) + 1 by positivity)
    (show sqrt (q : ℝ) + sqrt (a : ℝ) + 1 ≤ (sqrt R + 2) * n by linarith) 2
  unfold Sphere.width
  constructor
  · nlinarith only [hh, sqrt_nonneg q, sqrt_nonneg a]
  · have hk : (sqrt q + sqrt a) ^ 2 + (sqrt q + sqrt a) + q - a ≤
        2 * sqrt a * sqrt q + (sqrt R + 3) * n := by
      nlinarith only [sq_sqrt (Nat.cast_nonneg q), sq_sqrt (Nat.cast_nonneg a), hnq, hs, ht]
    unfold width
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg entropy)]

omit [DecidableEq A] in
private theorem value_pos {f : Tensor F A →+* ℝ} (hf : Monotone f) {z : A → F} {e : A → ℕ}
    (he : sphereForm z e ≠ 0) : 0 < f (sphereTensor z e) := by
  refine zero_lt_one.trans_le (Tensor.value_one_le hf ?_)
  intro ht
  apply he
  funext v
  simpa using (Tensor.ofRaw_eq_zero _).mp ht v

omit [DecidableEq A] in
private theorem objective_eq (f : Tensor F A →+* ℝ) (d : ℝ) (z : A → F) (n : ℕ) (e : A → ℕ) :
    objective (Tensor.values d f) z n e =
      d * log (f (sphereTensor z e)) - entropy ^ 2 / (2 * n) * ∑ i, (e i : ℝ) := by
  simp only [objective, spherePrice, tablePrice, Tensor.values, width_sq, ← mul_sum]
  rw [mul_assoc, div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  unfold sphereTensor
  ring

omit [Nonempty A] in
private theorem sum_added (t : A ⊕ Unit → ℝ) (e : A → ℕ) (i : A) (h q : ℕ) :
    ∑ j : A ⊕ Unit, t j * ((Sum.elim (Function.update e i h) (fun _ => q) j : ℕ) : ℝ) =
      (∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i + t (.inl i) * h + t (.inr ()) * q := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => t (.inl j) * (e j : ℝ)) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, t (.inl j) * ((Function.update e i h j : ℕ) : ℝ) = ∑ j ∈ univ.erase i, t (.inl j) * (e j : ℝ) :=
    sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [he, Function.update_self, add_sub_cancel_right]

theorem probe_log (hW : WireProbe F) {f : Tensor F A →+* ℝ} (hf : Monotone f)
    {g : Tensor F (A ⊕ Unit) →+* ℝ} (hg : Monotone g) (hgf : ∀ T, g (Tensor.pad Unit T) = f T)
    {z : A → F} (hz : Function.Injective z) (B : ℝ) (t : A ⊕ Unit → ℝ) (ht : ∀ i, 0 ≤ t i) (M : ℕ)
    (hg' : ∀ s ∉ Set.range z, ∀ e : A ⊕ Unit → ℕ, (∀ j, e j ≤ M) →
      g (sphereTensor (Sum.elim z (fun _ => s)) e) ≤
        ((M : ℝ) + 2) ^ (Fintype.card A + 8) * exp (B + ∑ j, t j * (e j : ℝ)))
    (e : A → ℕ) (he : sphereForm z e ≠ 0) (i : A) (q : ℕ)
    (hA : Fintype.card A ≤ M) (heM : ∀ j, e j ≤ M)
    (hH : ⌊Sphere.width q (e i)⌋₊ ≤ M) (hq : q ≤ M) (hq' : 0 < Fintype.card (Level 1 q)) :
    log (f (sphereTensor z e)) + Tensor.dist g (.inl i) (.inr ()) * log (Fintype.card (Level 1 q)) ≤
      (Fintype.card A + 12) * log (M + 2) + B + ((∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i +
        t (.inl i) * Sphere.width q (e i) + t (.inr ()) * q) := by
  let H := ⌊Sphere.width q (e i)⌋₊
  let p := (M : ℝ) + 2
  let b := B + ((∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i +
        t (.inl i) * Sphere.width q (e i) + t (.inr ()) * q)
  let D := Fintype.card A + 8
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨T, hT, hcard, hw⟩ := hW A z hz e i q
  have hTC : (T.card : ℝ) ≤ p ^ 3 := by
    have hs : (∑ j, e j) ≤ M * M := calc
      _ ≤ Fintype.card A * M := by simpa using sum_le_card_nsmul univ e M (fun j _ => heM j)
      _ ≤ M * M := Nat.mul_le_mul_right M hA
    have hc : T.card ≤ (M + 2) ^ 3 := calc
      _ ≤ 1 + M * (M * M + M + M) := hcard.trans (by gcongr)
      _ ≤ _ := by ring_nf; omega
    unfold p
    exact_mod_cast hc
  let X (h : ℕ) (s : F) : Tensor F (A ⊕ Unit) := sphereTensor (Sum.elim z (fun _ => s))
    (Sum.elim (Function.update e i h) (fun _ => q))
  have hs (h : ℕ) (hh : h ∈ range (H + 1)) (s : F) (hs : s ∈ T) : g (X h s) ≤ p ^ D * exp b := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hh)
    have hle' : (h : ℝ) ≤ Sphere.width q (e i) :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by unfold Sphere.width; positivity))
    apply (hg' s (hT s hs) _ ?_).trans
    · rw [sum_added]
      unfold p D b
      gcongr
      exact ht _
    · rintro (j | _)
      · change Function.update e i h j ≤ M
        by_cases hji : j = i
        · simpa [hji] using hle.trans hH
        · simpa [hji] using heM j
      · exact hq
  have hh : (H : ℝ) + 1 ≤ p := by unfold p; exact_mod_cast (show H + 1 ≤ M + 2 by omega)
  have hw' : f (sphereTensor z e) * (Fintype.card (Level 1 q) : ℝ) ^ Tensor.dist g (.inl i) (.inr ()) ≤
      p ^ (D + 4) * exp b := by
    calc
      _ ≤ ∑ h ∈ range (H + 1), ∑ s ∈ T, g (X h s) := by
        have hb := hg hw
        rw [g.map_mul, hgf, Tensor.price_wire g hg _ _ hq'] at hb
        simpa only [map_sum] using hb
      _ ≤ ∑ _ ∈ range (H + 1), ∑ _ ∈ T, p ^ D * exp b :=
        sum_le_sum (fun h hh => sum_le_sum (hs h hh))
      _ = ((H : ℝ) + 1) * (T.card * (p ^ D * exp b)) := by simp
      _ ≤ p * (p ^ 3 * (p ^ D * exp b)) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have h₁ := value_pos hf he
  have h₂ : (0 : ℝ) < Fintype.card (Level 1 q) := by exact_mod_cast hq'
  have h := log_le_log (by positivity) hw'
  rw [log_mul (by positivity) (by positivity), log_rpow h₂, log_mul (by positivity) (by positivity),
    log_pow, log_exp] at h
  unfold p D b at h
  push_cast at h
  linarith only [h]

theorem probe_window (R : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ∧ 1 ≤ log n ∧ ∃ M : ℕ, n ≤ M ∧ k ≤ M ∧
      (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ≤ M ∧ log ((M : ℝ) + 2) ≤ 4 * log n := by
  filter_upwards [eventually_ge_atTop (k), eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((sqrt R + 2) ^ 2),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hnA hn₂ hnR hnlog
  have hn : 0 < (n : ℝ) := by positivity
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn₂
  let M := n ^ 3
  have hnM : n ≤ M := Nat.le_self_pow (by decide) _
  have hcap : (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ≤ M := by
    unfold M
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hnR (sq_nonneg (n : ℝ))]
  have hlog : log ((M : ℝ) + 2) ≤ 4 * log n := by
    have h : (M : ℝ) + 2 ≤ (n : ℝ) ^ 4 := by
      have := (Nat.cast_le (α := ℝ)).mpr hnM
      unfold M at this ⊢
      push_cast at this ⊢
      nlinarith only [mul_le_mul_of_nonneg_right hn' (pow_nonneg hn.le 3), hn', this]
    simpa using log_le_log (by positivity) h
  exact ⟨by linarith, hnlog, M, hnM, hnA.trans hnM, hcap, hlog⟩

theorem controlled_of_probes (hV : VarianceTest F Y) (hE : BoundedExtension F)
    (hW : WireProbe F) (hS : SpectralSpace F Y) : Controlled F Y := by
  intro A _ _ _ x o ho z hz
  by_cases hzero : (∑ i, dist o (x i) ^ 2) ≤ 0
  · obtain ⟨P, _, hp⟩ := hS A x
    refine ⟨P, hp, fun _ _ => ⟨0, ?_⟩⟩
    filter_upwards with n
    intro e _ _ _
    refine ⟨fun _ => 0, fun _ => le_rfl, by simpa using hzero, fun i g _ => ?_⟩
    simp only [zero_mul, add_zero]
    exact div_nonneg (mul_nonneg (width_nonneg _) (width_nonneg _)) (by positivity)
  let i₀ : A := Classical.arbitrary A
  have : Nontrivial A := by
    by_contra hn
    have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hn
    have hx (i : A) : x i = x i₀ := congrArg x (Subsingleton.elim _ _)
    have hy := ho (x i₀)
    simp [hx] at hy
    exact hzero (by simp [hx, hy])
  obtain ⟨d, hd, f, hf, hP, hvar⟩ := hV A x o ho
  have hd' : 0 < d := by
    rcases hd.eq_or_lt with hd | hd
    · let y (_ : Unit) := i₀
      have hh := hvar (f.comp (Tensor.foldSites y)) (hf.comp (Tensor.foldSites_mono y))
        (fun T => congrArg f (Tensor.foldSites_pad y T))
      exact (hzero (by simpa [← hd] using hh)).elim
    · exact hd
  refine ⟨Tensor.values d f, hP, fun R hR => ?_⟩
  let c := entropy ^ 2 * (sqrt R + 3) / 2
  let C := d * (Fintype.card A + 12) * 4 + c
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, ?_⟩
  filter_upwards [probe_window R (Fintype.card A)] with n hn
  intro e he hbudget hne
  obtain ⟨hn', hnlog, M, hnM, hA, hcap, hlog⟩ := hn
  have hn : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have heM (i : A) : e i ≤ M := by
    have h : R ≤ (sqrt R + 2) ^ 2 := by nlinarith [sq_sqrt hR.le, sqrt_nonneg R]
    exact Nat.cast_le.mp ((hbudget i).trans ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hcap))
  let B := objective (Tensor.values d f) z n e / d
  let t := entropy ^ 2 / (2 * n) / d
  have ht : 0 ≤ t := by unfold t; positivity
  have hdt : d * t = entropy ^ 2 / (2 * n) := mul_div_cancel₀ _ hd'.ne'
  have hB : d * B = objective (Tensor.values d f) z n e := mul_div_cancel₀ _ hd'.ne'
  have hbase (a : A → ℕ) : f (sphereTensor z a) ≤ exp (B + ∑ i, t * (a i : ℝ)) := by
    apply le_exp_of_log_le
    apply (mul_le_mul_iff_right₀ hd').mp
    rw [← mul_sum, mul_add, hB, ← mul_assoc, hdt]
    have := he a
    rw [objective_eq] at this
    linarith only [this]
  obtain ⟨g, hg, hgf, htest⟩ := hE A f hf z hz B t ht hbase M
  refine ⟨fun i => d * Tensor.dist g (.inl i) (.inr ()),
    fun i => mul_nonneg hd (Tensor.dist_nonneg g hg _ _), hvar g hg hgf, fun i q hq => ?_⟩
  by_cases hq' : 0 < Fintype.card (Level 1 q)
  swap
  · rw [Nat.eq_zero_of_not_pos hq', Nat.cast_zero, log_zero, mul_zero]
    exact add_nonneg (div_nonneg (mul_nonneg (width_nonneg _) (width_nonneg _)) hn.le)
      (mul_nonneg hC (zero_le_one.trans hnlog))
  obtain ⟨hlim, hw⟩ := probe_cost R hR (by linarith : 1 ≤ (n : ℝ)) (hbudget i) hq
  have hH : ⌊Sphere.width q (e i)⌋₊ ≤ M := by
    exact Nat.cast_le.mp ((Nat.floor_le (by unfold Sphere.width; positivity)).trans (hlim.trans hcap))
  have hp := probe_log hW hf hg hgf hz B (fun _ => t) (fun _ => ht) M htest e hne i q hA heM hH
    (hq.trans hnM) hq'
  simp only [← mul_sum, ← mul_sub, ← mul_add] at hp
  have hp' := mul_le_mul_of_nonneg_left hp hd
  rw [mul_add, mul_add, mul_add, hB, objective_eq, ← mul_assoc d t, hdt] at hp'
  have hh : entropy ^ 2 / (2 * n) * (Sphere.width q (e i) + q - e i) ≤
      width (e i) * width q / n + c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold c
    refine hw.trans_eq ?_
    field_simp
  have hl := mul_le_mul_of_nonneg_left hlog (show 0 ≤ d * (Fintype.card A + 12) by positivity)
  have he' := mul_le_mul_of_nonneg_left hnlog hc
  unfold C
  linarith only [hp', hh, hl, he']

end Unification.OmegaNetworks.Routing
end

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral

/-- A price extension with a separate energy penalty at each site. -/
def WeightedExtension (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (f : Tensor F A →+* ℝ),
    Monotone f → ∀ z : A → F, Function.Injective z →
    ∀ (B : ℝ) (t : A ⊕ Unit → ℝ), (∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ())) →
    (∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t (.inl i) * (e i : ℝ))) →
    ∀ M : ℕ, ∃ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g ∧
      (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ (s : F), s ∉ Set.range z → ∀ e : A ⊕ Unit → ℕ, (∀ i, e i ≤ M) →
        g (sphereTensor (Sum.elim z (fun _ => s)) e) ≤
          ((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t i * (e i : ℝ))

theorem WeightedExtension.uniform {F : Type} [Field F] (h : WeightedExtension F) :
    BoundedExtension F := by
  intro A _ _ _ f hf z hz B t ht
  exact h A f hf z hz B (fun _ => t) (fun _ => ⟨ht, le_rfl⟩)

end Unification.OmegaNetworks.Routing
end

/-!
# Uniform distance tests for weighted budgets

Penalties are squared rescaling factors. The new site pays the largest
allowed penalty. Since its probe energy is at most the optimizer scale,
this adds only a bounded term to the logarithmic error.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Center
open Spectral Real Filter Finset Sphere

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

def price (f : Tensor F A →+* ℝ) (z : A → F) (e : A → ℕ) := log (f (sphereTensor z e))

private def penalty (μ : A → ℝ) (U : ℝ) (n : ℕ) (i : A ⊕ Unit) :=
  (Sum.elim μ (fun _ => U) i) ^ 2 * entropy ^ 2 / (2 * n)

omit [DecidableEq A] in
private theorem value_eq (f : Tensor F A →+* ℝ) (z : A → F) (μ : A → ℝ)
    (U : ℝ) (n : ℕ) (e : A → ℕ) :
    Budget.value (price f z) μ n e =
      log (f (sphereTensor z e)) - ∑ i, penalty μ U n (.inl i) * (e i : ℝ) := by
  unfold Budget.value price
  rw [sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [penalty, Sum.elim_inl, mul_pow, width_sq]
  ring

private theorem weighted_cost (R U v : ℝ) (hR : 0 < R) (hv : 0 < v) (hU : v ≤ U)
    {n a q : ℕ} (hn : 1 ≤ (n : ℝ)) (ha : (a : ℝ) ≤ R * n ^ 2) (hq : q ≤ n) :
    v ^ 2 * entropy ^ 2 / (2 * n) * (Sphere.width q a - a) + U ^ 2 * entropy ^ 2 / (2 * n) * q ≤
      v ^ 2 * Routing.width a * Routing.width q / n + U ^ 2 * entropy ^ 2 * (sqrt R + 4) := by
  have hc := (probe_cost R hR hn ha hq).2
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have h₁ := mul_le_mul_of_nonneg_left hc (sq_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hU 2)
    (show 0 ≤ entropy ^ 2 * (sqrt R + 3) * n by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (show (q : ℝ) ≤ n by exact_mod_cast hq)
    (show 0 ≤ U ^ 2 * entropy ^ 2 by positivity)
  have h₄ : 0 ≤ v ^ 2 * entropy ^ 2 * q := by positivity
  have h₅ : 0 ≤ U ^ 2 * entropy ^ 2 * (sqrt R + 4) * n := by positivity
  field_simp
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem weighted_control (hE : WeightedExtension F) (hW : WireProbe F)
    (z : A → F) (hz : Function.Injective z) {l U R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (f : Tensor F A →+* ℝ), Monotone f →
      ∀ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) → ∀ e : A → ℕ,
      (∀ a, Budget.value (price f z) μ n a ≤ Budget.value (price f z) μ n e) →
      (∀ i, (e i : ℝ) ≤ R * (n : ℝ) ^ 2) → sphereForm z e ≠ 0 →
      ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∀ i q, q ≤ n → radius g i / μ i * log (Fintype.card (Level 1 q)) ≤
          μ i * Routing.width (e i) / n * entropy * sqrt q + C * log n := by
  let c := U ^ 2 * entropy ^ 2 * (sqrt R + 4)
  let C := ((Fintype.card A + 12) * 4 + c) / l
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, ?_⟩
  filter_upwards [probe_window R (Fintype.card A)] with n hn
  obtain ⟨hn, hnlog, M, hnM, hA, hcap, hlog⟩ := hn
  intro f hf μ hμ e he hbudget hne
  have hμpos i := hl.trans_le (hμ i).1
  let t := penalty μ U n
  have ht (i) : 0 ≤ t i ∧ t i ≤ t (.inr ()) := by
    refine ⟨by unfold t penalty; positivity, ?_⟩
    cases i with
    | inr i => rfl
    | inl i =>
      simp only [t, penalty, Sum.elim_inl, Sum.elim_inr]
      have := hμpos i
      gcongr
      exact (hμ i).2
  let B := Budget.value (price f z) μ n e
  have hbase (a : A → ℕ) : f (sphereTensor z a) ≤ exp (B + ∑ i, t (.inl i) * (a i : ℝ)) := by
    apply le_exp_of_log_le
    apply sub_le_iff_le_add.mp
    rw [← value_eq f z μ U n a]
    exact he a
  obtain ⟨g, hg, hgf, htest⟩ := hE A f hf z hz B t ht hbase M
  refine ⟨g, hg, hgf, fun i q hq => ?_⟩
  have hw := width_nonneg (e i)
  have hm := hμpos i
  have h₀ := entropy_pos
  by_cases hq' : 0 < Fintype.card (Level 1 q)
  swap
  · rw [Nat.eq_zero_of_not_pos hq', Nat.cast_zero, log_zero, mul_zero]
    positivity
  have heM (j : A) : e j ≤ M := by
    have h : R ≤ (sqrt R + 2) ^ 2 := by nlinarith [sq_sqrt hR.le, sqrt_nonneg R]
    exact Nat.cast_le.mp ((hbudget j).trans ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hcap))
  have hlim := (probe_cost R hR hn (hbudget i) hq).1
  have hH : ⌊Sphere.width q (e i)⌋₊ ≤ M :=
    Nat.cast_le.mp ((Nat.floor_le (by unfold Sphere.width; positivity)).trans (hlim.trans hcap))
  have hp := probe_log hW hf hg hgf hz B t (fun i => (ht i).1) M htest e hne i q hA heM hH
    (hq.trans hnM) hq'
  unfold B at hp
  rw [value_eq f z μ U n e] at hp
  have hh := weighted_cost R U (μ i) hR hm (hμ i).2 hn (hbudget i) hq
  have hcoeff : (Fintype.card A + 12) * 4 + c ≤ μ i * C :=
    (mul_div_cancel₀ _ hl.ne').symm.le.trans (mul_le_mul_of_nonneg_right (hμ i).1 hC)
  have hk := mul_le_mul_of_nonneg_right hcoeff (zero_le_one.trans hnlog)
  have hcost := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (Fintype.card A : ℝ) + 12 by positivity)
  have herr := mul_le_mul_of_nonneg_left hnlog hc
  rw [div_mul_eq_mul_div, div_le_iff₀ hm, mul_assoc _ entropy, ← Routing.width]
  unfold radius
  simp only [t, penalty, Sum.elim_inl, Sum.elim_inr] at hp
  unfold c at herr hk
  simp only [div_eq_mul_inv] at hp hh ⊢
  linarith only [hp, hh, hk, hcost, herr]

end Unification.OmegaNetworks.Routing.Center
end

/-!
# Uniform prescribed widths

A smoothed minimizing extension sets the weights of the quadratic
optimization. Its strict slack absorbs the uniform error in the
optimizing widths. The price and width bounds use natural logarithms.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Sphere Spectral Filter Finset Center

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

private theorem transport_bound (f : Tensor F A →+* ℝ) (g : Extended F A →+* ℝ)
    (hg : Monotone g) (hgf : ∀ T, g (Tensor.pad Unit T) = f T)
    (z : A → F) (μ : A → ℝ) (hμ : ∀ i, 0 < μ i) (e : A → ℕ) :
    Center.price f z e ≤ ∑ i, (radius g i / μ i) * (μ i * width (e i)) := by
  have h := Tensor.preparation hg (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e))
  rw [hgf] at h
  apply h.trans
  apply sum_le_sum
  intro i _
  rw [← mul_assoc, div_mul_cancel₀ _ (hμ i).ne']
  exact mul_le_mul_of_nonneg_left (entropy_bound _) (Tensor.dist_nonneg g hg _ _)

omit [DecidableEq A] in
private theorem cost_zero (f : Tensor F A →+* ℝ) (z : A → F) (e : A → ℕ)
    (h : sphereForm z e = 0) : Center.price f z e = 0 := by
  have ht : sphereTensor z e = 0 := by
    refine (Tensor.ofRaw_eq_zero _).mpr ?_
    change ∀ v : States 1 e, (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e)).coeff v = 0
    simp [h]
  simp [Center.price, ht]

/-- Uniformity in both the price and a compact range of penalties. -/
private theorem profile (hE : WeightedExtension F) (hW : WireProbe F) (z : A → F)
    (hz : Function.Injective z) {l U η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Tensor F A →+* ℝ), Monotone f →
      ∀ (g : Extended F A →+* ℝ), Monotone g → (∀ T, g (Tensor.pad Unit T) = f T) →
      ∀ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) →
        (∀ h : Extended F A →+* ℝ, Monotone h → (∀ T, h (Tensor.pad Unit T) = f T) →
          (∑ i, (radius g i / μ i) ^ 2) ≤ ∑ i, (radius h i / μ i) ^ 2) →
        ∃ e : A → ℕ, (∀ i, μ i * width (e i) / n ≤ radius g i / μ i + η) ∧
          ∑ i, (radius g i / μ i) ^ 2 ≤ Center.price f z e / n + η ^ 2 + Fintype.card A * (1 / l) * η := by
  let D₀ := Fintype.card A * (1 / l) ^ 2
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  let R := 4 * (D₀ + 1) / (l * entropy) ^ 2
  have hR : 0 < R := div_pos (by positivity) (sq_pos_of_pos (mul_pos hl entropy_pos))
  obtain ⟨C, ht⟩ := weighted_control (U := U) hE hW z hz hl hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and ht)
  filter_upwards [uniform_gap (I := A) D₀ (2 * (D₀ + 1)) C (by positivity) N (η ^ 2) (by positivity)]
    with n hn
  intro f hf g hg hgf μ hμ hvar
  let r i := radius g i / μ i
  let D := ∑ i, r i ^ 2
  have hp i := hl.trans_le (hμ i).1
  have hr (i : A) : 0 ≤ r i ∧ r i ≤ 1 / l :=
    ⟨div_nonneg (Tensor.dist_nonneg g hg _ _) (hp i).le,
      div_le_div₀ zero_le_one (Tensor.dist_le_one g hg _ _) hl (hμ i).1⟩
  have hD : D ≤ D₀ := by
    simpa [D, D₀] using sum_le_card_nsmul univ (fun i => r i ^ 2) ((1 / l) ^ 2)
      (fun i _ => pow_le_pow_left₀ (hr i).1 (hr i).2 2)
  have hprice : 0 ≤ Center.price f z (fun _ => 0) := by
    unfold Center.price
    generalize sphereTensor z (fun _ => 0) = T
    by_cases hT : T = 0
    · simp [hT]
    exact Real.log_nonneg (Tensor.value_one_le hf hT)
  have trans := transport_bound f g hg hgf z μ hp
  choose e he using Budget.maximizer trans hD hl (fun i => (hμ i).1) z hprice (cost_zero f z)
  let w (m : ℕ) i := μ i * width (e m i) / m
  let B (m : ℕ) := Budget.value (Center.price f z) μ m (e m)
  have bound (m : ℕ) (hm : 0 < m) (i : A) :
      w m i ≤ 2 * (D₀ + 1) ∧ (e m i : ℝ) ≤ R * (m : ℝ) ^ 2 :=
    Budget.bounds trans hD hl (fun j => (hμ j).1) m hm (e m) (he m hm).1 i
  have hb : D < 2 * (B n / n) + η ^ 2 := by
    refine hn D w B hD (fun m hm => (he m (hN m hm).1).1) ?_ ?_ ?_
    · intro m hm i
      exact ⟨div_nonneg (mul_nonneg (hp i).le (width_nonneg _)) (by positivity),
        (bound m (hN m hm).1 i).1⟩
    · intro m hm
      obtain ⟨hpos, htest⟩ := hN m hm
      obtain ⟨_, hne, hmax⟩ := he m hpos
      obtain ⟨q, hq, hqf, hdist⟩ := htest f hf μ hμ (e m) hmax (fun i => (bound m hpos i).2) hne
      exact ⟨fun i => radius q i / μ i, fun i => div_nonneg (Tensor.dist_nonneg q hq _ _) (hp i).le,
        hvar q hq hqf, hdist⟩
    · intro m hm
      unfold w B
      rw [Budget.increment (p := Center.price f z) _ _ (hN m hm).1]
      gcongr
      exact (he (m + 1) (by omega)).2.2 _
  have hs : 2 * (B n / n) + ∑ i, (w n i - r i) ^ 2 ≤ D := Budget.squares trans n (e n)
  have hi (i : A) : w n i ≤ r i + η ∧ r i ≤ w n i + η := by
    have := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (w n j - r j)) (mem_univ i)
    constructor <;> nlinarith only [this, hs, hb, hη]
  refine ⟨e n, fun i => (hi i).1, ?_⟩
  have hi' (i : A) : r i ^ 2 ≤ w n i ^ 2 + 2 * (1 / l) * η := by
    nlinarith only [mul_le_mul_of_nonneg_left (hi i).2 (hr i).1,
      mul_le_mul_of_nonneg_right (hr i).2 hη.le, sq_nonneg (w n i - r i)]
  have hh := sum_le_sum (fun i (_ : i ∈ univ) => hi' i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hh
  have heq : B n / n = Center.price f z (e n) / n - (∑ i, w n i ^ 2) / 2 := Budget.normalize n (e n)
  change D ≤ _
  unfold D at hb ⊢
  linarith only [hh, heq, hb, sq_nonneg η]

/-- At all sufficiently large scales, every spectral point has a
sphere within the prescribed caps whose log Center.price approaches the
transport cost of the caps at a single extended site. -/
theorem prescribed_widths (hE : WeightedExtension F) (hW : WireProbe F)
    (z : A → F) (hz : Function.Injective z) (a : A → ℝ) (ha : ∀ i, 0 < a i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Tensor F A →+* ℝ, Monotone f →
      ∃ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∃ e : A → ℕ, (∀ i, width (e i) ≤ n * a i) ∧
          n * ((∑ i, a i * Tensor.dist g (.inl i) (.inr ())) - ε) ≤ Real.log (f (sphereTensor z e)) := by
  let S := ∑ i, a i
  have hS : 0 ≤ S := sum_nonneg fun i _ => (ha i).le
  let τ := min 1 (ε / 2 / (S + 1))
  have ht : 0 < τ := lt_min zero_lt_one (by positivity)
  have ht' : τ * S ≤ ε / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < S + 1)).mp (show τ ≤ ε / 2 / (S + 1) from min_le_right _ _)
    linarith
  obtain ⟨l, U, hl, hU, weights⟩ := choose_weights (F := F) a ha ht (min_le_left _ _)
  let B := Fintype.card A * (1 / l)
  have hB : 0 ≤ B := by unfold B; positivity
  let η := min 1 (min (τ ^ 2 / 3 / U) (ε / 2 / (B + 1)))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hslack : η * U ≤ τ ^ 2 / 3 :=
    (le_div_iff₀ hU).mp ((min_le_right _ _).trans (min_le_left _ _))
  have herr : η ^ 2 + B * η ≤ ε / 2 := by
    have hm : η ≤ 1 := min_le_left _ _
    have hh : η * (B + 1) ≤ ε / 2 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  filter_upwards [profile (U := U) hE hW z hz hl hη, eventually_gt_atTop 0] with n hp hn
  intro f hf
  obtain ⟨g, hg, he, μ, hμ, hs, hlow, hvar⟩ := weights f hf
  obtain ⟨e, hw, hc⟩ := hp f hf g hg he μ hμ hvar
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨g, hg, he, e, fun i => ?_, ?_⟩
  · have hm := hl.trans_le (hμ i).1
    have hi := mul_le_mul_of_nonneg_right (hw i) hm.le
    rw [add_mul, div_mul_cancel₀ _ hm.ne'] at hi
    rw [mul_comm, ← div_le_iff₀ hn']
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    calc
      _ = μ i * width (e i) / n * μ i := by ring
      _ ≤ radius g i + η * μ i := hi
      _ ≤ radius g i + τ ^ 2 / 3 :=
        add_le_add_right ((mul_le_mul_of_nonneg_left (hμ i).2 hη.le).trans hslack) _
      _ ≤ _ := hs i
  · rw [mul_comm, ← le_div_iff₀ hn']
    change (∑ i, a i * radius g i) - ε ≤ Center.price f z e / n
    unfold S at ht'
    unfold B at herr
    linarith only [hc, hlow, ht', herr]

end Unification.OmegaNetworks.Routing
end

/-! Simultaneous price bounds for one moving sphere insertion. -/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Spectral Sphere Finset Polynomial
open scoped Classical

variable {A F : Type} [Field F] [Fintype A]

private theorem regular_denominator (a : A → Fin 2 → F) (s : F)
    (h : Function.Injective (fun i => position (a i) s 1)) :
    denominator (directions a) s 1 ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun d hd => ?_
  rcases mem_insert.mp hd with hnone | hm
  · simp [linearFactor, hnone]
  obtain ⟨_, hk, rfl⟩ := mem_image.mp hm
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hk
  have hi := through_left (a i) (a j)
  have hj := through_right (a i) (a j)
  generalize through (a i) (a j) = k at *
  obtain ⟨_ | d, t⟩ := k
  · exact one_ne_zero
  intro he
  have hs : s = -d := by simpa [linearFactor, add_eq_zero_iff_eq_neg] using he
  apply (mem_filter.mp hij).2
  apply h
  simpa [projection, position, hs, sub_eq_add_neg, add_comm, mul_comm] using hi.trans hj.symm

variable [Nonempty A]

private theorem scalar_le (X : A → Type) [∀ i, Fintype (X i)]
    (T U : (∀ i, X i) → F) (c : F) (h : ∀ v, T v = c * U v) :
    Tensor.ofRaw (Raw.ofTable X T) ≤ Tensor.ofRaw (Raw.ofTable X U) := by
  simpa using Tensor.span_le X T (fun _ : Unit => U) (fun _ => c) (by simp [h])

omit [Nonempty A] in
private theorem movingFamily (z : A → F) (hz : Function.Injective z) (e : A ⊕ Unit → ℕ) :
    ∃ p : States 1 e → F[X], ∀ s ∉ Set.range z,
      Prices.evalFamily (fun i => Level 1 (e i)) p s = sphereTensor (Sum.elim z (fun _ => s)) e := by
  let a : A ⊕ Unit → Fin 2 → F := Sum.elim (fun i => ![0, z i]) (fun _ => ![1, 0])
  refine ⟨fun v => correlatorPoly a (X : F[X]) 1 (inputs v), fun s hs => ?_⟩
  let t := Sum.elim z (fun _ : Unit => s)
  have he (i) : position (a i) s 1 = t i := by cases i <;> simp [a, position, t]
  have hi : Function.Injective t := by
    rintro (i|⟨⟩) (j|⟨⟩) h
    · exact congrArg Sum.inl (hz h)
    · exact (hs ⟨i, h⟩).elim
    · exact (hs ⟨j, h.symm⟩).elim
    · rfl
  have hd := regular_denominator a s (by simpa only [he] using hi)
  let c := denominator (directions a) s 1 ^ ((∑ i, e i) / 2)
  have hc : c ≠ 0 := pow_ne_zero _ hd
  have eqn (v : States 1 e) :
      (correlatorPoly a (X : F[X]) 1 (inputs v)).eval s = c * sphereForm t e v := by
    have h := correlator_map (aeval s) a (X : F[X]) 1 (inputs v)
    simp only [aeval_X, map_one, correlator_specialize _ _ _ hd, he, weight_inputs] at h
    simpa [c, sphereForm] using h
  refine le_antisymm (scalar_le _ _ _ c eqn) (scalar_le _ _ _ c⁻¹ fun v => ?_)
  change sphereForm t e v = c⁻¹ * (correlatorPoly a (X : F[X]) 1 (inputs v)).eval s
  rw [eqn, inv_mul_cancel_left₀ hc]

theorem BoundedForms.weighted (h : BoundedForms F) (sync : Prices.SharedPrice F) :
    WeightedExtension F := by
  intro A _ _ _ f hf z hz B t ht he M
  let I := {e : A ⊕ Unit → ℕ // ∀ i, e i ≤ M}
  let X (e : I) (i) := Level 1 (e.1 i)
  let p (e : I) := ((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t i * (e.1 i : ℝ))
  choose P hP using fun i : I => movingFamily z hz i.1
  obtain ⟨g, hg, hext, hbound⟩ := sync A I f hf (univ.image z) X P p (by
    intro s hs w T hT
    have hs' : s ∉ Set.range z := by simpa using hs
    have hh := h A f hf z hz B t ht he s hs' M
      (w.map Subtype.val) (by
        intro e he
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
        exact v.2) T
    simp only [List.map_map, Function.comp_def] at hh
    apply hh
    simpa only [X, hP _ s hs'] using hT)
  refine ⟨g, hg, hext, fun s hs e he => ?_⟩
  have eq := hP ⟨e, he⟩ s hs
  change Prices.evalFamily (X ⟨e, he⟩) (P ⟨e, he⟩) s = sphereTensor _ e at eq
  rw [← eq]
  exact hbound ⟨e, he⟩ s (by simpa using hs)

theorem BoundedForms.extension (h : BoundedForms F) (sync : Prices.SharedPrice F) :
    BoundedExtension F := (h.weighted sync).uniform

end Unification.OmegaNetworks.Routing
end
