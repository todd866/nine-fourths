import Mathlib

/-!
# S³ Closure No-Go, Part 1: Spin(4) Character Theory on Weight Multisets

Combinatorial representation theory of `SU(2)` and `Spin(4) = SU(2) × SU(2)`, done on finite
multisets of weights. All statements hold for **all** spins; nothing is checked case by case.

Conventions: a spin `j ∈ ½ℕ` is stored doubled, `n = 2j : ℕ`. The `SU(2)` module `V_j` has the
doubled weights `n, n-2, …, -n` (`wts n`). A `Spin(4)` type `(a, b)` is stored as
`(2a, 2b) : ℕ × ℕ`, with weights `wts (2a) ×ˢ wts (2b)` in `ℤ × ℤ`.

Characters are weight multisets; the operations are the honest ones:
- tensor product: sums over all pairs (`tensor`);
- `Λ²`: sums over 2-element sub-multisets (`alt2`, via `Multiset.powersetCard 2`);
- `S²`: `Λ²` plus the doubled weights (`sym2`).

Main results:
- `count_type_eq`, `chT_injective`, `chT4_injective`: a type decomposition is determined by its
  character (highest-weight peeling).
- `clebsch_gordan`: `V_m ⊗ V_n = ⊕_k V_{m+n-2k}`, `k ≤ min m n`.
- `alt2_wts`, `sym2_wts`: `Λ²V_n` and `S²V_n` (spins `J ≤ n` with `n - J` odd, resp. even).
- `alt2_box`, `sym2_box`: `Λ²(A ⊠ B) = Λ²A ⊠ S²B + S²A ⊠ Λ²B` and
  `S²(A ⊠ B) = S²A ⊠ S²B + Λ²A ⊠ Λ²B` for **all** weight multisets `A, B`.
- `parity_rule`: for every `(a, b)`, the type `(J₁, J₂)` of `V_{a,b} ⊗ V_{a,b}` lies in `S²` iff
  `J₁ + J₂ ≡ 2a + 2b (mod 2)`, and in `Λ²` otherwise; each type occurs once
  (`parity_rule_unique` states it for any type multiset with the right character).

Text proof: `turbulence-ninefourths/docs/S3_NOGO_PROOF.md`, §4. The record domain of the
application is S³ (a 3D record); "3D" names the record domain, not the system.
-/

namespace Unification.S3Closure

open Multiset

/-! ### Generic operations on weight multisets -/

section Generic

variable {M : Type*}

/-- Character of a tensor product: all pairwise sums of weights. -/
def tensor [Add M] (s t : Multiset M) : Multiset M := (s ×ˢ t).map (fun p => p.1 + p.2)

/-- Character of `Λ²`: sums over the 2-element sub-multisets. -/
def alt2 [AddCommMonoid M] (s : Multiset M) : Multiset M := (s.powersetCard 2).map Multiset.sum

/-- Character of `S²`: `Λ²` plus the doubled weights. -/
def sym2 [AddCommMonoid M] (s : Multiset M) : Multiset M := alt2 s + s.map (fun x => x + x)

theorem tensor_zero_left [Add M] (t : Multiset M) : tensor 0 t = 0 := by simp [tensor]

theorem tensor_zero_right [Add M] (s : Multiset M) : tensor s 0 = 0 := by simp [tensor]

theorem tensor_cons_left [Add M] (a : M) (s t : Multiset M) :
    tensor (a ::ₘ s) t = t.map (fun y => a + y) + tensor s t := by
  simp [tensor, cons_product, map_add, map_map]

theorem tensor_cons_right [Add M] (b : M) (s t : Multiset M) :
    tensor s (b ::ₘ t) = s.map (fun x => x + b) + tensor s t := by
  simp [tensor, product_cons, map_add, map_map]

theorem tensor_add_left [Add M] (s s' t : Multiset M) :
    tensor (s + s') t = tensor s t + tensor s' t := by
  simp [tensor, add_product, map_add]

theorem tensor_add_right [Add M] (s t t' : Multiset M) :
    tensor s (t + t') = tensor s t + tensor s t' := by
  simp [tensor, product_add, map_add]

theorem tensor_comm [AddCommMonoid M] (s t : Multiset M) : tensor s t = tensor t s := by
  induction s using Multiset.induction_on with
  | empty => simp [tensor_zero_left, tensor_zero_right]
  | cons a s ih =>
    rw [tensor_cons_left, tensor_cons_right, ih]
    congr 1
    exact map_congr rfl fun y _ => add_comm a y

theorem alt2_zero [AddCommMonoid M] : alt2 (0 : Multiset M) = 0 := by
  unfold alt2
  rw [powersetCard_eq_empty 2 (by simp), map_zero]

theorem alt2_cons [AddCommMonoid M] (a : M) (s : Multiset M) :
    alt2 (a ::ₘ s) = alt2 s + s.map (fun x => a + x) := by
  simp [alt2, powersetCard_cons, powersetCard_one, map_add, map_map]

theorem sym2_zero [AddCommMonoid M] : sym2 (0 : Multiset M) = 0 := by
  simp [sym2, alt2_zero]

theorem sym2_cons [AddCommMonoid M] (a : M) (s : Multiset M) :
    sym2 (a ::ₘ s) = sym2 s + s.map (fun x => a + x) + {a + a} := by
  simp only [sym2, alt2_cons, map_cons]
  rw [← singleton_add]
  abel

/-- `Λ²(A ⊕ B) = Λ²A ⊕ A ⊗ B ⊕ Λ²B`. -/
theorem alt2_add [AddCommMonoid M] (s t : Multiset M) :
    alt2 (s + t) = alt2 s + alt2 t + tensor s t := by
  induction s using Multiset.induction_on with
  | empty => simp [alt2_zero, tensor_zero_left]
  | cons a s ih =>
    rw [cons_add, alt2_cons, ih, alt2_cons, tensor_cons_left, map_add]
    abel

/-- `S²(A ⊕ B) = S²A ⊕ A ⊗ B ⊕ S²B`. -/
theorem sym2_add [AddCommMonoid M] (s t : Multiset M) :
    sym2 (s + t) = sym2 s + sym2 t + tensor s t := by
  simp only [sym2, alt2_add, map_add]
  abel

/-- `V ⊗ V = Λ²V ⊕ S²V`, on characters. -/
theorem tensor_self [AddCommMonoid M] (s : Multiset M) : tensor s s = alt2 s + sym2 s := by
  induction s using Multiset.induction_on with
  | empty => simp [tensor_zero_left, alt2_zero, sym2_zero]
  | cons a s ih =>
    rw [tensor_cons_left, map_cons, tensor_cons_right, ih, alt2_cons, sym2_cons]
    have : s.map (fun x => x + a) = s.map (fun x => a + x) :=
      map_congr rfl fun x _ => add_comm x a
    rw [this, ← singleton_add]
    abel

end Generic

/-! ### `Λ²` and `S²` of an external tensor product -/

section Box

variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

omit [AddCommMonoid A] [AddCommMonoid B] in
theorem singleton_product' (a : A) (t : Multiset B) :
    ({a} : Multiset A) ×ˢ t = t.map (Prod.mk a) := by
  rw [← cons_zero, cons_product, zero_product, add_zero]

theorem alt2_map_mk (a : A) (t : Multiset B) :
    alt2 (t.map (Prod.mk a)) = (alt2 t).map (Prod.mk (a + a)) := by
  induction t using Multiset.induction_on with
  | empty => simp [alt2_zero]
  | cons y t ih =>
    rw [map_cons, alt2_cons, ih, alt2_cons, map_add, map_map, map_map]
    rfl

theorem tensor_map_mk_map_mk (a x : A) (t u : Multiset B) :
    tensor (t.map (Prod.mk a)) (u.map (Prod.mk x)) = (tensor t u).map (Prod.mk (a + x)) := by
  induction t using Multiset.induction_on with
  | empty => simp [tensor_zero_left]
  | cons y t ih =>
    rw [map_cons, tensor_cons_left, ih, tensor_cons_left, map_add, map_map, map_map]
    rfl

theorem tensor_map_mk_product (a : A) (t : Multiset B) (s : Multiset A) (u : Multiset B) :
    tensor (t.map (Prod.mk a)) (s ×ˢ u) = (s.map (fun x => a + x)) ×ˢ tensor t u := by
  induction s using Multiset.induction_on with
  | empty => simp [tensor_zero_right]
  | cons x s ih =>
    rw [cons_product, tensor_add_right, ih, tensor_map_mk_map_mk, map_cons, cons_product]

/-- Character identity behind `Λ²(A ⊠ B) = Λ²A ⊠ S²B ⊕ S²A ⊠ Λ²B`, for all weight multisets. -/
theorem alt2_box (s : Multiset A) (t : Multiset B) :
    alt2 (s ×ˢ t) = alt2 s ×ˢ sym2 t + sym2 s ×ˢ alt2 t := by
  induction s using Multiset.induction_on with
  | empty => simp [alt2_zero, sym2_zero]
  | cons a s ih =>
    rw [cons_product, alt2_add, ih, alt2_map_mk, tensor_map_mk_product, tensor_self,
      alt2_cons, sym2_cons, add_product, add_product, add_product, product_add,
      singleton_product']
    abel

/-- The tensor square of an external tensor product. -/
theorem tensor_box (s s' : Multiset A) (t t' : Multiset B) :
    tensor (s ×ˢ t) (s' ×ˢ t') = tensor s s' ×ˢ tensor t t' := by
  induction s using Multiset.induction_on with
  | empty => simp [tensor_zero_left]
  | cons a s ih =>
    rw [cons_product, tensor_add_left, ih, tensor_map_mk_product, tensor_cons_left,
      add_product]

/-- Character identity behind `S²(A ⊠ B) = S²A ⊠ S²B ⊕ Λ²A ⊠ Λ²B`, for all weight multisets. -/
theorem sym2_box (s : Multiset A) (t : Multiset B) :
    sym2 (s ×ˢ t) = sym2 s ×ˢ sym2 t + alt2 s ×ˢ alt2 t := by
  have h := tensor_self (s ×ˢ t)
  rw [tensor_box, tensor_self, tensor_self, alt2_box, add_product, product_add,
    product_add] at h
  have h' : alt2 s ×ˢ sym2 t + sym2 s ×ˢ alt2 t + sym2 (s ×ˢ t) =
      alt2 s ×ˢ sym2 t + sym2 s ×ˢ alt2 t + (sym2 s ×ˢ sym2 t + alt2 s ×ˢ alt2 t) := by
    rw [← h]
    abel
  exact add_left_cancel h'

end Box

/-! ### `SU(2)` weights -/

/-- Doubled weights `n, n - 2, …, -n` of the `SU(2)` module of doubled spin `n` (dimension
`n + 1`). -/
def wts (n : ℕ) : Multiset ℤ :=
  (Multiset.range (n + 1)).map (fun k : ℕ => (n : ℤ) - 2 * (k : ℤ))

theorem mem_wts {n : ℕ} {x : ℤ} :
    x ∈ wts n ↔ -(n : ℤ) ≤ x ∧ x ≤ n ∧ ((n : ℤ) - x) % 2 = 0 := by
  simp only [wts, mem_map, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨((n : ℤ) - x).toNat / 2, by omega, by omega⟩

theorem nodup_wts (n : ℕ) : (wts n).Nodup :=
  (nodup_range _).map fun a b h => by simp at h; omega

theorem count_wts (n : ℕ) (x : ℤ) :
    count x (wts n) = if -(n : ℤ) ≤ x ∧ x ≤ n ∧ ((n : ℤ) - x) % 2 = 0 then 1 else 0 := by
  rw [count_eq_of_nodup (nodup_wts n)]
  simp only [mem_wts]

theorem card_wts (n : ℕ) : card (wts n) = n + 1 := by simp [wts]

theorem count_map_add (s : Multiset ℤ) (c x : ℤ) :
    count x (s.map (fun y => y + c)) = count (x - c) s := by
  have h := count_map_eq_count' (fun y => y + c) s (add_left_injective c) (x - c)
  simpa using h

theorem count_map_add' (s : Multiset ℤ) (c x : ℤ) :
    count x (s.map (fun y => c + y)) = count (x - c) s := by
  have : s.map (fun y => c + y) = s.map (fun y => y + c) := map_congr rfl fun y _ => add_comm c y
  rw [this, count_map_add]

theorem wts_add_two (n : ℕ) : wts (n + 2) = ((n : ℤ) + 2) ::ₘ (-(n : ℤ) - 2) ::ₘ wts n := by
  ext x
  simp only [count_cons, count_wts]
  push_cast
  split_ifs <;> omega

theorem wts_zero : wts 0 = {0} := by decide

theorem wts_one : wts 1 = 1 ::ₘ {-1} := by decide

/-- Two shifted copies of `wts m`, shifted by `±s` with `s ≤ m`, are `wts (m+s) + wts (m-s)`. -/
theorem shift_pair_le {m s : ℕ} (h : s ≤ m) :
    (wts m).map (fun y : ℤ => y + (s : ℤ)) + (wts m).map (fun y : ℤ => y + -(s : ℤ)) =
      wts (m + s) + wts (m - s) := by
  ext x
  simp only [count_add, count_map_add, count_wts]
  push_cast [h]
  split_ifs <;> omega

/-- Shifting `wts m` by `±(m + 2)` and adding the weight `0` gives `wts (2m + 2)`. -/
theorem shift_pair_alt (m : ℕ) :
    (wts m).map (fun y => y + ((m : ℤ) + 2)) + (wts m).map (fun y => y + (-(m : ℤ) - 2)) +
      {0} = wts (2 * m + 2) := by
  ext x
  simp only [count_add, count_map_add, count_wts, count_singleton]
  push_cast
  split_ifs <;> omega

/-! ### Type decompositions and their characters -/

/-- Character of a sum of `SU(2)` types (doubled spins). -/
def chT (S : Multiset ℕ) : Multiset ℤ := S.bind wts

theorem chT_zero : chT 0 = 0 := by simp [chT]

theorem chT_cons (n : ℕ) (S : Multiset ℕ) : chT (n ::ₘ S) = wts n + chT S := by
  simp [chT]

theorem chT_add (S S' : Multiset ℕ) : chT (S + S') = chT S + chT S' := by
  simp [chT]

theorem card_chT (S : Multiset ℕ) : card (chT S) = (S.map (· + 1)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [chT_zero]
  | cons n S ih => simp [chT_cons, ih, card_wts]

/-- Highest-weight peeling: the multiplicity of the type `w` is the multiplicity of the weight
`w` minus that of `w + 2`. -/
theorem count_type_eq (S : Multiset ℕ) (w : ℕ) :
    (count w S : ℤ) = count (w : ℤ) (chT S) - count ((w : ℤ) + 2) (chT S) := by
  induction S using Multiset.induction_on with
  | empty => simp [chT_zero]
  | cons n S ih =>
    rw [chT_cons, count_add, count_add, count_cons]
    push_cast
    rw [ih, count_wts, count_wts]
    split_ifs <;> omega

/-- A type decomposition is determined by its character. -/
theorem chT_injective {S S' : Multiset ℕ} (h : chT S = chT S') : S = S' := by
  ext w
  have h1 := count_type_eq S w
  have h2 := count_type_eq S' w
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

/-! ### Clebsch–Gordan -/

/-- Clebsch–Gordan types of `V_m ⊗ V_n` (doubled): `m + n - 2k` for `k ≤ min m n`. -/
def cgT (m n : ℕ) : Multiset ℕ := (Multiset.range (min m n + 1)).map (fun k => m + n - 2 * k)

theorem mem_cgT {m n j : ℕ} :
    j ∈ cgT m n ↔ n ≤ m + j ∧ m ≤ n + j ∧ j ≤ m + n ∧ (m + n + j) % 2 = 0 := by
  simp only [cgT, mem_map, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(m + n - j) / 2, by omega, by omega⟩

theorem nodup_cgT (m n : ℕ) : (cgT m n).Nodup :=
  (nodup_range _).map_on fun a ha b hb h => by
    simp only [mem_range] at ha hb
    omega

theorem cgT_comm (m n : ℕ) : cgT m n = cgT n m := by
  simp [cgT, min_comm, add_comm]

theorem cgT_add_two {m n : ℕ} (h : n + 2 ≤ m) :
    cgT m (n + 2) = (m + (n + 2)) ::ₘ (m - (n + 2)) ::ₘ cgT m n := by
  rw [Nodup.ext (nodup_cgT _ _)]
  · intro j
    simp only [mem_cons, mem_cgT]
    omega
  · refine nodup_cons.2 ⟨?_, nodup_cons.2 ⟨?_, nodup_cgT _ _⟩⟩
    · simp only [mem_cons, mem_cgT]
      omega
    · simp only [mem_cgT]
      omega

theorem clebsch_gordan_le : ∀ n m : ℕ, n ≤ m → tensor (wts m) (wts n) = chT (cgT m n)
  | 0, m, _ => by
    rw [wts_zero, ← cons_zero, tensor_cons_right, tensor_zero_right]
    simp [cgT, chT]
  | 1, m, h => by
    rw [wts_one, ← cons_zero, tensor_cons_right, tensor_cons_right, tensor_zero_right]
    have hs := shift_pair_le (m := m) (s := 1) h
    push_cast at hs
    have hc : cgT m 1 = (m + 1) ::ₘ {m - 1} := by
      rw [Nodup.ext (nodup_cgT _ _)]
      · intro j
        simp only [mem_cons, mem_singleton, mem_cgT]
        omega
      · refine nodup_cons.2 ⟨?_, nodup_singleton _⟩
        simp only [mem_singleton]
        omega
    rw [hc, ← cons_zero, chT_cons, chT_cons, chT_zero, add_zero, add_zero, ← hs]
  | n + 2, m, h => by
    rw [wts_add_two, tensor_cons_right, tensor_cons_right, clebsch_gordan_le n m (by omega),
      cgT_add_two h, chT_cons, chT_cons, ← add_assoc, ← add_assoc]
    congr 1
    have hs := shift_pair_le (m := m) (s := n + 2) h
    push_cast at hs
    rw [← hs]
    congr 1
    exact map_congr rfl fun y _ => by ring

/-- **Clebsch–Gordan** for all doubled spins `m, n`: `V_m ⊗ V_n = ⊕_{k ≤ min m n} V_{m+n-2k}`. -/
theorem clebsch_gordan (m n : ℕ) : tensor (wts m) (wts n) = chT (cgT m n) := by
  rcases le_total n m with h | h
  · exact clebsch_gordan_le n m h
  · rw [tensor_comm, cgT_comm]
    exact clebsch_gordan_le m n h

/-! ### `Λ²` and `S²` of `V_n` -/

/-- Doubled types of `Λ²V_n`: spins `J ≤ n` with `n - J` odd. -/
def alt2T1 (n : ℕ) : Multiset ℕ :=
  ((Multiset.range (n + 1)).filter (fun J => (n - J) % 2 = 1)).map (2 * ·)

/-- Doubled types of `S²V_n`: spins `J ≤ n` with `n - J` even. -/
def sym2T1 (n : ℕ) : Multiset ℕ :=
  ((Multiset.range (n + 1)).filter (fun J => (n - J) % 2 = 0)).map (2 * ·)

theorem mem_alt2T1 {n x : ℕ} : x ∈ alt2T1 n ↔ ∃ J, J ≤ n ∧ (n - J) % 2 = 1 ∧ x = 2 * J := by
  simp only [alt2T1, mem_map, mem_filter, mem_range]
  constructor
  · rintro ⟨J, ⟨h1, h2⟩, rfl⟩
    exact ⟨J, by omega, h2, rfl⟩
  · rintro ⟨J, h1, h2, rfl⟩
    exact ⟨J, ⟨by omega, h2⟩, rfl⟩

theorem mem_sym2T1 {n x : ℕ} : x ∈ sym2T1 n ↔ ∃ J, J ≤ n ∧ (n - J) % 2 = 0 ∧ x = 2 * J := by
  simp only [sym2T1, mem_map, mem_filter, mem_range]
  constructor
  · rintro ⟨J, ⟨h1, h2⟩, rfl⟩
    exact ⟨J, by omega, h2, rfl⟩
  · rintro ⟨J, h1, h2, rfl⟩
    exact ⟨J, ⟨by omega, h2⟩, rfl⟩

theorem nodup_alt2T1 (n : ℕ) : (alt2T1 n).Nodup :=
  ((nodup_range _).filter _).map fun a b h => by simp at h; omega

theorem nodup_sym2T1 (n : ℕ) : (sym2T1 n).Nodup :=
  ((nodup_range _).filter _).map fun a b h => by simp at h; omega

theorem alt2T1_add_two (n : ℕ) : alt2T1 (n + 2) = (2 * n + 2) ::ₘ alt2T1 n := by
  rw [Nodup.ext (nodup_alt2T1 _)]
  · intro x
    simp only [mem_cons, mem_alt2T1]
    constructor
    · rintro ⟨J, h1, h2, rfl⟩
      by_cases hJ : J = n + 1
      · left; omega
      · right; exact ⟨J, by omega, by omega, rfl⟩
    · rintro (rfl | ⟨J, h1, h2, rfl⟩)
      · exact ⟨n + 1, by omega, by omega, by omega⟩
      · exact ⟨J, by omega, by omega, rfl⟩
  · refine nodup_cons.2 ⟨?_, nodup_alt2T1 _⟩
    simp only [mem_alt2T1]
    omega

theorem sym2T1_add_two (n : ℕ) : sym2T1 (n + 2) = (2 * n + 4) ::ₘ sym2T1 n := by
  rw [Nodup.ext (nodup_sym2T1 _)]
  · intro x
    simp only [mem_cons, mem_sym2T1]
    constructor
    · rintro ⟨J, h1, h2, rfl⟩
      by_cases hJ : J = n + 2
      · left; omega
      · right; exact ⟨J, by omega, by omega, rfl⟩
    · rintro (rfl | ⟨J, h1, h2, rfl⟩)
      · exact ⟨n + 2, by omega, by omega, by omega⟩
      · exact ⟨J, by omega, by omega, rfl⟩
  · refine nodup_cons.2 ⟨?_, nodup_sym2T1 _⟩
    simp only [mem_sym2T1]
    omega

/-- The doubled weights `0, ±(2n+4)` together with two shifted copies make `wts (2n+4)`. -/
theorem shift_pair_sym (m : ℕ) :
    (wts m).map (fun y => y + ((m : ℤ) + 2)) + (wts m).map (fun y => y + (-(m : ℤ) - 2)) +
      {0} + {2 * (m : ℤ) + 4} + {-2 * (m : ℤ) - 4} = wts (2 * m + 4) := by
  ext x
  simp only [count_add, count_map_add, count_wts, count_singleton]
  push_cast
  split_ifs <;> omega

/-- **`Λ²V_n`** for every doubled spin `n`: the spins `J ≤ n` with `n - J` odd, each once. -/
theorem alt2_wts : ∀ n : ℕ, alt2 (wts n) = chT (alt2T1 n)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [wts_add_two, alt2_cons, alt2_cons, alt2_wts n, alt2T1_add_two, chT_cons, map_cons,
      ← shift_pair_alt n]
    have e1 : (wts n).map (fun x => -(n : ℤ) - 2 + x) =
        (wts n).map (fun y => y + (-(n : ℤ) - 2)) := map_congr rfl fun y _ => add_comm _ _
    have e2 : (wts n).map (fun x => (n : ℤ) + 2 + x) =
        (wts n).map (fun y => y + ((n : ℤ) + 2)) := map_congr rfl fun y _ => add_comm _ _
    rw [e1, e2, ← singleton_add]
    have e3 : (n : ℤ) + 2 + (-(n : ℤ) - 2) = 0 := by ring
    rw [e3]
    abel

/-- **`S²V_n`** for every doubled spin `n`: the spins `J ≤ n` with `n - J` even, each once. -/
theorem sym2_wts : ∀ n : ℕ, sym2 (wts n) = chT (sym2T1 n)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [wts_add_two, sym2_cons, sym2_cons, sym2_wts n, sym2T1_add_two, chT_cons, map_cons,
      ← shift_pair_sym n]
    have e1 : (wts n).map (fun x => -(n : ℤ) - 2 + x) =
        (wts n).map (fun y => y + (-(n : ℤ) - 2)) := map_congr rfl fun y _ => add_comm _ _
    have e2 : (wts n).map (fun x => (n : ℤ) + 2 + x) =
        (wts n).map (fun y => y + ((n : ℤ) + 2)) := map_congr rfl fun y _ => add_comm _ _
    rw [e1, e2, ← singleton_add]
    have e3 : (n : ℤ) + 2 + (-(n : ℤ) - 2) = 0 := by ring
    have e4 : -(n : ℤ) - 2 + (-(n : ℤ) - 2) = -2 * (n : ℤ) - 4 := by ring
    have e5 : (n : ℤ) + 2 + ((n : ℤ) + 2) = 2 * (n : ℤ) + 4 := by ring
    rw [e3, e4, e5]
    abel

/-- The `SU(2)` parity rule: the type `2J` of `V_n ⊗ V_n` lies in `S²V_n` iff `J ≤ n` and
`J ≡ n (mod 2)` (i.e. `J ≡ 2a`, with `n = 2a`), and in `Λ²V_n` iff `J ≤ n` and `J ≢ n`. -/
theorem su2_parity (n J : ℕ) :
    (2 * J ∈ sym2T1 n ↔ J ≤ n ∧ J % 2 = n % 2) ∧
      (2 * J ∈ alt2T1 n ↔ J ≤ n ∧ J % 2 ≠ n % 2) := by
  simp only [mem_sym2T1, mem_alt2T1]
  constructor <;> constructor
  · rintro ⟨K, h1, h2, h3⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨J, h1, by omega, rfl⟩
  · rintro ⟨K, h1, h2, h3⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨J, h1, by omega, rfl⟩

/-! ### `Spin(4)` types -/

/-- Weights of the `Spin(4)` type `τ = (2a, 2b)`: `wts (2a) ×ˢ wts (2b)` in `ℤ × ℤ`. -/
def wts4 (τ : ℕ × ℕ) : Multiset (ℤ × ℤ) := wts τ.1 ×ˢ wts τ.2

/-- Character of a sum of `Spin(4)` types. -/
def chT4 (S : Multiset (ℕ × ℕ)) : Multiset (ℤ × ℤ) := S.bind wts4

theorem chT4_zero : chT4 0 = 0 := by simp [chT4]

theorem chT4_cons (τ : ℕ × ℕ) (S : Multiset (ℕ × ℕ)) : chT4 (τ ::ₘ S) = wts4 τ + chT4 S := by
  simp [chT4]

theorem chT4_add (S S' : Multiset (ℕ × ℕ)) : chT4 (S + S') = chT4 S + chT4 S' := by
  simp [chT4]

theorem count_pair_product (s t : Multiset ℤ) (x y : ℤ) :
    count (x, y) (s ×ˢ t) = count x s * count y t := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [cons_product, count_add, ih, count_cons]
    by_cases h : x = a
    · subst h
      rw [count_map_eq_count' (Prod.mk x) t (Prod.mk_right_injective x)]
      simp [add_mul, add_comm]
    · have h0 : count (x, y) (t.map (Prod.mk a)) = 0 := by
        rw [count_eq_zero]
        simp only [mem_map, not_exists, not_and]
        intro b _ hb
        exact h (congrArg Prod.fst hb).symm
      simp [h0, h]

theorem card_wts4 (τ : ℕ × ℕ) : card (wts4 τ) = (τ.1 + 1) * (τ.2 + 1) := by
  simp [wts4, card_wts]

/-- One-dimensional peeling identity for a single type. -/
theorem type_indicator (n w : ℕ) :
    ((if w = n then 1 else 0 : ℕ) : ℤ) =
      (count (w : ℤ) (wts n) : ℤ) - count ((w : ℤ) + 2) (wts n) := by
  rw [count_wts, count_wts]
  split_ifs <;> push_cast <;> omega

/-- Two-dimensional highest-weight peeling for `Spin(4)` types. -/
theorem count_type4_eq (S : Multiset (ℕ × ℕ)) (w₁ w₂ : ℕ) :
    (count (w₁, w₂) S : ℤ) =
      (count ((w₁ : ℤ), (w₂ : ℤ)) (chT4 S) : ℤ) - count ((w₁ : ℤ) + 2, (w₂ : ℤ)) (chT4 S) -
        count ((w₁ : ℤ), (w₂ : ℤ) + 2) (chT4 S) + count ((w₁ : ℤ) + 2, (w₂ : ℤ) + 2) (chT4 S) := by
  induction S using Multiset.induction_on with
  | empty => simp [chT4_zero]
  | cons τ S ih =>
    rw [chT4_cons, count_cons]
    simp only [count_add, wts4, count_pair_product]
    push_cast
    rw [ih]
    have h1 := type_indicator τ.1 w₁
    have h2 := type_indicator τ.2 w₂
    have key : ((if (w₁, w₂) = τ then 1 else 0 : ℕ) : ℤ) =
        ((if w₁ = τ.1 then 1 else 0 : ℕ) : ℤ) * ((if w₂ = τ.2 then 1 else 0 : ℕ) : ℤ) := by
      obtain ⟨t₁, t₂⟩ := τ
      by_cases e1 : w₁ = t₁ <;> by_cases e2 : w₂ = t₂ <;> simp [e1, e2]
    push_cast at key h1 h2
    rw [key, h1, h2]
    ring

/-- A `Spin(4)` type decomposition is determined by its character. -/
theorem chT4_injective {S S' : Multiset (ℕ × ℕ)} (h : chT4 S = chT4 S') : S = S' := by
  ext ⟨w₁, w₂⟩
  have h1 := count_type4_eq S w₁ w₂
  have h2 := count_type4_eq S' w₁ w₂
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

theorem wts_product_chT (n : ℕ) (B : Multiset ℕ) :
    wts n ×ˢ chT B = chT4 (B.map (Prod.mk n)) := by
  induction B using Multiset.induction_on with
  | empty => simp [chT_zero, chT4_zero]
  | cons b B ih => rw [chT_cons, product_add, ih, map_cons, chT4_cons, wts4]

/-- Characters of external tensor products of type decompositions. -/
theorem chT_product (A B : Multiset ℕ) : chT A ×ˢ chT B = chT4 (A ×ˢ B) := by
  induction A using Multiset.induction_on with
  | empty => simp [chT_zero, chT4_zero]
  | cons a A ih => rw [chT_cons, add_product, ih, wts_product_chT, cons_product, chT4_add]

/-- Doubled `Spin(4)` types of `Λ²V_{a,b}` (`Λ²A ⊠ S²B ⊕ S²A ⊠ Λ²B`). -/
def alt2T4 (τ : ℕ × ℕ) : Multiset (ℕ × ℕ) :=
  alt2T1 τ.1 ×ˢ sym2T1 τ.2 + sym2T1 τ.1 ×ˢ alt2T1 τ.2

/-- Doubled `Spin(4)` types of `S²V_{a,b}` (`S²A ⊠ S²B ⊕ Λ²A ⊠ Λ²B`). -/
def sym2T4 (τ : ℕ × ℕ) : Multiset (ℕ × ℕ) :=
  sym2T1 τ.1 ×ˢ sym2T1 τ.2 + alt2T1 τ.1 ×ˢ alt2T1 τ.2

/-- Clebsch–Gordan types of `V_τ ⊗ V_σ` for `Spin(4)`. -/
def cgT4 (τ σ : ℕ × ℕ) : Multiset (ℕ × ℕ) := cgT τ.1 σ.1 ×ˢ cgT τ.2 σ.2

/-- `Λ²` of every `Spin(4)` type, as a type decomposition. -/
theorem alt2_wts4 (τ : ℕ × ℕ) : alt2 (wts4 τ) = chT4 (alt2T4 τ) := by
  rw [wts4, alt2_box, alt2_wts, sym2_wts, alt2_wts, sym2_wts, chT_product, chT_product, alt2T4,
    chT4_add]

/-- `S²` of every `Spin(4)` type, as a type decomposition. -/
theorem sym2_wts4 (τ : ℕ × ℕ) : sym2 (wts4 τ) = chT4 (sym2T4 τ) := by
  rw [wts4, sym2_box, alt2_wts, sym2_wts, alt2_wts, sym2_wts, chT_product, chT_product, sym2T4,
    chT4_add]

/-- Clebsch–Gordan for `Spin(4)`. -/
theorem clebsch_gordan4 (τ σ : ℕ × ℕ) : tensor (wts4 τ) (wts4 σ) = chT4 (cgT4 τ σ) := by
  rw [wts4, wts4, tensor_box, clebsch_gordan, clebsch_gordan, chT_product, cgT4]

theorem mem_sym2T4 {n₁ n₂ x₁ x₂ : ℕ} :
    (x₁, x₂) ∈ sym2T4 (n₁, n₂) ↔ ∃ J₁ J₂, x₁ = 2 * J₁ ∧ x₂ = 2 * J₂ ∧ J₁ ≤ n₁ ∧ J₂ ≤ n₂ ∧
      (J₁ + J₂) % 2 = (n₁ + n₂) % 2 := by
  simp only [sym2T4, mem_add, mem_product, mem_sym2T1, mem_alt2T1]
  constructor
  · rintro (⟨⟨J₁, h1, h2, rfl⟩, ⟨J₂, h3, h4, rfl⟩⟩ | ⟨⟨J₁, h1, h2, rfl⟩, ⟨J₂, h3, h4, rfl⟩⟩) <;>
      exact ⟨J₁, J₂, rfl, rfl, h1, h3, by omega⟩
  · rintro ⟨J₁, J₂, rfl, rfl, h1, h2, h3⟩
    rcases Nat.mod_two_eq_zero_or_one (n₁ - J₁) with h | h
    · left; exact ⟨⟨J₁, h1, h, rfl⟩, ⟨J₂, h2, by omega, rfl⟩⟩
    · right; exact ⟨⟨J₁, h1, h, rfl⟩, ⟨J₂, h2, by omega, rfl⟩⟩

theorem mem_alt2T4 {n₁ n₂ x₁ x₂ : ℕ} :
    (x₁, x₂) ∈ alt2T4 (n₁, n₂) ↔ ∃ J₁ J₂, x₁ = 2 * J₁ ∧ x₂ = 2 * J₂ ∧ J₁ ≤ n₁ ∧ J₂ ≤ n₂ ∧
      (J₁ + J₂) % 2 ≠ (n₁ + n₂) % 2 := by
  simp only [alt2T4, mem_add, mem_product, mem_sym2T1, mem_alt2T1]
  constructor
  · rintro (⟨⟨J₁, h1, h2, rfl⟩, ⟨J₂, h3, h4, rfl⟩⟩ | ⟨⟨J₁, h1, h2, rfl⟩, ⟨J₂, h3, h4, rfl⟩⟩) <;>
      exact ⟨J₁, J₂, rfl, rfl, h1, h3, by omega⟩
  · rintro ⟨J₁, J₂, rfl, rfl, h1, h2, h3⟩
    rcases Nat.mod_two_eq_zero_or_one (n₁ - J₁) with h | h
    · right; exact ⟨⟨J₁, h1, h, rfl⟩, ⟨J₂, h2, by omega, rfl⟩⟩
    · left; exact ⟨⟨J₁, h1, h, rfl⟩, ⟨J₂, h2, by omega, rfl⟩⟩

theorem disjoint_alt2T1_sym2T1 (m n : ℕ) : Disjoint (alt2T1 m) (sym2T1 n) ∨ m % 2 ≠ n % 2 := by
  by_cases h : m % 2 = n % 2
  · left
    rw [disjoint_left]
    intro x hx hy
    rw [mem_alt2T1] at hx
    rw [mem_sym2T1] at hy
    omega
  · right; exact h

theorem nodup_sym2T4 (τ : ℕ × ℕ) : (sym2T4 τ).Nodup := by
  refine nodup_add.2 ⟨(nodup_sym2T1 _).product (nodup_sym2T1 _),
    (nodup_alt2T1 _).product (nodup_alt2T1 _), ?_⟩
  rw [disjoint_left]
  intro x hx hy
  rw [mem_product, mem_sym2T1] at hx
  rw [mem_product, mem_alt2T1] at hy
  omega

theorem nodup_alt2T4 (τ : ℕ × ℕ) : (alt2T4 τ).Nodup := by
  refine nodup_add.2 ⟨(nodup_alt2T1 _).product (nodup_sym2T1 _),
    (nodup_sym2T1 _).product (nodup_alt2T1 _), ?_⟩
  rw [disjoint_left]
  intro x hx hy
  rw [mem_product, mem_alt2T1] at hx
  rw [mem_product, mem_sym2T1] at hy
  omega

/-- `V_{a,b} ⊗ V_{a,b} = Λ² ⊕ S²` is multiplicity-free, as a type decomposition. -/
theorem tensor_wts4_self (τ : ℕ × ℕ) :
    tensor (wts4 τ) (wts4 τ) = chT4 (alt2T4 τ + sym2T4 τ) ∧ (alt2T4 τ + sym2T4 τ).Nodup := by
  refine ⟨by rw [tensor_self, alt2_wts4, sym2_wts4, chT4_add], ?_⟩
  refine nodup_add.2 ⟨nodup_alt2T4 τ, nodup_sym2T4 τ, ?_⟩
  obtain ⟨n₁, n₂⟩ := τ
  rw [disjoint_left]
  rintro ⟨x₁, x₂⟩ hx hy
  rw [mem_alt2T4] at hx
  rw [mem_sym2T4] at hy
  omega

/-- **Parity rule** for every `Spin(4)` type `(a, b)` (doubled `(n₁, n₂) = (2a, 2b)`): the type
`(J₁, J₂)` (doubled `(2J₁, 2J₂)`) lies in `S²V_{a,b}` iff `J₁ ≤ 2a`, `J₂ ≤ 2b` and
`J₁ + J₂ ≡ 2a + 2b (mod 2)`; it lies in `Λ²V_{a,b}` iff the same bounds hold and the parity
differs. -/
theorem parity_rule (n₁ n₂ J₁ J₂ : ℕ) :
    ((2 * J₁, 2 * J₂) ∈ sym2T4 (n₁, n₂) ↔
        J₁ ≤ n₁ ∧ J₂ ≤ n₂ ∧ (J₁ + J₂) % 2 = (n₁ + n₂) % 2) ∧
      ((2 * J₁, 2 * J₂) ∈ alt2T4 (n₁, n₂) ↔
        J₁ ≤ n₁ ∧ J₂ ≤ n₂ ∧ (J₁ + J₂) % 2 ≠ (n₁ + n₂) % 2) := by
  rw [mem_sym2T4, mem_alt2T4]
  constructor <;> constructor
  · rintro ⟨K₁, K₂, h1, h2, h3, h4, h5⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨J₁, J₂, rfl, rfl, h1, h2, h3⟩
  · rintro ⟨K₁, K₂, h1, h2, h3, h4, h5⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨J₁, J₂, rfl, rfl, h1, h2, h3⟩

/-- **Parity rule, decomposition form.** Any type multiset `S` whose character is the genuine
`S²` (computed from 2-element sub-multisets of weights) of `V_{a,b}` is multiplicity-free and
consists exactly of the types `(J₁, J₂)` with `J₁ ≤ 2a`, `J₂ ≤ 2b`, `J₁ + J₂ ≡ 2a + 2b (mod 2)`;
the same with `Λ²` and the opposite parity. -/
theorem parity_rule_unique (n₁ n₂ : ℕ) (S T : Multiset (ℕ × ℕ))
    (hS : chT4 S = sym2 (wts4 (n₁, n₂))) (hT : chT4 T = alt2 (wts4 (n₁, n₂))) :
    S.Nodup ∧ T.Nodup ∧
      (∀ J₁ J₂, (2 * J₁, 2 * J₂) ∈ S ↔ J₁ ≤ n₁ ∧ J₂ ≤ n₂ ∧ (J₁ + J₂) % 2 = (n₁ + n₂) % 2) ∧
      (∀ J₁ J₂, (2 * J₁, 2 * J₂) ∈ T ↔ J₁ ≤ n₁ ∧ J₂ ≤ n₂ ∧ (J₁ + J₂) % 2 ≠ (n₁ + n₂) % 2) ∧
      (∀ x ∈ S + T, x.1 % 2 = 0 ∧ x.2 % 2 = 0) := by
  rw [sym2_wts4] at hS
  rw [alt2_wts4] at hT
  have eS := chT4_injective hS
  have eT := chT4_injective hT
  subst eS eT
  refine ⟨nodup_sym2T4 _, nodup_alt2T4 _, fun J₁ J₂ => (parity_rule n₁ n₂ J₁ J₂).1,
    fun J₁ J₂ => (parity_rule n₁ n₂ J₁ J₂).2, ?_⟩
  rintro ⟨x₁, x₂⟩ hx
  rcases mem_add.1 hx with hx | hx
  · rw [mem_sym2T4] at hx; omega
  · rw [mem_alt2T4] at hx; omega

end Unification.S3Closure

/-! ### Audit -/
#print axioms Unification.S3Closure.tensor_zero_left
#print axioms Unification.S3Closure.tensor_zero_right
#print axioms Unification.S3Closure.tensor_cons_left
#print axioms Unification.S3Closure.tensor_cons_right
#print axioms Unification.S3Closure.tensor_add_left
#print axioms Unification.S3Closure.tensor_add_right
#print axioms Unification.S3Closure.tensor_comm
#print axioms Unification.S3Closure.alt2_zero
#print axioms Unification.S3Closure.alt2_cons
#print axioms Unification.S3Closure.sym2_zero
#print axioms Unification.S3Closure.sym2_cons
#print axioms Unification.S3Closure.alt2_add
#print axioms Unification.S3Closure.sym2_add
#print axioms Unification.S3Closure.tensor_self
#print axioms Unification.S3Closure.singleton_product'
#print axioms Unification.S3Closure.alt2_map_mk
#print axioms Unification.S3Closure.tensor_map_mk_map_mk
#print axioms Unification.S3Closure.tensor_map_mk_product
#print axioms Unification.S3Closure.alt2_box
#print axioms Unification.S3Closure.tensor_box
#print axioms Unification.S3Closure.sym2_box
#print axioms Unification.S3Closure.mem_wts
#print axioms Unification.S3Closure.nodup_wts
#print axioms Unification.S3Closure.count_wts
#print axioms Unification.S3Closure.card_wts
#print axioms Unification.S3Closure.count_map_add
#print axioms Unification.S3Closure.count_map_add'
#print axioms Unification.S3Closure.wts_add_two
#print axioms Unification.S3Closure.wts_zero
#print axioms Unification.S3Closure.wts_one
#print axioms Unification.S3Closure.shift_pair_le
#print axioms Unification.S3Closure.shift_pair_alt
#print axioms Unification.S3Closure.chT_zero
#print axioms Unification.S3Closure.chT_cons
#print axioms Unification.S3Closure.chT_add
#print axioms Unification.S3Closure.card_chT
#print axioms Unification.S3Closure.count_type_eq
#print axioms Unification.S3Closure.chT_injective
#print axioms Unification.S3Closure.mem_cgT
#print axioms Unification.S3Closure.nodup_cgT
#print axioms Unification.S3Closure.cgT_comm
#print axioms Unification.S3Closure.cgT_add_two
#print axioms Unification.S3Closure.clebsch_gordan_le
#print axioms Unification.S3Closure.clebsch_gordan
#print axioms Unification.S3Closure.mem_alt2T1
#print axioms Unification.S3Closure.mem_sym2T1
#print axioms Unification.S3Closure.nodup_alt2T1
#print axioms Unification.S3Closure.nodup_sym2T1
#print axioms Unification.S3Closure.alt2T1_add_two
#print axioms Unification.S3Closure.sym2T1_add_two
#print axioms Unification.S3Closure.shift_pair_sym
#print axioms Unification.S3Closure.alt2_wts
#print axioms Unification.S3Closure.sym2_wts
#print axioms Unification.S3Closure.su2_parity
#print axioms Unification.S3Closure.chT4_zero
#print axioms Unification.S3Closure.chT4_cons
#print axioms Unification.S3Closure.chT4_add
#print axioms Unification.S3Closure.count_pair_product
#print axioms Unification.S3Closure.card_wts4
#print axioms Unification.S3Closure.type_indicator
#print axioms Unification.S3Closure.count_type4_eq
#print axioms Unification.S3Closure.chT4_injective
#print axioms Unification.S3Closure.wts_product_chT
#print axioms Unification.S3Closure.chT_product
#print axioms Unification.S3Closure.alt2_wts4
#print axioms Unification.S3Closure.sym2_wts4
#print axioms Unification.S3Closure.clebsch_gordan4
#print axioms Unification.S3Closure.mem_sym2T4
#print axioms Unification.S3Closure.mem_alt2T4
#print axioms Unification.S3Closure.disjoint_alt2T1_sym2T1
#print axioms Unification.S3Closure.nodup_sym2T4
#print axioms Unification.S3Closure.nodup_alt2T4
#print axioms Unification.S3Closure.tensor_wts4_self
#print axioms Unification.S3Closure.parity_rule
#print axioms Unification.S3Closure.parity_rule_unique
