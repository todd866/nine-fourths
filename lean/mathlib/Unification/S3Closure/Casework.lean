import Unification.S3Closure.Characters

/-!
# S³ Closure No-Go, Part 2: The Classical Casework and the 2D-Record Contrast

Step (d) of `turbulence-ninefourths/docs/S3_NOGO_PROOF.md` (§5.3), machine-checked for every
module. "2D" and "3D" name the **record domain** (S² and S³), never the system.

A **record type on S³** (`IsA`) is a `Spin(4)` type `(a, b)` with `|a - b| = 1`, stored doubled
as `(2a, 2b)`: these are exactly the types of divergence-free vector fields on S³, each once (text
§1). A type multiset is **admissible** (`Admissible3`) if it is multiplicity-free and every type is
a record type.

Given an `sl₂ ⊕ sl₂`-module `V` (a list of types, the restriction of a defining module), the
adjoint contents of the classical algebras on `V` are, as type decompositions:
- `suT V`: `V ⊗ V` with one trivial type removed (`sl(V)`; `suT_spec`);
- `alt2V V`: `Λ²V` (`so(V)`; `chT4_alt2V`);
- `sym2V V`: `S²V` (`sp(V)`; `chT4_sym2V`).
The bridge lemmas show these are the genuine type decompositions of the characters
`V ⊗ V`, `Λ²V`, `S²V` computed from weights (unique by `chT4_injective`).

Main results (all `V`, no case left to computation except the final finite tables):
- `su_shape`, `so_shape`, `sp_shape`: if the adjoint content is admissible, `V` is empty or a single
  type from a five-element list; `su_bound` (≤ 3), `so_bound` (≤ 36), `sp_bound` (≤ 21).
- `admissible_bound`: every admissible content that is classical (`suT`, `alt2V`, `sym2V` of some
  `V`) or has the dimension of an exceptional algebra has dimension ≤ 248.
- 2D-record contrast: `zeitlin_admissible` (the `su(V_j)` content `V_1 ⊕ ⋯ ⊕ V_{2j}` is admissible
  for S² for every `j`), `s2_unbounded`, `record_dimension_contrast`.
-/

namespace Unification.S3Closure

open Multiset

/-! ### Record types and admissible contents -/

/-- Record type on S³ (doubled): a `Spin(4)` type `(a, b)` with `|a - b| = 1`. -/
def IsA (τ : ℕ × ℕ) : Prop := τ.1 = τ.2 + 2 ∨ τ.2 = τ.1 + 2

instance : DecidablePred IsA := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Dimension of the `Spin(4)` type `τ = (2a, 2b)`: `(2a + 1)(2b + 1)`. -/
def dimT (τ : ℕ × ℕ) : ℕ := (τ.1 + 1) * (τ.2 + 1)

/-- Total dimension of a type multiset. -/
def dimSum (C : Multiset (ℕ × ℕ)) : ℕ := (C.map dimT).sum

/-- Admissible content for a 3D record (S³): multiplicity-free, all types record types. -/
def Admissible3 (C : Multiset (ℕ × ℕ)) : Prop := C.Nodup ∧ ∀ τ ∈ C, IsA τ

instance : DecidablePred Admissible3 := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem card_chT4 (S : Multiset (ℕ × ℕ)) : card (chT4 S) = dimSum S := by
  induction S using Multiset.induction_on with
  | empty => simp [chT4_zero, dimSum]
  | cons τ S ih => simp [chT4_cons, ih, card_wts4, dimSum, dimT]

theorem Admissible3.of_le {C D : Multiset (ℕ × ℕ)} (hle : C ≤ D) (h : Admissible3 D) :
    Admissible3 C :=
  ⟨nodup_of_le hle h.1, fun τ hτ => h.2 τ (mem_of_le hle hτ)⟩

/-! ### Adjoint contents of the classical algebras on an `sl₂ ⊕ sl₂`-module -/

/-- Type decomposition of `Λ²V` for `V = ⊕ τᵢ` (list of types). -/
def alt2V : List (ℕ × ℕ) → Multiset (ℕ × ℕ)
  | [] => 0
  | τ :: V => alt2T4 τ + alt2V V + (V : Multiset (ℕ × ℕ)).bind (cgT4 τ)

/-- Type decomposition of `S²V`. -/
def sym2V : List (ℕ × ℕ) → Multiset (ℕ × ℕ)
  | [] => 0
  | τ :: V => sym2T4 τ + sym2V V + (V : Multiset (ℕ × ℕ)).bind (cgT4 τ)

/-- Type decomposition of `V ⊗ W`. -/
def tensorV (V W : List (ℕ × ℕ)) : Multiset (ℕ × ℕ) :=
  (V : Multiset (ℕ × ℕ)).bind fun τ => (W : Multiset (ℕ × ℕ)).bind (cgT4 τ)

/-- Type decomposition of `sl(V) = V ⊗ V* ⊖ ℂ` (`sl₂ ⊕ sl₂`-modules are self-dual). -/
def suT (V : List (ℕ × ℕ)) : Multiset (ℕ × ℕ) := (tensorV V V).erase (0, 0)

theorem chT4_bind_cgT4 (τ : ℕ × ℕ) (W : Multiset (ℕ × ℕ)) :
    chT4 (W.bind (cgT4 τ)) = tensor (wts4 τ) (chT4 W) := by
  induction W using Multiset.induction_on with
  | empty => simp [chT4_zero, tensor_zero_right]
  | cons σ W ih =>
    rw [cons_bind, chT4_add, ih, ← clebsch_gordan4, chT4_cons, tensor_add_right]

/-- `alt2V V` is the type decomposition of the genuine `Λ²` character of `V`. -/
theorem chT4_alt2V (V : List (ℕ × ℕ)) : chT4 (alt2V V) = alt2 (chT4 (V : Multiset (ℕ × ℕ))) := by
  induction V with
  | nil => simp [alt2V, chT4_zero, alt2_zero]
  | cons τ V ih =>
    rw [alt2V, ← cons_coe, chT4_cons, alt2_add, chT4_add, chT4_add, ih, alt2_wts4,
      chT4_bind_cgT4]

/-- `sym2V V` is the type decomposition of the genuine `S²` character of `V`. -/
theorem chT4_sym2V (V : List (ℕ × ℕ)) : chT4 (sym2V V) = sym2 (chT4 (V : Multiset (ℕ × ℕ))) := by
  induction V with
  | nil => simp [sym2V, chT4_zero, sym2_zero]
  | cons τ V ih =>
    rw [sym2V, ← cons_coe, chT4_cons, sym2_add, chT4_add, chT4_add, ih, sym2_wts4,
      chT4_bind_cgT4]

/-- `tensorV V W` is the type decomposition of the character of `V ⊗ W`. -/
theorem chT4_tensorV (V W : List (ℕ × ℕ)) :
    chT4 (tensorV V W) = tensor (chT4 (V : Multiset (ℕ × ℕ))) (chT4 (W : Multiset (ℕ × ℕ))) := by
  induction V with
  | nil => simp [tensorV, chT4_zero, tensor_zero_left]
  | cons τ V ih =>
    rw [tensorV, ← cons_coe, cons_bind, chT4_add, chT4_bind_cgT4, ← tensorV, ih, chT4_cons,
      tensor_add_left]

theorem zero_mem_cgT_self (m : ℕ) : 0 ∈ cgT m m := by
  rw [mem_cgT]; omega

theorem zero_mem_cgT4_self (τ : ℕ × ℕ) : ((0, 0) : ℕ × ℕ) ∈ cgT4 τ τ :=
  mem_product.2 ⟨zero_mem_cgT_self _, zero_mem_cgT_self _⟩

theorem cgT4_le_tensorV {τ : ℕ × ℕ} {V : List (ℕ × ℕ)} (h : τ ∈ V) : cgT4 τ τ ≤ tensorV V V := by
  unfold tensorV
  obtain ⟨s, hs⟩ := exists_cons_of_mem (mem_coe.2 h)
  rw [hs, cons_bind, cons_bind]
  exact (le_add_right _ _).trans (le_add_right _ _)

/-- `suT V` is the type decomposition of `sl(V)`: adding back one trivial type gives `V ⊗ V`. -/
theorem suT_spec {V : List (ℕ × ℕ)} (hV : V ≠ []) :
    (0, 0) ::ₘ suT V = tensorV V V ∧
      chT4 ((0, 0) ::ₘ suT V) = tensor (chT4 (V : Multiset (ℕ × ℕ))) (chT4 (V : Multiset (ℕ × ℕ))) := by
  obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil V hV
  have h0 : ((0, 0) : ℕ × ℕ) ∈ tensorV V V := mem_of_le (cgT4_le_tensorV hτ) (zero_mem_cgT4_self τ)
  have e : (0, 0) ::ₘ suT V = tensorV V V := cons_erase h0
  exact ⟨e, by rw [e, chT4_tensorV]⟩

/-! ### Local constraints on a single summand -/

/-- The five summands allowed by the orthogonal casework (doubled): `(0,0), (1,0), (0,1), (½,½),
(1,1)` in spin units. -/
def soList : List (ℕ × ℕ) := [(0, 0), (2, 0), (0, 2), (1, 1), (2, 2)]

/-- The four summands allowed by the symplectic casework: `(½,0), (0,½), (½,1), (1,½)`. -/
def spList : List (ℕ × ℕ) := [(1, 0), (0, 1), (1, 2), (2, 1)]

/-- The summands allowed by the unitary casework: `(0,0), (½,0), (0,½)`. -/
def suList : List (ℕ × ℕ) := [(0, 0), (1, 0), (0, 1)]

theorem so_local (m n : ℕ) (h : ∀ σ ∈ alt2T4 (m, n), IsA σ) : (m, n) ∈ soList := by
  have A : ∀ J₁ J₂, J₁ ≤ m → J₂ ≤ n → (J₁ + J₂) % 2 ≠ (m + n) % 2 → IsA (2 * J₁, 2 * J₂) :=
    fun J₁ J₂ h1 h2 h3 => h _ ((parity_rule m n J₁ J₂).2.2 ⟨h1, h2, h3⟩)
  have w1 : 1 ≤ m → IsA (2 * (m - 1), 2 * n) := fun hm => A _ _ (by omega) le_rfl (by omega)
  have w2 : 1 ≤ n → IsA (2 * m, 2 * (n - 1)) := fun hn => A _ _ le_rfl (by omega) (by omega)
  have w3 : 3 ≤ m → IsA (2 * (m - 3), 2 * n) := fun hm => A _ _ (by omega) le_rfl (by omega)
  simp only [IsA] at w1 w2 w3
  have key : (m = 0 ∧ n = 0) ∨ (m = 2 ∧ n = 0) ∨ (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) ∨
      (m = 2 ∧ n = 2) := by
    rcases Nat.eq_zero_or_pos m with hm | hm <;> rcases Nat.eq_zero_or_pos n with hn | hn
    · omega
    · have := w2 hn; omega
    · have := w1 hm; omega
    · have h1 := w1 hm
      have h2 := w2 hn
      by_cases h3 : 3 ≤ m
      · have := w3 h3; omega
      · omega
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem sp_local (m n : ℕ) (h : ∀ σ ∈ sym2T4 (m, n), IsA σ) : (m, n) ∈ spList := by
  have A : ∀ J₁ J₂, J₁ ≤ m → J₂ ≤ n → (J₁ + J₂) % 2 = (m + n) % 2 → IsA (2 * J₁, 2 * J₂) :=
    fun J₁ J₂ h1 h2 h3 => h _ ((parity_rule m n J₁ J₂).1.2 ⟨h1, h2, h3⟩)
  have w0 : IsA (2 * m, 2 * n) := A _ _ le_rfl le_rfl rfl
  have w1 : 2 ≤ m → IsA (2 * (m - 2), 2 * n) := fun hm => A _ _ (by omega) le_rfl (by omega)
  have w2 : 2 ≤ n → IsA (2 * m, 2 * (n - 2)) := fun hn => A _ _ le_rfl (by omega) (by omega)
  simp only [IsA] at w0 w1 w2
  have key : (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1) := by
    by_cases hm : 2 ≤ m <;> by_cases hn : 2 ≤ n
    · have := w1 hm; have := w2 hn; omega
    · have := w1 hm; omega
    · have := w2 hn; omega
    · omega
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem su_local (m n : ℕ) (h : ∀ σ ∈ (cgT4 (m, n) (m, n)).erase (0, 0), IsA σ) :
    (m, n) ∈ suList := by
  have mem : ∀ x y, x ∈ cgT m m → y ∈ cgT n n → (x, y) ≠ (0, 0) → IsA (x, y) := by
    intro x y hx hy hne
    exact h _ (mem_erase_of_ne hne |>.2 (mem_product.2 ⟨hx, hy⟩))
  have c1 : 2 * m ∈ cgT m m := by rw [mem_cgT]; omega
  have c2 : 2 * n ∈ cgT n n := by rw [mem_cgT]; omega
  have w1 : 1 ≤ m → IsA (2 * m, 0) := fun hm =>
    mem _ _ c1 (zero_mem_cgT_self n) (by intro e; simp at e; omega)
  have w2 : 1 ≤ n → IsA (0, 2 * n) := fun hn =>
    mem _ _ (zero_mem_cgT_self m) c2 (by intro e; simp at e; omega)
  have w3 : 1 ≤ m → 1 ≤ n → IsA (2 * m, 2 * n) := fun hm _ =>
    mem _ _ c1 c2 (by intro e; simp at e; omega)
  simp only [IsA] at w1 w2 w3
  have key : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) := by
    rcases Nat.eq_zero_or_pos m with hm | hm <;> rcases Nat.eq_zero_or_pos n with hn | hn
    · omega
    · have := w2 hn; omega
    · have := w1 hm; omega
    · have := w1 hm; have := w2 hn; have := w3 hm hn; omega
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-! ### Pairs of summands (finite tables) -/

theorem so_pairs : ∀ τ ∈ soList, ∀ σ ∈ soList,
    ¬ Admissible3 (alt2T4 τ + alt2T4 σ + cgT4 τ σ) := by decide

theorem sp_pairs : ∀ τ ∈ spList, ∀ σ ∈ spList,
    ¬ Admissible3 (sym2T4 τ + sym2T4 σ + cgT4 τ σ) := by decide

/-! ### Shapes and bounds -/

theorem alt2V_pair_le (τ σ : ℕ × ℕ) (W : List (ℕ × ℕ)) :
    alt2T4 τ + alt2T4 σ + cgT4 τ σ ≤ alt2V (τ :: σ :: W) := by
  have e : alt2V (τ :: σ :: W) = (alt2T4 τ + alt2T4 σ + cgT4 τ σ) +
      (alt2V W + (W : Multiset (ℕ × ℕ)).bind (cgT4 σ) + (W : Multiset (ℕ × ℕ)).bind (cgT4 τ)) := by
    simp only [alt2V, ← cons_coe, cons_bind]
    abel
  rw [e]
  exact le_add_right _ _

theorem sym2V_pair_le (τ σ : ℕ × ℕ) (W : List (ℕ × ℕ)) :
    sym2T4 τ + sym2T4 σ + cgT4 τ σ ≤ sym2V (τ :: σ :: W) := by
  have e : sym2V (τ :: σ :: W) = (sym2T4 τ + sym2T4 σ + cgT4 τ σ) +
      (sym2V W + (W : Multiset (ℕ × ℕ)).bind (cgT4 σ) + (W : Multiset (ℕ × ℕ)).bind (cgT4 τ)) := by
    simp only [sym2V, ← cons_coe, cons_bind]
    abel
  rw [e]
  exact le_add_right _ _

theorem alt2T4_le_alt2V (τ : ℕ × ℕ) (V : List (ℕ × ℕ)) : alt2T4 τ ≤ alt2V (τ :: V) :=
  (le_add_right _ _).trans (le_add_right _ _)

theorem sym2T4_le_sym2V (τ : ℕ × ℕ) (V : List (ℕ × ℕ)) : sym2T4 τ ≤ sym2V (τ :: V) :=
  (le_add_right _ _).trans (le_add_right _ _)

/-- **Orthogonal casework.** If `Λ²V` is admissible, `V` is empty or one type from `soList`:
`so(V)` is `0`, `so(3)`, `so(4)` or `so(9)`. -/
theorem so_shape (V : List (ℕ × ℕ)) (h : Admissible3 (alt2V V)) :
    V = [] ∨ ∃ τ ∈ soList, V = [τ] := by
  match V, h with
  | [], _ => exact Or.inl rfl
  | [τ], h =>
    refine Or.inr ⟨τ, ?_, rfl⟩
    obtain ⟨m, n⟩ := τ
    exact so_local m n fun σ hσ => (h.of_le (alt2T4_le_alt2V _ [])).2 σ hσ
  | τ :: σ :: W, h =>
    exfalso
    have hτ : τ ∈ soList := by
      obtain ⟨m, n⟩ := τ
      exact so_local m n fun x hx => (h.of_le (alt2T4_le_alt2V _ _)).2 x hx
    have hσ : σ ∈ soList := by
      obtain ⟨m, n⟩ := σ
      refine so_local m n fun x hx => h.2 x (mem_of_le (alt2V_pair_le _ _ W) ?_)
      exact mem_add.2 (Or.inl (mem_add.2 (Or.inr hx)))
    exact so_pairs τ hτ σ hσ (h.of_le (alt2V_pair_le τ σ W))

/-- **Symplectic casework.** If `S²V` is admissible, `V` is empty or one type from `spList`:
`sp(V)` is `0`, `sp(2) = su(2)` or `sp(6)`. -/
theorem sp_shape (V : List (ℕ × ℕ)) (h : Admissible3 (sym2V V)) :
    V = [] ∨ ∃ τ ∈ spList, V = [τ] := by
  match V, h with
  | [], _ => exact Or.inl rfl
  | [τ], h =>
    refine Or.inr ⟨τ, ?_, rfl⟩
    obtain ⟨m, n⟩ := τ
    exact sp_local m n fun σ hσ => (h.of_le (sym2T4_le_sym2V _ [])).2 σ hσ
  | τ :: σ :: W, h =>
    exfalso
    have hτ : τ ∈ spList := by
      obtain ⟨m, n⟩ := τ
      exact sp_local m n fun x hx => (h.of_le (sym2T4_le_sym2V _ _)).2 x hx
    have hσ : σ ∈ spList := by
      obtain ⟨m, n⟩ := σ
      refine sp_local m n fun x hx => h.2 x (mem_of_le (sym2V_pair_le _ _ W) ?_)
      exact mem_add.2 (Or.inl (mem_add.2 (Or.inr hx)))
    exact sp_pairs τ hτ σ hσ (h.of_le (sym2V_pair_le τ σ W))

/-- **Unitary casework.** If `sl(V)` is admissible, `V` is empty or one type from `suList`:
`su(V)` is `0` or `su(2)`. Two or more summands leave a trivial type. -/
theorem su_shape (V : List (ℕ × ℕ)) (h : Admissible3 (suT V)) :
    V = [] ∨ ∃ τ ∈ suList, V = [τ] := by
  match V, h with
  | [], _ => exact Or.inl rfl
  | [τ], h =>
    refine Or.inr ⟨τ, ?_, rfl⟩
    obtain ⟨m, n⟩ := τ
    refine su_local m n fun σ hσ => h.2 σ ?_
    simpa [suT, tensorV] using hσ
  | τ :: σ :: W, h =>
    exfalso
    have hle : cgT4 τ τ + cgT4 σ σ ≤ tensorV (τ :: σ :: W) (τ :: σ :: W) := by
      have e : tensorV (τ :: σ :: W) (τ :: σ :: W) = (cgT4 τ τ + cgT4 σ σ) +
          (cgT4 τ σ + (W : Multiset (ℕ × ℕ)).bind (cgT4 τ) + cgT4 σ τ +
            (W : Multiset (ℕ × ℕ)).bind (cgT4 σ) +
            (W : Multiset (ℕ × ℕ)).bind fun x => (τ :: σ :: W : Multiset (ℕ × ℕ)).bind (cgT4 x)) := by
        simp only [tensorV, ← cons_coe, cons_bind]
        abel
      rw [e]
      exact le_add_right _ _
    have h2 : 2 ≤ count ((0, 0) : ℕ × ℕ) (tensorV (τ :: σ :: W) (τ :: σ :: W)) := by
      have c := count_le_of_le ((0, 0) : ℕ × ℕ) hle
      rw [count_add] at c
      have a1 := count_pos.2 (zero_mem_cgT4_self τ)
      have a2 := count_pos.2 (zero_mem_cgT4_self σ)
      omega
    have hmem : ((0, 0) : ℕ × ℕ) ∈ suT (τ :: σ :: W) := by
      rw [← count_pos, suT, count_erase_self]
      omega
    have := h.2 _ hmem
    simp [IsA] at this

/-- Dimensions in the orthogonal table: `so(1)`, `so(3)`, `so(3)`, `so(4)`, `so(9)`. -/
theorem so_table : soList.map (fun τ => dimSum (alt2V [τ])) = [0, 3, 3, 6, 36] := by decide

/-- Dimensions in the symplectic table: `sp(2)`, `sp(2)`, `sp(6)`, `sp(6)`. -/
theorem sp_table : spList.map (fun τ => dimSum (sym2V [τ])) = [3, 3, 21, 21] := by decide

/-- Dimensions in the unitary table: `su(1) = 0`, `su(2)`, `su(2)`. -/
theorem su_table : suList.map (fun τ => dimSum (suT [τ])) = [0, 3, 3] := by decide

theorem so_bound (V : List (ℕ × ℕ)) (h : Admissible3 (alt2V V)) : dimSum (alt2V V) ≤ 36 := by
  rcases so_shape V h with rfl | ⟨τ, hτ, rfl⟩
  · simp [alt2V, dimSum]
  · have : ∀ τ ∈ soList, dimSum (alt2V [τ]) ≤ 36 := by decide
    exact this τ hτ

theorem sp_bound (V : List (ℕ × ℕ)) (h : Admissible3 (sym2V V)) : dimSum (sym2V V) ≤ 21 := by
  rcases sp_shape V h with rfl | ⟨τ, hτ, rfl⟩
  · simp [sym2V, dimSum]
  · have : ∀ τ ∈ spList, dimSum (sym2V [τ]) ≤ 21 := by decide
    exact this τ hτ

theorem su_bound (V : List (ℕ × ℕ)) (h : Admissible3 (suT V)) : dimSum (suT V) ≤ 3 := by
  rcases su_shape V h with rfl | ⟨τ, hτ, rfl⟩
  · decide
  · have : ∀ τ ∈ suList, dimSum (suT [τ]) ≤ 3 := by decide
    exact this τ hτ

/-- The shape of the adjoint content allowed by the Killing–Cartan list (text §5.3): the
content of `su(V)`, `so(V)` or `sp(V)` for some `sl₂ ⊕ sl₂`-module `V` (the restriction of the
defining module), or the content of an exceptional algebra (`g₂, f₄, e₆, e₇, e₈`), whose total
dimension is one of `14, 52, 78, 133, 248`. The two-`su(2)` case of text §5.1 is `alt2V [(1, 1)]`
(`so(4)`), and the zero algebra is `suT []`. -/
def ClassicalOrExceptional (C : Multiset (ℕ × ℕ)) : Prop :=
  (∃ V : List (ℕ × ℕ), C = suT V) ∨ (∃ V : List (ℕ × ℕ), C = alt2V V) ∨
    (∃ V : List (ℕ × ℕ), C = sym2V V) ∨ dimSum C ∈ ({14, 52, 78, 133, 248} : Finset ℕ)

/-- **Step (d), casework half.** Every admissible content (3D record, S³) of classical or
exceptional shape has dimension at most `248`. -/
theorem admissible_bound {C : Multiset (ℕ × ℕ)} (hA : Admissible3 C)
    (hC : ClassicalOrExceptional C) : dimSum C ≤ 248 := by
  rcases hC with ⟨V, rfl⟩ | ⟨V, rfl⟩ | ⟨V, rfl⟩ | h
  · exact (su_bound V hA).trans (by norm_num)
  · exact (so_bound V hA).trans (by norm_num)
  · exact (sp_bound V hA).trans (by norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega

/-! ### The 2D-record contrast (S²) -/

/-- Record type on S² (doubled spin): an integer spin `ℓ ≥ 1` (`C^∞(S²)₀ = ⊕_{ℓ ≥ 1} V_ℓ`). -/
def IsA2 (n : ℕ) : Prop := n ≠ 0 ∧ n % 2 = 0

/-- Admissible content for a 2D record (S²). -/
def Admissible2 (C : Multiset ℕ) : Prop := C.Nodup ∧ ∀ n ∈ C, IsA2 n

/-- Total dimension of an `SU(2)` type multiset. -/
def dimSum2 (C : Multiset ℕ) : ℕ := (C.map (· + 1)).sum

/-- Type decomposition of `sl(V_n)` (Zeitlin's algebra `su(n + 1)`): `V_n ⊗ V_n` minus the
trivial type. -/
def suT1 (n : ℕ) : Multiset ℕ := (cgT n n).erase 0

theorem suT1_spec (n : ℕ) :
    0 ::ₘ suT1 n = cgT n n ∧ chT (0 ::ₘ suT1 n) = tensor (wts n) (wts n) := by
  have e : 0 ::ₘ suT1 n = cgT n n := cons_erase (zero_mem_cgT_self n)
  exact ⟨e, by rw [e, clebsch_gordan]⟩

theorem card_tensor {M : Type*} [Add M] (s t : Multiset M) :
    card (tensor s t) = card s * card t := by
  simp [tensor]

/-- **Zeitlin passes on S²** (2D record): for every `n`, the content of `su(n + 1)` under the
irreducible `SU(2)` is admissible for S², it contains every spin `1 ≤ ℓ ≤ n`, and its
dimension is `(n + 1)² - 1`. -/
theorem zeitlin_admissible (n : ℕ) :
    Admissible2 (suT1 n) ∧ (∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → 2 * ℓ ∈ suT1 n) ∧
      dimSum2 (suT1 n) = (n + 1) ^ 2 - 1 := by
  have hnd : (cgT n n).Nodup := nodup_cgT n n
  refine ⟨⟨hnd.erase 0, fun x hx => ?_⟩, fun ℓ h1 h2 => ?_, ?_⟩
  · rw [suT1, hnd.mem_erase_iff, mem_cgT] at hx
    exact ⟨hx.1, by omega⟩
  · rw [suT1, hnd.mem_erase_iff, mem_cgT]
    omega
  · have h := congrArg card (suT1_spec n).2
    rw [card_chT, card_tensor, card_wts, map_cons, sum_cons] at h
    simp only [dimSum2]
    rw [sq]
    omega

/-- With a 2D record the admissible contents are unbounded. -/
theorem s2_unbounded (B : ℕ) : ∃ n, Admissible2 (suT1 n) ∧ B < dimSum2 (suT1 n) := by
  refine ⟨B + 1, (zeitlin_admissible _).1, ?_⟩
  rw [(zeitlin_admissible _).2.2]
  have h : B + 2 ≤ (B + 1 + 1) ^ 2 := by nlinarith
  generalize (B + 1 + 1) ^ 2 = t at h ⊢
  omega

/-- With a 3D record (S³) the unitary content is admissible only for `su(2)` (or `0`). -/
theorem s3_su_irreducible (τ : ℕ × ℕ) : Admissible3 (suT [τ]) ↔ τ ∈ suList := by
  constructor
  · intro h
    rcases su_shape [τ] h with h' | ⟨σ, hσ, e⟩
    · exact absurd h' (List.cons_ne_nil _ _)
    · rw [List.cons.inj e |>.1]; exact hσ
  · intro h
    have : ∀ τ ∈ suList, Admissible3 (suT [τ]) := by decide
    exact this τ h

/-- **The argument distinguishes the record dimensions.** With a 3D record (S³) every admissible
classical-or-exceptional content has dimension at most `248`; with a 2D record (S²) Zeitlin's
contents are admissible and of unbounded dimension. -/
theorem record_dimension_contrast :
    (∀ C : Multiset (ℕ × ℕ), Admissible3 C → ClassicalOrExceptional C → dimSum C ≤ 248) ∧
      (∀ B : ℕ, ∃ n, Admissible2 (suT1 n) ∧ B < dimSum2 (suT1 n)) :=
  ⟨fun _ hA hC => admissible_bound hA hC, s2_unbounded⟩

end Unification.S3Closure

/-! ### Audit -/
#print axioms Unification.S3Closure.card_chT4
#print axioms Unification.S3Closure.Admissible3.of_le
#print axioms Unification.S3Closure.chT4_bind_cgT4
#print axioms Unification.S3Closure.chT4_alt2V
#print axioms Unification.S3Closure.chT4_sym2V
#print axioms Unification.S3Closure.chT4_tensorV
#print axioms Unification.S3Closure.zero_mem_cgT_self
#print axioms Unification.S3Closure.zero_mem_cgT4_self
#print axioms Unification.S3Closure.cgT4_le_tensorV
#print axioms Unification.S3Closure.suT_spec
#print axioms Unification.S3Closure.so_local
#print axioms Unification.S3Closure.sp_local
#print axioms Unification.S3Closure.su_local
#print axioms Unification.S3Closure.so_pairs
#print axioms Unification.S3Closure.sp_pairs
#print axioms Unification.S3Closure.alt2V_pair_le
#print axioms Unification.S3Closure.sym2V_pair_le
#print axioms Unification.S3Closure.alt2T4_le_alt2V
#print axioms Unification.S3Closure.sym2T4_le_sym2V
#print axioms Unification.S3Closure.so_shape
#print axioms Unification.S3Closure.sp_shape
#print axioms Unification.S3Closure.su_shape
#print axioms Unification.S3Closure.so_table
#print axioms Unification.S3Closure.sp_table
#print axioms Unification.S3Closure.su_table
#print axioms Unification.S3Closure.so_bound
#print axioms Unification.S3Closure.sp_bound
#print axioms Unification.S3Closure.su_bound
#print axioms Unification.S3Closure.admissible_bound
#print axioms Unification.S3Closure.suT1_spec
#print axioms Unification.S3Closure.card_tensor
#print axioms Unification.S3Closure.zeitlin_admissible
#print axioms Unification.S3Closure.s2_unbounded
#print axioms Unification.S3Closure.s3_su_irreducible
#print axioms Unification.S3Closure.record_dimension_contrast
