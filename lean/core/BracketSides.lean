/-!
  Sides of matrix multiplication inside the matrix commutator: core Lean 4
  formalisation (stdlib only, no Mathlib, no lake, no unproved placeholders,
  no user-declared axioms, no `native_decide`).

  Formalises results from Proposition `prop:bracket` ("The bracket with
  independent arguments", Proposition 16 of the note) and its supporting
  identities (including equation `eq:wedge`), in three sections:

  Section 1 (Proposition `prop:bracket`(a), side `⌈N/2⌉`):
  - General block-diagonal commutator identity for `α(X) = [[X, 0], [0, 0]]`
    on `m + k` indices (in particular, an off-diagonal `(1, 2)` block returns
    the product `X Y`, giving the even-`N` zero-extension construction `N = 2m`).
  - Full odd-`N` construction for every `m ≥ 2` (`N = m + (m - 1) = 2m - 1`):
    `[B(y), B(z)] = y zᵀ - z yᵀ` (`eq:wedge`), the leading `m × m` block of
    `[β(Y), γ'(Z)]` equals `Y Z`, trace identity
    `tr([α(X), β(Y)] γ'(Z)) = tr(X Y Z)`, and explicit linear recovery
    `γ([α(X), β(Y)]) = X Y`.

  Section 2 (Proposition `prop:bracket`(c), upper bounds):
  - Unconditional algebraic core over `Int` and `Rat`: for any bilinear
    restriction `γ([α(X), β(Y)]) = X Y` with `γ(0) = 0`, neither `α(X)` nor
    `β(Y)` can be scalar for nonzero `X` or `Y`, and whenever `α(X) - β(Y)` is
    scalar we have `X Y = 0`.
  - Unconditional dimension bound over `Rat`: any linear restriction of `m × m`
    multiplication into the `N × N` commutator satisfies `m² ≤ N² - 1` (proved
    from scratch via homogeneous linear systems). In particular, at `N = 3` no
    side `m ≥ 3` is possible, so together with Section 1 the largest side at
    `N = 3` is unconditionally and exactly `2`.
  - Counting/dimension core of the two sharper inequalities of `prop:bracket`(c):
    `m² ≤ N² - N` (given the centraliser bound `dim Z(P) ≥ N` and rank-nullity)
    and `2m² - m ⌊m/2⌋ ≤ N² - 1` (given the Grassmann intersection bound in the
    `(N² - 1)`-dimensional quotient by scalars, simultaneous generic max-rank
    attainment `r + s ≤ m`, and Flanders' theorem `dim T ≤ m r`, `dim T ≤ m s`).
    NOTE: Those sharper bounds are WEAKER than the full statement of
    `prop:bracket`(c) in the note because centraliser dimension, Zariski density
    of maximal rank, and Flanders' theorem are taken as explicit hypotheses
    rather than proved from scratch in stdlib.
  - Arithmetic consequences stated in `prop:bracket`: `3m² < 2N²` (the note's
    `m < √(2/3) N`), the small-`N` bounds (`N = 3, 4, 5`), and `m ≤ N - 2` for
    all `N ≥ 6`.

  Section 3 (Proposition `prop:bracket`(b), the family `N = 2k + p`, `k ≥ p³`):
  - Arithmetic budget core: `p ≥ 1` and `k ≥ p³` guarantee `p ≤ k`, room for
    all `p³` triple indices inside `Fin k`, `2m = N + p`, compatibility with
    both upper bounds of part (c), strict improvement over `⌈N/2⌉` whenever
    `p ≥ 2`, and the milestone `N = 18 → m = 10 > 9` at `(p, k) = (2, 8)`.
  - Full constructive proof of `prop:bracket`(b) for every `p ≥ 1`, `k ≥ p³`:
    the explicit matrices `L, R` satisfy `L R = D₀ B₀`, the leading `m × m`
    block of `[β(Y), η(Z)]` equals `Y Z`, `tr([α(X), β(Y)] η(Z)) = tr(X Y Z)`,
    and the trace-dual linear map `γ(M)` satisfies `γ([α(X), β(Y)]) = X Y`.
-/

namespace BracketSides

/-! ## Core finite sums and integer matrices -/

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun j => f j.succ)

/-- Congruence for `finSum`. -/
private theorem finSum_congr (n : Nat) (f g : Fin n → Int) (h : ∀ j, f j = g j) :
    finSum n f = finSum n g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- If every summand vanishes, `finSum` vanishes. -/
private theorem finSum_eq_zero (n : Nat) (f : Fin n → Int) (h : ∀ j, f j = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih (fun j => f j.succ) (fun j => h j.succ), h 0, Int.add_zero]

/-- `finSum` distributes over pointwise addition. -/
private theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun j => f j + g j) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, finSum, finSum, ih (fun j => f j.succ) (fun j => g j.succ)]
    omega

/-- `finSum` distributes over pointwise subtraction. -/
private theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun j => f j - g j) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, finSum, finSum, ih (fun j => f j.succ) (fun j => g j.succ)]
    omega

/-- Left scalar multiplication pulls out of `finSum`. -/
private theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun j => c * f j) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, finSum, ih (fun j => f j.succ)]
    grind

/-- Right scalar multiplication pulls out of `finSum`. -/
private theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun j => f j * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, finSum, ih (fun j => f j.succ)]
    grind

/-- Reordering a double `finSum`. -/
private theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_eq_zero n _ (fun _ => rfl)
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.succ j), ← finSum_add]

/-- A `finSum` supported at a single index equals the value at that index. -/
private theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → Int)
    (h : ∀ j : Fin n, j ≠ k → f j = 0) :
    finSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      rw [finSum]
      have htail : finSum n (fun j => f j.succ) = 0 := by
        apply finSum_eq_zero
        intro j
        exact h j.succ (Fin.succ_ne_zero j)
      rw [htail, Int.add_zero]
    | succ k' =>
      rw [finSum]
      have h0 : f 0 = 0 := h 0 (Ne.symm (Fin.succ_ne_zero k'))
      rw [h0, Int.zero_add]
      exact ih k' (fun j => f j.succ) (fun j hj => h j.succ (fun he => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val he)))))

/-- Casting the index bound of `finSum` along an equality `m = n`. -/
private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → Int) (g : Fin n → Int)
    (hf : ∀ i : Fin m, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    finSum m f = finSum n g := by
  subst h
  exact finSum_congr m f g (fun i => hf i)

/-- Splitting a sum over `Fin (a + b)` into the first `a` terms and the remaining `b` terms. -/
private theorem finSum_split (a b : Nat) (f : Fin (a + b) → Int) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, by omega⟩) +
      finSum b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction a with
  | zero =>
    have h0 : finSum (0 + b) f = finSum b (fun j => f ⟨0 + j.val, by omega⟩) :=
      finSum_cast (Nat.zero_add b) f _ (fun i => by congr 1; exact Fin.ext (by simp))
    rw [h0, finSum, Int.zero_add]
  | succ a ih =>
    have hstep :
        finSum (a + 1 + b) f =
          f ⟨0, by omega⟩ + finSum (a + b) (fun j => f ⟨j.val + 1, by omega⟩) := by
      have hcast : finSum (a + 1 + b) f =
          finSum ((a + b) + 1) (fun j => f ⟨j.val, by omega⟩) :=
        finSum_cast (by omega) f _ (fun i => rfl)
      rw [hcast, finSum]
      congr 1
    rw [hstep, ih (fun j => f ⟨j.val + 1, by omega⟩), finSum]
    have h0 : f ⟨0, by omega⟩ = f ⟨(0 : Fin (a + 1)).val, by omega⟩ := rfl
    have h1 : finSum a (fun i => f ⟨i.val + 1, by omega⟩) =
        finSum a (fun i => f ⟨i.succ.val, by omega⟩) :=
      finSum_congr a _ _ (fun _ => rfl)
    have h2 : finSum b (fun j => f ⟨a + j.val + 1, by omega⟩) =
        finSum b (fun j => f ⟨a + 1 + j.val, by omega⟩) := by
      apply finSum_congr; intro j
      congr 1
      apply Fin.ext
      dsimp only
      omega
    rw [h0, h1, h2]
    omega

/-- Splitting off the last term of a sum over `Fin (n + 1)`. -/
private theorem finSum_snoc (n : Nat) (f : Fin (n + 1) → Int) :
    finSum (n + 1) f = finSum n (fun i => f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩ := by
  have h := finSum_split n 1 f
  rw [h, finSum, finSum, Int.add_zero]
  congr 1

/-- A sum over `Fin n` supported inside a contiguous window `[a, a + p)` equals the sum over `Fin p`. -/
private theorem finSum_window {n a p : Nat} (hap : a + p ≤ n) (f : Fin n → Int)
    (hzero : ∀ j : Fin n, j.val < a ∨ a + p ≤ j.val → f j = 0) :
    finSum n f = finSum p (fun t => f ⟨a + t.val, by omega⟩) := by
  let g : Fin (a + p + (n - (a + p))) → Int := fun j => f ⟨j.val, by omega⟩
  have hfg : finSum n f = finSum (a + p + (n - (a + p))) g :=
    finSum_cast (by omega) f g (fun _ => rfl)
  rw [hfg, finSum_split (a + p) (n - (a + p)) g]
  have htail : finSum (n - (a + p)) (fun j => g ⟨a + p + j.val, by omega⟩) = 0 := by
    apply finSum_eq_zero; intro j
    exact hzero ⟨a + p + j.val, by omega⟩ (Or.inr (by dsimp only; omega))
  rw [htail, Int.add_zero, finSum_split a p (fun i => g ⟨i.val, by omega⟩)]
  have hhead : finSum a (fun i => g ⟨i.val, by omega⟩) = 0 := by
    apply finSum_eq_zero; intro i
    exact hzero ⟨i.val, by omega⟩ (Or.inl i.isLt)
  rw [hhead, Int.zero_add]

/-- `n × n` integer matrices. -/
abbrev Matrix (n : Nat) := Fin n → Fin n → Int

namespace Matrix

/-- Zero matrix. -/
def zero {n : Nat} : Matrix n := fun _ _ => 0

/-- Identity matrix. -/
def id {n : Nat} : Matrix n := fun i j => if i = j then 1 else 0

/-- Scalar matrix `c · I_n`. -/
def scalar {n : Nat} (c : Int) : Matrix n := fun i j => if i = j then c else 0

/-- Matrix unit `E_{a, b}` with `1` at `(a, b)` and `0` elsewhere. -/
def unit {n : Nat} (a b : Fin n) : Matrix n := fun i j => if i = a ∧ j = b then 1 else 0

/-- Entrywise addition. -/
def add {n : Nat} (A B : Matrix n) : Matrix n := fun i j => A i j + B i j

/-- Entrywise subtraction. -/
def sub {n : Nat} (A B : Matrix n) : Matrix n := fun i j => A i j - B i j

/-- Entrywise scalar multiplication. -/
def smul {n : Nat} (c : Int) (A : Matrix n) : Matrix n := fun i j => c * A i j

/-- Matrix product. -/
def mul {n : Nat} (A B : Matrix n) : Matrix n :=
  fun i j => finSum n (fun k => A i k * B k j)

/-- Matrix commutator `[A, B] = A B - B A`. -/
def comm {n : Nat} (A B : Matrix n) : Matrix n :=
  fun i j => A.mul B i j - B.mul A i j

/-- Trace of an `n × n` integer matrix. -/
def trace {n : Nat} (A : Matrix n) : Int :=
  finSum n (fun i => A i i)

/-- Associativity of matrix multiplication. -/
theorem mul_assoc {n : Nat} (A B C : Matrix n) (i j : Fin n) :
    (A.mul B).mul C i j = A.mul (B.mul C) i j := by
  unfold mul
  calc
    finSum n (fun k => finSum n (fun t => A i t * B t k) * C k j)
        = finSum n (fun k => finSum n (fun t => (A i t * B t k) * C k j)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum n (fun t => finSum n (fun k => (A i t * B t k) * C k j)) :=
          finSum_swap n n _
    _ = finSum n (fun t => finSum n (fun k => A i t * (B t k * C k j))) := by
          apply finSum_congr; intro t; apply finSum_congr; intro k; exact Int.mul_assoc _ _ _
    _ = finSum n (fun t => A i t * finSum n (fun k => B t k * C k j)) := by
          apply finSum_congr; intro t; rw [finSum_mul_left]

/-- Left identity for matrix multiplication. -/
theorem id_mul {n : Nat} (A : Matrix n) (i j : Fin n) :
    (Matrix.id.mul A) i j = A i j := by
  unfold mul id
  rw [finSum_single i]
  · simp
  · intro k hk
    have hne : i ≠ k := Ne.symm hk
    simp [hne]

/-- Right identity for matrix multiplication. -/
theorem mul_id {n : Nat} (A : Matrix n) (i j : Fin n) :
    (A.mul Matrix.id) i j = A i j := by
  unfold mul id
  rw [finSum_single j]
  · simp
  · intro k hk
    simp [hk]

/-- Trace of `A B` equals trace of `B A`. -/
theorem trace_mul_comm {n : Nat} (A B : Matrix n) :
    (A.mul B).trace = (B.mul A).trace := by
  unfold trace mul
  rw [finSum_swap n n (fun i k => A i k * B k i)]
  apply finSum_congr; intro k
  apply finSum_congr; intro i
  exact Int.mul_comm (A i k) (B k i)

/-- Trace of `A * E_{j, i}` extracts entry `(i, j)` of `A`. -/
theorem trace_mul_unit {n : Nat} (A : Matrix n) (i j : Fin n) :
    (A.mul (Matrix.unit j i)).trace = A i j := by
  unfold trace mul unit
  rw [finSum_single i]
  · rw [finSum_single j]
    · simp
    · intro k hk; simp [hk]
  · intro r hr
    apply finSum_eq_zero
    intro k
    have hne : r ≠ i := hr
    simp [hne]

/-- Trace cyclicity for the commutator: `tr([A, B] C) = tr(A [B, C])`. -/
theorem trace_comm_assoc {n : Nat} (A B C : Matrix n) :
    ((A.comm B).mul C).trace = (A.mul (B.comm C)).trace := by
  have h1 : ((A.comm B).mul C).trace = ((A.mul B).mul C).trace - ((B.mul A).mul C).trace := by
    unfold trace comm mul
    rw [← finSum_sub]
    apply finSum_congr; intro i
    rw [← finSum_sub]
    apply finSum_congr; intro k
    grind
  have h2 : (A.mul (B.comm C)).trace = (A.mul (B.mul C)).trace - (A.mul (C.mul B)).trace := by
    unfold trace comm mul
    rw [← finSum_sub]
    apply finSum_congr; intro i
    rw [← finSum_sub]
    apply finSum_congr; intro k
    grind
  have h3 : ((A.mul B).mul C).trace = (A.mul (B.mul C)).trace := by
    unfold trace
    apply finSum_congr; intro i
    exact mul_assoc A B C i i
  have h4 : ((B.mul A).mul C).trace = (A.mul (C.mul B)).trace := by
    calc
      ((B.mul A).mul C).trace = (C.mul (B.mul A)).trace := trace_mul_comm (B.mul A) C
      _ = ((C.mul B).mul A).trace := by
        unfold trace; apply finSum_congr; intro i; exact (mul_assoc C B A i i).symm
      _ = (A.mul (C.mul B)).trace := trace_mul_comm (C.mul B) A
  rw [h1, h2, h3, h4]

end Matrix

/-! ============================================================================
    Section 1: Block commutator identity and Proposition `prop:bracket`(a)
    ============================================================================

    Covers:
    1. General block-diagonal commutator identity for `α(X) = [[X, 0], [0, 0]]`
       on `m + k` indices (in particular, a matrix carrying one off-diagonal
       block `Y` in `(1, 2)` yields `[α(X), B]` with `(1, 2)` block `X Y`,
       establishing the even-`N` case `N = 2m` of Proposition `prop:bracket`(a)).
    2. Complete proof of Proposition `prop:bracket`(a) for odd `N = 2m - 1`
       (`m ≥ 2`): `eq:wedge`, leading block of `[β(Y), γ'(Z)]`, trace identity,
       and explicit linear decoder `γ([α(X), β(Y)]) = X Y`.
-/

/-- Block-diagonal embedding `α(X) = [[X, 0], [0, 0]]` into `Matrix (m + k)`. -/
def blockDiag {m k : Nat} (X : Matrix m) : Matrix (m + k) :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Proposition `prop:bracket` (block identity, off-diagonal `(1, 2)` block):
    commuting the block-diagonal matrix `α(X) = [[X, 0], [0, 0]]` with any
    `B : Matrix (m + k)` returns the matrix product of `X` with the `(1, 2)`
    block of `B` in its `(1, 2)` block. -/
theorem blockDiag_comm_topRight {m k : Nat} (X : Matrix m) (B : Matrix (m + k))
    (i : Fin m) (j : Fin k) :
    (blockDiag (k := k) X).comm B ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩ =
      finSum m (fun t => X i t * B ⟨t.val, by omega⟩ ⟨m + j.val, by omega⟩) := by
  have h1 : (blockDiag (k := k) X).mul B ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩ =
      finSum m (fun t => X i t * B ⟨t.val, by omega⟩ ⟨m + j.val, by omega⟩) := by
    unfold Matrix.mul
    rw [finSum_split m k]
    have htail : finSum k (fun u =>
        blockDiag (k := k) X ⟨i.val, by omega⟩ ⟨m + u.val, by omega⟩ *
        B ⟨m + u.val, by omega⟩ ⟨m + j.val, by omega⟩) = 0 := by
      apply finSum_eq_zero; intro u
      have hnot : ¬ (m + u.val < m) := by omega
      simp [blockDiag, i.isLt, hnot]
    rw [htail, Int.add_zero]
    apply finSum_congr; intro t
    simp [blockDiag, i.isLt, t.isLt]
  have h2 : B.mul (blockDiag (k := k) X) ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩ = 0 := by
    unfold Matrix.mul
    apply finSum_eq_zero; intro t
    have hnot : ¬ (m + j.val < m) := by omega
    by_cases ht : t.val < m <;> simp [blockDiag, ht, hnot]
  simp only [Matrix.comm, h1, h2, Int.sub_zero]

/-- Proposition `prop:bracket` (block identity, off-diagonal `(2, 1)` block):
    commuting `α(X) = [[X, 0], [0, 0]]` with `B` gives `- B₂₁ X` in the `(2, 1)` block. -/
theorem blockDiag_comm_botLeft {m k : Nat} (X : Matrix m) (B : Matrix (m + k))
    (i : Fin k) (j : Fin m) :
    (blockDiag (k := k) X).comm B ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩ =
      - finSum m (fun t => B ⟨m + i.val, by omega⟩ ⟨t.val, by omega⟩ * X t j) := by
  have h1 : (blockDiag (k := k) X).mul B ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    unfold Matrix.mul
    apply finSum_eq_zero; intro t
    have hnot : ¬ (m + i.val < m) := by omega
    simp [blockDiag, hnot]
  have h2 : B.mul (blockDiag (k := k) X) ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩ =
      finSum m (fun t => B ⟨m + i.val, by omega⟩ ⟨t.val, by omega⟩ * X t j) := by
    unfold Matrix.mul
    rw [finSum_split m k]
    have htail : finSum k (fun u =>
        B ⟨m + i.val, by omega⟩ ⟨m + u.val, by omega⟩ *
        blockDiag (k := k) X ⟨m + u.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      apply finSum_eq_zero; intro u
      have hnot : ¬ (m + u.val < m) := by omega
      simp [blockDiag, hnot]
    rw [htail, Int.add_zero]
    apply finSum_congr; intro t
    simp [blockDiag, t.isLt, j.isLt]
  simp only [Matrix.comm, h1, h2, Int.zero_sub]

/-- Proposition `prop:bracket` (block identity, leading `(1, 1)` block):
    commuting `α(X) = [[X, 0], [0, 0]]` with `B` gives `[X, B₁₁]` in the `(1, 1)` block. -/
theorem blockDiag_comm_topLeft {m k : Nat} (X : Matrix m) (B : Matrix (m + k))
    (i j : Fin m) :
    (blockDiag (k := k) X).comm B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      X.comm (fun r s => B ⟨r.val, by omega⟩ ⟨s.val, by omega⟩) i j := by
  have h1 : (blockDiag (k := k) X).mul B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      X.mul (fun r s => B ⟨r.val, by omega⟩ ⟨s.val, by omega⟩) i j := by
    unfold Matrix.mul
    rw [finSum_split m k]
    have htail : finSum k (fun u =>
        blockDiag (k := k) X ⟨i.val, by omega⟩ ⟨m + u.val, by omega⟩ *
        B ⟨m + u.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      apply finSum_eq_zero; intro u
      have hnot : ¬ (m + u.val < m) := by omega
      simp [blockDiag, i.isLt, hnot]
    rw [htail, Int.add_zero]
    apply finSum_congr; intro t
    simp [blockDiag, i.isLt, t.isLt]
  have h2 : B.mul (blockDiag (k := k) X) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      Matrix.mul (fun r s : Fin m => B ⟨r.val, by omega⟩ ⟨s.val, by omega⟩) X i j := by
    unfold Matrix.mul
    rw [finSum_split m k]
    have htail : finSum k (fun u =>
        B ⟨i.val, by omega⟩ ⟨m + u.val, by omega⟩ *
        blockDiag (k := k) X ⟨m + u.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      apply finSum_eq_zero; intro u
      have hnot : ¬ (m + u.val < m) := by omega
      simp [blockDiag, hnot]
    rw [htail, Int.add_zero]
    apply finSum_congr; intro t
    simp [blockDiag, t.isLt, j.isLt]
  simp only [Matrix.comm, h1, h2]

/-- Trace of `α(X) M` depends only on the leading `m × m` block of `M`. -/
theorem trace_blockDiag_mul {m k : Nat} (X : Matrix m) (M : Matrix (m + k)) :
    ((blockDiag (k := k) X).mul M).trace =
      (X.mul (fun i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)).trace := by
  unfold Matrix.trace Matrix.mul
  rw [finSum_split m k]
  have hbot : finSum k (fun u => finSum (m + k) (fun t =>
      blockDiag (k := k) X ⟨m + u.val, by omega⟩ t * M t ⟨m + u.val, by omega⟩)) = 0 := by
    apply finSum_eq_zero; intro u
    apply finSum_eq_zero; intro t
    have hnot : ¬ (m + u.val < m) := by omega
    simp [blockDiag, hnot]
  rw [hbot, Int.add_zero]
  apply finSum_congr; intro i
  rw [finSum_split m k]
  have hright : finSum k (fun u =>
      blockDiag (k := k) X ⟨i.val, by omega⟩ ⟨m + u.val, by omega⟩ *
      M ⟨m + u.val, by omega⟩ ⟨i.val, by omega⟩) = 0 := by
    apply finSum_eq_zero; intro u
    have hnot : ¬ (m + u.val < m) := by omega
    simp [blockDiag, i.isLt, hnot]
  rw [hright, Int.add_zero]
  apply finSum_congr; intro t
  simp [blockDiag, i.isLt, t.isLt]

/-- Off-diagonal `(1, 2)` embedding `[[0, Y], [0, 0]]` into `Matrix (m + m)` (even `N = 2m`). -/
def offDiagEven {m : Nat} (Y : Matrix m) : Matrix (m + m) :=
  fun i j =>
    if hi : i.val < m then
      if hj : m ≤ j.val then Y ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩ else 0
    else 0

/-- Proposition `prop:bracket`(a), even `N = 2m` (zero extension):
    the `(1, 2)` block of `[blockDiag X, offDiagEven Y]` equals `X Y`. -/
theorem prop_bracket_a_even {m : Nat} (X Y : Matrix m) (i j : Fin m) :
    (blockDiag (k := m) X).comm (offDiagEven Y) ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩ =
      X.mul Y i j := by
  rw [blockDiag_comm_topRight]
  unfold Matrix.mul
  apply finSum_congr; intro t
  have hge : m ≤ m + j.val := by omega
  have hsub : m + j.val - m = j.val := by omega
  simp [offDiagEven, t.isLt, hge, hsub]

/-! ### Odd `N = 2m - 1` construction of Proposition `prop:bracket`(a) -/

/-- Index `0` in `Fin m` for `0 < m`. -/
def z0 {m : Nat} (hm : 0 < m) : Fin m := ⟨0, hm⟩

/-- The symmetric matrix `B(y) = y eᵀ + e yᵀ - (eᵀ y) e eᵀ` from Proposition `prop:bracket`(a). -/
def Bmat {m : Nat} (hm : 0 < m) (y : Fin m → Int) : Matrix m :=
  fun i j =>
    (if j = z0 hm then y i else 0) +
    (if i = z0 hm then y j else 0) -
    (if i = z0 hm ∧ j = z0 hm then y (z0 hm) else 0)

/-- Integer dot product on `Fin m`. -/
def dot {m : Nat} (y z : Fin m → Int) : Int :=
  finSum m (fun k => y k * z k)

private theorem Bmat_row0 {m : Nat} (hm : 0 < m) (v : Fin m → Int) (k : Fin m) :
    Bmat hm v (z0 hm) k = v k := by
  unfold Bmat
  by_cases hk : k = z0 hm <;> simp [hk] <;> omega

private theorem Bmat_col0 {m : Nat} (hm : 0 < m) (v : Fin m → Int) (k : Fin m) :
    Bmat hm v k (z0 hm) = v k := by
  unfold Bmat
  by_cases hk : k = z0 hm <;> simp [hk] <;> omega

/-- Equation `eq:wedge` in Proposition `prop:bracket`(a):
    `[B(y), B(z)] = y zᵀ - z yᵀ`. -/
theorem Bmat_comm {m : Nat} (hm : 0 < m) (y z : Fin m → Int) (i j : Fin m) :
    (Bmat hm y).comm (Bmat hm z) i j = y i * z j - z i * y j := by
  have hmul (u v : Fin m → Int) :
      (Bmat hm u).mul (Bmat hm v) i j =
        u i * v j + (if i = z0 hm ∧ j = z0 hm then dot u v - u (z0 hm) * v (z0 hm) else 0) := by
    by_cases hij : i = z0 hm ∧ j = z0 hm
    · rw [ite_eq_left hij]
      rcases hij with ⟨rfl, rfl⟩
      have hsum : (Bmat hm u).mul (Bmat hm v) (z0 hm) (z0 hm) = dot u v := by
        unfold Matrix.mul dot
        apply finSum_congr; intro k
        rw [Bmat_row0 hm u k, Bmat_col0 hm v k]
      rw [hsum]; omega
    · rw [ite_eq_right hij, Int.add_zero]
      unfold Matrix.mul
      rw [finSum_single (z0 hm)]
      · rw [Bmat_col0 hm u i, Bmat_row0 hm v j]
      · intro k hk
        by_cases hi : i = z0 hm
        · have hj : j ≠ z0 hm := fun hj => hij ⟨hi, hj⟩
          have hv : Bmat hm v k j = 0 := by unfold Bmat; simp [hk, hj]
          simp [hv]
        · have hu : Bmat hm u i k = 0 := by unfold Bmat; simp [hi, hk]
          simp [hu]
  have hdot : dot z y = dot y z := by
    unfold dot; apply finSum_congr; intro k; exact Int.mul_comm (z k) (y k)
  unfold Matrix.comm
  rw [hmul y z, hmul z y, hdot]
  by_cases hij : i = z0 hm ∧ j = z0 hm
  · rw [ite_eq_left hij, ite_eq_left hij, Int.mul_comm (z (z0 hm)) (y (z0 hm))]
    omega
  · rw [ite_eq_right hij, ite_eq_right hij, Int.add_zero, Int.add_zero]

/-- Embedding `α(X) = [[X, 0], [0, 0]]` for Proposition `prop:bracket`(a) at `N = m + (m - 1)`. -/
def alphaA {m : Nat} (X : Matrix m) : Matrix (m + (m - 1)) :=
  blockDiag (k := m - 1) X

/-- Embedding `β(Y) = [[B(y), Y₁], [f yᵀ, 0]]` for Proposition `prop:bracket`(a), where `y` is
    the last column of `Y` and `Y₁` consists of the first `m - 1` columns. -/
def betaA {m : Nat} (hm : 2 ≤ m) (Y : Matrix m) : Matrix (m + (m - 1)) :=
  let hm0 : 0 < m := by omega
  let y : Fin m → Int := fun r => Y r ⟨m - 1, by omega⟩
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        Bmat hm0 y ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        Y ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
    else
      if hj : j.val < m then
        if i.val = m then y ⟨j.val, hj⟩ else 0
      else 0

/-- Dual embedding `γ'(Z) = [[B(z), -z fᵀ], [Z₁, 0]]` for Proposition `prop:bracket`(a), where
    `zᵀ` is the last row of `Z` and `Z₁` consists of the first `m - 1` rows. -/
def gammaPrimeA {m : Nat} (hm : 2 ≤ m) (Z : Matrix m) : Matrix (m + (m - 1)) :=
  let hm0 : 0 < m := by omega
  let z : Fin m → Int := fun c => Z ⟨m - 1, by omega⟩ c
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        Bmat hm0 z ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        if j.val = m then -z ⟨i.val, hi⟩ else 0
    else
      if hj : j.val < m then
        Z ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩
      else 0

/-- Explicit linear decoder `γ(M)` for Proposition `prop:bracket`(a) at `N = 2m - 1`:
    `[M₁₂ | (M₁₁ + M₁₁ᵀ) e - (eᵀ M₁₁ e) e - (row 0 of M₂₁)ᵀ]`. -/
def gammaA {m : Nat} (hm : 2 ≤ m) (M : Matrix (m + (m - 1))) : Matrix m :=
  fun i j =>
    if hj : j.val < m - 1 then
      M ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩
    else
      M ⟨i.val, by omega⟩ ⟨0, by omega⟩ +
      M ⟨0, by omega⟩ ⟨i.val, by omega⟩ -
      (if i.val = 0 then M ⟨0, by omega⟩ ⟨0, by omega⟩ else 0) -
      M ⟨m, by omega⟩ ⟨i.val, by omega⟩

/-- Proposition `prop:bracket`(a) (leading-block identity):
    for every `m ≥ 2` and `Y, Z : Matrix m`, the leading `m × m` block of
    `[β(Y), γ'(Z)]` equals `Y Z`. -/
theorem prop_bracket_a_leading {m : Nat} (hm : 2 ≤ m) (Y Z : Matrix m) (i j : Fin m) :
    (betaA hm Y).comm (gammaPrimeA hm Z) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      Y.mul Z i j := by
  have hm0 : 0 < m := by omega
  let y : Fin m → Int := fun r => Y r ⟨m - 1, by omega⟩
  let z : Fin m → Int := fun c => Z ⟨m - 1, by omega⟩ c
  have h1 : (betaA hm Y).mul (gammaPrimeA hm Z) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      (Bmat hm0 y).mul (Bmat hm0 z) i j +
        finSum (m - 1) (fun u => Y i ⟨u.val, by omega⟩ * Z ⟨u.val, by omega⟩ j) := by
    unfold Matrix.mul
    rw [finSum_split m (m - 1)]
    congr 1
    · apply finSum_congr; intro t
      simp [betaA, gammaPrimeA, i.isLt, j.isLt, t.isLt, y, z]
    · apply finSum_congr; intro u
      have hnot : ¬ (m + u.val < m) := by omega
      have hsub : m + u.val - m = u.val := by omega
      simp [betaA, gammaPrimeA, i.isLt, j.isLt, hnot, hsub]
  have h2 : (gammaPrimeA hm Z).mul (betaA hm Y) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      (Bmat hm0 z).mul (Bmat hm0 y) i j + (-z i) * y j := by
    unfold Matrix.mul
    rw [finSum_split m (m - 1)]
    congr 1
    · apply finSum_congr; intro t
      simp [betaA, gammaPrimeA, i.isLt, j.isLt, t.isLt, y, z]
    · rw [finSum_single (⟨0, by omega⟩ : Fin (m - 1))]
      · simp [betaA, gammaPrimeA, i.isLt, j.isLt, y, z]
      · intro u hu
        have hu0 : u.val ≠ 0 := fun h0 => hu (Fin.ext h0)
        have hnot : ¬ (m + u.val < m) := by omega
        simp [betaA, gammaPrimeA, i.isLt, j.isLt, hnot, hu0]
  have hmul_split : Y.mul Z i j =
      finSum (m - 1) (fun u => Y i ⟨u.val, by omega⟩ * Z ⟨u.val, by omega⟩ j) + y i * z j := by
    unfold Matrix.mul
    let g : Fin ((m - 1) + 1) → Int := fun t => Y i ⟨t.val, by omega⟩ * Z ⟨t.val, by omega⟩ j
    have heq : finSum m (fun t => Y i t * Z t j) = finSum ((m - 1) + 1) g :=
      finSum_cast (by omega) _ g (fun _ => rfl)
    rw [heq, finSum_snoc]
  have hwedge := Bmat_comm hm0 y z i j
  unfold Matrix.comm at hwedge ⊢
  rw [h1, h2, hmul_split]
  grind

/-- Proposition `prop:bracket`(a) (trace identity):
    for every `m ≥ 2` and `X, Y, Z : Matrix m`,
    `tr([α(X), β(Y)] γ'(Z)) = tr(X (Y Z))`. -/
theorem prop_bracket_a_trace {m : Nat} (hm : 2 ≤ m) (X Y Z : Matrix m) :
    (((alphaA X).comm (betaA hm Y)).mul (gammaPrimeA hm Z)).trace =
      (X.mul (Y.mul Z)).trace := by
  rw [Matrix.trace_comm_assoc, alphaA, trace_blockDiag_mul]
  unfold Matrix.trace Matrix.mul
  apply finSum_congr; intro i
  apply finSum_congr; intro k
  dsimp only
  rw [prop_bracket_a_leading hm Y Z k i]
  rfl

/-- Proposition `prop:bracket`(a) (explicit linear recovery for odd `N = 2m - 1`):
    for every `m ≥ 2` and `X, Y : Matrix m`, `γ([α(X), β(Y)]) = X Y` entrywise. -/
theorem prop_bracket_a_decode {m : Nat} (hm : 2 ≤ m) (X Y : Matrix m) (i j : Fin m) :
    gammaA hm ((alphaA X).comm (betaA hm Y)) i j = X.mul Y i j := by
  have hm0 : 0 < m := by omega
  unfold gammaA
  by_cases hj : j.val < m - 1
  · rw [dite_eq_left hj]
    unfold alphaA
    rw [blockDiag_comm_topRight X (betaA hm Y) i ⟨j.val, hj⟩]
    unfold Matrix.mul
    apply finSum_congr; intro t
    have hnot : ¬ (m + j.val < m) := by omega
    have hsub : m + j.val - m = j.val := by omega
    simp [betaA, t.isLt, hnot, hsub]
  · rw [dite_eq_right hj]
    have hjval : j.val = m - 1 := by omega
    have hjlast : j = ⟨m - 1, by omega⟩ := Fin.ext hjval
    rw [hjlast]
    let y : Fin m → Int := fun r => Y r ⟨m - 1, by omega⟩
    let M : Matrix (m + (m - 1)) := (alphaA X).comm (betaA hm Y)
    have hB11 : (fun r s : Fin m => betaA hm Y ⟨r.val, by omega⟩ ⟨s.val, by omega⟩) = Bmat hm0 y := by
      funext r s
      simp [betaA, r.isLt, s.isLt, y]
    have hM11 (r s : Fin m) :
        M ⟨r.val, by omega⟩ ⟨s.val, by omega⟩ = X.comm (Bmat hm0 y) r s := by
      change (blockDiag (k := m - 1) X).comm (betaA hm Y) ⟨r.val, by omega⟩ ⟨s.val, by omega⟩ = _
      rw [blockDiag_comm_topLeft, hB11]
    have hM21 : M ⟨m, by omega⟩ ⟨i.val, by omega⟩ =
        - finSum m (fun t => y t * X t i) := by
      change (blockDiag (k := m - 1) X).comm (betaA hm Y) ⟨m + 0, by omega⟩ ⟨i.val, by omega⟩ = _
      rw [blockDiag_comm_botLeft X (betaA hm Y) ⟨0, by omega⟩ i]
      congr 1
      apply finSum_congr; intro t
      simp [betaA, t.isLt, y]
    have hXB_col0 (r : Fin m) : X.mul (Bmat hm0 y) r (z0 hm0) = finSum m (fun t => X r t * y t) := by
      unfold Matrix.mul
      apply finSum_congr; intro t
      rw [Bmat_col0 hm0 y t]
    have hBX_row0 (s : Fin m) : (Bmat hm0 y).mul X (z0 hm0) s = finSum m (fun t => y t * X t s) := by
      unfold Matrix.mul
      apply finSum_congr; intro t
      rw [Bmat_row0 hm0 y t]
    have hgoal : X.mul Y i ⟨m - 1, by omega⟩ = finSum m (fun t => X i t * y t) := rfl
    rw [hgoal]
    change M ⟨i.val, by omega⟩ ⟨0, by omega⟩ +
      M ⟨0, by omega⟩ ⟨i.val, by omega⟩ -
      (if i.val = 0 then M ⟨0, by omega⟩ ⟨0, by omega⟩ else 0) -
      M ⟨m, by omega⟩ ⟨i.val, by omega⟩ = _
    rw [hM21]
    by_cases hi0 : i.val = 0
    · have hi : i = z0 hm0 := Fin.ext hi0
      rw [ite_eq_left hi0, hi]
      have h00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = X.comm (Bmat hm0 y) (z0 hm0) (z0 hm0) :=
        hM11 (z0 hm0) (z0 hm0)
      have hz0v : (z0 hm0).val = 0 := rfl
      simp only [hz0v]
      rw [h00]
      unfold Matrix.comm
      rw [hXB_col0 (z0 hm0), hBX_row0 (z0 hm0)]
      omega
    · have hi : i ≠ z0 hm0 := fun he => hi0 (congrArg Fin.val he)
      rw [ite_eq_right hi0]
      have hi_0 := hM11 i (z0 hm0)
      have h0_i := hM11 (z0 hm0) i
      change M ⟨i.val, by omega⟩ ⟨0, by omega⟩ = X.comm (Bmat hm0 y) i (z0 hm0) at hi_0
      change M ⟨0, by omega⟩ ⟨i.val, by omega⟩ = X.comm (Bmat hm0 y) (z0 hm0) i at h0_i
      rw [hi_0, h0_i]
      unfold Matrix.comm
      rw [hXB_col0 i, hBX_row0 i]
      have hBX_i0 : (Bmat hm0 y).mul X i (z0 hm0) = y i * X (z0 hm0) (z0 hm0) := by
        unfold Matrix.mul
        rw [finSum_single (z0 hm0)]
        · rw [Bmat_col0 hm0 y i]
        · intro k hk
          have h0 : Bmat hm0 y i k = 0 := by unfold Bmat; simp [hi, hk]
          simp [h0]
      have hXB_0i : X.mul (Bmat hm0 y) (z0 hm0) i = X (z0 hm0) (z0 hm0) * y i := by
        unfold Matrix.mul
        rw [finSum_single (z0 hm0)]
        · rw [Bmat_row0 hm0 y i]
        · intro k hk
          have h0 : Bmat hm0 y k i = 0 := by unfold Bmat; simp [hk, hi]
          simp [h0]
      rw [hBX_i0, hXB_0i, Int.mul_comm (y i) (X (z0 hm0) (z0 hm0))]
      omega

/-! ============================================================================
    Section 2: Proposition `prop:bracket`(c) — Upper bounds
    ============================================================================

    Part 2A: Unconditional algebraic core of the quotient-by-scalars argument
    over `Int` (and `Rat`): scalar matrices commute with everything, so for any
    bilinear restriction `γ([α(X), β(Y)]) = X Y` with `γ(0) = 0`:
    - `α(X) = c I_N` implies `X = 0` (`α` stays injective modulo scalars),
    - `β(Y) = c I_N` implies `Y = 0` (`β` stays injective modulo scalars),
    - `α(X) - β(Y) = c I_N` implies `X Y = 0`.

    Part 2B: Unconditional rational dimension bound `m² ≤ N² - 1` via
    homogeneous linear systems (proved from scratch in stdlib). In particular,
    at `N = 3`, side `m ≥ 3` is impossible, so together with Section 1 the
    largest side at `N = 3` is unconditionally and exactly `2`.

    Part 2C: Counting/dimension core of the two sharper inequalities in
    `prop:bracket`(c), `m² ≤ N² - N` and `2m² - m ⌊m/2⌋ ≤ N² - 1`, plus all
    arithmetic consequences stated in `prop:bracket` (`3m² < 2N²`, `N = 3, 4, 5`,
    and `m ≤ N - 2` for `N ≥ 6`).
    SCOPE NOTE: In Part 2C, the external linear-algebra inputs used in the note's
    proof — centraliser dimension `dim Z(P) ≥ N`, Grassmann intersection in
    `Mat_N / scalars`, Zariski-open simultaneous maximal rank `r + s ≤ m`, and
    Flanders' theorem `dim T ≤ m r` — are stated as explicit hypotheses. Those
    counting theorems are therefore WEAKER than the full statement of
    `prop:bracket`(c) in the note.
-/

/-- A scalar matrix commutes with every matrix on the left. -/
theorem scalar_comm_left {n : Nat} (c : Int) (W : Matrix n) (i j : Fin n) :
    (Matrix.scalar c).comm W i j = 0 := by
  unfold Matrix.comm Matrix.mul Matrix.scalar
  rw [finSum_single i, finSum_single j]
  · simp [Int.mul_comm]
  · intro k hk; simp [hk]
  · intro k hk; have hne : i ≠ k := Ne.symm hk; simp [hne]

/-- A scalar matrix commutes with every matrix on the right. -/
theorem scalar_comm_right {n : Nat} (W : Matrix n) (c : Int) (i j : Fin n) :
    W.comm (Matrix.scalar c) i j = 0 := by
  unfold Matrix.comm Matrix.mul Matrix.scalar
  rw [finSum_single j, finSum_single i]
  · simp [Int.mul_comm]
  · intro k hk; have hne : i ≠ k := Ne.symm hk; simp [hne]
  · intro k hk; simp [hk]

/-- Proposition `prop:bracket`(c) (algebraic core, injectivity of `α` modulo scalars):
    if `γ([α(X), β(Y)]) = X Y` with `γ(0) = 0`, and `α(X)` is a scalar matrix, then `X = 0`. -/
theorem restriction_alpha_not_scalar {m N : Nat}
    (α β : Matrix m → Matrix N) (γ : Matrix N → Matrix m)
    (hγ0 : ∀ i j, γ Matrix.zero i j = 0)
    (hres : ∀ X Y i j, γ ((α X).comm (β Y)) i j = X.mul Y i j)
    (X : Matrix m) (c : Int) (hscal : α X = Matrix.scalar c) :
    ∀ i j, X i j = 0 := by
  intro i j
  have hcomm : (α X).comm (β Matrix.id) = Matrix.zero := by
    funext r s
    rw [hscal]
    exact scalar_comm_left c (β Matrix.id) r s
  have h1 := hres X Matrix.id i j
  rw [hcomm, hγ0 i j, Matrix.mul_id] at h1
  exact h1.symm

/-- Proposition `prop:bracket`(c) (algebraic core, injectivity of `β` modulo scalars):
    if `γ([α(X), β(Y)]) = X Y` with `γ(0) = 0`, and `β(Y)` is a scalar matrix, then `Y = 0`. -/
theorem restriction_beta_not_scalar {m N : Nat}
    (α β : Matrix m → Matrix N) (γ : Matrix N → Matrix m)
    (hγ0 : ∀ i j, γ Matrix.zero i j = 0)
    (hres : ∀ X Y i j, γ ((α X).comm (β Y)) i j = X.mul Y i j)
    (Y : Matrix m) (c : Int) (hscal : β Y = Matrix.scalar c) :
    ∀ i j, Y i j = 0 := by
  intro i j
  have hcomm : (α Matrix.id).comm (β Y) = Matrix.zero := by
    funext r s
    rw [hscal]
    exact scalar_comm_right (α Matrix.id) c r s
  have h1 := hres Matrix.id Y i j
  rw [hcomm, hγ0 i j, Matrix.id_mul] at h1
  exact h1.symm

/-- Proposition `prop:bracket`(c) (algebraic core, intersection of images modulo scalars):
    if `α(X) - β(Y)` is a scalar matrix `c I_N`, then `[α(X), β(Y)] = 0` and hence `X Y = 0`. -/
theorem restriction_same_class_mul_zero {m N : Nat}
    (α β : Matrix m → Matrix N) (γ : Matrix N → Matrix m)
    (hγ0 : ∀ i j, γ Matrix.zero i j = 0)
    (hres : ∀ X Y i j, γ ((α X).comm (β Y)) i j = X.mul Y i j)
    (X Y : Matrix m) (c : Int)
    (hdiff : ∀ r s, α X r s - β Y r s = Matrix.scalar c r s) :
    ∀ i j, X.mul Y i j = 0 := by
  have hcomm : (α X).comm (β Y) = Matrix.zero := by
    funext r s
    have hα : ∀ u v, α X u v = β Y u v + Matrix.scalar c u v := by
      intro u v; have hd := hdiff u v; omega
    unfold Matrix.comm Matrix.mul Matrix.zero
    have hL : finSum N (fun k => α X r k * β Y k s) =
        finSum N (fun k => β Y r k * β Y k s) +
        finSum N (fun k => Matrix.scalar c r k * β Y k s) := by
      rw [← finSum_add]
      apply finSum_congr; intro k; rw [hα r k]; grind
    have hR : finSum N (fun k => β Y r k * α X k s) =
        finSum N (fun k => β Y r k * β Y k s) +
        finSum N (fun k => β Y r k * Matrix.scalar c k s) := by
      rw [← finSum_add]
      apply finSum_congr; intro k; rw [hα k s]; grind
    have hsc := scalar_comm_left c (β Y) r s
    unfold Matrix.comm Matrix.mul at hsc
    rw [hL, hR]
    omega
  intro i j
  have h1 := hres X Y i j
  rw [hcomm, hγ0 i j] at h1
  exact h1.symm

/-! ### Part 2B: Unconditional rational dimension bound `m² ≤ N² - 1` -/

/-- Finite sum of a `Rat`-valued function over `Fin n`. -/
def finSumQ : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + finSumQ n (fun j => f j.succ)

private theorem finSumQ_congr (n : Nat) (f g : Fin n → Rat) (h : ∀ j, f j = g j) :
    finSumQ n f = finSumQ n g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem finSumQ_eq_zero (n : Nat) (f : Fin n → Rat) (h : ∀ j, f j = 0) :
    finSumQ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumQ, ih _ (fun j => h j.succ), h 0, Rat.add_zero]

private theorem finSumQ_add (n : Nat) (f g : Fin n → Rat) :
    finSumQ n (fun j => f j + g j) = finSumQ n f + finSumQ n g := by
  induction n with
  | zero => simp only [finSumQ]; grind
  | succ n ih => rw [finSumQ, finSumQ, finSumQ, ih]; grind

private theorem finSumQ_mul_left (n : Nat) (c : Rat) (f : Fin n → Rat) :
    finSumQ n (fun j => c * f j) = c * finSumQ n f := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, finSumQ, ih]; grind

private theorem finSumQ_single {n : Nat} (k : Fin n) (f : Fin n → Rat)
    (h : ∀ j : Fin n, j ≠ k → f j = 0) :
    finSumQ n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      rw [finSumQ]
      have htail : finSumQ n (fun j => f j.succ) = 0 :=
        finSumQ_eq_zero n _ (fun j => h j.succ (Fin.succ_ne_zero j))
      rw [htail, Rat.add_zero]
    | succ k' =>
      rw [finSumQ, h 0 (Ne.symm (Fin.succ_ne_zero k')), Rat.zero_add]
      exact ih k' (fun j => f j.succ) (fun j hj => h j.succ (fun he => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val he)))))

private theorem finSumQ_cast {m n : Nat} (h : m = n) (f : Fin m → Rat) (g : Fin n → Rat)
    (hf : ∀ i : Fin m, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    finSumQ m f = finSumQ n g := by
  subst h
  exact finSumQ_congr m f g (fun i => hf i)

private def skipIdx {m : Nat} (p : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private theorem finSumQ_skip_split : ∀ (m : Nat) (p : Fin (m + 1)) (f : Fin (m + 1) → Rat),
    finSumQ (m + 1) f = f p + finSumQ m (fun j => f (skipIdx p j)) := by
  intro m
  induction m with
  | zero =>
    intro p f
    have hp : p = 0 := Fin.ext (by omega)
    rw [hp]; simp [finSumQ]
  | succ m ihm =>
    intro p f
    cases p using Fin.cases with
    | zero =>
      rw [finSumQ]; congr 1
    | succ p' =>
      rw [finSumQ, ihm p' (fun j => f j.succ), finSumQ]
      have h0 : skipIdx p'.succ (0 : Fin (m + 1)) = 0 := Fin.ext (by simp [skipIdx])
      have hsucc : ∀ j : Fin m, skipIdx p'.succ j.succ = (skipIdx p' j).succ := by
        intro j; apply Fin.ext; simp only [skipIdx, Fin.val_succ]
        split <;> split <;> simp_all
      rw [h0]
      have htail : finSumQ m (fun j => f (skipIdx p'.succ j.succ)) =
          finSumQ m (fun j => f (skipIdx p' j).succ) :=
        finSumQ_congr m _ _ (fun j => by rw [hsucc j])
      rw [htail]
      grind

/-- Every homogeneous system of `k` rational linear equations in `k + 1` unknowns has a
    nonzero solution. -/
private theorem homog_system_succ :
    ∀ (k : Nat) (A : Fin k → Fin (k + 1) → Rat),
      ∃ v : Fin (k + 1) → Rat, (∃ j, v j ≠ 0) ∧
        ∀ i : Fin k, finSumQ (k + 1) (fun j => A i j * v j) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 1, ⟨0, by decide⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro A
    by_cases hall0 : ∀ j : Fin (k + 2), A 0 j = 0
    · let A' : Fin k → Fin (k + 1) → Rat :=
        fun i j => A i.succ (skipIdx (Fin.last (k + 1)) j)
      obtain ⟨v', ⟨j0, hj0⟩, hv'⟩ := ih A'
      let v : Fin (k + 2) → Rat := fun x =>
        if h : x.val < k + 1 then v' ⟨x.val, h⟩ else 0
      have hv_last : v (Fin.last (k + 1)) = 0 := by
        dsimp only [v, Fin.last]
        have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
        rw [dite_eq_right hnot]
      have hv_skip : ∀ j : Fin (k + 1), v (skipIdx (Fin.last (k + 1)) j) = v' j := by
        intro j
        have hsk : skipIdx (Fin.last (k + 1)) j = ⟨j.val, by omega⟩ := by
          simp [skipIdx]
        rw [hsk]; dsimp only [v]; rw [dite_eq_left j.isLt]
      refine ⟨v, ⟨skipIdx (Fin.last (k + 1)) j0, by rw [hv_skip]; exact hj0⟩, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact finSumQ_eq_zero _ _ (fun j => by rw [hall0 j]; simp)
      | succ i' =>
        rw [finSumQ_skip_split (k + 1) (Fin.last (k + 1)), hv_last, Rat.mul_zero, Rat.zero_add]
        have heq : finSumQ (k + 1) (fun j =>
            A i'.succ (skipIdx (Fin.last (k + 1)) j) * v (skipIdx (Fin.last (k + 1)) j)) =
            finSumQ (k + 1) (fun j => A' i' j * v' j) :=
          finSumQ_congr _ _ _ (fun j => by rw [hv_skip])
        rw [heq, hv' i']
    · have hex : ∃ p : Fin (k + 2), A 0 p ≠ 0 := by
        apply Classical.byContradiction
        intro hne
        exact hall0 (fun j => Classical.byContradiction (fun h => hne ⟨j, h⟩))
      obtain ⟨p, hp⟩ := hex
      let A' : Fin k → Fin (k + 1) → Rat := fun i j =>
        A i.succ (skipIdx p j) - (A i.succ p / A 0 p) * A 0 (skipIdx p j)
      obtain ⟨w, ⟨j0, hj0⟩, hw⟩ := ih A'
      let vp : Rat := -(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p
      let v : Fin (k + 2) → Rat := fun x =>
        if hlt : x.val < p.val then w ⟨x.val, by omega⟩
        else if hgt : p.val < x.val then w ⟨x.val - 1, by omega⟩
        else vp
      have hv_skip : ∀ j : Fin (k + 1), v (skipIdx p j) = w j := by
        intro j
        by_cases hlt : j.val < p.val
        · have hsk : skipIdx p j = ⟨j.val, by omega⟩ := by simp [skipIdx, hlt]
          rw [hsk]; dsimp only [v]; rw [dite_eq_left hlt]
        · have hsk : skipIdx p j = ⟨j.val + 1, by omega⟩ := by simp [skipIdx, hlt]
          rw [hsk]; dsimp only [v]
          have h1 : ¬ (j.val + 1 < p.val) := by omega
          have h2 : p.val < j.val + 1 := by omega
          rw [dite_eq_right h1, dite_eq_left h2]; congr 1
      have hv_p : v p = vp := by
        dsimp only [v]
        have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl _
        rw [dite_eq_right h1, dite_eq_right h1]
      refine ⟨v, ⟨skipIdx p j0, by rw [hv_skip]; exact hj0⟩, ?_⟩
      intro i
      rw [finSumQ_skip_split (k + 1) p]
      have htail : finSumQ (k + 1) (fun j => A i (skipIdx p j) * v (skipIdx p j)) =
          finSumQ (k + 1) (fun j => A i (skipIdx p j) * w j) :=
        finSumQ_congr _ _ _ (fun j => by rw [hv_skip])
      rw [hv_p, htail]
      cases i using Fin.cases with
      | zero =>
        dsimp only [vp]
        have hcancel : A 0 p * (-(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p) =
            -(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) := by grind
        rw [hcancel]; grind
      | succ i' =>
        have hwi := hw i'
        dsimp only [A'] at hwi
        have hsplit : finSumQ (k + 1) (fun j =>
            (A i'.succ (skipIdx p j) - (A i'.succ p / A 0 p) * A 0 (skipIdx p j)) * w j) =
            finSumQ (k + 1) (fun j => A i'.succ (skipIdx p j) * w j) +
            (-(A i'.succ p / A 0 p)) * finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j) := by
          rw [← finSumQ_mul_left, ← finSumQ_add]
          apply finSumQ_congr; intro j; grind
        rw [hsplit] at hwi
        dsimp only [vp]
        have hsub : A i'.succ p * (-(finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j)) / A 0 p) =
            (-(A i'.succ p / A 0 p)) * finSumQ (k + 1) (fun j => A 0 (skipIdx p j) * w j) := by
          grind
        rw [hsub]
        grind

/-- Any homogeneous system of `k` rational linear equations in `n > k` unknowns has a
    nonzero solution. -/
theorem homog_system_nontrivial {k n : Nat} (hkn : k < n) (A : Fin k → Fin n → Rat) :
    ∃ v : Fin n → Rat, (∃ j, v j ≠ 0) ∧ ∀ i : Fin k, finSumQ n (fun j => A i j * v j) = 0 := by
  let A0 : Fin k → Fin (k + 1) → Rat := fun i j => A i ⟨j.val, by omega⟩
  obtain ⟨v0, ⟨j0, hj0⟩, hv0⟩ := homog_system_succ k A0
  let v : Fin n → Rat := fun x => if hx : x.val < k + 1 then v0 ⟨x.val, hx⟩ else 0
  refine ⟨v, ⟨⟨j0.val, by omega⟩, by dsimp only [v]; rw [dite_eq_left j0.isLt]; exact hj0⟩, ?_⟩
  intro i
  have hsplit : ∀ (a b : Nat) (f : Fin (a + b) → Rat),
      finSumQ (a + b) f =
        finSumQ a (fun x => f ⟨x.val, by omega⟩) + finSumQ b (fun y => f ⟨a + y.val, by omega⟩) := by
    intro a b
    induction a with
    | zero =>
      intro f
      have h0 : finSumQ (0 + b) f = finSumQ b (fun y => f ⟨0 + y.val, by omega⟩) :=
        finSumQ_cast (Nat.zero_add b) f _ (fun i => by congr 1; exact Fin.ext (by simp))
      rw [h0, finSumQ, Rat.zero_add]
    | succ a iha =>
      intro f
      have hstep : finSumQ (a + 1 + b) f =
          f ⟨0, by omega⟩ + finSumQ (a + b) (fun y => f ⟨y.val + 1, by omega⟩) := by
        have hcast : finSumQ (a + 1 + b) f =
            finSumQ ((a + b) + 1) (fun j => f ⟨j.val, by omega⟩) :=
          finSumQ_cast (by omega) f _ (fun _ => rfl)
        rw [hcast, finSumQ]
        congr 1
      rw [hstep, iha (fun y => f ⟨y.val + 1, by omega⟩), finSumQ]
      have h0 : f ⟨0, by omega⟩ = f ⟨(0 : Fin (a + 1)).val, by omega⟩ := rfl
      have h1 : finSumQ a (fun x => f ⟨x.val + 1, by omega⟩) =
          finSumQ a (fun x => f ⟨x.succ.val, by omega⟩) :=
        finSumQ_congr _ _ _ (fun _ => rfl)
      have h2 : finSumQ b (fun y => f ⟨a + y.val + 1, by omega⟩) =
          finSumQ b (fun y => f ⟨a + 1 + y.val, by omega⟩) :=
        finSumQ_congr _ _ _ (fun y => by congr 1; apply Fin.ext; dsimp only; omega)
      rw [h0, h1, h2]; grind
  let g : Fin ((k + 1) + (n - (k + 1))) → Rat := fun j => A i ⟨j.val, by omega⟩ * v ⟨j.val, by omega⟩
  have heq : finSumQ n (fun j => A i j * v j) = finSumQ ((k + 1) + (n - (k + 1))) g :=
    finSumQ_cast (by omega) _ g (fun _ => rfl)
  rw [heq, hsplit (k + 1) (n - (k + 1)) g]
  have htail : finSumQ (n - (k + 1)) (fun y => g ⟨k + 1 + y.val, by omega⟩) = 0 := by
    apply finSumQ_eq_zero; intro y
    dsimp only [g, v]
    have hnot : ¬ (k + 1 + y.val < k + 1) := by omega
    rw [dite_eq_right hnot, Rat.mul_zero]
  have hhead : finSumQ (k + 1) (fun x => g ⟨x.val, by omega⟩) =
      finSumQ (k + 1) (fun x => A0 i x * v0 x) := by
    apply finSumQ_congr; intro x
    dsimp only [g, v, A0]
    rw [dite_eq_left x.isLt]
  rw [htail, Rat.add_zero, hhead, hv0 i]

/-- `n × n` rational matrices. -/
abbrev RatMat (n : Nat) := Fin n → Fin n → Rat

namespace RatMat

def zero {n : Nat} : RatMat n := fun _ _ => 0
def id {n : Nat} : RatMat n := fun i j => if i = j then 1 else 0
def scalar {n : Nat} (c : Rat) : RatMat n := fun i j => if i = j then c else 0
def mul {n : Nat} (A B : RatMat n) : RatMat n := fun i j => finSumQ n (fun k => A i k * B k j)
def comm {n : Nat} (A B : RatMat n) : RatMat n := fun i j => A.mul B i j - B.mul A i j

private theorem scalar_comm_left {n : Nat} (c : Rat) (W : RatMat n) (i j : Fin n) :
    (RatMat.scalar c).comm W i j = 0 := by
  unfold comm mul scalar
  rw [finSumQ_single i, finSumQ_single j]
  · simp; grind
  · intro k hk; simp [hk]
  · intro k hk; have hne : i ≠ k := Ne.symm hk; simp [hne]

private theorem mul_id {n : Nat} (A : RatMat n) (i j : Fin n) :
    (A.mul RatMat.id) i j = A i j := by
  unfold mul id
  rw [finSumQ_single j]
  · simp
  · intro k hk; simp [hk]

end RatMat

/-- Linear map from `m × m` rational matrices to `N × N` rational matrices, represented by its
    coefficients `C a r s` on the flattened basis `a : Fin (m * m)`. -/
def applyLinearMat {m N : Nat} (C : Fin (m * m) → RatMat N) (X : RatMat m) : RatMat N :=
  fun r s =>
    if hm : 0 < m then
      finSumQ (m * m) (fun a =>
        C a r s * X ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt _ hm⟩)
    else 0

/-- Proposition `prop:bracket`(c) (unconditional quotient-dimension bound over `Rat`):
    if `γ([α(X), β(Y)]) = X Y` for a linear map `α : RatMat m → RatMat N`, an arbitrary map `β`,
    and a map `γ` with `γ(0) = 0`, then `m² ≤ N² - 1` (for all `N ≥ 1`).
    NOTE: This is weaker than the full `prop:bracket`(c) bounds `m² ≤ N² - N` and
    `2m² - m ⌊m/2⌋ ≤ N² - 1`, but is proved unconditionally from scratch in stdlib and already
    rules out every `m ≥ 3` at `N = 3`. -/
theorem prop_bracket_c_alpha_dim_bound {m N : Nat} (hN : 1 ≤ N)
    (C : Fin (m * m) → RatMat N) (β : RatMat m → RatMat N) (γ : RatMat N → RatMat m)
    (hγ0 : ∀ i j, γ RatMat.zero i j = 0)
    (hres : ∀ X Y i j, γ ((applyLinearMat C X).comm (β Y)) i j = X.mul Y i j) :
    m * m ≤ N * N - 1 := by
  apply Classical.byContradiction
  intro hgt
  have hlt : N * N - 1 < m * m := by omega
  have hm0 : 0 < m := by
    cases m with
    | zero => omega
    | succ m' => omega
  have hN0 : 0 < N := by omega
  -- `N² - 1` homogeneous equations stating that `α(X)` is a scalar matrix:
  -- for every entry index `e + 1 ∈ {1, ..., N² - 1}`, either `(r, s)` is off-diagonal
  -- (`α(X)_{r, s} = 0`) or diagonal with `r > 0` (`α(X)_{r, r} - α(X)_{0, 0} = 0`).
  let A : Fin (N * N - 1) → Fin (m * m) → Rat := fun e a =>
    let idx := e.val + 1
    let r : Fin N := ⟨idx / N, Nat.div_lt_of_lt_mul (by omega)⟩
    let s : Fin N := ⟨idx % N, Nat.mod_lt _ hN0⟩
    if r = s then C a r s - C a ⟨0, hN0⟩ ⟨0, hN0⟩ else C a r s
  obtain ⟨v, ⟨a0, ha0⟩, hv⟩ := homog_system_nontrivial hlt A
  let X : RatMat m := fun i j => v ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have h1 : i.val * m + m = (i.val + 1) * m := by grind
    have h2 : (i.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi
    omega⟩
  have hX_entry : ∀ a : Fin (m * m),
      X ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt _ hm0⟩ = v a := by
    intro a
    dsimp only [X]
    congr 1
    exact Fin.ext (by
      have hdiv := Nat.div_add_mod a.val m
      grind)
  let c : Rat := applyLinearMat C X ⟨0, hN0⟩ ⟨0, hN0⟩
  have hscal : applyLinearMat C X = RatMat.scalar c := by
    funext r s
    by_cases hrs0 : r.val * N + s.val = 0
    · have hr0 : r = ⟨0, hN0⟩ := Fin.ext (by
        have hmul : r.val * N = 0 := by omega
        rcases Nat.mul_eq_zero.mp hmul with h | h
        · exact h
        · omega)
      have hs0 : s = ⟨0, hN0⟩ := Fin.ext (by dsimp only; omega)
      rw [hr0, hs0]
      simp [RatMat.scalar, c]
    · have hidx_lt : r.val * N + s.val < N * N := by
        have hr : r.val + 1 ≤ N := r.isLt
        have h1 : r.val * N + N = (r.val + 1) * N := by grind
        have h2 : (r.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N hr
        omega
      let e : Fin (N * N - 1) := ⟨r.val * N + s.val - 1, by omega⟩
      have hev := hv e
      have he_val : e.val + 1 = r.val * N + s.val := by dsimp only [e]; omega
      have hdiv_r : (e.val + 1) / N = r.val := by
        rw [he_val]
        have hq : (r.val * N + s.val) / N = r.val + s.val / N := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN0, Nat.add_comm]
        rw [hq, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
      have hmod_s : (e.val + 1) % N = s.val := by
        rw [he_val]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
      have hre : (⟨(e.val + 1) / N, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin N) = r := Fin.ext hdiv_r
      have hse : (⟨(e.val + 1) % N, Nat.mod_lt _ hN0⟩ : Fin N) = s := Fin.ext hmod_s
      have hA_eq : ∀ a : Fin (m * m),
          A e a = if r = s then C a r s - C a ⟨0, hN0⟩ ⟨0, hN0⟩ else C a r s := by
        intro a
        dsimp only [A]
        rw [hre, hse]
      have hsum0 : finSumQ (m * m) (fun a =>
          (if r = s then C a r s - C a ⟨0, hN0⟩ ⟨0, hN0⟩ else C a r s) * v a) = 0 := by
        rw [← hev]
        exact finSumQ_congr _ _ _ (fun a => by rw [hA_eq a])
      by_cases hrs : r = s
      · simp only [hrs, ite_true] at hsum0
        simp only [RatMat.scalar, hrs, ite_true]
        dsimp only [c]
        unfold applyLinearMat
        rw [dite_eq_left hm0, dite_eq_left hm0]
        have hdiff : finSumQ (m * m) (fun a => C a s s * v a) +
            (-1 : Rat) * finSumQ (m * m) (fun a => C a ⟨0, hN0⟩ ⟨0, hN0⟩ * v a) = 0 := by
          rw [← finSumQ_mul_left, ← finSumQ_add]
          rw [← hsum0]
          apply finSumQ_congr; intro a; grind
        have hL : finSumQ (m * m) (fun a =>
            C a s s * X ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt _ hm0⟩) =
            finSumQ (m * m) (fun a => C a s s * v a) :=
          finSumQ_congr _ _ _ (fun a => by rw [hX_entry a])
        have hR : finSumQ (m * m) (fun a =>
            C a ⟨0, hN0⟩ ⟨0, hN0⟩ *
              X ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt _ hm0⟩) =
            finSumQ (m * m) (fun a => C a ⟨0, hN0⟩ ⟨0, hN0⟩ * v a) :=
          finSumQ_congr _ _ _ (fun a => by rw [hX_entry a])
        rw [hL, hR]
        grind
      · simp only [hrs, ite_false] at hsum0
        simp only [RatMat.scalar, hrs, ite_false]
        unfold applyLinearMat
        rw [dite_eq_left hm0]
        rw [← hsum0]
        exact finSumQ_congr _ _ _ (fun a => by rw [hX_entry a])
  -- Now `applyLinearMat C X = c I_N`, so `[α(X), β(I_m)] = 0`, forcing `X = 0`, contradiction.
  have hcomm : (applyLinearMat C X).comm (β RatMat.id) = RatMat.zero := by
    funext r s
    rw [hscal]
    exact RatMat.scalar_comm_left c (β RatMat.id) r s
  have h0 := hres X RatMat.id ⟨a0.val / m, Nat.div_lt_of_lt_mul a0.isLt⟩
      ⟨a0.val % m, Nat.mod_lt _ hm0⟩
  rw [hcomm, hγ0, RatMat.mul_id, hX_entry a0] at h0
  exact ha0 h0.symm

/-! ### Part 2C: Counting/dimension core and arithmetic consequences of `prop:bracket`(c) -/

/-- Proposition `prop:bracket`(c), first inequality (counting core — WEAKER than the full note
    statement because `dim Z(P) ≥ N` and rank-nullity are taken as explicit hypotheses):
    if `rank(ad_P) + dim Z(P) = N²`, `dim Z(P) ≥ N`, and `m² ≤ rank(ad_P)`, then `m² ≤ N² - N`. -/
theorem prop_bracket_c_centralizer_bound (m N rankAd dimZ : Nat)
    (hRN : rankAd + dimZ = N * N) (hZ : N ≤ dimZ) (hfac : m * m ≤ rankAd) :
    m * m ≤ N * N - N := by
  omega

/-- Proposition `prop:bracket`(c), second inequality (counting core over `Nat` — WEAKER than the
    full note statement because Grassmann intersection, simultaneous generic maximal rank
    `r + s ≤ m`, and Flanders' theorem `dim T ≤ m r`, `dim T ≤ m s` are taken as explicit
    hypotheses):
    from `2m² ≤ (N² - 1) + dimT`, `r + s ≤ m`, `dimT ≤ m r`, `dimT ≤ m s`, we obtain
    `dimT ≤ m ⌊m/2⌋` and `2m² - m ⌊m/2⌋ ≤ N² - 1`. -/
theorem prop_bracket_c_flanders_bound (m N dimT r s : Nat)
    (hGrassmann : 2 * (m * m) ≤ (N * N - 1) + dimT)
    (hRankSum : r + s ≤ m)
    (hFlandersX : dimT ≤ m * r)
    (hFlandersY : dimT ≤ m * s) :
    dimT ≤ m * (m / 2) ∧ 2 * (m * m) - m * (m / 2) ≤ N * N - 1 := by
  have hmin : min r s ≤ m / 2 := by
    have h2 : 2 * min r s ≤ m := by omega
    omega
  have hdim_min : dimT ≤ m * min r s := by
    by_cases hrs : r ≤ s
    · have hm_eq : min r s = r := by omega
      rw [hm_eq]; exact hFlandersX
    · have hm_eq : min r s = s := by omega
      rw [hm_eq]; exact hFlandersY
  have hdim_half : dimT ≤ m * (m / 2) :=
    Nat.le_trans hdim_min (Nat.mul_le_mul_left m hmin)
  exact ⟨hdim_half, by omega⟩

/-- Proposition `prop:bracket`(c), second inequality in contrapositive form (over `Nat`):
    no side `m` with `2m² - m ⌊m/2⌋ > N² - 1` can satisfy the Grassmann + rank-sum + Flanders
    budget at size `N`. (Same scope note as `prop_bracket_c_flanders_bound`.) -/
theorem prop_bracket_c_no_large_side (m N : Nat)
    (hgt : N * N - 1 < 2 * (m * m) - m * (m / 2)) :
    ¬ ∃ dimT r s : Nat,
        2 * (m * m) ≤ (N * N - 1) + dimT ∧
        r + s ≤ m ∧
        dimT ≤ m * r ∧
        dimT ≤ m * s := by
  rintro ⟨dimT, r, s, hG, hRS, hFX, hFY⟩
  have h := (prop_bracket_c_flanders_bound m N dimT r s hG hRS hFX hFY).2
  omega

/-- Proposition `prop:bracket`(c), second inequality over `Int`:
    the integer form `2m² - m ⌊m/2⌋ ≤ N² - 1` follows from the same dimension budget. -/
theorem prop_bracket_c_flanders_bound_int (m N dimT r s : Nat) (hN : 1 ≤ N)
    (hGrassmann : 2 * (m * m) ≤ (N * N - 1) + dimT)
    (hRankSum : r + s ≤ m)
    (hFlandersX : dimT ≤ m * r)
    (hFlandersY : dimT ≤ m * s) :
    2 * (m : Int) ^ 2 - (m : Int) * ((m / 2 : Nat) : Int) ≤ (N : Int) ^ 2 - 1 := by
  have hnat := (prop_bracket_c_flanders_bound m N dimT r s hGrassmann hRankSum hFlandersX hFlandersY).2
  have hle_half : m * (m / 2) ≤ 2 * (m * m) := by
    have h1 : m / 2 ≤ m := Nat.div_le_self m 2
    have h2 : m * (m / 2) ≤ m * m := Nat.mul_le_mul_left m h1
    omega
  have hN2 : 1 ≤ N * N := Nat.mul_le_mul hN hN
  have hsq_m : (m : Int) ^ 2 = (m : Int) * (m : Int) := by grind
  have hsq_N : (N : Int) ^ 2 = (N : Int) * (N : Int) := by grind
  rw [hsq_m, hsq_N]
  omega

/-- Proposition `prop:bracket`(c) (asymptotic ratio `m < √(2/3) N`, cleared of square roots):
    for every `m : Nat`, `3m² ≤ 2 (2m² - m ⌊m/2⌋)`; hence `2m² - m ⌊m/2⌋ ≤ N² - 1` with `N ≥ 1`
    forces `3m² ≤ 2N² - 2 < 2N²`. -/
theorem prop_bracket_c_three_halves (m N : Nat) (hN : 1 ≤ N)
    (hb : 2 * (m * m) - m * (m / 2) ≤ N * N - 1) :
    3 * (m * m) ≤ 2 * (N * N) - 2 ∧ 3 * (m * m) < 2 * (N * N) := by
  have hhalf : 2 * (m * (m / 2)) ≤ m * m := by
    have h2 : 2 * (m / 2) ≤ m := by omega
    calc
      2 * (m * (m / 2)) = m * (2 * (m / 2)) := by grind
      _ ≤ m * m := Nat.mul_le_mul_left m h2
  have hcore : 3 * (m * m) ≤ 2 * (2 * (m * m) - m * (m / 2)) := by omega
  have hN2 : 1 ≤ N * N := Nat.mul_le_mul hN hN
  exact ⟨by omega, by omega⟩

/-- Proposition `prop:bracket` (exact side at `N = 3`, unconditional over `Rat`):
    for `N = 3`, every linear restriction of `m × m` multiplication into the `3 × 3` commutator
    has `m ≤ 2` (by `prop_bracket_c_alpha_dim_bound`), while `m = 2` is achieved constructively
    by `prop_bracket_a_decode`. -/
theorem prop_bracket_N3_upper {m : Nat}
    (C : Fin (m * m) → RatMat 3) (β : RatMat m → RatMat 3) (γ : RatMat 3 → RatMat m)
    (hγ0 : ∀ i j, γ RatMat.zero i j = 0)
    (hres : ∀ X Y i j, γ ((applyLinearMat C X).comm (β Y)) i j = X.mul Y i j) :
    m ≤ 2 := by
  have h := prop_bracket_c_alpha_dim_bound (by omega) C β γ hγ0 hres
  have hle : m * m ≤ 8 := h
  apply Classical.byContradiction
  intro hgt
  have hm3 : 3 ≤ m := by omega
  have h9 : 9 ≤ m * m := Nat.mul_le_mul hm3 hm3
  omega

/-- Proposition `prop:bracket` (small-`N` upper bounds from the remark after the proof):
    the `prop:bracket`(c) bound gives `m ≤ 2` at `N = 3`, `m ≤ 3` at `N = 4`, and `m ≤ 4` at `N = 5`. -/
theorem prop_bracket_c_small_N (m : Nat) :
    (2 * (m * m) - m * (m / 2) ≤ 3 * 3 - 1 → m ≤ 2) ∧
    (2 * (m * m) - m * (m / 2) ≤ 4 * 4 - 1 → m ≤ 3) ∧
    (2 * (m * m) - m * (m / 2) ≤ 5 * 5 - 1 → m ≤ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h3 := (prop_bracket_c_three_halves m 3 (by omega) h).1
    apply Classical.byContradiction; intro hgt
    have hm : 3 ≤ m := by omega
    have hsq : 9 ≤ m * m := Nat.mul_le_mul hm hm
    omega
  · intro h
    have h3 := (prop_bracket_c_three_halves m 4 (by omega) h).1
    apply Classical.byContradiction; intro hgt
    have hm : 4 ≤ m := by omega
    have hsq : 16 ≤ m * m := Nat.mul_le_mul hm hm
    omega
  · intro h
    have h3 := (prop_bracket_c_three_halves m 5 (by omega) h).1
    apply Classical.byContradiction; intro hgt
    have hm : 5 ≤ m := by omega
    have hsq : 25 ≤ m * m := Nat.mul_le_mul hm hm
    omega

/-- Proposition `prop:bracket` (consequence for `N ≥ 6`):
    the upper bound `2m² - m ⌊m/2⌋ ≤ N² - 1` implies `m ≤ N - 2` for every `N ≥ 6`. -/
theorem prop_bracket_c_le_N_sub_2 (m N : Nat) (hN : 6 ≤ N)
    (hb : 2 * (m * m) - m * (m / 2) ≤ N * N - 1) :
    m ≤ N - 2 := by
  have h3 := (prop_bracket_c_three_halves m N (by omega) hb).1
  apply Classical.byContradiction; intro hgt
  have hm : N - 1 ≤ m := by omega
  have hsq : (N - 1) * (N - 1) ≤ m * m := Nat.mul_le_mul hm hm
  -- `3 (N - 1)² > 2 N² - 2` since `(N - 1)(N - 5) > 0` for `N ≥ 6`.
  have hexpand : 3 * ((N - 1) * (N - 1)) = 2 * (N * N) - 2 + (N - 1) * (N - 5) := by
    have hN1 : N = (N - 6) + 6 := by omega
    generalize hq : N - 6 = q at hN1
    subst hN1
    grind
  have hpos : 1 ≤ (N - 1) * (N - 5) := Nat.mul_pos (by omega) (by omega)
  omega

/-! ============================================================================
    Section 3: Proposition `prop:bracket`(b) — Family `N = 2k + p`, `k ≥ p³`
    ============================================================================

    Part 3A: Arithmetic core (budget inequalities showing that `p ≥ 1`, `k ≥ p³`
    gives room for the block split `B = [B₀; B₁]`, `D = [D₀ | D₁]` and for the
    `p³` triple indices `(i, j, t)`, sits inside both upper bounds of part (c),
    beats `⌈N/2⌉` whenever `p ≥ 2`, and gives `N = 18 → m = 10` at `(2, 8)`).

    Part 3B: Full constructive proof of Proposition `prop:bracket`(b) for every
    `p ≥ 1` and `k ≥ p³`, with `m = p + k` and `N = m + k = 2k + p`:
    - `L R = D₀ B₀` (`family_LR_eq_D0B0`),
    - leading `m × m` block of `[β(Y), η(Z)]` equals `Y Z` (`prop_bracket_b_leading`),
    - trace identity `tr([α(X), β(Y)] η(Z)) = tr(X (Y Z))` (`prop_bracket_b_trace`),
    - trace-dual linear decoder `γ([α(X), β(Y)]) = X Y` (`prop_bracket_b_decode`).
-/

/-- Helper: `p ≤ p * p * p` for every `p : Nat`. -/
private theorem le_cube (p : Nat) : p ≤ p * p * p := by
  cases p with
  | zero => omega
  | succ p' =>
    have hp1 : 1 ≤ p' + 1 := by omega
    have h1 : 1 ≤ (p' + 1) * (p' + 1) := Nat.mul_le_mul hp1 hp1
    have h2 : (p' + 1) * 1 ≤ (p' + 1) * ((p' + 1) * (p' + 1)) := Nat.mul_le_mul_left (p' + 1) h1
    grind

/-- Proposition `prop:bracket`(b) (arithmetic core / free-entry budget):
    for `p ≥ 1` and `k ≥ p³`, with `m = k + p` and `N = 2k + p`:
    1. `p ≤ k` (so `B` splits into `p` and `k - p` rows and `D` into `p` and `k - p` columns),
    2. `p³ ≤ k` (the `p³` triple indices `(i, j, t)` fit in `Fin k`),
    3. `m + k = N` and `2m = N + p`,
    4. both upper bounds of `prop:bracket`(c) hold (`m² ≤ N² - N` and `2m² - m ⌊m/2⌋ ≤ N² - 1`),
    5. for `p ≥ 2`, the side strictly exceeds `⌈N/2⌉ = (N + 1) / 2`. -/
theorem prop_bracket_b_budget (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k) :
    let m := k + p
    let N := 2 * k + p
    p ≤ k ∧
    m + k = N ∧
    2 * m = N + p ∧
    m * m ≤ N * N - N ∧
    2 * (m * m) - m * (m / 2) ≤ N * N - 1 ∧
    (2 ≤ p → (N + 1) / 2 < m) := by
  dsimp only
  have hpk : p ≤ k := Nat.le_trans (le_cube p) hk
  have h1 : k + p + k = 2 * k + p := by omega
  have h2 : 2 * (k + p) = 2 * k + p + p := by omega
  have hN_ge : 2 * k + p ≤ (2 * k + p) * (2 * k + p) := by
    have h1N : 1 ≤ 2 * k + p := by omega
    calc
      2 * k + p = (2 * k + p) * 1 := by omega
      _ ≤ (2 * k + p) * (2 * k + p) := Nat.mul_le_mul_left _ h1N
  have hc1 : (k + p) * (k + p) ≤ (2 * k + p) * (2 * k + p) - (2 * k + p) := by
    have hk1 : 1 ≤ k := by omega
    have hkp : 1 ≤ k * p := Nat.mul_le_mul hk1 hp
    have hkk : k ≤ k * k := by
      calc k = k * 1 := by omega
        _ ≤ k * k := Nat.mul_le_mul_left k hk1
    have hdiff : (k + p) * (k + p) + (2 * k + p) + (3 * (k * k) + 2 * (k * p) - 2 * k - p) =
        (2 * k + p) * (2 * k + p) := by
      have hge : 2 * k + p ≤ 3 * (k * k) + 2 * (k * p) := by
        have hp_le : p ≤ k * p := by
          calc p = 1 * p := by omega
            _ ≤ k * p := Nat.mul_le_mul_right p hk1
        omega
      grind
    omega
  have hc2 : 2 * ((k + p) * (k + p)) - (k + p) * ((k + p) / 2) ≤ (2 * k + p) * (2 * k + p) - 1 := by
    have h1N : 1 ≤ 2 * k + p := by omega
    have hN2 : 1 ≤ (2 * k + p) * (2 * k + p) := Nat.mul_le_mul h1N h1N
    have hmod : 2 * ((k + p) / 2) + (k + p) % 2 = k + p := by omega
    have hrem : (k + p) % 2 ≤ 1 := by omega
    -- `2 * (2m² - m⌊m/2⌋) = 3m² + m (m % 2) ≤ 3m² + m`, and `2 (N² - 1) - (3m² + m) ≥ 0`.
    have h2lhs : 2 * (2 * ((k + p) * (k + p)) - (k + p) * ((k + p) / 2)) ≤
        3 * ((k + p) * (k + p)) + (k + p) := by
      have hsub : (k + p) * ((k + p) / 2) ≤ 2 * ((k + p) * (k + p)) := by
        have hd : (k + p) / 2 ≤ k + p := Nat.div_le_self _ 2
        have hm := Nat.mul_le_mul_left (k + p) hd
        omega
      have hmul2 : (k + p) * (k + p) ≤ 2 * ((k + p) * ((k + p) / 2)) + (k + p) := by
        calc
          (k + p) * (k + p) = (k + p) * (2 * ((k + p) / 2) + (k + p) % 2) := by rw [hmod]
          _ = 2 * ((k + p) * ((k + p) / 2)) + (k + p) * ((k + p) % 2) := by grind
          _ ≤ 2 * ((k + p) * ((k + p) / 2)) + (k + p) * 1 := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_left (k + p) hrem) _
          _ = 2 * ((k + p) * ((k + p) / 2)) + (k + p) := by omega
      omega
    have h2rhs : 3 * ((k + p) * (k + p)) + (k + p) ≤ 2 * ((2 * k + p) * (2 * k + p) - 1) := by
      have hpp : p * p ≤ k * k := Nat.mul_le_mul hpk hpk
      have hkk : k ≤ k * k := by
        calc k = k * 1 := by omega
          _ ≤ k * k := Nat.mul_le_mul_left k (by omega)
      have hkp : p ≤ k * p := by
        calc p = 1 * p := by omega
          _ ≤ k * p := Nat.mul_le_mul_right p (by omega)
      have hk1 : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
      -- `2 N² - 2 - (3 m² + m) = 5 k² + 2 k p - p² - k - p - 2`
      --   `= (k² - p²) + (k² - k) + (k p - p) + (3 k² - 2) + k p ≥ 1`.
      have hkey : 3 * ((k + p) * (k + p)) + (k + p) + 2 ≤ 2 * ((2 * k + p) * (2 * k + p)) := by
        grind
      omega
    omega
  refine ⟨hpk, h1, h2, hc1, hc2, ?_⟩
  intro hp2
  omega

/-- Proposition `prop:bracket` (concrete milestone at `N = 18`):
    taking `p = 2, k = 8` satisfies `k ≥ p³`, `N = 2k + p = 18`, and `m = k + p = 10 > 9 = ⌈18/2⌉`. -/
theorem prop_bracket_b_N18 :
    2 * 2 * 2 ≤ 8 ∧ 2 * 8 + 2 = 18 ∧ 8 + 2 = 10 ∧ (18 + 1) / 2 < 10 := by
  omega

/-! ### Part 3B: Full constructive proof of Proposition `prop:bracket`(b) -/

/-- The `p × k` matrix `L` linear in `B₀` (the first `p` rows of `B`), placing `(B₀)_{t, j}` at
    entry `(i, i p² + j p + t)` for `i, j, t < p` and `0` elsewhere. -/
def famL (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k) (Y : Matrix (p + k))
    (r : Fin p) (c : Fin k) : Int :=
  if hc : c.val < p * p * p ∧ c.val / (p * p) = r.val then
    have hpk : p ≤ k := Nat.le_trans (le_cube p) hk
    Y ⟨p + c.val % p, by have := Nat.mod_lt c.val (by omega : 0 < p); omega⟩
      ⟨(c.val / p) % p, by have := Nat.mod_lt (c.val / p) (by omega : 0 < p); omega⟩
  else 0

/-- The `k × p` matrix `R` linear in `D₀` (the first `p` columns of `D`), placing `(D₀)_{i, t}` at
    entry `(i p² + j p + t, j)` for `i, j, t < p` and `0` elsewhere. -/
def famR (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k) (Z : Matrix (p + k))
    (c : Fin k) (s : Fin p) : Int :=
  if hc : c.val < p * p * p ∧ (c.val / p) % p = s.val then
    have hpk : p ≤ k := Nat.le_trans (le_cube p) hk
    have hdiv_lt : c.val / (p * p) < p := by
      have hp2 : 0 < p * p := Nat.mul_pos (by omega) (by omega)
      have hmul : c.val < p * (p * p) := by grind
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmul)
    Z ⟨c.val / (p * p), by omega⟩
      ⟨p + c.val % p, by have := Nat.mod_lt c.val (by omega : 0 < p); omega⟩
  else 0

/-- Base-`p` decoding of a contiguous window `a + t` with `a = r p² + s p` and `t < p`. -/
private theorem triple_decode {p : Nat} (r s t : Fin p) :
    let c := r.val * (p * p) + s.val * p + t.val
    c < p * p * p ∧ c / (p * p) = r.val ∧ (c / p) % p = s.val ∧ c % p = t.val := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hp2 : 0 < p * p := Nat.mul_pos hp0 hp0
  have hst : s.val * p + t.val < p * p := by
    have hs : s.val + 1 ≤ p := s.isLt
    have h1 : s.val * p + p = (s.val + 1) * p := by grind
    have h2 : (s.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p hs
    omega
  have hc_lt : r.val * (p * p) + s.val * p + t.val < p * p * p := by
    have hr : r.val + 1 ≤ p := r.isLt
    have h1 : r.val * (p * p) + p * p = (r.val + 1) * (p * p) := by grind
    have h2 : (r.val + 1) * (p * p) ≤ p * (p * p) := Nat.mul_le_mul_right (p * p) hr
    have h3 : p * (p * p) = p * p * p := by grind
    omega
  have hdiv2 : (r.val * (p * p) + s.val * p + t.val) / (p * p) = r.val := by
    have hre : r.val * (p * p) + s.val * p + t.val = (s.val * p + t.val) + (p * p) * r.val := by
      grind
    rw [hre, Nat.add_mul_div_left _ _ hp2, Nat.div_eq_of_lt hst, Nat.zero_add]
  have hdiv1 : (r.val * (p * p) + s.val * p + t.val) / p = r.val * p + s.val := by
    have hre : r.val * (p * p) + s.val * p + t.val = t.val + p * (r.val * p + s.val) := by grind
    rw [hre, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  have hmod1 : ((r.val * (p * p) + s.val * p + t.val) / p) % p = s.val := by
    rw [hdiv1, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
  have hmod0 : (r.val * (p * p) + s.val * p + t.val) % p = t.val := by
    have hre : r.val * (p * p) + s.val * p + t.val = t.val + p * (r.val * p + s.val) := by grind
    rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
  exact ⟨hc_lt, hdiv2, hmod1, hmod0⟩

/-- Proposition `prop:bracket`(b) (factorisation lemma):
    for every `p ≥ 1`, `k ≥ p³`, `Y, Z : Matrix (p + k)`, and `r, s : Fin p`,
    `(L R)_{r, s} = (D₀ B₀)_{r, s}`. -/
theorem family_LR_eq_D0B0 (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k)
    (Y Z : Matrix (p + k)) (r s : Fin p) :
    finSum k (fun c => famL p k hp hk Y r c * famR p k hp hk Z c s) =
      finSum p (fun t =>
        have hpk : p ≤ k := Nat.le_trans (le_cube p) hk
        Z ⟨r.val, by omega⟩ ⟨p + t.val, by omega⟩ *
        Y ⟨p + t.val, by omega⟩ ⟨s.val, by omega⟩) := by
  have hp0 : 0 < p := by omega
  have hpk : p ≤ k := Nat.le_trans (le_cube p) hk
  let a : Nat := r.val * (p * p) + s.val * p
  have hap : a + p ≤ k := by
    have hs : s.val + 1 ≤ p := s.isLt
    have hr : r.val + 1 ≤ p := r.isLt
    have h1 : s.val * p + p = (s.val + 1) * p := by grind
    have h2 : (s.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p hs
    have h3 : r.val * (p * p) + p * p = (r.val + 1) * (p * p) := by grind
    have h4 : (r.val + 1) * (p * p) ≤ p * (p * p) := Nat.mul_le_mul_right (p * p) hr
    have h5 : p * (p * p) = p * p * p := by grind
    omega
  rw [finSum_window hap]
  · apply finSum_congr; intro t
    have hd := triple_decode r s t
    rcases hd with ⟨hlt, hdiv2, hmod1, hmod0⟩
    have hL : famL p k hp hk Y r ⟨a + t.val, by omega⟩ =
        Y ⟨p + t.val, by omega⟩ ⟨s.val, by omega⟩ := by
      unfold famL
      rw [dite_eq_left ⟨hlt, hdiv2⟩]
      have h1 : (⟨p + (a + t.val) % p, by have := Nat.mod_lt (a + t.val) (by omega : 0 < p); omega⟩ : Fin (p + k)) =
          ⟨p + t.val, by omega⟩ := Fin.ext (by dsimp only [a]; rw [hmod0])
      have h2 : (⟨((a + t.val) / p) % p, by have := Nat.mod_lt ((a + t.val) / p) (by omega : 0 < p); omega⟩ : Fin (p + k)) =
          ⟨s.val, by omega⟩ := Fin.ext (by dsimp only [a]; rw [hmod1])
      dsimp only
      rw [h1, h2]
    have hR : famR p k hp hk Z ⟨a + t.val, by omega⟩ s =
        Z ⟨r.val, by omega⟩ ⟨p + t.val, by omega⟩ := by
      unfold famR
      rw [dite_eq_left ⟨hlt, hmod1⟩]
      have h1 : (⟨(a + t.val) / (p * p), by
          have hp2 : 0 < p * p := Nat.mul_pos (by omega) (by omega)
          have hmul : a + t.val < p * (p * p) := by grind
          have hdiv_lt : (a + t.val) / (p * p) < p := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmul)
          omega⟩ : Fin (p + k)) = ⟨r.val, by omega⟩ := Fin.ext (by dsimp only [a]; rw [hdiv2])
      have h2 : (⟨p + (a + t.val) % p, by have := Nat.mod_lt (a + t.val) (by omega : 0 < p); omega⟩ : Fin (p + k)) =
          ⟨p + t.val, by omega⟩ := Fin.ext (by dsimp only [a]; rw [hmod0])
      dsimp only
      rw [h1, h2]
    rw [hL, hR, Int.mul_comm]
  · intro c hout
    by_cases hcond : c.val < p * p * p ∧ c.val / (p * p) = r.val ∧ (c.val / p) % p = s.val
    · rcases hcond with ⟨_, hdiv2, hmod1⟩
      -- Any `c` matching `(r, s)` lies inside `[a, a + p)`, contradicting `hout`.
      have hq : c.val / p / p = r.val := by
        rw [Nat.div_div_eq_div_mul]
        exact hdiv2
      have hcp : c.val / p = r.val * p + s.val := by
        have h1 := Nat.div_add_mod (c.val / p) p
        rw [hq, hmod1] at h1
        grind
      have hc_eq : c.val = a + c.val % p := by
        have h1 := Nat.div_add_mod c.val p
        rw [hcp] at h1
        dsimp only [a]
        grind
      have hmod_lt : c.val % p < p := Nat.mod_lt c.val hp0
      omega
    · by_cases hL : c.val < p * p * p ∧ c.val / (p * p) = r.val
      · have hR : ¬ (c.val < p * p * p ∧ (c.val / p) % p = s.val) := by
          intro hR; exact hcond ⟨hL.1, hL.2, hR.2⟩
        unfold famR
        rw [dite_eq_right hR, Int.mul_zero]
      · unfold famL
        rw [dite_eq_right hL, Int.zero_mul]

/-- Embedding `α(X) = [[X, 0], [0, 0]]` for Proposition `prop:bracket`(b) at `N = (p + k) + k`. -/
def alphaB (p k : Nat) (X : Matrix (p + k)) : Matrix ((p + k) + k) :=
  blockDiag (k := k) X

/-- Embedding `β(Y) = [[β₁₁, Y₁], [β₂₁, 0]]` for Proposition `prop:bracket`(b), where
    `β₁₁ = [[A, L], [B, 0]]` and `β₂₁ = [[A, L], [B₁, 0]]`. -/
def betaB (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k) (Y : Matrix (p + k)) :
    Matrix ((p + k) + k) :=
  have hpk : p ≤ k := Nat.le_trans (le_cube p) hk
  let m := p + k
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        -- `β₁₁`
        if hir : i.val < p then
          if hjc : j.val < p then Y ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          else famL p k hp hk Y ⟨i.val, hir⟩ ⟨j.val - p, by omega⟩
        else
          if hjc : j.val < p then Y ⟨i.val, hi⟩ ⟨j.val, by omega⟩
          else 0
      else
        -- `Y₁` (columns `p .. p + k - 1` of `Y`)
        Y ⟨i.val, hi⟩ ⟨p + (j.val - m), by omega⟩
    else
      if hj : j.val < m then
        -- `β₂₁`
        let i' := i.val - m
        if hir : i' < p then
          if hjc : j.val < p then Y ⟨i', by omega⟩ ⟨j.val, by omega⟩
          else famL p k hp hk Y ⟨i', hir⟩ ⟨j.val - p, by omega⟩
        else
          -- `B₁` (rows `p .. k - 1` of `B`, i.e., rows `p + i'` of `Y`)
          if hjc : j.val < p then Y ⟨p + i', by omega⟩ ⟨j.val, by omega⟩
          else 0
      else 0

/-- Dual embedding `η(Z) = [[η₁₁, -η₁₂], [Z₁, 0]]` for Proposition `prop:bracket`(b), where
    `η₁₁ = [[C, D], [R, 0]]` and `η₁₂ = [[C, D₁], [R, 0]]`. -/
def etaB (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k) (Z : Matrix (p + k)) :
    Matrix ((p + k) + k) :=
  have hpk : p ≤ k := Nat.le_trans (le_cube p) hk
  let m := p + k
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        -- `η₁₁`
        if hir : i.val < p then
          if hjc : j.val < p then Z ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          else Z ⟨i.val, by omega⟩ ⟨j.val, hj⟩
        else
          if hjc : j.val < p then famR p k hp hk Z ⟨i.val - p, by omega⟩ ⟨j.val, hjc⟩
          else 0
      else
        -- `-η₁₂`
        let j' := j.val - m
        if hir : i.val < p then
          if hjc : j' < p then -Z ⟨i.val, by omega⟩ ⟨j', by omega⟩
          else -Z ⟨i.val, by omega⟩ ⟨p + j', by omega⟩
        else
          if hjc : j' < p then -famR p k hp hk Z ⟨i.val - p, by omega⟩ ⟨j', hjc⟩
          else 0
    else
      if hj : j.val < m then
        -- `Z₁` (rows `p .. p + k - 1` of `Z`)
        Z ⟨p + (i.val - m), by omega⟩ ⟨j.val, hj⟩
      else 0

/-- Proposition `prop:bracket`(b) (leading-block identity):
    for every `p ≥ 1`, `k ≥ p³`, and `Y, Z : Matrix (p + k)`, the leading `(p + k) × (p + k)`
    block of `[β(Y), η(Z)]` equals `Y Z`. -/
theorem prop_bracket_b_leading (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k)
    (Y Z : Matrix (p + k)) (i j : Fin (p + k)) :
    (betaB p k hp hk Y).comm (etaB p k hp hk Z) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      Y.mul Z i j := by
  have hpk : p ≤ k := Nat.le_trans (le_cube p) hk
  -- First compute `(β η)_{i, j} = (β₁₁ η₁₁)_{i, j} + (Y₁ Z₁)_{i, j}`.
  have h1 : (betaB p k hp hk Y).mul (etaB p k hp hk Z) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      Y.mul Z i j +
        (if hi : i.val < p then
          if hj : j.val < p then
            finSum k (fun c => famL p k hp hk Y ⟨i.val, hi⟩ c * famR p k hp hk Z c ⟨j.val, hj⟩)
          else 0
        else 0) := by
    unfold Matrix.mul
    rw [finSum_split (p + k) k, finSum_split p k (fun t => Y i t * Z t j)]
    -- Second block of `β η` equals the `k`-tail of `Y Z`, i.e., `(Y₁ Z₁)_{i, j}`.
    have hY1Z1 : finSum k (fun u =>
        betaB p k hp hk Y ⟨i.val, by omega⟩ ⟨p + k + u.val, by omega⟩ *
        etaB p k hp hk Z ⟨p + k + u.val, by omega⟩ ⟨j.val, by omega⟩) =
        finSum k (fun u => Y i ⟨p + u.val, by omega⟩ * Z ⟨p + u.val, by omega⟩ j) := by
      apply finSum_congr; intro u
      have hnot : ¬ (p + k + u.val < p + k) := by omega
      have hsub : p + k + u.val - (p + k) = u.val := by omega
      simp [betaB, etaB, i.isLt, j.isLt, hnot, hsub]
    -- First block `(β₁₁ η₁₁)_{i, j}` splits into `Fin p` (giving `[[A], [B]] [C, D]`) and `Fin k`.
    rw [hY1Z1, finSum_split p k (fun t =>
      betaB p k hp hk Y ⟨i.val, by omega⟩ ⟨t.val, by omega⟩ *
      etaB p k hp hk Z ⟨t.val, by omega⟩ ⟨j.val, by omega⟩)]
    have hABCD : finSum p (fun t =>
        betaB p k hp hk Y ⟨i.val, by omega⟩ ⟨t.val, by omega⟩ *
        etaB p k hp hk Z ⟨t.val, by omega⟩ ⟨j.val, by omega⟩) =
        finSum p (fun t => Y i ⟨t.val, by omega⟩ * Z ⟨t.val, by omega⟩ j) := by
      apply finSum_congr; intro t
      by_cases hir : i.val < p <;> by_cases hjc : j.val < p <;>
        simp [betaB, etaB, i.isLt, j.isLt, t.isLt, (by omega : t.val < p + k), hir]
    have hLR : finSum k (fun c =>
        betaB p k hp hk Y ⟨i.val, by omega⟩ ⟨p + c.val, by omega⟩ *
        etaB p k hp hk Z ⟨p + c.val, by omega⟩ ⟨j.val, by omega⟩) =
        (if hi : i.val < p then
          if hj : j.val < p then
            finSum k (fun c => famL p k hp hk Y ⟨i.val, hi⟩ c * famR p k hp hk Z c ⟨j.val, hj⟩)
          else 0
        else 0) := by
      by_cases hir : i.val < p
      · rw [dite_eq_left hir]
        by_cases hjc : j.val < p
        · rw [dite_eq_left hjc]
          apply finSum_congr; intro c
          have hnot : ¬ (p + c.val < p) := by omega
          have hsub : p + c.val - p = c.val := by omega
          simp [betaB, etaB, i.isLt, j.isLt, (by omega : p + c.val < p + k), hir, hjc, hnot, hsub]
        · rw [dite_eq_right hjc]
          apply finSum_eq_zero; intro c
          have hnot : ¬ (p + c.val < p) := by omega
          simp [betaB, etaB, i.isLt, j.isLt, (by omega : p + c.val < p + k), hir, hjc, hnot]
      · rw [dite_eq_right hir]
        apply finSum_eq_zero; intro c
        have hnot : ¬ (p + c.val < p) := by omega
        simp [betaB, etaB, i.isLt, j.isLt, (by omega : p + c.val < p + k), hir, hnot]
    rw [hABCD, hLR]
    omega
  -- Next compute `(η β)_{i, j} = (η₁₁ β₁₁)_{i, j} - (η₁₂ β₂₁)_{i, j} = [[D₀ B₀, 0], [0, 0]]_{i, j}`.
  have h2 : (etaB p k hp hk Z).mul (betaB p k hp hk Y) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      (if hi : i.val < p then
        if hj : j.val < p then
          finSum p (fun t =>
            Z ⟨i.val, by omega⟩ ⟨p + t.val, by omega⟩ *
            Y ⟨p + t.val, by omega⟩ ⟨j.val, by omega⟩)
        else 0
      else 0) := by
    unfold Matrix.mul
    rw [finSum_split (p + k) k]
    -- Split `Fin (p + k)` into `Fin p + Fin k`, and split the `Fin k` tail into `Fin p + Fin (k - p)`.
    rw [finSum_split p k (fun t =>
      etaB p k hp hk Z ⟨i.val, by omega⟩ ⟨t.val, by omega⟩ *
      betaB p k hp hk Y ⟨t.val, by omega⟩ ⟨j.val, by omega⟩)]
    let f2 : Fin (p + (k - p)) → Int := fun u =>
      etaB p k hp hk Z ⟨i.val, by omega⟩ ⟨p + k + u.val, by omega⟩ *
      betaB p k hp hk Y ⟨p + k + u.val, by omega⟩ ⟨j.val, by omega⟩
    have hf2 : finSum k (fun u =>
        etaB p k hp hk Z ⟨i.val, by omega⟩ ⟨p + k + u.val, by omega⟩ *
        betaB p k hp hk Y ⟨p + k + u.val, by omega⟩ ⟨j.val, by omega⟩) =
        finSum (p + (k - p)) f2 :=
      finSum_cast (by omega) _ f2 (fun _ => rfl)
    rw [hf2, finSum_split p (k - p) f2]
    -- The first `p` terms of `η₁₁ β₁₁` and `-η₁₂ β₂₁` cancel identically.
    have hcancel_p : finSum p (fun t =>
        etaB p k hp hk Z ⟨i.val, by omega⟩ ⟨t.val, by omega⟩ *
        betaB p k hp hk Y ⟨t.val, by omega⟩ ⟨j.val, by omega⟩) +
        finSum p (fun u => f2 ⟨u.val, by omega⟩) = 0 := by
      rw [← finSum_add]
      apply finSum_eq_zero; intro t
      dsimp only [f2]
      have hnot : ¬ (p + k + t.val < p + k) := by omega
      have hsub : p + k + t.val - (p + k) = t.val := by omega
      by_cases hir : i.val < p <;> by_cases hjc : j.val < p <;>
        simp [etaB, betaB, i.isLt, j.isLt, t.isLt, (by omega : t.val < p + k), hnot, hsub, hir, hjc] <;>
        grind
    -- Split the remaining `k` terms of `η₁₁ β₁₁` into `Fin p` (giving `D₀ B₀`) and `Fin (k - p)` (cancelling `-D₁ B₁`).
    let f1 : Fin (p + (k - p)) → Int := fun u =>
      etaB p k hp hk Z ⟨i.val, by omega⟩ ⟨p + u.val, by omega⟩ *
      betaB p k hp hk Y ⟨p + u.val, by omega⟩ ⟨j.val, by omega⟩
    have hf1 : finSum k (fun u =>
        etaB p k hp hk Z ⟨i.val, by omega⟩ ⟨p + u.val, by omega⟩ *
        betaB p k hp hk Y ⟨p + u.val, by omega⟩ ⟨j.val, by omega⟩) =
        finSum (p + (k - p)) f1 :=
      finSum_cast (by omega) _ f1 (fun _ => rfl)
    rw [hf1, finSum_split p (k - p) f1]
    have hcancel_kp : finSum (k - p) (fun u => f1 ⟨p + u.val, by omega⟩) +
        finSum (k - p) (fun u => f2 ⟨p + u.val, by omega⟩) = 0 := by
      rw [← finSum_add]
      apply finSum_eq_zero; intro u
      dsimp only [f1, f2]
      have hnot1 : ¬ (p + (p + u.val) < p) := by omega
      have hnot2 : ¬ (p + k + (p + u.val) < p + k) := by omega
      have hsub2 : p + k + (p + u.val) - (p + k) = p + u.val := by omega
      have hnot3 : ¬ (p + u.val < p) := by omega
      by_cases hir : i.val < p <;> by_cases hjc : j.val < p <;>
        simp [etaB, betaB, i.isLt, j.isLt, (by omega : p + (p + u.val) < p + k),
          hnot1, hnot2, hsub2, hnot3, hir, hjc] <;>
        grind
    have hD0B0 : finSum p (fun t => f1 ⟨t.val, by omega⟩) =
        (if hi : i.val < p then
          if hj : j.val < p then
            finSum p (fun t =>
              Z ⟨i.val, by omega⟩ ⟨p + t.val, by omega⟩ *
              Y ⟨p + t.val, by omega⟩ ⟨j.val, by omega⟩)
          else 0
        else 0) := by
      by_cases hir : i.val < p
      · rw [dite_eq_left hir]
        by_cases hjc : j.val < p
        · rw [dite_eq_left hjc]
          apply finSum_congr; intro t
          dsimp only [f1]
          have hnot : ¬ (p + t.val < p) := by omega
          simp [etaB, betaB, i.isLt, j.isLt, (by omega : p + t.val < p + k), hnot, hir, hjc]
        · rw [dite_eq_right hjc]
          apply finSum_eq_zero; intro t
          dsimp only [f1]
          have hnot : ¬ (p + t.val < p) := by omega
          simp [etaB, betaB, i.isLt, j.isLt, (by omega : p + t.val < p + k), hnot, hir, hjc]
      · rw [dite_eq_right hir]
        apply finSum_eq_zero; intro t
        dsimp only [f1]
        have hnot : ¬ (p + t.val < p) := by omega
        simp [etaB, betaB, i.isLt, j.isLt, (by omega : p + t.val < p + k), hnot, hir]
    rw [← hD0B0]
    dsimp only
    omega
  -- Combine `h1`, `h2`, and `family_LR_eq_D0B0`.
  unfold Matrix.comm
  rw [h1, h2]
  by_cases hir : i.val < p
  · rw [dite_eq_left hir, dite_eq_left hir]
    by_cases hjc : j.val < p
    · rw [dite_eq_left hjc, dite_eq_left hjc, family_LR_eq_D0B0 p k hp hk Y Z ⟨i.val, hir⟩ ⟨j.val, hjc⟩]
      dsimp only
      omega
    · rw [dite_eq_right hjc, dite_eq_right hjc]; omega
  · rw [dite_eq_right hir, dite_eq_right hir]; omega

/-- Proposition `prop:bracket`(b) (trace identity):
    for every `p ≥ 1`, `k ≥ p³`, and `X, Y, Z : Matrix (p + k)`,
    `tr([α(X), β(Y)] η(Z)) = tr(X (Y Z))`. -/
theorem prop_bracket_b_trace (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k)
    (X Y Z : Matrix (p + k)) :
    (((alphaB p k X).comm (betaB p k hp hk Y)).mul (etaB p k hp hk Z)).trace =
      (X.mul (Y.mul Z)).trace := by
  rw [Matrix.trace_comm_assoc, alphaB, trace_blockDiag_mul]
  unfold Matrix.trace Matrix.mul
  apply finSum_congr; intro i
  apply finSum_congr; intro t
  dsimp only
  rw [prop_bracket_b_leading p k hp hk Y Z t i]
  rfl

/-- Trace-dual linear decoder `γ(M)` for Proposition `prop:bracket`(b), defined by
    `γ(M)_{i, j} = tr(M η(E_{j, i}))` so that `tr(γ(M) Z) = tr(M η(Z))`. -/
def gammaB (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k) (M : Matrix ((p + k) + k)) :
    Matrix (p + k) :=
  fun i j => (M.mul (etaB p k hp hk (Matrix.unit j i))).trace

/-- Linearity of `gammaB`: `γ(M₁ + M₂) = γ(M₁) + γ(M₂)` and `γ(c M) = c γ(M)`. -/
theorem gammaB_linear (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k)
    (M₁ M₂ : Matrix ((p + k) + k)) (c : Int) (i j : Fin (p + k)) :
    gammaB p k hp hk (M₁.add M₂) i j = gammaB p k hp hk M₁ i j + gammaB p k hp hk M₂ i j ∧
    gammaB p k hp hk (M₁.smul c) i j = c * gammaB p k hp hk M₁ i j := by
  unfold gammaB Matrix.trace Matrix.mul Matrix.add Matrix.smul
  constructor
  · rw [← finSum_add]
    apply finSum_congr; intro r
    rw [← finSum_add]
    apply finSum_congr; intro t
    grind
  · rw [← finSum_mul_left]
    apply finSum_congr; intro r
    rw [← finSum_mul_left]
    apply finSum_congr; intro t
    grind

/-- Proposition `prop:bracket`(b) (full constructive recovery):
    for every `p ≥ 1`, `k ≥ p³`, and `X, Y : Matrix (p + k)`,
    `γ([α(X), β(Y)]) = X Y` entrywise inside `Matrix ((p + k) + k)` (size `N = 2k + p`). -/
theorem prop_bracket_b_decode (p k : Nat) (hp : 1 ≤ p) (hk : p * p * p ≤ k)
    (X Y : Matrix (p + k)) (i j : Fin (p + k)) :
    gammaB p k hp hk ((alphaB p k X).comm (betaB p k hp hk Y)) i j = X.mul Y i j := by
  unfold gammaB
  rw [prop_bracket_b_trace p k hp hk X Y (Matrix.unit j i)]
  have hassoc : (X.mul (Y.mul (Matrix.unit j i))).trace =
      ((X.mul Y).mul (Matrix.unit j i)).trace := by
    unfold Matrix.trace
    apply finSum_congr; intro r
    exact (Matrix.mul_assoc X Y (Matrix.unit j i) r r).symm
  rw [hassoc, Matrix.trace_mul_unit]

end BracketSides

#print axioms BracketSides.Matrix.mul_assoc
#print axioms BracketSides.Matrix.id_mul
#print axioms BracketSides.Matrix.mul_id
#print axioms BracketSides.Matrix.trace_mul_comm
#print axioms BracketSides.Matrix.trace_mul_unit
#print axioms BracketSides.Matrix.trace_comm_assoc
#print axioms BracketSides.blockDiag_comm_topRight
#print axioms BracketSides.blockDiag_comm_botLeft
#print axioms BracketSides.blockDiag_comm_topLeft
#print axioms BracketSides.trace_blockDiag_mul
#print axioms BracketSides.prop_bracket_a_even
#print axioms BracketSides.Bmat_comm
#print axioms BracketSides.prop_bracket_a_leading
#print axioms BracketSides.prop_bracket_a_trace
#print axioms BracketSides.prop_bracket_a_decode
#print axioms BracketSides.scalar_comm_left
#print axioms BracketSides.scalar_comm_right
#print axioms BracketSides.restriction_alpha_not_scalar
#print axioms BracketSides.restriction_beta_not_scalar
#print axioms BracketSides.restriction_same_class_mul_zero
#print axioms BracketSides.homog_system_nontrivial
#print axioms BracketSides.prop_bracket_c_alpha_dim_bound
#print axioms BracketSides.prop_bracket_c_centralizer_bound
#print axioms BracketSides.prop_bracket_c_flanders_bound
#print axioms BracketSides.prop_bracket_c_no_large_side
#print axioms BracketSides.prop_bracket_c_flanders_bound_int
#print axioms BracketSides.prop_bracket_c_three_halves
#print axioms BracketSides.prop_bracket_N3_upper
#print axioms BracketSides.prop_bracket_c_small_N
#print axioms BracketSides.prop_bracket_c_le_N_sub_2
#print axioms BracketSides.prop_bracket_b_budget
#print axioms BracketSides.prop_bracket_b_N18
#print axioms BracketSides.family_LR_eq_D0B0
#print axioms BracketSides.prop_bracket_b_leading
#print axioms BracketSides.prop_bracket_b_trace
#print axioms BracketSides.gammaB_linear
#print axioms BracketSides.prop_bracket_b_decode
