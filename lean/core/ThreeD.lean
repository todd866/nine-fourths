/-!
  Three-dimensional results: core Lean 4 formalization (stdlib only, no Mathlib,
  no unproved placeholders, no user-declared axioms, no `native_decide`).

  Mirrors the three-dimensional results stated in the note (section on three dimensions):

  Section 1. Disjoint-block commutator identity (general `m`, `n` with `2m ≤ n`,
     and arbitrary disjoint injective blocks `I, J : Fin m → Fin n`):
     with `P` supported on `(I, J)` carrying `A` and `Z` supported on `(J, I)`
     carrying `B`, `[P, Z] = P Z - Z P` restricted to `(I, I)` equals `A B`
     and `tr(P) = 0`. (The 2.5D field `[P, Z]` contains `m × m` multiplication.)

  Section 2. Real-form recovery over Gaussian integers (general `m`, `n`):
     for real (integer) `A, B`, `C = (1 + i) A B - (1 - i) (A B)^T` has
     `Re C = A B - (A B)^T`, `Im C = A B + (A B)^T`, and `Re C + Im C = 2 A B`.
     Realized directly on the physical real form `su(n) × u(n)` with real
     traceless skew-symmetric `P` and skew-Hermitian `Z`.

  Section 3. Upper side for the 2.5D field (general `n`):
     both the product-manifold 2.5D field `([P, W], [P, Z])` (and signed
     `-([P, W], [P, Z])`) and the Hopf field `([P, W + Z], [P, Z])` are
     computed from the four matrix products `P W, W P, P Z, Z P` plus linear
     combinations.

  Section 4. Exact rational 3D exponent bookkeeping:
     cutoff `K = Re^(3/4)` per direction gives `9/4` cells and `9/4` equal-time
     cut (zero excess); the group-convolution route gives `3 (ω + 1) / 4 = 39/16`
     at `ω = 9/4`, exceeding `9/4` by `3/16` (the route that FAILS, recorded as
     such).

  Section 5. Invariant-theory index-balance arithmetic and finite pairing count
     underlying the 3D uniqueness theorem:
     index balance `2 = r + 1 ↔ r = 1`, exact 2-pairing count for `Fin 2 → Fin 2`,
     elimination of the `a div v` pairing on divergence-free inputs (`b · ξ = 0`),
     and the finite `SL_3` highest-weight dimension/multiplicity check.
     NOTE: The full 3D local classification theorem is a hand proof checked by an
     independent referee and is NOT machine-checked; only this arithmetic step is.
-/

namespace ThreeD

/-! ## Core finite sums, integer matrices, and Gaussian-integer matrices -/

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def finSumZ : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + finSumZ n (fun j => f j.succ)

/-- Congruence for `finSumZ`. -/
private theorem finSumZ_congr (n : Nat) (f g : Fin n → Int) (h : ∀ j, f j = g j) :
    finSumZ n f = finSumZ n g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- If every summand of `finSumZ` is zero, the sum is zero. -/
private theorem finSumZ_eq_zero (n : Nat) (f : Fin n → Int) (h : ∀ j, f j = 0) :
    finSumZ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, ih _ (fun j => h j.succ), h 0, Int.add_zero]

/-- `finSumZ` distributes over pointwise addition. -/
private theorem finSumZ_add (n : Nat) (f g : Fin n → Int) :
    finSumZ n (fun j => f j + g j) = finSumZ n f + finSumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, finSumZ, finSumZ, ih]; omega

/-- `finSumZ` distributes over pointwise subtraction. -/
private theorem finSumZ_sub (n : Nat) (f g : Fin n → Int) :
    finSumZ n (fun j => f j - g j) = finSumZ n f - finSumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, finSumZ, finSumZ, ih]; omega

/-- `finSumZ` distributes over pointwise negation. -/
private theorem finSumZ_neg (n : Nat) (f : Fin n → Int) :
    finSumZ n (fun j => -(f j)) = -(finSumZ n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumZ, finSumZ, ih]; omega

/-- Swapping two nested finite sums over `Int`. -/
private theorem finSumZ_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSumZ m (fun i => finSumZ n (fun j => f i j)) =
      finSumZ n (fun j => finSumZ m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumZ]
    exact (finSumZ_eq_zero n _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [finSumZ]
    rw [ih (fun i j => f i.succ j), ← finSumZ_add]

/-- A `finSumZ` supported at a single index equals its value there. -/
private theorem finSumZ_single {n : Nat} (k : Fin n) (f : Fin n → Int)
    (h : ∀ j : Fin n, j ≠ k → f j = 0) :
    finSumZ n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      rw [finSumZ]
      have htail : finSumZ n (fun j => f j.succ) = 0 :=
        finSumZ_eq_zero n _ (fun j => h j.succ (Fin.succ_ne_zero j))
      rw [htail, Int.add_zero]
    | succ k' =>
      rw [finSumZ]
      have h0 : f 0 = 0 := h 0 (Fin.succ_ne_zero k').symm
      rw [h0, Int.zero_add]
      exact ih k' (fun j => f j.succ) (fun j hj => h j.succ (fun heq => hj (Fin.succ_inj.mp heq)))

/-- Restricting a `finSumZ n` to the image of an injective map `idx : Fin m → Fin n`
    when the summand vanishes outside `range idx`. -/
private theorem finSumZ_image_support {m n : Nat} (idx : Fin m → Fin n)
    (hinj : ∀ a b : Fin m, idx a = idx b → a = b)
    (g : Fin n → Int)
    (hzero : ∀ x : Fin n, (∀ a : Fin m, x ≠ idx a) → g x = 0) :
    finSumZ n g = finSumZ m (fun a => g (idx a)) := by
  have h1 : finSumZ m (fun a => g (idx a)) =
      finSumZ m (fun a => finSumZ n (fun x => if x = idx a then g x else 0)) := by
    apply finSumZ_congr; intro a
    symm
    rw [finSumZ_single (idx a)]
    · simp
    · intro x hx; simp [hx]
  rw [h1, finSumZ_swap]
  symm
  apply finSumZ_congr; intro x
  by_cases hex : ∃ a : Fin m, x = idx a
  · rcases hex with ⟨a0, ha0⟩
    rw [finSumZ_single a0]
    · simp [ha0]
    · intro a ha
      have hne : x ≠ idx a := by
        intro hxa
        exact ha (hinj a a0 (hxa.symm.trans ha0))
      simp [hne]
  · have hall : ∀ a : Fin m, x ≠ idx a := fun a hxa => hex ⟨a, hxa⟩
    rw [hzero x hall]
    apply finSumZ_eq_zero; intro a
    simp [hall a]

/-- Square `n × n` integer matrices (matching `ClockTheorem.IntMat`). -/
abbrev IntMat (n : Nat) := Fin n → Fin n → Int

namespace IntMat

/-- Entrywise addition of integer matrices. -/
def add {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i j => A i j + B i j

/-- Entrywise subtraction of integer matrices. -/
def sub {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i j => A i j - B i j

/-- Entrywise negation of an integer matrix. -/
def neg {n : Nat} (A : IntMat n) : IntMat n :=
  fun i j => -(A i j)

/-- Transpose of an integer matrix. -/
def transpose {n : Nat} (A : IntMat n) : IntMat n :=
  fun i j => A j i

/-- Standard matrix multiplication of `n × n` integer matrices. -/
def mul {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i k => finSumZ n (fun j => A i j * B j k)

/-- Matrix commutator `[A, B] = A B - B A`. -/
def comm {n : Nat} (A B : IntMat n) : IntMat n :=
  (mul A B).sub (mul B A)

/-- Trace of an `n × n` integer matrix. -/
def trace {n : Nat} (A : IntMat n) : Int :=
  finSumZ n (fun i => A i i)

end IntMat

/-- Gaussian integer `re + i * im` modelled as a pair of integers. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

namespace GaussInt

/-- Zero Gaussian integer `0 + 0i`. -/
def zero : GaussInt := ⟨0, 0⟩

/-- Embed an integer `k` as `k + 0i`. -/
def ofInt (k : Int) : GaussInt := ⟨k, 0⟩

/-- Addition of Gaussian integers. -/
def add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩

/-- Subtraction of Gaussian integers. -/
def sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩

/-- Negation of a Gaussian integer. -/
def neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩

/-- Multiplication of Gaussian integers `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`. -/
def mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Complex conjugation `conj(a + bi) = a - bi`. -/
def conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩

end GaussInt

/-- Finite sum of a `GaussInt`-valued function over `Fin n`. -/
def finSumG : (n : Nat) → (Fin n → GaussInt) → GaussInt
  | 0, _ => GaussInt.zero
  | n + 1, f => GaussInt.add (f 0) (finSumG n (fun j => f j.succ))

private theorem finSumG_re (n : Nat) (f : Fin n → GaussInt) :
    (finSumG n f).re = finSumZ n (fun j => (f j).re) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumG, GaussInt.add, finSumZ]
    rw [ih]

private theorem finSumG_im (n : Nat) (f : Fin n → GaussInt) :
    (finSumG n f).im = finSumZ n (fun j => (f j).im) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumG, GaussInt.add, finSumZ]
    rw [ih]

/-- Square `n × n` Gaussian-integer matrices. -/
abbrev GaussMat (n : Nat) := Fin n → Fin n → GaussInt

namespace GaussMat

/-- Entrywise addition of Gaussian-integer matrices. -/
def add {n : Nat} (A B : GaussMat n) : GaussMat n :=
  fun i j => GaussInt.add (A i j) (B i j)

/-- Entrywise subtraction of Gaussian-integer matrices. -/
def sub {n : Nat} (A B : GaussMat n) : GaussMat n :=
  fun i j => GaussInt.sub (A i j) (B i j)

/-- Entrywise negation of a Gaussian-integer matrix. -/
def neg {n : Nat} (A : GaussMat n) : GaussMat n :=
  fun i j => GaussInt.neg (A i j)

/-- Conjugate transpose (Hermitian adjoint) `A*_{ij} = conj(A_{ji})`. -/
def adjoint {n : Nat} (A : GaussMat n) : GaussMat n :=
  fun i j => GaussInt.conj (A j i)

/-- Matrix multiplication of `n × n` Gaussian-integer matrices. -/
def mul {n : Nat} (A B : GaussMat n) : GaussMat n :=
  fun i k => finSumG n (fun j => GaussInt.mul (A i j) (B j k))

/-- Matrix commutator `[A, B] = A B - B A` on Gaussian-integer matrices. -/
def comm {n : Nat} (A B : GaussMat n) : GaussMat n :=
  (mul A B).sub (mul B A)

/-- Trace of an `n × n` Gaussian-integer matrix. -/
def trace {n : Nat} (A : GaussMat n) : GaussInt :=
  finSumG n (fun i => A i i)

/-- A Gaussian-integer matrix is skew-Hermitian iff `A* = -A` entrywise (element of `u(n)`). -/
def IsSkewHermitian {n : Nat} (A : GaussMat n) : Prop :=
  ∀ r c : Fin n, A.adjoint r c = GaussInt.neg (A r c)

/-- A Gaussian-integer matrix is real iff every entry has zero imaginary part. -/
def IsReal {n : Nat} (A : GaussMat n) : Prop :=
  ∀ r c : Fin n, (A r c).im = 0

end GaussMat

/-! ============================================================================
  Section 1: Disjoint-block commutator identity (2.5D field `[P, Z]`)
  ============================================================================

  CLAIM:
  For disjoint index blocks `I, J` of size `m` inside size `n ≥ 2m`, if `P` is
  supported on `(I, J)` carrying `A` and `Z` is supported on `(J, I)` carrying
  `B`, then `[P, Z] = P Z - Z P` restricted to `(I, I)` equals `A B` (and
  `tr(P) = 0`). Thus the 2.5D field component `[P, Z]` contains `m × m` table
  multiplication.

  WHAT LEAN PROVES HERE:
  - `block_comm_restrict_II`: holds for ANY injective disjoint blocks
    `I, J : Fin m → Fin n` and any integer matrices `P, Z` supported on `(I, J)`
    and `(J, I)` carrying `A, B`.
  - `canon_block_comm_II`: instantiated constructively for all `m, n` with
    `2 * m ≤ n` on the canonical contiguous blocks `I = [0, m)`, `J = [m, 2m)`.
-/

/-- Two disjoint injective index blocks `I, J` of size `m` inside `Fin n`. -/
structure DisjointBlocks (m n : Nat) where
  I : Fin m → Fin n
  J : Fin m → Fin n
  I_inj : ∀ a b : Fin m, I a = I b → a = b
  J_inj : ∀ a b : Fin m, J a = J b → a = b
  disjoint : ∀ a b : Fin m, I a ≠ J b

/-- Canonical contiguous disjoint blocks `I = [0, m)` and `J = [m, 2m)` for `2m ≤ n`. -/
def canonBlocks {m n : Nat} (hn : 2 * m ≤ n) : DisjointBlocks m n where
  I := fun a => ⟨a.val, by omega⟩
  J := fun b => ⟨m + b.val, by omega⟩
  I_inj := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  J_inj := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  disjoint := fun a b h => by have := congrArg Fin.val h; dsimp at this; omega

/-- Matrix `M` is supported on block `(I, J)` carrying `A`: it agrees with `A` on
    `(I a, J b)` and vanishes whenever the row is outside `I` or the column is outside `J`. -/
def SupportedOn {m n : Nat} (M : IntMat n) (I J : Fin m → Fin n) (A : IntMat m) : Prop :=
  (∀ a b : Fin m, M (I a) (J b) = A a b) ∧
  (∀ r c : Fin n, ((∀ a : Fin m, r ≠ I a) ∨ (∀ b : Fin m, c ≠ J b)) → M r c = 0)

/-- Constructive embedding of an `m × m` integer matrix `A` onto block `(I, J)` in `IntMat n`. -/
def embedBlock {m n : Nat} (I J : Fin m → Fin n) (A : IntMat m) : IntMat n :=
  fun r c => finSumZ m (fun a => finSumZ m (fun b => if r = I a ∧ c = J b then A a b else 0))

private theorem embedBlock_supported {m n : Nat} (I J : Fin m → Fin n)
    (hI : ∀ a b, I a = I b → a = b) (hJ : ∀ a b, J a = J b → a = b) (A : IntMat m) :
    SupportedOn (embedBlock I J A) I J A := by
  constructor
  · intro a0 b0
    unfold embedBlock
    rw [finSumZ_single a0]
    · rw [finSumZ_single b0]
      · simp
      · intro b hb
        have hne : J b0 ≠ J b := fun heq => hb (hJ b b0 heq.symm)
        simp [hne]
    · intro a ha
      apply finSumZ_eq_zero; intro b
      have hne : I a0 ≠ I a := fun heq => ha (hI a a0 heq.symm)
      simp [hne]
  · intro r c hrc
    unfold embedBlock
    apply finSumZ_eq_zero; intro a
    apply finSumZ_eq_zero; intro b
    rcases hrc with hr | hc
    · simp [hr a]
    · simp [hc b]

/-- Section 1 (general disjoint blocks): for any disjoint injective blocks `I, J` of size `m`
    inside `Fin n`, if `P` is supported on `(I, J)` carrying `A` and `Z` is supported on
    `(J, I)` carrying `B`, then `(PZ)_{I,I} = AB`, `(ZP)_{I,I} = 0`, `[P, Z]_{I,I} = AB`,
    and `tr(P) = 0`. -/
theorem block_comm_restrict_II {m n : Nat} (blk : DisjointBlocks m n)
    (A B : IntMat m) (P Z : IntMat n)
    (hP : SupportedOn P blk.I blk.J A)
    (hZ : SupportedOn Z blk.J blk.I B) :
    (∀ a c : Fin m, P.mul Z (blk.I a) (blk.I c) = A.mul B a c) ∧
    (∀ a c : Fin m, Z.mul P (blk.I a) (blk.I c) = 0) ∧
    (∀ a c : Fin m, P.comm Z (blk.I a) (blk.I c) = A.mul B a c) ∧
    P.trace = 0 := by
  have hPZ : ∀ a c : Fin m, P.mul Z (blk.I a) (blk.I c) = A.mul B a c := by
    intro a c
    unfold IntMat.mul
    rw [finSumZ_image_support blk.J blk.J_inj]
    · apply finSumZ_congr; intro b
      rw [hP.1 a b, hZ.1 b c]
    · intro k hk
      rw [hP.2 (blk.I a) k (Or.inr hk)]
      simp
  have hZP : ∀ a c : Fin m, Z.mul P (blk.I a) (blk.I c) = 0 := by
    intro a c
    unfold IntMat.mul
    apply finSumZ_eq_zero; intro k
    have hnotJ : ∀ b : Fin m, blk.I a ≠ blk.J b := fun b => blk.disjoint a b
    rw [hZ.2 (blk.I a) k (Or.inl hnotJ)]
    simp
  have hcomm : ∀ a c : Fin m, P.comm Z (blk.I a) (blk.I c) = A.mul B a c := by
    intro a c
    unfold IntMat.comm IntMat.sub
    rw [hPZ a c, hZP a c]
    omega
  have htr : P.trace = 0 := by
    unfold IntMat.trace
    apply finSumZ_eq_zero; intro r
    by_cases hex : ∃ a : Fin m, r = blk.I a
    · rcases hex with ⟨a, rfl⟩
      exact hP.2 (blk.I a) (blk.I a) (Or.inr (fun b => blk.disjoint a b))
    · exact hP.2 r r (Or.inl (fun a h => hex ⟨a, h⟩))
  exact ⟨hPZ, hZP, hcomm, htr⟩

/-- Section 1 (canonical blocks for `2m ≤ n`): constructive instantiation on `I = [0, m)`,
    `J = [m, 2m)` showing `[embedBlock I J A, embedBlock J I B]` restricted to `(I, I)`
    equals `A B` and `tr(P) = 0`. -/
theorem canon_block_comm_II {m n : Nat} (hn : 2 * m ≤ n) (A B : IntMat m) :
    let blk := canonBlocks hn
    let P := embedBlock blk.I blk.J A
    let Z := embedBlock blk.J blk.I B
    (∀ a c : Fin m, P.comm Z (blk.I a) (blk.I c) = A.mul B a c) ∧ P.trace = 0 := by
  intro blk P Z
  have h := block_comm_restrict_II blk A B P Z
    (embedBlock_supported blk.I blk.J blk.I_inj blk.J_inj A)
    (embedBlock_supported blk.J blk.I blk.J_inj blk.I_inj B)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ============================================================================
  Section 2: Real-form recovery over Gaussian integers (`su(n) × u(n)`)
  ============================================================================

  CLAIM:
  On the physical real form `su(n) × u(n)`, set `P` real skew-symmetric
  (`P_{I,J} = A`, `P_{J,I} = -A^T`, hence traceless skew-Hermitian) and `Z`
  skew-Hermitian (`Z_{J,I} = (1 + i) B`, `Z_{I,J} = -(1 - i) B^T`). Then the
  `(I, I)` block of `[P, Z]` is
      `C = (1 + i) A B - (1 - i) (A B)^T`,
  whose real and imaginary parts are
      `Re C = A B - (A B)^T`,    `Im C = A B + (A B)^T`,
  so `Re C + Im C = 2 A B` entrywise (recovering `A B` by dividing by 2).

  WHAT LEAN PROVES HERE:
  - `realForm_parts_and_recovery`: direct algebraic identity for `C` on all `m`
    and all integer matrices `A, B`.
  - `realForm_embeddings_skew`: `P` is real, skew-Hermitian, and traceless;
    `Z` is skew-Hermitian (for any `DisjointBlocks m n`).
  - `realForm_comm_recovers_product`: `[P, Z]` restricted to `(I, I)` equals `C`,
    with `Re C = AB - (AB)^T`, `Im C = AB + (AB)^T`, and `Re C + Im C = 2 AB`.
  - `canon_realForm_comm_recovers_product`: canonical instantiation for `2m ≤ n`.
-/

/-- The real-form commutator target `C = (1 + i) AB - (1 - i) (AB)^T` over Gaussian integers. -/
def realFormTarget {m : Nat} (A B : IntMat m) : GaussMat m :=
  fun a c =>
    GaussInt.sub
      (GaussInt.mul ⟨1, 1⟩ (GaussInt.ofInt (A.mul B a c)))
      (GaussInt.mul ⟨1, -1⟩ (GaussInt.ofInt (A.mul B c a)))

/-- Section 2 (direct recovery identity): for any `m` and integer matrices `A, B : IntMat m`,
    `C = (1 + i) AB - (1 - i) (AB)^T` satisfies `Re C = AB - (AB)^T`, `Im C = AB + (AB)^T`,
    and `Re C + Im C = 2 AB` entrywise. -/
theorem realForm_parts_and_recovery {m : Nat} (A B : IntMat m) (a c : Fin m) :
    (realFormTarget A B a c).re = A.mul B a c - A.mul B c a ∧
    (realFormTarget A B a c).im = A.mul B a c + A.mul B c a ∧
    (realFormTarget A B a c).re + (realFormTarget A B a c).im = 2 * A.mul B a c := by
  unfold realFormTarget GaussInt.sub GaussInt.mul GaussInt.ofInt
  dsimp only
  refine ⟨by omega, by omega, by omega⟩

/-- Real skew-symmetric embedding `P` of `A` on disjoint blocks `(I, J)`:
    `P_{I a, J b} = A_{a b}` and `P_{J b, I a} = -A_{a b}` (zero elsewhere). -/
def embedSkewReal {m n : Nat} (blk : DisjointBlocks m n) (A : IntMat m) : GaussMat n :=
  fun r c =>
    ⟨embedBlock blk.I blk.J A r c - embedBlock blk.J blk.I A.transpose r c, 0⟩

/-- Skew-Hermitian phase embedding `Z` of `B` on disjoint blocks `(J, I)`:
    `Z_{J b, I a} = (1 + i) B_{b a}` and `Z_{I a, J b} = -(1 - i) B_{b a}` (zero elsewhere).
    Equivalently: `Re Z = B_{J,I} - B^T_{I,J}` (skew) and `Im Z = B_{J,I} + B^T_{I,J}` (symmetric). -/
def embedSkewPhase {m n : Nat} (blk : DisjointBlocks m n) (B : IntMat m) : GaussMat n :=
  fun r c =>
    ⟨embedBlock blk.J blk.I B r c - embedBlock blk.I blk.J B.transpose r c,
     embedBlock blk.J blk.I B r c + embedBlock blk.I blk.J B.transpose r c⟩

private theorem embedBlock_transpose_entry {m n : Nat} (I J : Fin m → Fin n) (A : IntMat m)
    (r c : Fin n) :
    embedBlock J I A.transpose r c = embedBlock I J A c r := by
  unfold embedBlock IntMat.transpose
  rw [finSumZ_swap]
  apply finSumZ_congr; intro a
  apply finSumZ_congr; intro b
  by_cases h1 : c = I a ∧ r = J b
  · have h2 : r = J b ∧ c = I a := ⟨h1.2, h1.1⟩
    simp [h1]
  · have h2 : ¬ (r = J b ∧ c = I a) := fun h => h1 ⟨h.2, h.1⟩
    simp [h1, h2]

/-- Section 2 (real-form membership): `embedSkewReal blk A` is real, skew-Hermitian,
    and traceless (`∈ su(n)`), and `embedSkewPhase blk B` is skew-Hermitian (`∈ u(n)`). -/
theorem realForm_embeddings_skew {m n : Nat} (blk : DisjointBlocks m n) (A B : IntMat m) :
    (embedSkewReal blk A).IsReal ∧
    (embedSkewReal blk A).IsSkewHermitian ∧
    (embedSkewReal blk A).trace = GaussInt.zero ∧
    (embedSkewPhase blk B).IsSkewHermitian := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c; rfl
  · intro r c
    unfold GaussMat.adjoint embedSkewReal GaussInt.conj GaussInt.neg
    dsimp only
    rw [embedBlock_transpose_entry blk.I blk.J A c r, embedBlock_transpose_entry blk.I blk.J A r c]
    congr 1 <;> omega
  · unfold GaussMat.trace GaussInt.zero
    have hre : (finSumG n (fun i => embedSkewReal blk A i i)).re = 0 := by
      rw [finSumG_re]
      apply finSumZ_eq_zero; intro r
      unfold embedSkewReal
      dsimp only
      have hIJ := embedBlock_supported blk.I blk.J blk.I_inj blk.J_inj A
      have hJI := embedBlock_supported blk.J blk.I blk.J_inj blk.I_inj A.transpose
      by_cases hex : ∃ a : Fin m, r = blk.I a
      · rcases hex with ⟨a, rfl⟩
        have h1 := hIJ.2 (blk.I a) (blk.I a) (Or.inr (fun b => blk.disjoint a b))
        have h2 := hJI.2 (blk.I a) (blk.I a) (Or.inl (fun b => blk.disjoint a b))
        rw [h1, h2]; omega
      · have hnotI : ∀ a : Fin m, r ≠ blk.I a := fun a h => hex ⟨a, h⟩
        have h1 := hIJ.2 r r (Or.inl hnotI)
        have h2 := hJI.2 r r (Or.inr hnotI)
        rw [h1, h2]; omega
    have him : (finSumG n (fun i => embedSkewReal blk A i i)).im = 0 := by
      rw [finSumG_im]
      apply finSumZ_eq_zero; intro r; rfl
    cases hval : finSumG n (fun i => embedSkewReal blk A i i) with
    | mk re im =>
      rw [hval] at hre him
      dsimp only at hre him
      rw [hre, him]
  · intro r c
    unfold GaussMat.adjoint embedSkewPhase GaussInt.conj GaussInt.neg
    dsimp only
    rw [embedBlock_transpose_entry blk.J blk.I B c r, embedBlock_transpose_entry blk.J blk.I B r c]
    congr 1 <;> omega

/-- Section 2 (physical real-form commutator): for any disjoint blocks `blk : DisjointBlocks m n`
    and real (integer) matrices `A, B : IntMat m`, the commutator `[P, Z]` of the skew-Hermitian
    embeddings restricted to `(I, I)` equals `C = (1 + i) AB - (1 - i) (AB)^T`, so
    `Re C = AB - (AB)^T`, `Im C = AB + (AB)^T`, and `Re C + Im C = 2 AB` entrywise. -/
theorem realForm_comm_recovers_product {m n : Nat} (blk : DisjointBlocks m n)
    (A B : IntMat m) (a c : Fin m) :
    let P := embedSkewReal blk A
    let Z := embedSkewPhase blk B
    let C := P.comm Z (blk.I a) (blk.I c)
    C = realFormTarget A B a c ∧
    C.re = A.mul B a c - A.mul B c a ∧
    C.im = A.mul B a c + A.mul B c a ∧
    C.re + C.im = 2 * A.mul B a c := by
  intro P Z C
  have hP_IJ := embedBlock_supported blk.I blk.J blk.I_inj blk.J_inj A
  have hP_JI := embedBlock_supported blk.J blk.I blk.J_inj blk.I_inj A.transpose
  have hZ_JI := embedBlock_supported blk.J blk.I blk.J_inj blk.I_inj B
  have hZ_IJ := embedBlock_supported blk.I blk.J blk.I_inj blk.J_inj B.transpose
  have hPZ_re : (P.mul Z (blk.I a) (blk.I c)).re = A.mul B a c := by
    unfold GaussMat.mul IntMat.mul
    rw [finSumG_re, finSumZ_image_support blk.J blk.J_inj]
    · apply finSumZ_congr; intro b
      dsimp only [P, Z, embedSkewReal, embedSkewPhase, GaussInt.mul]
      have hp1 : embedBlock blk.I blk.J A (blk.I a) (blk.J b) = A a b := hP_IJ.1 a b
      have hp2 : embedBlock blk.J blk.I A.transpose (blk.I a) (blk.J b) = 0 :=
        hP_JI.2 (blk.I a) (blk.J b) (Or.inl (fun d => blk.disjoint a d))
      have hz1 : embedBlock blk.J blk.I B (blk.J b) (blk.I c) = B b c := hZ_JI.1 b c
      have hz2 : embedBlock blk.I blk.J B.transpose (blk.J b) (blk.I c) = 0 :=
        hZ_IJ.2 (blk.J b) (blk.I c) (Or.inl (fun d => (blk.disjoint d b).symm))
      rw [hp1, hp2, hz1, hz2]; grind
    · intro k hk
      dsimp only [P, embedSkewReal, GaussInt.mul]
      have hp1 : embedBlock blk.I blk.J A (blk.I a) k = 0 := hP_IJ.2 (blk.I a) k (Or.inr hk)
      have hp2 : embedBlock blk.J blk.I A.transpose (blk.I a) k = 0 :=
        hP_JI.2 (blk.I a) k (Or.inl (fun d => blk.disjoint a d))
      rw [hp1, hp2]; grind
  have hPZ_im : (P.mul Z (blk.I a) (blk.I c)).im = A.mul B a c := by
    unfold GaussMat.mul IntMat.mul
    rw [finSumG_im, finSumZ_image_support blk.J blk.J_inj]
    · apply finSumZ_congr; intro b
      dsimp only [P, Z, embedSkewReal, embedSkewPhase, GaussInt.mul]
      have hp1 : embedBlock blk.I blk.J A (blk.I a) (blk.J b) = A a b := hP_IJ.1 a b
      have hp2 : embedBlock blk.J blk.I A.transpose (blk.I a) (blk.J b) = 0 :=
        hP_JI.2 (blk.I a) (blk.J b) (Or.inl (fun d => blk.disjoint a d))
      have hz1 : embedBlock blk.J blk.I B (blk.J b) (blk.I c) = B b c := hZ_JI.1 b c
      have hz2 : embedBlock blk.I blk.J B.transpose (blk.J b) (blk.I c) = 0 :=
        hZ_IJ.2 (blk.J b) (blk.I c) (Or.inl (fun d => (blk.disjoint d b).symm))
      rw [hp1, hp2, hz1, hz2]; grind
    · intro k hk
      dsimp only [P, embedSkewReal, GaussInt.mul]
      have hp1 : embedBlock blk.I blk.J A (blk.I a) k = 0 := hP_IJ.2 (blk.I a) k (Or.inr hk)
      have hp2 : embedBlock blk.J blk.I A.transpose (blk.I a) k = 0 :=
        hP_JI.2 (blk.I a) k (Or.inl (fun d => blk.disjoint a d))
      rw [hp1, hp2]; grind
  have hZP_re : (Z.mul P (blk.I a) (blk.I c)).re = A.mul B c a := by
    unfold GaussMat.mul IntMat.mul
    rw [finSumG_re, finSumZ_image_support blk.J blk.J_inj]
    · apply finSumZ_congr; intro b
      dsimp only [P, Z, embedSkewReal, embedSkewPhase, GaussInt.mul]
      have hz1 : embedBlock blk.J blk.I B (blk.I a) (blk.J b) = 0 :=
        hZ_JI.2 (blk.I a) (blk.J b) (Or.inl (fun d => blk.disjoint a d))
      have hz2 : embedBlock blk.I blk.J B.transpose (blk.I a) (blk.J b) = B b a := hZ_IJ.1 a b
      have hp1 : embedBlock blk.I blk.J A (blk.J b) (blk.I c) = 0 :=
        hP_IJ.2 (blk.J b) (blk.I c) (Or.inl (fun d => (blk.disjoint d b).symm))
      have hp2 : embedBlock blk.J blk.I A.transpose (blk.J b) (blk.I c) = A c b := hP_JI.1 b c
      rw [hz1, hz2, hp1, hp2]; grind
    · intro k hk
      dsimp only [Z, embedSkewPhase, GaussInt.mul]
      have hz1 : embedBlock blk.J blk.I B (blk.I a) k = 0 :=
        hZ_JI.2 (blk.I a) k (Or.inl (fun d => blk.disjoint a d))
      have hz2 : embedBlock blk.I blk.J B.transpose (blk.I a) k = 0 :=
        hZ_IJ.2 (blk.I a) k (Or.inr hk)
      rw [hz1, hz2]; grind
  have hZP_im : (Z.mul P (blk.I a) (blk.I c)).im = -(A.mul B c a) := by
    unfold GaussMat.mul IntMat.mul
    rw [finSumG_im, finSumZ_image_support blk.J blk.J_inj]
    · rw [← finSumZ_neg]
      apply finSumZ_congr; intro b
      dsimp only [P, Z, embedSkewReal, embedSkewPhase, GaussInt.mul]
      have hz1 : embedBlock blk.J blk.I B (blk.I a) (blk.J b) = 0 :=
        hZ_JI.2 (blk.I a) (blk.J b) (Or.inl (fun d => blk.disjoint a d))
      have hz2 : embedBlock blk.I blk.J B.transpose (blk.I a) (blk.J b) = B b a := hZ_IJ.1 a b
      have hp1 : embedBlock blk.I blk.J A (blk.J b) (blk.I c) = 0 :=
        hP_IJ.2 (blk.J b) (blk.I c) (Or.inl (fun d => (blk.disjoint d b).symm))
      have hp2 : embedBlock blk.J blk.I A.transpose (blk.J b) (blk.I c) = A c b := hP_JI.1 b c
      rw [hz1, hz2, hp1, hp2]; grind
    · intro k hk
      dsimp only [Z, embedSkewPhase, GaussInt.mul]
      have hz1 : embedBlock blk.J blk.I B (blk.I a) k = 0 :=
        hZ_JI.2 (blk.I a) k (Or.inl (fun d => blk.disjoint a d))
      have hz2 : embedBlock blk.I blk.J B.transpose (blk.I a) k = 0 :=
        hZ_IJ.2 (blk.I a) k (Or.inr hk)
      rw [hz1, hz2]; grind
  have hC_re : C.re = A.mul B a c - A.mul B c a := by
    dsimp only [C, GaussMat.comm, GaussMat.sub, GaussInt.sub]
    rw [hPZ_re, hZP_re]
  have hC_im : C.im = A.mul B a c + A.mul B c a := by
    dsimp only [C, GaussMat.comm, GaussMat.sub, GaussInt.sub]
    rw [hPZ_im, hZP_im]
    omega
  have hTarget := realForm_parts_and_recovery A B a c
  have hC_eq : C = realFormTarget A B a c := by
    cases hC : C with
    | mk cre cim =>
      cases hT : realFormTarget A B a c with
      | mk tre tim =>
        rw [hC] at hC_re hC_im
        rw [hT] at hTarget
        dsimp only at hC_re hC_im hTarget
        congr 1 <;> omega
  exact ⟨hC_eq, hC_re, hC_im, by omega⟩

/-- Section 2 (canonical real-form recovery for `2m ≤ n`): direct corollary on
    `I = [0, m)`, `J = [m, 2m)`. -/
theorem canon_realForm_comm_recovers_product {m n : Nat} (hn : 2 * m ≤ n) (A B : IntMat m) :
    let blk := canonBlocks hn
    let P := embedSkewReal blk A
    let Z := embedSkewPhase blk B
    P.IsReal ∧ P.IsSkewHermitian ∧ P.trace = GaussInt.zero ∧ Z.IsSkewHermitian ∧
    ∀ a c : Fin m,
      (P.comm Z (blk.I a) (blk.I c)).re + (P.comm Z (blk.I a) (blk.I c)).im = 2 * A.mul B a c := by
  intro blk P Z
  have hskew := realForm_embeddings_skew blk A B
  refine ⟨hskew.1, hskew.2.1, hskew.2.2.1, hskew.2.2.2, ?_⟩
  intro a c
  exact (realForm_comm_recovers_product blk A B a c).2.2.2

/-! ============================================================================
  Section 3: Upper side — 2.5D field from four matrix products
  ============================================================================

  CLAIM:
  Evaluating the 2.5D product-manifold field `([P, W], [P, Z])` (or the signed
  field `-([P, W], [P, Z])`, or the Hopf field `([P, W + Z], [P, Z])`) requires
  at most four matrix products `PW, WP, PZ, ZP` plus linear combinations.

  WHAT LEAN PROVES HERE:
  - `field25D_four_products`: exact identity defining both `([P, W], [P, Z])`
    and `-([P, W], [P, Z])` from `(P*W, W*P, P*Z, Z*P)` for all `n` and `P, W, Z`.
  - `field25DHopf_four_products`: exact identity defining the Hopf field
    `([P, W + Z], [P, Z])` from the same four products `(P*W, W*P, P*Z, Z*P)`.
  - `field25DG_four_products`: same four-product identity for `GaussMat n`.
-/

/-- The 2.5D product-manifold commutator pair `([P, W], [P, Z])` on `IntMat n`. -/
def field25D {n : Nat} (P W Z : IntMat n) : IntMat n × IntMat n :=
  (P.comm W, P.comm Z)

/-- The signed 2.5D product-manifold field `(-[P, W], -[P, Z])` on `IntMat n`. -/
def field25DSigned {n : Nat} (P W Z : IntMat n) : IntMat n × IntMat n :=
  ((P.comm W).neg, (P.comm Z).neg)

/-- The 2.5D Hopf field `([P, W + Z], [P, Z])` on `IntMat n`. -/
def field25DHopf {n : Nat} (P W Z : IntMat n) : IntMat n × IntMat n :=
  (P.comm (W.add Z), P.comm Z)

/-- Linear assembly of `([P, W], [P, Z])` from four precomputed products `(PW, WP, PZ, ZP)`. -/
def fromFourProducts {n : Nat} (PW WP PZ ZP : IntMat n) : IntMat n × IntMat n :=
  (PW.sub WP, PZ.sub ZP)

/-- Linear assembly of `(-[P, W], -[P, Z])` from four precomputed products `(PW, WP, PZ, ZP)`. -/
def fromFourProductsSigned {n : Nat} (PW WP PZ ZP : IntMat n) : IntMat n × IntMat n :=
  (WP.sub PW, ZP.sub PZ)

/-- Linear assembly of the Hopf field `([P, W + Z], [P, Z])` from four products `(PW, WP, PZ, ZP)`. -/
def fromFourProductsHopf {n : Nat} (PW WP PZ ZP : IntMat n) : IntMat n × IntMat n :=
  ((PW.add PZ).sub (WP.add ZP), PZ.sub ZP)

/-- The 2.5D commutator pair `([P, W], [P, Z])` on `GaussMat n`. -/
def field25DG {n : Nat} (P W Z : GaussMat n) : GaussMat n × GaussMat n :=
  (P.comm W, P.comm Z)

/-- Linear assembly of `([P, W], [P, Z])` on `GaussMat n` from four products `(PW, WP, PZ, ZP)`. -/
def fromFourProductsG {n : Nat} (PW WP PZ ZP : GaussMat n) : GaussMat n × GaussMat n :=
  (PW.sub WP, PZ.sub ZP)

private theorem intMat_mul_add_right {n : Nat} (P W Z : IntMat n) :
    P.mul (W.add Z) = (P.mul W).add (P.mul Z) := by
  funext i k
  unfold IntMat.mul IntMat.add
  rw [← finSumZ_add]
  apply finSumZ_congr; intro j; grind

private theorem intMat_mul_add_left {n : Nat} (W Z P : IntMat n) :
    (W.add Z).mul P = (W.mul P).add (Z.mul P) := by
  funext i k
  unfold IntMat.mul IntMat.add
  rw [← finSumZ_add]
  apply finSumZ_congr; intro j; grind

/-- Section 3 (2.5D upper side, integer matrices): `([P, W], [P, Z])` and `-([P, W], [P, Z])`
    are computed linearly from the four matrix products `P*W`, `W*P`, `P*Z`, `Z*P`. -/
theorem field25D_four_products {n : Nat} (P W Z : IntMat n) :
    field25D P W Z = fromFourProducts (P.mul W) (W.mul P) (P.mul Z) (Z.mul P) ∧
    field25DSigned P W Z = fromFourProductsSigned (P.mul W) (W.mul P) (P.mul Z) (Z.mul P) := by
  constructor
  · rfl
  · unfold field25DSigned fromFourProductsSigned
    apply Prod.ext <;>
    · funext i j
      dsimp only [IntMat.neg, IntMat.comm, IntMat.sub]
      omega

/-- Section 3 (Hopf 2.5D upper side): `([P, W + Z], [P, Z])` is computed linearly from the
    exact same four matrix products `P*W`, `W*P`, `P*Z`, `Z*P`. -/
theorem field25DHopf_four_products {n : Nat} (P W Z : IntMat n) :
    field25DHopf P W Z = fromFourProductsHopf (P.mul W) (W.mul P) (P.mul Z) (Z.mul P) := by
  unfold field25DHopf fromFourProductsHopf IntMat.comm
  rw [intMat_mul_add_right, intMat_mul_add_left]

/-- Section 3 (2.5D upper side, Gaussian-integer matrices): `([P, W], [P, Z])` on `GaussMat n`
    is computed linearly from the four matrix products `P*W`, `W*P`, `P*Z`, `Z*P`. -/
theorem field25DG_four_products {n : Nat} (P W Z : GaussMat n) :
    field25DG P W Z = fromFourProductsG (P.mul W) (W.mul P) (P.mul Z) (Z.mul P) :=
  rfl

/-! ============================================================================
  Section 4: Exact rational 3D exponent bookkeeping
  ============================================================================

  CLAIM:
  In three dimensions, Kolmogorov's cutoff `K = Re^(3/4)` per direction yields
  `3 * (3/4) = 9/4` cells across the volume. Counting the unrestricted equal-time
  3D bracket as cells gives cut rank `9/4` as well, so its equal-time excess is
  `0`. By contrast, the group-convolution route (multiplying Fourier blocks of
  total cost `K^(ω + 1)`) gives exponent `3(ω + 1)/4`: at `ω = 9/4` this equals
  `39/16`, exceeding `9/4` by `3/16`. That route therefore FAILS to identify the
  `9/4` turbulence exponent (and in fact exceeds `9/4` for every `ω > 2`).

  WHAT LEAN PROVES HERE:
  - `threed_cell_and_cut_exponents`: `3/4` per direction gives `9/4` cells and
    `0` excess at equal-time cut `9/4`.
  - `threed_group_conv_fails_at_nine_fourths`: at `ω = 9/4`, `3(ω+1)/4 = 39/16`,
    `39/16 - 9/4 = 3/16`, and `9/4 < 39/16` (FAILS to match `9/4`).
  - `threed_group_conv_gap_general`: for every rational `ω`, the gap is
    `(3/4)(ω - 2)`, vanishing iff `ω = 2` and strictly positive whenever `ω > 2`.
-/

/-- Kolmogorov cutoff exponent per spatial direction: `K = Re^(3/4)`. -/
def dirCutoffExp3D : Rat := 3 / 4

/-- Three-dimensional volume cell-count exponent: `K^3 = Re^(9/4)`. -/
def cellsExp3D : Rat := 3 * dirCutoffExp3D

/-- Equal-time unrestricted 3D cut exponent: `K^3 = Re^(9/4)`. -/
def equalTimeCutExp3D : Rat := 3 * dirCutoffExp3D

/-- Matrix-multiplication exponent `ω = 9/4` (external input from OpenAI). -/
def omegaNineFourths : Rat := 9 / 4

/-- Group-convolution route exponent `K^(ω + 1) = Re^(3(ω + 1)/4)` (FAILS to match `9/4`). -/
def groupConvExp3D (ω : Rat) : Rat := dirCutoffExp3D * (ω + 1)

/-- Section 4 (3D cell count and zero equal-time excess): `K = Re^(3/4)` per direction gives
    `9/4` cells and `9/4` equal-time cut, with excess `0`. -/
theorem threed_cell_and_cut_exponents :
    dirCutoffExp3D = 3 / 4 ∧
    cellsExp3D = 9 / 4 ∧
    equalTimeCutExp3D = 9 / 4 ∧
    cellsExp3D - equalTimeCutExp3D = 0 := by
  simp only [cellsExp3D, equalTimeCutExp3D, dirCutoffExp3D]
  grind

/-- Section 4 (group-convolution route FAILS): at `ω = 9/4`, `3(ω + 1)/4 = 39/16`, which
    exceeds the `9/4` cell exponent by `3/16 > 0`. -/
theorem threed_group_conv_fails_at_nine_fourths :
    groupConvExp3D omegaNineFourths = 39 / 16 ∧
    groupConvExp3D omegaNineFourths - cellsExp3D = 3 / 16 ∧
    cellsExp3D < groupConvExp3D omegaNineFourths := by
  unfold groupConvExp3D omegaNineFourths cellsExp3D dirCutoffExp3D
  grind

/-- Section 4 (general `ω` gap): for any rational `ω`, `3(ω + 1)/4 - 9/4 = (3/4)(ω - 2)`,
    which equals `0` iff `ω = 2` and is strictly positive whenever `2 < ω`. -/
theorem threed_group_conv_gap_general (ω : Rat) :
    groupConvExp3D ω - cellsExp3D = (3 / 4 : Rat) * (ω - 2) ∧
    (groupConvExp3D ω = cellsExp3D ↔ ω = 2) ∧
    (2 < ω → cellsExp3D < groupConvExp3D ω) := by
  unfold groupConvExp3D cellsExp3D dirCutoffExp3D
  refine ⟨by grind, by grind, ?_⟩
  intro hlt
  grind

/-! ============================================================================
  Section 5: Invariant-theory index-balance arithmetic (3D uniqueness theorem)
  ============================================================================

  SCOPE AND HONESTY NOTE (IMPORTANT):
  The full 3D local classification theorem — that on a connected closed volume
  3-manifold, every `SDiff_μ^0`-equivariant bilinear finite-order bidifferential
  operator on divergence-free vector fields with vector-field output equals
  `b [u, v]` for a constant `b` — is a HAND PROOF checked by an independent
  referee (statement and status in the note) and is NOT machine-checked.

  ONLY the elementary arithmetic and finite combinatorial step below is
  machine-checked here:
  - With two vectors `a, b` (2 upper indices), `r` copies of a covector `ξ`,
    and one covector `η` (`r + 1` lower indices), neither `ε_{ijk}` (needs 3
    distinct vectors; only 2 are available) nor `ε^{ijk}` (needs 3 distinct
    covectors; only 2 distinct symbols `ξ, η` are available, with `ξ` symmetric)
    can appear, so contraction to an `SL_3` invariant needs `#upper = #lower`,
    i.e., `2 = r + 1`, forcing `r = 1`.
  - At `r = 1`, there are exactly 2 complete pairings of the 2 upper slots with
    the 2 lower slots: `(a·ξ)(b·η)` corresponding to `(a·∂)v`, and
    `(a·η)(b·ξ)` corresponding to `a div v`. On divergence-free `v` (`b·ξ = 0`),
    the second pairing vanishes, leaving only a multiple of `(a·ξ)(b·η)`.
  - Independently, in the `SL_3` highest-weight decomposition
    `V^* ⊗ V^* ⊗ V = (1,2) ⊕ (2,0) ⊕ (0,1) ⊕ (0,1)`, the dimension sum is
    `15 + 6 + 3 + 3 = 27 = 3^3`, and among `(0, r)` only `r = 1` appears
    (with multiplicity `2`).
-/

/-- Section 5 (index balance): with 2 upper indices (`a, b`) and `r + 1` lower indices
    (`r` copies of `ξ` plus one `η`), `#upper = #lower` holds if and only if `r = 1`. -/
theorem sl3_index_balance (r : Nat) : (2 = r + 1) ↔ r = 1 := by
  omega

/-- Section 5 (general contraction balance without `ε`): when `kUp = 0` copies of `ε_{ijk}`
    and `kDown = 0` copies of `ε^{ijk}` can appear (since `2 < 3` distinct vector arguments
    and `2 < 3` distinct covector arguments), `2 = 3 kUp + p` and `r + 1 = 3 kDown + p`
    force `p = 2` pairings and derivative order `r = 1`. -/
theorem sl3_contraction_balance (r kUp kDown p : Nat)
    (hUp : kUp = 0) (hDown : kDown = 0)
    (hUpper : 2 = 3 * kUp + p) (hLower : r + 1 = 3 * kDown + p) :
    p = 2 ∧ r = 1 := by
  omega

/-- Number of complete pairings (bijections `Fin 2 → Fin 2`) counted by exhaustive enumeration. -/
def countCompletePairings2 : Nat :=
  let allMaps : List (Fin 2 → Fin 2) :=
    [ fun _ => 0,
      fun _ => 1,
      fun i => i,
      fun i => if i = 0 then 1 else 0 ]
  (allMaps.filter (fun σ => decide (σ 0 ≠ σ 1))).length

/-- Section 5 (decidable pairing count): among all `2^2 = 4` assignments of 2 upper slots
    `{a, b}` to 2 lower slots `{ξ, η}`, exactly `2` are complete pairings (bijections),
    corresponding to `(a·ξ)(b·η)` and `(a·η)(b·ξ)`. -/
theorem sl3_two_pairings_dec : countCompletePairings2 = 2 := by
  decide

/-- Standard dot product on `Int^3`. -/
def dot3 (x y : Fin 3 → Int) : Int :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Section 5 (divergence-free elimination at `r = 1`): on any `a, b, ξ, η : Int^3` with
    `b · ξ = 0` (the divergence-free symbol condition), any linear combination of the two
    `SL_3`-invariant contractions reduces to `c1 * (a · ξ) * (b · η)`. -/
theorem sl3_div_free_kills_second_pairing (a b xi eta : Fin 3 → Int) (c1 c2 : Int)
    (hdiv : dot3 b xi = 0) :
    c1 * (dot3 a xi * dot3 b eta) + c2 * (dot3 a eta * dot3 b xi) =
      c1 * (dot3 a xi * dot3 b eta) := by
  rw [hdiv]
  grind

/-- Weyl dimension formula for the `SL_3` irreducible representation of highest weight `(a, b)`:
    `dim(a, b) = (a + 1)(b + 1)(a + b + 2) / 2`. -/
def sl3IrrepDim (a b : Nat) : Nat :=
  (a + 1) * (b + 1) * (a + b + 2) / 2

/-- The highest-weight summands of `V^* ⊗ V^* ⊗ V` in `SL_3`: `(1,2) ⊕ (2,0) ⊕ (0,1) ⊕ (0,1)`. -/
def sl3TensorSummands : List (Nat × Nat) :=
  [(1, 2), (2, 0), (0, 1), (0, 1)]

/-- Multiplicity of `(0, r)` (dual to `Sym^r(V) = (r, 0)`) in `sl3TensorSummands`. -/
def sl3DualSymMult (r : Nat) : Nat :=
  (sl3TensorSummands.filter (fun w => decide (w = (0, r)))).length

/-- Section 5 (decidable `SL_3` highest-weight check):
    `dim(1,2) + dim(2,0) + 2*dim(0,1) = 15 + 6 + 3 + 3 = 27 = 3^3`, and for every `r < 10`,
    `(0, r)` appears in `V^* ⊗ V^* ⊗ V` iff `r = 1` (with multiplicity `2`). -/
theorem sl3_weight_count_dec :
    sl3IrrepDim 1 2 = 15 ∧
    sl3IrrepDim 2 0 = 6 ∧
    sl3IrrepDim 0 1 = 3 ∧
    (sl3TensorSummands.foldl (fun acc w => acc + sl3IrrepDim w.1 w.2) 0) = 27 ∧
    ∀ r : Fin 10, sl3DualSymMult r.val = if r.val = 1 then 2 else 0 := by
  decide

end ThreeD

#print axioms ThreeD.block_comm_restrict_II
#print axioms ThreeD.canon_block_comm_II
#print axioms ThreeD.realForm_parts_and_recovery
#print axioms ThreeD.realForm_embeddings_skew
#print axioms ThreeD.realForm_comm_recovers_product
#print axioms ThreeD.canon_realForm_comm_recovers_product
#print axioms ThreeD.field25D_four_products
#print axioms ThreeD.field25DHopf_four_products
#print axioms ThreeD.field25DG_four_products
#print axioms ThreeD.threed_cell_and_cut_exponents
#print axioms ThreeD.threed_group_conv_fails_at_nine_fourths
#print axioms ThreeD.threed_group_conv_gap_general
#print axioms ThreeD.sl3_index_balance
#print axioms ThreeD.sl3_contraction_balance
#print axioms ThreeD.sl3_two_pairings_dec
#print axioms ThreeD.sl3_div_free_kills_second_pairing
#print axioms ThreeD.sl3_weight_count_dec
