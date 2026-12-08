import Whole.CutsVsWhole
import Whole.SeparatingTest
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Target 1: Information versus Idea

Formal companion to the paper (*Bit from It: Proofs, Ideas, and Machine-Checked
Mathematics*), Sections 1, 3.2, 3.4, and 4.3.

## What is proved here

1. **Finite traces and decidable local certification (`ProofTrace`, `LocalChecker`).**
   A proof trace is a finite list of syntactic records, and certification is a
   decidable Boolean predicate on traces (`certify`).
2. **Distinct wholes share every trace-level cut readout (`distinct_wholes_same_cuts`).**
   Instantiating `Whole.matrix_mul_flattening_ranks`, `Whole.diag_law_flattening_ranks`,
   and `Whole.cuts_do_not_fix_whole`, for every `n ≥ 2` and every field `K`,
   `n × n` matrix multiplication and the `n²`-channel pointwise law have identical
   flattening ranks `(n², n², n²)` across all three cuts yet allow no bilinear
   equivalence; over `ℝ`, the `2 × 2` witness is separated even in entrywise limits
   (`Whole.witness_not_limit_of_simultaneous_diagonal`).
3. **Matched readout versus partial readouts (`parity_proper_subset_balanced`,
   `parity_not_function_of_proper_subset`).**
   Formalises the parity-sign example of Section 3.2: for `n` signs with hidden
   product `Y`, every proper subset of coordinates has equally many completions
   of each parity, and no function of a proper subset computes `signParity`,
   while the full product (`signParity`) determines `Y` uniquely.
4. **Factored structured computation (`factored_product_expansion`,
   `factored_product_term_count`, `factoredProductExpr`, `eval_factoredProductExpr`,
   `factoredProductExpr_opCount`, `factored_product_expansion_and_ops`).**
   Formalises Section 4.3: `∏ i : Fin n, (1 + x i) = ∑ s : Finset (Fin n), ∏ i ∈ s, x i`
   expands into `2^n` multilinear interaction terms, while the explicit expression
   tree `factoredProductExpr n` evaluates it in `n` additions and `n - 1`
   multiplications (`2n - 1` binary operations for `n ≥ 1`).
5. **Mechanical proof that an idea exists (`certified_trace_proves_existence`,
   `existence_does_not_fix_realisation`).**
   A sound certified trace establishes `Nonempty` / existential inhabitation of the
   certified proposition or structure, without selecting a unique internal realisation
   when multiple non-isomorphic structures satisfy the certified specification.
-/

namespace Unification.BitFromIt.InformationVsIdea

open Finset Whole
open scoped BigOperators

/-! ### 1. Finite traces and decidable local certification -/

/-- A finite syntactic proof trace over an alphabet of step records `Step`. -/
abbrev ProofTrace (Step : Type*) := List Step

/-- A mechanical checker certifies a finite trace by a decidable predicate. -/
structure LocalChecker (Step : Type*) where
  /-- Local acceptance predicate checked mechanically on the finite trace. -/
  accepts : ProofTrace Step → Prop
  /-- Certification is decidable (computable by a bounded mechanical check). -/
  decAccepts : DecidablePred accepts

attribute [instance] LocalChecker.decAccepts

/-- Boolean certification readout produced by a mechanical checker. -/
def LocalChecker.certify {Step : Type*} (C : LocalChecker Step) (t : ProofTrace Step) : Bool :=
  decide (C.accepts t)

theorem LocalChecker.certify_eq_true_iff {Step : Type*} (C : LocalChecker Step)
    (t : ProofTrace Step) : C.certify t = true ↔ C.accepts t := by
  simp [LocalChecker.certify]

/-- A sound checker links acceptance of a trace to the truth of a target proposition. -/
structure SoundChecker (Step : Type*) (Claim : Prop) extends LocalChecker Step where
  /-- Soundness: every accepted trace establishes `Claim`. -/
  sound : ∀ t, accepts t → Claim

/-- Formal content of "the proof is mechanical proof that the idea exists":
a certified trace accepted by a sound checker proves the existence (`Claim`, or
inhabitation `Nonempty S`) of the certified mathematical object. -/
theorem certified_trace_proves_existence {Step : Type*} {Claim : Prop}
    (C : SoundChecker Step Claim) (t : ProofTrace Step) (hcert : C.certify t = true) :
    Claim :=
  C.sound t ((C.certify_eq_true_iff t).mp hcert)

/-- Existential specialisation: certifying `Nonempty S` guarantees a mathematical
structure `S` exists without exhibiting or fixing a canonical choice from the trace. -/
theorem certified_trace_nonempty {Step : Type*} {S : Type*}
    (C : SoundChecker Step (Nonempty S)) (t : ProofTrace Step)
    (hcert : C.certify t = true) : Nonempty S :=
  certified_trace_proves_existence C t hcert

/-- Non-determination from inhabitation alone: whenever a certified specification `Spec`
admits two distinct realisations `s₁ ≠ s₂`, no function of the trace can recover the
realisation from certification alone. -/
theorem existence_does_not_fix_realisation {Step S : Type*}
    (Spec : S → Prop) {s₁ s₂ : S} (h₁ : Spec s₁) (h₂ : Spec s₂) (hne : s₁ ≠ s₂)
    (t : ProofTrace Step) :
    ¬ ∃ recover : ProofTrace Step → S, ∀ s, Spec s → recover t = s := by
  rintro ⟨recover, hrec⟩
  exact hne ((hrec s₁ h₁).symm.trans (hrec s₂ h₂))

/-! ### 2. Distinct wholes share every trace-level cut readout -/

/-- Instantiation of `Whole.cuts_do_not_fix_whole` and the flattening-rank theorems:
for every field `K` and `n ≥ 2`, `n × n` matrix multiplication and `n²`-channel
pointwise multiplication share identical flattening ranks `(n², n², n²)` across
all three cuts, yet no linear re-encoding relates them. -/
theorem distinct_wholes_same_cuts (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    let μ := LinearMap.mul K (Matrix (Fin n) (Fin n) K)
    let δ := Whole.diagLaw (Fin (n * n)) K
    (Module.finrank K (LinearMap.range (Whole.flattening₁ μ)) = n * n ∧
      Module.finrank K (LinearMap.range (Whole.flattening₂ μ)) = n * n ∧
      Module.finrank K (LinearMap.range (Whole.flattening₃ μ)) = n * n) ∧
    (Module.finrank K (LinearMap.range (Whole.flattening₁ δ)) = n * n ∧
      Module.finrank K (LinearMap.range (Whole.flattening₂ δ)) = n * n ∧
      Module.finrank K (LinearMap.range (Whole.flattening₃ δ)) = n * n) ∧
    ¬ ∃ (P Q : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin (n * n) → K))
        (R : (Fin (n * n) → K) →ₗ[K] Matrix (Fin n) (Fin n) K),
        ∀ A B, A * B = R (P A * Q B) := by
  have hm := Whole.matrix_mul_flattening_ranks K n
  have hd := Whole.diag_law_flattening_ranks K n
  exact ⟨⟨hm.1, hm.2.1, hm.2.2.1⟩, ⟨hd.1, hd.2.1, hd.2.2.1⟩, Whole.cuts_do_not_fix_whole hn⟩

/-- No trace-level readout that sees only the triple of flattening ranks can distinguish
`n × n` matrix multiplication from `n²`-channel pointwise multiplication for `n ≥ 2`. -/
theorem cut_readout_does_not_separate_wholes (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    {Out : Type*} (readout : ℕ × ℕ × ℕ → Out) :
    let μ := LinearMap.mul K (Matrix (Fin n) (Fin n) K)
    let δ := Whole.diagLaw (Fin (n * n)) K
    readout (Module.finrank K (LinearMap.range (Whole.flattening₁ μ)),
             Module.finrank K (LinearMap.range (Whole.flattening₂ μ)),
             Module.finrank K (LinearMap.range (Whole.flattening₃ μ))) =
    readout (Module.finrank K (LinearMap.range (Whole.flattening₁ δ)),
             Module.finrank K (LinearMap.range (Whole.flattening₂ δ)),
             Module.finrank K (LinearMap.range (Whole.flattening₃ δ))) ∧
    ¬ ∃ (P Q : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin (n * n) → K))
        (R : (Fin (n * n) → K) →ₗ[K] Matrix (Fin n) (Fin n) K),
        ∀ A B, A * B = R (P A * Q B) := by
  have hm := Whole.matrix_mul_flattening_ranks K n
  have hd := Whole.diag_law_flattening_ranks K n
  refine ⟨?_, Whole.cuts_do_not_fix_whole hn⟩
  rw [hm.1, hm.2.1, hm.2.2.1, hd.1, hd.2.1, hd.2.2.1]

/-- The separation between wholes and simultaneous-diagonal (part-by-part) laws survives
entrywise real limits (instantiating `Whole.witness_not_limit_of_simultaneous_diagonal`). -/
theorem whole_obstruction_survives_limits :
    Whole.separatingTest (Whole.leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Whole.leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)))
      (Whole.leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))) ≠ 0 ∧
    ¬ ∃ (U V : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        (d : ℕ → Fin 3 → (Fin 2 × Fin 2) → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
        (∀ k i, Mseq k i = U k * Matrix.diagonal (d k i) * V k) ∧
        let M : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
          ![Whole.leftMulMatrix 1,
            Whole.leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)),
            Whole.leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]
        ∀ i r c, Filter.Tendsto (fun k => Mseq k i r c) Filter.atTop (nhds (M i r c)) :=
  ⟨Whole.separatingTest_witness_ne_zero (R := ℝ),
   Whole.witness_not_limit_of_simultaneous_diagonal⟩

/-! ### 3. Matched readout versus proper-subset readouts (Paper Section 3.2) -/

/-- Sign product `∏ i, (if x i then -1 else 1)` encoded as Boolean XOR parity on `Fin n → Bool`. -/
def signParity {n : ℕ} (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

/-- Flipping coordinate `j` of a Boolean tuple `x`. -/
def flipCoord {n : ℕ} (j : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x j (!x j)

theorem flipCoord_involutive {n : ℕ} (j : Fin n) :
    Function.Involutive (flipCoord j) := by
  intro x
  funext i
  by_cases h : i = j
  · subst h; simp [flipCoord]
  · simp [flipCoord, h]

theorem flipCoord_eq_on_ne {n : ℕ} {j i : Fin n} (h : i ≠ j) (x : Fin n → Bool) :
    flipCoord j x i = x i := by
  simp [flipCoord, h]

private theorem foldl_xor_comm_init {α : Type*} (f : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc a => xor acc (f a)) b =
      xor b (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (xor b (f a)), ih (xor false (f a))]
    cases b <;> cases f a <;> simp

private theorem foldl_xor_flip_unique {n : ℕ} (j : Fin n) (x : Fin n → Bool)
    (l : List (Fin n)) (hnodup : l.Nodup) :
    l.foldl (fun acc i => xor acc (flipCoord j x i)) false =
      if j ∈ l then !(l.foldl (fun acc i => xor acc (x i)) false)
      else l.foldl (fun acc i => xor acc (x i)) false := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    have iht := ih hnodup.2
    simp only [List.foldl_cons]
    rw [foldl_xor_comm_init (flipCoord j x) t, foldl_xor_comm_init x t, iht]
    by_cases haj : a = j
    · subst haj
      have hnot : a ∉ t := hnodup.1
      simp only [List.mem_cons, true_or, ↓reduceIte, hnot, flipCoord, Function.update_self]
      cases x a <;> cases t.foldl (fun acc i => xor acc (x i)) false <;> rfl
    · have hne : j ≠ a := Ne.symm haj
      simp only [List.mem_cons, hne, false_or, flipCoord, Function.update_of_ne (Ne.symm hne)]
      by_cases hjt : j ∈ t
      · simp only [hjt, ↓reduceIte]
        cases x a <;> cases t.foldl (fun acc i => xor acc (x i)) false <;> rfl
      · simp only [hjt, ↓reduceIte]

/-- Flipping any single coordinate flips the global sign parity. -/
theorem signParity_flipCoord {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    signParity (flipCoord j x) = !(signParity x) := by
  unfold signParity
  rw [foldl_xor_flip_unique j x (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

/-- Paper Section 3.2 (matched readout vs partial readout): for any proper subset `S`
of the `n` sign coordinates and any observed values `v` on `S`, the completions of `v`
with hidden parity `false` and the completions with hidden parity `true` are in exact
bijection (hence have equal cardinality). Every proper subset readout registers zero
information about the hidden parity `Y`. -/
theorem parity_proper_subset_balanced {n : ℕ} (S : Finset (Fin n)) (hS : S ≠ Finset.univ)
    (v : Fin n → Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool => (∀ i ∈ S, x i = v i) ∧ signParity x = false)).card =
    (Finset.univ.filter (fun x : Fin n → Bool => (∀ i ∈ S, x i = v i) ∧ signParity x = true)).card := by
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hS (Finset.eq_univ_iff_forall.mpr fun i => hsub (Finset.mem_univ i))
  obtain ⟨j, hj⟩ := hne
  have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
  refine Finset.card_bij (fun x _ => flipCoord j x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨fun i hi => ?_, ?_⟩
    · have hij : i ≠ j := fun heq => hjS (heq ▸ hi)
      rw [flipCoord_eq_on_ne hij, hx.1 i hi]
    · rw [signParity_flipCoord, hx.2]; rfl
  · intro x₁ _ x₂ _ h
    exact (flipCoord_involutive j).injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨flipCoord j y, ?_, flipCoord_involutive j y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i hi => ?_, ?_⟩
    · have hij : i ≠ j := fun heq => hjS (heq ▸ hi)
      rw [flipCoord_eq_on_ne hij, hy.1 i hi]
    · rw [signParity_flipCoord, hy.2]; rfl

/-- By contrast, the matched readout (the product of all `n` coordinates) determines
the hidden parity `Y` uniquely: no function of a proper subset `S` can compute `signParity`. -/
theorem parity_not_function_of_proper_subset {n : ℕ} (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    ¬ ∃ f : (S → Bool) → Bool, ∀ x : Fin n → Bool, f (fun i => x i.1) = signParity x := by
  rintro ⟨f, hf⟩
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hS (Finset.eq_univ_iff_forall.mpr fun i => hsub (Finset.mem_univ i))
  obtain ⟨j, hj⟩ := hne
  have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
  let x₀ : Fin n → Bool := fun _ => false
  have hsame : (fun i : S => flipCoord j x₀ i.1) = (fun i : S => x₀ i.1) := by
    funext i
    have hij : i.1 ≠ j := fun heq => hjS (heq ▸ i.2)
    exact flipCoord_eq_on_ne hij x₀
  have h1 := hf (flipCoord j x₀)
  have h2 := hf x₀
  rw [hsame] at h1
  have hcontra : signParity (flipCoord j x₀) = signParity x₀ := h1.symm.trans h2
  rw [signParity_flipCoord] at hcontra
  cases h : signParity x₀ <;> simp [h] at hcontra

/-! ### 4. Factored multilinear product (Paper Section 4.3) -/

/-- Paper Section 4.3: a factored product `∏ i, (1 + x i)` over `n` variables expands
into the sum of all multilinear interaction products `∏ i ∈ s, x i` over subsets
`s ⊆ Fin n`. (The `2^n` term count and exact `2n - 1` binary operation count are
proved in `factored_product_term_count` and `factoredProductExpr_opCount` below.) -/
theorem factored_product_expansion {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) :
    (∏ i : Fin n, (1 + x i)) = ∑ s : Finset (Fin n), ∏ i ∈ s, x i := by
  have h := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n))) (f := x)
  simpa [Finset.powerset_univ] using h

/-- The number of multilinear interaction terms in the expanded sum is `2^n`. -/
theorem factored_product_term_count (n : ℕ) :
    Fintype.card (Finset (Fin n)) = 2 ^ n := by
  simp

/-- Minimal arithmetic expression tree with constant `1`, variables indexed by `α`,
binary addition, and binary multiplication. -/
inductive ArithExpr (α : Type*) where
  | one : ArithExpr α
  | var : α → ArithExpr α
  | add : ArithExpr α → ArithExpr α → ArithExpr α
  | mul : ArithExpr α → ArithExpr α → ArithExpr α

namespace ArithExpr

/-- Evaluate an arithmetic expression in any semiring `R`. -/
def eval {α R : Type*} [Semiring R] (x : α → R) : ArithExpr α → R
  | one => 1
  | var i => x i
  | add e₁ e₂ => eval x e₁ + eval x e₂
  | mul e₁ e₂ => eval x e₁ * eval x e₂

/-- Number of binary additions in an arithmetic expression. -/
def addCount {α : Type*} : ArithExpr α → ℕ
  | one => 0
  | var _ => 0
  | add e₁ e₂ => 1 + addCount e₁ + addCount e₂
  | mul e₁ e₂ => addCount e₁ + addCount e₂

/-- Number of binary multiplications in an arithmetic expression. -/
def mulCount {α : Type*} : ArithExpr α → ℕ
  | one => 0
  | var _ => 0
  | add e₁ e₂ => mulCount e₁ + mulCount e₂
  | mul e₁ e₂ => 1 + mulCount e₁ + mulCount e₂

/-- Total number of binary arithmetic operations (additions plus multiplications). -/
def opCount {α : Type*} (e : ArithExpr α) : ℕ :=
  e.addCount + e.mulCount

end ArithExpr

/-- Factored expression tree for `∏ a ∈ l, (1 + x a)`. -/
def factoredProductExprList {α : Type*} : List α → ArithExpr α
  | [] => ArithExpr.one
  | [a] => ArithExpr.add ArithExpr.one (ArithExpr.var a)
  | a :: b :: rest =>
      ArithExpr.mul (ArithExpr.add ArithExpr.one (ArithExpr.var a))
        (factoredProductExprList (b :: rest))

private theorem eval_factoredProductExprList {α R : Type*} [CommRing R] (x : α → R) :
    ∀ l : List α, (factoredProductExprList l).eval x = (l.map (fun a => 1 + x a)).prod
  | [] => by simp [factoredProductExprList, ArithExpr.eval]
  | [a] => by simp [factoredProductExprList, ArithExpr.eval]
  | a :: b :: rest => by
      have ih := eval_factoredProductExprList x (b :: rest)
      simp only [factoredProductExprList, ArithExpr.eval]
      rw [ih]
      simp

private theorem addCount_factoredProductExprList {α : Type*} :
    ∀ l : List α, (factoredProductExprList l).addCount = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
      have ih := addCount_factoredProductExprList (b :: rest)
      simp only [factoredProductExprList, ArithExpr.addCount]
      rw [ih]
      simp [List.length_cons]
      omega

private theorem mulCount_factoredProductExprList {α : Type*} :
    ∀ l : List α, (factoredProductExprList l).mulCount = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
      have ih := mulCount_factoredProductExprList (b :: rest)
      simp only [factoredProductExprList, ArithExpr.mulCount]
      rw [ih]
      simp [List.length_cons]
      omega

/-- Explicit factored expression tree computing `∏ i : Fin n, (1 + x i)`. -/
def factoredProductExpr (n : ℕ) : ArithExpr (Fin n) :=
  factoredProductExprList (List.finRange n)

/-- Evaluating `factoredProductExpr n` equals `∏ i : Fin n, (1 + x i)` in every
commutative ring `R`. -/
theorem eval_factoredProductExpr {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) :
    (factoredProductExpr n).eval x = ∏ i : Fin n, (1 + x i) := by
  unfold factoredProductExpr
  rw [eval_factoredProductExprList]
  have htoFinset : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp
  rw [← htoFinset, List.prod_toFinset (f := fun i => 1 + x i) (List.nodup_finRange n)]

/-- `factoredProductExpr n` uses exactly `n` binary additions. -/
theorem factoredProductExpr_addCount (n : ℕ) :
    (factoredProductExpr n).addCount = n := by
  unfold factoredProductExpr
  rw [addCount_factoredProductExprList, List.length_finRange]

/-- `factoredProductExpr n` uses exactly `n - 1` binary multiplications. -/
theorem factoredProductExpr_mulCount (n : ℕ) :
    (factoredProductExpr n).mulCount = n - 1 := by
  unfold factoredProductExpr
  rw [mulCount_factoredProductExprList, List.length_finRange]

/-- For every `n ≥ 1`, `factoredProductExpr n` uses exactly `2 * n - 1` binary
arithmetic operations (`n` additions and `n - 1` multiplications). -/
theorem factoredProductExpr_opCount {n : ℕ} (hn : 1 ≤ n) :
    (factoredProductExpr n).opCount = 2 * n - 1 := by
  unfold ArithExpr.opCount
  rw [factoredProductExpr_addCount, factoredProductExpr_mulCount]
  omega

/-- Paper Section 4.3 combined statement: for `n ≥ 1`, `factoredProductExpr n`
evaluates to the `2^n`-term multilinear expansion `∑ s : Finset (Fin n), ∏ i ∈ s, x i`
while using `n` additions and `n - 1` multiplications (`2n - 1` binary operations). -/
theorem factored_product_expansion_and_ops {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → R) :
    (factoredProductExpr n).eval x = ∑ s : Finset (Fin n), ∏ i ∈ s, x i ∧
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
    (factoredProductExpr n).addCount = n ∧
    (factoredProductExpr n).mulCount = n - 1 ∧
    (factoredProductExpr n).opCount = 2 * n - 1 :=
  ⟨(eval_factoredProductExpr n x).trans (factored_product_expansion n x),
   factored_product_term_count n,
   factoredProductExpr_addCount n,
   factoredProductExpr_mulCount n,
   factoredProductExpr_opCount hn⟩

end Unification.BitFromIt.InformationVsIdea

#print axioms Unification.BitFromIt.InformationVsIdea.LocalChecker.certify_eq_true_iff
#print axioms Unification.BitFromIt.InformationVsIdea.certified_trace_proves_existence
#print axioms Unification.BitFromIt.InformationVsIdea.certified_trace_nonempty
#print axioms Unification.BitFromIt.InformationVsIdea.existence_does_not_fix_realisation
#print axioms Unification.BitFromIt.InformationVsIdea.distinct_wholes_same_cuts
#print axioms Unification.BitFromIt.InformationVsIdea.cut_readout_does_not_separate_wholes
#print axioms Unification.BitFromIt.InformationVsIdea.whole_obstruction_survives_limits
#print axioms Unification.BitFromIt.InformationVsIdea.flipCoord_involutive
#print axioms Unification.BitFromIt.InformationVsIdea.flipCoord_eq_on_ne
#print axioms Unification.BitFromIt.InformationVsIdea.signParity_flipCoord
#print axioms Unification.BitFromIt.InformationVsIdea.parity_proper_subset_balanced
#print axioms Unification.BitFromIt.InformationVsIdea.parity_not_function_of_proper_subset
#print axioms Unification.BitFromIt.InformationVsIdea.factored_product_expansion
#print axioms Unification.BitFromIt.InformationVsIdea.factored_product_term_count
#print axioms Unification.BitFromIt.InformationVsIdea.eval_factoredProductExpr
#print axioms Unification.BitFromIt.InformationVsIdea.factoredProductExpr_addCount
#print axioms Unification.BitFromIt.InformationVsIdea.factoredProductExpr_mulCount
#print axioms Unification.BitFromIt.InformationVsIdea.factoredProductExpr_opCount
#print axioms Unification.BitFromIt.InformationVsIdea.factored_product_expansion_and_ops
