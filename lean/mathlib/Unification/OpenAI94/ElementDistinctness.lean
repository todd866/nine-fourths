import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OpenAI 9/4 Preprint: Element Distinctness and Trivalent Tensor Networks

This module formalizes the definitions and open proposition statements for **Theorem 2.2**
(*Volume of list distinctness*) of OpenAI's unrefereed preprint *The matrix multiplication
exponent is nine fourths* (24 Nov 2026, Section 2.1 p. 7 & Section 4 pp. 12–15) together with its
Boolean-circuit consequence for the **Element Distinctness** problem.

## Contents

1. **Boolean circuits (`BoolCircuit`):** fan-in-2 straight-line Boolean circuits over the full
   binary basis `B₂` (unrestricted depth, unrestricted fan-out), plus De Morgan basis restriction
   `IsDeMorgan`.
2. **Element Distinctness (`elementDistinctness`, `listDistinctness`, `listDistinctnessBatch`):**
   pairwise distinctness on `m` words of `b` bits, specializing to `D_w` on `2^w` words of `2w`
   bits (`n_w = 2^w * (2w)` exterior bits), with non-vacuity and pigeonhole sanity lemmas.
3. **Trivalent bit-tensor networks (`TrivalentNet`):** exact half-edge-paired trivalent tensor
   networks over a commutative ring `k` (matching Section 2.1 of `obstruction.tex`), tensor
   products with volume additivity, and `minTrivalentVolume`.
4. **Exact circuit-to-network translation (`exists_trivalentNet_of_boolCircuit`):** proves that
   every fan-in-2 `B₂` circuit of size `s` on `n` input bits translates over every commutative
   ring `k` into a paired trivalent network representing its `{0, 1}` indicator with volume
   `≤ 4 * n + 9 * s + 4`.
5. **Open preprint statements (statements only, no proofs claimed here):**
   - `Theorem_2_2_VolumeOfListDistinctness`: exact statement of Theorem 2.2 (`thm:many`, p. 7).
   - `ElementDistinctnessPolylogCircuitLowerBound` & `ElementDistinctnessSuperlinearCircuitLowerBound`:
     superlinear `Ω(N (log₂ N)^σ)` gate lower bounds for general `B₂` Boolean circuits deciding `D_w`.
   - `theorem_2_2_implies_polylog_circuit_lower_bound` &
     `theorem_2_2_implies_superlinear_circuit_lower_bound`: machine-checked derivations showing
     that Theorem 2.2 over `ZMod 2` (at `t = 1`) formally implies the Boolean-circuit lower bounds.

All proved lemmas depend only on Lean's standard three foundations. The open preprint claims
are defined as `Prop` values with no postulates and no proof shortcuts.
-/

namespace Unification.OpenAI94

open scoped BigOperators

/-! ## Section 1: Fan-in-2 Boolean Circuits over the Full Binary Basis `B₂` -/

/-- A single-output fan-in-2 straight-line Boolean circuit on `n` input bits over the full
binary basis `B₂` (arbitrary binary Boolean gates, unrestricted depth, unrestricted fan-out).
Node `i < n` is input bit `i`; node `n + k` (`k < size`) is gate `k` taking two earlier nodes. -/
structure BoolCircuit (n : ℕ) where
  /-- Number of binary logic gates. -/
  size : ℕ
  /-- Binary Boolean function at gate `k`. -/
  op : Fin size → Bool → Bool → Bool
  /-- First input node of gate `k` (strictly earlier than `n + k`). -/
  src₁ : (k : Fin size) → Fin (n + k.val)
  /-- Second input node of gate `k` (strictly earlier than `n + k`). -/
  src₂ : (k : Fin size) → Fin (n + k.val)
  /-- Designated output node. -/
  out : Fin (n + size)

namespace BoolCircuit

variable {n : ℕ} (C : BoolCircuit n)

/-- Value of node `i` on input `x : Fin n → Bool`. -/
def val (x : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then x ⟨i, h⟩
  else if h' : i - n < C.size then
    C.op ⟨i - n, h'⟩ (val x (C.src₁ ⟨i - n, h'⟩).val) (val x (C.src₂ ⟨i - n, h'⟩).val)
  else false
termination_by i
decreasing_by
  · have hlt := (C.src₁ ⟨i - n, h'⟩).isLt
    simp only [Fin.val_mk] at hlt
    omega
  · have hlt := (C.src₂ ⟨i - n, h'⟩).isLt
    simp only [Fin.val_mk] at hlt
    omega

/-- Output bit of the circuit on input `x`. -/
def eval (x : Fin n → Bool) : Bool := C.val x C.out.val

/-- The circuit `C` computes the Boolean function `f`. -/
def Computes (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, C.eval x = f x

/-- A gate lies in the De Morgan basis `U₂` (constants, unary NOT on either input, AND, OR). -/
def IsDeMorganOp (g : Bool → Bool → Bool) : Prop :=
  g = (fun _ _ => false) ∨ g = (fun _ _ => true) ∨
  g = (fun a _ => a) ∨ g = (fun _ b => b) ∨
  g = (fun a _ => !a) ∨ g = (fun _ b => !b) ∨
  g = (fun a b => a && b) ∨ g = (fun a b => a || b)

/-- A circuit uses only gates from the De Morgan basis `U₂`. -/
def IsDeMorgan : Prop :=
  ∀ k : Fin C.size, IsDeMorganOp (C.op k)

/-- Input wire `b` of gate `k`, viewed as a node index in `Fin (n + C.size)`. -/
def srcNode (k : Fin C.size) (b : Bool) : Fin (n + C.size) :=
  Fin.castLE (by omega) (if b then C.src₂ k else C.src₁ k)

theorem srcNode_lt (k : Fin C.size) (b : Bool) : (C.srcNode k b).val < n + k.val := by
  unfold srcNode
  cases b <;> simp [(C.src₁ k).isLt, (C.src₂ k).isLt]

theorem val_input (x : Fin n → Bool) (i : Fin n) : C.val x i.val = x i := by
  rw [val]
  simp [i.isLt]

theorem val_gate (x : Fin n → Bool) (k : Fin C.size) :
    C.val x (n + k.val) =
      C.op k (C.val x (C.srcNode k false).val) (C.val x (C.srcNode k true).val) := by
  rw [val]
  have h1 : ¬ (n + k.val < n) := by omega
  have h2 : n + k.val - n < C.size := by omega
  rw [dite_eq_right h1, dite_eq_left h2]
  have hk : (⟨n + k.val - n, h2⟩ : Fin C.size) = k := Fin.ext (by simp)
  rw [hk]
  simp [srcNode]

/-- A 0-gate circuit computing the `i`-th input projection. -/
def proj (i : Fin n) : BoolCircuit n where
  size := 0
  op := Fin.elim0
  src₁ := fun k => Fin.elim0 k
  src₂ := fun k => Fin.elim0 k
  out := Fin.cast (by omega) i

theorem proj_computes (i : Fin n) : (BoolCircuit.proj i).Computes (fun x => x i) := by
  intro x
  unfold eval
  change (BoolCircuit.proj i).val x i.val = x i
  exact (BoolCircuit.proj i).val_input x i

end BoolCircuit

/-- Minimum fan-in-2 `B₂` circuit size of a Boolean function `f`. -/
noncomputable def minCircuitSize {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {s : ℕ | ∃ C : BoolCircuit n, C.size = s ∧ C.Computes f}

theorem minCircuitSize_le {n : ℕ} {f : (Fin n → Bool) → Bool}
    (C : BoolCircuit n) (hC : C.Computes f) : minCircuitSize f ≤ C.size :=
  Nat.sInf_le ⟨C, rfl, hC⟩

theorem minCircuitSize_proj {n : ℕ} (i : Fin n) :
    minCircuitSize (fun x : Fin n → Bool => x i) = 0 :=
  Nat.eq_zero_of_le_zero (minCircuitSize_le (BoolCircuit.proj i) (BoolCircuit.proj_computes i))

/-! ## Section 2: Element Distinctness and `D_w` -/

/-- Extract the `i`-th word of width `b` bits from a flat input of `m * b` bits. -/
def wordAt (m b : ℕ) (x : Fin (m * b) → Bool) (i : Fin m) : Fin b → Bool :=
  fun j => x ⟨i.val * b + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hmul : (i.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b hi
    have hj : j.val < b := j.isLt
    linarith [Nat.add_mul i.val 1 b]⟩

/-- Element Distinctness on `m` words of `b` bits: returns `true` iff all `m` words are
pairwise distinct. -/
def elementDistinctness (m b : ℕ) (x : Fin (m * b) → Bool) : Bool :=
  decide (Function.Injective (wordAt m b x))

theorem elementDistinctness_eq_true_iff (m b : ℕ) (x : Fin (m * b) → Bool) :
    elementDistinctness m b x = true ↔ Function.Injective (wordAt m b x) := by
  simp [elementDistinctness]

theorem elementDistinctness_eq_false_iff (m b : ℕ) (x : Fin (m * b) → Bool) :
    elementDistinctness m b x = false ↔ ¬ Function.Injective (wordAt m b x) := by
  simp [elementDistinctness]

/-- Sanity lemma (pigeonhole): if `2^b < m`, no list of `m` words of `b` bits can be pairwise
distinct, so `elementDistinctness m b` is identically `false`. -/
theorem elementDistinctness_false_of_pigeonhole {m b : ℕ} (h : 2 ^ b < m)
    (x : Fin (m * b) → Bool) : elementDistinctness m b x = false := by
  rw [elementDistinctness_eq_false_iff]
  intro hinj
  have hcard := Fintype.card_le_of_injective (wordAt m b x) hinj
  simp [Fintype.card_bool] at hcard
  omega

/-- Number of exterior input bits `n_w = 2^w * (2w)` of OpenAI's list-distinctness tensor `D_w`. -/
abbrev listInputBits (w : ℕ) : ℕ := 2 ^ w * (2 * w)

theorem listInputBits_eq (w : ℕ) : listInputBits w = 2 * w * 2 ^ w := by
  ring

theorem listInputBits_pos {w : ℕ} (hw : 1 ≤ w) : 0 < listInputBits w := by
  positivity

/-- OpenAI's Boolean list-distinctness predicate `D_w` on `2^w` words of `2w` bits. -/
def listDistinctness (w : ℕ) : (Fin (listInputBits w) → Bool) → Bool :=
  elementDistinctness (2 ^ w) (2 * w)

/-- The `t`-fold tensor power `D_w^{\otimes t}` over a commutative ring `k`: evaluates to `1`
iff each of `t` independent lists of `2^w` words of `2w` bits has pairwise distinct words. -/
def listDistinctnessBatch (k : Type*) [CommRing k] (w t : ℕ)
    (x : Fin (t * listInputBits w) → Bool) : k :=
  ∏ r : Fin t,
    if listDistinctness w (fun i => x ⟨r.val * listInputBits w + i.val, by
      have hr : r.val + 1 ≤ t := r.isLt
      have hmul : (r.val + 1) * listInputBits w ≤ t * listInputBits w :=
        Nat.mul_le_mul_right (listInputBits w) hr
      have hi : i.val < listInputBits w := i.isLt
      linarith [Nat.add_mul r.val 1 (listInputBits w)]⟩)
    then (1 : k) else 0

/-- Sanity lemma (non-vacuity of `listDistinctness`): for every `w ≥ 1`, there exist inputs
accepted (`true`) and rejected (`false`) by `listDistinctness w`. -/
theorem listDistinctness_nontrivial {w : ℕ} (hw : 1 ≤ w) :
    (∃ x, listDistinctness w x = true) ∧ (∃ y, listDistinctness w y = false) := by
  constructor
  · refine ⟨fun idx => Nat.testBit (idx.val / (2 * w)) (idx.val % (2 * w)), ?_⟩
    rw [listDistinctness, elementDistinctness_eq_true_iff]
    intro i₁ i₂ hEq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro bit
    by_cases hbit : bit < w
    · have hbit2 : bit < 2 * w := by omega
      have h := congrFun hEq ⟨bit, hbit2⟩
      simp only [wordAt] at h
      have hdiv1 : (i₁.val * (2 * w) + bit) / (2 * w) = i₁.val := by
        rw [Nat.mul_comm i₁.val (2 * w), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hbit2,
          add_zero]
      have hmod1 : (i₁.val * (2 * w) + bit) % (2 * w) = bit := by
        rw [Nat.mul_comm i₁.val (2 * w), Nat.mul_add_mod, Nat.mod_eq_of_lt hbit2]
      have hdiv2 : (i₂.val * (2 * w) + bit) / (2 * w) = i₂.val := by
        rw [Nat.mul_comm i₂.val (2 * w), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hbit2,
          add_zero]
      have hmod2 : (i₂.val * (2 * w) + bit) % (2 * w) = bit := by
        rw [Nat.mul_comm i₂.val (2 * w), Nat.mul_add_mod, Nat.mod_eq_of_lt hbit2]
      rw [hdiv1, hmod1, hdiv2, hmod2] at h
      exact h
    · have h1 : i₁.val < 2 ^ bit :=
        lt_of_lt_of_le i₁.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : i₂.val < 2 ^ bit :=
        lt_of_lt_of_le i₂.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  · refine ⟨fun _ => false, ?_⟩
    rw [listDistinctness, elementDistinctness_eq_false_iff]
    intro hinj
    have h2 : 2 ≤ 2 ^ w := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) hw
      simpa using this
    have h01 : (⟨0, by omega⟩ : Fin (2 ^ w)) = ⟨1, by omega⟩ := hinj (by funext j; rfl)
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega

/-! ## Section 3: Trivalent Bit-Tensor Networks over a Commutative Ring `k` -/

/-- A paired trivalent bit-tensor network over `k` with `e` named exterior bits (matching
Section 2.1 of OpenAI's preprint `obstruction.tex`, p. 7). Every vertex has arity at most `3`;
every internal wire pairs exactly two argument positions (`Wire × Bool`), and every exterior bit
occupies exactly one unpaired position (`Fin e`). -/
structure TrivalentNet (k : Type*) (e : ℕ) where
  /-- Finite type of network vertices. -/
  Vert : Type
  [finVert : Fintype Vert]
  [decVert : DecidableEq Vert]
  /-- Finite type of internal bit wires. -/
  Wire : Type
  [finWire : Fintype Wire]
  [decWire : DecidableEq Wire]
  /-- Arity of each vertex, at most `3`. -/
  arity : Vert → Fin 4
  /-- Half-edge pairing bijection: every port attaches either to a unique exterior bit or to one
  of the two ends (`false`/`true`) of a unique internal wire. -/
  wiring : (Σ v : Vert, Fin (arity v).val) ≃ Fin e ⊕ (Wire × Bool)
  /-- Bit tensor (table `{0, 1}^{arity v} → k`) at each vertex. -/
  table : (v : Vert) → (Fin (arity v).val → Bool) → k

attribute [instance] TrivalentNet.finVert TrivalentNet.decVert
  TrivalentNet.finWire TrivalentNet.decWire

namespace TrivalentNet

variable {k : Type*} {e : ℕ}

/-- Number of vertices plus exterior bits (preprint Section 2.1 "size"). -/
def size (N : TrivalentNet k e) : ℕ := Fintype.card N.Vert + e

/-- Number of vertices plus all wires, internal and exterior (preprint Section 2.1 "volume"). -/
def volume (N : TrivalentNet k e) : ℕ := Fintype.card N.Vert + Fintype.card N.Wire + e

theorem size_le_volume (N : TrivalentNet k e) : N.size ≤ N.volume := by
  unfold size volume
  omega

/-- Tensor represented by `N`: for fixed exterior bits `x`, sum over all internal wire
assignments `z` of the product of vertex tables. -/
def eval [CommRing k] (N : TrivalentNet k e) (x : Fin e → Bool) : k :=
  ∑ z : N.Wire → Bool,
    ∏ v : N.Vert,
      N.table v (fun p =>
        match N.wiring ⟨v, p⟩ with
        | Sum.inl i => x i
        | Sum.inr (w, _) => z w)

/-- `N` represents the bit tensor `T : (Fin e → Bool) → k`. -/
def Represents [CommRing k] (N : TrivalentNet k e) (T : (Fin e → Bool) → k) : Prop :=
  ∀ x : Fin e → Bool, N.eval x = T x

/-- Equivalence rearranging `(A ⊕ B) ⊕ (C ⊕ D)` into `(A ⊕ C) ⊕ (B ⊕ D)`. -/
private def sumFourSwap (A B C D : Type*) : (A ⊕ B) ⊕ (C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inl c) => Sum.inl (Sum.inr c)
    | Sum.inr (Sum.inr d) => Sum.inr (Sum.inr d)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr c) => Sum.inr (Sum.inl c)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
    | Sum.inr (Sum.inr d) => Sum.inr (Sum.inr d)
  left_inv x := by rcases x with (a | b) | (c | d) <;> rfl
  right_inv x := by rcases x with (a | c) | (b | d) <;> rfl

/-- Disjoint tensor product of two trivalent networks `N₁` and `N₂`. -/
def tensor {e₁ e₂ : ℕ} (N₁ : TrivalentNet k e₁) (N₂ : TrivalentNet k e₂) :
    TrivalentNet k (e₁ + e₂) where
  Vert := N₁.Vert ⊕ N₂.Vert
  Wire := N₁.Wire ⊕ N₂.Wire
  arity := Sum.elim N₁.arity N₂.arity
  wiring :=
    (Equiv.sumSigmaDistrib (fun v => Fin (Sum.elim N₁.arity N₂.arity v).val)).trans <|
    (Equiv.sumCongr N₁.wiring N₂.wiring).trans <|
    (sumFourSwap (Fin e₁) (N₁.Wire × Bool) (Fin e₂) (N₂.Wire × Bool)).trans <|
    Equiv.sumCongr finSumFinEquiv (Equiv.sumProdDistrib N₁.Wire N₂.Wire Bool).symm
  table := fun v => match v with
    | Sum.inl v₁ => N₁.table v₁
    | Sum.inr v₂ => N₂.table v₂

/-- Volume is strictly additive under disjoint tensor product of networks. -/
theorem volume_tensor {e₁ e₂ : ℕ} (N₁ : TrivalentNet k e₁) (N₂ : TrivalentNet k e₂) :
    (N₁.tensor N₂).volume = N₁.volume + N₂.volume := by
  unfold volume tensor
  simp only [Fintype.card_sum]
  ring

end TrivalentNet

/-- Minimum trivalent volume `vol_k(T)` over `k` (preprint Section 2.1, p. 7). -/
noncomputable def minTrivalentVolume (k : Type*) [CommRing k] {e : ℕ}
    (T : (Fin e → Bool) → k) : ℕ :=
  sInf {v : ℕ | ∃ N : TrivalentNet k e, N.volume = v ∧ N.Represents T}

theorem minTrivalentVolume_le {k : Type*} [CommRing k] {e : ℕ}
    {T : (Fin e → Bool) → k} (N : TrivalentNet k e) (hN : N.Represents T) :
    minTrivalentVolume k T ≤ N.volume :=
  Nat.sInf_le ⟨N, rfl, hN⟩

/-! ## Section 4: Exact Translation from Boolean Circuits to Trivalent Tensor Networks -/

section CircuitToNet

variable {k : Type*} [CommRing k] {n : ℕ} (C : BoolCircuit n)

/-- Consumer slots of `C`: `2 * C.size` gate input slots plus `1` final output pin slot. -/
private abbrev CSlot := Fin (2 * C.size + 1)

/-- The circuit node read by each consumer slot. -/
private def slotTarget (c : CSlot C) : Fin (n + C.size) :=
  if h : c.val < 2 * C.size then
    C.srcNode ⟨c.val / 2, by omega⟩ (decide (c.val % 2 = 1))
  else
    C.out

/-- Fan-out (number of consumer slots) of node `j`. -/
private def fanout (j : Fin (n + C.size)) : ℕ :=
  Fintype.card {c : CSlot C // slotTarget C c = j}

/-- Bijection numbering the consumer slots of node `j` from `0` to `fanout C j - 1`. -/
private noncomputable def fanoutEquiv (j : Fin (n + C.size)) :
    {c : CSlot C // slotTarget C c = j} ≃ Fin (fanout C j) :=
  Fintype.equivFin _

/-- Vertices of the comb trivalent network encoding `C`. -/
private inductive CVert : Type
  | inBuf (i : Fin n)
  | gate (g : Fin C.size)
  | outPin
  | discard (j : Fin (n + C.size)) (h : fanout C j = 0)
  | copy (j : Fin (n + C.size)) (r : Fin (fanout C j - 1))
  deriving DecidableEq

/-- Internal wires of the comb trivalent network encoding `C`. -/
private inductive CWire : Type
  | chain (j : Fin (n + C.size)) (r : Fin (max 1 (fanout C j)))
  | branch (j : Fin (n + C.size)) (r : Fin (fanout C j - 1))
  deriving DecidableEq

private theorem cWire_chain_ext {j₁ j₂ : Fin (n + C.size)}
    {r₁ : Fin (max 1 (fanout C j₁))} {r₂ : Fin (max 1 (fanout C j₂))}
    (hj : j₁ = j₂) (hr : r₁.val = r₂.val) :
    CWire.chain j₁ r₁ = CWire.chain j₂ r₂ := by
  subst hj
  congr 1
  exact Fin.ext hr

private def cVertEquiv :
    CVert C ≃
      (Fin n ⊕ Fin C.size ⊕ Unit ⊕
        (Σ j : Fin (n + C.size), PLift (fanout C j = 0)) ⊕
        (Σ j : Fin (n + C.size), Fin (fanout C j - 1))) where
  toFun
    | .inBuf i => Sum.inl i
    | .gate g => Sum.inr (Sum.inl g)
    | .outPin => Sum.inr (Sum.inr (Sum.inl ()))
    | .discard j h => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨h⟩⟩)))
    | .copy j r => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, r⟩)))
  invFun
    | Sum.inl i => .inBuf i
    | Sum.inr (Sum.inl g) => .gate g
    | Sum.inr (Sum.inr (Sum.inl ())) => .outPin
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨h⟩⟩))) => .discard j h
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, r⟩))) => .copy j r
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with i | g | u | ⟨j, ⟨h⟩⟩ | ⟨j, r⟩ <;> rfl

private def cWireEquiv :
    CWire C ≃
      ((Σ j : Fin (n + C.size), Fin (max 1 (fanout C j))) ⊕
       (Σ j : Fin (n + C.size), Fin (fanout C j - 1))) where
  toFun
    | .chain j r => Sum.inl ⟨j, r⟩
    | .branch j r => Sum.inr ⟨j, r⟩
  invFun
    | Sum.inl ⟨j, r⟩ => .chain j r
    | Sum.inr ⟨j, r⟩ => .branch j r
  left_inv w := by cases w <;> rfl
  right_inv w := by rcases w with ⟨j, r⟩ | ⟨j, r⟩ <;> rfl

private noncomputable instance : Fintype (CVert C) :=
  Fintype.ofEquiv _ (cVertEquiv C).symm

private noncomputable instance : Fintype (CWire C) :=
  Fintype.ofEquiv _ (cWireEquiv C).symm

private def cArity : CVert C → Fin 4
  | .inBuf _ => ⟨2, by omega⟩
  | .gate _ => ⟨3, by omega⟩
  | .outPin => ⟨1, by omega⟩
  | .discard _ _ => ⟨1, by omega⟩
  | .copy _ _ => ⟨3, by omega⟩

/-- Consumer-end wire attached to consumer slot `c`. -/
private noncomputable def slotWire (c : CSlot C) : CWire C :=
  let j := slotTarget C c
  let idx := fanoutEquiv C j ⟨c, rfl⟩
  if h : idx.val < fanout C j - 1 then
    CWire.branch j ⟨idx.val, h⟩
  else
    CWire.chain j ⟨fanout C j - 1, by have := idx.isLt; omega⟩

/-- Port-to-wire forward map for the comb encoding of `C`. -/
private noncomputable def cWiringFun :
    (Σ v : CVert C, Fin (cArity C v).val) → Fin n ⊕ (CWire C × Bool)
  | ⟨.inBuf i, p⟩ =>
      if p.val = 0 then Sum.inl i
      else Sum.inr (CWire.chain (Fin.castAdd C.size i) ⟨0, by omega⟩, false)
  | ⟨.gate g, p⟩ =>
      if p.val = 0 then
        Sum.inr (slotWire C ⟨2 * g.val, by omega⟩, true)
      else if p.val = 1 then
        Sum.inr (slotWire C ⟨2 * g.val + 1, by omega⟩, true)
      else
        Sum.inr (CWire.chain (Fin.natAdd n g) ⟨0, by omega⟩, false)
  | ⟨.outPin, _⟩ =>
      Sum.inr (slotWire C ⟨2 * C.size, by omega⟩, true)
  | ⟨.discard j _, _⟩ =>
      Sum.inr (CWire.chain j ⟨0, by omega⟩, true)
  | ⟨.copy j r, p⟩ =>
      if p.val = 0 then
        Sum.inr (CWire.chain j ⟨r.val, by have := r.isLt; omega⟩, true)
      else if p.val = 1 then
        Sum.inr (CWire.branch j r, false)
      else
        Sum.inr (CWire.chain j ⟨r.val + 1, by have := r.isLt; omega⟩, false)

/-- Consumer port corresponding to consumer slot `c`. -/
private def slotPort (c : CSlot C) : Σ v : CVert C, Fin (cArity C v).val :=
  if h : c.val < 2 * C.size then
    if hodd : c.val % 2 = 0 then
      ⟨.gate ⟨c.val / 2, by omega⟩, ⟨0, by simp [cArity]⟩⟩
    else
      ⟨.gate ⟨c.val / 2, by omega⟩, ⟨1, by simp [cArity]⟩⟩
  else
    ⟨.outPin, ⟨0, by simp [cArity]⟩⟩

/-- Wire-to-port inverse map for the comb encoding of `C`. -/
private noncomputable def cWiringInv :
    Fin n ⊕ (CWire C × Bool) → Σ v : CVert C, Fin (cArity C v).val
  | Sum.inl i => ⟨.inBuf i, ⟨0, by simp [cArity]⟩⟩
  | Sum.inr (CWire.chain j r, false) =>
      if hr : r.val = 0 then
        if hj : j.val < n then
          ⟨.inBuf ⟨j.val, hj⟩, ⟨1, by simp [cArity]⟩⟩
        else
          ⟨.gate ⟨j.val - n, by omega⟩, ⟨2, by simp [cArity]⟩⟩
      else
        ⟨.copy j ⟨r.val - 1, by have := r.isLt; omega⟩, ⟨2, by simp [cArity]⟩⟩
  | Sum.inr (CWire.branch j r, false) =>
      ⟨.copy j r, ⟨1, by simp [cArity]⟩⟩
  | Sum.inr (CWire.chain j r, true) =>
      if hd : fanout C j = 0 then
        ⟨.discard j hd, ⟨0, by simp [cArity]⟩⟩
      else if hr : r.val < fanout C j - 1 then
        ⟨.copy j ⟨r.val, hr⟩, ⟨0, by simp [cArity]⟩⟩
      else
        slotPort C ((fanoutEquiv C j).symm ⟨fanout C j - 1, by omega⟩).val
  | Sum.inr (CWire.branch j r, true) =>
      slotPort C ((fanoutEquiv C j).symm ⟨r.val, by have := r.isLt; omega⟩).val

private theorem cWiringFun_slotPort (c : CSlot C) :
    cWiringFun C (slotPort C c) = Sum.inr (slotWire C c, true) := by
  unfold slotPort
  split_ifs with h hodd
  · simp only [cWiringFun, ↓reduceIte]
    have heq : (⟨2 * (c.val / 2), by omega⟩ : CSlot C) = c := Fin.ext (by simp; omega)
    rw [heq]
  · simp only [cWiringFun]
    have heq : (⟨2 * (c.val / 2) + 1, by omega⟩ : CSlot C) = c := Fin.ext (by simp; omega)
    rw [heq]
    rfl
  · simp only [cWiringFun]
    have heq : (⟨2 * C.size, by omega⟩ : CSlot C) = c := Fin.ext (by have := c.isLt; simp; omega)
    rw [heq]

private theorem slotWire_symm_apply (j : Fin (n + C.size)) (k : Fin (fanout C j)) :
    slotWire C ((fanoutEquiv C j).symm k).val =
      if h : k.val < fanout C j - 1 then CWire.branch j ⟨k.val, h⟩
      else CWire.chain j ⟨fanout C j - 1, by have := k.isLt; omega⟩ := by
  set p := (fanoutEquiv C j).symm k
  have hp : fanoutEquiv C j p = k := Equiv.apply_symm_apply _ k
  rcases p with ⟨c, hc⟩
  subst hc
  unfold slotWire
  dsimp only
  simp only [hp]

private theorem cWiringInv_slotWire (c : CSlot C) :
    cWiringInv C (Sum.inr (slotWire C c, true)) = slotPort C c := by
  unfold slotWire
  dsimp only
  set idx := fanoutEquiv C (slotTarget C c) ⟨c, rfl⟩
  have hdj : fanout C (slotTarget C c) ≠ 0 := by
    have := idx.isLt; omega
  split_ifs with hlt
  · simp only [cWiringInv]
    have hfin : (⟨idx.val, by omega⟩ : Fin (fanout C (slotTarget C c))) = idx := Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
  · simp only [cWiringInv]
    rw [dite_eq_right hdj, dite_eq_right (lt_irrefl _)]
    have hfin : (⟨fanout C (slotTarget C c) - 1, by omega⟩ : Fin (fanout C (slotTarget C c))) =
        idx := Fin.ext (by have := idx.isLt; simp; omega)
    rw [hfin, Equiv.symm_apply_apply]

private theorem cWiring_left_inv (x : Σ v : CVert C, Fin (cArity C v).val) :
    cWiringInv C (cWiringFun C x) = x := by
  rcases x with ⟨v, p⟩
  cases v with
  | inBuf i =>
    rcases p with ⟨pv, hpv⟩
    simp only [cArity] at hpv
    interval_cases pv
    · simp [cWiringFun, cWiringInv]
    · simp [cWiringFun, cWiringInv, i.isLt]
  | gate g =>
    rcases p with ⟨pv, hpv⟩
    simp only [cArity] at hpv
    interval_cases pv
    · simp only [cWiringFun, ↓reduceIte]
      rw [cWiringInv_slotWire]
      unfold slotPort
      have h1 : 2 * g.val < 2 * C.size := by omega
      have h2 : (2 * g.val) % 2 = 0 := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
      have hg : (⟨2 * g.val / 2, by omega⟩ : Fin C.size) = g := Fin.ext (by simp)
      refine Sigma.ext (by simp) ?_
      rw [hg]
    · simp only [cWiringFun]
      have hne : (1 : ℕ) ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [cWiringInv_slotWire]
      unfold slotPort
      have h1 : 2 * g.val + 1 < 2 * C.size := by omega
      have h2 : (2 * g.val + 1) % 2 ≠ 0 := by omega
      rw [dite_eq_left h1, dite_eq_right h2]
      have hg : (⟨(2 * g.val + 1) / 2, by omega⟩ : Fin C.size) = g := Fin.ext (by simp; omega)
      refine Sigma.ext (by simp [hg]) ?_
      rw [hg]
    · simp only [cWiringFun]
      have hne0 : (2 : ℕ) ≠ 0 := by omega
      have hne1 : (2 : ℕ) ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, cWiringInv, ↓reduceDIte]
      have hnotlt : ¬ (n + g.val < n) := by omega
      simp only [Fin.val_natAdd, dite_eq_right hnotlt]
      have hg : (⟨n + g.val - n, by omega⟩ : Fin C.size) = g := Fin.ext (by simp)
      refine Sigma.ext (by simp) ?_
      rw [hg]
  | outPin =>
    rcases p with ⟨pv, hpv⟩
    simp only [cArity] at hpv
    interval_cases pv
    simp only [cWiringFun]
    rw [cWiringInv_slotWire]
    unfold slotPort
    have hnotlt : ¬ (2 * C.size < 2 * C.size) := lt_irrefl _
    simp
  | discard j hd =>
    rcases p with ⟨pv, hpv⟩
    simp only [cArity] at hpv
    interval_cases pv
    simp [cWiringFun, cWiringInv, hd]
  | copy j r =>
    rcases p with ⟨pv, hpv⟩
    simp only [cArity] at hpv
    have hdj : fanout C j ≠ 0 := by have := r.isLt; omega
    interval_cases pv
    · simp [cWiringFun, cWiringInv, hdj, r.isLt]
    · simp [cWiringFun, cWiringInv]
    · simp only [cWiringFun, cWiringInv]
      have hne0 : (2 : ℕ) ≠ 0 := by omega
      have hne1 : (2 : ℕ) ≠ 1 := by omega
      simp [hne0, hne1]

private theorem cWiring_right_inv (y : Fin n ⊕ (CWire C × Bool)) :
    cWiringFun C (cWiringInv C y) = y := by
  rcases y with i | ⟨w, b⟩
  · simp [cWiringInv, cWiringFun]
  · cases b with
    | false =>
      cases w with
      | chain j r =>
        simp only [cWiringInv]
        split_ifs with hr hj
        · simp only [cWiringFun]
          have h1 : (1 : ℕ) ≠ 0 := by omega
          simp only [h1, ↓reduceIte]
          congr 2
          exact cWire_chain_ext C (Fin.ext rfl) hr.symm
        · simp only [cWiringFun]
          have h20 : (2 : ℕ) ≠ 0 := by omega
          have h21 : (2 : ℕ) ≠ 1 := by omega
          simp only [h20, h21, ↓reduceIte]
          congr 2
          exact cWire_chain_ext C (Fin.ext (by simp; omega)) hr.symm
        · simp only [cWiringFun]
          have h20 : (2 : ℕ) ≠ 0 := by omega
          have h21 : (2 : ℕ) ≠ 1 := by omega
          simp only [h20, h21, ↓reduceIte]
          congr 2
          exact cWire_chain_ext C rfl (by simp; omega)
      | branch j r =>
        simp [cWiringInv, cWiringFun]
    | true =>
      cases w with
      | chain j r =>
        simp only [cWiringInv]
        split_ifs with hd hr
        · simp only [cWiringFun]
          congr 2
          exact cWire_chain_ext C rfl (by have := r.isLt; simp; omega)
        · simp [cWiringFun]
        · rw [cWiringFun_slotPort, slotWire_symm_apply, dite_eq_right (lt_irrefl _)]
          congr 2
          exact cWire_chain_ext C rfl (by have := r.isLt; simp; omega)
      | branch j r =>
        simp only [cWiringInv]
        rw [cWiringFun_slotPort, slotWire_symm_apply, dite_eq_left r.isLt]

private noncomputable def cWiring :
    (Σ v : CVert C, Fin (cArity C v).val) ≃ Fin n ⊕ (CWire C × Bool) where
  toFun := cWiringFun C
  invFun := cWiringInv C
  left_inv := cWiring_left_inv C
  right_inv := cWiring_right_inv C

/-- Vertex tables over `k` for the comb encoding of `C`. -/
private def cTable (k : Type*) [CommRing k] :
    (v : CVert C) → (Fin (cArity C v).val → Bool) → k
  | .inBuf _, p => if p ⟨0, by simp [cArity]⟩ = p ⟨1, by simp [cArity]⟩ then 1 else 0
  | .gate g, p =>
      if p ⟨2, by simp [cArity]⟩ =
        C.op g (p ⟨0, by simp [cArity]⟩) (p ⟨1, by simp [cArity]⟩) then 1 else 0
  | .outPin, p => if p ⟨0, by simp [cArity]⟩ then 1 else 0
  | .discard _ _, _ => 1
  | .copy _ _, p =>
      if p ⟨0, by simp [cArity]⟩ = p ⟨1, by simp [cArity]⟩ ∧
         p ⟨0, by simp [cArity]⟩ = p ⟨2, by simp [cArity]⟩ then 1 else 0

/-- The paired trivalent network over `k` associated to a fan-in-2 Boolean circuit `C`. -/
noncomputable def ofBoolCircuit (k : Type*) [CommRing k] (C : BoolCircuit n) :
    TrivalentNet k n where
  Vert := CVert C
  Wire := CWire C
  arity := cArity C
  wiring := cWiring C
  table := cTable C k

/-- The unique internal wire assignment witnessing the deterministic evaluation of `C` on `x`. -/
private def trueWireAssign (x : Fin n → Bool) : CWire C → Bool
  | .chain j _ => C.val x j.val
  | .branch j _ => C.val x j.val

private theorem trueWireAssign_slotWire (x : Fin n → Bool) (c : CSlot C) :
    trueWireAssign C x (slotWire C c) = C.val x (slotTarget C c).val := by
  unfold slotWire
  dsimp only
  split_ifs <;> rfl

private theorem slotTarget_gate_left (g : Fin C.size) :
    slotTarget C ⟨2 * g.val, by omega⟩ = C.srcNode g false := by
  unfold slotTarget
  rw [dite_eq_left (by omega : 2 * g.val < 2 * C.size)]
  have hg1 : (⟨2 * g.val / 2, by omega⟩ : Fin C.size) = g := Fin.ext (by simp)
  have hmod : (2 * g.val) % 2 = 0 := by omega
  simp [hmod]

private theorem slotTarget_gate_right (g : Fin C.size) :
    slotTarget C ⟨2 * g.val + 1, by omega⟩ = C.srcNode g true := by
  unfold slotTarget
  rw [dite_eq_left (by omega : 2 * g.val + 1 < 2 * C.size)]
  have hg1 : (⟨(2 * g.val + 1) / 2, by omega⟩ : Fin C.size) = g := Fin.ext (by simp; omega)
  have hmod : (2 * g.val + 1) % 2 = 1 := by omega
  simp [hg1, hmod]

/-- Any internal wire assignment on which every non-`outPin` table is satisfied must equal
`trueWireAssign C x`. -/
private theorem wireAssign_eq_trueWireAssign {x : Fin n → Bool} {z : CWire C → Bool}
    (hin : ∀ i : Fin n, z (CWire.chain (Fin.castAdd C.size i) ⟨0, by omega⟩) = x i)
    (hcopy : ∀ (j : Fin (n + C.size)) (r : Fin (fanout C j - 1)),
      z (CWire.chain j ⟨r.val, by have := r.isLt; omega⟩) = z (CWire.branch j r) ∧
      z (CWire.chain j ⟨r.val, by have := r.isLt; omega⟩) =
        z (CWire.chain j ⟨r.val + 1, by have := r.isLt; omega⟩))
    (hgate : ∀ g : Fin C.size,
      z (CWire.chain (Fin.natAdd n g) ⟨0, by omega⟩) =
        C.op g (z (slotWire C ⟨2 * g.val, by omega⟩))
               (z (slotWire C ⟨2 * g.val + 1, by omega⟩))) :
    z = trueWireAssign C x := by
  have hchain : ∀ (j : Fin (n + C.size)) (r : ℕ) (hr : r < max 1 (fanout C j)),
      z (CWire.chain j ⟨r, hr⟩) = z (CWire.chain j ⟨0, by omega⟩) := by
    intro j r
    induction r with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hfm : m < fanout C j - 1 := by omega
      have hstep := (hcopy j ⟨m, hfm⟩).2
      rw [← hstep]
      exact ih (by omega)
  have hbranch : ∀ (j : Fin (n + C.size)) (r : Fin (fanout C j - 1)),
      z (CWire.branch j r) = z (CWire.chain j ⟨0, by omega⟩) := by
    intro j r
    rw [← (hcopy j r).1]
    exact hchain j r.val (by have := r.isLt; omega)
  have hslot : ∀ c : CSlot C,
      z (slotWire C c) = z (CWire.chain (slotTarget C c) ⟨0, by omega⟩) := by
    intro c
    unfold slotWire
    dsimp only
    split_ifs with hlt
    · exact hbranch _ _
    · exact hchain _ _ _
  have hnode : ∀ (idx : ℕ) (j : Fin (n + C.size)), j.val = idx →
      z (CWire.chain j ⟨0, by omega⟩) = C.val x idx := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | _ idx ih =>
      intro j hj
      by_cases h : idx < n
      · have heq : j = Fin.castAdd C.size ⟨idx, h⟩ := Fin.ext hj
        rw [cWire_chain_ext C heq (r₂ := ⟨0, by omega⟩) rfl, hin ⟨idx, h⟩, C.val_input x ⟨idx, h⟩]
      · set g : Fin C.size := ⟨idx - n, by omega⟩
        have heq : j = Fin.natAdd n g := Fin.ext (by simp [g]; omega)
        have hidx_eq : idx = n + g.val := by simp [g]; omega
        rw [cWire_chain_ext C heq (r₂ := ⟨0, by omega⟩) rfl, hgate g, hslot, hslot, hidx_eq,
          C.val_gate x g]
        congr 1
        · rw [cWire_chain_ext C (slotTarget_gate_left C g) (r₂ := ⟨0, by omega⟩) rfl]
          exact ih (C.srcNode g false).val (by have := C.srcNode_lt g false; omega)
            (C.srcNode g false) rfl
        · rw [cWire_chain_ext C (slotTarget_gate_right C g) (r₂ := ⟨0, by omega⟩) rfl]
          exact ih (C.srcNode g true).val (by have := C.srcNode_lt g true; omega)
            (C.srcNode g true) rfl
  funext w
  cases w with
  | chain j r =>
    rw [hchain j r.val r.isLt, hnode j.val j rfl]
    rfl
  | branch j r =>
    rw [hbranch j r, hnode j.val j rfl]
    rfl

/-- Exactness: `ofBoolCircuit k C` represents the `{0, 1}` indicator of `C.eval` over any
commutative ring `k`. -/
theorem ofBoolCircuit_represents (k : Type*) [CommRing k] (C : BoolCircuit n) :
    (ofBoolCircuit k C).Represents (fun x => if C.eval x then (1 : k) else 0) := by
  intro x
  unfold TrivalentNet.eval ofBoolCircuit
  rw [Finset.sum_eq_single (trueWireAssign C x)]
  · rw [Finset.prod_eq_single (CVert.outPin (C := C))]
    · simp only [cTable, cWiring, Equiv.coe_fn_mk, cWiringFun, trueWireAssign_slotWire]
      have hout : slotTarget C ⟨2 * C.size, by omega⟩ = C.out := by
        unfold slotTarget
        rw [dite_eq_right (lt_irrefl _)]
      rw [hout]
      rfl
    · intro v _ hv
      cases v with
      | outPin => exact absurd rfl hv
      | inBuf i =>
        simp [cTable, cWiring, cWiringFun, trueWireAssign, C.val_input x i]
      | gate g =>
        simp only [cTable, cWiring, Equiv.coe_fn_mk, cWiringFun]
        have h10 : (1 : ℕ) ≠ 0 := by omega
        have h20 : (2 : ℕ) ≠ 0 := by omega
        have h21 : (2 : ℕ) ≠ 1 := by omega
        simp only [↓reduceIte, h10, h20, h21]
        rw [trueWireAssign_slotWire, trueWireAssign_slotWire,
          slotTarget_gate_left, slotTarget_gate_right]
        change (if C.val x (n + g.val) =
            C.op g (C.val x (C.srcNode g false).val) (C.val x (C.srcNode g true).val)
          then (1 : k) else 0) = 1
        rw [C.val_gate x g]
        simp
      | discard _ _ => rfl
      | copy j r =>
        simp [cTable, cWiring, cWiringFun, trueWireAssign]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro z _ hz
    by_cases hin : ∀ i : Fin n, z (CWire.chain (Fin.castAdd C.size i) ⟨0, by omega⟩) = x i
    · by_cases hcopy : ∀ (j : Fin (n + C.size)) (r : Fin (fanout C j - 1)),
        z (CWire.chain j ⟨r.val, by have := r.isLt; omega⟩) = z (CWire.branch j r) ∧
        z (CWire.chain j ⟨r.val, by have := r.isLt; omega⟩) =
          z (CWire.chain j ⟨r.val + 1, by have := r.isLt; omega⟩)
      · by_cases hgate : ∀ g : Fin C.size,
          z (CWire.chain (Fin.natAdd n g) ⟨0, by omega⟩) =
            C.op g (z (slotWire C ⟨2 * g.val, by omega⟩))
                   (z (slotWire C ⟨2 * g.val + 1, by omega⟩))
        · exact absurd (wireAssign_eq_trueWireAssign C hin hcopy hgate) hz
        · push Not at hgate
          rcases hgate with ⟨g, hg⟩
          refine Finset.prod_eq_zero (Finset.mem_univ (CVert.gate g)) ?_
          simp only [cTable, cWiring, Equiv.coe_fn_mk, cWiringFun]
          have h10 : (1 : ℕ) ≠ 0 := by omega
          have h20 : (2 : ℕ) ≠ 0 := by omega
          have h21 : (2 : ℕ) ≠ 1 := by omega
          simp only [↓reduceIte, h10, h20, h21, hg]
      · push Not at hcopy
        rcases hcopy with ⟨j, r, hjr⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (CVert.copy j r)) ?_
        simp only [cTable, cWiring, Equiv.coe_fn_mk, cWiringFun]
        have h10 : (1 : ℕ) ≠ 0 := by omega
        have h20 : (2 : ℕ) ≠ 0 := by omega
        have h21 : (2 : ℕ) ≠ 1 := by omega
        simp only [↓reduceIte, h10, h20, h21]
        have hnot : ¬ (z (CWire.chain j ⟨r.val, by have := r.isLt; omega⟩) = z (CWire.branch j r) ∧
            z (CWire.chain j ⟨r.val, by have := r.isLt; omega⟩) =
              z (CWire.chain j ⟨r.val + 1, by have := r.isLt; omega⟩)) := by
          intro ⟨h1, h2⟩; exact hjr h1 h2
        simp [hnot]
    · push Not at hin
      rcases hin with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (CVert.inBuf i)) ?_
      simp only [cTable, cWiring, Equiv.coe_fn_mk, cWiringFun]
      have h10 : (1 : ℕ) ≠ 0 := by omega
      simp only [↓reduceIte, h10]
      have hne : x i ≠ z (CWire.chain (Fin.castAdd C.size i) ⟨0, by omega⟩) := Ne.symm hi
      simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Sum of node fan-outs equals the total number of consumer slots `2 * C.size + 1`. -/
private theorem sum_fanout (C : BoolCircuit n) :
    ∑ j : Fin (n + C.size), fanout C j = 2 * C.size + 1 := by
  have hcard :
      Fintype.card (Σ j : Fin (n + C.size), {c : CSlot C // slotTarget C c = j}) =
        Fintype.card (CSlot C) :=
    Fintype.card_congr (Equiv.sigmaFiberEquiv (slotTarget C))
  rw [Fintype.card_sigma, Fintype.card_fin] at hcard
  exact hcard

/-- Linear volume upper bound for `ofBoolCircuit k C`: `volume ≤ 4 * n + 9 * C.size + 4`. -/
theorem ofBoolCircuit_volume_le (k : Type*) [CommRing k] (C : BoolCircuit n) :
    (ofBoolCircuit k C).volume ≤ 4 * n + 9 * C.size + 4 := by
  have hsum := sum_fanout C
  have hvert : Fintype.card (CVert C) ≤ 2 * n + 4 * C.size + 2 := by
    rw [Fintype.card_congr (cVertEquiv C)]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_sigma]
    have hdisc :
        ∑ j : Fin (n + C.size), Fintype.card (PLift (fanout C j = 0)) ≤ n + C.size := by
      calc ∑ j : Fin (n + C.size), Fintype.card (PLift (fanout C j = 0))
          ≤ ∑ _j : Fin (n + C.size), 1 := Finset.sum_le_sum fun j _ => by
            by_cases h : fanout C j = 0
            · have : Unique (PLift (fanout C j = 0)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
              simp
            · have : IsEmpty (PLift (fanout C j = 0)) := ⟨fun ⟨he⟩ => h he⟩
              simp
        _ = n + C.size := by simp
    have hcopy :
        ∑ j : Fin (n + C.size), (fanout C j - 1) ≤ 2 * C.size + 1 := by
      calc ∑ j : Fin (n + C.size), (fanout C j - 1)
          ≤ ∑ j : Fin (n + C.size), fanout C j :=
            Finset.sum_le_sum fun j _ => Nat.sub_le _ _
        _ = 2 * C.size + 1 := hsum
    omega
  have hwire : Fintype.card (CWire C) ≤ n + 5 * C.size + 2 := by
    rw [Fintype.card_congr (cWireEquiv C)]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have hch :
        ∑ j : Fin (n + C.size), max 1 (fanout C j) ≤ n + 3 * C.size + 1 := by
      calc ∑ j : Fin (n + C.size), max 1 (fanout C j)
          ≤ ∑ j : Fin (n + C.size), (1 + fanout C j) :=
            Finset.sum_le_sum fun j _ => by omega
        _ = (∑ _j : Fin (n + C.size), 1) + ∑ j : Fin (n + C.size), fanout C j :=
            Finset.sum_add_distrib
        _ = (n + C.size) + (2 * C.size + 1) := by simp [hsum]
        _ = n + 3 * C.size + 1 := by omega
    have hbr :
        ∑ j : Fin (n + C.size), (fanout C j - 1) ≤ 2 * C.size + 1 := by
      calc ∑ j : Fin (n + C.size), (fanout C j - 1)
          ≤ ∑ j : Fin (n + C.size), fanout C j :=
            Finset.sum_le_sum fun j _ => Nat.sub_le _ _
        _ = 2 * C.size + 1 := hsum
    omega
  unfold TrivalentNet.volume ofBoolCircuit
  dsimp only
  omega

/-- Combined circuit-to-tensor-network translation theorem: every fan-in-2 `B₂` Boolean circuit
computing `f` yields a paired trivalent `k`-network representing `f`'s `{0, 1}` indicator with
volume at most `4 * n + 9 * C.size + 4`. -/
theorem exists_trivalentNet_of_boolCircuit (k : Type*) [CommRing k]
    {f : (Fin n → Bool) → Bool} (C : BoolCircuit n) (hC : C.Computes f) :
    ∃ N : TrivalentNet k n,
      N.Represents (fun x => if f x then (1 : k) else 0) ∧
      N.volume ≤ 4 * n + 9 * C.size + 4 := by
  refine ⟨ofBoolCircuit k C, ?_, ofBoolCircuit_volume_le k C⟩
  intro x
  rw [ofBoolCircuit_represents k C x]
  dsimp only
  rw [hC x]

end CircuitToNet

/-! ## Section 5: Open Statements — Theorem 2.2 and Superlinear Circuit Lower Bound -/

/-- **OPEN STATEMENT (CANDIDATE D1)** — OpenAI (24 Nov 2026), *The matrix multiplication exponent
is nine fourths*, **Theorem 2.2 (`thm:many`, Section 2.1 p. 7; Section 4 pp. 12–15)**.

Over every finite field `k`, there exists a constant `σ > 0` (depending only on `k`) such that
for all sufficiently large `w` and every integer `1 ≤ t ≤ 2^w`, the minimum trivalent volume
of `D_w^{\otimes t}` exceeds `t * n_w * w^σ`, where `n_w = 2^w * (2w)`.

Status in this repository: **open** (statement only; unrefereed preprint claim depending on
companion preprints `[oaG]` and `[oaP]`). -/
def Theorem_2_2_VolumeOfListDistinctness (k : Type*) [Field k] [Fintype k] : Prop :=
  ∃ σ : ℝ, 0 < σ ∧
    ∃ W : ℕ, ∀ w : ℕ, W ≤ w → ∀ t : ℕ, 1 ≤ t → t ≤ 2 ^ w →
      (t : ℝ) * (listInputBits w : ℝ) * (w : ℝ) ^ σ <
        (minTrivalentVolume k (listDistinctnessBatch k w t) : ℝ)

/-- **OPEN STATEMENT (Boolean-circuit consequence of CANDIDATE D1)**:
Fan-in-2 Boolean circuits over the full binary basis `B₂` (unrestricted depth, unrestricted
fan-out) deciding Element Distinctness `D_w` on `N = 2^w * (2w)` input bits require
superlinear size: for every linear slope `M : ℝ`, all sufficiently large `w` require strictly
more than `M * N` gates. -/
def ElementDistinctnessSuperlinearCircuitLowerBound : Prop :=
  ∀ M : ℝ, ∃ W : ℕ, ∀ w : ℕ, W ≤ w →
    ∀ C : BoolCircuit (listInputBits w),
      C.Computes (listDistinctness w) →
      M * (listInputBits w : ℝ) < (C.size : ℝ)

/-- Quantitative `Ω(N (log₂ N)^σ)` form of the superlinear Boolean-circuit lower bound for
Element Distinctness `D_w`. -/
def ElementDistinctnessPolylogCircuitLowerBound : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ c : ℝ, 0 < c ∧ ∃ W : ℕ, ∀ w : ℕ, W ≤ w →
    ∀ C : BoolCircuit (listInputBits w),
      C.Computes (listDistinctness w) →
      c * (listInputBits w : ℝ) * (Real.logb 2 (listInputBits w : ℝ)) ^ σ ≤ (C.size : ℝ)

/-- For `t = 1`, `listDistinctnessBatch k w 1` agrees with the `{0, 1}` indicator of
`listDistinctness w` under the canonical cast `Fin (1 * n) ≃ Fin n`. -/
private theorem minTrivalentVolume_batch_one_le (k : Type*) [CommRing k] (w : ℕ)
    (C : BoolCircuit (listInputBits w)) (hC : C.Computes (listDistinctness w)) :
    minTrivalentVolume k (listDistinctnessBatch k w 1) ≤
      4 * listInputBits w + 9 * C.size + 4 := by
  obtain ⟨N, hRep, hVol⟩ := exists_trivalentNet_of_boolCircuit k C hC
  let eCast : Fin (listInputBits w) ≃ Fin (1 * listInputBits w) :=
    finCongr (one_mul (listInputBits w)).symm
  let N1 : TrivalentNet k (1 * listInputBits w) :=
    { Vert := N.Vert
      Wire := N.Wire
      arity := N.arity
      wiring := N.wiring.trans (Equiv.sumCongr eCast (Equiv.refl _))
      table := N.table }
  have hRep1 : N1.Represents (listDistinctnessBatch k w 1) := by
    intro x
    have hEval : N1.eval x = N.eval (fun i => x (eCast i)) := by
      unfold TrivalentNet.eval N1
      refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun v _ => ?_
      congr 1
      funext p
      cases hwp : N.wiring ⟨v, p⟩ <;> simp [hwp]
    rw [hEval, hRep]
    unfold listDistinctnessBatch
    simp only [Fin.prod_univ_one, Fin.val_zero, zero_mul, zero_add]
    rfl
  have hVol1 : N1.volume = N.volume := by
    unfold TrivalentNet.volume N1
    simp [one_mul]
  exact le_trans (minTrivalentVolume_le N1 hRep1) (by omega)

/-- **PROVED REDUCTION:** OpenAI's Theorem 2.2 over `ZMod 2` (even restricted to `t = 1`)
formally implies the quantitative `Ω(N (log₂ N)^σ)` lower bound for general fan-in-2 `B₂`
Boolean circuits computing Element Distinctness `D_w`. -/
theorem theorem_2_2_implies_polylog_circuit_lower_bound
    (h22 : Theorem_2_2_VolumeOfListDistinctness (ZMod 2)) :
    ElementDistinctnessPolylogCircuitLowerBound := by
  rcases h22 with ⟨σ, hσ, W₀, hW₀⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : ℕ, ∀ w : ℕ, W₁ ≤ w → (10 : ℝ) ≤ (w : ℝ) ^ σ := by
    refine ⟨Nat.ceil ((10 : ℝ) ^ (1 / σ)) + 1, fun w hw => ?_⟩
    have h1 : (10 : ℝ) ^ (1 / σ) ≤ (w : ℝ) := by
      have hceil : (10 : ℝ) ^ (1 / σ) ≤ (Nat.ceil ((10 : ℝ) ^ (1 / σ)) : ℝ) := Nat.le_ceil _
      have hw' : (Nat.ceil ((10 : ℝ) ^ (1 / σ)) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) h1 hσ.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), one_div_mul_cancel hσ.ne',
      Real.rpow_one] at hpow
    exact hpow
  refine ⟨σ, hσ, (1 / 45) * (1 / 3) ^ σ, by positivity, max (max W₀ W₁) 4, fun w hw C hC => ?_⟩
  have hw0 : W₀ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
  have hw1 : W₁ ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
  have hw4 : 4 ≤ w := le_trans (le_max_right _ _) hw
  have h2pow : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hlower := hW₀ w hw0 1 (le_refl 1) h2pow
  simp only [Nat.cast_one, one_mul] at hlower
  have hupper_nat := minTrivalentVolume_batch_one_le (ZMod 2) w C hC
  have hupper : (minTrivalentVolume (ZMod 2) (listDistinctnessBatch (ZMod 2) w 1) : ℝ) ≤
      4 * (listInputBits w : ℝ) + 9 * (C.size : ℝ) + 4 := by
    exact_mod_cast hupper_nat
  have hn_ge1 : (1 : ℝ) ≤ (listInputBits w : ℝ) := by
    have : 1 ≤ listInputBits w := listInputBits_pos (by omega)
    exact_mod_cast this
  have hwσ_ge10 : (10 : ℝ) ≤ (w : ℝ) ^ σ := hW₁ w hw1
  have h9s : (1 / 5 : ℝ) * (listInputBits w : ℝ) * (w : ℝ) ^ σ ≤ 9 * (C.size : ℝ) := by
    have hstep1 : (listInputBits w : ℝ) * (w : ℝ) ^ σ <
        8 * (listInputBits w : ℝ) + 9 * (C.size : ℝ) := by linarith
    have hstep2 : (8 : ℝ) * (listInputBits w : ℝ) ≤
        (4 / 5 : ℝ) * (listInputBits w : ℝ) * (w : ℝ) ^ σ := by
      have : (8 : ℝ) ≤ (4 / 5 : ℝ) * (w : ℝ) ^ σ := by linarith
      nlinarith
    linarith
  have hlog : Real.logb 2 (listInputBits w : ℝ) ≤ 3 * (w : ℝ) := by
    have h2w_le : (2 * w : ℕ) ≤ 2 ^ (2 * w) := by
      have h1 : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
      omega
    have hn_le : listInputBits w ≤ 2 ^ (3 * w) := by
      calc 2 ^ w * (2 * w) ≤ 2 ^ w * 2 ^ (2 * w) := Nat.mul_le_mul_left _ h2w_le
        _ = 2 ^ (w + 2 * w) := (Nat.pow_add 2 w (2 * w)).symm
        _ = 2 ^ (3 * w) := by ring_nf
    have hn_le_r : (listInputBits w : ℝ) ≤ (2 : ℝ) ^ (3 * w) := by exact_mod_cast hn_le
    have hlog_mono : Real.logb 2 (listInputBits w : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (3 * w)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_le_r
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog_mono
    simpa [Nat.cast_mul] using hlog_mono
  have hlog_nonneg : 0 ≤ Real.logb 2 (listInputBits w : ℝ) :=
    Real.logb_nonneg (by norm_num) hn_ge1
  have hpow_log : (Real.logb 2 (listInputBits w : ℝ)) ^ σ ≤ (3 : ℝ) ^ σ * (w : ℝ) ^ σ := by
    calc (Real.logb 2 (listInputBits w : ℝ)) ^ σ
        ≤ (3 * (w : ℝ)) ^ σ := Real.rpow_le_rpow hlog_nonneg hlog hσ.le
      _ = (3 : ℝ) ^ σ * (w : ℝ) ^ σ := Real.mul_rpow (by norm_num) (by positivity)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ σ := by positivity
  have hinv3 : (1 / 3 : ℝ) ^ σ * (Real.logb 2 (listInputBits w : ℝ)) ^ σ ≤ (w : ℝ) ^ σ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
    have := mul_le_mul_of_nonneg_left hpow_log (inv_nonneg.mpr h3pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h3pos.ne', one_mul] at this
  calc (1 / 45 : ℝ) * (1 / 3 : ℝ) ^ σ * (listInputBits w : ℝ) *
          (Real.logb 2 (listInputBits w : ℝ)) ^ σ
      = (1 / 45 : ℝ) * (listInputBits w : ℝ) *
          ((1 / 3 : ℝ) ^ σ * (Real.logb 2 (listInputBits w : ℝ)) ^ σ) := by ring
    _ ≤ (1 / 45 : ℝ) * (listInputBits w : ℝ) * (w : ℝ) ^ σ := by
        apply mul_le_mul_of_nonneg_left hinv3 (by positivity)
    _ ≤ (C.size : ℝ) := by linarith

/-- **PROVED REDUCTION:** the quantitative `Ω(N (log₂ N)^σ)` bound implies the qualitative
superlinear lower bound `∀ M, eventually size > M * N`. -/
theorem polylog_implies_superlinear_circuit_lower_bound
    (h : ElementDistinctnessPolylogCircuitLowerBound) :
    ElementDistinctnessSuperlinearCircuitLowerBound := by
  rcases h with ⟨σ, hσ, c, hc, W₀, hW₀⟩
  intro M
  let T : ℝ := max 1 ((max M 0 + 1) / c)
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : ℕ, ∀ w : ℕ, W₁ ≤ w → T ≤ (w : ℝ) ^ σ := by
    refine ⟨Nat.ceil (T ^ (1 / σ)) + 1, fun w hw => ?_⟩
    have hT0 : 0 ≤ T := le_trans (by norm_num) (le_max_left _ _)
    have h1 : T ^ (1 / σ) ≤ (w : ℝ) := by
      have hceil : T ^ (1 / σ) ≤ (Nat.ceil (T ^ (1 / σ)) : ℝ) := Nat.le_ceil _
      have hw' : (Nat.ceil (T ^ (1 / σ)) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) h1 hσ.le
    rw [← Real.rpow_mul hT0, one_div_mul_cancel hσ.ne', Real.rpow_one] at hpow
    exact hpow
  refine ⟨max (max W₀ W₁) 1, fun w hw C hC => ?_⟩
  have hw0 : W₀ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
  have hw1 : W₁ ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
  have hw_ge1 : 1 ≤ w := le_trans (le_max_right _ _) hw
  have hbound := hW₀ w hw0 C hC
  have hn_pos : (0 : ℝ) < (listInputBits w : ℝ) := by exact_mod_cast listInputBits_pos hw_ge1
  have h2pow_le : (2 : ℝ) ^ w ≤ (listInputBits w : ℝ) := by
    have : 2 ^ w ≤ listInputBits w := by
      have : 1 ≤ 2 * w := by omega
      calc 2 ^ w = 2 ^ w * 1 := (mul_one _).symm
        _ ≤ 2 ^ w * (2 * w) := Nat.mul_le_mul_left _ this
    exact_mod_cast this
  have hw_le_log : (w : ℝ) ≤ Real.logb 2 (listInputBits w : ℝ) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ w) ≤ Real.logb 2 (listInputBits w : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h2pow_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    exact h1
  have hT_le_logσ : T ≤ (Real.logb 2 (listInputBits w : ℝ)) ^ σ :=
    le_trans (hW₁ w hw1) (Real.rpow_le_rpow (by positivity) hw_le_log hσ.le)
  have hM_lt : M < c * (Real.logb 2 (listInputBits w : ℝ)) ^ σ := by
    have h2 : (max M 0 + 1) / c ≤ T := le_max_right _ _
    have h3 : (max M 0 + 1) / c ≤ (Real.logb 2 (listInputBits w : ℝ)) ^ σ :=
      le_trans h2 hT_le_logσ
    have h4 : max M 0 + 1 ≤ c * (Real.logb 2 (listInputBits w : ℝ)) ^ σ := by
      have := mul_le_mul_of_nonneg_left h3 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have h5 : M ≤ max M 0 := le_max_left _ _
    linarith
  have hmul : M * (listInputBits w : ℝ) <
      c * (listInputBits w : ℝ) * (Real.logb 2 (listInputBits w : ℝ)) ^ σ := by
    have := mul_lt_mul_of_pos_right hM_lt hn_pos
    linarith
  exact lt_of_lt_of_le hmul hbound

/-- **PROVED REDUCTION:** Theorem 2.2 over `ZMod 2` formally implies the superlinear general
Boolean-circuit lower bound for Element Distinctness. -/
theorem theorem_2_2_implies_superlinear_circuit_lower_bound
    (h22 : Theorem_2_2_VolumeOfListDistinctness (ZMod 2)) :
    ElementDistinctnessSuperlinearCircuitLowerBound :=
  polylog_implies_superlinear_circuit_lower_bound
    (theorem_2_2_implies_polylog_circuit_lower_bound h22)

end Unification.OpenAI94
