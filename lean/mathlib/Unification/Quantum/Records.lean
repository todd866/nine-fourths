import Unification.Clocks
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Polynomial records of the clock torus

The variables are complex entries of a finite labelled family of matrices. The
polynomials are ordinary complex polynomials in those entries. A separate copy of
the circle acts at each vertex. The action has zero weights exactly on unions of
closed directed walks, including at matrices with zero entries. The proof pairs
individual edge occurrences, so it also covers repeated entries and parallel edges.
-/

namespace Unification.Quantum

open Matrix MvPolynomial
open scoped BigOperators ComplexConjugate Classical

noncomputable section

variable {L V : Type*} [Fintype L] [Fintype V]

/-- A label, a source vertex, and a target vertex. -/
abbrev Entry (L V : Type*) := L × V × V

/-- Independent changes of clock origins, in multiplicative circle coordinates. -/
def shiftEntries (u : V → Circle) (x : Entry L V → ℂ) (e : Entry L V) : ℂ :=
  ((u e.2.1 / u e.2.2 : Circle) : ℂ) * x e

omit [Fintype L] [Fintype V] in
/-- In angle coordinates modulo one turn, the character on an entry is exp(i(sᵢ−sⱼ)). -/
theorem shiftEntries_angles (s : V → ℝ) (x : Entry L V → ℂ) (e : Entry L V) :
    shiftEntries (fun i => AddCircle.homeomorphCircle' (s i : AddCircle (2 * Real.pi))) x e =
      Complex.exp (((s e.2.1 - s e.2.2 : ℝ) : ℂ) * Complex.I) * x e := by
  simp [shiftEntries, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp,
    sub_mul, Complex.exp_sub]

/-- A polynomial record has the same value at every choice of clock origins. -/
def IsClockRecord (p : MvPolynomial (Entry L V) ℂ) : Prop :=
  ∀ u x, eval (shiftEntries u x) p = eval x p

/-- Distinct occurrences of edges in a monomial of exponent vector `d`. -/
abbrev Occurrences (d : Entry L V →₀ ℕ) := Σ e, Fin (d e)

/-- The multiplicities of incoming and outgoing edge occurrences agree at each vertex. -/
def Balanced (d : Entry L V →₀ ℕ) : Prop :=
  ∀ v : V, Fintype.card {a : Occurrences d // a.1.2.1 = v} =
    Fintype.card {a : Occurrences d // a.1.2.2 = v}

/-- The cycles of the successor permutation follow directed edges head to tail. -/
def ClosedLoops (d : Entry L V →₀ ℕ) : Prop :=
  ∃ next : Equiv.Perm (Occurrences d), ∀ a, (next a).1.2.1 = a.1.2.2

theorem balanced_iff_closedLoops (d : Entry L V →₀ ℕ) : Balanced d ↔ ClosedLoops d := by
  classical
  constructor
  · intro h
    let pair (v : V) : {a : Occurrences d // a.1.2.2 = v} ≃
        {a : Occurrences d // a.1.2.1 = v} := Fintype.equivOfCardEq (h v).symm
    exact ⟨Equiv.ofFiberEquiv pair, Equiv.ofFiberEquiv_map pair⟩
  · rintro ⟨next, hn⟩ v
    apply Eq.symm
    apply Fintype.card_congr
    exact next.subtypeEquiv (fun a => by rw [hn])

/-- A monomial transforms by the product of its edge phases. -/
def clockCharacter (u : V → Circle) (d : Entry L V →₀ ℕ) : Circle :=
  ∏ a : Occurrences d, u a.1.2.1 / u a.1.2.2

theorem character_trivial_iff_balanced (d : Entry L V →₀ ℕ) :
    (∀ u, clockCharacter u d = 1) ↔ Balanced d := by
  classical
  constructor
  · intro h v
    let out := Fintype.card {a : Occurrences d // a.1.2.1 = v}
    let inc := Fintype.card {a : Occurrences d // a.1.2.2 = v}
    let k := out + inc + 1
    let z := Circle.exp (2 * Real.pi / k)
    have hprod (f : Occurrences d → V) :
        (∏ a, (if f a = v then z else 1)) = z ^ Fintype.card {a // f a = v} := by
      rw [Finset.prod_ite, Finset.prod_const]
      simp [Fintype.card_subtype]
    have he := h (fun i => if i = v then z else 1)
    simp only [clockCharacter, Finset.prod_div_distrib, div_eq_one, hprod] at he
    have hz : IsPrimitiveRoot (z : ℂ) k := by
      convert Complex.isPrimitiveRoot_exp k (by dsimp [k]; omega) using 1
      simp only [z, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_natCast]
      ring_nf
    exact hz.pow_inj (i := out) (j := inc) (by dsimp [k]; omega) (by dsimp [k]; omega)
      (by simpa only [Circle.coe_pow] using congrArg ((↑) : Circle → ℂ) he)
  · intro h u
    obtain ⟨next, hn⟩ := (balanced_iff_closedLoops d).mp h
    rw [clockCharacter, Finset.prod_div_distrib, div_eq_one]
    exact (Fintype.prod_equiv next _ _ (fun a => congrArg u (hn a).symm)).symm

/-- Pullback along a clock shift, written in the monomial basis. -/
def shiftPolynomial (u : V → Circle) (p : MvPolynomial (Entry L V) ℂ) :=
  ∑ d ∈ p.support, monomial d (p.coeff d * (clockCharacter u d : ℂ))

theorem eval_shiftPolynomial (u : V → Circle) (p : MvPolynomial (Entry L V) ℂ)
    (x : Entry L V → ℂ) : eval x (shiftPolynomial u p) = eval (shiftEntries u x) p := by
  classical
  rw [shiftPolynomial, map_sum, eval_eq']
  apply Finset.sum_congr rfl
  intro d _
  simp only [eval_monomial, Finsupp.prod_pow, shiftEntries, mul_pow, Finset.prod_mul_distrib,
    mul_assoc]
  congr 2
  change Circle.coeHom (∏ a : Occurrences d, u a.1.2.1 / u a.1.2.2) = _
  rw [map_prod, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- A polynomial is invariant on all inputs iff every nonzero coefficient has balanced indices. -/
theorem clockRecord_iff_balanced (p : MvPolynomial (Entry L V) ℂ) :
    IsClockRecord p ↔ ∀ d ∈ p.support, Balanced d := by
  classical
  constructor
  · intro h d hd
    apply (character_trivial_iff_balanced d).mp
    intro u
    have hpoly : shiftPolynomial u p = p :=
      MvPolynomial.funext fun x => (eval_shiftPolynomial u p x).trans (h u x)
    have hc := congrArg (fun q : MvPolynomial (Entry L V) ℂ => q.coeff d) hpoly
    simp [shiftPolynomial, coeff_monomial, hd] at hc
    exact Circle.ext (by
      apply mul_left_cancel₀ (mem_support_iff.mp hd)
      simpa using hc)
  · intro h u x
    rw [← eval_shiftPolynomial]
    congr 1
    conv_rhs => rw [p.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp [((character_trivial_iff_balanced d).mpr (h d hd)) u]

/-- Invariant words pair into closed walks, whose disjoint union accounts for every factor. -/
theorem clockRecord_iff_closedLoops (p : MvPolynomial (Entry L V) ℂ) :
    IsClockRecord p ↔ ∀ d ∈ p.support, ClosedLoops d := by
  simp_rw [clockRecord_iff_balanced, balanced_iff_closedLoops]

variable [DecidableEq V]

/-- The phase at each vertex is a diagonal entry of the clock unitary. -/
def clockDiagonal (u : V → Circle) : Matrix V V ℂ := diagonal fun i => (u i : ℂ)

theorem clockDiagonal_unitary (u : V → Circle) : clockDiagonal u ∈ unitaryGroup V ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, clockDiagonal, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  convert diagonal_one using 2
  funext i
  simp [← Circle.coe_inv_eq_conj]

theorem clockShift_conjugation (u : V → Circle) (A : Matrix V V ℂ) :
    Clocks.shiftAction (fun i => Circle.toUnits (u i)) A =
      (clockDiagonal u * A * (clockDiagonal u)ᴴ : Matrix V V ℂ) := by
  funext i j
  simp [Clocks.shiftAction, clockDiagonal, diagonal_conjTranspose, ← Circle.coe_inv_eq_conj]

/-- Polynomial trace of a word in the labelled generic matrices. -/
def wordTrace (w : List L) : MvPolynomial (Entry L V) ℂ :=
  ((w.map fun l => (Matrix.of fun i j : V => X (R := ℂ) (l,i,j))).prod).trace

omit [Fintype L] in
theorem eval_wordTrace (w : List L) (x : Entry L V → ℂ) :
    eval x (wordTrace w) = ((w.map fun l => Matrix.of fun i j => x (l,i,j)).prod).trace := by
  rw [wordTrace, AddMonoidHom.map_trace]
  congr 1
  change (eval x).mapMatrix _ = _
  rw [map_list_prod, List.map_map]
  congr 2
  funext l
  ext i j
  simp

omit [Fintype L] in
/-- Taking a trace closes the last edge against the first for words of every length. -/
theorem wordTrace_clockRecord (w : List L) : IsClockRecord (V := V) (wordTrace w) := by
  intro u x
  let U := clockDiagonal u
  have hU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp (clockDiagonal_unitary u)
  have hU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp (clockDiagonal_unitary u)
  let A (l : L) := Matrix.of fun i j => x (l,i,j)
  have h (l : L) : (Matrix.of fun i j => shiftEntries u x (l,i,j)) = U * A l * Uᴴ := by
    rw [← clockShift_conjugation]
    ext i j
    simp [shiftEntries, Clocks.shiftAction, A, div_eq_mul_inv]
    ring
  have prod (ls : List L) : (ls.map (fun l => U * A l * Uᴴ)).prod = U * (ls.map A).prod * Uᴴ := by
    induction ls with
    | nil => simp [hU']
    | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      calc _ = U * A l * (Uᴴ * U) * (ls.map A).prod * Uᴴ := by simp [Matrix.mul_assoc]
           _ = _ := by simp [hU, Matrix.mul_assoc]
  simp only [eval_wordTrace, h, prod]
  change (U * (w.map A).prod * Uᴴ).trace = _
  rw [trace_mul_cycle, hU, one_mul]

theorem wordTrace_is_loop_sum (w : List L) :
    ∀ d ∈ (wordTrace (V := V) w).support, ClosedLoops d :=
  (clockRecord_iff_closedLoops _).mp (wordTrace_clockRecord w)

/-- Product of the entries visited by a labelled walk, from its given initial vertex. -/
def walkWeight (A : L → Matrix V V ℂ) (v : V) : List (L × V) → ℂ
  | [] => 1
  | (l, j) :: rest => A l v j * walkWeight A j rest

omit [Fintype L] in
/-- Inserting vertex projectors between successive observables selects one walk. -/
theorem projected_word (A : L → Matrix V V ℂ) (start v : V) (c : ℂ) (steps : List (L × V)) :
    steps.foldl (fun B s => B * A s.1 * single s.2 s.2 1) (single start v c) =
      single start (steps.foldl (fun _ s => s.2) v) (c * walkWeight A v steps) := by
  induction steps generalizing v c with
  | nil => simp [walkWeight]
  | cons s steps ih =>
    rcases s with ⟨l, j⟩
    simp only [List.foldl_cons, single_mul_mul_single, mul_one, walkWeight]
    rw [ih, mul_assoc]

omit [Fintype L] in
/-- The entry product around one closed walk is a trace with coordinate projectors inserted. -/
theorem closed_walk_trace (A : L → Matrix V V ℂ) (v : V) (steps : List (L × V))
    (closed : steps.foldl (fun _ s => s.2) v = v) :
    (steps.foldl (fun B s => B * A s.1 * single s.2 s.2 1) (single v v 1)).trace =
      walkWeight A v steps := by
  rw [projected_word, closed, trace_single_eq_same, one_mul]

end

end Unification.Quantum

#print axioms Unification.Quantum.shiftEntries_angles
#print axioms Unification.Quantum.balanced_iff_closedLoops
#print axioms Unification.Quantum.character_trivial_iff_balanced
#print axioms Unification.Quantum.eval_shiftPolynomial
#print axioms Unification.Quantum.clockRecord_iff_balanced
#print axioms Unification.Quantum.clockRecord_iff_closedLoops
#print axioms Unification.Quantum.clockDiagonal_unitary
#print axioms Unification.Quantum.clockShift_conjugation
#print axioms Unification.Quantum.eval_wordTrace
#print axioms Unification.Quantum.wordTrace_clockRecord
#print axioms Unification.Quantum.wordTrace_is_loop_sum
#print axioms Unification.Quantum.projected_word
#print axioms Unification.Quantum.closed_walk_trace
