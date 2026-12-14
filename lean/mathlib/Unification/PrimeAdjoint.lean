import Mathlib.Algebra.Polynomial.Derivative
import Unification.PrimeAutonomousCascade

/-!
# The link strength from adjointness on a prime ladder

Represent q pⁿ by Xⁿ on a single ray, with q fixed and coprime to p.
Multiplication by X adds one copy of p. Ordinary differentiation obeys
the product rule and removes a copy. Requiring these two operations to
be adjoints fixes the Gram matrix of the monomials. The normalized
raising coefficients then agree with the arithmetic cascade.

This is a conditional choice of geometry. Factorization alone does
not make multiplication and differentiation adjoints. All identities
here are on polynomials, with no claim about unbounded operator domains.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange
open Polynomial Real

def productTerm (f g : ℝ[X]) (n : ℕ) : ℝ :=
  n.factorial * f.coeff n * g.coeff n

def factorialPair (f g : ℝ[X]) := ∑' n, productTerm f g n

theorem product_finite (f g : ℝ[X]) : Summable (productTerm f g) := by
  apply summable_of_ne_finset_zero (s := f.support)
  intro n hn
  simp [productTerm, notMem_support_iff.mp hn]

theorem factorial_symm (f g : ℝ[X]) : factorialPair f g = factorialPair g f := by
  apply tsum_congr
  intro n
  unfold productTerm
  ring

theorem factorial_add (f g h : ℝ[X]) :
    factorialPair (f+g) h = factorialPair f h + factorialPair g h := by
  unfold factorialPair
  rw [← (product_finite f h).tsum_add (product_finite g h)]
  apply tsum_congr
  intro n
  simp only [productTerm, coeff_add]
  ring

theorem factorial_scale (a : ℝ) (f g : ℝ[X]) :
    factorialPair (C a * f) g = a * factorialPair f g := by
  unfold factorialPair
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [productTerm, coeff_C_mul]
  ring

theorem factorial_positive {f : ℝ[X]} (hf : f ≠ 0) : 0 < factorialPair f f := by
  have hex : ∃ n, f.coeff n ≠ 0 := by
    by_contra! he
    apply hf
    ext n
    rw [he n, coeff_zero]
  obtain ⟨n,hn⟩ := hex
  have hnn (k : ℕ) : 0 ≤ productTerm f f k := by
    rw [productTerm, mul_assoc, ← sq]
    positivity
  have hpos : 0 < productTerm f f n := by
    rw [productTerm, mul_assoc, ← sq]
    positivity
  exact hpos.trans_le ((product_finite f f).le_tsum n (fun k _ => hnn k))

theorem factorial_adjoint (f g : ℝ[X]) :
    factorialPair (X*f) g = factorialPair f (derivative g) := by
  unfold factorialPair
  rw [(product_finite (X*f) g).tsum_eq_zero_add,
    show productTerm (X*f) g 0 = 0 by simp [productTerm], zero_add]
  apply tsum_congr
  intro n
  simp only [productTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    coeff_X_mul, coeff_derivative]
  ring

theorem factorial_unit : factorialPair 1 1 = 1 := by
  unfold factorialPair
  rw [tsum_eq_single 0]
  · simp [productTerm]
  · intro n hn
    simp [productTerm, coeff_one, hn]

/-- Only the listed properties are needed for monomial rigidity. -/
structure AdjointRay (B : ℝ[X] → ℝ[X] → ℝ) : Prop where
  unit : B 1 1 = 1
  symm : ∀ f g, B f g = B g f
  scale : ∀ a f g, B (C a * f) g = a * B f g
  adj : ∀ f g, B (X*f) g = B f (derivative g)

theorem factorial_model : AdjointRay factorialPair :=
  ⟨factorial_unit, factorial_symm, factorial_scale, factorial_adjoint⟩

theorem removal_forced (D : ℝ[X] → ℝ[X])
    (hp : ∀ f g, D (f*g) = D f * g + f * D g) (hu : D X = 1) (n : ℕ) :
    D (X^(n+1)) = derivative (X^(n+1)) := by
  induction n with
  | zero => simp [hu]
  | succ n ih =>
    rw [pow_succ X (n+1), hp, derivative_mul, ih, hu, derivative_X]

theorem unit_commutator (f : ℝ[X]) :
    derivative (X*f) - X * derivative f = f := by
  rw [derivative_mul, derivative_X, one_mul, add_sub_cancel_right]

variable {B : ℝ[X] → ℝ[X] → ℝ} (h : AdjointRay B)
include h

theorem ray_zero (f : ℝ[X]) : B f 0 = 0 := by
  simpa using (h.symm f (C 0 * 1)).trans (h.scale 0 1 f)

theorem ray_gram (m n : ℕ) :
    B (X^m) (X^n) = if m = n then (n.factorial : ℝ) else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [h.unit]
    | succ n => rw [pow_zero, h.symm, pow_succ', h.adj, derivative_one, ray_zero h]; simp
  | succ m ih =>
    cases n with
    | zero => rw [pow_zero, pow_succ', h.adj, derivative_one, ray_zero h]; simp
    | succ n =>
      rw [pow_succ' X m, h.adj, derivative_X_pow_succ, h.symm, h.scale, h.symm (X^n), ih]
      by_cases he : m = n <;> simp [he, Nat.factorial_succ]


def basisRay (n : ℕ) : ℝ[X] := C (√(n.factorial:ℝ))⁻¹ * X^n

theorem ray_normal (m n : ℕ) :
    B (basisRay m) (basisRay n) = if m = n then 1 else 0 := by
  unfold basisRay
  rw [h.scale, h.symm, h.scale, ray_gram h]
  by_cases he : m = n
  · subst m
    simp only [ite_true]
    have hp : 0 < (n.factorial:ℝ) := by positivity
    field_simp
    rw [sq_sqrt hp.le]
  · simp [he, Ne.symm he]

theorem ray_raise (n : ℕ) :
    B (X*basisRay n) (basisRay (n+1)) = √((n:ℝ)+1) := by
  have ht : X*basisRay n = C (√((n:ℝ)+1)) * basisRay (n+1) := by
    unfold basisRay
    rw [← mul_assoc (C _) (C _), ← map_mul, scaled_edge n,
      show √((n:ℝ)+1) * (√((n:ℝ)+1) * √(n.factorial:ℝ))⁻¹ =
        (√(n.factorial:ℝ))⁻¹ by field_simp, pow_succ]
    ring
  rw [ht, h.scale, ray_normal h, ite_eq_left rfl, mul_one]

/-- The squared raising coefficient equals the number of removable copies.
No squared-coupling premise occurs here. -/
theorem ray_count (r : Nat.Primes) {q : ℕ} (hq : q ≠ 0)
    (hz : factorCount r q = 0) (n : ℕ) :
    B (X*basisRay n) (basisRay (n+1)) ^ 2 = factorCount r (q*r.val^(n+1)) := by
  have hu : factorCount r r.val = 1 := by simp [factorCount, r.property.factorization_self]
  rw [ray_raise h, sq_sqrt (by positivity), ladder_rigidity r hq (factorCount r)
    (fun _ _ ha hb => count_product r ha hb) hz hu, Nat.cast_succ]

theorem adjoint_cascade (R t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => normalized R s (n+1))
      (B (X*basisRay n) (basisRay (n+1)) * normalized R t n -
        B (basisRay (n+1)) (derivative (basisRay (n+2))) * normalized R t (n+2)) t := by
  rw [← h.adj, ray_raise h, ray_raise h]
  let r : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hz : factorCount r 1 = 0 := by simp [factorCount]
  have he := ladder_equation R t r one_ne_zero hz n
  rw [link_eq r one_ne_zero hz, link_eq r one_ne_zero hz] at he
  exact he

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.product_finite
#print axioms Unification.PrimeTransport.Exchange.factorial_symm
#print axioms Unification.PrimeTransport.Exchange.factorial_add
#print axioms Unification.PrimeTransport.Exchange.factorial_scale
#print axioms Unification.PrimeTransport.Exchange.factorial_positive
#print axioms Unification.PrimeTransport.Exchange.factorial_adjoint
#print axioms Unification.PrimeTransport.Exchange.factorial_unit
#print axioms Unification.PrimeTransport.Exchange.factorial_model
#print axioms Unification.PrimeTransport.Exchange.removal_forced
#print axioms Unification.PrimeTransport.Exchange.unit_commutator
#print axioms Unification.PrimeTransport.Exchange.ray_zero
#print axioms Unification.PrimeTransport.Exchange.ray_gram
#print axioms Unification.PrimeTransport.Exchange.ray_normal
#print axioms Unification.PrimeTransport.Exchange.ray_raise
#print axioms Unification.PrimeTransport.Exchange.ray_count
#print axioms Unification.PrimeTransport.Exchange.adjoint_cascade
