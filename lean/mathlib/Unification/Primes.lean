import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Clocks
import Unification.CodeShadow
import Unification.Landauer
import Unification.Registration

/-!
# Primes, the Riemann Gas, and Loop Traces: Bridge to the Nine-Fourths Library

> "the key thing about code forming is that codes create timeless high dimensional structure,
> thus generating complex shadows of high dimensional systems. Which is kinda what primes *are*,
> they're the complex shadow of the high dimensional system that is the mathematical structure
> of our universe." — Author (3 December 2026)

This module bridges the clock-free whole, code-forming shadow, and Landauer registration
machinery (`Unification.CodeShadow`, `Unification.Clocks`, `Unification.Landauer`,
`Unification.Registration`) to prime factorisation, the Riemann zeta function, and
primitive-loop Euler products.

## Physical & Mathematical Structure
- **No global assumptions**: every physical principle enters via explicit structures from
  `Unification.Landauer` (Second Law / Clausius inequality, Clausius 1865; Landauer 1961;
  Bennett 1982), `Unification.Clocks` (clock-origin shift invariance), and
  `Unification.CodeShadow` (rate-independent code layers).
- **Analytic number theory context**: Weil's explicit formula (Weil 1952), Montgomery's
  pair-correlation conjecture (Montgomery 1973; GUE statistics of zeros), and Mathlib's
  `RiemannHypothesis` are stated cleanly as propositions labelled as context without proof.

## Main Results
- **(R1) Counting as an infinite-dimensional prime-basis code**:
  - `primeFactorizationMulEquiv : ℕ+ ≃* Multiplicative (Nat.Primes →₀ ℕ)` proves that
    `n ↦ n.factorization` is a monoid isomorphism from `(ℕ+, ×)` to finitely supported functions
    `Nat.Primes →₀ ℕ` under coordinate-wise addition.
  - `prime_not_prod_of_other_primes` proves basis independence (no prime is a product of
    other primes); `primeRealSpace_not_finite` proves `Nat.Primes →₀ ℝ` is infinite-dimensional.
  - `no_finite_prime_coordinates` and `finite_coord_projection_not_injective` prove that no
    finite set of prime coordinates records `ℕ+`.
  - `numberLineShadow_injective`, `numberLineShadow_rate_independent`,
    `numberLineShadow_not_additive`, and `numberLineShadow_not_linear_codeLayer` connect to
    `Unification.CodeShadow`: the ordered number line is a 1D rate-independent shadow of the
    factorisation space that is injective but not additive (hence not realised by any linear
    `CodeLayer`).
- **(R2) The Riemann gas (Julia 1990; Spector 1990)**:
  - Bosonic Fock space `Nat.Primes →₀ ℕ` with single-particle energy `modeEnergy p = Real.log p`
    and multi-particle energy `gasEnergy (primeFactorization n) = Real.log n`.
  - For real `β > 1`: `gasPartition_eq_tsum_rpow`, `gasPartition_eq_realZeta`,
    `gasPartition_hasProd`, and `gasPartition_eq_eulerProduct` prove
    `∑_{n ≥ 1} exp (-β log n) = ∑ n^(-β) = ζ(β) = ∏_p (1 - p^(-β))⁻¹`, alongside finite
    independent-subsystem factorisation `finiteSubsystemPartition_eq_prod`.
  - `freeEnergy β = -(1 / β) * Real.log (realZeta β)` is finite and negative for `β > 1`
    (`freeEnergy_neg_of_one_lt`), while `gasPartition_tendsto_atTop` and
    `freeEnergy_tendsto_atBot` prove the Hagedorn-type divergence as `β → 1⁺`.
  - `prime_modes_erasure_cost_ge`, `prime_modes_registration_cost_ge`, and
    `prime_modes_registration_cost_unbounded` express the Landauer registration cost
    `≥ N k_B T ln 2` for `N` prime modes via `Unification.Landauer`.
- **(R3) Primes as loops**:
  - Formal power series Jacobi formula (`derivative_matrix_det`) and Ihara-style matrix Euler
    product (`detOneSubXSMul_mul_matrixZetaSeries`, `inv_detOneSubXSMul_eq_exp_traceLogSeries`):
    `det(1 - u A)⁻¹ = exp(∑_{k ≥ 1} tr(A^k) u^k / k)` in `K⟦X⟧`.
  - `trace_pow_eq_sum_walkWeight` and `trace_pow_adjMatrix_eq_card_closedWalks` prove that
    `tr(A^k)` sums closed-walk weights (and counts closed walks for adjacency matrices).
  - `trace_pow_shiftInvariantAll`, `detOneSubXSMul_shiftInvariantAll`, and
    `matrixZetaSeries_shiftInvariantAll` connect to `Unification.Clocks`: traces and the
    matrix Euler product are invariant under all clock-origin shifts.
  - `existsUnique_primitive_factorization`, `walkWeight_repeat`,
    `primitive_rotations_distinct`, and `trace_pow_eq_sum_primitive` prove that every closed
    walk factors uniquely into a primitive closed walk and repetition count, decomposing
    `tr(A^k)` over primitive walks.
  - Context statements without proof: `RiemannHypothesisContext`, `WeilExplicitFormulaContext`,
    `MontgomeryPairCorrelationContext`.
- **Bundle theorem**: `primes_bridge` bundles (R1), (R2), and the proved part of (R3).
-/

namespace Unification.Primes

open Filter Finset Matrix PowerSeries
open scoped BigOperators Topology

/-! ### Section 1: (R1) Counting as an Infinite-Dimensional Prime-Basis Code -/

/-- The infinite-dimensional additive prime-exponent space `Nat.Primes →₀ ℕ`:
one non-negative integer occupation coordinate per prime `p`. -/
abbrev PrimeSpace := Nat.Primes →₀ ℕ

/-- The prime-factorisation map `ℕ+ → (Nat.Primes →₀ ℕ)` sending `n` to the finitely
supported function `p ↦ n.val.factorization p`. -/
noncomputable def primeFactorization (n : ℕ+) : PrimeSpace :=
  Finsupp.comapDomain (fun p : Nat.Primes => (p : ℕ)) n.val.factorization
    (fun _ _ _ _ h => Subtype.ext h)

/-- Inverse reconstruction map `(Nat.Primes →₀ ℕ) → ℕ+` sending a finitely supported
exponent vector `a` to the positive integer `∏_p p ^ (a p)`. -/
def ofPrimeFinsupp (a : PrimeSpace) : ℕ+ :=
  ⟨a.prod fun p e => (p : ℕ) ^ e,
    Finset.prod_pos fun p _ => pow_pos p.prop.pos _⟩

@[simp]
theorem primeFactorization_apply (n : ℕ+) (p : Nat.Primes) :
    primeFactorization n p = n.val.factorization (p : ℕ) := rfl

@[simp]
theorem ofPrimeFinsupp_val (a : PrimeSpace) :
    (ofPrimeFinsupp a : ℕ) = a.prod fun p e => (p : ℕ) ^ e := rfl

/-- The prime-exponent coordinate of `1` is the zero vector. -/
@[simp]
theorem primeFactorization_one : primeFactorization 1 = 0 := by
  ext p
  simp

/-- Multiplication in `ℕ+` becomes coordinate-wise addition in `Nat.Primes →₀ ℕ`. -/
theorem primeFactorization_mul (m n : ℕ+) :
    primeFactorization (m * n) = primeFactorization m + primeFactorization n := by
  ext p
  simp [Nat.factorization_mul m.ne_zero n.ne_zero]

/-- A prime `p` maps to the `p`-th standard basis vector `Finsupp.single p 1`. -/
theorem primeFactorization_prime (p : Nat.Primes) :
    primeFactorization ⟨(p : ℕ), p.prop.pos⟩ = Finsupp.single p 1 := by
  ext q
  change (p : ℕ).factorization (q : ℕ) = Finsupp.single p 1 q
  rw [p.prop.factorization, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : p = q
  · subst h; simp
  · have hval : (p : ℕ) ≠ (q : ℕ) := fun hv => h (Subtype.ext hv)
    simp [h, hval]

/-- Reconstruction of the zero exponent vector is `1`. -/
@[simp]
theorem ofPrimeFinsupp_zero : ofPrimeFinsupp 0 = 1 := by
  apply PNat.eq
  simp [ofPrimeFinsupp]

/-- Reconstruction converts coordinate-wise addition in `Nat.Primes →₀ ℕ` back into
multiplication in `ℕ+`. -/
theorem ofPrimeFinsupp_add (a b : PrimeSpace) :
    ofPrimeFinsupp (a + b) = ofPrimeFinsupp a * ofPrimeFinsupp b := by
  apply PNat.eq
  simp only [ofPrimeFinsupp_val, PNat.mul_coe]
  rw [Finsupp.prod_add_index']
  · intro p; exact pow_zero _
  · intro p e₁ e₂; exact pow_add _ _ _

/-- Reconstruction of a single prime basis vector `Finsupp.single p e` is `p ^ e`. -/
theorem ofPrimeFinsupp_single (p : Nat.Primes) (e : ℕ) :
    (ofPrimeFinsupp (Finsupp.single p e) : ℕ) = p.val ^ e := by
  simp [ofPrimeFinsupp_val, Finsupp.prod_single_index]

/-- Left inverse: reconstructing from `primeFactorization n` recovers `n`. -/
theorem ofPrimeFinsupp_primeFactorization (n : ℕ+) :
    ofPrimeFinsupp (primeFactorization n) = n := by
  apply PNat.eq
  rw [ofPrimeFinsupp_val]
  have hprod := Nat.prod_factorization_pow_eq_self n.ne_zero
  rw [← hprod]
  unfold Finsupp.prod
  refine Finset.prod_bij (fun p _ => (p : ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finsupp.mem_support_iff] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact Subtype.ext h
  · intro k hk
    have hprime : k.Prime := Nat.prime_of_mem_primeFactors hk
    let kp : Nat.Primes := ⟨k, hprime⟩
    refine ⟨kp, ?_, rfl⟩
    rw [Finsupp.mem_support_iff]
    exact (Finsupp.mem_support_iff (f := n.val.factorization)).mp hk
  · intro p _
    rfl

/-- Right inverse: factorising `ofPrimeFinsupp a` recovers `a`. -/
theorem primeFactorization_ofPrimeFinsupp (a : PrimeSpace) :
    primeFactorization (ofPrimeFinsupp a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [ofPrimeFinsupp_add, primeFactorization_mul, hf, hg]
  | single p e =>
    ext q
    rw [primeFactorization_apply, ofPrimeFinsupp_single, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, p.prop.factorization, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : p = q
    · subst h; simp
    · have hval : p.val ≠ q.val := fun hv => h (Subtype.ext hv)
      simp [h, hval]

/-- **(R1, monoid isomorphism)** Prime factorisation is a monoid isomorphism from `(ℕ+, ×)`
to `Multiplicative (Nat.Primes →₀ ℕ)` (finitely supported functions `Nat.Primes →₀ ℕ` under
coordinate-wise addition). -/
noncomputable def primeFactorizationMulEquiv : ℕ+ ≃* Multiplicative PrimeSpace where
  toFun n := Multiplicative.ofAdd (primeFactorization n)
  invFun a := ofPrimeFinsupp (Multiplicative.toAdd a)
  left_inv := ofPrimeFinsupp_primeFactorization
  right_inv a := by
    simp [primeFactorization_ofPrimeFinsupp]
  map_mul' m n := by
    simp [primeFactorization_mul, ofAdd_add]

/-- **(R1, bijectivity)** `primeFactorization : ℕ+ → (Nat.Primes →₀ ℕ)` is a bijection. -/
theorem primeFactorization_bijective : Function.Bijective primeFactorization :=
  Function.bijective_iff_has_inverse.mpr
    ⟨ofPrimeFinsupp, ofPrimeFinsupp_primeFactorization, primeFactorization_ofPrimeFinsupp⟩

/-- Uniqueness of prime-power coordinates: `ofPrimeFinsupp` is injective. -/
theorem ofPrimeFinsupp_injective : Function.Injective ofPrimeFinsupp :=
  Function.LeftInverse.injective primeFactorization_ofPrimeFinsupp

/-- **(R1, basis independence)** No prime `p` is a product of other primes: any finitely
supported exponent vector `a` with `a p = 0` reconstructs an integer different from `p`. -/
theorem prime_not_prod_of_other_primes (p : Nat.Primes) (a : PrimeSpace) (ha : a p = 0) :
    (ofPrimeFinsupp a : ℕ) ≠ p.val := by
  intro heq
  have hpnat : ofPrimeFinsupp a = ⟨p.val, p.prop.pos⟩ := PNat.eq heq
  have hfac := congrArg primeFactorization hpnat
  rw [primeFactorization_ofPrimeFinsupp, primeFactorization_prime] at hfac
  have h01 : (0 : ℕ) = 1 := by
    have := congrArg (fun f : PrimeSpace => f p) hfac
    simp [ha] at this
  exact Nat.zero_ne_one h01

/-- Euclid's theorem in `Nat.Primes` form: for every finite set `S : Finset Nat.Primes`,
there exists a prime outside `S`. -/
theorem exists_prime_outside_finset (S : Finset Nat.Primes) :
    ∃ p : Nat.Primes, p ∉ S := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes ((S.image Subtype.val).sup id + 1)
  refine ⟨⟨q, hq_prime⟩, fun hmem => ?_⟩
  have hle : q ≤ (S.image Subtype.val).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨q, hq_prime⟩, hmem, rfl⟩)
  omega

/-- `Nat.Primes` is infinite. -/
theorem infinite_primes : Infinite Nat.Primes := by
  refine Infinite.of_not_fintype fun hfin => ?_
  let _ : Fintype Nat.Primes := hfin
  obtain ⟨p, hp⟩ := exists_prime_outside_finset Finset.univ
  exact hp (Finset.mem_univ p)

/-- **(R1, infinite dimensionality)** The real vector space `Nat.Primes →₀ ℝ` spanned by
the prime basis is infinite-dimensional over `ℝ`. -/
theorem primeRealSpace_not_finite : ¬ Module.Finite ℝ (Nat.Primes →₀ ℝ) := by
  intro hfin
  obtain ⟨S, hS⟩ := hfin.fg_top
  let suppUnion : Finset Nat.Primes := S.biUnion Finsupp.support
  obtain ⟨p, hp⟩ := exists_prime_outside_finset suppUnion
  have hmem : (Finsupp.single p (1 : ℝ)) ∈ Submodule.span ℝ (S : Set (Nat.Primes →₀ ℝ)) := by
    rw [hS]; trivial
  have hzero : ∀ v ∈ Submodule.span ℝ (S : Set (Nat.Primes →₀ ℝ)), v p = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro x hx
      by_contra hxne
      apply hp
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finsupp.mem_support_iff.mpr hxne⟩
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro r x _ hx; simp [hx]
  have h10 : (1 : ℝ) = 0 := by
    have := hzero _ hmem
    simp at this
  exact one_ne_zero h10

/-- **(R1, no finite coordinate system)** For every finite set of primes `S`, there exists
`n : ℕ+` with a prime factor `p ∉ S` (so `S` fails to record `n`). -/
theorem no_finite_prime_coordinates (S : Finset Nat.Primes) :
    ∃ n : ℕ+, ∃ p : Nat.Primes, p ∉ S ∧ 0 < primeFactorization n p := by
  obtain ⟨p, hp⟩ := exists_prime_outside_finset S
  refine ⟨⟨p.val, p.prop.pos⟩, p, hp, ?_⟩
  rw [primeFactorization_prime]
  simp

/-- Restricting prime factorisations to any finite set `S` of prime coordinates is never
injective on `ℕ+`. -/
theorem finite_coord_projection_not_injective (S : Finset Nat.Primes) :
    ¬ Function.Injective (fun n : ℕ+ => fun p : S => primeFactorization n p.val) := by
  intro hinj
  obtain ⟨p, hp⟩ := exists_prime_outside_finset S
  have heq : (fun q : S => primeFactorization ⟨p.val, p.prop.pos⟩ q.val) =
      (fun q : S => primeFactorization 1 q.val) := by
    funext q
    rw [primeFactorization_prime, primeFactorization_one, Finsupp.zero_apply,
      Finsupp.single_eq_of_ne (fun h => hp (by rw [← h]; exact q.prop))]
  have hp1 : (⟨p.val, p.prop.pos⟩ : ℕ+) = 1 := hinj heq
  have hval : p.val = 1 := congrArg PNat.val hp1
  exact p.prop.ne_one hval

/-- The one-dimensional ordered number-line shadow of the infinite-dimensional prime
factorisation space: sends an occupation vector `a : Nat.Primes →₀ ℕ` to the real number
`∏_p p ^ (a p)`. -/
def numberLineShadow (a : PrimeSpace) : ℝ :=
  ((ofPrimeFinsupp a : ℕ) : ℝ)

/-- **(R1, CodeShadow connection — injectivity)** The 1D ordered number-line shadow is
injective on the prime factorisation space `Nat.Primes →₀ ℕ`. -/
theorem numberLineShadow_injective : Function.Injective numberLineShadow := by
  intro a b h
  unfold numberLineShadow at h
  have hnat : (ofPrimeFinsupp a : ℕ) = (ofPrimeFinsupp b : ℕ) := Nat.cast_injective h
  exact ofPrimeFinsupp_injective (PNat.eq hnat)

/-- **(R1, CodeShadow connection — timelessness)** The ordered number-line shadow is
rate-independent in the sense of `Unification.CodeShadow.IsRateIndependent`. -/
theorem numberLineShadow_rate_independent :
    Unification.CodeShadow.IsRateIndependent numberLineShadow :=
  Unification.CodeShadow.pointwise_rate_independent numberLineShadow

/-- The ordered number-line shadow converts addition in prime space into multiplication on `ℝ`. -/
theorem numberLineShadow_add (a b : PrimeSpace) :
    numberLineShadow (a + b) = numberLineShadow a * numberLineShadow b := by
  unfold numberLineShadow
  rw [ofPrimeFinsupp_add, PNat.mul_coe, Nat.cast_mul]

/-- **(R1, CodeShadow connection — non-additivity)** The ordered number-line shadow is NOT
additive on the prime factorisation space (`e₂ + e₃ ↦ 6 ≠ 2 + 3 = 5`). -/
theorem numberLineShadow_not_additive :
    ¬ (∀ a b : PrimeSpace,
        numberLineShadow (a + b) = numberLineShadow a + numberLineShadow b) := by
  intro hadd
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have h := hadd (Finsupp.single p2 1) (Finsupp.single p3 1)
  rw [numberLineShadow_add] at h
  unfold numberLineShadow at h
  rw [ofPrimeFinsupp_single, ofPrimeFinsupp_single] at h
  norm_num [p2, p3] at h

/-- **(R1, CodeShadow connection — no linear `CodeLayer` realises the number line)**
Because `numberLineShadow` is non-additive, no 1D linear `Unification.CodeShadow.CodeLayer`
from `Nat.Primes →₀ ℝ` to `ℝ` can agree with `numberLineShadow` on `Nat.Primes →₀ ℕ`. -/
theorem numberLineShadow_not_linear_codeLayer :
    ¬ ∃ (L : Unification.CodeShadow.CodeLayer (Nat.Primes →₀ ℝ) ℝ 1),
        ∀ a : PrimeSpace,
          L.code (a.mapRange (fun n : ℕ => (n : ℝ)) Nat.cast_zero) = numberLineShadow a := by
  rintro ⟨L, hL⟩
  apply numberLineShadow_not_additive
  intro a b
  rw [← hL (a + b), ← hL a, ← hL b]
  have hmap :
      (a + b).mapRange (fun n : ℕ => (n : ℝ)) Nat.cast_zero =
        a.mapRange (fun n : ℕ => (n : ℝ)) Nat.cast_zero +
        b.mapRange (fun n : ℕ => (n : ℝ)) Nat.cast_zero := by
    ext p
    simp
  rw [hmap, map_add]

/-! ### Section 2: (R2) The Riemann Gas, Euler Product, Hagedorn Transition, and Landauer Cost -/

/-- Single-particle energy `E_p = log p` of bosonic prime mode `p` (Julia 1990; Spector 1990). -/
noncomputable def modeEnergy (p : Nat.Primes) : ℝ :=
  Real.log (p.val : ℝ)

/-- Every prime mode has strictly positive single-particle energy (`log p > 0`). -/
theorem modeEnergy_pos (p : Nat.Primes) : 0 < modeEnergy p := by
  unfold modeEnergy
  apply Real.log_pos
  exact_mod_cast p.prop.one_lt

/-- Multi-particle energy of a bosonic occupation state `a : Nat.Primes →₀ ℕ` in the
Riemann gas: `E(a) = ∑_p a(p) log p`. -/
noncomputable def gasEnergy (a : PrimeSpace) : ℝ :=
  a.sum fun p e => (e : ℝ) * modeEnergy p

@[simp]
theorem gasEnergy_zero : gasEnergy 0 = 0 := by
  simp [gasEnergy]

/-- Multi-particle energy is additive across independent occupation vectors. -/
theorem gasEnergy_add (a b : PrimeSpace) :
    gasEnergy (a + b) = gasEnergy a + gasEnergy b := by
  unfold gasEnergy
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p e₁ e₂; push_cast; ring

@[simp]
theorem gasEnergy_single (p : Nat.Primes) (e : ℕ) :
    gasEnergy (Finsupp.single p e) = (e : ℝ) * modeEnergy p := by
  unfold gasEnergy
  rw [Finsupp.sum_single_index]
  simp

/-- **(R2, energy spectrum)** The multi-particle state `a = n.factorization` has total
energy `gasEnergy (primeFactorization n) = Real.log n`. -/
theorem gasEnergy_factorization (n : ℕ+) :
    gasEnergy (primeFactorization n) = Real.log (n : ℝ) := by
  have hrec : ∀ a : PrimeSpace, gasEnergy a = Real.log ((ofPrimeFinsupp a : ℕ) : ℝ) := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [gasEnergy_add, hf, hg, ofPrimeFinsupp_add, PNat.mul_coe, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (ofPrimeFinsupp f).ne_zero)
          (Nat.cast_ne_zero.mpr (ofPrimeFinsupp g).ne_zero)]
    | single p e =>
      rw [gasEnergy_single, ofPrimeFinsupp_single, Nat.cast_pow, Real.log_pow, modeEnergy]
  simpa [ofPrimeFinsupp_primeFactorization] using hrec (primeFactorization n)

/-- Boltzmann weight `exp(-β E(n))` of the microstate `n : ℕ+` at inverse temperature `β`. -/
noncomputable def boltzmannWeight (β : ℝ) (n : ℕ+) : ℝ :=
  Real.exp (-β * gasEnergy (primeFactorization n))

/-- The Boltzmann weight `exp(-β log n)` equals `n^(-β)` (and `1 / n^β`). -/
theorem boltzmannWeight_eq_rpow (β : ℝ) (n : ℕ+) :
    boltzmannWeight β n = (n : ℝ) ^ (-β) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  unfold boltzmannWeight
  rw [gasEnergy_factorization, Real.rpow_def_of_pos hn, mul_comm]

theorem boltzmannWeight_eq_one_div_rpow (β : ℝ) (n : ℕ+) :
    boltzmannWeight β n = 1 / (n : ℝ) ^ β := by
  rw [boltzmannWeight_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _), one_div]

theorem boltzmannWeight_mul (β : ℝ) (m n : ℕ+) :
    boltzmannWeight β (m * n) = boltzmannWeight β m * boltzmannWeight β n := by
  unfold boltzmannWeight
  rw [primeFactorization_mul, gasEnergy_add, mul_add, Real.exp_add]

/-- Single-mode bosonic partition function `Z_p(β) = ∑_{k=0}^∞ exp(-β k log p)` for prime
mode `p`. -/
noncomputable def modePartition (β : ℝ) (p : Nat.Primes) : ℝ :=
  ∑' k : ℕ, Real.exp (-β * ((k : ℝ) * modeEnergy p))

/-- For `β > 0`, the single-mode bosonic partition function sums to `(1 - p^(-β))⁻¹`. -/
theorem modePartition_eq {β : ℝ} (hβ : 0 < β) (p : Nat.Primes) :
    modePartition β p = (1 - (p.val : ℝ) ^ (-β))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_gt : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hterm : ∀ k : ℕ, Real.exp (-β * ((k : ℝ) * modeEnergy p)) = ((p.val : ℝ) ^ (-β)) ^ k := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos, modeEnergy]
    congr 1
    ring
  simp_rw [modePartition, hterm]
  have hlt : (p.val : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg hp_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt hβ)
  exact tsum_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt

theorem modePartition_gt_one {β : ℝ} (hβ : 0 < β) (p : Nat.Primes) :
    1 < modePartition β p := by
  rw [modePartition_eq hβ p]
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_gt : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hr_pos : 0 < (p.val : ℝ) ^ (-β) := Real.rpow_pos_of_pos hp_pos _
  have hr_lt : (p.val : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg hp_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt hβ)
  exact one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩

/-- Summability of the single-mode bosonic Boltzmann weights for `β > 0`. -/
theorem summable_modeBoltzmann {β : ℝ} (hβ : 0 < β) (p : Nat.Primes) :
    Summable (fun k : ℕ => Real.exp (-β * ((k : ℝ) * modeEnergy p))) := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_gt : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hterm : (fun k : ℕ => Real.exp (-β * ((k : ℝ) * modeEnergy p))) =
      fun k : ℕ => ((p.val : ℝ) ^ (-β)) ^ k := by
    funext k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos, modeEnergy]
    congr 1
    ring
  rw [hterm]
  have hlt : (p.val : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg hp_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt hβ)
  exact summable_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt

/-- Helper: independent nonnegative countable families factorise over any finite index set `T`. -/
private theorem tsum_finset_pi_prod {α : Type*} [DecidableEq α] (f : α → ℕ → ℝ)
    (hnn : ∀ a k, 0 ≤ f a k) (hsum : ∀ a, Summable (f a)) (T : Finset α) :
    Summable (fun g : T → ℕ => ∏ a : T, f a.val (g a)) ∧
      (∑' g : T → ℕ, ∏ a : T, f a.val (g a)) = ∏ a ∈ T, ∑' k : ℕ, f a k := by
  induction T using Finset.induction_on with
  | empty =>
    have : Unique ((∅ : Finset α) → ℕ) :=
      { default := fun a => absurd a.prop (Finset.notMem_empty _)
        uniq := fun g => funext fun a => absurd a.prop (Finset.notMem_empty _) }
    refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    rw [tsum_fintype]
    simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    let e : (ℕ × (T → ℕ)) ≃ (↑(insert q T) → ℕ) :=
      { toFun := fun ⟨k, g⟩ a =>
          if h : a.val = q then k else g ⟨a.val, (Finset.mem_insert.mp a.prop).resolve_left h⟩
        invFun := fun g =>
          (g ⟨q, Finset.mem_insert_self q T⟩,
           fun a => g ⟨a.val, Finset.mem_insert_of_mem a.prop⟩)
        left_inv := fun ⟨k, g⟩ => by
          ext
          · simp
          · rename_i a
            have hne : a.val ≠ q := fun h => hq (h ▸ a.prop)
            simp [hne]
        right_inv := fun g => by
          funext a
          by_cases h : a.val = q
          · have ha : a = ⟨q, Finset.mem_insert_self q T⟩ := Subtype.ext h
            simp [ha]
          · simp [h] }
    let F1 : ℕ → ℝ := f q
    let F2 : (T → ℕ) → ℝ := fun g => ∏ a : T, f a.val (g a)
    let G : (↑(insert q T) → ℕ) → ℝ := fun g => ∏ a : ↑(insert q T), f a.val (g a)
    have hfactor : ∀ x : ℕ × (T → ℕ), G (e x) = F1 x.1 * F2 x.2 := by
      rintro ⟨k, g⟩
      dsimp only [G, F1, F2]
      have hattach :
          (∏ a : ↑(insert q T), f a.val (e (k, g) a)) =
            ∏ a ∈ (insert q T).attach, f a.val (e (k, g) a) := rfl
      rw [hattach]
      let q' : ↑(insert q T) := ⟨q, Finset.mem_insert_self q T⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ q')]
      congr 1
      · simp [e, q']
      · symm
        refine Finset.prod_bij (fun (a : T) _ =>
            (⟨a.val, Finset.mem_insert_of_mem a.prop⟩ : ↑(insert q T))) ?_ ?_ ?_ ?_
        · intro a _
          refine Finset.mem_erase.mpr ⟨fun heq => hq (by
            have hv : a.val = q := congrArg Subtype.val heq
            rw [← hv]; exact a.prop), Finset.mem_attach _ _⟩
        · intro a₁ _ a₂ _ h
          exact Subtype.ext (by simpa using congrArg Subtype.val h)
        · intro a ha
          have hne : a.val ≠ q := fun hv => (Finset.mem_erase.mp ha).1 (Subtype.ext hv)
          exact ⟨⟨a.val, (Finset.mem_insert.mp a.prop).resolve_left hne⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩
        · intro a _
          have hne : a.val ≠ q := fun hv => hq (hv ▸ a.prop)
          simp [e, hne]
    have hs1 : Summable (fun k => ‖F1 k‖) :=
      (hsum q).congr fun k => (Real.norm_of_nonneg (hnn q k)).symm
    have hs2 : Summable (fun g => ‖F2 g‖) :=
      ih.1.congr fun g => (Real.norm_of_nonneg (Finset.prod_nonneg fun a _ => hnn a.val (g a))).symm
    have hprod_sum : Summable (fun x : ℕ × (T → ℕ) => F1 x.1 * F2 x.2) :=
      summable_mul_of_summable_norm hs1 hs2
    refine ⟨?_, ?_⟩
    · exact (e.summable_iff (f := G)).mp (hprod_sum.congr fun x => (hfactor x).symm)
    · change ∑' g, G g = (∑' k, F1 k) * ∏ a ∈ T, ∑' k, f a k
      rw [← e.tsum_eq G]
      simp_rw [hfactor]
      rw [← tsum_mul_tsum_of_summable_norm hs1 hs2, ih.2]

/-- **(R2, independent subsystems factorisation)** For any finite set `S : Finset Nat.Primes`
of independent prime modes and any `β > 0`, the joint partition function over all occupation
configurations `a : S → ℕ` equals the product of the individual mode partition functions. -/
theorem finiteSubsystemPartition_eq_prod {β : ℝ} (hβ : 0 < β) (S : Finset Nat.Primes) :
    (∑' a : S → ℕ, Real.exp (-β * ∑ p : S, (a p : ℝ) * modeEnergy p.val)) =
      ∏ p ∈ S, modePartition β p := by
  have hrewrite :
      (fun a : S → ℕ => Real.exp (-β * ∑ p : S, (a p : ℝ) * modeEnergy p.val)) =
        fun a : S → ℕ => ∏ p : S, Real.exp (-β * ((a p : ℝ) * modeEnergy p.val)) := by
    funext a
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hrewrite]
  exact (tsum_finset_pi_prod
    (fun p k => Real.exp (-β * ((k : ℝ) * modeEnergy p)))
    (fun _ _ => Real.exp_nonneg _)
    (fun p => summable_modeBoltzmann hβ p) S).2

/-- Total partition function `Z(β) = ∑_{n ≥ 1} exp(-β log n)` of the Riemann gas. -/
noncomputable def gasPartition (β : ℝ) : ℝ :=
  ∑' n : ℕ+, boltzmannWeight β n

/-- Real part of the Riemann zeta function along the real axis: `realZeta β = (ζ(β)).re`. -/
noncomputable def realZeta (β : ℝ) : ℝ :=
  (riemannZeta (β : ℂ)).re

/-- For `β > 1`, the Riemann gas Boltzmann weights `n ↦ exp(-β log n)` are summable on `ℕ+`. -/
theorem summable_boltzmannWeight {β : ℝ} (hβ : 1 < β) :
    Summable (boltzmannWeight β) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ β)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hβ
  have hpnat : Summable (fun n : ℕ+ => (((n : ℕ) : ℝ) ^ β)⁻¹) :=
    hnat.comp_injective PNat.coe_injective
  refine hpnat.congr fun n => ?_
  rw [boltzmannWeight_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _)]

/-- The Riemann gas partition function equals `∑_{n : ℕ+} n^(-β)`. -/
theorem gasPartition_eq_tsum_rpow (β : ℝ) :
    gasPartition β = ∑' n : ℕ+, (n : ℝ) ^ (-β) := by
  unfold gasPartition
  congr 1
  funext n
  exact boltzmannWeight_eq_rpow β n

/-- For `β > 1`, the Riemann gas partition function equals `∑_{n : ℕ} 1 / n^β`. -/
theorem gasPartition_eq_tsum_nat_rpow {β : ℝ} (hβ : 1 < β) :
    gasPartition β = ∑' n : ℕ, 1 / (n : ℝ) ^ β := by
  have hβ0 : β ≠ 0 := by linarith
  have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ β) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr hβ
  rw [hnat.tsum_eq_zero_add]
  have hzero : 1 / ((0 : ℕ) : ℝ) ^ β = 0 := by
    simp [Real.zero_rpow hβ0]
  rw [hzero, zero_add]
  rw [← tsum_pnat_eq_tsum_succ (f := fun n : ℕ => 1 / (n : ℝ) ^ β)]
  unfold gasPartition
  congr 1
  funext n
  exact boltzmannWeight_eq_one_div_rpow β n

/-- For real `β > 1`, coercing `gasPartition β` to `ℂ` yields `riemannZeta β`. -/
theorem ofReal_gasPartition_eq_riemannZeta {β : ℝ} (hβ : 1 < β) :
    (gasPartition β : ℂ) = riemannZeta (β : ℂ) := by
  have hs : 1 < (β : ℂ).re := by simpa using hβ
  rw [gasPartition_eq_tsum_nat_rpow hβ, zeta_eq_tsum_one_div_nat_cpow hs]
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

/-- **(R2, partition function equals `ζ(β)`)** For real `β > 1`, `gasPartition β = realZeta β`
and `(riemannZeta β).im = 0`. -/
theorem gasPartition_eq_realZeta {β : ℝ} (hβ : 1 < β) :
    gasPartition β = realZeta β := by
  unfold realZeta
  rw [← ofReal_gasPartition_eq_riemannZeta hβ, Complex.ofReal_re]

theorem riemannZeta_im_eq_zero_of_one_lt {β : ℝ} (hβ : 1 < β) :
    (riemannZeta (β : ℂ)).im = 0 := by
  rw [← ofReal_gasPartition_eq_riemannZeta hβ, Complex.ofReal_im]

/-- For `β > 1`, the Riemann gas partition function strictly exceeds `1` (hence is strictly
positive, so `Real.log (gasPartition β) > 0`). -/
theorem gasPartition_gt_one {β : ℝ} (hβ : 1 < β) : 1 < gasPartition β := by
  have hsum := summable_boltzmannWeight hβ
  have hnonneg : ∀ n : ℕ+, 0 ≤ boltzmannWeight β n := fun n => Real.exp_nonneg _
  have hle : ∑ n ∈ ({1, 2} : Finset ℕ+), boltzmannWeight β n ≤ gasPartition β :=
    hsum.sum_le_tsum {1, 2} (fun n _ => hnonneg n)
  have h12 : (1 : ℕ+) ≠ 2 := by decide
  rw [Finset.sum_pair h12] at hle
  have h1 : boltzmannWeight β 1 = 1 := by
    rw [boltzmannWeight_eq_rpow]
    simp
  have h2 : 0 < boltzmannWeight β 2 := Real.exp_pos _
  linarith

theorem realZeta_gt_one {β : ℝ} (hβ : 1 < β) : 1 < realZeta β := by
  rw [← gasPartition_eq_realZeta hβ]
  exact gasPartition_gt_one hβ

theorem realZeta_pos {β : ℝ} (hβ : 1 < β) : 0 < realZeta β :=
  lt_trans zero_lt_one (realZeta_gt_one hβ)

/-- **(R2, real Euler product via `HasProd`)** For real `β > 1`, the infinite product of
single-mode partition functions `modePartition β p = (1 - p^(-β))⁻¹` converges to
`gasPartition β = ζ(β)`. -/
theorem gasPartition_hasProd {β : ℝ} (hβ : 1 < β) :
    HasProd (fun p : Nat.Primes => modePartition β p) (gasPartition β) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  have hs : 1 < (β : ℂ).re := by simpa using hβ
  have hC := riemannZeta_eulerProduct_hasProd hs
  have hre : Tendsto (fun s : Finset Nat.Primes =>
      (∏ p ∈ s, (1 - (p : ℂ) ^ (-(β : ℂ)))⁻¹).re) atTop (𝓝 (riemannZeta (β : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hC
  have hEq : (fun s : Finset Nat.Primes =>
      (∏ p ∈ s, (1 - (p : ℂ) ^ (-(β : ℂ)))⁻¹).re) =
      fun s : Finset Nat.Primes => ∏ p ∈ s, modePartition β p := by
    funext s
    have hfactor : ∀ p : Nat.Primes,
        (1 - (p : ℂ) ^ (-(β : ℂ)))⁻¹ = ((modePartition β p : ℝ) : ℂ) := by
      intro p
      rw [modePartition_eq hβpos p, Complex.ofReal_inv, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg p.val),
        Complex.ofReal_natCast, Complex.ofReal_neg]
    simp_rw [hfactor]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hEq, ← realZeta, ← gasPartition_eq_realZeta hβ] at hre
  exact hre

/-- **(R2, Euler product equality)** For real `β > 1`, the Riemann gas partition function
equals the Euler product over all primes `∏_p (1 - p^(-β))⁻¹`. -/
theorem gasPartition_eq_eulerProduct {β : ℝ} (hβ : 1 < β) :
    gasPartition β = ∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-β))⁻¹ := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  have h := (gasPartition_hasProd hβ).tprod_eq.symm
  refine h.trans ?_
  congr 1
  funext p
  exact modePartition_eq hβpos p

/-- Helmholtz free energy `F(β) = -(1/β) log ζ(β)` of the Riemann gas. -/
noncomputable def freeEnergy (β : ℝ) : ℝ :=
  -(1 / β) * Real.log (realZeta β)

/-- For `β > 1`, the free energy equals `-(1/β) log Z(β)`. -/
theorem freeEnergy_eq_of_one_lt {β : ℝ} (hβ : 1 < β) :
    freeEnergy β = -(1 / β) * Real.log (gasPartition β) := by
  unfold freeEnergy
  rw [gasPartition_eq_realZeta hβ]

/-- **(R2, finiteness and sign of free energy)** For `β > 1`, the partition sum converges
(`Summable`), the Euler product converges (`Multipliable`), and the free energy `F(β)` is
well-defined, finite, and strictly negative. -/
theorem freeEnergy_neg_of_one_lt {β : ℝ} (hβ : 1 < β) :
    freeEnergy β < 0 := by
  unfold freeEnergy
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  have hlog : 0 < Real.log (realZeta β) := Real.log_pos (realZeta_gt_one hβ)
  have hinv : 0 < 1 / β := one_div_pos.mpr hβpos
  nlinarith

/-- **(R2, Hagedorn-type transition as `β → 1⁺`)** Because `ζ(s)` has a simple pole of
residue `1` at `s = 1`, the Riemann gas partition function `Z(β)` diverges to `+∞` as
`β → 1⁺`. -/
theorem gasPartition_tendsto_atTop :
    Tendsto gasPartition (𝓝[>] 1) atTop := by
  have hres : Tendsto (fun β : ℝ => (β - 1) * gasPartition β) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_sub_mul_tsum_nat_rpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    rw [gasPartition_eq_tsum_nat_rpow hβ]
  have hsub_pos : Tendsto (fun β : ℝ => β - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    have h1 : Tendsto (fun β : ℝ => β - 1) (𝓝[>] 1) (𝓝 (1 - 1)) :=
      (continuous_sub_right (1 : ℝ)).continuousWithinAt.tendsto
    rw [sub_self] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
      (by filter_upwards [self_mem_nhdsWithin] with β hβ; exact sub_pos.mpr (Set.mem_Ioi.mp hβ))
  have hinv : Tendsto (fun β : ℝ => (β - 1)⁻¹) (𝓝[>] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_pos
  have hmul : Tendsto (fun β : ℝ => ((β - 1) * gasPartition β) * (β - 1)⁻¹)
      (𝓝[>] 1) atTop :=
    Tendsto.pos_mul_atTop zero_lt_one hres hinv
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hne : β - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hβ)
  field_simp [hne]

/-- `realZeta β` diverges to `+∞` as `β → 1⁺`. -/
theorem realZeta_tendsto_atTop :
    Tendsto realZeta (𝓝[>] 1) atTop := by
  refine gasPartition_tendsto_atTop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact gasPartition_eq_realZeta hβ

/-- As `β → 1⁺`, the Helmholtz free energy `F(β) = -(1/β) log ζ(β)` diverges to `-∞`. -/
theorem freeEnergy_tendsto_atBot :
    Tendsto freeEnergy (𝓝[>] 1) atBot := by
  have hlog : Tendsto (fun β : ℝ => Real.log (realZeta β)) (𝓝[>] 1) atTop :=
    Real.tendsto_log_atTop.comp realZeta_tendsto_atTop
  have hinv : Tendsto (fun β : ℝ => (1 : ℝ) / β) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun β : ℝ => (1 : ℝ) / β) 1 :=
      continuousAt_const.div continuousAt_id (one_ne_zero (α := ℝ))
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hpos : Tendsto (fun β : ℝ => (1 / β) * Real.log (realZeta β)) (𝓝[>] 1) atTop :=
    Tendsto.pos_mul_atTop zero_lt_one hinv hlog
  have hneg : Tendsto (fun β : ℝ => -((1 / β) * Real.log (realZeta β))) (𝓝[>] 1) atBot :=
    tendsto_neg_atTop_atBot.comp hpos
  refine hneg.congr fun β => ?_
  unfold freeEnergy
  ring

/-- **(R2, Landauer cost — `N`-mode erasure)** Resetting an `N`-mode uniform binary
occupation register (`Fin N → Bool`) to a blank reference state in a thermal bath obeying
the Second Law (`Unification.Landauer`) dissipates heat at least `N * k_B T ln 2`. -/
theorem prime_modes_erasure_cost_ge (N : ℕ) {bath : Unification.Landauer.ThermalBath}
    (blank : Fin N → Bool)
    (proc : Unification.Landauer.ThermodynamicProcess (Ω := Fin N → Bool) bath)
    (hinit : proc.initial = Unification.Landauer.ProbDist.uniformBits N)
    (hfinal : proc.final = Unification.Landauer.ProbDist.pointMass blank) :
    (N : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat :=
  Unification.Landauer.landauer_m_bit_erasure N blank proc hinit hfinal

/-- **(R2, Landauer cost — registering `N` prime modes)** Registering the occupation of any
finite set `S : Finset Nat.Primes` of `N = S.card` prime modes through a Second-Law
registrar `M : Unification.Landauer.MemoryRegistrarModel Nat.Primes` dissipates heat at least
`N * k_B T ln 2`. -/
theorem prime_modes_registration_cost_ge
    (M : Unification.Landauer.MemoryRegistrarModel Nat.Primes) (S : Finset Nat.Primes) :
    (S.card : ℝ) * (M.bath.kT * Real.log 2) ≤ M.toRegistrar.recordHeat S :=
  M.toRegistrar_recordHeat_ge S

/-- **(R1 + R2 corollary)** Because there are infinitely many primes, no finite heat budget
`B` can register all prime modes of the Riemann gas. -/
theorem prime_modes_registration_cost_unbounded
    (M : Unification.Landauer.MemoryRegistrarModel Nat.Primes) (B : ℝ) :
    ∃ S : Finset Nat.Primes, B < M.toRegistrar.recordHeat S := by
  have hbit : 0 < M.bath.kT * Real.log 2 := mul_pos M.bath.kT_pos (Real.log_pos one_lt_two)
  have hfin : ∀ m : ℕ, ∃ S : Finset Nat.Primes, S.card = m := by
    intro m
    induction m with
    | zero => exact ⟨∅, rfl⟩
    | succ k ih =>
      rcases ih with ⟨S, hS⟩
      obtain ⟨p, hp⟩ := exists_prime_outside_finset S
      exact ⟨insert p S, by rw [Finset.card_insert_of_notMem hp, hS]⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (M.bath.kT * Real.log 2))
  rcases hfin N with ⟨S, hScard⟩
  refine ⟨S, ?_⟩
  have h1 : B < (N : ℝ) * (M.bath.kT * Real.log 2) := (div_lt_iff₀ hbit).mp hN
  have h2 := prime_modes_registration_cost_ge M S
  rw [hScard] at h2
  linarith

/-! ### Section 3: (R3) Primes as Loops — Matrix Euler Product, Traces, and Primitive Cycles -/

section FormalMatrixEulerProduct

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Product rule for the formal power-series derivative `d⁄dX` on finite products. -/
theorem derivative_finset_prod [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R⟦X⟧) :
    d⁄dX (∏ i ∈ s, f i) = ∑ j ∈ s, d⁄dX (f j) * ∏ i ∈ s.erase j, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (fun hmem => ha (Finset.mem_of_mem_erase hmem))]
      ring

/-- **Jacobi's formula in formal power series**: for any square matrix `M : Matrix V V R⟦X⟧`,
`d⁄dX (det M) = trace (adjugate M * M.map d⁄dX)`. -/
theorem derivative_matrix_det [CommRing R] (M : Matrix V V R⟦X⟧) :
    d⁄dX M.det = (M.adjugate * M.map (fun f => d⁄dX f)).trace := by
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm V,
      d⁄dX (Equiv.Perm.sign σ • ∏ i : V, M (σ i) i) =
        ∑ j : V, Equiv.Perm.sign σ •
          ∏ i : V, M.updateCol j (fun r => d⁄dX (M r j)) (σ i) i := by
    intro σ
    rw [Units.smul_def, map_zsmul, derivative_finset_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Units.smul_def]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.det_apply, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rfl

/-- The formal power-series matrix `I - X • A` in `Matrix V V R⟦X⟧`. -/
noncomputable def oneSubXSMul [CommRing R] (A : Matrix V V R) : Matrix V V R⟦X⟧ :=
  1 - (PowerSeries.X : R⟦X⟧) • A.map PowerSeries.C

/-- The formal geometric matrix series `∑_{k ≥ 0} A^k X^k` in `Matrix V V R⟦X⟧`. -/
noncomputable def geomMatrixSeries [CommRing R] (A : Matrix V V R) : Matrix V V R⟦X⟧ :=
  Matrix.of fun i j => PowerSeries.mk fun k => (A ^ k) i j

@[simp]
theorem coeff_geomMatrixSeries [CommRing R] (A : Matrix V V R) (i j : V) (k : ℕ) :
    PowerSeries.coeff k (geomMatrixSeries A i j) = (A ^ k) i j := by
  simp [geomMatrixSeries]

/-- Explicit matrix inverse in `Matrix V V R⟦X⟧`: `(1 - X • A) * (∑ A^k X^k) = 1`. -/
theorem oneSubXSMul_mul_geomMatrixSeries [CommRing R] (A : Matrix V V R) :
    oneSubXSMul A * geomMatrixSeries A = 1 := by
  ext i j k
  rw [oneSubXSMul, sub_mul, one_mul, Matrix.sub_apply, map_sub, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  cases k with
  | zero =>
    simp [Matrix.one_apply, pow_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, coeff_C_mul, coeff_geomMatrixSeries]
    have hpow : (A ^ (n + 1)) i j = ∑ l : V, A i l * (A ^ n) l j := by
      rw [pow_succ', Matrix.mul_apply]
    have h1 : PowerSeries.coeff (n + 1) ((1 : Matrix V V R⟦X⟧) i j) = 0 := by
      by_cases hij : i = j
      · subst hij; simp [PowerSeries.coeff_one]
      · simp [hij]
    rw [hpow, h1, sub_self]

/-- Left-inverse identity: `(∑ A^k X^k) * (1 - X • A) = 1`. -/
theorem geomMatrixSeries_mul_oneSubXSMul [CommRing R] (A : Matrix V V R) :
    geomMatrixSeries A * oneSubXSMul A = 1 := by
  ext i j k
  rw [oneSubXSMul, mul_sub, mul_one, Matrix.sub_apply, map_sub, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul]
  cases k with
  | zero =>
    simp [Matrix.one_apply, pow_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, coeff_mul_C, coeff_geomMatrixSeries]
    have hpow : (A ^ (n + 1)) i j = ∑ l : V, (A ^ n) i l * A l j := by
      rw [pow_succ, Matrix.mul_apply]
    have h1 : PowerSeries.coeff (n + 1) ((1 : Matrix V V R⟦X⟧) i j) = 0 := by
      by_cases hij : i = j
      · subst hij; simp [PowerSeries.coeff_one]
      · simp [hij]
    rw [hpow, h1, sub_self]

/-- Characteristic-style formal determinant `det(1 - X • A) ∈ R⟦X⟧`. -/
noncomputable def detOneSubXSMul [CommRing R] (A : Matrix V V R) : R⟦X⟧ :=
  (oneSubXSMul A).det

/-- The constant coefficient of `det(1 - X • A)` is `1`. -/
@[simp]
theorem constantCoeff_detOneSubXSMul [CommRing R] (A : Matrix V V R) :
    PowerSeries.constantCoeff (detOneSubXSMul A) = 1 := by
  unfold detOneSubXSMul
  have hdet : PowerSeries.constantCoeff (oneSubXSMul A).det =
      ((oneSubXSMul A).map PowerSeries.constantCoeff).det :=
    RingHom.map_det (PowerSeries.constantCoeff (R := R)) (oneSubXSMul A)
  rw [hdet]
  have hmap : (oneSubXSMul A).map PowerSeries.constantCoeff = (1 : Matrix V V R) := by
    ext i j
    simp [oneSubXSMul, Matrix.one_apply]
  rw [hmap, Matrix.det_one]

/-- `det(1 - X • A)` is a unit in `R⟦X⟧`. -/
theorem isUnit_detOneSubXSMul [CommRing R] (A : Matrix V V R) :
    IsUnit (detOneSubXSMul A) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- The formal logarithmic trace series `L_A(X) = ∑_{k ≥ 1} (tr(A^k) / k) X^k ∈ R⟦X⟧`. -/
noncomputable def traceLogSeries [CommRing R] [Algebra ℚ R] (A : Matrix V V R) : R⟦X⟧ :=
  PowerSeries.mk fun k =>
    if k = 0 then 0 else algebraMap ℚ R (1 / (k : ℚ)) * (A ^ k).trace

@[simp]
theorem constantCoeff_traceLogSeries [CommRing R] [Algebra ℚ R] (A : Matrix V V R) :
    PowerSeries.constantCoeff (traceLogSeries A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, traceLogSeries, coeff_mk]
  simp

theorem hasSubst_traceLogSeries [CommRing R] [Algebra ℚ R] (A : Matrix V V R) :
    PowerSeries.HasSubst (traceLogSeries A) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_traceLogSeries A)

/-- The formal derivative of `∑_{k ≥ 1} (tr(A^k) / k) X^k` is `∑_{n ≥ 0} tr(A^{n+1}) X^n`. -/
theorem derivative_traceLogSeries [CommRing R] [Algebra ℚ R] (A : Matrix V V R) :
    d⁄dX (traceLogSeries A) = PowerSeries.mk fun n => (A ^ (n + 1)).trace := by
  ext n
  rw [coeff_derivative, traceLogSeries, coeff_mk, coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by simp
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  calc
    algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * (A ^ (n + 1)).trace * ((n : R) + 1)
      = (algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * algebraMap ℚ R ((n + 1 : ℕ) : ℚ)) *
          (A ^ (n + 1)).trace := by rw [hcast]; ring
    _ = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ)) * (A ^ (n + 1)).trace := by
          rw [← map_mul]
    _ = (A ^ (n + 1)).trace := by rw [one_div_mul_cancel hne, map_one, one_mul]

omit [Fintype V] in
/-- Entrywise derivative of `1 - X • A` is `-A`. -/
theorem map_derivative_oneSubXSMul [CommRing R] (A : Matrix V V R) :
    (oneSubXSMul A).map (fun f => d⁄dX f) = -(A.map PowerSeries.C) := by
  ext i j
  simp only [oneSubXSMul, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, map_sub, Derivation.leibniz,
    derivative_X, derivative_C, mul_zero, zero_add]
  split_ifs <;> simp

/-- Differential equation for the formal determinant:
`d⁄dX det(1 - X • A) = - det(1 - X • A) * d⁄dX (traceLogSeries A)`. -/
theorem derivative_detOneSubXSMul [CommRing R] [Algebra ℚ R] (A : Matrix V V R) :
    d⁄dX (detOneSubXSMul A) = -detOneSubXSMul A * d⁄dX (traceLogSeries A) := by
  unfold detOneSubXSMul
  rw [derivative_matrix_det, map_derivative_oneSubXSMul]
  have hadj : (oneSubXSMul A).adjugate = (oneSubXSMul A).det • geomMatrixSeries A := by
    have hmul := congrArg (fun M => geomMatrixSeries A * M) (Matrix.mul_adjugate (oneSubXSMul A))
    rw [← Matrix.mul_assoc, geomMatrixSeries_mul_oneSubXSMul, one_mul, Matrix.mul_smul,
      Matrix.mul_one] at hmul
    exact hmul
  rw [hadj, Matrix.smul_mul, Matrix.mul_neg, smul_neg, Matrix.trace_neg,
    Matrix.trace_smul, smul_eq_mul, neg_mul]
  congr 2
  ext n
  rw [derivative_traceLogSeries, coeff_mk]
  change PowerSeries.coeff n (∑ i : V, (geomMatrixSeries A * A.map PowerSeries.C) i i) =
    ∑ i : V, (A ^ (n + 1)) i i
  rw [map_sum]
  simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, coeff_mul_C, coeff_geomMatrixSeries]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ, Matrix.mul_apply]

/-- The formal matrix zeta series `Z_A(X) = exp(∑_{k ≥ 1} (tr(A^k) / k) X^k) ∈ R⟦X⟧`. -/
noncomputable def matrixZetaSeries [CommRing R] [Algebra ℚ R] (A : Matrix V V R) : R⟦X⟧ :=
  (PowerSeries.exp R).subst (traceLogSeries A)

/-- **(R3, Ihara-style matrix Euler product in `R⟦X⟧`)**
For any square matrix `A` over a commutative `ℚ`-algebra `R`,
`det(1 - X • A) * exp(∑_{k ≥ 1} (tr(A^k) / k) X^k) = 1`. -/
theorem detOneSubXSMul_mul_matrixZetaSeries [CommRing R] [Algebra ℚ R] (A : Matrix V V R) :
    detOneSubXSMul A * matrixZetaSeries A = 1 := by
  have _ : IsAddTorsionFree R := IsAddTorsionFree.of_module_rat R
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul]
    unfold matrixZetaSeries
    rw [derivative_subst (hg := hasSubst_traceLogSeries A), derivative_exp,
      derivative_detOneSubXSMul]
    ring
  · rw [map_mul, constantCoeff_detOneSubXSMul, one_mul, map_one]
    unfold matrixZetaSeries
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero (constantCoeff_traceLogSeries A),
      constantCoeff_exp, map_one]

/-- **(R3, inverted matrix Euler product over any characteristic-zero field)**
Over any field `K` with `[Algebra ℚ K]` (in particular `ℚ`, `ℝ`, `ℂ`),
`(det(1 - X • A))⁻¹ = exp(∑_{k ≥ 1} (tr(A^k) / k) X^k)` in `K⟦X⟧`. -/
theorem inv_detOneSubXSMul_eq_exp_traceLogSeries {K : Type*} [Field K] [Algebra ℚ K]
    (A : Matrix V V K) :
    (detOneSubXSMul A)⁻¹ = (PowerSeries.exp K).subst (traceLogSeries A) := by
  have hc : PowerSeries.constantCoeff (detOneSubXSMul A) ≠ 0 := by simp
  exact (PowerSeries.inv_eq_iff_mul_eq_one hc).mpr (by
    rw [mul_comm]
    exact detOneSubXSMul_mul_matrixZetaSeries A)

end FormalMatrixEulerProduct

/-! #### Closed walks, traces, clock-invariance, and unique primitive factorization -/

section ClosedWalksAndPrimitives

variable {V R : Type*}

/-- Cyclic successor `r ↦ (r + 1) mod k` on `Fin k` for `0 < k`. -/
def nextIdx {k : ℕ} (hk : 0 < k) : Equiv.Perm (Fin k) where
  toFun r := ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩
  invFun r := ⟨(r.val + (k - 1)) % k, Nat.mod_lt _ hk⟩
  left_inv r := by
    apply Fin.ext
    dsimp only
    have hr : r.val < k := r.isLt
    rw [Nat.mod_add_mod, show r.val + 1 + (k - 1) = r.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  right_inv r := by
    apply Fin.ext
    dsimp only
    have hr : r.val < k := r.isLt
    rw [Nat.mod_add_mod, show r.val + (k - 1) + 1 = r.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Weight of a closed walk `w : Fin k → V` (`0 < k`) with respect to matrix `A : Matrix V V R`:
`∏ r : Fin k, A (w r) (w (nextIdx hk r))`. -/
def walkWeight [CommSemiring R] (A : Matrix V V R) {k : ℕ} (hk : 0 < k) (w : Fin k → V) : R :=
  ∏ r : Fin k, A (w r) (w (nextIdx hk r))

/-- For `k = m + 1`, `walkWeight A` agrees identically with `Unification.Clocks.cycleProd A`. -/
theorem walkWeight_eq_cycleProd {K : Type*} [Field K] (A : Matrix V V K) {m : ℕ}
    (w : Fin (m + 1) → V) :
    walkWeight A (Nat.succ_pos m) w = Unification.Clocks.cycleProd A w := rfl

/-- Helper: entry `(A ^ (m + 1)) u v` expressed as a sum over intermediate vertices
`Fin m → V`. -/
private theorem pow_apply_eq_sum_walks [Fintype V] [DecidableEq V] [CommSemiring R] (A : Matrix V V R) :
    ∀ (m : ℕ) (u v : V),
      (A ^ (m + 1)) u v =
        ∑ f : Fin m → V,
          A u (if h : 0 < m then f ⟨0, h⟩ else v) *
            ∏ i : Fin m,
              A (f i) (if h : i.val + 1 < m then f ⟨i.val + 1, h⟩ else v)
  | 0, u, v => by
    simp
  | m + 1, u, v => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [pow_apply_eq_sum_walks A m]
    have hbij :
        (∑ x : V, A u x *
          ∑ f : Fin m → V,
            A x (if h : 0 < m then f ⟨0, h⟩ else v) *
              ∏ i : Fin m,
                A (f i) (if h : i.val + 1 < m then f ⟨i.val + 1, h⟩ else v)) =
        ∑ g : Fin (m + 1) → V,
          A u (if h : 0 < m + 1 then g ⟨0, h⟩ else v) *
            ∏ i : Fin (m + 1),
              A (g i) (if h : i.val + 1 < m + 1 then g ⟨i.val + 1, h⟩ else v) := by
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => V)) _ _ fun ⟨x, f⟩ => ?_
      simp only [Fin.consEquiv_apply, Nat.succ_pos, ↓reduceDIte]
      congr 1
      rw [Fin.prod_univ_succ]
      congr 1
      · simp only [Fin.val_zero, zero_add, Fin.cons_zero]
        by_cases hm : 0 < m
        · have h1 : 1 < m + 1 := by omega
          rw [dite_eq_left hm, dite_eq_left h1,
            show (⟨1, h1⟩ : Fin (m + 1)) = Fin.succ ⟨0, hm⟩ from rfl, Fin.cons_succ]
        · have h1 : ¬ (1 < m + 1) := by omega
          simp [hm, h1]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Fin.cons_succ, Fin.val_succ]
        by_cases hi : i.val + 1 < m
        · have hi' : i.val + 1 + 1 < m + 1 := by omega
          rw [dite_eq_left hi, dite_eq_left hi',
            show (⟨i.val + 1 + 1, hi'⟩ : Fin (m + 1)) = Fin.succ ⟨i.val + 1, hi⟩ from rfl,
            Fin.cons_succ]
        · have hi' : ¬ (i.val + 1 + 1 < m + 1) := by omega
          simp [hi, hi']
    exact hbij

/-- **(R3, trace counts weighted closed walks)** For every `k > 0`,
`tr(A^k) = ∑ w : Fin k → V, walkWeight A hk w`. -/
theorem trace_pow_eq_sum_walkWeight [Fintype V] [DecidableEq V] [CommSemiring R] (A : Matrix V V R)
    {k : ℕ} (hk : 0 < k) :
    (A ^ k).trace = ∑ w : Fin k → V, walkWeight A hk w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold Matrix.trace Matrix.diag
  simp_rw [pow_apply_eq_sum_walks A m]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => V)) _ _ fun ⟨u, f⟩ => ?_
  unfold walkWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.consEquiv_apply, Fin.cons_zero, nextIdx, Equiv.coe_fn_mk, Fin.val_zero, zero_add]
    by_cases hm : 0 < m
    · have hmod : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have hidx : (⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
          Fin.succ ⟨0, hm⟩ := Fin.ext hmod
      rw [dite_eq_left hm, hidx, Fin.cons_succ]
    · have hm0 : m = 0 := by omega
      subst hm0
      simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_succ, nextIdx, Equiv.coe_fn_mk, Fin.val_succ]
    by_cases hi : i.val + 1 < m
    · have hlt : i.val + 1 + 1 < m + 1 := by omega
      have hmod : (i.val + 1 + 1) % (m + 1) = i.val + 1 + 1 := Nat.mod_eq_of_lt hlt
      have hidx : (⟨(i.val + 1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
          Fin.succ ⟨i.val + 1, hi⟩ := Fin.ext hmod
      rw [dite_eq_left hi, hidx, Fin.cons_succ]
    · have heq : i.val + 1 = m := by omega
      have hmod : (i.val + 1 + 1) % (m + 1) = 0 := by rw [heq, Nat.mod_self]
      have hidx : (⟨(i.val + 1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 :=
        Fin.ext hmod
      rw [dite_eq_right hi, hidx, Fin.cons_zero]

/-- Adjacency matrix of a finite directed graph `E : V → V → Prop` over a semiring `R`. -/
def adjMatrix (R : Type*) [Semiring R] (E : V → V → Prop) [DecidableRel E] : Matrix V V R :=
  Matrix.of fun u v => if E u v then 1 else 0

/-- Predicate that `w : Fin k → V` is a valid directed closed walk in `E`. -/
def IsGraphClosedWalk (E : V → V → Prop) {k : ℕ} (hk : 0 < k) (w : Fin k → V) : Prop :=
  ∀ r : Fin k, E (w r) (w (nextIdx hk r))

instance instDecidableIsGraphClosedWalk (E : V → V → Prop) [DecidableRel E]
    {k : ℕ} (hk : 0 < k) (w : Fin k → V) : Decidable (IsGraphClosedWalk E hk w) :=
  Fintype.decidableForallFintype

/-- **(R3, graph closed-walk counting)** For the adjacency matrix of any finite directed
graph `E` and any `k > 0`, `tr(adjMatrix^k)` equals the exact number of closed directed walks
of length `k`. -/
theorem trace_pow_adjMatrix_eq_card_closedWalks [Fintype V] [DecidableEq V] [CommSemiring R]
    (E : V → V → Prop) [DecidableRel E] {k : ℕ} (hk : 0 < k) :
    ((adjMatrix R E) ^ k).trace =
      ((Finset.univ.filter (IsGraphClosedWalk E hk)).card : R) := by
  rw [trace_pow_eq_sum_walkWeight (adjMatrix R E) hk, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold walkWeight adjMatrix
  by_cases hw : IsGraphClosedWalk E hk w
  · rw [ite_eq_left hw, Nat.cast_one]
    exact Finset.prod_eq_one fun r _ => by simp [hw r]
  · rw [ite_eq_right hw, Nat.cast_zero]
    unfold IsGraphClosedWalk at hw
    push Not at hw
    rcases hw with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- **(R3, Clocks connection — clock-invariance of traces)** Because traces are sums of
closed-loop products `cycleProd`, `tr(A^k)` is invariant under every clock-origin shift
`Unification.Clocks.shiftAction u A`. -/
theorem trace_pow_shiftAction [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (u : Unification.Clocks.ClockShift V K) (A : Matrix V V K) (k : ℕ) :
    ((Matrix.of (Unification.Clocks.shiftAction u (fun i j => A i j))) ^ k).trace =
      (A ^ k).trace := by
  cases k with
  | zero => simp only [pow_zero]
  | succ m =>
    rw [trace_pow_eq_sum_walkWeight _ (Nat.succ_pos m),
      trace_pow_eq_sum_walkWeight _ (Nat.succ_pos m)]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact Unification.Clocks.cycleProd_shiftAction u (fun i j => A i j) w

theorem trace_pow_shiftInvariantAll [Fintype V] [DecidableEq V] {K : Type*} [Field K] (k : ℕ) :
    Unification.Clocks.ShiftInvariantAll
      (fun A : Unification.Clocks.PairData V K => ((Matrix.of A) ^ k).trace) :=
  fun u A => trace_pow_shiftAction u (Matrix.of A) k

/-- The formal logarithmic trace series is clock-shift invariant. -/
theorem traceLogSeries_shiftAction [Fintype V] [DecidableEq V] {K : Type*} [Field K] [Algebra ℚ K]
    (u : Unification.Clocks.ClockShift V K) (A : Matrix V V K) :
    traceLogSeries (Matrix.of (Unification.Clocks.shiftAction u (fun i j => A i j))) =
      traceLogSeries A := by
  ext k
  simp only [traceLogSeries, coeff_mk]
  split_ifs
  · rfl
  · rw [trace_pow_shiftAction]

/-- **(R3, Clocks connection — clock-invariance of the matrix Euler product)** Both
`matrixZetaSeries A = exp(∑ tr(A^k) X^k / k)` and `det(1 - X • A)` are invariant under
every clock-origin shift `Unification.Clocks.shiftAction u`. -/
theorem matrixZetaSeries_shiftInvariantAll [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] [Algebra ℚ K] :
    Unification.Clocks.ShiftInvariantAll
      (fun A : Unification.Clocks.PairData V K => matrixZetaSeries (Matrix.of A)) := by
  intro u A
  unfold matrixZetaSeries
  exact congrArg (fun g => (PowerSeries.exp K).subst g)
    (traceLogSeries_shiftAction u (Matrix.of A))

theorem detOneSubXSMul_shiftInvariantAll [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] [Algebra ℚ K] :
    Unification.Clocks.ShiftInvariantAll
      (fun A : Unification.Clocks.PairData V K => detOneSubXSMul (Matrix.of A)) := by
  intro u A
  let M₁ : Matrix V V K := Matrix.of (Unification.Clocks.shiftAction u A)
  let M₂ : Matrix V V K := Matrix.of A
  let d₁ := detOneSubXSMul M₁
  let d₂ := detOneSubXSMul M₂
  let z := matrixZetaSeries M₂
  have hz : matrixZetaSeries M₁ = z := matrixZetaSeries_shiftInvariantAll u A
  have h1 : d₁ * z = 1 := by
    rw [← hz]
    exact detOneSubXSMul_mul_matrixZetaSeries M₁
  have h2 : d₂ * z = 1 := detOneSubXSMul_mul_matrixZetaSeries M₂
  calc
    d₁ = d₁ * 1 := (mul_one d₁).symm
    _ = d₁ * (d₂ * z) := by rw [h2]
    _ = (d₁ * z) * d₂ := by ring
    _ = 1 * d₂ := by rw [h1]
    _ = d₂ := one_mul d₂

/-! #### Primitive closed walks and unique factorization into primitive cycles -/

/-- Cyclic rotation of a closed walk `w : Fin k → V` (`0 < k`) by `s` steps. -/
def rotateWalk {k : ℕ} (hk : 0 < k) (s : ℕ) (w : Fin k → V) : Fin k → V :=
  fun i => w ⟨(i.val + s) % k, Nat.mod_lt _ hk⟩

/-- `d` is a period of the closed walk `w : Fin k → V` if `0 < d`, `d ∣ k`, and `w` is
invariant under cyclic rotation by `d`. -/
def IsPeriod {k : ℕ} (hk : 0 < k) (w : Fin k → V) (d : ℕ) : Prop :=
  0 < d ∧ d ∣ k ∧ ∀ i : Fin k, w ⟨(i.val + d) % k, Nat.mod_lt _ hk⟩ = w i

/-- A closed walk `w : Fin k → V` (`0 < k`) is **primitive** if it has no proper period
dividing `k` (i.e. its minimal period equals `k`). -/
def IsPrimitiveWalk {k : ℕ} (hk : 0 < k) (w : Fin k → V) : Prop :=
  ∀ d : ℕ, IsPeriod hk w d → d = k

instance instDecidableIsPeriod [DecidableEq V] {k : ℕ} (hk : 0 < k) (w : Fin k → V) (d : ℕ) :
    Decidable (IsPeriod hk w d) := by
  unfold IsPeriod
  infer_instance

instance instDecidableIsPrimitiveWalk [DecidableEq V] {k : ℕ} (hk : 0 < k) (w : Fin k → V) :
    Decidable (IsPrimitiveWalk hk w) := by
  refine decidable_of_iff (∀ d ∈ k.divisors, IsPeriod hk w d → d = k) ?_
  constructor
  · intro h d hd
    exact h d (Nat.mem_divisors.mpr ⟨hd.2.1, hk.ne'⟩) hd
  · intro h d _ hd
    exact h d hd

/-- Every closed walk of length `k > 0` has `k` itself as a period. -/
theorem isPeriod_self {k : ℕ} (hk : 0 < k) (w : Fin k → V) : IsPeriod hk w k :=
  ⟨hk, dvd_refl k, fun i => by
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]⟩

/-- Shift invariance by an integer multiple of a period `d`, reduced modulo `k`. -/
private theorem isPeriod_zmod_shift {k : ℕ} (hk : 0 < k) {w : Fin k → V} {d : ℕ}
    (hd : IsPeriod hk w d) (m : ℤ) (i : Fin k) :
    w ⟨Int.toNat (((i.val : ℤ) + m * (d : ℤ)) % (k : ℤ)), by
      have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
      have hnn := Int.emod_nonneg ((i.val : ℤ) + m * (d : ℤ)) hk0.ne'
      have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + m * (d : ℤ)) hk0
      omega⟩ = w i := by
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  have hstep_pos : ∀ j : Fin k,
      w ⟨Int.toNat (((j.val : ℤ) + (d : ℤ)) % (k : ℤ)), by
        have hnn := Int.emod_nonneg ((j.val : ℤ) + (d : ℤ)) hk0.ne'
        have hlt := Int.emod_lt_of_pos ((j.val : ℤ) + (d : ℤ)) hk0
        omega⟩ = w j := by
    intro j
    have heq : Int.toNat (((j.val : ℤ) + (d : ℤ)) % (k : ℤ)) = (j.val + d) % k := by
      rw [← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast]
    simpa [heq] using hd.2.2 j
  have hstep_neg : ∀ j : Fin k,
      w ⟨Int.toNat (((j.val : ℤ) - (d : ℤ)) % (k : ℤ)), by
        have hnn := Int.emod_nonneg ((j.val : ℤ) - (d : ℤ)) hk0.ne'
        have hlt := Int.emod_lt_of_pos ((j.val : ℤ) - (d : ℤ)) hk0
        omega⟩ = w j := by
    intro j
    let j' : Fin k := ⟨Int.toNat (((j.val : ℤ) - (d : ℤ)) % (k : ℤ)), by
      have hnn := Int.emod_nonneg ((j.val : ℤ) - (d : ℤ)) hk0.ne'
      have hlt := Int.emod_lt_of_pos ((j.val : ℤ) - (d : ℤ)) hk0
      omega⟩
    have h1 := hstep_pos j'
    have hback : (⟨Int.toNat (((j'.val : ℤ) + (d : ℤ)) % (k : ℤ)), by
        have hnn := Int.emod_nonneg ((j'.val : ℤ) + (d : ℤ)) hk0.ne'
        have hlt := Int.emod_lt_of_pos ((j'.val : ℤ) + (d : ℤ)) hk0
        omega⟩ : Fin k) = j := by
      apply Fin.ext
      dsimp only [j']
      have hnn := Int.emod_nonneg ((j.val : ℤ) - (d : ℤ)) hk0.ne'
      have hj' : (Int.toNat (((j.val : ℤ) - (d : ℤ)) % (k : ℤ)) : ℤ) =
          ((j.val : ℤ) - (d : ℤ)) % (k : ℤ) := Int.toNat_of_nonneg hnn
      have hmod : (((j.val : ℤ) - (d : ℤ)) % (k : ℤ) + (d : ℤ)) % (k : ℤ) = (j.val : ℤ) := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.isLt)]
      rw [hj', hmod, Int.toNat_natCast]
    rw [hback] at h1
    exact h1.symm
  induction m using Int.induction_on generalizing i with
  | zero =>
    congr 1
    apply Fin.ext
    simp only [zero_mul, add_zero]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt), Int.toNat_natCast]
  | succ n ih =>
    let i' : Fin k := ⟨Int.toNat (((i.val : ℤ) + (n : ℤ) * (d : ℤ)) % (k : ℤ)), by
      have hnn := Int.emod_nonneg ((i.val : ℤ) + (n : ℤ) * (d : ℤ)) hk0.ne'
      have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + (n : ℤ) * (d : ℤ)) hk0
      omega⟩
    have h1 := hstep_pos i'
    have hidx : (⟨Int.toNat (((i'.val : ℤ) + (d : ℤ)) % (k : ℤ)), by
        have hnn := Int.emod_nonneg ((i'.val : ℤ) + (d : ℤ)) hk0.ne'
        have hlt := Int.emod_lt_of_pos ((i'.val : ℤ) + (d : ℤ)) hk0
        omega⟩ : Fin k) =
        ⟨Int.toNat (((i.val : ℤ) + ((n : ℤ) + 1) * (d : ℤ)) % (k : ℤ)), by
          have hnn := Int.emod_nonneg ((i.val : ℤ) + ((n : ℤ) + 1) * (d : ℤ)) hk0.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + ((n : ℤ) + 1) * (d : ℤ)) hk0
          omega⟩ := by
      apply Fin.ext
      dsimp only [i']
      have hnn := Int.emod_nonneg ((i.val : ℤ) + (n : ℤ) * (d : ℤ)) hk0.ne'
      rw [Int.toNat_of_nonneg hnn]
      congr 1
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1
      ring
    rw [hidx] at h1
    exact h1.trans (ih i)
  | pred n ih =>
    let i' : Fin k := ⟨Int.toNat (((i.val : ℤ) + (-(n : ℤ)) * (d : ℤ)) % (k : ℤ)), by
      have hnn := Int.emod_nonneg ((i.val : ℤ) + (-(n : ℤ)) * (d : ℤ)) hk0.ne'
      have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + (-(n : ℤ)) * (d : ℤ)) hk0
      omega⟩
    have h1 := hstep_neg i'
    have hidx : (⟨Int.toNat (((i'.val : ℤ) - (d : ℤ)) % (k : ℤ)), by
        have hnn := Int.emod_nonneg ((i'.val : ℤ) - (d : ℤ)) hk0.ne'
        have hlt := Int.emod_lt_of_pos ((i'.val : ℤ) - (d : ℤ)) hk0
        omega⟩ : Fin k) =
        ⟨Int.toNat (((i.val : ℤ) + (-(n : ℤ) - 1) * (d : ℤ)) % (k : ℤ)), by
          have hnn := Int.emod_nonneg ((i.val : ℤ) + (-(n : ℤ) - 1) * (d : ℤ)) hk0.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + (-(n : ℤ) - 1) * (d : ℤ)) hk0
          omega⟩ := by
      apply Fin.ext
      dsimp only [i']
      have hnn := Int.emod_nonneg ((i.val : ℤ) + (-(n : ℤ)) * (d : ℤ)) hk0.ne'
      rw [Int.toNat_of_nonneg hnn]
      congr 1
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      congr 1
      ring
    rw [hidx] at h1
    exact h1.trans (ih i)

/-- **Circular periodicity closure under `gcd`** (via Bézout's identity): if `d₁` and `d₂`
are periods of a closed walk `w`, then `Nat.gcd d₁ d₂` is also a period of `w`. -/
theorem isPeriod_gcd {k : ℕ} (hk : 0 < k) {w : Fin k → V} {d₁ d₂ : ℕ}
    (h₁ : IsPeriod hk w d₁) (h₂ : IsPeriod hk w d₂) :
    IsPeriod hk w (Nat.gcd d₁ d₂) := by
  refine ⟨Nat.gcd_pos_of_pos_left d₂ h₁.1, dvd_trans (Nat.gcd_dvd_left d₁ d₂) h₁.2.1, fun i => ?_⟩
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  let a : ℤ := Nat.gcdA d₁ d₂
  let b : ℤ := Nat.gcdB d₁ d₂
  have hbez : ((Nat.gcd d₁ d₂ : ℕ) : ℤ) = (d₁ : ℤ) * a + (d₂ : ℤ) * b :=
    Nat.gcd_eq_gcd_ab d₁ d₂
  let j : Fin k := ⟨Int.toNat (((i.val : ℤ) + a * (d₁ : ℤ)) % (k : ℤ)), by
    have hnn := Int.emod_nonneg ((i.val : ℤ) + a * (d₁ : ℤ)) hk0.ne'
    have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + a * (d₁ : ℤ)) hk0
    omega⟩
  have step1 : w j = w i := isPeriod_zmod_shift hk h₁ a i
  have step2 := isPeriod_zmod_shift hk h₂ b j
  have hidx : (⟨Int.toNat (((j.val : ℤ) + b * (d₂ : ℤ)) % (k : ℤ)), by
      have hnn := Int.emod_nonneg ((j.val : ℤ) + b * (d₂ : ℤ)) hk0.ne'
      have hlt := Int.emod_lt_of_pos ((j.val : ℤ) + b * (d₂ : ℤ)) hk0
      omega⟩ : Fin k) = ⟨(i.val + Nat.gcd d₁ d₂) % k, Nat.mod_lt _ hk⟩ := by
    apply Fin.ext
    dsimp only [j]
    have hnn := Int.emod_nonneg ((i.val : ℤ) + a * (d₁ : ℤ)) hk0.ne'
    rw [Int.toNat_of_nonneg hnn]
    have hmod : (((i.val : ℤ) + a * (d₁ : ℤ)) % (k : ℤ) + b * (d₂ : ℤ)) % (k : ℤ) =
        (((i.val + Nat.gcd d₁ d₂) % k : ℕ) : ℤ) := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.natCast_emod, Int.natCast_add, hbez]
      congr 1
      ring
    rw [hmod, Int.toNat_natCast]
  rw [hidx] at step2
  exact step2.trans step1

/-- A closed walk with period `d` satisfies `w i = w (i % d)` for every `i : Fin k`. -/
theorem isPeriod_eq_mod {k : ℕ} (hk : 0 < k) {w : Fin k → V} {d : ℕ}
    (hd : IsPeriod hk w d) (i : Fin k) :
    w i = w ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd.1) (Nat.le_of_dvd hk hd.2.1)⟩ := by
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  let r : Fin k := ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd.1) (Nat.le_of_dvd hk hd.2.1)⟩
  have hq : i.val = i.val % d + (i.val / d) * d := by
    have := Nat.div_add_mod i.val d
    linarith
  have hshift := isPeriod_zmod_shift hk hd ((i.val / d : ℕ) : ℤ) r
  have hidx : (⟨Int.toNat (((r.val : ℤ) + ((i.val / d : ℕ) : ℤ) * (d : ℤ)) % (k : ℤ)), by
      have hnn := Int.emod_nonneg ((r.val : ℤ) + ((i.val / d : ℕ) : ℤ) * (d : ℤ)) hk0.ne'
      have hlt := Int.emod_lt_of_pos ((r.val : ℤ) + ((i.val / d : ℕ) : ℤ) * (d : ℤ)) hk0
      omega⟩ : Fin k) = i := by
    apply Fin.ext
    dsimp only [r]
    have hnat : ((i.val % d : ℕ) : ℤ) + ((i.val / d : ℕ) : ℤ) * (d : ℤ) = (i.val : ℤ) := by
      exact_mod_cast hq.symm
    rw [hnat, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt),
      Int.toNat_natCast]
  rw [hidx] at hshift
  exact hshift

/-- Primitive factorisation of a closed walk of length `k`: a divisor `d ∣ k` (`0 < d`)
and a primitive closed walk `prim : Fin d → V` whose `(k / d)`-fold repetition recovers the
walk. -/
structure PrimitiveFactorization (V : Type*) (k : ℕ) where
  /-- Length of the underlying primitive cycle. -/
  d : ℕ
  /-- Positivity of the primitive period. -/
  hd_pos : 0 < d
  /-- The primitive period divides the total walk length `k`. -/
  hd_dvd : d ∣ k
  /-- The underlying primitive closed walk of length `d`. -/
  prim : Fin d → V
  /-- Primitivity of `prim`: no proper period divides `d`. -/
  isPrim : IsPrimitiveWalk hd_pos prim

namespace PrimitiveFactorization

/-- Expand a primitive factorisation `(d, prim)` into the full closed walk of length `k`
by repeating `prim` `k / d` times. -/
def expand {k : ℕ} (f : PrimitiveFactorization V k) : Fin k → V :=
  fun i => f.prim ⟨i.val % f.d, Nat.mod_lt _ f.hd_pos⟩

/-- Repetition multiplicity `r = k / d` of a primitive factorisation. -/
def multiplicity {k : ℕ} (f : PrimitiveFactorization V k) : ℕ :=
  k / f.d

theorem ext {k : ℕ} {f g : PrimitiveFactorization V k} (hd : f.d = g.d)
    (hp : ∀ (i : ℕ) (hi : i < f.d), f.prim ⟨i, hi⟩ = g.prim ⟨i, hd ▸ hi⟩) :
    f = g := by
  cases f with
  | mk df hdf_pos hdf_dvd pf hpf =>
    cases g with
    | mk dg hdg_pos hdg_dvd pg hpg =>
      dsimp only at hd hp
      subst hd
      have hfun : pf = pg := funext fun ⟨i, hi⟩ => hp i hi
      subst hfun
      rfl

/-- `f.d` is always a period of `f.expand`. -/
theorem expand_isPeriod {k : ℕ} (hk : 0 < k) (f : PrimitiveFactorization V k) :
    IsPeriod hk f.expand f.d := by
  refine ⟨f.hd_pos, f.hd_dvd, fun i => ?_⟩
  unfold expand
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.mod_mod_of_dvd _ f.hd_dvd, Nat.add_mod_right]

end PrimitiveFactorization

/-- Minimal period of a closed walk `w : Fin k → V` (`0 < k`). -/
noncomputable def minPeriod {k : ℕ} (hk : 0 < k) (w : Fin k → V) : ℕ :=
  by
    classical
    exact Nat.find ⟨k, isPeriod_self hk w⟩

theorem minPeriod_isPeriod {k : ℕ} (hk : 0 < k) (w : Fin k → V) :
    IsPeriod hk w (minPeriod hk w) := by
  classical
  exact Nat.find_spec (⟨k, isPeriod_self hk w⟩ : ∃ d, IsPeriod hk w d)

theorem minPeriod_le_of_isPeriod {k : ℕ} (hk : 0 < k) {w : Fin k → V} {d : ℕ}
    (hd : IsPeriod hk w d) :
    minPeriod hk w ≤ d := by
  classical
  exact Nat.find_min' (⟨k, isPeriod_self hk w⟩ : ∃ d, IsPeriod hk w d) hd

theorem minPeriod_dvd_of_isPeriod {k : ℕ} (hk : 0 < k) {w : Fin k → V} {d : ℕ}
    (hd : IsPeriod hk w d) :
    minPeriod hk w ∣ d := by
  have hg := isPeriod_gcd hk (minPeriod_isPeriod hk w) hd
  have hle := minPeriod_le_of_isPeriod hk hg
  have hge : Nat.gcd (minPeriod hk w) d ≤ minPeriod hk w :=
    Nat.le_of_dvd (minPeriod_isPeriod hk w).1 (Nat.gcd_dvd_left _ _)
  have heq : Nat.gcd (minPeriod hk w) d = minPeriod hk w := le_antisymm hge hle
  rw [← heq]
  exact Nat.gcd_dvd_right _ _

/-- **(R3, unique factorisation of closed walks into primitive cycles)**
Every closed walk `w : Fin k → V` (`0 < k`) factors uniquely as the `(k / d)`-fold repetition
of a primitive closed walk `prim : Fin d → V` with `d ∣ k`. -/
theorem existsUnique_primitive_factorization {k : ℕ} (hk : 0 < k) (w : Fin k → V) :
    ∃! f : PrimitiveFactorization V k, f.expand = w := by
  let d₀ := minPeriod hk w
  have hd₀ : IsPeriod hk w d₀ := minPeriod_isPeriod hk w
  have hd₀_le : d₀ ≤ k := Nat.le_of_dvd hk hd₀.2.1
  let p₀ : Fin d₀ → V := fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hd₀_le⟩
  have hp₀_prim : IsPrimitiveWalk hd₀.1 p₀ := by
    intro e he
    have he_period : IsPeriod hk w e := by
      refine ⟨he.1, dvd_trans he.2.1 hd₀.2.1, fun i => ?_⟩
      have hi1 := isPeriod_eq_mod hk hd₀ ⟨(i.val + e) % k, Nat.mod_lt _ hk⟩
      have hi2 := isPeriod_eq_mod hk hd₀ i
      rw [hi1, hi2]
      have hmod : ((i.val + e) % k) % d₀ = (i.val % d₀ + e) % d₀ := by
        rw [Nat.mod_mod_of_dvd _ hd₀.2.1, Nat.add_mod]
        simp [Nat.add_mod]
      have hstep := he.2.2 ⟨i.val % d₀, Nat.mod_lt _ hd₀.1⟩
      simpa [p₀, hmod] using hstep
    have hdvd := minPeriod_dvd_of_isPeriod hk he_period
    exact Nat.dvd_antisymm he.2.1 hdvd
  let f₀ : PrimitiveFactorization V k :=
    { d := d₀
      hd_pos := hd₀.1
      hd_dvd := hd₀.2.1
      prim := p₀
      isPrim := hp₀_prim }
  refine ⟨f₀, ?_, ?_⟩
  · funext i
    exact (isPeriod_eq_mod hk hd₀ i).symm
  · intro f hf
    have hfd : IsPeriod hk w f.d := by
      rw [← hf]
      exact f.expand_isPeriod hk
    have hd₀_dvd_f : d₀ ∣ f.d := minPeriod_dvd_of_isPeriod hk hfd
    have hd₀_prim_period : IsPeriod f.hd_pos f.prim d₀ := by
      refine ⟨hd₀.1, hd₀_dvd_f, fun i => ?_⟩
      have h1 : f.prim ⟨(i.val + d₀) % f.d, Nat.mod_lt _ f.hd_pos⟩ =
          w ⟨(i.val + d₀) % f.d, lt_of_lt_of_le (Nat.mod_lt _ f.hd_pos) (Nat.le_of_dvd hk f.hd_dvd)⟩ := by
        rw [← hf]
        unfold PrimitiveFactorization.expand
        congr 1
        apply Fin.ext
        dsimp only
        rw [Nat.mod_mod_of_dvd _ (dvd_refl f.d)]
      have h2 : f.prim i =
          w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_dvd hk f.hd_dvd)⟩ := by
        rw [← hf]
        unfold PrimitiveFactorization.expand
        congr 1
        apply Fin.ext
        dsimp only
        exact (Nat.mod_eq_of_lt i.isLt).symm
      rw [h1, h2]
      have h3 := isPeriod_eq_mod hk hd₀
        ⟨(i.val + d₀) % f.d, lt_of_lt_of_le (Nat.mod_lt _ f.hd_pos) (Nat.le_of_dvd hk f.hd_dvd)⟩
      have h4 := isPeriod_eq_mod hk hd₀
        ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_dvd hk f.hd_dvd)⟩
      rw [h3, h4]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.mod_mod_of_dvd _ hd₀_dvd_f, Nat.add_mod_right]
    have hdeq : d₀ = f.d := f.isPrim d₀ hd₀_prim_period
    refine PrimitiveFactorization.ext hdeq.symm fun i hi => ?_
    have hfi : f.prim ⟨i, hi⟩ = f.expand ⟨i, lt_of_lt_of_le hi (Nat.le_of_dvd hk f.hd_dvd)⟩ := by
      unfold PrimitiveFactorization.expand
      congr 1
      apply Fin.ext
      dsimp only
      exact (Nat.mod_eq_of_lt hi).symm
    rw [hfi, hf]

/-- **(R3, weight multiplicativity under repetition)** Repeating a primitive closed walk
`prim : Fin d → V` `k / d` times raises its walk weight to the `(k / d)`-th power. -/
theorem walkWeight_repeat [CommSemiring R] (A : Matrix V V R) {k : ℕ} (hk : 0 < k)
    (f : PrimitiveFactorization V k) :
    walkWeight A hk f.expand = (walkWeight A f.hd_pos f.prim) ^ (k / f.d) := by
  have hkd : k / f.d * f.d = k := Nat.div_mul_cancel f.hd_dvd
  let e : Fin (k / f.d) × Fin f.d ≃ Fin k :=
    (finProdFinEquiv).trans (finCongr hkd)
  unfold walkWeight
  rw [← Fintype.prod_equiv e _ _ (fun _ => rfl), Fintype.prod_prod_type]
  have hconst : ∀ q : Fin (k / f.d),
      (∏ r : Fin f.d,
        A (f.expand (e (q, r))) (f.expand (nextIdx hk (e (q, r))))) =
        ∏ r : Fin f.d, A (f.prim r) (f.prim (nextIdx f.hd_pos r)) := by
    intro q
    refine Finset.prod_congr rfl fun r _ => ?_
    have heval : (e (q, r)).val = r.val + f.d * q.val := by
      simp [e, finProdFinEquiv]
    have h1 : (e (q, r)).val % f.d = r.val := by
      rw [heval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    have h2 : ((e (q, r)).val + 1) % k % f.d = (r.val + 1) % f.d := by
      rw [Nat.mod_mod_of_dvd _ f.hd_dvd, heval, show r.val + f.d * q.val + 1 = (r.val + 1) + f.d * q.val by omega,
        Nat.add_mul_mod_self_left]
    simp only [PrimitiveFactorization.expand, nextIdx, Equiv.coe_fn_mk]
    congr 1 <;> (congr 1; apply Fin.ext; simp [h1, h2])
  simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **(R3, distinct rotations of a primitive cycle)** All `d` cyclic rotations of a primitive
closed walk `p : Fin d → V` are pairwise distinct (so each unrooted primitive cycle of length
`d` represents exactly `d` rooted primitive walks). -/
theorem primitive_rotations_distinct {d : ℕ} (hd : 0 < d) {p : Fin d → V}
    (hp : IsPrimitiveWalk hd p) {a b : Fin d}
    (hrot : rotateWalk hd a.val p = rotateWalk hd b.val p) :
    a = b := by
  by_contra hne
  wlog hab : a.val < b.val generalizing a b
  · exact this hrot.symm (Ne.symm hne) (by omega)
  let s : ℕ := b.val - a.val
  have hs_pos : 0 < s := by omega
  have hs_lt : s < d := by omega
  have hshift : ∀ i : Fin d, p ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩ = p i := by
    intro i
    let j : Fin d := ⟨(i.val + (d - a.val)) % d, Nat.mod_lt _ hd⟩
    have hj := congrFun hrot j
    unfold rotateWalk at hj
    have hlhs : (j.val + a.val) % d = i.val := by
      dsimp only [j]
      rw [Nat.mod_add_mod, show i.val + (d - a.val) + a.val = i.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hrhs : (j.val + b.val) % d = (i.val + s) % d := by
      dsimp only [j]
      rw [Nat.mod_add_mod, show i.val + (d - a.val) + b.val = (i.val + s) + d by omega,
        Nat.add_mod_right]
    have hjl : (⟨(j.val + a.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = i := Fin.ext hlhs
    have hjr : (⟨(j.val + b.val) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩ := Fin.ext hrhs
    rw [hjl, hjr] at hj
    exact hj.symm
  -- Iterate `hshift` using Bézout's identity for `gcd s d` to obtain a proper period `g ∣ d`.
  have hper_g : IsPeriod hd p (Nat.gcd s d) := by
    have hd0 : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
    have hstep_pos : ∀ j : Fin d,
        p ⟨Int.toNat (((j.val : ℤ) + (s : ℤ)) % (d : ℤ)), by
          have hnn := Int.emod_nonneg ((j.val : ℤ) + (s : ℤ)) hd0.ne'
          have hlt := Int.emod_lt_of_pos ((j.val : ℤ) + (s : ℤ)) hd0
          omega⟩ = p j := by
      intro j
      have heq : Int.toNat (((j.val : ℤ) + (s : ℤ)) % (d : ℤ)) = (j.val + s) % d := by
        rw [← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast]
      simpa [heq] using hshift j
    have hstep_neg : ∀ j : Fin d,
        p ⟨Int.toNat (((j.val : ℤ) - (s : ℤ)) % (d : ℤ)), by
          have hnn := Int.emod_nonneg ((j.val : ℤ) - (s : ℤ)) hd0.ne'
          have hlt := Int.emod_lt_of_pos ((j.val : ℤ) - (s : ℤ)) hd0
          omega⟩ = p j := by
      intro j
      let j' : Fin d := ⟨Int.toNat (((j.val : ℤ) - (s : ℤ)) % (d : ℤ)), by
        have hnn := Int.emod_nonneg ((j.val : ℤ) - (s : ℤ)) hd0.ne'
        have hlt := Int.emod_lt_of_pos ((j.val : ℤ) - (s : ℤ)) hd0
        omega⟩
      have h1 := hstep_pos j'
      have hback : (⟨Int.toNat (((j'.val : ℤ) + (s : ℤ)) % (d : ℤ)), by
          have hnn := Int.emod_nonneg ((j'.val : ℤ) + (s : ℤ)) hd0.ne'
          have hlt := Int.emod_lt_of_pos ((j'.val : ℤ) + (s : ℤ)) hd0
          omega⟩ : Fin d) = j := by
        apply Fin.ext
        dsimp only [j']
        have hnn := Int.emod_nonneg ((j.val : ℤ) - (s : ℤ)) hd0.ne'
        rw [Int.toNat_of_nonneg hnn]
        have hmod : (((j.val : ℤ) - (s : ℤ)) % (d : ℤ) + (s : ℤ)) % (d : ℤ) = (j.val : ℤ) := by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.isLt)]
        rw [hmod, Int.toNat_natCast]
      rw [hback] at h1
      exact h1.symm
    have hmul_s : ∀ (m : ℤ) (i : Fin d),
        p ⟨Int.toNat (((i.val : ℤ) + m * (s : ℤ)) % (d : ℤ)), by
          have hnn := Int.emod_nonneg ((i.val : ℤ) + m * (s : ℤ)) hd0.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + m * (s : ℤ)) hd0
          omega⟩ = p i := by
      intro m
      induction m using Int.induction_on with
      | zero =>
        intro i
        congr 1; apply Fin.ext; simp only [zero_mul, add_zero]
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt), Int.toNat_natCast]
      | succ n ih =>
        intro i
        let i' : Fin d := ⟨Int.toNat (((i.val : ℤ) + (n : ℤ) * (s : ℤ)) % (d : ℤ)), by
          have hnn := Int.emod_nonneg ((i.val : ℤ) + (n : ℤ) * (s : ℤ)) hd0.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + (n : ℤ) * (s : ℤ)) hd0
          omega⟩
        have h1 := hstep_pos i'
        have hidx : (⟨Int.toNat (((i'.val : ℤ) + (s : ℤ)) % (d : ℤ)), by
            have hnn := Int.emod_nonneg ((i'.val : ℤ) + (s : ℤ)) hd0.ne'
            have hlt := Int.emod_lt_of_pos ((i'.val : ℤ) + (s : ℤ)) hd0
            omega⟩ : Fin d) =
            ⟨Int.toNat (((i.val : ℤ) + ((n : ℤ) + 1) * (s : ℤ)) % (d : ℤ)), by
              have hnn := Int.emod_nonneg ((i.val : ℤ) + ((n : ℤ) + 1) * (s : ℤ)) hd0.ne'
              have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + ((n : ℤ) + 1) * (s : ℤ)) hd0
              omega⟩ := by
          apply Fin.ext; dsimp only [i']
          have hnn := Int.emod_nonneg ((i.val : ℤ) + (n : ℤ) * (s : ℤ)) hd0.ne'
          rw [Int.toNat_of_nonneg hnn]
          congr 1; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
        rw [hidx] at h1
        exact h1.trans (ih i)
      | pred n ih =>
        intro i
        let i' : Fin d := ⟨Int.toNat (((i.val : ℤ) + (-(n : ℤ)) * (s : ℤ)) % (d : ℤ)), by
          have hnn := Int.emod_nonneg ((i.val : ℤ) + (-(n : ℤ)) * (s : ℤ)) hd0.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + (-(n : ℤ)) * (s : ℤ)) hd0
          omega⟩
        have h1 := hstep_neg i'
        have hidx : (⟨Int.toNat (((i'.val : ℤ) - (s : ℤ)) % (d : ℤ)), by
            have hnn := Int.emod_nonneg ((i'.val : ℤ) - (s : ℤ)) hd0.ne'
            have hlt := Int.emod_lt_of_pos ((i'.val : ℤ) - (s : ℤ)) hd0
            omega⟩ : Fin d) =
            ⟨Int.toNat (((i.val : ℤ) + (-(n : ℤ) - 1) * (s : ℤ)) % (d : ℤ)), by
              have hnn := Int.emod_nonneg ((i.val : ℤ) + (-(n : ℤ) - 1) * (s : ℤ)) hd0.ne'
              have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + (-(n : ℤ) - 1) * (s : ℤ)) hd0
              omega⟩ := by
          apply Fin.ext; dsimp only [i']
          have hnn := Int.emod_nonneg ((i.val : ℤ) + (-(n : ℤ)) * (s : ℤ)) hd0.ne'
          rw [Int.toNat_of_nonneg hnn]
          congr 1; rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]; congr 1; ring
        rw [hidx] at h1
        exact h1.trans (ih i)
    refine ⟨Nat.gcd_pos_of_pos_left d hs_pos, Nat.gcd_dvd_right s d, fun i => ?_⟩
    have hbez : ((Nat.gcd s d : ℕ) : ℤ) = (s : ℤ) * Nat.gcdA s d + (d : ℤ) * Nat.gcdB s d :=
      Nat.gcd_eq_gcd_ab s d
    have hms := hmul_s (Nat.gcdA s d) i
    have hidx : (⟨Int.toNat (((i.val : ℤ) + Nat.gcdA s d * (s : ℤ)) % (d : ℤ)), by
        have hnn := Int.emod_nonneg ((i.val : ℤ) + Nat.gcdA s d * (s : ℤ)) hd0.ne'
        have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + Nat.gcdA s d * (s : ℤ)) hd0
        omega⟩ : Fin d) = ⟨(i.val + Nat.gcd s d) % d, Nat.mod_lt _ hd⟩ := by
      apply Fin.ext
      have hmod : ((i.val : ℤ) + Nat.gcdA s d * (s : ℤ)) % (d : ℤ) =
          (((i.val + Nat.gcd s d) % d : ℕ) : ℤ) := by
        rw [Int.natCast_emod, Int.natCast_add, hbez]
        have hmul : (i.val : ℤ) + ((s : ℤ) * Nat.gcdA s d + (d : ℤ) * Nat.gcdB s d) =
            ((i.val : ℤ) + Nat.gcdA s d * (s : ℤ)) + (d : ℤ) * Nat.gcdB s d := by ring
        rw [hmul, Int.add_mul_emod_self_left]
      dsimp only
      rw [hmod, Int.toNat_natCast]
    rw [hidx] at hms
    exact hms
  have hgd := hp (Nat.gcd s d) hper_g
  have hle : Nat.gcd s d ≤ s := Nat.le_of_dvd hs_pos (Nat.gcd_dvd_left s d)
  omega

/-- The finite set of all primitive closed walks of length `d` on `V` (empty if `d = 0`). -/
def primitiveWalks (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) : Finset (Fin d → V) :=
  if h : 0 < d then Finset.univ.filter (IsPrimitiveWalk h) else ∅

/-- **(R3, trace decomposition over primitive cycles)** For every `k > 0`,
`tr(A^k)` decomposes uniquely over divisors `d ∣ k` and primitive closed walks `p` of length
`d` as `∑_{d ∣ k} ∑_{p primitive of length d} (walkWeight A p) ^ (k / d)`. -/
theorem trace_pow_eq_sum_primitive [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Matrix V V R) {k : ℕ} (hk : 0 < k) :
    (A ^ k).trace =
      ∑ d ∈ k.divisors.attach,
        ∑ p ∈ primitiveWalks V d.val,
          (walkWeight A (Nat.pos_of_mem_divisors d.prop) p) ^ (k / d.val) := by
  rw [trace_pow_eq_sum_walkWeight A hk]
  let S : Finset (Σ d : {d // d ∈ k.divisors}, Fin d.val → V) :=
    k.divisors.attach.sigma (fun d => primitiveWalks V d.val)
  have hsum :
      (∑ d ∈ k.divisors.attach,
        ∑ p ∈ primitiveWalks V d.val,
          (walkWeight A (Nat.pos_of_mem_divisors d.prop) p) ^ (k / d.val)) =
      ∑ x ∈ S, (walkWeight A (Nat.pos_of_mem_divisors x.1.prop) x.2) ^ (k / x.1.val) := by
    rw [Finset.sum_sigma]
  rw [hsum]
  symm
  refine Finset.sum_bij
    (fun (x : Σ d : {d // d ∈ k.divisors}, Fin d.val → V) (hx : x ∈ S) =>
      ({ d := x.1.val
         hd_pos := Nat.pos_of_mem_divisors x.1.prop
         hd_dvd := Nat.dvd_of_mem_divisors x.1.prop
         prim := x.2
         isPrim := by
           have hx2 : x.2 ∈ primitiveWalks V x.1.val := (Finset.mem_sigma.mp hx).2
           have hpos := Nat.pos_of_mem_divisors x.1.prop
           simp only [primitiveWalks, hpos, ↓reduceDIte, Finset.mem_filter,
             Finset.mem_univ, true_and] at hx2
           exact hx2 } : PrimitiveFactorization V k).expand)
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x hx y hy hxy
    have hprim_x : IsPrimitiveWalk (Nat.pos_of_mem_divisors x.1.prop) x.2 := by
      have hx2 := (Finset.mem_sigma.mp hx).2
      have hpos := Nat.pos_of_mem_divisors x.1.prop
      simp only [primitiveWalks, hpos, ↓reduceDIte, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx2
      exact hx2
    have hprim_y : IsPrimitiveWalk (Nat.pos_of_mem_divisors y.1.prop) y.2 := by
      have hy2 := (Finset.mem_sigma.mp hy).2
      have hpos := Nat.pos_of_mem_divisors y.1.prop
      simp only [primitiveWalks, hpos, ↓reduceDIte, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy2
      exact hy2
    let fx : PrimitiveFactorization V k :=
      ⟨x.1.val, Nat.pos_of_mem_divisors x.1.prop, Nat.dvd_of_mem_divisors x.1.prop, x.2, hprim_x⟩
    let fy : PrimitiveFactorization V k :=
      ⟨y.1.val, Nat.pos_of_mem_divisors y.1.prop, Nat.dvd_of_mem_divisors y.1.prop, y.2, hprim_y⟩
    obtain ⟨f0, _, huniq⟩ := existsUnique_primitive_factorization hk fx.expand
    have hfx : fx = f0 := huniq fx rfl
    have hfy : fy = f0 := huniq fy hxy.symm
    have hfeq : fx = fy := hfx.trans hfy.symm
    have hd : x.1.val = y.1.val := congrArg PrimitiveFactorization.d hfeq
    have hx1y1 : x.1 = y.1 := Subtype.ext hd
    cases x with
    | mk dx px =>
      cases y with
      | mk dy py =>
        dsimp only at hx1y1 hfeq
        subst hx1y1
        have hpeq : px = py := by
          have := congrArg (fun f : PrimitiveFactorization V k => f.expand) hfeq
          funext i
          have h1 := congrFun this ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors dx.prop))⟩
          simpa [fx, fy, PrimitiveFactorization.expand, Nat.mod_eq_of_lt i.isLt] using h1
        subst hpeq
        rfl
  · intro w _
    obtain ⟨f, hfw, _⟩ := existsUnique_primitive_factorization hk w
    have hdmem : f.d ∈ k.divisors := Nat.mem_divisors.mpr ⟨f.hd_dvd, hk.ne'⟩
    refine ⟨⟨⟨f.d, hdmem⟩, f.prim⟩, ?_, hfw⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, ?_⟩
    simp only [primitiveWalks, f.hd_pos, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact f.isPrim
  · intro x hx
    have hprim_x : IsPrimitiveWalk (Nat.pos_of_mem_divisors x.1.prop) x.2 := by
      have hx2 := (Finset.mem_sigma.mp hx).2
      have hpos := Nat.pos_of_mem_divisors x.1.prop
      simp only [primitiveWalks, hpos, ↓reduceDIte, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx2
      exact hx2
    let fx : PrimitiveFactorization V k :=
      ⟨x.1.val, Nat.pos_of_mem_divisors x.1.prop, Nat.dvd_of_mem_divisors x.1.prop, x.2, hprim_x⟩
    exact (walkWeight_repeat A hk fx).symm

end ClosedWalksAndPrimitives

/-! #### Analytic Number Theory Context Statements (Stated Without Proof) -/

section AnalyticContext

/-- **[Context — stated without proof]** Mathlib's formal statement of the **Riemann Hypothesis**:
every nontrivial zero of `riemannZeta` lies on the critical line `Re(s) = 1/2`.

Note: a public Lean formalisation/proof of related results by Alpöge et al. exists outside
this repository and is intentionally not imported here; this declaration records the exact
Mathlib `RiemannHypothesis` statement as context for the prime/loop spectral bridge. -/
def RiemannHypothesisContext : Prop :=
  RiemannHypothesis

/-- **[Context — stated without proof]** Predicate picking out nontrivial zeros of `ζ(s)`. -/
def IsNontrivialZetaZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1

/-- **[Context — stated without proof]** Statement of **Weil's explicit formula** (Weil 1952,
*Sur les "formules explicites" de la théorie des nombres premiers*, Comm. Sém. Math. Univ.
Lund): for an admissible test function `h : ℝ → ℂ` with transform `hHat : ℂ → ℂ`,
the spectral sum over nontrivial zeros `ρ` of `ζ` balances the prime-power sum weighted by
`log p / p^(m/2)` plus the pole terms at `0, 1` and the archimedean contribution `W_∞(h)`. -/
def WeilExplicitFormulaContext
    (h : ℝ → ℂ) (hHat : ℂ → ℂ) (archimedeanTerm : ℂ) : Prop :=
  (∑' ρ : {s : ℂ // IsNontrivialZetaZero s}, hHat ρ.val) =
    hHat 0 + hHat 1 -
      (∑' p : Nat.Primes, ∑' m : ℕ+,
        (((Real.log (p.val : ℝ) / ((p.val : ℝ) ^ (((m : ℕ) : ℝ) / 2))) : ℝ) : ℂ) *
          (h (((m : ℕ) : ℝ) * Real.log (p.val : ℝ)) +
            h (-(((m : ℕ) : ℝ) * Real.log (p.val : ℝ))))) +
      archimedeanTerm

/-- The GUE (Gaussian Unitary Ensemble) two-point pair-correlation density
`1 - (sin (π x) / (π x))²` (Montgomery 1973; Dyson 1962). -/
noncomputable def guePairCorrelationDensity (x : ℝ) : ℝ :=
  1 - (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2

/-- **[Context — stated without proof]** Statement of **Montgomery's pair-correlation
conjecture** (Montgomery 1973, *The pair correlation of zeros of the zeta function*,
Proc. Symp. Pure Math. 24:181–193): for the ordered positive ordinates `0 < γ 0 ≤ γ 1 ≤ ...`
of the nontrivial zeros of `ζ` (with counting function `N(T) = (T / (2π)) log (T / (2π))`)
and every `0 < α < β`, the rescaled pair-correlation count of distinct zeros up to height `T`
converges as `T → ∞` to the GUE integral `∫ x in α..β, (1 - (sin(π x)/(π x))²)`. -/
def MontgomeryPairCorrelationContext (γ : ℕ → ℝ) (zeroCount : ℝ → ℕ) : Prop :=
  ∀ α β : ℝ, 0 < α → α < β →
    Tendsto
      (fun T : ℝ =>
        (((Finset.range (zeroCount T) ×ˢ Finset.range (zeroCount T)).filter
          fun ij => ij.1 ≠ ij.2 ∧
            α ≤ (γ ij.1 - γ ij.2) * (Real.log T / (2 * Real.pi)) ∧
            (γ ij.1 - γ ij.2) * (Real.log T / (2 * Real.pi)) ≤ β).card : ℝ) /
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))))
      atTop
      (𝓝 (∫ x in α..β, guePairCorrelationDensity x))

end AnalyticContext

/-! ### Section 4: Final Bridge Theorem `primes_bridge` -/

/-- **Main Bridge Theorem (`primes_bridge`)**: bundles (R1) prime factorisation as an
infinite-dimensional basis code with a non-additive, rate-independent 1D shadow; (R2) the
Riemann gas partition function, Euler product, Hagedorn divergence at `β → 1⁺`, and Landauer
registration cost for `N` prime modes; and (R3) the formal Ihara-style matrix Euler product,
trace-as-closed-walks representation, clock-shift invariance, and unique factorisation of
closed walks into primitive cycles. -/
theorem primes_bridge
    {β : ℝ} (hβ : 1 < β)
    (M : Unification.Landauer.MemoryRegistrarModel Nat.Primes)
    (S : Finset Nat.Primes)
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (u : Unification.Clocks.ClockShift V ℝ)
    {k : ℕ} (hk : 0 < k) :
    -- (R1) Infinite-dimensional prime basis code and CodeShadow connection
    (Function.Bijective primeFactorization ∧
      (∀ m n : ℕ+, primeFactorization (m * n) = primeFactorization m + primeFactorization n) ∧
      (∀ p : Nat.Primes, ∀ a : PrimeSpace, a p = 0 → (ofPrimeFinsupp a : ℕ) ≠ p.val) ∧
      (∃ n : ℕ+, ∃ p : Nat.Primes, p ∉ S ∧ 0 < primeFactorization n p) ∧
      Function.Injective numberLineShadow ∧
      Unification.CodeShadow.IsRateIndependent numberLineShadow ∧
      ¬ (∀ a b : PrimeSpace,
          numberLineShadow (a + b) = numberLineShadow a + numberLineShadow b)) ∧
    -- (R2) Riemann gas, Euler product, Hagedorn transition, and Landauer cost
    (gasPartition β = realZeta β ∧
      gasPartition β = ∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-β))⁻¹ ∧
      Summable (boltzmannWeight β) ∧
      freeEnergy β < 0 ∧
      Tendsto gasPartition (𝓝[>] 1) atTop ∧
      (S.card : ℝ) * (M.bath.kT * Real.log 2) ≤ M.toRegistrar.recordHeat S) ∧
    -- (R3) Matrix Euler product, closed walks, clock-invariance, and primitive factorisation
    ((detOneSubXSMul A)⁻¹ = (PowerSeries.exp ℝ).subst (traceLogSeries A) ∧
      (A ^ k).trace = ∑ w : Fin k → V, walkWeight A hk w ∧
      ((Matrix.of (Unification.Clocks.shiftAction u (fun i j => A i j))) ^ k).trace =
        (A ^ k).trace ∧
      (∀ w : Fin k → V, ∃! f : PrimitiveFactorization V k, f.expand = w) ∧
      (A ^ k).trace =
        ∑ d ∈ k.divisors.attach,
          ∑ p ∈ primitiveWalks V d.val,
            (walkWeight A (Nat.pos_of_mem_divisors d.prop) p) ^ (k / d.val)) :=
  ⟨⟨primeFactorization_bijective,
    primeFactorization_mul,
    prime_not_prod_of_other_primes,
    no_finite_prime_coordinates S,
    numberLineShadow_injective,
    numberLineShadow_rate_independent,
    numberLineShadow_not_additive⟩,
   ⟨gasPartition_eq_realZeta hβ,
    gasPartition_eq_eulerProduct hβ,
    summable_boltzmannWeight hβ,
    freeEnergy_neg_of_one_lt hβ,
    gasPartition_tendsto_atTop,
    prime_modes_registration_cost_ge M S⟩,
   ⟨inv_detOneSubXSMul_eq_exp_traceLogSeries A,
    trace_pow_eq_sum_walkWeight A hk,
    trace_pow_shiftAction u A k,
    existsUnique_primitive_factorization hk,
    trace_pow_eq_sum_primitive A hk⟩⟩

end Unification.Primes

-- Audit for every theorem in Unification.Primes
#print axioms Unification.Primes.primeFactorization_apply
#print axioms Unification.Primes.ofPrimeFinsupp_val
#print axioms Unification.Primes.primeFactorization_one
#print axioms Unification.Primes.primeFactorization_mul
#print axioms Unification.Primes.primeFactorization_prime
#print axioms Unification.Primes.ofPrimeFinsupp_zero
#print axioms Unification.Primes.ofPrimeFinsupp_add
#print axioms Unification.Primes.ofPrimeFinsupp_single
#print axioms Unification.Primes.ofPrimeFinsupp_primeFactorization
#print axioms Unification.Primes.primeFactorization_ofPrimeFinsupp
#print axioms Unification.Primes.primeFactorization_bijective
#print axioms Unification.Primes.ofPrimeFinsupp_injective
#print axioms Unification.Primes.prime_not_prod_of_other_primes
#print axioms Unification.Primes.exists_prime_outside_finset
#print axioms Unification.Primes.infinite_primes
#print axioms Unification.Primes.primeRealSpace_not_finite
#print axioms Unification.Primes.no_finite_prime_coordinates
#print axioms Unification.Primes.finite_coord_projection_not_injective
#print axioms Unification.Primes.numberLineShadow_injective
#print axioms Unification.Primes.numberLineShadow_rate_independent
#print axioms Unification.Primes.numberLineShadow_add
#print axioms Unification.Primes.numberLineShadow_not_additive
#print axioms Unification.Primes.numberLineShadow_not_linear_codeLayer
#print axioms Unification.Primes.modeEnergy_pos
#print axioms Unification.Primes.gasEnergy_zero
#print axioms Unification.Primes.gasEnergy_add
#print axioms Unification.Primes.gasEnergy_single
#print axioms Unification.Primes.gasEnergy_factorization
#print axioms Unification.Primes.boltzmannWeight_eq_rpow
#print axioms Unification.Primes.boltzmannWeight_eq_one_div_rpow
#print axioms Unification.Primes.boltzmannWeight_mul
#print axioms Unification.Primes.modePartition_eq
#print axioms Unification.Primes.modePartition_gt_one
#print axioms Unification.Primes.summable_modeBoltzmann
#print axioms Unification.Primes.finiteSubsystemPartition_eq_prod
#print axioms Unification.Primes.summable_boltzmannWeight
#print axioms Unification.Primes.gasPartition_eq_tsum_rpow
#print axioms Unification.Primes.gasPartition_eq_tsum_nat_rpow
#print axioms Unification.Primes.ofReal_gasPartition_eq_riemannZeta
#print axioms Unification.Primes.gasPartition_eq_realZeta
#print axioms Unification.Primes.riemannZeta_im_eq_zero_of_one_lt
#print axioms Unification.Primes.gasPartition_gt_one
#print axioms Unification.Primes.realZeta_gt_one
#print axioms Unification.Primes.realZeta_pos
#print axioms Unification.Primes.gasPartition_hasProd
#print axioms Unification.Primes.gasPartition_eq_eulerProduct
#print axioms Unification.Primes.freeEnergy_eq_of_one_lt
#print axioms Unification.Primes.freeEnergy_neg_of_one_lt
#print axioms Unification.Primes.gasPartition_tendsto_atTop
#print axioms Unification.Primes.realZeta_tendsto_atTop
#print axioms Unification.Primes.freeEnergy_tendsto_atBot
#print axioms Unification.Primes.prime_modes_erasure_cost_ge
#print axioms Unification.Primes.prime_modes_registration_cost_ge
#print axioms Unification.Primes.prime_modes_registration_cost_unbounded
#print axioms Unification.Primes.derivative_finset_prod
#print axioms Unification.Primes.derivative_matrix_det
#print axioms Unification.Primes.coeff_geomMatrixSeries
#print axioms Unification.Primes.oneSubXSMul_mul_geomMatrixSeries
#print axioms Unification.Primes.geomMatrixSeries_mul_oneSubXSMul
#print axioms Unification.Primes.constantCoeff_detOneSubXSMul
#print axioms Unification.Primes.isUnit_detOneSubXSMul
#print axioms Unification.Primes.constantCoeff_traceLogSeries
#print axioms Unification.Primes.hasSubst_traceLogSeries
#print axioms Unification.Primes.derivative_traceLogSeries
#print axioms Unification.Primes.map_derivative_oneSubXSMul
#print axioms Unification.Primes.derivative_detOneSubXSMul
#print axioms Unification.Primes.detOneSubXSMul_mul_matrixZetaSeries
#print axioms Unification.Primes.inv_detOneSubXSMul_eq_exp_traceLogSeries
#print axioms Unification.Primes.walkWeight_eq_cycleProd
#print axioms Unification.Primes.trace_pow_eq_sum_walkWeight
#print axioms Unification.Primes.trace_pow_adjMatrix_eq_card_closedWalks
#print axioms Unification.Primes.trace_pow_shiftAction
#print axioms Unification.Primes.trace_pow_shiftInvariantAll
#print axioms Unification.Primes.traceLogSeries_shiftAction
#print axioms Unification.Primes.matrixZetaSeries_shiftInvariantAll
#print axioms Unification.Primes.detOneSubXSMul_shiftInvariantAll
#print axioms Unification.Primes.isPeriod_self
#print axioms Unification.Primes.isPeriod_gcd
#print axioms Unification.Primes.isPeriod_eq_mod
#print axioms Unification.Primes.PrimitiveFactorization.ext
#print axioms Unification.Primes.PrimitiveFactorization.expand_isPeriod
#print axioms Unification.Primes.minPeriod_isPeriod
#print axioms Unification.Primes.minPeriod_le_of_isPeriod
#print axioms Unification.Primes.minPeriod_dvd_of_isPeriod
#print axioms Unification.Primes.existsUnique_primitive_factorization
#print axioms Unification.Primes.walkWeight_repeat
#print axioms Unification.Primes.primitive_rotations_distinct
#print axioms Unification.Primes.trace_pow_eq_sum_primitive
#print axioms Unification.Primes.primes_bridge
